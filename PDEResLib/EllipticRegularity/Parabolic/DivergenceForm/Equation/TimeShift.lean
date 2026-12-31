import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Operations

/-!
# Translation in time

A weak solution on `(T₀, T₁) × Ω` becomes a weak solution on `(T₀ − s, T₁ − s) × Ω` for the
coefficients translated by `s`.

## Main definitions

* `timeShift s`: the map `(t, x) ↦ (t + s, x)`.

## Main results

* `IsEllipticCoeff.timeShift`, `MemL2H1.timeShift`, `IsWeakSolution.timeShift`: the translation of
  the coefficients, of functions in `L²(H¹)`, and of weak solutions.
-/

open MeasureTheory TopologicalSpace Set
open scoped ENNReal Distributions

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T₀ T₁ lam Lam B : ℝ} {Ω : Opens E} {A : ℝ × E → E →L[ℝ] E} {b : ℝ × E → E} {f : ℝ × E → ℝ}
  {F : ℝ × E → E} {u : ℝ × E → ℝ} {Du : ℝ × E → E →L[ℝ] ℝ}

/-- The translation `(t, x) ↦ (t + s, x)` in time. -/
def timeShift (s : ℝ) (z : ℝ × E) : ℝ × E := (z.1 + s, z.2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The opposite translation is the inverse. -/
theorem timeShift_timeShift_neg (s : ℝ) (z : ℝ × E) : timeShift s (timeShift (-s) z) = z := by
  simp [timeShift]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The translation in time preserves the measure of cylinders. -/
theorem measurePreserving_timeShift (s T₀ T₁ : ℝ) (Ω : Opens E) :
    MeasurePreserving (timeShift s)
      (volume.restrict (timeCylinder (T₀ - s) (T₁ - s) Ω : Set (ℝ × E)))
      (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) := by
  have h : MeasurePreserving (timeShift s : ℝ × E → ℝ × E) volume volume :=
    (measurePreserving_add_right volume s).prod (MeasurePreserving.id (volume : Measure E))
  have h1 := h.restrict_preimage (timeCylinder T₀ T₁ Ω).isOpen.measurableSet
  convert h1 using 2
  ext z
  simp [timeShift, timeCylinder, sub_lt_iff_lt_add, lt_sub_iff_add_lt]

/-- The coefficients translated in time are elliptic. -/
theorem IsEllipticCoeff.timeShift (h : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (s : ℝ) : IsEllipticCoeff (timeCylinder (T₀ - s) (T₁ - s) Ω) lam Lam B
      (fun z ↦ A (timeShift s z)) (fun z ↦ b (timeShift s z)) := by
  have hq := measurePreserving_timeShift s T₀ T₁ Ω
  exact ⟨h.lam_pos, h.aestronglyMeasurable.comp_measurePreserving hq,
    hq.quasiMeasurePreserving.ae h.lower, hq.quasiMeasurePreserving.ae h.upper,
    h.aestronglyMeasurable_drift.comp_measurePreserving hq,
    hq.quasiMeasurePreserving.ae h.drift_le, h.bound_nonneg⟩

/-- Functions in `L²(H¹)` translated in time. -/
theorem MemL2H1.timeShift (h : MemL2H1 T₀ T₁ Ω u Du) (s : ℝ) :
    MemL2H1 (T₀ - s) (T₁ - s) Ω (fun z ↦ u (timeShift s z)) (fun z ↦ Du (timeShift s z)) := by
  have hq := measurePreserving_timeShift s T₀ T₁ Ω
  refine ⟨h.memLp.comp_measurePreserving hq, h.memLp_deriv.comp_measurePreserving hq, ?_⟩
  have h1 := (measurePreserving_add_right (volume : Measure ℝ) s).restrict_preimage
    (measurableSet_Ioo (a := T₀) (b := T₁))
  rw [preimage_add_const_Ioo] at h1
  exact h1.quasiMeasurePreserving.ae h.hasWeakFDeriv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A test function translated in time. -/
private theorem exists_testFunction_timeShift (s : ℝ) (φ : 𝓓(timeCylinder (T₀ - s) (T₁ - s) Ω, ℝ)) :
    ∃ ψ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ), (∀ z, ψ (timeShift s z) = φ z) ∧
      ∀ z, fderiv ℝ ψ (timeShift s z) = fderiv ℝ φ z := by
  set e : ℝ × E ≃ₜ ℝ × E := Homeomorph.addRight ((-s : ℝ), (0 : E)) with he
  have hsupp : tsupport (fun z ↦ φ (e z)) = e ⁻¹' tsupport φ :=
    tsupport_comp_eq_preimage φ e
  refine ⟨⟨fun z ↦ φ (e z), φ.contDiff.comp (contDiff_id.add contDiff_const),
    φ.hasCompactSupport.comp_homeomorph e, fun z hz ↦ ?_⟩, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hsupp] at hz
    have h1 := φ.tsupport_subset hz
    have h2 : e z = (z.1 + -s, z.2) := by simp [he, Prod.ext_iff]
    rw [h2] at h1
    exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, h1.2⟩
  · change φ (e (timeShift s z)) = φ z
    congr 1
    simp [he, timeShift]
  · change fderiv ℝ (fun z ↦ φ (z + ((-s : ℝ), (0 : E)))) (timeShift s z) = _
    rw [fderiv_comp_add_right]
    congr 1
    simp [timeShift]

/-- **Weak solutions translated in time.** -/
theorem IsWeakSolution.timeShift (h : IsWeakSolution T₀ T₁ Ω A b f F u Du) (s : ℝ) :
    IsWeakSolution (T₀ - s) (T₁ - s) Ω (fun z ↦ A (timeShift s z)) (fun z ↦ b (timeShift s z))
      (fun z ↦ f (timeShift s z)) (fun z ↦ F (timeShift s z)) (fun z ↦ u (timeShift s z))
      (fun z ↦ Du (timeShift s z)) := by
  refine ⟨h.1.timeShift s, fun φ ↦ ?_⟩
  obtain ⟨ψ, h1, h2⟩ := exists_testFunction_timeShift s φ
  have hq := measurePreserving_timeShift s T₀ T₁ Ω
  have hemb : MeasurableEmbedding (Parabolic.timeShift s : ℝ × E → ℝ × E) := by
    have h3 := (Homeomorph.addRight (s, (0 : E))).measurableEmbedding
    convert h3 using 1
    ext z <;> simp [Parabolic.timeShift]
  have h3 := h.2 ψ
  rw [weakForm, dataForm, ← hq.integral_comp hemb, ← hq.integral_comp hemb] at h3
  simpa only [weakForm, dataForm, h1, h2] using h3

end EllipticRegularity.Parabolic
