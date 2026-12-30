import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.TimeSlices
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation

/-!
# Operations on weak solutions of parabolic equations

## Main results

* `MemL2H1.ae_memWkp`: almost every time slice of a function in `L²(H¹)` is in `H¹`.
* `MemL2H1.congr_ae`, `IsWeakSubsolution.congr_ae`: changes on a null set.
* `MemL2H1.mono`, `IsWeakSubsolution.mono`, `IsWeakSupersolution.mono`, `IsWeakSolution.mono`:
  restriction to a smaller cylinder.
* `MemL2H1.posPart`, `MemL2H1.posPart_sub_of_nonneg`, `MemL2H1.posPart_sub_const`: truncation in
  `L²(H¹)`.
* `IsWeakSubsolution.exists_measurable`: a weak subsolution has a measurable representative with a
  measurable spatial differential.
* `IsWeakSubsolution.integral_tested_le`: the equation in the form `∂ₜu + P − ∇·R ≤ 0`.
* `IsWeakSolution.const_mul_add`, `IsWeakSolution.add_const_mul`: affine functions and linear
  combinations of solutions are solutions.
* `IsWeakSolution.sub`, `IsWeakSubsolution.sub`: the difference with a solution for the same data
  solves the equation without data.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter III.
-/

open MeasureTheory TopologicalSpace Set Filter
open scoped Distributions ENNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {T₀ T₁ : ℝ} {Ω : Opens E} {A : ℝ × E → E →L[ℝ] E}
  {b : ℝ × E → E} {f : ℝ × E → ℝ} {F : ℝ × E → E} {u v : ℝ × E → ℝ}
  {Du Dv : ℝ × E → E →L[ℝ] ℝ} {lam Lam B : ℝ}

/-- A property of almost every point of a cylinder holds almost everywhere on almost every time
slice. -/
theorem ae_ae_of_ae_timeCylinder {p : ℝ × E → Prop}
    (h : ∀ᵐ z ∂volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E)), p z) :
    ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), ∀ᵐ x ∂volume.restrict (Ω : Set E), p (t, x) := by
  rw [restrict_timeCylinder] at h
  exact Measure.ae_ae_of_ae_prod h

/-- Almost every time slice of a square integrable function is square integrable. -/
theorem ae_memLp_slice {G : Type*} [NormedAddCommGroup G] {W : ℝ × E → G}
    (hW : MemLp W 2 (volume.restrict (timeCylinder T₀ T₁ Ω))) :
    ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemLp (fun x ↦ W (t, x)) 2 (volume.restrict Ω) := by
  rw [restrict_timeCylinder] at hW
  filter_upwards [hW.aestronglyMeasurable.prodMk_left, hW.norm.integrable_sq.prod_right_ae]
    with t h1 h2
  exact (memLp_two_iff_integrable_sq_norm h1).2 h2

/-- Almost every time slice of a function in `L²(H¹)` is in `H¹`, and `Du(t)` is its weak
differential. -/
theorem MemL2H1.ae_memWkp (h : MemL2H1 T₀ T₁ Ω u Du) :
    ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemWkp volume Ω 2 1 (fun x ↦ u (t, x)) ∧
      weakFDeriv volume Ω (fun x ↦ u (t, x)) =ᵐ[volume.restrict Ω] fun x ↦ Du (t, x) := by
  filter_upwards [h.hasWeakFDeriv, ae_memLp_slice h.memLp, ae_memLp_slice h.memLp_deriv]
    with t h1 h2 h3
  exact ⟨memWkp_one_iff.2 ⟨h2, _, h1, h3⟩, h1.weakFDeriv_ae_eq⟩

/-- The class `L²(H¹)` does not see changes on a null set. -/
theorem MemL2H1.congr_ae (h : MemL2H1 T₀ T₁ Ω u Du)
    (huv : u =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] v)
    (hD : Du =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] Dv) : MemL2H1 T₀ T₁ Ω v Dv := by
  refine ⟨h.memLp.ae_eq huv, h.memLp_deriv.ae_eq hD, ?_⟩
  filter_upwards [h.hasWeakFDeriv, ae_ae_of_ae_timeCylinder huv, ae_ae_of_ae_timeCylinder hD]
    with t h1 h2 h3
  exact h1.congr_ae h2 h3

/-- The left side of the weak formulation does not see changes on a null set. -/
private theorem weakForm_congr_ae {Q : Opens (ℝ × E)} (huv : u =ᵐ[volume.restrict Q] v)
    (hD : Du =ᵐ[volume.restrict Q] Dv) (φ : ℝ × E → ℝ) :
    weakForm Q A b u Du φ = weakForm Q A b v Dv φ := by
  refine integral_congr_ae ?_
  filter_upwards [huv, hD] with z h1 h2
  rw [h1, h2]

/-- Weak subsolutions do not see changes on a null set. -/
theorem IsWeakSubsolution.congr_ae (h : IsWeakSubsolution T₀ T₁ Ω A b f F u Du)
    (huv : u =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] v)
    (hD : Du =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] Dv) :
    IsWeakSubsolution T₀ T₁ Ω A b f F v Dv :=
  ⟨h.1.congr_ae huv hD, fun φ hφ ↦ (weakForm_congr_ae huv hD φ).symm.trans_le (h.2 φ hφ)⟩

/-- Weak solutions do not see changes on a null set. -/
theorem IsWeakSolution.congr_ae (h : IsWeakSolution T₀ T₁ Ω A b f F u Du)
    (huv : u =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] v)
    (hD : Du =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] Dv) :
    IsWeakSolution T₀ T₁ Ω A b f F v Dv :=
  ⟨h.1.congr_ae huv hD, fun φ ↦ (weakForm_congr_ae huv hD φ).symm.trans (h.2 φ)⟩

/-! ### Restriction to smaller cylinders -/

variable {S₀ S₁ : ℝ} {Ω' : Opens E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Cylinders over larger sets are larger. -/
theorem timeCylinder_mono (h₀ : T₀ ≤ S₀) (h₁ : S₁ ≤ T₁) (hΩ : Ω' ≤ Ω) :
    timeCylinder S₀ S₁ Ω' ≤ timeCylinder T₀ T₁ Ω :=
  prod_mono (Ioo_subset_Ioo h₀ h₁) hΩ

/-- The class `L²(H¹)` restricts to smaller cylinders. -/
theorem MemL2H1.mono (h : MemL2H1 T₀ T₁ Ω u Du) (h₀ : T₀ ≤ S₀) (h₁ : S₁ ≤ T₁) (hΩ : Ω' ≤ Ω) :
    MemL2H1 S₀ S₁ Ω' u Du where
  memLp := h.memLp.mono_measure (Measure.restrict_mono (timeCylinder_mono h₀ h₁ hΩ) le_rfl)
  memLp_deriv :=
    h.memLp_deriv.mono_measure (Measure.restrict_mono (timeCylinder_mono h₀ h₁ hΩ) le_rfl)
  hasWeakFDeriv := (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo h₀ h₁)
    h.hasWeakFDeriv).mono fun _ ht ↦ ht.mono hΩ

/-- Uniformly elliptic coefficients restrict to smaller sets. -/
theorem IsEllipticCoeff.mono {Q Q' : Opens (ℝ × E)} (h : IsEllipticCoeff Q lam Lam B A b)
    (hQ : Q' ≤ Q) : IsEllipticCoeff Q' lam Lam B A b where
  lam_pos := h.lam_pos
  aestronglyMeasurable := h.aestronglyMeasurable.mono_measure (Measure.restrict_mono hQ le_rfl)
  lower := ae_restrict_of_ae_restrict_of_subset hQ h.lower
  upper := ae_restrict_of_ae_restrict_of_subset hQ h.upper
  aestronglyMeasurable_drift :=
    h.aestronglyMeasurable_drift.mono_measure (Measure.restrict_mono hQ le_rfl)
  drift_le := ae_restrict_of_ae_restrict_of_subset hQ h.drift_le
  bound_nonneg := h.bound_nonneg

/-- Both sides of the weak formulation do not change when the open set shrinks around the support of
the test function. -/
private theorem forms_eq_of_tsupport_subset {Q Q' : Opens (ℝ × E)} (hQ : Q' ≤ Q) {φ : ℝ × E → ℝ}
    (hφ : tsupport φ ⊆ Q') : weakForm Q' A b u Du φ = weakForm Q A b u Du φ ∧
      dataForm Q' f F φ = dataForm Q f F φ := by
  have h0 : ∀ z ∈ (Q : Set (ℝ × E)) \ Q', φ z = 0 ∧ fderiv ℝ φ z = 0 := fun z hz ↦ by
    have hz' : z ∉ tsupport φ := fun h ↦ hz.2 (hφ h)
    exact ⟨image_eq_zero_of_notMem_tsupport hz',
      image_eq_zero_of_notMem_tsupport fun h ↦ hz' (tsupport_fderiv_subset ℝ h)⟩
  constructor <;>
  · refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hQ
      fun z hz ↦ ?_).symm
    simp [(h0 z hz).1, (h0 z hz).2]

/-- A test function on a smaller open set as a test function on a larger one. -/
private def enlarge {Q Q' : Opens (ℝ × E)} (hQ : Q' ≤ Q) (φ : 𝓓(Q', ℝ)) : 𝓓(Q, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hQ⟩

/-- Weak subsolutions restrict to smaller cylinders. -/
theorem IsWeakSubsolution.mono (h : IsWeakSubsolution T₀ T₁ Ω A b f F u Du) (h₀ : T₀ ≤ S₀)
    (h₁ : S₁ ≤ T₁) (hΩ : Ω' ≤ Ω) : IsWeakSubsolution S₀ S₁ Ω' A b f F u Du := by
  refine ⟨h.1.mono h₀ h₁ hΩ, fun φ hφ ↦ ?_⟩
  have e := forms_eq_of_tsupport_subset (A := A) (b := b) (u := u) (Du := Du) (f := f) (F := F)
    (timeCylinder_mono h₀ h₁ hΩ) φ.tsupport_subset
  rw [e.1, e.2]
  exact h.2 (enlarge (timeCylinder_mono h₀ h₁ hΩ) φ) hφ

/-- Weak supersolutions restrict to smaller cylinders. -/
theorem IsWeakSupersolution.mono (h : IsWeakSupersolution T₀ T₁ Ω A b f F u Du) (h₀ : T₀ ≤ S₀)
    (h₁ : S₁ ≤ T₁) (hΩ : Ω' ≤ Ω) : IsWeakSupersolution S₀ S₁ Ω' A b f F u Du := by
  refine ⟨h.1.mono h₀ h₁ hΩ, fun φ hφ ↦ ?_⟩
  have e := forms_eq_of_tsupport_subset (A := A) (b := b) (u := u) (Du := Du) (f := f) (F := F)
    (timeCylinder_mono h₀ h₁ hΩ) φ.tsupport_subset
  rw [e.1, e.2]
  exact h.2 (enlarge (timeCylinder_mono h₀ h₁ hΩ) φ) hφ

/-- Weak solutions restrict to smaller cylinders. -/
theorem IsWeakSolution.mono (h : IsWeakSolution T₀ T₁ Ω A b f F u Du) (h₀ : T₀ ≤ S₀)
    (h₁ : S₁ ≤ T₁) (hΩ : Ω' ≤ Ω) : IsWeakSolution S₀ S₁ Ω' A b f F u Du := by
  refine ⟨h.1.mono h₀ h₁ hΩ, fun φ ↦ ?_⟩
  have e := forms_eq_of_tsupport_subset (A := A) (b := b) (u := u) (Du := Du) (f := f) (F := F)
    (timeCylinder_mono h₀ h₁ hΩ) φ.tsupport_subset
  rw [e.1, e.2]
  exact h.2 (enlarge (timeCylinder_mono h₀ h₁ hΩ) φ)

/-! ### Truncation and measurable representatives -/

/-- The truncation `(u − k)₊` in `L²(H¹)` for `k ≥ 0`, on a cylinder of finite or infinite
measure. -/
theorem MemL2H1.posPart_sub_of_nonneg (h : MemL2H1 T₀ T₁ Ω u Du) {k : ℝ} (hk : 0 ≤ k) :
    MemL2H1 T₀ T₁ Ω (fun z ↦ max (u z - k) 0) ({z | k < u z}.indicator Du) := by
  have hms : NullMeasurableSet {z | k < u z} (volume.restrict (timeCylinder T₀ T₁ Ω)) :=
    nullMeasurableSet_lt aemeasurable_const h.memLp.aestronglyMeasurable.aemeasurable
  refine ⟨h.memLp.of_le ((h.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
    aestronglyMeasurable_const) (.of_forall fun z ↦ ?_), h.memLp_deriv.of_le
      (h.memLp_deriv.aestronglyMeasurable.indicator₀ hms)
      (.of_forall fun z ↦ norm_indicator_le_norm_self _ _),
      h.hasWeakFDeriv.mono fun t ht ↦ ht.posPart_sub_const k⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ hk).trans (le_abs_self _)) (abs_nonneg _)

/-- The positive part in `L²(H¹)`, on a cylinder of finite or infinite measure. -/
theorem MemL2H1.posPart (h : MemL2H1 T₀ T₁ Ω u Du) :
    MemL2H1 T₀ T₁ Ω (fun z ↦ max (u z) 0) ({z | 0 < u z}.indicator Du) := by
  simpa only [sub_zero] using h.posPart_sub_of_nonneg le_rfl

/-- **Truncation in `L²(H¹)`**: on a cylinder of finite measure, `(u − k)₊` has the spatial
differential `1_{u > k} Du`. -/
theorem MemL2H1.posPart_sub_const (h : MemL2H1 T₀ T₁ Ω u Du)
    (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ≠ ⊤) (k : ℝ) :
    MemL2H1 T₀ T₁ Ω (fun z ↦ max (u z - k) 0) ({z | k < u z}.indicator Du) := by
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁),
      HasWeakFDeriv volume Ω (fun x ↦ max (u (t, x) - k) 0)
        (fun x ↦ ({z | k < u z}.indicator Du) (t, x)) := by
    filter_upwards [h.hasWeakFDeriv] with t ht
    exact ht.posPart_sub_const k
  have : IsFiniteMeasure (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    isFiniteMeasure_restrict.2 hQ
  have hms : NullMeasurableSet {z | k < u z} (volume.restrict (timeCylinder T₀ T₁ Ω)) :=
    nullMeasurableSet_lt aemeasurable_const h.memLp.aestronglyMeasurable.aemeasurable
  have h1 : MemLp (fun z ↦ u z - k) 2 (volume.restrict (timeCylinder T₀ T₁ Ω)) :=
    h.memLp.sub (memLp_const k)
  refine ⟨h1.of_le (h1.aestronglyMeasurable.sup aestronglyMeasurable_const)
    (.of_forall fun z ↦ ?_), h.memLp_deriv.of_le
      (h.memLp_deriv.aestronglyMeasurable.indicator₀ hms)
      (.of_forall fun z ↦ norm_indicator_le_norm_self _ _), hslice⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- A weak subsolution has a measurable representative with a measurable spatial differential. -/
theorem IsWeakSubsolution.exists_measurable (h : IsWeakSubsolution T₀ T₁ Ω A b f F u Du) :
    ∃ v Dv, Measurable v ∧ Measurable Dv ∧
      u =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] v ∧
      Du =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] Dv ∧
      IsWeakSubsolution T₀ T₁ Ω A b f F v Dv := by
  have h1 := h.1.memLp.aestronglyMeasurable
  have h2 := h.1.memLp_deriv.aestronglyMeasurable
  exact ⟨h1.mk u, h2.mk Du, h1.stronglyMeasurable_mk.measurable,
    h2.stronglyMeasurable_mk.measurable, h1.ae_eq_mk, h2.ae_eq_mk,
    h.congr_ae h1.ae_eq_mk h2.ae_eq_mk⟩

/-! ### The equation as a differential inequality for a flux and a lower-order term -/

/-- The flux `A ∇u` is square integrable. -/
theorem MemL2H1.memLp_flux (h : MemL2H1 T₀ T₁ Ω u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b) :
    MemLp (fun z ↦ A z (gradOf (Du z))) 2 (volume.restrict (timeCylinder T₀ T₁ Ω)) :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).memLp_of_bilin 2
    (memLp_top_of_bound hA.aestronglyMeasurable Lam hA.upper)
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      h.memLp_deriv)

/-- The drift term `b·∇u` is square integrable. -/
theorem MemL2H1.memLp_drift (h : MemL2H1 T₀ T₁ Ω u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b) :
    MemLp (fun z ↦ Du z (b z)) 2 (volume.restrict (timeCylinder T₀ T₁ Ω)) :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 2 h.memLp_deriv
    (memLp_top_of_bound hA.aestronglyMeasurable_drift B hA.drift_le)

/-- The integrand of the weak formulation is integrable. -/
theorem MemL2H1.integrable_weakForm (h : MemL2H1 T₀ T₁ Ω u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b) (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) :
    Integrable (fun z ↦ -(u z * fderiv ℝ φ z (1, 0)) + fderiv ℝ φ z (0, A z (gradOf (Du z))) +
      Du z (b z) * φ z) (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) := by
  have hDφ : Continuous (fderiv ℝ φ) := φ.contDiff.continuous_fderiv (by simp)
  have k1 : MemLp (fun z ↦ fderiv ℝ φ z (1, 0)) 2
      (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    ((hDφ.clm_apply continuous_const).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv_apply ℝ _)).restrict _
  have k2 : MemLp (fun z ↦ spatialPart (fderiv ℝ φ z)) 2
      (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    ((continuous_spatialPart.comp hDφ).memLp_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv ℝ).comp_left (g := spatialPart)
        (by simp [spatialPart]))).restrict _
  have k3 : MemLp φ 2 (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  exact ((h.memLp.integrable_mul k1).neg.add (memLp_one_iff_integrable.1
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 k2 (h.memLp_flux hA)))).add
      ((h.memLp_drift hA).integrable_mul k3)

/-- The integrand of the right side of the weak formulation is integrable for square integrable
data. -/
theorem integrable_dataForm {f : ℝ × E → ℝ} {F : ℝ × E → E}
    (hf : MemLp f 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hF : MemLp F 2 (volume.restrict (timeCylinder T₀ T₁ Ω))) (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) :
    Integrable (fun z ↦ f z * φ z + fderiv ℝ φ z (0, F z))
      (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) := by
  have hφ : MemLp φ 2 (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hDφ : MemLp (fun z ↦ spatialPart (fderiv ℝ φ z)) 2
      (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) := by
    refine MemLp.restrict _ (Continuous.memLp_of_hasCompactSupport ?_ ?_)
    · exact continuous_spatialPart.comp (φ.contDiff.continuous_fderiv (by simp))
    · exact (φ.hasCompactSupport.fderiv ℝ).comp_left (g := spatialPart) (by simp [spatialPart])
  exact (hf.integrable_mul hφ).add (memLp_one_iff_integrable.1
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hDφ hF))

/-- A weak subsolution of the equation without data satisfies `∂ₜu + b·∇u − ∇·(A ∇u) ≤ 0` in the
form used for testing. -/
theorem IsWeakSubsolution.integral_tested_le (h : IsWeakSubsolution T₀ T₁ Ω A b 0 0 u Du)
    (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) (hφ : ∀ z, 0 ≤ φ z) :
    ∫ z in timeCylinder T₀ T₁ Ω, (-(u z * fderiv ℝ φ z (1, 0)) +
      fderiv ℝ φ z (0, A z (gradOf (Du z))) + Du z (b z) * φ z) ≤ 0 := by
  have h1 := h.2 φ hφ
  have h2 : dataForm (timeCylinder T₀ T₁ Ω) (0 : ℝ × E → ℝ) 0 φ = 0 := by
    have : ((0 : ℝ), (0 : E)) = 0 := rfl
    simp [dataForm, this]
  rwa [h2] at h1

/-- The integral of the time derivative of a test function vanishes. -/
private theorem setIntegral_fderiv_time (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) :
    ∫ z in timeCylinder T₀ T₁ Ω, fderiv ℝ φ z (1, 0) = 0 := by
  have h := ((hasWeakFDeriv_const (μ := volume) (Ω := timeCylinder T₀ T₁ Ω) (1 : ℝ)).2
    (1, 0)).2.2 φ
  simpa using h

/-- **Affine functions of solutions**: if `u` solves the equation without data, so does
`a u + c`. -/
theorem IsWeakSolution.const_mul_add (h : IsWeakSolution T₀ T₁ Ω A b 0 0 u Du)
    (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ≠ ⊤) (a c : ℝ) :
    IsWeakSolution T₀ T₁ Ω A b 0 0 (fun z ↦ a * u z + c) (a • Du) := by
  have hfin : IsFiniteMeasure (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    isFiniteMeasure_restrict.2 hQ
  have hd (φ : ℝ × E → ℝ) : dataForm (timeCylinder T₀ T₁ Ω) (0 : ℝ × E → ℝ) 0 φ = 0 := by
    have : ((0 : ℝ), (0 : E)) = 0 := rfl
    simp [dataForm, this]
  refine ⟨⟨(h.1.memLp.const_mul a).add (memLp_const c), h.1.memLp_deriv.const_smul a, ?_⟩,
    fun φ ↦ ?_⟩
  · filter_upwards [h.1.hasWeakFDeriv] with t ht
    have h1 := (ht.const_smul a).add (hasWeakFDeriv_const c)
    rw [add_zero] at h1
    exact h1
  have h1 := h.2 φ
  rw [hd, weakForm] at h1
  rw [hd, weakForm]
  have e (z : ℝ × E) : -((a * u z + c) * fderiv ℝ φ z (1, 0)) +
      fderiv ℝ φ z (0, A z (gradOf ((a • Du) z))) + (a • Du) z (b z) * φ z =
      a * (-(u z * fderiv ℝ φ z (1, 0)) + fderiv ℝ φ z (0, A z (gradOf (Du z))) +
        Du z (b z) * φ z) + -c * fderiv ℝ φ z (1, 0) := by
    have h2 : gradOf (a • Du z) = a • gradOf (Du z) := map_smul _ _ _
    have h3 : ((0 : ℝ), a • A z (gradOf (Du z))) = a • ((0 : ℝ), A z (gradOf (Du z))) := by simp
    simp only [Pi.smul_apply, h2, map_smul, h3, smul_apply, smul_eq_mul]
    ring
  simp only [e]
  have i2 : IntegrableOn (fun z ↦ -c * fderiv ℝ φ z (1, 0)) (timeCylinder T₀ T₁ Ω) :=
    ((((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.fderiv_apply ℝ (1, 0))).const_mul _).integrableOn
  have h4 : ∫ z in timeCylinder T₀ T₁ Ω, -c * fderiv ℝ φ z (1, 0) = 0 := by
    rw [integral_const_mul, setIntegral_fderiv_time, mul_zero]
  by_cases i1 : IntegrableOn (fun z ↦ a * (-(u z * fderiv ℝ φ z (1, 0)) +
      fderiv ℝ φ z (0, A z (gradOf (Du z))) + Du z (b z) * φ z)) (timeCylinder T₀ T₁ Ω)
  · rw [integral_add i1 i2, h4, integral_const_mul, h1, mul_zero, add_zero]
  · exact integral_undef fun h5 ↦ i1 ((integrable_add_iff_integrable_left i2).1 h5)

/-- Linear combinations in `L²(H¹)`. -/
theorem MemL2H1.add_const_mul (h : MemL2H1 T₀ T₁ Ω u Du) (h' : MemL2H1 T₀ T₁ Ω v Dv) (c : ℝ) :
    MemL2H1 T₀ T₁ Ω (fun z ↦ u z + c * v z) (fun z ↦ Du z + c • Dv z) := by
  refine ⟨h.memLp.add (h'.memLp.const_mul c), h.memLp_deriv.add
    (h'.memLp_deriv.const_smul c), ?_⟩
  filter_upwards [h.hasWeakFDeriv, h'.hasWeakFDeriv] with t h1 h2
  exact h1.add (h2.const_smul c)

/-- The left side of the weak formulation is linear in the function. -/
theorem weakForm_add_const_mul (h : MemL2H1 T₀ T₁ Ω u Du) (h' : MemL2H1 T₀ T₁ Ω v Dv)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b) (c : ℝ)
    (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) :
    weakForm (timeCylinder T₀ T₁ Ω) A b (fun z ↦ u z + c * v z) (fun z ↦ Du z + c • Dv z) φ =
      weakForm (timeCylinder T₀ T₁ Ω) A b u Du φ +
        c * weakForm (timeCylinder T₀ T₁ Ω) A b v Dv φ := by
  have e (z : ℝ × E) : -((u z + c * v z) * fderiv ℝ φ z (1, 0)) +
      fderiv ℝ φ z (0, A z (gradOf (Du z + c • Dv z))) + (Du z + c • Dv z) (b z) * φ z =
      (-(u z * fderiv ℝ φ z (1, 0)) + fderiv ℝ φ z (0, A z (gradOf (Du z))) +
        Du z (b z) * φ z) + c * (-(v z * fderiv ℝ φ z (1, 0)) +
          fderiv ℝ φ z (0, A z (gradOf (Dv z))) + Dv z (b z) * φ z) := by
    have h3 : gradOf (Du z + c • Dv z) = gradOf (Du z) + c • gradOf (Dv z) := by
      simp [gradOf]
    have h4 : ((0 : ℝ), A z (gradOf (Du z)) + c • A z (gradOf (Dv z))) =
        (0, A z (gradOf (Du z))) + c • ((0 : ℝ), A z (gradOf (Dv z))) := by simp
    simp only [h3, map_add, map_smul, h4, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [weakForm, weakForm, weakForm]
  simp only [e]
  rw [integral_add (h.integrable_weakForm hA φ) ((h'.integrable_weakForm hA φ).const_mul c),
    integral_const_mul]

/-- The right side of the weak formulation vanishes without data. -/
theorem dataForm_zero (Q : Opens (ℝ × E)) (φ : ℝ × E → ℝ) :
    dataForm Q (0 : ℝ × E → ℝ) 0 φ = 0 := by
  have : ((0 : ℝ), (0 : E)) = 0 := rfl
  simp [dataForm, this]

/-- **Linear combinations of solutions**: if `u` and `v` solve the equation without data, so does
`u + c v`. -/
theorem IsWeakSolution.add_const_mul (h : IsWeakSolution T₀ T₁ Ω A b 0 0 u Du)
    (h' : IsWeakSolution T₀ T₁ Ω A b 0 0 v Dv)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b) (c : ℝ) :
    IsWeakSolution T₀ T₁ Ω A b 0 0 (fun z ↦ u z + c * v z) (fun z ↦ Du z + c • Dv z) := by
  refine ⟨h.1.add_const_mul h'.1 c, fun φ ↦ ?_⟩
  rw [weakForm_add_const_mul h.1 h'.1 hA, h.2 φ, h'.2 φ, dataForm_zero, mul_zero, add_zero]

/-- **The difference of two solutions** with the same data solves the equation without data. -/
theorem IsWeakSolution.sub (h : IsWeakSolution T₀ T₁ Ω A b f F u Du)
    (h' : IsWeakSolution T₀ T₁ Ω A b f F v Dv)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b) :
    IsWeakSolution T₀ T₁ Ω A b 0 0 (u - v) (Du - Dv) := by
  have e1 : u - v = fun z ↦ u z + -1 * v z := by
    ext z
    simp [sub_eq_add_neg]
  have e2 : Du - Dv = fun z ↦ Du z + (-1 : ℝ) • Dv z := by
    ext z : 1
    rw [Pi.sub_apply]
    module
  rw [e1, e2]
  refine ⟨h.1.add_const_mul h'.1 (-1), fun φ ↦ ?_⟩
  rw [weakForm_add_const_mul h.1 h'.1 hA, h.2 φ, h'.2 φ, dataForm_zero]
  ring

/-- **The difference of a subsolution and a solution** with the same data is a subsolution of the
equation without data. -/
theorem IsWeakSubsolution.sub (h : IsWeakSubsolution T₀ T₁ Ω A b f F u Du)
    (h' : IsWeakSolution T₀ T₁ Ω A b f F v Dv)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b) :
    IsWeakSubsolution T₀ T₁ Ω A b 0 0 (u - v) (Du - Dv) := by
  have e1 : u - v = fun z ↦ u z + -1 * v z := by
    ext z
    simp [sub_eq_add_neg]
  have e2 : Du - Dv = fun z ↦ Du z + (-1 : ℝ) • Dv z := by
    ext z : 1
    rw [Pi.sub_apply]
    module
  rw [e1, e2]
  refine ⟨h.1.add_const_mul h'.1 (-1), fun φ hφ ↦ ?_⟩
  rw [weakForm_add_const_mul h.1 h'.1 hA, h'.2 φ, dataForm_zero]
  linarith [h.2 φ hφ]

end EllipticRegularity.Parabolic
