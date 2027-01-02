import Mathlib.Analysis.Convex.Deriv
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.Composition
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Operations
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.TimeSlices

/-!
# Convex functions of subsolutions of parabolic equations

A convex nondecreasing function of a weak subsolution of `∂ₜu − ∇·(A ∇u) + b·∇u = 0` is a weak
subsolution. This is the first step of Moser's method, where it is applied to powers and to
logarithms.

## Main definitions

* `clampTo a N`: the retraction `t ↦ min (max t a) N` of `ℝ` to `[a, N]`.
* `IsConvexExtension G g a N H`: `H` is the `C¹` extension of the convex function `G` on `[a, N]`,
  with `g = G'`, by affine functions.

## Main results

* `MemL2H1.comp_contDiff`, `MemL2H1.comp_contDiff_sub`, `MemL2H1.comp_clampTo`: the chain rule in
  `L²(H¹)`.
* `exists_isConvexExtension`: existence of the affine extension.
* `IsWeakSubsolution.comp_convex`: `H ∘ u` is a subsolution, with spatial differential `g(κ(u)) Du`,
  where `κ` is the retraction to `[a, N]`.

## Implementation notes

The affine extension makes the test function `g(κ(u))` bounded with square integrable differential.
Unbounded functions, such as powers, are obtained from it by a limit in the integral estimates.

## References

* J. Moser, *A Harnack inequality for parabolic differential equations*, Communications on Pure and
  Applied Mathematics 17 (1964), 101–134.
-/

open MeasureTheory TopologicalSpace Set
open scoped Distributions ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-! ### Affine extension of convex functions -/

/-- The retraction of `ℝ` to the interval `[a, N]`. -/
def clampTo (a N t : ℝ) : ℝ := min (max t a) N

/-- The retraction is continuous. -/
theorem continuous_clampTo (a N : ℝ) : Continuous (clampTo a N) :=
  (continuous_id.max continuous_const).min continuous_const

/-- The values of the retraction are in the interval. -/
theorem clampTo_mem {a N : ℝ} (h : a ≤ N) (t : ℝ) : clampTo a N t ∈ Icc a N :=
  ⟨le_min (le_max_right _ _) h, min_le_right _ _⟩

/-- The retraction is the identity on the interval. -/
theorem clampTo_of_mem {a N t : ℝ} (h : t ∈ Icc a N) : clampTo a N t = t := by
  rw [clampTo, max_eq_left h.1, min_eq_left h.2]

/-- The retraction is monotone. -/
theorem monotone_clampTo (a N : ℝ) : Monotone (clampTo a N) :=
  fun _ _ h ↦ min_le_min_right N (max_le_max_right a h)

/-- The retraction in terms of positive parts. -/
theorem clampTo_eq {a N : ℝ} (h : a ≤ N) (t : ℝ) :
    clampTo a N t = a + (max (t - a) 0 - max (t - N) 0) := by
  simp only [clampTo, max_def, min_def]
  split_ifs <;> linarith

/-- `H` is a `C¹` function on `ℝ` with derivative `g(κ(t))`, where `κ` is the retraction to
`[a, N]`, and `H = G` on `[a, N]`. -/
structure IsConvexExtension (G g : ℝ → ℝ) (a N : ℝ) (H : ℝ → ℝ) : Prop where
  /-- The function is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 H
  /-- The derivative of the extension. -/
  hasDerivAt : ∀ t, HasDerivAt H (g (clampTo a N t)) t
  /-- The function is an extension of `G`. -/
  eq_of_mem : ∀ t ∈ Icc a N, H t = G t

/-- Existence of the affine extension. -/
theorem exists_isConvexExtension {G g : ℝ → ℝ} {a N : ℝ} (haN : a ≤ N)
    (hG : ∀ t ∈ Icc a N, HasDerivAt G (g t) t) (hg : ContinuousOn g (Icc a N)) :
    ∃ H, IsConvexExtension G g a N H := by
  obtain ⟨H, h1, h2, h3⟩ := exists_contDiff_extension ordConnected_Icc (continuous_clampTo a N)
    (clampTo_mem haN) (fun t ↦ clampTo_of_mem) hG hg
  exact ⟨H, h1, h2, h3⟩

/-- The tangent inequality for a function with monotone derivative. -/
theorem add_mul_sub_le_of_monotone {H h : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (h t) t)
    (hh : Monotone h) (s t : ℝ) : H s + h s * (t - s) ≤ H t := by
  have hc : ConvexOn ℝ univ H := Monotone.convexOn_univ_of_deriv
    (fun x ↦ (hH x).differentiableAt) (by rwa [funext fun x ↦ (hH x).deriv])
  rcases lt_trichotomy s t with hst | rfl | hst
  · have := hc.le_slope_of_hasDerivAt (mem_univ s) (mem_univ t) hst (hH s)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hst)] at this
    linarith
  · simp
  · have := hc.slope_le_of_hasDerivAt (mem_univ t) (mem_univ s) hst (hH s)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hst)] at this
    linarith

/-- A function with nonnegative derivative on an interval is monotone there. -/
theorem monotoneOn_Icc_of_hasDerivAt {g g' : ℝ → ℝ} {a N : ℝ}
    (hg : ∀ t ∈ Icc a N, HasDerivAt g (g' t) t) (h0 : ∀ t ∈ Icc a N, 0 ≤ g' t) :
    MonotoneOn g (Icc a N) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a N)
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ h0 t (interior_subset ht)

/-! ### The chain rule in `L²(H¹)` -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {T₀ T₁ lam Lam B : ℝ} {Ω : Opens E}
  {A : ℝ × E → E →L[ℝ] E} {b : ℝ × E → E} {u : ℝ × E → ℝ} {Du : ℝ × E → E →L[ℝ] ℝ}

/-- **The chain rule** in `L²(H¹)`, for `C¹` functions with bounded derivative, up to a constant. -/
theorem MemL2H1.comp_contDiff_sub (h : MemL2H1 T₀ T₁ Ω u Du) {H H' : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hH' : ∀ t, HasDerivAt H (H' t) t) {C : ℝ} (hC : ∀ t, |H' t| ≤ C) :
    MemL2H1 T₀ T₁ Ω (fun z ↦ H (u z) - H 0) (fun z ↦ H' (u z) • Du z) := by
  have hd : deriv H = H' := funext fun t ↦ (hH' t).deriv
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hum := h.memLp.aestronglyMeasurable
  have hlip (t : ℝ) : |H t - H 0| ≤ C * |t| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hH' x).hasDerivWithinAt (s := univ)) (fun x _ ↦ hC x) convex_univ (mem_univ 0)
      (mem_univ t)
    simpa using this
  have hHc : Continuous H' := hd ▸ hH.continuous_deriv le_rfl
  refine ⟨?_, ?_, h.hasWeakFDeriv.mono fun t ht ↦ ?_⟩
  · refine (h.memLp.norm.const_mul C).of_le
      ((hH.continuous.comp_aestronglyMeasurable hum).sub aestronglyMeasurable_const)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hC0 (norm_nonneg _))]
    exact hlip _
  · refine (h.memLp_deriv.norm.const_mul C).of_le
      ((hHc.comp_aestronglyMeasurable hum).smul h.memLp_deriv.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hC0 (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · have h1 := ht.comp_contDiff_real hH fun t ↦ by rw [hd]; exact hC t
    rw [hd] at h1
    have h2 := h1.sub (hasWeakFDeriv_const (H 0))
    rw [sub_zero] at h2
    exact h2

/-- **The chain rule** in `L²(H¹)`, for `C¹` functions with bounded derivative on a cylinder of
finite measure. -/
theorem MemL2H1.comp_contDiff (h : MemL2H1 T₀ T₁ Ω u Du)
    (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ≠ ⊤) {H H' : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hH' : ∀ t, HasDerivAt H (H' t) t) {C : ℝ} (hC : ∀ t, |H' t| ≤ C) :
    MemL2H1 T₀ T₁ Ω (fun z ↦ H (u z)) (fun z ↦ H' (u z) • Du z) := by
  have hfin : IsFiniteMeasure (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    isFiniteMeasure_restrict.2 hQ
  have hd : deriv H = H' := funext fun t ↦ (hH' t).deriv
  have h1 := h.comp_contDiff_sub hH hH' hC
  refine ⟨(h1.memLp.add (memLp_const (H 0))).ae_eq (.of_forall fun z ↦ sub_add_cancel _ _),
    h1.memLp_deriv, h.hasWeakFDeriv.mono fun t ht ↦ ?_⟩
  have := ht.comp_contDiff_real hH fun t ↦ by rw [hd]; exact hC t
  rwa [hd] at this

/-- **Truncation at two levels** in `L²(H¹)`. -/
theorem MemL2H1.clampTo (h : MemL2H1 T₀ T₁ Ω u Du)
    (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ≠ ⊤) {a N : ℝ} (haN : a ≤ N) :
    MemL2H1 T₀ T₁ Ω (fun z ↦ clampTo a N (u z)) ({z | a < u z ∧ u z ≤ N}.indicator Du) := by
  have hfin : IsFiniteMeasure (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    isFiniteMeasure_restrict.2 hQ
  have h1 := h.posPart_sub_const hQ a
  have h2 := h.posPart_sub_const hQ N
  have e : (fun z ↦ Parabolic.clampTo a N (u z)) =
      (fun _ ↦ a) + ((fun z ↦ max (u z - a) 0) - fun z ↦ max (u z - N) 0) :=
    funext fun z ↦ clampTo_eq haN (u z)
  have e' : {z | a < u z ∧ u z ≤ N}.indicator Du =
      0 + ({z | a < u z}.indicator Du - {z | N < u z}.indicator Du) := by
    ext1 z
    simp only [indicator, mem_ofPred_eq, zero_add, Pi.sub_apply]
    by_cases h3 : a < u z <;> by_cases h4 : N < u z
    · simp [h3, h4]
    · simp [h3, h4, not_lt.1 h4]
    · exact absurd (haN.trans_lt h4) h3
    · simp [h3, h4]
  rw [e, e']
  refine ⟨(memLp_const a).add (h1.memLp.sub h2.memLp), ?_, ?_⟩
  · rw [zero_add]
    exact h1.memLp_deriv.sub h2.memLp_deriv
  · filter_upwards [h1.hasWeakFDeriv, h2.hasWeakFDeriv] with t h3 h4
    exact (hasWeakFDeriv_const a).add (h3.sub h4)

variable {G g g' H : ℝ → ℝ} {a N : ℝ}

/-- The test function `g(κ(u))` is in `L²(H¹)`. -/
theorem MemL2H1.comp_clampTo (h : MemL2H1 T₀ T₁ Ω u Du)
    (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ≠ ⊤) (haN : a ≤ N)
    (hg : ∀ t ∈ Icc a N, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a N)) :
    MemL2H1 T₀ T₁ Ω (fun z ↦ g (Parabolic.clampTo a N (u z)))
      (fun z ↦ g' (Parabolic.clampTo a N (u z)) • {z | a < u z ∧ u z ≤ N}.indicator Du z) := by
  obtain ⟨Γ, h1, h2, h3⟩ := exists_isConvexExtension haN hg hg'
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'
  have h4 := (h.clampTo hQ haN).comp_contDiff hQ h1 h2 (C := C)
    fun t ↦ hC _ (clampTo_mem haN t)
  have e (z : ℝ × E) := clampTo_mem haN (u z)
  simpa only [clampTo_of_mem (e _), h3 _ (e _)] using h4

/-- The function `H ∘ u` is in `L²(H¹)`. -/
theorem MemL2H1.comp_isConvexExtension (h : MemL2H1 T₀ T₁ Ω u Du)
    (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ≠ ⊤) (haN : a ≤ N)
    (hH : IsConvexExtension G g a N H) (hg : ContinuousOn g (Icc a N)) :
    MemL2H1 T₀ T₁ Ω (fun z ↦ H (u z)) (fun z ↦ g (Parabolic.clampTo a N (u z)) • Du z) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact h.comp_contDiff hQ hH.contDiff hH.hasDerivAt (C := C) fun t ↦ hC _ (clampTo_mem haN t)

/-- The tangent inequality for the affine extension of a convex function. -/
theorem IsConvexExtension.add_mul_sub_le (hH : IsConvexExtension G g a N H) (haN : a ≤ N)
    (hg : ∀ t ∈ Icc a N, HasDerivAt g (g' t) t) (hg'0 : ∀ t ∈ Icc a N, 0 ≤ g' t) (s t : ℝ) :
    H s + g (clampTo a N s) * (t - s) ≤ H t :=
  add_mul_sub_le_of_monotone hH.hasDerivAt (fun x y hxy ↦ monotoneOn_Icc_of_hasDerivAt hg hg'0
    (clampTo_mem haN x) (clampTo_mem haN y) (monotone_clampTo a N hxy)) s t

/-- The integrands of the tested equation are integrable. -/
private theorem integrable_tested {w v : ℝ × E → ℝ} {Dw : ℝ × E → E →L[ℝ] ℝ} {φ : ℝ × E → ℝ}
    (h : MemL2H1 T₀ T₁ Ω u Du) (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hw : MemL2H1 T₀ T₁ Ω w Dw) (hv : MemLp v 2 (volume.restrict (timeCylinder T₀ T₁ Ω)))
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    IntegrableOn (fun z ↦ (φ z • Dw z) (A z (gradOf (Du z)))) (timeCylinder T₀ T₁ Ω) ∧
    IntegrableOn (fun z ↦ (w z • spatialPart (fderiv ℝ φ z)) (A z (gradOf (Du z))))
      (timeCylinder T₀ T₁ Ω) ∧
    IntegrableOn (fun z ↦ Du z (b z) * (φ z * w z)) (timeCylinder T₀ T₁ Ω) ∧
    IntegrableOn (fun z ↦ fderiv ℝ φ z (1, 0) * v z) (timeCylinder T₀ T₁ Ω) := by
  have hφ' := memLp_of_contDiff_of_hasCompactSupport hφ hφc
  have b1 := (hφ' ⊤).1.restrict (timeCylinder T₀ T₁ Ω)
  have c1 := (ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2 b1 hw.memLp_deriv
  have c2 := (ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2 hw.memLp ((hφ' ⊤).2.2.restrict _)
  have c3 := (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 2 b1 hw.memLp
  exact ⟨integrable_clm_apply c1 (h.memLp_flux hA), integrable_clm_apply c2 (h.memLp_flux hA),
    (h.memLp_drift hA).integrable_mul c3, ((hφ' 2).2.1.restrict _).integrable_mul hv⟩

/-- **Convex functions of subsolutions**: let `G` be convex and nondecreasing on `[a, N]`, with
`G' = g` and `g' = G''`, and let `H` be its affine extension. If `u` is a subsolution, then `H ∘ u`
is a subsolution. -/
theorem IsWeakSubsolution.comp_convex (h : IsWeakSubsolution T₀ T₁ Ω A b 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ≠ ⊤) (haN : a ≤ N)
    (hH : IsConvexExtension G g a N H) (hg : ∀ t ∈ Icc a N, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc a N)) (hg0 : ∀ t ∈ Icc a N, 0 ≤ g t)
    (hg'0 : ∀ t ∈ Icc a N, 0 ≤ g' t) :
    IsWeakSubsolution T₀ T₁ Ω A b 0 0 (fun z ↦ H (u z))
      (fun z ↦ g (Parabolic.clampTo a N (u z)) • Du z) := by
  have hfin : IsFiniteMeasure (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    isFiniteMeasure_restrict.2 hQ
  have hgc : ContinuousOn g (Icc a N) := fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have hw := h.1.comp_clampTo hQ haN hg hg'
  have hv := h.1.comp_isConvexExtension hQ haN hH hgc
  set w : ℝ × E → ℝ := fun z ↦ g (Parabolic.clampTo a N (u z))
  set Dw : ℝ × E → E →L[ℝ] ℝ :=
    fun z ↦ g' (Parabolic.clampTo a N (u z)) • {z | a < u z ∧ u z ≤ N}.indicator Du z
  refine ⟨hv, fun φ hφ ↦ ?_⟩
  have h1 := integral_cutoff_convex_le (P := fun z ↦ Du z (b z))
    (R := fun z ↦ A z (gradOf (Du z))) h.1.memLp (h.1.memLp_drift hA) (h.1.memLp_flux hA)
    h.integral_tested_le hw.memLp hw.memLp_deriv hw.hasWeakLineDeriv
    (fun z ↦ hg0 _ (clampTo_mem haN _)) (fun z y ↦ hH.add_mul_sub_le haN hg hg'0 (u z) y)
    (memLp_one_iff_integrable.1 (hv.memLp.mono_exponent one_le_two)) φ.contDiff
    φ.hasCompactSupport φ.tsupport_subset hφ
  rw [dataForm_zero]
  obtain ⟨i0, i1, i2, i3⟩ := integrable_tested h.1 hA hw hv.memLp φ.contDiff φ.hasCompactSupport
  have h3 : 0 ≤ ∫ z in timeCylinder T₀ T₁ Ω, (φ z • Dw z) (A z (gradOf (Du z))) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hA.ae_mul_sq_le_apply] with z hz
    have h5 := (mul_nonneg hA.lam_pos.le (sq_nonneg _)).trans (hz (Du z))
    have h6 := hg'0 _ (clampTo_mem haN (u z))
    by_cases hz' : z ∈ {z | a < u z ∧ u z ≤ N}
    · simp only [Dw, indicator_of_mem hz', smul_apply, smul_eq_mul, Pi.zero_apply]
      exact mul_nonneg (hφ z) (mul_nonneg h6 h5)
    · simp [Dw, indicator_of_notMem hz']
  have h4 : weakForm (timeCylinder T₀ T₁ Ω) A b (fun z ↦ H (u z)) (fun z ↦ w z • Du z) φ =
      (∫ z in timeCylinder T₀ T₁ Ω, ((φ z • Dw z + w z • spatialPart (fderiv ℝ φ z))
        (A z (gradOf (Du z))) + Du z (b z) * (φ z * w z))) -
      (∫ z in timeCylinder T₀ T₁ Ω, fderiv ℝ φ z (1, 0) * H (u z)) -
      ∫ z in timeCylinder T₀ T₁ Ω, (φ z • Dw z) (A z (gradOf (Du z))) := by
    rw [weakForm, ← integral_sub ?_ i3, ← integral_sub ?_ i0]
    · refine integral_congr_ae (.of_forall fun z ↦ ?_)
      have h5 : gradOf (w z • Du z) = w z • gradOf (Du z) := map_smul _ _ _
      simp only [h5, map_smul, add_apply, smul_apply, smul_eq_mul, spatialPart_apply]
      rw [show ((0 : ℝ), w z • A z (gradOf (Du z))) = w z • ((0 : ℝ), A z (gradOf (Du z))) by
        simp, map_smul, smul_eq_mul]
      ring
    · exact ((i0.add i1).add i2).sub i3
    · exact (i0.add i1).add i2
  rw [h4]
  linarith

end EllipticRegularity.Parabolic
