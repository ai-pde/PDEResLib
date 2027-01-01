import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Gagliardo–Nirenberg–Sobolev inequality in the plane with explicit constants

Elementary proof of `‖u‖_{L²(ℝ²)} ≤ 2^{-1/2} ‖Du‖_{L¹(ℝ²)}` for `u ∈ C¹_c(ℝ²)`, the endpoint case
`p = 1`, `n = 2`, `1* = 2` of the Gagliardo–Nirenberg–Sobolev inequality with an explicit constant.
Here `ℝ² = EuclideanSpace ℝ (Fin 2)` with its volume, and `|Du(x)| = ‖fderiv ℝ u x‖` is the
Euclidean length of the gradient.

1. Along every line, `‖u x‖ ≤ ∫_ℝ ‖Du(x + t v) v‖ dt` for `u ∈ C¹_c(E; F)` and `v ≠ 0`, on any
   real normed space `E` (`PDEResLib.enorm_le_lintegral_fderiv_line`).
2. In the plane, `|u(s, t)| ≤ ∫ |∂₁u(σ, t)| dσ` and `|u(s, t)| ≤ ∫ |∂₂u(s, τ)| dτ`; multiplying and
   integrating (Tonelli), `∫ |u|² ≤ (∫ |∂₁u|) (∫ |∂₂u|)`
   (`PDEResLib.lintegral_enorm_sq_le_mul_lintegral_fderiv_single`,
   `PDEResLib.integral_sq_le_mul_integral_fderiv_single`).
3. `ab ≤ (a + b)²/4` and `|∂₁u| + |∂₂u| ≤ √2 |Du|`
   (`PDEResLib.abs_apply_single_zero_add_abs_apply_single_one_le`, from
   `PDEResLib.norm_sq_eq_sum_sq_apply`: `‖L‖² = ∑ᵢ L(bᵢ)²` in any orthonormal basis) give
   `∫ |u|² ≤ (∫ |Du|)²/2` (`PDEResLib.integral_sq_le_sq_integral_norm_fderiv_div_two`) and
   `(∫ |u|²)^{1/2} ≤ 2^{-1/2} ∫ |Du|` (`PDEResLib.rpow_integral_sq_le_inv_sqrt_two_mul`).
4. The weaker constant `1`: `PDEResLib.integral_abs_fderiv_apply_single_le_integral_norm_fderiv`,
   `PDEResLib.integral_sq_le_sq_integral_norm_fderiv`,
   `PDEResLib.rpow_integral_sq_le_integral_norm_fderiv`.

## Implementation notes

The inequality is not invariant under rescaling of the measure, so it is stated for the volume of
`EuclideanSpace ℝ (Fin 2)`; Tonelli is applied on `ℝ × ℝ` through the volume-preserving
coordinates `(s, t) ↦ (s, t)`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### The fundamental theorem of calculus along a line -/

/-- **The fundamental theorem of calculus along a line**: for `u ∈ C¹_c(E; F)` and a direction
`v ≠ 0`, `‖u x‖ ≤ ∫_ℝ ‖Du(x + t v) v‖ dt`. -/
theorem enorm_le_lintegral_fderiv_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) (x : E) {v : E} (hv : v ≠ 0) :
    ‖u x‖ₑ ≤ ∫⁻ t : ℝ, ‖fderiv ℝ u (x + t • v) v‖ₑ := by
  set g : ℝ → F := fun t ↦ u (x + t • v)
  have hl : ContDiff ℝ 1 fun t : ℝ ↦ x + t • v :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg : ContDiff ℝ 1 g := hu.comp hl
  have hemb : IsClosedEmbedding fun t : ℝ ↦ x + t • v :=
    (Homeomorph.addLeft x).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)
  have hgc : HasCompactSupport g := huc.comp_isClosedEmbedding hemb
  have hderiv : ∀ t, deriv g t = fderiv ℝ u (x + t • v) v := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact ((hu.differentiable one_ne_zero (x + t • v)).hasFDerivAt.comp_hasDerivAt t h1).deriv
  calc ‖u x‖ₑ = ‖g 0‖ₑ := by simp [g]
    _ ≤ ∫⁻ t in Iic 0, ‖deriv g t‖ₑ := HasCompactSupport.eNorm_le_lintegral_Ici_deriv hg hgc 0
    _ ≤ ∫⁻ t, ‖deriv g t‖ₑ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_congr fun t ↦ by rw [hderiv]

/-! ### Linear functionals in an orthonormal basis -/

/-- The norm of a linear functional in an orthonormal basis: `‖L‖² = ∑ᵢ L(bᵢ)²`. -/
theorem norm_sq_eq_sum_sq_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (L : E →L[ℝ] ℝ) : ‖L‖ ^ 2 = ∑ i, (L (b i)) ^ 2 := by
  rw [← (InnerProductSpace.toDual ℝ E).symm.norm_map L, ← b.sum_sq_inner_left]
  simp only [InnerProductSpace.toDual_symm_apply]

/-- In the plane, `|L e₁| + |L e₂| ≤ √2 ‖L‖` for a linear functional `L`. -/
theorem abs_apply_single_zero_add_abs_apply_single_one_le
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    |L (EuclideanSpace.single 0 1)| + |L (EuclideanSpace.single 1 1)| ≤ √2 * ‖L‖ := by
  have h := norm_sq_eq_sum_sq_apply (EuclideanSpace.basisFun (Fin 2) ℝ) L
  simp only [Fin.sum_univ_two, EuclideanSpace.basisFun_apply] at h
  set a := L (EuclideanSpace.single 0 1)
  set b := L (EuclideanSpace.single 1 1)
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

/-! ### The plane -/

section Plane

/-- The linear isometric coordinates `ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`, `(s, t) ↦ (s, t)`, as a
measurable equivalence. -/
private def planeEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

/-- `planeEquiv` pushes `volume` forward to `volume`. -/
private theorem measurePreserving_planeEquiv : MeasurePreserving planeEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm

/-- `planeEquiv (s, t) + σ • EuclideanSpace.single 0 1` equals `planeEquiv (σ + s, t)`. -/
private theorem planeEquiv_add_smul_zero (s t σ : ℝ) :
    planeEquiv (s, t) + σ • EuclideanSpace.single 0 1 = planeEquiv (σ + s, t) := by
  ext i; fin_cases i <;> simp [planeEquiv, add_comm]

/-- `planeEquiv (s, t) + τ • EuclideanSpace.single 1 1` equals `planeEquiv (s, τ + t)`. -/
private theorem planeEquiv_add_smul_one (s t τ : ℝ) :
    planeEquiv (s, t) + τ • EuclideanSpace.single 1 1 = planeEquiv (s, τ + t) := by
  ext i; fin_cases i <;> simp [planeEquiv, add_comm]

/-- **`∫ |u|² ≤ (∫ |∂₁u|) (∫ |∂₂u|)` in the plane** (Lebesgue-integral form), for
`u ∈ C¹_c(ℝ²; F)`: the fundamental theorem of calculus in each variable and Tonelli. -/
theorem lintegral_enorm_sq_le_mul_lintegral_fderiv_single {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : EuclideanSpace ℝ (Fin 2) → F} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 ≤ (∫⁻ x, ‖fderiv ℝ u x (EuclideanSpace.single 0 1)‖ₑ) *
      ∫⁻ x, ‖fderiv ℝ u x (EuclideanSpace.single 1 1)‖ₑ := by
  set T := planeEquiv
  have hT := measurePreserving_planeEquiv
  set e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  have he : ∀ i, e i ≠ 0 := fun i ↦ by simp [e]
  set g : Fin 2 → ℝ × ℝ → ℝ≥0∞ := fun i p ↦ ‖fderiv ℝ u (T p) (e i)‖ₑ
  have hgm : ∀ i, Measurable (g i) := fun i ↦
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).eNorm.measurable.comp
      T.measurable
  set A : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ σ, g 0 (σ, t)
  set B : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ τ, g 1 (s, τ)
  have hA : Measurable A := (hgm 0).lintegral_prod_left'
  have hB : Measurable B := (hgm 1).lintegral_prod_right'
  have hle0 : ∀ s t, ‖u (T (s, t))‖ₑ ≤ A t := fun s t ↦ by
    refine (enorm_le_lintegral_fderiv_line hu huc _ (he 0)).trans (le_of_eq ?_)
    simp only [A, g, e, planeEquiv_add_smul_zero, T]
    exact lintegral_add_right_eq_self (fun σ ↦ ‖fderiv ℝ u (planeEquiv (σ, t))
      (EuclideanSpace.single 0 1)‖ₑ) s
  have hle1 : ∀ s t, ‖u (T (s, t))‖ₑ ≤ B s := fun s t ↦ by
    refine (enorm_le_lintegral_fderiv_line hu huc _ (he 1)).trans (le_of_eq ?_)
    simp only [B, g, e, planeEquiv_add_smul_one, T]
    exact lintegral_add_right_eq_self (fun τ ↦ ‖fderiv ℝ u (planeEquiv (s, τ))
      (EuclideanSpace.single 1 1)‖ₑ) t
  calc ∫⁻ x, ‖u x‖ₑ ^ 2 = ∫⁻ p, ‖u (T p)‖ₑ ^ 2 :=
        (hT.lintegral_comp_emb T.measurableEmbedding _).symm
    _ ≤ ∫⁻ p : ℝ × ℝ, B p.1 * A p.2 := lintegral_mono fun p ↦ by
        rw [sq, mul_comm]; exact mul_le_mul' (hle1 p.1 p.2) (hle0 p.1 p.2)
    _ = (∫⁻ s, B s) * ∫⁻ t, A t := by
        exact lintegral_prod_mul hB.aemeasurable hA.aemeasurable
    _ = (∫⁻ p, g 1 p) * ∫⁻ p, g 0 p := by
        rw [Measure.volume_eq_prod, lintegral_prod _ (hgm 1).aemeasurable,
          lintegral_prod_symm _ (hgm 0).aemeasurable]
    _ = _ := by
        rw [hT.lintegral_comp_emb T.measurableEmbedding (fun x ↦ ‖fderiv ℝ u x (e 1)‖ₑ),
          hT.lintegral_comp_emb T.measurableEmbedding (fun x ↦ ‖fderiv ℝ u x (e 0)‖ₑ),
          mul_comm]

end Plane

section RealPlane

variable {u : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- If `u` is continuously differentiable and `u` has compact support, then `fun x ↦ |fderiv ℝ u
x v|` is integrable. -/
private theorem integrable_abs_fderiv_apply (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (v : EuclideanSpace ℝ (Fin 2)) : Integrable fun x ↦ |fderiv ℝ u x v| :=
  ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs
    |>.integrable_of_hasCompactSupport (huc.fderiv_apply ℝ v).abs

/-- If `u` is continuously differentiable and `u` has compact support, then `fun x ↦ ‖fderiv ℝ u
x‖` is integrable. -/
private theorem integrable_norm_fderiv (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) :
    Integrable fun x ↦ ‖fderiv ℝ u x‖ :=
  (hu.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport (huc.fderiv ℝ).norm

/-- **`∫ |u|² ≤ (∫ |∂₁u|) (∫ |∂₂u|)` in the plane** for `u ∈ C¹_c(ℝ²)`. -/
theorem integral_sq_le_mul_integral_fderiv_single (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    ∫ x, |u x| ^ 2 ≤ (∫ x, |fderiv ℝ u x (EuclideanSpace.single 0 1)|) *
      ∫ x, |fderiv ℝ u x (EuclideanSpace.single 1 1)| := by
  have hL := lintegral_enorm_sq_le_mul_lintegral_fderiv_single hu huc
  have hsq : Integrable fun x ↦ |u x| ^ 2 :=
    (hu.continuous.abs.pow 2).integrable_of_hasCompactSupport
      (huc.mono fun x hx h ↦ hx (by simp [h]))
  have e1 : ∫⁻ x, ‖u x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, |u x| ^ 2) := by
    simpa using (ofReal_integral_norm_eq_lintegral_eNorm hsq).symm
  have e2 : ∀ v, ∫⁻ x, ‖fderiv ℝ u x v‖ₑ = ENNReal.ofReal (∫ x, |fderiv ℝ u x v|) := fun v ↦ by
    simpa using
      (ofReal_integral_norm_eq_lintegral_eNorm (integrable_abs_fderiv_apply hu huc v)).symm
  rwa [e1, e2, e2, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hL

/-- **The Gagliardo–Nirenberg–Sobolev inequality in the plane, squared form**:
`∫ |u|² ≤ (∫ |Du|)² / 2` for `u ∈ C¹_c(ℝ²)`. -/
theorem integral_sq_le_sq_integral_norm_fderiv_div_two (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    ∫ x, |u x| ^ 2 ≤ (∫ x, ‖fderiv ℝ u x‖) ^ 2 / 2 := by
  set I₀ := ∫ x, |fderiv ℝ u x (EuclideanSpace.single 0 1)|
  set I₁ := ∫ x, |fderiv ℝ u x (EuclideanSpace.single 1 1)|
  set D := ∫ x, ‖fderiv ℝ u x‖
  have hsum : I₀ + I₁ ≤ √2 * D := by
    rw [← integral_add (integrable_abs_fderiv_apply hu huc _)
      (integrable_abs_fderiv_apply hu huc _), ← integral_const_mul]
    exact integral_mono ((integrable_abs_fderiv_apply hu huc _).add
      (integrable_abs_fderiv_apply hu huc _)) ((integrable_norm_fderiv hu huc).const_mul _)
      fun x ↦ abs_apply_single_zero_add_abs_apply_single_one_le (fderiv ℝ u x)
  have h := pow_le_pow_left₀ (by positivity) hsum 2
  rw [mul_pow, Real.sq_sqrt zero_le_two] at h
  linarith [integral_sq_le_mul_integral_fderiv_single hu huc, four_mul_le_sq_add I₀ I₁]

/-- **The Gagliardo–Nirenberg–Sobolev inequality in the plane** (`p = 1`, `1* = 2`) with the
explicit constant `2^{-1/2}`: `(∫_{ℝ²} |u|²)^{1/2} ≤ 2^{-1/2} ∫_{ℝ²} |Du|` for `u ∈ C¹_c(ℝ²)`. -/
theorem rpow_integral_sq_le_inv_sqrt_two_mul (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    (∫ x, |u x| ^ 2) ^ ((1 : ℝ) / 2) ≤ (√2)⁻¹ * ∫ x, ‖fderiv ℝ u x‖ := by
  have hD : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ := integral_nonneg fun x ↦ norm_nonneg _
  rw [← Real.sqrt_eq_rpow]
  calc √(∫ x, |u x| ^ 2) ≤ √((∫ x, ‖fderiv ℝ u x‖) ^ 2 / 2) :=
        Real.sqrt_le_sqrt (integral_sq_le_sq_integral_norm_fderiv_div_two hu huc)
    _ = (√2)⁻¹ * ∫ x, ‖fderiv ℝ u x‖ := by
        rw [Real.sqrt_div' _ (by norm_num), Real.sqrt_sq hD, div_eq_inv_mul]

/-- `∫ |∂ᵢu| ≤ ∫ |Du|` for `u ∈ C¹_c(ℝ²)`. -/
theorem integral_abs_fderiv_apply_single_le_integral_norm_fderiv (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) (i : Fin 2) :
    ∫ x, |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ ∫ x, ‖fderiv ℝ u x‖ :=
  integral_mono (integrable_abs_fderiv_apply hu huc _) (integrable_norm_fderiv hu huc) fun x ↦ by
    simpa using ((fderiv ℝ u x).le_opNorm _).trans (by simp)

/-- **GNS in the plane with constant `1`, squared form**: `∫ |u|² ≤ (∫ |Du|)²`. -/
theorem integral_sq_le_sq_integral_norm_fderiv (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    ∫ x, |u x| ^ 2 ≤ (∫ x, ‖fderiv ℝ u x‖) ^ 2 :=
  (integral_sq_le_sq_integral_norm_fderiv_div_two hu huc).trans (half_le_self (sq_nonneg _))

/-- **GNS in the plane with constant `1`**: `(∫_{ℝ²} |u|²)^{1/2} ≤ ∫_{ℝ²} |Du|`. -/
theorem rpow_integral_sq_le_integral_norm_fderiv (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    (∫ x, |u x| ^ 2) ^ ((1 : ℝ) / 2) ≤ ∫ x, ‖fderiv ℝ u x‖ :=
  (rpow_integral_sq_le_inv_sqrt_two_mul hu huc).trans <| mul_le_of_le_one_left (by positivity)
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))

end RealPlane

end PDEResLib
