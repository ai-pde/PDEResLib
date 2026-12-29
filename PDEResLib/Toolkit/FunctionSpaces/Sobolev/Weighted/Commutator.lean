import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Commutator estimates with coefficients of bounded derivatives

Let `a : E → F₁` and `V : E → F₂` be `C^j` and `B : F₁ →L[ℝ] F₂ →L[ℝ] G` a continuous bilinear
map. If the derivatives of `a` of orders `1, …, j` are bounded by `C` (`a` itself may grow, for
example linearly), then the commutator of `D^j` with multiplication by `a`,

  `D^j (B (a ·) (V ·)) x - B (a x) ∘ D^j V x`,

involves only derivatives of `V` of order `< j`:

  `‖D^j (B (a ·) (V ·)) x - B (a x) ∘ D^j V x‖ ≤ ‖B‖ 2^j C Σ_{r < j} ‖D^r V x‖`.

Squaring and integrating against any measure `ν` (for instance a weighted measure `w dx`) gives
`∫ ‖[D^j, a] V‖² dν ≤ (‖B‖ 2^j C)² j Σ_{r < j} ∫ ‖D^r V‖² dν`. These are the estimates behind
`H^k` energy estimates for first-order systems with growing coefficients. Everything is
basis-free; derivatives are measured in the operator norm.

## Main results

* `PDEResLib.norm_iteratedFDeriv_bilinear_sub_le`: the pointwise commutator estimate for a
  bilinear map `B`; `PDEResLib.norm_iteratedFDeriv_clm_apply_sub_le`: the case `B (A, v) = A v`
  of an operator-valued coefficient `a : E → F →L[ℝ] G`.
* `PDEResLib.lintegral_norm_iteratedFDeriv_bilinear_sub_sq_le`: the integrated estimate, for
  any measure, with lower integrals (no integrability assumption);
  `PDEResLib.lintegral_norm_iteratedFDeriv_clm_apply_sub_sq_le`: the operator-valued case.

## Implementation notes

At a fixed point `x`, `B (a y) (V y) = B (a y - a x) (V y) + B (a x) (V y)`. The second term
contributes exactly `B (a x) ∘ D^j V x`, and the bilinear Leibniz bound
`ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear` applied to the first term has no term
with `a - a x` undifferentiated, since it vanishes at `x`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F₁ F₂ G : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The pointwise commutator estimate**: if `a` and `V` are `C^j` and `‖D^i a x‖ ≤ C` for
`1 ≤ i ≤ j`, then
`‖D^j (B (a ·) (V ·)) x - B (a x) ∘ D^j V x‖ ≤ ‖B‖ 2^j C Σ_{r < j} ‖D^r V x‖`. -/
theorem norm_iteratedFDeriv_bilinear_sub_le (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {a : E → F₁}
    {V : E → F₂} {j : ℕ} (ha : ContDiff ℝ j a) (hV : ContDiff ℝ j V) {C : ℝ} {x : E}
    (hC : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i a x‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun y ↦ B (a y) (V y)) x -
        (B (a x)).compContinuousMultilinearMap (iteratedFDeriv ℝ j V x)‖ ≤
      ‖B‖ * (2 ^ j * C) * ∑ r ∈ Finset.range j, ‖iteratedFDeriv ℝ r V x‖ := by
  have hb : ContDiff ℝ j (fun y ↦ B (a y - a x) (V y)) :=
    B.isBoundedBilinearMap.contDiff.comp ((ha.sub contDiff_const).prodMk hV)
  have hsplit : (fun y ↦ B (a y) (V y)) =
      (fun y ↦ B (a y - a x) (V y)) + (B (a x)) ∘ V := by
    funext y; simp
  rw [hsplit, iteratedFDeriv_add_apply hb.contDiffAt ((B (a x)).contDiff.comp hV).contDiffAt,
    (B (a x)).iteratedFDeriv_comp_left hV.contDiffAt le_rfl, add_sub_cancel_right]
  refine (B.norm_iteratedFDeriv_le_of_bilinear (ha.sub contDiff_const) hV x le_rfl).trans ?_
  rw [mul_assoc]
  gcongr ‖B‖ * ?_
  rw [Finset.sum_range_succ']
  conv_rhs => rw [← Finset.sum_range_reflect, Finset.mul_sum]
  simp only [norm_iteratedFDeriv_zero, sub_self, norm_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hD : iteratedFDeriv ℝ (i + 1) (fun y ↦ a y - a x) x = iteratedFDeriv ℝ (i + 1) a x := by
    rw [fun_iteratedFDeriv_sub_apply (ha.contDiffAt.of_le (by exact_mod_cast hi))
      contDiff_const.contDiffAt, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
  rw [hD, show j - (i + 1) = j - 1 - i by omega]
  have h2 : (j.choose (i + 1) : ℝ) ≤ 2 ^ j := mod_cast Nat.choose_le_two_pow j (i + 1)
  gcongr
  exact hC (i + 1) (by omega) (by omega)

/-- **The pointwise commutator estimate for an operator-valued coefficient**
`a : E → F →L[ℝ] G`: `‖D^j (a · (V ·)) x - a x ∘ D^j V x‖ ≤ 2^j C Σ_{r < j} ‖D^r V x‖` when
`‖D^i a x‖ ≤ C` for `1 ≤ i ≤ j`. -/
theorem norm_iteratedFDeriv_clm_apply_sub_le {a : E → F₂ →L[ℝ] G} {V : E → F₂} {j : ℕ}
    (ha : ContDiff ℝ j a) (hV : ContDiff ℝ j V) {C : ℝ} {x : E}
    (hC : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i a x‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun y ↦ a y (V y)) x -
        (a x).compContinuousMultilinearMap (iteratedFDeriv ℝ j V x)‖ ≤
      2 ^ j * C * ∑ r ∈ Finset.range j, ‖iteratedFDeriv ℝ r V x‖ := by
  have h := norm_iteratedFDeriv_bilinear_sub_le (ContinuousLinearMap.id ℝ (F₂ →L[ℝ] G)) ha hV hC
  simp only [ContinuousLinearMap.id_apply] at h
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 le_rfl hj)
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ContinuousLinearMap.norm_id_le

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **The integrated commutator estimate**: if `a` and `V` are `C^j` and `‖D^i a‖ ≤ C`
everywhere for `1 ≤ i ≤ j`, then for every measure `ν` (for instance `w dx`)
`∫⁻ ‖D^j (B (a ·) (V ·)) - B a ∘ D^j V‖² dν ≤ (‖B‖ 2^j C)² j Σ_{r < j} ∫⁻ ‖D^r V‖² dν`. -/
theorem lintegral_norm_iteratedFDeriv_bilinear_sub_sq_le (B : F₁ →L[ℝ] F₂ →L[ℝ] G)
    {a : E → F₁} {V : E → F₂} {j : ℕ} (ha : ContDiff ℝ j a) (hV : ContDiff ℝ j V) {C : ℝ}
    (hC : ∀ i, 1 ≤ i → i ≤ j → ∀ x, ‖iteratedFDeriv ℝ i a x‖ ≤ C) (ν : Measure E) :
    ∫⁻ x, ‖iteratedFDeriv ℝ j (fun y ↦ B (a y) (V y)) x -
        (B (a x)).compContinuousMultilinearMap (iteratedFDeriv ℝ j V x)‖ₑ ^ 2 ∂ν ≤
      ENNReal.ofReal ((‖B‖ * (2 ^ j * C)) ^ 2 * j) *
        ∑ r ∈ Finset.range j, ∫⁻ x, ‖iteratedFDeriv ℝ r V x‖ₑ ^ 2 ∂ν := by
  have hmeas : ∀ r ∈ Finset.range j,
      Measurable fun x ↦ ‖iteratedFDeriv ℝ r V x‖ₑ ^ 2 := fun r hr ↦
    (hV.continuous_iteratedFDeriv
      (by exact_mod_cast (Finset.mem_range.1 hr).le)).eNorm.measurable.pow_const 2
  rw [← lintegral_finsetSum _ hmeas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  have h := norm_iteratedFDeriv_bilinear_sub_le B ha hV (x := x) fun i hi1 hij ↦ hC i hi1 hij x
  have hreal : ‖iteratedFDeriv ℝ j (fun y ↦ B (a y) (V y)) x -
        (B (a x)).compContinuousMultilinearMap (iteratedFDeriv ℝ j V x)‖ ^ 2 ≤
      (‖B‖ * (2 ^ j * C)) ^ 2 * j *
        ∑ r ∈ Finset.range j, ‖iteratedFDeriv ℝ r V x‖ ^ 2 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, norm_le_zero_iff,
        CharP.cast_eq_zero, sq_nonpos_iff, norm_eq_zero] at h ⊢; exact h
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 le_rfl hj x)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    rw [mul_pow, mul_assoc]
    gcongr
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range j)
  calc ‖iteratedFDeriv ℝ j (fun y ↦ B (a y) (V y)) x -
        (B (a x)).compContinuousMultilinearMap (iteratedFDeriv ℝ j V x)‖ₑ ^ 2
      = ENNReal.ofReal (‖iteratedFDeriv ℝ j (fun y ↦ B (a y) (V y)) x -
        (B (a x)).compContinuousMultilinearMap (iteratedFDeriv ℝ j V x)‖ ^ 2) := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal ((‖B‖ * (2 ^ j * C)) ^ 2 * j *
        ∑ r ∈ Finset.range j, ‖iteratedFDeriv ℝ r V x‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The integrated commutator estimate for an operator-valued coefficient**
`a : E → F →L[ℝ] G` with `‖D^i a‖ ≤ C` for `1 ≤ i ≤ j`: for every measure `ν`,
`∫⁻ ‖D^j (a · (V ·)) - a ∘ D^j V‖² dν ≤ (2^j C)² j Σ_{r < j} ∫⁻ ‖D^r V‖² dν`. -/
theorem lintegral_norm_iteratedFDeriv_clm_apply_sub_sq_le {a : E → F₂ →L[ℝ] G} {V : E → F₂}
    {j : ℕ} (ha : ContDiff ℝ j a) (hV : ContDiff ℝ j V) {C : ℝ}
    (hC : ∀ i, 1 ≤ i → i ≤ j → ∀ x, ‖iteratedFDeriv ℝ i a x‖ ≤ C) (ν : Measure E) :
    ∫⁻ x, ‖iteratedFDeriv ℝ j (fun y ↦ a y (V y)) x -
        (a x).compContinuousMultilinearMap (iteratedFDeriv ℝ j V x)‖ₑ ^ 2 ∂ν ≤
      ENNReal.ofReal ((2 ^ j * C) ^ 2 * j) *
        ∑ r ∈ Finset.range j, ∫⁻ x, ‖iteratedFDeriv ℝ r V x‖ₑ ^ 2 ∂ν := by
  have h := lintegral_norm_iteratedFDeriv_bilinear_sub_sq_le
    (ContinuousLinearMap.id ℝ (F₂ →L[ℝ] G)) ha hV hC ν
  simp only [ContinuousLinearMap.id_apply] at h
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 le_rfl hj 0)
  have h1 : ‖ContinuousLinearMap.id ℝ (F₂ →L[ℝ] G)‖ * (2 ^ j * C) ≤ 2 ^ j * C :=
    mul_le_of_le_one_left (by positivity) ContinuousLinearMap.norm_id_le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) (Nat.cast_nonneg j)

end PDEResLib
