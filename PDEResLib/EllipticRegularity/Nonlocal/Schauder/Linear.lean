import PDEResLib.EllipticRegularity.Nonlocal.Schauder.DifferenceDecay

/-!
# The Schauder estimate for linear nonlocal equations
 Solutions of `∫ (u(x + y) + u(x − y) − 2 u(x)) K(x, y) dy = f(x)` in `B_1` with `f` Hölder
continuous, for kernels comparable to `(2 − σ) |y|^{−d−σ}` which are Hölder continuous in `x`, with
no regularity in `y`. If `u` is Hölder continuous on `ℝᵈ` with the exponent `α`, then `u` is of
class `C^{σ+α}` inside, in the sense of differences of order three. The global Hölder continuity of
`u` cannot be dropped for kernels which are rough in `y`.

Solutions are functions for which the integrals converge absolutely at every point; no
differentiability is assumed.

## Main results

* `IsHolderKernel`: the class of kernels.
* `isNonlocalPucci_fwdDiff_iter`: the differences of solutions satisfy extremal inequalities.
* `exists_abs_fwdDiff_three_le_of_secondDiff_bound`: the estimate in terms of a bound for
  `(2 − σ) ∫ |δ(u, x, y)| |y|^{−d−σ} dy`, which is not needed for kernels independent of `x`.

## References

* H. Dong, D. Kim, *Schauder estimates for a class of non-local elliptic equations*, Discrete
  Contin. Dyn. Syst. 33 (2013).
-/

open MeasureTheory Metric Set PDEResLib Finset
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam H α : ℝ} {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- **Kernels of linear nonlocal operators of order `σ`** on `Ω`: comparable to
`(2 − σ) |y|^{−d−σ}`, and Hölder continuous in `x` with the constant `H`. There is no regularity in
the variable `y`. -/
structure IsHolderKernel (σ lam Lam H α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Measurability in the jump. -/
  measurable : ∀ x ∈ Ω, Measurable (K x)
  /-- The lower bound. -/
  lower : ∀ x ∈ Ω, ∀ y, (2 - σ) * lam * nlKernel d σ y ≤ K x y
  /-- The upper bound. -/
  upper : ∀ x ∈ Ω, ∀ y, K x y ≤ (2 - σ) * Lam * nlKernel d σ y
  /-- Hölder continuity in the position. -/
  holder : ∀ x ∈ Ω, ∀ x' ∈ Ω, ∀ y,
    |K x y - K x' y| ≤ (2 - σ) * (H * ‖x - x'‖ ^ α) * nlKernel d σ y

/-- **Solutions** of the linear equation `∫ δ(u, x, y) K(x, y) dy = f(x)` in `Ω` in the pointwise
sense: the integrals converge absolutely. -/
structure IsPointwiseNonlocalSol (σ : ℝ) (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
    ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Absolute convergence. -/
  integrable : ∀ x ∈ Ω, Integrable fun y ↦ secondDiff u x y * nlKernel d σ y
  /-- The equation. -/
  eq : ∀ x ∈ Ω, linearNonlocal K u x = f x

/-- The size `(2 − σ) ∫ |δ(u, x, y)| |y|^{−d−σ} dy` of the second differences at a point. -/
def secondDiffSize (σ : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  (2 - σ) * ∫ y, |secondDiff u x y| * nlKernel d σ y

/-- The size of the second differences is nonnegative. -/
theorem secondDiffSize_nonneg (hσ : σ ≤ 2) (u : E → ℝ) (x : E) : 0 ≤ secondDiffSize σ u x :=
  mul_nonneg (by linarith)
    (integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (nlKernel_nonneg σ y))

/-- The coefficients of the difference of order `m` have the sum `2^m` of absolute values. -/
theorem abs_sum_choose_smul_le (m : ℕ) {a : ℕ → ℝ} {B : ℝ} (ha : ∀ k ≤ m, |a k| ≤ B) :
    |∑ k ∈ range (m + 1), ((-1 : ℤ) ^ (m - k) * m.choose k) • a k| ≤ 2 ^ m * B := by
  calc _ ≤ ∑ k ∈ range (m + 1), |((-1 : ℤ) ^ (m - k) * m.choose k) • a k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (m + 1), (m.choose k : ℝ) * B := by
        refine sum_le_sum fun k hk ↦ ?_
        rw [zsmul_eq_mul, abs_mul]
        push_cast
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (ha k (Nat.lt_succ_iff.1 (mem_range.1 hk)))
          (Nat.cast_nonneg _)
    _ = 2 ^ m * B := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose m

/-- Second differences commute with finite differences. -/
theorem secondDiff_fwdDiff_iter (u : E → ℝ) (h x y : E) (m : ℕ) :
    secondDiff (Δ_[h]^[m] u) x y =
      ∑ k ∈ range (m + 1), ((-1 : ℤ) ^ (m - k) * m.choose k) • secondDiff u (x + k • h) y := by
  simp only [secondDiff, fwdDiff_iter_eq_sum_shift, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [add_right_comm x y, ← sub_add_eq_add_sub x y]
  simp only [zsmul_eq_mul]
  ring

/-- **The equation for the differences**, with the kernel frozen at `x`: the difference of order `m`
of a solution satisfies the equation with a right-hand side bounded by
`2^m (F + H S) (m ‖h‖)^α`. -/
theorem IsPointwiseNonlocalSol.abs_integral_fwdDiff_le (hσ : σ ≤ 2) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hK : IsHolderKernel σ lam Lam H α Ω K) (hKi : ∀ x ∈ Ω, ∀ x' ∈ Ω,
      Integrable fun y ↦ secondDiff u x y * K x' y)
    (hu : IsPointwiseNonlocalSol σ K f Ω u) {F S : ℝ}
    (hf : ∀ x ∈ Ω, ∀ x' ∈ Ω, |f x - f x'| ≤ F * ‖x - x'‖ ^ α)
    (hS : H ≠ 0 → ∀ x ∈ Ω, secondDiffSize σ u x ≤ S) (hF : 0 ≤ F) {m : ℕ} (hm : m ≠ 0)
    {h x : E} (hx : ∀ k ≤ m, x + k • h ∈ Ω) :
    |∫ y, secondDiff (Δ_[h]^[m] u) x y * K x y| ≤ 2 ^ m * ((F + H * S) * (m * ‖h‖) ^ α) := by
  have hx0 : x ∈ Ω := by simpa using hx 0 (Nat.zero_le _)
  have hdist : ∀ k ≤ m, ‖x + k • h - x‖ ^ α ≤ (m * ‖h‖) ^ α := fun k hk ↦ by
    rw [add_sub_cancel_left]
    refine Real.rpow_le_rpow (norm_nonneg _) ((norm_nsmul_le).trans ?_) hα
    gcongr
  -- the equation at the points `x + k h`, with the kernel at `x`
  have e1 : ∫ y, secondDiff (Δ_[h]^[m] u) x y * K x y =
      ∑ k ∈ range (m + 1), ((-1 : ℤ) ^ (m - k) * m.choose k) •
        (f (x + k • h) - f x + ∫ y, secondDiff u (x + k • h) y * (K x y - K (x + k • h) y)) := by
    have a1 : ∀ k ∈ range (m + 1), Integrable fun y ↦ ((-1 : ℤ) ^ (m - k) * m.choose k) •
        (secondDiff u (x + k • h) y * K x y) := fun k hk ↦ by
      simp only [zsmul_eq_mul]
      exact (hKi _ (hx k (Nat.lt_succ_iff.1 (mem_range.1 hk))) x hx0).const_mul _
    have a2 : ∀ y, secondDiff (Δ_[h]^[m] u) x y * K x y =
        ∑ k ∈ range (m + 1), ((-1 : ℤ) ^ (m - k) * m.choose k) •
          (secondDiff u (x + k • h) y * K x y) := fun y ↦ by
      rw [secondDiff_fwdDiff_iter, sum_mul]
      exact sum_congr rfl fun k _ ↦ smul_mul_assoc _ _ _
    simp only [a2]
    rw [integral_finsetSum _ a1]
    have a3 : ∑ k ∈ range (m + 1), ((-1 : ℤ) ^ (m - k) * m.choose k) • f x = 0 := by
      have b1 : Δ_[h]^[m] (fun _ : E ↦ f x) x = 0 := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        rw [Nat.succ_eq_add_one, Function.iterate_succ_apply, fwdDiff_const]
        exact (abs_nonpos_iff.1 ((abs_fwdDiff_iter_le h n (B := 0) (by simp)).trans (by simp)))
      rwa [fwdDiff_iter_eq_sum_shift] at b1
    rw [← sub_zero (∑ k ∈ range (m + 1), _), ← a3, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := hx k (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have a4 : ∫ y, secondDiff u (x + k • h) y * (K x y - K (x + k • h) y) =
        (∫ y, secondDiff u (x + k • h) y * K x y) - f (x + k • h) := by
      simp only [mul_sub]
      rw [integral_sub (hKi _ hk' x hx0) (hKi _ hk' _ hk'), ← hu.eq _ hk', linearNonlocal]
    rw [a4]
    simp only [zsmul_eq_mul]
    rw [integral_const_mul]
    ring
  rw [e1]
  refine abs_sum_choose_smul_le m fun k hk ↦ ?_
  have hk' := hx k hk
  have b1 : |f (x + k • h) - f x| ≤ F * (m * ‖h‖) ^ α :=
    (hf _ hk' x hx0).trans (mul_le_mul_of_nonneg_left (hdist k hk) hF)
  have b2 : |∫ y, secondDiff u (x + k • h) y * (K x y - K (x + k • h) y)| ≤
      H * (m * ‖h‖) ^ α * S := by
    calc _ ≤ ∫ y, (H * (m * ‖h‖) ^ α) * ((2 - σ) *
          (|secondDiff u (x + k • h) y| * nlKernel d σ y)) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le ((((hu.integrable _ hk').norm.congr (.of_forall fun y ↦
            by simp [abs_of_nonneg (nlKernel_nonneg (d := d) σ y)])).const_mul _).const_mul _)
            (.of_forall fun y ↦ ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have c1 := hK.holder x hx0 _ hk' y
          have c2 : (2 - σ) * (H * ‖x - (x + k • h)‖ ^ α) * nlKernel d σ y ≤
              (2 - σ) * (H * (m * ‖h‖) ^ α) * nlKernel d σ y := by
            have := hdist k hk
            rw [norm_sub_rev] at this
            have h2 : 0 ≤ 2 - σ := by linarith
            have := nlKernel_nonneg (d := d) σ y
            gcongr
          calc _ ≤ |secondDiff u (x + k • h) y| * ((2 - σ) * (H * (m * ‖h‖) ^ α) *
                nlKernel d σ y) := mul_le_mul_of_nonneg_left (c1.trans c2) (abs_nonneg _)
            _ = _ := by ring
      _ = H * (m * ‖h‖) ^ α * secondDiffSize σ u (x + k • h) := by
          rw [integral_const_mul, integral_const_mul, secondDiffSize]
      _ ≤ _ := by
          rcases eq_or_ne H 0 with rfl | hH0
          · simp
          · gcongr
            exact hS hH0 _ hk'
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ F * (m * ‖h‖) ^ α + H * (m * ‖h‖) ^ α * S := add_le_add b1 b2
    _ = _ := by ring

/-- The kernels are nonnegative. -/
theorem IsHolderKernel.nonneg (hσ : σ ≤ 2) (hl : 0 ≤ lam) (hK : IsHolderKernel σ lam Lam H α Ω K)
    {x : E} (hx : x ∈ Ω) (y : E) : 0 ≤ K x y :=
  (mul_nonneg (mul_nonneg (by linarith) hl) (nlKernel_nonneg σ y)).trans (hK.lower x hx y)

/-- **The differences of solutions satisfy the extremal inequalities**, with right-hand side
`2^m (F + H S) (m ‖h‖)^α`. -/
theorem IsPointwiseNonlocalSol.isNonlocalPucci_fwdDiff_iter (hd : 0 < d) (hσ0 : 0 < σ)
    (hσ : σ < 2) (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hK : IsHolderKernel σ lam Lam H α Ω K) (hum : AEStronglyMeasurable u volume)
    (huc : ContinuousOn u Ω) (hu : IsPointwiseNonlocalSol σ K f Ω u) {F S G : ℝ}
    (hf : ∀ x ∈ Ω, ∀ x' ∈ Ω, |f x - f x'| ≤ F * ‖x - x'‖ ^ α)
    (hS : H ≠ 0 → ∀ x ∈ Ω, secondDiffSize σ u x ≤ S) (hF : 0 ≤ F) {m : ℕ} (hm : m ≠ 0)
    {h : E} {Ω' : Set E} (hΩ : ∀ x ∈ Ω', ∀ k ≤ m, x + k • h ∈ Ω)
    (hG : ∀ x, |Δ_[h]^[m] u x| ≤ G) :
    IsNonlocalPucciSub σ lam Lam (fun _ ↦ -(2 ^ m * ((F + H * S) * (m * ‖h‖) ^ α))) Ω'
        (Δ_[h]^[m] u) ∧
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ 2 ^ m * ((F + H * S) * (m * ‖h‖) ^ α)) Ω'
        (Δ_[h]^[m] u) := by
  set w := Δ_[h]^[m] u with hw
  have hwe : w = fun x ↦ ∑ k ∈ range (m + 1), ((-1 : ℤ) ^ (m - k) * m.choose k) • u (x + k • h) :=
    funext fun x ↦ fwdDiff_iter_eq_sum_shift h u m x
  have hwm : AEStronglyMeasurable w volume := by
    rw [hwe]
    refine aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    simp only [zsmul_eq_mul]
    exact (hum.comp_measurePreserving (measurePreserving_add_right volume (k • h))).const_mul _
  have hwc : ContinuousOn w Ω' := by
    rw [hwe]
    refine continuousOn_finsetSum _ fun k hk ↦ ?_
    simp only [zsmul_eq_mul]
    exact continuousOn_const.mul (huc.comp (by fun_prop) fun x hx ↦
      hΩ x hx k (Nat.lt_succ_iff.1 (mem_range.1 hk)))
  have hKi : ∀ x ∈ Ω, ∀ x' ∈ Ω, Integrable fun y ↦ secondDiff u x y * K x' y := fun x hx x' hx' ↦
    integrable_mul_of_abs_le_kernel (hu.integrable x hx) (aestronglyMeasurable_secondDiff hum x)
      (hK.measurable x' hx') fun y ↦ by
        rw [abs_of_nonneg (hK.nonneg hσ.le hl hx' y)]
        exact hK.upper x' hx' y
  have hwi : ∀ x ∈ Ω', Integrable fun y ↦ secondDiff w x y * nlKernel d σ y := fun x hx ↦ by
    have e : (fun y ↦ secondDiff w x y * nlKernel d σ y) = fun y ↦ ∑ k ∈ range (m + 1),
        (((-1 : ℤ) ^ (m - k) * m.choose k : ℤ) : ℝ) *
          (secondDiff u (x + k • h) y * nlKernel d σ y) := by
      funext y
      rw [hw, secondDiff_fwdDiff_iter, sum_mul]
      exact sum_congr rfl fun k _ ↦ by rw [zsmul_eq_mul, mul_assoc]
    rw [e]
    exact integrable_finsetSum _ fun k hk ↦
      (hu.integrable _ (hΩ x hx k (Nat.lt_succ_iff.1 (mem_range.1 hk)))).const_mul _
  have hwB : IntegrableWeighted σ w := integrableWeighted_of_abs_le hσ0 hwm hG
  have key : ∀ x ∈ Ω', |∫ y, secondDiff w x y * K x y| ≤
      2 ^ m * ((F + H * S) * (m * ‖h‖) ^ α) := fun x hx ↦
    hu.abs_integral_fwdDiff_le hσ.le hα hH hK hKi hf hS hF hm (hΩ x hx)
  have hwK : ∀ x ∈ Ω', Integrable fun y ↦ secondDiff w x y * K x y := fun x hx ↦ by
    have hx0 : x ∈ Ω := by simpa using hΩ x hx 0 (Nat.zero_le _)
    exact integrable_mul_of_abs_le_kernel (hwi x hx) (aestronglyMeasurable_secondDiff hwm x)
      (hK.measurable x hx0) fun y ↦ by
        rw [abs_of_nonneg (hK.nonneg hσ.le hl hx0 y)]
        exact hK.upper x hx0 y
  refine ⟨isNonlocalPucciSub_of_integrable hd hσ0 hσ hl hlL hwB hwc hwi fun x hx ↦ ?_,
    isNonlocalPucciSuper_of_integrable hd hσ0 hσ hl hlL hwB hwc hwi fun x hx ↦ ?_⟩
  · have hx0 : x ∈ Ω := by simpa using hΩ x hx 0 (Nat.zero_le _)
    rw [nonlocalPucciPlus_eq]
    exact (abs_le.1 (key x hx)).1.trans (integral_mul_le_pucciPlusFn hl hlL (hwi x hx)
      (aestronglyMeasurable_secondDiff hwm x) (hwK x hx) (hK.lower x hx0) (hK.upper x hx0))
  · have hx0 : x ∈ Ω := by simpa using hΩ x hx 0 (Nat.zero_le _)
    have h1 := integral_mul_le_pucciPlusFn (σ := σ) hl hlL (g := fun y ↦ -secondDiff w x y)
      (by simpa only [neg_mul] using (hwi x hx).fun_neg) (aestronglyMeasurable_secondDiff hwm x).neg
      (by simpa only [neg_mul] using (hwK x hx).fun_neg) (hK.lower x hx0) (hK.upper x hx0)
    simp only [neg_mul, integral_neg, pucciPlusFn_neg] at h1
    rw [nonlocalPucciMinus_eq]
    linarith [(abs_le.1 (key x hx)).2]

/-- **The Schauder estimate in terms of the size of the second differences.** Let `u` be a solution
in `B_1` with `|u(x) − u(y)| ≤ A |x − y|^α` on `ℝᵈ`, `0 ≤ α ≤ α₀ < 1`, and `f` Hölder continuous
with the constant `F`. If `(2 − σ) ∫ |δ(u, x, y)| |y|^{−d−σ} dy ≤ S` in `B_1`, then `|Δ_h³ u| ≤ C (A
+ F + H S) ‖h‖^{σ+α}` in `B_{1/2}`. For kernels independent of `x`, `H = 0`, and `S` does not enter.
The constant is uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_abs_fwdDiff_three_le_of_secondDiff_bound (hd : 0 < d) {σ₀ α₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) (hα₀ : α₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (α H A F S : ℝ) (K : E → E → ℝ) (f u : E → ℝ),
      0 ≤ α → α ≤ α₀ → 0 ≤ H → 0 ≤ A → 0 ≤ F → 0 ≤ S →
      IsHolderKernel σ lam Lam H α (ball 0 1) K → AEStronglyMeasurable u volume →
      ContinuousOn u (ball 0 1) → IsPointwiseNonlocalSol σ K f (ball 0 1) u →
      (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |f x - f y| ≤ F * ‖x - y‖ ^ α) →
      (H ≠ 0 → ∀ x ∈ ball (0 : E) 1, secondDiffSize σ u x ≤ S) →
      ∀ h : E, 3 * ‖h‖ < 1 / 4 → ∀ x ∈ ball (0 : E) (1 / 2),
        |Δ_[h]^[3] u x| ≤ C * (A + F + H * S) * ‖h‖ ^ (σ + α) := by
  obtain ⟨C, hC, h⟩ := exists_abs_fwdDiff_iter_le_rpow (d := d) (τ₀ := 2 + α₀) hd hl hlL hσ₀
    three_ne_zero (by push_cast; linarith)
  refine ⟨24 * C, by positivity, fun σ hσ0 hσ α H A F S K f u hα hαα hH hA hF hS0 hK hum huc hu huA
    hf hS k hk x hx ↦ ?_⟩
  have hσ' : 0 < σ := hσ₀.trans_le hσ0
  have hHS : 0 ≤ F + H * S := by positivity
  have h1 := h σ hσ0 hσ α (σ + α) A (24 * (F + H * S)) u (by linarith) (by linarith) le_rfl hA
    (by positivity) huA (fun k hk ↦ ?_) k (by exact_mod_cast hk) x hx
  · refine h1.trans ?_
    have : A + 24 * (F + H * S) ≤ 24 * (A + F + H * S) := by linarith
    calc _ ≤ C * (24 * (A + F + H * S)) * ‖k‖ ^ (σ + α) := by gcongr
      _ = _ := by ring
  · have hsub : ∀ x ∈ ball (0 : E) (3 / 4), ∀ j ≤ 3, x + j • k ∈ ball (0 : E) 1 := fun x hx j hj ↦
      by
      rw [mem_ball_zero_iff] at hx ⊢
      have h2 : ‖j • k‖ ≤ 3 * ‖k‖ := (norm_nsmul_le).trans (by gcongr; exact_mod_cast hj)
      push_cast at hk
      linarith [norm_add_le x (j • k)]
    obtain ⟨e1, e2⟩ := hu.isNonlocalPucci_fwdDiff_iter hd hσ' hσ hl.le hlL hα hH hK hum huc hf hS hF
      three_ne_zero hsub (abs_fwdDiff_iter_succ_le_of_holder huA k 2)
    have h3 : 2 ^ 3 * ((F + H * S) * ((3 : ℕ) * ‖k‖) ^ α) ≤ 24 * (F + H * S) * ‖k‖ ^ α := by
      have h4 : (3 : ℝ) ^ α ≤ 3 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (x := 3) (by norm_num) (by linarith : α ≤ 1)
      rw [Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _)]
      push_cast
      calc _ = 8 * (F + H * S) * ‖k‖ ^ α * 3 ^ α := by ring
        _ ≤ 8 * (F + H * S) * ‖k‖ ^ α * 3 := by gcongr
        _ = _ := by ring
    exact ⟨e1.mono subset_rfl fun _ _ ↦ neg_le_neg h3, e2.mono subset_rfl fun _ _ ↦ h3⟩

end EllipticRegularity
