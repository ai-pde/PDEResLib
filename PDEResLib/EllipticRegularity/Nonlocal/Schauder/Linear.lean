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
  have h := abs_fwdDiff_iter_le (1 : ℤ) m (f := fun j ↦ a j.toNat) (x := 0) (B := B)
    fun j hj ↦ by simpa using ha j hj
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa using h

/-- Second differences commute with finite differences. -/
theorem secondDiff_fwdDiff_iter (u : E → ℝ) (h x y : E) (m : ℕ) :
    secondDiff (Δ_[h]^[m] u) x y =
      ∑ k ∈ range (m + 1), ((-1 : ℤ) ^ (m - k) * m.choose k) • secondDiff u (x + k • h) y := by
  simp only [secondDiff, fwdDiff_iter_eq_sum_shift, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [add_right_comm x y, ← sub_add_eq_add_sub x y]
  simp only [zsmul_eq_mul]
  ring

/-- **The error of freezing the kernel** at `x` instead of `x'`, in terms of the size of the second
differences at `x'`. -/
theorem IsPointwiseNonlocalSol.abs_integral_mul_kernel_sub_le
    (hK : IsHolderKernel σ lam Lam H α Ω K) (hu : IsPointwiseNonlocalSol σ K f Ω u) {x x' : E}
    (hx : x ∈ Ω) (hx' : x' ∈ Ω) :
    |∫ y, secondDiff u x' y * (K x y - K x' y)| ≤ H * ‖x - x'‖ ^ α * secondDiffSize σ u x' := by
  have h1 : Integrable fun y ↦ |secondDiff u x' y| * nlKernel d σ y :=
    (hu.integrable _ hx').norm.congr (.of_forall fun y ↦ by
      simp [abs_of_nonneg (nlKernel_nonneg (d := d) σ y)])
  rw [secondDiffSize, ← mul_assoc, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h1.const_mul _) (.of_forall fun y ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hK.holder x hx x' hx' y) (abs_nonneg _)).trans_eq (by ring)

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
  -- the equation at the points `x + k h`, with the kernel at `x`
  have e1 : ∫ y, secondDiff (Δ_[h]^[m] u) x y * K x y =
      Δ_[h]^[m] (fun z ↦ (∫ y, secondDiff u z y * K x y) - f x) x := by
    have e2 : Δ_[h]^[m] (fun z ↦ (∫ y, secondDiff u z y * K x y) - f x) =
        Δ_[h]^[m] fun z ↦ ∫ y, secondDiff u z y * K x y := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [Nat.succ_eq_add_one, Function.iterate_succ_apply, Function.iterate_succ_apply]
      congr 1
      funext z
      simp [fwdDiff]
    rw [e2, fwdDiff_iter_eq_sum_shift]
    simp only [secondDiff_fwdDiff_iter, sum_mul, zsmul_eq_mul, mul_assoc]
    rw [integral_finsetSum _ fun k hk ↦
      (hKi _ (hx k (Nat.lt_succ_iff.1 (mem_range.1 hk))) x hx0).const_mul _]
    simp only [integral_const_mul]
  rw [e1]
  refine abs_fwdDiff_iter_le h m fun k hk ↦ ?_
  have hk' := hx k hk
  have hdist : ‖x + k • h - x‖ ^ α ≤ (m * ‖h‖) ^ α := by
    rw [add_sub_cancel_left]
    refine Real.rpow_le_rpow (norm_nonneg _) (norm_nsmul_le.trans ?_) hα
    gcongr
  have b2 := hu.abs_integral_mul_kernel_sub_le hK hx0 hk'
  simp only [mul_sub] at b2
  rw [integral_sub (hKi _ hk' x hx0) (hKi _ hk' _ hk'), ← linearNonlocal, hu.eq _ hk',
    norm_sub_rev] at b2
  have b3 : H * ‖x + k • h - x‖ ^ α * secondDiffSize σ u (x + k • h) ≤
      H * (m * ‖h‖) ^ α * S := by
    rcases eq_or_ne H 0 with rfl | hH0
    · simp
    · have := secondDiffSize_nonneg hσ u (x + k • h)
      gcongr
      exact hS hH0 _ hk'
  calc _ ≤ _ := abs_sub_le _ (f (x + k • h)) _
    _ ≤ H * (m * ‖h‖) ^ α * S + F * (m * ‖h‖) ^ α :=
        add_le_add (b2.trans b3) ((hf _ hk' x hx0).trans (mul_le_mul_of_nonneg_left hdist hF))
    _ = _ := by ring

/-- The kernels are nonnegative. -/
theorem IsHolderKernel.nonneg (hσ : σ ≤ 2) (hl : 0 ≤ lam) (hK : IsHolderKernel σ lam Lam H α Ω K)
    {x : E} (hx : x ∈ Ω) (y : E) : 0 ≤ K x y :=
  (mul_nonneg (mul_nonneg (by linarith) hl) (nlKernel_nonneg σ y)).trans (hK.lower x hx y)

/-- Functions which are integrable against `|y|^{−d−σ}` are integrable against the kernels of the
class. -/
theorem IsHolderKernel.integrable_mul (hσ : σ ≤ 2) (hl : 0 ≤ lam)
    (hK : IsHolderKernel σ lam Lam H α Ω K) {x : E} (hx : x ∈ Ω) {g : E → ℝ}
    (hg : Integrable fun y ↦ g y * nlKernel d σ y) (hgm : AEStronglyMeasurable g volume) :
    Integrable fun y ↦ g y * K x y :=
  integrable_mul_of_abs_le_kernel hg hgm (hK.measurable x hx) fun y ↦
    (abs_of_nonneg (hK.nonneg hσ hl hx y)).trans_le (hK.upper x hx y)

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
  have hwi (x : E) (hx : x ∈ Ω') : Integrable fun y ↦ secondDiff w x y * nlKernel d σ y := by
    simp only [hw, secondDiff_fwdDiff_iter, sum_mul, zsmul_eq_mul, mul_assoc]
    exact integrable_finsetSum _ fun k hk ↦
      (hu.integrable _ (hΩ x hx k (Nat.lt_succ_iff.1 (mem_range.1 hk)))).const_mul _
  have hwB : IntegrableWeighted σ w := integrableWeighted_of_abs_le hσ0 hwm hG
  have hx0 (x : E) (hx : x ∈ Ω') : x ∈ Ω := by simpa using hΩ x hx 0 (Nat.zero_le _)
  have key (x : E) (hx : x ∈ Ω') := abs_le.1 (hu.abs_integral_fwdDiff_le hσ.le hα hH hK
    (fun x hx x' hx' ↦ hK.integrable_mul hσ.le hl hx' (hu.integrable x hx)
      (aestronglyMeasurable_secondDiff hum x)) hf hS hF hm (hΩ x hx))
  have hwK (x : E) (hx : x ∈ Ω') : Integrable fun y ↦ secondDiff w x y * K x y :=
    hK.integrable_mul hσ.le hl (hx0 x hx) (hwi x hx) (aestronglyMeasurable_secondDiff hwm x)
  refine ⟨isNonlocalPucciSub_of_integrable hd hσ0 hσ hl hlL hwB hwc hwi fun x hx ↦ ?_,
    isNonlocalPucciSuper_of_integrable hd hσ0 hσ hl hlL hwB hwc hwi fun x hx ↦ ?_⟩
  · rw [nonlocalPucciPlus_eq]
    exact (key x hx).1.trans (integral_mul_le_pucciPlusFn hl hlL (hwi x hx)
      (aestronglyMeasurable_secondDiff hwm x) (hwK x hx) (hK.lower x (hx0 x hx))
      (hK.upper x (hx0 x hx)))
  · have h1 := integral_mul_le_pucciPlusFn (σ := σ) hl hlL (g := fun y ↦ -secondDiff w x y)
      (by simpa only [neg_mul] using (hwi x hx).fun_neg) (aestronglyMeasurable_secondDiff hwm x).neg
      (by simpa only [neg_mul] using (hwK x hx).fun_neg) (hK.lower x (hx0 x hx))
      (hK.upper x (hx0 x hx))
    simp only [neg_mul, integral_neg, pucciPlusFn_neg] at h1
    rw [nonlocalPucciMinus_eq]
    linarith [(key x hx).2]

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
  refine (h σ hσ0 hσ α (σ + α) A (24 * (F + H * S)) u (by linarith) (by linarith) le_rfl hA
    (by positivity) huA (fun k hk ↦ ?_) k (by exact_mod_cast hk) x hx).trans ?_
  · have hsub (x : E) (hx : x ∈ ball (0 : E) (3 / 4)) (j : ℕ) (hj : j ≤ 3) :
        x + j • k ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff] at hx ⊢
      have h2 : ‖j • k‖ ≤ 3 * ‖k‖ := norm_nsmul_le.trans (by gcongr; exact_mod_cast hj)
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
  · calc _ ≤ C * (24 * (A + F + H * S)) * ‖k‖ ^ (σ + α) := by gcongr; linarith
      _ = _ := by ring

end EllipticRegularity
