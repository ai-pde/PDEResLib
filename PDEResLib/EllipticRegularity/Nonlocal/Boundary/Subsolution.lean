import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PDEResLib.EllipticRegularity.Nonlocal.Boundary.Growth

/-!
# A subsolution at the boundary

In normalized position (`0` is a boundary point, `δ` is close to the distance to a hyperplane at the
points of the unit ball, and there is an interior point `x₁` with `δ(x₁) ≥ 1/2`) there is a function
`g ≤ 1` with `L g ≥ c δ^{−ε}` in the unit ball away from `x₁`, `g ≤ 0` outside the domain and away
from the origin, and `g ≥ c δ^s` in `B_{1/4}`. With the comparison principle, positivity near `x₁`
gives a lower bound by `c δ^s` up to the boundary.

## Main results

* `exists_abs_secondDiff_le_min`: bounds of second differences of bounded `C²` functions which are
  uniform on compact sets.
* `IsBoundaryChart`: the normalized position.
* `exists_boundary_subsolution`: the subsolution.
-/

open MeasureTheory Metric Set Filter Topology PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {s β ε lam Lam : ℝ} {k : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Uniform bounds of second differences**: for a bounded `C²` function `φ` and a compact set `K`,
`|φ(x + y) + φ(x − y) − 2 φ(x)| ≤ C min(|y|², 1)` for `x ∈ K` and all `y`. -/
theorem exists_abs_secondDiff_le_min {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y, |secondDiff φ x y| ≤ C * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (0 : ℝ)) :=
      by
  simp only [Real.rpow_two, Real.rpow_zero]
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_bound_of_continuousOn
    (h1.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C (4 * B), le_max_of_le_right (by linarith [abs_nonneg (φ 0), hB 0]),
    fun x hx y ↦ ?_⟩
  have hxR := mem_closedBall_zero_iff.1 (hR hx)
  rcases le_total ‖y‖ 1 with hy | hy
  · rw [min_eq_left (pow_le_one₀ (norm_nonneg y) hy)]
    have hconv := convex_closedBall (0 : E) (R + 1)
    refine (abs_secondDiff_le_of_norm_fderiv_sub_le hconv
      (fun z _ ↦ (hφ.differentiable two_ne_zero) z) (fun z hz w hw ↦
        hconv.norm_image_sub_le_of_norm_fderiv_le (fun p _ ↦ (h1.differentiable one_ne_zero) p) hC
          hw hz) ?_ ?_ ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) <;>
      rw [mem_closedBall_zero_iff] <;> linarith [norm_add_le x y, norm_sub_le x y]
  · rw [min_eq_right (one_le_pow₀ hy), mul_one]
    exact (abs_secondDiff_le_four_mul hB x y).trans (le_max_right _ _)

/-- **Normalized position at a boundary point**: `δ` is a nonnegative Lipschitz function which
vanishes at `0`, is close to the distance to a hyperplane at the points of the unit ball where it is
positive, and is at least `1/2` at some point of `B̄_{1/2}`. The domain is `{δ > 0}`. -/
structure IsBoundaryChart (δ : E → ℝ) (x₁ : E) : Prop where
  /-- The function is nonnegative. -/
  nonneg : ∀ z, 0 ≤ δ z
  /-- The Lipschitz constant is one. -/
  lipschitz : LipschitzWith 1 δ
  /-- The origin is not in the domain. -/
  map_zero : δ 0 = 0
  /-- The approximation by affine functions. -/
  halfSpace : ∀ x, 0 < δ x → ‖x‖ < 1 → IsHalfSpaceLike 1 δ x
  /-- The interior point is close to the origin. -/
  norm_le : ‖x₁‖ ≤ 1 / 2
  /-- The interior point is away from the boundary. -/
  half_le : 1 / 2 ≤ δ x₁

/-- The function is at most the norm. -/
theorem IsBoundaryChart.le_norm {δ : E → ℝ} {x₁ : E} (h : IsBoundaryChart δ x₁) (z : E) :
    δ z ≤ ‖z‖ := by
  have := (le_abs_self _).trans (h.lipschitz.dist_le_mul z 0)
  rwa [h.map_zero, sub_zero, NNReal.coe_one, one_mul, dist_zero_right] at this

/-- The function is large near the interior point. -/
theorem IsBoundaryChart.half_sub_le {δ : E → ℝ} {x₁ : E} (h : IsBoundaryChart δ x₁) (z : E) :
    1 / 2 - ‖z - x₁‖ ≤ δ z := by
  have := (abs_le.1 (h.lipschitz.dist_le_mul z x₁)).1
  rw [NNReal.coe_one, one_mul, dist_eq_norm] at this
  linarith [h.half_le]

/-- **The operator applied to a bump function**, at points outside its support in the unit ball. -/
theorem exists_le_linearNonlocal_bump (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    {b : E → ℝ} (hb0 : ∀ z, 0 ≤ b z) (hb1 : ∀ z ∈ ball (0 : E) (1 / 32), b z = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : E → ℝ) (x x₁ : E), IsStableKernel (2 * s) lam Lam k → ‖x₁‖ ≤ 1 / 2 →
      ‖x‖ < 1 → 1 / 16 ≤ ‖x - x₁‖ → b (x - x₁) = 0 →
      (Integrable fun y ↦ secondDiff (fun z ↦ b (z - x₁)) x y * k y) →
      c ≤ linearNonlocal (fun _ ↦ k) (fun z ↦ b (z - x₁)) x := by
  have := nontrivial_euclidean hd
  have hω : 0 < volume.real (ball (0 : E) (1 / 32)) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
  have h2s : 0 < (2 - 2 * s) * lam := mul_pos (by linarith) hl
  refine ⟨(2 - 2 * s) * lam * ((2 : ℝ) ^ (-((d : ℝ) + 2 * s)) * volume.real (ball (0 : E) (1 /
    32))), mul_pos h2s (by positivity), fun k x x₁ hk hx₁ hx hxx hbx hint ↦ ?_⟩
  set P : Set E := ball (x₁ - x) (1 / 32)
  have hP (y : E) (hy : y ∈ P) : 1 / 32 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 := by
    have h1 := (abs_le.1 (abs_norm_sub_norm_le y (x₁ - x)))
    rw [mem_ball, dist_eq_norm] at hy
    rw [norm_sub_rev] at hxx
    exact ⟨by linarith, by linarith [norm_sub_le x₁ x]⟩
  have iP : IntegrableOn (nlKernel d (2 * s)) P :=
    integrableOn_nlKernel_of_subset hd (by linarith) (by norm_num) fun y hy ↦ (hP y hy).1
  refine (mul_le_mul_of_nonneg_left (le_setIntegral_ball_nlKernel hd (by linarith : 0 < 2 * s)
    (by norm_num) (fun y hy ↦ (hP y hy).1) fun y hy ↦ (hP y hy).2) h2s.le).trans ?_
  rw [← integral_indicator measurableSet_ball, ← integral_const_mul]
  refine integral_mono (((integrable_indicator_iff measurableSet_ball).2 iP).const_mul _) hint
    fun y ↦ ?_
  have hk0 := hk.nonneg (by linarith) hl.le y
  simp only [secondDiff, hbx, mul_zero, sub_zero]
  by_cases hy : y ∈ P
  · rw [indicator_of_mem hy, hb1 (x + y - x₁) (by
      rwa [mem_ball_zero_iff, show x + y - x₁ = y - (x₁ - x) by abel, ← dist_eq_norm])]
    exact (hk.lower y).trans (le_mul_of_one_le_left hk0 (by linarith [hb0 (x - y - x₁)]))
  · rw [indicator_of_notMem hy, mul_zero]
    exact mul_nonneg (add_nonneg (hb0 _) (hb0 _)) hk0

/-- **The two cutoff functions of the subsolution**: `b` is a bump at the origin, which is moved to
the interior point, and `q` vanishes near the origin and is one outside `B_{1/2}`. -/
private theorem exists_subsolution_cutoffs (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ (b q : E → ℝ) (c T : ℝ), Continuous b ∧ Continuous q ∧ (∀ z, b z ∈ Icc 0 1) ∧
      (∀ z, q z ∈ Icc 0 1) ∧ (∀ z, 1 / 16 ≤ ‖z‖ → b z = 0) ∧ (∀ z, ‖z‖ ≤ 1 / 4 → q z = 0) ∧
      (∀ z, 1 / 2 ≤ ‖z‖ → q z = 1) ∧ 0 < c ∧ 0 ≤ T ∧ ∀ (k : E → ℝ) (x x₁ : E),
        IsStableKernel (2 * s) lam Lam k → ‖x₁‖ ≤ 1 / 2 → ‖x‖ < 1 → 1 / 16 ≤ ‖x - x₁‖ →
          (Integrable fun y ↦ secondDiff (fun z ↦ b (z - x₁)) x y * k y) ∧
            (Integrable fun y ↦ secondDiff q x y * k y) ∧
              c ≤ linearNonlocal (fun _ ↦ k) (fun z ↦ b (z - x₁)) x ∧
                |linearNonlocal (fun _ ↦ k) q x| ≤ T := by
  have hσ0 : 0 < 2 * s := by linarith
  have hσ : 2 * s < 2 := by linarith
  let b : ContDiffBump (0 : E) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩
  let q : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hqc : ContDiff ℝ 2 fun z ↦ 1 - q z := contDiff_const.sub q.contDiff
  obtain ⟨B₁, -, hb⟩ := exists_abs_secondDiff_le_min b.contDiff (B := 1)
    (fun x ↦ by rw [abs_of_nonneg b.nonneg]; exact b.le_one) (isCompact_closedBall (0 : E) 2)
  obtain ⟨B₂, hB₂, hq⟩ := exists_abs_secondDiff_le_min hqc (B := 1)
    (fun x ↦ by rw [abs_of_nonneg (sub_nonneg.2 q.le_one)]; linarith [q.nonneg (x := x)])
    (isCompact_closedBall (0 : E) 2)
  obtain ⟨c, hc, hbump⟩ := exists_le_linearNonlocal_bump (d := d) (Lam := Lam) hd hs hs1 hl
    (b := b) (fun z ↦ b.nonneg) fun z hz ↦ b.one_of_mem_closedBall (ball_subset_closedBall hz)
  have hb0 (z : E) (hz : 1 / 16 ≤ ‖z‖) : b z = 0 := b.zero_of_le_dist (by rwa [dist_zero_right])
  refine ⟨b, fun z ↦ 1 - q z, c, B₂ * ((2 - 2 * s) * Lam) *
    ∫ y : E, min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (0 : ℝ)) * nlKernel d (2 * s) y, b.continuous,
    hqc.continuous, fun z ↦ ⟨b.nonneg, b.le_one⟩,
    fun z ↦ ⟨sub_nonneg.2 q.le_one, sub_le_self _ q.nonneg⟩, hb0,
    fun z hz ↦ sub_eq_zero.2 (q.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)).symm,
    fun z hz ↦ sub_eq_self.2 (q.zero_of_le_dist (by rwa [dist_zero_right])), hc,
    mul_nonneg (mul_nonneg hB₂ (mul_nonneg (by linarith) (hl.trans_le hlL).le))
      (integral_nonneg fun y ↦ mul_nonneg (by positivity) (nlKernel_nonneg (2 * s) y)),
    fun k x x₁ hk hx₁ hx1 hxx ↦ ?_⟩
  have hqx := hq x (mem_closedBall_zero_iff.2 (by linarith))
  have h1 (y : E) : secondDiff (fun z ↦ b (z - x₁)) x y = secondDiff b (x - x₁) y := by
    simp only [secondDiff, add_sub_right_comm x y x₁, sub_right_comm x y x₁]
  have j1 := (hk.integrable_mul_of_le hd hσ.le hl.le hσ0 hσ (aestronglyMeasurable_secondDiff
    (b.continuous.comp (by fun_prop : Continuous fun z ↦ z - x₁)).aestronglyMeasurable x)
    fun y ↦ (congrArg abs (h1 y)).trans_le (hb _ (mem_closedBall_zero_iff.2
      ((norm_sub_le _ _).trans (by linarith))) y)).1
  exact ⟨j1, (hk.integrable_mul_of_le hd hσ.le hl.le hσ0 hσ (aestronglyMeasurable_secondDiff
    hqc.continuous.aestronglyMeasurable x) hqx).1, hbump k x x₁ hk hx₁ hx1 hxx (hb0 _ hxx) j1,
    hk.abs_integral_mul_le hd hσ.le hl.le hσ0 hσ hB₂ hqx⟩

/-- **The powers of the truncated distance**: for `m = min(δ, 4)` the function `m^s + m^β` is a
subsolution with right-hand side `δ^{−ε} − A`. -/
private theorem exists_le_linearNonlocal_powers (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hsβ : s < β) (hβ1 : β ≤ 1) (hβs : β < 2 * s) (hε : 0 < ε) (hεs : ε ≤ 1 - s)
    (hεβ : ε < 2 * s - β) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (k δ : E → ℝ) (x x₁ : E), IsStableKernel (2 * s) lam Lam k →
      IsBoundaryChart δ x₁ → 0 < δ x → ‖x‖ < 1 →
        (Integrable fun y ↦
          secondDiff (fun z ↦ 1 * min (δ z) 4 ^ s + 1 * min (δ z) 4 ^ β) x y * k y) ∧
        δ x ^ (-ε) - A ≤
          linearNonlocal (fun _ ↦ k) (fun z ↦ 1 * min (δ z) 4 ^ s + 1 * min (δ z) 4 ^ β) x := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hpow⟩ := exists_linearNonlocal_rpow_bounds (d := d) hd hs hs1 hsβ hβ1
    hβs hε hεs (by norm_num : (0 : ℝ) ≤ 1 + 8 / 4) hl hlL
  obtain ⟨ρ₀, hρ₀, hρ₀1, hρ⟩ := exists_forall_mul_rpow_le hεβ hc₁ (2 * C₁ + 1) one_pos
  refine ⟨(2 * C₁ + 1) * ρ₀ ^ (-ε), by positivity, fun k δ x x₁ hk hδ hx hx1 ↦ ?_⟩
  have hmL := lipschitzWith_min_const hδ.lipschitz 4
  have hδ1 : δ x ≤ 1 := (hδ.le_norm x).trans hx1.le
  have hmx : min (δ x) 4 = δ x := min_eq_left (by linarith)
  obtain ⟨i1, i2, e1, e2⟩ := hpow k (fun z ↦ min (δ z) 4) x hk
    (fun z ↦ le_min (hδ.nonneg z) (by norm_num)) hmL
    (by simpa only [hmx] using hx) (by simpa only [hmx] using hδ1)
    ((hδ.halfSpace x hx hx1).min_const zero_le_one hδ.nonneg hδ.lipschitz (by norm_num)
      (by linarith))
  simp only [hmx] at e1 e2
  have m1 (p : ℝ) (hp : 0 < p) : AEStronglyMeasurable
      (fun y ↦ secondDiff (fun z ↦ min (δ z) 4 ^ p) x y) volume :=
    aestronglyMeasurable_secondDiff
      (hmL.continuous.rpow_const fun _ ↦ .inr hp.le).aestronglyMeasurable x
  obtain ⟨j, e⟩ := linearNonlocal_const_mul_add_const_mul
    (hk.integrable_mul (by linarith) hl.le i1 (m1 s hs))
    (hk.integrable_mul (by linarith) hl.le i2 (m1 β (hs.trans hsβ))) 1 1
  have key : (2 * C₁ + 1) * δ x ^ (-ε) - (2 * C₁ + 1) * ρ₀ ^ (-ε) ≤ c₁ * δ x ^ (β - 2 * s) := by
    rcases le_or_gt (δ x) ρ₀ with h | h
    · have := hρ (δ x) hx h
      rw [neg_sub] at this
      exact (sub_le_self _ (by positivity)).trans this
    · refine (sub_nonpos.2 ?_).trans (by positivity)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hρ₀ h.le (by linarith)) (by positivity)
  exact ⟨j, by linarith [(abs_le.1 e1).1]⟩

/-- **The subsolution at the boundary.** -/
theorem exists_boundary_subsolution (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hsβ : s < β)
    (hβ1 : β ≤ 1) (hβs : β < 2 * s) (hε : 0 < ε) (hεs : ε ≤ 1 - s) (hεβ : ε < 2 * s - β)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k δ : E → ℝ) (x₁ : E), IsStableKernel (2 * s) lam Lam k →
      IsBoundaryChart δ x₁ → ∃ g : E → ℝ, Continuous g ∧ (∃ B, ∀ z, |g z| ≤ B) ∧ (∀ z, g z ≤ 1) ∧
        (∀ z, δ z = 0 → g z ≤ 0) ∧ (∀ z, 1 / 2 ≤ ‖z‖ → 1 / 16 ≤ ‖z - x₁‖ → g z ≤ 0) ∧
        (∀ z, ‖z‖ < 1 / 4 → c * δ z ^ s ≤ g z) ∧
        ∀ x, 0 < δ x → ‖x‖ < 1 → 1 / 16 ≤ ‖x - x₁‖ →
          (Integrable fun y ↦ secondDiff g x y * k y) ∧
            c * δ x ^ (-ε) ≤ linearNonlocal (fun _ ↦ k) g x := by
  have hβ0 : 0 < β := hs.trans hsβ
  obtain ⟨A, hA0, hpow⟩ := exists_le_linearNonlocal_powers (d := d) hd hs hs1 hsβ hβ1 hβs hε hεs hεβ
    hl hlL
  obtain ⟨b, q, c, T, hbc, hqc, hb, hq, hb0, hq0, hq1, hc, hT0, hcut⟩ :=
    exists_subsolution_cutoffs (d := d) hd hs hs1 hl hlL
  set n := (A + 8 * T) / c
  have hn0 : 0 ≤ n := by positivity
  have hnc : n * c = A + 8 * T := div_mul_cancel₀ _ hc.ne'
  have hn : 0 < (8 + n)⁻¹ := by positivity
  refine ⟨(8 + n)⁻¹, hn, fun k δ x₁ hk hδ ↦ ?_⟩
  have hmL := lipschitzWith_min_const hδ.lipschitz 4
  have hm (p : ℝ) (z : E) (hp : 0 < p) (hp1 : p ≤ 1) : 0 ≤ min (δ z) 4 ^ p ∧ min (δ z) 4 ^ p ≤ 4 :=
      by
    have h0 : 0 ≤ min (δ z) 4 := le_min (hδ.nonneg z) (by norm_num)
    exact ⟨Real.rpow_nonneg h0 p, (Real.rpow_le_rpow h0 (min_le_right _ _) hp.le).trans
      (Real.rpow_le_self_of_one_le (by norm_num) hp1)⟩
  set P : E → ℝ := fun z ↦ 1 * min (δ z) 4 ^ s + 1 * min (δ z) 4 ^ β with hP
  have hP0 (z : E) : 0 ≤ P z := by linarith [(hm s z hs hs1.le).1, (hm β z hβ0 hβ1).1]
  have hP8 (z : E) : P z ≤ 8 := by linarith [(hm s z hs hs1.le).2, (hm β z hβ0 hβ1).2]
  have hPc : Continuous P :=
    (continuous_const.mul (hmL.continuous.rpow_const fun _ ↦ .inr hs.le)).add
      (continuous_const.mul (hmL.continuous.rpow_const fun _ ↦ .inr hβ0.le))
  set g : E → ℝ := fun z ↦ (8 + n)⁻¹ * P z + (8 + n)⁻¹ * (n * b (z - x₁) + (-8) * q z)
  have hg (z : E) : g z = (8 + n)⁻¹ * (P z + n * b (z - x₁) - 8 * q z) := by ring
  have hbn (z : E) : 0 ≤ n * b z ∧ n * b z ≤ n :=
    ⟨mul_nonneg hn0 (hb z).1, mul_le_of_le_one_right hn0 (hb z).2⟩
  have hup (z : E) : g z ≤ 1 := by
    rw [hg, inv_mul_le_one₀ (by positivity)]
    linarith [hP8 z, (hbn (z - x₁)).2, (hq z).1]
  have hnonpos (z : E) (hz : 1 / 16 ≤ ‖z - x₁‖) (h : P z ≤ 8 * q z) : g z ≤ 0 := by
    rw [hg, hb0 _ hz]
    exact mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith)
  refine ⟨g, by fun_prop, ⟨1, fun z ↦ abs_le.2 ⟨?_, hup z⟩⟩, hup, fun z hz ↦ ?_, fun z hz hz' ↦ ?_,
    fun z hz ↦ ?_, fun x hx hx1 hxx ↦ ?_⟩
  · rw [hg, neg_le, ← mul_neg, inv_mul_le_one₀ (by positivity)]
    linarith [hP0 z, (hbn (z - x₁)).1, (hq z).2]
  · refine hnonpos z (by linarith [hδ.half_sub_le z]) (le_trans (le_of_eq ?_)
      (mul_nonneg (by norm_num) (hq z).1))
    simp only [hP, hz, min_eq_left (by norm_num : (0 : ℝ) ≤ 4), Real.zero_rpow hs.ne',
      Real.zero_rpow hβ0.ne', mul_zero, add_zero]
  · exact hnonpos z hz' (by linarith [hP8 z, hq1 z hz])
  · rw [hg, hq0 z hz.le]
    refine mul_le_mul_of_nonneg_left ?_ hn.le
    have h1 : P z = 1 * δ z ^ s + 1 * δ z ^ β := by
      simp only [hP, min_eq_left (by linarith [hδ.le_norm z] : δ z ≤ 4)]
    linarith [Real.rpow_nonneg (hδ.nonneg z) β, (hbn (z - x₁)).1]
  · obtain ⟨j1, e1⟩ := hpow k δ x x₁ hk hδ hx hx1
    obtain ⟨j2, j3, e2, e3⟩ := hcut k x x₁ hk hδ.norm_le hx1 hxx
    obtain ⟨j4, e4⟩ := linearNonlocal_const_mul_add_const_mul j2 j3 n (-8)
    obtain ⟨j5, e5⟩ := linearNonlocal_const_mul_add_const_mul j1 j4 (8 + n)⁻¹ (8 + n)⁻¹
    refine ⟨j5, ?_⟩
    rw [e5, e4, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hn.le
    linarith [mul_le_mul_of_nonneg_left e2 hn0, (abs_le.1 e3).2]

end EllipticRegularity
