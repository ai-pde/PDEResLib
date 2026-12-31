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
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine hK.induction_on (p := fun S ↦ ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ y,
    |secondDiff φ x y| ≤ C * min (‖y‖ ^ 2) 1) ⟨0, le_rfl, fun x hx ↦ hx.elim⟩
    (fun S T hST ⟨C, hC, h⟩ ↦ ⟨C, hC, fun x hx ↦ h x (hST hx)⟩) ?_ fun x _ ↦ ?_
  · rintro S T ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨max C C', le_max_of_le_left hC, fun x hx y ↦ ?_⟩
    have h0 : 0 ≤ min (‖y‖ ^ 2) 1 := by positivity
    rcases hx with hx | hx
    · exact (h x hx y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
    · exact (h' x hx y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
  · obtain ⟨C, η, hC, hη, -, h⟩ :=
      exists_abs_secondDiff_le_of_mem_ball isOpen_univ (mem_univ x) hφ.contDiffOn
    refine ⟨ball x η, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hη),
      C + 4 * B + 4 * B / η ^ 2, by positivity, fun z hz y ↦ ?_⟩
    have hbd : |secondDiff φ z y| ≤ 4 * B := by
      have h1 := abs_le.1 (hB (z + y))
      have h2 := abs_le.1 (hB (z - y))
      have h3 := abs_le.1 (hB z)
      rw [secondDiff, abs_le]
      constructor <;> linarith
    have p1 : 0 ≤ 4 * B / η ^ 2 := by positivity
    have p2 : 0 ≤ ‖y‖ ^ 2 := by positivity
    have hle1 : |secondDiff φ z y| ≤ C + 4 * B + 4 * B / η ^ 2 := by linarith
    have hle2 : |secondDiff φ z y| ≤ (C + 4 * B + 4 * B / η ^ 2) * ‖y‖ ^ 2 := by
      rcases lt_or_ge ‖y‖ η with hy | hy
      · refine (h z hz y hy).trans (mul_le_mul_of_nonneg_right (by linarith) p2)
      · have h1 : η ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hη.le hy 2
        have h2 : 4 * B ≤ 4 * B / η ^ 2 * ‖y‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : 0 ≤ (C + 4 * B) * ‖y‖ ^ 2 := by positivity
        linarith
    rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
    exact le_min hle2 hle1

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
  refine ⟨(2 - 2 * s) * lam * ((2 : ℝ) ^ (-((d : ℝ) + 2 * s)) * volume.real (ball (0 : E) (1 /
    32))),
    mul_pos (mul_pos (by linarith) hl) (by positivity), fun k x x₁ hk hx₁ hx hxx hbx hint ↦ ?_⟩
  set P : Set E := ball (x₁ - x) (1 / 32) with hP
  have hP1 : ∀ y ∈ P, 1 / 32 ≤ ‖y‖ := fun y hy ↦ by
    rw [hP, mem_ball, dist_eq_norm, norm_sub_rev] at hy
    have := norm_sub_norm_le (x₁ - x) y
    rw [norm_sub_rev x₁ x] at this
    linarith
  have hP2 : ∀ y ∈ P, ‖y‖ ≤ 2 := fun y hy ↦ by
    rw [hP, mem_ball, dist_eq_norm] at hy
    linarith [norm_sub_norm_le y (x₁ - x), norm_sub_le x₁ x]
  have h1 := le_setIntegral_ball_nlKernel hd (by linarith : 0 < 2 * s) (by norm_num) hP1 hP2
  have iP : IntegrableOn (nlKernel d (2 * s)) P :=
    integrableOn_nlKernel_of_subset hd (by linarith) (by norm_num) hP1
  have h2s : 0 < (2 - 2 * s) * lam := mul_pos (by linarith) hl
  have h2 : ∫ y, (2 - 2 * s) * lam * P.indicator (nlKernel d (2 * s)) y ≤
      linearNonlocal (fun _ ↦ k) (fun z ↦ b (z - x₁)) x := by
    refine integral_mono (((integrable_indicator_iff measurableSet_ball).2 iP).const_mul _) hint
      fun y ↦ ?_
    have hk0 := hk.nonneg (by linarith) hl.le y
    simp only [secondDiff, hbx, mul_zero, sub_zero]
    by_cases hy : y ∈ P
    · rw [indicator_of_mem hy]
      have h3 : b (x + y - x₁) = 1 := hb1 _ (by
        rw [hP, mem_ball, dist_eq_norm] at hy
        rwa [mem_ball_zero_iff, show x + y - x₁ = y - (x₁ - x) by abel])
      rw [h3]
      refine (hk.lower y).trans (le_mul_of_one_le_left hk0 (by linarith [hb0 (x - y - x₁)]))
    · rw [indicator_of_notMem hy, mul_zero]
      exact mul_nonneg (add_nonneg (hb0 _) (hb0 _)) hk0
  rw [integral_const_mul, integral_indicator measurableSet_ball] at h2
  exact (mul_le_mul_of_nonneg_left h1 h2s.le).trans h2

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
  have hσ0 : 0 < 2 * s := by linarith
  have hσ : 2 * s < 2 := by linarith
  have hβ0 : 0 < β := hs.trans hsβ
  obtain ⟨c₁, C₁, hc₁, hC₁, hpow⟩ := exists_linearNonlocal_rpow_bounds (d := d) hd hs hs1 hsβ hβ1
    hβs
    hε hεs (by norm_num : (0 : ℝ) ≤ 1 + 8 / 4) hl hlL
  obtain ⟨ρ₀, hρ₀, hρ₀1, hρ⟩ := exists_forall_mul_rpow_le hεβ hc₁ (2 * C₁ + 1) one_pos
  -- the two cutoff functions
  let b : ContDiffBump (0 : E) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩
  let q : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hbc : ContDiff ℝ 2 b := b.contDiff
  have hqc : ContDiff ℝ 2 fun z ↦ 1 - q z := contDiff_const.sub q.contDiff
  obtain ⟨B₁, hB₁, hb⟩ := exists_abs_secondDiff_le_min hbc (B := 1)
    (fun x ↦ by rw [abs_of_nonneg b.nonneg]; exact b.le_one) (isCompact_closedBall (0 : E) 2)
  obtain ⟨B₂, hB₂, hq⟩ := exists_abs_secondDiff_le_min hqc (B := 1)
    (fun x ↦ by rw [abs_of_nonneg (sub_nonneg.2 q.le_one)]; linarith [q.nonneg (x := x)])
    (isCompact_closedBall (0 : E) 2)
  obtain ⟨c₂, hc₂, hbump⟩ := exists_le_linearNonlocal_bump (d := d) (Lam := Lam) hd hs hs1 hl
    (b := b) (fun z ↦ b.nonneg) fun z hz ↦ b.one_of_mem_closedBall (ball_subset_closedBall hz)
  set J := ∫ y : E, min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (0 : ℝ)) * nlKernel d (2 * s) y with hJ
  have iJ := integrable_min_rpow_mul_nlKernel (d := d) (σ := 2 * s) (p := 2) (q := 0) hd hσ0 hσ
  have hJ0 : 0 ≤ J :=
    integral_nonneg fun y ↦ mul_nonneg (by positivity) (nlKernel_nonneg (2 * s) y)
  have hL0 : 0 < Lam := hl.trans_le hlL
  have h2s : 0 < 2 - 2 * s := by linarith
  set T := B₂ * ((2 - 2 * s) * Lam) * J with hT
  have hT0 : 0 ≤ T := by positivity
  set A := (2 * C₁ + 1) * ρ₀ ^ (-ε) with hA
  have hA0 : 0 ≤ A := by positivity
  set n := (A + 8 * T) / c₂ with hn
  have hn0 : 0 ≤ n := by positivity
  have hnc : n * c₂ = A + 8 * T := div_mul_cancel₀ _ hc₂.ne'
  refine ⟨(8 + n)⁻¹, by positivity, fun k δ x₁ hk hδ ↦ ?_⟩
  have hm0 : ∀ z, 0 ≤ min (δ z) 4 := fun z ↦ le_min (hδ.nonneg z) (by norm_num)
  have hmL := lipschitzWith_min_const hδ.lipschitz 4
  have hpow4 : ∀ (p : ℝ) (z : E), 0 < p → p ≤ 1 → min (δ z) 4 ^ p ≤ 4 := fun p z hp hp1 ↦ by
    calc min (δ z) 4 ^ p ≤ 4 ^ p := Real.rpow_le_rpow (hm0 z) (min_le_right _ _) hp.le
      _ ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
      _ = 4 := Real.rpow_one 4
  set g₀ : E → ℝ := fun z ↦ 1 * (1 * min (δ z) 4 ^ s + 1 * min (δ z) 4 ^ β) +
    1 * (n * b (z - x₁) + (-8) * (1 - q z)) with hg₀
  have hg₀eq : ∀ z, g₀ z = min (δ z) 4 ^ s + min (δ z) 4 ^ β + n * b (z - x₁) - 8 * (1 - q z) :=
    fun z ↦ by simp only [hg₀]; ring
  have hc0 : Continuous g₀ := by
    have h1 : Continuous fun z ↦ min (δ z) 4 := hmL.continuous
    have h2 := h1.rpow_const (p := s) fun _ ↦ Or.inr hs.le
    have h3 := h1.rpow_const (p := β) fun _ ↦ Or.inr hβ0.le
    have h4 : Continuous fun z ↦ b (z - x₁) := b.continuous.comp (by fun_prop)
    have h5 : Continuous fun z ↦ q z := q.continuous
    fun_prop
  have hb1 : ∀ z, n * b z ≤ n := fun z ↦ mul_le_of_le_one_right hn0 b.le_one
  have hbn : ∀ z, 0 ≤ n * b z := fun z ↦ mul_nonneg hn0 b.nonneg
  have hq1 : ∀ z, q z ≤ 1 := fun z ↦ q.le_one
  have hq0 : ∀ z, 0 ≤ q z := fun z ↦ q.nonneg
  have hrs : ∀ z, 0 ≤ min (δ z) 4 ^ s := fun z ↦ Real.rpow_nonneg (hm0 z) s
  have hrβ : ∀ z, 0 ≤ min (δ z) 4 ^ β := fun z ↦ Real.rpow_nonneg (hm0 z) β
  have hup : ∀ z, g₀ z ≤ 8 + n := fun z ↦ by
    rw [hg₀eq]
    linarith [hpow4 s z hs hs1.le, hpow4 β z hβ0 hβ1, hb1 (z - x₁), hq1 z]
  have hlow : ∀ z, -8 ≤ g₀ z := fun z ↦ by
    rw [hg₀eq]
    linarith [hrs z, hrβ z, hbn (z - x₁), hq0 z]
  have hbz : ∀ z, 1 / 16 ≤ ‖z - x₁‖ → b (z - x₁) = 0 := fun z hz ↦
    b.zero_of_le_dist (by rwa [dist_zero_right])
  have hc : 0 < (8 + n)⁻¹ := by positivity
  have hcle : (8 + n)⁻¹ * (8 + n) = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨fun z ↦ (8 + n)⁻¹ * g₀ z, continuous_const.mul hc0, ⟨1, fun z ↦ ?_⟩, fun z ↦ ?_,
    fun z hz ↦ ?_, fun z hz hz' ↦ ?_, fun z hz ↦ ?_, fun x hx hx1 hxx ↦ ?_⟩
  · rw [abs_mul, abs_of_pos hc, ← hcle]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hlow z], hup z⟩) hc.le
  · exact (mul_le_mul_of_nonneg_left (hup z) hc.le).trans_eq hcle
  · refine mul_nonpos_of_nonneg_of_nonpos hc.le ?_
    have h1 : 1 / 16 ≤ ‖z - x₁‖ := by linarith [hδ.half_sub_le z]
    rw [hg₀eq, hbz z h1, hz, min_eq_left (by norm_num), Real.zero_rpow hs.ne',
      Real.zero_rpow hβ0.ne']
    linarith [hq1 z]
  · refine mul_nonpos_of_nonneg_of_nonpos hc.le ?_
    have h1 : q z = 0 := q.zero_of_le_dist (by rwa [dist_zero_right])
    rw [hg₀eq, hbz z hz', h1]
    linarith [hpow4 s z hs hs1.le, hpow4 β z hβ0 hβ1]
  · refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h1 : q z = 1 := q.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      exact hz.le)
    rw [hg₀eq, h1, min_eq_left (by linarith [hδ.le_norm z])]
    linarith [Real.rpow_nonneg (hδ.nonneg z) β, hbn (z - x₁)]
  · -- the differential inequality
    have hδ1 : δ x ≤ 1 := (hδ.le_norm x).trans hx1.le
    have hmx : min (δ x) 4 = δ x := min_eq_left (by linarith)
    obtain ⟨i1, i2, e1, e2⟩ := hpow k (fun z ↦ min (δ z) 4) x hk hm0 hmL
      (by simpa only [hmx] using hx) (by simpa only [hmx] using hδ1)
      ((hδ.halfSpace x hx hx1).min_const zero_le_one hδ.nonneg hδ.lipschitz (by norm_num)
        (by linarith))
    simp only [hmx] at e1 e2
    have m1 : ∀ p : ℝ, 0 < p → AEStronglyMeasurable
        (fun y ↦ secondDiff (fun z ↦ min (δ z) 4 ^ p) x y) volume := fun p hp ↦
      aestronglyMeasurable_secondDiff
        (hmL.continuous.rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable x
    have j1 := hk.integrable_mul hσ.le hl.le i1 (m1 s hs)
    have j2 := hk.integrable_mul hσ.le hl.le i2 (m1 β hβ0)
    have j3 : Integrable fun y ↦ secondDiff (fun z ↦ b (z - x₁)) x y * k y := by
      have h1 : ∀ y, secondDiff (fun z ↦ b (z - x₁)) x y = secondDiff b (x - x₁) y := fun y ↦ by
        simp only [secondDiff]
        rw [add_sub_right_comm x y x₁, sub_right_comm x y x₁]
      refine (hk.integrable_mul_of_le hd hσ.le hl.le (p := 2) (q := 0) (C := B₁) hσ0 hσ
        (aestronglyMeasurable_secondDiff
          (b.continuous.comp (by fun_prop)).aestronglyMeasurable x) fun y ↦ ?_).1
      refine (congrArg abs (h1 y)).trans_le ?_
      exact hb _ (mem_closedBall_zero_iff.2
        ((norm_sub_le _ _).trans (by linarith [hδ.norm_le]))) y
    have hqx := hq x (mem_closedBall_zero_iff.2 (by linarith))
    have j4 : Integrable fun y ↦ secondDiff (fun z ↦ 1 - q z) x y * k y :=
      (hk.integrable_mul_of_le hd hσ.le hl.le (p := 2) (q := 0) (C := B₂) hσ0 hσ
        (aestronglyMeasurable_secondDiff hqc.continuous.aestronglyMeasurable x) hqx).1
    have e4 : |linearNonlocal (fun _ ↦ k) (fun z ↦ 1 - q z) x| ≤ T := by
      rw [linearNonlocal, ← Real.norm_eq_abs, hT, hJ, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (iJ.const_mul _) (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have := mul_le_mul (hqx y) (hk.abs_le hσ.le hl.le y) (abs_nonneg _) (by positivity)
      linarith
    have e3 := hbump k x x₁ hk hδ.norm_le hx1 hxx (hbz x hxx) j3
    obtain ⟨j5, e5⟩ := linearNonlocal_const_mul_add_const_mul j1 j2 1 1
    obtain ⟨j6, e6⟩ := linearNonlocal_const_mul_add_const_mul j3 j4 n (-8)
    obtain ⟨j7, e7⟩ := linearNonlocal_const_mul_add_const_mul j5 j6 1 1
    obtain ⟨j8, e8⟩ := linearNonlocal_const_mul_add_const_mul j7 j7 (8 + n)⁻¹ 0
    simp only [zero_mul, add_zero] at j8 e8
    refine ⟨j8, ?_⟩
    rw [e8, e7, e5, e6]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have key : (2 * C₁ + 1) * δ x ^ (-ε) - A ≤ c₁ * δ x ^ (β - 2 * s) := by
      rcases le_or_gt (δ x) ρ₀ with h | h
      · have := hρ (δ x) hx h
        rw [show -(2 * s - β) = β - 2 * s by ring] at this
        linarith
      · have h1 : δ x ^ (-ε) ≤ ρ₀ ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos hρ₀ h.le (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * C₁ + 1)
        have h3 : 0 ≤ c₁ * δ x ^ (β - 2 * s) := by positivity
        linarith
    have h1 := mul_le_mul_of_nonneg_left e3 hn0
    linarith [(abs_le.1 e1).1, (abs_le.1 e4).2]

end EllipticRegularity
