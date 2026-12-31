import PDEResLib.EllipticRegularity.Parabolic.Viscosity.Barrier
import PDEResLib.EllipticRegularity.Parabolic.Viscosity.ContactSet
import Mathlib.Topology.TietzeExtension

/-!
# The parabolic Alexandrov–Bakelman–Pucci estimate

Let `𝓜⁻(D²u) − ∂ₜu ≤ f` in the viscosity sense in `(a, b] × B₁` and `u ≥ 0` on the parabolic
boundary. Then

  `sup u⁻ ≤ C ‖f⁺‖_{L^{d+1}(contact set)}`,   `C = C(d, λ, Λ)`,

where the contact set consists of the points at which `u < 0` and an affine function of the space
variable supports `u` from the past. The constant does not depend on the length of the time
interval.

## Main results

* `exists_supportVariation`: the variation of the supporting functions, from the barrier lemma.
* `abp`: the estimate.
* `IsParabolicPucciSuper.nonneg`: the maximum principle.

## References

* N. V. Krylov, *Sequences of convex functions and estimates of the maximum of the solution of a
  parabolic equation*, Siberian Mathematical Journal 17 (1976), 226–236.
* K. Tso, *On an Aleksandrov–Bakelman type maximum principle for second-order parabolic equations*,
  Communications in Partial Differential Equations 10 (1985), 543–553.
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {lam Lam a b m : ℝ} {u f : ℝ × (𝔼 d) → ℝ}

/-- **Contact set** of the parabolic Alexandrov–Bakelman–Pucci estimate: the points where `u < 0`
and an affine function of the space variable supports `u` from the past. -/
def parabolicContact (a b : ℝ) (u : ℝ × (𝔼 d) → ℝ) : Set (ℝ × 𝔼 d) :=
  {z | z ∈ Ioc a b ×ˢ ball (0 : 𝔼 d) 1 ∧ u z < 0 ∧ ∃ p : 𝔼 d, SupportsPast a u z p}

/-- **Variation of the supporting functions.** For a supersolution, the slopes and heights of the
supporting functions vary by at most `C (sup f⁺) r` and `C (sup f⁺) r²` in cylinders of size `r`. -/
theorem exists_supportVariation (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ (a b m : ℝ) (u f : ℝ × (𝔼 d) → ℝ),
      IsParabolicPucciSuper lam Lam f (Ioc a b ×ˢ ball 0 1) u →
      ContinuousOn u (Icc a b ×ˢ closedBall 0 1) → (∀ y ∈ closedBall (0 : 𝔼 d) 1, 0 ≤ u (a, y)) →
      (∀ s ∈ Icc a b, ∀ y ∈ sphere (0 : 𝔼 d) 1, 0 ≤ u (s, y)) → 0 < m →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), SupportVariation a b u m M (fun q ↦ C * max (f q) 0) r := by
  obtain ⟨κ, K, hκ, hK, hbar⟩ := exists_le_of_isParabolicPucciSuper_halfspace hd hl hlL
  refine ⟨8 / κ, K + 7, by positivity, by linarith, fun a b m u f hu hcont hinit hlat hm ↦ ?_⟩
  obtain ⟨δ, hδ, hδD⟩ := exists_forall_deepContact hcont hinit hlat hm
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (by positivity : 0 < δ / (K + 7)))]
    with r ⟨hr, hr1⟩ z₀ hz₀ z₁ hz₁ p₀ p₁ hp₀ hp₁ ht hx A hA
  have hr1' : r < 1 := hr1.trans_le (min_le_left _ _)
  have hrδ : (K + 7) * r < δ := by
    have := hr1.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by linarith), mul_comm] at this
  have hr2 : 0 < r ^ 2 := by positivity
  have hrr : r ^ 2 ≤ r := by nlinarith
  have hKr : K * r ^ 2 ≤ K * r := by gcongr
  have hKr0 : 0 < K * r := by positivity
  obtain ⟨hz₀t, hz₀x⟩ := hδD z₀ hz₀
  have hballs : ∀ y ∈ ball z₀.2 (7 * r), y ∈ ball (0 : 𝔼 d) 1 := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' y z₀.2
    linarith
  have hcyl : Icc (z₀.1 - K * r ^ 2) z₀.1 ×ˢ ball z₀.2 (7 * r) ⊆ Ioc a b ×ˢ ball 0 1 :=
    fun q hq ↦ ⟨⟨by linarith [hq.1.1], hq.1.2.trans hz₀.1.1.2⟩, hballs _ hq.2⟩
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA z₀ (mem_closedBall_self (by positivity)))
  have hAr : 0 ≤ A * r ^ 2 := by positivity
  set v : 𝔼 d := p₁ - p₀ with hv
  set α : ℝ := u z₁ + ⟪p₁, z₀.2 - z₁.2⟫ - u z₀ with hα
  have hsum : ∀ y : 𝔼 d,
      u z₁ + ⟪p₁, y - z₁.2⟫ = ⟪p₀, y⟫ + (u z₀ - ⟪p₀, z₀.2⟫) + (α + ⟪v, y - z₀.2⟫) := fun y ↦ by
    simp only [hα, hv, inner_sub_right, inner_sub_left]
    ring
  have hat : ∀ s ∈ Icc (z₀.1 - K * r ^ 2) z₀.1, a ≤ s := fun s hs ↦ by linarith [hs.1]
  -- the barrier lemma
  have key : ∀ (ν : 𝔼 d) (h : ℝ), ‖ν‖ = 1 → 0 < h →
      (∀ y ∈ ball z₀.2 (7 * r), 2 * r ≤ ⟪ν, y - z₀.2⟫ → h ≤ α + ⟪v, y - z₀.2⟫) →
      8 * h ≤ A * r ^ 2 := by
    intro ν h hν hh hH
    obtain ⟨q, hq, hfq⟩ := hbar u f _ (innerSL ℝ p₀) (u z₀ - ⟪p₀, z₀.2⟫) z₀.1 z₁.1 r h z₀.2 ν hu hr
      hh hν ht.1 ht.2 hcyl (fun q hq ↦ by
        have := hp₀ q.1 ⟨hat _ hq.1, hq.1.2⟩ q.2 (ball_subset_closedBall (hballs _ hq.2))
        rw [inner_sub_right] at this
        rw [innerSL_apply_apply]
        linarith) (by rw [innerSL_apply_apply]; ring) (fun s hs y hy h2 ↦ by
        have h3 := hp₁ s ⟨hat s ⟨hs.1, hs.2.trans ht.2⟩, hs.2⟩ y
          (ball_subset_closedBall (hballs _ hy))
        rw [hsum] at h3
        rw [innerSL_apply_apply]
        linarith [hH y hy h2])
    have h1 := hA q (by
      rw [mem_closedBall, Prod.dist_eq, max_le_iff]
      constructor
      · rw [Real.dist_eq, abs_le]
        constructor <;> linarith [hq.1.1, hq.1.2]
      · linarith [mem_ball.1 hq.2])
    have h2 : 8 / κ * (κ * h / r ^ 2) ≤ A :=
      (mul_le_mul_of_nonneg_left (hfq.trans (le_max_left _ 0)) (by positivity)).trans h1
    have h3 : 8 / κ * (κ * h / r ^ 2) = 8 * h / r ^ 2 := by field_simp
    rwa [h3, div_le_iff₀ hr2] at h2
  have hα1 : 0 ≤ α + ⟪v, z₁.2 - z₀.2⟫ := by
    have h1 := hp₀ z₁.1 ⟨hz₁.1.1.1, ht.2⟩ z₁.2 hz₁.1.2
    have h2 := hsum z₁.2
    rw [sub_self, inner_zero_right] at h2
    rw [inner_sub_right] at h1
    have h3 : u (z₁.1, z₁.2) = u z₁ := rfl
    linarith
  have hαv : -(‖v‖ * r) ≤ α := by
    have h1 := real_inner_le_norm v (z₁.2 - z₀.2)
    have h2 : ‖v‖ * ‖z₁.2 - z₀.2‖ ≤ ‖v‖ * r := by gcongr
    linarith
  -- the slopes
  have hslope : 8 * (‖v‖ * r) ≤ A * r ^ 2 := by
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    refine key (‖v‖⁻¹ • v) (‖v‖ * r) ?_ (by positivity) fun y _ h2 ↦ ?_
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · rw [real_inner_smul_left] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 h0.le
      rw [← mul_assoc ‖v‖ ‖v‖⁻¹, mul_inv_cancel₀ h0.ne', one_mul] at h3
      linarith
  refine ⟨?_, abs_le.2 ⟨by linarith [mul_nonneg (norm_nonneg v) hr.le], ?_⟩⟩
  · have h1 : ‖v‖ * r ≤ A * r * r := by linarith [mul_nonneg (norm_nonneg v) hr.le]
    exact le_of_mul_le_mul_right h1 hr
  -- the heights
  by_contra hcon
  push Not at hcon
  have h1 := key (EuclideanSpace.single ⟨0, hd⟩ 1) (α / 8) (by simp) (by linarith) fun y hy _ ↦ by
    have h2 := (abs_le.1 (abs_real_inner_le_norm v (y - z₀.2))).1
    have h3 : ‖v‖ * ‖y - z₀.2‖ ≤ ‖v‖ * (7 * r) := by
      gcongr
      rw [← dist_eq_norm]
      exact (mem_ball.1 hy).le
    linarith
  linarith

/-- **The parabolic Alexandrov–Bakelman–Pucci estimate.** -/
theorem abp (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ) (u f : ℝ × (𝔼 d) → ℝ),
      IsParabolicPucciSuper lam Lam f (Ioc a b ×ˢ ball 0 1) u →
      ContinuousOn u (Icc a b ×ˢ closedBall 0 1) → ContinuousOn f (Icc a b ×ˢ closedBall 0 1) →
      (∀ y ∈ closedBall (0 : 𝔼 d) 1, 0 ≤ u (a, y)) →
      (∀ s ∈ Icc a b, ∀ y ∈ sphere (0 : 𝔼 d) 1, 0 ≤ u (s, y)) →
      ∀ z ∈ Icc a b ×ˢ closedBall (0 : 𝔼 d) 1,
        ENNReal.ofReal (max (-u z) 0) ≤ ENNReal.ofReal C *
          eLpNorm (fun q ↦ max (f q) 0) (d + 1 : ℕ) (volume.restrict (parabolicContact a b u)) := by
  obtain ⟨C₁, M, hC₁, hM, hvar⟩ := exists_supportVariation hd hl hlL
  obtain ⟨C₂, hC₂, hcov⟩ := exists_pow_le_lintegral_deepContact hd
  refine ⟨max 1 C₂ * C₁, by positivity, fun a b u f hu hcont hf hinit hlat z hz ↦ ?_⟩
  rcases le_or_gt 0 (u z) with h | h
  · rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
    exact bot_le
  set m := -u z with hm
  have hm0 : 0 < m := by linarith
  set W : Set (ℝ × 𝔼 d) := Icc a b ×ˢ closedBall 0 1 with hW
  have hWc : IsClosed W := isClosed_Icc.prod isClosed_closedBall
  -- a continuous extension of `f`
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hWc ⟨W.domRestrict f, hf.domRestrict⟩
  have hgf : ∀ q ∈ W, g q = f q := fun q hq ↦ congrArg (fun F ↦ F ⟨q, hq⟩) hg
  have hsub : Ioc a b ×ˢ ball (0 : 𝔼 d) 1 ⊆ W :=
    Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have hu' : IsParabolicPucciSuper lam Lam g (Ioc a b ×ˢ ball 0 1) u :=
    hu.mono_rhs fun q hq ↦ (hgf q (hsub hq)).ge
  have h1 := hcov a b m M u (fun q ↦ C₁ * max (g q) 0) hcont hinit hm0
    ⟨z, hz, by rw [hm, neg_neg]⟩ hM.le (by fun_prop) (fun q ↦ by positivity)
    (hvar a b m u g hu' hcont hinit hlat hm0)
  -- the deep contact set is contained in the contact set
  obtain ⟨δ, hδ, hδD⟩ := exists_forall_deepContact hcont hinit hlat hm0
  have hDS : deepContact a b u m ⊆ parabolicContact a b u := fun q hq ↦ by
    obtain ⟨h2, h3⟩ := hδD q hq
    obtain ⟨p, -, hp⟩ := hq.2.2
    exact ⟨⟨⟨by linarith, hq.1.1.2⟩, mem_ball_zero_iff.2 (by linarith)⟩, by linarith [hq.2.1],
      p, hp⟩
  have hSW : parabolicContact a b u ⊆ W := fun q hq ↦ hsub hq.1
  set D := deepContact a b u m
  have hDm : MeasurableSet D := (isCompact_deepContact hcont).measurableSet
  have hDW : D ⊆ W := hDS.trans hSW
  have hfm : AEStronglyMeasurable (fun q ↦ max (f q) 0) (volume.restrict D) :=
    ((hf.mono hDW).sup continuousOn_const).aestronglyMeasurable hDm
  have hN : eLpNorm (fun q ↦ max (f q) 0) (d + 1 : ℕ) (volume.restrict D) ^ (d + 1) =
      ∫⁻ q in D, ENNReal.ofReal (max (f q) 0) ^ (d + 1) := by
    have := eLpNorm_nnreal_pow_eq_lintegral (p := ((d + 1 : ℕ) : ℝ≥0)) (by positivity) hfm
    simp only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] at this
    rw [this]
    simp_rw [Real.eNorm_of_nonneg (le_max_right _ _)]
  have h2 : ∫⁻ q in D, ENNReal.ofReal (C₁ * max (g q) 0) ^ (d + 1) =
      ENNReal.ofReal C₁ ^ (d + 1) *
        eLpNorm (fun q ↦ max (f q) 0) (d + 1 : ℕ) (volume.restrict D) ^ (d + 1) := by
    rw [hN, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun hDm fun q hq ↦ ?_
    simp only [hgf q (hDW hq)]
    rw [ENNReal.ofReal_mul hC₁.le, mul_pow]
  rw [max_eq_left hm0.le, ← ENNReal.pow_le_pow_left_iff d.succ_ne_zero]
  calc ENNReal.ofReal m ^ (d + 1)
      ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ ^ (d + 1) *
          eLpNorm (fun q ↦ max (f q) 0) (d + 1 : ℕ) (volume.restrict D) ^ (d + 1)) := by
        rw [← h2]
        exact h1
    _ ≤ ENNReal.ofReal (max 1 C₂) ^ (d + 1) * (ENNReal.ofReal C₁ ^ (d + 1) *
          eLpNorm (fun q ↦ max (f q) 0) (d + 1 : ℕ)
            (volume.restrict (parabolicContact a b u)) ^ (d + 1)) := by
        gcongr
        rw [← ENNReal.ofReal_pow (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((le_max_right 1 C₂).trans
          (le_self_pow₀ (le_max_left _ _) d.succ_ne_zero))
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_pow, mul_pow, mul_assoc]

/-- **Maximum principle.** A supersolution with `f ≤ 0` which is nonnegative on the parabolic
boundary is nonnegative. -/
theorem IsParabolicPucciSuper.nonneg (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hu : IsParabolicPucciSuper lam Lam f (Ioc a b ×ˢ ball 0 1) u)
    (hcont : ContinuousOn u (Icc a b ×ˢ closedBall 0 1))
    (hf : ∀ z ∈ Ioc a b ×ˢ ball (0 : 𝔼 d) 1, f z ≤ 0)
    (hinit : ∀ y ∈ closedBall (0 : 𝔼 d) 1, 0 ≤ u (a, y))
    (hlat : ∀ s ∈ Icc a b, ∀ y ∈ sphere (0 : 𝔼 d) 1, 0 ≤ u (s, y)) {z : ℝ × 𝔼 d}
    (hz : z ∈ Icc a b ×ˢ closedBall (0 : 𝔼 d) 1) : 0 ≤ u z := by
  obtain ⟨C, -, habp⟩ := abp hd hl hlL
  have h1 := habp a b u (fun _ ↦ 0) (hu.mono_rhs hf) hcont continuousOn_const hinit hlat z hz
  simp only [max_self] at h1
  rw [eLpNorm_fun_zero, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  linarith [le_max_left (-u z) 0]

end EllipticRegularity.Parabolic
