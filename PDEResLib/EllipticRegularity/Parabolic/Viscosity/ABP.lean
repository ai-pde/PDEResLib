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

/-- **Size of an affine function from its half-spaces.** Let `α ≥ −|v| r` and `B ≥ 0`. If `8h ≤ B`
whenever `h > 0` and `h ≤ α + ⟪v, y⟫` on the part of `B_{7r}` in a half-space `{⟪ν, y⟫ ≥ 2r}`,
`|ν| = 1`, then `|v| r ≤ B` and `|α| ≤ B`. -/
private theorem norm_mul_le_and_abs_le_of_halfspace (hd : 0 < d) {v : 𝔼 d} {α r B : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hα : -(‖v‖ * r) ≤ α)
    (h : ∀ (ν : 𝔼 d) (h : ℝ), ‖ν‖ = 1 → 0 < h →
      (∀ y : 𝔼 d, ‖y‖ < 7 * r → 2 * r ≤ ⟪ν, y⟫ → h ≤ α + ⟪v, y⟫) → 8 * h ≤ B) :
    ‖v‖ * r ≤ B ∧ |α| ≤ B := by
  have hv : 8 * (‖v‖ * r) ≤ B := by
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rwa [← h0, zero_mul, mul_zero]
    refine h (‖v‖⁻¹ • v) (‖v‖ * r) ?_ (by positivity) fun y _ h2 ↦ ?_
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · rw [real_inner_smul_left, le_inv_mul_iff₀ h0] at h2
      linarith
  have hv0 : 0 ≤ ‖v‖ * r := by positivity
  refine ⟨by linarith, abs_le.2 ⟨by linarith, ?_⟩⟩
  by_contra! hcon
  have h1 := h (EuclideanSpace.single ⟨0, hd⟩ 1) (α / 8) (by simp) (by linarith) fun y hy _ ↦ by
    have h2 := (abs_le.1 (abs_real_inner_le_norm v y)).1
    have h3 : ‖v‖ * ‖y‖ ≤ ‖v‖ * (7 * r) := by gcongr
    linarith
  linarith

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
  rw [lt_min_iff, lt_div_iff₀' (by linarith)] at hr1
  have hr2 : 0 < r ^ 2 := by positivity
  have hKr : K * r ^ 2 ≤ K * r := by gcongr; nlinarith [hr1.1]
  have hKr0 : 0 < K * r := by positivity
  obtain ⟨hz₀t, hz₀x⟩ := hδD z₀ hz₀
  have hballs : ball z₀.2 (7 * r) ⊆ ball (0 : 𝔼 d) 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith [hr1.2])
  have hat : ∀ s ∈ Icc (z₀.1 - K * r ^ 2) z₀.1, a < s := fun s hs ↦ by linarith [hs.1, hr1.2]
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA z₀ (mem_closedBall_self (by positivity)))
  have hsum : ∀ y : 𝔼 d, u z₁ + ⟪p₁, y - z₁.2⟫ = innerSL ℝ p₀ y + (u z₀ - ⟪p₀, z₀.2⟫) +
      (u z₁ + ⟪p₁, z₀.2 - z₁.2⟫ - u z₀ + ⟪p₁ - p₀, y - z₀.2⟫) := fun y ↦ by
    simp only [innerSL_apply_apply, inner_sub_right, inner_sub_left]
    ring
  have hsum₀ : ∀ y : 𝔼 d, u z₀ + ⟪p₀, y - z₀.2⟫ = innerSL ℝ p₀ y + (u z₀ - ⟪p₀, z₀.2⟫) :=
    fun y ↦ by
      rw [innerSL_apply_apply, inner_sub_right]
      ring
  have hα : -(‖p₁ - p₀‖ * r) ≤ u z₁ + ⟪p₁, z₀.2 - z₁.2⟫ - u z₀ := by
    have h1 : u z₀ + ⟪p₀, z₁.2 - z₀.2⟫ ≤ u z₁ := hp₀ z₁.1 ⟨hz₁.1.1.1, ht.2⟩ z₁.2 hz₁.1.2
    have h2 := hsum z₁.2
    rw [sub_self, inner_zero_right, ← hsum₀] at h2
    have h3 := (real_inner_le_norm (p₁ - p₀) (z₁.2 - z₀.2)).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    linarith
  have key := norm_mul_le_and_abs_le_of_halfspace hd hr (by positivity : 0 ≤ A * r ^ 2) hα
    fun ν h hν hh hH ↦ by
    -- the barrier lemma
    obtain ⟨q, hq, hfq⟩ := hbar u f _ (innerSL ℝ p₀) (u z₀ - ⟪p₀, z₀.2⟫) z₀.1 z₁.1 r h z₀.2 ν hu hr
      hh hν ht.1 ht.2
      (prod_mono (fun s hs ↦ ⟨hat s hs, hs.2.trans hz₀.1.1.2⟩) hballs)
      (fun q hq ↦ (hsum₀ q.2).symm.trans_le
        (hp₀ q.1 ⟨(hat _ hq.1).le, hq.1.2⟩ q.2 (ball_subset_closedBall (hballs hq.2))))
      (by rw [← hsum₀, sub_self, inner_zero_right, add_zero]) fun s hs y hy h2 ↦ by
        linarith [hsum y, hH (y - z₀.2) (mem_ball_iff_norm.1 hy) h2,
          hp₁ s ⟨(hat s ⟨hs.1, hs.2.trans ht.2⟩).le, hs.2⟩ y (ball_subset_closedBall (hballs hy))]
    have h1 := hA q (by
      rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le]
      exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [mem_ball.1 hq.2]⟩)
    have h2 := (mul_le_mul_of_nonneg_left (hfq.trans (le_max_left _ 0))
      (by positivity : 0 ≤ 8 / κ)).trans h1
    have h3 : 8 / κ * (κ * h / r ^ 2) = 8 * h / r ^ 2 := by field_simp
    rwa [h3, div_le_iff₀ hr2] at h2
  refine ⟨le_of_mul_le_mul_right (key.1.trans_eq (by ring)) hr, key.2⟩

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
  have hm0 : 0 < -u z := neg_pos.2 h
  -- a continuous extension of `f`
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (isClosed_Icc.prod isClosed_closedBall)
    ⟨(Icc a b ×ˢ closedBall (0 : 𝔼 d) 1).domRestrict f, hf.domRestrict⟩
  have hgf : ∀ q ∈ Icc a b ×ˢ closedBall (0 : 𝔼 d) 1, g q = f q :=
    fun q hq ↦ congrArg (fun F ↦ F ⟨q, hq⟩) hg
  have hsub : Ioc a b ×ˢ ball (0 : 𝔼 d) 1 ⊆ Icc a b ×ˢ closedBall (0 : 𝔼 d) 1 :=
    Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have h1 := hcov a b (-u z) M u (fun q ↦ C₁ * max (g q) 0) hcont hinit hm0
    ⟨z, hz, (neg_neg _).symm⟩ hM.le (by fun_prop) (fun q ↦ by positivity)
    (hvar a b _ u g (hu.mono_rhs fun q hq ↦ (hgf q (hsub hq)).ge) hcont hinit hlat hm0)
  -- the deep contact set is contained in the contact set
  have hDS : deepContact a b u (-u z) ⊆ parabolicContact a b u := fun q hq ↦ by
    obtain ⟨δ, hδ, hδD⟩ := exists_forall_deepContact hcont hinit hlat hm0
    obtain ⟨h2, h3⟩ := hδD q hq
    obtain ⟨p, -, hp⟩ := hq.2.2
    exact ⟨⟨⟨by linarith, hq.1.1.2⟩, mem_ball_zero_iff.2 (by linarith)⟩, by linarith [hq.2.1],
      p, hp⟩
  have hDm : MeasurableSet (deepContact a b u (-u z)) := (isCompact_deepContact hcont).measurableSet
  have h2 : ∫⁻ q in deepContact a b u (-u z), ENNReal.ofReal (C₁ * max (g q) 0) ^ (d + 1) =
      ENNReal.ofReal C₁ ^ (d + 1) * eLpNorm (fun q ↦ max (f q) 0) (d + 1 : ℕ)
        (volume.restrict (deepContact a b u (-u z))) ^ (d + 1) := by
    rw [eLpNorm_max_zero_pow_eq_lintegral d.succ_ne_zero
      ((hf.mono fun q (hq : q ∈ deepContact a b u _) ↦ hq.1).aestronglyMeasurable hDm),
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun hDm fun q hq ↦ ?_
    simp only [hgf q hq.1]
    rw [ENNReal.ofReal_mul hC₁.le, mul_pow]
  rw [h2] at h1
  rw [max_eq_left hm0.le, ← ENNReal.pow_le_pow_left_iff d.succ_ne_zero,
    ENNReal.ofReal_mul (by positivity), mul_assoc, mul_pow, mul_pow]
  refine h1.trans (mul_le_mul' ?_ ?_)
  · rw [← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((le_max_right 1 C₂).trans
      (le_self_pow₀ (le_max_left _ _) d.succ_ne_zero))
  · gcongr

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
