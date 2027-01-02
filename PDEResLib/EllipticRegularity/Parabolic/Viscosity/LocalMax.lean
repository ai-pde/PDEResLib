import PDEResLib.EllipticRegularity.Parabolic.Viscosity.WeakHarnack

/-!
# The local maximum principle for parabolic viscosity subsolutions

Let `𝓜⁺(D²u) − ∂ₜu ≥ f` in the viscosity sense in the cylinder `(t₀ − r², t₀] × B_r(x₀)`. For every
`p > 0` and `z` in the cylinder `[t₀ − (r/2)², t₀] × B̄_{r/2}(x₀)`,

  `u(z) ≤ C ((⨍ (u⁺)ᵖ)^{1/p} + r^{d/(d+1)} ‖f‖_{L^{d+1}})`,

with the average over the whole cylinder and `C = C(d, λ, Λ, p)`.

## Main results

* `exists_le_of_isParabolicPucciSub`.

## Proof outline

Multiply `u⁺` by a power of the distance to the parabolic boundary and take a maximum point `z₀`.
In a small cylinder which ends at `z₀`, the function `κ u(z₀) − u` is a nonnegative supersolution
with a small value at `z₀`. By the weak Harnack inequality `u ≥ u(z₀)/2` on half of an earlier
cylinder, which bounds `u(z₀)` by the integral of `(u⁺)ᵖ`.

## References

* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I*, Comm. Pure Appl.
  Math. 45 (1992), 27–76.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {lam Lam : ℝ} {u f : ℝ × (𝔼 d) → ℝ} {W : Set (ℝ × 𝔼 d)}

/-- A subsolution which is bounded above gives a nonnegative supersolution. -/
theorem IsParabolicPucciSub.isNonnegSuper (hu : IsParabolicPucciSub lam Lam f W u)
    (hf : ContinuousOn f W) {e m : ℝ}
    (hfe : eLpNorm f (d + 1 : ℕ) (volume.restrict W) ≤ ENNReal.ofReal e)
    (hm : ∀ z ∈ W, u z ≤ m) :
    IsNonnegSuper lam Lam W (fun z ↦ m - u z) (fun z ↦ -f z) e where
  super := by
    convert (isParabolicPucciSub_neg_iff.1 hu).affine one_pos m using 2 <;> ring
  continuousOn_rhs := hf.neg
  nonneg := fun z hz ↦ sub_nonneg.2 (hm z hz)
  norm_le := by
    rw [show (fun z ↦ -f z) = -f from rfl, eLpNorm_neg]
    exact hfe

/-- A supersolution which is bounded below gives a nonnegative supersolution. -/
theorem IsParabolicPucciSuper.isNonnegSuper (hu : IsParabolicPucciSuper lam Lam f W u)
    (hf : ContinuousOn f W) {e m : ℝ}
    (hfe : eLpNorm f (d + 1 : ℕ) (volume.restrict W) ≤ ENNReal.ofReal e)
    (hm : ∀ z ∈ W, m ≤ u z) :
    IsNonnegSuper lam Lam W (fun z ↦ u z - m) f e where
  super := by
    convert hu.affine one_pos (-m) using 2 <;> ring
  continuousOn_rhs := hf
  nonneg := fun z hz ↦ sub_nonneg.2 (hm z hz)
  norm_le := hfe

/-- **The local maximum principle**, normalized form. -/
private theorem exists_le_of_isParabolicPucciSub_core (hd : 0 < d) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {p : ℝ} (hp : 0 < p) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧ ∀ u f : ℝ × (𝔼 d) → ℝ,
      IsParabolicPucciSub lam Lam f (Ioc (-1) 0 ×ˢ ball 0 1) u →
      ContinuousOn f (Ioc (-1) 0 ×ˢ ball 0 1) →
      eLpNorm f (d + 1 : ℕ) (volume.restrict (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : 𝔼 d) 1)) ≤
        ENNReal.ofReal η →
      ∫⁻ q in Ioc (-1 : ℝ) 0 ×ˢ ball (0 : 𝔼 d) 1, ENNReal.ofReal (max (u q) 0 ^ p) ≤
        volume (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : 𝔼 d) 1) →
      ∀ z ∈ Icc (-(1 / 4) : ℝ) 0 ×ˢ closedBall (0 : 𝔼 d) (1 / 2), u z ≤ T := by
  obtain ⟨ε, C, κ, hε, hC, hκ, hκ4, hweak⟩ := exists_setLAverage_rpow_le (d := d) hd hl hlL
  obtain ⟨s, η, hs, hs1, hη, hT⟩ := exists_forall_le_of_setLAverage_sub_rpow_le
    (μ := (volume : Measure (ℝ × 𝔼 d))) hε hC hp (by positivity : (0 : ℝ) < (d + 2 : ℕ))
  have hs1' : 0 < 1 - s := sub_pos.2 hs1
  have hβ := volume_real_ball_pos d
  have hωt := volume_Ioc_prod_ball_ne_top (-1) 0 1 (0 : 𝔼 d)
  obtain ⟨T, hT0, hT⟩ := hT (4 * (κ * (1 - s)) ^ (d + 2) * volume.real (ball (0 : 𝔼 d) 1))
    (volume (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : 𝔼 d) 1)).toReal (1 / 4) (by positivity)
    (ENNReal.toReal_pos (volume_Ioc_prod_ball_ne_zero (by norm_num) one_pos _) hωt) (by norm_num)
  refine ⟨T, η, hT0, hη, fun u f hu hf hfη hI z hz ↦ ?_⟩
  have hK1 : Icc (-(3 / 4) : ℝ) 0 ×ˢ closedBall (0 : 𝔼 d) (3 / 4) ⊆ Ioc (-1) 0 ×ˢ ball 0 1 :=
    Set.prod_mono (fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩) (closedBall_subset_ball (by norm_num))
  -- `δ` is the distance to the parabolic boundary
  refine hT _ u (fun q ↦ min (3 / 4 - ‖q.2‖) (3 / 4 + q.1))
    (isCompact_Icc.prod (isCompact_closedBall (0 : 𝔼 d) (3 / 4)))
    (measurableSet_Icc.prod measurableSet_closedBall) (hu.1.mono hK1) (by fun_prop)
    (fun q hq ↦ le_min (by linarith [mem_closedBall_zero_iff.1 hq.2]) (by linarith [hq.1.1]))
    (fun q _ ↦ (min_le_left _ _).trans (by linarith [norm_nonneg q.2]))
    ((lintegral_mono_set hK1).trans (hI.trans_eq (ENNReal.ofReal_toReal hωt).symm))
    (fun z₀ hz₀ m hδ hm ↦ ?_) z
    (Set.prod_mono (Icc_subset_Icc_left (by norm_num)) (closedBall_subset_closedBall (by norm_num))
      hz) (le_min (by linarith [mem_closedBall_zero_iff.1 hz.2]) (by linarith [hz.1.1]))
  obtain ⟨δ, hδ'⟩ : ∃ δ, δ = min (3 / 4 - ‖z₀.2‖) (3 / 4 + z₀.1) := ⟨_, rfl⟩
  rw [← hδ'] at hδ hm ⊢
  have hδ1 : δ ≤ 3 / 4 - ‖z₀.2‖ := hδ'.trans_le (min_le_left _ _)
  have hδ2 : δ ≤ 3 / 4 + z₀.1 := hδ'.trans_le (min_le_right _ _)
  -- the weak Harnack inequality for `m - u` in the cylinder of size `ρ` at `z₀`
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - s) * δ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by nlinarith [norm_nonneg z₀.2]
  have hρ2 : ρ ^ 2 ≤ ρ := pow_le_of_le_one hρ0.le hρ1 two_ne_zero
  have hsδ : 0 < s * δ := by positivity
  have hPδ : ∀ q ∈ Ioc (z₀.1 - ρ ^ 2) z₀.1 ×ˢ ball z₀.2 ρ,
      s * δ ≤ 3 / 4 - ‖q.2‖ ∧ s * δ ≤ 3 / 4 + q.1 := fun q hq ↦
    ⟨by linarith [norm_le_norm_sub_add q.2 z₀.2, mem_ball_iff_norm.1 hq.2], by linarith [hq.1.1]⟩
  have hPK : Ioc (z₀.1 - ρ ^ 2) z₀.1 ×ˢ ball z₀.2 ρ ⊆
      Icc (-(3 / 4)) 0 ×ˢ closedBall 0 (3 / 4) := fun q hq ↦
    ⟨⟨by linarith [(hPδ q hq).2], hq.1.2.trans hz₀.1.2⟩,
      mem_closedBall_zero_iff.2 (by linarith [(hPδ q hq).1])⟩
  have hP1 := hPK.trans hK1
  have h1 := hweak _ _ η z₀ ρ hρ0 hη.le (IsParabolicPucciSub.isNonnegSuper (hu.mono hP1)
    (hf.mono hP1) ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hP1)).trans hfη)
    fun q hq ↦ hm q (hPK hq) (le_min (hPδ q hq).1 (hPδ q hq).2)) z₀
    ⟨⟨by linarith [sq_nonneg (κ * ρ)], le_rfl⟩, mem_closedBall_self (by positivity)⟩
  have hm0 : 0 ≤ m - u z₀ :=
    sub_nonneg.2 (hm z₀ hz₀ ((mul_le_of_le_one_left hδ.le hs1.le).trans_eq hδ'))
  have hκρ : κ * ρ ≤ 1 / 4 * ρ := by gcongr
  refine ⟨_, (Set.prod_mono (Ioc_subset_Ioc ?_ (by linarith [sq_nonneg (κ * ρ)]))
    (ball_subset_ball (by linarith))).trans hPK, volume_Ioc_prod_ball_ne_top _ _ _ _, ?_,
    h1.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · nlinarith [mul_pos hκ hρ0]
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      volume_ball_eq z₀.2 (by positivity : 0 < κ * ρ), Real.rpow_natCast,
      ← ENNReal.ofReal_mul (by linarith [sq_nonneg (κ * ρ)]), hρ]
    generalize 1 - s = θ
    exact (congrArg ENNReal.ofReal (by ring)).le
  · gcongr
    exact mul_le_of_le_one_left hη.le (Real.rpow_le_one hρ0.le hρ1 (by positivity))

/-- **The local maximum principle** for subsolutions, for every exponent `p > 0`. The number `a` is
an upper bound for the average `(⨍ (u⁺)ᵖ)^{1/p}` over the cylinder. -/
theorem exists_le_of_isParabolicPucciSub (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {p : ℝ}
    (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u f : ℝ × (𝔼 d) → ℝ) (e a : ℝ) (z₀ : ℝ × 𝔼 d) (r : ℝ), 0 < r → 0 ≤ e →
      0 ≤ a → IsParabolicPucciSub lam Lam f (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r) u →
      ContinuousOn f (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r) →
      eLpNorm f (d + 1 : ℕ) (volume.restrict (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r)) ≤
        ENNReal.ofReal e →
      ⨍⁻ q in Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r, ENNReal.ofReal (max (u q) 0 ^ p) ∂volume ≤
        ENNReal.ofReal (a ^ p) →
      ∀ z ∈ Icc (z₀.1 - (r / 2) ^ 2) z₀.1 ×ˢ closedBall z₀.2 (r / 2),
        u z ≤ C * (a + r ^ (d / (d + 1) : ℝ) * e) := by
  obtain ⟨T, η, hT, hη, hcore⟩ := exists_le_of_isParabolicPucciSub_core (d := d) hd hl hlL hp
  refine ⟨T * (1 + 1 / η), by positivity, fun u f e a z₀ r hr he ha hu hf hfe hI z hz ↦ ?_⟩
  have hpre : parabolicMap z₀ r ⁻¹' (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r) =
      Ioc (-1) 0 ×ˢ ball 0 1 := by
    rw [← preimage_parabolicMap_Ioc_prod_ball z₀ hr (-1) 0 1]
    simp [sub_eq_add_neg]
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r)) :=
    hf.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_ball)
  rw [← setLAverage_comp_parabolicMap z₀ hr, hpre, setLAverage_eq, ENNReal.div_le_iff
    (volume_Ioc_prod_ball_ne_zero (by norm_num) one_pos _) (volume_Ioc_prod_ball_ne_top _ _ _ _)]
    at hI
  obtain ⟨w, hw⟩ : ∃ w, parabolicMap z₀ r w = z := ⟨_, parabolicMap_div_smul z₀ z hr.ne'⟩
  have hw1 : w ∈ Icc (-(1 / 4) : ℝ) 0 ×ˢ closedBall (0 : 𝔼 d) (1 / 2) := by
    rw [← preimage_parabolicMap_Icc_prod_closedBall z₀ hr, mem_preimage, hw]
    convert hz using 3 <;> simp <;> ring
  -- the normalized estimate for `u / τ`
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add ha (by positivity)]
  refine le_ofReal_mul_add_of_forall_pos hT hη fun τ hτ hA hF ↦ ENNReal.ofReal_le_ofReal ?_
  have hv := (hu.comp_affine z₀ hr).affine (inv_pos.2 hτ) 0
  simp only [add_zero] at hv
  rw [hpre] at hv
  have h2 := hI.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha
    ((ENNReal.ofReal_le_ofReal_iff hτ.le).1 hA) hp.le)) _)
  rw [← setLIntegral_inv_mul_rpow_le_iff (measurableSet_Ioc.prod measurableSet_ball)
    (fun _ _ ↦ le_max_right _ _) hτ] at h2
  simp only [mul_max_of_nonneg _ _ (inv_nonneg.2 hτ.le), mul_zero] at h2
  have key := hcore _ _ hv (by
      rw [← hpre]
      exact continuousOn_const.mul (continuousOn_const.mul (hf.comp
        (contDiff_parabolicMap z₀ r (n := 0)).continuous.continuousOn fun _ hq ↦ hq)))
    (eLpNorm_inv_mul_le hτ (by
      rw [← hpre, eLpNorm_comp_parabolicMap z₀ hr hfm]
      refine le_trans ?_ hF
      rw [ENNReal.ofReal_mul (by positivity)]
      gcongr)) h2 w hw1
  rwa [hw, inv_mul_le_iff₀ hτ, mul_comm] at key

end EllipticRegularity.Parabolic
