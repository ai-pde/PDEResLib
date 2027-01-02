import PDEResLib.EllipticRegularity.Foundations.Mechanisms.ForwardDecay
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Harnack
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.LocalMaximum
import PDEResLib.EllipticRegularity.Parabolic.Viscosity.Positivity
import Mathlib.MeasureTheory.Integral.Average

/-!
# The weak Harnack inequality for parabolic viscosity supersolutions

Let `u ≥ 0` satisfy `𝓜⁻(D²u) − ∂ₜu ≤ f` in the viscosity sense in the cylinder
`(t₀ − r², t₀] × B_r(x₀)`. For `z` in the cylinder `[t₀ − (κr)², t₀] × B̄_{κr}(x₀)`,

  `(⨍ uᵖ)^{1/p} ≤ C (u(z) + r^{d/(d+1)} ‖f‖_{L^{d+1}})`,

where the average is over the earlier cylinder `(t₀ − 13(κr)², t₀ − 9(κr)²] × B_{κr}(x₀)` and `p`,
`κ`, `C` depend on `d, λ, Λ`. The second cylinder reaches the final time `t₀`.

## Main results

* `spreadsForward_of_isNonnegSuper`: the sublevel sets of `u` spread forward in time.
* `exists_setLAverage_rpow_le`: the weak Harnack inequality.

## References

* N. V. Krylov, M. V. Safonov, *A property of the solutions of parabolic equations with measurable
  coefficients*, Mathematics of the USSR-Izvestiya 16 (1981), 151–164.
* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I*, Communications on
  Pure and Applied Mathematics 45 (1992), 27–76.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {lam Lam : ℝ}

/-- **The sublevel sets of nonnegative supersolutions spread forward in time**, with constants which
allow arbitrarily large later cylinders. -/
theorem spreadsForward_of_isNonnegSuper (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ < 1 ∧ ∀ ρ T : ℝ, 0 ≤ T → ∃ M ε₀ R : ℝ, 1 < M ∧ 0 < ε₀ ∧ 1 ≤ R ∧
      ∀ (W : Set (ℝ × 𝔼 d)) (u f : ℝ × (𝔼 d) → ℝ), IsNonnegSuper lam Lam W u f ε₀ →
        SpreadsForward W (fun t ↦ {z | u z ≤ t}) μ₀ M T ρ R := by
  obtain ⟨μ₀, hμ₀, h⟩ := exists_le_forward_of_measure_le (d := d) hd hl hlL
  refine ⟨min μ₀ (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun ρ T hT ↦ ?_⟩
  obtain ⟨M, ε₀, R, hM, hε₀, hR, hfor⟩ := h ρ T hT
  refine ⟨2 * M, ε₀, R, by linarith, hε₀, hR,
    fun W u f hu t s t₀ x₀ ht hs hs1 hmeas t' ht' hW y hy hcon ↦ ?_⟩
  have h1 := hfor W u f ε₀ (2 * t) s t₀ x₀ hε₀.le (by linarith) hs hs1 (by nlinarith) hu (by
    rw [← mul_assoc, mul_comm M]
    refine hmeas.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact min_le_left _ _) t' ht' hW y hy
  have h2 : u (t', y) ≤ t := hcon
  linarith

/-- **Integrability of a small power** in the unit cylinder, for supersolutions with `u ≤ 1` at one
later point. -/
theorem exists_lintegral_rpow_le (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ p C ε₀ R : ℝ, 0 < p ∧ 0 < C ∧ 0 < ε₀ ∧ 1 ≤ R ∧ ∀ (u f : ℝ × (𝔼 d) → ℝ) (z : ℝ × 𝔼 d),
      z ∈ Icc 2 3 ×ˢ closedBall (unitCenter d) 1 →
      IsNonnegSuper lam Lam (Icc (-1) z.1 ×ˢ closedBall (unitCenter d) R) u f ε₀ → u z ≤ 1 →
      ∫⁻ q in (parabolicUnitCube d).top, ENNReal.ofReal (u q ^ p) ≤ ENNReal.ofReal C := by
  obtain ⟨μ₀, hμ₀, hμ₀1, hspread⟩ := spreadsForward_of_isNonnegSuper (d := d) hd hl hlL
  obtain ⟨T₀, hT₀, hdecay⟩ := exists_volume_sdiff_le_rpow_of_spreadsForward (d := d) hμ₀ hμ₀1
  obtain ⟨M, ε₀, R, hM, hε₀, hR, hs⟩ := hspread (2 * d + 1) (max T₀ 4) (by positivity)
  obtain ⟨ε, C, hε, hC, hdec⟩ := hdecay M (max T₀ 4) (2 * d + 1) R hM (le_max_left _ _) le_rfl
    (by linarith)
  obtain ⟨C', hC', hlayer⟩ := setLIntegral_rpow_le_of_measure_gt_le
    (μ := (volume : Measure (ℝ × 𝔼 d))) hε hC
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨ε / 2, C', ε₀, R + d, by positivity, hC', hε₀, by linarith, fun u f z hz hu huz ↦ ?_⟩
  set Q₀ := (parabolicUnitCube d).top
  have hQ₀m : MeasurableSet Q₀ := measurableSet_parabolicDyadicCube 0 0 0
  have hQ₀v : volume Q₀ = 1 := (volume_parabolicDyadicCube 0 0 0).trans (by simp)
  have hQ₀W : Q₀ ⊆ Icc (-1) z.1 ×ˢ closedBall (unitCenter d) (R + d) := fun q hq ↦ by
    obtain ⟨h1, h2⟩ : q ∈ parabolicDyadicCube 0 0 0 := hq
    simp only [Int.cast_zero, zero_add, pow_zero, div_one, neg_zero] at h1
    have h3 := norm_sub_le_of_mem_dyadicCube h2 (dyadicCenter_mem 0 (0 : Fin d → ℤ))
    rw [pow_zero, inv_one, mul_one] at h3
    exact ⟨⟨h1.1.le, h1.2.trans (by linarith [hz.1.1])⟩,
      mem_closedBall_iff_norm.2 (h3.trans (by linarith))⟩
  -- a measurable function which agrees with `u` on the unit cylinder
  classical
  set U : ℝ × (𝔼 d) → ℝ := Q₀.piecewise u 0
  have hUm : Measurable U :=
    (hu.super.1.mono hQ₀W).measurable_piecewise continuousOn_const hQ₀m
  have hUu : ∀ q ∈ Q₀, U q = u q := fun q hq ↦ piecewise_eq_of_mem _ _ _ hq
  have h1 := hdec _ (fun t ↦ {z | u z ≤ t}) (hs _ u f hu) (fun t _ ↦ by
    have h2 : Q₀ ∩ {z | u z ≤ t} = Q₀ ∩ {z | U z ≤ t} := by
      ext q
      exact and_congr_right fun hq ↦ by rw [mem_ofPred_eq, mem_ofPred_eq, hUu q hq]
    rw [h2]
    exact hQ₀m.inter (measurableSet_le hUm measurable_const))
    (fun s t hst q hq ↦ le_trans hq hst)
    ⟨z, ⟨⟨hz.1.1, hz.1.2.trans (by linarith [le_max_right T₀ 4])⟩,
      closedBall_subset_closedBall (by linarith) hz.2⟩, huz, subset_rfl⟩
  have h2 := hlayer Q₀ U hQ₀m hUm (fun q hq ↦ (hu.nonneg q (hQ₀W hq)).trans_eq (hUu q hq).symm)
    fun t ht ↦ by
      rw [hQ₀v, mul_one]
      refine (measure_mono fun q hq ↦ ?_).trans (h1 t ht)
      exact ⟨hq.1, not_le.2 (hq.2.trans_eq (hUu q hq.1))⟩
  rw [hQ₀v, mul_one] at h2
  exact (setLIntegral_congr_fun hQ₀m fun q hq ↦ by simp only [hUu q hq]).trans_le h2

/-- Averages under the parabolic affine map. -/
theorem setLAverage_comp_parabolicMap (z₀ : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r) (A : Set (ℝ × 𝔼 d))
    (g : ℝ × (𝔼 d) → ℝ≥0∞) :
    ⨍⁻ q in parabolicMap z₀ r ⁻¹' A, g (parabolicMap z₀ r q) ∂volume = ⨍⁻ q in A, g q ∂volume := by
  have he := measurableEmbedding_parabolicMap z₀ hr
  have h1 : Measure.map (parabolicMap z₀ r) volume =
      ENNReal.ofReal (r ^ (-(d + 2 : ℝ))) • volume := (parabolic d).map_measure z₀ r hr
  have h0 : ENNReal.ofReal (r ^ (-(d + 2 : ℝ))) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [setLAverage_eq, setLAverage_eq, volume_preimage_parabolicMap z₀ hr, ← he.lintegral_map,
    ← he.restrict_map, h1, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ENNReal.mul_div_mul_left _ _ h0 ENNReal.ofReal_ne_top]

/-- **The weak Harnack inequality.** -/
theorem exists_setLAverage_rpow_le (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ p C κ : ℝ, 0 < p ∧ 0 < C ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ (u f : ℝ × (𝔼 d) → ℝ) (e : ℝ)
      (z₀ : ℝ × 𝔼 d) (r : ℝ), 0 < r → 0 ≤ e →
      IsNonnegSuper lam Lam (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r) u f e →
      ∀ z ∈ Icc (z₀.1 - (κ * r) ^ 2) z₀.1 ×ˢ closedBall z₀.2 (κ * r),
        ⨍⁻ q in Ioc (z₀.1 - 13 * (κ * r) ^ 2) (z₀.1 - 9 * (κ * r) ^ 2) ×ˢ ball z₀.2 (κ * r),
          ENNReal.ofReal (u q ^ p) ∂volume ≤
            ENNReal.ofReal ((C * (u z + r ^ (d / (d + 1) : ℝ) * e)) ^ p) := by
  obtain ⟨p, C, ε₀, R, hp, hC, hε₀, hR, hunit⟩ := exists_lintegral_rpow_le (d := d) hd hl hlL
  -- the measure of the central cylinder
  have hω0 := volume_Ioc_prod_ball_ne_zero (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2) (unitCenter d)
  have hωt := volume_Ioc_prod_ball_ne_top (-1) 0 (1 / 2) (unitCenter d)
  set ω : ℝ≥0∞ := volume (Ioc (-1 : ℝ) 0 ×ˢ ball (unitCenter d) (1 / 2))
  have hωr : 0 < ω.toReal := ENNReal.toReal_pos hω0 hωt
  have hR0 : 0 < R := by linarith
  have hκ4 : 1 / (4 * R) ≤ 1 / 4 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  refine ⟨p, (C / ω.toReal) ^ (1 / p) * (1 + 1 / ε₀), 1 / (4 * R), hp, by positivity,
    by positivity, hκ4, fun u f e z₀ r hr he hu z hz ↦ ?_⟩
  -- the scale `2σ`, `σ = r/(4R)`, and the base point of the change of variables
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 1 / (4 * R) * r := ⟨_, rfl⟩
  rw [← hσ] at hz ⊢
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσr : σ ≤ 1 / 4 * r := by rw [hσ]; gcongr
  have hRσ : 2 * σ * R = r / 2 := by rw [hσ]; field_simp; norm_num
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hσ2r : 16 * σ ^ 2 ≤ r ^ 2 := by nlinarith
  have h2σ : 0 < 2 * σ := by positivity
  set z₁ : ℝ × 𝔼 d := (z₀.1 - 9 * σ ^ 2, z₀.2 - (2 * σ) • unitCenter d) with hz₁
  have hz₁2 : z₁.2 + (2 * σ) • unitCenter d = z₀.2 := sub_add_cancel _ _
  have hpre : parabolicMap z₁ (2 * σ) ⁻¹'
      (Ioc (z₀.1 - 13 * σ ^ 2) (z₀.1 - 9 * σ ^ 2) ×ˢ ball z₀.2 σ) =
      Ioc (-1 : ℝ) 0 ×ˢ ball (unitCenter d) (1 / 2) := by
    rw [← preimage_parabolicMap_Ioc_prod_ball z₁ h2σ (-1) 0 (1 / 2), hz₁2]
    congr 4 <;> (try simp only [hz₁]) <;> ring
  obtain ⟨w, hw⟩ : ∃ w, parabolicMap z₁ (2 * σ) w = z := ⟨_, parabolicMap_div_smul z₁ z h2σ.ne'⟩
  have hw1 : w ∈ Icc (2 : ℝ) 3 ×ˢ closedBall (unitCenter d) 1 := by
    rw [← preimage_parabolicMap_Icc_prod_closedBall z₁ h2σ, mem_preimage, hw, hz₁2]
    exact Set.prod_mono (Icc_subset_Icc (by simp only [hz₁]; linarith)
      (by simp only [hz₁]; linarith)) (closedBall_subset_closedBall (by linarith)) hz
  have hsub : Icc (-1) w.1 ×ˢ closedBall (unitCenter d) R ⊆
      parabolicMap z₁ (2 * σ) ⁻¹' (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r) := by
    rw [← preimage_parabolicMap_Icc_prod_closedBall z₁ h2σ, hz₁2, hRσ]
    refine preimage_mono (Set.prod_mono (fun s hs ↦ ⟨?_, hs.2.trans ?_⟩)
      (closedBall_subset_ball (by linarith)))
    · refine lt_of_lt_of_le ?_ hs.1
      simp only [hz₁]
      linarith
    · exact (congrArg Prod.fst hw).trans_le hz.1.2
  have huz : 0 ≤ u z := hw ▸ hu.nonneg _
    (hsub ⟨⟨by linarith [hw1.1.1], le_rfl⟩, closedBall_subset_closedBall hR hw1.2⟩)
  -- the normalized estimate for `u / τ`
  refine le_ofReal_rpow_of_rpow_one_div_le hp (by positivity)
    ((le_ofReal_mul_add_of_forall_pos (K := (C / ω.toReal) ^ (1 / p)) (A := ENNReal.ofReal (u z))
      (F := ENNReal.ofReal (r ^ (d / (d + 1) : ℝ) * e)) (by positivity) hε₀
      fun τ hτ hA hF ↦ ?_).trans_eq
      (by rw [← ENNReal.ofReal_add huz (by positivity), ← ENNReal.ofReal_mul (by positivity)]))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hA hF
  have htop : Ioc (-1 : ℝ) 0 ×ˢ ball (unitCenter d) (1 / 2) ⊆ (parabolicUnitCube d).top :=
    Set.prod_mono (fun s hs ↦ by simpa using hs) fun y hy ↦
      ball_dyadicCenter_subset 0 0 (by simpa using hy)
  have key := (lintegral_mono_set htop).trans (hunit _ _ w hw1
    (((hu.rescale z₁ h2σ hτ).mono hsub).mono_bound (by
      rw [inv_mul_le_iff₀ hτ, mul_comm τ]
      refine le_trans ?_ hF
      gcongr
      linarith)) (by rwa [hw, inv_mul_le_one₀ hτ]))
  rw [setLIntegral_inv_mul_rpow_le_iff (measurableSet_Ioc.prod measurableSet_ball) (fun q hq ↦
      hu.nonneg _ (hsub ⟨⟨hq.1.1.le, hq.1.2.trans (by linarith [hw1.1.1])⟩,
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hq.2)⟩)) hτ,
    ← ENNReal.ofReal_mul (by positivity)] at key
  rw [← setLAverage_comp_parabolicMap z₁ h2σ, hpre, setLAverage_eq]
  refine (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right key _) (by positivity)).trans_eq ?_
  rw [show volume (Ioc (-1 : ℝ) 0 ×ˢ ball (unitCenter d) (1 / 2)) = ENNReal.ofReal ω.toReal from
      (ENNReal.ofReal_toReal hωt).symm, ← ENNReal.ofReal_div_of_pos hωr,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), mul_div_assoc,
    Real.mul_rpow (by positivity) (by positivity), one_div, Real.rpow_rpow_inv hτ.le hp.ne',
    mul_comm]

end EllipticRegularity.Parabolic
