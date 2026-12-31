import PDEResLib.EllipticRegularity.Foundations.Mechanisms.ForwardDecay
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Harnack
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
    have h2 : {z | z ∈ Ioc (t₀ - s ^ 2) t₀ ×ˢ ball x₀ (s / 2) ∧ u z ≤ M * (2 * t)} =
        Ioc (t₀ - s ^ 2) t₀ ×ˢ ball x₀ (s / 2) ∩ {z | u z ≤ 2 * M * t} := by
      ext z
      rw [show M * (2 * t) = 2 * M * t by ring]
      rfl
    rw [h2]
    refine hmeas.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact min_le_left _ _) t' ht' hW y hy
  have h3 : u (t', y) ≤ t := hcon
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
  set Q₀ := (parabolicUnitCube d).top with hQ₀
  have hQ₀m : MeasurableSet Q₀ := measurableSet_parabolicDyadicCube 0 0 0
  have hQ₀v : volume Q₀ = 1 := by
    change volume (parabolicDyadicCube 0 0 0) = 1
    rw [parabolicDyadicCube, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      volume_dyadicCube]
    simp
  set W := Icc (-1) z.1 ×ˢ closedBall (unitCenter d) (R + d) with hW
  have hQ₀W : Q₀ ⊆ W := fun q hq ↦ by
    have h1 : q ∈ parabolicDyadicCube 0 0 0 := hq
    have h2 := h1.1
    simp only [Int.cast_zero, zero_add, pow_zero, div_one, neg_zero] at h2
    refine ⟨⟨h2.1.le, h2.2.trans (by linarith [hz.1.1])⟩, ?_⟩
    have h3 := norm_sub_le_of_mem_dyadicCube h1.2 (dyadicCenter_mem 0 (0 : Fin d → ℤ))
    rw [pow_zero, inv_one, mul_one] at h3
    rw [mem_closedBall, dist_eq_norm]
    linarith
  -- a measurable function which agrees with `u` on the unit cylinder
  classical
  set U : ℝ × (𝔼 d) → ℝ := Q₀.piecewise u 0 with hU
  have hUm : Measurable U :=
    (hu.super.1.mono hQ₀W).measurable_piecewise continuousOn_const hQ₀m
  have hUu : ∀ q ∈ Q₀, U q = u q := fun q hq ↦ piecewise_eq_of_mem _ _ _ hq
  have h1 := hdec W (fun t ↦ {z | u z ≤ t}) (hs W u f hu) (fun t _ ↦ by
    have h2 : Q₀ ∩ {z | u z ≤ t} = Q₀ ∩ {z | U z ≤ t} := by
      ext q
      constructor
      · rintro ⟨h3, h4⟩
        exact ⟨h3, by simpa only [mem_ofPred_eq, hUu q h3] using h4⟩
      · rintro ⟨h3, h4⟩
        exact ⟨h3, by simpa only [mem_ofPred_eq, hUu q h3] using h4⟩
    rw [h2]
    exact hQ₀m.inter (measurableSet_le hUm measurable_const))
    (fun s t hst q hq ↦ le_trans hq hst)
    ⟨z, ⟨⟨hz.1.1, hz.1.2.trans (by linarith [le_max_right T₀ 4])⟩,
      closedBall_subset_closedBall (by linarith) hz.2⟩, huz, subset_rfl⟩
  have h2 := hlayer Q₀ U hQ₀m hUm (fun q hq ↦ by
    rw [hUu q hq]
    exact hu.nonneg q (hQ₀W hq)) (fun t ht ↦ by
    rw [hQ₀v, mul_one]
    have h4 : {q | q ∈ Q₀ ∧ t < U q} ⊆ Q₀ \ {z | u z ≤ t} := fun q hq ↦ by
      have h3 := hq.2
      rw [hUu q hq.1] at h3
      exact ⟨hq.1, not_le.2 h3⟩
    exact (measure_mono h4).trans (h1 t ht))
  rw [hQ₀v, mul_one] at h2
  refine le_trans (le_of_eq ?_) h2
  exact setLIntegral_congr_fun hQ₀m fun q hq ↦ by simp only [hUu q hq]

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
  set ω : ℝ≥0∞ := volume (Ioc (-1 : ℝ) 0 ×ˢ ball (unitCenter d) (1 / 2)) with hω
  have hω0 : ω ≠ 0 := by
    rw [hω, Measure.volume_eq_prod, Measure.prod_prod]
    exact mul_ne_zero (by simp) (measure_ball_pos _ _ (by norm_num)).ne'
  have hωt : ω ≠ ∞ := by
    rw [hω, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
  have hωr : 0 < ω.toReal := ENNReal.toReal_pos hω0 hωt
  set K : ℝ := (C / ω.toReal) ^ (1 / p) with hK
  have hK0 : 0 < K := by positivity
  have hKp : K ^ p = C / ω.toReal := by
    rw [hK, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  have hR0 : 0 < R := by linarith
  refine ⟨p, K * (1 + 1 / ε₀), 1 / (4 * R), hp, by positivity, by positivity, ?_,
    fun u f e z₀ r hr he hu z hz ↦ ?_⟩
  · rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  set κ : ℝ := 1 / (4 * R) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ4 : κ ≤ 1 / 4 := by
    rw [hκ, one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  set σ : ℝ := 2 * (κ * r) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσr : σ ≤ r / 2 := by
    have : κ * r ≤ 1 / 4 * r := by gcongr
    linarith
  have hRσ : R * σ = r / 2 := by rw [hσ, hκ]; field_simp; norm_num
  have hσ2 : σ ^ 2 = 4 * (κ * r) ^ 2 := by rw [hσ]; ring
  have hσ2r : σ ^ 2 ≤ r ^ 2 / 4 := by nlinarith
  set γ : ℝ := d / (d + 1) with hγ
  have hrγ : 0 < r ^ γ := by positivity
  set F := parabolicMap (z₀.1 - 9 * (κ * r) ^ 2, z₀.2 - σ • unitCenter d) σ with hF
  have hF2 : ∀ (s : ℝ) (y : 𝔼 d), F (s, y) =
      (z₀.1 - 9 * (κ * r) ^ 2 + σ ^ 2 * s, z₀.2 + σ • (y - unitCenter d)) := fun s y ↦ by
    simp only [hF, parabolicMap]
    ext1
    · rfl
    · simp only [smul_sub]
      abel
  set b : ℝ := (z.1 - (z₀.1 - 9 * (κ * r) ^ 2)) / σ ^ 2 with hb
  set y₀ : 𝔼 d := unitCenter d + σ⁻¹ • (z.2 - z₀.2) with hy₀
  have hFz : F (b, y₀) = z := by
    rw [hF2, hb, hy₀, mul_div_cancel₀ _ (by positivity), add_sub_cancel_left, smul_smul,
      mul_inv_cancel₀ hσ0.ne', one_smul]
    ext1
    · simp
    · simp
  have hσ20 : 0 < σ ^ 2 := by positivity
  have hb2 : 2 ≤ b := by
    rw [hb, le_div_iff₀ hσ20]
    linarith [hz.1.1]
  have hb3 : b ≤ 3 := by
    rw [hb, div_le_iff₀ hσ20]
    linarith [hz.1.2]
  have hy₀1 : y₀ ∈ closedBall (unitCenter d) 1 := by
    rw [mem_closedBall, dist_eq_norm, hy₀, add_sub_cancel_left, norm_smul, norm_inv,
      Real.norm_of_nonneg hσ0.le, inv_mul_le_iff₀ hσ0, ← dist_eq_norm]
    refine (mem_closedBall.1 hz.2).trans ?_
    rw [hσ]
    linarith [mul_pos hκ0 hr]
  have hsub : Icc (-1) b ×ˢ closedBall (unitCenter d) R ⊆
      F ⁻¹' (Ioc (z₀.1 - r ^ 2) z₀.1 ×ˢ ball z₀.2 r) := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    rw [mem_preimage, hF2]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h1 : σ ^ 2 * -1 ≤ σ ^ 2 * s := by gcongr; exact hs.1
      have h2 : 0 < r ^ 2 := by positivity
      simp only
      linarith
    · have h1 : σ ^ 2 * s ≤ σ ^ 2 * b := by gcongr; exact hs.2
      rw [hb, mul_div_cancel₀ _ hσ20.ne'] at h1
      simp only
      linarith [hz.1.2]
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ0.le]
      have h1 : σ * ‖y - unitCenter d‖ ≤ σ * R := by
        gcongr
        rw [← dist_eq_norm]
        exact hy
      linarith
  have huz : 0 ≤ u z := by
    rw [← hFz]
    exact hu.nonneg _ (hsub ⟨⟨by linarith, le_rfl⟩, closedBall_subset_closedBall hR hy₀1⟩)
  set Q := Ioc (z₀.1 - 13 * (κ * r) ^ 2) (z₀.1 - 9 * (κ * r) ^ 2) ×ˢ ball z₀.2 (κ * r) with hQ
  have hpre : F ⁻¹' Q = Ioc (-1 : ℝ) 0 ×ˢ ball (unitCenter d) (1 / 2) := by
    ext ⟨s, y⟩
    rw [mem_preimage, hF2, hQ, mem_prod, mem_prod]
    refine and_congr ?_ ?_
    · simp only [mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> nlinarith
      · rintro ⟨h1, h2⟩
        constructor <;> nlinarith
    · rw [mem_ball, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hσ0.le, dist_eq_norm, hσ]
      have := mul_pos hκ0 hr
      constructor <;> intro h <;> nlinarith
  have hprecube : F ⁻¹' Q ⊆ (parabolicUnitCube d).top := by
    rw [hpre]
    refine Set.prod_mono (fun s hs ↦ ?_) fun y hy ↦ ball_dyadicCenter_subset 0 0 (by simpa using hy)
    simpa using hs
  -- the bound with a number `τ` larger than the right-hand side
  have key : ∀ τ : ℝ, u z + r ^ γ * e / ε₀ < τ →
      ⨍⁻ q in Q, ENNReal.ofReal (u q ^ p) ∂volume ≤ ENNReal.ofReal ((K * τ) ^ p) := by
    intro τ hτ
    have hre : 0 ≤ r ^ γ * e / ε₀ := by positivity
    have hτ0 : 0 < τ := by linarith
    have hv := ((hu.rescale _ hσ0 hτ0).mono hsub).mono_bound (e' := ε₀) (by
      rw [inv_mul_le_iff₀ hτ0]
      have h1 : σ ^ γ ≤ r ^ γ := Real.rpow_le_rpow hσ0.le (by linarith) (by positivity)
      have h2 : r ^ γ * e < τ * ε₀ := by
        rw [← div_lt_iff₀ hε₀]
        linarith
      calc σ ^ γ * e ≤ r ^ γ * e := by gcongr
        _ ≤ _ := h2.le)
    have h1 := hunit _ _ (b, y₀) ⟨⟨hb2, hb3⟩, hy₀1⟩ hv (by
      change τ⁻¹ * u (F (b, y₀)) ≤ 1
      rw [hFz, inv_mul_le_one₀ hτ0]
      linarith)
    have h2 : ∀ q ∈ F ⁻¹' Q, 0 ≤ u (F q) := fun q hq ↦ by
      rw [hpre] at hq
      refine hu.nonneg _ (hsub ⟨⟨hq.1.1.le, hq.1.2.trans (by linarith)⟩, ?_⟩)
      exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hq.2)
    have hFQm : MeasurableSet (F ⁻¹' Q) := by
      rw [hpre]
      exact measurableSet_Ioc.prod measurableSet_ball
    rw [← setLAverage_comp_parabolicMap (z₀.1 - 9 * (κ * r) ^ 2, z₀.2 - σ • unitCenter d) hσ0,
      setLAverage_eq]
    have h3 : ∫⁻ q in F ⁻¹' Q, ENNReal.ofReal (u (F q) ^ p) ≤
        ENNReal.ofReal (τ ^ p) * ENNReal.ofReal C := by
      calc ∫⁻ q in F ⁻¹' Q, ENNReal.ofReal (u (F q) ^ p)
          = ∫⁻ q in F ⁻¹' Q, ENNReal.ofReal (τ ^ p) * ENNReal.ofReal ((τ⁻¹ * u (F q)) ^ p) := by
            refine setLIntegral_congr_fun hFQm fun q hq ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hτ0.le
              (mul_nonneg (inv_nonneg.2 hτ0.le) (h2 q hq)), mul_inv_cancel_left₀ hτ0.ne']
        _ = ENNReal.ofReal (τ ^ p) * ∫⁻ q in F ⁻¹' Q, ENNReal.ofReal ((τ⁻¹ * u (F q)) ^ p) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by
            gcongr
            exact (lintegral_mono_set hprecube).trans h1
    refine ENNReal.div_le_of_le_mul (h3.trans_eq ?_)
    have h4 : volume (F ⁻¹' Q) = ENNReal.ofReal ω.toReal := by
      rw [hpre, ENNReal.ofReal_toReal hωt]
    rw [h4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow hK0.le hτ0.le, hKp]
    congr 1
    field_simp
  -- let `τ` tend to the right-hand side
  have hcont : Continuous fun τ : ℝ ↦ ENNReal.ofReal ((K * τ) ^ p) :=
    ENNReal.continuous_ofReal.comp
      ((Real.continuous_rpow_const hp.le).comp (continuous_const.mul continuous_id))
  set τ₀ : ℝ := u z + r ^ γ * e / ε₀ with hτ₀
  have h1 := ge_of_tendsto ((hcont.tendsto τ₀).mono_left (nhdsWithin_le_nhds (s := Ioi τ₀)))
    (eventually_nhdsWithin_of_forall fun τ hτ ↦ key τ hτ)
  refine h1.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hp.le))
  rw [mul_assoc]
  gcongr
  have h2 : 0 ≤ 1 / ε₀ * u z := by positivity
  have h3 : 0 ≤ r ^ γ * e := by positivity
  calc u z + r ^ γ * e / ε₀ = u z + 1 / ε₀ * (r ^ γ * e) := by ring
    _ ≤ _ := by linarith

end EllipticRegularity.Parabolic
