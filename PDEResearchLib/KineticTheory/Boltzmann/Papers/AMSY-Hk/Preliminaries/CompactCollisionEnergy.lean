import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.CompactSupportEnergy

/-! # Fractional control of the Maxwell-molecule energy on bounded velocity sets -/

open MeasureTheory Metric Set PDEResLib Filter
open scoped ENNReal NNReal SchwartzMap Topology Convolution

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- On a fixed velocity ball, the Maxwell-molecule collision energy is
bounded by the squared fractional Sobolev norm. The angular hypotheses
are the two-sided bounds in Appendix B and a finite tail away from grazing. -/
theorem exists_collisionDifferenceEnergy_le_fracDiff_of_support
    {K : CollisionKernel 3} {s a c C R : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : ∀ r, K.kin r = 1) (hs : 0 < s) (ha : a ∈ Ioc 0 (Real.pi / 2))
    (hc : 0 < c) (hC : 0 < C) (hR : 0 ≤ R)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {u : V → ℝ}, Measurable u → (∀ v, R < ‖v‖ → u v = 0) →
      collisionDifferenceEnergy K u ≤ D * (fracDiffENorm volume univ 2 s u ^ (2 : ℝ) +
        ∫⁻ v : V, ENNReal.ofReal (u v ^ 2)) := by
  let G := K.angularRestrictLE a
  let T := K.angularTruncation a
  let M := collisionGaussian 3 (1 / 2)
  let L := Real.sqrt ((1 + Real.cos a) / (1 - Real.cos a))
  have haπ : a ≤ Real.pi := by linarith [ha.2, Real.pi_pos]
  have hb := hK.measurable_ang
  have hKm : Measurable K.kin := by simp only [funext hk, measurable_const]
  have hG : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ G.ang (Real.cos θ) ∧
      G.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s) := by
    intro θ hθ
    simpa only [G, CollisionKernel.angularRestrictLE, Real.arccos_cos hθ.1.le
      (hθ.2.trans haπ), if_pos hθ.2] using hang θ hθ
  have hG₀ : ∀ θ ∈ Ioc a Real.pi, G.ang (Real.cos θ) = 0 := by
    intro θ hθ
    simp only [G, CollisionKernel.angularRestrictLE,
      Real.arccos_cos (ha.1.trans hθ.1).le hθ.2, if_neg (not_le.mpr hθ.1)]
  have hkin (r : ℝ) (_ : 0 < r) : K.kin r = r ^ (0 : ℝ) * bracket r ^ (0 : ℝ) := by
    simp [hk]
  obtain ⟨_, B₀, _, _, hB₀, hcone⟩ :=
    exists_collisionDifferenceEnergyWith_gaussian_comparable_cone G
      (ρ := 1 / 2) (α := 0) (β := 0) hs.le ha hc hC hKm
      (K.measurable_angularRestrictLE_ang hb a) hkin hG hG₀
  obtain ⟨_, _, hfull⟩ := conePlaneEnergy_le_and_fullPlaneEnergy_le
    (α := 0 + 1 + 2 * s) (β := 0) hs (by norm_num : (0 : ℝ) < 1 / 2)
    (show 0 ≤ L from Real.sqrt_nonneg _) (by linarith) (by linarith)
  obtain ⟨_, D₀, _, _, hD₀, hsupport⟩ := exists_fullPlaneEnergy_compare_compact_support
    (α := 0 + 1 + 2 * s) (β := 0) (s := s) (ρ := 1 / 2)
    (by linarith) (by norm_num) hR
  have hmass := ne_top_of_le_ne_top (by finiteness)
    (hK.lintegral_Ioc_le a ⟨ha.1, haπ⟩)
  obtain ⟨C₀, hC₀⟩ := exists_hasAngularTailBound_zero_angularTruncation K hb
    (ε := a) (by simpa only [Nat.reduceSub, pow_one] using hmass)
  have hT₀ : T.ang 1 = 0 := by
    simp [T, CollisionKernel.angularTruncation, angularTruncation, ha.1.not_gt]
  obtain ⟨D₁, hD₁, htail⟩ := exists_collisionDifferenceEnergyWith_gaussian_le_of_finiteAngularMass
    (by decide : 2 ≤ 3) hC₀ (hfwd.angularTruncation a) hT₀ hKm (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : -(3 : ℝ) < 0) (β := 0) hkin
  refine ⟨B₀ * D₀ + D₁, by finiteness, fun {u} hu hus => ?_⟩
  have hmain := (hcone u hu).2.trans
    (mul_le_mul_right ((hfull u hu).1.trans (hsupport u hus).2) B₀)
  dsimp only at hmain
  rw [← fracDiffENorm_sq_eq_lintegral_polar_difference hu, ← mul_assoc] at hmain
  have hTail : collisionDifferenceEnergyWith T M u ≤ D₁ *
      ∫⁻ v : V, ENNReal.ofReal (u v ^ 2) := by
    simpa only [zero_add, Real.rpow_zero, one_mul] using htail u hu
  rw [← collisionDifferenceEnergyWith_stdMaxwellian, ← collisionGaussian_half 3,
    collisionDifferenceEnergyWith_eq_add_angularRestrictLE_angularTruncation K hKm hb a]
  change collisionDifferenceEnergyWith G M u + collisionDifferenceEnergyWith T M u ≤ _
  refine (add_le_add hmain hTail).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)

/-- The support and fractional-difference hypotheses give a Schwartz approximation with
convergence in the specified velocity seminorms. -/
private theorem exists_schwartz_approx_fracDiff_of_support_aux
    {s R : ℝ} {u : V → ℝ} (h₂ : MemLp u 2 volume)
    (hsupp : ∀ v, R < ‖v‖ → u v = 0) :
    ∃ a : ℕ → 𝓢(V, ℝ), ((∀ v, 0 ≤ u v) → ∀ n v, 0 ≤ a n v) ∧
      (∀ n v, R + 1 < ‖v‖ → a n v = 0) ∧
      Tendsto (fun n => eLpNorm (fun v => a n v - u v) 2 volume) atTop (𝓝 0) ∧
      (fracDiffENorm volume univ 2 s u ≠ ⊤ →
        Tendsto (fun n => fracDiffENorm volume univ 2 s (fun v => a n v - u v))
          atTop (𝓝 0)) := by
  let ρ (n : ℕ) := bumpOfRadius V (1 / ((n : ℝ) + 1))
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let w (n : ℕ) := ((ρ n).normed volume ⋆[L, volume] u)
  have hρ (n : ℕ) : (ρ n).rOut = 1 / ((n : ℝ) + 1) :=
    bumpOfRadius_rOut (by positivity)
  have hρ₁ (n : ℕ) : (ρ n).rOut ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hρlim : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := by
    simp_rw [hρ]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have huSupp : Function.support u ⊆ closedBall 0 R := by
    intro v hv
    rw [mem_closedBall_zero_iff]
    exact le_of_not_gt fun h => hv (hsupp v h)
  have hwSupp (n : ℕ) : Function.support (w n) ⊆ closedBall 0 (R + 1) := by
    unfold w
    refine (support_convolution_subset _).trans ?_
    intro z hz
    rcases hz with ⟨v, hv, y, hy, rfl⟩
    have hv₀ := mem_closedBall_zero_iff.mp (support_normed_subset_closedBall (μ := volume) (ρ n) hv)
    have hy₀ := mem_closedBall_zero_iff.mp (huSupp hy)
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (by linarith [hv₀.trans (hρ₁ n)])
  have hwSmooth (n : ℕ) : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (w n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      (h₂.locallyIntegrable (by norm_num))
  let A (n : ℕ) := (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (R + 1)) (hwSupp n)).toSchwartzMap (hwSmooth n)
  refine ⟨A, ?_, fun n v hv => Function.notMem_support.mp ?_, ?_, ?_⟩
  · intro hu n v
    change 0 ≤ w n v
    exact integral_nonneg fun y => mul_nonneg ((ρ n).nonneg_normed y) (hu (v - y))
  · intro h
    exact (not_le_of_gt hv) (mem_closedBall_zero_iff.mp (hwSupp n h))
  · change Tendsto (fun n => eLpNorm (w n - u) 2 volume) atTop (𝓝 0)
    exact tendsto_eLpNorm_normed_convolution_sub hρlim
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) h₂
  · intro hfrac
    change Tendsto (fun n => fracDiffENorm volume univ 2 s (w n - u)) atTop (𝓝 0)
    exact tendsto_fracDiffENorm_normed_convolution_sub (s := s) hρlim
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) h₂ hfrac

/-- The velocity mollification stays in one fixed ball and converges in
both components of the fractional Sobolev norm. -/
theorem exists_schwartz_approx_fracDiff_of_support
    {s R : ℝ} {u : V → ℝ} (h₂ : MemLp u 2 volume)
    (hfrac : fracDiffENorm volume univ 2 s u ≠ ⊤)
    (hsupp : ∀ v, R < ‖v‖ → u v = 0) :
    ∃ a : ℕ → 𝓢(V, ℝ), (∀ n v, R + 1 < ‖v‖ → a n v = 0) ∧
      Tendsto (fun n => eLpNorm (fun v => a n v - u v) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => fracDiffENorm volume univ 2 s (fun v => a n v - u v))
        atTop (𝓝 0) := by
  obtain ⟨a, _, ha, hL, hS⟩ := exists_schwartz_approx_fracDiff_of_support_aux (s := s) h₂ hsupp
  exact ⟨a, ha, hL, hS hfrac⟩

/-- Nonnegative velocity mollification in the fractional Sobolev norm for
compactly supported nonnegative backgrounds. -/
theorem exists_nonneg_schwartz_approx_fracDiff_of_support
    {s R : ℝ} {u : V → ℝ} (h₂ : MemLp u 2 volume)
    (hfrac : fracDiffENorm volume univ 2 s u ≠ ⊤)
    (hsupp : ∀ v, R < ‖v‖ → u v = 0) (hu : ∀ v, 0 ≤ u v) :
    ∃ a : ℕ → 𝓢(V, ℝ), (∀ n v, 0 ≤ a n v) ∧ (∀ n v, R + 1 < ‖v‖ → a n v = 0) ∧
      Tendsto (fun n => eLpNorm (fun v => a n v - u v) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => fracDiffENorm volume univ 2 s (fun v => a n v - u v))
        atTop (𝓝 0) := by
  obtain ⟨a, ha₀, ha, hL, hS⟩ := exists_schwartz_approx_fracDiff_of_support_aux (s := s) h₂ hsupp
  exact ⟨a, ha₀ hu, ha, hL, hS hfrac⟩

/-- Assume `0 < ε`, `∀ v, 0 ≤ u v`, and `u` belongs to $L^2$ with respect to `volume`. Then there
exists `a : 𝓢(V, ℝ)` such that `(∀ v, 0 ≤ a v)` and the $L^2$ seminorm of `fun v => a v - u v` for
`volume` is strictly less than `ε`. -/
private theorem exists_nonneg_schwartz_two_sub_lt {ε : ℝ≥0∞} (hε : 0 < ε)
    {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) (h₂ : MemLp u 2 volume) :
    ∃ a : 𝓢(V, ℝ), (∀ v, 0 ≤ a v) ∧ eLpNorm (fun v => a v - u v) 2 volume < ε := by
  let δ := ε / 2
  have hδ : 0 < δ := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
  have hl := tendsto_eLpNorm_indicator_le_norm h₂ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨n, hn⟩ := (hl.eventually (eventually_lt_nhds hδ)).exists
  let U := (ball (0 : V) ((n : ℝ) + 1)).indicator u
  have hU : MemLp U 2 volume := h₂.indicator measurableSet_ball
  have hUL : eLpNorm (fun v => U v - u v) 2 volume < δ := by
    refine (eLpNorm_mono_real fun v => ?_).trans_lt hn
    by_cases hv : v ∈ ball (0 : V) ((n : ℝ) + 1)
    · rw [show U v = u v from indicator_of_mem hv _, sub_self, norm_zero]
      exact indicator_nonneg (fun v _ => hu v) _
    · rw [show U v = 0 from indicator_of_notMem hv _, zero_sub, norm_neg,
        indicator_of_mem (show v ∈ {v : V | (n : ℝ) + 1 ≤ ‖v‖} from by
          simpa [mem_ball_zero_iff] using hv), Real.norm_of_nonneg (hu v)]
  have hUsupp (v : V) (hv : (n : ℝ) + 1 < ‖v‖) : U v = 0 :=
    indicator_of_notMem (by simpa [mem_ball_zero_iff] using hv.not_gt) _
  obtain ⟨a, ha, _, hL, _⟩ := exists_schwartz_approx_fracDiff_of_support_aux (s := 1 / 2) hU hUsupp
  obtain ⟨j, hj⟩ := (hL.eventually (eventually_lt_nhds hδ)).exists
  refine ⟨a j, ha (indicator_nonneg fun v _ => hu v) j, ?_⟩
  have he : (fun v => a j v - u v) = (fun v => a j v - U v) + (fun v => U v - u v) := by
    ext v
    simp only [Pi.add_apply, sub_add_sub_cancel]
  rw [he, ← ENNReal.add_halves ε]
  exact (eLpNorm_add_le ((a j).continuous.aestronglyMeasurable.sub hU.1) (hU.1.sub h₂.1)
    (by norm_num)).trans_lt (ENNReal.add_lt_add hj hUL)

/-- Nonnegative Schwartz approximation in the weighted velocity
norm of the frozen background in Proposition 3.2. -/
theorem exists_nonneg_schwartz_weighted_two_sub_lt {w : ℝ} {ε : ℝ≥0∞}
    (hε : 0 < ε) {F : V → ℝ} (hF : ∀ v, 0 ≤ F v)
    (h₂ : MemLp (fun v => bracket v ^ w * F v) 2 volume) :
    ∃ G : 𝓢(V, ℝ), (∀ v, 0 ≤ G v) ∧ eLpNorm (fun v => bracket v ^ w * (G v - F v))
      2 volume < ε := by
  obtain ⟨a, ha, hL⟩ := exists_nonneg_schwartz_two_sub_lt hε
    (fun v => mul_nonneg (bracket_rpow_nonneg _ _) (hF v)) h₂
  let G := weightedSchwartzCLM (-w) a
  have hw (v : V) : bracket v ^ w * (G v - F v) = a v - bracket v ^ w * F v := by
    rw [mul_sub, weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos _),
      add_neg_cancel, Real.rpow_zero, one_mul]
  have hG (v : V) : 0 ≤ G v := by
    rw [weightedSchwartzCLM_apply]
    exact mul_nonneg (bracket_rpow_nonneg _ _) (ha v)
  exact ⟨G, hG, by simpa only [hw] using hL⟩

/-- Positive approximation in the velocity norms used in §7. Apply it
to the weighted density and divide each smooth test by that same weight. -/
theorem exists_nonneg_schwartz_fracDiff_sub_lt {s : ℝ} {ε : ℝ≥0∞} (hε : 0 < ε)
    (hs₀ : 0 < s) (hs : s < 1) {u : V → ℝ}
    (hu : ∀ v, 0 ≤ u v) (h₂ : MemLp u 2 volume)
    (hfrac : fracDiffENorm volume univ 2 s u ≠ ⊤) :
    ∃ a : 𝓢(V, ℝ), (∀ v, 0 ≤ a v) ∧
      eLpNorm (fun v => a v - u v) 2 volume < ε ∧
      fracDiffENorm volume univ 2 s (fun v => a v - u v) < ε := by
  let χ (v : V) := max 0 (1 - ‖v‖)
  have hχ : LipschitzWith 1 χ := by
    have hn : LipschitzWith 1 (fun v : V => 1 - ‖v‖) := by
      refine LipschitzWith.of_dist_le_mul fun v w => ?_
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_left,
        abs_sub_comm ‖w‖ ‖v‖, dist_eq_norm v w] using abs_norm_sub_norm_le v w
    simpa only [χ, max_comm] using hn.max_const 0
  have hχ₀ (v : V) : 0 ≤ χ v := le_max_left _ _
  have hχ₁ (v : V) : χ v ≤ 1 := max_le zero_le_one (sub_le_self _ (norm_nonneg _))
  let c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let U (n : ℕ) (v : V) := χ (c n • v) * u v
  have hc : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hχ0 : χ 0 = 1 := by simp [χ]
  obtain ⟨hL, hS⟩ := tendsto_cutoff_smul_sub hχ hχ0
    (fun v => (abs_of_nonneg (hχ₀ v)).symm ▸ hχ₁ v) hc (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num) hs₀ hs h₂ hfrac
  let δ := ε / 2
  have hδ : 0 < δ := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
  obtain ⟨n, hnL, hnS⟩ := ((hL.eventually (eventually_lt_nhds hδ)).and
    (hS.eventually (eventually_lt_nhds hδ))).exists
  change eLpNorm (fun v => U n v - u v) 2 volume < δ at hnL
  change fracDiffENorm volume univ 2 s (fun v => U n v - u v) < δ at hnS
  have hU : MemLp (U n) 2 volume := h₂.of_le
    ((hχ.continuous.comp (continuous_const_smul _)).aestronglyMeasurable.mul h₂.1)
    (ae_of_all _ fun v => by
      dsimp [U]
      rw [abs_mul, abs_of_nonneg (hχ₀ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ₁ _))
  have hUm : AEStronglyMeasurable (U n) (volume.restrict univ) := by simpa using hU.1
  have hum : AEStronglyMeasurable u (volume.restrict univ) := by simpa using h₂.1
  have hUfrac : fracDiffENorm volume univ 2 s (U n) ≠ ⊤ := by
    have h := fracDiffENorm_add_le (μ := volume) (s := s) (Ω := univ)
      (p := 2) (by norm_num) (hUm.sub hum) hum
    simp only [sub_add_cancel] at h
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hnS.ne_top, hfrac⟩) h
  have hsupp (v : V) (hv : (n : ℝ) + 1 < ‖v‖) : U n v = 0 := by
    have hc₀ : 0 < c n := by dsimp [c]; positivity
    have hv' : 1 ≤ ‖c n • v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc₀.le]
      dsimp [c]
      field_simp
      linarith
    simp [U, χ, max_eq_left (sub_nonpos.mpr hv')]
  obtain ⟨a, ha₀, _, haL, haS⟩ := exists_nonneg_schwartz_approx_fracDiff_of_support
    hU hUfrac hsupp (fun v => mul_nonneg (hχ₀ _) (hu v))
  obtain ⟨j, hjL, hjS⟩ := ((haL.eventually (eventually_lt_nhds hδ)).and
    (haS.eventually (eventually_lt_nhds hδ))).exists
  have hadd : δ + δ = ε := ENNReal.add_halves ε
  have he : (fun v => a j v - u v) = (fun v => a j v - U n v) + (fun v => U n v - u v) := by
    ext v
    simp only [Pi.add_apply, sub_add_sub_cancel]
  rw [← hadd]
  refine ⟨a j, ha₀ j, ?_, ?_⟩
  · rw [he]
    exact (eLpNorm_add_le ((a j).continuous.aestronglyMeasurable.sub hU.1) (hU.1.sub h₂.1)
      (by norm_num)).trans_lt (ENNReal.add_lt_add hjL hnL)
  · rw [he]
    exact (fracDiffENorm_add_le (by norm_num) ((a j).continuous.aestronglyMeasurable.sub hUm)
      (hUm.sub hum)).trans_lt (ENNReal.add_lt_add hjS hnS)

/-- Nonnegative Schwartz approximants of the full density in the weighted
velocity norms. The small error is measured after applying the weight. -/
theorem exists_nonneg_schwartz_weighted_fracDiff_sub_lt {s w : ℝ} {ε : ℝ≥0∞}
    (hε : 0 < ε) (hs₀ : 0 < s) (hs : s < 1) {F : V → ℝ} (hF : ∀ v, 0 ≤ F v)
    (h₂ : MemLp (fun v => bracket v ^ w * F v) 2 volume)
    (hfrac : fracDiffENorm volume univ 2 s (fun v => bracket v ^ w * F v) ≠ ⊤) :
    ∃ G : 𝓢(V, ℝ), (∀ v, 0 ≤ G v) ∧
      eLpNorm (fun v => bracket v ^ w * (G v - F v)) 2 volume < ε ∧
      fracDiffENorm volume univ 2 s (fun v => bracket v ^ w * (G v - F v)) < ε := by
  obtain ⟨a, ha, hL, hS⟩ := exists_nonneg_schwartz_fracDiff_sub_lt hε hs₀ hs
    (fun v => mul_nonneg (bracket_rpow_nonneg _ _) (hF v)) h₂ hfrac
  let m (v : V) := bracket v ^ (-w)
  have hm : m.HasTemperateGrowth := by
    dsimp [m]
    simp_rw [bracket_rpow_eq]
    fun_prop
  let G := SchwartzMap.smulLeftCLM ℝ m a
  have he (v : V) : G v = m v * a v := SchwartzMap.smulLeftCLM_apply_apply hm a v
  have hw (v : V) : bracket v ^ w * (G v - F v) = a v - bracket v ^ w * F v := by
    rw [mul_sub, he, ← mul_assoc]
    dsimp [m]
    rw [← Real.rpow_add (bracket_pos _), add_neg_cancel, Real.rpow_zero, one_mul]
  exact ⟨G, fun v => by rw [he]; exact mul_nonneg (bracket_rpow_nonneg _ _) (ha v),
    by simpa only [hw] using hL, by simpa only [hw] using hS⟩

end KineticTheory.Boltzmann.AMSY
