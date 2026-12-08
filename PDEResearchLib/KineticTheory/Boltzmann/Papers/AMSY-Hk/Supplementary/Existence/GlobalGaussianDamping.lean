import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianModeEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.CutoffStability
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.SpatialRegularity
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Stability.DissipativeCompact
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2NormSqIntegral
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.CutoffIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.Dissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.GrazingDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.SourceRepresentation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection

/-! # Uniform Gaussian control from the cutoff in the Volterra equation -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal Topology InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The Gaussian velocity space in dimension three. -/
local notation "V" => GaussianVelocitySpace 3

/-- The norm of `macroBasisL2 i` equals one. -/
private theorem norm_macroBasis_three (i : HydroIdx 3) : ‖macroBasisL2 i‖ = 1 := by
  have h : RCLike.re ⟪macroBasisL2 i, macroBasisL2 i⟫_ℂ = 1 := by
    rw [inner_macroBasisL2 (by norm_num : 0 < 3), if_pos rfl]
    exact RCLike.one_re
  rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at h
  nlinarith [norm_nonneg (macroBasisL2 i)]

/-- Eventually along `atTop` in the variable `R : ℕ`, for every `x : V`, the norm of `macroProjL2
x` is bounded above by `2 * ‖cutoffL2 R (macroProjL2 x)‖`. -/
private theorem eventually_cutoff_preserves_macro :
    ∀ᶠ R : ℕ in atTop, ∀ x : V, ‖macroProjL2 x‖ ≤ 2 * ‖cutoffL2 R (macroProjL2 x)‖ := by
  let J := Fintype.card (HydroIdx 3)
  let ε := 1 / (2 * (J + 1 : ℝ))
  have hε : 0 < ε := by positivity
  have hb : ∀ᶠ R in atTop, ∀ i : HydroIdx 3,
      ‖macroBasisL2 i - cutoffL2 R (macroBasisL2 i)‖ ≤ ε := by
    have hall : ∀ᶠ R : ℕ in atTop, ∀ i ∈ (univ : Set (HydroIdx 3)),
        ‖macroBasisL2 i - cutoffL2 R (macroBasisL2 i)‖ ≤ ε := by
      apply (eventually_all_finite (Set.toFinite univ)).2
      intro i _
      have h := tendsto_cutoffL2 (macroBasisL2 i)
      filter_upwards [h.eventually (Metric.ball_mem_nhds _ hε)] with R hR
      simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hR.le
    simpa only [mem_univ, forall_const] using hall
  filter_upwards [hb] with R hR
  intro x
  let p := macroProjL2 x
  have hpExp : p = ∑ i : HydroIdx 3, ⟪macroBasisL2 i, p⟫_ℂ • macroBasisL2 i := by
    calc
      p = ∑ i : HydroIdx 3, ⟪macroBasisL2 i, x⟫_ℂ • macroBasisL2 i := macroProjL2_apply x
      _ = _ := Finset.sum_congr rfl fun i _ => by
        rw [inner_macroBasisL2_macroProjL2 (by norm_num : 0 < 3)]
  let L := (1 : V →L[ℂ] V) - cutoffL2 R
  have hDiff : ‖p - cutoffL2 R p‖ ≤ ‖p‖ / 2 := by
    change ‖L p‖ ≤ _
    conv_lhs => rw [hpExp, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hSum : (∑ i : HydroIdx 3, ‖L (⟪macroBasisL2 i, p⟫_ℂ • macroBasisL2 i)‖) ≤
        ∑ _i : HydroIdx 3, ‖p‖ * ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, norm_smul]
      have hi := (norm_inner_le_norm (𝕜 := ℂ) (macroBasisL2 i) p).trans_eq
        (by rw [norm_macroBasis_three, one_mul])
      exact mul_le_mul hi (hR i) (norm_nonneg _) (norm_nonneg _)
    refine hSum.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hJ : (J : ℝ) * ε ≤ 1 / 2 := by
      dsimp only [ε]
      rw [mul_one_div]
      exact (div_le_iff₀ (by positivity)).2 (by ring_nf; linarith)
    calc
      _ = ‖p‖ * ((J : ℝ) * ε) := by ring
      _ ≤ ‖p‖ * (1 / 2) := mul_le_mul_of_nonneg_left hJ (norm_nonneg _)
      _ = _ := by ring
  have h := norm_add_le (p - cutoffL2 R p) (cutoffL2 R p)
  rw [sub_add_cancel] at h
  linarith

/-- The squared norm of `cutoffL2 R u` is bounded above by the real part of `⟪cutoffL2 R u, u⟫_ℂ`.
-/
private theorem sq_norm_cutoffL2_le_inner (R : ℕ) (u : V) :
    ‖cutoffL2 R u‖ ^ 2 ≤ RCLike.re ⟪cutoffL2 R u, u⟫_ℂ := by
  rw [L2NormSq.norm_sq_eq_integral, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (cutoffL2 R u))).1 (Lp.memLp _))
    ((L2.integrable_inner (cutoffL2 R u) u).re) ?_
  filter_upwards [coeFn_cutoffL2 R u] with v hv
  rw [hv, RCLike.inner_apply, map_mul (starRingEnd ℂ), Complex.conj_ofReal, norm_mul,
    Complex.norm_real,
    Real.norm_of_nonneg (Landau.cutoff_nonneg _ _)]
  let b := Landau.cutoff R v
  let z : ℂ := u v
  change (b * ‖z‖) ^ 2 ≤ (z * ((b : ℂ) * (starRingEnd ℂ) z)).re
  rw [show z * ((b : ℂ) * (starRingEnd ℂ) z) =
      (b : ℂ) * (z * (starRingEnd ℂ) z) by ring,
    Complex.mul_conj, Complex.re_ofReal_mul, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  have h₀ := Landau.cutoff_nonneg R v
  have h₁ := Landau.cutoff_le_one R v
  nlinarith [mul_nonneg (mul_nonneg h₀ (sub_nonneg.mpr h₁)) (sq_nonneg ‖u v‖)]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian feedback operator in the splitting equation has uniform
dissipation on all spatial modes for sufficiently large cutoff radius. -/
theorem exists_dampedGaussianMode_decay {K : CollisionKernel 3} {s γ a c M : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (hM : 0 < M) :
    ∃ rate > (0 : ℝ), ∀ᶠ R : ℕ in atTop, ∀ n : Fin 3 → ℤ,
      ∃ S : C0Semigroup ℂ V,
        S.generator = C0Semigroup.addBounded (modeOperator K n) ((-(M : ℂ)) • cutoffL2 R) ∧
        S.IsBound 1 (-rate) := by
  obtain ⟨L, hL, hGap⟩ := exists_formDomain_spectralGap hs₀ hs hγ ha haπ hc hkin hang
  refine ⟨min (L / 18) (M / 8), lt_min (by positivity) (by positivity), ?_⟩
  filter_upwards [eventually_cutoff_preserves_macro] with R hR
  intro n
  obtain ⟨S, hGen, hS⟩ := exists_modeSemigroup hK hs₀ hs hγ ha haπ hc hkin hang n
  obtain ⟨U, hU, _, _⟩ := S.exists_perturbation hS ((-(M : ℂ)) • cutoffL2 R)
  have hGen' : U.generator =
      C0Semigroup.addBounded (modeOperator K n) ((-(M : ℂ)) • cutoffL2 R) := by
    rw [hU, hGen]
  refine ⟨U, hGen', C0Semigroup.isBound_of_re_inner_le U fun u => ?_⟩
  let x : V := u
  have hx : x ∈ (modeOperator K n).domain := by
    have hx' : x ∈ U.generator.domain := u.property
    rw [hGen'] at hx'
    exact hx'
  let z : (modeOperator K n).domain := ⟨x, hx⟩
  have hOut : U.generator u = modeOperator K n z + (-(M : ℂ)) • cutoffL2 R x := by
    obtain ⟨v, hv, hv'⟩ := (LinearPMap.mem_graph_iff _).1
      ((congrArg LinearPMap.graph hGen') ▸ U.generator.mem_graph u)
    have he : v = ⟨x, hx⟩ := Subtype.ext hv
    rw [he, C0Semigroup.addBounded_apply] at hv'
    exact hv'.symm
  have hColl := re_inner_modeOperator_self hK hs₀ hs hγ ha haπ hc hkin hang n z
  have hmic := hGap (modeOperatorFormElem z)
  let p := macroProjL2 x
  let q := x - p
  let y := cutoffL2 R x
  have hP : ‖p‖ ≤ 2 * (‖y‖ + ‖q‖) := by
    have hcut : cutoffL2 R p = y - cutoffL2 R q := by
      simp only [y, q, map_sub, sub_sub_cancel]
    exact (hR x).trans (mul_le_mul_of_nonneg_left
      ((congrArg norm hcut).le.trans ((norm_sub_le _ _).trans
        (add_le_add_right (norm_cutoffL2_apply_le R q) _))) (by norm_num))
  have hX : ‖x‖ ≤ 3 * ‖q‖ + 2 * ‖y‖ := by
    have he : x = q + p := (sub_add_cancel _ _).symm
    have h := (congrArg norm he).le.trans (norm_add_le _ _)
    linarith
  have hXsq : ‖x‖ ^ 2 ≤ 18 * ‖q‖ ^ 2 + 8 * ‖y‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hX 2
    nlinarith [sq_nonneg (3 * ‖q‖ - 2 * ‖y‖)]
  have hDamp := sq_norm_cutoffL2_le_inner R x
  have hm₁ := mul_le_mul_of_nonneg_right (min_le_left (L / 18) (M / 8)) (sq_nonneg ‖q‖)
  have hm₂ := mul_le_mul_of_nonneg_right (min_le_right (L / 18) (M / 8)) (sq_nonneg ‖y‖)
  have hh := mul_le_mul_of_nonneg_left hXsq
    (le_min (by positivity : 0 ≤ L / 18) (by positivity : 0 ≤ M / 8))
  change RCLike.re ⟪U.generator u, x⟫_ℂ ≤ -min (L / 18) (M / 8) * ‖x‖ ^ 2
  rw [hOut, inner_add_left, map_add, inner_smul_left, map_neg, Complex.conj_ofReal, neg_mul]
  change RCLike.re ⟪modeOperator K n z, (z : V)⟫_ℂ +
    (-((M : ℂ) * ⟪y, x⟫_ℂ)).re ≤ _
  rw [Complex.neg_re, Complex.re_ofReal_mul, hColl]
  change L * ‖q‖ ^ 2 ≤ ‖coreCollisionDifferenceOp K (modeOperatorFormElem z)‖ ^ 2 at hmic
  change ‖y‖ ^ 2 ≤ (⟪y, x⟫_ℂ).re at hDamp
  nlinarith only [hh, hmic, hm₁, hm₂, mul_le_mul_of_nonneg_left hDamp hM.le]

end KineticTheory.Boltzmann.AMSY
