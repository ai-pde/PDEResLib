import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.InvariantRemainder
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundAngularLimit

/-! # The quartic Gaussian terms with differentiated background

In the Gaussian decomposition used for Theorem 1.2, the background difference `μ'^a - μ^a` is
expanded and the fourth-order remainder is absolutely integrable. This file proves that the same
holds when the background carries a polynomial factor `P(v)` from a derivative of `μ^{1/2}`, which
is needed for Proposition 4.7 (p. 981).

## Main result

* `IsPowerLawNonCutoff.exists_quarticRemainder_bound`: the quartic term is integrable on the
  collision measure. Its integral is at most `B (globalInputSquare f g)^{1/2} |||u|||`.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "M" => stdMaxwellian 3
local notation "VV" => (V × V)
local notation "Z" => VV × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)

/-- For `c ≥ 0`, the product `μ^c u` of a Schwartz function with a nonnegative Gaussian power is
again a Schwartz function. -/
private theorem gaussianPower_mulSchwartz (c : ℝ) (hc : 0 ≤ c) (u : S) :
    ∃ U : S, (U : V → ℝ) = fun v => M v ^ c * u v := by
  rcases hc.eq_or_lt with rfl | hp
  · exact ⟨u, by simp⟩
  let m := stdMaxwellianPowerRealSchwartz 3 c hp
  refine ⟨SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) u, funext fun v => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth,
    smul_eq_mul, stdMaxwellianPowerRealSchwartz_apply]

/-- The quartic part `(μ'^a - μ^a)⁴` of the differentiated Gaussian pairing is absolutely
integrable. It costs exactly the trilinear norms on the global range: the Theorem 1.2 input side for
`f`, `g` and the non-isotropic norm of the test `u`. The partner factors `μ_*^b P(v_*)` form a
Schwartz multiplier. The test factor `μ^c u` is again a Schwartz function
(`gaussianPower_mulSchwartz`). So the bound follows from `exists_quarticPartnerMultiplier_le` and
the Schwartz bound for the non-isotropic norm. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_quarticRemainder_bound
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (P : VelocityPolynomial) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f g u : S,
      let U (p : VV) := (M p.1 ^ a - M p.2 ^ a) ^ 4 * M p.2 ^ b * M p.1 ^ c * P.eval p.2 * u p.1
      let F (p : VV × VV) := perturbationInputDifference f g p * (U p.1 - U p.2)
      Integrable (fun x : Z => F (collisionPair x)) K.collisionMeasure ∧
      (∫⁻ x : Z, ‖F (collisionPair x)‖ₑ ∂K.collisionMeasure) ≤
        B * globalInputSquare K (γ + 2 * s) f g ^ (1 / 2 : ℝ) *
          nonIsotropicEnergy K u ^ (1 / 2 : ℝ) := by
  have hb' : 0 < b / 2 := by positivity
  let η := P.gaussianProfile (b / 2) hb'
  obtain ⟨D, hD, hQ⟩ := hK.exists_quarticPartnerMultiplier_le hk hkin ha (b := b / 4)
    (by positivity) η
  have hMultiplier : ∃ E : ℝ≥0∞, E ≠ ⊤ ∧ ∀ u : V → ℝ, Measurable u →
      nonIsotropicEnergy K (fun v => M v ^ c * u v) ≤ E * nonIsotropicEnergy K u := by
    rcases hc.eq_or_lt with rfl | hp
    · exact ⟨1, by simp, by simp⟩
    obtain ⟨b₀, hb₀, hAsymp⟩ := hK.grazing_asymptotic
    obtain ⟨A, hA, r, hr, hrπ, d, hd, hlo⟩ := exists_hasAngularTailBound_and_local_lower_of_tendsto
      K hK.s_pos hb₀ hK.measurable_angular hK.angular_mass_finite hAsymp
    have hγs : -(3 : ℝ) < γ + 2 * s := by linarith [hK.s_pos, hK.neg_three_lt_gamma]
    exact hA.exists_nonIsotropicEnergy_mul_stdMaxwellian_rpow_le_of_lower
      (by decide) hK.s_pos.le hK.s_lt_one hγs hk hkin hp hr hrπ hd hlo
  obtain ⟨E, hE, hU⟩ := hMultiplier
  obtain ⟨A, hA, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  refine ⟨D * E ^ (1 / 2 : ℝ), by finiteness, ?_⟩
  intro f g u X F
  obtain ⟨U, hUe⟩ := gaussianPower_mulSchwartz c hc u
  have hProduct (p : VV) :
      (M p.1 ^ a - M p.2 ^ a) ^ 4 * M p.2 ^ (2 * (b / 4)) * U p.1 * η p.2 = X p := by
    have he : M p.2 ^ (2 * (b / 4)) * M p.2 ^ (b / 2) = M p.2 ^ b := by
      rw [← Real.rpow_add (stdMaxwellian_pos _), show 2 * (b / 4) + b / 2 = b by ring]
    rw [hUe, VelocityPolynomial.gaussianProfile_apply]
    dsimp only [X]
    rw [← he]
    ring
  have hBound := hQ f g U
  dsimp only at hBound
  simp_rw [hProduct] at hBound
  have hm : nonIsotropicEnergy K U ≤ E * nonIsotropicEnergy K u := by
    rw [hUe]
    exact hU u u.continuous.measurable
  have hm' := ENNReal.rpow_le_rpow hm (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hm'
  have hBound' : (∫⁻ x : Z, ‖F (collisionPair x)‖ₑ ∂K.collisionMeasure) ≤
      (D * E ^ (1 / 2 : ℝ)) * globalInputSquare K (γ + 2 * s) f g ^ (1 / 2 : ℝ) *
        nonIsotropicEnergy K u ^ (1 / 2 : ℝ) :=
    hBound.trans ((mul_le_mul' le_rfl hm').trans_eq (by ac_rfl))
  have hFin (u : S) : nonIsotropicEnergy K u ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch u)
  have hSq : globalInputSquare K (γ + 2 * s) f g ≠ ⊤ := by
    unfold globalInputSquare
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (weightedVelocityEnergy_ne_top_ofSchwartz _ f) (hFin g),
       ENNReal.mul_ne_top (weightedVelocityEnergy_ne_top_ofSchwartz _ g) (hFin f)⟩,
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (weightedVelocityEnergy_ne_top_ofSchwartz _ f)
        (weightedVelocityEnergy_ne_top_ofSchwartz _ g)) (min_le_left _ _)⟩
  have hMeas : Measurable (fun x : Z => F (collisionPair x)) := by
    dsimp only [F, X, perturbationInputDifference]
    have hP := P.contDiff_eval.continuous.measurable
    have hM : Measurable (M : V → ℝ) := continuous_maxwellian.measurable
    fun_prop
  refine ⟨⟨hMeas.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr
    (hBound'.trans_lt (by have hf := hFin u; finiteness))⟩, hBound'⟩

end KineticTheory.Boltzmann.AMUXY.JFA
