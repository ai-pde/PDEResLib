import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SlicePairingAgreement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CompactVelocityTests
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.OrderEquivalence

/-! # Weighted Sobolev slices with polynomial velocity decay -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- A real weighted velocity Sobolev representative with a norm bound. -/
def WeightedVelocitySobolevBound (a w : ℝ) (f : V → ℝ) (M : ℝ) : Prop :=
  ∃ (u : L²) (U : Hᵣ a w), (u : V → ℝ) =ᵐ[volume] f ∧
    U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) :
      TemperedDistribution V ℂ) ∧ ‖U‖ ≤ M

/-- The continuous real inclusion lowering velocity regularity and polynomial weight. -/
def velocitySobolevInclusion {a b w z : ℝ} (hab : a ≤ b) (hwz : w ≤ z) :
    Hᵣ b z →L[ℝ] Hᵣ a w :=
  let L := (WeightedBesselPotentialSpace.inclusionWeight ℂ (E := V) (m := a) hwz).comp
    (WeightedBesselPotentialSpace.inclusion ℂ (E := V) (ℓ := z) hab)
  ((L.restrictScalars ℝ).comp (Hᵣ b z).subtypeL).codRestrict (Hᵣ a w) fun u => by
    change (L u.1).toDistribution.IsReal
    have hu : u.1.toDistribution.IsReal := u.2
    simpa only [L, ContinuousLinearMap.comp_apply,
      WeightedBesselPotentialSpace.toDistribution_inclusion,
      WeightedBesselPotentialSpace.toDistribution_inclusionWeight] using hu

theorem toDistribution_velocitySobolevInclusion {a b w z : ℝ} (hab : a ≤ b) (hwz : w ≤ z)
    (U : Hᵣ b z) : (velocitySobolevInclusion hab hwz U).1.toDistribution = U.1.toDistribution := by
  unfold velocitySobolevInclusion
  exact (WeightedBesselPotentialSpace.toDistribution_inclusionWeight hwz _).trans
    (WeightedBesselPotentialSpace.toDistribution_inclusion hab _)

theorem velocitySobolevInclusion_ofRealSchwartz {a b w z : ℝ}
    (hab : a ≤ b) (hwz : w ≤ z) (f : S) :
    velocitySobolevInclusion hab hwz (jH b z f) = jH a w f := by
  apply Subtype.ext
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [toDistribution_velocitySobolevInclusion]
  exact (WeightedBesselPotentialSpace.toDistribution_ofSchwartz _).trans
    (WeightedBesselPotentialSpace.toDistribution_ofSchwartz _).symm

theorem WeightedVelocitySobolevBound.mono {a b w z : ℝ} (hab : a ≤ b) (hwz : w ≤ z)
    {f : V → ℝ} {M : ℝ} (hf : WeightedVelocitySobolevBound b z f M) :
    WeightedVelocitySobolevBound a w f (‖velocitySobolevInclusion hab hwz‖ * M) := by
  obtain ⟨u, U, hu, hU, hM⟩ := hf
  let L := velocitySobolevInclusion hab hwz
  exact ⟨u, L U, hu, (toDistribution_velocitySobolevInclusion hab hwz U).trans hU,
    (L.le_opNorm U).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _))⟩

theorem WeightedVelocitySobolevBound.eLpNorm_le {a w M : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w)
    {f : V → ℝ} (hf : WeightedVelocitySobolevBound a w f M) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal M := by
  obtain ⟨u, U, hu, hU, hM⟩ := hf
  let L := weightedSobolevToL2 ha U.1
  have hL : (L : V → ℂ) =ᵐ[volume] (fun v => ((bracket v ^ w * f v : ℝ) : ℂ)) :=
    (weightedSobolevToL2_ae_of_real_repr ha hU).trans (hu.mono fun v hv => by simp only [hv])
  have hle : eLpNorm f 2 volume ≤ eLpNorm (L : V → ℂ) 2 volume := by
    refine eLpNorm_mono_ae (hL.mono fun v hv => ?_)
    rw [hv, Complex.norm_real, norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (by simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := v) hw)
  rw [← Lp.enorm_def] at hle
  refine hle.trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((BesselPotentialSpace.norm_toL2_le _ _).trans hM)

theorem WeightedVelocitySobolevBound.sub {a w M N : ℝ}
    {f g : V → ℝ} (hf : WeightedVelocitySobolevBound a w f M)
    (hg : WeightedVelocitySobolevBound a w g N) :
    WeightedVelocitySobolevBound a w (f - g) (M + N) := by
  obtain ⟨u, U, hu, hU, hM⟩ := hf
  obtain ⟨v, Y, hv, hY, hN⟩ := hg
  refine ⟨u - v, U - Y, (Lp.coeFn_sub _ _).trans (hu.sub hv), ?_,
    (norm_sub_le _ _).trans (add_le_add hM hN)⟩
  change (U.1 - Y.1).toDistribution = _
  rw [WeightedBesselPotentialSpace.toDistribution_sub, hU, hY, map_sub, coe_lp_sub]

theorem WeightedVelocitySobolevBound.add {a w M N : ℝ}
    {f g : V → ℝ} (hf : WeightedVelocitySobolevBound a w f M)
    (hg : WeightedVelocitySobolevBound a w g N) :
    WeightedVelocitySobolevBound a w (f + g) (M + N) := by
  obtain ⟨u, U, hu, hU, hM⟩ := hf
  obtain ⟨v, Y, hv, hY, hN⟩ := hg
  refine ⟨u + v, U + Y, (Lp.coeFn_add _ _).trans (hu.add hv), ?_,
    (norm_add_le _ _).trans (add_le_add hM hN)⟩
  change (U.1 + Y.1).toDistribution = _
  rw [WeightedBesselPotentialSpace.toDistribution_add, hU, hY, map_add, coe_lp_add]

theorem WeightedVelocitySobolevBound.smul {a w M : ℝ}
    {f : V → ℝ} (hf : WeightedVelocitySobolevBound a w f M) (c : ℝ) :
    WeightedVelocitySobolevBound a w (c • f) (‖c‖ * M) := by
  obtain ⟨u, U, hu, hU, hM⟩ := hf
  refine ⟨c • u, c • U, (Lp.coeFn_smul c u).trans (hu.const_smul c), ?_,
    (norm_smul c U).le.trans (mul_le_mul_of_nonneg_left hM (norm_nonneg c))⟩
  change ((c : ℂ) • U.1).toDistribution = _
  rw [WeightedBesselPotentialSpace.toDistribution_smul, hU]
  simp only [← Lp.toTemperedDistributionCLM_apply, map_smul, ContinuousLinearMap.map_smul_of_tower]
  exact algebraMap_smul ℂ c _

/-- One sequence of compact velocity tests converges in every lower placement
of the same distribution. -/
theorem exists_compact_approximation_of_weightedSobolev {a w : ℝ} (U : Hᵣ a w) :
    ∃ F : ℕ → S, (∀ n, HasCompactSupport (F n : V → ℝ)) ∧
      ∀ b ≤ a, ∀ z ≤ w, ∀ Y : Hᵣ b z,
      Y.1.toDistribution = U.1.toDistribution →
      Tendsto (fun n => jH b z (F n)) atTop (𝓝 Y) := by
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_compactVelocitySobolev a w U)
  choose G hF using hf
  let F (n : ℕ) := (G n).1
  have hF' := hlim.congr fun n => (hF n).symm
  refine ⟨F, fun n => (G n).2, ?_⟩
  intro b hb z hz Y hY
  let L := velocitySobolevInclusion hb hz
  have he : L U = Y :=
    Subtype.ext (WeightedBesselPotentialSpace.toDistribution_injective
      ((toDistribution_velocitySobolevInclusion hb hz U).trans hY.symm))
  have h := L.continuous.continuousAt.tendsto.comp hF'
  rw [he] at h
  exact h.congr fun n => velocitySobolevInclusion_ofRealSchwartz hb hz (F n)

/-- One Schwartz sequence converges in the highest velocity space and in each
lower placement of the same distribution. -/
theorem exists_schwartz_approximation_of_weightedSobolev {a w : ℝ} (U : Hᵣ a w) :
    ∃ F : ℕ → S, ∀ b ≤ a, ∀ z ≤ w, ∀ Y : Hᵣ b z,
      Y.1.toDistribution = U.1.toDistribution →
      Tendsto (fun n => jH b z (F n)) atTop (𝓝 Y) := by
  obtain ⟨F, _, hF⟩ := exists_compact_approximation_of_weightedSobolev U
  exact ⟨F, hF⟩

/-- A common Schwartz approximation also converges in ordinary L² when the
strongest order and weight are nonnegative. -/
theorem exists_schwartz_approximation_of_polynomialSlice {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w)
    {f : V → ℝ} {u : L²} (hu : (u : V → ℝ) =ᵐ[volume] f)
    (U : Hᵣ a w) (hU : U.1.toDistribution =
      ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : TemperedDistribution V ℂ)) :
    ∃ F : ℕ → S, Tendsto (fun n => (F n).toLp 2 volume) atTop (𝓝 u) ∧
      ∀ b ≤ a, ∀ z ≤ w, ∀ Y : Hᵣ b z, Y.1.toDistribution = U.1.toDistribution →
        Tendsto (fun n => jH b z (F n)) atTop (𝓝 Y) := by
  obtain ⟨F, hF⟩ := exists_schwartz_approximation_of_weightedSobolev U
  let U₀ := velocitySobolevInclusion ha hw U
  have hU₀ := toDistribution_velocitySobolevInclusion ha hw U
  exact ⟨F, tendsto_toLp_of_schwartz hu (hU₀.trans hU) (hF 0 ha 0 hw U₀ hU₀), hF⟩

/-- A polynomial Sobolev velocity representative determines the compact-test
angular limit of the continuous collision extension. -/
theorem modifiedCutoff_tendsto_of_polynomial_repr
    {K : CollisionKernel 3} {s γ ρ κ T t a b w z : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) (ht : t ∈ Icc 0 T)
    (ha : 0 ≤ a) (hw : 0 ≤ w)
    (Γ : L² →L[ℝ] Hᵣ a w →L[ℝ] Hᵣ b z →L[ℝ] ℝ)
    (hΓ : ∀ f g h : S, Γ (f.toLp 2) (jH a w g) (jH b z h) = modifiedWeakCollision K ρ κ t f g h)
    {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g)
    {u v : L²} (hu : (u : V → ℝ) =ᵐ[volume] f) (hv : (v : V → ℝ) =ᵐ[volume] g)
    {U : Hᵣ a w} (hU : U.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) :
      TemperedDistribution V ℂ)) (h : S) (hh : HasCompactSupport (h : V → ℝ)) :
    Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f g h)
      (𝓝[>] 0) (𝓝 (Γ u U (jH b z h))) := by
  have hf₂ := (Lp.memLp u).ae_eq hu
  have hg₂ := (Lp.memLp v).ae_eq hv
  have hfu : hf₂.toLp f = u := Lp.ext (hf₂.coeFn_toLp.trans hu.symm)
  let j := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)
  obtain ⟨aₙ, haₙ, hlim⟩ := mem_closure_iff_seq_limit.mp
    ((show DenseRange j from SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top) u)
  choose F hF using haₙ
  have hFu : Tendsto (fun n => (F n).toLp 2) atTop (𝓝 u) :=
    hlim.congr fun n => (hF n).symm
  obtain ⟨G, hG⟩ := exists_schwartz_approximation_of_weightedSobolev U
  let U₀ := velocitySobolevInclusion ha hw U
  have hU₀ := toDistribution_velocitySobolevInclusion ha hw U
  have hG₂ := tendsto_eLpNorm_weighted_schwartz_sub le_rfl hv (hU₀.trans hU) (hG 0 ha 0 hw U₀ hU₀)
  simp only [Real.rpow_zero, one_mul] at hG₂
  rw [← hfu]
  exact tendsto_modifiedCutoffWeakCollision_eq_extension hK hβ hκ hT₀ hT ht Γ hΓ
    hf hg hf₂ hg₂ U h hh F G (hfu ▸ hFu) (hG a le_rfl w le_rfl U rfl) hG₂

end KineticTheory.Boltzmann.AMUXY.ARMA
