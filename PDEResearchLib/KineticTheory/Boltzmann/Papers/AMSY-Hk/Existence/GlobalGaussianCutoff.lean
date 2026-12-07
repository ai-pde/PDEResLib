import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianEmbedding
import PDEResearchLib.KineticTheory.Landau.CoercivityDensity

/-! # Localizing polynomial data into the conjugated Gaussian phase space -/

open MeasureTheory Set PDEResLib FourierMultiplierL2
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The Gaussian velocity space in dimension three. -/
local notation "L" => GaussianVelocitySpace 3

/-- The velocity cutoff divided by the square root of the standard Maxwellian. -/
private def gaussianCutoffFun (R : ℕ) (v : V) : ℂ :=
  (Landau.cutoff R v : ℂ) * (Real.sqrt (stdMaxwellian 3 v) : ℂ)⁻¹

/-- `gaussianCutoffFun R` is continuous. -/
private theorem continuous_gaussianCutoffFun (R : ℕ) : Continuous (gaussianCutoffFun R) := by
  apply (Complex.continuous_ofReal.comp (Landau.contDiff_cutoff R).continuous).mul
  exact (Complex.continuous_ofReal.comp continuous_stdMaxwellian.sqrt).inv₀
    fun v => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (stdMaxwellian_pos v)).ne'

/-- There exists `C : ℝ` such that for every `v : V`, the norm of `gaussianCutoffFun R v` is
bounded above by `C`. -/
private theorem exists_norm_gaussianCutoffFun_le (R : ℕ) :
    ∃ C : ℝ, ∀ v : V, ‖gaussianCutoffFun R v‖ ≤ C := by
  have hc : HasCompactSupport (gaussianCutoffFun R) := by
    unfold gaussianCutoffFun
    exact ((Landau.hasCompactSupport_cutoff (d := 3) R).comp_left
      Complex.ofReal_zero).mul_right
  exact (continuous_gaussianCutoffFun R).bounded_above_of_compact_support hc

/-- The compactly supported multiplier for moving from physical to Gaussian coordinates. -/
def gaussianCutoffSymbol (R : ℕ) : BoundedSymbol V where
  m := gaussianCutoffFun R
  measurable := (continuous_gaussianCutoffFun R).measurable
  bound := (exists_norm_gaussianCutoffFun_le R).choose
  norm_le := (exists_norm_gaussianCutoffFun_le R).choose_spec

/-- `(weightedToL2 3 w u : V → ℂ)` agrees with `velocityRepresentative u` almost everywhere with
respect to `volume`. -/
private theorem ae_weightedToL2 (w : ℝ≥0) (u : WeightedVelocitySpace 3 w) :
    (weightedToL2 3 w u : V → ℂ) =ᵐ[volume] velocityRepresentative u := by
  filter_upwards [coeFn_mulL2 (invBracketSymbol 3 w) (weightedL2Equiv 3 w u)] with v hv
  change mulL2 (invBracketSymbol 3 w) (weightedL2Equiv 3 w u) v = _
  rw [hv, velocityRepresentative, bracketWeight_eq]
  rfl

/-- `(weightedToL2 3 w u : 𝓢'(V, ℂ))` equals `u.toDistribution`. -/
private theorem toDistribution_weightedToL2 (w : ℝ≥0) (u : WeightedVelocitySpace 3 w) :
    (weightedToL2 3 w u : 𝓢'(V, ℂ)) = u.toDistribution := by
  ext φ
  rw [Lp.toTemperedDistribution_apply, toDistribution_apply_eq_integral_velocityRepresentative]
  exact integral_congr_ae ((ae_weightedToL2 w u).mono fun v h => congrArg (φ v * ·) h)

/-- The velocity cutoff acting continuously from the weighted velocity space to unweighted $L^2$.
-/
private def commonVelocityCutoff {w : ℝ} (R : ℕ) (q : ℝ≥0) (hq : (q : ℝ) ≤ w) :
    WeightedVelocitySpace 3 w →L[ℂ] L :=
  (mulL2CLM (gaussianCutoffSymbol R)).comp
    ((weightedToL2 3 q).comp (WeightedBesselPotentialSpace.inclusionWeight ℂ hq))

/-- Assume `(q : ℝ) ≤ w`, `(q : ℝ) ≤ z`, and `u.toDistribution = v.toDistribution`. Then
`commonVelocityCutoff R q hw u` equals `commonVelocityCutoff R q hz v`. -/
private theorem commonVelocityCutoff_eq_of_toDistribution_eq {w z : ℝ}
    (R : ℕ) (q : ℝ≥0) (hw : (q : ℝ) ≤ w) (hz : (q : ℝ) ≤ z)
    (u : WeightedVelocitySpace 3 w) (v : WeightedVelocitySpace 3 z)
    (h : u.toDistribution = v.toDistribution) :
    commonVelocityCutoff R q hw u = commonVelocityCutoff R q hz v := by
  have he : weightedToL2 3 q (WeightedBesselPotentialSpace.inclusionWeight ℂ hw u) =
      weightedToL2 3 q (WeightedBesselPotentialSpace.inclusionWeight ℂ hz v) := by
    apply injective_lp_toTemperedDistribution
    simpa only [Lp.toTemperedDistributionCLM_apply,
      toDistribution_weightedToL2, WeightedBesselPotentialSpace.toDistribution_inclusionWeight]
      using h
  exact congrArg (mulL2CLM (gaussianCutoffSymbol R)) he

/-- If `(q : ℝ) ≤ w`, then `torusModeCoeff L n ((commonVelocityCutoff R q hw).compLpL 2 volume u)`
equals `commonVelocityCutoff R q hw (phaseFourierCoeff 0 w n u)`. -/
private theorem torusModeCoeff_commonVelocityCutoff {w : ℝ}
    (R : ℕ) (q : ℝ≥0) (hw : (q : ℝ) ≤ w) (u : PhaseL2 0 w) (n : Fin 3 → ℤ) :
    torusModeCoeff L n ((commonVelocityCutoff R q hw).compLpL 2 volume u) =
      commonVelocityCutoff R q hw (phaseFourierCoeff 0 w n u) := by
  rw [torusModeCoeff_compLpL, torusModeCoeff_apply, phaseFourierCoeff_eq]

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 170000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cutoff in (S2) sends the weighted polynomial phase space to the
two-derivative Gaussian space. -/
def gaussianSpatialCutoff {m₀ : ℝ≥0} {k : ℝ} (R : ℕ) (hk : 0 ≤ k - 2 * m₀) :
    WeightedJet 0 m₀ k →L[ℂ] GaussianSpatialSpace := by
  let A (a : SpatialDerivative) := commonVelocityCutoff R ⟨k - 2 * m₀, hk⟩
    (commonWeight_le m₀ k a)
  let U : WeightedJet 0 m₀ k →L[ℂ] PiLp 2 (fun _ : SpatialDerivative => GaussianPhaseSpace 3) :=
    (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a => ((A a).compLpL 2 volume).comp (WeightedJet.component a))
  refine U.codRestrict _ fun f => ?_
  apply (mem_gaussianSpatialSubmodule _).mpr
  intro a n
  change torusModeCoeff L n ((A a).compLpL 2 volume (f.component a)) =
    a.symbol n • torusModeCoeff L n ((A none).compLpL 2 volume (f.component none))
  rw [show torusModeCoeff L n ((A a).compLpL 2 volume (f.component a)) =
      A a (phaseFourierCoeff 0 _ n (f.component a)) from
    torusModeCoeff_commonVelocityCutoff _ _ _ _ _]
  rw [show torusModeCoeff L n ((A none).compLpL 2 volume (f.component none)) =
      A none (phaseFourierCoeff 0 _ n (f.component none)) from
    torusModeCoeff_commonVelocityCutoff _ _ _ _ _]
  rw [← map_smul]
  apply commonVelocityCutoff_eq_of_toDistribution_eq
  rw [WeightedBesselPotentialSpace.toDistribution_smul]
  exact f.toDistribution_phaseFourierCoeff_component a n

/-- If `(q : ℝ) ≤ w`, then `(commonVelocityCutoff R q hq u : V → ℂ)` agrees with the map `fun v =>
gaussianCutoffFun R v * velocityRepresentative u v` almost everywhere with respect to `volume`. -/
private theorem ae_commonVelocityCutoff {w : ℝ} (R : ℕ) (q : ℝ≥0)
    (hq : (q : ℝ) ≤ w) (u : WeightedVelocitySpace 3 w) :
    (commonVelocityCutoff R q hq u : V → ℂ) =ᵐ[volume]
      fun v => gaussianCutoffFun R v * velocityRepresentative u v := by
  let u₀ := WeightedBesselPotentialSpace.inclusionWeight ℂ hq u
  have hu : u₀.toDistribution = u.toDistribution :=
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight _ _
  have hRep := velocityRepresentative_congr u₀ u hu
  filter_upwards [coeFn_mulL2 (gaussianCutoffSymbol R) (weightedToL2 3 q u₀),
    ae_weightedToL2 q u₀, hRep] with v hv hv₀ hv₁
  change mulL2 (gaussianCutoffSymbol R) (weightedToL2 3 q u₀) v = _
  rw [hv, hv₀, hv₁]
  rfl

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 155000 in
set_option backward.isDefEq.respectTransparency false in
/-- The maps used in (S2) multiply the physical velocity representatives by
the smooth cutoff, for each of the spatial derivatives. -/
theorem ae_gaussianSpatialEmbedding_cutoff {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (f : WeightedJet 0 m₀ k) (a : SpatialDerivative) :
    ∀ᵐ x : Position ∂volume,
      (velocityRepresentative
        ((gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk f)).component a x))
        =ᵐ[volume] fun v => (Landau.cutoff R v : ℂ) *
          velocityRepresentative (f.component a x) v := by
  let A := commonVelocityCutoff R ⟨k - 2 * m₀, hk⟩ (commonWeight_le m₀ k a)
  let E := gaussianEmbedding 3 (derivativeWeight m₀ k a)
  have he : (gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk f)).component a =
      (E.compLpL 2 volume) ((A.compLpL 2 volume) (f.component a)) :=
    gaussianSpatialEmbedding_component m₀ k (gaussianSpatialCutoff R hk f) a
  rw [he]
  filter_upwards [E.coeFn_compLpL ((A.compLpL 2 volume) (f.component a)),
    A.coeFn_compLpL (f.component a)] with x hx hx'
  rw [hx, hx']
  filter_upwards [ae_velocityRepresentative_gaussianEmbedding (derivativeWeight m₀ k a)
    (A (f.component a x)), ae_commonVelocityCutoff R ⟨k - 2 * m₀, hk⟩
    (commonWeight_le m₀ k a) (f.component a x)] with v hv hv'
  rw [hv, hv', gaussianCutoffFun]
  have hμ : (Real.sqrt (stdMaxwellian 3 v) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (stdMaxwellian_pos v)).ne'
  field_simp

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The localization supplies the physical cutoff divided by the square
root of the Maxwellian on almost every velocity slice. -/
theorem ae_gaussianSpatialCutoff_component {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (f : WeightedJet 0 m₀ k) (a : SpatialDerivative) :
    ∀ᵐ x : Position ∂volume,
      (fun v => (gaussianSpatialCutoff R hk f).component a x v) =ᵐ[volume]
        fun v => ((Landau.cutoff R v : ℂ) * (Real.sqrt (stdMaxwellian 3 v) : ℂ)⁻¹) *
          velocityRepresentative (f.component a x) v := by
  let A := commonVelocityCutoff R ⟨k - 2 * m₀, hk⟩ (commonWeight_le m₀ k a)
  have he : (gaussianSpatialCutoff R hk f).component a =
      A.compLpL 2 volume (f.component a) := rfl
  rw [he]
  filter_upwards [A.coeFn_compLpL (f.component a)] with x hx
  change (A.compLpL 2 volume (f.component a)) x = _ at hx
  rw [hx]
  exact ae_commonVelocityCutoff R ⟨k - 2 * m₀, hk⟩ (commonWeight_le m₀ k a)
    (f.component a x)

end KineticTheory.Boltzmann.AMSY
