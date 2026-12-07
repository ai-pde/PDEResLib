import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealJet
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointResidual

/-! # Riesz representation of the tested viscous residual -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal InnerProductSpace PDEResLib.TorusSobolev SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- If `P` belongs to $L^2$ with respect to `ν`, then there exists `A : ℝ → H` such that `A`
belongs to $L^2$ with respect to `ν` and for every `t u`, `⟪A t, u⟫_ℝ` equals `P t (J u)`. -/
private theorem exists_memLp_riesz_precomp {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure ℝ} (J : H →L[ℝ] E) {P : ℝ → StrongDual ℝ E} (hP : MemLp P 2 ν) :
    ∃ A : ℝ → H, MemLp A 2 ν ∧ ∀ t u, ⟪A t, u⟫_ℝ = P t (J u) := by
  let D : StrongDual ℝ E →L[ℝ] StrongDual ℝ H :=
    (ContinuousLinearMap.compL ℝ H E ℝ).flip J
  let R := (InnerProductSpace.toDual ℝ H).symm
  let L : StrongDual ℝ E →L[ℝ] H := R.toLinearIsometry.toContinuousLinearMap.comp D
  refine ⟨fun t => L (P t), (L.comp_memLp (hP.toLp _)).ae_eq (hP.coeFn_toLp.fun_comp L), ?_⟩
  intro t u
  rw [← InnerProductSpace.toDual_apply_apply]
  change (InnerProductSpace.toDual ℝ H (R (D (P t)))) u = P t (J u)
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- If `P` belongs to $L^2$ with respect to `ν`, then there exists `A : ℝ → H` such that `A`
belongs to $L^2$ with respect to `ν` and for every `t u`, `(⟪A t, u⟫_ℂ).re` equals `P t (J u)`. -/
private theorem exists_memLp_riesz_precomp_complex {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {ν : Measure ℝ} (J : H →L[ℂ] E) {P : ℝ → StrongDual ℝ E} (hP : MemLp P 2 ν) :
    ∃ A : ℝ → H, MemLp A 2 ν ∧ ∀ t u, (⟪A t, u⟫_ℂ).re = P t (J u) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let J' : H →L[ℝ] E :=
    { toFun := J
      map_add' := J.map_add
      map_smul' := fun c u => by
        change J ((c : ℂ) • u) = c • J u
        rw [J.map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
        rfl
      cont := J.continuous }
  exact exists_memLp_riesz_precomp J' hP

open NonCutoff

/-- The weighted jet space of regularity one. -/
local notation "U" => WeightedJet 1
/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- The inner product space structure over `ℂ` on `WeightedJet s m₀ k`. -/
local instance weightedJetComplexInnerProductSpace (s k : ℝ) (m₀ : ℝ≥0) :
    InnerProductSpace ℂ (WeightedJet s m₀ k) := by
  letI (a : SpatialDerivative) : InnerProductSpace ℂ (PhaseL2 s (derivativeWeight m₀ k a)) :=
    MeasureTheory.L2.innerProductSpace
  letI : InnerProductSpace ℂ (PhaseJet s m₀ k) :=
    PiLp.innerProductSpace (fun a => PhaseL2 s (derivativeWeight m₀ k a))
  exact Submodule.innerProductSpace (weightedJetSubmodule s m₀ k)

/-- Inclusion of the top viscous component into the top energy component. -/
def viscousPhaseToEnergyPhase (m₀ : ℝ≥0) (k : ℝ) :
    U m₀ (k + 3 * m₀) →L[ℂ] PhaseL2 0 (derivativeWeight m₀ k none) :=
  (WeightedJet.component none).comp
    (WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity)))

/-- Riesz realizes the residual for a separated smooth test as an element
of the time-integrated viscous space in (7.10). -/
theorem exists_viscous_adjoint_riesz {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ))
    {g : ℝ → PhaseL2 0 (derivativeWeight m₀ k none)}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ∃ A : ℝ → U m₀ (k + 3 * m₀), MemLp A 2 (volume.restrict (Ioo 0 T)) ∧ ∀ t u,
        let G (x : Position) (v : V) := stdMaxwellian 3 v + (velocityRepresentative (g t x) v).re
        let a := viscousPhaseToEnergyPhase m₀ k u
        (⟪A t, u⟫_ℂ).re = (-((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * phaseMomentCLM _ n φ a -
          (η t : ℂ) * (phaseMomentCLM _ n (transportTest n φ) a +
            collisionMoment K n φ G (fun x v => (velocityRepresentative (a x) v).re) -
            2 * (κ : ℂ) * phaseMomentCLM _ n (viscosityTest m₀ lam φ) a)).re := by
  let J := viscousPhaseToEnergyPhase m₀ k
  obtain ⟨P, hP, he⟩ := exists_memLp_viscous_frozen_density_residual
    hK hk hs hγ hγ₁ hkin hw n φ η hg
  obtain ⟨A, hA, hAeq⟩ := exists_memLp_riesz_precomp_complex J hP
  exact ⟨A, hA, fun t u => (hAeq t u).trans (he t (J u))⟩

/-- The real subspace of a weighted jet space. -/
local notation "RJet" => WeightedJet.realSubmodule
/-- Local notation for `fun m₀ k => PhaseL2 0 (derivativeWeight m₀ k none)`. -/
local notation "P₀" => fun m₀ k => PhaseL2 0 (derivativeWeight m₀ k none)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 700000 in
/-- The real viscous Hilbert jet tested through the top energy coordinate. -/
def realViscousJetToEnergyPhase (m₀ : ℝ≥0) (k : ℝ) :
    RJet 1 m₀ (k + 3 * m₀) →L[ℝ] P₀ m₀ k := by
  let J := viscousPhaseToEnergyPhase m₀ k
  refine { toFun := fun u => J u.val, map_add' := ?_, map_smul' := ?_,
           cont := J.continuous.comp continuous_subtype_val }
  · intro u v
    exact J.map_add u.val v.val
  · intro r u
    change J ((r : ℂ) • u.val) = r • J u.val
    rw [map_smul]
    rfl

set_option synthInstance.maxHeartbeats 150000 in
/-- Riesz represents a tested residual in the real viscous jet, including
the compatibility conditions between its spatial derivative components. -/
theorem exists_real_viscous_jet_adjoint_riesz {m₀ : ℝ≥0} {k : ℝ} {ν : Measure ℝ}
    {P : ℝ → StrongDual ℝ (P₀ m₀ k)} (hP : MemLp P 2 ν) :
    let Vκ := RJet 1 m₀ (k + 3 * m₀)
    ∃ A : ℝ → Vκ, MemLp A 2 ν ∧
      ∀ t u, ⟪A t, u⟫_ℝ = P t (realViscousJetToEnergyPhase m₀ k u) :=
  @exists_memLp_riesz_precomp (RJet 1 m₀ (k + 3 * m₀)) (P₀ m₀ k)
    inferInstance (WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀))
    (WeightedJet.realSubmoduleCompleteSpace 1 m₀ (k + 3 * m₀)) inferInstance inferInstance
    ν (realViscousJetToEnergyPhase m₀ k) P hP

set_option synthInstance.maxHeartbeats 150000 in
/-- Real Riesz representation of the residual for a separated smooth test as an element
of the time-integrated viscous space in (7.10). -/
theorem exists_real_viscous_adjoint_riesz {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ))
    {g : ℝ → PhaseL2 0 (derivativeWeight m₀ k none)}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ∃ A : ℝ → RJet 1 m₀ (k + 3 * m₀), MemLp A 2 (volume.restrict (Ioo 0 T)) ∧ ∀ t u,
        let G (x : Position) (v : V) := stdMaxwellian 3 v + (velocityRepresentative (g t x) v).re
        let a := realViscousJetToEnergyPhase m₀ k u
        ⟪A t, u⟫_ℝ = (-((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * phaseMomentCLM _ n φ a -
          (η t : ℂ) * (phaseMomentCLM _ n (transportTest n φ) a +
            collisionMoment K n φ G (fun x v => (velocityRepresentative (a x) v).re) -
            2 * (κ : ℂ) * phaseMomentCLM _ n (viscosityTest m₀ lam φ) a)).re := by
  let J := realViscousJetToEnergyPhase m₀ k
  obtain ⟨P, hP, he⟩ := exists_memLp_viscous_frozen_density_residual
    hK hk hs hγ hγ₁ hkin hw n φ η hg
  obtain ⟨A, hA, hAeq⟩ := exists_real_viscous_jet_adjoint_riesz (m₀ := m₀) (k := k) hP
  exact ⟨A, hA, fun t u => (hAeq t u).trans (he t (J u))⟩

end KineticTheory.Boltzmann.AMSY
