import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.FixedRieszAgreement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.ModifiedTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Interface.WeightedMacroMicro
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialLinearizedLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LowerTransport

/-! # Physical collision tests for polynomially weighted solutions

The Riesz lift identifies the energy forms in Theorem 5.2 and Remark 5.3 with the zeroth-order
collision pairings in (1.3). The graph embedding requires one extra velocity derivative and only the
weight shift used by that derivative.

The forms `Γ`, `L₁`, `L₂` of the weighted energy method are defined by the component sums
`∑_{α,β} (W^{2(ℓ-|β|)} ∂^α_β Γ(f, g), ∂^α_β h)`. To read off the paper's weak equation one tests
them with the weighted Riesz lift of a compact physical test `φ`, i.e. the graph element whose
energy pairing with every `h` equals `(h, φ)_{L²}`. Then all the derivatives fall back onto `φ` and
only the order-zero pairings `(Γ(f, g), φ)` and `(L f, φ)` remain.

## Main results

* `IsPowerLawNonCutoff.weightedCollision_eq_physical_of_ae`: the trilinear form tested with the lift
  of `φ` is `physicalPhaseCollision K f g φ` on measurable representatives.
* `IsPowerLawNonCutoff.weightedLinearized_eq_physical_of_ae`: the same for the two linearized parts,
  with the Maxwellian `√μ` in the fixed input.
* `modifiedCollision_eq_physical_of_ae` and `modifiedLinearized_eq_physical_of_ae`: the
  specializations to the modified weights `|2s + γ| (ℓ - |β|)` of Remark 5.3.

The general statements use any scale `ρ ≥ 0` with the step condition `hstep`. The identities on the
smooth core extend to the graph by continuity and density.

## Implementation notes

The Riesz-lift agreement (`Adjoint/Riesz/CollisionRieszAgreement.lean`) needs the kinetic factor to
be exactly `|v - v_*|^γ`. The proofs therefore pass to a kernel `K₀` with this kinetic part and the
same collision measure (`exists_kinetic_representative_eq_ang`). They identify the forms for `K₀`
and transfer them to `K`.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => smoothCollisionCore
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => smoothPhaseDerivatives
local notation "W" => MixedDerivativeGraph
local notation "pw" => modifiedWeightExponent
local notation "pρ" => fun ρ ℓ a => ρ * polynomialWeightExponent ℓ a

/-! ### The collision form on the lifted test -/

/-- The regularized-test embedding `j` and the dissipation embedding assign the same graph element
to a smooth compactly supported function. Both inclusions agree after composing with the map to the
energy space, and that map is injective. -/
private theorem AMUXY.JFA.weightedRegularizedCore_eq {K : CollisionKernel 3} {s γ ρ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ)
    (j : RegularizedTestSpace n n (pρ ρ ℓ) →L[ℝ] W K n ρ ℓ)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy n n (pρ ρ ℓ)) (φ : S) :
    j (smoothEnergyLinear (derivativeOrders (n + 1) (n + 1)) (fun a => pρ ρ ℓ a + 1) φ) =
      hK.smoothGraphLinear n ρ ℓ φ := by
  let v := smoothEnergyLinear (derivativeOrders (n + 1) (n + 1)) (fun a => pρ ρ ℓ a + 1) φ
  have he : (j v).toEnergy = regularizedToEnergy n n (pρ ρ ℓ) v := congrFun (congrArg
    DFunLike.coe hj) v
  apply PhaseDissipationSpace.toEnergy_injective
  change (j v).toEnergy = _
  rw [he]
  apply PhaseSobolevSpace.ext_ae
  exact ((regularizedToEnergy_representative v).trans (smoothEnergyLinear_spec _ _ φ).1).trans
    (hK.smoothGraphLinear_spec n ρ ℓ φ).1.symm

/-- The weighted collision form, evaluated on the Riesz lift of a compact test `φ`, is the paper's
weak collision pairing `(Γ(f, g), φ)` from (1.3) on measurable representatives `f`, `g` of the two
graph inputs. -/
theorem NonCutoff.IsPowerLawNonCutoff.weightedCollision_eq_physical_of_ae
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 3 ≤ n) {ρ ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ)
    (hρ : 0 ≤ ρ)
    (hstep : ∀ a i, pρ ρ ℓ a + (s + γ / 2) ≤ pρ ρ ℓ (a + Pi.single (Sum.inr i) 1) + 1)
    (j : RegularizedTestSpace n n (pρ ρ ℓ) →L[ℝ] W K n ρ ℓ)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy n n (pρ ρ ℓ))
    (Γ : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] ℝ)
    (hΓ : ∀ f g h : S,
      let L := hK.smoothGraphLinear n ρ ℓ
      Γ (L f) (L g) (L h) = phaseBackgroundPairing K (maxwellianDerivative []) f g
        (phaseEnergyTestAdjointCore (derivativeOrders n n) (pρ ρ ℓ) h))
    (u v : W K n ρ ℓ) (φ : S) {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hu : u.toEnergy.representative =ᵐ[volume] f) (hv : v.toEnergy.representative =ᵐ[volume] g) :
    Γ u v (j (weightedRieszLiftLinear (antitone_scaledPolynomialWeight ρ ℓ hρ) φ)) =
      physicalPhaseCollision K f g φ := by
  let L := hK.smoothGraphLinear n ρ ℓ
  let Hφ := j (weightedRieszLiftLinear (antitone_scaledPolynomialWeight ρ ℓ hρ) φ)
  let R := spatialDissipationRestriction hK (M := n) (p := pρ ρ ℓ)
    (fun a ha => weightBudget_nonneg hρ hℓ
      (⟨a, spatialDerivativeOrders_subset n n ha⟩ : Ix (derivativeOrders n n)))
  let B (u v : W K n ρ ℓ) := spatialPhysicalGraphPairing hK hγ ![R u, R v, R (L φ)]
  have hRep (u : W K n ρ ℓ) : (R u).toEnergy.representative =ᵐ[volume] u.toEnergy.representative :=
    dissipationRestriction_representative hK _ _ u
  have hPH (u v : W K n ρ ℓ) {F G : Phase → ℝ} (hF : Measurable F) (hG : Measurable G)
      (hU : u.toEnergy.representative =ᵐ[volume] F)
      (hV : v.toEnergy.representative =ᵐ[volume] G) : B u v = physicalPhaseCollision K F G φ := by
    refine spatialPhysicalGraphPairing_eq_physical hK hγ ![R u, R v, R (L φ)] ![F, G, φ] ?_ ?_
    · intro i
      fin_cases i
      · exact hF
      · exact hG
      · exact φ.property.1.continuous.measurable
    · intro i
      fin_cases i
      · exact (hRep u).trans hU
      · exact (hRep v).trans hV
      · exact (hRep (L φ)).trans (hK.smoothGraphLinear_spec n ρ ℓ φ).1
  have hCore (F G : S) : Γ (L F) (L G) Hφ = B (L F) (L G) := by
    have hR := hPH (L F) (L G) F.property.1.continuous.measurable G.property.1.continuous.measurable
      (hK.smoothGraphLinear_spec n ρ ℓ F).1 (hK.smoothGraphLinear_spec n ρ ℓ G).1
    rw [hR, hK.physicalPhaseCollision_eq_core]
    obtain ⟨K₀, hK₀, hk₀, hkin₀, hμ, _⟩ := hK.exists_kinetic_representative_eq_ang
    let T := (Γ (L F) (L G)).comp j
    have hTC (ψ : S) : T (smoothEnergyLinear (derivativeOrders (n + 1) (n + 1))
        (fun a => pρ ρ ℓ a + 1) ψ) = phaseBackgroundPairing K₀ (maxwellianDerivative [])
          F G (phaseEnergyTestAdjointCore (derivativeOrders n n) (pρ ρ ℓ) ψ) := by
      change Γ (L F) (L G) (j _) = _
      rw [weightedRegularizedCore_eq hK j hj, hΓ]
      simp only [phaseBackgroundPairing, backgroundCollisionPairing, hμ]
    obtain ⟨j₀, hj₀⟩ := hK₀.exists_regularizedToDissipation_of_shift (N := n) (M := n)
      hsoft (antitone_scaledPolynomialWeight ρ ℓ hρ) hstep
    have h := hK₀.fixedCollisionRieszAgreement hsoft hk₀ hkin₀ (.compact F) (.compact G)
      (Or.inl F.property.2) (antitone_scaledPolynomialWeight ρ ℓ hρ) (fun _ ha =>
        weightBudget_nonneg hρ hℓ (⟨_, ha⟩ : Ix _))
      j₀ hj₀ T hTC φ
    simpa only [T, ContinuousLinearMap.comp_apply, FixedCutoffField.field,
      phaseBackgroundPairing, backgroundCollisionPairing, hμ] using h
  have hB₀ (v : W K n ρ ℓ) : Continuous (fun u => B u v) := by
    have h := (continuous_spatialPhysicalGraphPairing_slot hK hsoft hγ hn ![0, R v, R (L φ)] 0).comp
      R.continuous
    have he (u : W K n ρ ℓ) : Function.update ![0, R v, R (L φ)] 0 (R u) =
        ![R u, R v, R (L φ)] := by
      funext i
      fin_cases i <;> rfl
    change Continuous (fun u : W K n ρ ℓ =>
      spatialPhysicalGraphPairing hK hγ (Function.update ![0, R v, R (L φ)] 0 (R u))) at h
    simpa only [he, B] using h
  have hB₁ (u : W K n ρ ℓ) : Continuous (B u) := by
    have h := (continuous_spatialPhysicalGraphPairing_slot hK hsoft hγ hn ![R u, 0, R (L φ)] 1).comp
      R.continuous
    have he (v : W K n ρ ℓ) : Function.update ![R u, 0, R (L φ)] 1 (R v) =
        ![R u, R v, R (L φ)] := by
      funext i
      fin_cases i <;> rfl
    change Continuous (fun v : W K n ρ ℓ =>
      spatialPhysicalGraphPairing hK hγ (Function.update ![R u, 0, R (L φ)] 1 (R v))) at h
    simpa only [he, B] using h
  have hd := hK.denseRange_smoothGraphLinear hsoft n (ρ := ρ) hρ ℓ
  have he₁ (F : S) : Γ (L F) v Hφ = B (L F) v :=
    congrFun (hd.equalizer (((Γ (L F)).flip Hφ).continuous) (hB₁ (L F)) (funext (hCore F))) v
  have he₂ := congrFun (hd.equalizer
    ((Γ.continuous.clm_apply continuous_const).clm_apply continuous_const) (hB₀ v) (funext he₁)) u
  exact he₂.trans (hPH u v hf hg hu hv)

/-- The collision identity of `weightedCollision_eq_physical_of_ae` for the modified weights of
Remark 5.3, i.e. the scale `ρ = |2s + γ|`. The step condition is `modifiedWeight_test_step`. -/
theorem NonCutoff.IsPowerLawNonCutoff.modifiedCollision_eq_physical_of_ae
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ)
    (j : RegularizedTestSpace n n (pw s γ ℓ) →L[ℝ] W K n |2 * s + γ| ℓ)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy n n (pw s γ ℓ))
    (Γ : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ] ℝ)
    (hΓ : ∀ f g h : S,
      let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      Γ (L f) (L g) (L h) = phaseBackgroundPairing K (maxwellianDerivative []) f g
        (phaseEnergyTestAdjointCore (derivativeOrders n n) (pw s γ ℓ) h))
    (u v : W K n |2 * s + γ| ℓ) (φ : S) {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hu : u.toEnergy.representative =ᵐ[volume] f) (hv : v.toEnergy.representative =ᵐ[volume] g) :
    Γ u v (j (weightedRieszLiftLinear (antitone_modifiedWeightExponent s γ ℓ) φ)) =
      physicalPhaseCollision K f g φ :=
  hK.weightedCollision_eq_physical_of_ae hsoft hγ hn hℓ (abs_nonneg _)
    (modifiedWeight_test_step hsoft (by linarith only [(trilinear_range_iff.mp hγ).2]) ℓ)
    j hj Γ hΓ u v φ hf hg hu hv

/-! ### The linearized forms on the lifted test -/

/-- On smooth inputs the weighted linearized component sum, tested with the Riesz lift of `φ`,
reduces to minus the velocity pairing of `f` against the original test `φ`. This is the Riesz-lift
identity applied to the component sum. -/
private theorem AMUXY.JFA.weightedLinearized_core_test
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ)
    (hρ : 0 ≤ ρ)
    (hstep : ∀ a i, pρ ρ ℓ a + (s + γ / 2) ≤ pρ ρ ℓ (a + Pi.single (Sum.inr i) 1) + 1)
    (j : RegularizedTestSpace n n (pρ ρ ℓ) →L[ℝ] W K n ρ ℓ)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy n n (pρ ρ ℓ))
    (side : FixedCollisionInput) (B : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] ℝ)
    (hB : ∀ f h : S, B (hK.smoothGraphLinear n ρ ℓ f)
      (hK.smoothGraphLinear n ρ ℓ h) =
        ∑ a : Ix (derivativeOrders n n),
          side.energyComponentCore hK a.val (pρ ρ ℓ a.val) f h)
    (f φ : S) :
    B (hK.smoothGraphLinear n ρ ℓ f)
      (j (weightedRieszLiftLinear (antitone_scaledPolynomialWeight ρ ℓ hρ) φ)) =
        -side.pairing K [] [] f φ := by
  let L := hK.smoothGraphLinear n ρ ℓ
  let T := -(B (L f)).comp j
  let F : FixedCutoffField := match side with
    | .first => .maxwellian
    | .second => .compact f
  let G : FixedCutoffField := match side with
    | .first => .compact f
    | .second => .maxwellian
  have hc : HasCompactSupport F.field ∨ HasCompactSupport G.field := by
    cases side
    · exact Or.inr f.property.2
    · exact Or.inl f.property.2
  have hPair (K' : CollisionKernel 3) (ψ : S) : side.pairing K' [] [] f ψ =
      phaseBackgroundPairing K' (maxwellianDerivative []) F.field G.field ψ := by
    cases side <;> rfl
  obtain ⟨K₀, hK₀, hk₀, hkin₀, hμ, _⟩ := hK.exists_kinetic_representative_eq_ang
  have hT (ψ : S) : T (smoothEnergyLinear (derivativeOrders (n + 1) (n + 1))
      (fun a => pρ ρ ℓ a + 1) ψ) =
      phaseBackgroundPairing K₀ (maxwellianDerivative []) F.field G.field
        (phaseEnergyTestAdjointCore (derivativeOrders n n) (pρ ρ ℓ) ψ) := by
    change -B (L f) (j _) = _
    rw [weightedRegularizedCore_eq hK j hj, hB,
      FixedCollisionInput.sum_energyComponentCore_eq hK side (derivativeOrders n n)
        (pρ ρ ℓ) f ψ, neg_neg, hPair]
    simp only [phaseBackgroundPairing, backgroundCollisionPairing, hμ]
  obtain ⟨j₀, hj₀⟩ := hK₀.exists_regularizedToDissipation_of_shift (N := n) (M := n)
    hsoft (antitone_scaledPolynomialWeight ρ ℓ hρ) hstep
  have h := hK₀.fixedCollisionRieszAgreement hsoft hk₀ hkin₀ F G hc
    (antitone_scaledPolynomialWeight ρ ℓ hρ)
    (fun _ ha => weightBudget_nonneg hρ hℓ (⟨_, ha⟩ : Ix _)) j₀ hj₀ T hT φ
  rw [hPair]
  apply neg_injective
  rw [neg_neg]
  simpa only [T, neg_apply, ContinuousLinearMap.comp_apply,
    phaseBackgroundPairing, backgroundCollisionPairing, hμ] using h

/-- Each linearized part `L₁`, `L₂` agrees with the physical weak equation on the Riesz lift of a
compact test, on graph representatives. The fixed input is `√μ` in the first slot for `L₁` and in
the second slot for `L₂`, matching `L₁ g = -Γ(√μ, g)` and `L₂ g = -Γ(g, √μ)` (p. 918). -/
theorem NonCutoff.IsPowerLawNonCutoff.weightedLinearized_eq_physical_of_ae
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} {ρ ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ)
    (hρ : 0 ≤ ρ)
    (hstep : ∀ a i, pρ ρ ℓ a + (s + γ / 2) ≤ pρ ρ ℓ (a + Pi.single (Sum.inr i) 1) + 1)
    (j : RegularizedTestSpace n n (pρ ρ ℓ) →L[ℝ] W K n ρ ℓ)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy n n (pρ ρ ℓ))
    (side : FixedCollisionInput) (B : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] ℝ)
    (hB : ∀ f h : S, B (hK.smoothGraphLinear n ρ ℓ f)
      (hK.smoothGraphLinear n ρ ℓ h) =
        ∑ a : Ix (derivativeOrders n n),
          side.energyComponentCore hK a.val (pρ ρ ℓ a.val) f h)
    (u : W K n ρ ℓ) (φ : S) {f : Phase → ℝ} (hf : Measurable f)
    (hu : u.toEnergy.representative =ᵐ[volume] f) :
    B u (j (weightedRieszLiftLinear (antitone_scaledPolynomialWeight ρ ℓ hρ) φ)) =
      -(match side with
        | .first => physicalPhaseCollision K (fun z => Real.sqrt (stdMaxwellian 3 z.2)) f φ
        | .second => physicalPhaseCollision K f (fun z => Real.sqrt (stdMaxwellian 3 z.2)) φ) := by
  let L := hK.smoothGraphLinear n ρ ℓ
  let Hφ := j (weightedRieszLiftLinear (antitone_scaledPolynomialWeight ρ ℓ hρ) φ)
  let R := spatialDissipationRestriction hK (M := n) (p := pρ ρ ℓ)
    (fun a ha => weightBudget_nonneg hρ hℓ
      (⟨a, spatialDerivativeOrders_subset n n ha⟩ : Ix (derivativeOrders n n)))
  let C := (spatialOrderZeroCLM n).comp R
  let B₀ := spatialFixedInputCLM hK hγ side
  have hRep (u : W K n ρ ℓ) : (C u).toEnergy.representative =ᵐ[volume] u.toEnergy.representative
    := by
    change (spatialOrderZeroCLM n (R u)).toEnergy.representative =ᵐ[volume] _
    rw [spatialOrderZeroCLM_representative]
    exact dissipationRestriction_representative hK _ _ u
  have hφ := (hRep (L φ)).trans (hK.smoothGraphLinear_spec n ρ ℓ φ).1
  have hCore (F : S) : B (L F) Hφ = B₀ (C (L F)) (C (L φ)) := by
    change B (L F) (j (weightedRieszLiftLinear (antitone_scaledPolynomialWeight ρ ℓ hρ) φ)) =
      spatialFixedInputCLM hK hγ side (C (L F)) (C (L φ))
    rw [weightedLinearized_core_test hK hsoft hℓ hρ hstep j hj side B hB F φ,
      spatialFixedInputCLM_apply]
    have hh := spatialFixedInputForm_eq_physical hK hγ side (C (L F)) (C (L φ))
      F.property.1.continuous.measurable φ.property.1.continuous.measurable
      ((hRep (L F)).trans (hK.smoothGraphLinear_spec n ρ ℓ F).1) hφ
    exact (hh.trans (congrArg Neg.neg (hK.physicalFixedPairing_eq_core side F φ))).symm
  have hd := hK.denseRange_smoothGraphLinear hsoft n (ρ := ρ) hρ ℓ
  have h := congrFun (hd.equalizer (B.flip Hφ).continuous
    ((B₀.flip (C (L φ))).continuous.comp C.continuous) (funext hCore)) u
  change B u Hφ = B₀ (C u) (C (L φ)) at h
  change B u Hφ = _
  rw [h, show B₀ = spatialFixedInputCLM hK hγ side from rfl, spatialFixedInputCLM_apply]
  exact spatialFixedInputForm_eq_physical hK hγ side (C u) (C (L φ)) hf
    φ.property.1.continuous.measurable ((hRep u).trans hu) hφ

/-- The linearized identity of `weightedLinearized_eq_physical_of_ae` for the modified weights of
Remark 5.3, i.e. the scale `ρ = |2s + γ|`. -/
theorem NonCutoff.IsPowerLawNonCutoff.modifiedLinearized_eq_physical_of_ae
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} {ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ)
    (j : RegularizedTestSpace n n (pw s γ ℓ) →L[ℝ] W K n |2 * s + γ| ℓ)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy n n (pw s γ ℓ))
    (side : FixedCollisionInput) (B : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ] ℝ)
    (hB : ∀ f h : S, B (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
      (hK.smoothGraphLinear n |2 * s + γ| ℓ h) =
        ∑ a : Ix (derivativeOrders n n),
          side.energyComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (u : W K n |2 * s + γ| ℓ) (φ : S) {f : Phase → ℝ} (hf : Measurable f)
    (hu : u.toEnergy.representative =ᵐ[volume] f) :
    B u (j (weightedRieszLiftLinear (antitone_modifiedWeightExponent s γ ℓ) φ)) =
      -(match side with
        | .first => physicalPhaseCollision K (fun z => Real.sqrt (stdMaxwellian 3 z.2)) f φ
        | .second => physicalPhaseCollision K f (fun z => Real.sqrt (stdMaxwellian 3 z.2)) φ) :=
  hK.weightedLinearized_eq_physical_of_ae hsoft hγ hℓ (abs_nonneg _)
    (modifiedWeight_test_step hsoft (by linarith only [(trilinear_range_iff.mp hγ).2]) ℓ)
    j hj side B hB u φ hf hu

end KineticTheory.Boltzmann
