import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.PhaseLeibnizTerms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightAllocation.SmoothWeightedGraph

/-! # A common linear core for the collision forms

The collision forms of Section 4 of [AMUXY12] are defined on smooth compactly supported phase
functions and extended by density to the weighted energy spaces. This file sets up the common
core: the submodule `smoothCollisionCore` of smooth compactly supported functions on
`ℝ³_x × ℝ³_v`, the phase derivatives `∂^a` as linear maps on it, and the linear lift of the core
into every mixed derivative graph `MixedDerivativeGraph K n ρ ℓ`. In the soft range this lift has
dense range.

## Main definitions

* `smoothCollisionCore`: the core, as a submodule of `Phase → ℝ`.
* `smoothCollisionCoreDerivative a`: `f ↦ ∂^a f` on the core.
* `IsPowerLawNonCutoff.smoothGraphLinear hK n ρ ℓ`: the linear lift into the graph.

## Main results

* `IsPowerLawNonCutoff.smoothGraphLinear_spec`: the lift is represented by `f` and its weighted
  components are `⟨v⟩^p ∂^a f`.
* `IsPowerLawNonCutoff.denseRange_smoothGraphLinear`: density of the core in the graph for
  `γ + 2s ≤ 0` and `ρ ≥ 0`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "A" => PhaseMultiIndex 3 3
local notation "V" => Vel 3
local notation "I" => PhaseDerivativeIndex

/-- The compact smooth phase fields, viewed as a submodule of raw functions:
`{f : ℝ³ × ℝ³ → ℝ | f smooth with compact support}`. -/
def smoothCollisionCore : Submodule ℝ (Phase → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, by simp [HasCompactSupport]⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, hf.2.smul_left (f := fun _ => c)⟩

/-- Phase derivatives are additive on smooth fields. -/
private theorem smoothPhaseDerivatives_add {f g : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : A) :
    smoothPhaseDerivatives (f + g) a = smoothPhaseDerivatives f a + smoothPhaseDerivatives g a := by
  obtain ⟨w, rfl⟩ := exists_phaseWordIndex_eq a
  induction w with
  | nil => simp [phaseWordIndex]
  | cons i w ih =>
    have he (u : Phase → ℝ) (hu : ContDiff ℝ ∞ u) :
        smoothPhaseDerivatives u (phaseWordIndex (i :: w)) =
          fun z => fderiv ℝ (smoothPhaseDerivatives u (phaseWordIndex w)) z (phaseDirection i) := by
      funext z
      rw [fderiv_smoothPhaseDerivatives hu, phaseWordIndex, add_comm]
    have hfg : ContDiff ℝ ∞ (f + g) := hf.add hg
    rw [he (f + g) hfg, he f hf, he g hg, ih]
    funext z
    have hF := (contDiff_smoothPhaseDerivatives hf (phaseWordIndex w)).differentiable (by simp)
    have hG := (contDiff_smoothPhaseDerivatives hg (phaseWordIndex w)).differentiable (by simp)
    rw [fderiv_add hF.differentiableAt hG.differentiableAt]
    rfl

/-- Phase derivatives are homogeneous on smooth fields. -/
private theorem smoothPhaseDerivatives_smul {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (c : ℝ) (a : A) :
    smoothPhaseDerivatives (c • f) a = c • smoothPhaseDerivatives f a := by
  obtain ⟨w, rfl⟩ := exists_phaseWordIndex_eq a
  induction w with
  | nil => simp [phaseWordIndex]
  | cons i w ih =>
    have he (u : Phase → ℝ) (hu : ContDiff ℝ ∞ u) :
        smoothPhaseDerivatives u (phaseWordIndex (i :: w)) =
          fun z => fderiv ℝ (smoothPhaseDerivatives u (phaseWordIndex w)) z (phaseDirection i) := by
      funext z
      rw [fderiv_smoothPhaseDerivatives hu, phaseWordIndex, add_comm]
    have hcf : ContDiff ℝ ∞ (c • f) := hf.const_smul c
    rw [he (c • f) hcf, he f hf, ih]
    funext z
    have hF := (contDiff_smoothPhaseDerivatives hf (phaseWordIndex w)).differentiable (by simp)
    rw [fderiv_const_smul hF.differentiableAt]
    rfl

/-- Phase differentiation as a linear endomorphism of the smooth core. -/
def smoothCollisionCoreDerivative (a : A) : smoothCollisionCore →ₗ[ℝ] smoothCollisionCore where
  toFun f := ⟨smoothPhaseDerivatives f a,
    contDiff_smoothPhaseDerivatives f.property.1 a,
    hasCompactSupport_smoothPhaseDerivatives f.property.2 a⟩
  map_add' f g := Subtype.ext (smoothPhaseDerivatives_add f.property.1 g.property.1 a)
  map_smul' c f := Subtype.ext (smoothPhaseDerivatives_smul f.property.1 c a)

/-- The graph element of a core function, chosen from `exists_mixedDerivativeGraph_of_smooth`. -/
private def smoothGraphLift {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (n : ℕ) (ρ ℓ : ℝ) (f : smoothCollisionCore) : MixedDerivativeGraph K n ρ ℓ :=
  (hK.exists_mixedDerivativeGraph_of_smooth n ρ ℓ f.property.1 f.property.2).choose

/-- The chosen graph element is represented by `f` and has the classical weighted derivatives as
components. -/
private theorem smoothGraphLift_spec
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (n : ℕ) (ρ ℓ : ℝ) (f : smoothCollisionCore) :
    (smoothGraphLift hK n ρ ℓ f).toEnergy.representative =ᵐ[volume] f ∧
      ∀ a : I (derivativeOrders n n), ∀ p : ℝ,
        mixedWeightedComponent (smoothGraphLift hK n ρ ℓ f).toEnergy a.val p =ᵐ[volume]
          phaseBracketMul p (smoothPhaseDerivatives f a.val) :=
  (hK.exists_mixedDerivativeGraph_of_smooth n ρ ℓ f.property.1 f.property.2).choose_spec

/-- The stored component of index `a` is `⟨v⟩^{ρ(ℓ - |β|)} ∂^a f` almost everywhere. -/
private theorem smoothGraphLift_component
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (n : ℕ) (ρ ℓ : ℝ) (f : smoothCollisionCore) (a : I (derivativeOrders n n)) :
    ((smoothGraphLift hK n ρ ℓ f).toEnergy.components a : Phase → ℝ) =ᵐ[volume]
      phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val) (smoothPhaseDerivatives f a.val) := by
  have h := (smoothGraphLift_spec hK n ρ ℓ f).2 a (ρ * polynomialWeightExponent ℓ a.val)
  rw [mixedWeightedComponent_eq_mul] at h
  simpa only [sub_self, Real.rpow_zero, one_mul] using h

/-- The smooth core has a canonical linear lift to each weighted energy graph. Linearity holds
because a graph element is determined by its components. -/
def _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.smoothGraphLinear
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (n : ℕ) (ρ ℓ : ℝ) : smoothCollisionCore →ₗ[ℝ] MixedDerivativeGraph K n ρ ℓ where
  toFun := smoothGraphLift hK n ρ ℓ
  map_add' f g := by
    apply PhaseDissipationSpace.toEnergy_injective
    apply PhaseSobolevSpace.components_injective
    ext a : 1
    apply Lp.ext
    have ha := smoothGraphLift_component hK n ρ ℓ (f + g) a
    have hf := smoothGraphLift_component hK n ρ ℓ f a
    have hg := smoothGraphLift_component hK n ρ ℓ g a
    rw [map_add]
    change _ =ᵐ[volume] ⇑((smoothGraphLift hK n ρ ℓ f).toEnergy.components a +
      (smoothGraphLift hK n ρ ℓ g).toEnergy.components a)
    have hAdd : phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val)
        (smoothPhaseDerivatives (f + g : smoothCollisionCore) a.val) =
        phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val)
          (smoothPhaseDerivatives f a.val) +
        phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val)
          (smoothPhaseDerivatives g a.val) := by
      rw [show ((f + g : smoothCollisionCore) : Phase → ℝ) = (f : Phase → ℝ) + g by rfl,
        smoothPhaseDerivatives_add f.property.1 g.property.1]
      funext z
      exact mul_add _ _ _
    rw [hAdd] at ha
    exact ha.trans ((hf.add hg).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c f := by
    apply PhaseDissipationSpace.toEnergy_injective
    apply PhaseSobolevSpace.components_injective
    ext a : 1
    apply Lp.ext
    have ha := smoothGraphLift_component hK n ρ ℓ (c • f) a
    have hf := smoothGraphLift_component hK n ρ ℓ f a
    rw [RingHom.id_apply, map_smul]
    change _ =ᵐ[volume] ⇑(c • (smoothGraphLift hK n ρ ℓ f).toEnergy.components a)
    have hsmul : phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val)
        (smoothPhaseDerivatives (c • f : smoothCollisionCore) a.val) =
        c • phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val)
          (smoothPhaseDerivatives f a.val) := by
      rw [show ((c • f : smoothCollisionCore) : Phase → ℝ) = c • (f : Phase → ℝ) by rfl,
        smoothPhaseDerivatives_smul f.property.1]
      funext z
      change _ * (c * _) = c * (_ * _)
      ac_rfl
    rw [hsmul] at ha
    exact ha.trans ((hf.const_smul c).symm.trans (Lp.coeFn_smul c _).symm)

/-- The linear lift retains the classical representative and its derivatives. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.smoothGraphLinear_spec
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (n : ℕ) (ρ ℓ : ℝ) (f : smoothCollisionCore) :
      (hK.smoothGraphLinear n ρ ℓ f).toEnergy.representative =ᵐ[volume] f ∧
      ∀ a : I (derivativeOrders n n), ∀ p : ℝ,
        mixedWeightedComponent (hK.smoothGraphLinear n ρ ℓ f).toEnergy a.val p =ᵐ[volume]
          phaseBracketMul p (smoothPhaseDerivatives f a.val) :=
  smoothGraphLift_spec hK n ρ ℓ f

/-- The representative identifies each smooth field's unique graph element, and in the soft range
the lifts of core functions are dense in the graph `MixedDerivativeGraph K n ρ ℓ` for `ρ ≥ 0`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.denseRange_smoothGraphLinear
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    (hsoft : SoftPotential s γ) (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (ℓ : ℝ) :
    DenseRange (hK.smoothGraphLinear n ρ ℓ) := by
  have hp : Antitone (fun a : A => ρ * polynomialWeightExponent ℓ a) := by
    intro a b hab
    have h : (velocityOrder a : ℝ) ≤ velocityOrder b := by exact_mod_cast velocityOrder_mono hab
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h ℓ) hρ
  refine (hK.dense_smooth_dissipationSpace hsoft (derivativeOrders n n) hp).mono ?_
  rintro u ⟨f, hf, hc, he⟩
  let x : smoothCollisionCore := ⟨f, hf, hc⟩
  refine ⟨x, PhaseDissipationSpace.toEnergy_injective ?_⟩
  have h := (hK.smoothGraphLinear_spec n ρ ℓ x).1.trans he.symm
  apply PhaseSobolevSpace.components_injective
  ext a : 1
  have h₁ := ((mem_phaseSobolevGraph_iff _ _).mp
    (hK.smoothGraphLinear n ρ ℓ x).toEnergy.ofGraph.property)
  have h₂ := ((mem_phaseSobolevGraph_iff _ _).mp u.toEnergy.ofGraph.property)
  have hE := h₁.ae_eq h₂ h a.val a.property
  apply Lp.ext
  filter_upwards [hE] with z hz
  let wt : PhaseWeight 3 3 := ContinuousWeight.bracketRpow V ∘
    fun i => ρ * polynomialWeightExponent ℓ i
  exact (phaseWeight_mul_componentRepresentative wt _ a z).symm.trans
    ((congrArg (fun r => wt a.val z.2 * r) hz).trans
      (phaseWeight_mul_componentRepresentative wt _ a z))

end KineticTheory.Boltzmann.AMUXY.JFA
