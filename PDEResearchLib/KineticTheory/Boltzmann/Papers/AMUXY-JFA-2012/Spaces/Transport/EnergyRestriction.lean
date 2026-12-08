import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Transport.TransportOperator
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Constructions.Multiplication

/-! # Restriction of weighted derivative families

The test, transport and energy spaces of Sections 5–7 of [AMUXY12] are phase Sobolev spaces with
nested derivative families and ordered weights. This file constructs the bounded restriction map
from a space with family `J` and weights `⟨v⟩^{q(a)}` to one with a smaller family `I ⊆ J` and lower
weights `p ≤ q`: it keeps the components with index in `I` and multiplies each by
`⟨v⟩^{p(a) - q(a)} ≤ 1`.

## Main definitions

* `energyRestriction hI hp`: the restriction as a continuous linear map.

## Main results

* `energyRestriction_component`: the components of the restriction.
* `energyRestriction_representative`: the physical representative is unchanged.
* `energyRestriction_injective`: the restriction is injective.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "X" => Lp ℝ 2 (volume : Measure Phase)

/-- `⟨v⟩^p ≤ 1` for `p ≤ 0`. -/
private theorem norm_bracket_lower_le_one {p : ℝ} (hp : p ≤ 0) (v : Vel 3) :
    ‖bracket v ^ p‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (bracket_rpow_pos _ _).le]
  simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := v) hp

/-- Multiplication by `⟨v⟩^p`, `p ≤ 0`, as a contraction of `L²(ℝ⁶)`. -/
private def bracketLower (p : ℝ) (hp : p ≤ 0) : X →L[ℝ] X :=
  C0Semigroup.mulL2 (fun z : Phase => bracket z.2 ^ p)
    (((continuous_bracket_rpow _).comp continuous_snd).aestronglyMeasurable)
    1 (fun z => norm_bracket_lower_le_one hp z.2)

/-- Pointwise formula for `bracketLower`. -/
private theorem bracketLower_component {p : ℝ} (hp : p ≤ 0) (f : X) :
    (bracketLower p hp f : Phase → ℝ) =ᵐ[volume] fun z => bracket z.2 ^ p * f z :=
  C0Semigroup.coeFn_mulL2 _ _ _ _ f

/-- `bracketLower` does not increase the norm. -/
private theorem norm_bracketLower_le {p : ℝ} (hp : p ≤ 0) (f : X) :
    ‖bracketLower p hp f‖ ≤ ‖f‖ := by
  have h := C0Semigroup.norm_mulL2_le (μ := (volume : Measure Phase))
    (fun z : Phase => bracket z.2 ^ p)
    (((continuous_bracket_rpow _).comp continuous_snd).aestronglyMeasurable)
    (fun z => norm_bracket_lower_le_one hp z.2) (by norm_num)
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by
    simpa only [one_mul, bracketLower] using mul_le_mul_of_nonneg_right h (norm_nonneg f))

variable {I J : PhaseDerivativeSet 3 3} {p q : A → ℝ}

/-- An index of the smaller family as an index of the larger one. -/
private def restrictedIndex (hI : I.indices ⊆ J.indices) (a : PhaseDerivativeIndex I) :
    PhaseDerivativeIndex J := ⟨a.val, hI a.property⟩

/-- The restricted and reweighted component vector. -/
private def restrictedComponents (hI : I.indices ⊆ J.indices)
    (hp : ∀ a ∈ I.indices, p a ≤ q a) (u : PhaseSobolevSpace J (w ∘ q)) : PhaseComponents I :=
  WithLp.toLp 2 fun a => bracketLower (p a.val - q a.val) (sub_nonpos.mpr (hp a.val a.property))
    (u.components (restrictedIndex hI a))

/-- The reweighted components represent the same physical derivatives. -/
private theorem restrictedComponents_representative (hI : I.indices ⊆ J.indices)
    (hp : ∀ a ∈ I.indices, p a ≤ q a) (u : PhaseSobolevSpace J (w ∘ q))
    (a : PhaseDerivativeIndex I) :
    phaseComponentRepresentative (w ∘ p) (restrictedComponents hI hp u) a.val =ᵐ[volume]
      phaseComponentRepresentative (w ∘ q) u.components a.val := by
  change _ =ᵐ[volume] phaseComponentRepresentative (w ∘ q) u.components (restrictedIndex hI a).val
  rw [phaseComponentRepresentative_apply _ _ a,
    phaseComponentRepresentative_apply _ _ (restrictedIndex hI a)]
  filter_upwards [bracketLower_component (sub_nonpos.mpr (hp a.val a.property))
    (u.components (restrictedIndex hI a))] with z hz
  change (bracket z.2 ^ p a.val)⁻¹ * bracketLower _ _ _ z =
    (bracket z.2 ^ q a.val)⁻¹ * _
  rw [hz, ← mul_assoc, ← Real.rpow_neg (bracket_pos z.2).le,
    ← Real.rpow_add (bracket_pos z.2), show -(p a.val) + (p a.val - q a.val) = -q a.val by ring,
    Real.rpow_neg (bracket_pos z.2).le]

/-- The restricted vector lies in the graph of the smaller space. -/
private theorem restrictedComponents_mem (hI : I.indices ⊆ J.indices)
    (hp : ∀ a ∈ I.indices, p a ≤ q a) (u : PhaseSobolevSpace J (w ∘ q)) :
    restrictedComponents hI hp u ∈ phaseSobolevGraph I (w ∘ p) := by
  apply (mem_phaseSobolevGraph_iff _ _).mpr
  intro a i ha
  have hJ := (mem_phaseSobolevGraph_iff _ u.components).mp u.ofGraph.property
  have ha₀ := I.downward_closed
    (le_add_of_nonneg_right (show 0 ≤ (Pi.single i 1 : A) from fun j => Nat.zero_le _)) ha
  have h₀ := (restrictedComponents_representative hI hp u ⟨a, ha₀⟩).symm
  have h₁ := (restrictedComponents_representative hI hp u ⟨_, ha⟩).symm
  exact (hJ a i (hI ha)).congr_ae (by simpa using h₀) (by simpa using h₁)

/-- The restriction is bounded with constant `√(#I)`. -/
private theorem norm_restrictedComponents_le (hI : I.indices ⊆ J.indices)
    (hp : ∀ a ∈ I.indices, p a ≤ q a) (u : PhaseSobolevSpace J (w ∘ q)) :
    ‖restrictedComponents hI hp u‖ ≤
      Real.sqrt (Fintype.card (PhaseDerivativeIndex I)) * ‖u‖ := by
  have hComp (a : PhaseDerivativeIndex I) :
      ‖restrictedComponents hI hp u a‖ ≤ ‖u‖ :=
    (norm_bracketLower_le _ _).trans (PiLp.norm_apply_le u.components _)
  have hsq : ‖restrictedComponents hI hp u‖ ^ 2 ≤
      (Fintype.card (PhaseDerivativeIndex I) : ℝ) * ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [nsmul_eq_mul] using Finset.sum_le_sum
      (s := Finset.univ) (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hComp a) 2)
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Restrict derivatives and decrease each retained velocity weight.
This bounded map keeps the physical representative. -/
def energyRestriction (hI : I.indices ⊆ J.indices)
    (hp : ∀ a ∈ I.indices, p a ≤ q a) :
    PhaseSobolevSpace J (w ∘ q) →L[ℝ] PhaseSobolevSpace I (w ∘ p) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨⟨restrictedComponents hI hp u, restrictedComponents_mem hI hp u⟩⟩
      map_add' := fun u v => by
        apply PhaseSobolevSpace.components_injective
        apply PiLp.ext
        intro a
        exact map_add (bracketLower _ (sub_nonpos.mpr (hp a.val a.property))) _ _
      map_smul' := fun c u => by
        apply PhaseSobolevSpace.components_injective
        apply PiLp.ext
        intro a
        exact map_smul (bracketLower _ (sub_nonpos.mpr (hp a.val a.property))) c _ }
    _ (norm_restrictedComponents_le hI hp)

/-- A retained component keeps its physical derivative and changes
its multiplier by the ratio of the two velocity weights. -/
theorem energyRestriction_component (hI : I.indices ⊆ J.indices)
    (hp : ∀ a ∈ I.indices, p a ≤ q a) (u : PhaseSobolevSpace J (w ∘ q)) (a : PhaseDerivativeIndex I) :
    ((energyRestriction hI hp u).components a : Phase → ℝ) =ᵐ[volume]
      fun z => bracket z.2 ^ (p a.val - q a.val) * u.components ⟨a.val, hI a.property⟩ z :=
  bracketLower_component _ _

/-- The restriction keeps the physical representative. -/
theorem energyRestriction_representative (hI : I.indices ⊆ J.indices)
    (hp : ∀ a ∈ I.indices, p a ≤ q a) (u : PhaseSobolevSpace J (w ∘ q)) :
    (energyRestriction hI hp u).representative =ᵐ[volume] u.representative :=
  restrictedComponents_representative hI hp u ⟨0, I.zero_mem⟩

/-- The restriction is injective since it retains the order-zero field. -/
theorem energyRestriction_injective (hI : I.indices ⊆ J.indices)
    (hp : ∀ a ∈ I.indices, p a ≤ q a) : Function.Injective (energyRestriction hI hp) := by
  intro u v huv
  apply PhaseSobolevSpace.ext_ae
  exact (energyRestriction_representative hI hp u).symm.trans
    (huv ▸ energyRestriction_representative hI hp v)

end KineticTheory.Boltzmann.AMUXY.JFA
