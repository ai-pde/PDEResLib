import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.RegularizedTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.SpatialEnergyOperator

/-!
# Lifting Schwartz phase tests into the framework test domain

A Schwartz phase test `φ` defines an element of every weighted phase Sobolev space, with components
`W^{p(α,β)} ∂^α_β φ`. This file builds that lift as a continuous linear map and the Schwartz-space
derivative and weight operators it uses. It is the first step in converting the energy-space weak
equation of Section 5 into the paper's physical weak equation.

## Main results

* `schwartzPhaseDerivativeWord`, `schwartzPhaseDerivative`: phase derivatives on Schwartz tests.
* `bracketPhaseSchwartz`: multiplication by `⟨v⟩^p`.
* `schwartzPhaseEnergy`: the continuous inclusion of Schwartz tests into the weighted Sobolev space.
* `schwartzPhaseEnergy_representative`: the lift represents the original test.
-/

open Filter LineDeriv MeasureTheory PDEResLib
open scoped ContDiff ENNReal LineDeriv SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "X" => PhaseSpace 3 3
local notation "S" => 𝓢(X, ℝ)
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)

/-- Apply an ordered list of phase coordinate derivatives to a Schwartz test. -/
def schwartzPhaseDerivativeWord (l : List (Fin 3 ⊕ Fin 3)) : S →L[ℝ] S :=
  l.foldr (fun j L => (lineDerivOpCLM ℝ S (phaseDirection j)).comp L)
    (ContinuousLinearMap.id ℝ S)

/-- The derivative word agrees with the corresponding classical phase derivative. -/
theorem schwartzPhaseDerivativeWord_apply (l : List (Fin 3 ⊕ Fin 3)) (f : S) :
    (schwartzPhaseDerivativeWord l f : X → ℝ) =
      smoothPhaseDerivatives f (phaseWordIndex l) := by
  induction l with
  | nil => simp [schwartzPhaseDerivativeWord, phaseWordIndex]
  | cons j l ih =>
    funext z
    simp only [schwartzPhaseDerivativeWord, List.foldr_cons, ContinuousLinearMap.comp_apply,
      lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (schwartzPhaseDerivativeWord l f : X → ℝ) z (phaseDirection j) = _
    rw [ih, fderiv_smoothPhaseDerivatives (f.smooth ⊤), phaseWordIndex, add_comm]

/-- The multi-index of a concatenated derivative word is the sum of the two multi-indices. -/
theorem phaseWordIndex_append (l k : List (Fin 3 ⊕ Fin 3)) :
    phaseWordIndex (l ++ k) = phaseWordIndex l + phaseWordIndex k := by
  induction l with
  | nil => simp [phaseWordIndex]
  | cons i l ih => simp [phaseWordIndex, ih, add_assoc]

/-- Reversing a derivative word does not change its multi-index. -/
theorem phaseWordIndex_reverse (l : List (Fin 3 ⊕ Fin 3)) :
    phaseWordIndex l.reverse = phaseWordIndex l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.reverse_cons, phaseWordIndex_append, phaseWordIndex, ih, add_zero, add_comm]

/-- Weighted phase derivatives act continuously on the Schwartz space. -/
def schwartzPhaseDerivative (a : A) : S →L[ℝ] S :=
  schwartzPhaseDerivativeWord (exists_phaseWordIndex_eq a).choose

/-- The Schwartz phase derivative is the classical derivative `∂^α_β f`. -/
theorem schwartzPhaseDerivative_apply (a : A) (f : S) :
    (schwartzPhaseDerivative a f : X → ℝ) = smoothPhaseDerivatives f a := by
  rw [schwartzPhaseDerivative, schwartzPhaseDerivativeWord_apply (exists_phaseWordIndex_eq a).choose,
    (exists_phaseWordIndex_eq a).choose_spec]

/-- A bracket power acts continuously on Schwartz phase tests. -/
def bracketPhaseSchwartz (p : ℝ) : S →L[ℝ] S :=
  SchwartzMap.smulLeftCLM ℝ (fun z : X => bracket z.2 ^ p)

/-- Pointwise expression for the velocity weight. -/
theorem bracketPhaseSchwartz_apply (p : ℝ) (f : S) :
    (bracketPhaseSchwartz p f : X → ℝ) = phaseBracketMul p f := by
  have h : (fun v : Vel 3 => bracket v ^ p).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  funext z
  exact SchwartzMap.smulLeftCLM_apply_apply
    (h.comp (ContinuousLinearMap.snd ℝ (Vel 3) (Vel 3)).hasTemperateGrowth) f z

/-- The family of weighted derivatives `(⟨v⟩^{p(a)} ∂^a φ)_a` of a Schwartz test as an element of
the product of `L²` spaces. -/
private def phaseTestComponents (I : PhaseDerivativeSet 3 3) (p : A → ℝ) :
    S →L[ℝ] PhaseComponents I :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a : Ix I => (SchwartzMap.toLpCLM ℝ ℝ 2 volume).comp
      ((bracketPhaseSchwartz (p a.val)).comp (schwartzPhaseDerivative a.val)))

/-- Each component of `phaseTestComponents` is the weighted classical derivative almost everywhere.
-/
private theorem phaseTestComponents_apply (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : S)
    (a : Ix I) :
    ⇑(phaseTestComponents I p f a) =ᵐ[volume] phaseBracketMul (p a.val)
      (smoothPhaseDerivatives f a.val) := by
  have he := (bracketPhaseSchwartz (p a.val) (schwartzPhaseDerivative a.val f)).coeFn_toLp
    2 volume
  rw [bracketPhaseSchwartz_apply, schwartzPhaseDerivative_apply] at he
  exact he

/-- The weighted derivative family of a Schwartz test lies in the phase Sobolev graph, since
classical derivatives are weak derivatives. -/
private theorem phaseTestComponents_mem (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : S) :
    phaseTestComponents I p f ∈ phaseSobolevGraph I (w ∘ p) := by
  have hD := smoothPhaseDerivatives_hasWeakDerivatives (I := I) (f.smooth ⊤)
  have hRep (a : Ix I) :
      phaseComponentRepresentative (w ∘ p) (phaseTestComponents I p f) a.val =ᵐ[volume]
        smoothPhaseDerivatives f a.val := by
    rw [phaseComponentRepresentative_apply]
    filter_upwards [phaseTestComponents_apply I p f a] with z hz
    rw [unweightPhase, hz]
    change (bracket z.2 ^ p a.val)⁻¹ * (bracket z.2 ^ p a.val * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ (bracket_rpow_pos _ _).ne', one_mul]
  apply (mem_phaseSobolevGraph_iff _ _).2
  intro a j ha
  have ha₀ := I.downward_closed (le_add_of_nonneg_right
    (show 0 ≤ (Pi.single j 1 : A) from fun i => Nat.zero_le _)) ha
  exact (hD a j ha).congr_ae (by simpa using (hRep ⟨a, ha₀⟩).symm)
    (by simpa using (hRep ⟨_, ha⟩).symm)

/-- The continuous inclusion of Schwartz phase tests into the
weighted Sobolev spaces used by the frozen equation. -/
def schwartzPhaseEnergy (I : PhaseDerivativeSet 3 3) (p : A → ℝ) :
    S →L[ℝ] PhaseSobolevSpace I (w ∘ p) where
  toFun f := ⟨⟨phaseTestComponents I p f, phaseTestComponents_mem I p f⟩⟩
  map_add' f g := PhaseSobolevSpace.components_injective (map_add (phaseTestComponents I p) f g)
  map_smul' c f := PhaseSobolevSpace.components_injective (map_smul (phaseTestComponents I p) c f)
  cont := PhaseSobolevSpace.isometry_components.isEmbedding.continuous_iff.mpr
    (phaseTestComponents I p).continuous

/-- The components of the lifted test are the weighted classical derivatives. -/
theorem schwartzPhaseEnergy_component (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : S)
    (a : Ix I) :
    ⇑((schwartzPhaseEnergy I p f).components a) =ᵐ[volume]
      phaseBracketMul (p a.val) (smoothPhaseDerivatives f a.val) :=
  phaseTestComponents_apply I p f a

/-- The Schwartz lift represents the original physical test. -/
theorem schwartzPhaseEnergy_representative (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : S) :
    (schwartzPhaseEnergy I p f).representative =ᵐ[volume] f := by
  let i : Ix I := ⟨0, I.zero_mem⟩
  change phaseComponentRepresentative (w ∘ p) _ i.val =ᵐ[volume] _
  rw [phaseComponentRepresentative_apply]
  filter_upwards [schwartzPhaseEnergy_component I p f i] with z hz
  rw [unweightPhase, hz]
  change (bracket z.2 ^ p 0)⁻¹ * (bracket z.2 ^ p 0 * smoothPhaseDerivatives f 0 z) = f z
  rw [← mul_assoc, inv_mul_cancel₀ (bracket_rpow_pos _ _).ne', one_mul,
    smoothPhaseDerivatives_zero]

end KineticTheory.Boltzmann.AMUXY.JFA
