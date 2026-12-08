import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.SpatialProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.MacroDensity
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.TransportExpansion

/-!
# Spatial derivatives of the scalar velocity moments

A velocity moment `m(x) = ∫ g(x, v) ψ(v) dv` of a spatial graph element is in `H^N(ℝ³_x)`, with weak
derivatives `∂^α m = ∫ ∂^α_x g ψ dv`. This file defines these derivatives from the stored graph
components, proves the weak derivative rule and the Sobolev membership, and packages the moments as
bounded maps into `L²(ℝ³_x)`.

## Main results

* `momentSpatialIndex`: a spatial multi-index as a phase index.
* `spatialMomentDerivative`, `hasWeakLineDeriv_spatialMomentDerivative`, `memWkp_spatialMoment`,
  `spatialMomentDerivative_ae_weakPartialDeriv`: the derivatives of a moment.
* `spatialEnergyMomentCLM`, `spatialMomentCLM`: the moments as bounded maps.
-/

open Filter MeasureTheory PDEResLib
open scoped SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => Fin 3 → ℕ
local notation "S" => 𝓢(V, ℝ)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))
local notation "m" => velocityMoment (volume : Measure V)

/-- A pure spatial multi-index viewed as a phase multi-index. -/
def momentSpatialIndex (a : A) : PhaseMultiIndex 3 3 := Sum.elim a 0

@[simp] theorem momentSpatialIndex_zero : momentSpatialIndex (0 : A) = 0 := by
  funext i
  cases i <;> rfl

@[simp] theorem momentSpatialIndex_add_single (a : A) (j : Fin 3) :
    momentSpatialIndex (a + Pi.single j 1) = momentSpatialIndex a + Pi.single (.inl j) 1 := by
  classical
  funext i
  cases i with
  | inl k => by_cases e : k = j <;> simp [momentSpatialIndex, e]
  | inr k => simp [momentSpatialIndex]

/-- A spatial multi-index of order `≤ N` belongs to the spatial derivative set. -/
theorem momentSpatialIndex_mem {N : ℕ} {a : A} (ha : ∑ j, a j ≤ N) :
    momentSpatialIndex a ∈ (derivativeOrders N 0).indices := by
  exact ⟨by simpa [momentSpatialIndex, Fintype.sum_sum_type] using ha,
    by simp [velocityOrder, momentSpatialIndex]⟩

/-- A spatial derivative of a velocity moment, using the same
derivative representatives as the spatial solution graph. -/
def spatialMomentDerivative {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (ψ : S) (a : A) : V → ℝ :=
  m (spatialDerivativeRepresentative u (momentSpatialIndex a)) ψ

/-- The zeroth derivative of a moment is the moment of the physical field. -/
theorem spatialMomentDerivative_zero {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (ψ : S) :
    spatialMomentDerivative u ψ 0 = m u.toEnergy.representative ψ := by
  unfold spatialMomentDerivative
  rw [momentSpatialIndex_zero]
  rfl

/-- Each derivative of a moment is in `L²(ℝ³_x)`. -/
theorem memLp_spatialMomentDerivative {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (ψ : S) {a : A} (ha : ∑ j, a j ≤ N) :
    MemLp (spatialMomentDerivative u ψ a) 2 volume := by
  let i : PhaseDerivativeIndex (derivativeOrders N 0) :=
    ⟨momentSpatialIndex a, momentSpatialIndex_mem ha⟩
  unfold spatialMomentDerivative
  rw [show momentSpatialIndex a = i.val from rfl, spatialDerivativeRepresentative_component]
  exact memLp_velocityMoment (Lp.memLp _) ψ

/-- Differentiating a scalar macroscopic moment uses one spatial derivative
of the phase graph, with no velocity differentiation. -/
theorem hasWeakLineDeriv_spatialMomentDerivative {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (ψ : S) {a : A} (ha : ∑ j, a j < N) (i : Fin 3) :
    HasWeakLineDeriv volume ⊤ (spatialMomentDerivative u ψ a) (EuclideanSpace.single i 1)
      (spatialMomentDerivative u ψ (a + Pi.single i 1)) := by
  have ha' : (∑ j, (a + Pi.single i 1 : A) j) ≤ N := by
    classical
    simp [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
    omega
  have hi := momentSpatialIndex_mem ha'
  rw [momentSpatialIndex_add_single] at hi
  have hw := spatialDerivativeRepresentative_hasWeakDerivatives u (momentSpatialIndex a) (.inl i) hi
  let j : PhaseDerivativeIndex (derivativeOrders N 0) :=
    ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  let k : PhaseDerivativeIndex (derivativeOrders N 0) :=
    ⟨momentSpatialIndex a + Pi.single (.inl i) 1, hi⟩
  have hL : MemLp (spatialDerivativeRepresentative u j.val) 2 volume := by
    rw [spatialDerivativeRepresentative_component]
    exact Lp.memLp _
  have hR : MemLp (spatialDerivativeRepresentative u k.val) 2 volume := by
    rw [spatialDerivativeRepresentative_component]
    exact Lp.memLp _
  simpa only [spatialMomentDerivative, momentSpatialIndex_add_single] using
    hw.velocityMoment hL hR ψ

/-- Every fixed velocity moment of a solution belongs to the scalar
whole-space Sobolev space of the same spatial order. -/
theorem memWkp_spatialMoment {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (ψ : S) :
    MemWkp volume ⊤ 2 N (m u.toEnergy.representative ψ) := by
  refine memWkp_iff_exists_multiIndex.2 ⟨spatialMomentDerivative u ψ,
    spatialMomentDerivative_zero u ψ, fun _ ha i => hasWeakLineDeriv_spatialMomentDerivative u ψ
      ha i,
    fun _ ha => ?_⟩
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
    memLp_spatialMomentDerivative u ψ ha

/-- The stored moment derivatives agree with the weak partial derivatives
in the scalar Sobolev estimates. -/
theorem spatialMomentDerivative_ae_weakPartialDeriv {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (ψ : S) {a : A} (ha : ∑ j, a j ≤ N) :
    spatialMomentDerivative u ψ a =ᵐ[volume]
      weakPartialDeriv volume ⊤ a (m u.toEnergy.representative ψ) := by
  let f := m u.toEnergy.representative ψ
  have hf : MemWkp volume ⊤ 2 N f := memWkp_spatialMoment u ψ
  have h (n : ℕ) (s : Fin n → Fin 3) (hs : n ≤ N) :
      spatialMomentDerivative u ψ (multiIndexOf s) =ᵐ[(volume : Measure V).restrict ↑(⊤ :
        TopologicalSpace.Opens V)] weakPartialDeriv volume ⊤ (multiIndexOf s) f := by
    induction n with
    | zero =>
      rw [multiIndexOf_of_fin_zero, spatialMomentDerivative_zero, weakPartialDeriv_zero]
    | succ n ih =>
      let b := multiIndexOf (Fin.tail s)
      have hb : (∑ j, b j) < N := by
        rw [show (∑ j, b j) = n from sum_multiIndexOf _]
        omega
      have e : multiIndexOf s = b + Pi.single (s 0) 1 := by
        exact (congrArg multiIndexOf (Fin.cons_self_tail s).symm).trans
          (multiIndexOf_cons _ _)
      rw [e]
      have h₁ := hasWeakLineDeriv_spatialMomentDerivative u ψ hb (s 0)
      have h₂ := hf.hasWeakLineDeriv_weakPartialDeriv hb (s 0)
      exact (h₁.congr_ae (ih _ (Nat.le_of_succ_le hs)) EventuallyEq.rfl).ae_eq h₂
  let s := multiIndexTuple a
  have hs := h _ s ha
  rwa [show multiIndexOf s = a from multiIndexOf_multiIndexTuple a,
    TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hs

/-- The spatial L² class of a moment on an energy-space coordinate. -/
def spatialEnergyMomentCLM {N : ℕ} (ψ : S) (a : PhaseDerivativeIndex (derivativeOrders N 0)) :
    PhaseSobolevSpace (derivativeOrders N 0) (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))
      →L[ℝ] Lp ℝ 2 (volume : Measure V) :=
  (velocityMomentCLM (ψ.toLp 2 (volume : Measure V))).comp
    ((PiLp.proj _ _ a).comp PhaseSobolevSpace.componentsIsometry.toContinuousLinearMap)

/-- The physical phase representative gives the order-zero moment. -/
theorem spatialEnergyMomentCLM_zero_apply_ae {N : ℕ}
    (u : PhaseSobolevSpace (derivativeOrders N 0)
      (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))) (ψ : S) :
    (spatialEnergyMomentCLM ψ ⟨0, (derivativeOrders N 0).zero_mem⟩ u : V → ℝ) =ᵐ[volume]
      m u.representative ψ := by
  let a : PhaseDerivativeIndex (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
  have h : u.representative = (u.components a : Phase → ℝ) := by
    change phaseComponentRepresentative _ _ a.val = _
    rw [phaseComponentRepresentative_apply]
    funext z
    change (bracket z.2 ^ (0 : ℝ))⁻¹ * u.components a z = _
    rw [Real.rpow_zero, inv_one, one_mul]
  rw [h]
  change (velocityMomentCLM (ψ.toLp 2 (volume : Measure V)) (u.components a) : V → ℝ) =ᵐ[volume] _
  refine (velocityMomentCLM_apply_ae (ψ.toLp 2 (volume : Measure V))
    (u.components a)).trans (ae_of_all _ fun x => ?_)
  apply integral_congr_ae
  filter_upwards [ψ.coeFn_toLp 2 volume] with v hv
  rw [hv]

/-- The spatial L² class of the velocity moment of one graph coordinate. -/
def spatialMomentCLM {K : CollisionKernel 3} {N : ℕ}
    (ψ : S) (a : PhaseDerivativeIndex (derivativeOrders N 0)) :
    W K N →L[ℝ] Lp ℝ 2 (volume : Measure V) :=
  (spatialEnergyMomentCLM ψ a).comp PhaseDissipationSpace.toEnergy

/-- The moment computed as a bounded map has the same representative as
the physical velocity integral of the weak derivative. -/
theorem spatialMomentCLM_apply_ae {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (ψ : S) {a : A} (ha : ∑ j, a j ≤ N) :
    (spatialMomentCLM ψ ⟨momentSpatialIndex a, momentSpatialIndex_mem ha⟩ u : V → ℝ) =ᵐ[volume]
      spatialMomentDerivative u ψ a := by
  let i : PhaseDerivativeIndex (derivativeOrders N 0) :=
    ⟨momentSpatialIndex a, momentSpatialIndex_mem ha⟩
  change (velocityMomentCLM (ψ.toLp 2 (volume : Measure V)) (u.toEnergy.components i) :
    V → ℝ) =ᵐ[volume] _
  simp only [spatialMomentDerivative, show momentSpatialIndex a = i.val from rfl,
    spatialDerivativeRepresentative_component]
  refine (velocityMomentCLM_apply_ae (ψ.toLp 2 (volume : Measure V))
    (u.toEnergy.components i)).trans (ae_of_all _ fun x => ?_)
  apply integral_congr_ae
  filter_upwards [ψ.coeFn_toLp 2 volume] with v hv
  rw [hv]

end KineticTheory.Boltzmann.AMUXY.JFA
