import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.WeightedCollisionExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.CorePairing

/-!
# The spatial trilinear estimate on the common energy core

This file evaluates the spatial energy pairing `∑_{|α|≤N} (∂^α_x Γ(f, g), ∂^α_x h)` of Section 5.2
on the smooth core, coordinate by coordinate, as the finite spatial Leibniz sum of Proposition 4.3,
and bounds each coordinate by the mixed energy-dissipation norms. The spatial graph is the phase
Sobolev graph with zero velocity derivatives and zero weight exponent; the first lemmas identify the
zero bracket exponent with the unit weight.

## Main results

* `spatialUnitGraph`, `spatialUnitGraph_invariant`: the unit-weight description of the graph.
* `spatialEnergyCoreTerm`, `spatialEnergyCoreTerm_eq_pairing`: one energy coordinate on the core.
* `IsPowerLawNonCutoff.exists_spatialEnergyCoreTerm_le`: the bound from Proposition 4.3.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "S" => smoothCollisionCore
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => phaseCollisionNorm
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- The bracket weight with exponent zero is the unit weight. -/
private theorem spatialWeight_eq : (w ∘ fun _ : A => (0 : ℝ)) =
    (fun _ => ContinuousWeight.one ⊤) := by
  funext a
  change w 0 = ContinuousWeight.one ⊤
  unfold ContinuousWeight.bracketRpow ContinuousWeight.one
  congr
  funext v
  exact Real.rpow_zero _

/-- Identify the zero bracket exponent with the unit weight. -/
def spatialUnitGraph {K : CollisionKernel 3} {N : ℕ} (u : W K N) :
    SpatialDissipationSpace K N :=
  cast (congrArg (PhaseDissipationSpace K (derivativeOrders N 0)) spatialWeight_eq) u

/-- Changing a graph along an equality of weights preserves its coordinates and norms. -/
theorem cast_graph_invariant {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3}
    {p q : PhaseWeight 3 3} (e : p = q) (u : PhaseDissipationSpace K I p) :
    let v := cast (congrArg (PhaseDissipationSpace K I) e) u
    v.toEnergy.components = u.toEnergy.components ∧ ‖v.toEnergy‖ = ‖u.toEnergy‖ ∧ D v = D u := by
  subst q
  exact ⟨rfl, rfl, rfl⟩

/-- The stored components and norms are the same in the two unit-weight descriptions. -/
theorem spatialUnitGraph_invariant {K : CollisionKernel 3} {N : ℕ} (u : W K N) :
    (spatialUnitGraph u).toEnergy.components = u.toEnergy.components ∧
      ‖(spatialUnitGraph u).toEnergy‖ = ‖u.toEnergy‖ ∧ D (spatialUnitGraph u) = D u :=
  cast_graph_invariant spatialWeight_eq u

/-- The zero-exponent spatial graph uses the unweighted derivative
as its collision representative. -/
theorem smoothSpatial_component {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (f : S) (a : Ix (derivativeOrders N 0)) :
    let u := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0) f
    ⇑(u.toEnergy.components a) =ᵐ[volume] smoothPhaseDerivatives f a.val := by
  intro u
  rw [hK.smoothDissipationLinear_toEnergy]
  have he := (smoothEnergyLinear_spec (derivativeOrders N 0) (fun _ => 0) f).2 a
  have hw : phaseBracketMul 0 (smoothPhaseDerivatives f a.val) =
      smoothPhaseDerivatives f a.val := by ext z; simp [phaseBracketMul]
  rw [hw] at he
  exact he

/-- On the smooth core, the pairing of the graph coordinates `a` and `b` of three smooth inputs is
the corresponding pairing of the classical spatial derivatives. This identifies the graph Leibniz
terms with the paper's terms in Proposition 4.3. -/
private theorem spatialCore_component_pairing {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ}
    (f g h : S) (a b : Ix (derivativeOrders N 0)) :
    let u := spatialUnitGraph (hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0) f)
    let v := spatialUnitGraph (hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0) g)
    spatialCollisionPairing hK hγ (spatialComponents u.toEnergy a.val)
      (spatialComponents v.toEnergy b.val) h =
      phaseBackgroundPairing K (maxwellianDerivative []) (smoothPhaseDerivatives f a.val)
        (smoothPhaseDerivatives g b.val) h := by
  intro u v
  let F := smoothCollisionCoreDerivative a.val f
  let G := smoothCollisionCoreDerivative b.val g
  let U := ![spatialComponents u.toEnergy a.val,
    spatialComponents v.toEnergy b.val, (h : Phase → ℝ)]
  let V := ![(F : Phase → ℝ), (G : Phase → ℝ), (h : Phase → ℝ)]
  have hm (i : Fin 3) : Measurable (U i) := by
    fin_cases i
    · exact measurable_spatialComponents _ _
    · exact measurable_spatialComponents _ _
    · exact h.property.1.continuous.measurable
  have hvm (i : Fin 3) : Measurable (V i) := by
    fin_cases i
    · exact F.property.1.continuous.measurable
    · exact G.property.1.continuous.measurable
    · exact h.property.1.continuous.measurable
  have hL₂ (i : Fin 3) : MemLp (U i) 2 volume := by
    fin_cases i
    · exact memLp_spatialComponents _ a
    · exact memLp_spatialComponents _ b
    · exact h.property.1.continuous.memLp_of_hasCompactSupport h.property.2
  have hD (i : Fin 3) : sliceDissipation K (U i) ≠ ⊤ := by
    fin_cases i
    · exact ne_top_of_le_ne_top u.finite_dissipation (sliceDissipation_spatialComponents_le u a)
    · exact ne_top_of_le_ne_top v.finite_dissipation (sliceDissipation_spatialComponents_le v b)
    · exact (hK.exists_smoothSliceEnergy_le (h.property.1.of_le (by simp)) h.property.2).1
  have he (q : S) (c : Ix (derivativeOrders N 0)) :
      spatialComponents (spatialUnitGraph
        (hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0) q)).toEnergy c.val
        =ᵐ[volume] smoothPhaseDerivatives q c.val := by
    rw [spatialComponents_apply _ c]
    have hCast := (cast_graph_invariant spatialWeight_eq
      (hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0) q)).1
    change _ = _ at hCast
    exact (EventuallyEq.of_eq (congrArg (fun x : PhaseComponents (derivativeOrders N 0) =>
      (x c : Phase → ℝ)) hCast)).trans (smoothSpatial_component hK q c)
  have hUV (i : Fin 3) : U i =ᵐ[volume] V i := by
    fin_cases i
    · exact he f a
    · exact he g b
    · rfl
  exact (spatialCollisionPairing_congr_ae hK hγ hm hvm hL₂ hD hUV).trans
    (hK.spatialCollisionPairing_eq_core hγ F G h)

/-- The finite Leibniz expression for one spatial energy coordinate. -/
def spatialEnergyCoreTerm {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N : ℕ} (a : Ix (derivativeOrders N 0)) : S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] ℝ :=
  ∑ b ∈ Finset.Iic a.val, (phaseLeibnizCoefficient a.val b : ℝ) •
    LinearMap.mk₂ ℝ
      (fun f g => (hK.smoothPhaseCollisionLinear [] (smoothCollisionCoreDerivative b f)
        (smoothCollisionCoreDerivative (a.val - b) g)).comp (smoothCollisionCoreDerivative a.val))
      (fun _ _ _ => by simp only [map_add, LinearMap.add_apply, LinearMap.add_comp])
      (fun _ _ _ => by simp only [map_smul, LinearMap.smul_apply, LinearMap.smul_comp])
      (fun _ _ _ => by simp only [map_add, LinearMap.add_comp])
      (fun _ _ _ => by simp only [map_smul, LinearMap.smul_comp])

/-- Evaluate the spatial energy term by the full spatial Leibniz sum. -/
theorem spatialEnergyCoreTerm_apply {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (a : Ix (derivativeOrders N 0)) (f g h : S) :
    spatialEnergyCoreTerm hK a f g h =
      ∑ b ∈ Finset.Iic a.val, (phaseLeibnizCoefficient a.val b : ℝ) *
        phaseBackgroundPairing K (maxwellianDerivative []) (smoothPhaseDerivatives f b)
          (smoothPhaseDerivatives g (a.val - b)) (smoothPhaseDerivatives h a.val) := by
  simp only [spatialEnergyCoreTerm, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.mk₂_apply,
    LinearMap.comp_apply, smul_eq_mul, hK.smoothPhaseCollisionLinear_apply]
  rfl

/-- On the compact core the energy coordinate is the spatial derivative
pairing evaluated on the differentiated test. -/
theorem spatialEnergyCoreTerm_eq_pairing {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ}
    (a : Ix (derivativeOrders N 0)) (f g h : S) :
    let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
    spatialEnergyCoreTerm hK a f g h = spatialCollisionDerivativePairing hK hγ
      (spatialUnitGraph (L f)) (spatialUnitGraph (L g)) a (smoothPhaseDerivatives h a.val) := by
  intro L
  rw [spatialEnergyCoreTerm_apply, spatialCollisionDerivativePairing]
  refine Finset.sum_congr rfl fun b hb => ?_
  let i : Ix (derivativeOrders N 0) :=
    ⟨b, (derivativeOrders N 0).downward_closed (Finset.mem_Iic.mp hb) a.property⟩
  let j : Ix (derivativeOrders N 0) :=
    ⟨a.val - b, (derivativeOrders N 0).downward_closed tsub_le_self a.property⟩
  exact congrArg (_ * ·) (spatialCore_component_pairing hK hγ f g
    (smoothCollisionCoreDerivative a.val h) i j).symm

/-- Proposition 4.3 supplies a mixed energy-dissipation bound for each
coordinate of the spatial energy pairing. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_spatialEnergyCoreTerm_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Ix (derivativeOrders N 0)) (f g h : S),
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      ‖spatialEnergyCoreTerm hK a f g h‖ ≤
        C * (‖(L f).toEnergy‖ * D (L g) + D (L f) * ‖(L g).toEnergy‖) * D (L h) := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_spatialCollisionDerivativePairing_le hsoft hγ N hN
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun a f g h => ?_⟩
  intro L
  rw [spatialEnergyCoreTerm_eq_pairing hK hγ]
  let H := smoothCollisionCoreDerivative a.val h
  have hL₂ := H.property.1.continuous.memLp_of_hasCompactSupport (p := 2)
    (μ := volume) H.property.2
  have hD := (hK.exists_smoothSliceEnergy_le (H.property.1.of_le (by simp)) H.property.2).1
  have hEst := hBound (spatialUnitGraph (L f)) (spatialUnitGraph (L g)) a
    H.property.1.continuous.measurable hL₂ hD
  have hGraph (q : S) :
      ‖(spatialUnitGraph (L q)).toEnergy‖ = ‖(L q).toEnergy‖ ∧
        D (spatialUnitGraph (L q)) = D (L q) :=
    (cast_graph_invariant spatialWeight_eq (L q)).2
  have hE : sliceDissipation K H ≤ phaseDissipation K (L h).toEnergy := by
    unfold phaseDissipation
    have he : ⇑((L h).toEnergy.components a) =ᵐ[volume] (H : Phase → ℝ) :=
      smoothSpatial_component hK h a
    rw [sliceDissipation_eq_eLpNorm_sq K H.property.1.continuous.measurable,
      ← eLpNorm_congr_ae (phaseCollisionVector_congr_ae K he), ← sliceDissipation_eq_eLpNorm_sq K
        (Lp.stronglyMeasurable _).measurable]
    exact Finset.single_le_sum (f := fun j => sliceDissipation K ((L h).toEnergy.components j))
      (fun _ _ => bot_le) (Finset.mem_univ a)
  have hR : sliceDissipation K H ^ (1 / 2 : ℝ) ≤ ‖(L h).coordinates.snd‖ₑ := by
    rw [← phaseDissipation_root_eq_coordinates]
    exact ENNReal.rpow_le_rpow hE (by norm_num)
  rw [phaseDissipation_root_eq_coordinates, phaseDissipation_root_eq_coordinates,
    ← ofReal_norm (spatialUnitGraph (L f)).toEnergy,
    ← ofReal_norm (spatialUnitGraph (L g)).toEnergy,
    (hGraph f).1, (hGraph g).1] at hEst
  have hDcast (q : S) : ‖(spatialUnitGraph (L q)).coordinates.snd‖ₑ = ‖(L q).coordinates.snd‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg ENNReal.ofReal (hGraph q).2
  rw [hDcast f, hDcast g, ofReal_norm, ofReal_norm] at hEst
  have hh := hEst.trans (mul_le_mul' le_rfl hR)
  have hfin : C * (‖(L f).toEnergy‖ₑ * ‖(L g).coordinates.snd‖ₑ +
    ‖(L f).coordinates.snd‖ₑ * ‖(L g).toEnergy‖ₑ) * ‖(L h).coordinates.snd‖ₑ ≠ ⊤ := by
    finiteness
  change ‖spatialCollisionDerivativePairing hK hγ (spatialUnitGraph (L f))
    (spatialUnitGraph (L g)) a H‖ ≤ _
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness : ‖(L f).toEnergy‖ₑ *
    ‖(L g).coordinates.snd‖ₑ ≠ ⊤) (by finiteness : ‖(L f).coordinates.snd‖ₑ *
    ‖(L g).toEnergy‖ₑ ≠ ⊤), toReal_enorm, phaseCollisionNorm] using ENNReal.toReal_mono hfin hh

end KineticTheory.Boltzmann.AMUXY.JFA
