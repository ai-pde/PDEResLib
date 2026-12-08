import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.SpatialMomentSource

/-!
# Weak spatial derivatives of the moment and its time source

To differentiate the moment equations in `x` (`DifferentiatedMomentTime`), the moment and all three
terms of its time source must satisfy the weak spatial derivative rule on the graph. This file
proves it for the energy moments, the flux divergence, the linearized term and the quadratic term.

## Main results

* `hasWeakLineDeriv_spatialEnergyMomentCLM`: the moments.
* `hasWeakLineDeriv_spatialFluxDivergenceCLM`: the flux divergence.
* `IsPowerLawNonCutoff.hasWeakLineDeriv_spatialMomentSource`: the full source.
-/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "A" => Fin 3 → ℕ
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "e" => fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)

/-- The component `i + e_{xⱼ}` of a spatial energy element is the weak derivative in `xⱼ` of the
component `i`. -/
private theorem AMUXY.JFA.hasWeakLineDeriv_spatialEnergy_components {N : ℕ} (u : H N)
    (i k : Ix (derivativeOrders N 0)) (j : Fin 3)
    (hij : i.val + Pi.single (.inl j) 1 = k.val) :
    HasWeakLineDeriv volume ⊤ (u.components i : Phase → ℝ) (e j, 0)
      (u.components k : Phase → ℝ) := by
  let p : PhaseWeight 3 3 := w ∘ (fun _ => 0)
  let G := phaseComponentRepresentative p u.components
  have hG (b : Ix (derivativeOrders N 0)) : G b.val = u.components b := by
    rw [show G = phaseComponentRepresentative p u.components from rfl,
      phaseComponentRepresentative_apply]
    funext z
    change (bracket z.2 ^ (0 : ℝ))⁻¹ * u.components b z = _
    rw [Real.rpow_zero, inv_one, one_mul]
  have h := (mem_phaseSobolevGraph_iff p u.components).mp u.ofGraph.property
  have hi : i.val + Pi.single (.inl j) 1 ∈ (derivativeOrders N 0).indices := hij ▸ k.property
  have h' : HasWeakLineDeriv volume ⊤ (G i.val) (e j, 0) (G k.val) := by
    simpa only [phaseDirection, Sum.elim_inl, ← hij] using h i.val (.inl j) hi
  exact h'.congr_ae (EventuallyEq.of_eq (hG i)) (EventuallyEq.of_eq (hG k))

/-- Applying a fixed velocity moment commutes with the weak derivatives of
the spatial energy, including for initial data given only in the energy space. -/
theorem AMUXY.JFA.hasWeakLineDeriv_spatialEnergyMomentCLM {N : ℕ} (u : H N) (ψ : S)
    {a : A} (ha : (∑ j, a j) ≤ N) (j : Fin 3)
    (hb : (∑ k, (a + Pi.single j 1 : A) k) ≤ N) :
    let i : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha⟩
    let k : Ix (derivativeOrders N 0) :=
      ⟨momentSpatialIndex (a + Pi.single j 1), momentSpatialIndex_mem hb⟩
    HasWeakLineDeriv volume ⊤ (spatialEnergyMomentCLM ψ i u : V → ℝ) (e j)
      (spatialEnergyMomentCLM ψ k u : V → ℝ) := by
  intro i k
  have hW := hasWeakLineDeriv_spatialEnergy_components u i k j (momentSpatialIndex_add_single a
    j).symm
  have hψ := hW.velocityMoment (Lp.memLp _) (Lp.memLp _) ψ
  have hLp (b : Ix (derivativeOrders N 0)) :
      (spatialEnergyMomentCLM ψ b u : V → ℝ) =ᵐ[volume]
        velocityMoment volume (u.components b) ψ := by
    refine (velocityMomentCLM_apply_ae (ψ.toLp 2 (volume : Measure V)) (u.components b)).trans ?_
    exact ae_of_all _ fun x => integral_congr_ae ((ψ.coeFn_toLp 2 volume).mono fun v hv =>
      congrArg (u.components b (x, v) * ·) hv)
  exact hψ.congr_ae (ae_restrict_of_ae (hLp i).symm) (ae_restrict_of_ae (hLp k).symm)

/-- The flux divergence obeys the spatial weak derivative rule for
all orders for which the differentiated flux is in the graph. -/
theorem AMUXY.JFA.hasWeakLineDeriv_spatialFluxDivergenceCLM {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (ψ : S) {a : A} (ha : (∑ j, a j) < N) (j : Fin 3)
    (hb : (∑ k, (a + Pi.single j 1 : A) k) < N) :
    HasWeakLineDeriv volume ⊤ (spatialFluxDivergenceCLM ψ ha u : V → ℝ) (e j)
      (spatialFluxDivergenceCLM ψ hb u : V → ℝ) := by
  have h (i : Fin 3) : (∑ k, (a + Pi.single i 1 : A) k) < N := by
    classical
    simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using hb
  have hsum := hasWeakLineDeriv_finset_sum (Finset.univ : Finset (Fin 3))
    (v := e j) (g := fun i => spatialMomentDerivative u (velocityCoordinateTest i ψ)
      (a + Pi.single j 1 + Pi.single i 1))
    (f := fun i => spatialMomentDerivative u (velocityCoordinateTest i ψ) (a + Pi.single i 1))
    fun i _ => by
      rw [add_right_comm a]
      exact hasWeakLineDeriv_spatialMomentDerivative u (velocityCoordinateTest i ψ) (h i) j
  exact hsum.congr_ae (ae_restrict_of_ae (spatialFluxDivergenceCLM_apply_ae u ψ ha).symm)
    (ae_restrict_of_ae (spatialFluxDivergenceCLM_apply_ae u ψ hb).symm)

/-- The weak derivative rule is preserved by the combination `−f + l + q`. -/
private theorem AMUXY.JFA.hasWeakLineDeriv_momentSource_sum {d : V}
    {f l q f' l' q' : Lp ℝ 2 (volume : Measure V)}
    (hf : HasWeakLineDeriv volume ⊤ (f : V → ℝ) d (f' : V → ℝ))
    (hl : HasWeakLineDeriv volume ⊤ (l : V → ℝ) d (l' : V → ℝ))
    (hq : HasWeakLineDeriv volume ⊤ (q : V → ℝ) d (q' : V → ℝ)) :
    HasWeakLineDeriv volume ⊤ ((-f + l + q : Lp ℝ 2 volume) : V → ℝ) d
      ((-f' + l' + q' : Lp ℝ 2 volume) : V → ℝ) := by
  have hAdd (f g q : Lp ℝ 2 (volume : Measure V)) :
      ⇑(-f + g + q) =ᵐ[volume] -(⇑f : V → ℝ) + (⇑g : V → ℝ) + (⇑q : V → ℝ) :=
    (Lp.coeFn_add _ _).trans (((Lp.coeFn_add _ _).trans ((Lp.coeFn_neg _).add
      EventuallyEq.rfl)).add EventuallyEq.rfl)
  exact ((hf.neg.add hl).add hq).congr_ae
    (ae_restrict_of_ae (hAdd f l q).symm) (ae_restrict_of_ae (hAdd f' l' q').symm)

/-- The quadratic dual source satisfies the weak spatial derivative rule, by the Leibniz rule for
collision moments. -/
private theorem AMUXY.JFA.hasWeakLineDeriv_quadraticDualMomentCLM {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    {a : A} (ha : (∑ j, a j) < N) (j : Fin 3) (hb : (∑ k, (a + Pi.single j 1 : A) k) ≤ N)
    (i : MacroMomentIdx) (u : W K N) :
    let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    let l : Ix (derivativeOrders N 0) :=
      ⟨momentSpatialIndex (a + Pi.single j 1), momentSpatialIndex_mem hb⟩
    HasWeakLineDeriv volume ⊤ (hK.quadraticDualMomentCLM hsoft hγ hN k i u u : V → ℝ) (e j)
      (hK.quadraticDualMomentCLM hsoft hγ hN l i u u : V → ℝ) := by
  intro k l
  let ψ := macroMomentDual i
  have h := hK.hasWeakLineDeriv_differentiatedCollisionMoment hγ ψ u u
    (a := momentSpatialIndex a) ha j
  have hl : l.val = k.val + Pi.single (.inl j) 1 := momentSpatialIndex_add_single a j
  have hq := hK.quadraticDualMomentCLM_ae hsoft hγ hN k i u u
  have hq' := hK.quadraticDualMomentCLM_ae hsoft hγ hN l i u u
  have hq'' := hq'.trans (EventuallyEq.of_eq
    (congrArg (hK.differentiatedCollisionMoment hγ ψ u u) hl))
  exact h.congr_ae (ae_restrict_of_ae hq.symm) (ae_restrict_of_ae hq''.symm)

section

attribute [local irreducible] IsPowerLawNonCutoff.quadraticDualMomentCLM
  IsPowerLawNonCutoff.linearizedSpatialMomentCLM spatialFluxDivergenceCLM
/-- The three terms of the differentiated time source commute with weak
spatial differentiation on the solution graph. -/
theorem NonCutoff.IsPowerLawNonCutoff.hasWeakLineDeriv_spatialMomentSource
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    {a : A} (ha : (∑ j, a j) < N) (j : Fin 3) (hb : (∑ k, (a + Pi.single j 1 : A) k) < N)
    (i : MacroMomentIdx) (u : W K N) :
    HasWeakLineDeriv volume ⊤ (hK.spatialMomentSource hsoft hγ hN ha i u : V → ℝ) (e j)
      (hK.spatialMomentSource hsoft hγ hN hb i u : V → ℝ) := by
  let ψ := macroMomentDual i
  let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  let l : Ix (derivativeOrders N 0) :=
    ⟨momentSpatialIndex (a + Pi.single j 1), momentSpatialIndex_mem hb.le⟩
  unfold IsPowerLawNonCutoff.spatialMomentSource
  dsimp only
  exact hasWeakLineDeriv_momentSource_sum
    (f := spatialFluxDivergenceCLM ψ ha u) (f' := spatialFluxDivergenceCLM ψ hb u)
    (l := hK.linearizedSpatialMomentCLM hγ ψ k u) (l' := hK.linearizedSpatialMomentCLM hγ ψ l u)
    (q := hK.quadraticDualMomentCLM hsoft hγ hN k i u u)
    (q' := hK.quadraticDualMomentCLM hsoft hγ hN l i u u)
    (hasWeakLineDeriv_spatialFluxDivergenceCLM u ψ ha j hb)
    (hK.hasWeakLineDeriv_linearizedSpatialMomentCLM hγ ψ u ha j hb.le)
    (hasWeakLineDeriv_quadraticDualMomentCLM hK hsoft hγ hN ha j hb.le i u)

end

end KineticTheory.Boltzmann
