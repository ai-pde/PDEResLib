import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Bounds.TimeCollisionSource

/-!
# Correcting one frozen solution to obtain the next iterate

The weak formulation of (5.1) is linear. If `u` solves it for the form `b_f` and the next form is
`b_{f'}`, then `u + w` solves the new equation, where `w` solves it with zero data and the
difference of the two forms applied to `u` as source. This is how the iteration produces the next
iterate together with an estimate of its difference from the current one.

## Main results

* `weakSolution_add_correction`: adding a zero-data correction.
* `weakSolution_change_form`: moving a term between the bilinear form and the source.
* `frozenEvolutionData_sameTests`: the frozen data of different iterates share the test space and
  transport pairing.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

section LinearEquation

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace W] in
/-- A time `L²` dual-valued field applied to a time `L²` field is integrable in time. -/
theorem integrable_dual_apply {μ : Measure ℝ} {F : ℝ → StrongDual ℝ W}
    {u : ℝ → W} (hF : MemLp F 2 μ) (hu : MemLp u 2 μ) :
    Integrable (fun t => F t (u t)) μ :=
  (hF.norm.integrable_mul hu.norm).mono'
    ((ContinuousLinearMap.id ℝ (StrongDual ℝ W)).aestronglyMeasurable_comp₂ hF.1 hu.1)
    (Eventually.of_forall fun t => (F t).le_opNorm (u t))

/-- A time `L²` source applied to a backward test function of the framework is integrable. -/
private theorem integrable_data_test (P : LinearEvolutionData V W H)
    {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) {h : ℝ → V}
    (hh : h ∈ backwardTests V P.T) :
    Integrable (fun t => F t (P.incVW (h t))) P.μ := by
  have hc := differentiable_of_mem_backwardTests hh |>.continuous
  have hp : MemLp (fun t => P.incVW (h t)) 2 P.μ :=
    memLp_of_continuousOn_Icc (P.incVW.continuous.comp hc).continuousOn
  exact integrable_dual_apply hF hp

/-- When the coefficients change, a weak solution can be updated by solving
the new linear equation with zero initial data and the difference source. -/
theorem weakSolution_add_correction (P Q : LinearEvolutionData V W H)
    (hT : P.T = Q.T) (hV : P.incVW = Q.incVW) (hW : P.incWH = Q.incWH)
    (hσ : P.skewForm = Q.skewForm)
    {u₀ : H} {F G R : ℝ → StrongDual ℝ W} {u d : ℝ → W}
    (hu : MemLp u 2 Q.μ) (hd : MemLp d 2 Q.μ)
    (hF : MemLp F 2 Q.μ) (hG : MemLp G 2 Q.μ) (hR : MemLp R 2 Q.μ)
    (huEq : P.IsWeakSolution u₀ F u) (hdEq : Q.IsWeakSolution 0 R d)
    (hShift : ∀ t v, Q.gardingForm t (u t) v =
      P.gardingForm t (u t) v + (G t - F t - R t) (Q.incVW v)) :
    Q.IsWeakSolution u₀ G (u + d) := by
  have hι : P.ι = Q.ι := by rw [LinearEvolutionData.ι, LinearEvolutionData.ι, hV, hW]
  intro h hh
  have hhP : h ∈ backwardTests V P.T := hT.symm ▸ hh
  have eU := huEq h hhP
  have eD := hdEq h hh
  have hB (t : ℝ) : Q.adjointDual h t (u t) =
      P.adjointDual h t (u t) + (G t - F t - R t) (Q.incVW (h t)) := by
    rw [Q.adjointDual_apply, P.adjointDual_apply, hι, hW, hσ, hShift]
    ring
  have hIA := integrable_dual_apply (Q.memLp_adjointDual hh) hu
  have hID := integrable_dual_apply (Q.memLp_adjointDual hh) hd
  have hIR : Integrable (fun t => (G t - F t - R t) (Q.incVW (h t))) Q.μ :=
    integrable_data_test Q (hG.sub hF |>.sub hR) hh
  have hI (X : ℝ → StrongDual ℝ W) (hX : MemLp X 2 Q.μ) :=
    integrable_data_test Q hX hh
  have hIP : Integrable (fun t => P.adjointDual h t (u t)) Q.μ := by
    refine (hIA.sub hIR).congr (ae_of_all _ fun t => ?_)
    change Q.adjointDual h t (u t) - (G t - F t - R t) (Q.incVW (h t)) = _
    rw [hB]
    ring
  simp_rw [← P.adjointDual_apply, LinearEvolutionData.dataFunctional, hι, hV, hT] at eU
  simp_rw [← Q.adjointDual_apply, LinearEvolutionData.dataFunctional, inner_zero_left, zero_add]
    at eD
  simp_rw [← Q.adjointDual_apply, Pi.add_apply, map_add, LinearEvolutionData.dataFunctional]
  change (∫ t, Q.adjointDual h t (u t) + Q.adjointDual h t (d t) ∂Q.μ) = _
  simp_rw [hB]
  have hsplit : Integrable
      (fun t => P.adjointDual h t (u t) + (G t - F t - R t) (Q.incVW (h t))) Q.μ :=
    hIP.add hIR
  rw [integral_add hsplit hID, integral_add hIP hIR, eU, eD]
  simp only [sub_apply]
  have hBreak : (∫ t, G t (Q.incVW (h t)) - F t (Q.incVW (h t)) -
        R t (Q.incVW (h t)) ∂Q.μ) =
      ((∫ t, G t (Q.incVW (h t)) ∂Q.μ) - ∫ t, F t (Q.incVW (h t)) ∂Q.μ) -
        ∫ t, R t (Q.incVW (h t)) ∂Q.μ := by
    calc
      _ = (∫ t, G t (Q.incVW (h t)) - F t (Q.incVW (h t)) ∂Q.μ) -
          ∫ t, R t (Q.incVW (h t)) ∂Q.μ :=
        integral_sub ((hI G hG).sub (hI F hF)) (hI R hR)
      _ = _ := by rw [integral_sub (hI G hG) (hI F hF)]
  rw [hBreak]
  ring

/-- Transfer a linear weak solution to a different Gårding form when
the added term is included in the source. -/
theorem weakSolution_change_form
    {Y Z E : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P Q : LinearEvolutionData Y Z E) (hT : P.T = Q.T)
    (hV : P.incVW = Q.incVW) (hW : P.incWH = Q.incWH) (hσ : P.skewForm = Q.skewForm)
    {u₀ : E} {u : ℝ → Z} {F G : ℝ → StrongDual ℝ Z}
    (hu : MemLp u 2 Q.μ) (hF : MemLp F 2 Q.μ) (hG : MemLp G 2 Q.μ)
    (he : P.IsWeakSolution u₀ F u)
    (hh : ∀ t v, Q.gardingForm t (u t) v =
      P.gardingForm t (u t) v + (G t - F t) (Q.incVW v)) :
    Q.IsWeakSolution u₀ G u := by
  have hι : P.ι = Q.ι := by rw [LinearEvolutionData.ι, LinearEvolutionData.ι, hV, hW]
  intro h hQ
  have hP : h ∈ backwardTests Y P.T := hT.symm ▸ hQ
  have he' := he h hP
  have hb (t : ℝ) : Q.adjointDual h t (u t) =
      P.adjointDual h t (u t) + (G t (Q.incVW (h t)) - F t (Q.incVW (h t))) := by
    rw [Q.adjointDual_apply, P.adjointDual_apply, hι, hW, hσ, hh, sub_apply]
    ring
  have hiQ := integrable_dual_apply (Q.memLp_adjointDual hQ) hu
  have hiG := integrable_data_test Q hG hQ
  have hiF := integrable_data_test Q hF hQ
  have hiP : Integrable (fun t => P.adjointDual h t (u t)) Q.μ :=
    (hiQ.sub (hiG.sub hiF)).congr (ae_of_all _ fun t => by
      simp only [Pi.sub_apply]
      rw [hb]
      ring)
  have hiD : Integrable (fun t => G t (Q.incVW (h t)) - F t (Q.incVW (h t))) Q.μ :=
    hiG.sub hiF
  simp_rw [← P.adjointDual_apply, LinearEvolutionData.dataFunctional, hT, hι, hV] at he'
  simp_rw [← Q.adjointDual_apply, LinearEvolutionData.dataFunctional, hb]
  rw [integral_add hiP hiD, integral_sub hiG hiF, he']
  ring

end LinearEquation

local notation "Idx" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)
local notation "V" => RegularizedTestSpace

/-- The inclusion and the adjoint transport in the frozen data are determined
by the spaces and the physical transport operator. They agree across iterates. -/
theorem frozenEvolutionData_sameTests {K : CollisionKernel 3} {N M : ℕ} {p : Idx → ℝ}
    (hp : Antitone p) (ht : IsTransportWeight p)
    (P Q : LinearEvolutionData (V N M p) (W K N M p) (H N M p))
    (hPWH : P.incWH = PhaseDissipationSpace.toEnergy)
    (hQWH : Q.incWH = PhaseDissipationSpace.toEnergy)
    (hPι : P.ι = regularizedToEnergy N M p) (hQι : Q.ι = regularizedToEnergy N M p)
    (hPσ : ∀ v u, -P.skewForm v (P.ι u) = ⟪regularizedTransport ht u, P.ι v⟫)
    (hQσ : ∀ v u, -Q.skewForm v (Q.ι u) = ⟪regularizedTransport ht u, Q.ι v⟫) :
    P.incVW = Q.incVW ∧ P.skewForm = Q.skewForm := by
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    apply PhaseDissipationSpace.toEnergy_injective
    have hP : P.ι v = (P.incVW v).toEnergy := by rw [P.ι_apply, hPWH]
    have hQ : Q.ι v = (Q.incVW v).toEnergy := by rw [Q.ι_apply, hQWH]
    rw [← hP, ← hQ, hPι, hQι]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro u
  refine (denseRange_regularizedToEnergy N M hp).induction_on u
    (isClosed_eq (P.skewForm v).continuous (Q.skewForm v).continuous) ?_
  intro z
  have hP := hPσ v z
  have hQ := hQσ v z
  rw [hPι] at hP
  rw [hQι] at hQ
  linarith only [hP, hQ]

end KineticTheory.Boltzmann.AMUXY.JFA
