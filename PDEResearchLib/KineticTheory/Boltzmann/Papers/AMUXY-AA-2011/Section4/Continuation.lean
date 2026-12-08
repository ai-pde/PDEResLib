import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.EvolutionSegments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.AutonomousEvolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.TraceWeakEquation
import PDEResearchLib.Toolkit.PDE.Continuation.UniformStep
/-! # Continuation of the autonomous fixed-weight energy equation -/
open Filter MeasureTheory PDEResLib Set
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
section
variable {H W E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedAddCommGroup F]
  {A : W → H} {j : H → E} {r : W → E} {f : W → F} {energy : H → ℝ}
omit [CompleteSpace E] in
/-- An evolution segment depends only on the almost-everywhere curve on the
open time interval. The endpoint is stored as a separate energy value. -/
private theorem evolutionSegment_congr_ae {a b : ℝ} (hab : a ≤ b) {x y : H} {u v : ℝ → W}
    (h : EvolutionSegment A j r f energy a b x y u)
    (hev : u =ᵐ[volume.restrict (Ioo a b)] v) :
    EvolutionSegment A j r f energy a b x y v := by
  have hq := hev.fun_comp (j ∘ A)
  have hr := hev.fun_comp r
  have hInt : (∫ t in a..b, r (u t)) = ∫ t in a..b, r (v t) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hab]
    apply (ae_restrict_iff' measurableSet_Ioc).mp
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact hr
  refine ⟨h.mem.ae_eq hev, h.source.ae_eq (hev.fun_comp f),
    h.trace.congr_ae hq hr, ?_, h.endpoint.trans (congrArg (j x + ·) hInt),
    h.endpoint_energy_le⟩
  filter_upwards [h.energy_le, hev] with t ht he
  rwa [← he]
/-- The autonomous trace segments can be used directly by the Toolkit
continuation theorem. -/
private theorem isSegmentFamily_evolution
    (A : W → H) (j : H → E) (r : W → E) (f : W → F) (energy : H → ℝ) :
    IsSegmentFamily (fun a b x u y => a ≤ b ∧ EvolutionSegment A j r f energy a b x y u) where
  congr := by
    intro a b x y u v h huv
    exact ⟨h.1, evolutionSegment_congr_ae h.1 h.2
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => huv (Ioo_subset_Icc_self ht))⟩
  glue := by
    intro a b c x y z u v hab hbc h₁ h₂
    refine ⟨hab.le.trans hbc.le,
      evolutionSegment_congr_ae (hab.le.trans hbc.le) (h₁.2.join hab hbc h₂.2) ?_⟩
    filter_upwards [(volume : Measure ℝ).ae_ne b |>.filter_mono
      (ae_mono Measure.restrict_le_self)] with t ht
    by_cases h : t < b
    · simp [Set.piecewise, h, h.le]
    · have ht' : ¬t ≤ b := fun hb => ht (le_antisymm hb (le_of_not_gt h))
      simp [Set.piecewise, h, ht']
/-- Restart a small autonomous solution after each uniform local step.
The same trace equation and the energy bound hold on every horizon. -/
theorem exists_globalFixedEvolution
    (A : W → H) (j : H → E) (r : W → E) (f : W → F) (energy : H → ℝ)
    {T e : ℝ} (hT : 0 < T)
    (hLocal : ∀ x, energy x ≤ e → ∃ t ∈ Ioo (T / 2) T, ∃ y u,
      EvolutionSegment A j r f energy 0 t x y u)
    (x₀ : H) (hx₀ : energy x₀ ≤ e) :
    ∃ u : ℝ → W, (∀ t > 0,
        MemLp u 2 (volume.restrict (Ioo 0 t)) ∧
        MemLp (f ∘ u) 2 (volume.restrict (Ioo 0 t)) ∧
        IsTracePrimitive 0 t (j x₀) (j ∘ A ∘ u) (r ∘ u)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0), energy (A (u t)) ≤ energy x₀ := by
  let C : Set H := {x | energy x ≤ e}
  let P := fun a b x u y => a ≤ b ∧ EvolutionSegment A j r f energy a b x y u
  have hStep (a : ℝ) (_ : 0 ≤ a) (x : H) (hx : x ∈ C) :
      ∃ b, a + T / 2 ≤ b ∧ ∃ u y, P a b x u y ∧ y ∈ C := by
    obtain ⟨t, ht, y, v, hv⟩ := hLocal x hx
    have h := hv.translate a
    refine ⟨t + a, by linarith [ht.1], (fun s => v (s - a)), y, ?_,
      hv.endpoint_energy_le.trans hx⟩
    exact ⟨by linarith [ht.1], by simpa only [zero_add] using h⟩
  obtain ⟨u, hu⟩ := (isSegmentFamily_evolution A j r f energy).exists_forall_of_uniformStep
    (τ := T / 2) (by positivity) hStep (show x₀ ∈ C from hx₀)
  refine ⟨u, fun t _ => ?_, ?_⟩
  · obtain ⟨b, hb, y, _, _, h⟩ := hu t
    have hm : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioo 0 b) :=
      Measure.restrict_mono (μ := (volume : Measure ℝ))
      (Ioo_subset_Ioo_right hb) le_rfl
    exact ⟨h.mem.mono_measure hm, h.source.mono_measure hm, h.trace.restrict_right hb⟩
  apply ae_restrict_Ioi_of_forall_exists_le (p := fun t => energy (A (u t)) ≤ energy x₀)
  intro t
  obtain ⟨b, hb, y, _, _, h⟩ := hu t
  exact ⟨b, hb, h.energy_le⟩
end
/-- Uniform finite-horizon weak solutions with nonincreasing energy give a single global
weak solution of the same autonomous evolution. -/
theorem exists_globalWeak_of_localEnergyBound {V W H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : LinearEvolutionData V W H) (hAut : ∀ t, P.gardingForm t = P.gardingForm 0)
    (F : W → StrongDual ℝ W) (E : H → ℝ) {e : ℝ}
    (hLocal : ∀ x, E x ≤ e → ∃ u : ℝ → W, MemLp u 2 P.μ ∧
      MemLp (F ∘ u) 2 P.μ ∧ P.IsWeakSolution x (F ∘ u) u ∧
      ∀ᵐ t ∂P.μ, E (P.incWH (u t)) ≤ E x)
    (u₀ : H) (h₀ : E u₀ ≤ e) :
    ∃ u : ℝ → W, (∀ T (hT : 0 < T),
        let Q := P.autonomousRetime hT hAut
        MemLp u 2 Q.μ ∧ MemLp (F ∘ u) 2 Q.μ ∧ Q.IsWeakSolution u₀ (F ∘ u) u) ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0), E (P.incWH (u t)) ≤ E u₀ := by
  let r := P.autonomousDeriv F
  have hStep (x : H) (hx : E x ≤ e) :
      ∃ t ∈ Ioo (P.T / 2) P.T, ∃ y u,
        EvolutionSegment P.incWH P.gelfand.j r F E 0 t x y u := by
    obtain ⟨u, hu, hf, hs, he⟩ := hLocal x hx
    have hTrace : IsTracePrimitive 0 P.T (P.gelfand.j x) (P.gelfand.j ∘ P.incWH ∘ u) (r ∘ u) := by
      rw [← P.weakSolutionDeriv_eq_autonomousDeriv hAut F u]
      exact ⟨P.integrable_weakSolutionDeriv hf hu, P.ae_eq_weakSolutionTrace_primitive hf hu hs⟩
    obtain ⟨t, ht, h⟩ := exists_evolutionSegment_of_local P.T_pos hu hf hTrace he
    exact ⟨t, ht, _, u, h⟩
  obtain ⟨u, hu, he⟩ := exists_globalFixedEvolution P.incWH P.gelfand.j r F E P.T_pos hStep u₀ h₀
  refine ⟨u, fun T hT => ?_, he⟩
  let Q := P.autonomousRetime hT hAut
  obtain ⟨hu₂, hF₂, ht⟩ := hu T hT
  refine ⟨hu₂, hF₂, Q.isWeakSolution_of_tracePrimitive hu₂ hF₂ ?_⟩
  have hd : Q.weakSolutionDeriv (F ∘ u) u = r ∘ u :=
    (P.autonomousRetime_weakSolutionDeriv hT hAut (F ∘ u) u).trans
      (P.weakSolutionDeriv_eq_autonomousDeriv hAut F u)
  rw [hd]
  exact ht
end KineticTheory.Boltzmann.AMUXY.AA
