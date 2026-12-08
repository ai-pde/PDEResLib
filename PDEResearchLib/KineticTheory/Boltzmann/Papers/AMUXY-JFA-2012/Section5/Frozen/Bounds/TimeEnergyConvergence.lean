import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Bounds.TimeEnergySize
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Strong time-energy bounds of the iteration limit

A bound in the time-energy size that holds for all iterates passes to their strong limit in time
`L²`. For the essential-supremum part one extracts a subsequence converging for almost every time.
This gives the bound of the limit in `L^∞([0, T]; H) ∩ L²([0, T]; W)` stated in Theorems 5.2 and
5.5.

## Main results

* `phaseTimeEnergySize_le_of_tendsto`: lower semicontinuity of the time-energy size under strong
  time `L²` convergence.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "W" => PhaseDissipationSpace

/-- An eventually uniform time-energy bound passes through a strong time
(L²) limit. The essential energy supremum follows from a pointwise
subsequence of the same graph-valued convergence. -/
theorem phaseTimeEnergySize_le_of_tendsto {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3} {μ : Measure ℝ}
    {g : ℕ → Lp (W K I weight) 2 μ} {u : Lp (W K I weight) 2 μ}
    (hg : Tendsto g atTop (𝓝 u)) {f : ℝ → W K I weight} (hf : MemLp f 2 μ)
    {r : ℝ≥0∞} (hBound : ∀ᶠ n in atTop, phaseTimeEnergySize μ (⇑(g n) - f) ≤ r) :
    phaseTimeEnergySize μ (⇑u - f) ≤ r := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hBound
  have h₁ (n : ℕ) (hn : n₀ ≤ n) :=
    (phaseTimeEnergySize_eq_le μ (⇑(g n) - f) r).mp (hn₀ n hn)
  obtain ⟨ns, hns, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  apply (phaseTimeEnergySize_eq_le μ (⇑u - f) r).mpr
  constructor
  · have hN : ∀ᵐ t ∂μ, ∀ n, n₀ ≤ n → ‖((g n) t - f t).toEnergy‖ₑ ≤ r :=
      ae_all_iff.mpr fun n => by
        by_cases hn : n₀ ≤ n
        · exact (h₁ n hn).1.mono fun _ ht _ => ht
        · exact ae_of_all _ fun _ h => False.elim (hn h)
    filter_upwards [ha, hN] with t ht hnt
    have hC := ((PhaseDissipationSpace.toEnergy.continuous.tendsto (u t - f t)).comp
      (ht.sub tendsto_const_nhds)).enorm
    have hm : ∀ᶠ k in atTop, n₀ ≤ ns k := hns.tendsto_atTop (eventually_ge_atTop n₀)
    exact le_of_tendsto hC (hm.mono fun k hk => hnt (ns k) hk)
  · have he (v : Lp (W K I weight) 2 μ) :
        eLpNorm (⇑v - f) 2 μ = ‖v - hf.toLp f‖ₑ := by
      rw [Lp.enorm_def]
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub v (hf.toLp f), hf.coeFn_toLp] with t ht hft
      simpa only [Pi.sub_apply, hft] using ht.symm
    rw [he]
    exact le_of_tendsto (hg.sub tendsto_const_nhds).enorm (hBound.mono fun n hn => by
      rw [← he]
      exact ((phaseTimeEnergySize_eq_le μ _ _).mp hn).2)

end KineticTheory.Boltzmann.AMUXY.JFA
