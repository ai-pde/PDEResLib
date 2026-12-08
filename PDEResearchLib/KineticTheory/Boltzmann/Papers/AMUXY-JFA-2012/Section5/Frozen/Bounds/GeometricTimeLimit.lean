import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Bounds.TimeEnergyConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence in the two norms of the frozen iteration

The iterates `g^{n}` of the frozen scheme are controlled in the norm
`max(‖g‖_{L^∞_t H}, ‖g‖_{L²_t W})`, where `H` is the energy space and `W = H ∩ D` the dissipation
graph (the space `L^∞([0, T]; H^N_ℓ) ∩ L²([0, T]; B^N_ℓ)` of Theorem 5.2, and its spatial analogue
in Theorem 5.5). If consecutive differences decay geometrically in this norm, the iterates converge
in both parts. This file proves that Cauchy argument.

## Main results

* `phaseTimeEnergySize_congr_ae`, `phaseTimeEnergySize_sub_le`: basic properties of the time-energy
  size.
* `exists_phaseTimeEnergyLimit`: geometric decay of the differences gives a strong limit in time
  `L²` of the graph and in the essential supremum of the energy.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "W" => PhaseDissipationSpace

/-- Both time energy norms are independent of the representative. -/
theorem phaseTimeEnergySize_congr_ae {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3} {μ : Measure ℝ}
    {f g : ℝ → W K I weight} (he : f =ᵐ[μ] g) :
    phaseTimeEnergySize μ f = phaseTimeEnergySize μ g := by
  unfold phaseTimeEnergySize
  rw [eLpNorm_congr_ae he, eLpNorm_congr_ae (he.mono fun _ ht => congrArg _ ht)]

/-- The time-energy size is invariant under negation. -/
theorem phaseTimeEnergySize_neg {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3} {μ : Measure ℝ}
    (f : ℝ → W K I weight) : phaseTimeEnergySize μ (-f) = phaseTimeEnergySize μ f := by
  unfold phaseTimeEnergySize
  rw [eLpNorm_neg]
  have he : (fun t => ((-f) t).toEnergy) = -(fun t => (f t).toEnergy) := by
    funext t
    simp only [Pi.neg_apply, map_neg]
  rw [he, eLpNorm_neg]

/-- The time-energy size of a difference is symmetric. -/
theorem phaseTimeEnergySize_sub_comm {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3} {μ : Measure ℝ}
    (f g : ℝ → W K I weight) : phaseTimeEnergySize μ (f - g) = phaseTimeEnergySize μ (g - f) := by
  rw [← phaseTimeEnergySize_neg (g - f), neg_sub]

/-- The time energy distance is bounded by the two sizes. -/
theorem phaseTimeEnergySize_sub_le {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3} {μ : Measure ℝ}
    {f g : ℝ → W K I weight} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    phaseTimeEnergySize μ (f - g) ≤ phaseTimeEnergySize μ f + phaseTimeEnergySize μ g := by
  rw [sub_eq_add_neg, ← phaseTimeEnergySize_neg g]
  exact phaseTimeEnergySize_add_le hf hg.neg

/-- If consecutive differences satisfy `‖f_{n+1} − f_n‖ ≤ C qⁿ`, then every tail difference
satisfies `‖f_{n+k} − f_n‖ ≤ C qⁿ / (1 − q)`. This is the geometric-series step of the Cauchy
argument. -/
private theorem phaseTimeEnergySize_tail_le {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3} {μ : Measure ℝ}
    {f : ℕ → ℝ → W K I weight} (hf : ∀ n, MemLp (f n) 2 μ)
    {C q : ℝ≥0∞}
    (hStep : ∀ n, phaseTimeEnergySize μ (f (n + 1) - f n) ≤ C * q ^ n)
    (n k : ℕ) :
    phaseTimeEnergySize μ (f (n + k) - f n) ≤ C * q ^ n * (1 - q)⁻¹ := by
  have h (m : ℕ) : phaseTimeEnergySize μ (f (n + m) - f n) ≤
      C * q ^ n * ∑ j ∈ Finset.range m, q ^ j := by
    induction m with
    | zero => simp [phaseTimeEnergySize, Pi.zero_def]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have he : f (n + (m + 1)) - f n =
          (f (n + m + 1) - f (n + m)) + (f (n + m) - f n) := by abel
      rw [he, add_comm]
      exact (phaseTimeEnergySize_add_le ((hf _).sub (hf _)) ((hf _).sub (hf _))).trans
        (add_le_add ih ((hStep (n + m)).trans_eq (by rw [pow_add, mul_assoc])))
  exact (h k).trans (mul_le_mul' le_rfl (by
    rw [← ENNReal.tsum_geometric]
    exact ENNReal.sum_le_tsum _))

/-- Geometrically contractive frozen differences yield strong convergence
in both the time (L²) graph norm and the essential-supremum energy norm. -/
theorem exists_phaseTimeEnergyLimit {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3} {μ : Measure ℝ}
    {f : ℕ → ℝ → W K I weight} (hf : ∀ n, MemLp (f n) 2 μ)
    {C q : ℝ≥0∞} (hC : C ≠ ⊤) (hq : q < 1)
    (hStep : ∀ n, phaseTimeEnergySize μ (f (n + 1) - f n) ≤ C * q ^ n) :
    ∃ u : Lp (W K I weight) 2 μ,
      Tendsto (fun n => phaseTimeEnergySize μ (f n - ⇑u)) atTop (𝓝 0) := by
  let F (n : ℕ) := (hf n).toLp (f n)
  have hF (n : ℕ) : (⇑(F n) : ℝ → W K I weight) =ᵐ[μ] f n := (hf n).coeFn_toLp
  have hL (n : ℕ) : ‖F (n + 1) - F n‖ₑ ≤ C * q ^ n := by
    change ‖(hf (n + 1)).toLp (f (n + 1)) - (hf n).toLp (f n)‖ₑ ≤ _
    rw [← MemLp.toLp_sub, Lp.enorm_toLp]
    exact (le_max_right _ _).trans (hStep n)
  have hq' : q.toReal < 1 := (ENNReal.toReal_lt_toReal (ne_top_of_lt hq) ENNReal.one_ne_top).mpr hq
  have hCauchy : CauchySeq F := by
    apply cauchySeq_of_le_geometric q.toReal C.toReal hq'
    intro n
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top (ne_top_of_lt hq)))
      (hL n)
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_pow] at h
    simpa only [dist_comm (F n), dist_eq_norm] using h
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨u, ?_⟩
  have hLimit (n : ℕ) : phaseTimeEnergySize μ (f n - ⇑u) ≤ C * q ^ n * (1 - q)⁻¹ := by
    rw [phaseTimeEnergySize_sub_comm]
    apply phaseTimeEnergySize_le_of_tendsto hu (hf n)
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [phaseTimeEnergySize_congr_ae ((hF m).sub EventuallyEq.rfl), ← Nat.add_sub_of_le hm]
    exact phaseTimeEnergySize_tail_le hf hStep n (m - n)
  have hqR : (1 - q)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ne_of_gt (tsub_pos_of_lt hq))
  have ht := ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.const_mul (a := C) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
      (Or.inr hC)) (b := (1 - q)⁻¹) (Or.inr hqR)
  simp only [mul_zero, zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) hLimit

end KineticTheory.Boltzmann.AMUXY.JFA
