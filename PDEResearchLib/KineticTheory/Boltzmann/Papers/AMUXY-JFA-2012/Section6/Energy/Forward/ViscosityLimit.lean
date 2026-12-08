import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.ViscousIdentity
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.Limit

/-!
# Weak limits of the bounded-form viscous solutions

The Toolkit framework constructs weak solutions from viscous approximations
`∂_t u + κ Λ u + A(t) u = F` with `κ → 0`. This file keeps the approximating sequence explicit: for
a bounded Gårding form, the viscous solutions with `κ = 1/(n + 1)` are bounded uniformly, a
subsequence converges weakly in time `L²`, and the limit is a weak solution. Estimates proved for
each approximation, such as the exact energy balance, can then be passed to the limit.

## Main results

* `exists_weak_solution_viscosityLimit`: the weak solution as a weak limit of viscous solutions.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent WeakConv
open scoped RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : LinearEvolutionData V W H)

/-- For each viscosity `κ > 0` there is a viscous solution with the framework energy bound, uniform
in `κ`, and with `2κ ‖v‖² ≤` the same bound. -/
private theorem viscous_solution_uniform_bounds {M κ : ℝ} (hκ : 0 < κ)
    (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M)
    (u₀ : H) {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) :
    ∃ v : Lp V 2 P.μ, P.IsViscousWeakSolution κ (innerSL ℝ) u₀ F v ∧
      P.gardingConst * ‖P.incVW.compLpL 2 P.μ v‖ ^ 2 ≤ P.energyBound u₀ F ∧
      2 * κ * ‖v‖ ^ 2 ≤ P.energyBound u₀ F := by
  have hr (v : V) : ‖v‖ ^ 2 - 0 * ‖P.ι v‖ ^ 2 ≤
      (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) v v := by
    rw [zero_mul, sub_zero]
    exact (real_inner_self_eq_norm_sq v).ge
  obtain ⟨v, hv, _⟩ := P.exists_viscous_weak_solution hκ le_rfl _ hr u₀ hF
  have h := P.energy_le_of_isViscousWeakSolution hκ.le le_rfl hr hF (Lp.memLp v) hM hv
    (t := P.T) ⟨P.T_pos.le, le_rfl⟩
  rw [intervalIntegral_eq_setIntegral_Ioo P.T_pos.le,
    intervalIntegral_eq_setIntegral_Ioo P.T_pos.le] at h
  have hVW : ‖P.incVW.compLpL 2 P.μ v‖ ^ 2 =
      ∫ t in Ioo 0 P.T, ‖P.incVW (v t)‖ ^ 2 := by
    rw [norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [P.incVW.coeFn_compLpL (p := 2) (μ := P.μ) v] with t ht
    rw [ht]
  have hRate : P.backwardRate κ 0 = P.backwardRate 0 0 := by simp [LinearEvolutionData.backwardRate]
  rw [← hVW, ← norm_sq_eq_integral_norm_sq, hRate] at h
  change _ + _ + _ ≤ P.energyBound u₀ F at h
  refine ⟨v, hv, ?_, ?_⟩
  · linarith [sq_nonneg ‖P.gelfand.continuousRep 0 P.T v P.T‖,
      mul_nonneg (show 0 ≤ 2 * κ by positivity) (sq_nonneg ‖v‖)]
  · linarith [sq_nonneg ‖P.gelfand.continuousRep 0 P.T v P.T‖,
      mul_nonneg P.gardingConst_pos.le (sq_nonneg ‖P.incVW.compLpL 2 P.μ v‖)]

/-- The weak equation of a viscous solution, tested against a backward test: the data functional
equals the pairing with the adjoint test plus the viscous term `κ ⟨v, h⟩`. -/
private theorem viscous_pairing_identity {κ : ℝ} {u₀ : H} {F : ℝ → StrongDual ℝ W}
    {v : Lp V 2 P.μ} (hv : P.IsViscousWeakSolution κ (innerSL ℝ) u₀ F v)
    {h : ℝ → V} (hh : h ∈ backwardTests V P.T) (hH : MemLp h 2 P.μ) :
    ⟪P.incVW.compLpL 2 P.μ v, l2Rep P.μ (P.adjointDual h)⟫ + κ * ⟪v, hH.toLp h⟫ =
      P.dataFunctional u₀ F h := by
  let U := P.incVW.compLpL 2 P.μ v
  have hA := P.memLp_adjointDual hh
  have i₁ := integrable_apply_of_memLp hA (P.incVW.compLpL 2 P.μ v)
  have i₂ : Integrable (fun t => κ * ⟪(v : ℝ → V) t, (hH.toLp h : ℝ → V) t⟫) P.μ :=
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) v (hH.toLp h)).const_mul κ
  rw [inner_l2Rep hA, MeasureTheory.L2.inner_def, ← integral_const_mul, ← integral_add i₁ i₂,
    ← hv h hh]
  refine integral_congr_ae ?_
  filter_upwards [P.incVW.coeFn_compLpL (p := 2) (μ := P.μ) v, hH.coeFn_toLp] with t ht h₂
  change P.adjointDual h t (U t) + κ * ⟪v t, hH.toLp h t⟫ = _
  rw [show U t = P.incVW (v t) from ht, h₂, P.adjointDual_apply]
  rfl

/-- The viscous term `κₙ ⟨vₙ, h⟩` tends to zero, because `2κₙ ‖vₙ‖²` is bounded. -/
private theorem tendsto_viscous_pairing_zero {v : ℕ → Lp V 2 P.μ} {E : ℝ}
    (hv : ∀ n : ℕ, 2 * (1 / ((n : ℝ) + 1)) * ‖v n‖ ^ 2 ≤ E) (h : Lp V 2 P.μ) :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * ⟪v n, h⟫) atTop (𝓝 0) := by
  have hκ0 : Tendsto (fun n : ℕ => √(1 / ((n : ℝ) + 1) * (E / 2)) * ‖h‖) atTop (𝓝 0) := by
    have h₁ := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (E / 2)
    have h₂ := ((Real.continuous_sqrt.tendsto _).comp h₁).mul_const ‖h‖
    simpa using h₂
  refine squeeze_zero_norm (fun n => ?_) hκ0
  have hκ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hs : (1 / ((n : ℝ) + 1) * ‖v n‖) ^ 2 ≤ 1 / ((n : ℝ) + 1) * (E / 2) := by
    nlinarith only [mul_le_mul_of_nonneg_right (hv n) hκ.le]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hκ]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hκ.le).trans
    (by rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hs) (norm_nonneg _))

/-- A bounded Gårding form gives a weak solution as a weak limit of the actual
viscous equations. Keeping the sequence allows passing forward estimates
that hold for these untruncated forms. -/
theorem exists_weak_solution_viscosityLimit {M : ℝ}
    (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M)
    (u₀ : H) {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) :
    ∃ (v : ℕ → Lp V 2 P.μ) (idx : ℕ → ℕ) (u : Lp W 2 P.μ),
      StrictMono idx ∧
      (∀ n : ℕ, P.IsViscousWeakSolution (1 / ((n : ℝ) + 1)) (innerSL ℝ) u₀ F (v n)) ∧
      WeakTendsto (fun n => P.incVW.compLpL 2 P.μ (v (idx n))) u ∧
      P.IsWeakSolution u₀ F u := by
  choose v hv hX hN using fun n : ℕ => viscous_solution_uniform_bounds P
    (κ := 1 / ((n : ℝ) + 1)) (by positivity) hM u₀ hF
  let U (n : ℕ) := P.incVW.compLpL 2 P.μ (v n)
  have hU (n : ℕ) : ‖U n‖ ≤ √(P.energyBound u₀ F / P.gardingConst) :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀ P.gardingConst_pos).2 (by
      rw [mul_comm]; exact hX n))
  obtain ⟨idx, u, hidx, hconv⟩ := exists_weakTendsto_subseq_of_norm_le hU
  refine ⟨v, idx, u, hidx, hv, hconv, fun h hh => ?_⟩
  let A := l2Rep P.μ (P.adjointDual h)
  have hH : MemLp h 2 P.μ :=
    memLp_of_continuousOn_Icc hh.1.continuous.continuousOn
  have hlim := (hconv.tendsto_inner A).add
    ((tendsto_viscous_pairing_zero P hN (hH.toLp h)).comp hidx.tendsto_atTop)
  rw [add_zero] at hlim
  have he : ⟪u, A⟫ = P.dataFunctional u₀ F h := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun n => (viscous_pairing_identity P (hv (idx n)) hh hH).symm)
  rw [← he, inner_l2Rep (P.memLp_adjointDual hh)]
  exact integral_congr_ae (Eventually.of_forall fun t => (P.adjointDual_apply h t (u t)).symm)

end KineticTheory.Boltzmann.AMUXY.JFA
