import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.FrozenEnergyBound

/-!
# Uniform time and data bounds for the frozen equation

Section 5 of the paper solves the nonlinear problem (1.3) by iterating the linear problem (5.1),
`∂_t g + v·∇_x g + L₁ g = Γ(f, g) − L₂ f`, in which the input `f` is frozen. The energy estimates
(5.5) (Proposition 5.1) and (5.8) (Proposition 5.4) bound the solution in terms of `‖g₀‖`, `T` and
the size of `f`. For the iteration, the constants must be uniform over all frozen inputs in a fixed
time-energy ball. This file proves that uniformity for the framework's energy bound.

## Main results

* `frozenBackwardRate_le`: the exponential rate in the energy inequality is bounded uniformly over
  the ball of frozen inputs, because it depends on `f` only through `∫ ‖f‖²_{B}`.
* `frozenEnergyBound_le`: the common bound of (5.5) and (5.8), with the source `−L₂ f` contributing
  `C² r² T`.
-/

open Filter MeasureTheory PDEResLib Set
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "D" => phaseCollisionNorm

/-- The integral of a constant over `(0, T)` is the constant times `T`. -/
private theorem integral_const_Ioo_pos {T : ℝ} (hT : 0 < T) (a : ℝ) :
    (∫ _t in Ioo 0 T, a ∂volume) = a * T := by
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le,
    smul_eq_mul, mul_comm]

/-- The source `−L₂ f` has `∫₀ᵀ ‖L₂ f(t)‖² dt ≤ C² r² T` when `‖f(t)‖ ≤ r` almost everywhere. This
is the term `T ‖f‖²_{L^∞_t}` in the proofs of (5.5) and (5.8). -/
private theorem integral_frozenSource_norm_sq_le
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    {T r C : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (hC : 0 ≤ C)
    {f : ℝ → PhaseDissipationSpace K I wt}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hR : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(f t).toEnergy‖ ≤ r)
    (L₂ : PhaseDissipationSpace K I wt →L[ℝ] PhaseDissipationSpace K I wt →L[ℝ] ℝ)
    (hL₂ : ∀ u v, ‖L₂ u v‖ ≤ C * ‖u.toEnergy‖ * ‖v.toEnergy‖) :
    (∫ t in Ioo 0 T, ‖-L₂ (f t)‖ ^ 2) ≤ C ^ 2 * r ^ 2 * T := by
  let μ := volume.restrict (Ioo 0 T)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; finiteness)
  have hF := (L₂.comp_memLp' hf).neg
  rw [← integral_const_Ioo_pos hT (C ^ 2 * r ^ 2)]
  refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hF.1).1 hF)
    (integrable_const _) ?_
  filter_upwards [hR] with t ht
  have he : ‖-L₂ (f t)‖ ≤ C * r := by
    rw [norm_neg]
    apply (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_)
    exact (hL₂ (f t) v).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left ht hC) v.norm_toEnergy_le (norm_nonneg _)
        (by positivity))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) he 2

/-- The backward energy exponent is uniform over the integrated
dissipation ball of frozen inputs. -/
theorem frozenBackwardRate_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    (P : LinearEvolutionData V (PhaseDissipationSpace K I wt) (PhaseSobolevSpace I wt))
    {r C₁ C₂ : ℝ} {f : ℝ → PhaseDissipationSpace K I wt} (hf : MemLp f 2 P.μ)
    (hD : (∫ t in Ioo 0 P.T, D (f t) ^ 2) ≤ r ^ 2)
    (ha : P.gardingCoeff = fun t => frozenGardingCoeff C₁ C₂ P.gardingConst (f t)) :
    P.backwardRate 0 0 ≤ (C₁ + P.gardingConst + P.skewConst) * P.T +
      C₂ ^ 2 / P.gardingConst * r ^ 2 := by
  let μ := P.μ
  let c := P.gardingConst
  have hc : 0 < c := P.gardingConst_pos
  let Q := (WithLp.sndL 2 ℝ _ _).comp
    (PhaseDissipationSpace.coordinatesIsometry (K := K) (I := I) (weight := wt)).toContinuousLinearMap
  have hQ := Q.comp_memLp' hf
  have hI : Integrable (fun t => D (f t) ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hQ.1).1 hQ
  unfold LinearEvolutionData.backwardRate
  rw [ha]
  simp only [frozenGardingCoeff, zero_mul, add_zero]
  rw [integral_add (integrable_const _) (hI.const_mul _), integral_const_mul,
    integral_const_Ioo_pos P.T_pos]
  linarith only [mul_le_mul_of_nonneg_left hD
    (div_nonneg (sq_nonneg _) hc.le : 0 ≤ C₂ ^ 2 / c)]

/-- The proof of (5.5) and (5.8) gives a common bound for all frozen inputs in
the indicated time-energy ball. -/
theorem frozenEnergyBound_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    (P : LinearEvolutionData V (PhaseDissipationSpace K I wt) (PhaseSobolevSpace I wt))
    {r C₁ C₂ C₃ : ℝ} (hr : 0 ≤ r) (hC₃ : 0 ≤ C₃)
    {f : ℝ → PhaseDissipationSpace K I wt} (hf : MemLp f 2 P.μ)
    (hR : ∀ᵐ t ∂P.μ, ‖(f t).toEnergy‖ ≤ r)
    (hD : (∫ t in Ioo 0 P.T, D (f t) ^ 2) ≤ r ^ 2)
    (ha : P.gardingCoeff = fun t => frozenGardingCoeff C₁ C₂ P.gardingConst (f t))
    (L₂ : PhaseDissipationSpace K I wt →L[ℝ] PhaseDissipationSpace K I wt →L[ℝ] ℝ)
    (hL₂ : ∀ u v, ‖L₂ u v‖ ≤ C₃ * ‖u.toEnergy‖ * ‖v.toEnergy‖)
    (u₀ : PhaseSobolevSpace I wt) :
    P.energyBound u₀ (fun t => -L₂ (f t)) ≤
      (‖u₀‖ ^ 2 + C₃ ^ 2 * r ^ 2 * P.T / P.gardingConst) *
        Real.exp (2 * ((C₁ + P.gardingConst + P.skewConst) * P.T +
          C₂ ^ 2 / P.gardingConst * r ^ 2)) := by
  have hc := P.gardingConst_pos
  have ha' := frozenBackwardRate_le P hf hD ha
  have hF := integral_frozenSource_norm_sq_le P.T_pos hr hC₃ hf hR L₂ hL₂
  unfold LinearEvolutionData.energyBound
  refine mul_le_mul (add_le_add_right (div_le_div_of_nonneg_right hF hc.le) _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha' (by norm_num))) (by positivity) ?_
  exact add_nonneg (sq_nonneg _)
    (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) P.T_pos.le) hc.le)

end KineticTheory.Boltzmann.AMUXY.JFA
