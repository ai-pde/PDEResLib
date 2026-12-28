import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.Converse
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.Lipschitz

/-!
# Bounded `L^∞` difference quotients and Lipschitz representatives

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`. A function
`f ∈ L^∞(E)` whose translation differences satisfy `‖f (· + h) - f‖_{L^∞} ≤ C ‖h‖` (for arbitrarily
small multiples `h = t • v` of every vector `v`) agrees a.e. with a `C`-Lipschitz function. This is
the case `p = ∞` of the converse difference-quotient theorem
(`Sobolev/Calculus/DifferenceQuotients/Converse.lean`), combined with the Lipschitz representative
of `W^{1,∞}` functions (`Sobolev/Embeddings/Representatives/Lipschitz.lean`).

## Main results

* `PDEResLib.ae_norm_le_of_forall_ae_norm_apply_le`: directional bounds `‖D x v‖ ≤ C ‖v‖` (a.e., for
  each `v`) give the operator-norm bound `‖D x‖ ≤ C` a.e. (through a countable dense set).
* `PDEResLib.memWkp_top_of_frequently_eLpNorm_sub_le`: `f ∈ W^{1,∞}(E)` with `‖Df‖ ≤ C` a.e.
* `PDEResLib.exists_lipschitzWith_ae_eq_of_frequently_eLpNorm_sub_le`: **the Lipschitz
  representative**, with constant `C`.
-/

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Operator norms from directional bounds**: if `‖D x v‖ ≤ C ‖v‖` for a.e. `x`, for each `v`
separately, then `‖D x‖ ≤ C` for a.e. `x` (`E` separable). -/
theorem ae_norm_le_of_forall_ae_norm_apply_le [SeparableSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure E} {D : E → E →L[ℝ] F} {C : ℝ≥0}
    (h : ∀ v, ∀ᵐ x ∂ν, ‖D x v‖ ≤ C * ‖v‖) : ∀ᵐ x ∂ν, ‖D x‖ ≤ C := by
  obtain ⟨s, hsc, hsd⟩ := exists_countable_dense E
  filter_upwards [(ae_ball_iff hsc).2 fun v _ ↦ h v] with x hx
  refine ContinuousLinearMap.opNorm_le_bound _ C.val_nonneg fun v ↦ ?_
  have hcl : IsClosed {v : E | ‖D x v‖ ≤ C * ‖v‖} :=
    isClosed_le (D x).continuous.norm (continuous_const.mul continuous_norm)
  have : closure s ⊆ {v : E | ‖D x v‖ ≤ C * ‖v‖} := hcl.closure_subset_iff.2 hx
  exact this (hsd.closure_eq ▸ mem_univ v)

/-- **Bounded `L^∞` difference quotients give `W^{1,∞}(E)`**: if `f ∈ L^∞(E)` and, for every
`v ∈ E` and arbitrarily small `t > 0`, `‖f (· + t • v) - f‖_{L^∞} ≤ C ‖t • v‖`, then
`f ∈ W^{1,∞}(E)` and `‖Df‖ ≤ C` a.e. (operator norm). -/
theorem memWkp_top_of_frequently_eLpNorm_sub_le {f : E → ℝ} (hf : MemLp f ⊤ μ) {C : ℝ≥0}
    (hC : ∀ v : E, ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x ↦ f (x + t • v) - f x) ⊤ μ ≤
      C * ‖t • v‖ₑ) :
    MemWkp μ ⊤ ⊤ 1 f ∧ ∀ᵐ x ∂μ, ‖weakFDeriv μ ⊤ f x‖ ≤ C := by
  have hset : ∀ t : ℝ, ∀ v : E, {x | x ∈ (⊤ : Opens E) ∧ x + t • v ∈ (⊤ : Opens E)} = univ :=
    fun t v ↦ eq_univ_of_forall fun x ↦ ⟨trivial, trivial⟩
  obtain ⟨hW, hb⟩ := memWkp_one_of_frequently_eLpNorm_sub_le (Ω := ⊤) (μ := μ) ENNReal.one_lt_top
    (by simpa using hf) (C := C) fun v ↦ by simpa only [hset, Measure.restrict_univ] using hC v
  refine ⟨hW, ae_norm_le_of_forall_ae_norm_apply_le fun v ↦ ?_⟩
  have h₁ := hb v
  have hDm : AEStronglyMeasurable (weakFDeriv μ ⊤ f) μ := by
    simpa only [restrict_top_eq] using (hW.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  rw [Opens.coe_top, Measure.restrict_univ, 
    eLpNorm_exponent_top (hDm.apply_continuousLinearMap v)] at h₁
  filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := fun x ↦ weakFDeriv μ ⊤ f x v)] with x hx
  have h₂ := hx.trans h₁
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at h₂
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    (h₂.trans_eq (ENNReal.ofReal_mul (NNReal.coe_nonneg C)).symm)

/-- **Bounded `L^∞` difference quotients give a Lipschitz representative**: if `f ∈ L^∞(E)` and,
for every `v ∈ E` and arbitrarily small `t > 0`, `‖f (· + t • v) - f‖_{L^∞} ≤ C ‖t • v‖`, then `f`
agrees a.e. with a `C`-Lipschitz function. -/
theorem exists_lipschitzWith_ae_eq_of_frequently_eLpNorm_sub_le {f : E → ℝ} (hf : MemLp f ⊤ μ)
    {C : ℝ≥0} (hC : ∀ v : E, ∃ᶠ t in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x ↦ f (x + t • v) - f x) ⊤ μ ≤ C * ‖t • v‖ₑ) :
    ∃ g : E → ℝ, LipschitzWith C g ∧ g =ᵐ[μ] f := by
  obtain ⟨hW, hb⟩ := memWkp_top_of_frequently_eLpNorm_sub_le hf hC
  exact (hW.hasWeakFDeriv_weakFDeriv le_rfl).exists_lipschitzWith_ae_eq hb

end PDEResLib
