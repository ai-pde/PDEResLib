import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero

/-!
# The inclusion `H^k₀(Ω) ↪ H^{-k}(Ω)`

Let `E` be a finite-dimensional real inner-product space with a Borel measure `μ`, `Ω ⊆ E` open
and `F` a real Hilbert space. The inclusions `H^k₀(Ω; F) ↪ L²(Ω; F)` (`PDEResLib.HkZero.toLpCLM`)
and `L²(Ω; F) ↪ H^{-k}(Ω; F)` (`PDEResLib.HkNeg.ofLp`) compose to the inclusion of the triple
`H^k₀ ⊆ L² ⊆ H^{-k}`: `u ↦ (v ↦ ⟪u, v⟫_{L²})`.

## Main results

* `PDEResLib.HkNeg.ofHkZero`: the inclusion `H^k₀(Ω; F) → H^{-k}(Ω; F)` as a continuous linear
  map, with `PDEResLib.HkNeg.ofHkZero_apply` (`⟨u, v⟩ = ⟪u, v⟫_{L²}`) and
  `PDEResLib.HkNeg.norm_ofHkZero_le_one` (norm at most `1`).
-/

open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable (μ Ω k F) in
/-- The inclusion `H^k₀(Ω; F) → H^{-k}(Ω; F)`, `u ↦ (v ↦ ⟪u, v⟫_{L²})`: the composition of
`H^k₀ ↪ L²` and `L² ↪ H^{-k}`, a continuous linear map of norm at most `1`. -/
noncomputable def HkNeg.ofHkZero : HkZero μ Ω k F →L[ℝ] HkNeg μ Ω k F :=
  (HkNeg.ofLp μ Ω k F).comp (HkZero.toLpCLM ℝ μ Ω k F)

/-- `HkNeg.ofHkZero u` pairs `v ∈ H^k₀` with `u` in `L²(Ω; F)`. -/
@[simp]
theorem HkNeg.ofHkZero_apply (u v : HkZero μ Ω k F) :
    HkNeg.ofHkZero μ Ω k F u v =
      ⟪(u : WkpSpace μ Ω 2 k F).toLp, (v : WkpSpace μ Ω 2 k F).toLp⟫ :=
  rfl

/-- The inclusion `H^k₀ → H^{-k}` has norm at most `1`. -/
theorem HkNeg.norm_ofHkZero_le_one : ‖HkNeg.ofHkZero μ Ω k F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    ((HkNeg.ofLp μ Ω k F).le_of_opNorm_le HkNeg.norm_ofLp_le_one _).trans
      (mul_le_mul_of_nonneg_left (HkZero.norm_toLpCLM_apply_le u) zero_le_one)

end PDEResLib
