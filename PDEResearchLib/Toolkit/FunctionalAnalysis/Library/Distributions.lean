import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PDEResearchLib.Toolkit.Calculus.Library.IntervalIntegrals
import PDEResearchLib.Toolkit.Calculus.Library.CompactSupport1D
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff

/-!
# Regular distributions and distributional derivatives in Mathlib's `𝓓'`

Vocabulary: `toDistribution Ω f : 𝓓'(Ω, ℝ)`, the regular distribution `T_f : φ ↦ ∫ f φ` of a
function `f : E → ℝ`. Derivatives of distributions are Mathlib's line derivatives `∂_{v} T`
(`Distribution.lineDerivCLM`, notation from `open LineDeriv`); on the line, `T' = ∂_{(1 : ℝ)} T`.
The Dirac mass is Mathlib's `Distribution.delta a`.

General facts (L244):
* `toDistribution_apply` — `⟨T_f, φ⟩ = ∫ f φ` for `f ∈ L¹_loc(Ω)`;
* `lineDerivOp_apply_eq_neg` — `⟨∂ᵥT, φ⟩ = −⟨T, ∂ᵥφ⟩`;
* `toDistribution_const_apply` — `⟨T_c, φ⟩ = c ∫ φ` for a constant `c`;
* `distribution_delta_apply` — `⟨δ_a, φ⟩ = φ(a)` (tag carrier of `Distribution.delta_apply`);
* `ae_eq_of_integral_contDiff_smul_eq_on` — the du Bois-Reymond lemma for two functions on an
  open set.

Distributions on the line (L245):
* `testFunction_lineDerivOp_one_apply`, `lineDerivOp_toDistribution_apply`,
  `lineDerivOp_lineDerivOp_toDistribution_apply` — `(∂₁φ)(x) = φ'(x)`, `⟨T_f', φ⟩ = −∫ f φ'`,
  `⟨T_f'', φ⟩ = ∫ f φ''`;
* jump formulas: `integral_mul_deriv_eq_add_jumps` / `lineDerivOp_toDistribution_eq_add_jumps`
  (finitely many jumps), `integral_mul_deriv_eq_add_jump` / `lineDerivOp_toDistribution_eq_add_jump`
  (one jump), and the absence of an `L¹_loc` weak derivative across a genuine jump
  (`not_exists_locallyIntegrable_lineDerivOp_toDistribution_eq`,
  `not_exists_locallyIntegrable_weakDeriv_of_jump`);
* `(ln|x|)' = PV(1/x)`: `locallyIntegrable_log_abs`, the truncated identity
  `neg_integral_truncated_log_abs_mul_deriv`, its two limits `tendsto_log_mul_sub_neg`,
  `tendsto_integral_truncated_log_abs_mul_deriv`, and
  `tendsto_truncated_div_lineDerivOp_toDistribution_log_abs`,
  `lineDerivOp_toDistribution_log_abs_apply`;
* distributions with `T' = 0` are constants
  (`exists_eq_const_smul_toDistribution_one_of_lineDerivOp_eq_zero`), with `T'' = 0` affine
  functions (`exists_affine_of_lineDerivOp_lineDerivOp_eq_zero`).

Ported from the reference modules `DistributionPairing1D`, `WeakDerivativePairing1D`,
`JumpFormula1D`, `JumpFormulaSingleL1loc1D`, `LogAbsDistributionalDerivative`,
`PrincipalValueDistribution1D`, `DistributionDerivative1D`
(`PDE/Background/FunctionalAnalysis/`).
-/

namespace Library

open MeasureTheory Set Filter Topology TopologicalSpace LineDeriv
open scoped Distributions ContDiff

/-! ## L244: Regular distributions and distributional derivatives in Mathlib's `𝓓'` -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **regular distribution** `T_f ∈ 𝓓'(Ω, ℝ)` of `f : E → ℝ`: `⟨T_f, φ⟩ = ∫ f φ` against the
volume measure (`toDistribution_apply`); it is the zero distribution when `f` is not locally
integrable on `Ω`.
Encoding: an `abbrev` for Mathlib's `TestFunction.integralAgainstBilinCLM` with real
multiplication, so Mathlib's lemmas about that map apply verbatim; the open set `Ω` is explicit
because it is not determined by `f` (on the line, callers write `toDistribution ⊤ f`). Derivatives
of distributions are Mathlib's `∂_{v}` (no separate `distDeriv`), the Dirac mass is
`Distribution.delta`.
Reference: `PDE.Background.FunctionalAnalysis.DistributionPairing1D.toDistribution`
(`PDE/Background/FunctionalAnalysis/DistributionPairing1D.lean`, stated there for `Ω = ⊤ ⊆ ℝ`). -/
noncomputable abbrev toDistribution [MeasureSpace E] [OpensMeasurableSpace E] (Ω : Opens E) (f : E → ℝ) : 𝓓'(Ω, ℝ) :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) volume f

end General

section
open MeasureTheory Set Filter Topology
open scoped ContDiff

end

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end General

/-! ## L245: Distributions on the real line: jump formulas, `(ln|x|)' = PV(1/x)`, distributions with vanishing derivatives -/

/-! ### Jump formulas -/

/-! ### The distributional derivative of `ln|x|` -/

/-- [tbnode: ref:9feea92e4b1ac82f394c58d5] **`ln|x|` is locally integrable on `ℝ`**
(equivalently, integrable on every `[−R, R]`: `LocallyIntegrable.integrableOn_isCompact
isCompact_Icc`). Stated as `LocallyIntegrable` (the form `toDistribution_apply` consumes) instead of
the reference's `IntegrableOn … (Icc (−R) R)`; Mathlib has `intervalIntegrable_log'` but no
`LocallyIntegrable Real.log`.
Reference: `PDE.Background.FunctionalAnalysis.LogAbsDistributionalDerivative.integrableOn_log_abs_Icc`
(`PDE/Background/FunctionalAnalysis/LogAbsDistributionalDerivative.lean`, lines 34–38). [uses: ] -/
theorem locallyIntegrable_log_abs : LocallyIntegrable (fun x : ℝ => Real.log |x|) volume := by
  have : (fun x : ℝ => Real.log |x|) = Real.log := funext Real.log_abs
  rw [this]
  refine (locallyIntegrable_iff (μ := volume) (f := Real.log)).mpr fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have h : IntegrableOn Real.log (Icc (-R) R) := by
    by_cases hR0 : -R ≤ R
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hR0).mp
        intervalIntegral.intervalIntegrable_log'
    · rw [Icc_eq_empty hR0]
      exact integrableOn_empty
  refine h.mono_set (hR.trans ?_)
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add]

/-! ### Distributions with vanishing derivatives -/

/-! ### Iterated derivatives on the line; functionals killed by flat test functions -/

end Library

namespace Library

open MeasureTheory Filter Topology Set
open scoped ContDiff

section DeltaIdentities

end DeltaIdentities

end Library
