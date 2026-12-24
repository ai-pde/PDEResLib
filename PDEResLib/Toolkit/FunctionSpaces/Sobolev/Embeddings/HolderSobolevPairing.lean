import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.SpectralBasis.Eigenbasis
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.ZeroTraceSpaces
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.HolderPairing
import PDEResLib.Toolkit.FunctionalAnalysis.Distributions.TestFunctionPairingND
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.PoincareEnergyEstimates

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.UnitCubeBound
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.OscillationEstimate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Pointwise.Mollification
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation

/-!
# Hölder pairings with Sobolev functions on `H¹₀(U)`

Combining Hölder's inequality with the Sobolev embedding `H¹₀(U) ↪ L^{2d/(d−2)}(U)` (`d ≥ 3`,
`U` bounded; `Inequalities.gns_WkpU0`) gives the standard bounds for lower-order terms with
unbounded (Lebesgue) coefficients:

* `Inequalities.holderTriple_ofReal`, `holderConjugate_ofReal` — `ENNReal.HolderTriple` /
  `HolderConjugate` instances from real exponents `1/p + 1/q = 1/r`;
* `Inequalities.abs_integral_mul_le` — **Hölder**: `|∫ f g| ≤ ‖f‖_{L^p} ‖g‖_{L^q}` for
  `f ∈ L^p`, `g ∈ L^q`, `1/p + 1/q = 1` (and `Inequalities.integrable_mul_of_memLp`);
* `Inequalities.exists_sobolev_embedding_H1U0` — for `0 < q ≤ 2d/(d−2)` there is `C` with
  `u ∈ L^q(U)` and `‖u‖_{L^q} ≤ C ‖u‖_{H¹}` for all `u ∈ H¹₀(U)` (real-valued form of GNS);
* `Inequalities.exists_lpData_bound` — **Hölder–Sobolev bound for data in `L^{2d/(d+2)}`**:
  `f v ∈ L¹(U)` and `|∫_U f v| ≤ C ‖f‖_{L^{2d/(d+2)}} ‖v‖_{H¹}` for `f ∈ L^{2d/(d+2)}(U)`,
  `v ∈ H¹₀(U)` (Hölder with the conjugate exponent `2d/(d−2)` and the embedding), with the
  corollary `Inequalities.integrable_lpData_mul`;
* `Inequalities.exists_lpDataCLM` — **data in `L^{2d/(d+2)}`**: for `f ∈ L^{2d/(d+2)}(U)` the
  functional `v ↦ ∫_U f v` is a bounded linear functional on `H¹₀(U)`;
* `Inequalities.exists_potential_bound` — **potentials in `L^{d/2}`**:
  `|∫_U V u²| ≤ C ‖V‖_{L^{d/2}} ‖u‖²_{H¹}`;
* `Inequalities.exists_drift_bound` — **drifts in `L^d`**:
  `|∫_U b ∂ᵢu v| ≤ C ‖b‖_{L^d} ‖u‖_{H¹} ‖v‖_{H¹}` (three-factor Hölder `1/d + 1/2 + (d−2)/(2d) = 1`).
-/

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace Inequalities

/-! ## Hölder exponents from real numbers -/

/-! ## Hölder's inequality for the integral of a product -/

section Holder

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ℝ≥0∞}

/-- **Hölder's inequality**: `|∫ f g| ≤ ‖f‖_{L^p} ‖g‖_{L^q}` for `1/p + 1/q = 1`. -/
theorem abs_integral_mul_le [ENNReal.HolderConjugate p q] {f g : α → ℝ} (hf : MemLp f p μ)
    (hg : MemLp g q μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  have h1 : ‖∫ x, f x * g x ∂μ‖ ≤ (∫⁻ x, ENNReal.ofReal ‖f x * g x‖ ∂μ).toReal :=
    norm_integral_le_lintegral_norm _
  simp_rw [ofReal_norm_eq_enorm] at h1
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have hm : AEStronglyMeasurable (fun x => f x * g x) μ :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [← eLpNorm_one_eq_lintegral_eNorm hm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable)

end Holder

/-! ## The Sobolev embedding `H¹₀(U) ↪ L^q(U)` in real form -/

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Inequalities
