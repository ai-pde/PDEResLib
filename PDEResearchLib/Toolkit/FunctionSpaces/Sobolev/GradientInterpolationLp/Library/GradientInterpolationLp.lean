import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.GradientInterpolation
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.RellichKondrachovC1
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.HigherOrderSobolev
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings

/-! ## L405: Apparatus for `Lᵖ` gradient interpolation: Hölder with exponents `r, r/(r−2), r`, gradient and Hessian lengths on `W^{2,p}(U)`, zero-boundary integration by parts in `W₀^{1,p}(U)`, the power field `|Du|^{p−2}Du` and its weak divergence, the classical `C_c^∞` estimates in real-integral form -/

/-!
Adapted from the reference snapshot (`PDE/FunctionSpaces/SobolevSpace/` `GradientInterpolationLp`,
`PowerFieldWeakDivergence`, `ChainRuleVectorLipschitz`, `GradientInterpolationH2`,
`ProductRuleSobolevLr`, `LaplacianHessianIdentity`, and
`PDE/Inequalities/GradientInterpolationLpClassical`). Norms here are real integrals
`(∫_U |·|^p)^{1/p}`; the `eLpNorm` headlines are in L406 below. Main results:
`Sobolev.lpNorm_gradNorm_sq_le`, `Sobolev.integral_sum_weakDeriv_mul_eq_neg_of_mem_WkpU0`,
`Sobolev.powerFieldWeakDivergence_of_two_le`,
`GradientInterpolationClassical.norm_grad_le_sqrt_norm_mul_norm_hess`,
`GradientInterpolationClassical.norm_grad_le_sqrt_supNorm_mul_norm_hess`.
-/

noncomputable section

/-! ### From `PDE/Background/FunctionalAnalysis/TestFunctionPairingND.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Background.FunctionalAnalysis.TestFunctionPairingND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
end Background.FunctionalAnalysis.TestFunctionPairingND
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/ChainRuleVectorLipschitz.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/GradientInterpolationH2.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/LaplacianHessianIdentity.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The multi-index `(i, j)` as a map `Fin 2 → Fin d`. -/
def pair (i j : Fin d) : Fin 2 → Fin d := ![i, j]
end Sobolev
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/ProductRuleSobolevLr.lean` -/
namespace Library
open MeasureTheory ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
end Sobolev
end Library

/-! ### `PP`-suffixed copies of `derivAlong_eq_partialDeriv`, `weakDeriv_one_ae_eq_classical_of_repr'` and the
`toLp`/`derivtoLp` Lipschitz bounds (verbatim from the `Contrib/B143` principal-pairing port), kept because
`integral_sum_weakDeriv_mul_eq_neg_of_mem_WkpU0` below is stated with that port's proof text -/
namespace Library

section
-- [ported via Contrib/B1] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/BoundedDomainSmoothElements.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end

section
-- [ported via Contrib/B1] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/GradientInterpolationH2.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev
end

section
-- [ported via Contrib/B1] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/PoincareClosedSubspace.lean`
open MeasureTheory ENNReal Filter Topology
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section Components
variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Components
end Sobolev
end

end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/GradientInterpolationLp.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Sobolev
section Holder
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
end Holder
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
/-- `u ∈ W^{2,p}(U)` viewed as an element of `W^{1,p}(U)`. -/
noncomputable def toW1 (u : WkpU d 2 p U hU) : WkpU d 1 p U hU :=
  ⟨u.val, WkpU.val_mem_of_order_le one_le_two u⟩
section IBP
variable [Fact (1 ≤ p)]
end IBP
section Main
variable [Fact (1 ≤ p)]
end Main
end Sobolev
end Library

/-! ### From `PDE/Inequalities/GradientInterpolationLpClassical.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace GradientInterpolationClassical
section Holder
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
end Holder
variable {d : ℕ+}
/-- The classical partial derivative `∂ᵢφ x = Dφ(x) eᵢ`. -/
noncomputable def pd (φ : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ φ x (Pi.single i 1)
/-- `|Dφ|² = Σᵢ (∂ᵢφ)²`. -/
noncomputable def gradSq (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ := ∑ i, pd φ i x ^ 2
/-- `gradSq φ x` is nonnegative. -/
theorem gradSq_nonneg (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : 0 ≤ gradSq φ x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
section Regularity
variable {U : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → ℝ}
/-- The topological support of `pd φ i` is contained in the topological support of `φ`. -/
theorem tsupport_pd_subset (φ : (Fin d → ℝ) → ℝ) (i : Fin d) :
    tsupport (pd φ i) ⊆ tsupport φ :=
  tsupport_dirDeriv_subset φ _
/-- If `x` lies outside the topological support of `φ`, then `pd φ i x` vanishes. -/
theorem pd_eq_zero_of_notMem (φ : (Fin d → ℝ) → ℝ) (i : Fin d) {x : Fin d → ℝ}
    (hx : x ∉ tsupport φ) : pd φ i x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_pd_subset φ i h)
/-- A function vanishing outside `tsupport φ` has compact support. -/
theorem hasCompactSupport_of_vanish (hφ : φ ∈ Cc_inftyU d U) {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ x, x ∉ tsupport φ → f x = 0) : HasCompactSupport f :=
  hφ.1.mono' fun x hx => by_contra fun h => hx (hf x h)
/-- A continuous function vanishing outside `tsupport φ` is integrable. -/
theorem integrable_of_vanish (hφ : φ ∈ Cc_inftyU d U) {f : (Fin d → ℝ) → ℝ}
    (hc : Continuous f) (hf : ∀ x, x ∉ tsupport φ → f x = 0) : Integrable f :=
  hc.integrable_of_hasCompactSupport (hasCompactSupport_of_vanish hφ hf)
end Regularity
section Field
variable {U : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → ℝ}
/-- The regularised weight `w_ε = (|Dφ|² + ε²)^s`. -/
noncomputable def weight (φ : (Fin d → ℝ) → ℝ) (s ε : ℝ) (x : Fin d → ℝ) : ℝ :=
  (gradSq φ x + ε ^ 2) ^ s
/-- `weight φ s ε x` is nonnegative. -/
theorem weight_nonneg (φ : (Fin d → ℝ) → ℝ) (s ε : ℝ) (x : Fin d → ℝ) : 0 ≤ weight φ s ε x :=
  Real.rpow_nonneg (add_nonneg (gradSq_nonneg φ x) (sq_nonneg _)) _
end Field
section Limit
variable {U : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → ℝ}
end Limit
section Main
variable {U : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → ℝ}
end Main
end GradientInterpolationClassical
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/PowerFieldWeakDivergence.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
/-- A fixed smooth pfCutoff on `ℝ`: `θ = 1` on `[−1, 1]`, `θ = 0` outside `(−2, 2)`, `0 ≤ θ ≤ 1`. -/
noncomputable def pfCutoff : ContDiffBump (0 : ℝ) :=
  { rIn := 1, rOut := 2, rIn_pos := one_pos, rIn_lt_rOut := one_lt_two }
section Field
variable {m : ℕ}
/-- The regularisation parameters `εₙ = 1/(n+1)`, `Rₙ = n + 1`. -/
noncomputable def epsN (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
/-- `epsN n` is positive. -/
theorem epsN_pos (n : ℕ) : 0 < epsN n := by unfold epsN; positivity
/-- `epsN n` is bounded above by `1`. -/
theorem epsN_le_one (n : ℕ) : epsN n ≤ 1 := by
  unfold epsN
  rw [div_le_one (by positivity)]
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
/-- `epsN` converges to `0` at infinity. -/
theorem tendsto_epsN : Tendsto epsN atTop (𝓝 0) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact this
end Field
section Divergence
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
end Divergence
section Limits
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
variable [Fact (1 ≤ p)]
end Limits
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
variable [Fact (1 ≤ p)]
end Sobolev
end Library

end

/-! ## L406: Gradient interpolation in `Lᵖ`: `‖Du‖²_{Lᵖ} ≤ (p−1)d ‖u‖_{Lᵖ} ‖D²u‖_{Lᵖ}` on `W^{2,p}(U) ∩ W₀^{1,p}(U)` and Evans §5.10 Problem 10 on `C_c^∞(U)`, in `eLpNorm` form -/

/-!
# Gradient interpolation in `Lᵖ`

* the `Lᵖ` interpolation inequality `‖Du‖²_{Lᵖ(U)} ≤ (p−1)d ‖u‖_{Lᵖ(U)} ‖D²u‖_{Lᵖ(U)}` on
  `W^{2,p}(U) ∩ W₀^{1,p}(U)`, `2 ≤ p < ∞`, every open `U ⊆ ℝᵈ`;
* the classical inequalities of Evans §5.10, Problem 10, for `φ ∈ C_c^∞(U)`:
  `‖Dφ‖_{Lᵖ} ≤ (d+p−2)^{1/2} ‖φ‖_{Lᵖ}^{1/2} ‖D²φ‖_{Lᵖ}^{1/2}` (`2 ≤ p < ∞`) and
  `‖Dφ‖_{L^{2p}} ≤ (d+2p−2)^{1/2} ‖φ‖_{L^∞}^{1/2} ‖D²φ‖_{Lᵖ}^{1/2}` (`1 ≤ p < ∞`).

Encoding (that of L154, extended from `p = 2` to all `p`): norms are Mathlib's `ℝ≥0∞`-valued
`eLpNorm` of plain functions. For `u ∈ W^{2,p}(U)` the gradient length is the Library's
`Sobolev.gradNormW1` of the `W^{1,p}` image `WkpU.toLower (Nat.le_succ 1) u` (so it chains with
the Library's Poincaré/Sobolev statements on `gradNormW1`), the Frobenius norm of the weak Hessian is
written out, `|D²u| = (Σᵢⱼ (∂ᵢⱼu)²)^{1/2}` with `∂ᵢⱼu = WkpU.weakDeriv u 2 le_rfl ![i, j]`, and
"`u ∈ W₀^{1,p}(U)`" is `WkpU.toLower (Nat.le_succ 1) u ∈ WkpU0 d 1 p U hU` (the `Lᵖ` analogue of
the Library's `H2H10`). For test functions the partials are classical,
`∂ᵢφ x = fderiv ℝ φ x (Pi.single i 1)`, `∂ᵢⱼφ x = iteratedFDeriv ℝ 2 φ x ![eᵢ, eⱼ]`, and norms
are taken against `volume.restrict U`.
-/

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

/-! ### Gradient interpolation by translates on `ℝᵈ`, `1 ≤ p ≤ ∞`

For `φ ∈ C²(ℝᵈ) ∩ Lᵖ(ℝᵈ)` (no compact support, `p = ∞` included) `‖Dφ‖_p² ≤ 8d² ‖φ‖_p ‖D²φ‖_p`,
and the same inequality on `W^{2,p}(ℝᵈ)`, `1 ≤ p < ∞`; unlike the headlines above, no zero trace
and no `2 ≤ p` are needed, but only the whole space is covered.
Reference: `PDE/Inequalities/GradientInterpolationTranslates.lean`. -/

namespace Library

open MeasureTheory Set Filter
open scoped ENNReal

namespace GradientInterpolationClassical

variable {d : ℕ+} {φ : (Fin d → ℝ) → ℝ}

end GradientInterpolationClassical

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end Library
