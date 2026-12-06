import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FlatChartRegularity

/-! ## L193: Flat-chart `H^{N+2}` regularity with `C^{N+1}` coefficients: Sobolev product rules with finitely smooth multipliers, the derived weak identity -/

/-!
# Flat-chart `H^{N+2}` regularity with `C^{N+1}` coefficients

Finite-order coefficient versions of the `C^∞` flat-chart results of
`Library.Elliptic.FlatChartRegularity`, ported from the PDE reference snapshot
(`PDE/FunctionSpaces/SobolevSpace/{ProductRuleSobolev, ContDiffMultiplierHk,
ContDiffOneProductRuleSingle, DerivedWeakIdentityC1, NormalSecondDerivChartSobolevCk,
DirichletFlatChartHkCk}.lean`):

* the product rule `W^{1,p} × W^{1,q} → W^{1,1}` (`Sobolev.mulClass`,
  `Sobolev.isWeakMultiDerivU_mulClass`) and multiplication by `C^k` functions
  (`Sobolev.contMul_mem_WkpU_of_mem_contDiff`, `Sobolev.isWeakMultiDerivU_contDiff_one_mul`), as
  an element of `W^{k,2}(U)` (`Sobolev.ckMulElem`, `ckMulElem_coe`) with its Leibniz rules
  (`weakDeriv_ckMulElem_ae`, `derivElem_ckMulElem`, `weakDeriv_derivElem_ckMulElem_ae`);
* mollification commutes with weak derivatives
  (`Sobolev.iteratedFDeriv_mollify_eq_mollify_of_isWeakMultiDerivU`);
* `Sobolev.IsLocalDirichletWeakSolutionN.restrict_mem_WkpU_of_contDiff` and
  `Sobolev.IsLocalDirichletWeakSolutionN.restrict_mem_WkpU_of_mem_WkpU0_of_contDiff`: a local
  Dirichlet weak solution in a flat chart with `C^{N+1}` coefficients, `F ∈ H^N`, `G ∈ H^{N+1}`
  is `H^{N+2}` on every open set compactly inside the window.
-/

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ChainRuleLipschitz.lean` (two lemmas) -/

namespace Library

open MeasureTheory ENNReal Filter Topology Metric
open scoped Convolution

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ProductRuleSobolev.lean` -/

namespace Library


open MeasureTheory ENNReal Filter Topology Metric
open scoped Convolution

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ## Packaging: `uv ∈ W^{1,1}(U)` -/

/-- The product `u · v` of `Lᵖ(U)` and `Lᵠ(U)` classes as an `L¹_loc(U)` class.
Reference: `Sobolev.mulClass` (`PDE/FunctionSpaces/SobolevSpace/ProductRuleSobolev.lean`). -/
noncomputable def mulClass (hU : IsOpen U) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {u v : Lp_locU d 1 U} (hu : MemLp (u : (Fin d → ℝ) → ℝ) p (μU d U))
    (hv : MemLp (v : (Fin d → ℝ) → ℝ) q (μU d U)) : Lp_locU d 1 U :=
  Lp_locU.ofLocallyIntegrableOn hU (locallyIntegrableOn_of_memLp hU le_rfl (hv.mul' hu))

/-- The candidate derivative `u ∂ᵢv + v ∂ᵢu` as an `L¹_loc(U)` class.
Reference: `Sobolev.productDerivClass` (`PDE/FunctionSpaces/SobolevSpace/ProductRuleSobolev.lean`). -/
noncomputable def productDerivClass {hU : IsOpen U} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (u : WkpU d 1 p U hU) (v : WkpU d 1 q U hU) (i : Fin d) : Lp_locU d 1 U :=
  mulClass hU (WkpU.memLp u) (WkpU.weakDeriv_memLp v 1 le_rfl (fun _ => i)) +
    mulClass (p := q) (q := p) hU (WkpU.memLp v) (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i))

/-! ## Function-level packaging and real exponents -/

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ContDiffMultiplierHk.lean` -/

namespace Library



noncomputable section

open MeasureTheory Set Bornology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- The partial derivative of a `C¹` function is continuous.
Reference: `Sobolev.continuous_partial_of_contDiff_one` (`PDE/FunctionSpaces/SobolevSpace/ContDiffMultiplierHk.lean`). -/
theorem continuous_partial_of_contDiff_one {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (i : Fin d) : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

end Sobolev

end


end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ContDiffOneProductRuleSingle.lean` -/

namespace Library



open MeasureTheory ENNReal Filter Topology Metric Set Bornology
open scoped Convolution ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev


end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/DerivedWeakIdentityC1.lean` -/

namespace Library



noncomputable section

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

/-! ## The derived data, `C¹` coefficients -/

/-- The derived zero-order datum `F_k = ∂ₖF − Σᵢ (∂ₖcᵢ) ∂ᵢu − (∂ₖe) u` (as an `L¹_loc` class).
Reference: `Sobolev.derivedFC1` (`PDE/FunctionSpaces/SobolevSpace/DerivedWeakIdentityC1.lean`). -/
def derivedFC1 {V : Set (Fin d → ℝ)} (hV : IsOpen V) {c : Fin d → (Fin d → ℝ) → ℝ}
    (hc : ∀ i, ContDiff ℝ 1 (c i)) {e : (Fin d → ℝ) → ℝ} (he : ContDiff ℝ 1 e)
    (F : WkpU d 1 2 V hV) (u : WkpU d 2 2 V hV) (k : Fin d) : Lp_locU d 1 V :=
  WkpU.weakDerivClass F 1 le_rfl (fun _ => k)
    - ∑ i, contMul (U := V) (continuous_partial_of_contDiff_one (hc i) k) (WkpU.partialElem u i).val
    - contMul (U := V) (continuous_partial_of_contDiff_one he k) u.val

/-- The derived first-order datum `G_{k,l} = ∂ₖGₗ − Σᵢ (∂ₖAᵢₗ) ∂ᵢu − (∂ₖbₗ) u`.
Reference: `Sobolev.derivedGC1` (`PDE/FunctionSpaces/SobolevSpace/DerivedWeakIdentityC1.lean`). -/
def derivedGC1 {V : Set (Fin d → ℝ)} (hV : IsOpen V) {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (hA : ∀ i l, ContDiff ℝ 1 (A i l)) {b : Fin d → (Fin d → ℝ) → ℝ} (hb : ∀ i, ContDiff ℝ 1 (b i))
    (G : Fin d → WkpU d 1 2 V hV) (u : WkpU d 2 2 V hV) (k l : Fin d) : Lp_locU d 1 V :=
  WkpU.weakDerivClass (G l) 1 le_rfl (fun _ => k)
    - ∑ i, contMul (U := V) (continuous_partial_of_contDiff_one (hA i l) k) (WkpU.partialElem u i).val
    - contMul (U := V) (continuous_partial_of_contDiff_one (hb l) k) u.val

/-! ## Multiplication by a `C¹` coefficient on a bounded set -/

/-! ## The limit `h → 0` of the paired difference quotients -/


variable {V H W : Set (Fin d → ℝ)} {k : Fin d}

end Sobolev

end


end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/NormalSecondDerivChartSobolevCk.lean` -/

namespace Library



open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev


end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/DirichletFlatChartHkCk.lean` -/

namespace Library



open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

variable {V H W : Set (Fin d → ℝ)}

end Sobolev


end Library

namespace Library

open MeasureTheory Set Bornology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

variable {hU : IsOpen U} (hUb : IsBounded U)

end Sobolev

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}


end Sobolev

end

end Library

/-! ### Bounded `C¹` multipliers on `H¹(U)` as continuous linear maps -/

namespace Library

open MeasureTheory Set Bornology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library
