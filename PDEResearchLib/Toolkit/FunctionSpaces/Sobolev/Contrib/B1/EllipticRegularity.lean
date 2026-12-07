import Mathlib.Algebra.Order.Chebyshev
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Contrib.B1.EllipticForms
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Sort
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Thickening

set_option maxHeartbeats 1600000

namespace GraduateBatchB1
open _root_.Library

/-!
# Elliptic regularity: the `H²` Gårding inequality, principal pairing estimates, global
# `H^{s+2}` regularity and `C^∞(Ω̄)` representatives on smooth domains

Adapted from the reference PDE snapshot:
`PDE/Regularity/Elliptic/DivergenceForm/{H2GardingLaplacianPairing,H2GardingLaplacianPairingLinf,
PrincipalPairingLocalization,PrincipalPairingSmoothDomains,PrincipalPairingContinuousCoefficients}.lean`,
`PDE/Regularity/Elliptic/DirichletDivergenceFormSmoothDomain.lean`,
`PDE/FunctionSpaces/SobolevSpace/{BoundaryCkRepresentative,SmoothCutoffProductHk}.lean`,
`PDE/Regularity/Elliptic/DirichletEigenfunctionSpanBounds.lean`.

Encoding decision (frozen): for `u ∈ H²(U)` the weak derivatives are the functions `D1 u i`,
`D2 u i j`; `opFn a b c u` is `Lu = −Σᵢⱼ(aⁱʲ∂ᵢⱼu + ∂ⱼaⁱʲ∂ᵢu) + Σᵢ bⁱ∂ᵢu + cu` (the divergence form
expanded by the product rule, `aⁱʲ ∈ C¹`).  Regularity statements on smooth domains `Ω ⊆ EN m`
use the coordinate image `toPi m '' Ω`.
Porting note for provers: every sorry-bodied statement tagged `[tbnode: …]` cites the reference
declaration it adapts; that declaration has a complete proof in the cited file of the reference
snapshot (`../archon_harness/reference_data/source/PDE/…`).  Port it, copying the reference proof
and whatever reference dependencies it needs into `Contrib/B1/` under `namespace Library`.
-/

namespace Library
open _root_.Library

/-! ## L9: The `H²` Gårding inequality and the principal pairing estimate -/

section
-- Adapted from reference `PDE/FunctionSpaces/SobolevSpace/GradientInterpolationH2.lean` (selected declarations)
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- `((1 : ℕ+) : ℕ)` is bounded above by `2`. -/
theorem one_le_two_pnat : ((1 : ℕ+) : ℕ) ≤ 2 := by decide

end Sobolev
end

section
-- Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean` (selected declarations)
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Elliptic.H2Garding
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- `∂ᵢu` (the `L²(U)` class of the first weak partial) of `u ∈ H²(U)`, as a function. -/
noncomputable def D1 (u : HkU d 2 U hU) (i : Fin d) : (Fin d → ℝ) → ℝ :=
  WkpU.weakDeriv u 1 Sobolev.one_le_two_pnat (fun _ => i)

/-- `∂ᵢⱼu` (the `L²(U)` class of the second weak partial along `![i, j]`) of `u ∈ H²(U)`. -/
noncomputable def D2 (u : HkU d 2 U hU) (i j : Fin d) : (Fin d → ℝ) → ℝ :=
  WkpU.weakDeriv u 2 le_rfl ![i, j]

/-- `Lu = −Σᵢⱼ (aⁱʲ ∂ᵢⱼu + ∂ⱼaⁱʲ ∂ᵢu) + Σᵢ bⁱ ∂ᵢu + c u` for `u ∈ H²(U)` (the product rule
`(aⁱʲ ∂ᵢu)ₓⱼ = aⁱʲ ∂ᵢⱼu + ∂ⱼaⁱʲ ∂ᵢu` expanded), as a function. -/
noncomputable def opFn (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (b : Fin d → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℝ) → ℝ) (u : HkU d 2 U hU) (x : Fin d → ℝ) : ℝ :=
  -(∑ i, ∑ j, (a i j x * D2 u i j x + fderiv ℝ (a i j) x (Pi.single j 1) * D1 u i x))
    + ∑ i, b i x * D1 u i x + c x * (u : (Fin d → ℝ) → ℝ) x

/-- The second-order part `Σᵢⱼ aⁱʲ ∂ᵢⱼu` of `−Lu`. -/
noncomputable def prinFn (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (u : HkU d 2 U hU)
    (x : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, a i j x * D2 u i j x

end Elliptic.H2Garding
end

section
-- Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairingLinf.lean` (selected declarations)
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Elliptic.H2Garding
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic.H2Garding
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SobolevSpaces.lean`
open MeasureTheory
open ENNReal
open Filter Topology
open NNReal
section Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevSpaces.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma Lp.mem_Lp_locU [Fact (1 ≤ p)]
    (f : Lp ℝ p (μU d U)) :
    (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) ∈ Lp_locU d 1 U :=
  fun C hC hCU => by
    haveI : IsFiniteMeasure (volume.restrict C) :=
      ⟨by simpa using hC.measure_lt_top⟩
    exact (Lp.memLp f).mono_measure
      (Measure.restrict_mono hCU le_rfl) |>.mono_exponent Fact.out

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/LaplacianHessianIdentity.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The multi-index `(i, j)` as a map `Fin 2 → Fin d`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/LaplacianHessianIdentity.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def pair (i j : Fin d) : Fin 2 → Fin d := ![i, j]

/-- The second weak derivative `∂ᵢⱼ u ∈ L²(Ω)` of `u ∈ H²(Ω)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/LaplacianHessianIdentity.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def hess (u : WkpU d 2 2 U hU) (i j : Fin d) : Lp ℝ 2 (μU d U) :=
  WkpU.derivtoLp u 2 le_rfl (pair i j)

end Sobolev
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/GradientInterpolationH2.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The first weak partial `∂ᵢu ∈ L²(U)` of `u ∈ H²(U)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GradientInterpolationH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def grad (u : WkpU d 2 2 U hU) (i : Fin d) : Lp ℝ 2 (μU d U) :=
  WkpU.derivtoLp u 1 one_le_two_pnat (fun _ => i)

/-- **`∂ⱼ(∂ᵢu) = ∂ᵢⱼu` weakly** for `u ∈ H²(U)`: the first weak partial `∂ᵢu ∈ L²(U)` has the
weak `s`-derivative `∂_{i, s 0} u` (`s : Fin 1 → Fin d`).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GradientInterpolationH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isWeakMultiDerivU_grad (u : WkpU d 2 2 U hU) (i : Fin d) (s : Fin 1 → Fin d) :
    IsWeakMultiDerivU U s ⟨grad u i, Lp.mem_Lp_locU _⟩ ⟨hess u i (s 0), Lp.mem_Lp_locU _⟩ := by
  intro ψ hψ
  obtain ⟨_, _, hψs⟩ := id hψ
  set ψj : (Fin d → ℝ) → ℝ := fun x => iteratedFDeriv ℝ 1 ψ x (unitSeq s) with hψj_def
  have hψj : ψj ∈ Cc_inftyU d U := FderivCcinfty s hψ
  have hgrad_ae : ((⟨grad u i, Lp.mem_Lp_locU _⟩ : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] (WkpU.weakDeriv u 1 one_le_two_pnat (fun _ => i) : (Fin d → ℝ) → ℝ) :=
    (WkpU.weakDeriv_memLp u 1 one_le_two_pnat (fun _ => i)).coeFn_toLp
  have hhess_ae : ((⟨hess u i (s 0), Lp.mem_Lp_locU _⟩ : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] (WkpU.weakDeriv u 2 le_rfl (pair i (s 0)) : (Fin d → ℝ) → ℝ) :=
    (WkpU.weakDeriv_memLp u 2 le_rfl (pair i (s 0))).coeFn_toLp
  have h1 := WeakmultiderivU_spec U u.val (fun _ : Fin 1 => i)
    (WkpU.hasWeakDeriv u 1 one_le_two_pnat (fun _ => i)) ψj hψj
  have h2 := WeakmultiderivU_spec U u.val (pair i (s 0)) (WkpU.hasWeakDeriv u 2 le_rfl (pair i (s 0))) ψ hψ
  -- the key pointwise identity `∂ᵢ(∂ⱼψ) = ∂_{ij}ψ`
  have hpt : ∀ x, iteratedFDeriv ℝ 1 ψj x (unitSeq (fun _ : Fin 1 => i)) =
      iteratedFDeriv ℝ 2 ψ x (unitSeq (pair i (s 0))) := by
    intro x
    rw [iteratedFDeriv_succ_apply_right' hψs 1, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
    have hψj' : ψj = fun y => fderiv ℝ ψ y (Pi.single (s 0) 1) := by
      funext y; simp [ψj, iteratedFDeriv_one_apply, unitSeq]
    rw [hψj']
    simp [unitSeq, pair, Fin.init, Fin.last]
  calc ∫ x, ((⟨grad u i, Lp.mem_Lp_locU _⟩ : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x •
          iteratedFDeriv ℝ 1 ψ x (unitSeq s) ∂μU d U
      = ∫ x, ψj x • (WkpU.weakDeriv u 1 one_le_two_pnat (fun _ => i) : (Fin d → ℝ) → ℝ) x
          ∂μU d U := by
        refine integral_congr_ae (hgrad_ae.mono fun x hx => ?_)
        simp only [hx, ψj, smul_eq_mul, mul_comm]
    _ = - ∫ x, (u.val : (Fin d → ℝ) → ℝ) x •
          iteratedFDeriv ℝ 1 ψj x (unitSeq (fun _ : Fin 1 => i)) ∂μU d U := by
        rw [h1]; simp only [WkpU.weakDeriv, pow_one, neg_smul, one_smul, neg_neg]; rfl
    _ = - ∫ x, (u.val : (Fin d → ℝ) → ℝ) x • iteratedFDeriv ℝ 2 ψ x (unitSeq (pair i (s 0)))
          ∂μU d U := by
        congr 1; refine integral_congr_ae (.of_forall fun x => ?_); dsimp only; rw [hpt]
    _ = - ∫ x, ψ x • (WkpU.weakDeriv u 2 le_rfl (pair i (s 0)) : (Fin d → ℝ) → ℝ) x ∂μU d U := by
        rw [h2]; simp only [WkpU.weakDeriv, show ((-1 : ℝ) ^ (2 : ℕ)) = 1 by norm_num, one_smul]
        rfl
    _ = (-1 : ℝ) ^ (1 : ℕ) • ∫ x, ψ x •
          ((⟨hess u i (s 0), Lp.mem_Lp_locU _⟩ : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x ∂μU d U := by
        rw [pow_one, neg_smul, one_smul]
        congr 1
        refine integral_congr_ae (hhess_ae.mono fun x hx => ?_)
        simp only [hx]

/-- The first weak partial `∂ᵢu` of `u ∈ H²(U)`, as an element of `H¹(U)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GradientInterpolationH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def gradElem (u : WkpU d 2 2 U hU) (i : Fin d) : WkpU d 1 2 U hU :=
  ⟨⟨grad u i, Lp.mem_Lp_locU _⟩,
    WkpU.limit_mem (grad u i) (fun n _ s => hess u i (s 0)) (by
      rintro ⟨nv, hpos⟩ hn s ψ hψ
      have h1 : nv = 1 := by
        have h2 : nv ≤ 1 := hn
        omega
      subst h1
      exact isWeakMultiDerivU_grad u i s ψ hψ)⟩

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/LowerOrderInclusion.lean`
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section toLower
variable {k₁ k₂ : ℕ} {p : ℝ≥0∞} (h : k₁ ≤ k₂)

end toLower
section derivElem
variable {k : ℕ} {p : ℝ≥0∞}
end derivElem
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean`
open MeasureTheory
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
/-- `((1 : ℕ+) : ℕ) ≤ 1`, as a term of exactly this type (so that `WkpU.weakDeriv u 1 pnat_one_le_one s`
is type-correct at reducible transparency; `le_rfl` elaborates to the type `↑1 ≤ ↑1`, which
breaks `rw`/`simp` keyed matching in downstream goals).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pnat_one_le_one : ((1 : ℕ+) : ℕ) ≤ 1 := le_rfl

variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The `Lᵖ` class of the weak derivative is a.e. the weak derivative.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.coeFn_derivtoLp (f : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    (WkpU.derivtoLp f n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) :=
  (WkpU.weakDeriv_memLp f n hn s).coeFn_toLp

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.derivtoLp_const_smul (c : ℝ) (f : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k)
    (s : Fin n → Fin d) :
    WkpU.derivtoLp (c • f) n hn s = c • WkpU.derivtoLp f n hn s := by
  apply Lp.ext
  refine (WkpU.coeFn_derivtoLp (c • f) n hn s).trans ?_
  refine (WkpU.weakDeriv_smul c f n hn s).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c (WkpU.derivtoLp f n hn s)).symm
  filter_upwards [WkpU.coeFn_derivtoLp f n hn s] with x hx
  simp only [Pi.smul_apply, hx]

variable [Fact (1 ≤ p)]
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.derivtoLp_add (f g : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU.derivtoLp (f + g) n hn s = WkpU.derivtoLp f n hn s + WkpU.derivtoLp g n hn s := by
  have h := WkpU.derivToLp_sub (f + g) g n hn s
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

/-- `f ↦ Dˢf ∈ Lᵖ(U)` as a linear map.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def WkpU.derivtoLpₗ (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU d k p U hU →ₗ[ℝ] Lp ℝ p (μU d U) where
  toFun f := WkpU.derivtoLp f n hn s
  map_add' f g := WkpU.derivtoLp_add f g n hn s
  map_smul' c f := WkpU.derivtoLp_const_smul c f n hn s

/-- `f ↦ Dˢf ∈ Lᵖ(U)` as a continuous linear map of operator norm `≤ 1`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def WkpU.derivtoLpCLM (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU d k p U hU →L[ℝ] Lp ℝ p (μU d U) :=
  LinearMap.mkContinuous (WkpU.derivtoLpₗ n hn s) 1 fun f => by
    rw [one_mul]; exact WkpU.norm_derivtoLp_le f n hn s

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp] theorem WkpU.derivtoLpCLM_apply (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d)
    (f : WkpU d k p U hU) :
    WkpU.derivtoLpCLM n hn s f = WkpU.derivtoLp f n hn s := rfl

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ZeroTraceGradientH2.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ZeroTraceContinuousRep1D.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev
namespace SobolevOneDim
open Sobolev
variable {a b : ℝ}
end SobolevOneDim
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1U0.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Elliptic.H2Garding
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_coe (u : HkU d 2 U hU) : MemLp (u : (Fin d → ℝ) → ℝ) 2 (μU d U) := WkpU.memLp u

/-- Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_D1 (u : HkU d 2 U hU) (i : Fin d) : MemLp (D1 u i) 2 (μU d U) :=
  WkpU.weakDeriv_memLp u 1 _ _

/-- Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_D2 (u : HkU d 2 U hU) (i j : Fin d) : MemLp (D2 u i j) 2 (μU d U) :=
  WkpU.weakDeriv_memLp u 2 _ _

/-- A continuous function on `ℝᵈ` is bounded on a bounded set `U`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_bound_on_of_continuous (hb : Bornology.IsBounded U) {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ U, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  exact (Real.norm_eq_abs _ ▸ hC x (subset_closure hx)).trans (le_max_left _ _)

/-- A function bounded by `M` on `U` times an `L²(U)` function is in `L²(U)`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_bdd_mul (hU : IsOpen U) {f g : (Fin d → ℝ) → ℝ} {M : ℝ} (hf : Continuous f)
    (hM : ∀ x ∈ U, |f x| ≤ M) (hg : MemLp g 2 (μU d U)) :
    MemLp (fun x => f x * g x) 2 (μU d U) := by
  refine MemLp.of_le (hg.const_mul M) (hf.aestronglyMeasurable.mul hg.1) ?_
  have hae : ∀ᵐ x ∂(μU d U), x ∈ U := ae_restrict_mem hU.measurableSet
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hM x hx).trans (le_abs_self M)) (abs_nonneg _)

/-- A common bound `M` on `U` for `aⁱʲ`, `∂ⱼaⁱʲ`, `bⁱ`, `c` (`aⁱʲ ∈ C¹`, `bⁱ, c` continuous).
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_coeff_bound (hb : Bornology.IsBounded U) {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    {b : Fin d → (Fin d → ℝ) → ℝ} {c : (Fin d → ℝ) → ℝ} (ha : ∀ i j, ContDiff ℝ 1 (a i j))
    (hbc : ∀ i, Continuous (b i)) (hc : Continuous c) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ i j, ∀ x ∈ U, |a i j x| ≤ M) ∧
      (∀ i j, ∀ x ∈ U, |fderiv ℝ (a i j) x (Pi.single j 1)| ≤ M) ∧
      (∀ i, ∀ x ∈ U, |b i x| ≤ M) ∧ (∀ x ∈ U, |c x| ≤ M) := by
  choose Ma hMa using fun i j => exists_bound_on_of_continuous hb (ha i j).continuous
  choose Md hMd using fun i j => exists_bound_on_of_continuous hb
    (((ha i j).continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := Pi.single j 1)))
  choose Mb hMb using fun i => exists_bound_on_of_continuous hb (hbc i)
  obtain ⟨Mc, hMc0, hMc⟩ := exists_bound_on_of_continuous hb hc
  have hMa0 : ∀ i j, 0 ≤ Ma i j := fun i j => (hMa i j).1
  have hMd0 : ∀ i j, 0 ≤ Md i j := fun i j => (hMd i j).1
  have hMb0 : ∀ i, 0 ≤ Mb i := fun i => (hMb i).1
  have hSa : 0 ≤ ∑ i, ∑ j, Ma i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hMa0 i j
  have hSd : 0 ≤ ∑ i, ∑ j, Md i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hMd0 i j
  have hSb : 0 ≤ ∑ i, Mb i := Finset.sum_nonneg fun i _ => hMb0 i
  have hle2 : ∀ (F : Fin d → Fin d → ℝ), (∀ i j, 0 ≤ F i j) → ∀ i j, F i j ≤ ∑ i, ∑ j, F i j := by
    intro F hF i j
    calc F i j ≤ ∑ j, F i j := Finset.single_le_sum (fun j _ => hF i j) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, F i j :=
        Finset.single_le_sum (f := fun i => ∑ j, F i j)
          (fun i _ => Finset.sum_nonneg fun j _ => hF i j) (Finset.mem_univ i)
  refine ⟨∑ i, ∑ j, Ma i j + ∑ i, ∑ j, Md i j + ∑ i, Mb i + Mc, by positivity, ?_, ?_, ?_, ?_⟩
  · intro i j x hx
    exact ((hMa i j).2 x hx).trans (by linarith [hle2 Ma hMa0 i j])
  · intro i j x hx
    exact ((hMd i j).2 x hx).trans (by linarith [hle2 Md hMd0 i j])
  · intro i x hx
    exact ((hMb i).2 x hx).trans
      (by linarith [Finset.single_le_sum (fun i _ => hMb0 i) (Finset.mem_univ i) (f := Mb)])
  · intro x hx
    exact (hMc x hx).trans (by linarith)

/-- The lower-order part `Σᵢⱼ ∂ⱼaⁱʲ ∂ᵢu − Σᵢ bⁱ ∂ᵢu − c u` of `−Lu`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def lowFn (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (b : Fin d → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℝ) → ℝ) (u : HkU d 2 U hU) (x : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, fderiv ℝ (a i j) x (Pi.single j 1) * D1 u i x - ∑ i, b i x * D1 u i x
    - c x * (u : (Fin d → ℝ) → ℝ) x

/-- Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_prinFn {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {M : ℝ} (ha : ∀ i j, Continuous (a i j))
    (hM : ∀ i j, ∀ x ∈ U, |a i j x| ≤ M) (u : HkU d 2 U hU) : MemLp (prinFn a u) 2 (μU d U) := by
  have h := memLp_finsetSum' (μ := μU d U) Finset.univ fun i (_ : i ∈ Finset.univ) =>
    memLp_finsetSum' (μ := μU d U) Finset.univ fun j (_ : j ∈ Finset.univ) =>
      memLp_bdd_mul hU (ha i j) (hM i j) (memLp_D2 u i j)
  convert h using 1
  funext x
  simp [prinFn, Finset.sum_apply]

end Elliptic.H2Garding
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairingLinf.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Elliptic.H2Garding
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}


end Elliptic.H2Garding
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Elliptic.H2Garding
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic.H2Garding
end

section
/-! ## L10: Local principal pairing estimate and global regularity on smooth domains -/

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone

namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic

open Elliptic.H2Garding

variable {d : ℕ+}


end Elliptic.PrincipalPairing
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingQuadraticForm.lean`
open Finset Matrix
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Elliptic.PrincipalPairing
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/BoundedDomainSmoothElements.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/LowerOrderInclusion.lean`
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section toLower
variable {k₁ k₂ : ℕ} {p : ℝ≥0∞} (h : k₁ ≤ k₂)
end toLower
section derivElem
variable {k : ℕ} {p : ℝ≥0∞}
end derivElem
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingSmoothFlat.lean`
open MeasureTheory Set Finset Sobolev
open scoped ContDiff
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
variable {d : ℕ+}
section Identity
variable (B G : Fin d → Fin d → (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℝ)

variable {B G u}
section Smooth
variable (hB : ∀ p r, ContDiff ℝ ∞ (B p r)) (hG : ∀ q s, ContDiff ℝ ∞ (G q s))
  (hu : ContDiff ℝ ∞ u)
include hB hG
omit hB hG
include hu
omit hu
include hB hG hu
end Smooth
section Face
variable (hu : ContDiff ℝ ∞ u) (n : Fin d) (h0 : ∀ z, z n = 0 → u z = 0)
include hu h0
end Face
end Identity
section Support
variable {B G : Fin d → Fin d → (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ}
end Support
section Bounds
variable {B G : Fin d → Fin d → (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ}
end Bounds
section Main
variable {B G : Fin d → Fin d → (Fin d → ℝ) → ℝ}
end Main
end Elliptic.PrincipalPairing
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
namespace OddReflection
variable {d : ℕ+}
variable (n : Fin d)
section Data
variable {S : Set (Fin d → ℝ)} {hS : IsOpen S}
variable {ζ : (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
include hζ hζc
omit hζ hζc
end Data
section Geometry
variable {S V : Set (Fin d → ℝ)} (hS : IsOpen S) (hV : IsOpen V)
  (hSV : S ∩ V = {x | (1 : ℝ) * (x n - 0) < 0} ∩ V)
include hSV
end Geometry
/-- **A flat window**: `V` is a bounded open set on which the bounded open set `S` coincides with the
half-space `{xₙ < 0}`, and `ζ` is a smooth cutoff supported in `V`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
structure FlatWindow (n : Fin d) (S V : Set (Fin d → ℝ)) (ζ : (Fin d → ℝ) → ℝ) : Prop where
  /-- `V` is open. -/
  hV : IsOpen V
  /-- `V` is bounded. -/
  hVb : Bornology.IsBounded V
  /-- `S ∩ V` equals `{x | (1 : ℝ) * (x n - 0) < 0} ∩ V`. -/
  hSV : S ∩ V = {x | (1 : ℝ) * (x n - 0) < 0} ∩ V
  /-- `ζ` is smooth. -/
  hζ : ContDiff ℝ ∞ ζ
  /-- The topological support of `ζ` is contained in `V`. -/
  hζV : tsupport ζ ⊆ V

section IBP
variable {S V : Set (Fin d → ℝ)} {hS : IsOpen S} {ζ : (Fin d → ℝ) → ℝ}
end IBP
section IBP2
variable {S V : Set (Fin d → ℝ)} {hS : IsOpen S} {ζ : (Fin d → ℝ) → ℝ}
end IBP2
section Reflection
variable {S V : Set (Fin d → ℝ)} {hS : IsOpen S} {ζ : (Fin d → ℝ) → ℝ}
variable (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS)
  (hv0 : WkpU.toLower (Nat.le_succ 1) v ∈ WkpU0 d 1 2 S hS)
include W v hv0
end Reflection
end OddReflection
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
namespace C1MeasDiffeo
open _root_.Library.Sobolev.C1MeasDiffeo
variable (D : C1MeasDiffeo d) {U V : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
/-- The Jacobian coefficient `∂ᵢΨⱼ(z) = DΨ(z) eᵢ · eⱼ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def jac (i j : Fin d) (z : Fin d → ℝ) : ℝ := fderiv ℝ D.toFun z (Pi.single i 1) j

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.jac`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.jacFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.jac


variable [Fact (1 ≤ p)]
end C1MeasDiffeo
end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`
open MeasureTheory Set Filter Topology Finset
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
namespace C1MeasDiffeo
open _root_.Library.Sobolev.C1MeasDiffeo
variable {d : ℕ+} (D : C1MeasDiffeo d) {U S : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The data of a smooth measure-preserving diffeomorphism `Ψ` between bounded open sets
`S = Ψ⁻¹(U)` and `U`, with a Jacobian bound `M` on `S`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
structure PullSetting (D : C1MeasDiffeo d) (U S : Set (Fin d → ℝ)) (M : ℝ) : Prop where
  /-- `U` is open. -/
  hU : IsOpen U
  /-- `U` is bounded. -/
  hUb : Bornology.IsBounded U
  /-- `S` is open. -/
  hS : IsOpen S
  /-- `D.toFun ⁻¹' U` equals `S`. -/
  hSeq : D.toFun ⁻¹' U = S
  /-- `S` is bounded. -/
  hSb : Bornology.IsBounded S
  /-- `D.toFun` is smooth. -/
  hD : ContDiff ℝ ∞ D.toFun
  /-- `M` is nonnegative. -/
  hM0 : 0 ≤ M
  /-- For every `z ∈ S`, for every `i j`, the absolute value of `D.jacFromB1 i j z` is bounded
  above by `M`. -/
  hM : ∀ z ∈ S, ∀ i j, |D.jacFromB1 i j z| ≤ M

section H2
variable {M : ℝ} (P : _root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.PullSetting D U S M)
include P
end H2
end C1MeasDiffeo
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingLocalEstimate.lean`
open MeasureTheory Set Filter Topology Finset Matrix Sobolev Sobolev.OddReflection Sobolev.C1MeasDiffeo
open scoped ENNReal ContDiff
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
variable {d : ℕ+}
section Defs
variable {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- `∂ᵢu` as a function.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingLocalEstimate.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def D1U (u : WkpU d 2 2 U hU) (i : Fin d) : (Fin d → ℝ) → ℝ :=
  WkpU.weakDeriv u 1 (by norm_num) (fun _ => i)

/-- `∂ᵢⱼu` (along `![i, j]`) as a function.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingLocalEstimate.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def D2U (u : WkpU d 2 2 U hU) (i j : Fin d) : (Fin d → ℝ) → ℝ :=
  WkpU.weakDeriv u 2 le_rfl ![i, j]

end Defs
section Chart
variable (D : C1MeasDiffeo d)
end Chart
/-- The data of the local estimate: a pull-back setting `P` for the smooth diffeomorphism `Ψ`
(with smooth inverse), a flat window `(n, S, V, ζ)`, and an open set `N ⊆ S ∩ V` on which `ζ = 1`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingLocalEstimate.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
structure LocalData (D : C1MeasDiffeo d) (U S V N : Set (Fin d → ℝ)) (M : ℝ) (n : Fin d)
    (ζ : (Fin d → ℝ) → ℝ) : Prop where
  /-- The Sobolev pullback data for the chart and its Jacobian bound. -/
  P : _root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.PullSetting D U S M
  /-- `D.invFun` is smooth. -/
  hDinv : ContDiff ℝ ∞ D.invFun
  /-- The flat coordinate window with cutoff `ζ`. -/
  W : FlatWindow n S V ζ
  /-- `N` is open. -/
  hN : IsOpen N
  /-- `N` is contained in `S ∩ V`. -/
  hNS : N ⊆ S ∩ V
  /-- The cutoff equals one on `N`. -/
  hζN : EqOn ζ 1 N

section Pointwise
variable {N : Set (Fin d → ℝ)} {ζ : (Fin d → ℝ) → ℝ}
variable {D : C1MeasDiffeo d} {U S V : Set (Fin d → ℝ)} {M : ℝ} {n : Fin d}
end Pointwise
section Transport
variable {D : C1MeasDiffeo d} {U S V N : Set (Fin d → ℝ)} {M : ℝ} {n : Fin d}
  {ζ : (Fin d → ℝ) → ℝ} {hU : IsOpen U}
variable (L : _root_.GraduateBatchB1.Library.Elliptic.PrincipalPairing.LocalData D U S V N M n ζ)
variable (u : WkpU d 2 2 U hU) (hu0 : WkpU.toLower (Nat.le_succ 1) u ∈ WkpU0 d 1 2 U hU)
end Transport
section Reduce
variable {D : C1MeasDiffeo d} {U S V N : Set (Fin d → ℝ)} {M : ℝ} {n : Fin d}
  {ζ : (Fin d → ℝ) → ℝ} {hU : IsOpen U} (L : _root_.GraduateBatchB1.Library.Elliptic.PrincipalPairing.LocalData D U S V N M n ζ)
  {b : Fin d → Fin d → (Fin d → ℝ) → ℝ}
include L
end Reduce
section Pert
variable {D : C1MeasDiffeo d} {U S V N : Set (Fin d → ℝ)} {M : ℝ} {n : Fin d}
  {ζ : (Fin d → ℝ) → ℝ} {hU : IsOpen U} (L : _root_.GraduateBatchB1.Library.Elliptic.PrincipalPairing.LocalData D U S V N M n ζ)
  {b : Fin d → Fin d → (Fin d → ℝ) → ℝ}
include L
end Pert
section Quantities
variable {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- `Σᵢⱼ ‖∂ᵢⱼu‖²`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingLocalEstimate.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def T2 (u : WkpU d 2 2 U hU) : ℝ := ∑ i, ∑ j, ∫ x, D2U u i j x ^ 2 ∂(μU d U)

/-- `Σᵢ ‖∂ᵢu‖²`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingLocalEstimate.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def T1 (u : WkpU d 2 2 U hU) : ℝ := ∑ i, ∫ x, D1U u i x ^ 2 ∂(μU d U)

/-- Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingLocalEstimate.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem T1_nonneg (u : WkpU d 2 2 U hU) : 0 ≤ T1 u :=
  sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _

end Quantities
section TransportNorms
variable {D : C1MeasDiffeo d} {U S V N : Set (Fin d → ℝ)} {M : ℝ} {n : Fin d}
  {ζ : (Fin d → ℝ) → ℝ} {hU : IsOpen U}
variable (L : _root_.GraduateBatchB1.Library.Elliptic.PrincipalPairing.LocalData D U S V N M n ζ)
include L
end TransportNorms
section ZBounds
variable {D : C1MeasDiffeo d} {U S V N : Set (Fin d → ℝ)} {M : ℝ} {n : Fin d}
  {ζ : (Fin d → ℝ) → ℝ} {hU : IsOpen U}
variable {hS : IsOpen S}
variable (L : _root_.GraduateBatchB1.Library.Elliptic.PrincipalPairing.LocalData D U S V N M n ζ) (u : WkpU d 2 2 U hU)
  (hu0 : WkpU.toLower (Nat.le_succ 1) u ∈ WkpU0 d 1 2 U hU)
include L
end ZBounds
section Parity
variable {D : C1MeasDiffeo d} {U S V N : Set (Fin d → ℝ)} {M : ℝ} {n : Fin d}
  {ζ : (Fin d → ℝ) → ℝ} {hU : IsOpen U}
variable (L : _root_.GraduateBatchB1.Library.Elliptic.PrincipalPairing.LocalData D U S V N M n ζ)
include L
variable (u : WkpU d 2 2 U hU) (hu0 : WkpU.toLower (Nat.le_succ 1) u ∈ WkpU0 d 1 2 U hU)
end Parity
section Main
variable {D : C1MeasDiffeo d} {U S V N : Set (Fin d → ℝ)} {M : ℝ} {n : Fin d}
  {ζ : (Fin d → ℝ) → ℝ} {hU : IsOpen U} (L : _root_.GraduateBatchB1.Library.Elliptic.PrincipalPairing.LocalData D U S V N M n ζ)
  {b : Fin d → Fin d → (Fin d → ℝ) → ℝ}
include L
end Main
end Elliptic.PrincipalPairing
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingSmoothDomains.lean`
open MeasureTheory Set Filter Topology Finset Bornology Sobolev Sobolev.ChartFlattening
  GeneralizedDivergenceStandalone Elliptic.H2Garding
open scoped ENNReal ContDiff
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
section Chart
variable {m : ℕ} {Ω : Set (EN m)}
end Chart
section Assembly
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}


end Assembly
end Elliptic.PrincipalPairing
end

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
open Elliptic.H2Garding
variable {d : ℕ+}


end Elliptic.PrincipalPairing
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingQuadraticForm.lean`
open Finset Matrix
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entrywise `ℓ¹` norm `Σ_{p q} |X p q|`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingQuadraticForm.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def absSum (X : Matrix ι ι ℝ) : ℝ := ∑ p, ∑ q, |X p q|

/-- Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingQuadraticForm.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem absSum_nonneg (X : Matrix ι ι ℝ) : 0 ≤ absSum X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

end Elliptic.PrincipalPairing
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/TestFunctionPairingND.lean`
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Background.FunctionalAnalysis.TestFunctionPairingND
open _root_.Library.Background
open _root_.Library.Background.FunctionalAnalysis
open _root_.Library.Background.FunctionalAnalysis.TestFunctionPairingND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The directional derivative of a `C^∞` function is `C^∞`.
Reuse rationale: ported reference infrastructure (`PDE/Background/FunctionalAnalysis/TestFunctionPairingND.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem contDiff_dirDeriv_infty {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ φ x v) :=
  contDiff_infty.mpr fun n => contDiff_dirDeriv (contDiff_infty.mp hφ (n + 1)) v

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
end Background.FunctionalAnalysis.TestFunctionPairingND
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
instance : IsFiniteMeasureOnCompacts (μU d univ) := by
  rw [μU_univ]; infer_instance

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
instance : (μU d univ).IsAddHaarMeasure := by
  rw [μU_univ]; infer_instance

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem contDiff_partialDeriv {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d univ) (i : Fin d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialDeriv i φ) :=
  contDiff_dirDeriv_infty hφ.2.2 _

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem hasCompactSupport_partialDeriv {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d univ)
    (i : Fin d) : HasCompactSupport (partialDeriv i φ) :=
  hasCompactSupport_dirDeriv hφ.1 _

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem partialDeriv_mem_Cc_inftyU {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d univ) (i : Fin d) :
    partialDeriv i φ ∈ Cc_inftyU d univ :=
  ⟨hasCompactSupport_partialDeriv hφ i, subset_univ _, contDiff_partialDeriv hφ i⟩

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_of_mem_Cc_inftyU {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d univ) (p : ℝ≥0∞) :
    MemLp φ p (μU d univ) :=
  hφ.2.2.continuous.memLp_of_hasCompactSupport (μ := μU d univ) hφ.1

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/BoundedDomainSmoothElements.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/TestFunctionsDenseWkp.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric Set
open scoped Convolution
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`
open MeasureTheory ENNReal Filter Topology Set
open scoped ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem refSign_mul_self (i j : Fin d) : refSign i j * refSign i j = 1 := by
  unfold refSign; split_ifs <;> norm_num

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem reflect_apply_self_sub (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    reflect i c x i - c = -(x i - c) := by
  rw [reflect_apply_self]; ring

section ReflectStep
variable {V : Set (Fin d → ℝ)} {i : Fin d} {c σ : ℝ}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem reflect_mem_pos_side_iff (x : Fin d → ℝ) :
    reflect i c x ∈ {x | 0 < σ * (x i - c)} ↔ x ∈ {x | σ * (x i - c) < 0} := by
  simp only [mem_setOf_eq, reflect_apply_self_sub, mul_neg]
  exact neg_pos

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem reflect_mem_neg_side_iff (x : Fin d → ℝ) :
    reflect i c x ∈ {x | σ * (x i - c) < 0} ↔ x ∈ {x | 0 < σ * (x i - c)} := by
  simp only [mem_setOf_eq, reflect_apply_self_sub, mul_neg]
  exact neg_neg_iff_pos

/-- Under the geometric hypothesis, the reflection maps the positive part of `V` into `A`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem preimage_posPart_subset
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' (V ∩ {x | σ * (x i - c) < 0})) :
    reflect i c ⁻¹' (V ∩ {x | 0 < σ * (x i - c)}) ⊆ V ∩ {x | σ * (x i - c) < 0} := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hVR hx
  have : y = x := by
    have := congrArg (reflect i c) hyx
    rwa [reflect_reflect, reflect_reflect] at this
  rw [← this]; exact hy

/-- Change of variables under the reflection.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem setIntegral_comp_reflect (i : Fin d) (c : ℝ) (s : Set (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ) :
    ∫ x in s, F (reflect i c x) = ∫ y in reflect i c ⁻¹' s, F y := by
  have h := (measurePreserving_reflect i c).setIntegral_preimage_emb
    (measurableEmbedding_reflect i c) F (reflect i c ⁻¹' s)
  rwa [preimage_preimage, show (fun x => reflect i c (reflect i c x)) = id from
    funext (reflect_reflect i c), preimage_id] at h

end ReflectStep
/-- The `eLpNorm` of the first weak derivative along `s : Fin 1 → Fin d` is the corresponding
`derivELpNorm` component.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.derivELpNorm_one_eq {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : WkpU d 1 p U hU) (s : Fin 1 → Fin d) :
    WkpU.derivELpNorm f 1 s
      = eLpNorm (WkpU.weakDeriv f 1 le_rfl s : (Fin d → ℝ) → ℝ) p (μU d U) := by
  have := WkpU.eLpNorm_weakDeriv_eq f 1 le_rfl s
  exact this.symm

section Restrict
variable {U' : Set (Fin d → ℝ)}
end Restrict
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ClassicalWeakDerivatives.lean`
open MeasureTheory Set
open scoped ENNReal
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- For `C²` functions the two differentiation orders agree (symmetry of the second derivative).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ClassicalWeakDerivatives.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem iterDerivAlong_rev_two {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (s : Fin 2 → Fin d)
    (x : Fin d → ℝ) : iterDerivAlong φ (s ∘ Fin.rev) x = iterDerivAlong φ s x := by
  have hsym : IsSymmSndFDerivAt ℝ φ x :=
    hφ.contDiffAt.isSymmSndFDerivAt (by simp)
  simp only [iterDerivAlong, iteratedFDeriv_two_apply, unitSeq, Function.comp]
  have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [h0, h1]
  exact hsym _ _

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/IteratedWeakDerivative.lean`
open MeasureTheory
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/GradientInterpolationH2.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- For `u ∈ W^{k,p}(U)` (`k ≥ 1`) with a `C_c^∞(U)` representative `φ`, the first weak partial
`∂ᵢu` is the classical partial `∂ᵢφ` a.e. on `U`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GradientInterpolationH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem weakDeriv_one_ae_eq_classical_of_repr' {k : ℕ} {p : ℝ≥0∞} (hU : IsOpen U)
    {u : WkpU d k p U hU} (hk : ((1 : ℕ+) : ℕ) ≤ k) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hrep : ⇑u =ᵐ[μU d U] φ) (i : Fin d) :
    (WkpU.weakDeriv u 1 hk (fun _ => i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => fderiv ℝ φ x (Pi.single i 1) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (by exact_mod_cast le_top)
  set s : Fin 1 → Fin d := fun _ => i
  have hIs0 := isWeakMultiDerivU_contClass hU hφ1 s
  have hF_eq : ((contClass (U := U) hφ1.continuous : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
      (Fin d → ℝ) → ℝ) =ᵐ[μU d U] (u.val : (Fin d → ℝ) → ℝ) :=
    (contClass_coe _).trans hrep.symm
  have hIs : IsWeakMultiDerivU U s u.val (contClass (U := U) (continuous_derivAlong hφ1 s)) := by
    intro ψ hψ
    rw [← hIs0 ψ hψ]
    exact integral_congr_ae (hF_eq.mono fun x hx => by simp only [hx])
  have huniq := WeakmultiderivU_unique hU s u.val (WkpU.hasWeakDeriv u 1 hk s) _ hIs
  refine huniq.trans ((contClass_coe _).trans (.of_forall fun x => ?_))
  exact derivAlong_eq_partialDeriv φ i x

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/LowerOrderInclusion.lean`
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section toLower
variable {k₁ k₂ : ℕ} {p : ℝ≥0∞} (h : k₁ ≤ k₂)
end toLower
section derivElem
variable {k : ℕ} {p : ℝ≥0∞}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/LowerOrderInclusion.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.weakDeriv_derivElem_ae (u : WkpU d (k + 1) p U hU) (i : Fin d) (n : ℕ+)
    (hn : n ≤ k) (s : Fin n → Fin d) :
    (WkpU.weakDeriv (WkpU.derivElem u i) n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv u ⟨n + 1, Nat.succ_pos n⟩ (Nat.succ_le_succ hn) (Fin.cons i s) :
        (Fin d → ℝ) → ℝ) :=
  WeakmultiderivU_unique hU s (WkpU.derivElem u i).val (WkpU.hasWeakDeriv _ n hn s) _
    (WkpU.isWeakMultiDerivU_weakDerivClass_cons u i (Nat.succ_le_succ hn) s)

end derivElem
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WeakDerivativePermutation.lean`
open MeasureTheory
open scoped ENNReal
namespace MultiIndex
open _root_.Library.MultiIndex
variable {m n : ℕ}
end MultiIndex
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- A smooth function is `C^{n+1}` (in the `↑n + 1` spelling used by the peeling lemmas).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivativePermutation.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem contDiff_succ_of_top {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (n : ℕ) : ContDiff ℝ (n + 1) φ :=
  hφ.of_le (by exact_mod_cast le_top)

/-- A smooth function is `C²`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivativePermutation.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem contDiff_two_of_top {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) : ContDiff ℝ 2 φ :=
  hφ.of_le (WithTop.coe_le_coe.2 le_top)

/-- `∂^{![a,b]} ψ x = ∂_a ∂_b ψ x`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivativePermutation.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem iterDerivAlong_two_eq {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (a b : Fin d) (x : Fin d → ℝ) :
    iterDerivAlong ψ ![a, b] x =
      fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single b 1)) x (Pi.single a 1) := by
  rw [iterDerivAlong_succ_left (contDiff_succ_of_top hψ 1) ![a, b] x]
  have : iterDerivAlong ψ (Fin.tail ![a, b]) = fun y => fderiv ℝ ψ y (Pi.single b 1) := by
    funext y
    rw [iterDerivAlong_one]
    rfl
  rw [this]
  rfl

/-- Symmetry of mixed second derivatives of a smooth function, in the `∂_a ∂_b` form.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivativePermutation.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem fderiv_fderiv_symm {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (a b : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single b 1)) x (Pi.single a 1) =
      fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single a 1)) x (Pi.single b 1) := by
  rw [← iterDerivAlong_two_eq hψ, ← iterDerivAlong_two_eq hψ]
  have h := iterDerivAlong_rev_two (contDiff_two_of_top hψ) ![b, a] x
  have e : (![b, a] : Fin 2 → Fin d) ∘ Fin.rev = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at h
  exact h

section NaturalOrder
open scoped ContDiff
end NaturalOrder
variable {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞}
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/PoincareClosedSubspace.lean`
open MeasureTheory ENNReal Filter Topology
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section Components
variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
/-- `toLp : W^{k,p}(U) → L^p(U)` is `1`-Lipschitz.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PoincareClosedSubspace.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.lipschitzWith_toLp :
    LipschitzWith 1 (WkpU.toLp : WkpU d k p U hU → Lp ℝ p (μU d U)) :=
  LipschitzWith.of_dist_le_mul fun f g => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← WkpU.toLp_sub]
    exact WkpU.norm_toLp_le (f - g)

/-- `toLp : W^{k,p}(U) → L^p(U)` is continuous.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PoincareClosedSubspace.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.continuous_toLp :
    Continuous (WkpU.toLp : WkpU d k p U hU → Lp ℝ p (μU d U)) :=
  WkpU.lipschitzWith_toLp.continuous

/-- `derivtoLp · n hn s : W^{k,p}(U) → L^p(U)` is `1`-Lipschitz.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PoincareClosedSubspace.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.lipschitzWith_derivtoLp (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    LipschitzWith 1 (fun g : WkpU d k p U hU => WkpU.derivtoLp g n hn s) :=
  LipschitzWith.of_dist_le_mul fun f g => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← WkpU.derivToLp_sub]
    exact WkpU.norm_derivtoLp_le (f - g) n hn s

/-- `derivtoLp · n hn s : W^{k,p}(U) → L^p(U)` is continuous.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PoincareClosedSubspace.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.continuous_derivtoLp (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    Continuous (fun g : WkpU d k p U hU => WkpU.derivtoLp g n hn s) :=
  (WkpU.lipschitzWith_derivtoLp n hn s).continuous

end Components
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/GradientInterpolationLp.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Sobolev
open _root_.Library.Sobolev
section Holder
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
/-- Hölder: `f ∈ L^p`, `G ∈ L^q`, `1/p + 1/q = 1` ⇒ `f G ∈ L¹`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GradientInterpolationLp.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integrable_mul_of_memLp {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f G : α → ℝ}
    (hf : MemLp f p μ) (hG : MemLp G q μ) : Integrable (fun x => f x * G x) μ :=
  memLp_one_iff_integrable.mp (MemLp.mul' hG hf)

/-- Hölder: `|∫ f G| ≤ ‖f‖_p ‖G‖_q` for `f ∈ L^p`, `G ∈ L^q`, `1/p + 1/q = 1`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GradientInterpolationLp.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem abs_integral_mul_le_of_memLp {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f G : α → ℝ}
    (hf : MemLp f p μ) (hG : MemLp G q μ) :
    |∫ x, f x * G x ∂μ| ≤ (eLpNorm f p μ).toReal * (eLpNorm G q μ).toReal := by
  have h1 : eLpNorm (fun x => f x * G x) 1 μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f p μ * eLpNorm G q μ :=
    eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm hf.1 hG.1 (fun a b => a * b) 1
      (Filter.Eventually.of_forall fun x => by simp [norm_mul])
  rw [ENNReal.coe_one, one_mul] at h1
  calc |∫ x, f x * G x ∂μ| ≤ ∫ x, ‖f x * G x‖ ∂μ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x => f x * G x) 1 μ).toReal := by
        rw [integral_norm_eq_lintegral_enorm (f := fun x => f x * G x) (hf.1.mul hG.1),
          eLpNorm_one_eq_lintegral_enorm]
    _ ≤ (eLpNorm f p μ * eLpNorm G q μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hG.eLpNorm_ne_top) h1
    _ = _ := ENNReal.toReal_mul

end Holder
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GradientInterpolationLp.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.derivtoLp_coe_ae {k : ℕ} (v : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k)
    (s : Fin n → Fin d) :
    (WkpU.derivtoLp v n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv v n hn s : (Fin d → ℝ) → ℝ) :=
  (WkpU.weakDeriv_memLp v n hn s).coeFn_toLp

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GradientInterpolationLp.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.toLp_coe_ae {k : ℕ} (v : WkpU d k p U hU) :
    (WkpU.toLp v : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] (v : (Fin d → ℝ) → ℝ) :=
  (WkpU.memLp v).coeFn_toLp

section IBP
variable [Fact (1 ≤ p)]
/-- The pairing `f ↦ ∫_U f G` is continuous on `L^p(U)` for `G ∈ L^q(U)`, `1/p + 1/q = 1`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GradientInterpolationLp.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem continuous_integral_mul_Lp {q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {G : (Fin d → ℝ) → ℝ} (hG : MemLp G q (μU d U)) :
    Continuous (fun f : Lp ℝ p (μU d U) => ∫ x, f x * G x ∂μU d U) := by
  refine Metric.continuous_iff.mpr fun f ε hε => ?_
  set K := (eLpNorm G q (μU d U)).toReal with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  refine ⟨ε / (K + 1), by positivity, fun f' hf' => ?_⟩
  rw [dist_eq_norm] at hf' ⊢
  have hint : ∫ x, f' x * G x ∂μU d U - ∫ x, f x * G x ∂μU d U =
      ∫ x, ((f' - f : Lp ℝ p (μU d U)) : (Fin d → ℝ) → ℝ) x * G x ∂μU d U := by
    rw [← integral_sub (integrable_mul_of_memLp (Lp.memLp f') hG)
      (integrable_mul_of_memLp (Lp.memLp f) hG)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f' f] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  rw [Real.norm_eq_abs, hint]
  calc |∫ x, ((f' - f : Lp ℝ p (μU d U)) : (Fin d → ℝ) → ℝ) x * G x ∂μU d U|
      ≤ (eLpNorm ((f' - f : Lp ℝ p (μU d U)) : (Fin d → ℝ) → ℝ) p (μU d U)).toReal * K :=
        abs_integral_mul_le_of_memLp (Lp.memLp _) hG
    _ = ‖f' - f‖ * K := by rw [Lp.norm_def]
    _ ≤ ‖f' - f‖ * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < ε := by rwa [lt_div_iff₀ (by positivity)] at hf'

/-- **Zero-boundary integration by parts in `W₀^{1,p}(U)`**: if `F ∈ L^{q}(U; ℝᵈ)` has the weak
divergence `g ∈ L^{q}(U)` (`Σᵢ ∫_U Fᵢ ∂ᵢφ = −∫_U g φ` for all `φ ∈ C_c^∞(U)`), `1/p + 1/q = 1`,
then `Σᵢ ∫_U ∂ᵢu Fᵢ = −∫_U u g` for every `u ∈ W₀^{1,p}(U)`. No boundary regularity of `U` is
needed: the identity holds for test functions by definition and both sides are continuous in the
`W^{1,p}` norm by Hölder's inequality.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GradientInterpolationLp.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_sum_weakDeriv_mul_eq_neg_of_mem_WkpU0 {q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {u : WkpU d 1 p U hU} (hu : u ∈ WkpU0 d 1 p U hU)
    {F : Fin d → (Fin d → ℝ) → ℝ} (hF : ∀ i, MemLp (F i) q (μU d U))
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g q (μU d U))
    (hdiv : ∀ φ ∈ Cc_inftyU d U,
      ∑ i, ∫ x, F i x * fderiv ℝ φ x (Pi.single i 1) ∂μU d U = - ∫ x, g x * φ x ∂μU d U) :
    ∑ i, ∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x * F i x ∂μU d U =
      - ∫ x, (u : (Fin d → ℝ) → ℝ) x * g x ∂μU d U := by
  -- the identity, in terms of the `L^p` projections
  let S : Set (WkpU d 1 p U hU) := {v |
    ∑ i, ∫ x, (WkpU.derivtoLp v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x * F i x ∂μU d U =
      - ∫ x, (WkpU.toLp v : (Fin d → ℝ) → ℝ) x * g x ∂μU d U}
  have hclosed : IsClosed S := by
    refine isClosed_eq ?_ ?_
    · exact continuous_finsetSum _ fun i _ =>
        (continuous_integral_mul_Lp (hF i)).comp (WkpU.continuous_derivtoLp 1 le_rfl _)
    · exact ((continuous_integral_mul_Lp hg).comp WkpU.continuous_toLp).neg
  have hbase : WkpU0.baseSet d 1 p U hU ⊆ S := by
    rintro v ⟨φ, hφ, hrep⟩
    show ∑ i, ∫ x, (WkpU.derivtoLp v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x * F i x ∂μU d U =
      - ∫ x, (WkpU.toLp v : (Fin d → ℝ) → ℝ) x * g x ∂μU d U
    have h1 : ∀ i, ∫ x, (WkpU.derivtoLp v 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x * F i x
        ∂μU d U = ∫ x, F i x * fderiv ℝ φ x (Pi.single i 1) ∂μU d U := by
      intro i
      refine integral_congr_ae ?_
      filter_upwards [WkpU.derivtoLp_coe_ae v 1 le_rfl (fun _ => i),
        weakDeriv_one_ae_eq_classical_of_repr' hU le_rfl hφ hrep i] with x hx1 hx2
      rw [mul_comm]; congr 1; exact hx1.trans hx2
    have h2 : ∫ x, (WkpU.toLp v : (Fin d → ℝ) → ℝ) x * g x ∂μU d U =
        ∫ x, g x * φ x ∂μU d U := by
      refine integral_congr_ae ?_
      filter_upwards [WkpU.toLp_coe_ae v, hrep] with x hx1 hx2
      rw [mul_comm]; congr 1; exact hx1.trans hx2
    rw [Finset.sum_congr rfl fun i _ => h1 i, h2]
    exact hdiv φ hφ
  have hmem : u ∈ S := closure_minimal hbase hclosed hu
  have h1 : ∀ i, ∫ x, (WkpU.derivtoLp u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x * F i x
      ∂μU d U = ∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x * F i x
      ∂μU d U := fun i =>
    integral_congr_ae ((WkpU.derivtoLp_coe_ae u 1 le_rfl (fun _ => i)).mono fun x hx => by
      dsimp only; exact congrArg (fun t => t * F i x) hx)
  have h2 : ∫ x, (WkpU.toLp u : (Fin d → ℝ) → ℝ) x * g x ∂μU d U =
      ∫ x, (u : (Fin d → ℝ) → ℝ) x * g x ∂μU d U :=
    integral_congr_ae ((WkpU.toLp_coe_ae u).mono fun x hx => by
      dsimp only; exact congrArg (fun t => t * g x) hx)
  have hmem' : ∑ i, ∫ x, (WkpU.derivtoLp u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x * F i x
      ∂μU d U = - ∫ x, (WkpU.toLp u : (Fin d → ℝ) → ℝ) x * g x ∂μU d U := hmem
  exact (Finset.sum_congr rfl fun i _ => (h1 i).symm).trans (hmem'.trans (congrArg Neg.neg h2))

end IBP
section Main
variable [Fact (1 ≤ p)]
end Main
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ZeroExtensionW0.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
section IBP
variable [Fact (1 ≤ p)]
/-- **Integration by parts in `W₀^{1,p}(U)` against whole-space test functions**: for
`u ∈ W₀^{1,p}(U)` and `ψ ∈ C_c^∞(ℝᵈ)` (no support condition relative to `U`),
`∫_U ∂ⱼu ψ = −∫_U u ∂ⱼψ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ZeroExtensionW0.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_weakDeriv_mul_eq_neg_of_mem_WkpU0 {u : WkpU d 1 p U hU}
    (hu : u ∈ WkpU0 d 1 p U hU) {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d univ) (j : Fin d) :
    ∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x * ψ x ∂μU d U
      = - ∫ x, (u : (Fin d → ℝ) → ℝ) x * fderiv ℝ ψ x (Pi.single j 1) ∂μU d U := by
  have hle : μU d U ≤ μU d univ := Measure.restrict_mono (subset_univ U) le_rfl
  have hDψ := fderiv_single_mem_Cc_inftyU hψ j
  let F : Fin d → (Fin d → ℝ) → ℝ := fun i x => if i = j then ψ x else 0
  have hF : ∀ i, MemLp (F i) (ENNReal.conjExponent p) (μU d U) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simpa [F] using (memLp_of_mem_Cc_inftyU hψ (ENNReal.conjExponent p)).mono_measure hle
    · simp [F, hij]
  have hg : MemLp (fun x => fderiv ℝ ψ x (Pi.single j 1)) (ENNReal.conjExponent p) (μU d U) :=
    (memLp_of_mem_Cc_inftyU hDψ (ENNReal.conjExponent p)).mono_measure hle
  have hdiv : ∀ φ ∈ Cc_inftyU d U,
      ∑ i, ∫ x, F i x * fderiv ℝ φ x (Pi.single i 1) ∂μU d U
        = - ∫ x, fderiv ℝ ψ x (Pi.single j 1) * φ x ∂μU d U := by
    intro φ hφ
    rw [Finset.sum_eq_single j]
    · simp only [F, if_true]
      exact integral_mul_fderiv_eq_neg_of_contDiffOn hU
        (hψ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hφ (Pi.single j 1)
    · intro i _ hij
      simp [F, hij]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have key := integral_sum_weakDeriv_mul_eq_neg_of_mem_WkpU0 (q := ENNReal.conjExponent p)
    hu hF hg hdiv
  rw [Finset.sum_eq_single j] at key
  · simpa [F] using key
  · intro i _ hij
    simp [F, hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

end IBP
section ZeroExt
variable [Fact (1 ≤ p)]
end ZeroExt
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/PartialDerivCalculus.lean`
open MeasureTheory Set Finset
open scoped ContDiff Manifold
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
section Calculus
variable {f g : (Fin d → ℝ) → ℝ}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PartialDerivCalculus.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem partialDeriv_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin d)
    (x : Fin d → ℝ) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_add (hf x) (hg x)]
  rfl

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PartialDerivCalculus.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem partialDeriv_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin d)
    (x : Fin d → ℝ) :
    partialDeriv i (fun y => f y * g y) x = partialDeriv i f x * g x + f x * partialDeriv i g x := by
  unfold partialDeriv
  rw [show (fun y => f y * g y) = f * g from rfl, fderiv_mul (hf x) (hg x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PartialDerivCalculus.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem partialDeriv_const_mul (c : ℝ) (hf : Differentiable ℝ f) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  unfold partialDeriv
  rw [fderiv_const_mul (hf x)]
  rfl

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PartialDerivCalculus.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem contDiff_partialDeriv_infty (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (partialDeriv i f) :=
  contDiff_fderiv_single hf i

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PartialDerivCalculus.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem continuous_partialDeriv_infty (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    Continuous (partialDeriv i f) :=
  (contDiff_partialDeriv_infty hf i).continuous

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PartialDerivCalculus.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem hasCompactSupport_partialDeriv' (hf : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (partialDeriv i f) := by
  have := hf.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)
  exact this

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PartialDerivCalculus.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem partialDeriv_eq_zero_of_notMem_tsupport {x : Fin d → ℝ} (hx : x ∉ tsupport f) (i : Fin d) :
    partialDeriv i f x = 0 := by
  unfold partialDeriv
  have : fderiv ℝ f x = 0 := by
    by_contra h
    exact hx (tsupport_fderiv_subset ℝ (subset_tsupport _ h))
  rw [this]
  rfl

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PartialDerivCalculus.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem tsupport_partialDeriv_subset (f : (Fin d → ℝ) → ℝ) (i : Fin d) :
    tsupport (partialDeriv i f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra h
  exact hx (partialDeriv_eq_zero_of_notMem_tsupport h i)

/-- Symmetry of second partial derivatives of a `C^∞` function.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PartialDerivCalculus.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem partialDeriv_partialDeriv_symm (hf : ContDiff ℝ ∞ f) (a b : Fin d) (x : Fin d → ℝ) :
    partialDeriv a (partialDeriv b f) x = partialDeriv b (partialDeriv a f) x :=
  fderiv_fderiv_symm hf a b x

end Calculus

/-- A `C¹` compactly supported function vanishing on `{z n = 0}` satisfies `|Ψ x| ≤ L |x n|`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PartialDerivCalculus.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_abs_le_mul_abs_apply (n : Fin d) {Ψ : (Fin d → ℝ) → ℝ} (hΨ : ContDiff ℝ 1 Ψ)
    (hΨc : HasCompactSupport Ψ) (h0 : ∀ z, z n = 0 → Ψ z = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |Ψ x| ≤ L * |x n| := by
  obtain ⟨L, hL⟩ := (hΨ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hΨc.fderiv (𝕜 := ℝ))
  refine ⟨max L 0, le_max_right _ _, fun x => ?_⟩
  set x₀ : Fin d → ℝ := Function.update x n 0 with hx₀
  have hΨx₀ : Ψ x₀ = 0 := h0 x₀ (by simp [hx₀])
  have hdiff : ∀ y ∈ (univ : Set (Fin d → ℝ)), DifferentiableAt ℝ Ψ y := fun y _ =>
    (hΨ.differentiable one_ne_zero) y
  have hbound : ∀ y ∈ (univ : Set (Fin d → ℝ)), ‖fderiv ℝ Ψ y‖ ≤ max L 0 := fun y _ =>
    (hL y).trans (le_max_left _ _)
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (mem_univ x₀) (mem_univ x)
  have hsub : x - x₀ = Pi.single n (x n) := by
    funext j
    by_cases hj : j = n
    · subst hj; simp [hx₀]
    · simp [hx₀, hj, Function.update_of_ne hj]
  rw [hΨx₀, sub_zero, hsub, Pi.norm_single, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

/-- **Smooth cutoff equal to `1` near a compact set**: for `K` compact inside the open `O` there is
`φ ∈ C_c^∞(O)`, `0 ≤ φ ≤ 1`, with `φ = 1` and `Dφ = 0` on `K`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/PartialDerivCalculus.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_smooth_cutoff_nhds {K O : Set (Fin d → ℝ)} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) :
    ∃ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O ∧
      (∀ x ∈ K, φ x = 1 ∧ fderiv ℝ φ x = 0) ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨L', hL', hLL', hL'O⟩ := exists_compact_between hL hO hLO
  have hdisj : Disjoint (interior L')ᶜ L :=
    Set.disjoint_left.mpr fun x hx hxL => hx (hLL' hxL)
  obtain ⟨f, hf0, hf1, hf01⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, Fin d → ℝ)
      isOpen_interior.isClosed_compl hL.isClosed hdisj
  have hfs : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp f.contMDiff
  refine ⟨f, hfs, ?_, ?_, fun x hx => ⟨hf1 (interior_subset (hKL hx)), ?_⟩, hf01⟩
  · refine HasCompactSupport.intro hL' fun x hx => ?_
    have hmem : x ∈ (interior L')ᶜ := fun hint => hx (interior_subset hint)
    simpa using hf0 hmem
  · refine subset_trans (closure_minimal ?_ hL'.isClosed) hL'O
    intro x hx
    by_contra hxL
    have hmem : x ∈ (interior L')ᶜ := fun hint => hxL (interior_subset hint)
    exact hx (by simpa using hf0 hmem)
  · have hev : (f : (Fin d → ℝ) → ℝ) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_interior.mem_nhds (hKL hx)] with y hy
      exact hf1 (interior_subset hy)
    rw [hev.fderiv_eq, fderiv_fun_const]
    rfl

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`
noncomputable section
namespace GeneralizedDivergenceStandalone
open _root_.Library.GeneralizedDivergenceStandalone
section
variable (m : ℕ)
variable {m}
variable (f : EM m → ℝ) (U : Set (EM m))
variable {f U}
end
section
open MeasureTheory Measure Module Matrix
open scoped RealInnerProductSpace
variable {m : ℕ} (p : EM m) (c : ℝ)
end
section
open MeasureTheory Measure
open scoped ENNReal NNReal
variable {m : ℕ} (f : EM m → ℝ)
variable {f} {U Q : Set (EM m)} {zQ : EM m} {ε : ℝ}
end
section
open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal
variable {m : ℕ}
section Dyadic
variable {U : Set (EM m)} {σ : ℝ}
end Dyadic
end
section
open MeasureTheory Measure Set
variable {m : ℕ}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
variable {m : ℕ}
variable {Ω : Set (EN m)}
namespace CylinderChart
open _root_.Library.GeneralizedDivergenceStandalone.CylinderChart
/-- Reuse rationale: ported reference infrastructure (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma isOpen_U (c : CylinderChart Ω) : IsOpen c.U :=
  c.T.toHomeomorph.isOpen_image.mpr (isOpen_cylinder c.hg.continuous _ _)


end CylinderChart

section NormalTheory
variable (c : CylinderChart Ω) {z : (EM m)}
end NormalTheory
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology Manifold
variable {m : ℕ}
section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
end Generic
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology
variable {m : ℕ}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology Manifold
variable {m : ℕ}
variable {Ω : Set (EN m)}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
variable {m : ℕ}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology
variable {m : ℕ}
variable {Ω : Set (EN m)}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
variable {m : ℕ} {Ω : Set (EN m)}
variable {ν : EN m → EN m}
end
end GeneralizedDivergenceStandalone
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingSmoothFlat.lean`
open MeasureTheory Set Finset Sobolev
open scoped ContDiff
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
variable {d : ℕ+}

section Identity
variable (B G : Fin d → Fin d → (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℝ)

variable {B G u}

section Smooth
variable (hB : ∀ p r, ContDiff ℝ ∞ (B p r)) (hG : ∀ q s, ContDiff ℝ ∞ (G q s))
  (hu : ContDiff ℝ ∞ u)
include hB hG

omit hB hG
include hu

omit hu
include hB hG hu

end Smooth
section Face
variable (hu : ContDiff ℝ ∞ u) (n : Fin d) (h0 : ∀ z, z n = 0 → u z = 0)
include hu h0

end Face

end Identity
section Support
variable {B G : Fin d → Fin d → (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ}

end Support

section Bounds
variable {B G : Fin d → Fin d → (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ}

end Bounds
section Main
variable {B G : Fin d → Fin d → (Fin d → ℝ) → ℝ}

end Main
end Elliptic.PrincipalPairing
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingMollify.lean`
open MeasureTheory Set Filter Topology Finset Sobolev
open scoped ENNReal ContDiff InnerProductSpace
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
variable {d : ℕ+}
section Limits
variable {μ : Measure (Fin d → ℝ)}

end Limits
section Mollify
variable (Z : WkpU d 2 2 (univ : Set (Fin d → ℝ)) isOpen_univ)
/-- The standard mollification `η_k ⋆ Z`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingMollify.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def mollifyZ (k : ℕ) : (Fin d → ℝ) → ℝ :=
  mollify (Mollifier.stdBumpSeq k) univ Z.val.val

end Mollify
end Elliptic.PrincipalPairing
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SmoothApproximationBall.lean`
open MeasureTheory ENNReal Filter Topology Set
open scoped ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U' : Set (Fin d → ℝ)}
/-- Two elements of `W^{k,p}(U)` agreeing a.e. are equal (local copy of the extensionality
principle, avoiding a heavy import).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SmoothApproximationBall.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.ext_ae_of_coeFn {U : Set (Fin d → ℝ)} {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞}
    {f g : WkpU d k p U hU} (h : ⇑f =ᵐ[μU d U] ⇑g) : f = g :=
  Subtype.ext (Subtype.ext (AEEqFun.ext h))

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`
open MeasureTheory ENNReal Filter Topology Set
open scoped ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
/-- The reflected function with a sign `a` on the reflected side (used for the weak derivatives,
`a = refSign i j`).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def reflectExtFunS (i : Fin d) (c σ a : ℝ) (F : (Fin d → ℝ) → ℝ) :
    (Fin d → ℝ) → ℝ :=
  fun x => {x | σ * (x i - c) < 0}.indicator F x
    + {x | 0 < σ * (x i - c)}.indicator (fun y => a * F (reflect i c y)) x

section ReflectElem
variable {V : Set (Fin d → ℝ)} {i : Fin d} {c σ : ℝ}
/-- `Lᵖ` bound for the reflected function: `‖F̃‖_{Lᵖ(V)} ≤ (1 + |a|) ‖F‖_{Lᵖ(V ∩ H)}`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_reflectExtFunS {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' (V ∩ {x | σ * (x i - c) < 0}))
    {F : (Fin d → ℝ) → ℝ} (a : ℝ) (hF : MemLp F p (μU d (V ∩ {x | σ * (x i - c) < 0}))) :
    MemLp (reflectExtFunS i c σ a F) p (μU d V) ∧
    eLpNorm (reflectExtFunS i c σ a F) p (μU d V)
      ≤ (1 + ENNReal.ofReal |a|) * eLpNorm F p (μU d (V ∩ {x | σ * (x i - c) < 0})) := by
  set H : Set (Fin d → ℝ) := {x | σ * (x i - c) < 0} with hH
  set H' : Set (Fin d → ℝ) := {x | 0 < σ * (x i - c)} with hH'
  have hHo : IsOpen H := isOpen_lt (by fun_prop) continuous_const
  have hH'o : IsOpen H' := isOpen_lt continuous_const (by fun_prop)
  have hHm : MeasurableSet H := hHo.measurableSet
  have hH'm : MeasurableSet H' := hH'o.measurableSet
  have hpre : reflect i c ⁻¹' (H' ∩ V) ⊆ V ∩ H := by
    rw [inter_comm]; exact preimage_posPart_subset hVR
  have h1 : MemLp (H.indicator F) p (μU d V) := by
    rw [memLp_indicator_iff_restrict hHm, μU, Measure.restrict_restrict hHm, inter_comm]
    exact hF
  have h2' : MemLp (fun y => a * F (reflect i c y)) p (volume.restrict (H' ∩ V)) := by
    have h3 : MemLp F p (volume.restrict (reflect i c ⁻¹' (H' ∩ V))) :=
      hF.mono_measure (Measure.restrict_mono hpre le_rfl)
    have h4 := h3.comp_measurePreserving (measurePreserving_reflect_restrict i c (H' ∩ V))
    exact h4.const_mul a
  have h2 : MemLp (H'.indicator (fun y => a * F (reflect i c y))) p (μU d V) := by
    rw [memLp_indicator_iff_restrict hH'm, μU, Measure.restrict_restrict hH'm]
    exact h2'
  refine ⟨h1.add h2, ?_⟩
  have e1 : eLpNorm (H.indicator F) p (μU d V) = eLpNorm F p (μU d (V ∩ H)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hHm, μU, Measure.restrict_restrict hHm, inter_comm]
    rfl
  have e2 : eLpNorm (H'.indicator (fun y => a * F (reflect i c y))) p (μU d V)
      ≤ ENNReal.ofReal |a| * eLpNorm F p (μU d (V ∩ H)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hH'm, μU, Measure.restrict_restrict hH'm]
    have e3 : (fun y => a * F (reflect i c y)) = a • (F ∘ reflect i c) := by
      funext y; simp
    have e4 := eLpNorm_const_smul a (F ∘ reflect i c) p (volume.restrict (H' ∩ V))
    have e5 : eLpNorm (F ∘ reflect i c) p (volume.restrict (H' ∩ V))
        = eLpNorm F p (volume.restrict (reflect i c ⁻¹' (H' ∩ V))) :=
      eLpNorm_comp_measurePreserving
        (hF.mono_measure (Measure.restrict_mono hpre le_rfl)).aestronglyMeasurable
        (measurePreserving_reflect_restrict i c (H' ∩ V))
    rw [e3, e4, e5, Real.enorm_eq_ofReal_abs]
    exact mul_le_mul_right (eLpNorm_mono_measure F (Measure.restrict_mono hpre le_rfl)) _
  calc eLpNorm (reflectExtFunS i c σ a F) p (μU d V)
      ≤ eLpNorm (H.indicator F) p (μU d V)
        + eLpNorm (H'.indicator (fun y => a * F (reflect i c y))) p (μU d V) :=
        eLpNorm_add_le h1.aestronglyMeasurable h2.aestronglyMeasurable hp1
    _ ≤ eLpNorm F p (μU d (V ∩ H)) + ENNReal.ofReal |a| * eLpNorm F p (μU d (V ∩ H)) :=
        add_le_add e1.le e2
    _ = (1 + ENNReal.ofReal |a|) * eLpNorm F p (μU d (V ∩ H)) := by ring

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (hV : IsOpen V) (hVb : Bornology.IsBounded V) (i : Fin d) (c σ : ℝ)
  (hσ : σ = 1 ∨ σ = -1) {A : Set (Fin d → ℝ)} (hA : A = V ∩ {x | σ * (x i - c) < 0})
  (hAo : IsOpen A) (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' A)
end ReflectElem
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean`
open MeasureTheory
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
/-- `((2 : ℕ+) : ℕ) ≤ 2`, as a term of exactly this type (see `pnat_one_le_one`).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pnat_two_le_two : ((2 : ℕ+) : ℕ) ≤ 2 := le_rfl

variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable [Fact (1 ≤ p)]
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {k : Fin d}
variable {m : ℕ} {p : ℝ≥0∞}
section SecondOrder
variable {hU : IsOpen U}
/-- `∂ₖ(∂ⱼf) = D^{(j,k)} f` weakly, for `f ∈ W^{2,p}(U)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isWeakMultiDerivU_weakDeriv_weakDeriv (f : WkpU d 2 p U hU) (j k : Fin d) :
    IsWeakMultiDerivU U (fun _ : Fin 1 => k)
      (WeakmultiderivU U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _))
      (WeakmultiderivU U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl ![j, k])) := by
  rw [isWeakMultiDerivU_iff]
  intro ψ hψ
  set χ : (Fin d → ℝ) → ℝ := fun y => fderiv ℝ ψ y (Pi.single k 1) with hχ
  have e0 : ∀ x, iteratedFDeriv ℝ 1 ψ x (unitSeq fun _ : Fin 1 => k) = χ x := by
    intro x; simp [iteratedFDeriv_one_apply, unitSeq, hχ]
  have hχmem : χ ∈ Cc_inftyU d U := by
    have := FderivCcinfty (fun _ : Fin 1 => k) hψ
    have e : (fun x => iteratedFDeriv ℝ 1 ψ x (unitSeq fun _ : Fin 1 => k)) = χ := funext e0
    rwa [e] at this
  have h1 := (isWeakMultiDerivU_iff.mp
    (WeakmultiderivU_spec U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _))) χ hχmem
  have h2 := (isWeakMultiDerivU_iff.mp
    (WeakmultiderivU_spec U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl _))) ψ hψ
  have key : ∀ x, iteratedFDeriv ℝ 2 ψ x (unitSeq ![j, k])
      = iteratedFDeriv ℝ 1 χ x (unitSeq fun _ : Fin 1 => j) := by
    intro x
    rw [iteratedFDeriv_succ_apply_right' hψ.2.2 1 x, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
    simp [unitSeq, Fin.init, hχ]
  set Dj := WeakmultiderivU U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _)
    with hDj
  set Djk := WeakmultiderivU U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl ![j, k]) with hDjk
  simp only [e0]
  have e1 : ∫ x, (Dj : (Fin d → ℝ) → ℝ) x • χ x ∂(μU d U)
      = ∫ x, χ x • (Dj : (Fin d → ℝ) → ℝ) x ∂(μU d U) := by
    congr 1; funext x; simp only [smul_eq_mul]; ring
  rw [e1]
  have h1' : ∫ x, χ x • (Dj : (Fin d → ℝ) → ℝ) x ∂(μU d U)
      = -∫ x, (f : (Fin d → ℝ) → ℝ) x • iteratedFDeriv ℝ 1 χ x (unitSeq fun _ : Fin 1 => j) ∂(μU d U) := by
    rw [h1]; simp
  rw [h1']
  simp only [key] at h2
  rw [h2]
  simp

/-- **Symmetry of mixed second weak derivatives**: `D^{(j,k)} f = D^{(k,j)} f` a.e. for
`f ∈ W^{2,p}(U)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem weakDeriv_two_symm_ae (f : WkpU d 2 p U hU) (j k : Fin d) :
    ((WeakmultiderivU U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl _) : Lp_locU d 1 U) :
      (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
    ((WeakmultiderivU U f.val ![k, j] (WkpU.hasWeakDeriv f 2 le_rfl _) : Lp_locU d 1 U) :
      (Fin d → ℝ) → ℝ) := by
  apply WeakDerivUniqU hU (WeakmultiderivU_spec U f.val ![j, k] _)
  rw [isWeakMultiDerivU_iff]
  intro ψ hψ
  have h := (isWeakMultiDerivU_iff.mp
    (WeakmultiderivU_spec U f.val ![k, j] (WkpU.hasWeakDeriv f 2 le_rfl _))) ψ hψ
  have hψ2 : ContDiff ℝ 2 ψ := hψ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsym : ∀ x, iteratedFDeriv ℝ 2 ψ x (unitSeq ![j, k]) = iteratedFDeriv ℝ 2 ψ x (unitSeq ![k, j]) := by
    intro x
    have hs : IsSymmSndFDerivAt ℝ ψ x := hψ2.contDiffAt.isSymmSndFDerivAt (by simp)
    simp only [iteratedFDeriv_two_apply, unitSeq]
    simp
    exact hs _ _
  simp only [hsym]
  exact h

/-- For `f ∈ W^{2,p}(U)`, the weak partial derivative `∂ⱼf` as an element of `W^{1,p}(U)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def WkpU.partialElem (f : WkpU d 2 p U hU) (j : Fin d) : WkpU d 1 p U hU :=
  ⟨WeakmultiderivU U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _), by
    refine ⟨WkpU.weakDeriv_memLp f 1 (by norm_num) (fun _ => j), fun n hn s => ?_⟩
    have h1 : n = 1 := PNat.eq (le_antisymm hn n.pos)
    subst h1
    set i : Fin ((1 : ℕ+) : ℕ) := ⟨0, (1 : ℕ+).pos⟩ with hi
    have hs : s = fun _ => s i := by
      funext a; congr 1
      exact Fin.ext (by have := a.isLt; have := i.isLt; omega)
    rw [hs]
    have hIs := isWeakMultiDerivU_weakDeriv_weakDeriv f j (s i)
    refine ⟨⟨_, hIs⟩, ?_⟩
    have huniq := WeakmultiderivU_unique hU (fun _ : Fin 1 => s i) _ ⟨_, hIs⟩ _ hIs
    exact (memLp_congr_ae huniq).mpr (WkpU.weakDeriv_memLp f 2 le_rfl ![j, s i])⟩

/-- `∂ₖ(∂ⱼf) = D^{(j,k)} f` a.e.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.weakDeriv_partialElem_ae (f : WkpU d 2 p U hU) (j k : Fin d) :
    (WkpU.weakDeriv (WkpU.partialElem f j) 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      ((WeakmultiderivU U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl _) : Lp_locU d 1 U) :
        (Fin d → ℝ) → ℝ) :=
  WeakmultiderivU_unique hU _ _ (WkpU.hasWeakDeriv (WkpU.partialElem f j) 1 le_rfl _) _
    (isWeakMultiDerivU_weakDeriv_weakDeriv f j k)

end SecondOrder
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WeakDerivZeroBridge.lean`
open MeasureTheory
open scoped ENNReal
variable {d : ℕ+}
/-- The weak-derivative relation is invariant under a.e. modification of the derivative.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WeakDerivZeroBridge.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem IsWeakMultiDerivU.congr_right {n : ℕ} {U : Set (Fin d → ℝ)} {s : Fin n → Fin d}
    {f Df Df' : Lp_locU d 1 U} (h : IsWeakMultiDerivU U s f Df)
    (hDf : (Df : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] (Df' : (Fin d → ℝ) → ℝ)) :
    IsWeakMultiDerivU U s f Df' := by
  intro ψ hψ
  rw [h ψ hψ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hDf] with x hx
  rw [hx]

/-- Compatibility alias for `GraduateBatchB1.Library.IsWeakMultiDerivU.congr_right`. -/
private noncomputable abbrev _root_.Library.IsWeakMultiDerivU.congr_rightFromB1 := @_root_.GraduateBatchB1.Library.IsWeakMultiDerivU.congr_right


namespace Sobolev
open _root_.Library.Sobolev
variable {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
namespace OddReflection
variable {d : ℕ+}
/-- The `L¹_loc(U)` class of an `L²(U)` function.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def L2Class {U : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} (hF : MemLp F 2 (μU d U)) :
    Lp_locU d 1 U :=
  ⟨((hF.toLp F : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) →ₘ[μU d U] ℝ), Lp.mem_Lp_locU (hF.toLp F)⟩

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem L2Class_coe {U : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} (hF : MemLp F 2 (μU d U)) :
    ((L2Class hF : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] F :=
  hF.coeFn_toLp

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem L2Class_memLp {U : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℝ} (hF : MemLp F 2 (μU d U)) :
    MemLp ((L2Class hF : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) 2 (μU d U) :=
  (memLp_congr_ae (L2Class_coe hF)).mpr hF

variable (n : Fin d)
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem reflect_preimage_pos :
    reflect n 0 ⁻¹' {x : Fin d → ℝ | 0 < (1 : ℝ) * (x n - 0)} = {x | (1 : ℝ) * (x n - 0) < 0} := by
  ext x
  exact reflect_mem_pos_side_iff (i := n) (c := 0) (σ := 1) x

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_comp_reflect {F : (Fin d → ℝ) → ℝ} (hF : MemLp F 2 volume) :
    MemLp (fun x => F (reflect n 0 x)) 2 volume :=
  hF.comp_measurePreserving (measurePreserving_reflect n 0)

/-- **Folding**: `∫ (R_a F) ψ = ∫_{xₙ<0} F (ψ + a ψ∘σ)` for the reflected function
`R_a F = 1_H F + 1_{H⁺} a F∘σ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_reflectExtFunS_mul (a : ℝ) {F ψ : (Fin d → ℝ) → ℝ} (hF : MemLp F 2 volume)
    (hψ : MemLp ψ 2 volume) (hψσ : MemLp (fun x => ψ (reflect n 0 x)) 2 volume) :
    ∫ x, reflectExtFunS n 0 1 a F x * ψ x
      = ∫ x in {x | (1 : ℝ) * (x n - 0) < 0}, F x * (ψ x + a * ψ (reflect n 0 x)) := by
  set H : Set (Fin d → ℝ) := {x | (1 : ℝ) * (x n - 0) < 0} with hH
  set H' : Set (Fin d → ℝ) := {x | 0 < (1 : ℝ) * (x n - 0)} with hH'
  have hHm : MeasurableSet H := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hH'm : MeasurableSet H' := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hFσ : MemLp (fun x => F (reflect n 0 x)) 2 volume := memLp_comp_reflect n hF
  have hint1 : Integrable (fun x => F x * ψ x) := hF.integrable_mul hψ
  have hint2 : Integrable (fun x => a * F (reflect n 0 x) * ψ x) := by
    have h := (hFσ.integrable_mul hψ).const_mul a
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]
    ring
  have hint3 : Integrable (fun x => F x * ψ (reflect n 0 x)) := hF.integrable_mul hψσ
  have e1 : (fun x => reflectExtFunS n 0 1 a F x * ψ x)
      = fun x => H.indicator (fun x => F x * ψ x) x
        + H'.indicator (fun x => a * F (reflect n 0 x) * ψ x) x := by
    funext x
    simp only [reflectExtFunS, add_mul, ← indicator_mul_left]
    rfl
  rw [e1, integral_add (hint1.indicator hHm) (hint2.indicator hH'm), integral_indicator hHm,
    integral_indicator hH'm]
  have e2 : ∫ x in H', a * F (reflect n 0 x) * ψ x
      = a * ∫ x in H, F x * ψ (reflect n 0 x) := by
    have e3 : (fun x => a * F (reflect n 0 x) * ψ x)
        = fun x => a * ((fun y => F y * ψ (reflect n 0 y)) (reflect n 0 x)) := by
      funext x
      simp only [reflect_reflect]
      ring
    rw [e3, integral_const_mul, setIntegral_comp_reflect n 0 H' (fun y => F y * ψ (reflect n 0 y)),
      hH', reflect_preimage_pos]
  rw [e2, ← integral_const_mul, ← integral_add hint1.integrableOn (hint3.integrableOn.const_mul a)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show F x * ψ x + a * (F x * ψ (reflect n 0 x)) = F x * (ψ x + a * ψ (reflect n 0 x))
  ring

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem reflect_apply_n (x : Fin d → ℝ) : reflect n 0 x n = -x n := by
  rw [reflect_apply_self]; ring

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_reflectExtFunS_volume (a : ℝ) {F : (Fin d → ℝ) → ℝ} (hF : MemLp F 2 volume) :
    MemLp (reflectExtFunS n 0 1 a F) 2 volume := by
  have hVR : (univ : Set (Fin d → ℝ)) ∩ {x | 0 < (1 : ℝ) * (x n - 0)}
      ⊆ reflect n 0 '' (univ ∩ {x | (1 : ℝ) * (x n - 0) < 0}) := by
    intro x hx
    refine ⟨reflect n 0 x, ⟨mem_univ _, ?_⟩, reflect_reflect n 0 x⟩
    exact (reflect_mem_neg_side_iff (i := n) (c := 0) (σ := 1) x).mpr hx.2
  have h := (memLp_reflectExtFunS (i := n) (c := 0) (σ := 1) (V := univ) (p := 2) (by norm_num)
    hVR a (hF.mono_measure Measure.restrict_le_self)).1
  simpa [μU] using h

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem reflectExtFunS_congr_ae {a : ℝ} {F G : (Fin d → ℝ) → ℝ} (h : F =ᵐ[volume] G) :
    reflectExtFunS n 0 1 a F =ᵐ[volume] reflectExtFunS n 0 1 a G := by
  have hσ : (fun x => F (reflect n 0 x)) =ᵐ[volume] fun x => G (reflect n 0 x) :=
    (measurePreserving_reflect n 0).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [h, hσ] with x hx hσx
  simp only [reflectExtFunS, indicator_apply, hx, hσx]

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem comp_reflect_mem_Cc_infty {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d univ) :
    (fun x => ψ (reflect n 0 x)) ∈ Cc_inftyU d univ := by
  refine ⟨?_, subset_univ _, hψ.2.2.comp (contDiff_reflect n 0)⟩
  refine HasCompactSupport.intro (hψ.1.image (continuous_reflect n 0)) fun x hx => ?_
  have : reflect n 0 x ∉ tsupport ψ := fun h => hx ⟨reflect n 0 x, h, reflect_reflect n 0 x⟩
  exact image_eq_zero_of_notMem_tsupport this

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem add_const_mul_comp_reflect_mem_Cc_infty {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d univ)
    (c : ℝ) : (fun x => ψ x + c * ψ (reflect n 0 x)) ∈ Cc_inftyU d univ :=
  (Cc_inftyU d univ).add_mem hψ ((Cc_inftyU d univ).smul_mem c (comp_reflect_mem_Cc_infty n hψ))

/-- `(∂_rψ)(σ x) = s_r ∂_r(ψ ∘ σ)(x)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem partialDeriv_comp_reflect {ψ : (Fin d → ℝ) → ℝ} (hψ : Differentiable ℝ ψ) (r : Fin d)
    (x : Fin d → ℝ) :
    partialDeriv r ψ (reflect n 0 x) = refSign n r * partialDeriv r (fun y => ψ (reflect n 0 y)) x := by
  unfold partialDeriv
  rw [fderiv_comp_reflect_single hψ n 0 x r, ← mul_assoc, refSign_mul_self, one_mul]

/-- `∂_rψ + a (∂_rψ)∘σ = ∂_r (ψ + a s_r ψ∘σ)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem partialDeriv_add_comp_reflect {ψ : (Fin d → ℝ) → ℝ} (hψ : Differentiable ℝ ψ) (a : ℝ)
    (r : Fin d) (x : Fin d → ℝ) :
    partialDeriv r ψ x + a * partialDeriv r ψ (reflect n 0 x)
      = partialDeriv r (fun y => ψ y + (a * refSign n r) * ψ (reflect n 0 y)) x := by
  have hσ : Differentiable ℝ fun y => ψ (reflect n 0 y) :=
    hψ.comp ((contDiff_reflect n 0 (n := 1)).differentiable one_ne_zero)
  rw [partialDeriv_add hψ (hσ.const_mul _) r x,
    partialDeriv_const_mul (a * refSign n r) hσ r x, partialDeriv_comp_reflect n hψ r x]
  ring

/-- If `∂_q Z = A`, `∂_n Z = B` and `∂_q B = C` weakly, then `∂_n A = C` weakly.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isWeakMultiDerivU_comm {q m : Fin d} {Z A B C : Lp_locU d 1 univ}
    (hA : IsWeakMultiDerivU univ (fun _ : Fin 1 => q) Z A)
    (hB : IsWeakMultiDerivU univ (fun _ : Fin 1 => m) Z B)
    (hC : IsWeakMultiDerivU univ (fun _ : Fin 1 => q) B C) :
    IsWeakMultiDerivU univ (fun _ : Fin 1 => m) A C := by
  rw [isWeakMultiDerivU_fin_one_iff] at hA hB hC ⊢
  intro φ hφ
  have hφq := partialDeriv_mem_Cc_inftyU hφ q
  have hφm := partialDeriv_mem_Cc_inftyU hφ m
  have h1 := hA (partialDeriv m φ) hφm
  have h2 := hB (partialDeriv q φ) hφq
  have h3 := hC φ hφ
  have hsymm : ∀ x, fderiv ℝ (partialDeriv m φ) x (Pi.single q 1)
      = fderiv ℝ (partialDeriv q φ) x (Pi.single m 1) := fun x =>
    partialDeriv_partialDeriv_symm hφ.2.2 q m x
  have e : ∫ x in univ, (Z : (Fin d → ℝ) → ℝ) x * fderiv ℝ (partialDeriv m φ) x (Pi.single q 1)
      = ∫ x in univ, (Z : (Fin d → ℝ) → ℝ) x * fderiv ℝ (partialDeriv q φ) x (Pi.single m 1) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      show (Z : (Fin d → ℝ) → ℝ) x * _ = (Z : (Fin d → ℝ) → ℝ) x * _
      rw [hsymm x])
  have h1' : ∫ x in univ, (A : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single m 1)
      = -∫ x in univ, (Z : (Fin d → ℝ) → ℝ) x * fderiv ℝ (partialDeriv m φ) x (Pi.single q 1) := by
    have h1'' : ∫ x in univ, (A : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single m 1)
        = ∫ x in univ, (A : (Fin d → ℝ) → ℝ) x * partialDeriv m φ x := rfl
    rw [h1'']
    linarith [h1]
  have h3' : ∫ x in univ, (B : (Fin d → ℝ) → ℝ) x * partialDeriv q φ x
      = -∫ x in univ, (C : (Fin d → ℝ) → ℝ) x * φ x := h3
  rw [h1', e, h2, h3']
  ring

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_mul_of_bound {μ : Measure (Fin d → ℝ)} {φ g : (Fin d → ℝ) → ℝ} {M : ℝ}
    (hφ : Continuous φ) (hM : ∀ x, |φ x| ≤ M) (hg : MemLp g 2 μ) :
    MemLp (fun x => φ x * g x) 2 μ := by
  refine MemLp.of_le (hg.const_mul M) (hφ.aestronglyMeasurable.mul hg.1) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hM x).trans (le_abs_self M)) (abs_nonneg _)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_contDiff_mul_of_hasCompactSupport {μ : Measure (Fin d → ℝ)} {φ g : (Fin d → ℝ) → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hg : MemLp g 2 μ) :
    MemLp (fun x => φ x * g x) 2 μ := by
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hφc
  exact memLp_mul_of_bound hφ (fun x => by simpa [Real.norm_eq_abs] using hM x) hg

section Data
variable {S : Set (Fin d → ℝ)} {hS : IsOpen S}
/-- `∂_q v` as a function.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def dv (v : WkpU d 2 2 S hS) (q : Fin d) : (Fin d → ℝ) → ℝ :=
  WkpU.weakDeriv v 1 (by norm_num) (fun _ => q)

/-- `∂_q ∂_r v` (along `![q, r]`) as a function.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def ddv (v : WkpU d 2 2 S hS) (q r : Fin d) : (Fin d → ℝ) → ℝ :=
  WkpU.weakDeriv v 2 le_rfl ![q, r]

/-- `g₀ = ζ v`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def g₀ (ζ : (Fin d → ℝ) → ℝ) (v : WkpU d 2 2 S hS) (z : Fin d → ℝ) : ℝ :=
  ζ z * (v : (Fin d → ℝ) → ℝ) z

/-- `g₁ q = ζ ∂_q v + ∂_qζ v = ∂_q(ζ v)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def g₁ (ζ : (Fin d → ℝ) → ℝ) (v : WkpU d 2 2 S hS) (q : Fin d) (z : Fin d → ℝ) : ℝ :=
  ζ z * dv v q z + partialDeriv q ζ z * (v : (Fin d → ℝ) → ℝ) z

/-- `g₂ q r = ∂_r (g₁ q) = ζ ∂_{qr} v + ∂_rζ ∂_q v + ∂_qζ ∂_r v + ∂_r∂_qζ v`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def g₂ (ζ : (Fin d → ℝ) → ℝ) (v : WkpU d 2 2 S hS) (q r : Fin d) (z : Fin d → ℝ) : ℝ :=
  ζ z * ddv v q r z + partialDeriv r ζ z * dv v q z + partialDeriv q ζ z * dv v r z
    + partialDeriv r (partialDeriv q ζ) z * (v : (Fin d → ℝ) → ℝ) z

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_dv (v : WkpU d 2 2 S hS) (q : Fin d) : MemLp (dv v q) 2 (μU d S) :=
  WkpU.weakDeriv_memLp v 1 _ _

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_ddv (v : WkpU d 2 2 S hS) (q r : Fin d) : MemLp (ddv v q r) 2 (μU d S) :=
  WkpU.weakDeriv_memLp v 2 _ _

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem dv_eq_toLower (v : WkpU d 2 2 S hS) (q : Fin d) :
    (WkpU.weakDeriv (WkpU.toLower (Nat.le_succ 1) v) 1 le_rfl (fun _ => q) : (Fin d → ℝ) → ℝ)
      = dv v q := rfl

/-- `∂_q ∂_r v = ∂_r ∂_q v` a.e.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem ddv_symm_ae (v : WkpU d 2 2 S hS) (q r : Fin d) : ddv v q r =ᵐ[μU d S] ddv v r q :=
  weakDeriv_two_symm_ae v q r

variable {ζ : (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
include hζ hζc
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_g₀ (v : WkpU d 2 2 S hS) : MemLp (g₀ ζ v) 2 (μU d S) :=
  memLp_contDiff_mul_of_hasCompactSupport hζ.continuous hζc (WkpU.memLp v)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_g₁ (v : WkpU d 2 2 S hS) (q : Fin d) : MemLp (g₁ ζ v q) 2 (μU d S) :=
  (memLp_contDiff_mul_of_hasCompactSupport hζ.continuous hζc (memLp_dv v q)).add
    (memLp_contDiff_mul_of_hasCompactSupport (continuous_partialDeriv_infty hζ q)
      (hasCompactSupport_partialDeriv' hζc q) (WkpU.memLp v))

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_g₂ (v : WkpU d 2 2 S hS) (q r : Fin d) : MemLp (g₂ ζ v q r) 2 (μU d S) :=
  (((memLp_contDiff_mul_of_hasCompactSupport hζ.continuous hζc (memLp_ddv v q r)).add
    (memLp_contDiff_mul_of_hasCompactSupport (continuous_partialDeriv_infty hζ r)
      (hasCompactSupport_partialDeriv' hζc r) (memLp_dv v q))).add
    (memLp_contDiff_mul_of_hasCompactSupport (continuous_partialDeriv_infty hζ q)
      (hasCompactSupport_partialDeriv' hζc q) (memLp_dv v r))).add
    (memLp_contDiff_mul_of_hasCompactSupport
      (continuous_partialDeriv_infty (contDiff_partialDeriv_infty hζ q) r)
      (hasCompactSupport_partialDeriv' (hasCompactSupport_partialDeriv' hζc q) r) (WkpU.memLp v))

omit hζ hζc
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem g₀_eq_zero_of_notMem_tsupport (v : WkpU d 2 2 S hS) {x : Fin d → ℝ} (hx : x ∉ tsupport ζ) :
    g₀ ζ v x = 0 := by
  unfold g₀; rw [image_eq_zero_of_notMem_tsupport hx]; ring

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem g₁_eq_zero_of_notMem_tsupport (v : WkpU d 2 2 S hS) (q : Fin d) {x : Fin d → ℝ}
    (hx : x ∉ tsupport ζ) : g₁ ζ v q x = 0 := by
  unfold g₁
  rw [image_eq_zero_of_notMem_tsupport hx, partialDeriv_eq_zero_of_notMem_tsupport hx]; ring

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem g₂_eq_zero_of_notMem_tsupport (v : WkpU d 2 2 S hS) (q r : Fin d) {x : Fin d → ℝ}
    (hx : x ∉ tsupport ζ) : g₂ ζ v q r x = 0 := by
  have hx' : x ∉ tsupport (partialDeriv q ζ) := fun h => hx (tsupport_partialDeriv_subset ζ q h)
  unfold g₂
  rw [image_eq_zero_of_notMem_tsupport hx, partialDeriv_eq_zero_of_notMem_tsupport hx,
    partialDeriv_eq_zero_of_notMem_tsupport hx, partialDeriv_eq_zero_of_notMem_tsupport hx']
  ring

end Data
section Geometry
variable {S V : Set (Fin d → ℝ)} (hS : IsOpen S) (hV : IsOpen V)
  (hSV : S ∩ V = {x | (1 : ℝ) * (x n - 0) < 0} ∩ V)
include hSV
/-- Points of `S` outside the half-space lie outside `V`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem notMem_V_of_mem_S_notMem_H {x : Fin d → ℝ} (hxS : x ∈ S)
    (hxH : x ∉ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}) : x ∉ V := by
  intro hxV
  have : x ∈ S ∩ V := ⟨hxS, hxV⟩
  rw [hSV] at this
  exact hxH this.1

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem inter_subset_S : V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0} ⊆ S := by
  intro x hx
  have : x ∈ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0} ∩ V := ⟨hx.2, hx.1⟩
  rw [← hSV] at this
  exact this.1

/-- A function on `S` vanishing off `tsupport ζ ⊆ V` vanishes at points of `S` outside the
half-space.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem eq_zero_of_mem_S_notMem_H {ζ : (Fin d → ℝ) → ℝ} (hζV : tsupport ζ ⊆ V)
    {f : (Fin d → ℝ) → ℝ} (hf : ∀ x, x ∉ tsupport ζ → f x = 0) {x : Fin d → ℝ} (hxS : x ∈ S)
    (hxH : x ∉ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}) : f x = 0 :=
  hf x fun h => notMem_V_of_mem_S_notMem_H n hSV hxS hxH (hζV h)

omit hSV in
/-- **Transfer**: `∫_H 1_S f χ = ∫_S f χ` for `f` vanishing on `S ∖ H`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem setIntegral_indicator_mul_eq (hSm : MeasurableSet S) {f χ : (Fin d → ℝ) → ℝ}
    (hf : ∀ x ∈ S, x ∉ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0} → f x = 0) :
    ∫ x in {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}, S.indicator f x * χ x
      = ∫ x, f x * χ x ∂(μU d S) := by
  have e1 : (fun x => S.indicator f x * χ x) = S.indicator (fun x => f x * χ x) := by
    funext x; rw [← indicator_mul_left]
  rw [e1, setIntegral_indicator hSm]
  have hsub : {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0} ∩ S ⊆ S := inter_subset_right
  have h := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
    (f := fun x => f x * χ x) hSm hsub fun x hx => by
      rw [hf x hx.1 fun h => hx.2 ⟨h, hx.1⟩]; ring
  rw [← h]
  rfl

end Geometry
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem FlatWindow.hζc {S V : Set (Fin d → ℝ)} {ζ : (Fin d → ℝ) → ℝ} (W : FlatWindow n S V ζ) :
    HasCompactSupport ζ :=
  W.hVb.isCompact_closure.of_isClosed_subset (isClosed_tsupport ζ) (W.hζV.trans subset_closure)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem FlatWindow.inter_subset_S' {S V : Set (Fin d → ℝ)} {ζ : (Fin d → ℝ) → ℝ}
    (W : FlatWindow n S V ζ) : V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0} ⊆ S :=
  inter_subset_S n W.hSV

section IBP
variable {S V : Set (Fin d → ℝ)} {hS : IsOpen S} {ζ : (Fin d → ℝ) → ℝ}
/-- **First-order integration by parts on `S`**: `∫_S ζ v ∂_qχ = −∫_S (ζ ∂_q v + ∂_qζ v) χ` for
`χ ∈ C_c^∞(ℝᵈ)` (zero trace of `v`).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_g₀_mul_partialDeriv (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS)
    (hv0 : WkpU.toLower (Nat.le_succ 1) v ∈ WkpU0 d 1 2 S hS) {χ : (Fin d → ℝ) → ℝ}
    (hχ : χ ∈ Cc_inftyU d univ) (q : Fin d) :
    ∫ x, g₀ ζ v x * partialDeriv q χ x ∂(μU d S) = -∫ x, g₁ ζ v q x * χ x ∂(μU d S) := by
  have hζ := W.hζ
  have hζc : HasCompactSupport ζ := W.hζc
  have hζχ : (fun x => ζ x * χ x) ∈ Cc_inftyU d univ :=
    ⟨hζc.mul_right, subset_univ _, hζ.mul hχ.2.2⟩
  have hibp := integral_weakDeriv_mul_eq_neg_of_mem_WkpU0 hv0 hζχ q
  rw [dv_eq_toLower] at hibp
  have hχd : Differentiable ℝ χ := hχ.2.2.differentiable (by simp)
  have hζd : Differentiable ℝ ζ := hζ.differentiable (by simp)
  have hprod : ∀ x, fderiv ℝ (fun x => ζ x * χ x) x (Pi.single q 1)
      = partialDeriv q ζ x * χ x + ζ x * partialDeriv q χ x := fun x =>
    partialDeriv_mul hζd hχd q x
  simp only [hprod] at hibp
  have hχ2 : MemLp χ 2 (μU d S) :=
    (hχ.2.2.continuous.memLp_of_hasCompactSupport (μ := volume) hχ.1).mono_measure
      Measure.restrict_le_self
  have hχq2 : MemLp (partialDeriv q χ) 2 (μU d S) :=
    ((continuous_partialDeriv_infty hχ.2.2 q).memLp_of_hasCompactSupport (μ := volume)
      (hasCompactSupport_partialDeriv' hχ.1 q)).mono_measure Measure.restrict_le_self
  have hv2 : MemLp (v : (Fin d → ℝ) → ℝ) 2 (μU d S) := WkpU.memLp v
  have hζχ2 : MemLp (fun x => ζ x * χ x) 2 (μU d S) :=
    memLp_contDiff_mul_of_hasCompactSupport hζ.continuous hζc hχ2
  have hζqχ2 : MemLp (fun x => partialDeriv q ζ x * χ x) 2 (μU d S) :=
    memLp_contDiff_mul_of_hasCompactSupport (continuous_partialDeriv_infty hζ q)
      (hasCompactSupport_partialDeriv' hζc q) hχ2
  have hζχq2 : MemLp (fun x => ζ x * partialDeriv q χ x) 2 (μU d S) :=
    memLp_contDiff_mul_of_hasCompactSupport hζ.continuous hζc hχq2
  have hI1 : Integrable (fun x => (v : (Fin d → ℝ) → ℝ) x * (partialDeriv q ζ x * χ x)) (μU d S) :=
    hv2.integrable_mul hζqχ2
  have hI2 : Integrable (fun x => (v : (Fin d → ℝ) → ℝ) x * (ζ x * partialDeriv q χ x)) (μU d S) :=
    hv2.integrable_mul hζχq2
  have hI3 : Integrable (fun x => dv v q x * (ζ x * χ x)) (μU d S) :=
    (memLp_dv v q).integrable_mul hζχ2
  have e1 : ∫ x, (WkpU.toLower (Nat.le_succ 1) v : (Fin d → ℝ) → ℝ) x
      * (partialDeriv q ζ x * χ x + ζ x * partialDeriv q χ x) ∂μU d S
      = (∫ x, (v : (Fin d → ℝ) → ℝ) x * (partialDeriv q ζ x * χ x) ∂μU d S)
        + ∫ x, (v : (Fin d → ℝ) → ℝ) x * (ζ x * partialDeriv q χ x) ∂μU d S := by
    rw [← integral_add hI1 hI2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (v : (Fin d → ℝ) → ℝ) x * _ = _
    ring
  rw [e1] at hibp
  have e2 : ∫ x, g₀ ζ v x * partialDeriv q χ x ∂(μU d S)
      = ∫ x, (v : (Fin d → ℝ) → ℝ) x * (ζ x * partialDeriv q χ x) ∂μU d S :=
    integral_congr_ae (Eventually.of_forall fun x => by unfold g₀; ring)
  have e3 : ∫ x, g₁ ζ v q x * χ x ∂(μU d S)
      = (∫ x, dv v q x * (ζ x * χ x) ∂μU d S)
        + ∫ x, (v : (Fin d → ℝ) → ℝ) x * (partialDeriv q ζ x * χ x) ∂μU d S := by
    rw [← integral_add hI3 hI1]
    refine integral_congr_ae (Eventually.of_forall fun x => by unfold g₁; ring)
  rw [e2, e3]
  linarith [hibp]

/-- The weak derivative of `g₁ q = ζ ∂_q v + ∂_qζ v` on `S` is `g₂ q r`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_g₁_mul_partialDeriv_test (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS)
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d S) (q r : Fin d) :
    ∫ x in S, g₁ ζ v q x * partialDeriv r φ x = -∫ x in S, g₂ ζ v q r x * φ x := by
  have hζ := W.hζ
  have hζc : HasCompactSupport ζ := W.hζc
  have hζq : ContDiff ℝ ∞ (partialDeriv q ζ) := contDiff_partialDeriv_infty hζ q
  -- product rule for `ζ ∂_q v`
  have hA := isWeakMultiDerivU_smooth_mul hS r
    (WeakmultiderivU_spec S (WkpU.partialElem v q).val (fun _ : Fin 1 => r)
      (WkpU.hasWeakDeriv (WkpU.partialElem v q) 1 le_rfl _)) hζ
  -- product rule for `∂_qζ v`
  have hB := isWeakMultiDerivU_smooth_mul hS r
    (WeakmultiderivU_spec S (WkpU.toLower (Nat.le_succ 1) v).val (fun _ : Fin 1 => r)
      (WkpU.hasWeakDeriv (WkpU.toLower (Nat.le_succ 1) v) 1 le_rfl _)) hζq
  rw [isWeakMultiDerivU_fin_one_iff] at hA hB
  have hA' := hA φ hφ
  have hB' := hB φ hφ
  -- a.e. identifications of the classes
  have cA : ((contMul (U := S) hζ.continuous (WkpU.partialElem v q).val : (Fin d → ℝ) →ₘ[μU d S] ℝ) :
      (Fin d → ℝ) → ℝ) =ᵐ[volume.restrict S] fun x => ζ x * dv v q x := contMul_coe _ _
  have cA' : ((contMul (U := S) hζ.continuous
      (WeakmultiderivU S (WkpU.partialElem v q).val (fun _ : Fin 1 => r)
        (WkpU.hasWeakDeriv (WkpU.partialElem v q) 1 le_rfl _)) +
      contMul (U := S) (continuous_partial hζ r) (WkpU.partialElem v q).val :
        (Fin d → ℝ) →ₘ[μU d S] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[volume.restrict S] fun x => ζ x * ddv v q r x + partialDeriv r ζ x * dv v q x := by
    have h1 := contMul_coe (U := S) hζ.continuous
      (WeakmultiderivU S (WkpU.partialElem v q).val (fun _ : Fin 1 => r)
        (WkpU.hasWeakDeriv (WkpU.partialElem v q) 1 le_rfl _))
    have h2 := contMul_coe (U := S) (continuous_partial hζ r) (WkpU.partialElem v q).val
    have h3 := WkpU.weakDeriv_partialElem_ae v q r
    filter_upwards [AEEqFun.coeFn_add (contMul (U := S) hζ.continuous
      (WeakmultiderivU S (WkpU.partialElem v q).val (fun _ : Fin 1 => r)
        (WkpU.hasWeakDeriv (WkpU.partialElem v q) 1 le_rfl _)) : (Fin d → ℝ) →ₘ[μU d S] ℝ)
      (contMul (U := S) (continuous_partial hζ r) (WkpU.partialElem v q).val :
        (Fin d → ℝ) →ₘ[μU d S] ℝ), h1, h2, h3] with x hx h1x h2x h3x
    rw [hx, Pi.add_apply, h1x, h2x]
    have h3x' : ((WeakmultiderivU S (WkpU.partialElem v q).val (fun _ : Fin 1 => r)
        (WkpU.hasWeakDeriv (WkpU.partialElem v q) 1 le_rfl _) : Lp_locU d 1 S) :
        (Fin d → ℝ) → ℝ) x = ddv v q r x := h3x
    rw [h3x']
    rfl
  have cB : ((contMul (U := S) hζq.continuous (WkpU.toLower (Nat.le_succ 1) v).val :
      (Fin d → ℝ) →ₘ[μU d S] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[volume.restrict S] fun x => partialDeriv q ζ x * (v : (Fin d → ℝ) → ℝ) x := contMul_coe _ _
  have cB' : ((contMul (U := S) hζq.continuous
      (WeakmultiderivU S (WkpU.toLower (Nat.le_succ 1) v).val (fun _ : Fin 1 => r)
        (WkpU.hasWeakDeriv (WkpU.toLower (Nat.le_succ 1) v) 1 le_rfl _)) +
      contMul (U := S) (continuous_partial hζq r) (WkpU.toLower (Nat.le_succ 1) v).val :
        (Fin d → ℝ) →ₘ[μU d S] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[volume.restrict S] fun x => partialDeriv q ζ x * dv v r x
        + partialDeriv r (partialDeriv q ζ) x * (v : (Fin d → ℝ) → ℝ) x := by
    have h1 := contMul_coe (U := S) hζq.continuous
      (WeakmultiderivU S (WkpU.toLower (Nat.le_succ 1) v).val (fun _ : Fin 1 => r)
        (WkpU.hasWeakDeriv (WkpU.toLower (Nat.le_succ 1) v) 1 le_rfl _))
    have h2 := contMul_coe (U := S) (continuous_partial hζq r) (WkpU.toLower (Nat.le_succ 1) v).val
    filter_upwards [AEEqFun.coeFn_add (contMul (U := S) hζq.continuous
      (WeakmultiderivU S (WkpU.toLower (Nat.le_succ 1) v).val (fun _ : Fin 1 => r)
        (WkpU.hasWeakDeriv (WkpU.toLower (Nat.le_succ 1) v) 1 le_rfl _)) :
        (Fin d → ℝ) →ₘ[μU d S] ℝ)
      (contMul (U := S) (continuous_partial hζq r) (WkpU.toLower (Nat.le_succ 1) v).val :
        (Fin d → ℝ) →ₘ[μU d S] ℝ), h1, h2] with x hx h1x h2x
    rw [hx, Pi.add_apply, h1x, h2x]
    rfl
  -- rewrite the four integrals
  have hA'' : ∫ x in S, ζ x * dv v q x * partialDeriv r φ x
      = -∫ x in S, (ζ x * ddv v q r x + partialDeriv r ζ x * dv v q x) * φ x := by
    have e1 : ∫ x in S, ((contMul (U := S) hζ.continuous (WkpU.partialElem v q).val :
        (Fin d → ℝ) →ₘ[μU d S] ℝ) : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single r 1)
        = ∫ x in S, ζ x * dv v q x * partialDeriv r φ x :=
      integral_congr_ae (cA.mono fun x hx => by beta_reduce; rw [hx]; rfl)
    have e2 : ∫ x in S, ((contMul (U := S) hζ.continuous
        (WeakmultiderivU S (WkpU.partialElem v q).val (fun _ : Fin 1 => r)
          (WkpU.hasWeakDeriv (WkpU.partialElem v q) 1 le_rfl _)) +
        contMul (U := S) (continuous_partial hζ r) (WkpU.partialElem v q).val :
          (Fin d → ℝ) →ₘ[μU d S] ℝ) : (Fin d → ℝ) → ℝ) x * φ x
        = ∫ x in S, (ζ x * ddv v q r x + partialDeriv r ζ x * dv v q x) * φ x :=
      integral_congr_ae (cA'.mono fun x hx => by beta_reduce; rw [hx])
    rw [← e1, ← e2]
    exact hA'
  have hB'' : ∫ x in S, partialDeriv q ζ x * (v : (Fin d → ℝ) → ℝ) x * partialDeriv r φ x
      = -∫ x in S, (partialDeriv q ζ x * dv v r x
          + partialDeriv r (partialDeriv q ζ) x * (v : (Fin d → ℝ) → ℝ) x) * φ x := by
    have e1 : ∫ x in S, ((contMul (U := S) hζq.continuous (WkpU.toLower (Nat.le_succ 1) v).val :
        (Fin d → ℝ) →ₘ[μU d S] ℝ) : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single r 1)
        = ∫ x in S, partialDeriv q ζ x * (v : (Fin d → ℝ) → ℝ) x * partialDeriv r φ x :=
      integral_congr_ae (cB.mono fun x hx => by beta_reduce; rw [hx]; rfl)
    have e2 : ∫ x in S, ((contMul (U := S) hζq.continuous
        (WeakmultiderivU S (WkpU.toLower (Nat.le_succ 1) v).val (fun _ : Fin 1 => r)
          (WkpU.hasWeakDeriv (WkpU.toLower (Nat.le_succ 1) v) 1 le_rfl _)) +
        contMul (U := S) (continuous_partial hζq r) (WkpU.toLower (Nat.le_succ 1) v).val :
          (Fin d → ℝ) →ₘ[μU d S] ℝ) : (Fin d → ℝ) → ℝ) x * φ x
        = ∫ x in S, (partialDeriv q ζ x * dv v r x
            + partialDeriv r (partialDeriv q ζ) x * (v : (Fin d → ℝ) → ℝ) x) * φ x :=
      integral_congr_ae (cB'.mono fun x hx => by beta_reduce; rw [hx])
    rw [← e1, ← e2]
    exact hB'
  -- integrability
  have hφ2 : MemLp φ 2 (volume.restrict S) :=
    (hφ.2.2.continuous.memLp_of_hasCompactSupport (μ := volume) hφ.1).mono_measure
      Measure.restrict_le_self
  have hφr2 : MemLp (partialDeriv r φ) 2 (volume.restrict S) :=
    ((continuous_partialDeriv_infty hφ.2.2 r).memLp_of_hasCompactSupport (μ := volume)
      (hasCompactSupport_partialDeriv' hφ.1 r)).mono_measure Measure.restrict_le_self
  have hI1 : Integrable (fun x => ζ x * dv v q x * partialDeriv r φ x) (volume.restrict S) :=
    (memLp_contDiff_mul_of_hasCompactSupport hζ.continuous hζc (memLp_dv v q)).integrable_mul hφr2
  have hI2 : Integrable (fun x => partialDeriv q ζ x * (v : (Fin d → ℝ) → ℝ) x * partialDeriv r φ x)
      (volume.restrict S) :=
    (memLp_contDiff_mul_of_hasCompactSupport hζq.continuous
      (hasCompactSupport_partialDeriv' hζc q) (WkpU.memLp v)).integrable_mul hφr2
  have hI3 : Integrable (fun x => (ζ x * ddv v q r x + partialDeriv r ζ x * dv v q x) * φ x)
      (volume.restrict S) :=
    ((memLp_contDiff_mul_of_hasCompactSupport hζ.continuous hζc (memLp_ddv v q r)).add
      (memLp_contDiff_mul_of_hasCompactSupport (continuous_partialDeriv_infty hζ r)
        (hasCompactSupport_partialDeriv' hζc r) (memLp_dv v q))).integrable_mul hφ2
  have hI4 : Integrable (fun x => (partialDeriv q ζ x * dv v r x
      + partialDeriv r (partialDeriv q ζ) x * (v : (Fin d → ℝ) → ℝ) x) * φ x) (volume.restrict S) :=
    ((memLp_contDiff_mul_of_hasCompactSupport hζq.continuous
        (hasCompactSupport_partialDeriv' hζc q) (memLp_dv v r)).add
      (memLp_contDiff_mul_of_hasCompactSupport (continuous_partialDeriv_infty hζq r)
        (hasCompactSupport_partialDeriv' (hasCompactSupport_partialDeriv' hζc q) r)
        (WkpU.memLp v))).integrable_mul hφ2
  have e1 : ∫ x in S, g₁ ζ v q x * partialDeriv r φ x
      = (∫ x in S, ζ x * dv v q x * partialDeriv r φ x)
        + ∫ x in S, partialDeriv q ζ x * (v : (Fin d → ℝ) → ℝ) x * partialDeriv r φ x := by
    rw [← integral_add hI1 hI2]
    exact integral_congr_ae (Eventually.of_forall fun x => by unfold g₁; ring)
  have e2 : ∫ x in S, g₂ ζ v q r x * φ x
      = (∫ x in S, (ζ x * ddv v q r x + partialDeriv r ζ x * dv v q x) * φ x)
        + ∫ x in S, (partialDeriv q ζ x * dv v r x
            + partialDeriv r (partialDeriv q ζ) x * (v : (Fin d → ℝ) → ℝ) x) * φ x := by
    rw [← integral_add hI3 hI4]
    exact integral_congr_ae (Eventually.of_forall fun x => by unfold g₂; ring)
  rw [e1, e2, hA'', hB'']
  ring

end IBP
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem reflect_eq_self_of_apply_eq_zero {x : Fin d → ℝ} (hx : x n = 0) : reflect n 0 x = x := by
  funext j
  by_cases hj : j = n
  · subst hj; rw [reflect_apply_n, hx]; ring
  · exact reflect_apply_of_ne n 0 x hj

section IBP2
variable {S V : Set (Fin d → ℝ)} {hS : IsOpen S} {ζ : (Fin d → ℝ) → ℝ}
/-- **Second-order integration by parts on `S`** for `χ ∈ C_c^∞(ℝᵈ)`: in a tangential direction, or
in the normal direction when `χ` vanishes on the face, `∫_S g₁ ∂_rχ = −∫_S g₂ χ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_g₁_mul_partialDeriv (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS)
    {χ : (Fin d → ℝ) → ℝ} (hχ : χ ∈ Cc_inftyU d univ) (q r : Fin d)
    (hqr : r ≠ n ∨ ∀ x, x n = 0 → χ x = 0) :
    ∫ x, g₁ ζ v q x * partialDeriv r χ x ∂(μU d S) = -∫ x, g₂ ζ v q r x * χ x ∂(μU d S) := by
  have hζ := W.hζ
  have hζV := W.hζV
  have hSV := W.hSV
  have hζc : HasCompactSupport ζ := W.hζc
  obtain ⟨ζ', hζ's, hζ'c, hζ'V, hζ'1, hζ'01⟩ := exists_smooth_cutoff_nhds hζc W.hV hζV
  have hA : V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0} ⊆ S := W.inter_subset_S'
  have hfin : IsFiniteMeasure (volume.restrict (V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0})) :=
    isFiniteMeasure_restrict.mpr
      (((measure_mono inter_subset_left).trans_lt W.hVb.measure_lt_top).ne)
  have hf : IntegrableOn (g₁ ζ v q) (V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}) :=
    ((memLp_g₁ hζ hζc v q).mono_measure (Measure.restrict_mono hA le_rfl)).integrable one_le_two
  have hg : IntegrableOn (g₂ ζ v q r) (V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}) :=
    ((memLp_g₂ hζ hζc v q r).mono_measure (Measure.restrict_mono hA le_rfl)).integrable one_le_two
  -- the weak derivative relation on the window
  have hw : ∀ φ ∈ Cc_inftyU d (V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}),
      ∫ x in V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}, g₁ ζ v q x * fderiv ℝ φ x (Pi.single r 1)
        = -∫ x in V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}, g₂ ζ v q r x * φ x := by
    intro φ hφ
    have hφS : φ ∈ Cc_inftyU d S := ⟨hφ.1, hφ.2.1.trans hA, hφ.2.2⟩
    have h := integral_g₁_mul_partialDeriv_test n W v hφS q r
    have e1 : ∫ x in V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0},
        g₁ ζ v q x * fderiv ℝ φ x (Pi.single r 1) = ∫ x in S, g₁ ζ v q x * partialDeriv r φ x := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS.measurableSet hA
        fun x hx => ?_).symm
      have hx' : x ∉ tsupport φ := fun h => hx.2 (hφ.2.1 h)
      show g₁ ζ v q x * partialDeriv r φ x = 0
      rw [partialDeriv_eq_zero_of_notMem_tsupport hx' r]; ring
    have e2 : ∫ x in V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}, g₂ ζ v q r x * φ x
        = ∫ x in S, g₂ ζ v q r x * φ x := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS.measurableSet hA
        fun x hx => ?_).symm
      have hx' : x ∉ tsupport φ := fun h => hx.2 (hφ.2.1 h)
      rw [image_eq_zero_of_notMem_tsupport hx']; ring
    rw [e1, e2]
    exact h
  -- the test function `ζ' χ`
  have hΨs : ContDiff ℝ ∞ fun x => ζ' x * χ x := hζ's.mul hχ.2.2
  have hΨc : HasCompactSupport fun x => ζ' x * χ x := hζ'c.mul_right
  have hΨA : tsupport (fun x => ζ' x * χ x) ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0} ⊆ V :=
    fun x hx => hζ'V ((tsupport_mul_subset_left (f := ζ') (g := χ)) hx.1)
  have hodd : r = n → ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |ζ' x * χ x| ≤ L * |x n - 0| := by
    intro hr
    rcases hqr with h | h0
    · exact absurd hr h
    · obtain ⟨L, hL0, hL⟩ :=
        exists_abs_le_mul_abs_apply n (hχ.2.2.of_le (by exact_mod_cast le_top)) hχ.1 h0
      refine ⟨L, hL0, fun x => ?_⟩
      rw [abs_mul, sub_zero]
      have h1 : |ζ' x| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hζ'01 x).1, (hζ'01 x).2]
      calc |ζ' x| * |χ x| ≤ 1 * |χ x| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |χ x| := one_mul _
        _ ≤ L * |x n| := hL x
  have key := integral_mul_fderiv_eq_neg_of_side W.hV n 0 1 (Or.inl rfl) hf hg r hw hΨs hΨc hΨA hodd
  -- `ζ' χ` behaves like `χ` on the support of `ζ`
  have hζ'd : Differentiable ℝ ζ' := hζ's.differentiable (by simp)
  have hχd : Differentiable ℝ χ := hχ.2.2.differentiable (by simp)
  have e1 : ∀ x, g₁ ζ v q x * fderiv ℝ (fun x => ζ' x * χ x) x (Pi.single r 1)
      = g₁ ζ v q x * partialDeriv r χ x := by
    intro x
    by_cases hx : x ∈ tsupport ζ
    · obtain ⟨h1, h2⟩ := hζ'1 x hx
      have : fderiv ℝ (fun x => ζ' x * χ x) x (Pi.single r 1) = partialDeriv r χ x := by
        have := partialDeriv_mul hζ'd hχd r x
        unfold partialDeriv at this ⊢
        rw [this, h2, h1]
        simp
      rw [this]
    · rw [g₁_eq_zero_of_notMem_tsupport v q hx]; ring
  have e2 : ∀ x, g₂ ζ v q r x * (ζ' x * χ x) = g₂ ζ v q r x * χ x := by
    intro x
    by_cases hx : x ∈ tsupport ζ
    · rw [(hζ'1 x hx).1, one_mul]
    · rw [g₂_eq_zero_of_notMem_tsupport v q r hx]; ring
  rw [integral_congr_ae (Eventually.of_forall e1), integral_congr_ae (Eventually.of_forall e2)] at key
  -- from the window to `S`
  have hg₁0 : ∀ x ∈ S \ (V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}), g₁ ζ v q x = 0 := by
    intro x hx
    refine g₁_eq_zero_of_notMem_tsupport v q fun h => ?_
    have hxV : x ∈ V := hζV h
    have : x ∈ S ∩ V := ⟨hx.1, hxV⟩
    rw [hSV] at this
    exact hx.2 ⟨hxV, this.1⟩
  have hg₂0 : ∀ x ∈ S \ (V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}), g₂ ζ v q r x = 0 := by
    intro x hx
    refine g₂_eq_zero_of_notMem_tsupport v q r fun h => ?_
    have hxV : x ∈ V := hζV h
    have : x ∈ S ∩ V := ⟨hx.1, hxV⟩
    rw [hSV] at this
    exact hx.2 ⟨hxV, this.1⟩
  have e3 : ∫ x, g₁ ζ v q x * partialDeriv r χ x ∂(μU d S)
      = ∫ x in V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}, g₁ ζ v q x * partialDeriv r χ x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS.measurableSet hA
      fun x hx => by rw [hg₁0 x hx]; ring
  have e4 : ∫ x, g₂ ζ v q r x * χ x ∂(μU d S)
      = ∫ x in V ∩ {x : Fin d → ℝ | (1 : ℝ) * (x n - 0) < 0}, g₂ ζ v q r x * χ x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS.measurableSet hA
      fun x hx => by rw [hg₂0 x hx]; ring
  rw [e3, e4]
  exact key

end IBP2
section Reflection
variable {S V : Set (Fin d → ℝ)} {hS : IsOpen S} {ζ : (Fin d → ℝ) → ℝ}
/-- The odd reflection `Z = R_{−1}(1_S ζ v)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def Zfun (ζ : (Fin d → ℝ) → ℝ) (v : WkpU d 2 2 S hS) : (Fin d → ℝ) → ℝ :=
  reflectExtFunS n 0 1 (-1) (S.indicator (g₀ ζ v))

/-- The first derivatives `Z_q = R_{−s_q}(1_S g₁ q)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def Z₁ (ζ : (Fin d → ℝ) → ℝ) (v : WkpU d 2 2 S hS) (q : Fin d) : (Fin d → ℝ) → ℝ :=
  reflectExtFunS n 0 1 ((-1) * refSign n q) (S.indicator (g₁ ζ v q))

/-- The second derivatives `Z_{qr} = R_{−s_q s_r}(1_S g₂ q r)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def Z₂ (ζ : (Fin d → ℝ) → ℝ) (v : WkpU d 2 2 S hS) (q r : Fin d) :
    (Fin d → ℝ) → ℝ :=
  reflectExtFunS n 0 1 ((-1) * refSign n q * refSign n r) (S.indicator (g₂ ζ v q r))

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_indicator_of_memLp (hS : IsOpen S) {g : (Fin d → ℝ) → ℝ} (hg : MemLp g 2 (μU d S)) :
    MemLp (S.indicator g) 2 volume :=
  (memLp_indicator_iff_restrict hS.measurableSet).mpr hg

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_Zfun (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS) : MemLp (Zfun n ζ v) 2 volume :=
  memLp_reflectExtFunS_volume n _ (memLp_indicator_of_memLp hS (memLp_g₀ W.hζ W.hζc v))

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_Z₁ (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS) (q : Fin d) :
    MemLp (Z₁ n ζ v q) 2 volume :=
  memLp_reflectExtFunS_volume n _ (memLp_indicator_of_memLp hS (memLp_g₁ W.hζ W.hζc v q))

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_Z₂ (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS) (q r : Fin d) :
    MemLp (Z₂ n ζ v q r) 2 volume :=
  memLp_reflectExtFunS_volume n _ (memLp_indicator_of_memLp hS (memLp_g₂ W.hζ W.hζc v q r))

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_test {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d univ) : MemLp ψ 2 volume :=
  hψ.2.2.continuous.memLp_of_hasCompactSupport hψ.1

/-- `∫ Z ∂_qψ = −∫ Z_q ψ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_Zfun_mul_partialDeriv (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS)
    (hv0 : WkpU.toLower (Nat.le_succ 1) v ∈ WkpU0 d 1 2 S hS) {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ψ ∈ Cc_inftyU d univ) (q : Fin d) :
    ∫ x, Zfun n ζ v x * partialDeriv q ψ x = -∫ x, Z₁ n ζ v q x * ψ x := by
  have hζ := W.hζ
  have hζV := W.hζV
  have hSV := W.hSV
  have hζc : HasCompactSupport ζ := W.hζc
  have hψd : Differentiable ℝ ψ := hψ.2.2.differentiable (by simp)
  have hψq : partialDeriv q ψ ∈ Cc_inftyU d univ := partialDeriv_mem_Cc_inftyU hψ q
  set χ : (Fin d → ℝ) → ℝ := fun y => ψ y + ((-1) * refSign n q) * ψ (reflect n 0 y) with hχ
  have hχmem : χ ∈ Cc_inftyU d univ := add_const_mul_comp_reflect_mem_Cc_infty n hψ _
  have h1 := integral_reflectExtFunS_mul n (-1) (memLp_indicator_of_memLp hS (memLp_g₀ hζ hζc v))
    (memLp_test hψq) (memLp_test (comp_reflect_mem_Cc_infty n hψq))
  have e1 : ∀ x, partialDeriv q ψ x + (-1) * partialDeriv q ψ (reflect n 0 x) = partialDeriv q χ x :=
    fun x => partialDeriv_add_comp_reflect n hψd (-1) q x
  simp only [e1] at h1
  have h2 := setIntegral_indicator_mul_eq n hS.measurableSet (f := g₀ ζ v) (χ := partialDeriv q χ)
    fun x hxS hxH => eq_zero_of_mem_S_notMem_H n hSV hζV
      (fun x hx => g₀_eq_zero_of_notMem_tsupport v hx) hxS hxH
  have h3 := integral_g₀_mul_partialDeriv n W v hv0 hχmem q
  have h4 := setIntegral_indicator_mul_eq n hS.measurableSet (f := g₁ ζ v q) (χ := χ)
    fun x hxS hxH => eq_zero_of_mem_S_notMem_H n hSV hζV
      (fun x hx => g₁_eq_zero_of_notMem_tsupport v q hx) hxS hxH
  have h5 := integral_reflectExtFunS_mul n ((-1) * refSign n q)
    (memLp_indicator_of_memLp hS (memLp_g₁ hζ hζc v q)) (memLp_test hψ)
    (memLp_test (comp_reflect_mem_Cc_infty n hψ))
  unfold Zfun Z₁
  rw [h1, h2, h3, ← h4, h5]

/-- `∫ Z_q ∂_rψ = −∫ Z_{qr} ψ` when `r` is tangential or `q = n`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_Z₁_mul_partialDeriv (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d univ) (q r : Fin d) (hqr : r ≠ n ∨ q = n) :
    ∫ x, Z₁ n ζ v q x * partialDeriv r ψ x = -∫ x, Z₂ n ζ v q r x * ψ x := by
  have hζ := W.hζ
  have hζV := W.hζV
  have hSV := W.hSV
  have hζc : HasCompactSupport ζ := W.hζc
  have hψd : Differentiable ℝ ψ := hψ.2.2.differentiable (by simp)
  have hψr : partialDeriv r ψ ∈ Cc_inftyU d univ := partialDeriv_mem_Cc_inftyU hψ r
  set χ : (Fin d → ℝ) → ℝ :=
    fun y => ψ y + ((-1) * refSign n q * refSign n r) * ψ (reflect n 0 y) with hχ
  have hχmem : χ ∈ Cc_inftyU d univ := add_const_mul_comp_reflect_mem_Cc_infty n hψ _
  have h1 := integral_reflectExtFunS_mul n ((-1) * refSign n q)
    (memLp_indicator_of_memLp hS (memLp_g₁ hζ hζc v q))
    (memLp_test hψr) (memLp_test (comp_reflect_mem_Cc_infty n hψr))
  have e1 : ∀ x, partialDeriv r ψ x + ((-1) * refSign n q) * partialDeriv r ψ (reflect n 0 x)
      = partialDeriv r χ x :=
    fun x => partialDeriv_add_comp_reflect n hψd ((-1) * refSign n q) r x
  simp only [e1] at h1
  have h2 := setIntegral_indicator_mul_eq n hS.measurableSet (f := g₁ ζ v q) (χ := partialDeriv r χ)
    fun x hxS hxH => eq_zero_of_mem_S_notMem_H n hSV hζV
      (fun x hx => g₁_eq_zero_of_notMem_tsupport v q hx) hxS hxH
  have hqr' : r ≠ n ∨ ∀ x, x n = 0 → χ x = 0 := by
    rcases hqr with h | h
    · exact Or.inl h
    · by_cases hr : r = n
      · right
        intro x hx
        simp only [hχ, h, hr, refSign_self, reflect_eq_self_of_apply_eq_zero n hx]
        ring
      · exact Or.inl hr
  have h3 := integral_g₁_mul_partialDeriv n W v hχmem q r hqr'
  have h4 := setIntegral_indicator_mul_eq n hS.measurableSet (f := g₂ ζ v q r) (χ := χ)
    fun x hxS hxH => eq_zero_of_mem_S_notMem_H n hSV hζV
      (fun x hx => g₂_eq_zero_of_notMem_tsupport v q r hx) hxS hxH
  have h5 := integral_reflectExtFunS_mul n ((-1) * refSign n q * refSign n r)
    (memLp_indicator_of_memLp hS (memLp_g₂ hζ hζc v q r)) (memLp_test hψ)
    (memLp_test (comp_reflect_mem_Cc_infty n hψ))
  unfold Z₁ Z₂
  rw [h1, h2, h3, ← h4, h5]

/-- `Z_{nq} = Z_{qn}` a.e.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem Z₂_symm_ae (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS) (q : Fin d) :
    Z₂ n ζ v n q =ᵐ[volume] Z₂ n ζ v q n := by
  unfold Z₂
  have hcoef : (-1 : ℝ) * refSign n n * refSign n q = (-1) * refSign n q * refSign n n := by ring
  rw [hcoef]
  refine reflectExtFunS_congr_ae n ?_
  have hsymm : ∀ x, partialDeriv q (partialDeriv n ζ) x = partialDeriv n (partialDeriv q ζ) x :=
    fun x => partialDeriv_partialDeriv_symm W.hζ q n x
  have hdd := ddv_symm_ae v n q
  have hae : g₂ ζ v n q =ᵐ[μU d S] g₂ ζ v q n := by
    filter_upwards [hdd] with x hx
    unfold g₂
    rw [hx, hsymm x]
    ring
  exact ae_volume_of_ae_muU_univ (indicator_ae_eq_of_ae_eq_muU hS hae)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_Zfun_univ (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS) :
    MemLp (Zfun n ζ v) 2 (μU d univ) := by
  rw [μU_univ]; exact memLp_Zfun n W v

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_Z₁_univ (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS) (q : Fin d) :
    MemLp (Z₁ n ζ v q) 2 (μU d univ) := by
  rw [μU_univ]; exact memLp_Z₁ n W v q

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_Z₂_univ (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS) (q r : Fin d) :
    MemLp (Z₂ n ζ v q r) 2 (μU d univ) := by
  rw [μU_univ]; exact memLp_Z₂ n W v q r

/-- Converting an integral identity for the functions into `IsWeakMultiDerivU` for the classes.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isWeakMultiDerivU_of_integral {F G : (Fin d → ℝ) → ℝ} (hF : MemLp F 2 (μU d univ))
    (hG : MemLp G 2 (μU d univ)) (i : Fin d)
    (h : ∀ ψ ∈ Cc_inftyU d univ, ∫ x, F x * partialDeriv i ψ x = -∫ x, G x * ψ x) :
    IsWeakMultiDerivU univ (fun _ : Fin 1 => i) (L2Class hF) (L2Class hG) := by
  rw [isWeakMultiDerivU_fin_one_iff]
  intro φ hφ
  have hF' : ((L2Class hF : Lp_locU d 1 univ) : (Fin d → ℝ) → ℝ) =ᵐ[volume] F :=
    ae_volume_of_ae_muU_univ (L2Class_coe hF)
  have hG' : ((L2Class hG : Lp_locU d 1 univ) : (Fin d → ℝ) → ℝ) =ᵐ[volume] G :=
    ae_volume_of_ae_muU_univ (L2Class_coe hG)
  rw [setIntegral_univ, setIntegral_univ]
  have e1 : ∫ x, ((L2Class hF : Lp_locU d 1 univ) : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single i 1)
      = ∫ x, F x * partialDeriv i φ x :=
    integral_congr_ae (hF'.mono fun x hx => by beta_reduce; rw [hx]; rfl)
  have e2 : ∫ x, ((L2Class hG : Lp_locU d 1 univ) : (Fin d → ℝ) → ℝ) x * φ x = ∫ x, G x * φ x :=
    integral_congr_ae (hG'.mono fun x hx => by beta_reduce; rw [hx])
  rw [e1, e2]
  exact h φ hφ

variable (W : FlatWindow n S V ζ) (v : WkpU d 2 2 S hS)
  (hv0 : WkpU.toLower (Nat.le_succ 1) v ∈ WkpU0 d 1 2 S hS)
include W v hv0
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isWeakDeriv_Zfun (q : Fin d) :
    IsWeakMultiDerivU univ (fun _ : Fin 1 => q) (L2Class (memLp_Zfun_univ n W v))
      (L2Class (memLp_Z₁_univ n W v q)) :=
  isWeakMultiDerivU_of_integral _ _ q fun ψ hψ => integral_Zfun_mul_partialDeriv n W v hv0 hψ q

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isWeakDeriv_Z₁ (q r : Fin d) :
    IsWeakMultiDerivU univ (fun _ : Fin 1 => r) (L2Class (memLp_Z₁_univ n W v q))
      (L2Class (memLp_Z₂_univ n W v q r)) := by
  by_cases hqr : r ≠ n ∨ q = n
  · exact isWeakMultiDerivU_of_integral _ _ r fun ψ hψ =>
      integral_Z₁_mul_partialDeriv n W v hψ q r hqr
  · have hr : r = n := by
      by_contra h; exact hqr (Or.inl h)
    have hq : q ≠ n := by
      intro h; exact hqr (Or.inr h)
    have hC := isWeakMultiDerivU_comm (isWeakDeriv_Zfun n W v hv0 q)
      (isWeakDeriv_Zfun n W v hv0 n)
      (isWeakMultiDerivU_of_integral (memLp_Z₁_univ n W v n) (memLp_Z₂_univ n W v n q) q
        fun ψ hψ => integral_Z₁_mul_partialDeriv n W v hψ n q (Or.inl hq))
    rw [hr]
    refine hC.congr_rightFromB1 ?_
    have h1 := L2Class_coe (memLp_Z₂_univ n W v n q)
    have h2 := L2Class_coe (memLp_Z₂_univ n W v q n)
    have h3 : Z₂ n ζ v n q =ᵐ[μU d univ] Z₂ n ζ v q n := by
      rw [μU_univ]; exact Z₂_symm_ae n W v q
    exact h1.trans (h3.trans h2.symm)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem L2Class_Z₁_mem (q : Fin d) :
    L2Class (memLp_Z₁_univ n W v q) ∈ WkpU d 1 2 univ isOpen_univ :=
  mem_WkpU_succ_of_forall (L2Class_memLp _) fun r =>
    ⟨L2Class (memLp_Z₂_univ n W v q r), mem_WkpU_zero_iff.mpr (L2Class_memLp _),
      isWeakDeriv_Z₁ n W v hv0 q r⟩

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem L2Class_Zfun_mem :
    L2Class (memLp_Zfun_univ n W v) ∈ WkpU d 2 2 univ isOpen_univ :=
  mem_WkpU_succ_of_forall (L2Class_memLp _) fun q =>
    ⟨L2Class (memLp_Z₁_univ n W v q), L2Class_Z₁_mem n W v hv0 q, isWeakDeriv_Zfun n W v hv0 q⟩

/-- **The odd reflection `Z ∈ H²(ℝᵈ)`** of `ζ v`, `v ∈ H²(S) ∩ H¹₀(S)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/OddReflectionH2H10.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def oddReflElem : WkpU d 2 2 univ isOpen_univ :=
  ⟨L2Class (memLp_Zfun_univ n W v), L2Class_Zfun_mem n W v hv0⟩

end Reflection
end OddReflection
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingFlatH2.lean`
open MeasureTheory Set Filter Topology Finset Sobolev Sobolev.OddReflection
open scoped ENNReal ContDiff
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
variable {d : ℕ+}

section QuadLimits
variable {μ : Measure (Fin d → ℝ)} {B G : Fin d → Fin d → (Fin d → ℝ) → ℝ}

end QuadLimits

section Sym
variable (n : Fin d) (Z : WkpU d 2 2 (univ : Set (Fin d → ℝ)) isOpen_univ)

end Sym
end Elliptic.PrincipalPairing
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
namespace C1MeasDiffeo
open _root_.Library.Sobolev.C1MeasDiffeo
variable (D : C1MeasDiffeo d) {U V : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem differentiable_toFun : Differentiable ℝ D.toFun := D.contDiff.differentiable one_ne_zero

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.differentiable_toFun`.
-/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.differentiable_toFunFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.differentiable_toFun


/-- Change of variables: `∫_V F ∘ Ψ = ∫_U F`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem setIntegral_comp (hVeq : D.toFun ⁻¹' U = V) (F : (Fin d → ℝ) → ℝ) :
    ∫ z, F (D.toFun z) ∂(μU d V) = ∫ x, F x ∂(μU d U) := by
  subst hVeq
  exact D.measurePreserving.setIntegral_preimage_emb D.measurableEmbedding F U

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.setIntegral_comp`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.setIntegral_compFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.setIntegral_comp


/-- Change of variables on an image: `∫_{Ψ K} F = ∫_K F ∘ Ψ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem setIntegral_image (K : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℝ) :
    ∫ x in D.toFun '' K, F x = ∫ z in K, F (D.toFun z) :=
  D.measurePreserving.setIntegral_image_emb D.measurableEmbedding F K

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.setIntegral_image`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.setIntegral_imageFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.setIntegral_image


/-- Integrability transports along `Ψ`: `g ∈ L¹(Ψ K)` gives `g ∘ Ψ ∈ L¹(K)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integrableOn_comp_image {K : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    (hg : IntegrableOn g (D.toFun '' K)) : IntegrableOn (fun z => g (D.toFun z)) K :=
  ((D.measurePreserving.restrict_image_emb D.measurableEmbedding K).integrable_comp_emb
    D.measurableEmbedding).mpr hg

/-- Compatibility alias for
`GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.integrableOn_comp_image`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.integrableOn_comp_imageFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.integrableOn_comp_image


/-- `g ∘ Ψ` is locally integrable on `V = Ψ⁻¹(U)` when `g` is locally integrable on `U`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem locallyIntegrableOn_comp (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V)
    {g : (Fin d → ℝ) → ℝ} (hg : LocallyIntegrableOn g U volume) :
    LocallyIntegrableOn (fun z => g (D.toFun z)) V volume := by
  rw [locallyIntegrableOn_iff hV.isLocallyClosed]
  intro K hKV hK
  have h1 : IntegrableOn g (D.toFun '' K) volume :=
    hg.integrableOn_compact_subset (D.image_subset_of_preimage_eq hVeq hKV)
      (hK.image D.continuous_toFun)
  exact D.integrableOn_comp_imageFromB1 h1

/-- Compatibility alias for
`GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.locallyIntegrableOn_comp`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.locallyIntegrableOn_compFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.locallyIntegrableOn_comp


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem continuous_jac (i j : Fin d) : Continuous (D.jacFromB1 i j) := by
  have h : Continuous fun z => fderiv ℝ D.toFun z := D.contDiff.continuous_fderiv one_ne_zero
  exact (continuous_apply j).comp (h.clm_apply continuous_const)

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.continuous_jac`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.continuous_jacFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.continuous_jac


/-- A continuous linear functional on `ℝᵈ` is determined by its values on the basis.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem clm_apply_eq_sum_single (L : (Fin d → ℝ) →L[ℝ] ℝ) (v : Fin d → ℝ) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Pi.single j (v j) : Fin d → ℝ) = v j • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul]

/-- **Classical chain rule** in coordinates: `∂ᵢ(g ∘ Ψ)(z) = Σⱼ ∂ᵢΨⱼ(z) ∂ⱼg(Ψ z)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem fderiv_comp_apply {g : (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g) (z : Fin d → ℝ)
    (i : Fin d) :
    fderiv ℝ (g ∘ D.toFun) z (Pi.single i 1)
      = ∑ j, D.jacFromB1 i j z * fderiv ℝ g (D.toFun z) (Pi.single j 1) := by
  rw [fderiv_comp z (hg _) (D.differentiable_toFunFromB1 z), ContinuousLinearMap.comp_apply,
    clm_apply_eq_sum_single]
  rfl

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.fderiv_comp_apply`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.fderiv_comp_applyFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.fderiv_comp_apply


/-- The candidate for `∂ᵢ(u ∘ Ψ)`: `Σⱼ ∂ᵢΨⱼ · (∂ⱼu ∘ Ψ)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def pullDeriv (u : WkpU d 1 p U hU) (i : Fin d) (z : Fin d → ℝ) : ℝ :=
  ∑ j, D.jacFromB1 i j z * (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullDeriv`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pullDerivFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullDeriv


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem locallyIntegrableOn_pullDeriv (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V)
    (u : WkpU d 1 p U hU) (i : Fin d) :
    LocallyIntegrableOn (D.pullDerivFromB1 u i) V volume := by
  have hterm : ∀ j, LocallyIntegrableOn (fun z => D.jacFromB1 i j z *
      (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) V volume := by
    intro j
    have h1 : LocallyIntegrableOn
        (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) U volume :=
      LplocLocallyIntegU d 1 le_rfl U hU (WkpU.weakDerivClass u 1 le_rfl (fun _ => j)).2
    exact (D.locallyIntegrableOn_compFromB1 hV hVeq h1).continuousOn_mul
      (D.continuous_jacFromB1 i j).continuousOn hV.isLocallyClosed
  rw [locallyIntegrableOn_iff hV.isLocallyClosed]
  intro K hKV hK
  exact integrable_finset_sum _ fun j _ => (hterm j).integrableOn_compact_subset hKV hK

/-- Compatibility alias for
`GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.locallyIntegrableOn_pullDeriv`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.locallyIntegrableOn_pullDerivFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.locallyIntegrableOn_pullDeriv


/-- The candidate weak derivative as an `L¹_loc(V)` class.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def pullDerivClass (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU)
    (i : Fin d) : Lp_locU d 1 V :=
  Lp_locU.ofLocallyIntegrableOn hV (D.locallyIntegrableOn_pullDerivFromB1 hV hVeq u i)

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullDerivClass`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pullDerivClassFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullDerivClass


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pullDerivClass_coe (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU)
    (i : Fin d) :
    ((D.pullDerivClassFromB1 hV hVeq u i : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] D.pullDerivFromB1 u i :=
  Lp_locU.ofLocallyIntegrableOn_coe hV _

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullDerivClass_coe`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pullDerivClass_coeFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullDerivClass_coe


/-- **Transport of `L¹` convergence under `Ψ`**: if `∫_{Ψ K} |gₙ − g₀| → 0`, then
`∫_K (gₙ ∘ Ψ) h → ∫_K (g₀ ∘ Ψ) h` for every bounded a.e.-strongly measurable `h`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem tendsto_setIntegral_comp_mul {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {g : ℕ → (Fin d → ℝ) → ℝ} {g₀ : (Fin d → ℝ) → ℝ}
    (hg : ∀ n, IntegrableOn (g n) (D.toFun '' K)) (hg₀ : IntegrableOn g₀ (D.toFun '' K))
    (hconv : Tendsto (fun n => ∫ x in D.toFun '' K, |g n x - g₀ x|) atTop (𝓝 0))
    {h : (Fin d → ℝ) → ℝ} (hh : AEStronglyMeasurable h (volume.restrict K)) {B : ℝ}
    (hB : ∀ z, |h z| ≤ B) :
    Tendsto (fun n => ∫ z in K, g n (D.toFun z) * h z) atTop
      (𝓝 (∫ z in K, g₀ (D.toFun z) * h z)) := by
  have hgK : ∀ n, IntegrableOn (fun z => g n (D.toFun z)) K := fun n =>
    D.integrableOn_comp_imageFromB1 (hg n)
  have hg₀K : IntegrableOn (fun z => g₀ (D.toFun z)) K := D.integrableOn_comp_imageFromB1 hg₀
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hBn : ∀ᵐ z ∂(volume.restrict K), ‖h z‖ ≤ B :=
    ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z
  have hint : ∀ n, Integrable (fun z => g n (D.toFun z) * h z) (volume.restrict K) := fun n =>
    (hgK n).mul_bdd hh hBn
  have hint₀ : Integrable (fun z => g₀ (D.toFun z) * h z) (volume.restrict K) :=
    hg₀K.mul_bdd hh hBn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hconv.const_mul B)
  calc ‖(∫ z in K, g n (D.toFun z) * h z) - ∫ z in K, g₀ (D.toFun z) * h z‖
      = ‖∫ z in K, (g n (D.toFun z) - g₀ (D.toFun z)) * h z‖ := by
        rw [← integral_sub (hint n) hint₀]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        ring
    _ ≤ ∫ z in K, ‖(g n (D.toFun z) - g₀ (D.toFun z)) * h z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in K, B * |g n (D.toFun z) - g₀ (D.toFun z)| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _)
          (((hgK n).sub hg₀K).abs.const_mul B) (ae_of_all _ fun z => ?_)
        simp only [Real.norm_eq_abs, abs_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hB z) (abs_nonneg _)
    _ = B * ∫ x in D.toFun '' K, |g n x - g₀ x| := by
        rw [integral_const_mul, D.setIntegral_imageFromB1 K fun x => |g n x - g₀ x|]

/-- Compatibility alias for
`GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.tendsto_setIntegral_comp_mul`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.tendsto_setIntegral_comp_mulFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.tendsto_setIntegral_comp_mul


/-- **Sobolev chain rule under a `C¹` measure-preserving diffeomorphism**:
`∂ᵢ(u ∘ Ψ) = Σⱼ ∂ᵢΨⱼ · (∂ⱼu ∘ Ψ)` weakly on `V = Ψ⁻¹(U)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isWeakMultiDerivU_pullLoc [Fact (1 ≤ p)] (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V)
    (u : WkpU d 1 p U hU) (i : Fin d) :
    IsWeakMultiDerivU V (fun _ : Fin 1 => i) (D.pullLoc hVeq u.1)
      (D.pullDerivClassFromB1 hV hVeq u i) := by
  rw [isWeakMultiDerivU_fin_one_iff]
  intro φ hφ
  obtain ⟨hφc, hφs, hφsm⟩ := id hφ
  -- Step 0: replace the classes by functions
  have hL : ∫ z in V, ((D.pullLoc hVeq u.1 : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) z
        * fderiv ℝ φ z (Pi.single i 1)
      = ∫ z in V, (u : (Fin d → ℝ) → ℝ) (D.toFun z) * fderiv ℝ φ z (Pi.single i 1) := by
    refine integral_congr_ae ?_
    filter_upwards [D.pullLoc_coe hVeq u.1] with z hz
    rw [hz]
  have hR : ∫ z in V, ((D.pullDerivClassFromB1 hV hVeq u i : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) z * φ z
      = ∫ z in V, D.pullDerivFromB1 u i z * φ z := by
    refine integral_congr_ae ?_
    filter_upwards [D.pullDerivClass_coeFromB1 hV hVeq u i] with z hz
    rw [hz]
  rw [hL, hR]
  -- Step 1: everything lives on the compact support `K` of `φ`
  set K := tsupport φ with hK
  have hKc : IsCompact K := hφc
  have hKV : K ⊆ V := hφs
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hVm : MeasurableSet V := hV.measurableSet
  have hdφ0 : ∀ z, z ∉ K → fderiv ℝ φ z (Pi.single i 1) = 0 := fun z hz => by
    rw [fderiv_of_notMem_tsupport ℝ hz]; rfl
  have hφ0 : ∀ z, z ∉ K → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hred : ∀ g h : (Fin d → ℝ) → ℝ, (∀ z, z ∉ K → h z = 0) →
      ∫ z in V, g z * h z = ∫ z in K, g z * h z := fun g h hh =>
    setIntegral_eq_of_subset_of_forall_diff_eq_zero hVm hKV fun z hz => by
      rw [hh z hz.2, mul_zero]
  rw [hred _ _ hdφ0, hred _ _ hφ0]
  -- Step 2: the compact `K' = Ψ(K) ⊆ U` and a safety margin `δ`
  set K' := D.toFun '' K with hK'
  have hK'c : IsCompact K' := hKc.image D.continuous_toFun
  have hK'U : K' ⊆ U := D.image_subset_of_preimage_eq hVeq hKV
  obtain ⟨δ, hδ, hδU⟩ := hK'c.exists_cthickening_subset_open hU hK'U
  -- Step 3: the mollifications `uₙ`
  set un : ℕ → (Fin d → ℝ) → ℝ := fun n => mollify (Mollifier.stdBumpSeq n) U u.val.val
    with hun
  have hun_c1 : ∀ n, ContDiff ℝ 1 (un n) := fun n => by
    have h := mollify_contDiff (Mollifier.stdBumpSeq n) hU (WkpU.memLp u) (n := 1)
    exact_mod_cast h
  have hun_cont : ∀ n, Continuous (un n) := fun n => (hun_c1 n).continuous
  -- bounds for the test function and its derivative
  obtain ⟨B, hB⟩ := exists_abs_le_of_hasCompactSupport
    (fderiv_single_mem_Cc_inftyU hφ i).2.2.continuous (fderiv_single_mem_Cc_inftyU hφ i).1
  have hdφm : AEStronglyMeasurable (fun z => fderiv ℝ φ z (Pi.single i 1)) (volume.restrict K) :=
    (fderiv_single_mem_Cc_inftyU hφ i).2.2.continuous.aestronglyMeasurable
  -- integrability facts on `K'`
  have hu_loc : LocallyIntegrableOn (u : (Fin d → ℝ) → ℝ) U volume :=
    LplocLocallyIntegU d 1 le_rfl U hU u.1.2
  have hu_K' : IntegrableOn (u : (Fin d → ℝ) → ℝ) K' := hu_loc.integrableOn_compact_subset hK'U hK'c
  have hun_K' : ∀ n, IntegrableOn (un n) K' := fun n =>
    (hun_cont n).continuousOn.integrableOn_compact hK'c
  have hDu_loc : ∀ j, LocallyIntegrableOn
      (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) U volume := fun j =>
    LplocLocallyIntegU d 1 le_rfl U hU (WkpU.weakDerivClass u 1 le_rfl (fun _ => j)).2
  have hDu_K' : ∀ j, IntegrableOn
      (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) K' := fun j =>
    (hDu_loc j).integrableOn_compact_subset hK'U hK'c
  have hmDu_cont : ∀ n j, Continuous
      (mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j))) := fun n j => by
    have h := mollify_contDiff (Mollifier.stdBumpSeq n) hU
      (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => j)) (n := 0)
    exact h.continuous
  have hmDu_K' : ∀ n j, IntegrableOn
      (mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j))) K' :=
    fun n j => (hmDu_cont n j).continuousOn.integrableOn_compact hK'c
  -- Step 4: the classical identity for each `n`
  have hclass : ∀ n, ∫ z in K, un n (D.toFun z) * fderiv ℝ φ z (Pi.single i 1)
      = -∫ z in K, (∑ j, D.jacFromB1 i j z * fderiv ℝ (un n) (D.toFun z) (Pi.single j 1)) * φ z := by
    intro n
    have hcomp : ContDiffOn ℝ 1 (un n ∘ D.toFun) V := ((hun_c1 n).comp D.contDiff).contDiffOn
    have h1 := integral_mul_fderiv_eq_neg_of_contDiffOn hV hcomp hφ (Pi.single i 1)
    rw [hred _ _ hdφ0, hred _ _ hφ0] at h1
    simp only [Function.comp_apply] at h1
    rw [h1]
    congr 1
    refine setIntegral_congr_fun hKm fun z _ => ?_
    rw [D.fderiv_comp_applyFromB1 ((hun_c1 n).differentiable one_ne_zero) z i]
  -- Step 5: convergence of the left-hand sides
  have hconv0 : Tendsto (fun n => ∫ x in K', |un n x - (u : (Fin d → ℝ) → ℝ) x|) atTop (𝓝 0) :=
    tendsto_setIntegral_abs_mollify_sub hU hu_loc hK'c hK'U
  have hlimL : Tendsto (fun n => ∫ z in K, un n (D.toFun z) * fderiv ℝ φ z (Pi.single i 1)) atTop
      (𝓝 (∫ z in K, (u : (Fin d → ℝ) → ℝ) (D.toFun z) * fderiv ℝ φ z (Pi.single i 1))) :=
    D.tendsto_setIntegral_comp_mulFromB1 hKc hun_K' hu_K' hconv0 hdφm hB
  -- Step 6: convergence of the right-hand sides, term by term
  have hjφ_bound : ∀ j, ∃ B' : ℝ, ∀ z, |D.jacFromB1 i j z * φ z| ≤ B' := fun j =>
    exists_abs_le_of_hasCompactSupport ((D.continuous_jacFromB1 i j).mul hφsm.continuous)
      (hφc.mul_left)
  have hjφ_meas : ∀ j, AEStronglyMeasurable (fun z => D.jacFromB1 i j z * φ z) (volume.restrict K) :=
    fun j => ((D.continuous_jacFromB1 i j).mul hφsm.continuous).aestronglyMeasurable
  have hlimR : ∀ j, Tendsto (fun n => ∫ z in K,
      mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) (D.toFun z)
        * (D.jacFromB1 i j z * φ z)) atTop
      (𝓝 (∫ z in K, (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)
        * (D.jacFromB1 i j z * φ z))) := by
    intro j
    obtain ⟨B', hB'⟩ := hjφ_bound j
    exact (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.tendsto_setIntegral_comp_mul (D := D)) hKc (hmDu_K' · j) (hDu_K' j)
      (tendsto_setIntegral_abs_mollify_sub hU (hDu_loc j) hK'c hK'U) (hjφ_meas j) hB'
  -- the mollified derivatives are eventually the classical derivatives of `uₙ` on `K'`
  have hev : ∀ᶠ n in atTop, ∀ x ∈ K', ∀ j, fderiv ℝ (un n) x (Pi.single j 1)
      = mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) x := by
    filter_upwards [(Mollifier.tendsto_stdBumpSeq_rOut (d := d)).eventually (gt_mem_nhds hδ)]
      with n hn x hx j
    refine fderiv_mollify_eq_mollify_weakDeriv _ u j x ?_
    exact (Metric.closedBall_subset_closedBall hn.le).trans
      ((Metric.closedBall_subset_cthickening hx δ).trans hδU)
  -- integrability of the limit terms on `K`
  have hint_lim : ∀ j, Integrable (fun z =>
      (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)
        * (D.jacFromB1 i j z * φ z)) (volume.restrict K) := fun j => by
    obtain ⟨B', hB'⟩ := hjφ_bound j
    exact (D.integrableOn_comp_imageFromB1 (hDu_K' j)).mul_bdd (hjφ_meas j)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB' z)
  have hint_n : ∀ n j, Integrable (fun z =>
      mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) (D.toFun z)
        * (D.jacFromB1 i j z * φ z)) (volume.restrict K) := fun n j => by
    obtain ⟨B', hB'⟩ := hjφ_bound j
    exact (D.integrableOn_comp_imageFromB1 (hmDu_K' n j)).mul_bdd (hjφ_meas j)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB' z)
  -- the right-hand sides of `hclass` eventually equal the sums of the converging integrals
  have hRsum : ∀ᶠ n in atTop,
      -∫ z in K, (∑ j, D.jacFromB1 i j z * fderiv ℝ (un n) (D.toFun z) (Pi.single j 1)) * φ z
      = -∑ j, ∫ z in K,
          mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) (D.toFun z)
            * (D.jacFromB1 i j z * φ z) := by
    filter_upwards [hev] with n hn
    congr 1
    rw [← integral_finsetSum _ fun j _ => hint_n n j]
    refine setIntegral_congr_fun hKm fun z hz => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hn (D.toFun z) (mem_image_of_mem _ hz) j]
    ring
  have hlimR' : Tendsto (fun n =>
      -∫ z in K, (∑ j, D.jacFromB1 i j z * fderiv ℝ (un n) (D.toFun z) (Pi.single j 1)) * φ z) atTop
      (𝓝 (-∫ z in K, (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullDeriv (D := D)) u i z * φ z)) := by
    have h1 : Tendsto (fun n => -∑ j, ∫ z in K,
        mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) (D.toFun z)
          * (D.jacFromB1 i j z * φ z)) atTop
        (𝓝 (-∑ j, ∫ z in K, (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)
          (D.toFun z) * (D.jacFromB1 i j z * φ z))) :=
      (tendsto_finset_sum _ fun j _ => hlimR j).neg
    have h2 : -∑ j, ∫ z in K, (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)
        (D.toFun z) * (D.jacFromB1 i j z * φ z) = -∫ z in K, (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullDeriv (D := D)) u i z * φ z := by
      congr 1
      rw [← integral_finsetSum _ fun j _ => hint_lim j]
      refine setIntegral_congr_fun hKm fun z _ => ?_
      simp only [pullDeriv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h2] at h1
    exact h1.congr' (hRsum.mono fun n hn => hn.symm)
  -- Step 7: conclude by uniqueness of limits
  exact tendsto_nhds_unique (hlimL.congr hclass) hlimR'

/-- Compatibility alias for
`GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.isWeakMultiDerivU_pullLoc`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.isWeakMultiDerivU_pullLocFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.isWeakMultiDerivU_pullLoc


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_pullLoc (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU) :
    MemLp ((D.pullLoc hVeq u.1 : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) p (μU d V) :=
  (memLp_congr_ae (D.pullLoc_coe hVeq u.1)).mpr
    ((WkpU.memLp u).comp_measurePreserving (D.measurePreserving_restrict hVeq))

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pullLoc`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.memLp_pullLocFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pullLoc


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_weakDeriv_comp (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU) (j : Fin d) :
    MemLp (fun z => (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p
      (μU d V) :=
  (WkpU.weakDeriv_memLp u 1 le_rfl _).comp_measurePreserving (D.measurePreserving_restrict hVeq)

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_weakDeriv_comp`.
-/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.memLp_weakDeriv_compFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_weakDeriv_comp


/-- `Lᵖ` bound for one term of the candidate derivative under a Jacobian bound on `V`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem eLpNorm_jac_mul_le (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ V, ∀ i j, |D.jacFromB1 i j z| ≤ M) (i j : Fin d) :
    eLpNorm (fun z => D.jacFromB1 i j z *
        (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p (μU d V)
      ≤ ENNReal.ofReal M *
        eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  have h1 : eLpNorm (fun z => D.jacFromB1 i j z *
        (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p (μU d V)
      ≤ eLpNorm (M • fun z =>
        (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p (μU d V) := by
    refine eLpNorm_mono_ae ?_
    unfold μU
    rw [ae_restrict_iff' hV.measurableSet]
    refine ae_of_all _ fun z hz => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (hM z hz i j) (abs_nonneg _)
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hM0] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  exact eLpNorm_comp_measurePreserving (WkpU.weakDeriv_memLp u 1 le_rfl _).aestronglyMeasurable
    (D.measurePreserving_restrict hVeq)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_pullDeriv (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ V, ∀ i j, |D.jacFromB1 i j z| ≤ M) (i : Fin d) :
    MemLp (D.pullDerivFromB1 u i) p (μU d V) := by
  have hterm : ∀ j, MemLp (fun z => D.jacFromB1 i j z *
      (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p (μU d V) := by
    intro j
    refine MemLp.of_le ((D.memLp_weakDeriv_compFromB1 hVeq u j).const_mul M)
      ((D.continuous_jacFromB1 i j).aestronglyMeasurable.mul
        (D.memLp_weakDeriv_compFromB1 hVeq u j).aestronglyMeasurable) ?_
    unfold μU
    rw [ae_restrict_iff' hV.measurableSet]
    refine ae_of_all _ fun z hz => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (hM z hz i j) (abs_nonneg _)
  exact memLp_finset_sum _ fun j _ => hterm j

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pullDeriv`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.memLp_pullDerivFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pullDeriv


/-- **The pullback `u ∘ Ψ ∈ W^{1,p}(V)`**, for `V = Ψ⁻¹(U)` and a Jacobian bound `|∂ᵢΨⱼ| ≤ M`
on `V`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def pullback [Fact (1 ≤ p)] (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jacFromB1 i j z| ≤ M) (u : WkpU d 1 p U hU) : WkpU d 1 p V hV :=
  ⟨D.pullLoc hVeq u.1,
    mem_WkpU_one_of_weakDerivs _ (D.memLp_pullLocFromB1 hVeq u) (fun i => D.pullDerivClassFromB1 hV hVeq u i)
      (fun i => D.isWeakMultiDerivU_pullLocFromB1 hV hVeq u i)
      (fun i => (memLp_congr_ae (D.pullDerivClass_coeFromB1 hV hVeq u i)).mpr
        (D.memLp_pullDerivFromB1 hV hVeq u hM0 hM i))⟩

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pullbackFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback


variable [Fact (1 ≤ p)]
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pullback_coe (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jacFromB1 i j z| ≤ M) (u : WkpU d 1 p U hU) :
    (⇑(D.pullbackFromB1 hV hVeq hM0 hM u) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] fun z => (u : (Fin d → ℝ) → ℝ) (D.toFun z) :=
  D.pullLoc_coe hVeq u.1

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback_coe`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pullback_coeFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback_coe


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem weakDeriv_pullback_ae (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jacFromB1 i j z| ≤ M) (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (D.pullbackFromB1 hV hVeq hM0 hM u) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] D.pullDerivFromB1 u i :=
  (WeakmultiderivU_unique hV (fun _ => i) ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback (D := D)) hV hVeq hM0 hM u).val
    (WkpU.hasWeakDeriv _ 1 le_rfl _) (D.pullDerivClassFromB1 hV hVeq u i)
    (D.isWeakMultiDerivU_pullLocFromB1 hV hVeq u i)).trans (D.pullDerivClass_coeFromB1 hV hVeq u i)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pullback_add (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jacFromB1 i j z| ≤ M) (u v : WkpU d 1 p U hU) :
    D.pullbackFromB1 hV hVeq hM0 hM (u + v) = D.pullbackFromB1 hV hVeq hM0 hM u + D.pullbackFromB1 hV hVeq hM0 hM v := by
  refine WkpU.ext_ae_of_coeFn ?_
  have h1 := D.ae_comp hVeq (WkpU.coeFn_add u v)
  filter_upwards [D.pullback_coeFromB1 hV hVeq hM0 hM (u + v), D.pullback_coeFromB1 hV hVeq hM0 hM u,
    D.pullback_coeFromB1 hV hVeq hM0 hM v, h1,
    WkpU.coeFn_add ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback (D := D)) hV hVeq hM0 hM u) ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback (D := D)) hV hVeq hM0 hM v)]
    with z h₁ h₂ h₃ h₄ h₅
  rw [h₅, h₁, h₂, h₃]
  exact h₄

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback_add`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pullback_addFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback_add


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pullback_smul (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jacFromB1 i j z| ≤ M) (a : ℝ) (u : WkpU d 1 p U hU) :
    D.pullbackFromB1 hV hVeq hM0 hM (a • u) = a • D.pullbackFromB1 hV hVeq hM0 hM u := by
  refine WkpU.ext_ae_of_coeFn ?_
  have h1 := D.ae_comp hVeq (WkpU.coeFn_smul a u)
  filter_upwards [D.pullback_coeFromB1 hV hVeq hM0 hM (a • u), D.pullback_coeFromB1 hV hVeq hM0 hM u, h1,
    WkpU.coeFn_smul a ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback (D := D)) hV hVeq hM0 hM u)] with z h₁ h₂ h₃ h₄
  rw [h₄, h₁, h₂]
  exact h₃

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback_smul`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pullback_smulFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback_smul


/-- **Boundedness of the pullback**: `‖u ∘ Ψ‖_{W^{1,p}(V)} ≤ C ‖u‖_{W^{1,p}(U)}` with `C`
depending only on `d` and the Jacobian bound `M`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_norm_pullback_le (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jacFromB1 i j z| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpU d 1 p U hU, ‖D.pullbackFromB1 hV hVeq hM0 hM u‖ ≤ C * ‖u‖ := by
  set N : ℝ := ∑ n : Fin 2, ∑ _s : Fin n.val → Fin d, (1 : ℝ) with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun _ _ => zero_le_one
  set B : ℝ := 1 + (d : ℝ) * M with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨N * B, mul_nonneg hN0 hB0, fun u => ?_⟩
  set v := D.pullbackFromB1 hV hVeq hM0 hM u with hv
  have hcomp : ∀ (n : Fin 2) (s : Fin n.val → Fin d),
      (WkpU.derivELpNorm v n.val s).toReal ≤ B * ‖u‖ := by
    intro n s
    have hu0 : eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) ≤ WkpU.eNorm 1 p u :=
      WkpU.derivELpNorm_zero_le_eNorm u
    have hu1 : ∀ j : Fin d, eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) p
        (μU d U) ≤ WkpU.eNorm 1 p u := fun j =>
      (WkpU.eLpNorm_weakDeriv_eq u 1 le_rfl _).le.trans (WkpU.derivELpNorm_le_eNorm u 1 le_rfl _)
    have hfin : ENNReal.ofReal B * WkpU.eNorm 1 p u ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (WkpU.eNorm_ne_top u)
    have key : WkpU.derivELpNorm v n.val s ≤ ENNReal.ofReal B * WkpU.eNorm 1 p u := by
      rcases n with ⟨m, hm⟩
      match m, hm with
      | 0, _ =>
        simp only [WkpU.derivELpNorm]
        have e : eLpNorm (fun z => (u : (Fin d → ℝ) → ℝ) (D.toFun z)) p (μU d V)
            = eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) :=
          eLpNorm_comp_measurePreserving (WkpU.memLp u).aestronglyMeasurable
            (D.measurePreserving_restrict hVeq)
        rw [eLpNorm_congr_ae (D.pullback_coeFromB1 hV hVeq hM0 hM u), e]
        calc eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U)
            = 1 * eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) := (one_mul _).symm
          _ ≤ ENNReal.ofReal B * WkpU.eNorm 1 p u := by
              refine mul_le_mul ?_ hu0 bot_le bot_le
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by
                rw [hB]
                have : (0 : ℝ) ≤ (d : ℕ) := Nat.cast_nonneg _
                nlinarith [mul_nonneg this hM0])
      | 1, _ =>
        rw [WkpU.derivELpNorm_one_eq,
          show WkpU.weakDeriv v 1 le_rfl s = WkpU.weakDeriv v 1 le_rfl (fun _ => s 0) from
            congrArg _ (fin_one_fun_eq s).symm,
          eLpNorm_congr_ae ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.weakDeriv_pullback_ae (D := D)) hV hVeq hM0 hM u (s 0))]
        have hsum : eLpNorm ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullDeriv (D := D)) u (s 0)) p (μU d V)
            ≤ ∑ j, eLpNorm (fun z => D.jacFromB1 (s 0) j z *
                (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p
                (μU d V) := by
          have h := eLpNorm_sum_le (μ := μU d V) (p := p) (s := Finset.univ)
            (f := fun j z => D.jacFromB1 (s 0) j z *
              (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z))
            (fun j _ => (D.continuous_jacFromB1 (s 0) j).aestronglyMeasurable.mul
              (D.memLp_weakDeriv_compFromB1 hVeq u j).aestronglyMeasurable) Fact.out
          refine le_trans (le_of_eq ?_) h
          congr 1
          funext z
          simp only [pullDeriv, Finset.sum_apply]
        calc eLpNorm ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullDeriv (D := D)) u (s 0)) p (μU d V)
            ≤ ∑ j, eLpNorm (fun z => D.jacFromB1 (s 0) j z *
                (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p
                (μU d V) := hsum
          _ ≤ ∑ _j : Fin d, ENNReal.ofReal M * WkpU.eNorm 1 p u :=
              Finset.sum_le_sum fun j _ =>
                ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.eLpNorm_jac_mul_le (D := D)) hV hVeq u hM0 hM (s 0) j).trans
                  (mul_le_mul' le_rfl (hu1 j))
          _ = (d : ℝ≥0∞) * (ENNReal.ofReal M * WkpU.eNorm 1 p u) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal B * WkpU.eNorm 1 p u := by
              rw [← mul_assoc]
              refine mul_le_mul' ?_ le_rfl
              have hd : ((d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := by
                rw [ENNReal.ofReal_natCast]
              rw [hd, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (by rw [hB]; linarith)
    have h1 := ENNReal.toReal_mono hfin key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0] at h1
  calc ‖v‖ ≤ ∑ n : Fin 2, ∑ s : Fin n.val → Fin d, (WkpU.derivELpNorm v n.val s).toReal :=
        WkpU.norm_le_sum_derivELpNorm v
    _ ≤ ∑ n : Fin 2, ∑ _s : Fin n.val → Fin d, B * ‖u‖ :=
        Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hcomp n s
    _ = N * B * ‖u‖ := by
        rw [hN, mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [one_mul]

/-- Compatibility alias for
`GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.exists_norm_pullback_le`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.exists_norm_pullback_leFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.exists_norm_pullback_le


end C1MeasDiffeo
end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/H2OfWeakSecondDerivatives.lean`
open MeasureTheory
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- `u ∈ H¹(U)` whose first weak derivatives have `L²` weak derivatives belongs to `H²(U)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/H2OfWeakSecondDerivatives.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem mem_WkpU_two_of_weakDeriv (u : WkpU d 1 2 U hU)
    (hD : ∀ i j : Fin d, ∃ h : Lp_locU d 1 U, MemLp (h : (Fin d → ℝ) → ℝ) 2 (μU d U) ∧
      IsWeakMultiDerivU U (fun _ : Fin 1 => j) (WkpU.weakDerivClass u 1 pnat_one_le_one (fun _ => i)) h) :
    u.val ∈ WkpU d 2 2 U hU := by
  refine mem_WkpU_succ_of_forall (WkpU.memLp u) fun i =>
    ⟨WkpU.weakDerivClass u 1 pnat_one_le_one (fun _ => i), ?_, WeakmultiderivU_spec _ _ _ _⟩
  refine mem_WkpU_succ_of_forall (WkpU.weakDeriv_memLp u 1 pnat_one_le_one _) fun j => ?_
  obtain ⟨h, hL2, hw⟩ := hD i j
  exact ⟨h, mem_WkpU_zero_iff.mpr hL2, hw⟩

/-- The `H²(U)` element determined by `u ∈ H¹(U)` with `L²` weak second derivatives.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/H2OfWeakSecondDerivatives.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def toH2 (u : WkpU d 1 2 U hU)
    (hD : ∀ i j : Fin d, ∃ h : Lp_locU d 1 U, MemLp (h : (Fin d → ℝ) → ℝ) 2 (μU d U) ∧
      IsWeakMultiDerivU U (fun _ : Fin 1 => j) (WkpU.weakDerivClass u 1 pnat_one_le_one (fun _ => i)) h) :
    WkpU d 2 2 U hU :=
  ⟨u.val, mem_WkpU_two_of_weakDeriv u hD⟩

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/H2OfWeakSecondDerivatives.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem toLower_toH2 (u : WkpU d 1 2 U hU) (hD) : WkpU.toLower (Nat.le_succ 1) (toH2 u hD) = u :=
  Subtype.ext rfl

/-- The second weak derivative of `toH2 u hD` along `(i, j)` is a.e. the given weak
`∂ⱼ`-derivative of `∂ᵢu`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/H2OfWeakSecondDerivatives.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem weakDeriv_toH2_ae (u : WkpU d 1 2 U hU) (hD) (s : Fin 2 → Fin d) {h : Lp_locU d 1 U}
    (hw : IsWeakMultiDerivU U (fun _ : Fin 1 => s 1)
      (WkpU.weakDerivClass u 1 pnat_one_le_one (fun _ => s 0)) h) :
    (WkpU.weakDeriv (toH2 u hD) 2 pnat_two_le_two s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (h : (Fin d → ℝ) → ℝ) := by
  have htail : Fin.tail s = fun _ : Fin 1 => s 1 := funext fun i => by
    rw [Subsingleton.elim i 0]; rfl
  have hw' : IsWeakMultiDerivU U (Fin.tail s) (WkpU.weakDerivClass u 1 pnat_one_le_one (fun _ => s 0)) h := by
    rw [htail]; exact hw
  have hs : IsWeakMultiDerivU U s (toH2 u hD).val h :=
    isWeakMultiDerivU_cons s (WeakmultiderivU_spec U u.val _ (WkpU.hasWeakDeriv u 1 pnat_one_le_one _)) hw'
  exact WeakmultiderivU_unique hU s (toH2 u hD).val (WkpU.hasWeakDeriv (toH2 u hD) 2 pnat_two_le_two s) h hs

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`
open MeasureTheory Set Filter Topology Finset
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
namespace C1MeasDiffeo
open _root_.Library.Sobolev.C1MeasDiffeo
variable {d : ℕ+} (D : C1MeasDiffeo d) {U S : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isOpen_preimage (hU : IsOpen U) : IsOpen (D.toFun ⁻¹' U) :=
  hU.preimage D.continuous_toFun


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem preimage_eq_image_invFun (s : Set (Fin d → ℝ)) : D.toFun ⁻¹' s = D.invFun '' s := by
  ext x
  constructor
  · intro hx
    exact ⟨D.toFun x, hx, D.left_inv x⟩
  · rintro ⟨y, hy, rfl⟩
    show D.toFun (D.invFun y) ∈ s
    rw [D.right_inv]; exact hy


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isBounded_preimage (hUb : Bornology.IsBounded U) : Bornology.IsBounded (D.toFun ⁻¹' U) := by
  rw [preimage_eq_image_invFun]
  exact (hUb.isCompact_closure.image D.continuous_invFun).isBounded.subset
    (image_mono subset_closure)


/-- A bound for the Jacobian entries on a bounded set.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_jac_bound (hSb : Bornology.IsBounded S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ S, ∀ i j, |D.jacFromB1 i j z| ≤ M := by
  have hcont : Continuous fun z : Fin d → ℝ => ∑ i : Fin d, ∑ j : Fin d, |D.jacFromB1 i j z| :=
    continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
      (D.continuous_jacFromB1 i j).abs
  obtain ⟨K, hK⟩ := hSb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun z hz i j => ?_⟩
  have h1 := hK z (subset_closure hz)
  rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _)] at h1
  have h2 : |D.jacFromB1 i j z| ≤ ∑ i, ∑ j, |D.jacFromB1 i j z| :=
    (single_le_sum (fun j _ => abs_nonneg (D.jacFromB1 i j z)) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, |D.jacFromB1 i j z|)
        (fun i _ => sum_nonneg fun j _ => abs_nonneg _) (_root_.Finset.mem_univ i))
  exact h2.trans (h1.trans (le_max_left _ _))


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem contDiff_jac (hD : ContDiff ℝ ∞ D.toFun) (i j : Fin d) : ContDiff ℝ ∞ (D.jacFromB1 i j) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ D.toFun) := hD.fderiv_right (m := ∞) (by norm_cast)
  have h2 : ContDiff ℝ ∞ fun z => fderiv ℝ D.toFun z (Pi.single i 1) := h1.clm_apply contDiff_const
  exact (contDiff_apply ℝ ℝ j).comp h2

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.contDiff_jac`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.contDiff_jacFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.contDiff_jac


/-- Test functions pull back to test functions.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem comp_toFun_mem_Cc_inftyU (hD : ContDiff ℝ ∞ D.toFun) (hSeq : D.toFun ⁻¹' U = S)
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) : (fun z => φ (D.toFun z)) ∈ Cc_inftyU d S := by
  refine ⟨?_, ?_, hφ.2.2.comp hD⟩
  · refine HasCompactSupport.intro (hφ.1.image D.continuous_invFun) fun z hz => ?_
    have : D.toFun z ∉ tsupport φ := fun h => hz ⟨D.toFun z, h, D.left_inv z⟩
    exact image_eq_zero_of_notMem_tsupport this
  · intro z hz
    have h1 : tsupport (fun z => φ (D.toFun z)) ⊆ D.toFun ⁻¹' tsupport φ := by
      have hs : Function.support (fun z => φ (D.toFun z)) = D.toFun ⁻¹' Function.support φ :=
        Function.support_comp_eq_preimage φ D.toFun
      unfold tsupport
      rw [hs]
      exact D.continuous_toFun.closure_preimage_subset _
    have h2 : D.toFun z ∈ tsupport φ := h1 hz
    rw [← hSeq]
    exact hφ.2.1 h2

/-- Compatibility alias for
`GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.comp_toFun_mem_Cc_inftyU`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.comp_toFun_mem_Cc_inftyUFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.comp_toFun_mem_Cc_inftyU


/-- The pullback as a linear map `H¹(U) → H¹(S)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def pullbackLM (hS : IsOpen S) (hSeq : D.toFun ⁻¹' U = S) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ S, ∀ i j, |D.jacFromB1 i j z| ≤ M) : WkpU d 1 2 U hU →ₗ[ℝ] WkpU d 1 2 S hS where
  toFun := D.pullbackFromB1 hS hSeq hM0 hM
  map_add' := D.pullback_addFromB1 hS hSeq hM0 hM
  map_smul' := D.pullback_smulFromB1 hS hSeq hM0 hM

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullbackLM`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pullbackLMFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullbackLM


/-- The pullback as a continuous linear map `H¹(U) → H¹(S)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_pullbackCLM (hS : IsOpen S) (hSeq : D.toFun ⁻¹' U = S) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ S, ∀ i j, |D.jacFromB1 i j z| ≤ M) :
    ∃ P : WkpU d 1 2 U hU →L[ℝ] WkpU d 1 2 S hS, ∀ u, P u = D.pullbackFromB1 hS hSeq hM0 hM u := by
  obtain ⟨C, hC0, hC⟩ := D.exists_norm_pullback_leFromB1 hS hSeq hM0 hM (p := 2) (hU := hU)
  refine ⟨LinearMap.mkContinuous (D.pullbackLMFromB1 hS hSeq hM0 hM) C fun u => hC u, fun u => rfl⟩

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.exists_pullbackCLM`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.exists_pullbackCLMFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.exists_pullbackCLM


/-- **The pullback preserves `H¹₀`.**
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pullback_mem_WkpU0 (hS : IsOpen S) (hSeq : D.toFun ⁻¹' U = S) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ S, ∀ i j, |D.jacFromB1 i j z| ≤ M) (hD : ContDiff ℝ ∞ D.toFun) {u : WkpU d 1 2 U hU}
    (hu : u ∈ WkpU0 d 1 2 U hU) : D.pullbackFromB1 hS hSeq hM0 hM u ∈ WkpU0 d 1 2 S hS := by
  obtain ⟨P, hP⟩ := D.exists_pullbackCLMFromB1 hS hSeq hM0 hM (hU := hU)
  have hu' : u ∈ closure (WkpU0.baseSet d 1 2 U hU) := hu
  have himg : P '' WkpU0.baseSet d 1 2 U hU ⊆ WkpU0.baseSet d 1 2 S hS := by
    rintro _ ⟨w, ⟨φ, hφ, hwφ⟩, rfl⟩
    refine ⟨fun z => φ (D.toFun z), D.comp_toFun_mem_Cc_inftyUFromB1 hD hSeq hφ, ?_⟩
    rw [hP]
    exact (D.pullback_coeFromB1 hS hSeq hM0 hM w).trans (D.ae_comp hSeq hwφ)
  have h1 : P u ∈ closure (P '' WkpU0.baseSet d 1 2 U hU) :=
    (image_closure_subset_closure_image P.continuous) ⟨u, hu', rfl⟩
  have h2 : P u ∈ closure (WkpU0.baseSet d 1 2 S hS) := closure_mono himg h1
  rw [hP] at h2
  exact h2

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback_mem_WkpU0`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pullback_mem_WkpU0FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback_mem_WkpU0

section H2
/-- `D1 u j ∘ Ψ` as a function.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def pD1 (u : WkpU d 2 2 U hU) (j : Fin d) (z : Fin d → ℝ) : ℝ :=
  (WkpU.weakDeriv u 1 (by norm_num) (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pD1`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pD1FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pD1


/-- `D2 u j l ∘ Ψ` as a function.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def pD2 (u : WkpU d 2 2 U hU) (j l : Fin d) (z : Fin d → ℝ) : ℝ :=
  (WkpU.weakDeriv u 2 le_rfl ![j, l] : (Fin d → ℝ) → ℝ) (D.toFun z)

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pD2`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pD2FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pD2


/-- The candidate first derivative `Σ_j ∂_pΨ_j (∂_j u ∘ Ψ)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def pd1 (u : WkpU d 2 2 U hU) (p : Fin d) (z : Fin d → ℝ) : ℝ :=
  ∑ j, D.jacFromB1 p j z * D.pD1FromB1 u j z

/-- The candidate second derivative
`Σ_j (∂_q ∂_pΨ_j (∂_j u ∘ Ψ) + ∂_pΨ_j Σ_l ∂_qΨ_l (∂_{jl} u ∘ Ψ))`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def pd2 (u : WkpU d 2 2 U hU) (p q : Fin d) (z : Fin d → ℝ) : ℝ :=
  ∑ j, (partialDeriv q (D.jacFromB1 p j) z * D.pD1FromB1 u j z
    + D.jacFromB1 p j z * ∑ l, D.jacFromB1 q l z * D.pD2FromB1 u j l z)

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pd2`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pd2FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pd2


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_comp (hSeq : D.toFun ⁻¹' U = S) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (μU d U)) :
    MemLp (fun z => f (D.toFun z)) 2 (μU d S) :=
  hf.comp_measurePreserving (D.measurePreserving_restrict hSeq)

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_comp`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.memLp_compFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_comp


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_pD1 (hSeq : D.toFun ⁻¹' U = S) (u : WkpU d 2 2 U hU) (j : Fin d) :
    MemLp (D.pD1FromB1 u j) 2 (μU d S) :=
  D.memLp_compFromB1 hSeq (WkpU.weakDeriv_memLp u 1 _ _)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_pD2 (hSeq : D.toFun ⁻¹' U = S) (u : WkpU d 2 2 U hU) (j l : Fin d) :
    MemLp (D.pD2FromB1 u j l) 2 (μU d S) :=
  D.memLp_compFromB1 hSeq (WkpU.weakDeriv_memLp u 2 _ _)

/-- Bounded continuous multipliers preserve `L²(S)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_bdd_mul_of_bound (hS : IsOpen S) {c f : (Fin d → ℝ) → ℝ} {K : ℝ} (hc : Continuous c)
    (hK : ∀ z ∈ S, |c z| ≤ K) (hf : MemLp f 2 (μU d S)) :
    MemLp (fun z => c z * f z) 2 (μU d S) := by
  refine MemLp.of_le (hf.const_mul K) (hc.aestronglyMeasurable.mul hf.1) ?_
  have hae : ∀ᵐ z ∂(μU d S), z ∈ S := ae_restrict_mem hS.measurableSet
  filter_upwards [hae] with z hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hK z hz).trans (le_abs_self K)) (abs_nonneg _)

/-- Continuous functions are bounded on a bounded set.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_bound_on (hSb : Bornology.IsBounded S) {c : (Fin d → ℝ) → ℝ} (hc : Continuous c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ S, |c z| ≤ K := by
  obtain ⟨K, hK⟩ := hSb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun z hz =>
    (Real.norm_eq_abs _ ▸ hK z (subset_closure hz)).trans (le_max_left _ _)⟩

/-- `D1 (derivElem u j)` composed with `Ψ` is `pD2 u j l` a.e. on `S`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem derivElem_comp_ae (hSeq : D.toFun ⁻¹' U = S) (u : WkpU d 2 2 U hU) (j l : Fin d) :
    (fun z => (WkpU.weakDeriv (WkpU.derivElem u j) 1 le_rfl (fun _ => l) : (Fin d → ℝ) → ℝ)
      (D.toFun z)) =ᵐ[μU d S] D.pD2FromB1 u j l := by
  have h := WkpU.weakDeriv_derivElem_ae u j 1 le_rfl (fun _ => l)
  have hcons : (![j, l] : Fin 2 → Fin d) = Fin.cons j (fun _ : Fin 1 => l) := by
    funext i; fin_cases i <;> rfl
  have h' : (WkpU.weakDeriv (WkpU.derivElem u j) 1 le_rfl (fun _ => l) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] (WkpU.weakDeriv u 2 le_rfl ![j, l] : (Fin d → ℝ) → ℝ) := by
    refine h.trans ?_
    rw [hcons]
    exact Eventually.of_forall fun x => rfl
  exact D.ae_comp hSeq h'

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.derivElem_comp_ae`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.derivElem_comp_aeFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.derivElem_comp_ae


variable {M : ℝ} (P : PullSetting D U S M)
include P
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_pd2 (u : WkpU d 2 2 U hU) (p q : Fin d) : MemLp (D.pd2FromB1 u p q) 2 (μU d S) := by
  have hjac : ∀ i j, Continuous (D.jacFromB1 i j) := D.continuous_jacFromB1
  have hdjac : ∀ i j k, Continuous (partialDeriv k (D.jacFromB1 i j)) := fun i j k =>
    continuous_partialDeriv_infty (D.contDiff_jacFromB1 P.hD i j) k
  have hterm : ∀ j, MemLp (fun z => partialDeriv q (D.jacFromB1 p j) z * D.pD1FromB1 u j z
      + D.jacFromB1 p j z * ∑ l, D.jacFromB1 q l z * D.pD2FromB1 u j l z) 2 (μU d S) := by
    intro j
    obtain ⟨K₁, _, hK₁⟩ := exists_bound_on P.hSb (hdjac p j q)
    obtain ⟨K₂, _, hK₂⟩ := exists_bound_on P.hSb (hjac p j)
    refine (memLp_bdd_mul_of_bound P.hS (hdjac p j q) hK₁ ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pD1 (D := D)) P.hSeq u j)).add ?_
    refine memLp_bdd_mul_of_bound P.hS (hjac p j) hK₂ ?_
    have h := memLp_finsetSum' (μ := μU d S) Finset.univ fun l (_ : l ∈ Finset.univ) => by
      obtain ⟨K₃, _, hK₃⟩ := exists_bound_on P.hSb (hjac q l)
      exact memLp_bdd_mul_of_bound P.hS (hjac q l) hK₃ ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pD2 (D := D)) P.hSeq u j l)
    convert h using 1
    funext z
    simp [Finset.sum_apply]
  have h := memLp_finsetSum' (μ := μU d S) Finset.univ fun j (_ : j ∈ Finset.univ) => hterm j
  convert h using 1
  funext z
  simp [pd2, Finset.sum_apply]

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pd2`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.memLp_pd2FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pd2


/-- The first-order chain rule for `u ∈ H²(U)`: the weak derivative of the pullback of the `H¹`
element `toLower u` is `pd1 u p` a.e.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem weakDeriv_pullback_toLower_ae (u : WkpU d 2 2 U hU) (p : Fin d) :
    (WkpU.weakDeriv ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback (D := D)) P.hS P.hSeq P.hM0 P.hM (WkpU.toLower (Nat.le_succ 1) u)) 1 le_rfl
      (fun _ => p) : (Fin d → ℝ) → ℝ) =ᵐ[μU d S] (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pd1 (D := D)) u p := by
  have h := (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.weakDeriv_pullback_ae (D := D)) P.hS P.hSeq P.hM0 P.hM (WkpU.toLower (Nat.le_succ 1) u) p
  refine h.trans (Eventually.of_forall fun z => ?_)
  simp only [_root_.Library.Sobolev.C1MeasDiffeo.pullDerivFromB1, pullDeriv, pd1, _root_.Library.Sobolev.C1MeasDiffeo.pD1FromB1, pD1]
  rfl


/-- **The second-order chain rule** (weak form): for `φ ∈ C_c^∞(S)`,
`∫_S pd1 u p ∂_qφ = −∫_S pd2 u p q φ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_pd1_mul_partialDeriv (u : WkpU d 2 2 U hU) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d S) (p q : Fin d) :
    ∫ z in S, (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pd1 (D := D)) u p z * partialDeriv q φ z = -∫ z in S, D.pd2FromB1 u p q z * φ z := by
  have hS := P.hS
  have hSeq := P.hSeq
  have hSb := P.hSb
  have hjac : ∀ i j, ContDiff ℝ ∞ (D.jacFromB1 i j) := D.contDiff_jacFromB1 P.hD
  have hφd : Differentiable ℝ φ := hφ.2.2.differentiable (by simp)
  have hφ2 : MemLp φ 2 (μU d S) :=
    (hφ.2.2.continuous.memLp_of_hasCompactSupport (μ := volume) hφ.1).mono_measure
      Measure.restrict_le_self
  have hφq2 : MemLp (partialDeriv q φ) 2 (μU d S) :=
    ((continuous_partialDeriv_infty hφ.2.2 q).memLp_of_hasCompactSupport (μ := volume)
      (hasCompactSupport_partialDeriv' hφ.1 q)).mono_measure Measure.restrict_le_self
  -- termwise identity
  have hterm : ∀ j, ∫ z in S, D.jacFromB1 p j z * D.pD1FromB1 u j z * partialDeriv q φ z
      = -∫ z in S, (partialDeriv q (D.jacFromB1 p j) z * D.pD1FromB1 u j z
          + D.jacFromB1 p j z * ∑ l, D.jacFromB1 q l z * D.pD2FromB1 u j l z) * φ z := by
    intro j
    have hψ : (fun z => D.jacFromB1 p j z * φ z) ∈ Cc_inftyU d S :=
      ⟨hφ.1.mul_left, (tsupport_mul_subset_right (f := D.jacFromB1 p j) (g := φ)).trans hφ.2.1,
        (hjac p j).mul hφ.2.2⟩
    have hchain := D.isWeakMultiDerivU_pullLocFromB1 (p := 2) hS hSeq (WkpU.derivElem u j) q
    rw [isWeakMultiDerivU_fin_one_iff] at hchain
    have h1 := hchain _ hψ
    have c1 : ((D.pullLoc hSeq (WkpU.derivElem u j).val : Lp_locU d 1 S) : (Fin d → ℝ) → ℝ)
        =ᵐ[μU d S] (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pD1 (D := D)) u j := by
      refine (D.pullLoc_coe hSeq _).trans (Eventually.of_forall fun z => ?_)
      rfl
    have c2 : (((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullDerivClass (D := D)) hS hSeq (WkpU.derivElem u j) q : Lp_locU d 1 S) :
        (Fin d → ℝ) → ℝ) =ᵐ[μU d S] fun z => ∑ l, (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.jac (D := D)) q l z * (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pD2 (D := D)) u j l z := by
      refine (D.pullDerivClass_coeFromB1 hS hSeq _ q).trans ?_
      have hl : ∀ l, (fun z => (WkpU.weakDeriv (WkpU.derivElem u j) 1 le_rfl (fun _ => l) :
          (Fin d → ℝ) → ℝ) (D.toFun z)) =ᵐ[μU d S] D.pD2FromB1 u j l := fun l =>
        D.derivElem_comp_aeFromB1 hSeq u j l
      have hall : ∀ᵐ z ∂(μU d S), ∀ l, (WkpU.weakDeriv (WkpU.derivElem u j) 1 le_rfl (fun _ => l) :
          (Fin d → ℝ) → ℝ) (D.toFun z) = D.pD2FromB1 u j l z := ae_all_iff.mpr hl
      filter_upwards [hall] with z hz
      simp only [_root_.Library.Sobolev.C1MeasDiffeo.pullDerivFromB1, pullDeriv]
      exact sum_congr rfl fun l _ => by rw [hz l]
    have e1 : ∫ z in S, ((D.pullLoc hSeq (WkpU.derivElem u j).val : Lp_locU d 1 S) :
        (Fin d → ℝ) → ℝ) z * fderiv ℝ (fun z => D.jacFromB1 p j z * φ z) z (Pi.single q 1)
        = ∫ z in S, D.pD1FromB1 u j z * (partialDeriv q (D.jacFromB1 p j) z * φ z
            + D.jacFromB1 p j z * partialDeriv q φ z) :=
      integral_congr_ae (c1.mono fun z hz => by
        beta_reduce
        rw [hz, ← partialDeriv_mul ((hjac p j).differentiable (by simp)) hφd q z]
        rfl)
    have e2 : ∫ z in S, ((D.pullDerivClassFromB1 hS hSeq (WkpU.derivElem u j) q : Lp_locU d 1 S) :
        (Fin d → ℝ) → ℝ) z * (D.jacFromB1 p j z * φ z)
        = ∫ z in S, (∑ l, D.jacFromB1 q l z * D.pD2FromB1 u j l z) * (D.jacFromB1 p j z * φ z) :=
      integral_congr_ae (c2.mono fun z hz => by beta_reduce; rw [hz])
    rw [e1, e2] at h1
    obtain ⟨K₁, _, hK₁⟩ := exists_bound_on hSb (continuous_partialDeriv_infty (hjac p j) q)
    obtain ⟨K₂, _, hK₂⟩ := exists_bound_on hSb (hjac p j).continuous
    have hI1 : Integrable (fun z => D.pD1FromB1 u j z * (partialDeriv q (D.jacFromB1 p j) z * φ z))
        (volume.restrict S) :=
      ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pD1 (D := D)) hSeq u j).integrable_mul
        (memLp_bdd_mul_of_bound hS (continuous_partialDeriv_infty (hjac p j) q) hK₁ hφ2)
    have hI2 : Integrable (fun z => D.pD1FromB1 u j z * (D.jacFromB1 p j z * partialDeriv q φ z))
        (volume.restrict S) :=
      ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pD1 (D := D)) hSeq u j).integrable_mul
        (memLp_bdd_mul_of_bound hS (hjac p j).continuous hK₂ hφq2)
    have e3 : ∫ z in S, D.pD1FromB1 u j z * (partialDeriv q (D.jacFromB1 p j) z * φ z
        + D.jacFromB1 p j z * partialDeriv q φ z)
        = (∫ z in S, D.pD1FromB1 u j z * (partialDeriv q (D.jacFromB1 p j) z * φ z))
          + ∫ z in S, D.pD1FromB1 u j z * (D.jacFromB1 p j z * partialDeriv q φ z) := by
      rw [← integral_add hI1 hI2]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [e3] at h1
    have e4 : ∫ z in S, D.jacFromB1 p j z * D.pD1FromB1 u j z * partialDeriv q φ z
        = ∫ z in S, D.pD1FromB1 u j z * (D.jacFromB1 p j z * partialDeriv q φ z) :=
      integral_congr_ae (Eventually.of_forall fun z => by ring)
    have hsum : MemLp (fun z => ∑ l, D.jacFromB1 q l z * D.pD2FromB1 u j l z) 2 (μU d S) := by
      have h := memLp_finsetSum' (μ := μU d S) Finset.univ fun l (_ : l ∈ Finset.univ) => by
        obtain ⟨K₃, _, hK₃⟩ := exists_bound_on hSb (hjac q l).continuous
        exact memLp_bdd_mul_of_bound hS (hjac q l).continuous hK₃ ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pD2 (D := D)) hSeq u j l)
      convert h using 1
      funext z
      simp [Finset.sum_apply]
    have hI3 : Integrable (fun z => (∑ l, D.jacFromB1 q l z * D.pD2FromB1 u j l z) * (D.jacFromB1 p j z * φ z))
        (volume.restrict S) :=
      hsum.integrable_mul (memLp_bdd_mul_of_bound hS (hjac p j).continuous hK₂ hφ2)
    have e5 : ∫ z in S, (partialDeriv q (D.jacFromB1 p j) z * D.pD1FromB1 u j z
          + D.jacFromB1 p j z * ∑ l, D.jacFromB1 q l z * D.pD2FromB1 u j l z) * φ z
        = (∫ z in S, D.pD1FromB1 u j z * (partialDeriv q (D.jacFromB1 p j) z * φ z))
          + ∫ z in S, (∑ l, D.jacFromB1 q l z * D.pD2FromB1 u j l z) * (D.jacFromB1 p j z * φ z) := by
      rw [← integral_add hI1 hI3]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [e4, e5]
    linarith [h1]
  -- sum over `j`
  have hIL : ∀ j, Integrable (fun z => D.jacFromB1 p j z * D.pD1FromB1 u j z * partialDeriv q φ z)
      (volume.restrict S) := by
    intro j
    obtain ⟨K₂, _, hK₂⟩ := exists_bound_on hSb (hjac p j).continuous
    exact (memLp_bdd_mul_of_bound hS (hjac p j).continuous hK₂
      ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pD1 (D := D)) hSeq u j)).integrable_mul hφq2
  have hIR : ∀ j, Integrable (fun z => (partialDeriv q ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.jac (D := D)) p j) z * (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pD1 (D := D)) u j z
      + (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.jac (D := D)) p j z * ∑ l, D.jacFromB1 q l z * (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pD2 (D := D)) u j l z) * φ z) (volume.restrict S) := by
    intro j
    obtain ⟨K₁, _, hK₁⟩ := exists_bound_on hSb (continuous_partialDeriv_infty (hjac p j) q)
    obtain ⟨K₂, _, hK₂⟩ := exists_bound_on hSb (hjac p j).continuous
    have hsum : MemLp (fun z => ∑ l, D.jacFromB1 q l z * D.pD2FromB1 u j l z) 2 (μU d S) := by
      have h := memLp_finsetSum' (μ := μU d S) Finset.univ fun l (_ : l ∈ Finset.univ) => by
        obtain ⟨K₃, _, hK₃⟩ := exists_bound_on hSb (hjac q l).continuous
        exact memLp_bdd_mul_of_bound hS (hjac q l).continuous hK₃ ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pD2 (D := D)) hSeq u j l)
      convert h using 1
      funext z
      simp [Finset.sum_apply]
    exact ((memLp_bdd_mul_of_bound hS (continuous_partialDeriv_infty (hjac p j) q) hK₁
      ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.memLp_pD1 (D := D)) hSeq u j)).add (memLp_bdd_mul_of_bound hS (hjac p j).continuous hK₂
        hsum)).integrable_mul hφ2
  have eL : ∫ z in S, (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pd1 (D := D)) u p z * partialDeriv q φ z
      = ∑ j, ∫ z in S, D.jacFromB1 p j z * D.pD1FromB1 u j z * partialDeriv q φ z := by
    rw [← integral_finset_sum _ fun j _ => hIL j]
    exact integral_congr_ae (Eventually.of_forall fun z => by beta_reduce; unfold pd1; rw [sum_mul])
  have eR : ∫ z in S, D.pd2FromB1 u p q z * φ z
      = ∑ j, ∫ z in S, (partialDeriv q (D.jacFromB1 p j) z * D.pD1FromB1 u j z
          + D.jacFromB1 p j z * ∑ l, D.jacFromB1 q l z * D.pD2FromB1 u j l z) * φ z := by
    rw [← integral_finset_sum _ fun j _ => hIR j]
    exact integral_congr_ae (Eventually.of_forall fun z => by beta_reduce; simp only [_root_.Library.Sobolev.C1MeasDiffeo.pd2FromB1, pd2]; rw [sum_mul])
  rw [eL, eR, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => hterm j

/-- Compatibility alias for
`GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.integral_pd1_mul_partialDeriv`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.integral_pd1_mul_partialDerivFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.integral_pd1_mul_partialDeriv


/-- The `L²` class of `pd2 u p q`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def pd2Class (u : WkpU d 2 2 U hU) (p q : Fin d) : Lp_locU d 1 S :=
  ⟨(((D.memLp_pd2FromB1 P u p q).toLp _ : Lp ℝ 2 (μU d S)) : (Fin d → ℝ) →ₘ[μU d S] ℝ),
    Lp.mem_Lp_locU _⟩

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pd2Class`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pd2ClassFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pd2Class


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pd2Class_coe (u : WkpU d 2 2 U hU) (p q : Fin d) :
    ((D.pd2ClassFromB1 P u p q : Lp_locU d 1 S) : (Fin d → ℝ) → ℝ) =ᵐ[μU d S] D.pd2FromB1 u p q :=
  (D.memLp_pd2FromB1 P u p q).coeFn_toLp

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pd2Class_coe`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pd2Class_coeFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pd2Class_coe


/-- `pd2 u p q` is the weak `∂_q`-derivative of `∂_p (u ∘ Ψ)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isWeakMultiDerivU_pd2 (u : WkpU d 2 2 U hU) (p q : Fin d) :
    IsWeakMultiDerivU S (fun _ : Fin 1 => q)
      (WkpU.weakDerivClass ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback (D := D)) P.hS P.hSeq P.hM0 P.hM (WkpU.toLower (Nat.le_succ 1) u)) 1
        pnat_one_le_one (fun _ => p))
      (D.pd2ClassFromB1 P u p q) := by
  rw [isWeakMultiDerivU_fin_one_iff]
  intro φ hφ
  have c1 := (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.weakDeriv_pullback_toLower_ae (D := D)) P u p
  have c2 := D.pd2Class_coeFromB1 P u p q
  have e1 : ∫ z in S, ((WkpU.weakDerivClass ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback (D := D)) P.hS P.hSeq P.hM0 P.hM
      (WkpU.toLower (Nat.le_succ 1) u)) 1 pnat_one_le_one (fun _ => p) : Lp_locU d 1 S) :
        (Fin d → ℝ) → ℝ) z * fderiv ℝ φ z (Pi.single q 1)
      = ∫ z in S, (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pd1 (D := D)) u p z * partialDeriv q φ z :=
    integral_congr_ae (c1.mono fun z hz => by
      show (WkpU.weakDeriv ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback (D := D)) P.hS P.hSeq P.hM0 P.hM (WkpU.toLower (Nat.le_succ 1) u)) 1
        le_rfl (fun _ => p) : (Fin d → ℝ) → ℝ) z * fderiv ℝ φ z (Pi.single q 1)
        = (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pd1 (D := D)) u p z * partialDeriv q φ z
      rw [hz]
      rfl)
  have e2 : ∫ z in S, ((D.pd2ClassFromB1 P u p q : Lp_locU d 1 S) : (Fin d → ℝ) → ℝ) z * φ z
      = ∫ z in S, D.pd2FromB1 u p q z * φ z :=
    integral_congr_ae (c2.mono fun z hz => by beta_reduce; rw [hz])
  rw [e1, e2]
  exact D.integral_pd1_mul_partialDerivFromB1 P u hφ p q


/-- The data for `toH2`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pullH2_data (u : WkpU d 2 2 U hU) : ∀ p q : Fin d, ∃ h : Lp_locU d 1 S,
    MemLp (h : (Fin d → ℝ) → ℝ) 2 (μU d S) ∧ IsWeakMultiDerivU S (fun _ : Fin 1 => q)
      (WkpU.weakDerivClass ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback (D := D)) P.hS P.hSeq P.hM0 P.hM (WkpU.toLower (Nat.le_succ 1) u)) 1
        pnat_one_le_one (fun _ => p)) h :=
  fun p q => ⟨D.pd2ClassFromB1 P u p q,
    (memLp_congr_ae (D.pd2Class_coeFromB1 P u p q)).mpr (D.memLp_pd2FromB1 P u p q),
    (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.isWeakMultiDerivU_pd2 (D := D)) P u p q⟩


/-- **The `H²` pullback** `u ∘ Ψ ∈ H²(S)` of `u ∈ H²(U)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def pullH2 (u : WkpU d 2 2 U hU) : WkpU d 2 2 S P.hS :=
  toH2 ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback (D := D)) P.hS P.hSeq P.hM0 P.hM (WkpU.toLower (Nat.le_succ 1) u)) ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullH2_data (D := D)) P u)

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullH2`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pullH2FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullH2


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pullH2_toLower (u : WkpU d 2 2 U hU) :
    WkpU.toLower (Nat.le_succ 1) (D.pullH2FromB1 P u)
      = (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback (D := D)) P.hS P.hSeq P.hM0 P.hM (WkpU.toLower (Nat.le_succ 1) u) :=
  toLower_toH2 _ _

/-- First-order chain rule for the `H²` pullback.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem weakDeriv_pullH2_one_ae (u : WkpU d 2 2 U hU) (p : Fin d) :
    (WkpU.weakDeriv (D.pullH2FromB1 P u) 1 (by norm_num) (fun _ => p) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d S] (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pd1 (D := D)) u p := by
  have h : (WkpU.weakDeriv (D.pullH2FromB1 P u) 1 (by norm_num) (fun _ => p) : (Fin d → ℝ) → ℝ)
      = (WkpU.weakDeriv (WkpU.toLower (Nat.le_succ 1) (D.pullH2FromB1 P u)) 1 le_rfl (fun _ => p) :
        (Fin d → ℝ) → ℝ) := rfl
  rw [h, pullH2_toLower]
  exact (_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.weakDeriv_pullback_toLower_ae (D := D)) P u p


/-- **Second-order chain rule** for the `H²` pullback.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem weakDeriv_pullH2_two_ae (u : WkpU d 2 2 U hU) (p q : Fin d) :
    (WkpU.weakDeriv (D.pullH2FromB1 P u) 2 le_rfl ![p, q] : (Fin d → ℝ) → ℝ) =ᵐ[μU d S] D.pd2FromB1 u p q := by
  have h := weakDeriv_toH2_ae ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullback (D := D)) P.hS P.hSeq P.hM0 P.hM (WkpU.toLower (Nat.le_succ 1) u))
    ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullH2_data (D := D)) P u) ![p, q] ((_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.isWeakMultiDerivU_pd2 (D := D)) P u p q)
  exact h.trans (D.pd2Class_coeFromB1 P u p q)


/-- The `H²` pullback of an `H² ∩ H¹₀` function lies in `H¹₀`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pullH2_toLower_mem_WkpU0 {u : WkpU d 2 2 U hU}
    (hu : WkpU.toLower (Nat.le_succ 1) u ∈ WkpU0 d 1 2 U hU) :
    WkpU.toLower (Nat.le_succ 1) (D.pullH2FromB1 P u) ∈ WkpU0 d 1 2 S P.hS := by
  rw [_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullH2_toLower]
  exact D.pullback_mem_WkpU0FromB1 P.hS P.hSeq P.hM0 P.hM P.hD hu

/-- Compatibility alias for
`GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullH2_toLower_mem_WkpU0`. -/
private noncomputable abbrev _root_.Library.Sobolev.C1MeasDiffeo.pullH2_toLower_mem_WkpU0FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.C1MeasDiffeo.pullH2_toLower_mem_WkpU0


end H2
end C1MeasDiffeo
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingLocalEstimate.lean`
open MeasureTheory Set Filter Topology Finset Matrix Sobolev Sobolev.OddReflection Sobolev.C1MeasDiffeo
open scoped ENNReal ContDiff
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingLocalization.lean`
open MeasureTheory Set Filter Topology Finset Matrix Sobolev Sobolev.OddReflection Sobolev.C1MeasDiffeo
open scoped ENNReal ContDiff
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
variable {d : ℕ+}

section Predicate
variable (U : Set (Fin d → ℝ)) (hU : IsOpen U)

variable {U hU}

end Predicate

section Interior

variable {U : Set (Fin d → ℝ)}

end Interior
end Elliptic.PrincipalPairing
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ChartVolDiffeo.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff
open GeneralizedDivergenceStandalone Flattening
namespace Sobolev.ChartFlattening
open _root_.Library.Sobolev
open _root_.Library.Sobolev.ChartFlattening
variable {m : ℕ}
section SmoothBar
variable {d : ℕ+} {V : Set (Fin d → ℝ)}
end SmoothBar
section PullbackBar
variable {d : ℕ+} {U V : Set (Fin d → ℝ)} (D : VolDiffeo d)
end PullbackBar
section Chart
variable {Ω : Set (EN m)} (c : CylinderChart Ω)

end Chart
end Sobolev.ChartFlattening
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff
open GeneralizedDivergenceStandalone Flattening
namespace Sobolev.ChartFlattening
open _root_.Library.Sobolev
open _root_.Library.Sobolev.ChartFlattening
variable {m : ℕ} {Ω : Set (EN m)} (c : CylinderChart Ω)

end Sobolev.ChartFlattening
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/BoundaryC2Representative.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
open _root_.Library.Sobolev
open _root_.Library.Sobolev.DomainEN
open Sobolev.ChartFlattening
variable {m : ℕ} {Ω : Set (EN m)}
section ChartGeometry
variable (c : CylinderChart Ω)

end ChartGeometry
end Sobolev.DomainEN
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/SmoothChartPartition.lean`
open Set Filter Topology
open scoped ContDiff Manifold
namespace GeneralizedDivergenceStandalone
open _root_.Library.GeneralizedDivergenceStandalone
variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingSmoothDomains.lean`
open MeasureTheory Set Filter Topology Finset Bornology Sobolev Sobolev.ChartFlattening
  GeneralizedDivergenceStandalone Elliptic.H2Garding
open scoped ENNReal ContDiff
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
section Chart
variable {m : ℕ} {Ω : Set (EN m)}

end Chart
section Assembly
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Assembly
end Elliptic.PrincipalPairing
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingContinuousCoefficients.lean`
open MeasureTheory Set Filter Topology Finset Bornology Sobolev GeneralizedDivergenceStandalone
  Elliptic.H2Garding
open scoped ENNReal ContDiff
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
section Pointwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Pointwise
variable {d : ℕ+}

variable {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic.PrincipalPairing
end


section
open MeasureTheory Filter
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
open Elliptic.H2Garding
variable {d : ℕ+}
end Elliptic.PrincipalPairing
end

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Elliptic.PrincipalPairing
open _root_.Library.Elliptic
open Elliptic.H2Garding
variable {d : ℕ+}

end Elliptic.PrincipalPairing

namespace Elliptic.DivForm
open _root_.Library.Elliptic

variable {m : ℕ} {Ω : Set (EN m)}


end Elliptic.DivForm
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/SmoothBoundary.lean`
open scoped ContDiff
namespace GeneralizedDivergenceStandalone
open _root_.Library.GeneralizedDivergenceStandalone
variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ChainRuleLipschitz.lean`
open MeasureTheory ENNReal Filter Topology Metric
open scoped Convolution
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/DifferenceQuotients.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
/-- Translation by `h e_k`: `translate h k φ x = φ (x + h e_k)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotients.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def translate (h : ℝ) (k : Fin d) (φ : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => φ (x + Pi.single k h)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotients.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem translate_eq_comp (h : ℝ) (k : Fin d) (φ : (Fin d → ℝ) → ℝ) :
    translate h k φ = φ ∘ (Homeomorph.addRight (Pi.single k h : Fin d → ℝ)) := rfl

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotients.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem contDiff_translate {m : WithTop ℕ∞} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ m φ)
    (h : ℝ) (k : Fin d) : ContDiff ℝ m (translate h k φ) :=
  hφ.comp (contDiff_id.add contDiff_const)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotients.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem hasCompactSupport_translate {φ : (Fin d → ℝ) → ℝ} (hφ : HasCompactSupport φ)
    (h : ℝ) (k : Fin d) : HasCompactSupport (translate h k φ) := by
  rw [translate_eq_comp]
  exact hφ.comp_homeomorph _

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotients.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem tsupport_translate_subset (h : ℝ) (k : Fin d) (φ : (Fin d → ℝ) → ℝ) :
    tsupport (translate h k φ) ⊆ (fun x => x + Pi.single k h) ⁻¹' tsupport φ := by
  refine closure_minimal ?_ ((isClosed_tsupport φ).preimage (continuous_id.add continuous_const))
  intro x hx
  exact subset_tsupport φ hx

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/H1U0Lattice.lean`
open MeasureTheory ENNReal Filter Topology Set
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
variable {hU : IsOpen U} {p : ℝ≥0∞}
/-- Every `v ∈ W₀^{1,p}(U)` is the limit of a sequence of (classes of) test functions.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/H1U0Lattice.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_baseSet_seq_tendsto [Fact (1 ≤ p)] {v : WkpU d 1 p U hU}
    (hv : v ∈ WkpU0 d 1 p U hU) :
    ∃ w : ℕ → WkpU d 1 p U hU, (∀ n, w n ∈ WkpU0.baseSet d 1 p U hU) ∧
      Tendsto w atTop (𝓝 v) :=
  mem_closure_iff_seq_limit.mp hv

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/DiffeoPullback.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
namespace VolDiffeo
open _root_.Library.Sobolev.VolDiffeo
variable (D : VolDiffeo d)
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem preimage_invFun_preimage (s : Set (Fin d → ℝ)) : D.invFun ⁻¹' (D.toFun ⁻¹' s) = s := by
  ext x
  show D.toFun (D.invFun x) ∈ s ↔ x ∈ s
  rw [D.right_inv]


variable {U V : Set (Fin d → ℝ)}
section Pullback
variable {p : ENNReal} [Fact (1 ≤ p)] {hU : IsOpen U}
/-- Pulling back along `Ψ` and then along the inverse structure `D'` (`D'.toFun = Φ`) is the
identity.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pullback_pullback (D' : VolDiffeo d) (hD' : D'.toFun = D.invFun) (hV : IsOpen V)
    (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U) (hUeq : D'.toFun ⁻¹' V = U)
    (hVb : IsBounded V) (u : WkpU d 1 p U hU) :
    D'.pullback hU hUeq hVb (D.pullback hV hVeq hUb u) = u := by
  apply WkpU.ext_ae
  filter_upwards [D'.pullback_coe hU hUeq hVb (D.pullback hV hVeq hUb u),
    D'.ae_comp hUeq (D.pullback_coe hV hVeq hUb u)] with x h1 h2
  rw [h1, h2, hD', D.right_inv]

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.pullback_pullback`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.pullback_pullbackFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullback_pullback


/-- **Inverse formula**: `(∂ⱼu) ∘ Ψ = Σᵢ Nⱼᵢ ∂ᵢ(u ∘ Ψ)` a.e. on `V`, with `Nⱼᵢ(z) = ∂ⱼΦᵢ(Ψ z)`
the coefficients of the inverse structure `D'` (`D'.toFun = Φ`).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem weakDeriv_comp_eq_sum (D' : VolDiffeo d) (hD' : D'.toFun = D.invFun) (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    (hUeq : D'.toFun ⁻¹' V = U) (hVb : IsBounded V) (u : WkpU d 1 p U hU) (j : Fin d) :
    (fun z => (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z))
      =ᵐ[μU d V] fun z => ∑ i, D'.coef j i z
        * (WkpU.weakDeriv (D.pullback hV hVeq hUb u) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) z := by
  have h := D'.weakDeriv_pullback_ae hU hUeq hVb (D.pullback hV hVeq hUb u) j
  rw [D.pullback_pullbackFromB1 D' hD' hV hVeq hUb hUeq hVb u] at h
  have h2 := D.ae_comp hVeq h
  refine h2.trans (ae_of_all _ fun z => ?_)
  simp only [pullDeriv, hD', D.left_inv]

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.weakDeriv_comp_eq_sum`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.weakDeriv_comp_eq_sumFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.weakDeriv_comp_eq_sum


end Pullback
section Norm
variable {hU : IsOpen U}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullback.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem continuous_pullback (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U) :
    Continuous (D.pullback (p := 2) hV hVeq hUb : WkpU d 1 2 U hU → WkpU d 1 2 V hV) :=
  (D.pullbackCLM hV hVeq hUb).continuous

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.continuous_pullback`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.continuous_pullbackFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.continuous_pullback


end Norm
end VolDiffeo
end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
section Integrability
variable {V : Set (Fin d → ℝ)}
/-- A continuous function is a.e. bounded on a bounded open set.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_ae_bound_of_continuous_muU (hV : IsOpen V) (hVb : IsBounded V)
    {a : (Fin d → ℝ) → ℝ} (ha : Continuous a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂(μU d V), ‖a z‖ ≤ K := by
  obtain ⟨K, hK⟩ := hVb.isCompact_closure.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  exact (ae_restrict_iff' hV.measurableSet).mpr
    (ae_of_all _ fun z hz => (hK z (subset_closure hz)).trans (le_max_left _ _))

/-- `a w₁ w₂` is integrable for `a` continuous and `w₁, w₂ ∈ L²(V)`, `V` bounded.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integrable_cont_mul_mul_memLp (hV : IsOpen V) (hVb : IsBounded V) {a : (Fin d → ℝ) → ℝ}
    (ha : Continuous a) {w₁ w₂ : (Fin d → ℝ) → ℝ} (hw₁ : MemLp w₁ 2 (μU d V))
    (hw₂ : MemLp w₂ 2 (μU d V)) :
    Integrable (fun z => a z * w₁ z * w₂ z) (μU d V) := by
  obtain ⟨K, -, hK⟩ := exists_ae_bound_of_continuous_muU hV hVb ha
  have h12 : Integrable (fun z => w₁ z * w₂ z) (μU d V) := hw₁.integrable_mul hw₂
  have h := h12.bdd_mul ha.aestronglyMeasurable hK
  exact h.congr (ae_of_all _ fun z => by simp only [mul_assoc])

/-- `a w` is integrable for `a` continuous and `w ∈ L²(V)`, `V` bounded.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integrable_cont_mul_memLp (hV : IsOpen V) (hVb : IsBounded V) {a : (Fin d → ℝ) → ℝ}
    (ha : Continuous a) {w : (Fin d → ℝ) → ℝ} (hw : MemLp w 2 (μU d V)) :
    Integrable (fun z => a z * w z) (μU d V) := by
  obtain ⟨K, -, hK⟩ := exists_ae_bound_of_continuous_muU hV hVb ha
  haveI : IsFiniteMeasure (μU d V) := ⟨measure_lt_top_of_isBounded hVb⟩
  exact (hw.integrable one_le_two).bdd_mul ha.aestronglyMeasurable hK

end Integrability
section Forms
variable {V : Set (Fin d → ℝ)}
/-- `∂ᵢu` as a function, for `u ∈ H¹(V)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
abbrev wdV {hV : IsOpen V} (u : WkpU d 1 2 V hV) (i : Fin d) : (Fin d → ℝ) → ℝ :=
  (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)

/-- The divergence-form bilinear expression
`Σᵢₗ ∫ Aᵢₗ ∂ᵢu ∂ₗv + Σᵢ ∫ bᵢ u ∂ᵢv + Σᵢ ∫ cᵢ ∂ᵢu v + ∫ e u v` on `H¹(V)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def naturalForm (hV : IsOpen V) (A : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (b c : Fin d → (Fin d → ℝ) → ℝ) (e : (Fin d → ℝ) → ℝ) (u v : WkpU d 1 2 V hV) : ℝ :=
  (∑ i, ∑ l, ∫ z, A i l z * wdV u i z * wdV v l z ∂(μU d V))
  + (∑ i, ∫ z, b i z * (u : (Fin d → ℝ) → ℝ) z * wdV v i z ∂(μU d V))
  + (∑ i, ∫ z, c i z * wdV u i z * (v : (Fin d → ℝ) → ℝ) z ∂(μU d V))
  + ∫ z, e z * (u : (Fin d → ℝ) → ℝ) z * (v : (Fin d → ℝ) → ℝ) z ∂(μU d V)

/-- The right-hand side `∫ F v + Σᵢ ∫ Gᵢ ∂ᵢv`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def naturalRHS (hV : IsOpen V) (F : (Fin d → ℝ) → ℝ) (G : Fin d → (Fin d → ℝ) → ℝ)
    (v : WkpU d 1 2 V hV) : ℝ :=
  (∫ z, F z * (v : (Fin d → ℝ) → ℝ) z ∂(μU d V)) + ∑ i, ∫ z, G i z * wdV v i z ∂(μU d V)

/-- **Natural weak solution**: `naturalForm u v = naturalRHS v` for every test function `v ∈ W`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def IsNaturalWeakSolution (hV : IsOpen V) (A : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (b c : Fin d → (Fin d → ℝ) → ℝ) (e F : (Fin d → ℝ) → ℝ) (G : Fin d → (Fin d → ℝ) → ℝ)
    (W : Set (WkpU d 1 2 V hV)) (u : WkpU d 1 2 V hV) : Prop :=
  ∀ v ∈ W, naturalForm hV A b c e u v = naturalRHS hV F G v

end Forms
namespace VolDiffeo
open _root_.Library.Sobolev.VolDiffeo
variable {U V : Set (Fin d → ℝ)} (D D' : VolDiffeo d) {hU : IsOpen U}
/-- The transported matrix coefficients `Ãᵢₗ = Σⱼₖ (Aⱼₖ ∘ Ψ) Nⱼᵢ Nₖₗ`, `N = D'.coef`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def pullMat (A : Fin d → Fin d → (Fin d → ℝ) → ℝ) (i l : Fin d) (z : Fin d → ℝ) : ℝ :=
  ∑ j, ∑ k, A j k (D.toFun z) * D'.coef j i z * D'.coef k l z

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.pullMat`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.pullMatFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullMat


/-- The transported vector coefficients `b̃ᵢ = Σⱼ (bⱼ ∘ Ψ) Nⱼᵢ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def pullVec (b : Fin d → (Fin d → ℝ) → ℝ) (i : Fin d) (z : Fin d → ℝ) : ℝ :=
  ∑ j, b j (D.toFun z) * D'.coef j i z

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.pullVec`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.pullVecFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullVec


/-- The transported scalar coefficient `e ∘ Ψ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def pullScalar (e : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) : ℝ := e (D.toFun z)

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.pullScalar`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.pullScalarFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullScalar


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem continuous_pullMat {A : Fin d → Fin d → (Fin d → ℝ) → ℝ} (hA : ∀ j k, Continuous (A j k))
    (i l : Fin d) : Continuous (D.pullMatFromB1 D' A i l) :=
  continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
    (((hA j k).comp D.continuous_toFun).mul (D'.continuous_coef j i)).mul (D'.continuous_coef k l)


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem continuous_pullVec {b : Fin d → (Fin d → ℝ) → ℝ} (hb : ∀ j, Continuous (b j)) (i : Fin d) :
    Continuous ((_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullVec (D := D)) D' b i) :=
  continuous_finsetSum _ fun j _ => ((hb j).comp D.continuous_toFun).mul (D'.continuous_coef j i)


/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem continuous_pullScalar {e : (Fin d → ℝ) → ℝ} (he : Continuous e) :
    Continuous ((_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullScalar (D := D)) e) :=
  he.comp D.continuous_toFun

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.continuous_pullScalar`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.continuous_pullScalarFromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.continuous_pullScalar


section Terms
variable (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
  (hD' : D'.toFun = D.invFun) (hUeq : D'.toFun ⁻¹' V = U) (hVb : IsBounded V)
/-- `T4`: `∫_U a u v = ∫_V (a ∘ Ψ) ũ ṽ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_pullback_T4 (a : (Fin d → ℝ) → ℝ) (u v : WkpU d 1 2 U hU) :
    ∫ x, a x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)
      = ∫ z, (_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullScalar (D := D)) a z * (D.pullback hV hVeq hUb u : (Fin d → ℝ) → ℝ) z
          * (D.pullback hV hVeq hUb v : (Fin d → ℝ) → ℝ) z ∂(μU d V) := by
  rw [← D.setIntegral_comp hVeq
    fun x => a x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x]
  refine integral_congr_ae ?_
  filter_upwards [D.pullback_coe hV hVeq hUb u, D.pullback_coe hV hVeq hUb v] with z h1 h2
  rw [h1, h2]
  rfl

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.integral_pullback_T4`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.integral_pullback_T4FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.integral_pullback_T4


/-- `∫_U F v = ∫_V (F ∘ Ψ) ṽ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_pullback_T0 (F : (Fin d → ℝ) → ℝ) (v : WkpU d 1 2 U hU) :
    ∫ x, F x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)
      = ∫ z, (_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullScalar (D := D)) F z * (D.pullback hV hVeq hUb v : (Fin d → ℝ) → ℝ) z ∂(μU d V) := by
  rw [← D.setIntegral_comp hVeq fun x => F x * (v : (Fin d → ℝ) → ℝ) x]
  refine integral_congr_ae ?_
  filter_upwards [D.pullback_coe hV hVeq hUb v] with z h1
  rw [h1]
  rfl

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.integral_pullback_T0`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.integral_pullback_T0FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.integral_pullback_T0


include hD' hUeq hVb in
/-- `T3`: `∫_U a ∂ⱼu v = Σᵢ ∫_V (a ∘ Ψ) Nⱼᵢ ∂ᵢũ ṽ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_pullback_T3 {a : (Fin d → ℝ) → ℝ} (ha : Continuous a) (u v : WkpU d 1 2 U hU)
    (j : Fin d) :
    ∫ x, a x * wdV u j x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)
      = ∑ i, ∫ z, (D.pullScalarFromB1 a z * D'.coef j i z) * wdV (D.pullback hV hVeq hUb u) i z
          * (D.pullback hV hVeq hUb v : (Fin d → ℝ) → ℝ) z ∂(μU d V) := by
  have hint : ∀ i, Integrable (fun z => (D.pullScalarFromB1 a z * D'.coef j i z)
      * wdV (D.pullback hV hVeq hUb u) i z * (D.pullback hV hVeq hUb v : (Fin d → ℝ) → ℝ) z)
      (μU d V) :=
    fun i => integrable_cont_mul_mul_memLp hV hVb
      ((D.continuous_pullScalarFromB1 ha).mul (D'.continuous_coef j i))
      (WkpU.weakDeriv_memLp _ 1 le_rfl _) (WkpU.memLp _)
  rw [← D.setIntegral_comp hVeq fun x => a x * wdV u j x * (v : (Fin d → ℝ) → ℝ) x,
    ← integral_finsetSum Finset.univ fun i _ => hint i]
  refine integral_congr_ae ?_
  filter_upwards [D.pullback_coe hV hVeq hUb v,
    D.weakDeriv_comp_eq_sumFromB1 D' hD' hV hVeq hUb hUeq hVb u j] with z h1 h2
  have h2' : wdV u j (D.toFun z) = ∑ i, D'.coef j i z * wdV (D.pullback hV hVeq hUb u) i z := h2
  rw [h1, h2']
  simp only [pullScalar, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.integral_pullback_T3`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.integral_pullback_T3FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.integral_pullback_T3


include hD' hUeq hVb in
/-- `T2`: `∫_U a u ∂ₖv = Σₗ ∫_V (a ∘ Ψ) Nₖₗ ũ ∂ₗṽ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_pullback_T2 {a : (Fin d → ℝ) → ℝ} (ha : Continuous a) (u v : WkpU d 1 2 U hU)
    (k : Fin d) :
    ∫ x, a x * (u : (Fin d → ℝ) → ℝ) x * wdV v k x ∂(μU d U)
      = ∑ l, ∫ z, (D.pullScalarFromB1 a z * D'.coef k l z) * (D.pullback hV hVeq hUb u : (Fin d → ℝ) → ℝ) z
          * wdV (D.pullback hV hVeq hUb v) l z ∂(μU d V) := by
  have hint : ∀ l, Integrable (fun z => (D.pullScalarFromB1 a z * D'.coef k l z)
      * (D.pullback hV hVeq hUb u : (Fin d → ℝ) → ℝ) z * wdV (D.pullback hV hVeq hUb v) l z)
      (μU d V) :=
    fun l => integrable_cont_mul_mul_memLp hV hVb
      ((D.continuous_pullScalarFromB1 ha).mul (D'.continuous_coef k l))
      (WkpU.memLp _) (WkpU.weakDeriv_memLp _ 1 le_rfl _)
  rw [← D.setIntegral_comp hVeq fun x => a x * (u : (Fin d → ℝ) → ℝ) x * wdV v k x,
    ← integral_finsetSum Finset.univ fun l _ => hint l]
  refine integral_congr_ae ?_
  filter_upwards [D.pullback_coe hV hVeq hUb u,
    D.weakDeriv_comp_eq_sumFromB1 D' hD' hV hVeq hUb hUeq hVb v k] with z h1 h2
  have h2' : wdV v k (D.toFun z) = ∑ l, D'.coef k l z * wdV (D.pullback hV hVeq hUb v) l z := h2
  rw [h1, h2']
  simp only [pullScalar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.integral_pullback_T2`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.integral_pullback_T2FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.integral_pullback_T2


include hD' hUeq hVb in
/-- `∫_U a ∂ₖv = Σₗ ∫_V (a ∘ Ψ) Nₖₗ ∂ₗṽ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_pullback_T2' {a : (Fin d → ℝ) → ℝ} (ha : Continuous a) (v : WkpU d 1 2 U hU)
    (k : Fin d) :
    ∫ x, a x * wdV v k x ∂(μU d U)
      = ∑ l, ∫ z, (D.pullScalarFromB1 a z * D'.coef k l z) * wdV (D.pullback hV hVeq hUb v) l z ∂(μU d V) := by
  have hint : ∀ l, Integrable (fun z => (D.pullScalarFromB1 a z * D'.coef k l z)
      * wdV (D.pullback hV hVeq hUb v) l z) (μU d V) :=
    fun l => integrable_cont_mul_memLp hV hVb
      ((D.continuous_pullScalarFromB1 ha).mul (D'.continuous_coef k l))
      (WkpU.weakDeriv_memLp _ 1 le_rfl _)
  rw [← D.setIntegral_comp hVeq fun x => a x * wdV v k x,
    ← integral_finsetSum Finset.univ fun l _ => hint l]
  refine integral_congr_ae ?_
  filter_upwards [D.weakDeriv_comp_eq_sumFromB1 D' hD' hV hVeq hUb hUeq hVb v k] with z h2
  have h2' : wdV v k (D.toFun z) = ∑ l, D'.coef k l z * wdV (D.pullback hV hVeq hUb v) l z := h2
  rw [h2']
  simp only [pullScalar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.integral_pullback_T2'`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.integral_pullback_T2'FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.integral_pullback_T2'


include hD' hUeq hVb in
/-- `T1`: `∫_U a ∂ⱼu ∂ₖv = Σᵢ Σₗ ∫_V (a ∘ Ψ) Nⱼᵢ Nₖₗ ∂ᵢũ ∂ₗṽ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integral_pullback_T1 {a : (Fin d → ℝ) → ℝ} (ha : Continuous a) (u v : WkpU d 1 2 U hU)
    (j k : Fin d) :
    ∫ x, a x * wdV u j x * wdV v k x ∂(μU d U)
      = ∑ i, ∑ l, ∫ z, (D.pullScalarFromB1 a z * D'.coef j i z * D'.coef k l z)
          * wdV (D.pullback hV hVeq hUb u) i z * wdV (D.pullback hV hVeq hUb v) l z ∂(μU d V) := by
  have hint : ∀ i l, Integrable (fun z => (D.pullScalarFromB1 a z * D'.coef j i z * D'.coef k l z)
      * wdV (D.pullback hV hVeq hUb u) i z * wdV (D.pullback hV hVeq hUb v) l z) (μU d V) :=
    fun i l => integrable_cont_mul_mul_memLp hV hVb
      (((D.continuous_pullScalarFromB1 ha).mul (D'.continuous_coef j i)).mul (D'.continuous_coef k l))
      (WkpU.weakDeriv_memLp _ 1 le_rfl _) (WkpU.weakDeriv_memLp _ 1 le_rfl _)
  rw [← D.setIntegral_comp hVeq fun x => a x * wdV u j x * wdV v k x]
  have hsum : ∑ i, ∑ l, ∫ z, (D.pullScalarFromB1 a z * D'.coef j i z * D'.coef k l z)
        * wdV (D.pullback hV hVeq hUb u) i z * wdV (D.pullback hV hVeq hUb v) l z ∂(μU d V)
      = ∫ z, ∑ i, ∑ l, (D.pullScalarFromB1 a z * D'.coef j i z * D'.coef k l z)
        * wdV (D.pullback hV hVeq hUb u) i z * wdV (D.pullback hV hVeq hUb v) l z ∂(μU d V) := by
    rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun l _ => hint i l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun l _ => hint i l]
  rw [hsum]
  refine integral_congr_ae ?_
  filter_upwards [D.weakDeriv_comp_eq_sumFromB1 D' hD' hV hVeq hUb hUeq hVb u j,
    D.weakDeriv_comp_eq_sumFromB1 D' hD' hV hVeq hUb hUeq hVb v k] with z h1 h2
  have h1' : wdV u j (D.toFun z) = ∑ i, D'.coef j i z * wdV (D.pullback hV hVeq hUb u) i z := h1
  have h2' : wdV v k (D.toFun z) = ∑ l, D'.coef k l z * wdV (D.pullback hV hVeq hUb v) l z := h2
  rw [h1', h2', Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pullScalar]
  ring

/-- Compatibility alias for `GraduateBatchB1.Library.Sobolev.VolDiffeo.integral_pullback_T1`. -/
private noncomputable abbrev _root_.Library.Sobolev.VolDiffeo.integral_pullback_T1FromB1 := @_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.integral_pullback_T1


end Terms
section Transport
variable (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
  (hD' : D'.toFun = D.invFun) (hUeq : D'.toFun ⁻¹' V = U) (hVb : IsBounded V)
include hD' hUeq hVb in
/-- **Transport of the bilinear expression**: `naturalForm_U (A,b,c,e) u v
= naturalForm_V (Ã, b̃, c̃, ẽ) uP vP`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem naturalForm_pullback {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (hA : ∀ j k, Continuous (A j k)) {b c : Fin d → (Fin d → ℝ) → ℝ} (hb : ∀ j, Continuous (b j))
    (hc : ∀ j, Continuous (c j)) (e : (Fin d → ℝ) → ℝ) (u v : WkpU d 1 2 U hU) :
    naturalForm hU A b c e u v
      = naturalForm hV (D.pullMatFromB1 D' A) ((_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullVec (D := D)) D' b) ((_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullVec (D := D)) D' c) ((_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullScalar (D := D)) e)
          (D.pullback hV hVeq hUb u) (D.pullback hV hVeq hUb v) := by
  set uP := D.pullback hV hVeq hUb u
  set vP := D.pullback hV hVeq hUb v
  unfold naturalForm
  -- the `A` term
  have hAterm : ∑ j, ∑ k, ∫ x, A j k x * wdV u j x * wdV v k x ∂(μU d U)
      = ∑ i, ∑ l, ∫ z, D.pullMatFromB1 D' A i l z * wdV uP i z * wdV vP l z ∂(μU d V) := by
    have h1 : ∀ i l, ∫ z, D.pullMatFromB1 D' A i l z * wdV uP i z * wdV vP l z ∂(μU d V)
        = ∑ j, ∑ k, ∫ z, (D.pullScalarFromB1 (A j k) z * D'.coef j i z * D'.coef k l z)
            * wdV uP i z * wdV vP l z ∂(μU d V) := by
      intro i l
      have hint : ∀ j k, Integrable (fun z => (D.pullScalarFromB1 (A j k) z * D'.coef j i z * D'.coef k l z)
          * wdV uP i z * wdV vP l z) (μU d V) :=
        fun j k => integrable_cont_mul_mul_memLp hV hVb
          (((D.continuous_pullScalarFromB1 (hA j k)).mul (D'.continuous_coef j i)).mul
            (D'.continuous_coef k l))
          (WkpU.weakDeriv_memLp _ 1 le_rfl _) (WkpU.weakDeriv_memLp _ 1 le_rfl _)
      rw [← Finset.sum_congr rfl fun j _ => integral_finsetSum Finset.univ fun k _ => hint j k,
        ← integral_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun k _ => hint j k]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [pullMat, pullScalar, Finset.sum_mul]
    simp only [h1]
    set f : Fin d → Fin d → Fin d → Fin d → ℝ := fun j k i l =>
      ∫ z, (D.pullScalarFromB1 (A j k) z * D'.coef j i z * D'.coef k l z)
        * wdV uP i z * wdV vP l z ∂(μU d V) with hf
    calc ∑ j, ∑ k, ∫ x, A j k x * wdV u j x * wdV v k x ∂(μU d U)
        = ∑ j, ∑ k, ∑ i, ∑ l, f j k i l := Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ =>
              D.integral_pullback_T1FromB1 D' hV hVeq hUb hD' hUeq hVb (hA j k) u v j k
      _ = ∑ j, ∑ i, ∑ k, ∑ l, f j k i l := Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ l, f j k i l := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ l, ∑ k, f j k i l := Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ i, ∑ l, ∑ j, ∑ k, f j k i l := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  -- the `b` term
  have hbterm : ∑ k, ∫ x, b k x * (u : (Fin d → ℝ) → ℝ) x * wdV v k x ∂(μU d U)
      = ∑ l, ∫ z, D.pullVecFromB1 D' b l z * (uP : (Fin d → ℝ) → ℝ) z * wdV vP l z ∂(μU d V) := by
    have h1 : ∀ l, ∫ z, D.pullVecFromB1 D' b l z * (uP : (Fin d → ℝ) → ℝ) z * wdV vP l z ∂(μU d V)
        = ∑ k, ∫ z, (D.pullScalarFromB1 (b k) z * D'.coef k l z) * (uP : (Fin d → ℝ) → ℝ) z
            * wdV vP l z ∂(μU d V) := by
      intro l
      have hint : ∀ k, Integrable (fun z => (D.pullScalarFromB1 (b k) z * D'.coef k l z)
          * (uP : (Fin d → ℝ) → ℝ) z * wdV vP l z) (μU d V) :=
        fun k => integrable_cont_mul_mul_memLp hV hVb
          ((D.continuous_pullScalarFromB1 (hb k)).mul (D'.continuous_coef k l)) (WkpU.memLp _)
          (WkpU.weakDeriv_memLp _ 1 le_rfl _)
      rw [← integral_finsetSum Finset.univ fun k _ => hint k]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [pullVec, pullScalar, Finset.sum_mul]
    simp only [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ =>
      D.integral_pullback_T2FromB1 D' hV hVeq hUb hD' hUeq hVb (hb k) u v k
  -- the `c` term
  have hcterm : ∑ j, ∫ x, c j x * wdV u j x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)
      = ∑ i, ∫ z, D.pullVecFromB1 D' c i z * wdV uP i z * (vP : (Fin d → ℝ) → ℝ) z ∂(μU d V) := by
    have h1 : ∀ i, ∫ z, D.pullVecFromB1 D' c i z * wdV uP i z * (vP : (Fin d → ℝ) → ℝ) z ∂(μU d V)
        = ∑ j, ∫ z, (D.pullScalarFromB1 (c j) z * D'.coef j i z) * wdV uP i z
            * (vP : (Fin d → ℝ) → ℝ) z ∂(μU d V) := by
      intro i
      have hint : ∀ j, Integrable (fun z => (D.pullScalarFromB1 (c j) z * D'.coef j i z)
          * wdV uP i z * (vP : (Fin d → ℝ) → ℝ) z) (μU d V) :=
        fun j => integrable_cont_mul_mul_memLp hV hVb
          ((D.continuous_pullScalarFromB1 (hc j)).mul (D'.continuous_coef j i))
          (WkpU.weakDeriv_memLp _ 1 le_rfl _) (WkpU.memLp _)
      rw [← integral_finsetSum Finset.univ fun j _ => hint j]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [pullVec, pullScalar, Finset.sum_mul]
    simp only [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      D.integral_pullback_T3FromB1 D' hV hVeq hUb hD' hUeq hVb (hc j) u v j
  rw [hAterm, hbterm, hcterm, D.integral_pullback_T4FromB1 hV hVeq hUb e u v]

include hD' hUeq hVb in
/-- **Transport of the right-hand side**.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem naturalRHS_pullback (F : (Fin d → ℝ) → ℝ) {G : Fin d → (Fin d → ℝ) → ℝ}
    (hG : ∀ j, Continuous (G j)) (v : WkpU d 1 2 U hU) :
    naturalRHS hU F G v
      = naturalRHS hV (D.pullScalarFromB1 F) (D.pullVecFromB1 D' G) (D.pullback hV hVeq hUb v) := by
  set vP := D.pullback hV hVeq hUb v
  unfold naturalRHS
  have hGterm : ∑ k, ∫ x, G k x * wdV v k x ∂(μU d U)
      = ∑ l, ∫ z, D.pullVecFromB1 D' G l z * wdV vP l z ∂(μU d V) := by
    have h1 : ∀ l, ∫ z, D.pullVecFromB1 D' G l z * wdV vP l z ∂(μU d V)
        = ∑ k, ∫ z, (D.pullScalarFromB1 (G k) z * D'.coef k l z) * wdV vP l z ∂(μU d V) := by
      intro l
      have hint : ∀ k, Integrable (fun z => (D.pullScalarFromB1 (G k) z * D'.coef k l z) * wdV vP l z)
          (μU d V) :=
        fun k => integrable_cont_mul_memLp hV hVb
          ((D.continuous_pullScalarFromB1 (hG k)).mul (D'.continuous_coef k l))
          (WkpU.weakDeriv_memLp _ 1 le_rfl _)
      rw [← integral_finsetSum Finset.univ fun k _ => hint k]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [pullVec, pullScalar, Finset.sum_mul]
    simp only [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ =>
      D.integral_pullback_T2'FromB1 D' hV hVeq hUb hD' hUeq hVb (hG k) v k
  rw [hGterm, D.integral_pullback_T0FromB1 hV hVeq hUb F v]

include hD' hUeq hVb in
/-- **Transport of natural weak solutions**: if `u` solves the natural weak problem on `U` with
coefficients `(A, b, c, e, F, G)` and test space `W`, then `u ∘ Ψ` solves it on `V = Ψ⁻¹(U)` with
the transformed coefficients and test space `Ψ^* W`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isNaturalWeakSolution_pullback {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (hA : ∀ j k, Continuous (A j k)) {b c : Fin d → (Fin d → ℝ) → ℝ} (hb : ∀ j, Continuous (b j))
    (hc : ∀ j, Continuous (c j)) (e F : (Fin d → ℝ) → ℝ) {G : Fin d → (Fin d → ℝ) → ℝ}
    (hG : ∀ j, Continuous (G j)) {W : Set (WkpU d 1 2 U hU)} {u : WkpU d 1 2 U hU}
    (hu : IsNaturalWeakSolution hU A b c e F G W u) :
    IsNaturalWeakSolution hV (D.pullMatFromB1 D' A) ((_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullVec (D := D)) D' b) ((_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullVec (D := D)) D' c) ((_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullScalar (D := D)) e)
      (D.pullScalarFromB1 F) ((_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.pullVec (D := D)) D' G) (D.pullback hV hVeq hUb '' W) (D.pullback hV hVeq hUb u) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [← (_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.naturalForm_pullback (D := D)) D' hV hVeq hUb hD' hUeq hVb hA hb hc e u v,
    ← (_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.naturalRHS_pullback (D := D)) D' hV hVeq hUb hD' hUeq hVb F hG v]
  exact hu v hv


end Transport
end VolDiffeo
end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/RobinFlattenedChart.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
namespace Elliptic.RobinND
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
section Natural
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m) (hC1 : HasC1Boundary Ω)
end Natural
section Chart
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)

/-- The inverse of the chart shear (`toFun = Φ_c`).
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/RobinFlattenedChart.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
abbrev chartShearInv : VolDiffeo (dN m) := shearVolDiffeo (contDiff_chartGraph c hg)

end Chart
end Elliptic.RobinND
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/RobinFlatEllipticity.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff
namespace Elliptic.RobinND
open _root_.Library.Elliptic
open GeneralizedDivergenceStandalone Sobolev Sobolev.ChartFlattening
variable {m : ℕ} {Ω : Set (EN m)} (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)

end Elliptic.RobinND
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SmoothCutoffExistence.lean`
open Set
open scoped Manifold ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
end Sobolev
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
section Restrict
variable {U U' : Set (Fin d → ℝ)}

end Restrict
section GlobalMul
variable {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ}
/-- The partial derivatives of a `C_c^∞(ℝᵈ)` function are bounded.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_abs_fderiv_single_le (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (j : Fin d) : ∃ M : ℝ, ∀ x, |fderiv ℝ ζ x (Pi.single j 1)| ≤ M :=
  exists_abs_le_of_hasCompactSupport (continuous_partial hζ j) (hζc.fderiv_apply ℝ _)

/-- The product `ζ · u` of a global `C^∞` function with an `L¹_loc(U)` class.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def globalMulClass (hζ : ContDiff ℝ ∞ ζ) (u : Lp_locU d 1 U) : Lp_locU d 1 U :=
  contMul (U := U) hζ.continuous u

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem globalMulClass_coe (hζ : ContDiff ℝ ∞ ζ) (u : Lp_locU d 1 U) :
    ((globalMulClass hζ u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => ζ x * (u : (Fin d → ℝ) → ℝ) x :=
  contMul_coe _ u

/-- The candidate derivative class `ζ ∂ⱼu + (∂ⱼζ) u`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def globalMulDerivClass (hζ : ContDiff ℝ ∞ ζ) (u g : Lp_locU d 1 U) (j : Fin d) :
    Lp_locU d 1 U :=
  contMul (U := U) hζ.continuous g + contMul (U := U) (continuous_partial hζ j) u

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem globalMulDerivClass_coe (hζ : ContDiff ℝ ∞ ζ) (u g : Lp_locU d 1 U) (j : Fin d) :
    ((globalMulDerivClass hζ u g j : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => ζ x * (g : (Fin d → ℝ) → ℝ) x +
        fderiv ℝ ζ x (Pi.single j 1) * (u : (Fin d → ℝ) → ℝ) x := by
  filter_upwards [AEEqFun.coeFn_add (contMul (U := U) hζ.continuous g).1
      (contMul (U := U) (continuous_partial hζ j) u).1,
    contMul_coe (U := U) hζ.continuous g,
    contMul_coe (U := U) (continuous_partial hζ j) u] with x hadd hcg hcu
  change ((contMul (U := U) hζ.continuous g).1 +
      (contMul (U := U) (continuous_partial hζ j) u).1 : (Fin d → ℝ) →ₘ[μU d U] ℝ) x = _
  rw [hadd, Pi.add_apply, hcg, hcu]

/-- **Leibniz rule (class form)** for a global `C^∞` factor.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isWeakMultiDerivU_globalMulClass (hζ : ContDiff ℝ ∞ ζ) (u : WkpU d 1 p U hU)
    (j : Fin d) :
    IsWeakMultiDerivU U (fun _ : Fin 1 => j) (globalMulClass hζ u.val)
      (globalMulDerivClass hζ u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ => j)) j) :=
  isWeakMultiDerivU_smooth_mul hU j
    (WeakmultiderivU_spec U u.val (fun _ => j) (WkpU.hasWeakDeriv u 1 le_rfl (fun _ => j))) hζ

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_globalMulClass (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (u : Lp_locU d 1 U) (hu : MemLp (u : (Fin d → ℝ) → ℝ) p (μU d U)) :
    MemLp ((globalMulClass hζ u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_hasCompactSupport hζ.continuous hζc
  exact (memLp_congr_ae (globalMulClass_coe hζ u)).mpr
    (memLp_contMul_of_bounded hζ.continuous.aestronglyMeasurable hC hu)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_globalMulDerivClass (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (u g : Lp_locU d 1 U) (hu : MemLp (u : (Fin d → ℝ) → ℝ) p (μU d U))
    (hg : MemLp (g : (Fin d → ℝ) → ℝ) p (μU d U)) (j : Fin d) :
    MemLp ((globalMulDerivClass hζ u g j : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      p (μU d U) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_hasCompactSupport hζ.continuous hζc
  obtain ⟨C', hC'⟩ := exists_abs_fderiv_single_le hζ hζc j
  refine (memLp_congr_ae (globalMulDerivClass_coe hζ u g j)).mpr ?_
  exact (memLp_contMul_of_bounded hζ.continuous.aestronglyMeasurable hC hg).add
    (memLp_contMul_of_bounded (continuous_partial hζ j).aestronglyMeasurable hC' hu)

/-- **`ζu ∈ W^{1,p}(U)`** for `ζ ∈ C_c^∞(ℝᵈ)` and `u ∈ W^{1,p}(U)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem globalMulClass_mem_WkpU (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (u : WkpU d 1 p U hU) : globalMulClass hζ u.val ∈ WkpU d 1 p U hU :=
  mem_WkpU_one_of_weakDerivs _ (memLp_globalMulClass hζ hζc u.val (WkpU.memLp u))
    (fun j => globalMulDerivClass hζ u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ => j)) j)
    (fun j => isWeakMultiDerivU_globalMulClass hζ u j)
    (fun j => memLp_globalMulDerivClass hζ hζc u.val _ (WkpU.memLp u)
      (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => j)) j)

/-- The element `ζu ∈ W^{1,p}(U)` for a global cut-off `ζ ∈ C_c^∞(ℝᵈ)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def globalMulElem (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (u : WkpU d 1 p U hU) : WkpU d 1 p U hU :=
  ⟨globalMulClass hζ u.val, globalMulClass_mem_WkpU hζ hζc u⟩

end GlobalMul
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/TranslationContinuity.lean`
open MeasureTheory ENNReal Filter Topology Metric Set
open scoped Convolution
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/HilbertBoundedSeqWeakSubseq.lean`
open Filter Topology
open scoped InnerProductSpace

end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
/-- `U` is invariant under every translation in the `k`-th coordinate direction.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def IsTranslationInvariant (U : Set (Fin d → ℝ)) (k : Fin d) : Prop :=
  ∀ (t : ℝ) (x : Fin d → ℝ), x + Pi.single k t ∈ U ↔ x ∈ U

variable {U : Set (Fin d → ℝ)} {k : Fin d}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem IsTranslationInvariant.preimage (hinv : IsTranslationInvariant U k) (t : ℝ) :
    (fun x : Fin d → ℝ => x + Pi.single k t) ⁻¹' U = U := by
  ext x; exact hinv t x

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem IsTranslationInvariant.mem (hinv : IsTranslationInvariant U k) {x : Fin d → ℝ}
    (hx : x ∈ U) (t : ℝ) : x + Pi.single k t ∈ U := (hinv t x).mpr hx

/-- Translation in an invariant direction preserves `volume.restrict U`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem IsTranslationInvariant.measurePreserving (hinv : IsTranslationInvariant U k)
    (hU : MeasurableSet U) (t : ℝ) :
    MeasurePreserving (fun x : Fin d → ℝ => x + Pi.single k t) (μU d U) (μU d U) := by
  have h := (measurePreserving_add_right volume (Pi.single k t : Fin d → ℝ)).restrict_preimage hU
  rw [hinv.preimage t] at h
  exact h

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem measurableEmbedding_add_single (a : Fin d → ℝ) :
    MeasurableEmbedding (fun x : Fin d → ℝ => x + a) :=
  (MeasurableEquiv.addRight a).measurableEmbedding

/-- Change of variables `∫_U F(x + t eₖ) dx = ∫_U F(x) dx` for an invariant `U`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem IsTranslationInvariant.integral_comp (hinv : IsTranslationInvariant U k)
    (hU : MeasurableSet U) (t : ℝ) (F : (Fin d → ℝ) → ℝ) :
    ∫ x, F (x + Pi.single k t) ∂(μU d U) = ∫ x, F x ∂(μU d U) :=
  (hinv.measurePreserving hU t).integral_comp (measurableEmbedding_add_single _) F

/-- Shifted test functions are test functions on an invariant `U`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem IsTranslationInvariant.translate_mem_Cc_inftyU (hinv : IsTranslationInvariant U k)
    (t : ℝ) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    translate t k φ ∈ Cc_inftyU d U := by
  obtain ⟨hc, hsub, hsm⟩ := hφ
  refine ⟨hasCompactSupport_translate hc t k, ?_, contDiff_translate hsm t k⟩
  intro x hx
  exact (hinv t x).mp (hsub (tsupport_translate_subset t k φ hx))

/-- Lebesgue measure on the unit interval `(0,1]` (a probability measure).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable abbrev unitMeasure : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
instance : IsProbabilityMeasure unitMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem add_single_add_single (x : Fin d → ℝ) (a b : ℝ) :
    x + Pi.single k a + Pi.single k b = x + Pi.single k (a + b) := by
  rw [add_assoc, Pi.single_add]

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
instance instSFinite_μU : SFinite (μU d U) := by unfold μU; infer_instance

/-- `u ∈ L¹_loc(U)` times a test function is integrable on `U`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integrable_mul_test {u : (Fin d → ℝ) → ℝ}
    (hu : LocallyIntegrableOn u U volume) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    Integrable (fun x => u x * φ x) (μU d U) := by
  have h1 : IntegrableOn (fun x => u x * φ x) (tsupport φ) volume :=
    (hu.integrableOn_compact_subset hφ.2.1 hφ.1).mul_continuousOn hφ.2.2.continuous.continuousOn
      hφ.1
  have h2 : Integrable (fun x => u x * φ x) volume :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right u φ).trans (subset_tsupport φ))).mp h1
  exact h2.mono_measure Measure.restrict_le_self

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem locallyIntegrableOn_comp_add_single (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {u : (Fin d → ℝ) → ℝ} (hu : LocallyIntegrableOn u U volume) (s : ℝ) :
    LocallyIntegrableOn (fun x => u (x + Pi.single k s)) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed] at hu ⊢
  intro C hCU hC
  have hS : IsCompact ((fun x : Fin d → ℝ => x + Pi.single k s) '' C) :=
    hC.image (continuous_id.add continuous_const)
  have hSU : (fun x : Fin d → ℝ => x + Pi.single k s) '' C ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩; exact hinv.mem (hCU hx) s
  have hpre : (fun x : Fin d → ℝ => x + Pi.single k s) ⁻¹'
      ((fun x : Fin d → ℝ => x + Pi.single k s) '' C) = C :=
    Set.preimage_image_eq C (add_left_injective _)
  have hmp := (measurePreserving_add_right volume (Pi.single k s : Fin d → ℝ)).restrict_preimage
    hS.measurableSet
  rw [hpre] at hmp
  exact (hmp.integrable_comp_emb (measurableEmbedding_add_single _)).mpr (hu _ hSU hS)

section SobolevFunctions
variable {p : ℝ≥0∞} {hU : IsOpen U}
/-- The defining identity of the first weak partial derivative `∂ₖu` of `u ∈ W^{1,p}(U)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WkpU.integral_mul_fderiv_eq_neg (u : WkpU d 1 p U hU) (k : Fin d) :
    ∀ φ ∈ Cc_inftyU d U,
      ∫ x, (u : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single k 1) ∂(μU d U)
        = -∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ) x * φ x ∂(μU d U) := by
  have hspec := WeakmultiderivU_spec U u.val (fun _ : Fin 1 => k) (WkpU.hasWeakDeriv u 1 le_rfl _)
  exact (isWeakMultiDerivU_fin_one_iff k u.val _).mp hspec

end SobolevFunctions

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {k : Fin d}
/-- The translate `τ_t f = f(· + t eₖ)` of an `L¹_loc(U)` class, `U` invariant in direction `k`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def translateClassU (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (f : Lp_locU d 1 U) : Lp_locU d 1 U :=
  ⟨(f : (Fin d → ℝ) →ₘ[μU d U] ℝ).compMeasurePreserving (fun x => x + Pi.single k t)
      (hinv.measurePreserving hU.measurableSet t), by
    intro C hC hCU
    have hae : ⇑((f : (Fin d → ℝ) →ₘ[μU d U] ℝ).compMeasurePreserving (fun x => x + Pi.single k t)
        (hinv.measurePreserving hU.measurableSet t)) =ᵐ[μU d U]
        fun x => (f : (Fin d → ℝ) → ℝ) (x + Pi.single k t) :=
      AEEqFun.coeFn_compMeasurePreserving _ _
    refine (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl) hae)).mpr ?_
    have h := locallyIntegrableOn_comp_add_single hU hinv
      (LplocLocallyIntegU d 1 le_rfl U hU f.prop) t
    rw [locallyIntegrableOn_iff hU.isLocallyClosed] at h
    exact memLp_one_iff_integrable.mpr (h C hCU hC)⟩

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem translateClassU_coe (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (f : Lp_locU d 1 U) :
    ((translateClassU hU hinv t f : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => (f : (Fin d → ℝ) → ℝ) (x + Pi.single k t) :=
  AEEqFun.coeFn_compMeasurePreserving _ (hinv.measurePreserving hU.measurableSet t)

/-- **Weak derivatives commute with translation** on an invariant open set.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isWeakMultiDerivU_translateClassU (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    (t : ℝ) {n : ℕ} (s : Fin n → Fin d) {f Df : Lp_locU d 1 U}
    (hf : IsWeakMultiDerivU U s f Df) :
    IsWeakMultiDerivU U s (translateClassU hU hinv t f) (translateClassU hU hinv t Df) := by
  intro ψ hψ
  have hψ' : (fun y => ψ (y + Pi.single k (-t))) ∈ Cc_inftyU d U :=
    hinv.translate_mem_Cc_inftyU (-t) hψ
  have hD : ∀ y, iteratedFDeriv ℝ n (fun z => ψ (z + Pi.single k (-t))) y (unitSeq s)
      = iteratedFDeriv ℝ n ψ (y + Pi.single k (-t)) (unitSeq s) := by
    intro y; rw [iteratedFDeriv_comp_add_right]
  have step1 : ∫ x, ((translateClassU hU hinv t f : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x •
        iteratedFDeriv ℝ n ψ x (unitSeq s) ∂(μU d U)
      = ∫ x, (f : (Fin d → ℝ) → ℝ) (x + Pi.single k t) • iteratedFDeriv ℝ n ψ x (unitSeq s)
          ∂(μU d U) := by
    refine integral_congr_ae ?_
    filter_upwards [translateClassU_coe hU hinv t f] with x hx
    rw [hx]
  have step2 : ∫ x, (f : (Fin d → ℝ) → ℝ) (x + Pi.single k t) • iteratedFDeriv ℝ n ψ x (unitSeq s)
        ∂(μU d U)
      = ∫ y, (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n ψ (y + Pi.single k (-t)) (unitSeq s)
          ∂(μU d U) := by
    have := hinv.integral_comp hU.measurableSet t
      (fun y => (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n ψ (y + Pi.single k (-t)) (unitSeq s))
    rw [← this]
    congr 1; funext x
    rw [add_single_add_single, add_neg_cancel, Pi.single_zero, add_zero]
  have step3 : ∫ y, (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n ψ (y + Pi.single k (-t)) (unitSeq s)
        ∂(μU d U)
      = ∫ y, (f : (Fin d → ℝ) → ℝ) y •
          iteratedFDeriv ℝ n (fun z => ψ (z + Pi.single k (-t))) y (unitSeq s) ∂(μU d U) := by
    congr 1; funext y; rw [hD]
  have step4 : ∫ y, (f : (Fin d → ℝ) → ℝ) y •
        iteratedFDeriv ℝ n (fun z => ψ (z + Pi.single k (-t))) y (unitSeq s) ∂(μU d U)
      = (-1 : ℝ) ^ n • ∫ y, ψ (y + Pi.single k (-t)) • (Df : (Fin d → ℝ) → ℝ) y ∂(μU d U) :=
    (isWeakMultiDerivU_iff.mp hf) _ hψ'
  have step5 : ∫ y, ψ (y + Pi.single k (-t)) • (Df : (Fin d → ℝ) → ℝ) y ∂(μU d U)
      = ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) (x + Pi.single k t) ∂(μU d U) := by
    have := hinv.integral_comp hU.measurableSet t
      (fun y => ψ (y + Pi.single k (-t)) • (Df : (Fin d → ℝ) → ℝ) y)
    rw [← this]
    congr 1; funext x
    rw [add_single_add_single, add_neg_cancel, Pi.single_zero, add_zero]
  have step6 : ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) (x + Pi.single k t) ∂(μU d U)
      = ∫ x, ψ x • ((translateClassU hU hinv t Df : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x
          ∂(μU d U) := by
    refine integral_congr_ae ?_
    filter_upwards [translateClassU_coe hU hinv t Df] with x hx
    rw [hx]
  rw [step1, step2, step3, step4, step5, step6]

variable {m : ℕ} {p : ℝ≥0∞}
/-- The translate `τ_t u = u(· + t eₖ) ∈ W^{m,p}(U)` of `u ∈ W^{m,p}(U)`, `U` invariant.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def translateWkpU (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (u : WkpU d m p U hU) : WkpU d m p U hU :=
  ⟨translateClassU hU hinv t u.val, by
    refine ⟨?_, fun n hn s => ?_⟩
    · refine (memLp_congr_ae (translateClassU_coe hU hinv t u.val)).mpr ?_
      exact (WkpU.memLp u).comp_measurePreserving (hinv.measurePreserving hU.measurableSet t)
    · have hIs := isWeakMultiDerivU_translateClassU hU hinv t s
        (WeakmultiderivU_spec U u.val s (WkpU.hasWeakDeriv u n hn s))
      refine ⟨⟨_, hIs⟩, ?_⟩
      have huniq := WeakmultiderivU_unique hU s (translateClassU hU hinv t u.val) ⟨_, hIs⟩ _ hIs
      refine (memLp_congr_ae huniq).mpr ?_
      refine (memLp_congr_ae (translateClassU_coe hU hinv t _)).mpr ?_
      exact (WkpU.weakDeriv_memLp u n hn s).comp_measurePreserving
        (hinv.measurePreserving hU.measurableSet t)⟩

/-- The difference quotient `D_k^h u = h⁻¹ (τ_h u − u) ∈ W^{m,p}(U)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def diffQuotWkpU (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    (u : WkpU d m p U hU) : WkpU d m p U hU :=
  h⁻¹ • (translateWkpU hU hinv h u - u)

section SecondOrder
variable {hU : IsOpen U}
end SecondOrder

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/BoundaryRegularityTestFunction.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}

section DiffQuot
variable {U : Set (Fin d → ℝ)} {k : Fin d} {m : ℕ} {p : ℝ≥0∞}
end DiffQuot
section Cutoff
variable {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
/-- The square of a test function is a test function (private copy; the public lemma
`Sobolev.sq_mem_Cc_inftyU` lives in `Equations.Elliptic.DivergenceForm.CaccioppoliWkpU`,
which is downstream of this module).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/BoundaryRegularityTestFunction.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem sq_mem_Cc_inftyU {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) :
    (fun x => ζ x ^ 2) ∈ Cc_inftyU d U := by
  have := smooth_mul_mem_Cc_inftyU hζ.2.2 hζ
  simpa only [pow_two] using this

end Cutoff
section Chart
variable {n k : Fin d}

end Chart
section Operator
variable {U : Set (Fin d → ℝ)} {p : ℝ≥0∞}
end Operator
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ClassicalWeakDerivatives.lean`
open MeasureTheory Set
open scoped ENNReal
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
/-- `fderiv η x v = 0` outside `tsupport η`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem fderiv_apply_eq_zero_of_notMem_tsupport_vec {η : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hx : x ∉ tsupport η) (v : Fin d → ℝ) : fderiv ℝ η x v = 0 := by
  rw [image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)]
  rfl

/-- `tsupport (∂ⱼη) ⊆ tsupport η`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem tsupport_fderiv_single_subset (η : (Fin d → ℝ) → ℝ) (j : Fin d) :
    tsupport (fun x => fderiv ℝ η x (Pi.single j 1)) ⊆ tsupport η :=
  closure_minimal (fun x hx => by
    by_contra h
    exact hx (fderiv_apply_eq_zero_of_notMem_tsupport_vec h _)) (isClosed_tsupport η)

section Transfer
variable {U₁ U₂ W : Set (Fin d → ℝ)} {p : ℝ≥0∞}
/-- Integrals over `U₁` and `U₂` agree for integrands vanishing off `W`, when `U₁ ∩ W = U₂ ∩ W`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem setIntegral_eq_of_inter_eq (hW : MeasurableSet W) (hUW : U₁ ∩ W = U₂ ∩ W)
    {g : (Fin d → ℝ) → ℝ} (hg : ∀ x, x ∉ W → g x = 0) :
    ∫ x in U₁, g x = ∫ x in U₂, g x := by
  have hind : g = W.indicator g := by
    funext x
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hg x hx]
  rw [hind, integral_indicator hW, integral_indicator hW, Measure.restrict_restrict hW,
    Measure.restrict_restrict hW, inter_comm W U₁, hUW, inter_comm]

/-- A smooth function supported in `W` times a test function on `U₂` is a test function on `U₁`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem mul_mem_Cc_inftyU_of_tsupport_subset (hUW : U₁ ∩ W = U₂ ∩ W) {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψW : tsupport ψ ⊆ W) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U₂) : (fun x => ψ x * φ x) ∈ Cc_inftyU d U₁ := by
  refine ⟨hφ.1.mul_left, fun x hx => ?_, hψ.mul hφ.2.2⟩
  have h1 : x ∈ tsupport ψ := tsupport_mul_subset_left hx
  have h2 : x ∈ tsupport φ := tsupport_mul_subset_right hx
  have : x ∈ U₂ ∩ W := ⟨hφ.2.1 h2, hψW h1⟩
  rw [← hUW] at this
  exact this.1

variable [Fact (1 ≤ p)]
/-- The `L¹_loc(U₂)` class of `1_{U₁} f` for `f ∈ Lᵖ(U₁)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def transferClass (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {f : (Fin d → ℝ) →ₘ[μU d U₁] ℝ} (hf : MemLp f p (μU d U₁)) : Lp_locU d 1 U₂ :=
  restrictClassTo hU₂ (subset_univ _) (zeroExtClass hU₁ hf)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem transferClass_coe (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {f : (Fin d → ℝ) →ₘ[μU d U₁] ℝ} (hf : MemLp f p (μU d U₁)) :
    ((transferClass hU₁ hU₂ hf : (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U₂] U₁.indicator f := by
  refine (restrictClassTo_coe hU₂ (subset_univ _) _).trans ?_
  exact ae_restrict_of_ae_restrict_of_subset (subset_univ U₂) (zeroExtClass_coe hU₁ hf)

/-- `transferClass_coe` with a representative of `f`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem transferClass_coe_of_ae_eq (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {f : (Fin d → ℝ) →ₘ[μU d U₁] ℝ} (hf : MemLp f p (μU d U₁)) {g : (Fin d → ℝ) → ℝ}
    (hfg : (f : (Fin d → ℝ) → ℝ) =ᵐ[μU d U₁] g) :
    ((transferClass hU₁ hU₂ hf : (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U₂] U₁.indicator g := by
  refine (transferClass_coe hU₁ hU₂ hf).trans ?_
  exact ae_restrict_of_ae_restrict_of_subset (subset_univ U₂) (indicator_ae_eq_of_ae_eq_muU hU₁ hfg)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem eLpNorm_transferClass_le (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {f : (Fin d → ℝ) →ₘ[μU d U₁] ℝ} (hf : MemLp f p (μU d U₁)) :
    eLpNorm ((transferClass hU₁ hU₂ hf : (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ) p
      (μU d U₂) ≤ eLpNorm f p (μU d U₁) := by
  rw [eLpNorm_congr_ae (transferClass_coe hU₁ hU₂ hf)]
  calc eLpNorm (U₁.indicator f) p (μU d U₂)
      ≤ eLpNorm (U₁.indicator f) p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm f p (μU d U₁) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hU₁.measurableSet]; rfl

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_transferClass (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {f : (Fin d → ℝ) →ₘ[μU d U₁] ℝ} (hf : MemLp f p (μU d U₁)) :
    MemLp ((transferClass hU₁ hU₂ hf : (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ) p
      (μU d U₂) := by
  refine ⟨(transferClass hU₁ hU₂ hf : (Fin d → ℝ) →ₘ[μU d U₂] ℝ).aestronglyMeasurable, ?_⟩
  exact (eLpNorm_transferClass_le hU₁ hU₂ hf).trans_lt hf.eLpNorm_lt_top

variable (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hW : IsOpen W) (hUW : U₁ ∩ W = U₂ ∩ W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
  (hηW : tsupport η ⊆ W)
include hηc in
/-- The `Lᵖ(U₁)` class `η u`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_globalMulClass_val (u : WkpU d 1 p U₁ hU₁) :
    MemLp ((globalMulClass hη u.val : (Fin d → ℝ) →ₘ[μU d U₁] ℝ) : (Fin d → ℝ) → ℝ) p
      (μU d U₁) :=
  memLp_globalMulClass hη hηc u.val (WkpU.memLp u)

include hηc in
/-- The `Lᵖ(U₁)` class `η ∂ⱼu + ∂ⱼη u`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_globalMulDerivClass_val (u : WkpU d 1 p U₁ hU₁) (j : Fin d) :
    MemLp ((globalMulDerivClass hη u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ => j)) j :
      (Fin d → ℝ) →ₘ[μU d U₁] ℝ) : (Fin d → ℝ) → ℝ) p (μU d U₁) :=
  memLp_globalMulDerivClass hη hηc u.val _ (WkpU.memLp u)
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => j)) j

include hW hUW hηW in
/-- **Weak derivative of the transferred function**: `∂ⱼ(1_{U₁} η u) = 1_{U₁}(η ∂ⱼu + ∂ⱼη u)`
weakly on `U₂`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isWeakMultiDerivU_transferClass (u : WkpU d 1 p U₁ hU₁) (j : Fin d) :
    IsWeakMultiDerivU U₂ (fun _ : Fin 1 => j)
      (transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u))
      (transferClass hU₁ hU₂ (memLp_globalMulDerivClass_val hU₁ hη hηc u j)) := by
  rw [isWeakMultiDerivU_fin_one_iff]
  intro φ hφ
  set u₀ : (Fin d → ℝ) → ℝ := (u : (Fin d → ℝ) → ℝ)
  set Du : (Fin d → ℝ) → ℝ := (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)
  have hcoe₀ := transferClass_coe_of_ae_eq hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u)
    (globalMulClass_coe hη u.val)
  have hcoe₁ := transferClass_coe_of_ae_eq hU₁ hU₂
    (memLp_globalMulDerivClass_val hU₁ hη hηc u j) (globalMulDerivClass_coe hη u.val _ j)
  -- the two integrands on `U₂`, as functions vanishing off `W`
  have hmemW : ∀ x ∈ U₂, x ∈ W → x ∈ U₁ := fun x hx hxW => by
    have : x ∈ U₂ ∩ W := ⟨hx, hxW⟩
    rw [← hUW] at this
    exact this.1
  have hη0 : ∀ x, x ∉ W → η x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hηW h)
  have hDη0 : ∀ x, x ∉ W → fderiv ℝ η x (Pi.single j 1) = 0 := fun x hx =>
    fderiv_apply_eq_zero_of_notMem_tsupport_vec (fun h => hx (hηW h)) _
  set T₀ : (Fin d → ℝ) → ℝ := ((transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u) :
    (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ)
  set T₁ : (Fin d → ℝ) → ℝ := ((transferClass hU₁ hU₂
    (memLp_globalMulDerivClass_val hU₁ hη hηc u j) : (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ)
  have e₀ : (fun x => T₀ x * fderiv ℝ φ x (Pi.single j 1)) =ᵐ[μU d U₂]
      fun x => U₁.indicator (fun y => η y * u₀ y) x * fderiv ℝ φ x (Pi.single j 1) :=
    hcoe₀.mono fun x hx => by dsimp only; rw [hx]
  have e₁ : (fun x => T₁ x * φ x) =ᵐ[μU d U₂]
      fun x => U₁.indicator (fun y => η y * Du y + fderiv ℝ η y (Pi.single j 1) * u₀ y) x * φ x :=
    hcoe₁.mono fun x hx => by dsimp only; rw [hx]; rfl
  have hL : ∫ x, T₀ x * fderiv ℝ φ x (Pi.single j 1) ∂(μU d U₂)
      = ∫ x in U₁, η x * u₀ x * fderiv ℝ φ x (Pi.single j 1) := by
    rw [integral_congr_ae e₀]
    rw [setIntegral_eq_of_inter_eq hW.measurableSet hUW
      (g := fun x => η x * u₀ x * fderiv ℝ φ x (Pi.single j 1))
      (fun x hx => by rw [hη0 x hx, zero_mul, zero_mul])]
    refine setIntegral_congr_fun hU₂.measurableSet fun x hx => ?_
    by_cases hxW : x ∈ W
    · simp only [indicator_of_mem (hmemW x hx hxW)]
    · by_cases hx₁ : x ∈ U₁
      · simp only [indicator_of_mem hx₁]
      · simp only [indicator_of_notMem hx₁, hη0 x hxW, zero_mul]
  have hR : ∫ x, T₁ x * φ x ∂(μU d U₂)
      = ∫ x in U₁, (η x * Du x + fderiv ℝ η x (Pi.single j 1) * u₀ x) * φ x := by
    rw [integral_congr_ae e₁]
    rw [setIntegral_eq_of_inter_eq hW.measurableSet hUW
      (g := fun x => (η x * Du x + fderiv ℝ η x (Pi.single j 1) * u₀ x) * φ x)
      (fun x hx => by rw [hη0 x hx, hDη0 x hx]; ring)]
    refine setIntegral_congr_fun hU₂.measurableSet fun x hx => ?_
    by_cases hxW : x ∈ W
    · simp only [indicator_of_mem (hmemW x hx hxW)]
    · by_cases hx₁ : x ∈ U₁
      · simp only [indicator_of_mem hx₁]
      · simp only [indicator_of_notMem hx₁, hη0 x hxW, hDη0 x hxW, zero_mul, add_zero]
  show (∫ x, T₀ x * fderiv ℝ φ x (Pi.single j 1) ∂(μU d U₂)) = -∫ x, T₁ x * φ x ∂(μU d U₂)
  rw [hL, hR]
  -- the weak derivative of `u` on `U₁`, tested with `ηφ ∈ C_c^∞(U₁)`
  have hψ : (fun x => η x * φ x) ∈ Cc_inftyU d U₁ :=
    mul_mem_Cc_inftyU_of_tsupport_subset hUW hη hηW hφ
  have hψ₁ : (fun x => η x * fderiv ℝ φ x (Pi.single j 1)) ∈ Cc_inftyU d U₁ :=
    mul_mem_Cc_inftyU_of_tsupport_subset hUW hη hηW (fderiv_single_mem_Cc_inftyU hφ j)
  have hψ₂ : (fun x => fderiv ℝ η x (Pi.single j 1) * φ x) ∈ Cc_inftyU d U₁ :=
    mul_mem_Cc_inftyU_of_tsupport_subset hUW (contDiff_fderiv_single hη j)
      ((tsupport_fderiv_single_subset η j).trans hηW) hφ
  have hloc : LocallyIntegrableOn u₀ U₁ volume :=
    locallyIntegrableOn_of_memLp hU₁ (Fact.out : 1 ≤ p) (WkpU.memLp u)
  have hDloc : LocallyIntegrableOn Du U₁ volume :=
    locallyIntegrableOn_of_memLp hU₁ (Fact.out : 1 ≤ p) (WkpU.weakDeriv_memLp u 1 le_rfl _)
  have hibp := WkpU.integral_mul_fderiv_eq_neg u j _ hψ
  have hfd : ∀ x, fderiv ℝ (fun x => η x * φ x) x (Pi.single j 1)
      = η x * fderiv ℝ φ x (Pi.single j 1) + fderiv ℝ η x (Pi.single j 1) * φ x := by
    intro x
    have hmul := ((hη.differentiable (by simp) x).hasFDerivAt.mul
      (hφ.2.2.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [show (fun x => η x * φ x) = η * φ from rfl, hmul]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  simp only [hfd] at hibp
  have hi1 : Integrable (fun x => u₀ x * (η x * fderiv ℝ φ x (Pi.single j 1))) (μU d U₁) :=
    integrable_mul_test hloc hψ₁
  have hi2 : Integrable (fun x => u₀ x * (fderiv ℝ η x (Pi.single j 1) * φ x)) (μU d U₁) :=
    integrable_mul_test hloc hψ₂
  have hi3 : Integrable (fun x => Du x * (η x * φ x)) (μU d U₁) := integrable_mul_test hDloc hψ
  have hsplit : ∫ x, u₀ x * (η x * fderiv ℝ φ x (Pi.single j 1) +
      fderiv ℝ η x (Pi.single j 1) * φ x) ∂(μU d U₁)
      = ∫ x, u₀ x * (η x * fderiv ℝ φ x (Pi.single j 1)) ∂(μU d U₁)
        + ∫ x, u₀ x * (fderiv ℝ η x (Pi.single j 1) * φ x) ∂(μU d U₁) := by
    rw [← integral_add hi1 hi2]
    congr 1; funext x; ring
  rw [hsplit] at hibp
  have hRsplit : ∫ x in U₁, (η x * Du x + fderiv ℝ η x (Pi.single j 1) * u₀ x) * φ x
      = ∫ x, Du x * (η x * φ x) ∂(μU d U₁)
        + ∫ x, u₀ x * (fderiv ℝ η x (Pi.single j 1) * φ x) ∂(μU d U₁) := by
    rw [← integral_add hi3 hi2]
    congr 1; funext x; ring
  rw [hRsplit]
  have : ∫ x in U₁, η x * u₀ x * fderiv ℝ φ x (Pi.single j 1)
      = ∫ x, u₀ x * (η x * fderiv ℝ φ x (Pi.single j 1)) ∂(μU d U₁) := by
    congr 1; funext x; ring
  rw [this]
  linarith [hibp]

include hW hUW hηW in
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem transferClass_mem_WkpU (u : WkpU d 1 p U₁ hU₁) :
    transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u) ∈ WkpU d 1 p U₂ hU₂ :=
  mem_WkpU_one_of_weakDerivs (hU := hU₂) (p := p)
    (transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u))
    (memLp_transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u))
    (fun j => transferClass hU₁ hU₂ (memLp_globalMulDerivClass_val hU₁ hη hηc u j))
    (fun j => isWeakMultiDerivU_transferClass hU₁ hU₂ hW hUW hη hηc hηW u j)
    (fun j => memLp_transferClass hU₁ hU₂ (memLp_globalMulDerivClass_val hU₁ hη hηc u j))

/-- **The transferred element** `1_{U₁} (η u) ∈ W^{1,p}(U₂)` for `u ∈ W^{1,p}(U₁)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def transferElem (u : WkpU d 1 p U₁ hU₁) : WkpU d 1 p U₂ hU₂ :=
  ⟨transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u),
    transferClass_mem_WkpU hU₁ hU₂ hW hUW hη hηc hηW u⟩

end Transfer
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/CaccioppoliWkpU.lean`
open MeasureTheory Set
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
open ChartFlattening
variable {d : ℕ+}

section Construction
variable {V H W : Set (Fin d → ℝ)} {k : Fin d}
  (hV : IsOpen V) (hH : IsOpen H) (hinv : IsTranslationInvariant H k) (hW : IsOpen W)
  (hVH : V ∩ W = H ∩ W) {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem contDiff_sq_of_mem_Cc_inftyU (hζ : ζ ∈ Cc_inftyU d W) : ContDiff ℝ ∞ fun x => ζ x ^ 2 :=
  hζ.2.2.pow 2

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem hasCompactSupport_sq_of_mem_Cc_inftyU (hζ : ζ ∈ Cc_inftyU d W) :
    HasCompactSupport fun x => ζ x ^ 2 :=
  (sq_mem_Cc_inftyU hζ).1

/-- `ũ = 1_V (η u) ∈ W^{1,2}(H)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable abbrev localElem (u : WkpU d 1 2 V hV) : WkpU d 1 2 H hH :=
  transferElem hV hH hW hVH hη hηc hηW u

/-- `ζ² D_k^h ũ ∈ W^{1,2}(H)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def cutDiffElem (h : ℝ) (u : WkpU d 1 2 V hV) : WkpU d 1 2 H hH :=
  globalMulElem (contDiff_sq_of_mem_Cc_inftyU hζ) (hasCompactSupport_sq_of_mem_Cc_inftyU hζ)
    (diffQuotWkpU hH hinv h (localElem hV hH hW hVH hη hηc hηW u))

/-- `w = −D_k^{−h}(ζ² D_k^h ũ) ∈ W^{1,2}(H)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def testElemH (h : ℝ) (u : WkpU d 1 2 V hV) : WkpU d 1 2 H hH :=
  -(diffQuotWkpU hH hinv (-h) (cutDiffElem hV hH hinv hW hVH hζ hη hηc hηW h u))

/-- The test function `v = 1_H (η w) ∈ W^{1,2}(V)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def tangentialTestElem (h : ℝ) (u : WkpU d 1 2 V hV) : WkpU d 1 2 V hV :=
  transferElem hH hV hW hVH.symm hη hηc hηW (testElemH hV hH hinv hW hVH hζ hη hηc hηW h u)

variable {δ : ℝ} {N : Set (Fin d → ℝ)} (hN : IsOpen N)
  (hζN : Metric.cthickening δ (tsupport ζ) ⊆ N) (hNW : N ⊆ W) (hηN : EqOn η 1 N)

end Construction
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/TangentialPointwiseBound.lean`
open Finset
namespace Sobolev
open _root_.Library.Sobolev

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/Calculus/PartitionOfUnity.lean`
open Set Filter Topology Metric MeasureTheory Function
open scoped Convolution ContDiff
namespace SmoothCutoff
open _root_.Library.SmoothCutoff
section Topological
variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {O : Set X}
end Topological
section Mollified
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E)) (μ : Measure E) (W : Set E)
  [μ.IsAddHaarMeasure]

variable {φ μ W}

end Mollified
section Cutoff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end Cutoff
end SmoothCutoff
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/TangentialDiffQuotEstimate.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}

section L2
variable {U : Set (Fin d → ℝ)} {k : Fin d}

end L2
section Pairing
variable {V H : Set (Fin d → ℝ)}

end Pairing

section Estimate
open ChartFlattening
variable {V H W : Set (Fin d → ℝ)} {k : Fin d}
  (hV : IsOpen V) (hVb : IsBounded V) (hH : IsOpen H) (hinv : IsTranslationInvariant H k)
  (hW : IsOpen W) (hVH : V ∩ W = H ∩ W) {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
  {δ : ℝ} {N : Set (Fin d → ℝ)} (hN : IsOpen N)
  (hζN : Metric.cthickening δ (tsupport ζ) ⊆ N) (hNW : N ⊆ W) (hηN : EqOn η 1 N)

end Estimate
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/ConvexSubsolutionsLocal.lean`
open MeasureTheory Filter Topology Set Sobolev
open scoped ENNReal
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

section testElem
variable {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
end testElem
section integrability
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ}
  {p : Fin d → (Fin d → ℝ) → ℝ} {K : Set (Fin d → ℝ)}
end integrability
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ}
  {p : Fin d → (Fin d → ℝ) → ℝ}
end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/TangentialSecondDerivChart.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
open ChartFlattening
variable {d : ℕ+}

section Window
variable {V H W : Set (Fin d → ℝ)} {k : Fin d}
end Window
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WeakDerivativePermutation.lean`
open MeasureTheory
open scoped ENNReal
namespace MultiIndex
open _root_.Library.MultiIndex
variable {m n : ℕ}
end MultiIndex
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

section NaturalOrder
open scoped ContDiff
end NaturalOrder
variable {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞}
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/NormalSecondDerivChart.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

section Main
variable (hU : IsOpen U) (hUb : IsBounded U)
end Main
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/RobinFlatH2.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff ENNReal
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U U' : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
end Sobolev
namespace Elliptic.RobinND
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

section Main
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)
  (hm : 0 < m) (hC1 : HasC1Boundary Ω)
end Main
end Elliptic.RobinND
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/LocalNaturalWeakSolution.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {V : Set (Fin d → ℝ)}

variable {hV : IsOpen V} {W : Set (Fin d → ℝ)} {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
  {b c : Fin d → (Fin d → ℝ) → ℝ} {e F : (Fin d → ℝ) → ℝ} {G : Fin d → (Fin d → ℝ) → ℝ}
  {u : WkpU d 1 2 V hV}

section Tangential
variable {H : Set (Fin d → ℝ)} {k : Fin d}
  (hH : IsOpen H) (hinv : IsTranslationInvariant H k) (hW : IsOpen W) (hVH : V ∩ W = H ∩ W)
  {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
  {δ : ℝ} {N : Set (Fin d → ℝ)} (hN : IsOpen N)
  (hζN : Metric.cthickening δ (tsupport ζ) ⊆ N) (hNW : N ⊆ W) (hηN : EqOn η 1 N)

end Tangential

end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/TangentialDiffQuotEstimateSobolev.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}

section Estimate
open ChartFlattening
variable {V H W : Set (Fin d → ℝ)} {k : Fin d}
  (hV : IsOpen V) (hH : IsOpen H) (hinv : IsTranslationInvariant H k)
  (hW : IsOpen W) (hVH : V ∩ W = H ∩ W) {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
  {δ : ℝ} {N : Set (Fin d → ℝ)} (hN : IsOpen N)
  (hζN : Metric.cthickening δ (tsupport ζ) ⊆ N) (hNW : N ⊆ W) (hηN : EqOn η 1 N)

end Estimate
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/TangentialSecondDerivChartSobolev.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
open ChartFlattening
variable {d : ℕ+}
section Window
variable {V H W : Set (Fin d → ℝ)} {k : Fin d}

end Window
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/NormalSecondDerivChartSobolev.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/LocalDirichletWeakSolution.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {V : Set (Fin d → ℝ)}
section Basic

variable {hV : IsOpen V} {W : Set (Fin d → ℝ)} {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
  {b c : Fin d → (Fin d → ℝ) → ℝ} {e F : (Fin d → ℝ) → ℝ} {G : Fin d → (Fin d → ℝ) → ℝ}
  {u : WkpU d 1 2 V hV}

end Basic
section Tangential
variable {H W : Set (Fin d → ℝ)} {k : Fin d}
  (hV : IsOpen V) (hH : IsOpen H) (hinv : IsTranslationInvariant H k) (hW : IsOpen W)
  (hVH : V ∩ W = H ∩ W) {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
  {δ : ℝ} {N : Set (Fin d → ℝ)} (hN : IsOpen N)
  (hζN : Metric.cthickening δ (tsupport ζ) ⊆ N) (hNW : N ⊆ W) (hηN : EqOn η 1 N)
end Tangential
end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}

/-- The derived zero-order datum `F_k = ∂ₖF − Σᵢ (∂ₖcᵢ) ∂ᵢu − (∂ₖe) u` (as an `L¹_loc` class).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def derivedF {V : Set (Fin d → ℝ)} (hV : IsOpen V) {c : Fin d → (Fin d → ℝ) → ℝ}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) {e : (Fin d → ℝ) → ℝ} (he : ContDiff ℝ ∞ e)
    (F : WkpU d 1 2 V hV) (u : WkpU d 2 2 V hV) (k : Fin d) : Lp_locU d 1 V :=
  WkpU.weakDerivClass F 1 le_rfl (fun _ => k)
    - ∑ i, contMul (U := V) (continuous_partial (hc i) k) (WkpU.partialElem u i).val
    - contMul (U := V) (continuous_partial he k) u.val

/-- The derived first-order datum `G_{k,l} = ∂ₖGₗ − Σᵢ (∂ₖAᵢₗ) ∂ᵢu − (∂ₖbₗ) u`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def derivedG {V : Set (Fin d → ℝ)} (hV : IsOpen V) {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (hA : ∀ i l, ContDiff ℝ ∞ (A i l)) {b : Fin d → (Fin d → ℝ) → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (G : Fin d → WkpU d 1 2 V hV) (u : WkpU d 2 2 V hV) (k l : Fin d) : Lp_locU d 1 V :=
  WkpU.weakDerivClass (G l) 1 le_rfl (fun _ => k)
    - ∑ i, contMul (U := V) (continuous_partial (hA i l) k) (WkpU.partialElem u i).val
    - contMul (U := V) (continuous_partial (hb l) k) u.val

section ShiftTest
variable {V H W : Set (Fin d → ℝ)} {k : Fin d} (hV : IsOpen V) (hH : IsOpen H)
  (hinv : IsTranslationInvariant H k) (hW : IsOpen W) (hVH : V ∩ W = H ∩ W)
  {η₃ : (Fin d → ℝ) → ℝ} (hη₃ : ContDiff ℝ ∞ η₃) (hη₃c : HasCompactSupport η₃)
  (hη₃W : tsupport η₃ ⊆ W)

variable {N : Set (Fin d → ℝ)} (hN : IsOpen N) (hη₃N : EqOn η₃ 1 N) {S : Set (Fin d → ℝ)}

end ShiftTest
section Pairings
variable {V V'' H N : Set (Fin d → ℝ)}

end Pairings

end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/HigherRegularityFlatChart.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/LocalZeroTrace.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
section Preserve
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {U₁ U₂ W : Set (Fin d → ℝ)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hW : IsOpen W)
  (hUW : U₁ ∩ W = U₂ ∩ W) {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
  (hηW : tsupport η ⊆ W)

end Preserve
section LocalZeroTrace
variable {V : Set (Fin d → ℝ)}

variable {hV : IsOpen V} {W : Set (Fin d → ℝ)} {u : WkpU d 1 2 V hV}

end LocalZeroTrace
section Tangential
variable {V H W : Set (Fin d → ℝ)} {k : Fin d}
  (hV : IsOpen V) (hH : IsOpen H) (hinv : IsTranslationInvariant H k) (hW : IsOpen W)
  (hVH : V ∩ W = H ∩ W) {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)

end Tangential
end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/DirichletFlatChartHk.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}

variable {V H W : Set (Fin d → ℝ)} {k : Fin d}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ZeroWeakGradientExplicit.lean`
open MeasureTheory
open scoped ENNReal
variable {d : ℕ+}

namespace Mollifier
open _root_.Library.Mollifier
end Mollifier
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DirichletLaplaceFlatChart.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Sobolev
open _root_.Library.Sobolev
namespace VolDiffeo
open _root_.Library.Sobolev.VolDiffeo
variable {d : ℕ+} {U V : Set (Fin d → ℝ)} (D : VolDiffeo d)
/-- `φ ∘ Ψ ∈ C_c^∞(V)` for `φ ∈ C_c^∞(U)`, `V = Ψ⁻¹(U)`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DirichletLaplaceFlatChart.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem comp_toFun_mem_Cc_inftyU (hVeq : D.toFun ⁻¹' U = V) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) : φ ∘ D.toFun ∈ Cc_inftyU d V := by
  obtain ⟨hc, hs, hsm⟩ := hφ
  refine ⟨hc.comp_homeomorph D.toHomeomorph, ?_, hsm.comp D.contDiff⟩
  have h1 : tsupport (φ ∘ D.toFun) ⊆ D.toFun ⁻¹' tsupport φ :=
    closure_minimal (fun x hx => subset_tsupport φ hx)
      ((isClosed_tsupport φ).preimage D.continuous_toFun)
  refine h1.trans fun x hx => ?_
  have h2 : x ∈ D.toFun ⁻¹' U := hs hx
  rwa [hVeq] at h2

variable {hU : IsOpen U}
/-- **The pullback preserves the zero-trace space**: `u ∈ W₀^{1,2}(U) ⇒ u ∘ Ψ ∈ W₀^{1,2}(V)`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DirichletLaplaceFlatChart.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem pullback_mem_WkpU0 (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
    {u : WkpU d 1 2 U hU} (hu : u ∈ WkpU0 d 1 2 U hU) :
    D.pullback hV hVeq hUb u ∈ WkpU0 d 1 2 V hV := by
  obtain ⟨w, hwb, hwlim⟩ := exists_baseSet_seq_tendsto hu
  refine mem_WkpU0_of_tendsto (fun n => subset_closure ?_)
    (((D.continuous_pullbackFromB1 hV hVeq hUb).tendsto _).comp hwlim)
  obtain ⟨φ, hφ, hwφ⟩ := hwb n
  refine ⟨φ ∘ D.toFun, (_root_.GraduateBatchB1.Library.Sobolev.VolDiffeo.comp_toFun_mem_Cc_inftyU (D := D)) hVeq hφ, ?_⟩
  exact (D.pullback_coe hV hVeq hUb (w n)).trans (D.ae_comp hVeq hwφ)


end VolDiffeo
end Sobolev
namespace Elliptic
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)} (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω)
  (hg : ContDiff ℝ ∞ c.g)

end Elliptic
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DirichletLaplaceChartTransport.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Elliptic
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)} (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω)

end Elliptic
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DirichletDivergenceFormFlatChart.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Elliptic.DivForm
open _root_.Library.Elliptic

section Interior
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}

end Interior
section Chart
variable {m : ℕ} {Ω : Set (EN m)} (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω)
  (hg : ContDiff ℝ ∞ c.g) {A : Fin (dN m : ℕ) → Fin (dN m : ℕ) → RN m → ℝ}

end Chart
end Elliptic.DivForm
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ChartTransferHigher.lean`
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U₁ U₂ W : Set (Fin d → ℝ)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hW : IsOpen W)
  (hUW : U₁ ∩ W = U₂ ∩ W)

end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/RobinInteriorRegularityEN.lean`
noncomputable section
open MeasureTheory Set Bornology Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN
namespace GeneralizedDivergenceStandalone
open _root_.Library.GeneralizedDivergenceStandalone
variable {m : ℕ}

end GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
open _root_.Library.Sobolev
open _root_.Library.Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
end Sobolev.DomainEN
namespace GeneralizedDivergenceStandalone
open _root_.Library.GeneralizedDivergenceStandalone
namespace PoissonInterior
variable {m : ℕ}
end PoissonInterior
end GeneralizedDivergenceStandalone
namespace Elliptic.RobinND
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)}
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m) (hC1 : HasC1Boundary Ω)
end Elliptic.RobinND
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DirichletLaplaceSmoothDomain.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U U₁ W : Set (Fin d → ℝ)}

end Sobolev
namespace Elliptic
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)}
end Elliptic
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DirichletDivergenceFormSmoothDomain.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Elliptic.DivForm
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)}

end Elliptic.DivForm
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable {m : ℕ} {Ω : Set (EN m)}
end Parabolic.ImprovedRegularity
end
end

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Elliptic.DivForm
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)}

end Elliptic.DivForm



namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

namespace Elliptic.H2Garding
open _root_.Library.Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}


end Elliptic.H2Garding
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/GlobalH2EstimateFromGarding.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Elliptic.H2Garding
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic.H2Garding
end

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Elliptic.H2Garding
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic.H2Garding

end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/HasWeakGradientOnBridges.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end


end Library

end GraduateBatchB1
