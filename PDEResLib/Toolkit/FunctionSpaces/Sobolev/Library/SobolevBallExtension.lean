import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Sign
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevEmbeddingApparatus
import PDEResLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings
import PDEResLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResLib.Toolkit.FunctionalAnalysis.Library.IntegralOperatorsL2
import PDEResLib.Toolkit.FunctionalAnalysis.Library.CompactOperators
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticRegularity
import PDEResLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResLib.Toolkit.Calculus.Library.UniformLimits
import PDEResLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces
import PDEResLib.Toolkit.Calculus.DivergenceTheorem.Library.C1DomainGeometry
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.AffineDilation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.HigherOrderSobolev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevOneDim

/-! ## L99: Sobolev functions on bounded open sets: constants and smooth classes, cutoff products, test-function density, restriction, reflection extension from balls, affine pullbacks -/

/-!
# Sobolev functions on bounded open sets: constants, cutoffs, restriction, extension from balls

For open `U ⊆ ℝᵈ` (`Fin d → ℝ`), mostly bounded:

* constant and smooth classes in `W^{k,p}(U)` (`constClass`, `smoothClass_weakDeriv`), the partial
  derivative `partialDeriv` of a smooth function;
* products with smooth cutoffs `ψ u ∈ W^{1,p}` with the product rule (`smoothMulClass_mem_WkpU`,
  `weakDeriv_smoothMulClass_ae`; `globalMulElem` for a global `C¹` multiplier with bounded
  derivative), restriction to an open subset (`WkpU.restrict`, `WkpU.restrictTo`);
* mollification of compactly supported elements (`mollifyElem`, `tendsto_mollifyElem`) and of
  restrictions (`tendsto_restrict_mollifyElem`);
* reflection extension across a hyperplane and from cubes/balls: `exists_reflectExt`,
  `exists_ext_cubeK`, `exists_zeroExt`, **`exists_extension_ball`**, and the cutoff product
  `cutoffMulElem`;
* affine pullbacks of `W^{1,p}` (`Sobolev.Affine.pullback`, its norm bound and `L^p` distance),
  complementing `Library/FunctionSpaces/AffineDilation.lean`.

Reference: `PDE/FunctionSpaces/SobolevSpace/{BoundedDomainSmoothElements, SmoothCutoffProduct,
TestFunctionsDenseWkp, SobolevExtensionBall, SmoothApproximationBall, WkpURestrictMul,
WkpUAffineInvariance}.lean`.
-/

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev

variable {d : ℕ+}

/-- The `i`-th partial derivative of a (differentiable) function on `ℝᵈ`.
Reference: `Sobolev.partialDeriv` (`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`). -/
noncomputable def partialDeriv (i : Fin d) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ φ x (Pi.single i 1)

end Sobolev

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- Reference: `Sobolev.derivAlong_eq_partialDeriv` (`PDE/FunctionSpaces/SobolevSpace/BoundedDomainSmoothElements.lean`). -/
theorem derivAlong_eq_partialDeriv (φ : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    derivAlong φ (fun _ => i) x = partialDeriv i φ x := by
  simp only [derivAlong, partialDeriv, iteratedFDeriv_one_apply, unitSeq]

/-- Reference: `Sobolev.smoothClass_weakDeriv` (`PDE/FunctionSpaces/SobolevSpace/BoundedDomainSmoothElements.lean`). -/
theorem smoothClass_weakDeriv (hU : IsOpen U) (hb : Bornology.IsBounded U) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (i : Fin d) :
    (WkpU.weakDeriv (smoothClass hU hb hφ) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] partialDeriv i φ := by
  -- The canonical weak derivative agrees a.e. with any other weak derivative
  have huniq := WeakmultiderivU_unique hU (fun _ => i)
    (contClass (U := U) hφ.continuous)
    (WkpU.hasWeakDeriv (smoothClass hU hb hφ) 1 le_rfl (fun _ => i))
    (contClass (U := U) (continuous_derivAlong hφ (fun _ => i)))
    (isWeakMultiDerivU_contClass hU hφ (fun _ => i))
  -- huniq : WkpU.weakDeriv ... =ᵐ contClass (continuous_derivAlong ...)
  -- contClass_coe gives: contClass ... =ᵐ derivAlong φ (fun _ => i)
  -- derivAlong_eq_partialDeriv gives pointwise equality
  calc (WkpU.weakDeriv (smoothClass hU hb hφ) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] (contClass (U := U) (continuous_derivAlong hφ (fun _ => i)) :
        (Fin d → ℝ) → ℝ) := huniq
    _ =ᵐ[μU d U] derivAlong φ (fun _ => i) := contClass_coe _
    _ =ᵐ[μU d U] partialDeriv i φ :=
        ae_of_all _ (fun x => derivAlong_eq_partialDeriv φ i x)

end Sobolev

end Library

namespace Library

open MeasureTheory ENNReal Filter Topology Metric
open scoped Convolution

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ## Elementary helpers -/

/-- [tbnode: ref:375bd92836b70870a84fd9c6] **Bounded multiplier in `Lᵖ`**: if `M ≥ 0` and
`|c| ≤ M`, then `‖c v‖_p ≤ M ‖v‖_p`, for any measure on `ℝᵈ` and exponent `p`.
Reference: `Sobolev.eLpNorm_mul_le_of_abs_le` (`ChainRuleLipschitz.lean`, lines 139–145). -/
theorem eLpNorm_mul_le_of_abs_le {μ : Measure (Fin d → ℝ)} {p : ℝ≥0∞} {c v : (Fin d → ℝ) → ℝ}
    {M : ℝ} (hM0 : 0 ≤ M) (hc : ∀ x, |c x| ≤ M) :
    PDEResLib.eLpNormWithoutMeasurability (fun x => c x * v x) p μ ≤
      ‖M‖ₑ * PDEResLib.eLpNormWithoutMeasurability v p μ := by
  rw [Real.eNorm_of_nonneg hM0]
  exact PDEResLib.eLpNormWithoutMeasurability_le_mul_of_ae_le_mul (ae_of_all _ fun x => by
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hc x) (abs_nonneg _))

private theorem eLpNorm_mul_le_of_abs_le_of_aestronglyMeasurable
    {μ : Measure (Fin d → ℝ)} {p : ℝ≥0∞} {c v : (Fin d → ℝ) → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hc : ∀ x, |c x| ≤ M)
    (hm : AEStronglyMeasurable (fun x => c x * v x) μ) :
    eLpNorm (fun x => c x * v x) p μ ≤ ‖M‖ₑ * eLpNorm v p μ := by
  rw [Real.eNorm_of_nonneg hM0]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (ae_of_all _ fun x => by
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hc x) (abs_nonneg _)) p

end Sobolev

end Library

namespace Library

open MeasureTheory
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- The candidate derivative class `ζ ∂ᵢu + (∂ᵢζ) u`.
Reference: `Sobolev.smoothMulDerivClass` (`PDE/FunctionSpaces/SobolevSpace/SmoothCutoffProduct.lean`). -/
noncomputable def smoothMulDerivClass {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u g : Lp_locU d 1 U) (i : Fin d) : Lp_locU d 1 U :=
  contMul (U := U) hζ.2.2.continuous g + contMul (U := U) (continuous_partial hζ.2.2 i) u

/-- Reference: `Sobolev.smoothMulDerivClass_coe` (`PDE/FunctionSpaces/SobolevSpace/SmoothCutoffProduct.lean`). -/
theorem smoothMulDerivClass_coe {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u g : Lp_locU d 1 U) (i : Fin d) :
    ((smoothMulDerivClass hζ u g i : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => ζ x * (g : (Fin d → ℝ) → ℝ) x +
        fderiv ℝ ζ x (Pi.single i 1) * (u : (Fin d → ℝ) → ℝ) x := by
  filter_upwards [AEEqFun.coeFn_add (contMul (U := U) hζ.2.2.continuous g).1
      (contMul (U := U) (continuous_partial hζ.2.2 i) u).1,
    contMul_coe (U := U) hζ.2.2.continuous g,
    contMul_coe (U := U) (continuous_partial hζ.2.2 i) u] with x hadd hcg hcu
  change ((contMul (U := U) hζ.2.2.continuous g).1 +
      (contMul (U := U) (continuous_partial hζ.2.2 i) u).1 : (Fin d → ℝ) →ₘ[μU d U] ℝ) x = _
  rw [hadd, Pi.add_apply, hcg, hcu]

/-- **Leibniz rule (class form)**: `∂ᵢ(ζu) = ζ ∂ᵢu + (∂ᵢζ) u` weakly on `U`.
Reference: `Sobolev.isWeakMultiDerivU_smoothMulClass` (`PDE/FunctionSpaces/SobolevSpace/SmoothCutoffProduct.lean`). -/
theorem isWeakMultiDerivU_smoothMulClass {hU : IsOpen U} {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ}
    (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) (s : Fin 1 → Fin d) :
    IsWeakMultiDerivU U s (smoothMulClass hζ u.val)
      (smoothMulDerivClass hζ u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ => s 0)) (s 0)) := by
  have hs : (fun _ : Fin 1 => s 0) = s := funext fun j => by rw [Subsingleton.elim j 0]
  have h := isWeakMultiDerivU_smooth_mul hU (s 0)
    (WeakmultiderivU_spec U u.val (fun _ => s 0) (WkpU.hasWeakDeriv u 1 le_rfl (fun _ => s 0)))
    hζ.2.2
  rw [← hs]
  exact h

/-- `ζ ∂ᵢu + (∂ᵢζ) u ∈ Lᵖ(U)`.
Reference: `Sobolev.memLp_smoothMulDerivClass` (`PDE/FunctionSpaces/SobolevSpace/SmoothCutoffProduct.lean`). -/
theorem memLp_smoothMulDerivClass {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u g : Lp_locU d 1 U) (hu : MemLp (u : (Fin d → ℝ) → ℝ) p (μU d U))
    (hg : MemLp (g : (Fin d → ℝ) → ℝ) p (μU d U)) (i : Fin d) :
    MemLp ((smoothMulDerivClass hζ u g i : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      p (μU d U) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_hasCompactSupport hζ.2.2.continuous hζ.1
  have hDζ := fderiv_single_mem_Cc_inftyU hζ i
  obtain ⟨C', hC'⟩ := exists_abs_le_of_hasCompactSupport hDζ.2.2.continuous hDζ.1
  refine (memLp_congr_ae (smoothMulDerivClass_coe hζ u g i)).mpr ?_
  exact (memLp_contMul_of_bounded hζ.2.2.continuous.aestronglyMeasurable hC hg).add
    (memLp_contMul_of_bounded hDζ.2.2.continuous.aestronglyMeasurable hC' hu)

/-- [tbnode: ref:49c08e05c9385e4ec32cdce1] **`ζu ∈ W^{1,p}(U)`** for `ζ ∈ C_c^∞(U)`, `u ∈ W^{1,p}(U)`, every `1 ≤ p ≤ ∞`.
Reference: `Sobolev.smoothMulClass_mem_WkpU` (`PDE/FunctionSpaces/SobolevSpace/SmoothCutoffProduct.lean`). -/
theorem smoothMulClass_mem_WkpU {hU : IsOpen U} {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ}
    (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) :
    smoothMulClass hζ u.val ∈ WkpU d 1 p U hU := by
  refine ⟨memLp_smoothMulClass hζ u.val (WkpU.memLp u), fun n hn s => ?_⟩
  have hn1 : n = 1 := le_antisymm hn ((PNat.coe_le_coe 1 n).mp n.pos)
  subst hn1
  let g := smoothMulDerivClass hζ u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ => s 0)) (s 0)
  have hw : IsWeakMultiDerivU U s (smoothMulClass hζ u.val) g :=
    isWeakMultiDerivU_smoothMulClass hζ u s
  refine ⟨⟨g, hw⟩, (memLp_congr_ae (WeakmultiderivU_unique hU s _ ⟨g, hw⟩ g hw)).mpr ?_⟩
  exact memLp_smoothMulDerivClass hζ u.val _ (WkpU.memLp u)
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => s 0)) (s 0)

/-- **Leibniz formula**: the weak derivative of `ζu ∈ W^{1,p}(U)` is `ζ ∂ᵢu + (∂ᵢζ) u` a.e.
Reference: `Sobolev.weakDeriv_smoothMulClass_ae` (`PDE/FunctionSpaces/SobolevSpace/SmoothCutoffProduct.lean`). -/
theorem weakDeriv_smoothMulClass_ae {hU : IsOpen U} {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ}
    (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (⟨smoothMulClass hζ u.val, smoothMulClass_mem_WkpU hζ u⟩ : WkpU d 1 p U hU)
        1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x +
        fderiv ℝ ζ x (Pi.single i 1) * (u : (Fin d → ℝ) → ℝ) x := by
  have hw := isWeakMultiDerivU_smoothMulClass hζ u (fun _ => i)
  set v : WkpU d 1 p U hU := ⟨smoothMulClass hζ u.val, smoothMulClass_mem_WkpU hζ u⟩ with hv
  have h1 := WeakmultiderivU_unique hU (fun _ => i) v.val (WkpU.hasWeakDeriv v 1 le_rfl _) _ hw
  exact h1.trans (smoothMulDerivClass_coe hζ u.val _ i)

end Sobolev

end Library

namespace Library

open MeasureTheory ENNReal Filter Topology NNReal Metric Set
open scoped Convolution

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ## Test functions as Sobolev elements (any `p`) -/

/-! ## Main theorem: `W₀^{1,p}(ℝᵈ) = W^{1,p}(ℝᵈ)` -/

end Sobolev

end Library

namespace Library

open MeasureTheory ENNReal Filter Topology Set
open scoped ContDiff

namespace Sobolev

variable {d : ℕ+}

/-! ## The reflection across a coordinate hyperplane -/

/-- Reference: `Sobolev.refSign_mul_self` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem refSign_mul_self (i j : Fin d) : refSign i j * refSign i j = 1 := by
  unfold refSign; split_ifs <;> norm_num

/-- Reference: `Sobolev.abs_refSign` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem abs_refSign (i j : Fin d) : |refSign i j| = 1 := by
  unfold refSign; split_ifs <;> norm_num

/-- Reference: `Sobolev.reflect_apply_self_sub` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem reflect_apply_self_sub (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    reflect i c x i - c = -(x i - c) := by
  rw [reflect_apply_self]; ring

/-- Reference: `Sobolev.norm_sub_reflect` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem norm_sub_reflect (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    ‖x - reflect i c x‖ = 2 * |x i - c| := by
  have : x - reflect i c x = (2 * (x i - c)) • Pi.single i (1 : ℝ) := by
    simp [reflect]
  rw [this, norm_smul, Pi.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two,
    abs_one, mul_one]

/-- The reflection as a homeomorphism.
Reference: `Sobolev.reflectHomeomorph` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
noncomputable def reflectHomeomorph (i : Fin d) (c : ℝ) : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toEquiv := (reflect_involutive i c).toPerm
  continuous_toFun := continuous_reflect i c
  continuous_invFun := continuous_reflect i c

section ReflectStep

variable {V : Set (Fin d → ℝ)} {i : Fin d} {c σ : ℝ}

/-- Reference: `Sobolev.reflect_mem_pos_side_iff` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem reflect_mem_pos_side_iff (x : Fin d → ℝ) :
    reflect i c x ∈ {x | 0 < σ * (x i - c)} ↔ x ∈ {x | σ * (x i - c) < 0} := by
  simp only [mem_setOf_eq, reflect_apply_self_sub, mul_neg]
  exact neg_pos

/-- Under the geometric hypothesis, the reflection maps the positive part of `V` into `A`.
Reference: `Sobolev.preimage_posPart_subset` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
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
Reference: `Sobolev.setIntegral_comp_reflect` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem setIntegral_comp_reflect (i : Fin d) (c : ℝ) (s : Set (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ) :
    ∫ x in s, F (reflect i c x) = ∫ y in reflect i c ⁻¹' s, F y := by
  have h := (measurePreserving_reflect i c).setIntegral_preimage_emb
    (measurableEmbedding_reflect i c) F (reflect i c ⁻¹' s)
  rwa [preimage_preimage, show (fun x => reflect i c (reflect i c x)) = id from
    funext (reflect_reflect i c), preimage_id] at h

/-- Reference: `Sobolev.integrableOn_comp_reflect_iff` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem integrableOn_comp_reflect_iff (i : Fin d) (c : ℝ) (s : Set (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ) :
    IntegrableOn (fun x => F (reflect i c x)) s ↔ IntegrableOn F (reflect i c ⁻¹' s) :=
  (measurePreserving_reflect_restrict i c s).integrable_comp_emb (measurableEmbedding_reflect i c)

/-- Reference: `Sobolev.tsupport_comp_reflect_subset` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem tsupport_comp_reflect_subset (i : Fin d) (c : ℝ) (ψ : (Fin d → ℝ) → ℝ) :
    tsupport (fun y => ψ (reflect i c y)) ⊆ reflect i c ⁻¹' tsupport ψ := by
  have h1 : Function.support (fun y => ψ (reflect i c y)) = reflect i c ⁻¹' Function.support ψ :=
    Function.support_comp_eq_preimage ψ (reflect i c)
  unfold tsupport
  rw [h1]
  exact (continuous_reflect i c).closure_preimage_subset _

/-- The even/odd symmetrization `ψ ± ψ ∘ reflect` of a test function is a test function whose
support meets the negative half-space inside `V`; in the normal direction it is odd, hence
vanishes on the hyperplane in the Lipschitz sense.
Reference: `Sobolev.symmetrization_props` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem symmetrization_props (hV : IsOpen V)
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' (V ∩ {x | σ * (x i - c) < 0}))
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d V) (j : Fin d) :
    ContDiff ℝ ∞ (fun y => ψ y + refSign i j * ψ (reflect i c y)) ∧
    HasCompactSupport (fun y => ψ y + refSign i j * ψ (reflect i c y)) ∧
    tsupport (fun y => ψ y + refSign i j * ψ (reflect i c y)) ∩ {x | σ * (x i - c) < 0} ⊆ V ∧
    (j = i → ∃ L : ℝ, 0 ≤ L ∧ ∀ x,
      |ψ x + refSign i j * ψ (reflect i c x)| ≤ L * |x i - c|) := by
  obtain ⟨hψc, hψsupp, hψs⟩ := id hψ
  have hcomp : HasCompactSupport (fun y => ψ (reflect i c y)) :=
    hψc.comp_homeomorph (reflectHomeomorph i c)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hψs.add (contDiff_const.mul (hψs.comp (contDiff_reflect i c)))
  · exact hψc.add hcomp.mul_left
  · intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have h1 : x ∈ tsupport ψ ∪ tsupport (fun y => refSign i j * ψ (reflect i c y)) :=
      tsupport_add _ _ hx1
    rcases h1 with h1 | h1
    · exact hψsupp h1
    · have h2 : x ∈ tsupport (fun y => ψ (reflect i c y)) := tsupport_mul_subset_right h1
      have h3 : reflect i c x ∈ tsupport ψ := tsupport_comp_reflect_subset i c ψ h2
      have h4 : reflect i c x ∈ V ∩ {x | 0 < σ * (x i - c)} :=
        ⟨hψsupp h3, (reflect_mem_pos_side_iff x).mpr hx2⟩
      exact (preimage_posPart_subset hVR h4).1
  · intro hj
    subst hj
    obtain ⟨K, hK⟩ := hψs.lipschitzWith_of_hasCompactSupport hψc (by simp)
    refine ⟨2 * K, by positivity, fun x => ?_⟩
    rw [refSign_self, neg_one_mul, ← sub_eq_add_neg]
    have h1 : dist (ψ x) (ψ (reflect j c x)) ≤ K * dist x (reflect j c x) := hK.dist_le_mul _ _
    rw [Real.dist_eq, dist_eq_norm, norm_sub_reflect] at h1
    linarith

/-- **Weak derivative of the reflected function.** With `A = V ∩ {σ(xᵢ−c) < 0}` and
`∂ⱼf = g` weakly on `A`, the function `f̃ = f` on `A`, `f̃ = f ∘ reflect` on the positive part
has weak derivative `g̃ = g` on `A`, `g̃ = ±g ∘ reflect` on the positive part, on all of `V`.
Reference: `Sobolev.integral_reflectExt_eq` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem integral_reflectExt_eq (hV : IsOpen V) (i : Fin d) (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' (V ∩ {x | σ * (x i - c) < 0}))
    {f g : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (V ∩ {x | σ * (x i - c) < 0}))
    (hg : IntegrableOn g (V ∩ {x | σ * (x i - c) < 0})) (j : Fin d)
    (hw : ∀ φ ∈ Cc_inftyU d (V ∩ {x | σ * (x i - c) < 0}),
      ∫ x in V ∩ {x | σ * (x i - c) < 0}, f x * fderiv ℝ φ x (Pi.single j 1)
        = -∫ x in V ∩ {x | σ * (x i - c) < 0}, g x * φ x)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d V) :
    ∫ x in V, ({x | σ * (x i - c) < 0}.indicator f x
        + {x | 0 < σ * (x i - c)}.indicator (fun y => f (reflect i c y)) x)
      * fderiv ℝ ψ x (Pi.single j 1)
      = -∫ x in V, ({x | σ * (x i - c) < 0}.indicator g x
        + {x | 0 < σ * (x i - c)}.indicator (fun y => refSign i j * g (reflect i c y)) x)
      * ψ x := by
  set H : Set (Fin d → ℝ) := {x | σ * (x i - c) < 0} with hH
  set H' : Set (Fin d → ℝ) := {x | 0 < σ * (x i - c)} with hH'
  set A := V ∩ H with hA
  have hHo : IsOpen H := isOpen_lt (by fun_prop) continuous_const
  have hH'o : IsOpen H' := isOpen_lt continuous_const (by fun_prop)
  have hHm : MeasurableSet H := hHo.measurableSet
  have hH'm : MeasurableSet H' := hH'o.measurableSet
  have hAo : IsOpen A := hV.inter hHo
  have hAm : MeasurableSet A := hAo.measurableSet
  have hVm : MeasurableSet V := hV.measurableSet
  obtain ⟨hψc, hψsupp, hψs⟩ := id hψ
  have hψd : Differentiable ℝ ψ := hψs.differentiable (by simp)
  have hDψ := fderiv_single_mem_Cc_inftyU hψ j
  obtain ⟨B, hB⟩ := exists_abs_le_of_hasCompactSupport hDψ.2.2.continuous hDψ.1
  obtain ⟨B', hB'⟩ := exists_abs_le_of_hasCompactSupport hψs.continuous hψc
  have hDψc : Continuous fun x => fderiv ℝ ψ x (Pi.single j 1) := hDψ.2.2.continuous
  have hR : Continuous (reflect i c) := continuous_reflect i c
  have hpre : reflect i c ⁻¹' (V ∩ H') ⊆ A := preimage_posPart_subset hVR
  have hpre_m : MeasurableSet (reflect i c ⁻¹' (V ∩ H')) :=
    (hV.inter hH'o).measurableSet.preimage (measurable_reflect i c)
  -- vanishing of `ψ ∘ reflect` and its derivative on `A \ reflect⁻¹'(V ∩ H')`
  have hvan : ∀ y ∈ A \ reflect i c ⁻¹' (V ∩ H'), reflect i c y ∉ tsupport ψ := by
    intro y hy hmem
    have h1 : reflect i c y ∈ V := hψsupp hmem
    have h2 : reflect i c y ∈ H' := (reflect_mem_pos_side_iff y).mpr hy.1.2
    exact hy.2 ⟨h1, h2⟩
  have hvanD : ∀ y ∈ A \ reflect i c ⁻¹' (V ∩ H'), fderiv ℝ ψ (reflect i c y) (Pi.single j 1) = 0 := by
    intro y hy
    have h0 : fderiv ℝ ψ (reflect i c y) = 0 := by
      by_contra h
      exact hvan y hy (support_fderiv_subset ℝ h)
    rw [h0]; rfl
  have hvanψ : ∀ y ∈ A \ reflect i c ⁻¹' (V ∩ H'), ψ (reflect i c y) = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (hvan y hy)
  -- integrability of the pieces
  have hfA : IntegrableOn (fun x => f x * fderiv ℝ ψ x (Pi.single j 1)) A := by
    refine hf.mul_bdd (c := B) hDψc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hB x
  have hfR : IntegrableOn (fun x => f (reflect i c x) * fderiv ℝ ψ x (Pi.single j 1)) (V ∩ H') := by
    have h1 : IntegrableOn (fun x => f (reflect i c x)) (V ∩ H') := by
      rw [integrableOn_comp_reflect_iff]
      exact hf.mono_set hpre
    refine h1.mul_bdd (c := B) hDψc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hB x
  have hgA : IntegrableOn (fun x => g x * ψ x) A := by
    refine hg.mul_bdd (c := B') hψs.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hB' x
  have hgR : IntegrableOn (fun x => refSign i j * g (reflect i c x) * ψ x) (V ∩ H') := by
    have h1 : IntegrableOn (fun x => g (reflect i c x)) (V ∩ H') := by
      rw [integrableOn_comp_reflect_iff]
      exact hg.mono_set hpre
    refine (h1.const_mul (refSign i j)).mul_bdd (c := B') hψs.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hB' x
  -- split the indicator integrals
  have hsplit : ∀ (F G : (Fin d → ℝ) → ℝ) (φ : (Fin d → ℝ) → ℝ),
      IntegrableOn (fun x => F x * φ x) A → IntegrableOn (fun x => G x * φ x) (V ∩ H') →
      ∫ x in V, (H.indicator F x + H'.indicator G x) * φ x
        = (∫ x in A, F x * φ x) + ∫ x in V ∩ H', G x * φ x := by
    intro F G φ hF hG
    have e1 : ∀ x, (H.indicator F x + H'.indicator G x) * φ x
        = H.indicator (fun y => F y * φ y) x + H'.indicator (fun y => G y * φ y) x := by
      intro x
      rw [add_mul, Set.indicator_mul_left, Set.indicator_mul_left]
    simp_rw [e1]
    have i1 : Integrable (H.indicator fun y => F y * φ y) (volume.restrict V) := by
      rw [integrable_indicator_iff hHm, IntegrableOn, Measure.restrict_restrict hHm, inter_comm]
      exact hF
    have i2 : Integrable (H'.indicator fun y => G y * φ y) (volume.restrict V) := by
      rw [integrable_indicator_iff hH'm, IntegrableOn, Measure.restrict_restrict hH'm, inter_comm]
      exact hG
    rw [integral_add i1 i2, integral_indicator hHm, integral_indicator hH'm,
      Measure.restrict_restrict hHm, Measure.restrict_restrict hH'm, inter_comm H V,
      inter_comm H' V]
  rw [hsplit f (fun y => f (reflect i c y)) _ hfA hfR,
    hsplit g (fun y => refSign i j * g (reflect i c y)) _ hgA hgR]
  -- change of variables in the reflected pieces
  have hcov1 : ∫ x in V ∩ H', f (reflect i c x) * fderiv ℝ ψ x (Pi.single j 1)
      = ∫ y in A, f y * (refSign i j * fderiv ℝ (fun z => ψ (reflect i c z)) y (Pi.single j 1)) := by
    have h := setIntegral_comp_reflect i c (V ∩ H')
      (fun y => f y * fderiv ℝ ψ (reflect i c y) (Pi.single j 1))
    simp only [reflect_reflect] at h
    rw [h, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (f := fun y => f y * fderiv ℝ ψ (reflect i c y) (Pi.single j 1)) hAm hpre
      (fun y hy => by rw [hvanD y hy, mul_zero])]
    refine setIntegral_congr_fun hAm fun y _ => ?_
    rw [fderiv_comp_reflect_single hψd]
    have := refSign_mul_self i j
    calc f y * fderiv ℝ ψ (reflect i c y) (Pi.single j 1)
        = f y * ((refSign i j * refSign i j) * fderiv ℝ ψ (reflect i c y) (Pi.single j 1)) := by
          rw [this, one_mul]
      _ = _ := by ring
  have hcov2 : ∫ x in V ∩ H', refSign i j * g (reflect i c x) * ψ x
      = ∫ y in A, refSign i j * (g y * ψ (reflect i c y)) := by
    have h := setIntegral_comp_reflect i c (V ∩ H')
      (fun y => refSign i j * (g y * ψ (reflect i c y)))
    simp only [reflect_reflect] at h
    have e1 : (fun x => refSign i j * g (reflect i c x) * ψ x)
        = fun x => refSign i j * (g (reflect i c x) * ψ x) := by
      funext x; ring
    rw [e1, h]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (f := fun y => refSign i j * (g y * ψ (reflect i c y))) hAm hpre (fun y hy => by
        rw [hvanψ y hy, mul_zero, mul_zero])).symm
  rw [hcov1, hcov2]
  -- the symmetrized test function
  set Ψ : (Fin d → ℝ) → ℝ := fun y => ψ y + refSign i j * ψ (reflect i c y) with hΨ
  obtain ⟨hΨs, hΨc, hΨA, hodd⟩ := symmetrization_props hV hVR hψ j
  have hΨD : ∀ y, fderiv ℝ Ψ y (Pi.single j 1)
      = fderiv ℝ ψ y (Pi.single j 1)
        + refSign i j * fderiv ℝ (fun z => ψ (reflect i c z)) y (Pi.single j 1) := by
    intro y
    have hd2 : DifferentiableAt ℝ (fun z => ψ (reflect i c z)) y :=
      (hψd _).comp y ((contDiff_reflect i c (n := 1)).differentiable (by simp) y)
    have h : HasFDerivAt Ψ
        (fderiv ℝ ψ y + refSign i j • fderiv ℝ (fun z => ψ (reflect i c z)) y) y :=
      (hψd y).hasFDerivAt.add (hd2.hasFDerivAt.const_mul _)
    rw [h.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have key := integral_mul_fderiv_eq_neg_of_side hV i c σ hσ hf hg j hw hΨs hΨc hΨA hodd
  -- assemble
  have hL : (∫ x in A, f x * fderiv ℝ ψ x (Pi.single j 1))
      + ∫ y in A, f y * (refSign i j * fderiv ℝ (fun z => ψ (reflect i c z)) y (Pi.single j 1))
      = ∫ x in A, f x * fderiv ℝ Ψ x (Pi.single j 1) := by
    have hint2 : IntegrableOn
        (fun y => f y * (refSign i j * fderiv ℝ (fun z => ψ (reflect i c z)) y (Pi.single j 1))) A := by
      have hc : Continuous fun y => refSign i j * fderiv ℝ (fun z => ψ (reflect i c z)) y (Pi.single j 1) := by
        have : (fun y => refSign i j * fderiv ℝ (fun z => ψ (reflect i c z)) y (Pi.single j 1))
            = fun y => refSign i j * (refSign i j * fderiv ℝ ψ (reflect i c y) (Pi.single j 1)) := by
          funext y; rw [fderiv_comp_reflect_single hψd]
        rw [this]
        exact continuous_const.mul (continuous_const.mul (hDψc.comp hR))
      refine hf.mul_bdd (c := B) hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [fderiv_comp_reflect_single hψd, ← mul_assoc, refSign_mul_self, one_mul,
        Real.norm_eq_abs]
      exact hB _
    rw [← integral_add hfA hint2]
    refine setIntegral_congr_fun hAm fun y _ => ?_
    rw [hΨD y]; ring
  have hR' : (∫ x in A, g x * ψ x) + ∫ y in A, refSign i j * (g y * ψ (reflect i c y))
      = ∫ x in A, g x * Ψ x := by
    have hint2 : IntegrableOn (fun y => refSign i j * (g y * ψ (reflect i c y))) A := by
      refine (hg.mul_bdd (c := B') (hψs.continuous.comp hR).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)).const_mul _
      rw [Real.norm_eq_abs]; exact hB' _
    rw [← integral_add hgA hint2]
    refine setIntegral_congr_fun hAm fun y _ => ?_
    rw [hΨ]; ring
  rw [hL, hR', key]

end ReflectStep

/-! ## Comparing Sobolev norms componentwise -/

/-- If every weak-derivative component of `f` is dominated by `C` times the corresponding
component of `g` (possibly on a different domain), then `‖f‖ ≤ C ‖g‖` (`eNorm` form).
Reference: `Sobolev.WkpU.eNorm_le_of_derivELpNorm_le` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem WkpU.eNorm_le_of_derivELpNorm_le {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U U' : Set (Fin d → ℝ)} {hU : IsOpen U} {hU' : IsOpen U'}
    (f : WkpU d k p U hU) (g : WkpU d k p U' hU') (C : ℝ≥0∞)
    (h : ∀ (n : ℕ) (s : Fin n → Fin d), WkpU.derivELpNorm f n s ≤ C * WkpU.derivELpNorm g n s) :
    WkpU.eNorm k p f ≤ C * WkpU.eNorm k p g := by
  simp only [WkpU.eNorm]
  split_ifs with hp
  · rw [ENNReal.mul_iSup]
    refine iSup_le fun n => le_iSup_of_le n ?_
    rw [ENNReal.mul_iSup]
    exact iSup_le fun s => (h n.val s).trans (le_iSup_of_le s le_rfl)
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' hp
    have hCp : C = (C ^ p.toReal) ^ (1 / p.toReal) := by
      rw [← ENNReal.rpow_mul, mul_one_div, div_self hp_pos.ne', ENNReal.rpow_one]
    conv_rhs => rw [hCp]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p.toReal)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    exact ENNReal.rpow_le_rpow (h n.val s) hp_pos.le

/-- Real-norm form of `WkpU.eNorm_le_of_derivELpNorm_le`.
Reference: `Sobolev.WkpU.norm_le_of_derivELpNorm_le` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem WkpU.norm_le_of_derivELpNorm_le {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U U' : Set (Fin d → ℝ)} {hU : IsOpen U} {hU' : IsOpen U'}
    (f : WkpU d k p U hU) (g : WkpU d k p U' hU') {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (s : Fin n → Fin d),
      WkpU.derivELpNorm f n s ≤ ENNReal.ofReal C * WkpU.derivELpNorm g n s) :
    ‖f‖ ≤ C * ‖g‖ := by
  have h1 := WkpU.eNorm_le_of_derivELpNorm_le f g (ENNReal.ofReal C) h
  have h2 : ‖f‖ = (WkpU.eNorm k p f).toReal := rfl
  have h3 : ‖g‖ = (WkpU.eNorm k p g).toReal := rfl
  rw [h2, h3, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (WkpU.eNorm_ne_top g)) h1

/-- The `eLpNorm` of the first weak derivative along `s : Fin 1 → Fin d` is the corresponding
`derivELpNorm` component.
Reference: `Sobolev.WkpU.derivELpNorm_one_eq` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem WkpU.derivELpNorm_one_eq {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : WkpU d 1 p U hU) (s : Fin 1 → Fin d) :
    WkpU.derivELpNorm f 1 s
      = eLpNorm (WkpU.weakDeriv f 1 le_rfl s : (Fin d → ℝ) → ℝ) p (μU d U) := by
  have := WkpU.eLpNorm_weakDeriv_eq f 1 le_rfl s
  exact this.symm

/-- For `k = 1`, components of order `≥ 2` vanish.
Reference: `Sobolev.WkpU.derivELpNorm_succ_succ` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem WkpU.derivELpNorm_succ_succ {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : WkpU d 1 p U hU) (m : ℕ) (s : Fin (m + 2) → Fin d) :
    WkpU.derivELpNorm f (m + 2) s = 0 := by
  simp only [WkpU.derivELpNorm]
  split_ifs with h
  · exfalso
    have : m + 2 ≤ 1 := h
    omega
  · rfl

/-! ## The reflection step for `W^{1,p}` -/

/-! ## Iterating the reflection over the coordinates of the cube -/

/-! ## Multiplication by a smooth cutoff is bounded on `W^{1,p}(U)` -/

/-- The element `ζu ∈ W^{1,p}(U)` for a test function `ζ ∈ C_c^∞(U)`.
Reference: `Sobolev.cutoffMulElem` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
noncomputable def cutoffMulElem {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) : WkpU d 1 p U hU :=
  ⟨smoothMulClass hζ u.val, smoothMulClass_mem_WkpU hζ u⟩

/-- Reference: `Sobolev.cutoffMulElem_coe` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem cutoffMulElem_coe {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) :
    (⇑(cutoffMulElem hζ u) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun x => ζ x * u x :=
  smoothMulClass_coe hζ u.val

/-- [tbnode: ref:c42e368b3180da186cfe8797] **Leibniz rule for cutoff products**: for open `U ⊆ ℝᵈ`, `ζ ∈ C_c^∞(U)` and
`u ∈ W^{1,p}(U)`, the weak partial derivative of `ζu` satisfies `∂ᵢ(ζu) = ζ ∂ᵢu + (∂ᵢζ) u` a.e. on
`U` (`i = s 0`). Reference: `Sobolev.weakDeriv_cutoffMulElem_ae` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem weakDeriv_cutoffMulElem_ae {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) (s : Fin 1 → Fin d) :
    (WkpU.weakDeriv (cutoffMulElem hζ u) 1 le_rfl s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ => s 0) : (Fin d → ℝ) → ℝ) x
        + fderiv ℝ ζ x (Pi.single (s 0) 1) * (u : (Fin d → ℝ) → ℝ) x := by
  have h := weakDeriv_smoothMulClass_ae hζ u (s 0)
  have e : WkpU.weakDeriv (cutoffMulElem hζ u) 1 le_rfl (fun _ => s 0)
      = WkpU.weakDeriv (cutoffMulElem hζ u) 1 le_rfl s := congrArg _ (fin_one_fun_eq s)
  rw [← e]
  exact h

/-- **Boundedness of the cutoff multiplication**: for a fixed `ζ ∈ C_c^∞(U)` there is `C` with
`‖ζu‖_{W^{1,p}} ≤ C ‖u‖_{W^{1,p}}` for all `u`.
Reference: `Sobolev.exists_norm_cutoffMulElem_le` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem exists_norm_cutoffMulElem_le {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpU d 1 p U hU, ‖cutoffMulElem hζ u‖ ≤ C * ‖u‖ := by
  obtain ⟨B, hB⟩ := exists_abs_le_of_hasCompactSupport hζ.2.2.continuous hζ.1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  -- a uniform bound on all partial derivatives of `ζ`
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : Fin d) x, |fderiv ℝ ζ x (Pi.single j 1)| ≤ M := by
    have hb : ∀ j : Fin d, ∃ M : ℝ, ∀ x, |fderiv ℝ ζ x (Pi.single j 1)| ≤ M := fun j =>
      exists_abs_le_of_hasCompactSupport (fderiv_single_mem_Cc_inftyU hζ j).2.2.continuous
        (fderiv_single_mem_Cc_inftyU hζ j).1
    choose Mj hMj using hb
    refine ⟨∑ j, |Mj j|, Finset.sum_nonneg fun j _ => abs_nonneg _, fun j x => ?_⟩
    calc |fderiv ℝ ζ x (Pi.single j 1)| ≤ Mj j := hMj j x
      _ ≤ |Mj j| := le_abs_self _
      _ ≤ ∑ j, |Mj j| := Finset.single_le_sum (f := fun j => |Mj j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ j)
  obtain ⟨M, hM0, hM⟩ := hM
  set N : ℝ := ∑ n : Fin 2, ∑ _s : Fin n.val → Fin d, (1 : ℝ) with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun _ _ => zero_le_one
  refine ⟨N * (B + M), mul_nonneg hN0 (add_nonneg hB0 hM0), fun u => ?_⟩
  set v := cutoffMulElem hζ u with hv
  -- each component of `v` is bounded by `(B + M) ‖u‖`
  have hcomp : ∀ (n : Fin 2) (s : Fin n.val → Fin d),
      (WkpU.derivELpNorm v n.val s).toReal ≤ (B + M) * ‖u‖ := by
    intro n s
    have hu0 : eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) ≤ WkpU.eNorm 1 p u :=
      WkpU.derivELpNorm_zero_le_eNorm u
    have hu1 : ∀ j : Fin d, eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) p
        (μU d U) ≤ WkpU.eNorm 1 p u := fun j =>
      (WkpU.derivELpNorm_one_eq u (fun _ => j)).symm.le.trans
        (WkpU.derivELpNorm_le_eNorm u 1 le_rfl _)
    have hfin : (ENNReal.ofReal (B + M)) * WkpU.eNorm 1 p u ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (WkpU.eNorm_ne_top u)
    have key : WkpU.derivELpNorm v n.val s ≤ ENNReal.ofReal (B + M) * WkpU.eNorm 1 p u := by
      rcases n with ⟨m, hm⟩
      match m, hm with
      | 0, _ =>
        simp only [WkpU.derivELpNorm]
        rw [eLpNorm_congr_ae (cutoffMulElem_coe hζ u)]
        calc eLpNorm (fun x => ζ x * u x) p (μU d U)
            ≤ ‖B‖ₑ * eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) :=
              eLpNorm_mul_le_of_abs_le_of_aestronglyMeasurable hB0 hB
                (hζ.2.2.continuous.aestronglyMeasurable.mul (WkpU.aestronglyMeasurable u))
          _ ≤ ENNReal.ofReal (B + M) * WkpU.eNorm 1 p u := by
              rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hB0]
              exact mul_le_mul (ENNReal.ofReal_le_ofReal (by linarith)) hu0 bot_le bot_le
      | 1, _ =>
        rw [WkpU.derivELpNorm_one_eq, eLpNorm_congr_ae (weakDeriv_cutoffMulElem_ae hζ u s)]
        have hζm : AEStronglyMeasurable ζ (μU d U) := hζ.2.2.continuous.aestronglyMeasurable
        have hDζm : AEStronglyMeasurable (fun x => fderiv ℝ ζ x (Pi.single (s 0) 1)) (μU d U) :=
          (fderiv_single_mem_Cc_inftyU hζ (s 0)).2.2.continuous.aestronglyMeasurable
        calc eLpNorm (fun x => ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ => s 0) : (Fin d → ℝ) → ℝ) x
              + fderiv ℝ ζ x (Pi.single (s 0) 1) * (u : (Fin d → ℝ) → ℝ) x) p (μU d U)
            ≤ eLpNorm (fun x => ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ => s 0) : (Fin d → ℝ) → ℝ) x)
                p (μU d U)
              + eLpNorm (fun x => fderiv ℝ ζ x (Pi.single (s 0) 1) * (u : (Fin d → ℝ) → ℝ) x)
                p (μU d U) :=
              eLpNorm_add_le Fact.out
          _ ≤ ‖B‖ₑ * eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => s 0) : (Fin d → ℝ) → ℝ) p (μU d U)
              + ‖M‖ₑ * eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) :=
              add_le_add
                (eLpNorm_mul_le_of_abs_le_of_aestronglyMeasurable hB0 hB
                  (hζm.mul (WkpU.weakDeriv_memLp u 1 le_rfl _).aestronglyMeasurable))
                (eLpNorm_mul_le_of_abs_le_of_aestronglyMeasurable hM0 (hM (s 0))
                  (hDζm.mul (WkpU.aestronglyMeasurable u)))
          _ ≤ ENNReal.ofReal B * WkpU.eNorm 1 p u + ENNReal.ofReal M * WkpU.eNorm 1 p u := by
              rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hB0, Real.enorm_eq_ofReal_abs,
                abs_of_nonneg hM0]
              exact add_le_add (mul_le_mul_right (hu1 (s 0)) _) (mul_le_mul_right hu0 _)
          _ = ENNReal.ofReal (B + M) * WkpU.eNorm 1 p u := by
              rw [ENNReal.ofReal_add hB0 hM0, add_mul]
    have h1 := ENNReal.toReal_mono hfin key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (add_nonneg hB0 hM0)] at h1
  calc ‖v‖ ≤ ∑ n : Fin 2, ∑ s : Fin n.val → Fin d, (WkpU.derivELpNorm v n.val s).toReal :=
        WkpU.norm_le_sum_derivELpNorm v
    _ ≤ ∑ n : Fin 2, ∑ _s : Fin n.val → Fin d, (B + M) * ‖u‖ :=
        Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hcomp n s
    _ = N * (B + M) * ‖u‖ := by
        rw [hN, mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [one_mul]

/-! ## Extension by zero of a compactly supported `W^{1,p}(U)` function -/

/-- [tbnode: ref:d1a12e2dc975a32a108aca4b] **Extension by zero.** If `v ∈ W^{1,p}(U)` and `v`, `∇v` vanish a.e. outside a compact
`K ⊆ U`, then the zero extension of `v` lies in `W^{1,p}(ℝᵈ)`, agrees with `v` a.e. on `U`,
vanishes a.e. outside `U`, and has the same norm bound `‖v⁰‖ ≤ ‖v‖`.
Reference: `Sobolev.exists_zeroExt` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionBall.lean`). -/
theorem exists_zeroExt {U : Set (Fin d → ℝ)} (hU : IsOpen U) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hv0 : ∀ᵐ x ∂(μU d U), x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0)
    (hvd : ∀ j : Fin d, ∀ᵐ x ∂(μU d U), x ∉ K →
      (WkpU.weakDeriv v 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x = 0) :
    ∃ v₀ : WkpU d 1 p univ isOpen_univ,
      (⇑v₀ : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] ⇑v ∧
      (∀ᵐ x ∂(μU d univ), x ∉ U → (v₀ : (Fin d → ℝ) → ℝ) x = 0) ∧ ‖v₀‖ ≤ ‖v‖ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hUm : MeasurableSet U := hU.measurableSet
  have hμ : μU d univ = volume := Measure.restrict_univ
  -- the zero extensions
  set f : (Fin d → ℝ) → ℝ := U.indicator (⇑v : (Fin d → ℝ) → ℝ) with hf
  set g : Fin d → (Fin d → ℝ) → ℝ := fun j =>
    U.indicator (WkpU.weakDeriv v 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) with hg
  have hfLp : MemLp f p (μU d univ) := by
    rw [hμ, memLp_indicator_iff_restrict hUm.nullMeasurableSet]; exact WkpU.memLp v
  have hgLp : ∀ j, MemLp (g j) p (μU d univ) := fun j => by
    rw [hμ, memLp_indicator_iff_restrict hUm.nullMeasurableSet]; exact WkpU.weakDeriv_memLp v 1 le_rfl _
  have hfN : eLpNorm f p (μU d univ) = eLpNorm (⇑v : (Fin d → ℝ) → ℝ) p (μU d U) := by
    rw [hμ, eLpNorm_indicator_eq_eLpNorm_restrict hUm.nullMeasurableSet]; rfl
  have hgN : ∀ j, eLpNorm (g j) p (μU d univ)
      = eLpNorm (WkpU.weakDeriv v 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) p (μU d U) := fun j => by
    rw [hμ, eLpNorm_indicator_eq_eLpNorm_restrict hUm.nullMeasurableSet]; rfl
  -- classes
  have hfloc : LocallyIntegrableOn f univ volume :=
    (extZ_locallyIntegrable hU (WkpU.memLp v)).locallyIntegrableOn univ
  have hgloc : ∀ j, LocallyIntegrableOn (g j) univ volume := fun j =>
    (extZ_locallyIntegrable hU (WkpU.weakDeriv_memLp v 1 le_rfl (fun _ => j))).locallyIntegrableOn
      univ
  set fc : Lp_locU d 1 univ := Lp_locU.ofLocallyIntegrableOn isOpen_univ hfloc with hfc
  set gc : Fin d → Lp_locU d 1 univ := fun j => Lp_locU.ofLocallyIntegrableOn isOpen_univ (hgloc j)
    with hgc
  have hfc_coe : ((fc : (Fin d → ℝ) →ₘ[μU d univ] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d univ] f :=
    Lp_locU.ofLocallyIntegrableOn_coe isOpen_univ _
  have hgc_coe : ∀ j, ((gc j : (Fin d → ℝ) →ₘ[μU d univ] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d univ] g j :=
    fun j => Lp_locU.ofLocallyIntegrableOn_coe isOpen_univ _
  -- the auxiliary cutoff equal to `1` near `K`
  obtain ⟨O, hOo, hKO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨χ, hχ, hχ1, -⟩ := exists_cutoff_of_subset hU hOc hOU
  -- weak derivatives of the zero extension
  have hweak : ∀ j, IsWeakMultiDerivU univ (fun _ : Fin 1 => j) fc (gc j) := by
    intro j
    rw [isWeakMultiDerivU_fin_one_iff]
    intro ψ hψ
    obtain ⟨hψc, -, hψs⟩ := id hψ
    have hψd : Differentiable ℝ ψ := hψs.differentiable (by simp)
    have hχd : Differentiable ℝ χ := hχ.2.2.differentiable (by simp)
    -- the localized test function `φ = ψ χ ∈ C_c^∞(U)`
    set φ : (Fin d → ℝ) → ℝ := fun x => ψ x * χ x with hφ
    have hφmem : φ ∈ Cc_inftyU d U := smooth_mul_mem_Cc_inftyU hψs hχ
    -- on `O`, `φ = ψ` so the derivatives agree
    have hDφ : ∀ x ∈ O, fderiv ℝ φ x (Pi.single j 1) = fderiv ℝ ψ x (Pi.single j 1) := by
      intro x hx
      have hev : φ =ᶠ[𝓝 x] ψ := by
        filter_upwards [hOo.mem_nhds hx] with y hy
        rw [hφ]; simp only; rw [hχ1 hy, Pi.one_apply, mul_one]
      rw [hev.fderiv_eq]
    have hφK : ∀ x ∈ K, φ x = ψ x := fun x hx => by
      rw [hφ]; simp only; rw [hχ1 (hKO hx), Pi.one_apply, mul_one]
    -- the weak-derivative identity for `v` and `φ`
    have hwv := (isWeakMultiDerivU_fin_one_iff j v.val _).mp
      (WeakmultiderivU_spec _ v.val (fun _ => j) (WkpU.hasWeakDeriv v 1 le_rfl _)) φ hφmem
    -- rewrite both sides
    have e1 : ∫ x in univ, (fc : (Fin d → ℝ) → ℝ) x * fderiv ℝ ψ x (Pi.single j 1)
        = ∫ x in U, (v : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single j 1) := by
      have h1 : ∫ x in univ, (fc : (Fin d → ℝ) → ℝ) x * fderiv ℝ ψ x (Pi.single j 1)
          = ∫ x in univ, U.indicator
              (fun y => (v : (Fin d → ℝ) → ℝ) y * fderiv ℝ ψ y (Pi.single j 1)) x := by
        refine integral_congr_ae ?_
        filter_upwards [hfc_coe] with x hx
        rw [hx, hf, Set.indicator_mul_left]
      rw [h1, integral_indicator hUm, Measure.restrict_restrict hUm, inter_univ]
      refine integral_congr_ae ?_
      filter_upwards [hv0] with x hx
      by_cases hxK : x ∈ K
      · rw [hDφ x (hKO hxK)]
      · rw [hx hxK, zero_mul, zero_mul]
    have e2 : ∫ x in univ, (gc j : (Fin d → ℝ) → ℝ) x * ψ x
        = ∫ x in U, (WkpU.weakDeriv v 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x * φ x := by
      have h1 : ∫ x in univ, (gc j : (Fin d → ℝ) → ℝ) x * ψ x
          = ∫ x in univ, U.indicator
              (fun y => (WkpU.weakDeriv v 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) y * ψ y) x := by
        refine integral_congr_ae ?_
        filter_upwards [hgc_coe j] with x hx
        rw [hx, hg]; simp only; rw [Set.indicator_mul_left]
      rw [h1, integral_indicator hUm, Measure.restrict_restrict hUm, inter_univ]
      refine integral_congr_ae ?_
      filter_upwards [hvd j] with x hx
      by_cases hxK : x ∈ K
      · rw [hφK x hxK]
      · rw [hx hxK, zero_mul, zero_mul]
    rw [e1, e2]
    exact hwv
  have hmem : fc ∈ WkpU d 1 p univ isOpen_univ :=
    mem_WkpU_one_of_weakDerivs fc ((memLp_congr_ae hfc_coe).mpr hfLp) gc hweak
      (fun j => (memLp_congr_ae (hgc_coe j)).mpr (hgLp j))
  set v₀ : WkpU d 1 p univ isOpen_univ := ⟨fc, hmem⟩ with hv₀
  have hv₀_coe : (⇑v₀ : (Fin d → ℝ) → ℝ) =ᵐ[μU d univ] f := hfc_coe
  have hweak' : ∀ s : Fin 1 → Fin d, IsWeakMultiDerivU univ s fc (gc (s 0)) := by
    intro s
    have h := hweak (s 0)
    rwa [fin_one_fun_eq s] at h
  have hv₀_deriv : ∀ s : Fin 1 → Fin d, (WkpU.weakDeriv v₀ 1 le_rfl s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d univ] g (s 0) := fun s =>
    (WeakmultiderivU_unique isOpen_univ s v₀.val (WkpU.hasWeakDeriv v₀ 1 le_rfl s) (gc (s 0))
      (hweak' s)).trans (hgc_coe (s 0))
  refine ⟨v₀, ?_, ?_, ?_⟩
  · have h1 : (⇑v₀ : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] f :=
      ae_mono (Measure.restrict_mono (subset_univ U) le_rfl) hv₀_coe
    filter_upwards [h1, ae_restrict_mem hUm] with x hx hxU
    rw [hx, hf, Set.indicator_of_mem hxU]
  · filter_upwards [hv₀_coe] with x hx hxU
    rw [hx, hf, Set.indicator_of_notMem hxU]
  · rw [← one_mul ‖v‖]
    refine WkpU.norm_le_of_derivELpNorm_le v₀ v zero_le_one fun n s => ?_
    rw [ENNReal.ofReal_one, one_mul]
    match n with
    | 0 =>
      simp only [WkpU.derivELpNorm]
      rw [eLpNorm_congr_ae hv₀_coe, hfN]
    | 1 =>
      rw [WkpU.derivELpNorm_one_eq, WkpU.derivELpNorm_one_eq, eLpNorm_congr_ae (hv₀_deriv s), hgN]
      have h2 : WkpU.weakDeriv v 1 le_rfl (fun _ => s 0) = WkpU.weakDeriv v 1 le_rfl s :=
        congrArg _ (fin_one_fun_eq s)
      rw [h2]
    | m + 2 =>
      rw [WkpU.derivELpNorm_succ_succ]
      exact bot_le

/-! ## The extension operator on the sup-norm unit ball -/

/-! ## Restriction `W^{1,p}(ℝᵈ) → W^{1,p}(U')` -/

section Restrict

variable {U' : Set (Fin d → ℝ)}

end Restrict

end Sobolev

end Library

namespace Library

open MeasureTheory ENNReal Filter Topology Set
open scoped ContDiff

namespace Sobolev

variable {d : ℕ+} {U' : Set (Fin d → ℝ)}

/-- Two elements of `W^{k,p}(U)` agreeing a.e. are equal (local copy of the extensionality
principle, avoiding a heavy import).
Reference: `Sobolev.WkpU.ext_ae_of_coeFn` (`PDE/FunctionSpaces/SobolevSpace/SmoothApproximationBall.lean`). -/
theorem WkpU.ext_ae_of_coeFn {U : Set (Fin d → ℝ)} {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞}
    {f g : WkpU d k p U hU} (h : ⇑f =ᵐ[μU d U] ⇑g) : f = g :=
  Subtype.ext (Subtype.ext (AEEqFun.ext h))

end Sobolev

end Library

namespace Library

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

/-! ## Restriction to an open subset -/

section Restrict

variable {U U' : Set (Fin d → ℝ)}

/-- **Restriction** of `u ∈ W^{1,p}(U)` to `W^{1,p}(U')` for an open `U' ⊆ U`.
Reference: `Sobolev.WkpU.restrictTo` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
noncomputable def WkpU.restrictTo {hU : IsOpen U} (hU' : IsOpen U') (hsub : U' ⊆ U) {p : ℝ≥0∞}
    (u : WkpU d 1 p U hU) : WkpU d 1 p U' hU' :=
  ⟨restrictClassTo hU' hsub u.val,
    mem_WkpU_one_of_weakDerivs (restrictClassTo hU' hsub u.val)
      ((memLp_congr_ae (restrictClassTo_coe hU' hsub u.val)).mpr
        ((WkpU.memLp u).mono_measure (Measure.restrict_mono hsub le_rfl)))
      (fun j => restrictClassTo hU' hsub (WkpU.weakDerivClass u 1 le_rfl (fun _ => j)))
      (fun j => isWeakMultiDerivU_restrictClassTo hU' hsub (fun _ => j)
        (WeakmultiderivU_spec _ u.val (fun _ => j) (WkpU.hasWeakDeriv u 1 le_rfl _)))
      (fun j => (memLp_congr_ae (restrictClassTo_coe hU' hsub _)).mpr
        ((WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => j)).mono_measure
          (Measure.restrict_mono hsub le_rfl)))⟩

/-- Reference: `Sobolev.WkpU.restrictTo_coe` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem WkpU.restrictTo_coe {hU : IsOpen U} (hU' : IsOpen U') (hsub : U' ⊆ U) {p : ℝ≥0∞}
    (u : WkpU d 1 p U hU) :
    (⇑(WkpU.restrictTo hU' hsub u) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U'] (⇑u : (Fin d → ℝ) → ℝ) :=
  restrictClassTo_coe hU' hsub u.val

/-- Reference: `Sobolev.WkpU.weakDeriv_restrictTo_ae` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem WkpU.weakDeriv_restrictTo_ae {hU : IsOpen U} (hU' : IsOpen U') (hsub : U' ⊆ U)
    {p : ℝ≥0∞} (u : WkpU d 1 p U hU) (j : Fin d) :
    (WkpU.weakDeriv (WkpU.restrictTo hU' hsub u) 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U'] (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) := by
  have hw : IsWeakMultiDerivU U' (fun _ : Fin 1 => j) (restrictClassTo hU' hsub u.val)
      (restrictClassTo hU' hsub (WkpU.weakDerivClass u 1 le_rfl (fun _ => j))) :=
    isWeakMultiDerivU_restrictClassTo hU' hsub (fun _ => j)
      (WeakmultiderivU_spec _ u.val (fun _ => j) (WkpU.hasWeakDeriv u 1 le_rfl _))
  exact (WeakmultiderivU_unique hU' _ _
    (WkpU.hasWeakDeriv (WkpU.restrictTo hU' hsub u) 1 le_rfl _) _ hw).trans
    (restrictClassTo_coe hU' hsub _)

/-- `WkpU.weakDeriv_restrictTo_ae` for an arbitrary first-order multi-index `s`.
Reference: `Sobolev.WkpU.weakDeriv_restrictTo_ae'` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem WkpU.weakDeriv_restrictTo_ae' {hU : IsOpen U} (hU' : IsOpen U') (hsub : U' ⊆ U)
    {p : ℝ≥0∞} (u : WkpU d 1 p U hU) (s : Fin 1 → Fin d) :
    (WkpU.weakDeriv (WkpU.restrictTo hU' hsub u) 1 le_rfl s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U'] (WkpU.weakDeriv u 1 le_rfl s : (Fin d → ℝ) → ℝ) := by
  have h := WkpU.weakDeriv_restrictTo_ae hU' hsub u (s 0)
  have e1 : WkpU.weakDeriv (WkpU.restrictTo hU' hsub u) 1 le_rfl (fun _ => s 0)
      = WkpU.weakDeriv (WkpU.restrictTo hU' hsub u) 1 le_rfl s := congrArg _ (fin_one_fun_eq s)
  have e2 : WkpU.weakDeriv u 1 le_rfl (fun _ => s 0) = WkpU.weakDeriv u 1 le_rfl s :=
    congrArg _ (fin_one_fun_eq s)
  rw [← e1, ← e2]
  exact h

/-- Restriction is non-expansive.
Reference: `Sobolev.WkpU.norm_restrictTo_le` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem WkpU.norm_restrictTo_le {hU : IsOpen U} (hU' : IsOpen U') (hsub : U' ⊆ U) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : WkpU d 1 p U hU) : ‖WkpU.restrictTo hU' hsub u‖ ≤ ‖u‖ := by
  have hle : μU d U' ≤ μU d U := Measure.restrict_mono hsub le_rfl
  rw [← one_mul ‖u‖]
  refine WkpU.norm_le_of_derivELpNorm_le _ _ zero_le_one fun n s => ?_
  rw [ENNReal.ofReal_one, one_mul]
  match n with
  | 0 =>
    simp only [WkpU.derivELpNorm]
    rw [eLpNorm_congr_ae (WkpU.restrictTo_coe hU' hsub u)]
    exact eLpNorm_mono_measure _ hle
  | 1 =>
    rw [WkpU.derivELpNorm_one_eq, WkpU.derivELpNorm_one_eq,
      eLpNorm_congr_ae (WkpU.weakDeriv_restrictTo_ae' hU' hsub u s)]
    exact eLpNorm_mono_measure _ hle
  | m + 2 =>
    rw [WkpU.derivELpNorm_succ_succ]
    exact bot_le

/-- Reference: `Sobolev.WkpU.restrictTo_add` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem WkpU.restrictTo_add {hU : IsOpen U} (hU' : IsOpen U') (hsub : U' ⊆ U) {p : ℝ≥0∞}
    (u v : WkpU d 1 p U hU) :
    WkpU.restrictTo hU' hsub (u + v) = WkpU.restrictTo hU' hsub u + WkpU.restrictTo hU' hsub v := by
  apply WkpU.ext_ae_of_coeFn
  have hle : μU d U' ≤ μU d U := Measure.restrict_mono hsub le_rfl
  filter_upwards [WkpU.restrictTo_coe hU' hsub (u + v), WkpU.restrictTo_coe hU' hsub u,
    WkpU.restrictTo_coe hU' hsub v, ae_mono hle (WkpU.coeFn_add u v),
    WkpU.coeFn_add (WkpU.restrictTo hU' hsub u) (WkpU.restrictTo hU' hsub v)]
    with x h1 h2 h3 h4 h5
  rw [h1, h4, h5, h2, h3]

/-- Reference: `Sobolev.WkpU.restrictTo_smul` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem WkpU.restrictTo_smul {hU : IsOpen U} (hU' : IsOpen U') (hsub : U' ⊆ U) {p : ℝ≥0∞}
    (a : ℝ) (u : WkpU d 1 p U hU) :
    WkpU.restrictTo hU' hsub (a • u) = a • WkpU.restrictTo hU' hsub u := by
  apply WkpU.ext_ae_of_coeFn
  have hle : μU d U' ≤ μU d U := Measure.restrict_mono hsub le_rfl
  filter_upwards [WkpU.restrictTo_coe hU' hsub (a • u), WkpU.restrictTo_coe hU' hsub u,
    ae_mono hle (WkpU.coeFn_smul a u), WkpU.coeFn_smul a (WkpU.restrictTo hU' hsub u)]
    with x h1 h2 h3 h4
  rw [h1, h3, h4, h2]

end Restrict

/-! ## Multiplication by a global `C_c^∞(ℝᵈ)` function -/

section GlobalMul

variable {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} {ζ : (Fin d → ℝ) → ℝ}

/-- The partial derivatives of a `C_c^∞(ℝᵈ)` function are bounded.
Reference: `Sobolev.exists_abs_fderiv_single_le` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem exists_abs_fderiv_single_le (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (j : Fin d) : ∃ M : ℝ, ∀ x, |fderiv ℝ ζ x (Pi.single j 1)| ≤ M :=
  exists_abs_le_of_hasCompactSupport (continuous_partial hζ j) (hζc.fderiv_apply ℝ _)

/-- The product `ζ · u` of a global `C^∞` function with an `L¹_loc(U)` class.
Reference: `Sobolev.globalMulClass` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
noncomputable def globalMulClass (hζ : ContDiff ℝ ∞ ζ) (u : Lp_locU d 1 U) : Lp_locU d 1 U :=
  contMul (U := U) hζ.continuous u

/-- Reference: `Sobolev.globalMulClass_coe` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem globalMulClass_coe (hζ : ContDiff ℝ ∞ ζ) (u : Lp_locU d 1 U) :
    ((globalMulClass hζ u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => ζ x * (u : (Fin d → ℝ) → ℝ) x :=
  contMul_coe _ u

/-- The candidate derivative class `ζ ∂ⱼu + (∂ⱼζ) u`.
Reference: `Sobolev.globalMulDerivClass` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
noncomputable def globalMulDerivClass (hζ : ContDiff ℝ ∞ ζ) (u g : Lp_locU d 1 U) (j : Fin d) :
    Lp_locU d 1 U :=
  contMul (U := U) hζ.continuous g + contMul (U := U) (continuous_partial hζ j) u

/-- Reference: `Sobolev.globalMulDerivClass_coe` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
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
Reference: `Sobolev.isWeakMultiDerivU_globalMulClass` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem isWeakMultiDerivU_globalMulClass (hζ : ContDiff ℝ ∞ ζ) (u : WkpU d 1 p U hU)
    (j : Fin d) :
    IsWeakMultiDerivU U (fun _ : Fin 1 => j) (globalMulClass hζ u.val)
      (globalMulDerivClass hζ u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ => j)) j) :=
  isWeakMultiDerivU_smooth_mul hU j
    (WeakmultiderivU_spec U u.val (fun _ => j) (WkpU.hasWeakDeriv u 1 le_rfl (fun _ => j))) hζ

/-- Reference: `Sobolev.memLp_globalMulClass` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem memLp_globalMulClass (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (u : Lp_locU d 1 U) (hu : MemLp (u : (Fin d → ℝ) → ℝ) p (μU d U)) :
    MemLp ((globalMulClass hζ u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_hasCompactSupport hζ.continuous hζc
  exact (memLp_congr_ae (globalMulClass_coe hζ u)).mpr
    (memLp_contMul_of_bounded hζ.continuous.aestronglyMeasurable hC hu)

/-- Reference: `Sobolev.memLp_globalMulDerivClass` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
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
Reference: `Sobolev.globalMulClass_mem_WkpU` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem globalMulClass_mem_WkpU (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (u : WkpU d 1 p U hU) : globalMulClass hζ u.val ∈ WkpU d 1 p U hU :=
  mem_WkpU_one_of_weakDerivs _ (memLp_globalMulClass hζ hζc u.val (WkpU.memLp u))
    (fun j => globalMulDerivClass hζ u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ => j)) j)
    (fun j => isWeakMultiDerivU_globalMulClass hζ u j)
    (fun j => memLp_globalMulDerivClass hζ hζc u.val _ (WkpU.memLp u)
      (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => j)) j)

/-- The element `ζu ∈ W^{1,p}(U)` for a global cut-off `ζ ∈ C_c^∞(ℝᵈ)`.
Reference: `Sobolev.globalMulElem` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
noncomputable def globalMulElem (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (u : WkpU d 1 p U hU) : WkpU d 1 p U hU :=
  ⟨globalMulClass hζ u.val, globalMulClass_mem_WkpU hζ hζc u⟩

/-- Reference: `Sobolev.globalMulElem_coe` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem globalMulElem_coe (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (u : WkpU d 1 p U hU) :
    (⇑(globalMulElem hζ hζc u) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => ζ x * (u : (Fin d → ℝ) → ℝ) x :=
  globalMulClass_coe hζ u.val

/-- **Leibniz formula**: `∂ⱼ(ζu) = ζ ∂ⱼu + (∂ⱼζ) u` a.e. on `U`.
Reference: `Sobolev.weakDeriv_globalMulElem_ae` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem weakDeriv_globalMulElem_ae (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (u : WkpU d 1 p U hU) (j : Fin d) :
    (WkpU.weakDeriv (globalMulElem hζ hζc u) 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x
        + fderiv ℝ ζ x (Pi.single j 1) * (u : (Fin d → ℝ) → ℝ) x := by
  have hw := isWeakMultiDerivU_globalMulClass hζ u j
  exact (WeakmultiderivU_unique hU (fun _ => j) (globalMulElem hζ hζc u).val
    (WkpU.hasWeakDeriv (globalMulElem hζ hζc u) 1 le_rfl _) _ hw).trans
    (globalMulDerivClass_coe hζ u.val _ j)

/-- `weakDeriv_globalMulElem_ae` for an arbitrary first-order multi-index `s : Fin 1 → Fin d`.
Reference: `Sobolev.weakDeriv_globalMulElem_ae'` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem weakDeriv_globalMulElem_ae' (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (u : WkpU d 1 p U hU) (s : Fin 1 → Fin d) :
    (WkpU.weakDeriv (globalMulElem hζ hζc u) 1 le_rfl s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ => s 0) : (Fin d → ℝ) → ℝ) x
        + fderiv ℝ ζ x (Pi.single (s 0) 1) * (u : (Fin d → ℝ) → ℝ) x := by
  have h := weakDeriv_globalMulElem_ae hζ hζc u (s 0)
  have e : WkpU.weakDeriv (globalMulElem hζ hζc u) 1 le_rfl (fun _ => s 0)
      = WkpU.weakDeriv (globalMulElem hζ hζc u) 1 le_rfl s := congrArg _ (fin_one_fun_eq s)
  rw [← e]
  exact h

/-- [tbnode: ref:33a657e9f856b332b5b25786] **Boundedness of the multiplication by a global cut-off**: for a fixed `ζ ∈ C_c^∞(ℝᵈ)` there
is `C` with `‖ζu‖_{W^{1,p}(U)} ≤ C ‖u‖_{W^{1,p}(U)}` for all `u`.
Reference: `Sobolev.exists_norm_globalMulElem_le` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem exists_norm_globalMulElem_le [Fact (1 ≤ p)] (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpU d 1 p U hU, ‖globalMulElem hζ hζc u‖ ≤ C * ‖u‖ := by
  obtain ⟨B, hB⟩ := exists_abs_le_of_hasCompactSupport hζ.continuous hζc
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  -- a uniform bound on all partial derivatives of `ζ`
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : Fin d) x, |fderiv ℝ ζ x (Pi.single j 1)| ≤ M := by
    choose Mj hMj using exists_abs_fderiv_single_le hζ hζc
    refine ⟨∑ j, |Mj j|, Finset.sum_nonneg fun j _ => abs_nonneg _, fun j x => ?_⟩
    calc |fderiv ℝ ζ x (Pi.single j 1)| ≤ Mj j := hMj j x
      _ ≤ |Mj j| := le_abs_self _
      _ ≤ ∑ j, |Mj j| := Finset.single_le_sum (f := fun j => |Mj j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ j)
  obtain ⟨M, hM0, hM⟩ := hM
  set N : ℝ := ∑ n : Fin 2, ∑ _s : Fin n.val → Fin d, (1 : ℝ) with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun _ _ => zero_le_one
  refine ⟨N * (B + M), mul_nonneg hN0 (add_nonneg hB0 hM0), fun u => ?_⟩
  set v := globalMulElem hζ hζc u with hv
  -- each component of `v` is bounded by `(B + M) ‖u‖`
  have hcomp : ∀ (n : Fin 2) (s : Fin n.val → Fin d),
      (WkpU.derivELpNorm v n.val s).toReal ≤ (B + M) * ‖u‖ := by
    intro n s
    have hu0 : eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) ≤ WkpU.eNorm 1 p u :=
      WkpU.derivELpNorm_zero_le_eNorm u
    have hu1 : ∀ j : Fin d, eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) p
        (μU d U) ≤ WkpU.eNorm 1 p u := fun j =>
      (WkpU.derivELpNorm_one_eq u (fun _ => j)).symm.le.trans
        (WkpU.derivELpNorm_le_eNorm u 1 le_rfl _)
    have hfin : (ENNReal.ofReal (B + M)) * WkpU.eNorm 1 p u ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (WkpU.eNorm_ne_top u)
    have key : WkpU.derivELpNorm v n.val s ≤ ENNReal.ofReal (B + M) * WkpU.eNorm 1 p u := by
      rcases n with ⟨m, hm⟩
      match m, hm with
      | 0, _ =>
        simp only [WkpU.derivELpNorm]
        rw [eLpNorm_congr_ae (globalMulElem_coe hζ hζc u)]
        calc eLpNorm (fun x => ζ x * u x) p (μU d U)
            ≤ ‖B‖ₑ * eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) :=
              eLpNorm_mul_le_of_abs_le_of_aestronglyMeasurable hB0 hB
                (hζ.continuous.aestronglyMeasurable.mul (WkpU.aestronglyMeasurable u))
          _ ≤ ENNReal.ofReal (B + M) * WkpU.eNorm 1 p u := by
              rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hB0]
              exact mul_le_mul (ENNReal.ofReal_le_ofReal (by linarith)) hu0 bot_le bot_le
      | 1, _ =>
        rw [WkpU.derivELpNorm_one_eq, eLpNorm_congr_ae (weakDeriv_globalMulElem_ae' hζ hζc u s)]
        have hζm : AEStronglyMeasurable ζ (μU d U) := hζ.continuous.aestronglyMeasurable
        have hDζm : AEStronglyMeasurable (fun x => fderiv ℝ ζ x (Pi.single (s 0) 1)) (μU d U) :=
          (continuous_partial hζ (s 0)).aestronglyMeasurable
        calc eLpNorm (fun x => ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ => s 0) : (Fin d → ℝ) → ℝ) x
              + fderiv ℝ ζ x (Pi.single (s 0) 1) * (u : (Fin d → ℝ) → ℝ) x) p (μU d U)
            ≤ eLpNorm (fun x => ζ x * (WkpU.weakDeriv u 1 le_rfl (fun _ => s 0) : (Fin d → ℝ) → ℝ) x)
                p (μU d U)
              + eLpNorm (fun x => fderiv ℝ ζ x (Pi.single (s 0) 1) * (u : (Fin d → ℝ) → ℝ) x)
                p (μU d U) :=
              eLpNorm_add_le Fact.out
          _ ≤ ‖B‖ₑ * eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => s 0) : (Fin d → ℝ) → ℝ) p (μU d U)
              + ‖M‖ₑ * eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) :=
              add_le_add
                (eLpNorm_mul_le_of_abs_le_of_aestronglyMeasurable hB0 hB
                  (hζm.mul (WkpU.weakDeriv_memLp u 1 le_rfl _).aestronglyMeasurable))
                (eLpNorm_mul_le_of_abs_le_of_aestronglyMeasurable hM0 (hM (s 0))
                  (hDζm.mul (WkpU.aestronglyMeasurable u)))
          _ ≤ ENNReal.ofReal B * WkpU.eNorm 1 p u + ENNReal.ofReal M * WkpU.eNorm 1 p u := by
              rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hB0, Real.enorm_eq_ofReal_abs,
                abs_of_nonneg hM0]
              exact add_le_add (mul_le_mul_right (hu1 (s 0)) _) (mul_le_mul_right hu0 _)
          _ = ENNReal.ofReal (B + M) * WkpU.eNorm 1 p u := by
              rw [ENNReal.ofReal_add hB0 hM0, add_mul]
    have h1 := ENNReal.toReal_mono hfin key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (add_nonneg hB0 hM0)] at h1
  calc ‖v‖ ≤ ∑ n : Fin 2, ∑ s : Fin n.val → Fin d, (WkpU.derivELpNorm v n.val s).toReal :=
        WkpU.norm_le_sum_derivELpNorm v
    _ ≤ ∑ n : Fin 2, ∑ _s : Fin n.val → Fin d, (B + M) * ‖u‖ :=
        Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hcomp n s
    _ = N * (B + M) * ‖u‖ := by
        rw [hN, mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [one_mul]

/-- Reference: `Sobolev.globalMulElem_add` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem globalMulElem_add (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (u v : WkpU d 1 p U hU) :
    globalMulElem hζ hζc (u + v) = globalMulElem hζ hζc u + globalMulElem hζ hζc v := by
  apply WkpU.ext_ae_of_coeFn
  filter_upwards [globalMulElem_coe hζ hζc (u + v), globalMulElem_coe hζ hζc u,
    globalMulElem_coe hζ hζc v, WkpU.coeFn_add u v,
    WkpU.coeFn_add (globalMulElem hζ hζc u) (globalMulElem hζ hζc v)] with x h1 h2 h3 h4 h5
  rw [h1, h5, h2, h3, h4, mul_add]

/-- Reference: `Sobolev.globalMulElem_smul` (`PDE/FunctionSpaces/SobolevSpace/WkpURestrictMul.lean`). -/
theorem globalMulElem_smul (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (a : ℝ)
    (u : WkpU d 1 p U hU) :
    globalMulElem hζ hζc (a • u) = a • globalMulElem hζ hζc u := by
  apply WkpU.ext_ae_of_coeFn
  filter_upwards [globalMulElem_coe hζ hζc (a • u), globalMulElem_coe hζ hζc u,
    WkpU.coeFn_smul a u, WkpU.coeFn_smul a (globalMulElem hζ hζc u)] with x h1 h2 h3 h4
  rw [h1, h4, h2, h3, smul_eq_mul, smul_eq_mul]
  ring

end GlobalMul

end Sobolev

end Library

namespace Library

open MeasureTheory ENNReal Filter Topology Set

namespace Sobolev.Affine

variable {d : ℕ+}

/-! ## The affine maps -/

/-! ## Transport of a.e. statements, measurability, `L^p` norms and integrals -/

variable {x₀ r : Fin d → ℝ} {U V : Set (Fin d → ℝ)}

/-! ## Test functions pull back to test functions -/

/-! ## The chain rule for iterated derivatives along coordinate directions -/

/-! ## The pullback on `W^{k,p}` -/

variable {k : ℕ} {p : ℝ≥0∞}

/-- Reference: `Sobolev.Affine.pullback_coe` (`PDE/FunctionSpaces/SobolevSpace/WkpUAffineInvariance.lean`). -/
theorem pullback_coe (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (u : WkpU d k p U hU) :
    ⇑(pullback hr hU hV hVeq u) =ᵐ[μU d V] (⇑u : (Fin d → ℝ) → ℝ) ∘ affMap x₀ r :=
  pullbackClass_coe hr hU hVeq u.val

/-- **Componentwise scaling**: `‖D^s(u ∘ A)‖_{L^p(V)} = (∏ⱼ r_{sⱼ}) (∏ᵢ rᵢ)^{-1/p} ‖D^s u‖_{L^p(U)}`
(for every order `n`; both sides vanish for `n > k`).
Reference: `Sobolev.Affine.derivELpNorm_pullback` (`PDE/FunctionSpaces/SobolevSpace/WkpUAffineInvariance.lean`). -/
theorem derivELpNorm_pullback (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (u : WkpU d k p U hU) (n : ℕ) (s : Fin n → Fin d) :
    WkpU.derivELpNorm (pullback hr hU hV hVeq u) n s
      = ‖∏ j, r (s j)‖ₑ *
        (ENNReal.ofReal (∏ i, r i)⁻¹ ^ (1 / p).toReal * WkpU.derivELpNorm u n s) := by
  cases n with
  | zero =>
    simp only [WkpU.derivELpNorm, Finset.univ_eq_empty, Finset.prod_empty, enorm_one, one_mul]
    rw [eLpNorm_congr_ae (pullback_coe hr hU hV hVeq u)]
    exact eLpNorm_comp_affMap hr hU.measurableSet hVeq (WkpU.aestronglyMeasurable u) p
  | succ m =>
    simp only [WkpU.derivELpNorm]
    split_ifs with hn
    · rw [eLpNorm_congr_ae (weakDeriv_pullback_ae hr hU hV hVeq u ⟨m + 1, Nat.succ_pos m⟩ hn s),
        eLpNorm_const_smul, eLpNorm_comp_affMap hr hU.measurableSet hVeq
        (WkpU.weakDeriv_memLp u _ hn s).aestronglyMeasurable]
      rfl
    · simp

/-- Reference: `Sobolev.Affine.enorm_prod_eq_ofReal` (`PDE/FunctionSpaces/SobolevSpace/WkpUAffineInvariance.lean`). -/
theorem enorm_prod_eq_ofReal (hr : ∀ i, 0 < r i) {n : ℕ} (s : Fin n → Fin d) :
    ‖∏ j, r (s j)‖ₑ = ENNReal.ofReal (∏ j, r (s j)) :=
  Real.enorm_eq_ofReal (Finset.prod_nonneg fun j _ => (hr (s j)).le)

/-- **Operator bound**: `‖u ∘ A‖_{W^{k,p}(V)} ≤ (max 1 ‖r‖)^k (∏ᵢ rᵢ)^{-1/p} ‖u‖_{W^{k,p}(U)}`.
Reference: `Sobolev.Affine.norm_pullback_le` (`PDE/FunctionSpaces/SobolevSpace/WkpUAffineInvariance.lean`). -/
theorem norm_pullback_le [Fact (1 ≤ p)] (hr : ∀ i, 0 < r i) (hU : IsOpen U) (hV : IsOpen V)
    (hVeq : affMap x₀ r ⁻¹' U = V) (u : WkpU d k p U hU) :
    ‖pullback hr hU hV hVeq u‖
      ≤ (max 1 ‖r‖) ^ k * (∏ i, r i)⁻¹ ^ (1 / p).toReal * ‖u‖ := by
  have hprod : 0 < ∏ i, r i := prod_pos_of_pos hr
  have hK : 0 ≤ (max 1 ‖r‖) ^ k * (∏ i, r i)⁻¹ ^ (1 / p).toReal := by positivity
  refine WkpU.norm_le_of_derivELpNorm_le _ _ hK fun n s => ?_
  rw [derivELpNorm_pullback hr hU hV hVeq u n s, enorm_prod_eq_ofReal hr s]
  by_cases hnk : n ≤ k
  · have h1 : ∏ j, r (s j) ≤ (max 1 ‖r‖) ^ k := by
      calc ∏ j, r (s j) ≤ ∏ _j : Fin n, max 1 ‖r‖ :=
            Finset.prod_le_prod₀ (fun j _ => (hr (s j)).le) (fun j _ =>
              (le_abs_self _).trans ((norm_le_pi_norm r (s j)).trans (le_max_right _ _)))
        _ = (max 1 ‖r‖) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (max 1 ‖r‖) ^ k := pow_le_pow_right₀ (le_max_left _ _) hnk
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hprod.le) ENNReal.toReal_nonneg, mul_assoc]
    gcongr
  · have h0 : WkpU.derivELpNorm u n s = 0 := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [WkpU.derivELpNorm]
        rw [dif_neg]
        exact fun h => hnk h
    simp [h0]

end Sobolev.Affine

end Library

namespace Library

section
open MeasureTheory

namespace Parabolic.ImprovedRegularity

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Parabolic.ImprovedRegularity
end

end Library

namespace Library

section
open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end

end Library

namespace Library

section
open MeasureTheory Set
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

variable {hU : IsOpen U} {p : ℝ≥0∞}

end Sobolev

end

end Library

namespace Library

section

open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}


end Sobolev


end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

section

open MeasureTheory

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

/-! ## L227: Embeddings of `H¹₀(U)` by zero extension: `H¹₀(U) ⊆ L^∞(U)` in dimension one, `H¹₀(U) ↪ L⁴(U)` for bounded `U ⊆ ℝᵈ`, `d ≤ 4` -/

open MeasureTheory Set
open scoped ENNReal

namespace Inequalities

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Inequalities

end Library
