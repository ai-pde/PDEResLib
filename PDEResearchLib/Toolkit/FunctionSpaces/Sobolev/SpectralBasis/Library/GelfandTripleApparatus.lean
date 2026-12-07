import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Regularity.Library.DirichletLaplacian
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Galerkin.Library.WeakTimeDerivatives

/-! ## L474: Gelfand-triple apparatus: one-dimensional du Bois-Reymond lemmas, the `L²` solution operator of the Dirichlet Laplacian and its eigenbasis, Galerkin bases and projections of `H¹₀(U)`, dual pairings in `L²(0,T;H¹₀)` -/

/-!
The proof cone of the Gelfand-triple time trace theorem
`Parabolic.exists_continuous_rep_of_isWeakTimeDeriv'` (L475).

* `DuBoisReymond.*`, `SobolevOneDim.ae_eq_const_add_integral_of_weak_deriv` — a scalar `L¹` function on
  `(a, b)` with zero (resp. integrable) weak derivative is a.e. constant (resp. a primitive);
* `solOpL2`, `exists_eigenbasis` — the compact, symmetric, positive solution operator of the
  Dirichlet Laplacian on `L²(U)` and its orthonormal eigenbasis (bounded open nonempty `U`);
* `GalerkinBasis`, `exists_galerkinBasis`, `galerkinProj`, `tendsto_galerkinProj` — an `H¹₀`-orthogonal,
  `L²`-orthonormal basis and the `H¹`-contractive projections onto its spans;
* `Parabolic.exists_ae_inner_eq_const_add_integral`, `Parabolic.exists_continuous_rep_of_isWeakTimeDeriv`
  — coefficients of a weakly differentiable curve are primitives, and the time trace for a given
  Galerkin basis.

Adapted from `PDE/Methods/Galerkin/{Basis,Parabolic}/*.lean`,
`PDE/Background/FunctionalAnalysis/DuBoisReymond*.lean`, `PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`.
-/


noncomputable section

namespace Library
/-- The bundled `H¹₀ → H⁻¹` inclusion evaluates by the `L²` pairing.
Reference: `H1U0_inclusion_Hinv_apply` (`PDE/FunctionSpaces/SobolevSpace/GelfandTriple.lean`). -/
@[simp] lemma H1U0_inclusion_Hinv_apply {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (a b : H1U0 d U hU) :
    (H1U0_inclusion_Hinv a) b = inner ℝ (WkpU.toLp a.val) (WkpU.toLp b.val) := rfl
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/DuBoisReymond1D.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace DuBoisReymond
/-- A smooth compactly supported `φ` with `tsupport φ ⊆ (a,b)` and `∫ φ = 0` is the derivative of
a smooth compactly supported `χ` with `tsupport χ ⊆ (a,b)`, namely `χ(x) = ∫_a^x φ`. -/
theorem exists_primitive_of_tsupport_subset {a b : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ioo a b) (h0 : ∫ x, φ x = 0) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioo a b ∧ deriv χ = φ := by
  set χ : ℝ → ℝ := fun x => ∫ t in a..x, φ t with hχ
  have hderiv : deriv χ = φ := funext fun x => hφ.continuous.deriv_integral φ a x
  have hsmooth : ContDiff ℝ ∞ χ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hφ.continuous.integral_hasStrictDerivAt a x).hasDerivAt.differentiableAt,
      ?_⟩
    rw [hderiv]; exact hφ
  by_cases hne : (tsupport φ).Nonempty
  · have hcpt : IsCompact (tsupport φ) := hc
    set m := sInf (tsupport φ) with hm
    set M := sSup (tsupport φ) with hM
    have hmmem : m ∈ tsupport φ := hcpt.sInf_mem hne
    have hMmem : M ∈ tsupport φ := hcpt.sSup_mem hne
    have hmab := hsupp hmmem
    have hMab := hsupp hMmem
    have hle : ∀ t ∈ tsupport φ, m ≤ t ∧ t ≤ M := fun t ht =>
      ⟨csInf_le hcpt.bddBelow ht, le_csSup hcpt.bddAbove ht⟩
    have hzero_lt : ∀ x, x < m → χ x = 0 := by
      intro x hx
      have : ∫ t in a..x, φ t = ∫ t in a..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have h1 := (hle t hmem).1
        rcases le_total a x with hax | hxa
        · rw [uIcc_of_le hax] at ht; linarith [ht.2]
        · rw [uIcc_of_ge hxa] at ht; linarith [ht.2, hmab.1]
      simp only [hχ, this, intervalIntegral.integral_zero]
    have hzero_gt : ∀ x, M < x → χ x = 0 := by
      intro x hx
      have : ∫ t in a..x, φ t = ∫ t, φ t := by
        apply intervalIntegral.integral_eq_integral_of_support_subset
        intro t ht
        have ht' : t ∈ tsupport φ := subset_closure ht
        exact ⟨by linarith [(hle t ht').1, hmab.1], by linarith [(hle t ht').2]⟩
      simp only [hχ, this, h0]
    have hsub : tsupport χ ⊆ Icc m M := by
      apply closure_minimal _ isClosed_Icc
      intro x hx
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h | h
      · exact hx (hzero_lt x h)
      · exact hx (hzero_gt x h)
    refine ⟨χ, hsmooth, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans (Icc_subset_Ioo hmab.1 hMab.2), hderiv⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    have hφ0 : ∀ x, φ x = 0 := fun x =>
      image_eq_zero_of_notMem_tsupport (by rw [hne]; exact notMem_empty x)
    have hχ0 : ∀ x, χ x = 0 := by
      intro x
      simp only [hχ]
      have : (fun t => φ t) = fun _ => (0 : ℝ) := funext hφ0
      rw [this, intervalIntegral.integral_zero]
    have hts : tsupport χ = ∅ := by
      rw [tsupport_eq_empty_iff]
      funext x; exact hχ0 x
    refine ⟨χ, hsmooth, ?_, by rw [hts]; exact empty_subset _, hderiv⟩
    show IsCompact (tsupport χ)
    rw [hts]; exact isCompact_empty
end DuBoisReymond
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/DuBoisReymondL1Interval1D.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace DuBoisReymond
end DuBoisReymond
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/HilbertWeakCompactness.lean` -/
namespace Library
open Filter Topology
open scoped ENNReal
end Library


/-! ### From `PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean` -/
namespace Library
open MeasureTheory Set Filter Topology ENNReal
namespace SobolevOneDim
variable {a b : ℝ}
end SobolevOneDim
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/WeakDerivativeIntervalPrimitive.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SobolevOneDim
end SobolevOneDim
end Library

/-! ### From `PDE/Methods/Galerkin/Basis/EllipticInverse.lean` -/
namespace Library
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- The compact self-adjoint operator `S = ι ∘ R : L²(U) → L²(U)`. -/
noncomputable def solOpL2 {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    Lp ℝ 2 (μU d U) →L[ℝ] Lp ℝ 2 (μU d U) :=
  H1U0.toL2CLM.comp (solOp (hU := hU))
end Library

/-! ### From `PDE/Methods/Galerkin/Basis/SpectralEigenbasis.lean` -/
namespace Library
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
end Library

/-! ### From `PDE/Methods/Galerkin/Basis/GalerkinBasis.lean` -/
namespace Library
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- A Galerkin basis for the homogeneous Dirichlet energy space, orthonormal in $L^2$ and
orthogonal in $H^1$. -/
structure GalerkinBasis (d : ℕ+) (U : Set (Fin d → ℝ)) (hU : IsOpen U) where

  /-- The sequence of Galerkin trial functions with homogeneous Dirichlet boundary data. -/
  w : ℕ → H1U0 d U hU
  /-- The family `(fun k : ℕ => WkpU.toLp (w k).val)` is orthonormal over `ℝ`. -/
  orthonormal_L2 :
    Orthonormal ℝ (fun k : ℕ => WkpU.toLp (w k).val)
  /-- For every `{k j : ℕ}`, if `k` differs from `j`, then `inner ℝ (w k) (w j)` equals `(0 : ℝ)`.
  -/
  orthogonal_H1 :
    ∀ {k j : ℕ}, k ≠ j → inner ℝ (w k) (w j) = (0 : ℝ)
  /-- `(Submodule.span ℝ (Set.range (fun k : ℕ => WkpU.toLp (w k).val))).topologicalClosure`
  equals `⊤`. -/
  dense_L2 :
    (Submodule.span ℝ
      (Set.range (fun k : ℕ => WkpU.toLp (w k).val))).topologicalClosure = ⊤
  /-- `(Submodule.span ℝ (Set.range w)).topologicalClosure` equals `⊤`. -/
  dense_H1 :
    (Submodule.span ℝ (Set.range w)).topologicalClosure = ⊤
  -- The L²-orthogonal projection onto span{w₀,…,w_{m-1}} is non-expansive in the H¹ norm.
  -- (Holds for the eigenfunction basis Evans uses; not derivable from the two orthogonalities
  -- alone, so it is recorded as a defining property of the Galerkin basis.)
  /-- For every `(m : ℕ) (v : H1U0 d U hU)`, the norm of `∑ k : Fin m, (inner ℝ (WkpU.toLp v.val)
  (WkpU.toLp (w (k : ℕ)).val) : ℝ) • w (k : ℕ)` is bounded above by the norm of `v`. -/
  projL2_H1_le :
    ∀ (m : ℕ) (v : H1U0 d U hU),
      ‖∑ k : Fin m,
          (inner ℝ (WkpU.toLp v.val) (WkpU.toLp (w (k : ℕ)).val) : ℝ) • w (k : ℕ)‖ ≤ ‖v‖
section EigenGalerkin
variable (φ : ℕ → Lp ℝ 2 (μU d U)) (μs : ℕ → ℝ)
end EigenGalerkin
end Library

/-! ### From `PDE/Methods/Galerkin/Parabolic/WeakFormulation.lean` -/
namespace Library
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable (P : ParabolicCoeffs d)
end Library

/-! ### From `PDE/Methods/Galerkin/Parabolic/EnergyEstimates.lean` -/
namespace Library
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Library

/-! ### From `PDE/Methods/Galerkin/Parabolic/LimitPassage.lean` -/
namespace Library
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Library

/-! ### From `PDE/Methods/Galerkin/Parabolic/GalerkinProjectionConvergence.lean` -/
namespace Library
open MeasureTheory Filter Topology
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The `L²` shadows `ι wₖ` of a Galerkin basis form a Hilbert basis of `L²(U)`. -/
noncomputable def GalerkinBasis.hilbertBasisL2 (G : GalerkinBasis d U hU) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (μU d U)) :=
  HilbertBasis.mk G.orthonormal_L2 (le_of_eq G.dense_L2.symm)
/-- `G.hilbertBasisL2 k` equals `WkpU.toLp (G.w k).val`. -/
@[simp] lemma GalerkinBasis.hilbertBasisL2_apply (G : GalerkinBasis d U hU) (k : ℕ) :
    G.hilbertBasisL2 k = WkpU.toLp (G.w k).val := by
  unfold GalerkinBasis.hilbertBasisL2
  rw [HilbertBasis.coe_mk]
end Library

/-! ### From `PDE/Methods/ODEMethods/AbsolutelyContinuous.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace AbsolutelyContinuousOnInterval
variable {X : Type*} [PseudoMetricSpace X]
/-- A constant function is absolutely continuous. -/
theorem const (c : X) (a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b := by
  have h : LipschitzOnWith 0 (fun _ : ℝ => c) (Set.uIcc a b) :=
    (LipschitzWith.const c).lipschitzOnWith
  exact h.absolutelyContinuousOnInterval
variable {y v : ℝ → ℝ} {a b : ℝ}
end AbsolutelyContinuousOnInterval
end Library

/-! ### From `PDE/Methods/Galerkin/Parabolic/GelfandTripleEnergyIdentity.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Parabolic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
end Parabolic
end Library

/-! ### From `PDE/Methods/Galerkin/Parabolic/GelfandTripleTimeTrace.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace Interval
namespace Parabolic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
end Parabolic
end Library

end
