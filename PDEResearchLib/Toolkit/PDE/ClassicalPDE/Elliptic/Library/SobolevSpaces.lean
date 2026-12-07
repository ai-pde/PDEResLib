import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Sobolev spaces on open subsets of `Fin d → ℝ`

Core encoding of the batch, adapted with proofs from the reference PDE snapshot
(`PDE/FunctionSpaces/SobolevSpace/{LpFunctionSpaces,WeakDerivative,SobolevSpaces,HkSpaces}.lean`
and selected declarations of `LowerOrderInclusion`, `H2H10`, `H1U0Lattice`, `WeakDerivCLM`,
`GradientInterpolationH2`, `PDE/Methods/Galerkin/Basis/RellichKondrachov.lean`,
`PDE/Methods/Galerkin/Parabolic/ParabolicOperator.lean`, `PDE/Equations/Elliptic/DirichletPrinciple.lean`).

Encoding decision (frozen): an element of `WkpU d k p U hU` is a class in `L¹_loc(U)`
(an a.e.-class for `μU d U = volume.restrict U`) carrying all weak derivatives up to order `k`
in `Lᵖ(U)`; `HkU = WkpU · · 2` is a real Hilbert space, `H1U0 d U hU` is the closure of
`C_c^∞(U)` in `H¹(U)` (a Hilbert space with the full `H¹` inner product), `H1U0_dual` its
continuous dual (`H⁻¹`), `Sobolev.H2H10` is `H²(U) ∩ H¹₀(U)`.  The ambient space is
`Fin d → ℝ` with `d : ℕ+` so that the reference development (and its proofs) transfers verbatim;
Bochner spaces in time (`L2TH10U`, `L2TH10U_dual`, `L2TL2`, `LinfTL2`) are plain Mathlib `Lp`
spaces over `volume.restrict (Icc 0 T)` with values in these Hilbert spaces.

`H⁻¹(U)`: the characterization `F = f₀ − Σᵢ ∂ᵢfᵢ` (`Sobolev.exists_H1U0_dual_of_L2Family`,
`Sobolev.exists_L2Family_of_H1U0_dual`, with the dual norm), the gradient-norm dual norm of
`f ∈ L²(U)` as the energy of its Riesz representative (`Sobolev.norm_sq_L2ToHinvCLM_comp_toH1CLM_eq`)
and injectivity of the Gelfand map (`Sobolev.L2ToHinvCLM_injective`).
-/

namespace Library

/-! ## L2: Sobolev spaces `W^{k,p}(U)`, `Hᵏ(U)`, `H¹₀(U)`, `H⁻¹(U)`, `H²∩H¹₀`, Bochner spaces in time -/

section
-- Adapted from reference `PDE/FunctionSpaces/SobolevSpace/LpFunctionSpaces.lean`
open MeasureTheory
open ENNReal


/-! ## Compactly supported smooth test functions -/

/-- Compactly supported smooth functions supported in an open set `U ⊆ ℝᵈ`.
    Elements satisfy: compact support, support contained in `U`, and `C^∞` regularity. -/
lemma hasCompactSupport_smul {α β : Type*}
    [TopologicalSpace α] [Zero β] [SMulWithZero ℝ β]
    {c : ℝ} {f : α → β} (hf : HasCompactSupport f) :
    HasCompactSupport (c • f) :=
     hf.mono (Function.support_const_smul_subset c f)

/-- The real submodule of smooth compactly supported functions whose topological support lies in
`U`. -/
noncomputable def Cc_inftyU (d : ℕ+) (U : Set (Fin d → ℝ)) : Submodule ℝ ((Fin d → ℝ) → ℝ) where
  carrier := {f | HasCompactSupport f ∧ tsupport f ⊆ U ∧ ContDiff ℝ ((⊤: ℕ∞) : WithTop ℕ∞) f}

  zero_mem' := by
    refine ⟨HasCompactSupport.zero, ?_, contDiff_zero_fun⟩
    rw [tsupport_zero]
    exact Set.empty_subset U

  add_mem' hf hg :=
    ⟨hf.1.add hg.1,
     (tsupport_add _ _).trans (Set.union_subset hf.2.1 hg.2.1),
     hf.2.2.add hg.2.2⟩

  smul_mem' a f hf:= by
    refine ⟨hasCompactSupport_smul hf.1, ?_, contDiff_const.smul hf.2.2⟩
    calc tsupport (a • f)
      _ = tsupport ((fun _ => a) * f) := rfl
      _ ⊆ tsupport f := tsupport_mul_subset_right
      _ ⊆ U := hf.2.1


/-- Compactly supported smooth functions on all of `ℝᵈ`, as the special case `U = Set.univ`. -/
noncomputable abbrev Cc_infty (d : ℕ+) : Submodule ℝ ((Fin d → ℝ) → ℝ) :=
  Cc_inftyU d Set.univ


/-! ## Locally Lp function spaces -/

/-- Lebesgue measure restricted to the spatial set `U`. -/
noncomputable def μU (d : ℕ+) (U : Set (Fin d → ℝ)) : Measure (Fin d → ℝ) :=
  volume.restrict U

/-- Functions locally in `Lᵖ` on an open set `U ⊆ ℝᵈ`: those lying in `Lᵖ(C)` for every
    compact `C ⊆ U`. -/
noncomputable def Lp_locU (d : ℕ+) (p : ℝ≥0∞) (U : Set (Fin d → ℝ)) :
    Submodule ℝ ((Fin d → ℝ) →ₘ[μU d U] ℝ) where
  carrier := {f | ∀ (C : Set (Fin d → ℝ)), IsCompact C → C ⊆ U → MemLp f p (volume.restrict C)}

  zero_mem' _C _hC hCU :=
    (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      AEEqFun.coeFn_zero)).2 MemLp.zero

  add_mem' hf hg C hC hCU :=
    (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_add _ _))).2 (MemLp.add (hf C hC hCU) (hg C hC hCU))

  smul_mem' a f hf C hC hCU :=
    (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_smul a f))).2 (MemLp.const_smul (hf C hC hCU) a)


/-! ## Local integrability -/

/-- Every function in `Lp_locU d p U` (with `p ≥ 1`) is locally integrable on `U`. -/
lemma LplocLocallyIntegU (d : ℕ+) (p : ℝ≥0∞) (hp : 1 ≤ p) (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    {f : (Fin d → ℝ) →ₘ[volume.restrict U] ℝ} (hf : f ∈ Lp_locU d p U) :
    LocallyIntegrableOn f U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKU).integrable (hq1 := hp)

end

section
-- Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WeakDerivative.lean`
open MeasureTheory


/-- Standard basis vector sequence in `ℝᵈ` indexed by `s : Fin n → Fin d`,
    used to evaluate iterated Fréchet derivatives along coordinate directions. -/
def unitSeq {d : ℕ+} {n : ℕ} (s : Fin n → Fin d) : Fin n → (Fin d → ℝ) :=
  fun j => Pi.single (s j) (1 : ℝ)


/-! ## Auxiliary Lemmas-/

/-- If `f` is locally integrable on `U` and `ψ ∈ Cc^∞(U)`, then `ψ · f` is integrable
    on all of `ℝᵈ`. This is the key integrability bridge between local and global theories. -/
lemma IntMulLocalintComp {d : ℕ+} (U : Set (Fin d → ℝ))
    {f : (Fin d → ℝ) →ₘ[μU d U] ℝ} {ψ : (Fin d → ℝ) → ℝ}
    (hf : LocallyIntegrableOn f U volume) (ψ_comp : HasCompactSupport ψ)
    (ψ_supp : tsupport ψ ⊆ U) (ψ_cont : Continuous ψ)
    : Integrable (fun x => ψ x * (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) x) volume :=
  (integrableOn_iff_integrable_of_support_subset
    ((Function.support_smul_subset_left ψ f).trans (subset_tsupport ψ))).mp
    (((hf.integrableOn_compact_subset ψ_supp ψ_comp.isCompact).continuousOn_smul
      ψ_cont.continuousOn) ψ_comp)

/-- If `U` is open and `ψ ∈ Cc_inftyU d U`, then `∫ x, ψ x • g x ∂ μU d U` is the integral `∫ x, ψ
x • g x ∂ volume`. -/
@[simp]
lemma integral_muU_eq_volume_of_Cc
    {d : ℕ+} {U : Set (Fin d → ℝ)}
    {ψ : (Fin d → ℝ) → ℝ} (hU : IsOpen U) (hψ : ψ ∈ Cc_inftyU d U)
    (g : (Fin d → ℝ) → ℝ) :
    ∫ x, ψ x • g x ∂ μU d U = ∫ x, ψ x • g x ∂ volume := by
      classical
      rw [μU]
      rw [← MeasureTheory.integral_indicator hU.measurableSet]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ U
      · simp [Set.indicator_of_mem hx]
      · have hψx : ψ x = 0 := by
          have hsupp : tsupport ψ ⊆ U := hψ.2.1
          by_contra hne
          exact hx (hsupp (subset_tsupport ψ hne))
        simp [Set.indicator_of_notMem hx, hψx]


/-- The Fréchet derivative `x ↦ (∂ˢψ(x))(unitSeq s)` of a test function `ψ ∈ Cc^∞(U)` again
    lies in `Cc^∞(U)`. This is used to compose the weak derivative definition with itself. -/
lemma FderivCcinfty {d : ℕ+} {n : ℕ} {U : Set (Fin d → ℝ)} (s : Fin n → Fin d)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d U)
    : (fun x => (iteratedFDeriv ℝ n ψ x) (unitSeq s)) ∈ Cc_inftyU d U := by

       let ψdev := fun x => (iteratedFDeriv ℝ n ψ x) (unitSeq s)
       obtain ⟨ψ_comp, ψ_supp, ψ_diff⟩ := hψ
       let eval_at_s := ContinuousMultilinearMap.apply (𝕜 := ℝ) (fun _ => Fin d → ℝ) ℝ (unitSeq s)

       have ψdev_comp : HasCompactSupport ψdev := by
        have h_comp := HasCompactSupport.iteratedFDeriv (𝕜 := ℝ) ψ_comp n
        exact HasCompactSupport.comp_left (hf := h_comp) (g := eval_at_s.toLinearMap) (hg := map_zero _)

       have ψdev_supp : tsupport ψdev ⊆ U :=
          (closure_mono (Function.support_comp_subset (map_zero eval_at_s) _)).trans
            ((tsupport_iteratedFDeriv_subset n).trans ψ_supp)

       have ψdev_diff : ContDiff ℝ ((⊤: ℕ∞) : WithTop ℕ∞) ψdev := by
         have h0 : ((⊤: ℕ∞): WithTop ℕ∞) + ((n : ℕ∞): WithTop ℕ∞) ≤ ((⊤: ℕ∞) : WithTop ℕ∞)
           := by simp only [← WithTop.coe_add, top_add]; rfl
         rw [show ψdev = eval_at_s ∘ iteratedFDeriv ℝ n ψ by rfl]
         exact (contDiff_const.clm_apply contDiff_id).comp
               (ContDiff.iteratedFDeriv_right ψ_diff h0)

       exact ⟨ψdev_comp, ψdev_supp, ψdev_diff⟩


/-- If `∫ ψ · f = ∫ ψ · g` for all `ψ ∈ Cc^∞(U)`, then `f =ᵃᵉ g` on `U`.
    This is the du Bois-Reymond lemma, the key uniqueness engine for weak derivatives. -/
lemma isOpen_ae_eq_of_integral_contDiff_smul_eq {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
  {f : (Fin d → ℝ) →ₘ[μU d U] ℝ} {g : (Fin d → ℝ) →ₘ[μU d U] ℝ}
  {hf : LocallyIntegrableOn f U volume}
  {hg : LocallyIntegrableOn g U volume}
  (h : ∀ ψ : (Fin d → ℝ) → ℝ, ψ ∈ Cc_inftyU d U →
      ∫ x, ψ x • (f : (Fin d → ℝ) → ℝ) x ∂volume
    = ∫ x, ψ x • (g : (Fin d → ℝ) → ℝ) x ∂volume)
  : f =ᵐ[μU d U] g := by

    have : ∀ᵐ (x : Fin ↑d → ℝ), x ∈ U → f x - g x = 0 := by
      apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hU (hf.sub hg)
      intro ψ ψ_diff ψ_comp ψ_supp
      have Cc_psi : ψ ∈ Cc_inftyU d U := by exact ⟨ψ_comp, ψ_supp, ψ_diff⟩
      simp only [Pi.sub_apply, smul_sub]

      rw [integral_sub, sub_eq_zero]
      · exact h ψ Cc_psi
      · exact IntMulLocalintComp U hf ψ_comp ψ_supp ψ_diff.continuous
      · exact IntMulLocalintComp U hg ψ_comp ψ_supp ψ_diff.continuous

    show f =ᵐ[volume.restrict U] g
    rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
    filter_upwards [this] with x hx
    simpa [sub_eq_zero] using hx


/-! ## Weak Derivative in U-/

/-- [tbnode: ref:8e0f840a5be595685bd2db31] `IsWeakMultiDerivU U s f Df` asserts that `Df` is the weak derivative of `f` in the
    directions encoded by `s : Fin n → Fin d` on the open set `U`:
    `∫_U f · ∂ˢψ = (-1)ⁿ · ∫_U Df · ψ` for all test functions `ψ ∈ Cc^∞(U)`. -/
noncomputable def IsWeakMultiDerivU {d : ℕ+} {n : ℕ} (U : Set (Fin d → ℝ))
    (s : Fin n → Fin d) (f Df : Lp_locU d 1 U) : Prop :=
  ∀ ψ : (Fin d → ℝ) → ℝ, ψ ∈ Cc_inftyU d U →
    ∫ x, (f : (Fin d → ℝ) → ℝ) x • (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂ μU d U
    = (-1 : ℝ)^n • ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) x ∂ μU d U

  /-- [tbnode: ref:9124b0c1ab3509dd57340dea] **Unfolding of weak multi-derivatives**: `Df` is the
  weak derivative `∂^s f` on `U` iff `∫_U f ∂_{s₁}⋯∂_{sₙ}ψ = (−1)ⁿ ∫_U ψ Df` for every
  `ψ ∈ C_c^∞(U)`. Reference: `isWeakMultiDerivU_iff`
  (`PDE/FunctionSpaces/SobolevSpace/WeakDerivative.lean`, lines 116–121). -/
@[simp]
lemma isWeakMultiDerivU_iff {d : ℕ+} {n : ℕ} {U : Set (Fin d → ℝ)}
    {s : Fin n → Fin d} {f Df : Lp_locU d 1 U} :
    IsWeakMultiDerivU U s f Df ↔
    ∀ ψ : (Fin d → ℝ) → ℝ, ψ ∈ Cc_inftyU d U →
      ∫ x, (f : (Fin d → ℝ) → ℝ) x • (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂ μU d U
      = (-1 : ℝ)^n • ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) x ∂ μU d U := Iff.rfl

/-- `f` has a weak multi-derivative in directions `s` on `U` if there exists a locally
    integrable function satisfying the integration-by-parts identity. -/
noncomputable def HasWeakMultiDerivU {d : ℕ+} {n : ℕ} (U : Set (Fin d → ℝ))
    (f : Lp_locU d 1 U) (s : Fin n → Fin d) : Prop :=
  ∃ Df : Lp_locU d 1 U, IsWeakMultiDerivU U s f Df

/-- [tbnode: ref:cc6fdd9032c06ca4eca49d62] Uniqueness of weak multi-derivatives on `U`: any two
    candidates must agree almost everywhere on `U`.
    Reference: `WeakDerivUniqU` (`PDE/FunctionSpaces/SobolevSpace/WeakDerivative.lean`). -/
theorem WeakDerivUniqU {d : ℕ+} {n : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {f : Lp_locU d 1 U} {s : Fin n → Fin d}
    {Df1 Df2 : Lp_locU d 1 U}
    (h1 : IsWeakMultiDerivU U s f Df1) (h2 : IsWeakMultiDerivU U s f Df2)
    : ((Df1 : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[volume.restrict U]
      ((Df2 : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) := by
      classical

      have LocIntDf1 := by simpa using LplocLocallyIntegU d 1 (le_refl 1) U hU Df1.prop
      have LocIntDf2 := by simpa using LplocLocallyIntegU d 1 (le_refl 1) U hU Df2.prop

      apply isOpen_ae_eq_of_integral_contDiff_smul_eq
        (hU := hU) (hf := LocIntDf1) (hg := LocIntDf2)
      intro ψ hψ
      have := h2 ψ hψ; rw [h1 ψ hψ] at this
      rw [integral_muU_eq_volume_of_Cc hU hψ (Df1),
          integral_muU_eq_volume_of_Cc hU hψ (Df2)] at this
      simpa using this


/-- The canonical weak multi-derivative on `U`, chosen by `Classical.choose`. -/
noncomputable def WeakmultiderivU {d : ℕ+} {n : ℕ} (U : Set (Fin d → ℝ))
    (f : Lp_locU d 1 U) (s : Fin n → Fin d) (h : HasWeakMultiDerivU U f s) : Lp_locU d 1 U :=
  Classical.choose h

/-- The chosen Sobolev weak derivative satisfies the defining weak multi-derivative identity. -/
theorem WeakmultiderivU_spec {d : ℕ+} {n : ℕ} (U : Set (Fin d → ℝ))
    (f : Lp_locU d 1 U) (s : Fin n → Fin d) (h : HasWeakMultiDerivU U f s) :
    IsWeakMultiDerivU U s f (WeakmultiderivU U f s h) :=
  Classical.choose_spec h

/-- Any weak multi-derivative `Df` on `U` agrees a.e. with the canonical choice. -/

theorem WeakmultiderivU_unique {d : ℕ+} {n : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (s : Fin n → Fin d) (f : Lp_locU d 1 U) (h : HasWeakMultiDerivU U f s)
    (Df : Lp_locU d 1 U) (hDf : IsWeakMultiDerivU U s f Df) :
    (WeakmultiderivU U f s h : (Fin d → ℝ) →ₘ[μU d U] ℝ) =ᵐ[volume.restrict U]
    (Df : (Fin d → ℝ) →ₘ[μU d U] ℝ) := by

    simpa using WeakDerivUniqU hU (WeakmultiderivU_spec U f s h) hDf



/-! ## Linear structure of weak derivatives on U-/

/-- If `U` is open, then there exists `h : HasWeakMultiDerivU U (0 : Lp_locU d 1 U) s` such that
`WeakmultiderivU U (0 : Lp_locU d 1 U) s h` agrees with `(0 : (Fin d → ℝ) →ₘ[μU d U] ℝ)` almost
everywhere with respect to `μU d U`. -/
lemma zeroWeakmultiDerivU {d : ℕ+} {n : ℕ} (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    (s : Fin n → Fin d) :
    ∃ h : HasWeakMultiDerivU U (0 : Lp_locU d 1 U) s,
      WeakmultiderivU U (0 : Lp_locU d 1 U) s h
      =ᵐ[μU d U] (0 : (Fin d → ℝ) →ₘ[μU d U] ℝ) := by
    classical
    have hzero : IsWeakMultiDerivU U s (0 : Lp_locU d 1 U) 0 := by
        rw [isWeakMultiDerivU_iff]
        intro ψ hψ
        have h0_ae : ∀ᵐ x ∂μU d U, ((0 : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x = 0 := by
          rw [show ((0 : Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) = 0 from rfl,
              show (0 : (Fin d → ℝ) →ₘ[μU d U] ℝ) =
                  AEEqFun.mk 0 aestronglyMeasurable_zero from rfl]
          exact AEEqFun.coeFn_mk 0 aestronglyMeasurable_zero
        rw [integral_eq_zero_of_ae (h0_ae.mono fun x hx => by rw [hx, zero_smul, Pi.zero_apply]),
            integral_eq_zero_of_ae (h0_ae.mono fun x hx => by rw [hx, smul_zero, Pi.zero_apply]),
          smul_zero]
    let h0 : HasWeakMultiDerivU U (0 : Lp_locU d 1 U) s := ⟨0, hzero⟩
    exact ⟨h0, WeakmultiderivU_unique hU s 0 h0 0 hzero⟩


/-- Assume `U` is open, `HasWeakMultiDerivU U f s`, and `HasWeakMultiDerivU U g s`. Then there
exists `h_add : HasWeakMultiDerivU U (f + g) s` such that `WeakmultiderivU U (f + g) s h_add`
agrees with `(WeakmultiderivU U f s hf + WeakmultiderivU U g s hg : (Fin d → ℝ) →ₘ[μU d U] ℝ)`
almost everywhere with respect to `μU d U`. -/
lemma WeakmultiDerivU_add {d : ℕ+} {n : ℕ} (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    (s : Fin n → Fin d) (f g : Lp_locU d 1 U)
    (hf : HasWeakMultiDerivU U f s) (hg : HasWeakMultiDerivU U g s) :
    ∃ h_add : HasWeakMultiDerivU U (f + g) s,
      WeakmultiderivU U (f + g) s h_add
      =ᵐ[μU d U]
      (WeakmultiderivU U f s hf + WeakmultiderivU U g s hg : (Fin d → ℝ) →ₘ[μU d U] ℝ) := by

      let fdev := WeakmultiderivU U f s hf
      let gdev := WeakmultiderivU U g s hg
      have f1 : IsWeakMultiDerivU U s f (fdev) := Classical.choose_spec hf
      have f2 : IsWeakMultiDerivU U s g (gdev) := Classical.choose_spec hg

      have fint : LocallyIntegrableOn (f: (Fin d → ℝ) →ₘ[μU d U] ℝ) U volume
        := LplocLocallyIntegU d 1 (le_refl 1) U hU f.prop
      have gint : LocallyIntegrableOn (g: (Fin d → ℝ) →ₘ[μU d U] ℝ) U volume
        := LplocLocallyIntegU d 1 (le_refl 1) U hU g.prop
      have fdev_int : LocallyIntegrableOn (fdev: (Fin d → ℝ) →ₘ[μU d U] ℝ) U volume
        := LplocLocallyIntegU d 1 (le_refl 1) U hU fdev.prop
      have gdev_int : LocallyIntegrableOn (gdev: (Fin d → ℝ) →ₘ[μU d U] ℝ) U volume
        := LplocLocallyIntegU d 1 (le_refl 1) U hU gdev.prop


      have dev_sum : IsWeakMultiDerivU U s (f+g) (fdev + gdev)  := by
         intro ψ hψ
         simp only [IsWeakMultiDerivU] at f1 f2
         specialize f1 ψ hψ; specialize f2 ψ hψ

         let ψdev := fun x => (iteratedFDeriv ℝ n ψ x) (unitSeq s)
         have ψdev_comp : HasCompactSupport ψdev := (FderivCcinfty s hψ).1
         have ψdev_supp : tsupport ψdev ⊆ U := (FderivCcinfty s hψ).2.1
         have ψdev_cont : Continuous ψdev := (FderivCcinfty s hψ).2.2.continuous

         have hf_int : Integrable (fun x => (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) x •
              (iteratedFDeriv ℝ n ψ x) (unitSeq s)) (μU d U) := by
            apply (Integrable.mono_measure _ (by unfold μU; exact Measure.restrict_le_self))
            convert IntMulLocalintComp U fint ψdev_comp ψdev_supp ψdev_cont using 2
            all_goals first | rfl | simp [ψdev, smul_eq_mul, mul_comm]

         have hg_int : Integrable (fun x => (g : (Fin d → ℝ) →ₘ[μU d U] ℝ) x •
              (iteratedFDeriv ℝ n ψ x) (unitSeq s)) (μU d U) := by
            apply (Integrable.mono_measure _ (by unfold μU; exact Measure.restrict_le_self))
            convert IntMulLocalintComp U gint ψdev_comp ψdev_supp ψdev_cont using 2
            all_goals first | rfl | simp [ψdev, smul_eq_mul, mul_comm]

         rcases hψ with ⟨ψ_comp, ψ_supp, ψ_diff⟩

         have hfdev_int : Integrable (fun x => ψ x •
            (fdev : (Fin d → ℝ) →ₘ[μU d U] ℝ) x) (μU d U) := by
          refine (Integrable.mono_measure ?_ (by unfold μU; exact Measure.restrict_le_self))
          convert IntMulLocalintComp U fdev_int ψ_comp ψ_supp ψ_diff.continuous using 2
          all_goals rfl

         have hgdev_int : Integrable (fun x => ψ x •
            (gdev : (Fin d → ℝ) →ₘ[μU d U] ℝ) x) (μU d U) := by
          refine (Integrable.mono_measure ?_ (by unfold μU; exact Measure.restrict_le_self))
          convert IntMulLocalintComp U gdev_int ψ_comp ψ_supp ψ_diff.continuous using 2
          all_goals rfl

         calc ∫ x, (f + g : (Fin d → ℝ) →ₘ[μU d U] ℝ) x • (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂ μU d U
              = ∫ (x : Fin ↑d → ℝ), ((f : (Fin d → ℝ) →ₘ[μU d U] ℝ) x + (g : (Fin d → ℝ) →ₘ[μU d U] ℝ) x)
                                      • (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂ μU d U := by
                  apply integral_congr_ae
                  filter_upwards [AEEqFun.coeFn_add f.1 g.1] with x hx
                  rw [hx, Pi.add_apply]
            _ = (-1 : ℝ)^(n:ℕ) • ∫ x, ψ x • (fdev + gdev : (Fin d → ℝ) →ₘ[μU d U] ℝ) x ∂ μU d U := by
                  simp_rw [add_smul];
                  rw [integral_add hf_int hg_int, f1, f2, ← smul_add]
                  rw [← integral_add (μ := μU d U)
                      (by simpa [smul_eq_mul] using hfdev_int)
                      (by simpa [smul_eq_mul] using hgdev_int)]
                  congr 1
                  apply integral_congr_ae
                  filter_upwards [AEEqFun.coeFn_add fdev.1 gdev.1] with x hx
                  simp [hx, Pi.add_apply, mul_add]
            _ = _ := by simp

      exact ⟨⟨fdev + gdev, dev_sum⟩,
               WeakmultiderivU_unique hU s (f+g) ⟨fdev + gdev, dev_sum⟩ (fdev + gdev) dev_sum⟩


/-- If `U` is open and `HasWeakMultiDerivU U f s`, then there exists `h_smul : HasWeakMultiDerivU
U (c • f) s` such that `WeakmultiderivU U (c • f) s h_smul` agrees with `(c • WeakmultiderivU U f
s hf : (Fin d → ℝ) →ₘ[μU d U] ℝ)` almost everywhere with respect to `μU d U`. -/
lemma WeakmultiDerivU_smul {d : ℕ+} {n : ℕ} (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    (s : Fin n → Fin d) (f : Lp_locU d 1 U) (c : ℝ)
    (hf : HasWeakMultiDerivU U f s) :
    ∃ h_smul : HasWeakMultiDerivU U (c • f) s,
      WeakmultiderivU U (c • f) s h_smul
      =ᵐ[μU d U] (c • WeakmultiderivU U f s hf : (Fin d → ℝ) →ₘ[μU d U] ℝ) := by
      classical

      have fint : LocallyIntegrableOn (f: (Fin d → ℝ) →ₘ[μU d U] ℝ) U volume
        := LplocLocallyIntegU d 1 (le_refl 1) U hU f.prop
      let fdev := WeakmultiderivU U f s hf
      have fdev_int : LocallyIntegrableOn (fdev: (Fin d → ℝ) →ₘ[μU d U] ℝ) U volume
        := LplocLocallyIntegU d 1 (le_refl 1) U hU fdev.prop
      have f1 : IsWeakMultiDerivU U s f (fdev) := Classical.choose_spec hf

      have dev_smul : IsWeakMultiDerivU U s (c • f) (c • fdev)  := by
         intro ψ hψ
         simp only [IsWeakMultiDerivU] at f1
         specialize f1 ψ hψ

         let ψdev := fun x => (iteratedFDeriv ℝ n ψ x) (unitSeq s)
         have ψdev_comp : HasCompactSupport ψdev := (FderivCcinfty s hψ).1
         have ψdev_supp : tsupport ψdev ⊆ U := (FderivCcinfty s hψ).2.1
         have ψdev_cont : Continuous ψdev := (FderivCcinfty s hψ).2.2.continuous

         rcases hψ with ⟨ψ_comp, ψ_supp, ψ_diff⟩

         have hfdev_int: Integrable (fun x => ψ x * (fdev : (Fin d → ℝ) →ₘ[μU d U] ℝ) x) volume := by
            exact IntMulLocalintComp U fdev_int ψ_comp ψ_supp ψ_diff.continuous

         calc
           ∫ (x : Fin ↑d → ℝ), (c • f : (Fin d → ℝ) →ₘ[μU d U] ℝ) x • (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂ μU d U
            = ∫ (x : Fin ↑d → ℝ), c • ((f : (Fin d → ℝ) →ₘ[μU d U] ℝ) x
                                      • (iteratedFDeriv ℝ n ψ x) (unitSeq s)) ∂ μU d U
             := by
              apply integral_congr_ae
              filter_upwards [AEEqFun.coeFn_smul c f.1] with x hx
              simp [hx]; linarith
           _ = _ := by
             rw [integral_smul, f1, smul_comm]; congr 1; rw [← integral_smul];
             apply integral_congr_ae
             filter_upwards [AEEqFun.coeFn_smul c fdev.1] with x hx
             rw [smul_comm]; congr 1; convert hx.symm using 1 <;> rfl

      exact ⟨⟨c • fdev, dev_smul⟩,
            WeakmultiderivU_unique hU s (c • f) ⟨c • fdev, dev_smul⟩ (c • fdev) dev_smul⟩


/-- [tbnode: ref:5d666731b3cf8a74171f2252] **First-order weak derivatives, unfolded.** `v = ∂ᵢu`
weakly on `U` iff `∫_U u ∂ᵢφ = −∫_U v φ` for every test function `φ ∈ C_c^∞(U)`, with
`∂ᵢφ x = Dφ(x) eᵢ`.
Reference: `isWeakMultiDerivU_fin_one_iff` (`PDE/FunctionSpaces/SobolevSpace/WeakDerivative.lean`,
lines 369–387). -/
theorem isWeakMultiDerivU_fin_one_iff {d : ℕ+} {U : Set (Fin d → ℝ)} (i : Fin d)
    (u v : Lp_locU d 1 U) :
    IsWeakMultiDerivU U (fun _ : Fin 1 => i) u v ↔
      ∀ φ : (Fin d → ℝ) → ℝ, φ ∈ Cc_inftyU d U →
        ∫ x in U, (u : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single i 1) =
          -∫ x in U, (v : (Fin d → ℝ) → ℝ) x * φ x := by
  constructor
  · intro h φ hφ
    have h1 := h φ hφ
    simp only [iteratedFDeriv_one_apply, unitSeq, smul_eq_mul, pow_one, neg_one_mul] at h1
    rw [show ∫ x in U, (v : (Fin d → ℝ) → ℝ) x * φ x =
        ∫ x in U, φ x * (v : (Fin d → ℝ) → ℝ) x from by congr 1; ext x; ring]
    exact h1
  · intro h φ hφ
    simp only [iteratedFDeriv_one_apply, unitSeq, smul_eq_mul, pow_one, neg_one_mul]
    have h1 := h φ hφ
    rw [show ∫ x in U, (v : (Fin d → ℝ) → ℝ) x * φ x =
        ∫ x in U, φ x * (v : (Fin d → ℝ) → ℝ) x from by congr 1; ext x; ring] at h1
    exact h1
end

section
-- Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SobolevSpaces.lean`
open MeasureTheory
open ENNReal
open Filter Topology
open NNReal


/-! ## Definition of Sobolev Spaces W^{k,p}(U)-/

section Sobolev

variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The Sobolev space `W^{k,p}(U)` of locally integrable functions on the open set `U`
whose weak derivatives up to order `k` lie in `L^p(U)`. Defined as a submodule of
the locally integrable functions `Lp_locU d 1 U`. -/
noncomputable def WkpU (d : ℕ+) (k : ℕ) (p : ℝ≥0∞) (U : Set (Fin d → ℝ)) (hU : IsOpen U) :
    Submodule ℝ (Lp_locU d 1 U) where
  carrier := {f | MemLp (f : (Fin d → ℝ) → ℝ) p (μU d U) ∧
              ∀ (n : ℕ+), n ≤ k → ∀ (s : Fin (n : ℕ) → Fin d),
              ∃ (h : HasWeakMultiDerivU U f s),
                MemLp ((WeakmultiderivU U f s h) : (Fin d → ℝ) → ℝ) p (μU d U)}

  zero_mem' := by
    refine ⟨(memLp_congr_ae AEEqFun.coeFn_zero).mpr MemLp.zero, fun n _ s => ?_⟩
    obtain ⟨h, h_eq⟩ := zeroWeakmultiDerivU U hU s
    exact ⟨h, (memLp_congr_ae h_eq).mpr ((memLp_congr_ae AEEqFun.coeFn_zero).mpr MemLp.zero)⟩

  add_mem' {f g} hf hg := by
    refine ⟨(memLp_congr_ae (AEEqFun.coeFn_add f.1 g.1)).mpr (hf.1.add hg.1),
            fun n hn s => ?_⟩
    obtain ⟨hf_h, hf_lp⟩ := hf.2 n hn s
    obtain ⟨hg_h, hg_lp⟩ := hg.2 n hn s
    obtain ⟨h_sum, h_sum_ae⟩ := WeakmultiDerivU_add U hU s f g hf_h hg_h
    have sum_lp : MemLp (↑(WeakmultiderivU U f s hf_h + WeakmultiderivU U g s hg_h) :
        (Fin d → ℝ) → ℝ) p (μU d U) :=
      (memLp_congr_ae (AEEqFun.coeFn_add _ _)).mpr (hf_lp.add hg_lp)
    exact ⟨h_sum, (memLp_congr_ae h_sum_ae).mpr sum_lp⟩

  smul_mem' c f hf := by
    refine ⟨(memLp_congr_ae (AEEqFun.coeFn_smul c f.1)).mpr (hf.1.const_smul c),
            fun n hn s => ?_⟩
    obtain ⟨hf_h, hf_lp⟩ := hf.2 n hn s
    obtain ⟨h_smul, h_smul_ae⟩ := WeakmultiDerivU_smul U hU s f c hf_h
    have smul_lp : MemLp (↑(c • WeakmultiderivU U f s hf_h) : (Fin d → ℝ) → ℝ) p (μU d U) :=
      (memLp_congr_ae (AEEqFun.coeFn_smul c _)).mpr (hf_lp.const_smul c)
    exact ⟨h_smul, (memLp_congr_ae h_smul_ae).mpr smul_lp⟩


/-- `f` has a weak `n`-th derivative along the multi-index `s` of length `n`. -/
noncomputable def WkpU.hasWeakDeriv (f : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k)
    (s : Fin n → Fin d) : HasWeakMultiDerivU U f.val s :=
  Classical.choose (f.property.2 n hn s)

/-- The `n`-th weak derivative of `f : WkpU d k p U hU` along the multi-index `s`. -/
noncomputable def WkpU.weakDeriv (f : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k)
    (s : Fin n → Fin d) : (Fin d → ℝ) →ₘ[μU d U] ℝ :=
  WeakmultiderivU U f.val s (WkpU.hasWeakDeriv f n hn s)

/-- The weak derivative `f.weakDeriv n hn s` lies in `Lᵖ(U)`. -/
lemma WkpU.weakDeriv_memLp (f : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k)
    (s : Fin n → Fin d) :
    MemLp (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) p (μU d U) :=
  Classical.choose_spec (f.property.2 n hn s)

/-- The underlying function of an element of `WkpU d k p U hU` is in `ℒp`. -/
lemma WkpU.memLp (f : WkpU d k p U hU) : MemLp f.val.val p (μU d U) :=
  f.property.1

/-- The underlying function of an element of `WkpU d k p U hU` is a.e. strongly measurable. -/
lemma WkpU.aestronglyMeasurable (f : WkpU d k p U hU) :
    AEStronglyMeasurable f.val.val (μU d U) :=
  f.property.1.1


/-! ## Sobolev Space W^{k, p}(U) as a normed space -/

/-- The `eLpNorm` of the `n`-th weak derivative of `f` along the multi-index `s`. -/
noncomputable def WkpU.derivELpNorm {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (f : WkpU d k p U hU) :
    ∀ (n : ℕ), (Fin n → Fin d) → ℝ≥0∞
  | 0, _ =>
      eLpNorm (f.val : (Fin d → ℝ) → ℝ) p (μU d U)
  | n + 1, s =>
      let nm : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      if hn : nm ≤ k then
        eLpNorm (WkpU.weakDeriv f nm hn s : (Fin d → ℝ) → ℝ) p (μU d U)
      else 0

/-- The `eLpNorm` of the `n`-th weak derivative of `f` along the multi-index `s`. -/
lemma WkpU.derivELpNorm_ne_top {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (f : WkpU d k p U hU)
    (n : Fin (k + 1)) (s : Fin n.val → Fin d) :
    WkpU.derivELpNorm f n.val s ≠ ⊤ := by
      rcases n with ⟨n, hn⟩
      cases n with
      | zero => exact f.property.1.eLpNorm_lt_top.ne
      | succ m =>
          simp only [WkpU.derivELpNorm]
          have hn' : (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) ≤ k := Nat.lt_succ_iff.mp hn
          split_ifs with h
          · exact (WkpU.weakDeriv_memLp f _ hn' s).eLpNorm_lt_top.ne
          · contradiction


/-- The W^{k,p}(U) norm as an ENNReal value:
    - `p < ∞`: `(∑_{|s| ≤ k} ‖D^s f‖_{Lp}^p)^{1/p}`
    - `p = ∞`:  `sup_{|s| ≤ k} ‖D^s f‖_{L∞}` -/
noncomputable def WkpU.eNorm {d : ℕ+} (k : ℕ) (p : ℝ≥0∞)
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (f : WkpU d k p U hU) : ℝ≥0∞ :=
  if p = ⊤ then
    ⨆ n : Fin (k + 1), ⨆ s : Fin n.val → Fin d, WkpU.derivELpNorm f n.val s
  else
    (∑ n : Fin (k + 1), ∑ s : Fin n.val → Fin d,
       WkpU.derivELpNorm f n.val s ^ p.toReal) ^ (1 / p.toReal)

/-- The W^{k,p}(U) norm is finite. -/
lemma WkpU.eNorm_ne_top (f : WkpU d k p U hU) : WkpU.eNorm k p f ≠ ⊤ := by
  simp only [WkpU.eNorm]
  split_ifs
  · have hinner : ∀ n : Fin (k + 1),
        ⨆ s : Fin n.val → Fin d, derivELpNorm f n.val s < ⊤ := fun n => by
      conv_lhs =>
        arg 1; ext s
        rw [← ENNReal.coe_toNNReal (WkpU.derivELpNorm_ne_top f n s)]
      exact ENNReal.iSup_coe_lt_top.mpr (Set.finite_range _).bddAbove
    have houter : ⨆ n : Fin (k + 1),
        ⨆ s : Fin n.val → Fin d, derivELpNorm f n.val s < ⊤ := by
      conv_lhs =>
        arg 1; ext n
        rw [← ENNReal.coe_toNNReal (hinner n).ne]
      exact ENNReal.iSup_coe_lt_top.mpr (Set.finite_range _).bddAbove
    exact houter.ne
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.sum_ne_top.mpr (fun n _ => ENNReal.sum_ne_top.mpr (fun s _ =>
        ENNReal.rpow_ne_top_of_nonneg (by positivity) (WkpU.derivELpNorm_ne_top f n s))))

/-- The W^{k,p}(U) norm as a real value -/
noncomputable def WkpUNorm {d : ℕ+} (k : ℕ) (p : ℝ≥0∞)
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (f : WkpU d k p U hU) : ℝ :=
    (WkpU.eNorm k p f).toNNReal

/-- The `Norm` instance on `WkpU d k p U hU` -/
noncomputable instance WkpU.instNorm {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} : Norm (WkpU d k p U hU) where
  norm f := WkpUNorm k p f


/-- If `f` vanishes a.e. on `U` and `g` is supported in `U`, then `∫ f • g ∂μU = 0`. -/
lemma integral_smul_aezero_tsupport
    {U : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → ℝ}
    (hU : MeasurableSet U)
    (hf : f =ᶠ[ae (μU d U)] 0) (hg : tsupport g ⊆ U) :
    ∫ x, f x • g x ∂ μU d U = 0 := by
  refine integral_eq_zero_of_ae <| ae_of_ae_restrict_of_ae_restrict_compl U ?_ ?_
  · filter_upwards [ae_restrict_of_ae hf] with x hx; simp [hx]
  · rw [ae_restrict_iff' hU.compl]
    refine ae_of_all _ fun x hxc => ?_
    simp [image_eq_zero_of_notMem_tsupport (fun h => hxc (hg h))]

/-- If `f : WkpU d k p U hU` is almost everywhere zero on `U`, then its
Sobolev `eNorm` is zero. -/
lemma WkpU.eNorm_eq_zero_of_ae_zero (hp : p ≠ 0) (f : WkpU d k p U hU)
    (hf : (↑↑↑f : (Fin d → ℝ) → ℝ) =ᶠ[ae (μU d U)] 0) :
    WkpU.eNorm k p f = 0 := by
  have h_zero : ∀ n s, WkpU.derivELpNorm f n s = 0 := by
    intro n s
    cases n with
    | zero =>
        exact (eLpNorm_congr_ae hf).trans eLpNorm_zero
    | succ m =>
        dsimp only [WkpU.derivELpNorm]
        split_ifs with hnk
        · have hweak0 :
              (WkpU.weakDeriv f ⟨m+1, Nat.succ_pos _⟩ hnk s)
              =ᵐ[μU d U] (0 : (Fin d → ℝ) →ₘ[μU d U] ℝ) := by
            apply WeakmultiderivU_unique hU s f.val _ 0
            intro ψ hψ
            rw [integral_smul_aezero_tsupport hU.measurableSet hf
                  (FderivCcinfty s hψ).2.1]
            have hint : ∫ x : Fin ↑d → ℝ,
                    ψ x • ((0 : ((Fin ↑d → ℝ) →ₘ[μU d U] ℝ)) x) ∂ μU d U = 0 := by
              apply integral_eq_zero_of_ae
              filter_upwards [AEEqFun.coeFn_zero
                  (α := Fin ↑d → ℝ) (μ := μU d U) (β := ℝ)] with x hx
              simp [hx]
            simpa [smul_eq_mul] using hint
          rw [eLpNorm_congr_ae (hweak0.trans AEEqFun.coeFn_zero)]
          exact eLpNorm_zero
        · rfl
  simp only [WkpU.eNorm]
  split_ifs with h_top
  · simp [h_zero]
  · have p_pos : 0 < p.toReal := ENNReal.toReal_pos hp h_top
    simp [h_zero, ENNReal.zero_rpow_of_pos p_pos, p_pos]

/-- The W^{k,p}(U) `eNorm` of zero is zero. -/
lemma WkpU.eNorm_zero (hp : p ≠ 0) :
    WkpU.eNorm k p (0 : WkpU d k p U hU) = 0 := by
  apply WkpU.eNorm_eq_zero_of_ae_zero hp
  simpa using
    (AEEqFun.coeFn_zero
      (α := Fin d → ℝ) (μ := μU d U) (β := ℝ))


/-- The W^{k,p}(U) norm of zero is zero. -/
lemma WkpUNorm_zero (hp : p ≠ 0) : WkpUNorm k p (0 : WkpU d k p U hU) = 0 := by
  simp [WkpUNorm, WkpU.eNorm_zero hp]

/-- The W^{k,p}(U) norm is zero iff `eNorm` is zero. -/
lemma WkpUNorm_eq_zero_iff' (f : WkpU d k p U hU) :
    WkpUNorm k p f = 0 ↔ WkpU.eNorm k p f = 0 := by
  simp [WkpUNorm, ENNReal.toNNReal_eq_zero_iff, WkpU.eNorm_ne_top]


/-- The W^{k,p}(U) norm vanishes iff the function is zero a.e.. -/
lemma WkpUNorm_eq_zero_iff (hp : 1 ≤ p) {f : WkpU d k p U hU} :
    WkpUNorm k p f = 0 ↔ f.val.val =ᵐ[μU d U] 0 := by
  have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
  rw [WkpUNorm_eq_zero_iff']
  constructor
  · intro hf
    have h0 : eLpNorm (f.val : (Fin d → ℝ) → ℝ) p (μU d U) = 0 := by
      simp only [WkpU.eNorm] at hf
      split_ifs at hf with hpt
      · exact ENNReal.iSup_eq_zero.mp
          (ENNReal.iSup_eq_zero.mp hf ⟨0, k.succ_pos⟩) Fin.elim0
      · rcases ENNReal.rpow_eq_zero_iff.mp hf with ⟨hS, _⟩ | ⟨_, h⟩
        · exact (ENNReal.rpow_eq_zero_iff_of_pos (ENNReal.toReal_pos hp0 hpt)).mp
              (Finset.sum_eq_zero_iff.mp
                (Finset.sum_eq_zero_iff.mp hS ⟨0, k.succ_pos⟩ (Finset.mem_univ _))
                Fin.elim0 (Finset.mem_univ _))
        · exact absurd h (not_lt.mpr (by positivity))
    exact (eLpNorm_eq_zero_iff (WkpU.aestronglyMeasurable f) hp0).mp h0
  · exact fun hf => WkpU.eNorm_eq_zero_of_ae_zero hp0 f hf


/-- Triangle inequality for a single weak-derivative `eLpNorm`. -/
lemma WkpU.derivELpNorm_add_le {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (hp1 : 1 ≤ p)
    (f g : WkpU d k p U hU) (n : ℕ) (s : Fin n → Fin d) :
    WkpU.derivELpNorm (f + g) n s ≤
      WkpU.derivELpNorm f n s + WkpU.derivELpNorm g n s := by
  match n with
  | 0 =>
    simp only [WkpU.derivELpNorm]
    have hcoe : ((f + g).val : (Fin d → ℝ) → ℝ)
        =ᵐ[μU d U]
        (f.val : (Fin d → ℝ) → ℝ) + (g.val : (Fin d → ℝ) → ℝ) :=
      AEEqFun.coeFn_add f.val.1 g.val.1
    rw [eLpNorm_congr_ae hcoe]
    exact eLpNorm_add_le
      (WkpU.aestronglyMeasurable f)
      (WkpU.aestronglyMeasurable g) hp1
  | n + 1 =>
    simp only [WkpU.derivELpNorm]
    split_ifs with hn
    · set nm : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      obtain ⟨_, eq_add⟩ := WeakmultiDerivU_add U hU s f.val g.val
        (WkpU.hasWeakDeriv f nm hn s) (WkpU.hasWeakDeriv g nm hn s)
      have heq :
          (WkpU.weakDeriv (f + g) nm hn s : (Fin d → ℝ) → ℝ)
          =ᵐ[μU d U]
          (WkpU.weakDeriv f nm hn s : (Fin d → ℝ) → ℝ)
            + (WkpU.weakDeriv g nm hn s : (Fin d → ℝ) → ℝ) :=
        eq_add.trans (AEEqFun.coeFn_add _ _)
      rw [eLpNorm_congr_ae heq]
      exact eLpNorm_add_le
        (WkpU.weakDeriv_memLp f nm hn s).aestronglyMeasurable
        (WkpU.weakDeriv_memLp g nm hn s).aestronglyMeasurable hp1
    · exact le_self_add

/-- Triangle inequality for `eLpNorm`. -/
lemma WkpU.eNorm_add_le {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (hp1 : 1 ≤ p)
    (f g : WkpU d k p U hU) :
    WkpU.eNorm k p (f + g) ≤ WkpU.eNorm k p f + WkpU.eNorm k p g := by
    unfold WkpU.eNorm
    split_ifs with hp_top
    · refine iSup_le fun n => iSup_le fun s => ?_
      refine (WkpU.derivELpNorm_add_le hp1 f g n.val s).trans ?_
      exact add_le_add (le_iSup_of_le n (le_iSup _ s)) (le_iSup_of_le n (le_iSup _ s))
    · have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos (one_pos.trans_le hp1).ne' hp_top
      let σ := Σ n : Fin (k + 1), Fin n.val → Fin d
      have reindex  := fun h : WkpU d k p U hU =>
        (Fintype.sum_sigma
          (fun i : σ => WkpU.derivELpNorm h i.1.val i.2 ^ p.toReal)).symm
      rw [reindex (f + g), reindex f, reindex g]
      refine le_trans ?_
        (ENNReal.Lp_add_le Finset.univ
          (fun i : σ => WkpU.derivELpNorm f i.1.val i.2)
          (fun i : σ => WkpU.derivELpNorm g i.1.val i.2)
          (ENNReal.toReal_mono hp_top hp1))
      exact ENNReal.rpow_le_rpow
        (Finset.sum_le_sum fun i _ =>
          ENNReal.rpow_le_rpow
            (WkpU.derivELpNorm_add_le hp1 f g i.1.val i.2)
            hp_pos.le)
        (by positivity)

/-- Triangle inequality for the W^{k,p} norm. -/
lemma WkpUNorm_add_le (hp : 1 ≤ p) (f g : WkpU d k p U hU) :
    WkpUNorm k p (f + g) ≤ WkpUNorm k p f + WkpUNorm k p g := by
    unfold WkpUNorm
    exact ENNReal.toReal_le_add
      (WkpU.eNorm_add_le hp f g)
      (WkpU.eNorm_ne_top f)
      (WkpU.eNorm_ne_top g)


/-- Absolute homogeneity for the `Lᵖ norm` of a single weak-derivative `‖c • Dˢf‖ = |c| * ‖Dˢf‖`. -/
lemma WkpU.derivELpNorm_smul {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (c : ℝ) (f : WkpU d k p U hU) (n : ℕ) (s : Fin n → Fin d) :
    WkpU.derivELpNorm (c • f) n s = ‖c‖ₑ * WkpU.derivELpNorm f n s := by
  match n with
  | 0 =>
    simp only [WkpU.derivELpNorm]
    have hcoe : ((c • f).val : (Fin d → ℝ) → ℝ)
        =ᵐ[μU d U] c • (f.val : (Fin d → ℝ) → ℝ) :=
        AEEqFun.coeFn_smul c f.val.1
    rw [eLpNorm_congr_ae hcoe, eLpNorm_const_smul]
  | n + 1 =>
    simp only [WkpU.derivELpNorm]
    split_ifs with hn
    · set nm : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      obtain ⟨_, eq_smul⟩ := WeakmultiDerivU_smul U hU s f.val c
        (WkpU.hasWeakDeriv f nm hn s)
      have heq : (WkpU.weakDeriv (c • f) nm hn s : (Fin d → ℝ) → ℝ)
          =ᵐ[μU d U] c • (WkpU.weakDeriv f nm hn s : (Fin d → ℝ) → ℝ) :=
        eq_smul.trans (AEEqFun.coeFn_smul c _)
      rw [eLpNorm_congr_ae heq, eLpNorm_const_smul]
    · simp

/-- Absolute homogeneity for `eNorm` . -/
lemma WkpU.eNorm_smul {d : ℕ+} {k : ℕ}{p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (hp1 : p ≥ 1)
    (c : ℝ) (f : WkpU d k p U hU) :
    WkpU.eNorm k p (c • f) = ‖c‖ₑ * WkpU.eNorm k p f := by
  simp only [WkpU.eNorm]
  split_ifs with hp
  · simp_rw [WkpU.derivELpNorm_smul c f]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun n => ?_
    rw [ENNReal.mul_iSup]
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos
       (ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)) hp
    simp_rw [WkpU.derivELpNorm_smul c f,
             ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
             ← Finset.mul_sum]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 1 / p.toReal),
        ← ENNReal.rpow_mul, mul_one_div, div_self hp_pos.ne', ENNReal.rpow_one]

/-- Absolute homogeneity for the W^{k,p} norm. -/
lemma WkpUNorm_smul (hp1 : 1 ≤ p) (c : ℝ) (f : WkpU d k p U hU) :
    WkpUNorm k p (c • f) = |c| * WkpUNorm k p f := by
  simp only [WkpUNorm]
  rw [WkpU.eNorm_smul hp1 c f]
  simp [ENNReal.toNNReal_mul, Real.norm_eq_abs]

/-- The W^{k,p} norm is invariant under negation. -/
lemma WkpUNorm_neg (hp1 : 1 ≤ p) (f : WkpU d k p U hU) :
  WkpUNorm k p (-f) = WkpUNorm k p f := by
    rw [← neg_one_smul ℝ f, WkpUNorm_smul hp1 (-1 : ℝ) f]
    norm_num

/-- Wkp norm equals zero only if the function is zero. -/
lemma WkpU.eq_zero_of_norm_zero (hp : 1 ≤ p) {f : WkpU d k p U hU}
    (hf : WkpUNorm k p f = 0) : f = 0 := by
  apply Subtype.ext; apply Subtype.ext
  exact AEEqFun.ext (((WkpUNorm_eq_zero_iff hp).mp hf).trans
    AEEqFun.coeFn_zero.symm)

/-- The W^{k,p} norm defines an AddGroupNorm on `WkpU d k p U hU`. -/
noncomputable def WkpU.addGroupNorm {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (hp : 1 ≤ p) :
    AddGroupNorm (WkpU d k p U hU) where
  toFun := WkpUNorm k p
  map_zero' := WkpUNorm_zero (one_pos.trans_le hp).ne'
  add_le' f g := WkpUNorm_add_le hp f g
  neg' := WkpUNorm_neg hp
  eq_zero_of_map_eq_zero' := fun _ => WkpU.eq_zero_of_norm_zero hp


/-- The normed additive group structure on `WkpU d k p U hU`. -/
noncomputable instance instNormedAddCommGroup {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} [hp : Fact (1 ≤ p)] :
    NormedAddCommGroup (WkpU d k p U hU) :=
     (WkpU.addGroupNorm hp.out).toNormedAddCommGroup

/-- [tbnode: ref:5f37341c9664b8a3c128c57d] **`W^{k,p}(U)` is a real normed vector space** for
`p ≥ 1` and `U ⊆ ℝᵈ` open. -/
noncomputable instance instNormedSpace {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} [hp : Fact (1 ≤ p)] :
    NormedSpace ℝ (WkpU d k p U hU) where
  norm_smul_le c f := (WkpUNorm_smul hp.out c f).le

/-- Elements of `WkpU d k p U hU` can be evaluated as functions of type `(Fin d → ℝ) → ℝ`. -/
noncomputable instance instCoeFunWkpU {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    CoeFun (WkpU d k p U hU) (fun _ ↦ (Fin d → ℝ) → ℝ) where
  coe := fun f ↦ ↑f.val.val


/-! ## Sobolev Space W^{k, p}(U) as a Banach space -/


/-- The projection `WkpU d k p U hU` → `Lp ℝ p (μU d U)` -/
noncomputable def WkpU.toLp {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : WkpU d k p U hU) : Lp ℝ p (μU d U) :=
   (WkpU.memLp f).toLp f.val.val

/-- The projection of each single weak-derivative to `Lp ℝ p (μU d U)`. -/
noncomputable def WkpU.derivtoLp {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : WkpU d k p U hU)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) : Lp ℝ p (μU d U) :=
   (WkpU.weakDeriv_memLp f n hn s).toLp (WkpU.weakDeriv f n hn s)

/-- The `eLpNorm` of `f` is bounded by the Sobolev `eNorm`. -/
lemma WkpU.derivELpNorm_zero_le_eNorm [Fact (1 ≤ p)] (f : WkpU d k p U hU) :
    WkpU.derivELpNorm f 0 Fin.elim0 ≤ WkpU.eNorm k p f := by
  simp only [WkpU.eNorm]
  split_ifs with hp
  · exact le_iSup_of_le ⟨0, k.succ_pos⟩ (le_iSup _ Fin.elim0)
  · simp only [WkpU.derivELpNorm]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' hp
    rw [one_div, ENNReal.le_rpow_inv_iff hp_pos]
    exact le_trans (b := ∑ s : Fin 0 → Fin d, WkpU.derivELpNorm f 0 s ^ p.toReal)
      (Finset.single_le_sum
        (f := fun s => WkpU.derivELpNorm f 0 s ^ p.toReal)
        (fun _ _ => by positivity) (Finset.mem_univ Fin.elim0))
      (Finset.single_le_sum
        (f := fun n : Fin (k + 1) => ∑ s : Fin n.val → Fin d,
              WkpU.derivELpNorm f n.val s ^ p.toReal)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.mem_univ (⟨0, k.succ_pos⟩ : Fin (k + 1))))

/-- [tbnode: ref:cae3b7849f7e2a7432cea5e5] The `Lp` norm of `f` is bounded by the W^{k,p} norm:
for `p ≥ 1`, `‖f‖_{Lᵖ(U)} ≤ ‖f‖_{W^{k,p}(U)}`. -/
lemma WkpU.norm_toLp_le [Fact (1 ≤ p)] (f : WkpU d k p U hU) :
    ‖WkpU.toLp f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def]
  simp only [WkpU.toLp]
  rw [eLpNorm_congr_ae (WkpU.memLp f).coeFn_toLp]
  show (eLpNorm (f.val : (Fin d → ℝ) → ℝ) p (μU d U)).toReal ≤ WkpUNorm k p f
  apply (ENNReal.toNNReal_le_toNNReal
       ((WkpU.memLp f).eLpNorm_lt_top.ne)
       (WkpU.eNorm_ne_top f)).mpr
  exact WkpU.derivELpNorm_zero_le_eNorm f


/-- The eLpNorm of a weak derivative equals its derivELpNorm contribution. -/
lemma WkpU.eLpNorm_weakDeriv_eq {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    eLpNorm (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) p (μU d U) =
    WkpU.derivELpNorm f n.val s := by
    rcases n with ⟨m | m, hm⟩
    · cases hm
    · simp only [WkpU.weakDeriv, WkpU.derivELpNorm]
      simp [show m + 1 ≤ k from hn]


/-- Each weak-derivative eLpNorm is bounded by the Sobolev eNorm. -/
lemma WkpU.derivELpNorm_le_eNorm [Fact (1 ≤ p)]
    (f : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU.derivELpNorm f n.val s ≤ WkpU.eNorm k p f := by
  simp only [WkpU.eNorm]
  split_ifs with hp
  · exact le_iSup_of_le ⟨n.val, Nat.lt_succ_of_le hn⟩ (le_iSup _ s)
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' hp
    rw [one_div, ENNReal.le_rpow_inv_iff hp_pos]
    exact le_trans
      (Finset.single_le_sum (f := fun s' => WkpU.derivELpNorm f n.val s' ^ p.toReal)
        (fun _ _ => by positivity) (Finset.mem_univ s))
      (Finset.single_le_sum
        (f := fun m : Fin (k + 1) => ∑ s' : Fin m.val → Fin d,
              WkpU.derivELpNorm f m.val s' ^ p.toReal)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.mem_univ (⟨n.val, Nat.lt_succ_of_le hn⟩ : Fin (k + 1))))

/-- The `Lp` norm of the `n`-th weak derivative of `f` is bounded by the W^{k,p} norm. -/
lemma WkpU.norm_derivtoLp_le
    [Fact (1 ≤ p)]
    (f : WkpU d k p U hU)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    ‖WkpU.derivtoLp f n hn s‖ ≤ ‖f‖ := by
    rw [Lp.norm_def]
    simp only [WkpU.derivtoLp]
    rw [eLpNorm_congr_ae (WkpU.weakDeriv_memLp f n hn s).coeFn_toLp]
    show (eLpNorm (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) p (μU d U)).toReal ≤ WkpUNorm k p f
    apply (ENNReal.toNNReal_le_toNNReal
        (WkpU.weakDeriv_memLp f n hn s).eLpNorm_lt_top.ne
        (WkpU.eNorm_ne_top f)).mpr
    rw [WkpU.eLpNorm_weakDeriv_eq f n hn s]
    exact WkpU.derivELpNorm_le_eNorm f n hn s


/-- `WkpU.toLp` preserves subtraction. -/
lemma WkpU.toLp_sub (f g : WkpU d k p U hU) :
    WkpU.toLp (f - g) = WkpU.toLp f - WkpU.toLp g := by
  apply Lp.ext
  filter_upwards [(WkpU.memLp (f - g)).coeFn_toLp,
                  (WkpU.memLp f).coeFn_toLp,
                  (WkpU.memLp g).coeFn_toLp,
                  Lp.coeFn_sub ((WkpU.memLp f).toLp) ((WkpU.memLp g).toLp),
                  AEEqFun.coeFn_sub f.val.1 g.val.1] with x h1 h2 h3 h4 h5
  simp only [WkpU.toLp, Submodule.coe_sub, Pi.sub_apply] at *
  linarith

/-- The projection of the weak derivative of `f - g` to `Lp` equals the difference
of the projections of the weak derivatives of `f` and `g`. -/
lemma WkpU.derivToLp_sub
    (f g : WkpU d k p U hU)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU.derivtoLp (f - g) n hn s =
      WkpU.derivtoLp f n hn s - WkpU.derivtoLp g n hn s := by
  apply Lp.ext
  obtain ⟨h_neg, eq_neg⟩ := WeakmultiDerivU_smul U hU s g.val (-1) (WkpU.hasWeakDeriv g n hn s)
  obtain ⟨h_add, eq_add⟩ := WeakmultiDerivU_add U hU s f.val _ (WkpU.hasWeakDeriv f n hn s) h_neg
  have his : IsWeakMultiDerivU U s (f - g).val
      (WeakmultiderivU U (f.val + (-1 : ℝ) • g.val) s h_add) := by
      have hfg : (f - g).val = f.val + (-1 : ℝ) • g.val := by
        ext1; simp [sub_eq_add_neg]
      rw [hfg]; exact Classical.choose_spec h_add
  have key : (WkpU.weakDeriv (f - g) n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) - WkpU.weakDeriv g n hn s := by
      have step := WeakmultiderivU_unique hU s _ (WkpU.hasWeakDeriv (f - g) n hn s) _ his
      filter_upwards [step, eq_add, eq_neg,
        AEEqFun.coeFn_add (WeakmultiderivU U f.val s (WkpU.hasWeakDeriv f n hn s) : (Fin d → ℝ) →ₘ[μU d U] ℝ)
                          (WeakmultiderivU U ((-1 : ℝ) • g.val) s h_neg : (Fin d → ℝ) →ₘ[μU d U] ℝ),
        AEEqFun.coeFn_smul (-1 : ℝ) (WeakmultiderivU U g.val s (WkpU.hasWeakDeriv g n hn s) : (Fin d → ℝ) →ₘ[μU d U] ℝ),
        AEEqFun.coeFn_sub (WkpU.weakDeriv f n hn s : (Fin d → ℝ) →ₘ[μU d U] ℝ)
                          (WkpU.weakDeriv g n hn s : (Fin d → ℝ) →ₘ[μU d U] ℝ)]
        with x h1 h2 h3 h4 h5 h6
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, WkpU.weakDeriv] at *
      linarith
  filter_upwards [
    (WkpU.weakDeriv_memLp (f - g) n hn s).coeFn_toLp,
    (WkpU.weakDeriv_memLp f n hn s).coeFn_toLp,
    (WkpU.weakDeriv_memLp g n hn s).coeFn_toLp,
    Lp.coeFn_sub (WkpU.weakDeriv_memLp f n hn s).toLp
                 (WkpU.weakDeriv_memLp g n hn s).toLp,
    key] with x h1 h2 h3 h4 h5
  simp only [WkpU.derivtoLp, Pi.sub_apply] at *
  linarith

/-- If `f i` converges to `g` in `Lᵖ(U)`, then for any test function `ψ ∈ C_c^∞(U)`,
the integrals `∫ f i * ψ ∂μU` converge to `∫ g * ψ ∂μU`. -/
lemma integral_tendsto_of_Lploc_tendsto
    {U : Set (Fin d → ℝ)}
    {p : ℝ≥0∞}
    {ψ : (Fin d → ℝ) → ℝ}
    {f : ℕ → (Fin d → ℝ) → ℝ}
    {g : (Fin d → ℝ) → ℝ}
    (hp : 1 ≤ p)
    (hf : ∀ i, MemLp (f i) p (μU d U))
    (hg : MemLp g p (μU d U))
    (hψ : ψ ∈ Cc_inftyU d U)
    (hconv : Tendsto (fun i => eLpNorm (fun x => f i x - g x) p (μU d U))
            atTop (𝓝 0))
    : Tendsto (fun i => ∫ x, f i x * ψ x ∂μU d U) atTop (𝓝 (∫ x, g x * ψ x ∂μU d U))
    := by

    let q : ℝ≥0∞ := ENNReal.conjExponent p
    haveI : Fact (1 ≤ p) := ⟨hp⟩
    have hpq : p.HolderConjugate q := inferInstance
    letI : p.HolderTriple q 1 := hpq

    have hψ_Lq : MemLp ψ q (μU d U) := by
      haveI : IsFiniteMeasureOnCompacts (μU d U) := by
        unfold μU; infer_instance
      exact (hψ.2.2.continuous).memLp_of_hasCompactSupport hψ.1

    have hInt_g : Integrable (fun x => g x * ψ x) (μU d U) := by
      exact MemLp.integrable_mul hg hψ_Lq

    have hfg : ∀ i, MemLp (fun x => f i x - g x) p (μU d U)
      := fun i => (hf i).sub hg

    have hInt_diff : ∀ i, Integrable (fun x => (f i x - g x) * ψ x) (μU d U) := by
      intro i
      exact MemLp.integrable_mul (hfg i) hψ_Lq

    have hstep2 : Tendsto (fun i => ∫ x, (f i x - g x) * ψ x ∂μU d U) atTop (𝓝 0) := by
      set C := eLpNorm ψ q (μU d U)
      have hC_fin : C ≠ ⊤ := hψ_Lq.eLpNorm_lt_top.ne

      have hHolder : ∀ i, ‖∫ x, (f i x - g x) * ψ x ∂μU d U‖ ≤
        (eLpNorm (fun x => f i x - g x) p (μU d U) * C).toReal := fun i => by
        have h1 : ‖∫ x, (f i x - g x) * ψ x ∂μU d U‖ ≤
                  ∫ x, ‖f i x - g x‖ * ‖ψ x‖ ∂μU d U :=
          (norm_integral_le_integral_norm _).trans (le_of_eq (by congr 1; ext x; exact norm_mul _ _))
        have h2 : ∫ x, ‖f i x - g x‖ * ‖ψ x‖ ∂μU d U ≤
                (eLpNorm (fun x => f i x - g x) p (μU d U) * C).toReal := by
              simp_rw [← norm_mul]
              have h_int := hInt_diff i
              calc ∫ x, ‖(f i x - g x) * ψ x‖ ∂μU d U
                  = (eLpNorm (fun x => (f i x - g x) * ψ x) 1 (μU d U)).toReal := by
                      rw [eLpNorm_one_eq_lintegral_enorm]
                      exact (integral_norm_eq_lintegral_enorm h_int.aestronglyMeasurable)
                _ ≤ (eLpNorm (fun x => f i x - g x) p (μU d U) * C).toReal := by
                      have hR_ne_top :
                          eLpNorm (fun x => f i x - g x) p (μU d U) * C ≠ ⊤ := by
                        exact ENNReal.mul_ne_top (hfg i).eLpNorm_lt_top.ne hC_fin
                      exact
                        (ENNReal.toReal_le_toReal
                          (memLp_one_iff_integrable.mpr h_int).eLpNorm_lt_top.ne
                          hR_ne_top).mpr
                          (by
                            simpa [C, Pi.mul_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
                              (MeasureTheory.eLpNorm_smul_le_mul_eLpNorm
                                (μ := μU d U)
                                (p := p) (q := q) (r := 1)
                                (f := ψ)
                                hψ_Lq.aestronglyMeasurable
                                (hfg i).aestronglyMeasurable))
        exact h1.trans h2
      exact squeeze_zero_norm hHolder (by
        simp_rw [ENNReal.toReal_mul]
        simpa using ((ENNReal.tendsto_toReal zero_ne_top).comp hconv).mul_const C.toReal)

    have heq : ∀ i, ∫ x, f i x * ψ x ∂μU d U =
        ∫ x, (f i x - g x) * ψ x ∂μU d U + ∫ x, g x * ψ x ∂μU d U := fun i => by
      rw [← integral_add (hInt_diff i) hInt_g]
      congr 1; ext x; ring
    simp_rw [heq]
    simpa using hstep2.add tendsto_const_nhds

/-- A discrete Minkowski inequality: for `p ≥ 1` and a finite sequence `a : Fin n → ℝ≥0`,
the `ℓᵖ` norm of `a` is bounded above by the sum of its entries. -/
lemma nnreal_rpow_sum_le_sum {p : ℝ} (hp : 1 ≤ p) :
    ∀ n : ℕ, 1 ≤ n → ∀ a : Fin n → ℝ≥0,
    Real.rpow (∑ i : Fin n, Real.rpow (a i : ℝ) p) (1 / p) ≤ ∑ i : Fin n, (a i : ℝ) := by
  intro n hn a
  have hp0 : p ≠ 0 := by linarith
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    show ((a 0 : ℝ) ^ p) ^ (1 / p) ≤ (a 0 : ℝ)
    rw [← Real.rpow_mul (NNReal.coe_nonneg _), mul_one_div, div_self hp0, Real.rpow_one]
  | succ n hn ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    set A := ∑ i : Fin n, (a i.castSucc : ℝ) ^ p
    set B := (a (Fin.last n) : ℝ)
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _
    have hB : 0 ≤ B := NNReal.coe_nonneg _
    have hApow : (A ^ (1 / p)) ^ p = A := by
      rw [← Real.rpow_mul hA, one_div, inv_mul_cancel₀ hp0, Real.rpow_one]
    have hsub : (A + B ^ p) ^ (1 / p) ≤ A ^ (1 / p) + B := by
      have h := Real.rpow_add_rpow_le_add (Real.rpow_nonneg hA (1 / p)) hB hp
      rwa [hApow] at h
    calc (A + B ^ p) ^ (1 / p)
        ≤ A ^ (1 / p) + B := hsub
      _ ≤ ∑ i : Fin n, (a i.castSucc : ℝ) + B :=
          add_le_add_left
            (show A ^ (1 / p) ≤ ∑ i : Fin n, (a i.castSucc : ℝ) from ih (a ∘ Fin.castSucc)) _

/-- Convergence in `W^{k,p}(U)` is equivalent to convergence of each weak-derivative
`eLpNorm` component to zero: `fₙ → f` in `W^{k,p}` if and only if
`‖D^s(fₙ - f)‖_{Lp} → 0` for all multi-indices `s` with `|s| ≤ k`. -/
lemma WkpU.tendsto_iff_all_derivELpNorm
    [Fact (1 ≤ p)] {fₙ : ℕ → WkpU d k p U hU} {f : WkpU d k p U hU} :
    Tendsto fₙ atTop (𝓝 f) ↔
      ∀ (n : Fin (k + 1)) (s : Fin n.val → Fin d),
        Tendsto (fun j => WkpU.derivELpNorm (fₙ j - f) n.val s) atTop (𝓝 0) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
  have hle : ∀ (g : WkpU d k p U hU) (n : Fin (k + 1)) (s : Fin n.val → Fin d),
      (WkpU.derivELpNorm g n.val s).toReal ≤ ‖g‖ := fun g n s =>
    (ENNReal.toNNReal_le_toNNReal (WkpU.derivELpNorm_ne_top g n s) (WkpU.eNorm_ne_top g)).mpr <| by
      rcases n with ⟨m, hm⟩; cases m with
      | zero   => exact WkpU.derivELpNorm_zero_le_eNorm g
      | succ m => exact WkpU.derivELpNorm_le_eNorm g ⟨m+1, Nat.succ_pos m⟩ (Nat.lt_succ_iff.mp hm) s
  have hnorm : ∀ (g : WkpU d k p U hU), ‖g‖ ≤
      ∑ n : Fin (k+1), ∑ s : Fin n.val → Fin d, (WkpU.derivELpNorm g n.val s).toReal := by
    intro g
    show (WkpU.eNorm k p g).toReal ≤ _
    simp only [WkpU.eNorm]
    split_ifs with hp_top
    · have hmono := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun n _ => ENNReal.sum_ne_top.mpr fun s _ =>
          WkpU.derivELpNorm_ne_top g n s)
        (iSup_le fun n => iSup_le fun s =>
          (Finset.single_le_sum (f := fun s' : Fin n.val → Fin ↑d => WkpU.derivELpNorm g n.val s')
            (fun _ _ => zero_le) (Finset.mem_univ s)).trans
          (Finset.single_le_sum (f := fun n' : Fin (k+1) =>
            ∑ s' : Fin n'.val → Fin ↑d, WkpU.derivELpNorm g n'.val s')
            (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le) (Finset.mem_univ n)))
      simp_rw [ENNReal.toReal_sum (fun n _ => ENNReal.sum_ne_top.mpr fun s _ =>
          WkpU.derivELpNorm_ne_top g n s),
        ENNReal.toReal_sum (fun s _ => WkpU.derivELpNorm_ne_top g _ s)] at hmono; exact hmono
    · have hp1 : 1 ≤ p.toReal := ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
      have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_sum (fun n _ => ENNReal.sum_ne_top.mpr fun s _ =>
          ENNReal.rpow_ne_top_of_nonneg hp_pos.le (WkpU.derivELpNorm_ne_top g n s))]
      simp_rw [ENNReal.toReal_sum (fun s _ => ENNReal.rpow_ne_top_of_nonneg hp_pos.le
          (WkpU.derivELpNorm_ne_top g _ s)), ← ENNReal.toReal_rpow]
      haveI : Nonempty (Σ n : Fin (k+1), Fin n.val → Fin ↑d) := ⟨⟨⟨0, k.succ_pos⟩, Fin.elim0⟩⟩
      let e := Fintype.equivFin (Σ n : Fin (k + 1), Fin n.val → Fin ↑d)
      rw [(Fintype.sum_sigma (fun i : Σ n : Fin (k+1), Fin n.val → Fin ↑d =>
              (WkpU.derivELpNorm g i.1.val i.2).toReal ^ p.toReal)).symm,
          (Fintype.sum_sigma (fun i : Σ n : Fin (k+1), Fin n.val → Fin ↑d =>
              (WkpU.derivELpNorm g i.1.val i.2).toReal)).symm,
          ← e.symm.sum_comp _, ← e.symm.sum_comp _]
      exact nnreal_rpow_sum_le_sum hp1 _ Fintype.card_pos
        (fun j => ⟨(WkpU.derivELpNorm g (e.symm j).1.val (e.symm j).2).toReal,
                    ENNReal.toReal_nonneg⟩)
  constructor
  · intro h n s
    have hreal : Tendsto (fun j =>
          (WkpU.derivELpNorm (fₙ j - f) n.val s).toReal) atTop (𝓝 0) :=
        squeeze_zero (fun _ => ENNReal.toReal_nonneg)
          (fun j => by exact_mod_cast hle (fₙ j - f) n s) h
    simpa [ENNReal.ofReal_toReal (WkpU.derivELpNorm_ne_top _ n s)] using
        ENNReal.tendsto_ofReal hreal
  · intro h
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => hnorm (fₙ j - f)) ?_
    simpa using tendsto_finsetSum Finset.univ fun n _ =>
      tendsto_finsetSum Finset.univ fun s _ =>
        (ENNReal.tendsto_toReal zero_ne_top).comp (h n s)

/-- `WkpU.derivELpNorm (f - g) 0 Fin.elim0` equals `ENNReal.ofReal ‖WkpU.toLp f - WkpU.toLp g‖`.
-/
lemma WkpU.derivELpNorm_zero_sub_eq_toLp_norm
    [Fact (1 ≤ p)]
    (f g : WkpU d k p U hU) :
    WkpU.derivELpNorm (f - g) 0 Fin.elim0 =
      ENNReal.ofReal ‖WkpU.toLp f - WkpU.toLp g‖ := by
  rw [← WkpU.toLp_sub, Lp.norm_def]
  simp only [WkpU.derivELpNorm]
  rw [← eLpNorm_congr_ae (f - g).property.1.coeFn_toLp]
  exact (ENNReal.ofReal_toReal
    (Lp.memLp (WkpU.toLp (f - g))).eLpNorm_lt_top.ne).symm

/-- If `n ≤ k`, then `WkpU.derivELpNorm (f - g) n.val s` equals `ENNReal.ofReal ‖WkpU.derivtoLp f
n hn s - WkpU.derivtoLp g n hn s‖`. -/
lemma WkpU.derivELpNorm_sub_eq_derivtoLp_norm
    [Fact (1 ≤ p)]
    (f g : WkpU d k p U hU)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU.derivELpNorm (f - g) n.val s =
      ENNReal.ofReal ‖WkpU.derivtoLp f n hn s -
        WkpU.derivtoLp g n hn s‖ := by
  rw [← WkpU.derivToLp_sub, Lp.norm_def]
  simp only [WkpU.derivtoLp]
  rw [eLpNorm_congr_ae
    (WkpU.weakDeriv_memLp (f - g) n hn s).coeFn_toLp,
    WkpU.eLpNorm_weakDeriv_eq]
  exact (ENNReal.ofReal_toReal
    (WkpU.derivELpNorm_ne_top (f - g)
      ⟨n.val, Nat.lt_succ_of_le hn⟩ s)).symm


/-- `(f : (Fin d → ℝ) →ₘ[μU d U] ℝ)` belongs to `Lp_locU d 1 U`. -/
lemma Lp_mem_Lp_locU [Fact (1 ≤ p)]
    (f : Lp ℝ p (μU d U)) :
    (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) ∈ Lp_locU d 1 U :=
  fun C hC hCU => by
    haveI : IsFiniteMeasure (volume.restrict C) :=
      ⟨by simpa using hC.measure_lt_top⟩
    exact (Lp.memLp f).mono_measure
      (Measure.restrict_mono hCU le_rfl) |>.mono_exponent Fact.out


/-- A Cauchy sequence in `W^{k,p}(U)` induces a Cauchy sequence in `Lp` via `toLp`. -/
lemma WkpU.cauchySeq_toLp [Fact (1 ≤ p)]
    {fₙ : ℕ → WkpU d k p U hU}
    (hcauchy : CauchySeq fₙ) :
    CauchySeq (fun n => WkpU.toLp (fₙ n)) :=
  hcauchy.map <| LipschitzWith.uniformContinuous (K := 1) fun f g => by
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
        dist_eq_norm, dist_eq_norm, ← WkpU.toLp_sub]
    exact ENNReal.ofReal_le_ofReal (WkpU.norm_toLp_le (f - g))


/-- A Cauchy sequence in `W^{k,p}(U)` induces a Cauchy sequence in `Lp`
for each weak derivative component. -/
lemma WkpU.cauchySeq_derivtoLp [Fact (1 ≤ p)]
    {fₙ : ℕ → WkpU d k p U hU}
    (hcauchy : CauchySeq fₙ)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    CauchySeq (fun j => WkpU.derivtoLp (fₙ j) n hn s) := by
  have huc : UniformContinuous (fun f : WkpU d k p U hU =>
      WkpU.derivtoLp f n hn s) :=
    LipschitzWith.uniformContinuous (K := 1) fun f g => by
      rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
          dist_eq_norm, dist_eq_norm, ← WkpU.derivToLp_sub f g n hn s]
      exact ENNReal.ofReal_le_ofReal (WkpU.norm_derivtoLp_le (f - g) n hn s)
  have key := hcauchy.map huc
  rwa [Filter.map_map] at key


/-- [tbnode: ref:bfa174689733d661dffd76c5] **Weak derivatives are closed under `Lᵖ` limits**: let
`p ≥ 1`, `f j ∈ W^{k,p}(U)` with `f j → g` in `Lᵖ(U)` and `Dˢ f j → g_s` in `Lᵖ(U)` for a
multi-index `s` of length `1 ≤ n ≤ k`. Then `∫_U g ∂_{s₁}⋯∂_{sₙ}ψ = (−1)ⁿ ∫_U ψ g_s` for every
`ψ ∈ C_c^∞(U)`.
Reference: `WkpU.ibp_tendsto` (`SobolevSpaces.lean`, lines 802–846). -/
lemma WkpU.ibp_tendsto [Fact (1 ≤ p)]
    {fₙ : ℕ → WkpU d k p U hU}
    (g : Lp ℝ p (μU d U))
    (hg : Tendsto (fun n => WkpU.toLp (fₙ n)) atTop (𝓝 g))
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d)
    (g_ns : Lp ℝ p (μU d U))
    (hg_ns : Tendsto (fun j => WkpU.derivtoLp (fₙ j) n hn s) atTop (𝓝 g_ns))
    (ψ : (Fin d → ℝ) → ℝ) (hψ : ψ ∈ Cc_inftyU d U) :
    ∫ x, (g : (Fin d → ℝ) → ℝ) x • (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂ μU d U =
    (-1 : ℝ)^(n : ℕ) • ∫ x, ψ x • (g_ns : (Fin d → ℝ) → ℝ) x ∂ μU d U := by
  have hconv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ g).mp hg
  have hconv_ns := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ g_ns).mp hg_ns
  have hibp_j : ∀ j,
      ∫ x, (fₙ j : (Fin d → ℝ) → ℝ) x • (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂ μU d U =
      (-1 : ℝ)^(n : ℕ) • ∫ x, ψ x •
        (WkpU.derivtoLp (fₙ j) n hn s : (Fin d → ℝ) → ℝ) x ∂ μU d U := fun j => by
    rw [WeakmultiderivU_spec U (fₙ j).val s (WkpU.hasWeakDeriv (fₙ j) n hn s) ψ hψ]
    congr 1; apply integral_congr_ae
    filter_upwards [(WkpU.weakDeriv_memLp (fₙ j) n hn s).coeFn_toLp] with x hx
    simp only [WkpU.derivtoLp, WkpU.weakDeriv] at hx ⊢; rw [hx]
  have hlhs : Tendsto (fun j => ∫ x, (fₙ j : (Fin d → ℝ) → ℝ) x •
        (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂ μU d U) atTop
      (𝓝 (∫ x, (g : (Fin d → ℝ) → ℝ) x •
        (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂ μU d U)) := by
    have h := integral_tendsto_of_Lploc_tendsto Fact.out
      (fun j => Lp.memLp (WkpU.toLp (fₙ j))) (Lp.memLp g)
      (FderivCcinfty s hψ) hconv
    simp_rw [← smul_eq_mul] at h
    have hae : ∀ j, (WkpU.toLp (fₙ j) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (fₙ j : (Fin d → ℝ) → ℝ) := fun j =>
        (WkpU.memLp (fₙ j)).coeFn_toLp
    exact h.congr fun j => integral_congr_ae
      ((hae j).mono fun x hx => by simp [hx])
  have hrhs : Tendsto (fun j =>
        (-1 : ℝ)^(n : ℕ) • ∫ x, ψ x •
          (WkpU.derivtoLp (fₙ j) n hn s : (Fin d → ℝ) → ℝ) x ∂ μU d U) atTop
      (𝓝 ((-1 : ℝ)^(n : ℕ) •
        ∫ x, ψ x • (g_ns : (Fin d → ℝ) → ℝ) x ∂ μU d U)) := by
    apply Filter.Tendsto.const_smul
    have h := integral_tendsto_of_Lploc_tendsto Fact.out
      (fun j => Lp.memLp (WkpU.derivtoLp (fₙ j) n hn s))
      (Lp.memLp g_ns) hψ hconv_ns
    simp_rw [smul_eq_mul, mul_comm] at h ⊢
    exact h
  exact (tendsto_nhds_unique (hrhs.congr fun j => (hibp_j j).symm) hlhs).symm

/-- [tbnode: ref:2f38081e8162fa2a7cf21c78] **Membership criterion for `W^{k,p}(U)` from integral
identities**: given an `Lp` limit `g` and derivative limits `g_ns` with
`∫_U g ∂ˢψ = (−1)ⁿ ∫_U ψ g_s` for every `ψ ∈ C_c^∞(U)` and every multi-index of length
`1 ≤ n ≤ k`, package them into a `WkpU` element. For `k = 1` see also
`Library.Sobolev.mem_WkpU_one_of_weakDerivs` and `Library.mem_WkpU_one_iff`.
Reference: `WkpU.limit_mem` (`PDE/FunctionSpaces/SobolevSpace/SobolevSpaces.lean`). -/
lemma WkpU.limit_mem [Fact (1 ≤ p)]
    (g : Lp ℝ p (μU d U))
    (g_ns : ∀ (n : ℕ+), n ≤ k → (Fin n → Fin d) → Lp ℝ p (μU d U))
    (hid : ∀ (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d),
      ∀ ψ ∈ Cc_inftyU d U,
        ∫ x, (g : (Fin d → ℝ) → ℝ) x • (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂ μU d U =
        (-1 : ℝ)^(n : ℕ) • ∫ x, ψ x •
          (g_ns n hn s : (Fin d → ℝ) → ℝ) x ∂ μU d U) :
    (⟨g, Lp_mem_Lp_locU g⟩ : Lp_locU d 1 U) ∈ (WkpU d k p U hU : Submodule ℝ _) := by
  refine ⟨Lp.memLp g, fun n hn s => ?_⟩
  have hg_ns_loc : (g_ns n hn s : (Fin d → ℝ) →ₘ[μU d U] ℝ) ∈ Lp_locU d 1 U :=
    Lp_mem_Lp_locU (g_ns n hn s)
  let g_ns_loc : Lp_locU d 1 U := ⟨g_ns n hn s, hg_ns_loc⟩
  let hhas : HasWeakMultiDerivU U ⟨g, Lp_mem_Lp_locU g⟩ s := ⟨g_ns_loc, hid n hn s⟩
  exact ⟨hhas, (memLp_congr_ae
    (WeakmultiderivU_unique hU s _ hhas g_ns_loc (hid n hn s))).mpr
    (Lp.memLp (g_ns n hn s))⟩

/-- A Cauchy sequence in `W^{k,p}(U)` has a limit `f_lim` in `W^{k,p}(U)`, with the `toLp`
and `derivtoLp` projections of the sequence converging to those of `f_lim`. -/
lemma WkpU.limit_of_cauchySeq [Fact (1 ≤ p)]
    {fₙ : ℕ → WkpU d k p U hU}
    (hcauchy : CauchySeq fₙ) :
    ∃ f_lim : WkpU d k p U hU,
      Tendsto (fun n => WkpU.toLp (fₙ n)) atTop (𝓝 (WkpU.toLp f_lim)) ∧
      ∀ (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d),
        Tendsto (fun j => WkpU.derivtoLp (fₙ j) n hn s) atTop
          (𝓝 (WkpU.derivtoLp f_lim n hn s)) := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (WkpU.cauchySeq_toLp hcauchy)
  have hg_ns : ∀ (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d),
      ∃ g_ns : Lp ℝ p (μU d U),
        Tendsto (fun j => WkpU.derivtoLp (fₙ j) n hn s) atTop (𝓝 g_ns)
        ∧ ∀ ψ ∈ Cc_inftyU d U,
          ∫ x, (g : (Fin d → ℝ) → ℝ) x • (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂ μU d U
          = (-1 : ℝ)^(n : ℕ) • ∫ x, ψ x • (g_ns : (Fin d → ℝ) → ℝ) x ∂ μU d U :=
    fun n hn s => by
      obtain ⟨g_ns, hg_ns_lim⟩ :=
        cauchySeq_tendsto_of_complete (WkpU.cauchySeq_derivtoLp hcauchy n hn s)
      exact ⟨g_ns, hg_ns_lim, WkpU.ibp_tendsto g hg n hn s g_ns hg_ns_lim⟩
  let f_lim : WkpU d k p U hU := ⟨⟨g, Lp_mem_Lp_locU g⟩,
    WkpU.limit_mem g
      (fun n hn s => (hg_ns n hn s).choose)
      (fun n hn s => (hg_ns n hn s).choose_spec.2)⟩
  refine ⟨f_lim,
    by simp_rw [show WkpU.toLp f_lim = g from Lp.ext (Lp.memLp g).coeFn_toLp]; exact hg,
    fun n hn s => ?_⟩
  have hfl_deriv : WkpU.derivtoLp f_lim n hn s = (hg_ns n hn s).choose := by
    let g_ns := (hg_ns n hn s).choose
    have hid := (hg_ns n hn s).choose_spec.2
    have hg_ns_loc : (g_ns : (Fin d → ℝ) →ₘ[μU d U] ℝ) ∈ Lp_locU d 1 U :=
      Lp_mem_Lp_locU g_ns
    apply Lp.ext
    filter_upwards [(WkpU.weakDeriv_memLp f_lim n hn s).coeFn_toLp,
        WeakmultiderivU_unique hU s f_lim.val (WkpU.hasWeakDeriv f_lim n hn s)
          ⟨(g_ns : (Fin d → ℝ) →ₘ[μU d U] ℝ), hg_ns_loc⟩ hid,
        (Lp.memLp g_ns).coeFn_toLp] with x h1 h2 h3
    simp only [WkpU.derivtoLp, WkpU.weakDeriv] at h1 ⊢
    rw [h1]; exact h2
  rw [hfl_deriv]
  exact (hg_ns n hn s).choose_spec.1

/-- Each `derivELpNorm` component of `fₙ - f_lim` tends to zero. -/
lemma WkpU.derivELpNorm_tendsto_zero [Fact (1 ≤ p)]
    {fₙ : ℕ → WkpU d k p U hU}
    (f_lim : WkpU d k p U hU)
    (hg : Tendsto (fun n => WkpU.toLp (fₙ n)) atTop (𝓝 (WkpU.toLp f_lim)))
    (hg_ns : ∀ (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d),
      Tendsto (fun j => WkpU.derivtoLp (fₙ j) n hn s) atTop
        (𝓝 (WkpU.derivtoLp f_lim n hn s))) :
    ∀ (n : Fin (k + 1)) (s : Fin n.val → Fin d),
      Tendsto (fun j => WkpU.derivELpNorm (fₙ j - f_lim) n.val s) atTop (𝓝 0) := by
  intro ⟨m, hm⟩ s
  cases m with
  | zero =>
    have hs : s = Fin.elim0 := Subsingleton.elim _ _
    subst hs
    have h0 : Tendsto (fun j => ‖WkpU.toLp (fₙ j) - WkpU.toLp f_lim‖) atTop (𝓝 0) := by
      simp_rw [← dist_eq_norm]
      exact tendsto_iff_dist_tendsto_zero.mp hg
    have hz : Tendsto (fun j =>
        ENNReal.ofReal ‖WkpU.toLp (fₙ j) - WkpU.toLp f_lim‖) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal h0
    exact hz.congr' <| Eventually.of_forall fun j =>
      (WkpU.derivELpNorm_zero_sub_eq_toLp_norm (fₙ j) f_lim).symm
  | succ m =>
    let nm : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    have hnm : nm ≤ k := Nat.lt_succ_iff.mp hm
    have key : Tendsto (fun j => ‖WkpU.derivtoLp (fₙ j) nm hnm s -
        WkpU.derivtoLp f_lim nm hnm s‖) atTop (𝓝 0) := by
      simp_rw [← dist_eq_norm]
      exact tendsto_iff_dist_tendsto_zero.mp (hg_ns nm hnm s)
    have hz : Tendsto (fun j =>
        ENNReal.ofReal ‖WkpU.derivtoLp (fₙ j) nm hnm s -
          WkpU.derivtoLp f_lim nm hnm s‖) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal key
    exact hz.congr' <| Eventually.of_forall fun j =>
      (WkpU.derivELpNorm_sub_eq_derivtoLp_norm (fₙ j) f_lim nm hnm s).symm

/-- [tbnode: ref:5c1d88af1ef6ea6311fda43d] The Sobolev space `W^{k,p}(U)` is complete
(`1 ≤ p`, `U` open): a Banach space.
Reference: `instCompleteSpace` (`PDE/FunctionSpaces/SobolevSpace/SobolevSpaces.lean`). -/
instance instCompleteSpace {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} [Fact (1 ≤ p)] :
    CompleteSpace (WkpU d k p U hU) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro fₙ hcauchy
  obtain ⟨f_lim, hf_toLp, hf_deriv⟩ := WkpU.limit_of_cauchySeq hcauchy
  exact ⟨f_lim, (WkpU.tendsto_iff_all_derivELpNorm).mpr
    (WkpU.derivELpNorm_tendsto_zero f_lim hf_toLp hf_deriv)⟩


/-- `AEEqFun.coeFn_add` specialised to the `WkpU` coercion `⇑(f + g)`. -/
lemma WkpU.coeFn_add {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (f g : WkpU d k p U hU) :
    ⇑(f + g) =ᵐ[μU d U] fun x => f x + g x :=
  AEEqFun.coeFn_add f.val.val g.val.val

/-- `AEEqFun.coeFn_smul` specialised to the `WkpU` coercion `⇑(c • f)`. -/
lemma WkpU.coeFn_smul {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (c : ℝ) (f : WkpU d k p U hU) :
    ⇑(c • f) =ᵐ[μU d U] fun x => c • f x :=
  AEEqFun.coeFn_smul c f.val.val

/-- `toLp` commutes with scalar multiplication. -/
lemma WkpU.toLp_smul {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    [Fact (1 ≤ p)] (c : ℝ) (f : WkpU d k p U hU) :
    WkpU.toLp (c • f) = c • WkpU.toLp f := by
  simp only [WkpU.toLp]
  rw [MemLp.toLp_congr (WkpU.memLp (c • f)) ((WkpU.memLp f).const_smul c)
        (WkpU.coeFn_smul c f),
      MemLp.toLp_const_smul]

/-- `toLp` commutes with addition. -/
lemma WkpU.toLp_add {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    [Fact (1 ≤ p)] (f g : WkpU d k p U hU) :
    WkpU.toLp (f + g) = WkpU.toLp f + WkpU.toLp g := by
  simp only [WkpU.toLp]
  rw [MemLp.toLp_congr (WkpU.memLp (f + g)) ((WkpU.memLp f).add (WkpU.memLp g))
        (WkpU.coeFn_add f g),
      MemLp.toLp_add]

/-- `toLp` as a linear map `W^{k,p}(U) →ₗ[ℝ] Lᵖ(U)`. -/
noncomputable def WkpU.toLpₗ {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    [Fact (1 ≤ p)] : WkpU d k p U hU →ₗ[ℝ] Lp ℝ p (μU d U) where
  toFun := WkpU.toLp
  map_add' := WkpU.toLp_add
  map_smul' := fun c f => WkpU.toLp_smul c f

/-- `toLp` as a **continuous linear map** `W^{k,p}(U) →L[ℝ] Lᵖ(U)`, of operator norm
at most `1` (`norm_toLp_le`). -/
noncomputable def WkpU.toLpCLM {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)}
    {hU : IsOpen U} [Fact (1 ≤ p)] : WkpU d k p U hU →L[ℝ] Lp ℝ p (μU d U) :=
  LinearMap.mkContinuous WkpU.toLpₗ 1 (fun f => by
    rw [one_mul]
    exact WkpU.norm_toLp_le f)

/-- `WkpU.toLpCLM f` equals `WkpU.toLp f`. -/
@[simp] lemma WkpU.toLpCLM_apply {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)}
    {hU : IsOpen U} [Fact (1 ≤ p)] (f : WkpU d k p U hU) :
    WkpU.toLpCLM f = WkpU.toLp f := rfl

end Sobolev
end
section
open MeasureTheory
open scoped ENNReal

end


section
-- Adapted from reference `PDE/FunctionSpaces/SobolevSpace/HkSpaces.lean`
open MeasureTheory
open ENNReal
open Filter Topology



/-- Hilbert Sobolev space H^k(U) = W^{k,2}(U) on an open set U.-/
@[reducible]
noncomputable def HkU (d : ℕ+) (k : ℕ) (U : Set (Fin d → ℝ)) (hU : IsOpen U) :=
  WkpU d k 2 U hU

/-- If `phi` belongs to $L^2$ with respect to `μ`, then `(eLpNorm phi 2 μ ^ (2 : ℝ)).toReal` is
the integral `∫ x, phi x * phi x ∂μ`. -/
lemma eLpNorm_sq_toReal_mul {d : ℕ+}
    {μ : Measure (Fin d → ℝ)} (phi : (Fin d → ℝ) → ℝ) (hphi : MemLp phi 2 μ) :
    (eLpNorm phi 2 μ ^ (2 : ℝ)).toReal = ∫ x, phi x * phi x ∂μ := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hphi,
      show (2 : ℝ≥0∞).toReal = 2 from by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.toReal_ofReal (by positivity),
      Real.rpow_inv_rpow (integral_nonneg fun _ => by positivity) two_ne_zero]
  simp only [Real.rpow_two, pow_two, Real.norm_eq_abs, abs_mul_abs_self]

/-- [tbnode: ref:3ab364249b21b96fbafa2383] **Products of `H¹` functions are integrable**: for open
`U ⊆ ℝᵈ` and `u, v ∈ Hᵏ(U)`, `u v ∈ L¹(U)`.
Reference: `Sobolev.integrable_mul`
(`PDE/FunctionSpaces/SobolevSpace/BoundedDomainSmoothElements.lean`, lines 250–252). -/
lemma HkU.integrable_val_mul {d : ℕ+} {k : ℕ} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f g : HkU d k U hU) :
    Integrable (fun x => f x * g x) (μU d U) :=
  MemLp.integrable_mul f.property.1 g.property.1

/-- product of weak derivatives of HkU functions is integrable on U -/
lemma HkU.integrable_weakDeriv_mul {d : ℕ+} {k : ℕ} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f g : HkU d k U hU)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    Integrable (fun x => ((WkpU.weakDeriv f n hn s) : (Fin d → ℝ) → ℝ) x
                       * ((WkpU.weakDeriv g n hn s) : (Fin d → ℝ) → ℝ) x) (μU d U) :=
  MemLp.integrable_mul (WkpU.weakDeriv_memLp f n hn s)
                              (WkpU.weakDeriv_memLp g n hn s)

/-- `AEEqFun.coeFn_add` specialised to the `WkpU` coercion `⇑(f + g)`,
    matching how the inner-product proof presents its goals. -/
lemma HkU.coeFn_add {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} [Fact (1 ≤ p)] (f g : WkpU d k p U hU) :
    ⇑(f + g) =ᵐ[μU d U] fun x => f x + g x :=
  WkpU.coeFn_add f g

/-- `AEEqFun.coeFn_smul` similarly specialised. -/
lemma HkU.coeFn_smul {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} [Fact (1 ≤ p)]
    (c : ℝ) (f : WkpU d k p U hU) :
    ⇑(c • f) =ᵐ[μU d U] fun x => c • f x :=
  WkpU.coeFn_smul c f

/-- [tbnode: ref:d0ca1e95cd24e1652777cf15] **Additivity of weak derivatives**:
`Dˢ(f + g) = Dˢf + Dˢg` a.e. on `U` for `f, g ∈ W^{k,p}(U)`, `1 ≤ |s| ≤ k`.
Reference: `WkpU.weakDeriv_add` (`HkSpaces.lean`, lines 66–81). -/
lemma WkpU.weakDeriv_add {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f g : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    ((WkpU.weakDeriv (f + g) n hn s) : (Fin d → ℝ) → ℝ)
    =ᵐ[μU d U]
    fun x => (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) x
           + (WkpU.weakDeriv g n hn s : (Fin d → ℝ) → ℝ) x := by
  obtain ⟨h_add, eq_add⟩ := WeakmultiDerivU_add U hU s f.val g.val
                              (WkpU.hasWeakDeriv f n hn s)
                              (WkpU.hasWeakDeriv g n hn s)
  have huniq := WeakmultiderivU_unique hU s (f + g).val
                  (WkpU.hasWeakDeriv (f + g) n hn s)
                  (WeakmultiderivU U (f + g).val s h_add)
                  (WeakmultiderivU_spec U (f + g).val s h_add)
  exact (huniq.trans eq_add).trans
    (AEEqFun.coeFn_add (WkpU.weakDeriv f n hn s) (WkpU.weakDeriv g n hn s))

/-- The weak derivative is scalar-linear -/
lemma WkpU.weakDeriv_smul {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (c : ℝ) (f : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    ((WkpU.weakDeriv (c • f) n hn s) : (Fin d → ℝ) → ℝ)
    =ᵐ[μU d U]
    fun x => c • (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) x := by
  obtain ⟨h_smul, eq_smul⟩ := WeakmultiDerivU_smul U hU s f.val c
                                (WkpU.hasWeakDeriv f n hn s)
  have huniq := WeakmultiderivU_unique hU s (c • f).val
                  (WkpU.hasWeakDeriv (c • f) n hn s)
                  (WeakmultiderivU U (c • f).val s h_smul)
                  (WeakmultiderivU_spec U (c • f).val s h_smul)
  exact (huniq.trans eq_smul).trans
    (AEEqFun.coeFn_smul c (WkpU.weakDeriv f n hn s))

/-- The Sobolev inner product written as a sum of integrals of the functions and their weak
derivatives. -/
noncomputable def HkU.innerFormula {d : ℕ+} {k : ℕ}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (f g : HkU d k U hU) : ℝ :=
  (∫ x, f x * g x ∂(μU d U)) +
  ∑ n : Fin k, ∑ s : Fin (n.val + 1) → Fin d,
    let nm : ℕ+ := ⟨n.val + 1, Nat.succ_pos _⟩
    let hnk : nm ≤ k := Nat.succ_le_of_lt n.isLt
    ∫ x, ((WkpU.weakDeriv f nm hnk s) : (Fin d → ℝ) → ℝ) x
       * ((WkpU.weakDeriv g nm hnk s) : (Fin d → ℝ) → ℝ) x ∂(μU d U)

-- Inner product on H^k(U) = W^{k,2}(U): ∫_U fg + ∑ ∫_U D^s f · D^s g.
-- The four `InnerProductSpace` axioms are proved as standalone lemmas, then assembled
-- into `instInnerProductSpaceHkU` below.

/-- The Hᵏ inner product recovers the squared Hᵏ-norm: `‖f‖² = ⟪f, f⟫`. -/
lemma HkU.innerFormula_norm_sq {d : ℕ+} {k : ℕ} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : HkU d k U hU) :
    ‖f‖ ^ 2 = RCLike.re (HkU.innerFormula f f) := by
  -- Block A -- conj is identity on ℝ; B -- name-and-unfold the inner product.
  simp only [RCLike.re_to_real]
  change (WkpUNorm k 2 f)^2 = HkU.innerFormula f f
  simp only [HkU.innerFormula, WkpUNorm, WkpU.eNorm]
  rw [if_neg (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]

  -- Block D — Fold `((X^(1/2)).toNNReal)²` to `X.toReal` (the algebraic identity
  -- (√X)² = X via `ENNReal.rpow_inv_rpow`), then distribute `.toReal` across the
  -- double sum.
  have hne : ∀ (n : Fin (k+1)) (s : Fin n.val → Fin d),
      WkpU.derivELpNorm f n.val s ^ (2:ℝ) ≠ ⊤ := fun n s =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (WkpU.derivELpNorm_ne_top f n s)
  have key : ∀ X : ℝ≥0∞, ((X ^ ((1:ℝ)/2)).toNNReal : ℝ)^2 = X.toReal := fun X => by
    show ((X ^ ((1:ℝ)/2)).toReal)^2 = X.toReal
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_two, one_div,
        ENNReal.rpow_inv_rpow two_ne_zero]
  simp only [show (2 : ℝ≥0∞).toReal = 2 from by norm_num]
  rw [key, ENNReal.toReal_sum (fun n _ => ENNReal.sum_ne_top.mpr fun s _ => hne n s),
      Finset.sum_congr rfl (fun n _ => ENNReal.toReal_sum fun s _ => hne n s),
      Fin.sum_univ_succ]

  congr 1
  · haveI : IsEmpty (Fin ((0 : Fin (k + 1)) : ℕ)) := Fin.isEmpty
    exact (Fintype.sum_unique _).trans (eLpNorm_sq_toReal_mul _ f.property.1)
  · apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro s _
    set nm : ℕ+ := ⟨n.val + 1, Nat.succ_pos _⟩
    have hnk : nm ≤ k := Nat.succ_le_of_lt n.isLt
    have key_eq : WkpU.derivELpNorm f n.succ.val s
                = eLpNorm (WkpU.weakDeriv f nm hnk s : (Fin d → ℝ) → ℝ) 2 (μU d U) :=
      (WkpU.eLpNorm_weakDeriv_eq f nm hnk s).symm
    rw [key_eq]
    exact eLpNorm_sq_toReal_mul _ (WkpU.weakDeriv_memLp f _ hnk s)

/-- The Hᵏ inner product is symmetric (`conj`-symmetric, trivially over ℝ). -/
lemma HkU.innerFormula_conj_symm {d : ℕ+} {k : ℕ} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f g : HkU d k U hU) :
    (starRingEnd ℝ) (HkU.innerFormula g f) = HkU.innerFormula f g := by
  simp only [RCLike.conj_to_real, HkU.innerFormula]
  refine congrArg₂ (· + ·)
    (integral_congr_ae (.of_forall fun _ => mul_comm _ _)) ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    integral_congr_ae (.of_forall fun _ => mul_comm _ _)

/-- The Hᵏ inner product is additive in the first argument. -/
lemma HkU.innerFormula_add_left {d : ℕ+} {k : ℕ} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f g h : HkU d k U hU) :
    HkU.innerFormula (f + g) h = HkU.innerFormula f h + HkU.innerFormula g h := by
  simp only [HkU.innerFormula, add_add_add_comm]
  congr 1
  · rw [← integral_add (HkU.integrable_val_mul f h) (HkU.integrable_val_mul g h)]
    apply integral_congr_ae
    filter_upwards [HkU.coeFn_add f g] with x hx
    rw [hx]; ring
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    set nm : ℕ+ := ⟨n.val + 1, Nat.succ_pos _⟩
    have hnk : nm ≤ k := Nat.succ_le_of_lt n.isLt
    rw [← integral_add (HkU.integrable_weakDeriv_mul f h nm hnk s)
                       (HkU.integrable_weakDeriv_mul g h nm hnk s)]
    apply integral_congr_ae
    filter_upwards [WkpU.weakDeriv_add f g nm hnk s] with x hx
    rw [hx]; ring

/-- The Hᵏ inner product is ℝ-linear in the first argument. -/
lemma HkU.innerFormula_smul_left {d : ℕ+} {k : ℕ} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f g : HkU d k U hU) (r : ℝ) :
    HkU.innerFormula (r • f) g = (starRingEnd ℝ) r * HkU.innerFormula f g := by
  simp only [RCLike.conj_to_real, HkU.innerFormula, mul_add]
  congr 1
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [HkU.coeFn_smul r f] with x hx
    rw [hx, smul_eq_mul]; ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    set nm : ℕ+ := ⟨n.val + 1, Nat.succ_pos _⟩
    have hnk : nm ≤ k := Nat.succ_le_of_lt n.isLt
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [WkpU.weakDeriv_smul r f nm hnk s] with x hx
    rw [hx, smul_eq_mul]; ring

/-- Inner product on `H^k(U) = W^{k,2}(U)`: `∫_U f g + ∑ ∫_U Dˢf · Dˢg`. -/
noncomputable instance instInnerProductSpaceHkU
    {d : ℕ+} {k : ℕ} {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    InnerProductSpace ℝ (HkU d k U hU) where
  inner := HkU.innerFormula
  norm_sq_eq_re_inner := HkU.innerFormula_norm_sq
  conj_inner_symm := HkU.innerFormula_conj_symm
  add_left := HkU.innerFormula_add_left
  smul_left := HkU.innerFormula_smul_left



-- Sec. 5.2.2
-- A subspace with zero trace: closure of smooth compactly supported functions in W^{k,p}.

/-- Generating set for `Wᵏᵖ₀(U)`: Sobolev functions agreeing a.e. with a smooth
compactly supported test function. `WkpU0` is its closure. -/
def WkpU0.baseSet (d : ℕ+) (k : ℕ) (p : ℝ≥0∞)
    (U : Set (Fin d → ℝ)) (hU : IsOpen U) [Fact (1 ≤ p)] : Set (WkpU d k p U hU) :=
  {f | ∃ phi ∈ Cc_inftyU d U, ⇑f =ᵐ[μU d U] phi}

/-- `0` lies in `closure (WkpU0.baseSet …)`. -/
lemma WkpU0.zero_mem' {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} [Fact (1 ≤ p)] :
    (0 : WkpU d k p U hU) ∈ closure (WkpU0.baseSet d k p U hU) :=
  subset_closure ⟨0, (Cc_inftyU d U).zero_mem, AEEqFun.coeFn_zero⟩

/-- `closure (WkpU0.baseSet …)` is closed under addition. -/
lemma WkpU0.add_mem' {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} [Fact (1 ≤ p)] {f g : WkpU d k p U hU}
    (hf : f ∈ closure (WkpU0.baseSet d k p U hU))
    (hg : g ∈ closure (WkpU0.baseSet d k p U hU)) :
    f + g ∈ closure (WkpU0.baseSet d k p U hU) := by
  -- mem_closure_iff_seq_limit converts membership to "there exists a sequence X_n → f+g"
  rw [mem_closure_iff_seq_limit] at hf hg ⊢
  obtain ⟨ψ, hψ_mem, hψ_lim⟩ := hf
  obtain ⟨ω, hω_mem, hω_lim⟩ := hg
  -- Candidate sequence: ψₙ + ωₙ. The W^{k,p}-convergence is just additivity of limits.
  refine ⟨fun n => ψ n + ω n, ?_, hψ_lim.add hω_lim⟩
  intro n
  obtain ⟨phi_psi, hψ_in, hψ_ae⟩ := hψ_mem n
  obtain ⟨phi_omega, hω_in, hω_ae⟩ := hω_mem n
  -- The sum of test functions is a test function (Cc_inftyU is a submodule).
  refine ⟨phi_psi + phi_omega, (Cc_inftyU d U).add_mem hψ_in hω_in, ?_⟩
  filter_upwards [HkU.coeFn_add (ψ n) (ω n), hψ_ae, hω_ae]
    with x hsum hψx hωx
  simp only [Pi.add_apply, ← hψx, ← hωx]; exact hsum

/-- `closure (WkpU0.baseSet …)` is closed under scalar multiplication. -/
lemma WkpU0.smul_mem' {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} [Fact (1 ≤ p)] (c : ℝ) {f : WkpU d k p U hU}
    (hf : f ∈ closure (WkpU0.baseSet d k p U hU)) :
    c • f ∈ closure (WkpU0.baseSet d k p U hU) := by
  rw [mem_closure_iff_seq_limit] at hf ⊢
  obtain ⟨ψ, hψ_mem, hψ_lim⟩ := hf
  refine ⟨fun n => c • ψ n, ?_, hψ_lim.const_smul c⟩
  intro n
  obtain ⟨phi_psi, hψ_in, hψ_ae⟩ := hψ_mem n
  refine ⟨c • phi_psi, (Cc_inftyU d U).smul_mem c hψ_in, ?_⟩
  filter_upwards [HkU.coeFn_smul c (ψ n), hψ_ae]
    with x hsmul hψx
  simp only [Pi.smul_apply, ← hψx]; exact hsmul

/-- The closed Sobolev subspace generated by compactly supported smooth test functions in `U`. -/
noncomputable def WkpU0 (d : ℕ+) (k : ℕ) (p : ℝ≥0∞)
    (U : Set (Fin d → ℝ)) (hU : IsOpen U) [Fact (1 ≤ p)] :
    Submodule ℝ (WkpU d k p U hU) where
  carrier := closure (WkpU0.baseSet d k p U hU)
  zero_mem' := WkpU0.zero_mem'
  add_mem' := WkpU0.add_mem'
  smul_mem' := WkpU0.smul_mem'

-- The Hilbert version H^k_0(U) on an open set U.
/-- The homogeneous Dirichlet Sobolev space of order `k` at exponent two. -/
noncomputable def HkU0 (d : ℕ+) (k : ℕ) (U : Set (Fin d → ℝ)) (hU : IsOpen U) :=
  WkpU0 d k 2 U hU

/-- [tbnode: ref:7a091274d733c53f7ec06d85] `Hᵏ₀(U)`, the closure of `C_c^∞(U)` in `Hᵏ(U)`, is
complete (a closed subspace of the complete `Hᵏ(U)`), hence a Hilbert space.
Reference: `instCompleteHKU0` (`PDE/FunctionSpaces/SobolevSpace/HkSpaces.lean`). -/
instance instCompleteHKU0 {d : ℕ+} {k : ℕ} {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    CompleteSpace (HkU0 d k U hU) :=
    isClosed_closure.completeSpace_coe


/-- The continuous real dual of the homogeneous Dirichlet Sobolev space. -/
noncomputable abbrev HkU0_dual
    (d : ℕ+) (k : ℕ) (U : Set (Fin d → ℝ)) (hU : IsOpen U) :=
    HkU0 d k U hU →L[ℝ] ℝ

-- The Riesz isomorphism (for converting functionals to representers and back)

/-- The Riesz isometry between the homogeneous Dirichlet Sobolev space and its continuous dual. -/
noncomputable def HkU0_riesz {d : ℕ+} {k : ℕ}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    HkU0 d k U hU ≃ₗᵢ⋆[ℝ] HkU0_dual d k U hU :=
  InnerProductSpace.toDual ℝ _

/-- [tbnode: ref:e12dc250376c1e9c5d78dc85] **`H¹₀(U)`**, the closure of `C_c^∞(U)` in
`H¹(U) = W^{1,2}(U)` (`= HkU0 d 1 U hU = WkpU0 d 1 2 U hU`): membership is, by definition,
membership in the closure of `WkpU0.baseSet d 1 2 U hU`; closedness is
`Library.Sobolev.WkpU0.isClosed`. -/
noncomputable abbrev H1U0 (d : ℕ+) (U : Set (Fin d → ℝ)) (hU : IsOpen U) :=
  HkU0 d 1 U hU

/-- [tbnode: ref:96ef040afe9ba545b8669bd2] **`H⁻¹(U) = (H¹₀(U))*`**: the dual space of continuous
linear functionals on `H¹₀(U)` (`U ⊆ ℝᵈ` open), with the operator norm; by definition (`rfl`)
`H1U0_dual d U hU = (H1U0 d U hU →L[ℝ] ℝ)`.
Reference: `H1U0_dual` (`PDE/FunctionSpaces/SobolevSpace/HkSpaces.lean`, lines 318–319). -/
noncomputable abbrev H1U0_dual (d : ℕ+) (U : Set (Fin d → ℝ)) (hU : IsOpen U) :=
  HkU0_dual d 1 U hU

-- Cache typeclass instances to avoid repeated deep Submodule propagation when
-- elaborating Bochner spaces below.
/-- `(1 : ℝ≥0∞)` is bounded above by `2`. -/
instance instFact : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- **The dimension is an admissible Sobolev exponent**: `1 ≤ d` in `ℝ≥0∞` for `d : ℕ+`, so that
`‖·‖` on `WkpU d k d U hU` (the critical space `W^{k,d}(U)`) elaborates without a local
`haveI`.
Reuse rationale: ambient gap — every statement about the norm of `W^{1,d}(U)` (critical Sobolev
embedding, its failure, Trudinger) needs this instance at statement level. -/
instance fact_one_le_natCast_pnat (d : ℕ+) : Fact ((1 : ℝ≥0∞) ≤ ((d : ℕ) : ℝ≥0∞)) :=
  ⟨by exact_mod_cast d.pos⟩

/-- The normed additive group structure on `H1U0 d U hU`. -/
noncomputable instance instNormedAddCommGroupH1U0 {d : ℕ+}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    NormedAddCommGroup (H1U0 d U hU) := inferInstance

/-- The normed vector space structure over `ℝ` on `H1U0 d U hU`. -/
noncomputable instance instNormedSpaceH1U0 {d : ℕ+}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    NormedSpace ℝ (H1U0 d U hU) := inferInstance

-- Cache typeclass instances on `H1U0_dual` analogous to those on `H1U0`, so
-- that downstream Bochner-space elaboration (`Lp (H1U0_dual ...) p μ`) does not
-- repeatedly chase the CLM instance chain through `HkU0 →L[ℝ] ℝ`.
/-- The normed additive group structure on `H1U0_dual d U hU`. -/
noncomputable instance instNormedAddCommGroupH1U0_dual {d : ℕ+}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    NormedAddCommGroup (H1U0_dual d U hU) := inferInstance

/-- The normed vector space structure over `ℝ` on `H1U0_dual d U hU`. -/
noncomputable instance instNormedSpaceH1U0_dual {d : ℕ+}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    NormedSpace ℝ (H1U0_dual d U hU) := inferInstance

/-- `H1U0_dual d U hU` is complete. -/
noncomputable instance instCompleteSpaceH1U0_dual {d : ℕ+}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    CompleteSpace (H1U0_dual d U hU) := inferInstance

set_option maxHeartbeats 4000000 in
/-- The dual `H⁻¹ = (H¹₀)'` is itself a Hilbert space: its inner product is transported from
`H¹₀` along the Riesz isometry `HkU0_riesz : H¹₀ ≃ₗᵢ⋆[ℝ] (H¹₀)'`. Because the Riesz map is an
isometry, the induced inner product is compatible with the *existing* operator norm on the dual
(no competing norm is introduced, unlike `InnerProductSpace.induced`). -/
noncomputable instance instInnerProductSpaceH1U0_dual {d : ℕ+}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    InnerProductSpace ℝ (H1U0_dual d U hU) where
  inner f g := inner ℝ (HkU0_riesz.symm f) (HkU0_riesz.symm g)
  norm_sq_eq_re_inner f := by
    rw [← HkU0_riesz.symm.norm_map f]
    exact norm_sq_eq_re_inner (HkU0_riesz.symm f)
  conj_inner_symm f g := inner_conj_symm (HkU0_riesz.symm f) (HkU0_riesz.symm g)
  add_left f g h := by
    show inner ℝ (HkU0_riesz.symm (f + g)) (HkU0_riesz.symm h)
        = inner ℝ (HkU0_riesz.symm f) (HkU0_riesz.symm h)
          + inner ℝ (HkU0_riesz.symm g) (HkU0_riesz.symm h)
    rw [map_add, inner_add_left]
  smul_left f g r := by
    show inner ℝ (HkU0_riesz.symm (r • f)) (HkU0_riesz.symm g)
        = (starRingEnd ℝ) r * inner ℝ (HkU0_riesz.symm f) (HkU0_riesz.symm g)
    rw [map_smulₛₗ, inner_smul_left]
    simp [starRingEnd_apply, star_trivial]

/-- `(2 : ℝ≥0∞)` is finite. -/
instance instFactENNReal : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-- The L two norm of the underlying L two representative of a Sobolev function is bounded
above by its Sobolev norm. Specialisation of the workhorse W k p norm comparison lemma to
the H one zero subspace, using that the submodule norm agrees with the ambient norm. -/
lemma H1U0.l2_norm_le_norm {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : H1U0 d U hU) :
    ‖WkpU.toLp u.val‖ ≤ ‖u‖ :=
  WkpU.norm_toLp_le u.val

/-- Unbundled L two to H minus one inclusion. Sends an L two function to the H minus one
functional that pairs a test vector against it via the L two inner product, after
projecting the test vector to its L two representative. Continuity comes from Cauchy
Schwarz combined with the L two norm bound on H one zero. -/
noncomputable def L2ToHinv {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) : H1U0_dual d U hU :=
  LinearMap.mkContinuous
    { toFun     := fun v => inner ℝ f (WkpU.toLp v.val)
      map_add'  := fun v₁ v₂ => by
        simp only [Submodule.coe_add, WkpU.toLp_add, inner_add_right]
      map_smul' := fun c v => by
        simp only [Submodule.coe_smul, WkpU.toLp_smul, inner_smul_right, RingHom.id_apply,
          smul_eq_mul] }
    ‖f‖
    (fun v => by
      calc ‖inner ℝ f (WkpU.toLp v.val)‖
          ≤ ‖f‖ * ‖WkpU.toLp v.val‖ := norm_inner_le_norm _ _
        _ ≤ ‖f‖ * ‖v‖                := by
              gcongr; exact H1U0.l2_norm_le_norm v)

/-- The L two to H minus one inclusion bundled as a continuous linear map in the source,
with operator norm bounded by one. -/
noncomputable def L2ToHinvCLM {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    Lp ℝ 2 (μU d U) →L[ℝ] H1U0_dual d U hU :=
  LinearMap.mkContinuous
    { toFun     := L2ToHinv
      map_add'  := fun f₁ f₂ => by
        ext v
        show inner ℝ (f₁ + f₂) (WkpU.toLp v.val)
          = inner ℝ f₁ (WkpU.toLp v.val) + inner ℝ f₂ (WkpU.toLp v.val)
        exact inner_add_left _ _ _
      map_smul' := fun c f => by
        ext v
        show inner ℝ (c • f) (WkpU.toLp v.val) = c * inner ℝ f (WkpU.toLp v.val)
        exact real_inner_smul_left _ _ _ }
    1
    (fun f => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v => ?_
      show ‖inner ℝ f (WkpU.toLp v.val)‖ ≤ ‖f‖ * ‖v‖
      calc ‖inner ℝ f (WkpU.toLp v.val)‖
          ≤ ‖f‖ * ‖WkpU.toLp v.val‖ := norm_inner_le_norm _ _
        _ ≤ ‖f‖ * ‖v‖                := by
              gcongr; exact H1U0.l2_norm_le_norm v)

/-- Unbundled direct Gelfand triple inclusion of H one zero into its own dual via L two
pairing. Same underlying map as composing the L two embedding with the L two to H minus
one inclusion, but presented directly. -/
noncomputable def H1U0_to_Hinv
    {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : H1U0 d U hU) : H1U0_dual d U hU :=
  LinearMap.mkContinuous
    { toFun     := fun v => inner ℝ (WkpU.toLp u.val) (WkpU.toLp v.val)
      map_add'  := fun v₁ v₂ => by
        simp only [Submodule.coe_add, WkpU.toLp_add, inner_add_right]
      map_smul' := fun c v => by
        simp only [Submodule.coe_smul, WkpU.toLp_smul, inner_smul_right, RingHom.id_apply,
          smul_eq_mul] }
    (‖WkpU.toLp u.val‖)
    (fun v => by
      calc ‖inner ℝ (WkpU.toLp u.val) (WkpU.toLp v.val)‖
          ≤ ‖WkpU.toLp u.val‖ * ‖WkpU.toLp v.val‖ := norm_inner_le_norm _ _
        _ ≤ ‖WkpU.toLp u.val‖ * ‖v‖                := by
              gcongr; exact H1U0.l2_norm_le_norm v)

/-- The Gelfand triple inclusion of H one zero into its own dual bundled as a continuous
linear map, with operator norm bounded by one. -/
noncomputable def H1U0_inclusion_Hinv
    {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    H1U0 d U hU →L[ℝ] H1U0_dual d U hU :=
  LinearMap.mkContinuous
    { toFun     := H1U0_to_Hinv
      map_add'  := fun u v => by
        ext w
        show inner ℝ (WkpU.toLp (u + v).val) (WkpU.toLp w.val)
          = inner ℝ (WkpU.toLp u.val) (WkpU.toLp w.val)
            + inner ℝ (WkpU.toLp v.val) (WkpU.toLp w.val)
        rw [Submodule.coe_add, WkpU.toLp_add, inner_add_left]
      map_smul' := fun c u => by
        ext w
        show inner ℝ (WkpU.toLp (c • u).val) (WkpU.toLp w.val)
          = c * inner ℝ (WkpU.toLp u.val) (WkpU.toLp w.val)
        rw [Submodule.coe_smul, WkpU.toLp_smul, real_inner_smul_left] }
    1
    (fun u => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v => ?_
      show ‖inner ℝ (WkpU.toLp u.val) (WkpU.toLp v.val)‖ ≤ ‖u‖ * ‖v‖
      calc ‖inner ℝ (WkpU.toLp u.val) (WkpU.toLp v.val)‖
          ≤ ‖WkpU.toLp u.val‖ * ‖WkpU.toLp v.val‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * ‖v‖                              := by
              gcongr
              · exact H1U0.l2_norm_le_norm u
              · exact H1U0.l2_norm_le_norm v)

/-- Square-integrable time paths with values in the homogeneous Dirichlet energy space on `U`. -/
noncomputable abbrev L2TH10U (d : ℕ+) (U : Set (Fin d → ℝ)) (hU : IsOpen U) (T : ℝ) :=
  Lp (H1U0 d U hU) (2 : ℝ≥0∞) (volume.restrict (Set.Icc 0 T))

/-- Square-integrable time paths with values in the dual of the homogeneous Dirichlet energy
space. -/
noncomputable abbrev L2TH10U_dual (d : ℕ+) (U : Set (Fin d → ℝ)) (hU : IsOpen U) (T : ℝ) :=
  Lp (H1U0_dual d U hU) (2 : ℝ≥0∞) (volume.restrict (Set.Icc 0 T))

/-- Square-integrable time paths with values in spatial $L^2(U)$. -/
noncomputable abbrev L2TL2 (d : ℕ+) (U : Set (Fin d → ℝ)) (T : ℝ) :=
  Lp (Lp ℝ (2 : ℝ≥0∞) (μU d U)) (2 : ℝ≥0∞) (volume.restrict (Set.Icc 0 T))

/-- Second countability of the L two space over an open subset of euclidean space with the
restricted Lebesgue measure. Follows from mathlib's general lemma once we supply the chain
of instances that the underlying measurable space is countably generated and the measure
is sigma finite. -/
noncomputable instance instSecondCountableTopologyLp_ℝ_2_μU
    {d : ℕ+} (U : Set (Fin d → ℝ)) :
    SecondCountableTopology (Lp ℝ 2 (μU d U)) := by
  unfold μU
  haveI : SecondCountableTopology (Fin d → ℝ) := inferInstance
  haveI : BorelSpace (Fin d → ℝ) := Pi.borelSpace
  haveI : MeasurableSpace.CountablyGenerated (Fin d → ℝ) :=
    BorelSpace.countablyGenerated
  haveI : SFinite ((volume : Measure (Fin d → ℝ)).restrict U) := inferInstance
  exact inferInstance

/-- [tbnode: ref:a5f202c2ebfaf7e558653564] **`L²(U)` is separable**, for every `U ⊆ ℝᵈ`.
Reference: `instSeparableSpaceLp_ℝ_2_μU` (`PDE/FunctionSpaces/SobolevSpace/HkSpaces.lean`,
lines 548–551). -/
noncomputable instance instSeparableSpaceLp_ℝ_2_μU
    {d : ℕ+} (U : Set (Fin d → ℝ)) :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 (μU d U)) :=
  inferInstance

/- Planner strategy (iter 041, blueprint `thm:WkpU-second-countable`):
   1. Target codomain: `PiLp 2 (fun _ : (Σ n : Fin (k+1), Fin n.val → Fin d) =>
      Lp ℝ 2 (μU d U))` — the sigma type enumerates the multi-indices (n, s); any finite
      index type enumerating them works. Each factor is second countable by the in-file
      instance `instSecondCountableTopologyLp_ℝ_2_μU`, and a finite (PiLp) product of
      second-countable spaces is second countable: instance `PiLp.secondCountableTopology`
      [verified: Mathlib/Analysis/Normed/Lp/PiLp.lean:563]. PiLp is defeq to Pi
      topologically, so the plain `Pi` instance also applies
      (`PiLp.continuousLinearEquiv` / `WithLp.equiv` transfers if needed).
   2. The embedding: `Φ f := fun ⟨n, s⟩ => if h : n = 0 then WkpU.toLp f else
      WkpU.derivtoLp f ⟨n.val, _⟩ _ s` — the tuple of the L² class of f and all its weak
      derivatives (both projections exist in SobolevSpaces.lean: `WkpU.toLp`,
      `WkpU.derivtoLp`; mind the `ℕ+`/`Fin (k+1)` bookkeeping for the index).
   3. Key norm identity: `WkpU.eNorm k 2 f = (∑ n, ∑ s, derivELpNorm f n s ^ 2) ^ (1/2)`
      (definition, `p ≠ ⊤` branch) and `PiLp.norm_eq_sum` [verified: PiLp.lean:355 —
      `‖x‖ = (∑ i, ‖x i‖ ^ p.toReal) ^ (1/p.toReal)` for `0 < p.toReal`]. The Lp-factor
      norms are `Lp.norm_def` / `Lp.norm_toLp` = `(eLpNorm ...).toReal` of the
      representative — this matches `derivELpNorm` factor by factor (`toReal` commutes
      with the finite sum/rpow since every factor is finite, `WkpU.derivELpNorm_ne_top`).
      So `‖Φ f‖ = ‖f‖`.
   4. Φ is additive: `WkpU.toLp` additivity plus `WkpU.weakDeriv_add` (this file, :66) —
      weak derivatives are a.e.-linear, so the Lp classes add. Package Φ as an
      `AddMonoidHom` (or `→ₗ[ℝ]` with `WkpU.weakDeriv_smul`, :84); norm preservation then
      gives an isometry via `MonoidHomClass.isometry_of_norm` [verified:
      Mathlib/Analysis/Normed/Group/Uniform.lean:123, `to_additive` alias of
      `MonoidHomClass.isometry_iff_norm` — the additive version applies to
      `AddMonoidHomClass`].
   5. Finish: `Isometry.isEmbedding` [verified: Mathlib/Topology/MetricSpace/
      Isometry.lean:215] → `.isInducing` →
      `Topology.IsInducing.secondCountableTopology` [verified: Mathlib/Topology/
      Bases.lean:1148]. -/
/-- Component map of the Sobolev-to-PiLp embedding: the `⟨n, s⟩`-component is the `L²`
class of `f` itself for `n = 0` and of the weak derivative `Dˢf` for `n ≥ 1`. -/
noncomputable def WkpU.componentToLp {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (f : WkpU d k p U hU) :
    (Σ n : Fin (k + 1), Fin n.val → Fin d) → Lp ℝ p (μU d U)
  | ⟨⟨0, _⟩, _⟩ => WkpU.toLp f
  | ⟨⟨m + 1, hm⟩, s⟩ =>
      WkpU.derivtoLp f ⟨m + 1, Nat.succ_pos m⟩ (Nat.lt_succ_iff.mp hm) s

/-- The component map commutes with subtraction (componentwise `toLp_sub`/`derivToLp_sub`). -/
lemma WkpU.componentToLp_sub {d : ℕ+} {k : ℕ} {p : ℝ≥0∞}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} [Fact (1 ≤ p)] (f g : WkpU d k p U hU) :
    ∀ i : Σ n : Fin (k + 1), Fin n.val → Fin d,
      WkpU.componentToLp (f - g) i = WkpU.componentToLp f i - WkpU.componentToLp g i
  | ⟨⟨0, _⟩, _⟩ => WkpU.toLp_sub f g
  | ⟨⟨m + 1, hm⟩, s⟩ =>
      WkpU.derivToLp_sub f g ⟨m + 1, Nat.succ_pos m⟩ (Nat.lt_succ_iff.mp hm) s

/-- Each component's `L²` norm is the corresponding `derivELpNorm` contribution. -/
lemma WkpU.norm_componentToLp {d : ℕ+} {k : ℕ}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (f : WkpU d k 2 U hU) :
    ∀ i : Σ n : Fin (k + 1), Fin n.val → Fin d,
      ‖WkpU.componentToLp f i‖ = (WkpU.derivELpNorm f i.1.val i.2).toReal
  | ⟨⟨0, _⟩, s⟩ => by
      show ‖WkpU.toLp f‖ = (WkpU.derivELpNorm f 0 s).toReal
      rw [Lp.norm_def]
      congr 1
      simp only [WkpU.toLp]
      rw [eLpNorm_congr_ae (WkpU.memLp f).coeFn_toLp]
      rfl
  | ⟨⟨m + 1, hm⟩, s⟩ => by
      show ‖WkpU.derivtoLp f ⟨m + 1, Nat.succ_pos m⟩ (Nat.lt_succ_iff.mp hm) s‖
         = (WkpU.derivELpNorm f (m + 1) s).toReal
      rw [Lp.norm_def]
      congr 1
      simp only [WkpU.derivtoLp]
      rw [eLpNorm_congr_ae
            (WkpU.weakDeriv_memLp f ⟨m + 1, Nat.succ_pos m⟩ (Nat.lt_succ_iff.mp hm) s).coeFn_toLp]
      exact WkpU.eLpNorm_weakDeriv_eq f ⟨m + 1, Nat.succ_pos m⟩ (Nat.lt_succ_iff.mp hm) s

/-- The tuple map `f ↦ (Dˢf)ₛ` into the `ℓ²`-product of `L²` factors preserves the norm:
the `W^{k,2}` norm is by definition the `PiLp 2` norm of the tuple of `L²` norms. -/
lemma WkpU.norm_toPiLp_eq {d : ℕ+} {k : ℕ}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} (f : WkpU d k 2 U hU) :
    ‖(WithLp.toLp 2 (WkpU.componentToLp f) :
        PiLp 2 (fun _ : Σ n : Fin (k + 1), Fin n.val → Fin d => Lp ℝ 2 (μU d U)))‖ = ‖f‖ := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  show (∑ i : Σ n : Fin (k + 1), Fin n.val → Fin d,
        ‖WkpU.componentToLp f i‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)
      = WkpUNorm k 2 f
  have hne : ∀ (n : Fin (k + 1)) (s : Fin n.val → Fin d),
      WkpU.derivELpNorm f n.val s ^ ((2 : ℝ≥0∞).toReal) ≠ ⊤ := fun n s =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (WkpU.derivELpNorm_ne_top f n s)
  rw [show WkpUNorm k 2 f = (WkpU.eNorm k 2 f).toReal from rfl]
  simp only [WkpU.eNorm]
  rw [if_neg (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), ← ENNReal.toReal_rpow,
      ENNReal.toReal_sum (fun n _ => ENNReal.sum_ne_top.mpr fun s _ => hne n s),
      Finset.sum_congr rfl (fun n _ => ENNReal.toReal_sum fun s _ => hne n s)]
  simp only [WkpU.norm_componentToLp f, ENNReal.toReal_rpow]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]

/-- The Sobolev-to-PiLp embedding as an additive monoid homomorphism. -/
noncomputable def WkpU.toPiLpHom (d : ℕ+) (k : ℕ)
    (U : Set (Fin d → ℝ)) (hU : IsOpen U) :
    WkpU d k 2 U hU →+
      PiLp 2 (fun _ : Σ n : Fin (k + 1), Fin n.val → Fin d => Lp ℝ 2 (μU d U)) :=
  AddMonoidHom.ofMapSub
    (fun f => WithLp.toLp 2 (WkpU.componentToLp f))
    (fun f g => PiLp.ext fun i => WkpU.componentToLp_sub f g i)

/-- Second countability of the Sobolev space `W^{k,2}(U)`: it embeds isometrically into a
finite product of `L²(U, μU)` spaces via the tuple of a function together with all of its
weak derivatives, each factor is second countable, and second countability passes back
along the embedding. -/
theorem WkpU.secondCountableTopology {d : ℕ+} {k : ℕ}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    SecondCountableTopology (WkpU d k 2 U hU) := by
  -- The tuple map is a norm-preserving additive homomorphism, hence an isometry,
  -- hence a topological embedding into the second-countable PiLp product.
  have hiso : Isometry (WkpU.toPiLpHom d k U hU) :=
    AddMonoidHomClass.isometry_of_norm (WkpU.toPiLpHom d k U hU)
      (fun f => WkpU.norm_toPiLp_eq f)
  exact hiso.isEmbedding.secondCountableTopology

/-- [tbnode: ref:437cf1a484b6e852a08dafff] Separability of the H one zero space: `H¹₀(U)` is a closed subspace of `W^{1,2}(U)`,
which is second countable, and second countability is inherited by subtypes and implies
separability.
Reference: `instSeparableSpaceH1U0` (`PDE/FunctionSpaces/SobolevSpace/HkSpaces.lean`). -/
noncomputable instance instSeparableSpaceH1U0 {d : ℕ+}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    TopologicalSpace.SeparableSpace (H1U0 d U hU) := by
  haveI := WkpU.secondCountableTopology (d := d) (k := 1) (U := U) (hU := hU)
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- Separability of the H minus one dual transfers from H one zero via the Riesz
isomorphism, which is a linear isometric equivalence and in particular a continuous map
with dense range. Not a generic instance because duals of separable Banach spaces need not
be separable, but for Hilbert spaces it holds via Riesz. -/
noncomputable instance instSeparableSpaceH1U0_dual {d : ℕ+}
    {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    TopologicalSpace.SeparableSpace (H1U0_dual d U hU) :=
  (InnerProductSpace.toDual ℝ (H1U0 d U hU)).toContinuousLinearEquiv.surjective.denseRange.separableSpace
    (InnerProductSpace.toDual ℝ (H1U0 d U hU)).continuous
end

section
-- Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean` (selected declarations)
open MeasureTheory
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The `Lᵖ` class of the underlying function is a.e. the underlying function. -/
theorem WkpU.coeFn_toLp (f : WkpU d k p U hU) :
    (WkpU.toLp f : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] (f : (Fin d → ℝ) → ℝ) :=
  (WkpU.memLp f).coeFn_toLp

variable [Fact (1 ≤ p)]
end Sobolev
end

section
-- Adapted from reference `PDE/FunctionSpaces/SobolevSpace/H1U0Lattice.lean` (selected declarations)
open MeasureTheory ENNReal Filter Topology Set
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
variable {hU : IsOpen U} {p : ℝ≥0∞}
/-- Two elements of `W^{k,p}(U)` agreeing a.e. are equal. -/
theorem WkpU.ext_ae {k : ℕ} {f g : WkpU d k p U hU}
    (h : ⇑f =ᵐ[μU d U] ⇑g) : f = g :=
  Subtype.ext (Subtype.ext (AEEqFun.ext h))

/-- `W₀^{1,p}(U)` is closed in `W^{1,p}(U)`. -/
theorem WkpU0.isClosed [Fact (1 ≤ p)] :
    IsClosed ((WkpU0 d 1 p U hU : Submodule ℝ (WkpU d 1 p U hU)) : Set (WkpU d 1 p U hU)) :=
  isClosed_closure

end Sobolev
end

section
-- Adapted from reference `PDE/FunctionSpaces/SobolevSpace/GradientInterpolationH2.lean` (selected declarations)
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Lowering the order: `W^{k₂,p}(U) ⊆ W^{k₁,p}(U)` for `k₁ ≤ k₂`. -/
theorem WkpU.val_mem_of_order_le {k₁ k₂ : ℕ} {p : ℝ≥0∞} (h : k₁ ≤ k₂) (u : WkpU d k₂ p U hU) :
    u.val ∈ WkpU d k₁ p U hU :=
  ⟨u.property.1, fun n hn s => u.property.2 n (le_trans hn h) s⟩

end Sobolev
end

section
-- Adapted from reference `PDE/FunctionSpaces/SobolevSpace/LowerOrderInclusion.lean` (selected declarations)
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- `u ∈ W^{k₂,p}(U)` viewed as an element of `W^{k₁,p}(U)`, `k₁ ≤ k₂`. -/
noncomputable def WkpU.toLower {k₁ k₂ : ℕ} {p : ℝ≥0∞} (h : k₁ ≤ k₂) (u : WkpU d k₂ p U hU) :
    WkpU d k₁ p U hU :=
  ⟨u.val, WkpU.val_mem_of_order_le h u⟩

section toLower
variable {k₁ k₂ : ℕ} {p : ℝ≥0∞} (h : k₁ ≤ k₂)

/-- `WkpU.toLower h` preserves addition. -/
theorem WkpU.toLower_add (u v : WkpU d k₂ p U hU) :
    WkpU.toLower h (u + v) = WkpU.toLower h u + WkpU.toLower h v := rfl

/-- `WkpU.toLower h` preserves scalar multiplication. -/
theorem WkpU.toLower_smul (c : ℝ) (u : WkpU d k₂ p U hU) :
    WkpU.toLower h (c • u) = c • WkpU.toLower h u := rfl

/-- One-step version of `componentToLp_toLower`. -/
theorem WkpU.componentToLp_toLower_succ {k : ℕ} (u : WkpU d (k + 1) 2 U hU) (n : Fin (k + 1))
    (s : Fin n.val → Fin d) :
    WkpU.componentToLp (WkpU.toLower (Nat.le_succ k) u) ⟨n, s⟩ =
      WkpU.componentToLp u ⟨Fin.castSucc n, s⟩ := by
  rcases n with ⟨_ | m, hn⟩
  · rfl
  · rfl

end toLower
/-- The `W^{k,2}(U)` norm squared is the sum of the squared `L²` norms of all components. -/
theorem WkpU.norm_sq_eq_sum_components {k : ℕ} (u : WkpU d k 2 U hU) :
    ‖u‖ ^ 2 = ∑ x : Σ n : Fin (k + 1), Fin n.val → Fin d, ‖WkpU.componentToLp u x‖ ^ 2 := by
  rw [← WkpU.norm_toPiLp_eq u, PiLp.norm_sq_eq_of_L2]

/-- **Top-order splitting**: `‖u‖²_{W^{k+1,2}} = Σ_{|s|=k+1} ‖D^s u‖² + ‖u‖²_{W^{k,2}}`. -/
theorem WkpU.norm_sq_eq_top_add_toLower_sq {k : ℕ} (u : WkpU d (k + 1) 2 U hU) :
    ‖u‖ ^ 2 = (∑ s : Fin (k + 1) → Fin d,
        ‖WkpU.derivtoLp u ⟨k + 1, Nat.succ_pos k⟩ le_rfl s‖ ^ 2)
      + ‖WkpU.toLower (Nat.le_succ k) u‖ ^ 2 := by
  rw [WkpU.norm_sq_eq_sum_components, WkpU.norm_sq_eq_sum_components,
    ← Finset.univ_sigma_univ, Finset.sum_sigma, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Fin.sum_univ_castSucc, add_comm]
  congr 1
  all_goals first
    | rfl
    | (refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
       rw [WkpU.componentToLp_toLower_succ])

/-- The norm of `WkpU.toLower (Nat.le_succ k) u` is bounded above by the norm of `u`. -/
theorem WkpU.norm_toLower_le {k : ℕ} (u : WkpU d (k + 1) 2 U hU) :
    ‖WkpU.toLower (Nat.le_succ k) u‖ ≤ ‖u‖ := by
  obtain ⟨S, hS0, hu⟩ : ∃ S : ℝ, 0 ≤ S ∧ ‖u‖ ^ 2 = S + ‖WkpU.toLower (Nat.le_succ k) u‖ ^ 2 :=
    ⟨_, Finset.sum_nonneg fun _ _ => sq_nonneg _, WkpU.norm_sq_eq_top_add_toLower_sq u⟩
  have h2 : ‖WkpU.toLower (Nat.le_succ k) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by rw [hu]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- The inclusion `W^{k+1,2}(U) → W^{k,2}(U)` as a continuous linear map (norm `≤ 1`). -/
noncomputable def WkpU.toLowerCLM (k : ℕ) : WkpU d (k + 1) 2 U hU →L[ℝ] WkpU d k 2 U hU :=
  LinearMap.mkContinuous
    { toFun := WkpU.toLower (Nat.le_succ k)
      map_add' := WkpU.toLower_add _
      map_smul' := WkpU.toLower_smul _ } 1 (fun u => by
        rw [one_mul]; exact WkpU.norm_toLower_le u)

section derivElem
variable {k : ℕ} {p : ℝ≥0∞}
end derivElem
end Sobolev
end

section
-- Adapted from reference `PDE/FunctionSpaces/SobolevSpace/H2H10.lean` (selected declarations)
open MeasureTheory
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- `H²(U) ∩ H¹₀(U)`, as a submodule of `H²(U)`: the elements whose `H¹`-image lies in
`H¹₀(U)`. -/
noncomputable def H2H10 (d : ℕ+) (U : Set (Fin d → ℝ)) (hU : IsOpen U) :
    Submodule ℝ (HkU d 2 U hU) :=
  (H1U0 d U hU).comap (WkpU.toLowerCLM (hU := hU) 1 : HkU d 2 U hU →L[ℝ] HkU d 1 U hU).toLinearMap

/-- `H²(U) ∩ H¹₀(U)` is closed in `H²(U)`. -/
theorem isClosed_H2H10 : IsClosed ((H2H10 d U hU : Submodule ℝ (HkU d 2 U hU)) : Set (HkU d 2 U hU)) :=
  (WkpU0.isClosed (d := d) (U := U) (hU := hU) (p := 2)).preimage
    (WkpU.toLowerCLM (hU := hU) 1).continuous

/-- `H²(U) ∩ H¹₀(U)` is a Banach space (with the `H²` norm). -/
instance instCompleteSpaceH2H10 : CompleteSpace (H2H10 d U hU) :=
  isClosed_H2H10.completeSpace_coe

/-- The inclusion `H² ∩ H¹₀ → H¹`. -/
noncomputable def H2H10.toH1CLM : H2H10 d U hU →L[ℝ] HkU d 1 U hU :=
  (WkpU.toLowerCLM (hU := hU) 1).comp (H2H10 d U hU).subtypeL

/-- An element of `H² ∩ H¹₀`, viewed in `H¹₀(U)`. -/
noncomputable def H2H10.toH1U0 (w : H2H10 d U hU) : H1U0 d U hU :=
  ⟨WkpU.toLower (Nat.le_succ 1) w.val, w.property⟩

end Sobolev
end

section
-- Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityH2Lift.lean` (selected declarations)
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The inclusion `H² ∩ H¹₀ → H¹₀` as a continuous linear map. -/
noncomputable def H2H10.toH1U0CLM : H2H10 d U hU →L[ℝ] H1U0 d U hU :=
  (H2H10.toH1CLM (d := d) (U := U) (hU := hU)).codRestrict (H1U0 d U hU) fun w => w.property

/-- `H2H10.toH1U0CLM w` equals `H2H10.toH1U0 w`. -/
@[simp] theorem H2H10.toH1U0CLM_apply (w : H2H10 d U hU) :
    H2H10.toH1U0CLM w = H2H10.toH1U0 w := rfl

end Sobolev
namespace Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section Lift
variable (R : Lp ℝ 2 (μU d U) →L[ℝ] H1U0 d U hU)
  (hreg : ∀ h : Lp ℝ 2 (μU d U), ∃ w₂ : Sobolev.H2H10 d U hU, Sobolev.H2H10.toH1U0 w₂ = R h)
end Lift
end Parabolic.ImprovedRegularity
end

section
-- Adapted from reference `PDE/Methods/Galerkin/Basis/RellichKondrachov.lean` (selected declarations)
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- The inclusion `H¹₀(U) → L²(U)` as a continuous linear map. -/
noncomputable def H1U0.toL2CLM {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    H1U0 d U hU →L[ℝ] Lp ℝ 2 (μU d U) :=
  WkpU.toLpCLM.comp (Submodule.subtypeL (WkpU0 d 1 2 U hU))

/-- `H1U0.toL2CLM u` equals `WkpU.toLp u.val`. -/
@[simp] lemma H1U0.toL2CLM_apply {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : H1U0 d U hU) : H1U0.toL2CLM u = WkpU.toLp u.val := rfl
end

section
-- Adapted from reference `PDE/Methods/Galerkin/Parabolic/ParabolicOperator.lean` (selected declarations)
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- A representative of the weak partial derivative in direction `i` of a Dirichlet energy-space
function. -/
noncomputable def partialU (i : Fin d) (u : H1U0 d U hU) : (Fin d → ℝ) → ℝ :=
  ((WkpU.weakDeriv u.val 1 (by norm_num) (fun _ => i)
      : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)




--bookkeeping coefficients, aij matrix of spatially dependent functions, bi vector, c single func

namespace ParabolicCoeffs
end ParabolicCoeffs
end

section
-- Adapted from reference `PDE/Equations/Elliptic/DirichletPrinciple.lean` (selected declarations)
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The `i`-th weak partial derivative of `u ∈ H¹(U)` as an `L²(U)` element. -/
noncomputable def gradComp (u : WkpU d 1 2 U hU) (i : Fin d) : Lp ℝ 2 (μU d U) :=
  WkpU.derivtoLp u 1 le_rfl (fun _ => i)

/-- The Dirichlet energy `∫_U |Du|² = Σᵢ ‖∂ᵢu‖²_{L²}`. -/
noncomputable def dirichletEnergy (u : WkpU d 1 2 U hU) : ℝ := ∑ i, ‖gradComp u i‖ ^ 2

/-- The Dirichlet form `a(u,w) = Σᵢ ⟪∂ᵢu, ∂ᵢw⟫_{L²} = ∫_U Du · Dw`. -/
noncomputable def dirichletForm (u w : WkpU d 1 2 U hU) : ℝ := ∑ i, ⟪gradComp u i, gradComp w i⟫_ℝ

/-- `gradComp (u + w) i` equals `gradComp u i + gradComp w i`. -/
theorem gradComp_add (u w : WkpU d 1 2 U hU) (i : Fin d) :
    gradComp (u + w) i = gradComp u i + gradComp w i := by
  simp only [gradComp, WkpU.derivtoLp]
  apply Lp.ext
  filter_upwards [
    (WkpU.weakDeriv_memLp (u + w) 1 le_rfl (fun _ => i)).coeFn_toLp,
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).coeFn_toLp,
    (WkpU.weakDeriv_memLp w 1 le_rfl (fun _ => i)).coeFn_toLp,
    Lp.coeFn_add ((WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).toLp _)
                  ((WkpU.weakDeriv_memLp w 1 le_rfl (fun _ => i)).toLp _),
    WkpU.weakDeriv_add u w 1 le_rfl (fun _ => i)] with x h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at *
  linarith

/-- `gradComp (c • u) i` equals `c • gradComp u i`. -/
theorem gradComp_smul (c : ℝ) (u : WkpU d 1 2 U hU) (i : Fin d) :
    gradComp (c • u) i = c • gradComp u i := by
  simp only [gradComp, WkpU.derivtoLp]
  apply Lp.ext
  filter_upwards [
    (WkpU.weakDeriv_memLp (c • u) 1 le_rfl (fun _ => i)).coeFn_toLp,
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).coeFn_toLp,
    Lp.coeFn_smul c ((WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).toLp _),
    WkpU.weakDeriv_smul c u 1 le_rfl (fun _ => i)] with x h1 h2 h3 h4
  simp only [h3, Pi.smul_apply, smul_eq_mul, h1, h4, h2]

/-- `dirichletForm` is symmetric in its last two arguments. -/
theorem dirichletForm_comm (u w : WkpU d 1 2 U hU) : dirichletForm u w = dirichletForm w u := by
  simp only [dirichletForm]
  congr 1; ext i; exact real_inner_comm _ _

/-- `dirichletForm u u` equals `dirichletEnergy u`. -/
theorem dirichletForm_self (u : WkpU d 1 2 U hU) : dirichletForm u u = dirichletEnergy u := by
  simp only [dirichletForm, dirichletEnergy]
  congr 1; ext i; exact real_inner_self_eq_norm_sq _

/-- `dirichletForm` preserves addition in the second argument. -/
theorem dirichletForm_add_right (u v w : WkpU d 1 2 U hU) :
    dirichletForm u (v + w) = dirichletForm u v + dirichletForm u w := by
  simp only [dirichletForm, gradComp_add, inner_add_right, Finset.sum_add_distrib]

/-- `dirichletForm u (c • w)` equals `c * dirichletForm u w`. -/
theorem dirichletForm_smul_right (u : WkpU d 1 2 U hU) (c : ℝ) (w : WkpU d 1 2 U hU) :
    dirichletForm u (c • w) = c * dirichletForm u w := by
  simp only [dirichletForm, gradComp_smul, real_inner_smul_right, Finset.mul_sum]

/-- `dirichletEnergy u` is nonnegative. -/
theorem dirichletEnergy_nonneg (u : WkpU d 1 2 U hU) : 0 ≤ dirichletEnergy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end Elliptic
end

section
-- Adapted from reference `PDE/Methods/Galerkin/Parabolic/ParabolicFormProperties.lean` (selected declarations)
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- To LP -/
lemma norm_toLp_sq {d : ℕ+} {U : Set (Fin d → ℝ)} (φ : (Fin d → ℝ) → ℝ)
    (hφ : MemLp φ 2 (μU d U)) :
    ‖hφ.toLp φ‖ ^ 2 = ∫ x, φ x * φ x ∂(μU d U) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with x hx
  simp only [Real.inner_apply, hx]

/-- Here to split norm, can remove when wkp.tolp is fixed -/
lemma H1_norm_sq_split {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} (u : H1U0 d U hU) :
    ‖u‖ ^ 2 = ‖WkpU.toLp u.val‖ ^ 2
      + ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2 := by
  have hnorm : ‖u‖ ^ 2 = HkU.innerFormula u.val u.val := by
    have h := HkU.innerFormula_norm_sq u.val
    rwa [RCLike.re_to_real] at h
  rw [hnorm]
  simp only [HkU.innerFormula, Fin.sum_univ_one]
  congr 1
  · exact (norm_toLp_sq _ (WkpU.memLp u.val)).symm
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    exact (norm_toLp_sq _ (WkpU.weakDeriv_memLp u.val (1 : ℕ+) (le_refl 1) s)).symm

/-- Reindex a sum over `Fin 1 → Fin d` (the A2 derivative index) as a sum over `Fin d`. -/
lemma sum_funUnique_fin {d : ℕ+} {M : Type*} [AddCommMonoid M] (F : (Fin 1 → Fin d) → M) :
    ∑ s : Fin 1 → Fin d, F s = ∑ i : Fin d, F (fun _ => i) := by
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d))
  intro s
  congr 1
  funext k
  exact congrArg s (Subsingleton.elim k _)
end

section
-- Adapted from reference `PDE/Equations/Elliptic/PoissonWeakSolution.lean` (selected declarations)
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- `dirichletForm` preserves addition in the first argument. -/
theorem dirichletForm_add_left (u v w : WkpU d 1 2 U hU) :
    dirichletForm (u + v) w = dirichletForm u w + dirichletForm v w := by
  rw [dirichletForm_comm, dirichletForm_add_right, dirichletForm_comm w u, dirichletForm_comm w v]

/-- `dirichletForm (c • u) w` equals `c * dirichletForm u w`. -/
theorem dirichletForm_smul_left (c : ℝ) (u w : WkpU d 1 2 U hU) :
    dirichletForm (c • u) w = c * dirichletForm u w := by
  rw [dirichletForm_comm, dirichletForm_smul_right, dirichletForm_comm]

/-- `E(u) = Σₛ ‖∂ₛu‖²` over the first-order multi-indices `s : Fin 1 → Fin d` (the form of the
gradient norm used by the Poincaré inequality). -/
theorem dirichletEnergy_eq_sum_multiIndex (u : WkpU d 1 2 U hU) :
    dirichletEnergy u = ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u 1 le_rfl s‖ ^ 2 := by
  rw [sum_funUnique_fin (fun s => ‖WkpU.derivtoLp u 1 le_rfl s‖ ^ 2)]; rfl

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/MollificationCore.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
set_option maxHeartbeats 400000 in
/-- **The weak derivative of a smooth compactly supported class is classical**: if
`f =ᵐ φ ∈ Cc∞(U)` and `Df =ᵐ ∂ₛφ` then `Df` is the order-1 weak `s`-derivative of `f`.
-/
theorem isWeakMultiDerivU_one_of_Cc (hU : IsOpen U) {f Df : Lp_locU d 1 U}
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) (s : Fin 1 → Fin d)
    (hrep : ((f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ)
    (hDrep : ((Df : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => (iteratedFDeriv ℝ 1 φ x) (unitSeq s)) :
    IsWeakMultiDerivU U s f Df := by
  obtain ⟨hφcomp, hφsupp, hφsmooth⟩ := id hφ
  have hφc1 : ContDiff ℝ 1 φ := hφsmooth.of_le (by exact_mod_cast le_top)
  have hφcont : Continuous φ := hφsmooth.continuous
  have hφdiff : Differentiable ℝ φ := hφc1.differentiable (by norm_num)
  have hDφcont : Continuous fun x => fderiv ℝ φ x (unitSeq s 0) :=
    (ContinuousLinearMap.apply ℝ ℝ (unitSeq s 0)).continuous.comp
      (hφc1.continuous_fderiv (by norm_num))
  intro ψ hψ
  obtain ⟨hψcomp, hψsupp, hψsmooth⟩ := id hψ
  have hψc1 : ContDiff ℝ 1 ψ := hψsmooth.of_le (by exact_mod_cast le_top)
  have hψcont : Continuous ψ := hψsmooth.continuous
  have hψdiff : Differentiable ℝ ψ := hψc1.differentiable (by norm_num)
  have hDψcont : Continuous fun x => fderiv ℝ ψ x (unitSeq s 0) :=
    (ContinuousLinearMap.apply ℝ ℝ (unitSeq s 0)).continuous.comp
      (hψc1.continuous_fderiv (by norm_num))
  -- products against a compactly supported continuous factor are integrable
  have hmulint : ∀ a b : (Fin d → ℝ) → ℝ, Continuous a → Continuous b →
      HasCompactSupport b → Integrable (fun x => a x * b x) volume := by
    intro a b ha hb hbs
    refine (ha.mul hb).integrable_of_hasCompactSupport ?_
    refine IsCompact.of_isClosed_subset hbs (isClosed_tsupport _)
      (closure_minimal ?_ (isClosed_tsupport b))
    intro t ht
    have hb0 : b t ≠ 0 := by
      simp only [Function.mem_support] at ht
      intro h0
      exact ht (by rw [Pi.mul_apply, h0, mul_zero])
    exact subset_tsupport b hb0
  -- Mathlib's compact-support integration by parts over `volume`
  have hIBP : ∫ x, φ x * fderiv ℝ ψ x (unitSeq s 0) ∂volume
      = - ∫ x, fderiv ℝ φ x (unitSeq s 0) * ψ x ∂volume := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
    · exact hmulint _ _ hDφcont hψcont hψcomp
    · exact (hmulint _ _ hDψcont hφcont hφcomp).congr
        (Filter.Eventually.of_forall fun x => by dsimp only; ring)
    · exact hmulint _ _ hφcont hψcont hψcomp
    · exact fun x _ => hφdiff.differentiableAt
    · exact fun x _ => hψdiff.differentiableAt
  calc ∫ x, (f : (Fin d → ℝ) → ℝ) x • (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) ∂μU d U
      = ∫ x, φ x • (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) ∂μU d U := by
        refine integral_congr_ae (hrep.mono fun x hx => ?_)
        dsimp only
        rw [hx]
    _ = ∫ x, φ x • (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) ∂volume :=
        integral_muU_eq_volume_of_Cc hU hφ _
    _ = ∫ x, φ x * fderiv ℝ ψ x (unitSeq s 0) ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [iteratedFDeriv_one_apply, smul_eq_mul]
    _ = - ∫ x, fderiv ℝ φ x (unitSeq s 0) * ψ x ∂volume := hIBP
    _ = - ∫ x, ψ x • (iteratedFDeriv ℝ 1 φ x) (unitSeq s) ∂volume := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [iteratedFDeriv_one_apply, smul_eq_mul, mul_comm]
    _ = - ∫ x, ψ x • (iteratedFDeriv ℝ 1 φ x) (unitSeq s) ∂μU d U := by
        rw [← integral_muU_eq_volume_of_Cc hU hψ
          (fun x => (iteratedFDeriv ℝ 1 φ x) (unitSeq s))]
    _ = (-1 : ℝ)^1 • ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) x ∂μU d U := by
        rw [pow_one, neg_smul, one_smul]
        congr 1
        refine integral_congr_ae (hDrep.mono fun x hx => ?_)
        dsimp only
        rw [hx]

end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Basis/EllipticInverse.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- The `Lp_locU` class of a continuous compactly supported function.
-/
noncomputable def ccClass {U : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    (hgc : Continuous g) (hgs : HasCompactSupport g) : Lp_locU d 1 U :=
  ⟨AEEqFun.mk g hgc.aestronglyMeasurable, fun C _hC hCU =>
    (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_mk _ _))).mpr
      ((hgc.memLp_of_hasCompactSupport hgs).mono_measure Measure.restrict_le_self)⟩

/-- If `g` is continuous and `g` has compact support, then `(((ccClass (U := U) hgc hgs : Lp_locU
d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)` agrees with `g` almost everywhere with
respect to `μU d U`. -/
lemma ccClass_coe {U : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    (((ccClass (U := U) hgc hgs : Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
      (Fin d → ℝ) → ℝ) =ᵐ[μU d U] g := AEEqFun.coeFn_mk _ _

end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/LinftyPoincare.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Bounded sets lie in a slab `{|x₀| ≤ R}`.
-/
theorem exists_slab_of_isBounded (hb : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 ≤ R ∧ U ⊆ {x | |x 0| ≤ R} := by
  obtain ⟨r, hr, hUr⟩ := hb.subset_ball_lt 0 0
  exact ⟨r, hr.le, fun x hx => (Real.norm_eq_abs (x 0) ▸ norm_le_pi_norm x 0).trans
    (mem_ball_zero_iff.mp (hUr hx)).le⟩

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/PoincareInequalityL2.lean`
open MeasureTheory Set Filter Topology Function
open scoped ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Points outside `[-R, R]` have `|t| > R`.
-/
theorem lt_abs_of_notMem_Icc {R t : ℝ} (ht : t ∉ Icc (-R) R) : R < |t| := by
  rw [mem_Icc, not_and_or] at ht
  exact lt_abs.mpr (ht.elim (fun h => Or.inr (by linarith [not_le.mp h]))
    (fun h => Or.inl (not_le.mp h)))

/-- A continuous function on `ℝ` vanishing outside `[-R, R]` is integrable.
-/
theorem integrable_of_eq_zero_outside {h : ℝ → ℝ} (hc : Continuous h) {R : ℝ}
    (h0 : ∀ t, R < |t| → h t = 0) : Integrable h :=
  hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun t ht => h0 t (lt_abs_of_notMem_Icc ht))

/-- **Cauchy–Schwarz for interval integrals**: `(∫_a^b g)² ≤ (b − a) ∫_a^b g²`
(cf. `Poincare.sq_intervalIntegral_le`).
-/
theorem sq_intervalIntegral_le' {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun s => g s ^ 2) volume a b) :
    (∫ s in a..b, g s) ^ 2 ≤ (b - a) * ∫ s in a..b, g s ^ 2 := by
  by_cases h : a = b; · subst h; simp
  set I := ∫ s in a..b, g s; set I2 := ∫ s in a..b, g s ^ 2; set L := b - a
  have hL_pos : 0 < L := by linarith [lt_of_le_of_ne hab h]
  have expand : ∀ c, ∫ s in a..b, (g s - c) ^ 2 = I2 - 2 * c * I + c ^ 2 * L := by
    intro c
    have : ∫ s in a..b, (g s - c) ^ 2 = ∫ s in a..b, (g s ^ 2 - 2 * c * g s + c ^ 2) := by
      congr 1; ext s; ring
    rw [this, intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul]
    simp [intervalIntegral.integral_const, smul_eq_mul]; ring
  have key := intervalIntegral.integral_nonneg (μ := volume) hab (fun s _ => sq_nonneg (g s - I / L))
  rw [expand] at key
  nlinarith [sq_nonneg I,
    show L * (I2 - 2 * (I / L) * I + (I / L) ^ 2 * L) = L * I2 - I ^ 2 from by field_simp; ring]

/-- **One-dimensional Friedrichs inequality**: if `g` is differentiable with continuous derivative
`g'`, and both vanish outside `[-R, R]`, then `∫ g² ≤ (2R)² ∫ g'²`.
-/
theorem integral_sq_le_of_hasDerivAt_of_eq_zero_outside {g g' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') {R : ℝ} (hR : 0 ≤ R)
    (h0 : ∀ t, R < |t| → g t = 0) (h0' : ∀ t, R < |t| → g' t = 0) :
    ∫ t, g t ^ 2 ≤ (2 * R) ^ 2 * ∫ t, g' t ^ 2 := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  -- g(-R) = 0 by continuity
  have hg_neg_R : g (-R) = 0 := by
    have hclosed : IsClosed (g ⁻¹' {0}) := isClosed_singleton.preimage hgc
    suffices h : Iic (-R) ⊆ g ⁻¹' {0} from mem_singleton_iff.mp (h (mem_Iic.mpr le_rfl))
    rw [← closure_Iio]
    refine closure_minimal (fun t (ht : t < -R) =>
      mem_preimage.mpr (mem_singleton_iff.mpr (h0 t ?_))) hclosed
    have : t < 0 := lt_of_lt_of_le ht (neg_nonpos.mpr hR)
    rw [abs_of_neg this]; linarith
  set I := ∫ t in (-R)..R, g' t ^ 2 with hI
  have hRR : -R ≤ R := by linarith
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hRR (fun t _ => sq_nonneg _)
  -- pointwise bound on `[-R, R]`
  have hpt : ∀ t ∈ Icc (-R) R, g t ^ 2 ≤ 2 * R * I := by
    intro t ht
    have hint : IntervalIntegrable g' volume (-R) t := hg'.intervalIntegrable _ _
    have hftc : ∫ s in (-R)..t, g' s = g t - g (-R) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s) hint
    rw [hg_neg_R, sub_zero] at hftc
    rw [← hftc]
    have hnn : 0 ≤ ∫ s in (-R)..t, g' s ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith [ht.1]) (fun s _ => sq_nonneg _)
    calc (∫ s in (-R)..t, g' s) ^ 2
        ≤ (t - (-R)) * ∫ s in (-R)..t, g' s ^ 2 :=
          sq_intervalIntegral_le' (by linarith [ht.1]) hint ((hg'.pow 2).intervalIntegrable _ _)
      _ ≤ 2 * R * I := by
          apply mul_le_mul (by linarith [ht.2]) _ hnn (by linarith)
          exact intervalIntegral.integral_mono_interval le_rfl (by linarith [ht.1]) ht.2
            (ae_of_all _ fun s => sq_nonneg _) ((hg'.pow 2).intervalIntegrable _ _)
  -- reduce both sides to `[-R, R]`
  have hsupp : ∀ t, t ∉ Icc (-R) R → g t ^ 2 = 0 := fun t ht => by
    rw [h0 t (lt_abs_of_notMem_Icc ht), zero_pow two_ne_zero]
  have hsupp' : ∀ t, t ∉ Icc (-R) R → g' t ^ 2 = 0 := fun t ht => by
    rw [h0' t (lt_abs_of_notMem_Icc ht), zero_pow two_ne_zero]
  have h1 : ∫ t, g t ^ 2 = ∫ t in Icc (-R) R, g t ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  have h2 : ∫ t, g' t ^ 2 = I := by
    rw [hI, intervalIntegral.integral_of_le hRR, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp').symm
  rw [h1, h2]
  calc ∫ t in Icc (-R) R, g t ^ 2
      ≤ ∫ t in Icc (-R) R, 2 * R * I :=
        setIntegral_mono_on ((hgc.pow 2).integrableOn_Icc) continuous_const.integrableOn_Icc
          measurableSet_Icc hpt
    _ = (R - (-R)) * (2 * R * I) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hRR, smul_eq_mul]
    _ = (2 * R) ^ 2 * I := by ring

/-- The map `t ↦ update x 0 t` has derivative `e₀ = Pi.single 0 1`.
-/
theorem hasDerivAt_update (x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x 0 s) (Pi.single (0 : Fin d) (1 : ℝ)) t := by
  rw [hasDerivAt_pi]
  intro i
  by_cases hi : i = 0
  · subst hi
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id t
  · simp only [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    exact hasDerivAt_const t (x i)

/-- Outside `tsupport φ`, the directional derivative `∂₀φ` vanishes.
-/
theorem fderiv_apply_eq_zero_of_notMem_tsupport {φ : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}
    (hy : y ∉ tsupport φ) : fderiv ℝ φ y (Pi.single 0 1) = 0 := by
  have h0 : fderiv ℝ φ y = 0 := by
    by_contra h; exact hy (support_fderiv_subset ℝ h)
  rw [h0]; rfl

/-- **Friedrichs along a line**: for `C¹` `φ` with `tsupport φ ⊆ {|x₀| ≤ R}` and any `x`,
`∫ φ(x + t e₀)² dt ≤ (2R)² ∫ (∂₀φ)(x + t e₀)² dt`.
-/
theorem integral_update_sq_le_of_tsupport_subset_slab {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {R : ℝ} (hR : 0 ≤ R) (hsupp : tsupport φ ⊆ {x | |x 0| ≤ R}) (x : Fin d → ℝ) :
    ∫ t, φ (update x 0 t) ^ 2
      ≤ (2 * R) ^ 2 * ∫ t, (fderiv ℝ φ (update x 0 t) (Pi.single 0 1)) ^ 2 := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hF : Continuous (fun t : ℝ => update x 0 t) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_update x t).continuousAt
  have hout : ∀ t, R < |t| → update x 0 t ∉ tsupport φ := fun t ht hmem => by
    have := hsupp hmem
    simp only [mem_setOf_eq, Function.update_self] at this
    exact not_le.mpr ht this
  apply integral_sq_le_of_hasDerivAt_of_eq_zero_outside
    (g' := fun t => fderiv ℝ φ (update x 0 t) (Pi.single 0 1)) _ _ hR
  · intro t ht; exact image_eq_zero_of_notMem_tsupport (hout t ht)
  · intro t ht; exact fderiv_apply_eq_zero_of_notMem_tsupport (hout t ht)
  · intro t
    exact (hdiff _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x t)
  · exact ((hφ.continuous_fderiv one_ne_zero).comp hF).clm_apply continuous_const

/-- **Fubini along coordinate `0`** (via `MeasureTheory.lmarginal`): if for every `x` the line
integrals satisfy `∫ F(x + t e₀) dt ≤ c ∫ G(x + t e₀) dt`, then `∫ F ≤ c ∫ G` on `ℝᵈ`.
-/
theorem lintegral_le_of_lintegral_update_le {F G : (Fin d → ℝ) → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) {c : ℝ≥0∞}
    (h : ∀ x, ∫⁻ t, F (update x 0 t) ≤ c * ∫⁻ t, G (update x 0 t)) :
    ∫⁻ x, F x ≤ c * ∫⁻ x, G x := by
  have hG' : Measurable (fun x => c * G x) := hG.const_mul c
  rw [← lintegral_const_mul c hG]
  have hu : (Finset.univ : Finset (Fin d)) = insert 0 (Finset.univ.erase 0) :=
    (Finset.insert_erase (Finset.mem_univ _)).symm
  have e1 : ∫⁻ x, F x = (∫⋯∫⁻_Finset.univ, F) 0 := lintegral_eq_lmarginal_univ 0
  have e2 : ∫⁻ x, c * G x = (∫⋯∫⁻_Finset.univ, fun x => c * G x) 0 := lintegral_eq_lmarginal_univ 0
  rw [e1, e2, hu, lmarginal_insert' _ hF (Finset.notMem_erase _ _),
    lmarginal_insert' _ hG' (Finset.notMem_erase _ _)]
  apply lmarginal_mono
  intro x
  simp only
  rw [lintegral_const_mul c (f := fun t => G (update x 0 t)) (hG.comp (measurable_update x))]
  exact h x

set_option maxHeartbeats 1000000 in
/-- **`L²` Friedrichs inequality for test functions in a slab**: if `φ ∈ C¹` has compact support
inside `{|x₀| ≤ R}`, then `∫ φ² ≤ (2R)² ∫ (∂₀φ)²`.
-/
theorem integral_sq_le_of_tsupport_subset_slab {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {R : ℝ} (hR : 0 ≤ R) (hsupp : tsupport φ ⊆ {x | |x 0| ≤ R}) :
    ∫ x, φ x ^ 2 ≤ (2 * R) ^ 2 * ∫ x, (fderiv ℝ φ x (Pi.single 0 1)) ^ 2 := by
  set Dφ : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ φ x (Pi.single 0 1) with hDφ
  have hφcont : Continuous φ := hφ.continuous
  have hDφcont : Continuous Dφ := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDφc : HasCompactSupport Dφ := hφc.fderiv_apply ℝ (Pi.single 0 1)
  -- integrability on `ℝᵈ`
  have hφ2 : Integrable (fun x => φ x ^ 2) :=
    (hφcont.pow 2).integrable_of_hasCompactSupport (hφc.comp_left (zero_pow two_ne_zero))
  have hDφ2 : Integrable (fun x => Dφ x ^ 2) :=
    (hDφcont.pow 2).integrable_of_hasCompactSupport (hDφc.comp_left (zero_pow two_ne_zero))
  -- integrability of the line slices
  have hout : ∀ x t, R < |t| → update x 0 t ∉ tsupport φ := fun x t ht hmem => by
    have := hsupp hmem
    simp only [mem_setOf_eq, Function.update_self] at this
    exact not_le.mpr ht this
  have hF : ∀ x : Fin d → ℝ, Continuous (fun t : ℝ => update x 0 t) := fun x =>
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_update x t).continuousAt
  have hslice : ∀ x, Integrable (fun t => φ (update x 0 t) ^ 2) := fun x =>
    integrable_of_eq_zero_outside ((hφcont.comp (hF x)).pow 2) (R := R) fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport (hout x t ht), zero_pow two_ne_zero]
  have hslice' : ∀ x, Integrable (fun t => Dφ (update x 0 t) ^ 2) := fun x =>
    integrable_of_eq_zero_outside ((hDφcont.comp (hF x)).pow 2) (R := R) fun t ht => by
      show fderiv ℝ φ (update x 0 t) (Pi.single 0 1) ^ 2 = 0
      rw [fderiv_apply_eq_zero_of_notMem_tsupport (hout x t ht), zero_pow two_ne_zero]
  -- pass to `lintegral`s of `ENNReal.ofReal`
  set F : (Fin d → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (φ x ^ 2) with hF_def
  set G : (Fin d → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (Dφ x ^ 2) with hG_def
  have hFm : Measurable F := (hφcont.pow 2).measurable.ennreal_ofReal
  have hGm : Measurable G := (hDφcont.pow 2).measurable.ennreal_ofReal
  have hF_int : ∫⁻ x, F x = ENNReal.ofReal (∫ x, φ x ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hφ2 (ae_of_all _ fun x => sq_nonneg _)).symm
  have hG_int : ∫⁻ x, G x = ENNReal.ofReal (∫ x, Dφ x ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hDφ2 (ae_of_all _ fun x => sq_nonneg _)).symm
  have key : ∫⁻ x, F x ≤ ENNReal.ofReal ((2 * R) ^ 2) * ∫⁻ x, G x := by
    apply lintegral_le_of_lintegral_update_le hFm hGm
    intro x
    have h1 : ∫⁻ t, F (update x 0 t) = ENNReal.ofReal (∫ t, φ (update x 0 t) ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal (hslice x) (ae_of_all _ fun t => sq_nonneg _)).symm
    have h2 : ∫⁻ t, G (update x 0 t) = ENNReal.ofReal (∫ t, Dφ (update x 0 t) ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal (hslice' x) (ae_of_all _ fun t => sq_nonneg _)).symm
    rw [h1, h2, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_update_sq_le_of_tsupport_subset_slab hφ hR hsupp x)
  rw [hF_int, hG_int, ← ENNReal.ofReal_mul (sq_nonneg _)] at key
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun x => sq_nonneg _))).mp key

/-- The first weak derivative of an element of `H¹(U)` with a `C_c^∞` representative `φ` is
`∂₀φ` a.e. on `U` (the `p = 2` analogue of `Sobolev.derivtoLp_ae_eq_of_repr`).
-/
theorem derivtoLp_ae_eq_of_repr_L2 {f : WkpU d 1 2 U hU} {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hrepr : ⇑f =ᵐ[μU d U] φ) :
    ((WkpU.derivtoLp f 1 le_rfl (fun _ => (0 : Fin d)) : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => fderiv ℝ φ x (Pi.single 0 1) := by
  set s : Fin 1 → Fin d := fun _ => 0
  have h1 : ((WkpU.derivtoLp f 1 le_rfl s : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv f 1 le_rfl s : (Fin d → ℝ) → ℝ) :=
    (WkpU.weakDeriv_memLp f 1 le_rfl s).coeFn_toLp
  have hDφ := FderivCcinfty s hφ
  set Dφ_class : Lp_locU d 1 U := ccClass (U := U) hDφ.2.2.continuous hDφ.1
  have hIs : IsWeakMultiDerivU U s f.val Dφ_class :=
    isWeakMultiDerivU_one_of_Cc hU hφ s hrepr (ccClass_coe hDφ.2.2.continuous hDφ.1)
  have h2 : (WkpU.weakDeriv f 1 le_rfl s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (Dφ_class : (Fin d → ℝ) → ℝ) :=
    WeakmultiderivU_unique hU s f.val (WkpU.hasWeakDeriv f 1 le_rfl s) Dφ_class hIs
  have h3 : (Dφ_class : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (fun x => fderiv ℝ φ x (Pi.single 0 1)) := by
    have := ccClass_coe (U := U) hDφ.2.2.continuous hDφ.1
    refine this.trans (ae_of_all _ fun y => ?_)
    show (iteratedFDeriv ℝ 1 φ y) (unitSeq s) = fderiv ℝ φ y (Pi.single 0 1)
    rw [iteratedFDeriv_one_apply]
    simp [unitSeq, s]
  exact h1.trans (h2.trans h3)

/-- The squared `L²(U)` norm of an `Lp` element with representative `ψ` supported in `U` is
`∫_{ℝᵈ} ψ²`.
-/
theorem norm_sq_eq_integral_of_ae_eq {g : Lp ℝ 2 (μU d U)} {ψ : (Fin d → ℝ) → ℝ}
    (hg : (g : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] ψ) (hψ : ∀ x, x ∉ U → ψ x = 0) :
    ‖g‖ ^ 2 = ∫ x, ψ x ^ 2 := by
  have hmem : MemLp ψ 2 (μU d U) := (memLp_congr_ae hg).mp (Lp.memLp g)
  rw [Lp.norm_def, eLpNorm_congr_ae hg]
  have h1 : (eLpNorm ψ 2 (μU d U)).toReal ^ 2 = ∫ x, ψ x * ψ x ∂(μU d U) := by
    rw [← eLpNorm_sq_toReal_mul ψ hmem, ← ENNReal.toReal_rpow, Real.rpow_two]
  rw [h1]
  have h2 : ∫ x, ψ x * ψ x ∂(μU d U) = ∫ x in U, ψ x ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x => (sq (ψ x)).symm)
  rw [h2]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [hψ x hx, zero_pow two_ne_zero]

set_option maxHeartbeats 400000 in
/-- **`L²` Poincaré for test-function representatives**: `‖f‖_{L²} ≤ 2R ‖∂₀f‖_{L²}` when
`U ⊆ {|x₀| ≤ R}`.
-/
theorem norm_toLp_le_of_baseSet_L2 {R : ℝ} (hR : 0 ≤ R) (hUR : U ⊆ {x | |x 0| ≤ R})
    {f : WkpU d 1 2 U hU} (hf : f ∈ WkpU0.baseSet d 1 2 U hU) :
    ‖WkpU.toLp f‖ ≤ 2 * R * ‖WkpU.derivtoLp f 1 le_rfl (fun _ => (0 : Fin d))‖ := by
  obtain ⟨φ, hφ, hrepr⟩ := hf
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (by exact_mod_cast le_top)
  have hφ_supp : ∀ x, x ∉ U → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.1 h))
  have hDφ_supp : ∀ x, x ∉ U → fderiv ℝ φ x (Pi.single 0 1) = 0 := fun x hx =>
    fderiv_apply_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.1 h))
  -- the two `L²` norms as integrals over `ℝᵈ`
  have hA : ‖WkpU.toLp f‖ ^ 2 = ∫ x, φ x ^ 2 :=
    norm_sq_eq_integral_of_ae_eq ((WkpU.memLp f).coeFn_toLp.trans hrepr) hφ_supp
  have hB : ‖WkpU.derivtoLp f 1 le_rfl (fun _ => (0 : Fin d))‖ ^ 2
      = ∫ x, (fderiv ℝ φ x (Pi.single 0 1)) ^ 2 :=
    norm_sq_eq_integral_of_ae_eq (derivtoLp_ae_eq_of_repr_L2 hφ hrepr) hDφ_supp
  have hmain := integral_sq_le_of_tsupport_subset_slab hφ_c1 hφ.1 hR (hφ.2.1.trans hUR)
  have hsq : ‖WkpU.toLp f‖ ^ 2
      ≤ (2 * R * ‖WkpU.derivtoLp f 1 le_rfl (fun _ => (0 : Fin d))‖) ^ 2 := by
    rw [mul_pow, hA, hB]; exact hmain
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) hR) (norm_nonneg _)) two_ne_zero).mp hsq

set_option maxHeartbeats 400000 in
/-- **`L²` Poincaré on `H¹₀(U)`**: `‖u‖_{L²} ≤ 2R ‖∂₀u‖_{L²}` for `U ⊆ {|x₀| ≤ R}`.
-/
theorem norm_toLp_le_of_mem_H1U0 {R : ℝ} (hR : 0 ≤ R) (hUR : U ⊆ {x | |x 0| ≤ R})
    {u : WkpU d 1 2 U hU} (hu : u ∈ H1U0 d U hU) :
    ‖WkpU.toLp u‖ ≤ 2 * R * ‖WkpU.derivtoLp u 1 le_rfl (fun _ => (0 : Fin d))‖ := by
  set s : Fin 1 → Fin d := fun _ => 0
  have h_cont_toLp : Continuous (fun v : WkpU d 1 2 U hU => WkpU.toLp v) := by
    rw [Metric.continuous_iff]; intro v ε hε
    exact ⟨ε, hε, fun w hw => by
      calc dist (WkpU.toLp w) (WkpU.toLp v)
          = ‖WkpU.toLp w - WkpU.toLp v‖ := dist_eq_norm _ _
        _ = ‖WkpU.toLp (w - v)‖ := by rw [← WkpU.toLp_sub]
        _ ≤ ‖w - v‖ := WkpU.norm_toLp_le _
        _ = dist w v := (dist_eq_norm _ _).symm
        _ < ε := hw⟩
  have h_cont_deriv : Continuous (fun v : WkpU d 1 2 U hU => WkpU.derivtoLp v 1 le_rfl s) := by
    have huc : UniformContinuous (fun f : WkpU d 1 2 U hU =>
        WkpU.derivtoLp f 1 le_rfl s) :=
      LipschitzWith.uniformContinuous (K := 1) fun f g => by
        rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
            dist_eq_norm, dist_eq_norm, ← WkpU.derivToLp_sub f g 1 le_rfl s]
        exact ENNReal.ofReal_le_ofReal (WkpU.norm_derivtoLp_le (f - g) 1 le_rfl s)
    exact huc.continuous
  exact closure_minimal (fun v hv => norm_toLp_le_of_baseSet_L2 hR hUR hv)
    (isClosed_le h_cont_toLp.norm (continuous_const.mul h_cont_deriv.norm)) hu

/-- [tbnode: ref:3108efebd0e5bfe8358b4f93] **`L²` Poincaré inequality on `H¹₀(U)`, `U` bounded**: there is `C_P ≥ 0` (namely `(2R)²` for
`U ⊆ {|x₀| ≤ R}`) with `‖u‖²_{L²(U)} ≤ C_P Σₛ ‖∂ₛu‖²_{L²(U)}` for all `u ∈ H¹₀(U)`, where the sum
runs over the first-order multi-indices `s : Fin 1 → Fin d` (this is `∫ |∇u|²`). This is the
hypothesis form used by `Elliptic.existsUnique_weakSolution`.
-/
theorem exists_poincare_const_sq (hb : Bornology.IsBounded U) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2 := by
  obtain ⟨R, hR, hUR⟩ := exists_slab_of_isBounded hb
  refine ⟨(2 * R) ^ 2, sq_nonneg _, fun u => ?_⟩
  have h1 := norm_toLp_le_of_mem_H1U0 hR hUR u.property
  set F : (Fin 1 → Fin d) → ℝ := fun s => ‖WkpU.derivtoLp u.val 1 (le_refl 1) s‖ ^ 2 with hF
  have h2 : F (fun _ => 0) ≤ ∑ s, F s :=
    Finset.single_le_sum (f := F) (fun s _ => by rw [hF]; exact sq_nonneg _) (Finset.mem_univ _)
  calc ‖WkpU.toLp u.val‖ ^ 2
      ≤ (2 * R * ‖WkpU.derivtoLp u.val 1 le_rfl (fun _ => (0 : Fin d))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (2 * R) ^ 2 * F (fun _ => 0) := by rw [mul_pow]; rfl
    _ ≤ (2 * R) ^ 2 * ∑ s, F s := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Basis/EllipticInverse.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- If `g` is continuous and `g` has compact support, then `(((ccClass (U := U) hgc hgs : Lp_locU
d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)` belongs to $L^{p}$ with respect to `μU d
U`. -/
lemma ccClass_memLp {U : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    (hgc : Continuous g) (hgs : HasCompactSupport g) {p : ℝ≥0∞} :
    MemLp (((ccClass (U := U) hgc hgs : Lp_locU d 1 U) :
      (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) p (μU d U) :=
  (memLp_congr_ae (ccClass_coe hgc hgs)).mpr
    ((hgc.memLp_of_hasCompactSupport hgs).mono_measure Measure.restrict_le_self)

/-- A test-function class lies in `W^{1,2}(U)` (weak derivative = classical, G3b-ibp).
-/
lemma ccClass_mem_WkpU {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    ccClass (U := U) hφ.2.2.continuous hφ.1 ∈ WkpU d 1 2 U hU := by
  refine ⟨ccClass_memLp hφ.2.2.continuous hφ.1, ?_⟩
  rintro ⟨nv, hpos⟩ hn s
  have h1 : nv = 1 := by
    have h2 : nv ≤ 1 := hn
    omega
  subst h1
  have hDCc := FderivCcinfty s hφ
  have hIs : IsWeakMultiDerivU U s (ccClass (U := U) hφ.2.2.continuous hφ.1)
      (ccClass (U := U) hDCc.2.2.continuous hDCc.1) :=
    isWeakMultiDerivU_one_of_Cc hU hφ s
      (ccClass_coe hφ.2.2.continuous hφ.1) (ccClass_coe hDCc.2.2.continuous hDCc.1)
  refine ⟨⟨ccClass (U := U) hDCc.2.2.continuous hDCc.1, hIs⟩, ?_⟩
  have huniq := WeakmultiderivU_unique hU s (ccClass (U := U) hφ.2.2.continuous hφ.1)
    ⟨ccClass (U := U) hDCc.2.2.continuous hDCc.1, hIs⟩
    (ccClass (U := U) hDCc.2.2.continuous hDCc.1) hIs
  exact (memLp_congr_ae huniq).mpr (ccClass_memLp hDCc.2.2.continuous hDCc.1)

/-- A test function as an `H¹₀(U)` element.
-/
noncomputable def Cc_inftyU.toH1U0 {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) : H1U0 d U hU :=
  ⟨⟨ccClass (U := U) hφ.2.2.continuous hφ.1, ccClass_mem_WkpU hφ⟩,
    subset_closure ⟨φ, hφ, AEEqFun.coeFn_mk _ _⟩⟩

end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/MollificationCore.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- Zero-extension to `ℝᵈ` of (the canonical representative of) an a.e. class on `U`.
-/
noncomputable def extZ (U : Set (Fin d → ℝ)) (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
    (Fin d → ℝ) → ℝ :=
  U.indicator f

/-- The zero-extension of a globally-`Lᵖ` function on `U` is locally integrable on all of
`ℝᵈ` (via Hölder on each compact; this can fail for merely locally-`Lᵖ` functions).
-/
lemma extZ_locallyIntegrable (hU : IsOpen U) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : (Fin d → ℝ) →ₘ[μU d U] ℝ} (hf : MemLp f p (μU d U)) :
    LocallyIntegrable (extZ U f) volume := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  rw [IntegrableOn, extZ, integrable_indicator_iff hU.measurableSet, IntegrableOn,
    Measure.restrict_restrict hU.measurableSet]
  haveI : IsFiniteMeasure (volume.restrict (U ∩ K)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) hK.measure_lt_top
  exact (hf.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)).integrable
    Fact.out

/-- Mollification of an a.e. class on `U`: convolution of its zero-extension with the
normalized bump `φ.normed volume`.
-/
noncomputable def mollify (φ : ContDiffBump (0 : Fin d → ℝ)) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ :=
  (extZ U f) ⋆ φ.normed volume

/-- The mollification of a (globally) `Lᵖ` function is smooth on all of `ℝᵈ`.
-/
lemma mollify_contDiff (φ : ContDiffBump (0 : Fin d → ℝ)) (hU : IsOpen U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : (Fin d → ℝ) →ₘ[μU d U] ℝ}
    (hf : MemLp f p (μU d U)) {n : ℕ∞} :
    ContDiff ℝ n (mollify φ U f) :=
  HasCompactSupport.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    φ.hasCompactSupport_normed (extZ_locallyIntegrable hU hf) φ.contDiff_normed

set_option maxHeartbeats 1000000 in
/-- **Minkowski's integral inequality for a probability kernel** (unconditional, `ℝ≥0∞`
level): if `∫ w = 1` then `∫ (∫ F t · w(x−t) dt)^p dx ≤ ∫ F^p`.  Sum-form Hölder against the
probability weight (Jensen), then Tonelli and translation invariance of `volume`.
-/
theorem lintegral_convolution_pow_le {w F : (Fin d → ℝ) → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hw : Measurable w) (hF : Measurable F) (hw1 : (∫⁻ y, w y) = 1) :
    (∫⁻ x, (∫⁻ t, F t * w (x - t)) ^ p) ≤ ∫⁻ x, F x ^ p := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le one_pos hp
  -- translation/reflection invariance of the kernel mass
  have hshift₁ : ∀ t₀ : Fin d → ℝ, (∫⁻ x, w (x - t₀)) = 1 := by
    intro t₀
    have hmp : MeasurePreserving (fun x : Fin d → ℝ => x + -t₀) volume volume :=
      ⟨measurable_add_const _, map_add_right_eq_self volume _⟩
    calc (∫⁻ x, w (x - t₀)) = ∫⁻ x, w (x + -t₀) := by
          refine lintegral_congr fun x => ?_
          rw [sub_eq_add_neg]
      _ = ∫⁻ y, w y := hmp.lintegral_comp hw
      _ = 1 := hw1
  have hshift₂ : ∀ x₀ : Fin d → ℝ, (∫⁻ t, w (x₀ - t)) = 1 := by
    intro x₀
    have hmpn : MeasurePreserving (fun t : Fin d → ℝ => -t) volume volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
    have hmpl : MeasurePreserving (fun t : Fin d → ℝ => x₀ + t) volume volume :=
      ⟨measurable_const_add _, map_add_left_eq_self volume _⟩
    have hcomp := (hmpl.comp hmpn).lintegral_comp hw
    calc (∫⁻ t, w (x₀ - t)) = ∫⁻ t, w (x₀ + -t) := by
          refine lintegral_congr fun t => ?_
          rw [sub_eq_add_neg]
      _ = ∫⁻ y, w y := hcomp
      _ = 1 := hw1
  -- Tonelli + invariance: ∫∫ G t · w(x−t) dt dx = ∫ G
  have hkey : ∀ {G : (Fin d → ℝ) → ℝ≥0∞}, Measurable G →
      (∫⁻ x, ∫⁻ t, G t * w (x - t)) = ∫⁻ t, G t := by
    intro G hG
    rw [lintegral_lintegral_swap
      (((hG.comp measurable_snd).mul
        (hw.comp (measurable_fst.sub measurable_snd))).aemeasurable)]
    calc (∫⁻ t, ∫⁻ x, G t * w (x - t))
        = ∫⁻ t, G t * ∫⁻ x, w (x - t) := by
          refine lintegral_congr fun t => ?_
          have hwt : Measurable fun x : Fin d → ℝ => w (x - t) :=
            hw.comp (measurable_id.sub measurable_const)
          rw [lintegral_const_mul _ hwt]
      _ = ∫⁻ t, G t := by
          refine lintegral_congr fun t => ?_
          rw [hshift₁ t, mul_one]
  -- pointwise Jensen via the sum-form Hölder inequality
  have hjensen : ∀ x : Fin d → ℝ,
      (∫⁻ t, F t * w (x - t)) ^ p ≤ ∫⁻ t, F t ^ p * w (x - t) := by
    intro x
    have hwx : Measurable fun t => w (x - t) := hw.comp (measurable_const.sub measurable_id)
    have hFp : Measurable fun t => F t ^ p :=
      (ENNReal.continuous_rpow_const.measurable).comp hF
    have hexp1 : (0 : ℝ) ≤ 1 / p := by positivity
    have hexp2 : (0 : ℝ) ≤ 1 - 1 / p := by
      have h1 : 1 / p ≤ 1 := by
        rw [div_le_one hp0]
        exact hp
      linarith
    have hHolder := ENNReal.lintegral_mul_norm_pow_le (μ := volume)
      ((hFp.mul hwx).aemeasurable) hwx.aemeasurable hexp1 hexp2 (by ring)
    simp only [Pi.mul_apply] at hHolder
    have hcollapse : (fun t => (F t ^ p * w (x - t)) ^ (1 / p) * w (x - t) ^ (1 - 1 / p))
        = fun t => F t * w (x - t) := by
      funext t
      rw [ENNReal.mul_rpow_of_nonneg _ _ hexp1, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ hexp1 hexp2,
        show 1 / p + (1 - 1 / p) = 1 from by ring, ENNReal.rpow_one]
    rw [hcollapse, hshift₂ x, ENNReal.one_rpow, mul_one] at hHolder
    have hpow := ENNReal.rpow_le_rpow hHolder (le_of_lt hp0)
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  calc (∫⁻ x, (∫⁻ t, F t * w (x - t)) ^ p)
      ≤ ∫⁻ x, ∫⁻ t, F t ^ p * w (x - t) := lintegral_mono hjensen
    _ = ∫⁻ t, F t ^ p := hkey ((ENNReal.continuous_rpow_const.measurable).comp hF)

/-- **Jensen's inequality for a probability measure** (`ℝ≥0∞` powers, via the sum-form
Hölder inequality): `(∫⁻ H ∂μ)^p ≤ ∫⁻ H^p ∂μ` for `1 ≤ p` and `μ univ = 1`.
-/
theorem lintegral_pow_le_of_probability {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ Set.univ = 1) {H : α → ℝ≥0∞} (hH : AEMeasurable H μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ a, H a ∂μ) ^ p ≤ ∫⁻ a, H a ^ p ∂μ := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le one_pos hp
  have hexp1 : (0 : ℝ) ≤ 1 / p := by positivity
  have hexp2 : (0 : ℝ) ≤ 1 - 1 / p := by
    have h1 : 1 / p ≤ 1 := by
      rw [div_le_one hp0]
      exact hp
    linarith
  have hHp : AEMeasurable (fun a => H a ^ p) μ :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hH
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun a => H a ^ p)
    (g := fun _ => (1 : ℝ≥0∞)) hHp aemeasurable_const hexp1 hexp2 (by ring)
  have hcollapse : (fun a => (H a ^ p) ^ (1 / p) * (1 : ℝ≥0∞) ^ (1 - 1 / p))
      = fun a => H a := by
    funext a
    rw [ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
  rw [hcollapse, lintegral_const, hμ, mul_one, ENNReal.one_rpow, mul_one] at h
  have hpow := ENNReal.rpow_le_rpow h (le_of_lt hp0)
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow

/-- Unit `ℝ≥0∞`-mass of the normalized bump.
-/
lemma lintegral_enorm_normed (φb : ContDiffBump (0 : Fin d → ℝ)) :
    (∫⁻ y, ‖φb.normed volume y‖ₑ) = 1 := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (φb.integrable_normed (μ := volume))
    (Eventually.of_forall φb.nonneg_normed)
  rw [φb.integral_normed, ENNReal.ofReal_one] at h1
  calc (∫⁻ y, ‖φb.normed volume y‖ₑ)
      = ∫⁻ y, ENNReal.ofReal (φb.normed volume y) :=
        lintegral_congr fun y => Real.enorm_of_nonneg (φb.nonneg_normed y)
    _ = 1 := h1.symm

/-- The shifted bump kernel is integrable.
-/
lemma integrable_normed_shift (φb : ContDiffBump (0 : Fin d → ℝ)) (x : Fin d → ℝ) :
    Integrable (fun t => φb.normed volume (x - t)) volume :=
  (integrable_comp_sub_left (φb.normed volume) x).mpr (φb.integrable_normed (μ := volume))

/-- The shifted bump kernel integrates to `1` (Bochner).
-/
lemma integral_normed_shift (φb : ContDiffBump (0 : Fin d → ℝ)) (x : Fin d → ℝ) :
    (∫ t, φb.normed volume (x - t)) = 1 :=
  (integral_sub_left_eq_self (φb.normed volume) volume x).trans
    (φb.integral_normed (μ := volume))

/-- The mollification is the `μU`-integral of the class against the shifted kernel (the
zero extension collapses the `volume`-integral onto `U`).
-/
lemma mollify_eq_integral_muU (φb : ContDiffBump (0 : Fin d → ℝ)) (hU : IsOpen U)
    (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) (x : Fin d → ℝ) :
    mollify φb U f x
      = ∫ t, (f : (Fin d → ℝ) → ℝ) t • φb.normed volume (x - t) ∂μU d U := by
  rw [mollify, convolution_def]
  have heq : (fun t => ContinuousLinearMap.lsmul ℝ ℝ (extZ U f t) (φb.normed volume (x - t)))
      = U.indicator fun t => (f : (Fin d → ℝ) → ℝ) t • φb.normed volume (x - t) := by
    funext t
    by_cases ht : t ∈ U
    · simp [extZ, Set.indicator_of_mem ht]
    · simp [extZ, Set.indicator_of_notMem ht]
  rw [heq, integral_indicator hU.measurableSet]
  rfl

end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Basis/RellichKondrachov.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/WeakConvergenceHilbert.lean`
open Filter Topology
open scoped InnerProductSpace
namespace WeakConv
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]
/-- [tbnode: ref:a8c2044a0959a03a6b63fee6] **Bounded linear operators are weakly sequentially
continuous**: if `uₙ ⇀ u₀` weakly in the real normed space `X` (`ℓ(uₙ) → ℓ(u₀)` for every
`ℓ ∈ X*`) and `A : X →L[ℝ] Y`, then `A uₙ ⇀ A u₀` weakly in `Y`.
Reference: `WeakConv.WeakTendsto.map`
(`PDE/Background/FunctionalAnalysis/WeakConvergenceHilbert.lean`, lines 30–32). -/
theorem WeakTendsto.map {u : ℕ → X} {u₀ : X} (h : WeakTendsto u u₀) (A : X →L[ℝ] Y) :
    WeakTendsto (fun n => A (u n)) (A u₀) :=
  fun ℓ => h (ℓ.comp A)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace H] in
/-- Weak convergence tested against inner products.
-/
theorem WeakTendsto.tendsto_inner {u : ℕ → H} {u₀ : H} (h : WeakTendsto u u₀) (ψ : H) :
    Tendsto (fun n => ⟪u n, ψ⟫_ℝ) atTop (𝓝 ⟪u₀, ψ⟫_ℝ) := by
  have h1 := h (innerSL ℝ ψ)
  simp only [innerSL_apply_apply] at h1
  simp_rw [← real_inner_comm ψ] at h1
  exact h1

section RCLike
variable {𝕜 : Type*} [RCLike 𝕜]
end RCLike
end WeakConv
end

section
-- [B4] `Lᵖ` membership of test functions; the `H¹(U)` norm splitting on `W^{1,2}(U)`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ+}

/-- [tbnode: ref:7d5a2663939fd721b6587035] Every test function `φ ∈ C_c^∞(U)` lies in `Lᵖ(U)` for
every `p ∈ [0, ∞]` (in particular every `φ ∈ C_c^∞(ℝᵈ)` lies in every `Lᵖ(ℝᵈ)`, `U = univ`).
Reference: `Sobolev.memLp_of_mem_Cc_inftyU` (`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`). -/
theorem Cc_inftyU.memLp {U : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U)
    (p : ℝ≥0∞) : MemLp φ p (μU d U) :=
  (hφ.2.2.continuous.memLp_of_hasCompactSupport hφ.1).restrict U


namespace Elliptic

/-- [tbnode: ref:287a454fda9473454fc9fecd] **`‖u‖²_{H¹(U)} = ‖u‖²_{L²(U)} + ∫_U |Du|²`** for every `u ∈ W^{1,2}(U)` (the Library has
this only on `H¹₀(U)`, `H1U0.norm_sq_eq_toLp_add_dirichletEnergy`).
Reuse rationale: the basic identity behind every energy estimate on `H¹(U)` without boundary
conditions (coercivity on `H¹(ℝᵈ)`, `H¹` bounds of cutoff products). -/
theorem norm_sq_eq_toLp_add_dirichletEnergy {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : WkpU d 1 2 U hU) : ‖u‖ ^ 2 = ‖WkpU.toLp u‖ ^ 2 + dirichletEnergy u := by
  have hnorm : ‖u‖ ^ 2 = HkU.innerFormula u u := by
    have h := HkU.innerFormula_norm_sq u
    rwa [RCLike.re_to_real] at h
  rw [hnorm, dirichletEnergy_eq_sum_multiIndex]
  simp only [HkU.innerFormula, Fin.sum_univ_one]
  congr 1
  · exact (norm_toLp_sq _ (WkpU.memLp u)).symm
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    exact (norm_toLp_sq _ (WkpU.weakDeriv_memLp u (1 : ℕ+) (le_refl 1) s)).symm

/-- `‖∂ᵢu‖_{L²(U)} ≤ ‖u‖_{H¹(U)}` for `u ∈ W^{1,2}(U)`.
Reuse rationale: the elementary bound making the Dirichlet form a bounded bilinear form on
`H¹(U)`. -/
theorem norm_gradComp_le {U : Set (Fin d → ℝ)} {hU : IsOpen U} (u : WkpU d 1 2 U hU)
    (i : Fin d) : ‖gradComp u i‖ ≤ ‖u‖ := by
  have h1 : ‖u‖ ^ 2 = ‖WkpU.toLp u‖ ^ 2 + dirichletEnergy u :=
    norm_sq_eq_toLp_add_dirichletEnergy u
  have h2 : ‖gradComp u i‖ ^ 2 ≤ dirichletEnergy u :=
    Finset.single_le_sum (f := fun j => ‖gradComp u j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 := sq_nonneg ‖WkpU.toLp u‖
  have h4 : ‖gradComp u i‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h4

end Elliptic
end

section
-- [B5] Cauchy–Schwarz for the Dirichlet form; the functionals of a weak formulation on `H¹(U)`;
-- coercivity of the Dirichlet form on a subspace with a Poincaré inequality
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- [tbnode: ref:bf947a9097466d9d666cdc32] **Cauchy–Schwarz for the Dirichlet form** on
`W^{1,2}(U)`, `U ⊆ ℝᵈ` open:
`(Σᵢ ⟪∂ᵢu, ∂ᵢv⟫_{L²})² ≤ (Σᵢ ‖∂ᵢu‖²_{L²}) (Σᵢ ‖∂ᵢv‖²_{L²})`, i.e.
`|∫_U Du · Dv| ≤ ‖Du‖_{L²} ‖Dv‖_{L²}` after taking square roots.
Reference: `Elliptic.sq_dirichletForm_le` (`PDE/Equations/Elliptic/PoissonWeakSolution.lean`).
[uses: Library.Elliptic.dirichletForm, Library.Elliptic.dirichletEnergy] -/
theorem sq_dirichletForm_le (u v : WkpU d 1 2 U hU) :
    dirichletForm u v ^ 2 ≤ dirichletEnergy u * dirichletEnergy v := by
  unfold dirichletForm dirichletEnergy
  have h1 : |∑ i, ⟪gradComp u i, gradComp v i⟫_ℝ| ≤ ∑ i, ‖gradComp u i‖ * ‖gradComp v i‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖gradComp u i‖)
    (fun i => ‖gradComp v i‖)
  have h3 : 0 ≤ ∑ i, ‖gradComp u i‖ * ‖gradComp v i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc (∑ i, ⟪gradComp u i, gradComp v i⟫_ℝ) ^ 2
      = |∑ i, ⟪gradComp u i, gradComp v i⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i, ‖gradComp u i‖ * ‖gradComp v i‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2

/-- [tbnode: ref:87e556bb03b4fd1a0a378ce5] **The gradient norm is dominated by the `H¹` norm**: for
`u ∈ H¹(U)`, `(∫_U |Du|²)^{1/2} = (Σᵢ ‖∂ᵢu‖²_{L²})^{1/2} ≤ ‖u‖_{H¹(U)}`.
Reference: `Elliptic.sqrt_dirichletEnergy_le` (`PDE/Equations/Elliptic/MixedBoundaryLaxMilgram.lean`).
[uses: Library.Elliptic.norm_sq_eq_toLp_add_dirichletEnergy] -/
theorem sqrt_dirichletEnergy_le (u : HkU d 1 U hU) : Real.sqrt (dirichletEnergy u) ≤ ‖u‖ := by
  have h := norm_sq_eq_toLp_add_dirichletEnergy u
  have h' : dirichletEnergy u ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖WkpU.toLp u‖]
  exact (Real.sqrt_le_sqrt h').trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- [tbnode: ref:ac47e7344ffc211de648b8b0] **The functional `v ↦ ∫_U Dv · Dφ`** on `H¹(U)`, for
fixed `φ ∈ H¹(U)`: bounded and linear, with operator norm at most `Σᵢ ‖∂ᵢφ‖_{L²}`.
Encoding: built from the Library's `dirichletForm` (left slot), bounded through
`Elliptic.norm_gradComp_le`; on `H¹₀(U)` use `(dirichletFormLeftCLM w.val).comp
(Submodule.subtypeL _)`.
Reference: `Elliptic.dirichletFormLeftCLM`
(`PDE/Equations/Elliptic/MixedDirichletNeumannTraceZeroEN.lean`). -/
noncomputable def dirichletFormLeftCLM (φ : WkpU d 1 2 U hU) : WkpU d 1 2 U hU →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => dirichletForm v φ
      map_add' := fun u v => dirichletForm_add_left u v φ
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact dirichletForm_smul_left c v φ }
    (∑ i, ‖gradComp φ i‖)
    (fun v => by
      show ‖dirichletForm v φ‖ ≤ (∑ i, ‖gradComp φ i‖) * ‖v‖
      rw [Real.norm_eq_abs, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      calc |⟪gradComp v i, gradComp φ i⟫_ℝ| ≤ ‖gradComp v i‖ * ‖gradComp φ i‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * ‖gradComp φ i‖ := mul_le_mul_of_nonneg_right (norm_gradComp_le v i) (norm_nonneg _)
        _ = ‖gradComp φ i‖ * ‖v‖ := mul_comm _ _)

/-- Defining equation of `dirichletFormLeftCLM`. -/
@[simp] theorem dirichletFormLeftCLM_apply (φ v : WkpU d 1 2 U hU) :
    dirichletFormLeftCLM φ v = dirichletForm v φ := rfl

/-- [tbnode: ref:b76e1be4ab3c4517e9c9837a] **The load functional** `ℓ_f(v) = ∫_U f v = ⟪f, v⟫_{L²(U)}`
of `f ∈ L²(U)`, a bounded linear functional on `H¹(U)` (the right-hand side of every weak
formulation without boundary conditions built into the space).
Encoding: `⟪f, ·⟫_{L²}` composed with the Library's `WkpU.toLpCLM`; on `H¹₀(U)` it restricts to the
Library's `L2ToHinvCLM f`.
Reference: `Elliptic.l2RHS` (`PDE/Equations/Elliptic/HelmholtzLaxMilgram.lean`). -/
noncomputable def l2RHS (f : Lp ℝ 2 (μU d U)) : HkU d 1 U hU →L[ℝ] ℝ :=
  (innerSL ℝ f).comp WkpU.toLpCLM

/-- Defining equation of `l2RHS`. -/
@[simp] theorem l2RHS_apply (f : Lp ℝ 2 (μU d U)) (v : HkU d 1 U hU) :
    l2RHS f v = ⟪f, WkpU.toLp v⟫_ℝ := rfl

end Elliptic
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {d : ℕ+}

end

section
open MeasureTheory Set Bornology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

/-- [tbnode: ref:c41992d64f78fc56a5eb355e] **Lowering the integrability exponent on a bounded
set**: if `U ⊆ ℝᵈ` is bounded and open and `q ≤ p` in `[0,∞]`, then
`W^{k,p}(U) ⊆ W^{k,q}(U)` as sets of `L¹_loc(U)` classes. The weak derivatives are those of the
same class, so `WkpU.weakDeriv ⟨f, mem_WkpU_of_le_exponent hb hqp hf⟩ n hn s` is
definitionally the weak derivative computed in `W^{k,p}(U)`.
Reference: `Sobolev.mem_WkpU_of_le_exponent`
(`PDE/FunctionSpaces/SobolevSpace/SobolevEmbeddingC0C1Domain.lean`).
[uses: Library.WkpU, Library.WkpU.weakDeriv_memLp] -/
theorem mem_WkpU_of_le_exponent {U : Set (Fin d → ℝ)} {hU : IsOpen U} (hb : IsBounded U)
    {k : ℕ} {p q : ℝ≥0∞} (hqp : q ≤ p) {f : Lp_locU d 1 U} (hf : f ∈ WkpU d k p U hU) :
    f ∈ WkpU d k q U hU := by
  haveI : IsFiniteMeasure (μU d U) :=
    ⟨by rw [μU, Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  refine ⟨hf.1.mono_exponent hqp, fun n hn s => ?_⟩
  obtain ⟨h, hm⟩ := hf.2 n hn s
  exact ⟨h, hm.mono_exponent hqp⟩

end Sobolev

end

section
open MeasureTheory

end

section

/-- [tbnode: ref:a3ab748b0b56d2de539e50c7] **`Hᵏ(U)` is separable**, for every `d`, `k` and open
`U ⊆ ℝᵈ` (the reference node is `H¹` of the half-plane `{x₁ > 0} ⊆ ℝ²`).
Reference: `ViscousTransport.separableSpace_H1`
(`PDE/Equations/Parabolic/ViscousTransportInviscidLimit.lean`, lines 41–43).
[uses: Library.WkpU.secondCountableTopology] -/
noncomputable instance instSeparableSpaceHkU {d : ℕ+} {k : ℕ} {U : Set (Fin d → ℝ)}
    {hU : IsOpen U} : TopologicalSpace.SeparableSpace (HkU d k U hU) := by
  haveI := WkpU.secondCountableTopology (d := d) (k := k) (U := U) (hU := hU)
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

end

section
open MeasureTheory
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

end Sobolev

end

section

variable {d : ℕ+}

end

section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end

section
/-! ## L3: `H¹₀(U)` inside `L²(U)`, Poincaré, Rellich, Cauchy–Schwarz, `H¹₀` with the gradient norm -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace H1U0

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end H1U0

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- [tbnode: ref:aef617efa9051c7ee3718446] **Poincaré inequality on `H¹₀(U)`** for bounded open
`U ⊆ ℝᵈ`: there is `C_P ≥ 0` with `‖v‖²_{L²(U)} ≤ C_P ∫_U |Dv|²` for all `v ∈ H¹₀(U)`.
Reference: `Elliptic.exists_poincare_dirichletEnergy`
(`PDE/Equations/Elliptic/SemilinearMonotoneExistence.lean`, via
`Sobolev.exists_poincare_const_sq`).  Proof plan: prove it for `C_c^∞(U)` (1D fundamental
theorem of calculus along `e₁` inside a slab containing `U`, Cauchy–Schwarz, Fubini), then pass to
the closure using continuity of `v ↦ ‖v‖_{L²}` and of `dirichletEnergy` on `H¹`.
[uses: Library.Elliptic.dirichletEnergy, Library.Elliptic.gradComp] -/
theorem exists_poincare_dirichletEnergy (hb : Bornology.IsBounded U) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ v : H1U0 d U hU, ‖WkpU.toLp v.val‖ ^ 2 ≤ Cp * dirichletEnergy v.val := by
  obtain ⟨Cp, hCp, hP⟩ := Sobolev.exists_poincare_const_sq (hU := hU) hb
  refine ⟨Cp, hCp, fun v => ?_⟩
  have := hP v
  rwa [← dirichletEnergy_eq_sum_multiIndex] at this

/-- `‖u‖²_{H¹} = ‖u‖²_{L²} + ∫_U |Du|²` for `u ∈ H¹₀(U)` (adapted, with proof, from reference
`Sobolev.H1U0.norm_sq_eq_toLp_add_dirichletEnergy`). -/
theorem H1U0.norm_sq_eq_toLp_add_dirichletEnergy (u : H1U0 d U hU) :
    ‖u‖ ^ 2 = ‖WkpU.toLp u.val‖ ^ 2 + dirichletEnergy u.val := by
  rw [H1_norm_sq_split u, dirichletEnergy_eq_sum_multiIndex]

/-- [tbnode: ref:8376b3cae533c3186f7c26ca] **Definiteness of the Dirichlet energy on `H¹₀(U)`**, `U` bounded (adapted, with proof, from
reference `Sobolev.H1U0.eq_zero_of_dirichletEnergy_eq_zero`).
[uses: Library.Elliptic.exists_poincare_dirichletEnergy, Library.Elliptic.H1U0.norm_sq_eq_toLp_add_dirichletEnergy] -/
theorem H1U0.eq_zero_of_dirichletEnergy_eq_zero (hb : Bornology.IsBounded U) {u : H1U0 d U hU}
    (hE : dirichletEnergy u.val = 0) : u = 0 := by
  obtain ⟨Cp, _, hP⟩ := exists_poincare_dirichletEnergy (hU := hU) hb
  have h1 := hP u
  rw [hE, mul_zero] at h1
  have h2 : ‖u‖ ^ 2 = 0 := by
    rw [H1U0.norm_sq_eq_toLp_add_dirichletEnergy, hE, add_zero]
    exact le_antisymm h1 (sq_nonneg _)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)

end Elliptic

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

/-- [tbnode: ref:570f2ce582d1a76f175427a0] **Cauchy–Schwarz in `L²(U)`**:
`|∫_U f g| ≤ ‖f‖_{L²(U)} ‖g‖_{L²(U)}` for `f, g ∈ L²(U)`.  Adapted, with proof, from reference
`integral_mul_le_L2` (`PDE/Methods/Galerkin/Parabolic/ParabolicFormProperties.lean`). -/
lemma integral_mul_le_L2 {d : ℕ+} {U : Set (Fin d → ℝ)} (f g : (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (μU d U)) (hg : MemLp g 2 (μU d U)) :
    |∫ x, f x * g x ∂(μU d U)| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have heq : ∫ x, f x * g x ∂(μU d U) = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [Real.inner_apply, hfx, hgx]
  rw [heq]
  exact abs_real_inner_le_norm _ _

end

section
-- Adapted from reference `PDE/FunctionSpaces/SobolevSpace/GelfandTripleGradientNorm.lean` (lines 74-212)
open MeasureTheory Filter Topology Elliptic
open scoped InnerProductSpace ENNReal
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- **`H¹₀(U)` with the gradient (Dirichlet) inner product** `(v, w) = ∫_U Dv · Dw`, i.e. the
norm `‖v‖_{H¹₀} = ‖Dv‖_{L²(U)}`; a type synonym of `H1U0 d U hU` for bounded `U`. -/
def H1U0Grad (d : ℕ+) (U : Set (Fin d → ℝ)) (hU : IsOpen U) (_hb : Bornology.IsBounded U) :
    Type :=
  H1U0 d U hU

namespace H1U0Grad

variable (hb : Bornology.IsBounded U)

/-- The additive commutative group structure on `H1U0Grad d U hU hb`. -/
noncomputable instance instAddCommGroupH1U0Grad : AddCommGroup (H1U0Grad d U hU hb) :=
  inferInstanceAs (AddCommGroup (H1U0 d U hU))

/-- The module structure over `ℝ` on `H1U0Grad d U hU hb`. -/
noncomputable instance instModuleH1U0Grad : Module ℝ (H1U0Grad d U hU hb) := inferInstanceAs (Module ℝ (H1U0 d U hU))

/-- The underlying element of `H¹₀(U)` (the identity map). -/
def toH1 {hb : Bornology.IsBounded U} (x : H1U0Grad d U hU hb) : H1U0 d U hU := x

/-- The inverse identity map `H¹₀(U) → H1U0Grad`. -/
def ofH1 (u : H1U0 d U hU) : H1U0Grad d U hU hb := u

variable {hb}

/-- `toH1` preserves addition. -/
theorem toH1_add (x y : H1U0Grad d U hU hb) : toH1 (x + y) = toH1 x + toH1 y := rfl

/-- `toH1` preserves scalar multiplication. -/
theorem toH1_smul (r : ℝ) (x : H1U0Grad d U hU hb) : toH1 (r • x) = r • toH1 x := rfl

/-- `toH1 x` vanishes if and only if `x` vanishes. -/
theorem toH1_eq_zero_iff (x : H1U0Grad d U hU hb) : toH1 x = 0 ↔ x = 0 := Iff.rfl

/-- The gradient inner product `(v, w) = ∫_U Dv · Dw dx`. -/
noncomputable instance instInnerH1U0Grad : Inner ℝ (H1U0Grad d U hU hb) :=
  ⟨fun x y => dirichletForm (toH1 x).val (toH1 y).val⟩

/-- `⟪x, y⟫_ℝ` equals `dirichletForm (toH1 x).val (toH1 y).val`. -/
theorem inner_def (x y : H1U0Grad d U hU hb) :
    ⟪x, y⟫_ℝ = dirichletForm (toH1 x).val (toH1 y).val := rfl

/-- The Dirichlet form is an inner product on `H¹₀(U)` for bounded `U`; the induced norm is
`‖v‖ = ‖Dv‖_{L²(U)} = (∫_U |Dv|²)^{1/2}`. -/
noncomputable instance instNormedAddCommGroupH1U0Grad : NormedAddCommGroup (H1U0Grad d U hU hb) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (H1U0Grad d U hU hb) _ _ _
  { toInner := inferInstance
    conj_inner_symm := fun x y => by
      rw [conj_trivial, inner_def, inner_def]
      exact dirichletForm_comm _ _
    re_inner_nonneg := fun x => by
      rw [RCLike.re_to_real, inner_def, dirichletForm_self]
      exact dirichletEnergy_nonneg _
    add_left := fun x y z => by
      rw [inner_def, inner_def, inner_def, toH1_add]
      exact dirichletForm_add_left _ _ _
    smul_left := fun x y r => by
      rw [inner_def, inner_def, toH1_smul, conj_trivial]
      exact dirichletForm_smul_left _ _ _
    definite := fun x hx => by
      rw [inner_def, dirichletForm_self] at hx
      exact (toH1_eq_zero_iff x).mp (H1U0.eq_zero_of_dirichletEnergy_eq_zero hb hx) }

/-- The inner product space structure over `ℝ` on `H1U0Grad d U hU hb`. -/
noncomputable instance instInnerProductSpaceH1U0Grad : InnerProductSpace ℝ (H1U0Grad d U hU hb) :=
  InnerProductSpace.ofCore _

/-- `‖v‖² = ∫_U |Dv|²` for the gradient norm. -/
theorem norm_sq_eq (x : H1U0Grad d U hU hb) : ‖x‖ ^ 2 = dirichletEnergy (toH1 x).val := by
  rw [← real_inner_self_eq_norm_sq, inner_def, dirichletForm_self]

/-- [tbnode: ref:3e6bcfda0b257aa95a882f6d] The gradient norm is dominated by the `H¹` norm on
`H¹₀(U)`: `‖v‖ ≤ ‖v‖_{H¹}`. -/
theorem norm_le_norm_toH1 (x : H1U0Grad d U hU hb) : ‖x‖ ≤ ‖toH1 x‖ := by
  have h : ‖x‖ ^ 2 ≤ ‖toH1 x‖ ^ 2 := by
    rw [norm_sq_eq, H1U0.norm_sq_eq_toLp_add_dirichletEnergy]
    linarith [sq_nonneg ‖WkpU.toLp (toH1 x).val‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- Under the Poincaré inequality `‖u‖²_{L²} ≤ C_P ∫_U |Du|²` on `H¹₀(U)`, the `H¹` norm is
dominated by the gradient norm: `‖v‖_{H¹} ≤ √(1 + C_P) ‖v‖`. -/
theorem norm_toH1_le_sqrt_mul {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hP : ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2 ≤ Cp * dirichletEnergy u.val)
    (x : H1U0Grad d U hU hb) : ‖toH1 x‖ ≤ Real.sqrt (1 + Cp) * ‖x‖ := by
  have h : ‖toH1 x‖ ^ 2 ≤ (Real.sqrt (1 + Cp) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith), norm_sq_eq,
      H1U0.norm_sq_eq_toLp_add_dirichletEnergy]
    have := hP (toH1 x)
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- The two norms on `H¹₀(U)` are equivalent for bounded `U`: `∃ K, ‖v‖_{H¹} ≤ K ‖v‖`. -/
theorem exists_norm_toH1_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : H1U0Grad d U hU hb, ‖toH1 x‖ ≤ K * ‖x‖ := by
  obtain ⟨Cp, hCp, hP⟩ := Elliptic.exists_poincare_dirichletEnergy (hU := hU) hb
  exact ⟨Real.sqrt (1 + Cp), Real.sqrt_nonneg _, norm_toH1_le_sqrt_mul hCp hP⟩

/-- The identity `H1U0Grad → H¹₀(U)` as a continuous linear map (bounded by Poincaré). -/
noncomputable def toH1CLM (hb : Bornology.IsBounded U) : H1U0Grad d U hU hb →L[ℝ] H1U0 d U hU :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := toH1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (exists_norm_toH1_le.imp fun _ h => h.2)

/-- `toH1CLM hb x` equals `toH1 x`. -/
@[simp] theorem toH1CLM_apply (x : H1U0Grad d U hU hb) : toH1CLM hb x = toH1 x := rfl

/-- The identity `H1U0Grad ≃ H¹₀(U)` as an equivalence of types. -/
def toH1Equiv (hb : Bornology.IsBounded U) : H1U0Grad d U hU hb ≃ H1U0 d U hU where
  toFun := toH1
  invFun := ofH1 hb
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity `H1U0Grad → H¹₀(U)` is a uniform embedding (`‖v‖ ≤ ‖v‖_{H¹}`). -/
theorem isUniformEmbedding_toH1Equiv : IsUniformEmbedding (toH1Equiv (hU := hU) hb) :=
  (toH1CLM hb).isUniformEmbedding_of_bound (K := 1) fun x => by
    rw [NNReal.coe_one, one_mul, toH1CLM_apply]
    exact norm_le_norm_toH1 x

/-- [tbnode: ref:fd4e5b456328c1e6dfcf1ded] **`H¹₀(U)` with the gradient inner product is a Hilbert space** (`U` bounded): the gradient
norm is equivalent to the `H¹` norm, for which `H¹₀(U)` is complete.
Reference: `Sobolev.H1U0Grad (CompleteSpace instance)` (`PDE/FunctionSpaces/SobolevSpace/GelfandTripleGradientNorm.lean`).
[uses: Library.Elliptic.exists_poincare_dirichletEnergy] -/
instance instCompleteSpaceH1U0Grad : CompleteSpace (H1U0Grad d U hU hb) :=
  (completeSpace_congr (isUniformEmbedding_toH1Equiv (hU := hU) (hb := hb))).mpr inferInstance

end H1U0Grad
end Sobolev
end


section
-- [B5] continuity of `L²(U) ↪ H⁻¹(U)` for the gradient norm
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev
end

end Library

namespace Library

/-! ### The sharp Poincaré (Wirtinger) inequality on a slab

`Sobolev.Wirtinger.integral_sq_le` (the sharp 1-D inequality `∫ g² ≤ ((B − A)/π)² ∫ g'²` for
`g ∈ C¹` vanishing outside a compact subset of `(A, B)`), its test-function version on an open
slab `{A < x₀ < B}` (`Sobolev.Wirtinger.integral_sq_le_of_tsupport_subset_openSlab`) and the sharp
slab Poincaré inequality on `H¹₀(U)` (`Sobolev.Wirtinger.norm_toLp_le_of_mem_H1U0`), the lower
bound `π²/(B − A)²` for the first Dirichlet eigenvalue of a domain between two parallel
hyperplanes.
Reference: `PDE/FunctionSpaces/SobolevSpace/SharpPoincareSlab.lean`.
-/

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal InnerProductSpace

namespace Sobolev.Wirtinger

open Function
open scoped Real

end Sobolev.Wirtinger

end Library

namespace Library

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology Function

namespace Sobolev

variable {d : ℕ}

end Sobolev

end

end Library

namespace Library

open MeasureTheory


namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

namespace Library

open MeasureTheory
open scoped InnerProductSpace

section

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end

namespace Sobolev

section

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end

end Sobolev

end Library
