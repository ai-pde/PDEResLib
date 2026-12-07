import Mathlib
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.C1DomainGeometry
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FlatChartRegularity
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FlatChartRegularityCk
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.DifferenceQuotients.Library.DifferenceQuotients
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevBallExtension
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevC1Extension
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.WeakDirichletProblems
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FractionalSobolev

/-! ## L462: Apparatus of Dirichlet boundary regularity on `C^{k+2}` domains: `C¹` measure-preserving diffeomorphism pullbacks of natural weak forms, chart shears and flattening, local Dirichlet weak solutions, tangential-derivative bootstrapping, the closed-graph `H^{s+2}` estimate -/

/-!
The proof cone of `Elliptic.exists_helmholtzDirichletRegularity_of_hasCkBoundary` (L460): the
global `H^{s+2}` regularity of weak solutions `v ∈ H¹₀(Ω)` of `−Δv = F ∈ Hˢ(Ω)` on bounded open
`Ω ⊆ ℝ^{m+1}` with `C^{s+2}` boundary (Evans §6.3.2, Theorem 5, finitely smooth boundary).

* `Elliptic.helmholtzForm`, `helmholtzBilin` — the form `∫ Du·Dv + K ∫ uv` on `H¹(U)`, its algebra
  and coercivity on `H¹₀(U)`; `HelmholtzDirichletRegularity_ref` (the reference spelling of the
  L460 regularity property);
* `Sobolev.C1MeasDiffeo` — pullbacks of `H¹`/`H²` classes and of natural weak forms
  (`isNaturalWeakSolution_pullback`) along `C¹` measure diffeomorphisms, ellipticity of the
  pulled-back matrix, zero traces;
* `Sobolev.ChartFlattening.chartShearC1`, `rigidInvC1` — `C¹` chart flattenings of a cylinder chart
  and the finite `C^k` chart cover of a bounded `C^k` domain;
* `Sobolev.IsLocalDirichletWeakSolution` — local Dirichlet weak solutions on a flat chart, the
  tangential-derivative identity and the normal-flux bootstrap `mem_WkpU_succ_of_tangential_derivs`;
* `Elliptic.flatSolutionC1` and the flat-chart Laplace data (`laplaceCoef`, `flatMatC1`, …);
* `Elliptic.HelmholtzDirichletQualitativeRegularity` and the closed-graph passage
  `helmholtzDirichletRegularity_of_qualitative` (`DirichletClosedGraph`), with the chart assembly
  `helmholtzDirichletQualitativeRegularity_of_hasCkBoundary`.

Adapted from `PDE/Regularity/Elliptic/DirichletLaplaceCkDomain.lean` and its dependencies
(`C1DiffeoPullbackH2`, `C1DiffeoPullbackForms`, `RobinFlattenedChart`, `RobinFlatEllipticity`,
`HelmholtzLaxMilgram`, `HelmholtzDirichletStrongHk`, `DirichletPrinciple`).
-/


noncomputable section

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HkSpaces.lean` -/
namespace Library
open MeasureTheory
open ENNReal
open Filter Topology
/-- `(1 : ℝ≥0∞)` is bounded above by `2`. -/
instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
end Library

/-! ### From `PDE/Equations/Elliptic/DirichletPrinciple.lean` -/
namespace Library
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- `|a(u,w)| ≤ d ‖u‖ ‖w‖` (Cauchy–Schwarz and `‖∂ᵢu‖_{L²} ≤ ‖u‖_{H¹}`). -/
theorem abs_dirichletForm_le (u w : WkpU d 1 2 U hU) :
    |dirichletForm u w| ≤ (Fintype.card (Fin d)) * ‖u‖ * ‖w‖ := by
  unfold dirichletForm
  calc |∑ i, ⟪gradComp u i, gradComp w i⟫_ℝ|
      ≤ ∑ i, |⟪gradComp u i, gradComp w i⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖gradComp u i‖ * ‖gradComp w i‖ :=
        Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _
    _ ≤ ∑ _i : Fin d, ‖u‖ * ‖w‖ := by
        apply Finset.sum_le_sum; intro i _
        exact mul_le_mul
          (WkpU.norm_derivtoLp_le u 1 le_rfl _)
          (WkpU.norm_derivtoLp_le w 1 le_rfl _)
          (norm_nonneg _) (norm_nonneg _)
    _ = ↑(Fintype.card (Fin d)) * ‖u‖ * ‖w‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
end Elliptic
end Library

/-! ### From `PDE/Equations/Elliptic/HelmholtzLaxMilgram.lean` -/
namespace Library
open MeasureTheory InnerProductSpace
open scoped InnerProductSpace ENNReal
namespace Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The Helmholtz form `a_K(u,v) = ∫ Du·Dv + K ∫ u v` on `H¹(U)`. -/
noncomputable def helmholtzForm (K : ℝ) (u v : HkU d 1 U hU) : ℝ :=
  dirichletForm u v + K * ⟪WkpU.toLp u, WkpU.toLp v⟫_ℝ
/-- `helmholtzForm K` is symmetric in its last two arguments. -/
theorem helmholtzForm_comm (K : ℝ) (u v : HkU d 1 U hU) :
    helmholtzForm K u v = helmholtzForm K v u := by
  simp only [helmholtzForm, dirichletForm_comm u v, real_inner_comm]
/-- `helmholtzForm` preserves addition in the second argument. -/
theorem helmholtzForm_add_right (K : ℝ) (u v v' : HkU d 1 U hU) :
    helmholtzForm K u (v + v') = helmholtzForm K u v + helmholtzForm K u v' := by
  simp only [helmholtzForm, WkpU.toLp_add, inner_add_right, dirichletForm_add_right]
  ring
/-- `helmholtzForm K u (c • v)` equals `c * helmholtzForm K u v`. -/
theorem helmholtzForm_smul_right (K : ℝ) (c : ℝ) (u v : HkU d 1 U hU) :
    helmholtzForm K u (c • v) = c * helmholtzForm K u v := by
  simp only [helmholtzForm, WkpU.toLp_smul, real_inner_smul_right, dirichletForm_smul_right]
  ring
/-- `helmholtzForm` preserves addition in the first argument. -/
theorem helmholtzForm_add_left (K : ℝ) (u u' v : HkU d 1 U hU) :
    helmholtzForm K (u + u') v = helmholtzForm K u v + helmholtzForm K u' v := by
  rw [helmholtzForm_comm K (u + u') v, helmholtzForm_add_right, helmholtzForm_comm K v u,
    helmholtzForm_comm K v u']
/-- `helmholtzForm K (c • u) v` equals `c * helmholtzForm K u v`. -/
theorem helmholtzForm_smul_left (K : ℝ) (c : ℝ) (u v : HkU d 1 U hU) :
    helmholtzForm K (c • u) v = c * helmholtzForm K u v := by
  rw [helmholtzForm_comm K (c • u) v, helmholtzForm_smul_right, helmholtzForm_comm K v u]
/-- Boundedness: `|a_K(u,v)| ≤ (d + |K|) ‖u‖ ‖v‖`. -/
theorem abs_helmholtzForm_le_ref (K : ℝ) (u v : HkU d 1 U hU) :
    |helmholtzForm K u v| ≤ ((Fintype.card (Fin d) : ℝ) + |K|) * ‖u‖ * ‖v‖ := by
  unfold helmholtzForm
  calc |dirichletForm u v + K * ⟪WkpU.toLp u, WkpU.toLp v⟫_ℝ|
      ≤ |dirichletForm u v| + |K * ⟪WkpU.toLp u, WkpU.toLp v⟫_ℝ| := abs_add_le _ _
    _ = |dirichletForm u v| + |K| * |⟪WkpU.toLp u, WkpU.toLp v⟫_ℝ| := by rw [abs_mul]
    _ ≤ (Fintype.card (Fin d) : ℝ) * ‖u‖ * ‖v‖ + |K| * (‖WkpU.toLp u‖ * ‖WkpU.toLp v‖) := by
        gcongr
        · exact abs_dirichletForm_le u v
        · exact abs_real_inner_le_norm _ _
    _ ≤ (Fintype.card (Fin d) : ℝ) * ‖u‖ * ‖v‖ + |K| * (‖u‖ * ‖v‖) := by
        gcongr
        · exact WkpU.norm_toLp_le u
        · exact WkpU.norm_toLp_le v
    _ = ((Fintype.card (Fin d) : ℝ) + |K|) * ‖u‖ * ‖v‖ := by ring
/-- The Helmholtz form as a continuous bilinear map on `H¹(U)`. -/
noncomputable def helmholtzBilin (K : ℝ) : HkU d 1 U hU →L[ℝ] HkU d 1 U hU →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => helmholtzForm K u v
          map_add' := helmholtzForm_add_right K u
          map_smul' := fun c v => by simp [helmholtzForm_smul_right] }
      map_add' := fun u u' => LinearMap.ext fun v => helmholtzForm_add_left K u u' v
      map_smul' := fun c u => LinearMap.ext fun v => by simp [helmholtzForm_smul_left] }
    ((Fintype.card (Fin d) : ℝ) + |K|)
    (fun u v => by
      show ‖helmholtzForm K u v‖ ≤ _
      rw [Real.norm_eq_abs]
      exact abs_helmholtzForm_le_ref K u v)
end Elliptic
end Library

/-! ### From `PDE/Equations/Elliptic/HelmholtzDirichletStrongHk.lean` -/
namespace Library
open MeasureTheory InnerProductSpace Sobolev
open scoped InnerProductSpace ENNReal
namespace Elliptic
/-- **Higher boundary regularity for the Dirichlet problem of `−Δ + K`** on `U`, order `s`, constant
`C` (source display (4), Evans §6.3.2 Thm 5 for `L = −Δ + K`): every weak solution `v ∈ H¹₀(U)` of
`a_K(v, φ) = ⟪F, φ⟫_{L²}` for all `φ ∈ H¹₀(U)`, with `F ∈ Hˢ(U)`, lies in `H^{s+2}(U)` and
`‖v‖_{H^{s+2}(U)} ≤ C (‖F‖_{Hˢ(U)} + ‖v‖_{L²(U)})`. -/
def HelmholtzDirichletRegularity_ref (d : ℕ+) (U : Set (Fin d → ℝ)) (hU : IsOpen U) (s : ℕ)
    (K C : ℝ) : Prop :=
  ∀ (F : HkU d s U hU) (v : HkU d 1 U hU), v ∈ H1U0 d U hU →
    (∀ φ ∈ H1U0 d U hU, helmholtzForm K v φ = ⟪WkpU.toLp F, WkpU.toLp φ⟫_ℝ) →
    ∃ v' : HkU d (s + 2) U hU, WkpU.toLower (show 1 ≤ s + 2 by omega) v' = v ∧ ‖v'‖ ≤ C * (‖F‖ + ‖WkpU.toLp v‖)
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable {s : ℕ} {K : ℝ}
end Elliptic
end Library

/-! ### From `PDE/Equations/Elliptic/RobinFlattenedChart.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
namespace Elliptic.RobinND
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
end Elliptic.RobinND
end Library

/-! ### From `PDE/Equations/Elliptic/RobinFlatEllipticity.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff
namespace Sobolev.VolDiffeo
variable {d : ℕ+} (D D' : VolDiffeo d)
end Sobolev.VolDiffeo
namespace Elliptic.RobinND
open GeneralizedDivergenceStandalone Sobolev Sobolev.ChartFlattening
variable {m : ℕ} {Ω : Set (EN m)} (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)
end Elliptic.RobinND
end Library

/-! ### `PP`-suffixed copy of the `C¹` diffeomorphism pullback `W^{1,p}(U) → W^{1,p}(Ψ⁻¹U)` (verbatim from the
`Contrib/B143` principal-pairing port; definitionally the pullback of `SobolevC1Extension`), kept because
`pullbackLM` and `exists_pullbackCLM` below are stated with it -/
namespace Library

section
-- [ported via Contrib/B1] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+}
namespace C1MeasDiffeo
variable (D : C1MeasDiffeo d) {U V : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

/-- **Sobolev chain rule under a `C¹` measure-preserving diffeomorphism**:
`∂ᵢ(u ∘ Ψ) = Σⱼ ∂ᵢΨⱼ · (∂ⱼu ∘ Ψ)` weakly on `V = Ψ⁻¹(U)`. -/
theorem isWeakMultiDerivU_pullLocPP [Fact (1 ≤ p)] (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V)
    (u : WkpU d 1 p U hU) (i : Fin d) :
    IsWeakMultiDerivU V (fun _ : Fin 1 => i) (D.pullLoc hVeq u.1)
      (D.pullDerivClass hV hVeq u i) := by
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
  have hR : ∫ z in V, ((D.pullDerivClass hV hVeq u i : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) z * φ z
      = ∫ z in V, D.pullDeriv u i z * φ z := by
    refine integral_congr_ae ?_
    filter_upwards [D.pullDerivClass_coe hV hVeq u i] with z hz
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
      = -∫ z in K, (∑ j, D.jac i j z * fderiv ℝ (un n) (D.toFun z) (Pi.single j 1)) * φ z := by
    intro n
    have hcomp : ContDiffOn ℝ 1 (un n ∘ D.toFun) V := ((hun_c1 n).comp D.contDiff).contDiffOn
    have h1 := integral_mul_fderiv_eq_neg_of_contDiffOn hV hcomp hφ (Pi.single i 1)
    rw [hred _ _ hdφ0, hred _ _ hφ0] at h1
    simp only [Function.comp_apply] at h1
    rw [h1]
    congr 1
    refine setIntegral_congr_fun hKm fun z _ => ?_
    rw [D.fderiv_comp_apply ((hun_c1 n).differentiable one_ne_zero) z i]
  -- Step 5: convergence of the left-hand sides
  have hconv0 : Tendsto (fun n => ∫ x in K', |un n x - (u : (Fin d → ℝ) → ℝ) x|) atTop (𝓝 0) :=
    tendsto_setIntegral_abs_mollify_sub hU hu_loc hK'c hK'U
  have hlimL : Tendsto (fun n => ∫ z in K, un n (D.toFun z) * fderiv ℝ φ z (Pi.single i 1)) atTop
      (𝓝 (∫ z in K, (u : (Fin d → ℝ) → ℝ) (D.toFun z) * fderiv ℝ φ z (Pi.single i 1))) :=
    D.tendsto_setIntegral_comp_mul hKc hun_K' hu_K' hconv0 hdφm hB
  -- Step 6: convergence of the right-hand sides, term by term
  have hjφ_bound : ∀ j, ∃ B' : ℝ, ∀ z, |D.jac i j z * φ z| ≤ B' := fun j =>
    exists_abs_le_of_hasCompactSupport ((D.continuous_jac i j).mul hφsm.continuous)
      (hφc.mul_left)
  have hjφ_meas : ∀ j, AEStronglyMeasurable (fun z => D.jac i j z * φ z) (volume.restrict K) :=
    fun j => ((D.continuous_jac i j).mul hφsm.continuous).aestronglyMeasurable
  have hlimR : ∀ j, Tendsto (fun n => ∫ z in K,
      mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) (D.toFun z)
        * (D.jac i j z * φ z)) atTop
      (𝓝 (∫ z in K, (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)
        * (D.jac i j z * φ z))) := by
    intro j
    obtain ⟨B', hB'⟩ := hjφ_bound j
    exact D.tendsto_setIntegral_comp_mul hKc (hmDu_K' · j) (hDu_K' j)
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
        * (D.jac i j z * φ z)) (volume.restrict K) := fun j => by
    obtain ⟨B', hB'⟩ := hjφ_bound j
    exact (D.integrableOn_comp_image (hDu_K' j)).mul_bdd (hjφ_meas j)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB' z)
  have hint_n : ∀ n j, Integrable (fun z =>
      mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) (D.toFun z)
        * (D.jac i j z * φ z)) (volume.restrict K) := fun n j => by
    obtain ⟨B', hB'⟩ := hjφ_bound j
    exact (D.integrableOn_comp_image (hmDu_K' n j)).mul_bdd (hjφ_meas j)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB' z)
  -- the right-hand sides of `hclass` eventually equal the sums of the converging integrals
  have hRsum : ∀ᶠ n in atTop,
      -∫ z in K, (∑ j, D.jac i j z * fderiv ℝ (un n) (D.toFun z) (Pi.single j 1)) * φ z
      = -∑ j, ∫ z in K,
          mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) (D.toFun z)
            * (D.jac i j z * φ z) := by
    filter_upwards [hev] with n hn
    congr 1
    rw [← integral_finsetSum _ fun j _ => hint_n n j]
    refine setIntegral_congr_fun hKm fun z hz => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hn (D.toFun z) (mem_image_of_mem _ hz) j]
    ring
  have hlimR' : Tendsto (fun n =>
      -∫ z in K, (∑ j, D.jac i j z * fderiv ℝ (un n) (D.toFun z) (Pi.single j 1)) * φ z) atTop
      (𝓝 (-∫ z in K, D.pullDeriv u i z * φ z)) := by
    have h1 : Tendsto (fun n => -∑ j, ∫ z in K,
        mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) (D.toFun z)
          * (D.jac i j z * φ z)) atTop
        (𝓝 (-∑ j, ∫ z in K, (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)
          (D.toFun z) * (D.jac i j z * φ z))) :=
      (tendsto_finset_sum _ fun j _ => hlimR j).neg
    have h2 : -∑ j, ∫ z in K, (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)
        (D.toFun z) * (D.jac i j z * φ z) = -∫ z in K, D.pullDeriv u i z * φ z := by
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

/-- **The pullbackPP `u ∘ Ψ ∈ W^{1,p}(V)`**, for `V = Ψ⁻¹(U)` and a Jacobian bound `|∂ᵢΨⱼ| ≤ M`
on `V`. -/
def pullbackPP [Fact (1 ≤ p)] (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jac i j z| ≤ M) (u : WkpU d 1 p U hU) : WkpU d 1 p V hV :=
  ⟨D.pullLoc hVeq u.1,
    mem_WkpU_one_of_weakDerivs _ (D.memLp_pullLoc hVeq u) (fun i => D.pullDerivClass hV hVeq u i)
      (fun i => D.isWeakMultiDerivU_pullLocPP hV hVeq u i)
      (fun i => (memLp_congr_ae (D.pullDerivClass_coe hV hVeq u i)).mpr
        (D.memLp_pullDeriv hV hVeq u hM0 hM i))⟩

variable [Fact (1 ≤ p)]

end C1MeasDiffeo
end Sobolev
end
end

end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackH2.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Finset
open scoped ENNReal ContDiff
namespace Sobolev
namespace C1MeasDiffeo
variable {d : ℕ+} (D : C1MeasDiffeo d) {U S : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The data of a smooth measure-preserving diffeomorphism `Ψ` between bounded open sets
`S = Ψ⁻¹(U)` and `U`, with a Jacobian bound `M` on `S`. -/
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
  /-- For every `z ∈ S`, for every `i j`, the absolute value of `D.jac i j z` is bounded above by
  `M`. -/
  hM : ∀ z ∈ S, ∀ i j, |D.jac i j z| ≤ M
section H2
variable {M : ℝ} (P : PullSetting D U S M)
include P
end H2
end C1MeasDiffeo
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackForms.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
namespace C1MeasDiffeo
variable {d : ℕ+} {U V : Set (Fin d → ℝ)} (D D' : C1MeasDiffeo d) {hU : IsOpen U}
section Pullback
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
end Pullback
section Terms
variable (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
  (hM : ∀ z ∈ V, ∀ i j, |D.jac i j z| ≤ M) (hD' : D'.toFun = D.invFun)
  (hUeq : D'.toFun ⁻¹' V = U) {M' : ℝ} (hM0' : 0 ≤ M')
  (hM' : ∀ x ∈ U, ∀ i j, |D'.jac i j x| ≤ M') (hVb : IsBounded V)
end Terms
section Transport
variable (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
  (hM : ∀ z ∈ V, ∀ i j, |D.jac i j z| ≤ M) (hD' : D'.toFun = D.invFun)
  (hUeq : D'.toFun ⁻¹' V = U) {M' : ℝ} (hM0' : 0 ≤ M')
  (hM' : ∀ x ∈ U, ∀ i j, |D'.jac i j x| ≤ M') (hVb : IsBounded V)
end Transport
section Ellipticity
end Ellipticity
section ZeroTrace
variable (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
  (hM : ∀ z ∈ V, ∀ i j, |D.jac i j z| ≤ M)
end ZeroTrace
end C1MeasDiffeo
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullbackHigher.lean` -/
namespace Library
open MeasureTheory Set Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+}
namespace C1MeasDiffeo
variable (D : C1MeasDiffeo d) {U V : Set (Fin d → ℝ)}
end C1MeasDiffeo
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/ChartC1MeasDiffeo.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone Flattening
namespace Sobolev.ChartFlattening
variable {m : ℕ}
/-- **The graph shear `Φ_γ` as a `C¹` measure-preserving diffeomorphism**, inverse `Φ_{−γ}`. -/
def shearC1 {γ : (Fin m → ℝ) → ℝ} (hγ : ContDiff ℝ 1 γ) : C1MeasDiffeo (dN m) where
  toFun := Flattening.flatten 0 γ
  invFun := Flattening.flatten 0 (-γ)
  left_inv := flatten_neg_flatten γ
  right_inv := flatten_flatten_neg γ
  contDiff := contDiff_flatten 0 hγ
  contDiff_inv := contDiff_flatten 0 hγ.neg
  measurePreserving := measurePreserving_flatten 0 hγ
variable {Ω : Set (EN m)} (c : CylinderChart Ω)
/-- `Ψ_c = Φ_{−γ_c}` (flat chart → moved coordinates) for a chart with `C¹` graph function. -/
def chartShearC1 (hg : ContDiff ℝ 1 c.g) : C1MeasDiffeo (dN m) :=
  shearC1 (contDiff_chartGraph c hg).neg
/-- `Φ_c = Φ_{γ_c}` (moved coordinates → flat chart). -/
def chartShearInvC1 (hg : ContDiff ℝ 1 c.g) : C1MeasDiffeo (dN m) :=
  shearC1 (contDiff_chartGraph c hg)
end Sobolev.ChartFlattening
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+}
/-- The derived zero-order datum `F_k = ∂ₖF − Σᵢ (∂ₖcᵢ) ∂ᵢu − (∂ₖe) u` (as an `L¹_loc` class). -/
def derivedF {V : Set (Fin d → ℝ)} (hV : IsOpen V) {c : Fin d → (Fin d → ℝ) → ℝ}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) {e : (Fin d → ℝ) → ℝ} (he : ContDiff ℝ ∞ e)
    (F : WkpU d 1 2 V hV) (u : WkpU d 2 2 V hV) (k : Fin d) : Lp_locU d 1 V :=
  WkpU.weakDerivClass F 1 le_rfl (fun _ => k)
    - ∑ i, contMul (U := V) (continuous_partial (hc i) k) (WkpU.partialElem u i).val
    - contMul (U := V) (continuous_partial he k) u.val
/-- The derived first-order datum `G_{k,l} = ∂ₖGₗ − Σᵢ (∂ₖAᵢₗ) ∂ᵢu − (∂ₖbₗ) u`. -/
def derivedG {V : Set (Fin d → ℝ)} (hV : IsOpen V) {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (hA : ∀ i l, ContDiff ℝ ∞ (A i l)) {b : Fin d → (Fin d → ℝ) → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (G : Fin d → WkpU d 1 2 V hV) (u : WkpU d 2 2 V hV) (k l : Fin d) : Lp_locU d 1 V :=
  WkpU.weakDerivClass (G l) 1 le_rfl (fun _ => k)
    - ∑ i, contMul (U := V) (continuous_partial (hA i l) k) (WkpU.partialElem u i).val
    - contMul (U := V) (continuous_partial (hb l) k) u.val
/-- Assume `V` is open, `∀ i, ContDiff ℝ ∞ (c i)`, and `e` is smooth. Then `(derivedF hV hc he F u
k : (Fin d → ℝ) → ℝ)` agrees with `fun x => wdV F k x - ∑ i, fderiv ℝ (c i) x (Pi.single k 1) *
(WkpU.partialElem u i : (Fin d → ℝ) → ℝ) x - fderiv ℝ e x (Pi.single k 1) * (u : (Fin d → ℝ) → ℝ)
x` almost everywhere with respect to `μU d V`. -/
theorem derivedF_coe {V : Set (Fin d → ℝ)} (hV : IsOpen V) {c : Fin d → (Fin d → ℝ) → ℝ}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) {e : (Fin d → ℝ) → ℝ} (he : ContDiff ℝ ∞ e)
    (F : WkpU d 1 2 V hV) (u : WkpU d 2 2 V hV) (k : Fin d) :
    (derivedF hV hc he F u k : (Fin d → ℝ) → ℝ) =ᵐ[μU d V]
      fun x => wdV F k x
        - ∑ i, fderiv ℝ (c i) x (Pi.single k 1) * (WkpU.partialElem u i : (Fin d → ℝ) → ℝ) x
        - fderiv ℝ e x (Pi.single k 1) * (u : (Fin d → ℝ) → ℝ) x :=
  coe_sub_sum_sub (WkpU.weakDerivClass F 1 le_rfl (fun _ => k))
    (fun i => continuous_partial (hc i) k) (fun i => (WkpU.partialElem u i).val)
    (continuous_partial he k) u.val
/-- The differentiated forcing has an almost-everywhere representative given by the weak
derivative of the original forcing minus the coefficient-derivative corrections. -/
theorem derivedG_coe {V : Set (Fin d → ℝ)} (hV : IsOpen V) {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (hA : ∀ i l, ContDiff ℝ ∞ (A i l)) {b : Fin d → (Fin d → ℝ) → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (G : Fin d → WkpU d 1 2 V hV) (u : WkpU d 2 2 V hV) (k l : Fin d) :
    (derivedG hV hA hb G u k l : (Fin d → ℝ) → ℝ) =ᵐ[μU d V]
      fun x => wdV (G l) k x
        - ∑ i, fderiv ℝ (A i l) x (Pi.single k 1) * (WkpU.partialElem u i : (Fin d → ℝ) → ℝ) x
        - fderiv ℝ (b l) x (Pi.single k 1) * (u : (Fin d → ℝ) → ℝ) x :=
  coe_sub_sum_sub (WkpU.weakDerivClass (G l) 1 le_rfl (fun _ => k))
    (fun i => continuous_partial (hA i l) k) (fun i => (WkpU.partialElem u i).val)
    (continuous_partial (hb l) k) u.val
/-- `a · g ∈ W^{1,2}(U)` for `a ∈ C^∞(ℝᵈ)`, `g ∈ W^{1,2}(U)` and `U` bounded. -/
def coeffMulElem {U : Set (Fin d → ℝ)} {hU : IsOpen U} (hUb : IsBounded U)
    {a : (Fin d → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (g : WkpU d 1 2 U hU) : WkpU d 1 2 U hU :=
  ⟨contMul (U := U) ha.continuous g.val, contMul_mem_WkpU_of_mem hUb 1 ha g.2⟩
/-- If `U` is bounded and `a` is smooth, then `(⇑(coeffMulElem hUb ha g) : (Fin d → ℝ) → ℝ)`
agrees with the map `fun x => a x * g x` almost everywhere with respect to `μU d U`. -/
theorem coeffMulElem_coe {U : Set (Fin d → ℝ)} {hU : IsOpen U} (hUb : IsBounded U)
    {a : (Fin d → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (g : WkpU d 1 2 U hU) :
    (⇑(coeffMulElem hUb ha g) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun x => a x * g x :=
  contMul_coe (U := U) ha.continuous g.val
/-- Product rule: `∂ₖ(a g) = a ∂ₖg + (∂ₖa) g` a.e. -/
theorem wdV_coeffMulElem {U : Set (Fin d → ℝ)} {hU : IsOpen U} (hUb : IsBounded U)
    {a : (Fin d → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (g : WkpU d 1 2 U hU) (k : Fin d) :
    wdV (coeffMulElem hUb ha g) k =ᵐ[μU d U]
      fun x => a x * wdV g k x + fderiv ℝ a x (Pi.single k 1) * g x := by
  have hw := isWeakMultiDerivU_smooth_mul hU k
    (WeakmultiderivU_spec U g.val (fun _ => k) (WkpU.hasWeakDeriv g 1 le_rfl _)) ha
  refine (WeakmultiderivU_unique hU (fun _ => k) _
    (WkpU.hasWeakDeriv (coeffMulElem hUb ha g) 1 le_rfl _) _ hw).trans ?_
  filter_upwards [AEEqFun.coeFn_add
      (contMul (U := U) ha.continuous (WkpU.weakDerivClass g 1 le_rfl (fun _ => k))).1
      (contMul (U := U) (continuous_partial ha k) g.val).1,
    contMul_coe (U := U) ha.continuous (WkpU.weakDerivClass g 1 le_rfl (fun _ => k)),
    contMul_coe (U := U) (continuous_partial ha k) g.val] with x h1 h2 h3
  change ((contMul (U := U) ha.continuous (WkpU.weakDerivClass g 1 le_rfl (fun _ => k))).1
    + (contMul (U := U) (continuous_partial ha k) g.val).1 : (Fin d → ℝ) →ₘ[μU d U] ℝ) x = _
  rw [h1, Pi.add_apply, h2, h3]
  rfl
set_option maxHeartbeats 1600000 in
/-- **The derived weak identity against one test function** (core of
`IsLocalNaturalWeakSolution.partialElem_restrict`): the solution property of `u` enters only through
the identity against the shifted test functions `1_H (η₃ · (−D_k^{−h} (1_{V∩W''}(η v))))`
(`shiftTestElem` of `transferElem … v`), for the cut-offs `η, η₃ ∈ C_c^∞(W'')` chosen in the proof
(hypothesis `hid`). This formulation serves both the natural test class (every such test function is
admissible) and the Dirichlet test class (they have zero trace when `v` has, `LocalZeroTrace`). -/
theorem partialElem_restrict_identity_of_shiftTest
    {V H W : Set (Fin d → ℝ)} {k : Fin d} (hV : IsOpen V) (hH : IsOpen H)
    (hinv : IsTranslationInvariant H k) (hW : IsOpen W) (hVH : V ∩ W = H ∩ W)
    {A : Fin d → Fin d → (Fin d → ℝ) → ℝ} (hA : ∀ i l, ContDiff ℝ ∞ (A i l))
    {b c : Fin d → (Fin d → ℝ) → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    {e : (Fin d → ℝ) → ℝ} (he : ContDiff ℝ ∞ e)
    (F : WkpU d 1 2 V hV) (G : Fin d → WkpU d 1 2 V hV) {u : WkpU d 1 2 V hV}
    {W'' : Set (Fin d → ℝ)} (hW'' : IsOpen W'') (hW''c : IsCompact (closure W''))
    (hW''W : closure W'' ⊆ W)
    (hu2 : (WkpU.restrictTo (hV.inter hW'') inter_subset_left u).val
      ∈ WkpU d 2 2 (V ∩ W'') (hV.inter hW''))
    (v : WkpU d 1 2 (V ∩ W'') (hV.inter hW'')) (hv : VanishesOutsideCompact (hV.inter hW'') W'' v)
    (hid : ∀ {η : (Fin d → ℝ) → ℝ} (hη : η ∈ Cc_inftyU d W'') {η₃ : (Fin d → ℝ) → ℝ}
      (hη₃ : η₃ ∈ Cc_inftyU d W'') (hη₃W : tsupport η₃ ⊆ W) (h : ℝ),
      VanishesOutsideCompact hV W (shiftTestElem hV hH hinv hW hVH hη₃.2.2 hη₃.1 hη₃W h
        (transferElem (hV.inter hW'') hH hW''
          (inter_inter_eq_of_inter_eq hVH (subset_closure.trans hW''W)) hη.2.2 hη.1 hη.2.1 v)) →
      naturalForm hV A b c e u (shiftTestElem hV hH hinv hW hVH hη₃.2.2 hη₃.1 hη₃W h
        (transferElem (hV.inter hW'') hH hW''
          (inter_inter_eq_of_inter_eq hVH (subset_closure.trans hW''W)) hη.2.2 hη.1 hη.2.1 v))
        = naturalRHS hV (⇑F) (fun i => ⇑(G i)) (shiftTestElem hV hH hinv hW hVH hη₃.2.2 hη₃.1 hη₃W h
          (transferElem (hV.inter hW'') hH hW''
            (inter_inter_eq_of_inter_eq hVH (subset_closure.trans hW''W)) hη.2.2 hη.1 hη.2.1 v))) :
    naturalForm (hV.inter hW'') A b c e (WkpU.partialElem ⟨_, hu2⟩ k) v
      = naturalRHS (hV.inter hW'')
        (derivedF (hV.inter hW'') hc he (WkpU.restrictTo (hV.inter hW'') inter_subset_left F)
          ⟨_, hu2⟩ k : (Fin d → ℝ) → ℝ)
        (fun l => (derivedG (hV.inter hW'') hA hb
          (fun i => WkpU.restrictTo (hV.inter hW'') inter_subset_left (G i)) ⟨_, hu2⟩ k l :
            (Fin d → ℝ) → ℝ)) v := by
  classical
  -- notation
  have hV'' : IsOpen (V ∩ W'') := hV.inter hW''
  have hV''V : V ∩ W'' ⊆ V := inter_subset_left
  have hW''W' : W'' ⊆ W := subset_closure.trans hW''W
  have hV''b : IsBounded (V ∩ W'') :=
    hW''c.isBounded.subset (inter_subset_right.trans subset_closure)
  have hV''H : (V ∩ W'') ∩ W'' = H ∩ W'' := inter_inter_eq_of_inter_eq hVH hW''W'
  set u'' : WkpU d 2 2 (V ∩ W'') hV'' := ⟨_, hu2⟩ with hu''
  set u₁ : WkpU d 1 2 (V ∩ W'') hV'' := WkpU.restrictTo hV'' hV''V u with hu₁
  set w : WkpU d 1 2 (V ∩ W'') hV'' := WkpU.partialElem u'' k with hw
  set fF : WkpU d 1 2 (V ∩ W'') hV'' := WkpU.restrictTo hV'' hV''V F with hfF
  set fG : Fin d → WkpU d 1 2 (V ∩ W'') hV'' := fun l => WkpU.restrictTo hV'' hV''V (G l) with hfG
  obtain ⟨K, hK, hKW'', hvK⟩ := hv
  -- cut-offs: `η = 1` near `K`, `η₃ = 1` near `cthickening δ (tsupport η) ⊆ W''`
  obtain ⟨η, hη, -, N₁, hN₁, hKN₁, hηN₁⟩ := Elliptic.exists_cutoff_eq_one_nhds hW'' hK hKW''
  obtain ⟨δ, hδ, hδW''⟩ := IsCompact.exists_cthickening_subset_open hη.1 hW'' hη.2.1
  obtain ⟨η₃, hη₃, -, N₃, hN₃, hKδN₃, hη₃N₃⟩ :=
    Elliptic.exists_cutoff_eq_one_nhds hW'' hη.1.cthickening hδW''
  have hN₃W'' : N₃ ⊆ W'' := fun x hx =>
    hη₃.2.1 (subset_tsupport η₃ (by rw [Function.mem_support, hη₃N₃ hx]; exact one_ne_zero))
  have hHN₃ : ∀ x ∈ H, x ∈ N₃ → x ∈ V ∩ W'' := fun x hxH hxN => by
    have h : x ∈ H ∩ W'' := ⟨hxH, hN₃W'' hxN⟩
    rw [← hV''H] at h
    exact h.1
  have hη₃W : tsupport η₃ ⊆ W := hη₃.2.1.trans hW''W'
  have hηK : ∀ x ∈ K, η x = 1 := fun x hx => hηN₁ (hKN₁ hx)
  have hDηK : ∀ x ∈ K, fderiv ℝ η x = 0 := fun x hx => fderiv_eq_zero_of_mem_N hN₁ hηN₁ (hKN₁ hx)
  -- the weak derivative of `v` vanishes a.e. off `K`
  have hO : IsOpen ((V ∩ W'') \ K) := hV''.sdiff hK.isClosed
  have hvO : ∀ᵐ x ∂(μU d (V ∩ W'')), x ∈ (V ∩ W'') \ K → (v : (Fin d → ℝ) → ℝ) x = 0 :=
    hvK.mono fun x hx hxO => hx hxO.2
  have hdvK : ∀ l, ∀ᵐ x ∂(μU d (V ∩ W'')), x ∉ K → wdV v l x = 0 := fun l => by
    filter_upwards [WkpU.weakDeriv_eq_zero_ae_of_eq_zero_ae_on hO sdiff_subset v hvO l,
      ae_restrict_mem hV''.measurableSet] with x h1 h2 h3
    exact h1 ⟨h2, h3⟩
  -- the representatives `η v`, `η ∂ₗv + ∂ₗη v` on `V''`
  have hθ₀V : (fun y => η y * v y) =ᵐ[μU d (V ∩ W'')] ⇑v := by
    filter_upwards [hvK] with x h1
    by_cases hxK : x ∈ K
    · simp only [hηK x hxK, one_mul]
    · simp only [h1 hxK, mul_zero]
  have hθlV : ∀ l, (fun y => η y * wdV v l y + fderiv ℝ η y (Pi.single l 1) * v y)
      =ᵐ[μU d (V ∩ W'')] wdV v l := fun l => by
    filter_upwards [hvK, hdvK l] with x h1 h2
    by_cases hxK : x ∈ K
    · simp only [hηK x hxK, one_mul, hDηK x hxK, ContinuousLinearMap.zero_apply, zero_mul,
        add_zero]
    · simp only [h1 hxK, h2 hxK, mul_zero, add_zero]
  have hθ₀S : ∀ y, η y * v y ≠ 0 → y ∈ tsupport η := fun y hy =>
    subset_tsupport η (Function.mem_support.mpr (left_ne_zero_of_mul hy))
  have hθlS : ∀ l y, η y * wdV v l y + fderiv ℝ η y (Pi.single l 1) * v y ≠ 0 →
      y ∈ tsupport η := fun l y hy => by
    by_contra hyS
    apply hy
    rw [image_eq_zero_of_notMem_tsupport hyS, fderiv_apply_eq_zero_of_notMem_tsupport_vec hyS,
      zero_mul, zero_mul, add_zero]
  have hθ₀N : ∀ y, η y * v y ≠ 0 → y ∈ N₃ := fun y hy =>
    hKδN₃ (Metric.self_subset_cthickening _ (hθ₀S y hy))
  have hθlN : ∀ l y, η y * wdV v l y + fderiv ℝ η y (Pi.single l 1) * v y ≠ 0 → y ∈ N₃ :=
    fun l y hy => hKδN₃ (Metric.self_subset_cthickening _ (hθlS l y hy))
  -- the localised test function `vH = 1_{V''}(η v) ∈ W^{1,2}(H)` and its representatives
  set vH : WkpU d 1 2 H hH := transferElem hV'' hH hW'' hV''H hη.2.2 hη.1 hη.2.1 v with hvH
  set g₀ : (Fin d → ℝ) → ℝ := (V ∩ W'').indicator (fun y => η y * v y) with hg₀
  set gl : Fin d → (Fin d → ℝ) → ℝ := fun l => (V ∩ W'').indicator
    (fun y => η y * wdV v l y + fderiv ℝ η y (Pi.single l 1) * v y) with hgl
  have hvH₀ : (⇑vH : (Fin d → ℝ) → ℝ) =ᵐ[μU d H] g₀ :=
    transferElem_coe hV'' hH hW'' hV''H hη.2.2 hη.1 hη.2.1 v
  have hvHl : ∀ l, wdV vH l =ᵐ[μU d H] gl l := fun l =>
    weakDeriv_transferElem_ae hV'' hH hW'' hV''H hη.2.2 hη.1 hη.2.1 v l
  have hg₀S : ∀ y, g₀ y ≠ 0 → y ∈ tsupport η := fun y hy =>
    hθ₀S y (fun h0 => hy (by simp only [hg₀, indicator_apply, h0, ite_self]))
  have hglS : ∀ l y, gl l y ≠ 0 → y ∈ tsupport η := fun l y hy =>
    hθlS l y (fun h0 => hy (by simp only [hgl, indicator_apply, h0, ite_self]))
  have hg₀L2 : MemLp g₀ 2 (μU d H) := (memLp_congr_ae hvH₀).mp (WkpU.memLp vH)
  have hglL2 : ∀ l, MemLp (gl l) 2 (μU d H) := fun l =>
    (memLp_congr_ae (hvHl l)).mp (WkpU.weakDeriv_memLp vH 1 le_rfl _)
  -- the shifted test functions `z h = 1_H (η₃ · (−D_k^{−h} vH)) ∈ W^{1,2}(V)`
  set z : ℝ → WkpU d 1 2 V hV :=
    fun h => shiftTestElem hV hH hinv hW hVH hη₃.2.2 hη₃.1 hη₃W h vH with hz
  have hKh : ∀ h : ℝ, |h| ≤ δ → Metric.cthickening |h| (tsupport η) ⊆ N₃ := fun h hh =>
    (Metric.cthickening_mono hh _).trans hKδN₃
  have hz₀ : ∀ h : ℝ, |h| ≤ δ → (⇑(z h) : (Fin d → ℝ) → ℝ) =ᵐ[μU d V]
      H.indicator (fun x => -(diffQuot (-h) k g₀ x)) := fun h hh =>
    shiftTestElem_coe hV hH hinv hW hVH hη₃.2.2 hη₃.1 hη₃W hη₃N₃ (hKh h hh) vH hvH₀ hg₀S
  have hzl : ∀ h : ℝ, |h| ≤ δ → ∀ l, wdV (z h) l =ᵐ[μU d V]
      H.indicator (fun x => -(diffQuot (-h) k (gl l) x)) := fun h hh l =>
    wdV_shiftTestElem hV hH hinv hW hVH hη₃.2.2 hη₃.1 hη₃W hN₃ hη₃N₃ (hKh h hh) vH hvH₀ hg₀S l
      (hvHl l) (hglS l)
  have hsupp₀ : ∀ h : ℝ, |h| ≤ δ → ∀ x, -(diffQuot (-h) k g₀ x) ≠ 0 → x ∈ N₃ :=
    fun h hh x hx => hKh h hh (mem_cthickening_of_diffQuot_neg_ne_zero hg₀S (neg_ne_zero.mp hx))
  have hsuppl : ∀ h : ℝ, |h| ≤ δ → ∀ l x, -(diffQuot (-h) k (gl l) x) ≠ 0 → x ∈ N₃ :=
    fun h hh l x hx =>
      hKh h hh (mem_cthickening_of_diffQuot_neg_ne_zero (hglS l) (neg_ne_zero.mp hx))
  have hzvan : ∀ h : ℝ, |h| ≤ δ → VanishesOutsideCompact hV W (z h) := fun h hh => by
    refine ⟨Metric.cthickening |h| (tsupport η), hη.1.cthickening,
      (hKh h hh).trans (hN₃W''.trans hW''W'), ?_⟩
    filter_upwards [hz₀ h hh] with x hx hxK
    rw [hx]
    by_cases hxH : x ∈ H
    · rw [indicator_of_mem hxH, neg_eq_zero]
      by_contra h0
      exact hxK (mem_cthickening_of_diffQuot_neg_ne_zero hg₀S h0)
    · exact indicator_of_notMem hxH _
  have hid : ∀ h : ℝ, |h| ≤ δ →
      naturalForm hV A b c e u (z h) = naturalRHS hV (⇑F) (fun i => ⇑(G i)) (z h) :=
    fun h hh => hid hη hη₃ hη₃W h (hzvan h hh)
  -- the localisations of the coefficient × solution products
  set T : WkpU d 1 2 (V ∩ W'') hV'' → WkpU d 1 2 H hH :=
    transferElem hV'' hH hW'' hV''H hη₃.2.2 hη₃.1 hη₃.2.1 with hT
  have hTc : ∀ f : WkpU d 1 2 (V ∩ W'') hV'', (⇑(T f) : (Fin d → ℝ) → ℝ) =ᵐ[μU d H]
      (V ∩ W'').indicator (fun x => η₃ x * f x) := fun f =>
    transferElem_coe hV'' hH hW'' hV''H hη₃.2.2 hη₃.1 hη₃.2.1 f
  have hTk : ∀ f : WkpU d 1 2 (V ∩ W'') hV'', wdV (T f) k =ᵐ[μU d H]
      (V ∩ W'').indicator (fun x => η₃ x * wdV f k x + fderiv ℝ η₃ x (Pi.single k 1) * f x) :=
    fun f => weakDeriv_transferElem_ae hV'' hH hW'' hV''H hη₃.2.2 hη₃.1 hη₃.2.1 f k
  set fA : Fin d → Fin d → WkpU d 1 2 (V ∩ W'') hV'' :=
    fun i l => coeffMulElem hV''b (hA i l) (WkpU.partialElem u'' i) with hfA
  set fb : Fin d → WkpU d 1 2 (V ∩ W'') hV'' := fun i => coeffMulElem hV''b (hb i) u₁ with hfb
  set fc : Fin d → WkpU d 1 2 (V ∩ W'') hV'' :=
    fun i => coeffMulElem hV''b (hc i) (WkpU.partialElem u'' i) with hfc
  set fe : WkpU d 1 2 (V ∩ W'') hV'' := coeffMulElem hV''b he u₁ with hfe
  -- representatives on `V''`
  have hu₁c : (⇑u₁ : (Fin d → ℝ) → ℝ) =ᵐ[μU d (V ∩ W'')] ⇑u := WkpU.restrictTo_coe hV'' hV''V u
  have hpi : ∀ i, (⇑(WkpU.partialElem u'' i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d (V ∩ W'')] wdV u i :=
    fun i => WkpU.weakDeriv_restrictTo_ae hV'' hV''V u i
  have hfAc : ∀ i l, (⇑(fA i l) : (Fin d → ℝ) → ℝ) =ᵐ[μU d (V ∩ W'')]
      fun x => A i l x * wdV u i x := fun i l => by
    filter_upwards [coeffMulElem_coe hV''b (hA i l) (WkpU.partialElem u'' i), hpi i] with x h1 h2
    rw [h1, h2]
  have hfAk : ∀ i l, wdV (fA i l) k =ᵐ[μU d (V ∩ W'')]
      fun x => A i l x * wdV (WkpU.partialElem u'' i) k x
        + fderiv ℝ (A i l) x (Pi.single k 1) * (WkpU.partialElem u'' i) x :=
    fun i l => wdV_coeffMulElem hV''b (hA i l) (WkpU.partialElem u'' i) k
  have hfbc : ∀ i, (⇑(fb i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d (V ∩ W'')] fun x => b i x * u x :=
    fun i => by
      filter_upwards [coeffMulElem_coe hV''b (hb i) u₁, hu₁c] with x h1 h2
      rw [h1, h2]
  have hfbk : ∀ i, wdV (fb i) k =ᵐ[μU d (V ∩ W'')]
      fun x => b i x * w x + fderiv ℝ (b i) x (Pi.single k 1) * u'' x :=
    fun i => wdV_coeffMulElem hV''b (hb i) u₁ k
  have hfcc : ∀ i, (⇑(fc i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d (V ∩ W'')] fun x => c i x * wdV u i x :=
    fun i => by
      filter_upwards [coeffMulElem_coe hV''b (hc i) (WkpU.partialElem u'' i), hpi i] with x h1 h2
      rw [h1, h2]
  have hfck : ∀ i, wdV (fc i) k =ᵐ[μU d (V ∩ W'')]
      fun x => c i x * wdV (WkpU.partialElem u'' i) k x
        + fderiv ℝ (c i) x (Pi.single k 1) * (WkpU.partialElem u'' i) x :=
    fun i => wdV_coeffMulElem hV''b (hc i) (WkpU.partialElem u'' i) k
  have hfec : (⇑fe : (Fin d → ℝ) → ℝ) =ᵐ[μU d (V ∩ W'')] fun x => e x * u x := by
    filter_upwards [coeffMulElem_coe hV''b he u₁, hu₁c] with x h1 h2
    rw [h1, h2]
  have hfek : wdV fe k =ᵐ[μU d (V ∩ W'')]
      fun x => e x * w x + fderiv ℝ e x (Pi.single k 1) * u'' x :=
    wdV_coeffMulElem hV''b he u₁ k
  have hfFc : (⇑fF : (Fin d → ℝ) → ℝ) =ᵐ[μU d (V ∩ W'')] ⇑F := WkpU.restrictTo_coe hV'' hV''V F
  have hfGc : ∀ l, (⇑(fG l) : (Fin d → ℝ) → ℝ) =ᵐ[μU d (V ∩ W'')] ⇑(G l) := fun l =>
    WkpU.restrictTo_coe hV'' hV''V (G l)
  -- transfer of each term of the weak identity to `H` and discrete integration by parts
  have eA : ∀ h : ℝ, |h| ≤ δ → ∀ i l, ∫ x, A i l x * wdV u i x * wdV (z h) l x ∂(μU d V)
      = ∫ x, diffQuot h k (T (fA i l)) x * gl l x ∂(μU d H) := fun h hh i l =>
    (integral_mul_eq_of_shift hV hH hV'' hV''V hHN₃ hη₃N₃ (hfAc i l) (hTc (fA i l))
      (hsuppl h hh l) (hzl h hh l)).trans
      (integral_mul_neg_diffQuot_neg hH hinv h (WkpU.memLp (T (fA i l))) (hglL2 l))
  have eb : ∀ h : ℝ, |h| ≤ δ → ∀ i, ∫ x, b i x * u x * wdV (z h) i x ∂(μU d V)
      = ∫ x, diffQuot h k (T (fb i)) x * gl i x ∂(μU d H) := fun h hh i =>
    (integral_mul_eq_of_shift hV hH hV'' hV''V hHN₃ hη₃N₃ (hfbc i) (hTc (fb i))
      (hsuppl h hh i) (hzl h hh i)).trans
      (integral_mul_neg_diffQuot_neg hH hinv h (WkpU.memLp (T (fb i))) (hglL2 i))
  have ec : ∀ h : ℝ, |h| ≤ δ → ∀ i, ∫ x, c i x * wdV u i x * (z h) x ∂(μU d V)
      = ∫ x, diffQuot h k (T (fc i)) x * g₀ x ∂(μU d H) := fun h hh i =>
    (integral_mul_eq_of_shift hV hH hV'' hV''V hHN₃ hη₃N₃ (hfcc i) (hTc (fc i))
      (hsupp₀ h hh) (hz₀ h hh)).trans
      (integral_mul_neg_diffQuot_neg hH hinv h (WkpU.memLp (T (fc i))) hg₀L2)
  have ee : ∀ h : ℝ, |h| ≤ δ → ∫ x, e x * u x * (z h) x ∂(μU d V)
      = ∫ x, diffQuot h k (T fe) x * g₀ x ∂(μU d H) := fun h hh =>
    (integral_mul_eq_of_shift hV hH hV'' hV''V hHN₃ hη₃N₃ hfec (hTc fe)
      (hsupp₀ h hh) (hz₀ h hh)).trans
      (integral_mul_neg_diffQuot_neg hH hinv h (WkpU.memLp (T fe)) hg₀L2)
  have eF : ∀ h : ℝ, |h| ≤ δ → ∫ x, F x * (z h) x ∂(μU d V)
      = ∫ x, diffQuot h k (T fF) x * g₀ x ∂(μU d H) := fun h hh =>
    (integral_mul_eq_of_shift hV hH hV'' hV''V hHN₃ hη₃N₃ hfFc (hTc fF)
      (hsupp₀ h hh) (hz₀ h hh)).trans
      (integral_mul_neg_diffQuot_neg hH hinv h (WkpU.memLp (T fF)) hg₀L2)
  have eG : ∀ h : ℝ, |h| ≤ δ → ∀ l, ∫ x, G l x * wdV (z h) l x ∂(μU d V)
      = ∫ x, diffQuot h k (T (fG l)) x * gl l x ∂(μU d H) := fun h hh l =>
    (integral_mul_eq_of_shift hV hH hV'' hV''V hHN₃ hη₃N₃ (hfGc l) (hTc (fG l))
      (hsuppl h hh l) (hzl h hh l)).trans
      (integral_mul_neg_diffQuot_neg hH hinv h (WkpU.memLp (T (fG l))) (hglL2 l))
  -- the limits `h → 0`
  have hlimA : ∀ i l, Tendsto (fun h : ℝ => ∫ x, diffQuot h k (T (fA i l)) x * gl l x ∂(μU d H))
      (𝓝[≠] 0) (𝓝 (∫ x, wdV (T (fA i l)) k x * gl l x ∂(μU d H))) := fun i l =>
    tendsto_integral_diffQuot_mul hH hinv (T (fA i l)) (hglL2 l)
  have hlimb : ∀ i, Tendsto (fun h : ℝ => ∫ x, diffQuot h k (T (fb i)) x * gl i x ∂(μU d H))
      (𝓝[≠] 0) (𝓝 (∫ x, wdV (T (fb i)) k x * gl i x ∂(μU d H))) := fun i =>
    tendsto_integral_diffQuot_mul hH hinv (T (fb i)) (hglL2 i)
  have hlimc : ∀ i, Tendsto (fun h : ℝ => ∫ x, diffQuot h k (T (fc i)) x * g₀ x ∂(μU d H))
      (𝓝[≠] 0) (𝓝 (∫ x, wdV (T (fc i)) k x * g₀ x ∂(μU d H))) := fun i =>
    tendsto_integral_diffQuot_mul hH hinv (T (fc i)) hg₀L2
  have hlime : Tendsto (fun h : ℝ => ∫ x, diffQuot h k (T fe) x * g₀ x ∂(μU d H))
      (𝓝[≠] 0) (𝓝 (∫ x, wdV (T fe) k x * g₀ x ∂(μU d H))) :=
    tendsto_integral_diffQuot_mul hH hinv (T fe) hg₀L2
  have hlimF : Tendsto (fun h : ℝ => ∫ x, diffQuot h k (T fF) x * g₀ x ∂(μU d H))
      (𝓝[≠] 0) (𝓝 (∫ x, wdV (T fF) k x * g₀ x ∂(μU d H))) :=
    tendsto_integral_diffQuot_mul hH hinv (T fF) hg₀L2
  have hlimG : ∀ l, Tendsto (fun h : ℝ => ∫ x, diffQuot h k (T (fG l)) x * gl l x ∂(μU d H))
      (𝓝[≠] 0) (𝓝 (∫ x, wdV (T (fG l)) k x * gl l x ∂(μU d H))) := fun l =>
    tendsto_integral_diffQuot_mul hH hinv (T (fG l)) (hglL2 l)
  have hΦ : Tendsto (fun h : ℝ =>
      (∑ i, ∑ l, ∫ x, diffQuot h k (T (fA i l)) x * gl l x ∂(μU d H))
      + (∑ i, ∫ x, diffQuot h k (T (fb i)) x * gl i x ∂(μU d H))
      + (∑ i, ∫ x, diffQuot h k (T (fc i)) x * g₀ x ∂(μU d H))
      + ∫ x, diffQuot h k (T fe) x * g₀ x ∂(μU d H)) (𝓝[≠] 0)
      (𝓝 ((∑ i, ∑ l, ∫ x, wdV (T (fA i l)) k x * gl l x ∂(μU d H))
      + (∑ i, ∫ x, wdV (T (fb i)) k x * gl i x ∂(μU d H))
      + (∑ i, ∫ x, wdV (T (fc i)) k x * g₀ x ∂(μU d H))
      + ∫ x, wdV (T fe) k x * g₀ x ∂(μU d H))) :=
    (((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ => hlimA i l).add
      (tendsto_finsetSum _ fun i _ => hlimb i)).add
      (tendsto_finsetSum _ fun i _ => hlimc i)).add hlime
  have hΨ : Tendsto (fun h : ℝ =>
      (∫ x, diffQuot h k (T fF) x * g₀ x ∂(μU d H))
      + ∑ l, ∫ x, diffQuot h k (T (fG l)) x * gl l x ∂(μU d H)) (𝓝[≠] 0)
      (𝓝 ((∫ x, wdV (T fF) k x * g₀ x ∂(μU d H))
      + ∑ l, ∫ x, wdV (T (fG l)) k x * gl l x ∂(μU d H))) :=
    hlimF.add (tendsto_finsetSum _ fun l _ => hlimG l)
  have hδev : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ δ := by
    have h1 : Metric.closedBall (0 : ℝ) δ ∈ 𝓝[≠] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℝ) hδ)
    filter_upwards [h1] with h hh
    simpa [Real.dist_eq] using hh
  have hlimeq : (∑ i, ∑ l, ∫ x, wdV (T (fA i l)) k x * gl l x ∂(μU d H))
      + (∑ i, ∫ x, wdV (T (fb i)) k x * gl i x ∂(μU d H))
      + (∑ i, ∫ x, wdV (T (fc i)) k x * g₀ x ∂(μU d H))
      + ∫ x, wdV (T fe) k x * g₀ x ∂(μU d H)
      = (∫ x, wdV (T fF) k x * g₀ x ∂(μU d H))
      + ∑ l, ∫ x, wdV (T (fG l)) k x * gl l x ∂(μU d H) := by
    refine tendsto_nhds_unique hΦ (hΨ.congr' ?_)
    filter_upwards [hδev] with h hh
    have hid' := hid h hh
    unfold naturalForm naturalRHS at hid'
    simp only [eA h hh, eb h hh, ec h hh, ee h hh, eF h hh, eG h hh] at hid'
    exact hid'.symm
  -- symmetry of the mixed derivatives: `∂ᵢ(∂ₖu) = ∂ₖ(∂ᵢu)`
  have hsym : ∀ i, wdV w i =ᵐ[μU d (V ∩ W'')] wdV (WkpU.partialElem u'' i) k := fun i => by
    have h1 : IsWeakMultiDerivU (V ∩ W'') (fun _ : Fin 1 => k) u''.val
        (WkpU.partialElem u'' k).val :=
      WeakmultiderivU_spec _ u''.val (fun _ => k) (WkpU.hasWeakDeriv u'' 1 (by norm_num) _)
    have h2 : IsWeakMultiDerivU (V ∩ W'') (fun _ : Fin 1 => i) u''.val
        (WkpU.partialElem u'' i).val :=
      WeakmultiderivU_spec _ u''.val (fun _ => i) (WkpU.hasWeakDeriv u'' 1 (by norm_num) _)
    have h3 : IsWeakMultiDerivU (V ∩ W'') (fun _ : Fin 1 => k) (WkpU.partialElem u'' i).val
        (WkpU.weakDerivClass (WkpU.partialElem u'' i) 1 le_rfl (fun _ => k)) :=
      WeakmultiderivU_spec _ _ (fun _ => k) (WkpU.hasWeakDeriv (WkpU.partialElem u'' i) 1 le_rfl _)
    exact WeakmultiderivU_unique hV'' (fun _ => i) w.val (WkpU.hasWeakDeriv w 1 le_rfl _) _
      (isWeakMultiDerivU_swap_first_order k i h1 h2 h3)
  -- integrability on `V''`
  have hint : ∀ (a : (Fin d → ℝ) → ℝ), Continuous a → ∀ {X : (Fin d → ℝ) → ℝ},
      MemLp X 2 (μU d (V ∩ W'')) → ∀ {θ : (Fin d → ℝ) → ℝ}, MemLp θ 2 (μU d (V ∩ W'')) →
      Integrable (fun x => a x * X x * θ x) (μU d (V ∩ W'')) :=
    fun a ha X hX θ hθ => (memLp_cont_mul_of_memLp hV'' hV''b ha hX).integrable_mul hθ
  have hvL2 : MemLp (⇑v) 2 (μU d (V ∩ W'')) := WkpU.memLp v
  have hdvL2 : ∀ l, MemLp (wdV v l) 2 (μU d (V ∩ W'')) := fun l =>
    WkpU.weakDeriv_memLp v 1 le_rfl _
  have hwL2 : MemLp (⇑w) 2 (μU d (V ∩ W'')) := WkpU.memLp w
  have hdwL2 : ∀ i, MemLp (wdV w i) 2 (μU d (V ∩ W'')) := fun i =>
    WkpU.weakDeriv_memLp w 1 le_rfl _
  have hpiL2 : ∀ i, MemLp (⇑(WkpU.partialElem u'' i)) 2 (μU d (V ∩ W'')) := fun i =>
    WkpU.memLp (WkpU.partialElem u'' i)
  have hu''L2 : MemLp (⇑u'') 2 (μU d (V ∩ W'')) := WkpU.memLp u₁
  -- back to `V''`
  have cA : ∀ i l, ∫ x, wdV (T (fA i l)) k x * gl l x ∂(μU d H)
      = (∫ x, A i l x * wdV w i x * wdV v l x ∂(μU d (V ∩ W'')))
        + ∫ x, fderiv ℝ (A i l) x (Pi.single k 1) * (WkpU.partialElem u'' i) x * wdV v l x
          ∂(μU d (V ∩ W'')) := fun i l => by
    refine (integral_wdV_mul_indicator_eq hV'' hW'' hV''H hN₃W'' hN₃ hη₃N₃ (hfAk i l)
      (hTk (fA i l)) (hθlN l) (hθlV l)).trans ?_
    rw [← integral_add (hint _ (hA i l).continuous (hdwL2 i) (hdvL2 l))
      (hint _ (continuous_partial (hA i l) k) (hpiL2 i) (hdvL2 l))]
    refine integral_congr_ae ?_
    filter_upwards [hsym i] with x hx
    simp only [hx]
    ring
  have cb : ∀ i, ∫ x, wdV (T (fb i)) k x * gl i x ∂(μU d H)
      = (∫ x, b i x * w x * wdV v i x ∂(μU d (V ∩ W'')))
        + ∫ x, fderiv ℝ (b i) x (Pi.single k 1) * u'' x * wdV v i x ∂(μU d (V ∩ W'')) :=
    fun i => by
      refine (integral_wdV_mul_indicator_eq hV'' hW'' hV''H hN₃W'' hN₃ hη₃N₃ (hfbk i)
        (hTk (fb i)) (hθlN i) (hθlV i)).trans ?_
      rw [← integral_add (hint _ (hb i).continuous hwL2 (hdvL2 i))
        (hint _ (continuous_partial (hb i) k) hu''L2 (hdvL2 i))]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      beta_reduce
      ring
  have cc : ∀ i, ∫ x, wdV (T (fc i)) k x * g₀ x ∂(μU d H)
      = (∫ x, c i x * wdV w i x * v x ∂(μU d (V ∩ W'')))
        + ∫ x, fderiv ℝ (c i) x (Pi.single k 1) * (WkpU.partialElem u'' i) x * v x
          ∂(μU d (V ∩ W'')) := fun i => by
    refine (integral_wdV_mul_indicator_eq hV'' hW'' hV''H hN₃W'' hN₃ hη₃N₃ (hfck i)
      (hTk (fc i)) hθ₀N hθ₀V).trans ?_
    rw [← integral_add (hint _ (hc i).continuous (hdwL2 i) hvL2)
      (hint _ (continuous_partial (hc i) k) (hpiL2 i) hvL2)]
    refine integral_congr_ae ?_
    filter_upwards [hsym i] with x hx
    simp only [hx]
    ring
  have ce : ∫ x, wdV (T fe) k x * g₀ x ∂(μU d H)
      = (∫ x, e x * w x * v x ∂(μU d (V ∩ W'')))
        + ∫ x, fderiv ℝ e x (Pi.single k 1) * u'' x * v x ∂(μU d (V ∩ W'')) := by
    refine (integral_wdV_mul_indicator_eq hV'' hW'' hV''H hN₃W'' hN₃ hη₃N₃ hfek
      (hTk fe) hθ₀N hθ₀V).trans ?_
    rw [← integral_add (hint _ he.continuous hwL2 hvL2)
      (hint _ (continuous_partial he k) hu''L2 hvL2)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    ring
  have cF : ∫ x, wdV (T fF) k x * g₀ x ∂(μU d H)
      = ∫ x, wdV fF k x * v x ∂(μU d (V ∩ W'')) :=
    integral_wdV_mul_indicator_eq hV'' hW'' hV''H hN₃W'' hN₃ hη₃N₃ (ae_eq_refl (wdV fF k))
      (hTk fF) hθ₀N hθ₀V
  have cG : ∀ l, ∫ x, wdV (T (fG l)) k x * gl l x ∂(μU d H)
      = ∫ x, wdV (fG l) k x * wdV v l x ∂(μU d (V ∩ W'')) := fun l =>
    integral_wdV_mul_indicator_eq hV'' hW'' hV''H hN₃W'' hN₃ hη₃N₃ (ae_eq_refl (wdV (fG l) k))
      (hTk (fG l)) (hθlN l) (hθlV l)
  -- the derived data
  have hdF : ∫ x, (derivedF hV'' hc he fF u'' k : (Fin d → ℝ) → ℝ) x * v x ∂(μU d (V ∩ W''))
      = (∫ x, wdV fF k x * v x ∂(μU d (V ∩ W'')))
        - (∑ i, ∫ x, fderiv ℝ (c i) x (Pi.single k 1) * (WkpU.partialElem u'' i) x * v x
            ∂(μU d (V ∩ W'')))
        - ∫ x, fderiv ℝ e x (Pi.single k 1) * u'' x * v x ∂(μU d (V ∩ W'')) := by
    have h1 : (fun x => (derivedF hV'' hc he fF u'' k : (Fin d → ℝ) → ℝ) x * v x)
        =ᵐ[μU d (V ∩ W'')] fun x => wdV fF k x * v x
          - (∑ i, fderiv ℝ (c i) x (Pi.single k 1) * (WkpU.partialElem u'' i) x * v x)
          - fderiv ℝ e x (Pi.single k 1) * u'' x * v x := by
      filter_upwards [derivedF_coe hV'' hc he fF u'' k] with x hx
      rw [hx, sub_mul, sub_mul, Finset.sum_mul]
    have i1 : Integrable (fun x => wdV fF k x * v x) (μU d (V ∩ W'')) :=
      (WkpU.weakDeriv_memLp fF 1 le_rfl _).integrable_mul hvL2
    have i2 : ∀ i, Integrable (fun x => fderiv ℝ (c i) x (Pi.single k 1)
        * (WkpU.partialElem u'' i) x * v x) (μU d (V ∩ W'')) := fun i =>
      hint _ (continuous_partial (hc i) k) (hpiL2 i) hvL2
    have i2' : Integrable (fun x => ∑ i, fderiv ℝ (c i) x (Pi.single k 1)
        * (WkpU.partialElem u'' i) x * v x) (μU d (V ∩ W'')) :=
      integrable_finsetSum _ fun i _ => i2 i
    have i3 : Integrable (fun x => fderiv ℝ e x (Pi.single k 1) * u'' x * v x)
        (μU d (V ∩ W'')) := hint _ (continuous_partial he k) hu''L2 hvL2
    have i12 : Integrable (fun x => wdV fF k x * v x
        - ∑ i, fderiv ℝ (c i) x (Pi.single k 1) * (WkpU.partialElem u'' i) x * v x)
        (μU d (V ∩ W'')) := i1.sub i2'
    rw [integral_congr_ae h1, integral_sub i12 i3, integral_sub i1 i2',
      integral_finsetSum _ fun i _ => i2 i]
  have hdG : ∀ l, ∫ x, (derivedG hV'' hA hb fG u'' k l : (Fin d → ℝ) → ℝ) x * wdV v l x
        ∂(μU d (V ∩ W''))
      = (∫ x, wdV (fG l) k x * wdV v l x ∂(μU d (V ∩ W'')))
        - (∑ i, ∫ x, fderiv ℝ (A i l) x (Pi.single k 1) * (WkpU.partialElem u'' i) x * wdV v l x
            ∂(μU d (V ∩ W'')))
        - ∫ x, fderiv ℝ (b l) x (Pi.single k 1) * u'' x * wdV v l x ∂(μU d (V ∩ W'')) :=
    fun l => by
      have h1 : (fun x => (derivedG hV'' hA hb fG u'' k l : (Fin d → ℝ) → ℝ) x * wdV v l x)
          =ᵐ[μU d (V ∩ W'')] fun x => wdV (fG l) k x * wdV v l x
            - (∑ i, fderiv ℝ (A i l) x (Pi.single k 1) * (WkpU.partialElem u'' i) x * wdV v l x)
            - fderiv ℝ (b l) x (Pi.single k 1) * u'' x * wdV v l x := by
        filter_upwards [derivedG_coe hV'' hA hb fG u'' k l] with x hx
        rw [hx, sub_mul, sub_mul, Finset.sum_mul]
      have i1 : Integrable (fun x => wdV (fG l) k x * wdV v l x) (μU d (V ∩ W'')) :=
        (WkpU.weakDeriv_memLp (fG l) 1 le_rfl _).integrable_mul (hdvL2 l)
      have i2 : ∀ i, Integrable (fun x => fderiv ℝ (A i l) x (Pi.single k 1)
          * (WkpU.partialElem u'' i) x * wdV v l x) (μU d (V ∩ W'')) := fun i =>
        hint _ (continuous_partial (hA i l) k) (hpiL2 i) (hdvL2 l)
      have i2' : Integrable (fun x => ∑ i, fderiv ℝ (A i l) x (Pi.single k 1)
          * (WkpU.partialElem u'' i) x * wdV v l x) (μU d (V ∩ W'')) :=
        integrable_finsetSum _ fun i _ => i2 i
      have i3 : Integrable (fun x => fderiv ℝ (b l) x (Pi.single k 1) * u'' x * wdV v l x)
          (μU d (V ∩ W'')) := hint _ (continuous_partial (hb l) k) hu''L2 (hdvL2 l)
      have i12 : Integrable (fun x => wdV (fG l) k x * wdV v l x
          - ∑ i, fderiv ℝ (A i l) x (Pi.single k 1) * (WkpU.partialElem u'' i) x * wdV v l x)
          (μU d (V ∩ W'')) := i1.sub i2'
      rw [integral_congr_ae h1, integral_sub i12 i3, integral_sub i1 i2',
        integral_finsetSum _ fun i _ => i2 i]
  -- assembly
  have hcomm : ∑ l, ∑ i, ∫ x, fderiv ℝ (A i l) x (Pi.single k 1) * (WkpU.partialElem u'' i) x
        * wdV v l x ∂(μU d (V ∩ W''))
      = ∑ i, ∑ l, ∫ x, fderiv ℝ (A i l) x (Pi.single k 1) * (WkpU.partialElem u'' i) x
        * wdV v l x ∂(μU d (V ∩ W'')) := Finset.sum_comm
  simp only [cA, cb, cc, ce, cF, cG, Finset.sum_add_distrib] at hlimeq
  unfold naturalForm naturalRHS
  simp only [hdF, hdG, Finset.sum_sub_distrib]
  linarith [hlimeq, hcomm]
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/LocalDirichletWeakSolution.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+} {V : Set (Fin d → ℝ)}
section Basic
/-- **Local Dirichlet weak solution**: the natural weak identity holds for every zero-trace test
function `v ∈ W₀^{1,2}(V)` vanishing a.e. outside a compact subset of `W`. -/
def IsLocalDirichletWeakSolution (hV : IsOpen V) (W : Set (Fin d → ℝ))
    (A : Fin d → Fin d → (Fin d → ℝ) → ℝ) (b c : Fin d → (Fin d → ℝ) → ℝ)
    (e F : (Fin d → ℝ) → ℝ) (G : Fin d → (Fin d → ℝ) → ℝ) (u : WkpU d 1 2 V hV) : Prop :=
  ∀ v : WkpU d 1 2 V hV, VanishesOutsideCompact hV W v → v ∈ WkpU0 d 1 2 V hV →
    naturalForm hV A b c e u v = naturalRHS hV F G v
variable {hV : IsOpen V} {W : Set (Fin d → ℝ)} {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
  {b c : Fin d → (Fin d → ℝ) → ℝ} {e F : (Fin d → ℝ) → ℝ} {G : Fin d → (Fin d → ℝ) → ℝ}
  {u : WkpU d 1 2 V hV}
end Basic
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/DerivedWeakIdentityC1.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+}
variable {V H W : Set (Fin d → ℝ)} {k : Fin d}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/DirichletFlatChartHk.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+}
variable {V H W : Set (Fin d → ℝ)} {k : Fin d}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/DirichletFlatChartHkCk.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+}
variable {V H W : Set (Fin d → ℝ)}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/NormalSecondDerivChart.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/NormalSecondDerivChartSobolev.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HigherRegularityFlatChart.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/LocalNaturalWeakSolution.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
variable {d : ℕ+} {V : Set (Fin d → ℝ)}
variable {hV : IsOpen V} {W : Set (Fin d → ℝ)} {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
  {b c : Fin d → (Fin d → ℝ) → ℝ} {e F : (Fin d → ℝ) → ℝ} {G : Fin d → (Fin d → ℝ) → ℝ}
  {u : WkpU d 1 2 V hV}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/ZeroElement.lean` -/
namespace Library
open MeasureTheory ENNReal
variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletLaplaceInteriorRegularity.lean` -/
namespace Library
open MeasureTheory Sobolev Set
open scoped InnerProductSpace ENNReal ContDiff
namespace Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Elliptic
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletLaplaceFlatChart.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Elliptic
variable {m : ℕ} {Ω : Set (EN m)} (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω)
  (hg : ContDiff ℝ ∞ c.g)
end Elliptic
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletLaplaceFlatChartC1.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Elliptic
variable {m : ℕ} {Ω : Set (EN m)} (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω)
  (hg : ContDiff ℝ 1 c.g)
end Elliptic
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletRegularityClosedGraph.lean` -/
namespace Library
open MeasureTheory Sobolev Filter Topology
open scoped InnerProductSpace ENNReal
namespace Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
namespace DirichletClosedGraph
variable (hU) in
/-- The pairs `(F, v) ∈ Hˢ(U) × H¹(U)` with `v ∈ H¹₀(U)` and `a_K(v, φ) = ⟪F, φ⟫` for all
`φ ∈ H¹₀(U)`. -/
def solutionPairs (s : ℕ) (K : ℝ) : Submodule ℝ (HkU d s U hU × HkU d 1 U hU) where
  carrier := {p | p.2 ∈ H1U0 d U hU ∧
    ∀ φ ∈ H1U0 d U hU, helmholtzForm K p.2 φ = ⟪WkpU.toLp p.1, WkpU.toLp φ⟫_ℝ}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, fun φ _ => ?_⟩
    have h0 : WkpU.toLp (0 : HkU d s U hU) = 0 := WkpU.toLpₗ.map_zero
    simp only [Prod.snd_zero, Prod.fst_zero, h0, inner_zero_left]
    rw [← zero_smul ℝ (0 : HkU d 1 U hU), helmholtzForm_smul_left, zero_mul]
  add_mem' := by
    rintro p q ⟨hp0, hp⟩ ⟨hq0, hq⟩
    refine ⟨Submodule.add_mem _ hp0 hq0, fun φ hφ => ?_⟩
    simp only [Prod.snd_add, Prod.fst_add, helmholtzForm_add_left, WkpU.toLp_add, inner_add_left,
      hp φ hφ, hq φ hφ]
  smul_mem' := by
    rintro c p ⟨hp0, hp⟩
    refine ⟨Submodule.smul_mem _ c hp0, fun φ hφ => ?_⟩
    simp only [Prod.smul_snd, Prod.smul_fst, helmholtzForm_smul_left, WkpU.toLp_smul,
      real_inner_smul_left, hp φ hφ]
variable (hU) in
/-- `p` belongs to `solutionPairs hU s K` if and only if `p.2` belongs to `H1U0 d U hU` and for
every `φ ∈ H1U0 d U hU`, `helmholtzForm K p.2 φ` equals `⟪WkpU.toLp p.1, WkpU.toLp φ⟫_ℝ`. -/
theorem mem_solutionPairs_iff {s : ℕ} {K : ℝ} (p : HkU d s U hU × HkU d 1 U hU) :
    p ∈ solutionPairs hU s K ↔ p.2 ∈ H1U0 d U hU ∧
      ∀ φ ∈ H1U0 d U hU, helmholtzForm K p.2 φ = ⟪WkpU.toLp p.1, WkpU.toLp φ⟫_ℝ := Iff.rfl
variable (hU) in
/-- The solution pairs form a closed subspace. -/
theorem isClosed_solutionPairs (s : ℕ) (K : ℝ) :
    IsClosed ((solutionPairs hU s K : Submodule ℝ _) : Set (HkU d s U hU × HkU d 1 U hU)) := by
  have hset : ((solutionPairs hU s K : Submodule ℝ _) : Set (HkU d s U hU × HkU d 1 U hU)) =
      (Prod.snd ⁻¹' ((H1U0 d U hU : Submodule ℝ (HkU d 1 U hU)) : Set (HkU d 1 U hU))) ∩
      ⋂ φ ∈ H1U0 d U hU,
        {p : HkU d s U hU × HkU d 1 U hU |
          helmholtzForm K p.2 φ = ⟪WkpU.toLp p.1, WkpU.toLp φ⟫_ℝ} := by
    ext p
    simp only [SetLike.mem_coe, mem_solutionPairs_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, Set.mem_setOf_eq]
  rw [hset]
  refine (WkpU0.isClosed.preimage continuous_snd).inter (isClosed_biInter fun φ _ => ?_)
  refine isClosed_eq ?_ ?_
  · exact (((helmholtzBilin (hU := hU) K).flip φ).continuous).comp continuous_snd
  · exact ((WkpU.toLpCLM (hU := hU)).continuous.comp continuous_fst).inner continuous_const
/-- `solutionPairs hU s K` is complete. -/
instance instCompleteSpaceSolutionPairs (s : ℕ) (K : ℝ) :
    CompleteSpace (solutionPairs hU s K) :=
  (isClosed_solutionPairs hU s K).completeSpace_coe
variable {s : ℕ} {K : ℝ}
end DirichletClosedGraph
end Elliptic
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletLaplaceCkDomain.lean` -/
namespace Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Elliptic
variable {m : ℕ} {Ω : Set (EN m)} (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω)
end Elliptic
end Library

end
