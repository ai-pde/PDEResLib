import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density

/-! # The weak bilinear product rule used for quadratic moments -/

open Filter MeasureTheory PDEResLib Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [CompleteSpace F]
  [CompleteSpace G] in
/-- Convergence in `L²` of two factors passes to the integral of their product against a test
function. -/
private theorem tendsto_bilin_integral_with_test (B : F →L[ℝ] G →L[ℝ] ℝ)
    {p : ℕ → E → F} {q : ℕ → E → G} {f : E → F} {g : E → G}
    (hp : ∀ n, MemLp (p n) 2 μ) (hq : ∀ n, MemLp (q n) 2 μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hP : Tendsto (fun n ↦ eLpNorm (p n - f) 2 μ) atTop (𝓝 0))
    (hQ : Tendsto (fun n ↦ eLpNorm (q n - g) 2 μ) atTop (𝓝 0))
    {θ : E → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ) :
    Tendsto (fun n ↦ ∫ x, θ x * B (p n x) (q n x) ∂μ) atTop
      (𝓝 (∫ x, θ x * B (f x) (g x) ∂μ)) := by
  obtain ⟨C, hC⟩ := hθc.exists_bound_of_continuous hθ
  have hThetaLp : MemLp θ ⊤ μ := memLp_top_of_bound hθ.aestronglyMeasurable C (ae_of_all _ hC)
  let a (n : ℕ) (x : E) := θ x • p n x
  let b (x : E) := θ x • f x
  have ha (n : ℕ) : MemLp (a n) 2 μ := hThetaLp.smul (hp n)
  have hb : MemLp b 2 μ := hThetaLp.smul hf
  have ht : Tendsto (fun n ↦ eLpNorm (a n - b) 2 μ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_ae_le_mul C
      (fun n ↦ ((ha n).sub hb).aestronglyMeasurable) (fun n ↦ ae_of_all _ fun x ↦ ?_) hP
    change ‖θ x • p n x - θ x • f x‖ ≤ C * ‖p n x - f x‖
    rw [← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  simpa only [a, b, map_smul, smul_apply, smul_eq_mul] using
    tendsto_integral_bilin_of_tendsto_eLpNorm B ha hb hq hg ht hQ

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Convergence in `L²` of the first derivatives of test functions gives convergence of the
directional derivatives. -/
private theorem tendsto_weakFDeriv_of_testApprox {f : E → F}
    {φ : ℕ → 𝓓((⊤ : Opens E), F)} (d : E)
    (hφ : Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ 1 (φ n) x -
      weakIteratedFDeriv μ ⊤ 1 f x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ fderiv ℝ (φ n) x d - weakFDeriv μ ⊤ f x d) 2 μ)
      atTop (𝓝 0) := by
  have hlim := ENNReal.Tendsto.const_mul hφ (Or.inr (ENNReal.ofReal_ne_top (r := ‖d‖)))
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hφ.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hm := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) F (fun _ ↦ d)).continuous
    |>.comp_aestronglyMeasurable
    (aestronglyMeasurable_of_eLpNorm_ne_top (hn.trans ENNReal.one_lt_top).ne)
  have hm' : AEStronglyMeasurable
      (fun x ↦ fderiv ℝ (φ n) x d - weakFDeriv μ ⊤ f x d) μ := by
    simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply,
      sub_apply, iteratedFDeriv_one_apply, ← weakFDeriv_apply] using hm
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm' (ae_of_all _ fun x ↦ ?_) 2
  have h := (iteratedFDeriv ℝ 1 (φ n) x - weakIteratedFDeriv μ ⊤ 1 f x).le_opNorm
    (fun _ ↦ d)
  simpa only [sub_apply, Fin.prod_univ_one, iteratedFDeriv_one_apply,
    ← weakFDeriv_apply, mul_comm ‖d‖] using h

/-- A continuous bilinear velocity pairing obeys the spatial product
rule on two Hilbert-energy Sobolev inputs. The product and its weak
derivative are initially interpreted in L¹. -/
theorem hasWeakLineDeriv_bilin_of_memWkp (B : F →L[ℝ] G →L[ℝ] ℝ)
    {f : E → F} {g : E → G} (hf : MemWkp μ ⊤ 2 1 f) (hg : MemWkp μ ⊤ 2 1 g) (d : E) :
    HasWeakLineDeriv μ ⊤ (fun x ↦ B (f x) (g x)) d
      (fun x ↦ B (weakFDeriv μ ⊤ f x d) (g x) + B (f x) (weakFDeriv μ ⊤ g x d)) := by
  let F' (x : E) := weakFDeriv μ ⊤ f x d
  let G' (x : E) := weakFDeriv μ ⊤ g x d
  have hF : MemLp f 2 μ := by simpa only [restrict_top_eq] using hf.memLp
  have hG : MemLp g 2 μ := by simpa only [restrict_top_eq] using hg.memLp
  have hF' : MemLp F' 2 μ := by
    simpa only [restrict_top_eq, F', Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ F d).comp_memLp' (hf.memLp_weakFDeriv le_rfl)
  have hG' : MemLp G' 2 μ := by
    simpa only [restrict_top_eq, G', Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ G d).comp_memLp' (hg.memLp_weakFDeriv le_rfl)
  have hB : Integrable (fun x ↦ B (f x) (g x)) μ := (integrable_bilin_of_memLp B hF hG).1
  have hB' : Integrable (fun x ↦ B (F' x) (g x) + B (f x) (G' x)) μ :=
    (integrable_bilin_of_memLp B hF' hG).1.add (integrable_bilin_of_memLp B hF hG').1
  rw [hasWeakLineDeriv_iff_integral]
  have hBi : IntegrableOn (fun x ↦ B (f x) (g x)) (⊤ : Opens E) μ := hB.integrableOn
  have hBi' : IntegrableOn (fun x ↦ B (F' x) (g x) + B (f x) (G' x)) (⊤ : Opens E) μ :=
    hB'.integrableOn
  refine ⟨hBi.locallyIntegrableOn, hBi'.locallyIntegrableOn, fun η ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hf.exists_testFunction_tendsto (by norm_num) (by norm_num)
  obtain ⟨ψ, hψ⟩ := hg.exists_testFunction_tendsto (by norm_num) (by norm_num)
  let p (n : ℕ) := (φ n : E → F)
  let q (n : ℕ) := (ψ n : E → G)
  let p' (n : ℕ) (x : E) := fderiv ℝ (p n) x d
  let q' (n : ℕ) (x : E) := fderiv ℝ (q n) x d
  have hp (n : ℕ) : MemLp (p n) 2 μ :=
    (φ n).contDiff.continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport
  have hq (n : ℕ) : MemLp (q n) 2 μ :=
    (ψ n).contDiff.continuous.memLp_of_hasCompactSupport (ψ n).hasCompactSupport
  have hp' (n : ℕ) : MemLp (p' n) 2 μ := by
    apply Continuous.memLp_of_hasCompactSupport
    · exact ((φ n).contDiff.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
    · exact (φ n).hasCompactSupport.fderiv_apply ℝ d
  have hq' (n : ℕ) : MemLp (q' n) 2 μ := by
    apply Continuous.memLp_of_hasCompactSupport
    · exact ((ψ n).contDiff.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
    · exact (ψ n).hasCompactSupport.fderiv_apply ℝ d
  have hfD := (hf.memLp_weakIteratedFDeriv (j := 0) (by simp)).aestronglyMeasurable
  have hgD := (hg.memLp_weakIteratedFDeriv (j := 0) (by simp)).aestronglyMeasurable
  rw [restrict_top_eq] at hfD hgD
  have hP : Tendsto (fun n ↦ eLpNorm (p n - f) 2 μ) atTop (𝓝 0) := by
    refine (hφ 0 (by simp)).congr fun n ↦ ?_
    have hm := ((φ n).contDiff.continuous_iteratedFDeriv (m := 0) (by simp)).aestronglyMeasurable
      (μ := μ)
    refine eLpNorm_congr_norm_ae (hm.sub hfD)
      ((hp n).aestronglyMeasurable.sub hF.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [iteratedFDeriv_zero_eq_comp, weakIteratedFDeriv_zero, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]
    rfl
  have hQ : Tendsto (fun n ↦ eLpNorm (q n - g) 2 μ) atTop (𝓝 0) := by
    refine (hψ 0 (by simp)).congr fun n ↦ ?_
    have hm := ((ψ n).contDiff.continuous_iteratedFDeriv (m := 0) (by simp)).aestronglyMeasurable
      (μ := μ)
    refine eLpNorm_congr_norm_ae (hm.sub hgD)
      ((hq n).aestronglyMeasurable.sub hG.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [iteratedFDeriv_zero_eq_comp, weakIteratedFDeriv_zero, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]
    rfl
  have hP' : Tendsto (fun n ↦ eLpNorm (p' n - F') 2 μ) atTop (𝓝 0) :=
    tendsto_weakFDeriv_of_testApprox d (hφ 1 le_rfl)
  have hQ' : Tendsto (fun n ↦ eLpNorm (q' n - G') 2 μ) atTop (𝓝 0) :=
    tendsto_weakFDeriv_of_testApprox d (hψ 1 le_rfl)
  let θ (x : E) := fderiv ℝ η x d
  have hθ : Continuous θ :=
    (η.contDiff.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hθc : HasCompactSupport θ := η.hasCompactSupport.fderiv_apply ℝ d
  have ht := tendsto_bilin_integral_with_test B hp hq hF hG hP hQ hθ hθc
  have ht₁ := tendsto_bilin_integral_with_test B hp' hq hF' hG hP' hQ
    η.contDiff.continuous η.hasCompactSupport
  have ht₂ := tendsto_bilin_integral_with_test B hp hq' hF hG' hP hQ'
    η.contDiff.continuous η.hasCompactSupport
  have hEq (n : ℕ) : (∫ x, θ x * B (p n x) (q n x) ∂μ) =
      -((∫ x, η x * B (p' n x) (q n x) ∂μ) + ∫ x, η x * B (p n x) (q' n x) ∂μ) := by
    let h (x : E) := B (p n x) (q n x)
    have hh : ContDiff ℝ 1 h :=
      ((B.contDiff.comp ((φ n).contDiff.of_le (by simp))).clm_apply
        ((ψ n).contDiff.of_le (by simp)))
    have hw := (hasWeakFDeriv_of_contDiff (μ := μ) (Ω := (⊤ : Opens E)) hh).hasWeakLineDeriv d
    have he : (fun x ↦ fderiv ℝ h x d) =
        fun x ↦ B (p' n x) (q n x) + B (p n x) (q' n x) := by
      funext x
      have hp := ((φ n).contDiff.differentiable (by simp) x).hasFDerivAt
      have hq := ((ψ n).contDiff.differentiable (by simp) x).hasFDerivAt
      have hD := (B.hasFDerivAt.comp x hp).clm_apply hq
      have he := congrArg (fun L : E →L[ℝ] ℝ ↦ L d) hD.fderiv
      simpa only [h, p, q, p', q', Function.comp_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_comm] using he
    have hh := ((hasWeakLineDeriv_iff_integral.mp hw).2.2 η)
    change (∫ x, θ x * B (p n x) (q n x) ∂μ) =
      -∫ x, η x * fderiv ℝ h x d ∂μ at hh
    have he' : (∫ x, η x * fderiv ℝ h x d ∂μ) =
      ∫ x, η x * B (p' n x) (q n x) + η x * B (p n x) (q' n x) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        change η x * fderiv ℝ h x d = _
        rw [congrFun he x, mul_add])
    rw [he'] at hh
    obtain ⟨C, hC⟩ := η.hasCompactSupport.exists_bound_of_continuous η.contDiff.continuous
    have h₁ : Integrable (fun x ↦ η x * B (p' n x) (q n x)) μ :=
      (integrable_bilin_of_memLp B (hp' n) (hq n)).1.bdd_mul
        η.contDiff.continuous.aestronglyMeasurable (ae_of_all _ hC)
    have h₂ : Integrable (fun x ↦ η x * B (p n x) (q' n x)) μ :=
      (integrable_bilin_of_memLp B (hp n) (hq' n)).1.bdd_mul
        η.contDiff.continuous.aestronglyMeasurable (ae_of_all _ hC)
    rwa [integral_add h₁ h₂] at hh
  have hlim := tendsto_nhds_unique ht ((ht₁.add ht₂).neg.congr fun n ↦ (hEq n).symm)
  change (∫ x, θ x * B (f x) (g x) ∂μ) = -∫ x, η x * (B (F' x) (g x) + B (f x) (G' x)) ∂μ
  simp only [mul_add]
  obtain ⟨C, hC⟩ := η.hasCompactSupport.exists_bound_of_continuous η.contDiff.continuous
  have h₁ : Integrable (fun x ↦ η x * B (F' x) (g x)) μ :=
    (integrable_bilin_of_memLp B hF' hG).1.bdd_mul η.contDiff.continuous.aestronglyMeasurable
      (ae_of_all _ hC)
  have h₂ : Integrable (fun x ↦ η x * B (f x) (G' x)) μ :=
    (integrable_bilin_of_memLp B hF hG').1.bdd_mul η.contDiff.continuous.aestronglyMeasurable
      (ae_of_all _ hC)
  rwa [integral_add h₁ h₂]

end KineticTheory.Boltzmann
