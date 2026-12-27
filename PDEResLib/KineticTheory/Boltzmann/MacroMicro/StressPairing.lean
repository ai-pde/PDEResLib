import PDEResLib.KineticTheory.Boltzmann.MacroMicro.MomentumStress
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.IntegrationByParts

/-! # The momentum stress pairing on the spatial Sobolev space -/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ContDiff ENNReal LineDeriv SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [μ.HasTemperateGrowth]

omit [μ.HasTemperateGrowth] in
/-- Sobolev density gives simultaneous approximation of every
directional derivative by derivatives of Schwartz functions. -/
private theorem exists_schwartz_weakFDeriv_approximation {g : E → ℝ}
    (hg : MemWkp μ ⊤ 2 1 g) :
    ∃ Φ : ℕ → 𝓢(E, ℝ), ∀ d : E,
      Tendsto (fun n => eLpNorm (((∂_{d} (Φ n) : 𝓢(E, ℝ)) : E → ℝ) -
        fun x => weakFDeriv μ ⊤ g x d) 2 μ) atTop (𝓝 0) := by
  obtain ⟨φ, hφ⟩ := hg.exists_testFunction_tendsto (by norm_num) (by norm_num)
  let Φ (n : ℕ) := (φ n).hasCompactSupport.toSchwartzMap (φ n).contDiff
  refine ⟨Φ, fun d => ?_⟩
  let A (n : ℕ) (x : E) := iteratedFDeriv ℝ 1 (φ n) x
  let B (x : E) := weakIteratedFDeriv μ ⊤ 1 g x
  have h₁ : Tendsto (fun n => eLpNorm (A n - B) 2 μ) atTop (𝓝 0) := by
    exact hφ 1 le_rfl
  have hAm (n : ℕ) : AEStronglyMeasurable (A n) μ :=
    ((φ n).contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
  have hBm : AEStronglyMeasurable B μ :=
    (hg.memLp_weakIteratedFDeriv_top le_rfl).aestronglyMeasurable
  have hraw : Tendsto (fun n => eLpNormWithoutMeasurability (fun x => A n x - B x) 2 μ)
      atTop (𝓝 0) := by
    have he (n : ℕ) : eLpNormWithoutMeasurability (fun x => A n x - B x) 2 μ =
        eLpNorm (A n - B) 2 μ :=
      eLpNormWithoutMeasurability_eq ((hAm n).sub hBm)
    simpa only [he] using h₁
  have h := tendsto_eLpNorm_apply_sub (D := A) (D₀ := B) (fun _ : Fin 1 => d) hraw
  have e (n : ℕ) (x : E) : (∂_{d} (Φ n)) x = iteratedFDeriv ℝ 1 (φ n) x (fun _ => d) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, iteratedFDeriv_one_apply]
    rfl
  have eA (n : ℕ) : (fun x => A n x (fun _ : Fin 1 => d)) = (∂_{d} (Φ n) : 𝓢(E, ℝ)) :=
    funext fun x => (e n x).symm
  have eB : (fun x => B x (fun _ : Fin 1 => d)) = fun x => weakFDeriv μ ⊤ g x d :=
    funext fun x => (weakFDeriv_apply g x d).symm
  have hm : AEStronglyMeasurable (fun x => weakFDeriv μ ⊤ g x d) μ := by
    have hgD : AEStronglyMeasurable (weakFDeriv μ ⊤ g) μ := by
      simpa only [restrict_top_eq] using (hg.memLp_weakFDeriv le_rfl).aestronglyMeasurable
    exact (ContinuousLinearMap.apply ℝ ℝ d).continuous.comp_aestronglyMeasurable hgD
  refine h.congr fun n => ?_
  rw [eA n, eB, eLpNormWithoutMeasurability_eq ((∂_{d} (Φ n)).continuous.aestronglyMeasurable.sub hm)]

/-- Directional derivatives of a Sobolev function can be exchanged between
two factors in their integrated scalar product. Only first derivatives
of each factor are required. -/
theorem integral_weakFDeriv_mul_swap {f g : E → ℝ}
    (hf : MemWkp μ ⊤ 2 1 f) (hg : MemWkp μ ⊤ 2 1 g) (v w : E) :
    (∫ x, weakFDeriv μ ⊤ f x v * weakFDeriv μ ⊤ g x w ∂μ) =
      ∫ x, weakFDeriv μ ⊤ f x w * weakFDeriv μ ⊤ g x v ∂μ := by
  let fD (d : E) (x : E) := weakFDeriv μ ⊤ f x d
  let gD (d : E) (x : E) := weakFDeriv μ ⊤ g x d
  have hF : MemLp f 2 μ := by simpa only [Opens.coe_top, Measure.restrict_univ] using hf.memLp
  have hFD (d : E) : MemLp (fD d) 2 μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ, Function.comp_def,
      ContinuousLinearMap.apply_apply, fD] using
      (ContinuousLinearMap.apply ℝ ℝ d).comp_memLp' (hf.memLp_weakFDeriv le_rfl)
  have hGD (d : E) : MemLp (gD d) 2 μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ, Function.comp_def,
      ContinuousLinearMap.apply_apply, gD] using
      (ContinuousLinearMap.apply ℝ ℝ d).comp_memLp' (hg.memLp_weakFDeriv le_rfl)
  obtain ⟨Φ, hΦ⟩ := exists_schwartz_weakFDeriv_approximation hg
  let G (d : E) (n : ℕ) := (∂_{d} (Φ n) : 𝓢(E, ℝ))
  have hG (d : E) :
      Tendsto (fun n => eLpNorm ((G d n : E → ℝ) - gD d) 2 μ) atTop (𝓝 0) := hΦ d
  have hS (n : ℕ) : (∫ x, fD v x * G w n x ∂μ) = ∫ x, fD w x * G v n x ∂μ := by
    have h₁ := HasWeakLineDeriv.integral_lineDerivOp_smul_eq_neg
      ((hf.hasWeakFDeriv_weakFDeriv le_rfl).hasWeakLineDeriv v) hF (hFD v) (G w n)
    have h₂ := HasWeakLineDeriv.integral_lineDerivOp_smul_eq_neg
      ((hf.hasWeakFDeriv_weakFDeriv le_rfl).hasWeakLineDeriv w) hF (hFD w) (G v n)
    have hComm : (∂_{v} (G w n) : 𝓢(E, ℝ)) = ∂_{w} (G v n) := by
      ext x
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hG' (d : E) : (G d n : E → ℝ) = fun y => fderiv ℝ (Φ n) y d :=
        funext fun y => SchwartzMap.lineDerivOp_apply_eq_fderiv d (Φ n) y
      rw [hG', hG']
      rw [fderiv_fderiv_apply_eq ((Φ n).smooth 2), fderiv_fderiv_apply_eq ((Φ n).smooth 2)]
      exact ((Φ n).smooth 2).contDiffAt.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        rfl) |>.eq v w
    rw [hComm] at h₁
    simp only [smul_eq_mul] at h₁ h₂
    change (∫ x, fD v x * G w n x ∂μ) = _
    have hL : (∫ x, fD v x * G w n x ∂μ) = ∫ x, G w n x * fD v x ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    have hR : (∫ x, fD w x * G v n x ∂μ) = ∫ x, G v n x * fD w x ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rw [hL, hR]
    change _ = -(∫ x, G w n x * fD v x ∂μ) at h₁
    change _ = -(∫ x, G v n x * fD w x ∂μ) at h₂
    linarith only [h₁, h₂]
  have hL (d e : E) :
      Tendsto (fun n => ∫ x, fD d x * G e n x ∂μ) atTop
        (𝓝 (∫ x, fD d x * gD e x ∂μ)) :=
    tendsto_integral_bilin_of_tendsto_eLpNorm (ContinuousLinearMap.mul ℝ ℝ)
      (fun _ => hFD d) (hFD d) (fun n => (G e n).memLp 2 μ) (hGD e) (by simp) (hG e)
  exact tendsto_nhds_unique (hL v w) ((hL w v).congr (fun n => (hS n).symm))

/-- The momentum stress of (6.3), paired with the first derivative of
momentum, controls all momentum gradients. The integrated cross term
cancels the divergence contribution, including for weak derivatives. -/
theorem integral_macroMomentumStress_gradient {b : Fin 3 → E → ℝ}
    (hb : ∀ i, MemWkp μ ⊤ 2 1 (b i)) (e : Fin 3 → E) :
    let D (i j : Fin 3) (x : E) := weakFDeriv μ ⊤ (b i) x (e j)
    (∑ i, ∑ j, ∫ x, (D i j x + D j i x +
        (if j = i then D i i x - ∑ k, D k k x else 0)) * D i j x ∂μ) =
      (∑ i, ∑ j, ∫ x, D i j x ^ 2 ∂μ) + ∑ i, ∫ x, D i i x ^ 2 ∂μ := by
  classical
  intro D
  have hD (i j : Fin 3) : MemLp (D i j) 2 μ := by
    simpa only [D, Opens.coe_top, Measure.restrict_univ, Function.comp_def,
      ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ ℝ (e j)).comp_memLp' ((hb i).memLp_weakFDeriv le_rfl)
  let divB (x : E) := ∑ k, D k k x
  have hDiv : MemLp divB 2 μ := memLp_finsetSum _ fun k _ => hD k k
  have hTerm (i j : Fin 3) :
      (∫ x, (D i j x + D j i x +
        (if j = i then D i i x - ∑ k, D k k x else 0)) * D i j x ∂μ) =
        (∫ x, D i j x ^ 2 ∂μ) + (∫ x, D i i x * D j j x ∂μ) +
          if j = i then (∫ x, D i i x ^ 2 ∂μ) - ∫ x, divB x * D i i x ∂μ else 0 := by
    have hc : (∫ x, D j i x * D i j x ∂μ) = ∫ x, D i i x * D j j x ∂μ := by
      simp_rw [mul_comm (D j i _)]
      exact integral_weakFDeriv_mul_swap (hb i) (hb j) (e j) (e i)
    have h₁ : Integrable (fun x => D i j x * D i j x) μ := (hD i j).integrable_mul (hD i j)
    have h₂ : Integrable (fun x => D j i x * D i j x) μ := (hD j i).integrable_mul (hD i j)
    by_cases hij : j = i
    · subst j
      have h₃ : Integrable (fun x => divB x * D i i x) μ := hDiv.integrable_mul (hD i i)
      simp only [if_true, add_mul, sub_mul]
      change (∫ x, (D i i x * D i i x + D i i x * D i i x +
          (D i i x * D i i x - divB x * D i i x)) ∂μ) = _
      have h₄ : Integrable (fun x => D i i x * D i i x + D i i x * D i i x) μ := h₁.add h₂
      have h₅ : Integrable (fun x => D i i x * D i i x - divB x * D i i x) μ := h₁.sub h₃
      rw [integral_add h₄ h₅, integral_add h₁ h₂, integral_sub h₁ h₃]
      simp only [pow_two]
    · simp only [if_neg hij, add_zero, add_mul, pow_two, integral_add h₁ h₂, hc]
  simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_sub_distrib]
  have hSum (i : Fin 3) : (∑ j, ∫ x, D i i x * D j j x ∂μ) =
      ∫ x, divB x * D i i x ∂μ := by
    have h (j : Fin 3) : Integrable (fun x => D i i x * D j j x) μ :=
      (hD i i).integrable_mul (hD j j)
    rw [← integral_finsetSum _ (fun j _ => h j)]
    simp only [divB, Finset.sum_mul]
    exact integral_congr_ae (ae_of_all _ fun x =>
      Finset.sum_congr rfl fun j _ => mul_comm _ _)
  simp only [hSum]
  abel

end KineticTheory.Boltzmann
