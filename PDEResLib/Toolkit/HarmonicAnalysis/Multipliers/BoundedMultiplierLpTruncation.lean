import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.BoundedMeasurableMultiplierL2
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLaplacianSchwartz
import PDEResLib.Toolkit.HarmonicAnalysis.Riesz.RieszPotentialFourierTransform

/-!
# `L^p` bounds for a bounded multiplier from uniform bounds for its annular truncations

Let `m : V → ℝ` be measurable and bounded, and let `Ψ_ε = AnnularCutoff.cutoff η ε` be the smooth
annular cutoffs. If the truncated multipliers `Ψ_ε m` satisfy `‖𝓕⁻(Ψ_ε m 𝓕F)‖_p ≤ C ‖F‖_p` for all
Schwartz `F` with `C` independent of `ε`, then so does `m` itself
(`BoundedMultiplierLp.eLpNorm_fourierInv_mul_fourier_le_of_cutoff`). The proof is the standard
**Fatou argument**: `Ψ_{1/(k+1)} m 𝓕F → m 𝓕F` in `L¹` (dominated convergence, `Ψ_ε → 1` off the
origin), hence `𝓕⁻(Ψ_{1/(k+1)} m 𝓕F) → 𝓕⁻(m 𝓕F)` pointwise (`‖𝓕⁻h‖_∞ ≤ ‖h‖₁`,
`norm_fourierInv_sub_le`), and `‖lim‖_p ≤ liminf ‖·‖_p` (`eLpNorm_lim_le_liminf_eLpNorm`).

Applied to the Riesz-type symbol `m_{ij}(ξ) = ξᵢξⱼ/|ξ|²` (`CZLaplacianSchwartz.symbol`), whose
truncations have Calderón–Zygmund kernels with bounds uniform in `ε`
(`CZLaplacianSchwartz.kernelBounds`), the Calderón–Zygmund theorem for integrable symbols
(`CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le`) gives the **`L^p` boundedness of the
second-order Riesz transform** `f ↦ 𝓕⁻(ξᵢξⱼ/|ξ|² 𝓕f)` on Schwartz functions, `1 < p < ∞`
(`BoundedMultiplierLp.exists_eLpNorm_symbol_le`).
-/

open MeasureTheory Filter Topology AnnularCutoff
open scoped FourierTransform ENNReal SchwartzMap ContDiff

namespace BoundedMultiplierLp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `‖𝓕⁻G(x) − 𝓕⁻H(x)‖ ≤ ∫ ‖G − H‖` for integrable `G`, `H`. -/
theorem norm_fourierInv_sub_le {G H : V → ℂ} (hG : Integrable G) (hH : Integrable H) (x : V) :
    ‖𝓕⁻ G x - 𝓕⁻ H x‖ ≤ ∫ v, ‖G v - H v‖ := by
  have hL : Continuous fun p : V × V => (innerₗ V) p.1 p.2 := continuous_inner (𝕜 := ℝ) (E := V)
  rw [Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_comp_neg]
  set Gn : V → ℂ := fun v => G (-v) with hGn
  set Hn : V → ℂ := fun v => H (-v) with hHn
  have hadd := VectorFourier.fourierIntegral_add Real.continuous_fourierChar hL
    (hG.comp_neg.sub hH.comp_neg) hH.comp_neg
  rw [sub_add_cancel] at hadd
  have h1 : 𝓕 Gn x = 𝓕 (Gn - Hn) x + 𝓕 Hn x := congrFun hadd x
  have h2 : ‖𝓕 (Gn - Hn) x‖ ≤ ∫ v, ‖(Gn - Hn) v‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  rw [h1, add_sub_cancel_right]
  refine h2.trans (le_of_eq ?_)
  have := integral_neg_eq_self (μ := (volume : Measure V)) (fun v => ‖G v - H v‖)
  simpa [Gn, Hn] using this

/-- Pointwise convergence of inverse Fourier transforms from `L¹` convergence. -/
theorem tendsto_fourierInv_of_tendsto_integral_norm_sub {G : ℕ → V → ℂ} {G₀ : V → ℂ}
    (hG : ∀ k, Integrable (G k)) (hG₀ : Integrable G₀)
    (h : Tendsto (fun k => ∫ w, ‖G k w - G₀ w‖) atTop (𝓝 0)) (x : V) :
    Tendsto (fun k => 𝓕⁻ (G k) x) atTop (𝓝 (𝓕⁻ G₀ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => norm_fourierInv_sub_le (hG k) hG₀ x) h

/-- `𝓕 F` is continuous for Schwartz `F`. -/
theorem continuous_fourier_coe (F : 𝓢(V, ℂ)) : Continuous (𝓕 (F : V → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]; exact (𝓕 F : 𝓢(V, ℂ)).continuous

/-- **Fatou argument for multipliers.** If the annular truncations `Ψ_ε m` of a bounded measurable
symbol `m` are `L^p`-bounded on Schwartz functions uniformly in `ε > 0`, then so is `m`. -/
theorem eLpNorm_fourierInv_mul_fourier_le_of_cutoff [Nontrivial V] {η : ℝ → ℝ} (hη : IsProfile η)
    {m : V → ℝ} (hm : Measurable m) {B : ℝ} (hb : ∀ w, |m w| ≤ B) {p : ℝ≥0∞} {C : ℝ}
    (htr : ∀ ε : ℝ, 0 < ε → ∀ F : 𝓢(V, ℂ),
      eLpNorm (𝓕⁻ (fun w => ((cutoff η ε w * m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w)) p volume ≤
        ENNReal.ofReal C * eLpNorm (F : V → ℂ) p volume)
    (F : 𝓢(V, ℂ)) :
    eLpNorm (𝓕⁻ (fun w => ((m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w)) p volume ≤
      ENNReal.ofReal C * eLpNorm (F : V → ℂ) p volume := by
  obtain ⟨B', hB'1, hB'⟩ := abs_cutoff_le (V := V) hη
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hFc : Continuous (𝓕 (F : V → ℂ)) := continuous_fourier_coe F
  have hFi : Integrable (𝓕 (F : V → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 F : 𝓢(V, ℂ)).integrable
  set G : V → ℂ := fun w => ((m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w with hG
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hε
  have hεpos : ∀ k, 0 < ε k := fun k => by positivity
  set Gk : ℕ → V → ℂ := fun k w => ((cutoff η (ε k) w * m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w with hGk
  have hcutm : ∀ e : ℝ, 0 < e → Measurable (fun w => cutoff η e w * m w) := fun e he =>
    (contDiff_cutoff hη he).continuous.measurable.mul hm
  have hcutb : ∀ e : ℝ, ∀ w, |cutoff η e w * m w| ≤ B' * B := fun e w => by
    rw [abs_mul]
    exact mul_le_mul (hB' e w) (hb w) (abs_nonneg _) (by linarith)
  have hGi : Integrable G := BoundedMultiplierL2.integrable_mul_fourier hm hb F
  have hGki : ∀ k, Integrable (Gk k) := fun k =>
    BoundedMultiplierL2.integrable_mul_fourier (hcutm _ (hεpos k)) (hcutb _) F
  -- `L¹` convergence `Gk → G`
  have hL1 : Tendsto (fun k => ∫ w, ‖Gk k w - G w‖) atTop (𝓝 0) := by
    have h := FourierCutoffApproxIdentity.tendsto_integral_norm_zero
      (u := fun e w => (((cutoff η e w - 1) * m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w)
      (G := 𝓕 (F : V → ℂ)) hFi (K := (B' + 1) * B)
      (fun e he => ((Complex.continuous_ofReal.measurable.comp
        (((contDiff_cutoff hη he).continuous.sub continuous_const).measurable.mul hm)).mul
          hFc.measurable).aestronglyMeasurable)
      (fun e _ w => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine mul_le_mul ?_ (hb w) (abs_nonneg _) (by linarith)
        exact (abs_sub _ _).trans (by rw [abs_one]; linarith [hB' e w]))
      (by
        filter_upwards [RieszPotentialFT.ae_ne_zero (V := V)] with w hw
        have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ),
            (((cutoff η e w - 1) * m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w = 0 := by
          have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < ‖w‖ :=
            eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hw0)
          have h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < ‖w‖⁻¹ :=
            eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (inv_pos.mpr hw0))
          filter_upwards [h1, h2, self_mem_nhdsWithin] with e he1 he2 he0
          have he0' : (0 : ℝ) < e := he0
          rw [cutoff_eq_one hη he0' he1 ((lt_inv_comm₀ hw0 he0').mpr he2)]
          simp
        exact tendsto_const_nhds.congr' (hev.mono fun e he => he.symm))
    have hseq : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hεpos⟩
    refine (h.comp hseq).congr fun k => ?_
    simp only [Function.comp, hGk, hG]
    congr 1; funext w; congr 1
    push_cast; ring
  -- pointwise convergence and Fatou
  have hpt : ∀ x, Tendsto (fun k => 𝓕⁻ (Gk k) x) atTop (𝓝 (𝓕⁻ G x)) := fun x =>
    tendsto_fourierInv_of_tendsto_integral_norm_sub hGki hGi hL1 x
  have hmeasK : ∀ k, AEStronglyMeasurable (𝓕⁻ (Gk k)) volume := fun k =>
    (FourierCutoffApproxIdentity.continuous_fourierInv (hGki k)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (𝓕⁻ G) volume :=
    (FourierCutoffApproxIdentity.continuous_fourierInv hGi).aestronglyMeasurable
  have hF := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p) (μ := volume) hmeasK (𝓕⁻ G)
    hmeas (ae_of_all _ hpt)
  refine hF.trans (liminf_le_of_frequently_le' (Eventually.of_forall fun k => ?_).frequently)
  exact htr (ε k) (hεpos k) F

/-- The symbol `ξᵢξⱼ/|ξ|²` is measurable. -/
theorem measurable_symbol {n : ℕ} (i j : Fin n) : Measurable (CZLaplacianSchwartz.symbol i j) := by
  have hcoord : ∀ k : Fin n, Measurable (fun w : EuclideanSpace ℝ (Fin n) => w k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).continuous.measurable
  exact ((hcoord i).mul (hcoord j)).div (Finset.measurable_sum _ fun k _ => (hcoord k).pow_const 2)

/-- **`L^p` boundedness of the second-order Riesz transform** `f ↦ 𝓕⁻(ξᵢξⱼ/|ξ|² 𝓕f)` on Schwartz
functions, `n ≥ 1`, `1 < p < ∞`, with a constant `C = C(n, p)`. -/
theorem exists_eLpNorm_symbol_le {n : ℕ} (hn : 0 < n) (i j : Fin n) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp2 : p ≠ ⊤) :
    ∃ C : ℝ, ∀ F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (𝓕⁻ (fun w => ((CZLaplacianSchwartz.symbol i j w : ℝ) : ℂ) *
        𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w)) p volume ≤
        ENNReal.ofReal C * eLpNorm (F : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, fun h => ?_⟩⟩
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h
  obtain ⟨η, hη⟩ := CZLaplacianSchwartz.exists_isProfile
  obtain ⟨A, hA⟩ := CZLaplacianSchwartz.kernelBounds hη i j
  obtain ⟨B, -, hB⟩ := CZLaplacianSchwartz.norm_truncSymbol_le hη i j
  obtain ⟨C, hC⟩ := CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le n hp1 hp2 A B
  refine ⟨C, fun F => eLpNorm_fourierInv_mul_fourier_le_of_cutoff hη (measurable_symbol i j)
    (CZLaplacianSchwartz.abs_symbol_le_one i j) (fun ε hε F => ?_) F⟩
  obtain ⟨hdiff, hker⟩ := hA ε hε
  exact hC (CZLaplacianSchwartz.truncSymbol η i j ε)
    (CZLaplacianSchwartz.integrable_truncSymbol hη i j hε) (hB ε) hdiff hker F

end BoundedMultiplierLp
