import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.L2.BoundedMeasurableMultiplierL2
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLaplacianSchwartz
import PDEResLib.Toolkit.HarmonicAnalysis.Riesz.RieszPotentialFourierTransform

/-!
# `L^p` bounds for a bounded multiplier from uniform bounds for its annular truncations

Let `m : V → ℝ` be measurable and bounded, and let `Ψ_ε = AnnularCutoff.cutoff η ε` be the smooth
annular cutoffs. If the truncated multipliers `Ψ_ε m` satisfy `‖𝓕⁻(Ψ_ε m 𝓕F)‖_p ≤ C ‖F‖_p` for all
Schwartz `F` with `C` independent of `ε`, then so does `m` itself
(`BoundedMultiplierLp.eLpNorm_fourierInv_mul_fourier_le_of_cutoff`, and the version `_complex` for
complex symbols). The proof is the standard **Fatou argument**:
`𝓕⁻(Ψ_{1/(k+1)} m 𝓕F) → 𝓕⁻(m 𝓕F)` pointwise (dominated convergence, `Ψ_ε → 1` off the origin),
and `‖lim‖_p ≤ liminf ‖·‖_p` (`eLpNorm_lim_le_liminf_eLpNorm`).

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
  have hL : Continuous fun p : V × V ↦ (innerₗ V) p.1 p.2 := continuous_inner (𝕜 := ℝ) (E := V)
  rw [Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_comp_neg]
  set Gn : V → ℂ := fun v ↦ G (-v) with hGn
  set Hn : V → ℂ := fun v ↦ H (-v) with hHn
  have hadd := VectorFourier.fourierIntegral_add Real.continuous_fourierChar hL
    (hG.comp_neg.sub hH.comp_neg) hH.comp_neg
  rw [sub_add_cancel] at hadd
  have h1 : 𝓕 Gn x = 𝓕 (Gn - Hn) x + 𝓕 Hn x := congrFun hadd x
  have h2 : ‖𝓕 (Gn - Hn) x‖ ≤ ∫ v, ‖(Gn - Hn) v‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  rw [h1, add_sub_cancel_right]
  refine h2.trans (le_of_eq ?_)
  have := integral_neg_eq_self (μ := (volume : Measure V)) (fun v ↦ ‖G v - H v‖)
  simpa [Gn, Hn] using this

/-- Pointwise convergence of inverse Fourier transforms from `L¹` convergence. -/
theorem tendsto_fourierInv_of_tendsto_integral_norm_sub {G : ℕ → V → ℂ} {G₀ : V → ℂ}
    (hG : ∀ k, Integrable (G k)) (hG₀ : Integrable G₀)
    (h : Tendsto (fun k ↦ ∫ w, ‖G k w - G₀ w‖) atTop (𝓝 0)) (x : V) :
    Tendsto (fun k ↦ 𝓕⁻ (G k) x) atTop (𝓝 (𝓕⁻ G₀ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ norm_fourierInv_sub_le (hG k) hG₀ x) h

/-- **Fatou argument for multipliers**, for complex symbols. If the annular truncations `Ψ_ε m` of
a bounded measurable symbol `m` are `L^p`-bounded on Schwartz functions uniformly in `ε > 0`, then
so is `m`. -/
theorem eLpNorm_fourierInv_mul_fourier_le_of_cutoff_complex [Nontrivial V] {η : ℝ → ℝ}
    (hη : IsProfile η) {m : V → ℂ} (hm : Measurable m) {B : ℝ} (hb : ∀ w, ‖m w‖ ≤ B) {p : ℝ≥0∞}
    {C : ℝ}
    (htr : ∀ ε : ℝ, 0 < ε → ∀ F : 𝓢(V, ℂ),
      eLpNorm (𝓕⁻ (fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * m w * 𝓕 (F : V → ℂ) w)) p volume ≤
        ENNReal.ofReal C * eLpNorm (F : V → ℂ) p volume)
    (F : 𝓢(V, ℂ)) :
    eLpNorm (𝓕⁻ (fun w ↦ m w * 𝓕 (F : V → ℂ) w)) p volume ≤
      ENNReal.ofReal C * eLpNorm (F : V → ℂ) p volume := by
  obtain ⟨B', hB'1, hB'⟩ := abs_cutoff_le (V := V) hη
  have hFi : Integrable (𝓕 (F : V → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 F : 𝓢(V, ℂ)).integrable
  have hε (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by positivity
  set Gk : ℕ → V → ℂ := fun k w ↦
    ((cutoff η (1 / ((k : ℝ) + 1)) w : ℝ) : ℂ) * m w * 𝓕 (F : V → ℂ) w
  have hGb (k : ℕ) (w : V) : ‖Gk k w‖ ≤ B' * B * ‖𝓕 (F : V → ℂ) w‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real]
    gcongr
    exacts [hB' _ w, hb w]
  have hGm (k : ℕ) : AEStronglyMeasurable (Gk k) :=
    ((Complex.measurable_ofReal.comp (contDiff_cutoff hη (hε k)).continuous.measurable).mul
      hm).aestronglyMeasurable.mul hFi.aestronglyMeasurable
  have hlim : ∀ᵐ w : V, Tendsto (fun k ↦ Gk k w) atTop (𝓝 (m w * 𝓕 (F : V → ℂ) w)) := by
    filter_upwards [Measure.ae_ne (volume : Measure V) 0] with w hw
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hw0),
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (inv_pos.mpr hw0))]
      with k hk₁ hk₂
    simp only [Gk]
    rw [cutoff_eq_one hη (hε k) hk₁ ((lt_inv_comm₀ hw0 (hε k)).mpr hk₂).le, Complex.ofReal_one,
      one_mul]
  have hpt (x : V) :
      Tendsto (fun k ↦ 𝓕⁻ (Gk k) x) atTop (𝓝 (𝓕⁻ (fun w ↦ m w * 𝓕 (F : V → ℂ) w) x)) := by
    simp only [Real.fourierInv_eq]
    refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ?_) (hFi.norm.const_mul (B' * B))
      (fun k ↦ ae_of_all _ fun w ↦ (Circle.norm_smul _ _).trans_le (hGb k w))
      (hlim.mono fun w hw ↦ hw.const_smul _)
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul (hGm k)
  refine (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦
    (FourierL2.continuous_fourierInv_of_integrable ((hFi.norm.const_mul _).mono' (hGm k)
      (ae_of_all _ (hGb k)))).aestronglyMeasurable) _
    (FourierL2.continuous_fourierInv_of_integrable (hFi.bdd_mul hm.aestronglyMeasurable
      (ae_of_all _ hb))).aestronglyMeasurable (ae_of_all _ hpt)).trans ?_
  exact liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ htr _ (hε k) F).frequently

/-- **Fatou argument for multipliers.** If the annular truncations `Ψ_ε m` of a bounded measurable
symbol `m` are `L^p`-bounded on Schwartz functions uniformly in `ε > 0`, then so is `m`. -/
theorem eLpNorm_fourierInv_mul_fourier_le_of_cutoff [Nontrivial V] {η : ℝ → ℝ} (hη : IsProfile η)
    {m : V → ℝ} (hm : Measurable m) {B : ℝ} (hb : ∀ w, |m w| ≤ B) {p : ℝ≥0∞} {C : ℝ}
    (htr : ∀ ε : ℝ, 0 < ε → ∀ F : 𝓢(V, ℂ),
      eLpNorm (𝓕⁻ (fun w ↦ ((cutoff η ε w * m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w)) p volume ≤
        ENNReal.ofReal C * eLpNorm (F : V → ℂ) p volume)
    (F : 𝓢(V, ℂ)) :
    eLpNorm (𝓕⁻ (fun w ↦ ((m w : ℝ) : ℂ) * 𝓕 (F : V → ℂ) w)) p volume ≤
      ENNReal.ofReal C * eLpNorm (F : V → ℂ) p volume := by
  exact eLpNorm_fourierInv_mul_fourier_le_of_cutoff_complex hη (Complex.measurable_ofReal.comp hm)
    (fun w ↦ (Complex.norm_real _).trans_le (hb w))
    (fun ε hε F ↦ by
      simpa only [Complex.ofReal_mul, Function.comp_apply] using htr ε hε F) F

/-- The symbol `ξᵢξⱼ/|ξ|²` is measurable. -/
theorem measurable_symbol {n : ℕ} (i j : Fin n) : Measurable (CZLaplacianSchwartz.symbol i j) := by
  have hcoord : ∀ k : Fin n, Measurable (fun w : EuclideanSpace ℝ (Fin n) ↦ w k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).continuous.measurable
  exact ((hcoord i).mul (hcoord j)).div (Finset.measurable_sum _ fun k _ ↦ (hcoord k).pow_const 2)

/-- **`L^p` boundedness of the second-order Riesz transform** `f ↦ 𝓕⁻(ξᵢξⱼ/|ξ|² 𝓕f)` on Schwartz
functions, `n ≥ 1`, `1 < p < ∞`, with a constant `C = C(n, p)`. -/
theorem exists_eLpNorm_symbol_le {n : ℕ} (hn : 0 < n) (i j : Fin n) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp2 : p ≠ ⊤) :
    ∃ C : ℝ, ∀ F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (𝓕⁻ (fun w ↦ ((CZLaplacianSchwartz.symbol i j w : ℝ) : ℂ) *
        𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w)) p volume ≤
        ENNReal.ofReal C * eLpNorm (F : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
  obtain ⟨η, hη⟩ := CZLaplacianSchwartz.exists_isProfile
  obtain ⟨A, hA⟩ := CZLaplacianSchwartz.kernelBounds hη i j
  obtain ⟨B, -, hB⟩ := CZLaplacianSchwartz.norm_truncSymbol_le hη i j
  obtain ⟨C, hC⟩ := CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le n hp1 hp2 A B
  refine ⟨C, fun F ↦ eLpNorm_fourierInv_mul_fourier_le_of_cutoff hη (measurable_symbol i j)
    (CZLaplacianSchwartz.abs_symbol_le_one i j) (fun ε hε F ↦ ?_) F⟩
  obtain ⟨hdiff, hker⟩ := hA ε hε
  exact hC (CZLaplacianSchwartz.truncSymbol η i j ε)
    (CZLaplacianSchwartz.integrable_truncSymbol hη i j hε) (hB ε) hdiff hker F

end BoundedMultiplierLp
