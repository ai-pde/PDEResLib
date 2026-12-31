import PDEResLib.Toolkit.HarmonicAnalysis.FractionalLaplacian.Basic
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable

/-!
# The energy form of the fractional Laplacian

For `f, g ∈ L² ∩ Ḣˢ`, `0 < s < 1`, the energy form of `(−Δ)ˢ` on an `n`-dimensional space is

`C_{n,s} ∬ ⟪f(x) − f(y), g(x) − g(y)⟫ ‖x − y‖^{−n−2s} dx dy = ∫ (2π‖ξ‖)^{2s} ⟪𝓕f, 𝓕g⟫ dξ`,

and it equals `∫ ⟪f, (−Δ)ˢ g⟫` for Schwartz functions `g`.

## Main definitions

* `PDEResLib.fracLaplacianForm s f g`: the energy form (the left-hand side). There is no factor
  `1/2` because `C_{n,s}` multiplies second differences: in terms of first differences the kernel
  of `(−Δ)ˢ` is `2 C_{n,s} ‖y‖^{−n−2s}`.

## Main results

* `integrable_inner_sub_mul_norm_rpow`: absolute convergence of the double integral.
* `fracLaplacianForm_eq_integral_fourier`: the Fourier representation.
* `fracLaplacianForm_eq_integral_inner_fracLaplacian`: the weak formulation.
-/

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap Real

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The energy form of the fractional Laplacian**:
`C_{n,s} ∬ ⟪f(x) − f(y), g(x) − g(y)⟫ ‖x − y‖^{−n−2s} dx dy`. -/
def fracLaplacianForm (s : ℝ) (f g : E → F) : ℂ :=
  fracLaplacianConst (Module.finrank ℝ E) s •
    ∫ z : E × E, ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) •
      inner ℂ (f z.1 - f z.2) (g z.1 - g z.2)

/-- The change of variables `(h, x) ↦ (x + h, x)` preserves the measure. -/
theorem measurePreserving_add_prod :
    MeasurePreserving (fun z : E × E ↦ (z.2 + z.1, z.2)) (volume.prod volume)
      (volume.prod volume) :=
  Measure.measurePreserving_swap.comp (measurePreserving_prod_add_swap volume volume)

variable [CompleteSpace F] {s : ℝ} {f g : E → F}

/-- **Parseval for translation differences**: `∫ ⟪f(x + h) − f(x), g(x + h) − g(x)⟫ dx =
∫ |e^{2πi⟪h, ξ⟫} − 1|² ⟪𝓕f, 𝓕g⟫ dξ` for `f, g ∈ L²`. -/
theorem integral_inner_sub_comp_add_right (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (h : E) :
    ∫ x, inner ℂ (f (x + h) - f x) (g (x + h) - g x) =
      ∫ ξ, ‖translationDiffSymbol h ξ‖ ^ 2 •
        inner ℂ ((𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ)
          ((𝓕 (hg.toLp g) : Lp F 2 (volume : Measure E)) ξ) := by
  have h1 : ∫ x, inner ℂ (f (x + h) - f x) (g (x + h) - g x) =
      inner ℂ ((memLp_sub_comp_add_right hf h).toLp _)
        ((memLp_sub_comp_add_right hg h).toLp _) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_sub_comp_add_right hf h).coeFn_toLp,
      (memLp_sub_comp_add_right hg h).coeFn_toLp] with x hx hx'
    rw [hx, hx']
  rw [h1, ← Lp.inner_fourier_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_sub_comp_add_right_ae_eq hf h, fourier_sub_comp_add_right_ae_eq hg h]
    with ξ h2 h3
  rw [h2, h3, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', Complex.real_smul,
    Complex.ofReal_pow]

/-- `‖ξ‖^{2s} ⟪𝓕f, 𝓕g⟫` is integrable for `f, g ∈ L² ∩ Ḣˢ`. -/
theorem integrable_norm_rpow_smul_inner_fourier (hs0 : 0 ≤ s) {u v : Lp F 2 (volume : Measure E)}
    (hu : homogeneousSobolevENorm s (u : 𝓢'(E, F)) < ⊤)
    (hv : homogeneousSobolevENorm s (v : 𝓢'(E, F)) < ⊤) :
    Integrable fun ξ ↦ ‖ξ‖ ^ (2 * s) •
      inner ℂ ((𝓕 u : Lp F 2 (volume : Measure E)) ξ) ((𝓕 v : Lp F 2 (volume : Measure E)) ξ) := by
  have key : ∀ {w : Lp F 2 (volume : Measure E)}, homogeneousSobolevENorm s (w : 𝓢'(E, F)) < ⊤ →
      Integrable fun ξ ↦ ‖ξ‖ ^ (2 * s) * ‖(𝓕 w : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
    intro w hw
    refine ⟨(measurable_norm.pow_const _).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).norm.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ξ ↦ by positivity)]
    refine lt_of_eq_of_lt ?_ (ENNReal.pow_lt_top (n := 2) hw)
    rw [homogeneousSobolevENorm_lp_sq]
    refine lintegral_congr_ae ?_
    refine .of_forall fun ξ ↦ ?_
    dsimp only
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg ξ)
      (by linarith), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
  refine ((key hu).add (key hv)).mono' ((measurable_norm.pow_const _).aestronglyMeasurable.smul
    ((Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _))) (.of_forall fun ξ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (by positivity)
  nlinarith [sq_nonneg (‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ -
    ‖(𝓕 v : Lp F 2 (volume : Measure E)) ξ‖), sq_nonneg ‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖,
    sq_nonneg ‖(𝓕 v : Lp F 2 (volume : Measure E)) ξ‖]

/-- Joint integrability of `‖h‖^{−n−2s} ⟪f(x + h) − f(x), g(x + h) − g(x)⟫` for
`f, g ∈ L² ∩ Ḣˢ`. -/
theorem integrable_inner_sub_comp_add_right (hs0 : 0 < s) (hs1 : s < 1) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hfs : homogeneousSobolevENorm s (hf.toLp f : 𝓢'(E, F)) < ⊤)
    (hgs : homogeneousSobolevENorm s (hg.toLp g : 𝓢'(E, F)) < ⊤) :
    Integrable (fun z : E × E ↦ ‖z.1‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) •
      inner ℂ (f (z.2 + z.1) - f z.2) (g (z.2 + z.1) - g z.2)) (volume.prod volume) := by
  set p : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s with hp
  have hdiff : ∀ {w : E → F}, MemLp w 2 volume →
      AEStronglyMeasurable (fun z : E × E ↦ w (z.2 + z.1) - w z.2) (volume.prod volume) :=
    fun {w} hw ↦ (hw.aestronglyMeasurable.comp_fst.comp_measurePreserving
      measurePreserving_add_prod).sub hw.aestronglyMeasurable.comp_snd
  have hweight : AEStronglyMeasurable (fun z : E × E ↦ ‖z.1‖ ^ (-p)) (volume.prod volume) :=
    (measurable_fst.norm.pow_const _).aestronglyMeasurable
  have key : ∀ {w : E → F} (hw : MemLp w 2 volume),
      homogeneousSobolevENorm s (hw.toLp w : 𝓢'(E, F)) < ⊤ →
      Integrable (fun z : E × E ↦ ‖z.1‖ ^ (-p) * ‖w (z.2 + z.1) - w z.2‖ ^ 2)
        (volume.prod volume) := by
    intro w hw hws
    have hm : AEStronglyMeasurable (fun z : E × E ↦ ‖z.1‖ ^ (-p) * ‖w (z.2 + z.1) - w z.2‖ ^ 2)
        (volume.prod volume) := hweight.mul ((hdiff hw).norm.pow 2)
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ by positivity),
      lintegral_prod _ hm.aemeasurable.ennreal_ofReal]
    refine lt_of_eq_of_lt (lintegral_congr fun h ↦ ?_)
      (lintegral_lintegral_enorm_sub_comp_add_right_sq_lt_top hw hs0 hs1 hws)
    have hpt : ∀ x : E, ENNReal.ofReal (‖h‖ ^ (-p) * ‖w (x + h) - w x‖ ^ 2) =
        ‖w (x + h) - w x‖ₑ ^ 2 * (‖h‖ₑ ^ p)⁻¹ := fun x ↦ by
      rcases eq_or_ne h 0 with rfl | hh
      · simp
      · have hh' := norm_pos_iff.2 hh
        rw [mul_comm, ENNReal.ofReal_mul (by positivity), Real.rpow_neg hh'.le,
          ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_rpow_of_pos hh',
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
    simp only [hpt]
    exact lintegral_mul_const'' _
      ((memLp_sub_comp_add_right hw h).aestronglyMeasurable.eNorm.pow_const 2)
  refine ((key hf hfs).add (key hg hgs)).mono' (hweight.smul ((hdiff hf).inner (hdiff hg)))
    (.of_forall fun z ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (by positivity)
  nlinarith [sq_nonneg (‖f (z.2 + z.1) - f z.2‖ - ‖g (z.2 + z.1) - g z.2‖),
    sq_nonneg ‖f (z.2 + z.1) - f z.2‖, sq_nonneg ‖g (z.2 + z.1) - g z.2‖]

/-- The substitution `(h, x) ↦ (x + h, x)` as a measurable equivalence. -/
private def addProdEquiv : E × E ≃ᵐ E × E where
  toFun z := (z.2 + z.1, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := (measurable_snd.add measurable_fst).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd

/-- **Absolute convergence of the energy form** for `f, g ∈ L² ∩ Ḣˢ`, `0 < s < 1`. -/
theorem integrable_inner_sub_mul_norm_rpow (hs0 : 0 < s) (hs1 : s < 1) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hfs : homogeneousSobolevENorm s (hf.toLp f : 𝓢'(E, F)) < ⊤)
    (hgs : homogeneousSobolevENorm s (hg.toLp g : 𝓢'(E, F)) < ⊤) :
    Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) •
      inner ℂ (f z.1 - f z.2) (g z.1 - g z.2)) (volume.prod volume) := by
  have h : MeasurePreserving (addProdEquiv (E := E)) (volume.prod volume) (volume.prod volume) :=
    measurePreserving_add_prod
  rw [← h.integrable_comp_emb addProdEquiv.measurableEmbedding]
  simpa [Function.comp_def, addProdEquiv] using
    integrable_inner_sub_comp_add_right hs0 hs1 hf hg hfs hgs

/-- **The Fourier representation of the energy form**: for `f, g ∈ L² ∩ Ḣˢ`, `0 < s < 1`,
`C_{n,s} ∬ ⟪f(x) − f(y), g(x) − g(y)⟫ ‖x − y‖^{−n−2s} = ∫ (2π‖ξ‖)^{2s} ⟪𝓕f, 𝓕g⟫ dξ`. -/
theorem fracLaplacianForm_eq_integral_fourier (hs0 : 0 < s) (hs1 : s < 1) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hfs : homogeneousSobolevENorm s (hf.toLp f : 𝓢'(E, F)) < ⊤)
    (hgs : homogeneousSobolevENorm s (hg.toLp g : 𝓢'(E, F)) < ⊤) :
    fracLaplacianForm s f g = ∫ ξ, (2 * Real.pi * ‖ξ‖) ^ (2 * s) •
      inner ℂ ((𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ)
        ((𝓕 (hg.toLp g) : Lp F 2 (volume : Measure E)) ξ) := by
  set H : E → ℂ := fun ξ ↦ inner ℂ ((𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ)
    ((𝓕 (hg.toLp g) : Lp F 2 (volume : Measure E)) ξ) with hH
  have hHm : AEStronglyMeasurable H volume :=
    (Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _)
  have h : MeasurePreserving (addProdEquiv (E := E)) (volume.prod volume) (volume.prod volume) :=
    measurePreserving_add_prod
  have h1 : ∫ z : E × E, ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) •
      (inner ℂ (f z.1 - f z.2) (g z.1 - g z.2) : ℂ) =
      ∫ z : E × E, ‖z.1‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) •
        (inner ℂ (f (z.2 + z.1) - f z.2) (g (z.2 + z.1) - g z.2) : ℂ) := by
    rw [Measure.volume_eq_prod, ← h.integral_comp addProdEquiv.measurableEmbedding]
    simp [addProdEquiv]
  have h2 : ∀ y : E, ∫ x, ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) •
      (inner ℂ (f (x + y) - f x) (g (x + y) - g x) : ℂ) =
      ∫ ξ, (‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) * ‖translationDiffSymbol y ξ‖ ^ 2) •
        H ξ := fun y ↦ by
    simp only [mul_smul]
    rw [integral_smul, integral_smul, integral_inner_sub_comp_add_right hf hg y]
  have h3 := integrable_prod_translationDiffSymbol_sq hs0 hs1 hHm
    (integrable_norm_rpow_smul_inner_fourier hs0.le hfs hgs)
  rw [fracLaplacianForm, h1, Measure.volume_eq_prod,
    integral_prod _ (integrable_inner_sub_comp_add_right hs0 hs1 hf hg hfs hgs)]
  simp only [h2]
  rw [integral_integral_swap h3, ← integral_smul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [integral_smul_const, integral_norm_translationDiffSymbol_sq hs0, smul_smul, ← mul_assoc,
    Real.mul_rpow (by positivity) (norm_nonneg ξ)]
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim ξ 0, norm_zero, Real.zero_rpow (by linarith), mul_zero, mul_zero]
  · rw [fracLaplacianConst_mul Module.finrank_pos.ne' hs0 hs1]

/-! ### The weak formulation -/

omit [CompleteSpace F] in
/-- `(2π‖ξ‖)^{2s} φ(ξ)` is in `L²` for a Schwartz function `φ` and `0 ≤ s ≤ 1`. -/
theorem memLp_two_norm_rpow_smul_schwartz (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (φ : 𝓢(E, F)) :
    MemLp (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) • φ ξ) 2 volume := by
  have hm : AEStronglyMeasurable (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) • φ ξ) volume :=
    ((measurable_norm.const_mul _).pow_const _).aestronglyMeasurable.smul
      φ.continuous.aestronglyMeasurable
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ ξ : E, ‖ξ‖ ^ 2 * ‖φ ξ‖ ≤ M := by
    obtain ⟨M, -, hM⟩ := φ.decay 2 0
    exact ⟨M, fun ξ ↦ by simpa using hM ξ⟩
  obtain ⟨M', hM'⟩ : ∃ M : ℝ, ∀ ξ : E, ‖φ ξ‖ ≤ M := by
    obtain ⟨M, -, hM⟩ := φ.decay 0 0
    exact ⟨M, fun ξ ↦ by simpa using hM ξ⟩
  have hpow : ∀ ξ : E, ‖ξ‖ ^ (2 * s) ≤ 1 + ‖ξ‖ ^ 2 := fun ξ ↦ by
    rcases le_total ‖ξ‖ 1 with h | h
    · exact (Real.rpow_le_one (norm_nonneg ξ) h (by linarith)).trans (by linarith [sq_nonneg ‖ξ‖])
    · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : 2 * s ≤ 2)
      rw [Real.rpow_two] at this
      linarith
  have hint : Integrable fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) • φ ξ := by
    refine ((integrable_norm_rpow_smul_schwartz hs0 hs1 φ).smul ((2 * Real.pi) ^ (2 * s))).congr
      (.of_forall fun ξ ↦ ?_)
    simp only [Pi.smul_apply, smul_smul]
    rw [Real.mul_rpow (by positivity) (norm_nonneg ξ)]
  have hbd : ∀ ξ : E, ‖(2 * Real.pi * ‖ξ‖) ^ (2 * s) • φ ξ‖ ≤
      (2 * Real.pi) ^ (2 * s) * (M' + M) := fun ξ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg ξ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right (hpow ξ) (norm_nonneg (φ ξ))
    linarith [hM ξ, hM' ξ]
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (hint.norm.const_mul ((2 * Real.pi) ^ (2 * s) * (M' + M))).mono' (hm.norm.pow 2)
    (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (hbd ξ) (norm_nonneg _)

/-- The `L²` class of a Schwartz function, written with any proof of membership. -/
theorem toLp_schwartz_eq (φ : 𝓢(E, ℂ)) (hφ : MemLp φ 2 volume) : φ.toLp 2 volume = hφ.toLp φ :=
  SchwartzMap.toLp_of_ne_zero _ two_ne_zero

/-- The `L²` Fourier transform of a Schwartz function is its Fourier transform. -/
theorem coeFn_fourier_toLp_schwartz (φ : 𝓢(E, ℂ)) (hφ : MemLp φ 2 volume) :
    ((𝓕 (hφ.toLp φ) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] (𝓕 φ : 𝓢(E, ℂ)) := by
  have h : (𝓕 (hφ.toLp φ) : Lp ℂ 2 (volume : Measure E)) = (𝓕 φ : 𝓢(E, ℂ)).toLp 2 volume := by
    rw [← toLp_schwartz_eq, SchwartzMap.toLp_fourier_eq]
  rw [h]
  exact SchwartzMap.coeFn_toLp _ two_ne_zero volume

/-- Schwartz functions have finite `Ḣˢ` seminorm, `s ≥ 0`. -/
theorem homogeneousSobolevENorm_toLp_schwartz_lt_top (hs0 : 0 ≤ s) (φ : 𝓢(E, ℂ))
    (hφ : MemLp φ 2 volume) : homogeneousSobolevENorm s (hφ.toLp φ : 𝓢'(E, ℂ)) < ⊤ := by
  rw [← toLp_schwartz_eq, Lp.toTemperedDistribution_toLp_eq]
  exact homogeneousSobolevENorm_schwartz_lt_top hs0 φ

/-- `(−Δ)ˢ φ` is the `L²` inverse Fourier transform of `(2π‖ξ‖)^{2s} 𝓕φ`, for a Schwartz function
`φ`. -/
theorem coeFn_fourierInv_toLp_rpow_smul (hs0 : 0 < s) (hs1 : s < 1) (φ : 𝓢(E, ℂ))
    (hG : MemLp (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) • (𝓕 φ : 𝓢(E, ℂ)) ξ) 2 volume) :
    ((𝓕⁻ (hG.toLp _) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] fracLaplacian s φ := by
  have hGi : Integrable (hG.toLp _ : E → ℂ) := by
    refine (((integrable_norm_rpow_smul_schwartz hs0.le hs1.le (𝓕 φ)).smul
      ((2 * Real.pi) ^ (2 * s)))).congr (Filter.EventuallyEq.trans (.of_forall fun ξ ↦ ?_)
        hG.coeFn_toLp.symm)
    simp only [Pi.smul_apply, smul_smul]
    rw [Real.mul_rpow (by positivity) (norm_nonneg ξ)]
  refine (FourierL2.coeFn_fourierInv_ae_eq _ hGi).trans (.of_forall fun x ↦ ?_)
  rw [fracLaplacian_schwartz hs0 hs1, Real.fourierInv_eq, Real.fourierInv_eq]
  refine integral_congr_ae (hG.coeFn_toLp.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, SchwartzMap.fourier_coe]

/-- `(−Δ)ˢ φ ∈ L²` for a Schwartz function `φ`. -/
theorem memLp_two_fracLaplacian_schwartz (hs0 : 0 < s) (hs1 : s < 1) (φ : 𝓢(E, ℂ)) :
    MemLp (fracLaplacian s φ) 2 volume :=
  (memLp_congr_ae (coeFn_fourierInv_toLp_rpow_smul hs0 hs1 φ
    (memLp_two_norm_rpow_smul_schwartz hs0.le hs1.le (𝓕 φ)))).1 (Lp.memLp _)

/-- **Weak formulation**: `C_{n,s} ∬ ⟪f(x) − f(y), φ(x) − φ(y)⟫ ‖x − y‖^{−n−2s} =
∫ ⟪f, (−Δ)ˢ φ⟫` for `f ∈ L² ∩ Ḣˢ` and a Schwartz function `φ`. -/
theorem fracLaplacianForm_eq_integral_inner_fracLaplacian (hs0 : 0 < s) (hs1 : s < 1) {f : E → ℂ}
    (hf : MemLp f 2 volume) (hfs : homogeneousSobolevENorm s (hf.toLp f : 𝓢'(E, ℂ)) < ⊤)
    (φ : 𝓢(E, ℂ)) :
    fracLaplacianForm s f φ = ∫ x, inner ℂ (f x) (fracLaplacian s φ x) := by
  have hφ2 : MemLp φ 2 volume := φ.memLp 2 two_ne_zero
  have hG := memLp_two_norm_rpow_smul_schwartz hs0.le hs1.le (𝓕 φ)
  have h1 : ∫ x, inner ℂ (f x) (fracLaplacian s φ x) =
      inner ℂ (hf.toLp f) (𝓕⁻ (hG.toLp _) : Lp ℂ 2 (volume : Measure E)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, coeFn_fourierInv_toLp_rpow_smul hs0 hs1 φ hG] with x hx hx'
    rw [hx, hx']
  rw [fracLaplacianForm_eq_integral_fourier hs0 hs1 hf hφ2 hfs
    (homogeneousSobolevENorm_toLp_schwartz_lt_top hs0.le φ hφ2), h1, ← Lp.inner_fourier_eq,
    fourier_fourierInv_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_toLp_schwartz φ hφ2, hG.coeFn_toLp] with ξ hξ hξ'
  rw [hξ, hξ', ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right, smul_eq_mul]

end PDEResLib
