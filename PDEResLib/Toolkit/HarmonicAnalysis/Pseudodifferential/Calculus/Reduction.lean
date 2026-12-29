import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.OscillatoryRules
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Operators.RightQuantization

/-!
# Reduction to the left quantization

This file writes the operator `Op_R(c) Op(b)` as an operator with a left symbol:

`Op_R(c) Op(b) f(x) = ∫ e^{2πi x·ξ} σ(x, ξ) f̂(ξ) dξ`, where
`σ(x, ξ) = ∬ e^{−2πi y·η} c(x + y, ξ + η) b(x + y, ξ) dy dη`.

The formulas for products, adjoints and transposes of pseudodifferential operators are special
cases.

## Main results

* `pseudodiffOpRight_eq_oscIntegral`: `Op_R(c) f(x)` as an oscillatory integral.
* `pseudodiffOpRight_pseudodiffOp_apply`: the formula for `Op_R(c) Op(b) f(x)`.
-/

open MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {ι E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {m m₁ m₂ : ℝ}

/-- For a symbol `c` of order `m`, the functions `(y, η) ↦ c(x + y, η)` are amplitudes. -/
theorem IsSymbol.isAmplitude_add_fst {c : E × E → F} (hc : IsSymbol 1 0 m c) (x : E) :
    IsAmplitude |m| fun (_ : ι) q ↦ c (x + q.1, q.2) := by
  have h := ((isSymbol_iff_family.1 hc).reindex fun _ : ι ↦ ()).comp_add_clm
    (fun z ↦ bracket_rpow_nonneg _ _) (fun _ ↦ (x, 0)) (fun _ ↦ ContinuousLinearMap.id ℝ (E × E))
    (w' := fun q ↦ pairBracket q ^ |m|) (q := fun _ ↦ normSeminorm ℝ (E × E)) (A := 1) (B := 2)
    (fun _ q ↦ ?_) zero_le_two fun _ q v ↦ ?_
  · have h1 (q : E × E) : (x + q.1, q.2) = (x, (0 : E)) + q := by ext <;> simp
    simp only [h1]
    exact h
  · simp only [ContinuousLinearMap.id_apply, Prod.snd_add, zero_add, one_mul]
    exact (bracket_rpow_mono (le_abs_self m)).trans
      (Real.rpow_le_rpow (bracket_pos _).le (bracket_snd_le_pairBracket q) (abs_nonneg m))
  · rw [symbolSeminorm_one_zero]
    simp only [ContinuousLinearMap.id_apply, coe_normSeminorm]
    have h2 (ξ : E) : (bracket ξ)⁻¹ * ‖v.2‖ ≤ ‖v.2‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_bracket _))
    linarith [norm_fst_le v, norm_snd_le v, h2 ((x, (0 : E)) + q).2]

/-- For a symbol `b` and a Schwartz function `g`, the functions `(y, η) ↦ ⟨ξ⟩^r b(x + y, ξ) g(ξ)`
are amplitudes, uniformly in `ξ`. -/
theorem IsSymbol.isAmplitude_smul_apply {b : E × E → F →L[ℂ] G} (hb : IsSymbol 1 0 m b)
    (g : 𝓢(E, F)) (x : E) (r : ℝ) :
    IsAmplitude 0 fun ξ (q : E × E) ↦ bracket ξ ^ r • b (x + q.1, ξ) (g ξ) := by
  have h0 : IsSymbol 1 0 0 fun z : E × E ↦ bracket z.2 ^ (-m) • b z := by
    simpa using (isSymbol_bracket_rpow (E := E) (-m)).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hb
  have h1 : IsAmplitude 0 fun ξ (q : E × E) ↦ bracket ξ ^ (-m) • b (x + q.1, ξ) := by
    have h := ((isSymbol_iff_family.1 h0).reindex fun _ : E ↦ ()).comp_add_clm
      (fun z ↦ bracket_rpow_nonneg _ _) (fun ξ ↦ (x, ξ))
      (fun _ ↦ (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.fst ℝ E E))
      (w' := fun q ↦ pairBracket q ^ (0 : ℝ)) (q := fun _ ↦ normSeminorm ℝ (E × E)) (A := 1)
      (by simp) zero_le_one fun _ q v ↦ by
        rw [symbolSeminorm_one_zero]
        simpa using norm_fst_le v
    convert h using 3 with ξ q
    simp
  obtain ⟨C, hC⟩ := (g.isSchwartzFamily.hasSymbolBounds_bracket_smul (r + m)).norm_le
  have h2 := hasSymbolBounds_const (fun _ ↦ normSeminorm ℝ (E × E))
    (c := fun ξ : E ↦ bracket ξ ^ (r + m) • g ξ) fun ξ ↦ by simpa using hC () ξ
  have h3 := HasSymbolBounds.bilinear (ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ) h1 h2
    (fun q ↦ pairBracket_rpow_nonneg _ _) fun _ ↦ zero_le_one
  simp only [mul_one] at h3
  convert h3 using 3 with ξ q
  change _ = (bracket ξ ^ (-m) • b (x + q.1, ξ)) (bracket ξ ^ (r + m) • g ξ)
  rw [smul_apply, ← Complex.coe_smul (bracket ξ ^ (r + m)), map_smul, Complex.coe_smul, smul_smul,
    ← Real.rpow_add (bracket_pos ξ)]
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace G]

/-- **The right quantization as an oscillatory integral.** -/
theorem pseudodiffOpRight_eq_oscIntegral {c : E × E → F →L[ℂ] G} (hc : IsSymbol 1 0 m c)
    (f : 𝓢(E, F)) (x : E) :
    pseudodiffOpRight c f x = oscIntegral fun q ↦ c (x + q.1, q.2) (f (x + q.1)) := by
  -- The inner integral after the translation `y ↦ x + y`.
  have h1 (η : E) : ∫ y, oscPhase (y, η) • c (x + y, η) (f (x + y))
      = (𝐞 ⟪x, η⟫ : ℂ) • dualQuantizeCLM c f η := by
    rw [dualQuantizeCLM_apply hc, ← integral_smul]
    refine Eq.trans ?_ (integral_add_left_eq_self
      (fun y ↦ (𝐞 ⟪x, η⟫ : ℂ) • (𝐞 (-⟪y, η⟫) : ℂ) • c (y, η) (f y)) x)
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [oscPhase, smul_smul]
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_left]
    congr 4
    ring
  let g : 𝓢(E, F) := SchwartzMap.compSubConstCLM ℂ (-x) f
  have hg (y : E) : g y = f (x + y) := by
    change f (y - -x) = _
    rw [sub_neg_eq_add, add_comm]
  have hB (k : ℕ) : IsAmplitude |m| fun _ : Unit ↦
      fun q : E × E ↦ bracket q.1 ^ (k : ℝ) • c (x + q.1, q.2) (f (x + q.1)) := by
    have h2 : HasSymbolBounds (fun _ : E × E ↦ (1 : ℝ)) (fun _ ↦ normSeminorm ℝ (E × E))
        fun (_ : Unit) q ↦ bracket q.1 ^ (k : ℝ) • g q.1 :=
      (g.isSchwartzFamily.hasSymbolBounds_bracket_smul (k : ℝ)).comp_clm (fun _ ↦ zero_le_one)
        (fun _ ↦ ContinuousLinearMap.fst ℝ E E) (A := 1) (by simp) zero_le_one
        fun _ q v ↦ by simpa using norm_fst_le v
    have h3 := HasSymbolBounds.bilinear (ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ)
      (hc.isAmplitude_add_fst x) h2 (fun q ↦ pairBracket_rpow_nonneg _ _) fun _ ↦ zero_le_one
    simp only [mul_one, hg] at h3
    convert h3 using 3 with i q
    exact ((c (x + q.1, q.2)).restrictScalars ℝ).map_smul _ _ |>.symm
  have hint : Integrable fun η ↦ (𝐞 ⟪x, η⟫ : ℂ) • dualQuantizeCLM c f η := by
    have h2 : Continuous fun η : E ↦ (𝐞 ⟪x, η⟫ : ℂ) :=
      contDiff_fourierChar.continuous.comp (continuous_const.inner continuous_id)
    refine (dualQuantizeCLM c f).integrable.norm.mono'
      (h2.smul (dualQuantizeCLM c f).continuous).aestronglyMeasurable (.of_forall fun η ↦ ?_)
    rw [norm_smul, Circle.norm_coe, one_mul]
  rw [oscIntegral_eq_integral_integral hB (by simpa only [h1] using hint)]
  simp only [h1]
  rw [pseudodiffOpRight_apply hc]
  simp only [dualQuantizeCLM_apply hc]

/-- **Reduction to the left quantization**: the operator `Op_R(c) Op(b)` has the left symbol
`∬ e^{−2πi y·η} c(x + y, ξ + η) b(x + y, ξ) dy dη`. -/
theorem pseudodiffOpRight_pseudodiffOp_apply [CompleteSpace H] {c : E × E → G →L[ℂ] H}
    {b : E × E → F →L[ℂ] G} (hc : IsSymbol 1 0 m₁ c) (hb : IsSymbol 1 0 m₂ b) (f : 𝓢(E, F))
    (x : E) : pseudodiffOpRight c (pseudodiffOp b f) x = ∫ ξ, (𝐞 ⟪x, ξ⟫ : ℂ) •
      oscIntegral fun q ↦ c (x + q.1, ξ + q.2) (b (x + q.1, ξ) (𝓕 f ξ)) := by
  let N (ξ : E) (q : E × E) : H := c (x + q.1, q.2) (b (x + q.1, ξ) ((𝓕 f : 𝓢(E, F)) ξ))
  have hN (r : ℕ) : IsAmplitude (|m₁| + 0) fun ξ q ↦ bracket ξ ^ (r : ℝ) • N ξ q := by
    have h := IsAmplitude.bilinear (ContinuousLinearMap.restrictScalarsL ℂ G H ℝ ℝ)
      (hc.isAmplitude_add_fst (ι := E) x) (hb.isAmplitude_smul_apply (𝓕 f : 𝓢(E, F)) x r)
    convert h using 3 with ξ q
    exact ((c (x + q.1, q.2)).restrictScalars ℝ).map_smul _ _ |>.symm
  have hsm : ContDiff ℝ ∞ fun z : (E × E) × E ↦ N z.2 z.1 := by
    have h1 : ContDiff ℝ ∞ fun z : (E × E) × E ↦ c (x + z.1.1, z.1.2) :=
      hc.contDiff.comp ((contDiff_const.add (contDiff_fst.comp contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_fst))
    have h2 : ContDiff ℝ ∞ fun z : (E × E) × E ↦ b (x + z.1.1, z.2) :=
      hb.contDiff.comp ((contDiff_const.add (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd)
    have h3 : ContDiff ℝ ∞ fun z : (E × E) × E ↦ (𝓕 f : 𝓢(E, F)) z.2 :=
      ((𝓕 f : 𝓢(E, F)).smooth ⊤).comp contDiff_snd
    exact ((ContinuousLinearMap.restrictScalarsL ℂ G H ℝ ℝ).contDiff.comp h1).clm_apply
      (((ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ).contDiff.comp h2).clm_apply h3)
  rw [pseudodiffOpRight_eq_oscIntegral hc]
  refine Eq.trans (congrArg oscIntegral (funext fun q ↦ ?_))
    (oscIntegral_integral_fourierChar hN hsm x)
  rw [pseudodiffOp_apply hb, ← ContinuousLinearMap.integral_comp_comm _
    (hb.integrable_quantize f (x + q.1))]
  simp only [map_smul, N]

end PDEResLib
