import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.OscillatoryFubini
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Evaluation of oscillatory integrals

This file evaluates the oscillatory integral `∬ e^{−2πi y·η} B(y, η) dy dη` in the cases that lead
to the formulas for adjoints and products of pseudodifferential operators, and to their expansions.

## Main results

* `oscIntegral_eq_integral_integral`: if `B` decays rapidly in `y`, the oscillatory integral is the
  iterated integral, first in `y` and then in `η`.
* `oscIntegral_comp_fst`: for a function `C(y)` the oscillatory integral is `C(0)`.
* `oscIntegral_inner_smul`: a factor `u·η` becomes the derivative `(2πi)⁻¹ u·∂_y`.
* `oscIntegral_integral_fourierChar`: the formula behind the products and adjoints of operators.
-/

open MeasureTheory Filter
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform SchwartzMap

noncomputable section

namespace PDEResLib

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℝ E]

/-! ### Cutoffs in one variable -/

/-- The cutoff `χ_n(0, η)` in the second variable. -/
private def cutoffSnd (n : ℕ) (η : E) : ℝ :=
  oscCutoff n ((0 : E), η)

/-- The cutoffs in the second variable are smooth. -/
private theorem contDiff_cutoffSnd (n : ℕ) : ContDiff ℝ ∞ (cutoffSnd n : E → ℝ) :=
  (contDiff_oscCutoff n).comp (contDiff_const.prodMk contDiff_id)

/-- The cutoffs in the second variable have compact support. -/
private theorem hasCompactSupport_cutoffSnd (n : ℕ) : HasCompactSupport (cutoffSnd n : E → ℝ) :=
  (hasCompactSupport_oscCutoff (E := E) n).comp_isClosedEmbedding
    ((LinearMap.inr ℝ E E).isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 LinearMap.inr_injective))

/-- The derivatives of the cutoffs in one variable are bounded uniformly in `n`. -/
private theorem hasSymbolBounds_cutoffSnd (L : E × E →L[ℝ] E) :
    HasSymbolBounds (fun q : E × E ↦ pairBracket q ^ (0 : ℝ)) (fun _ ↦ normSeminorm ℝ (E × E))
      fun (n : ℕ) (q : E × E) ↦ cutoffSnd n (L q) := by
  refine hasSymbolBounds_oscCutoff.comp_clm (fun q ↦ pairBracket_rpow_nonneg _ _)
    (fun _ ↦ (ContinuousLinearMap.inr ℝ E E).comp L) (A := 1) (by simp) (norm_nonneg L)
    fun _ q v ↦ ?_
  simpa [Prod.norm_def] using L.le_opNorm v

/-- Near every point the cutoffs in one variable are eventually equal to `1`. -/
private theorem eventually_cutoffSnd_eq_one (L : E × E →L[ℝ] E) (q : E × E) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ r in 𝓝 q, cutoffSnd n (L r) = 1 := by
  filter_upwards [eventually_oscCutoff_eq_one ((0 : E), L q)] with n hn
  exact ((continuous_const.prodMk L.continuous).tendsto q).eventually hn

variable [MeasurableSpace E] [BorelSpace E] {M : ℝ} {B : E × E → H}

/-- The oscillatory integral is the limit of the ones with cutoffs in one variable. -/
private theorem tendsto_oscIntegral_cutoffSnd (hB : IsAmplitude M fun _ : Unit ↦ B)
    (L : E × E →L[ℝ] E) :
    Tendsto (fun n : ℕ ↦ oscIntegral fun q ↦ cutoffSnd n (L q) • B q) atTop
      (𝓝 (oscIntegral B)) := by
  have h1 : IsAmplitude M fun (n : ℕ) q ↦ cutoffSnd n (L q) • B q := by
    simpa using IsAmplitude.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hasSymbolBounds_cutoffSnd L)
      (HasSymbolBounds.reindex hB fun _ : ℕ ↦ ())
  refine h1.tendsto_oscIntegral hB fun q ↦ ?_
  filter_upwards [eventually_cutoffSnd_eq_one L q] with n hn
  filter_upwards [hn] with r hr
  simp [hr]

/-! ### Iterated integrals -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `⟨y⟩^k B` has growth `M` for every `k`, then `B` with a cutoff in `η` decays rapidly. -/
private theorem isAmplitude_cutoffSnd_smul (hB : ∀ k : ℕ, IsAmplitude M fun _ : Unit ↦
      fun q ↦ bracket q.1 ^ (k : ℝ) • B q) (n k : ℕ) :
    IsAmplitude (-k + M) fun _ : Unit ↦ fun q ↦ cutoffSnd n q.2 • B q := by
  have h1 : HasSymbolBounds (fun q : E × E ↦ bracket q.1 ^ (-(k : ℝ)))
      (fun _ ↦ normSeminorm ℝ (E × E)) fun (_ : Unit) q ↦ bracket q.1 ^ (-(k : ℝ)) := by
    refine (hasSymbolBounds_bracket_rpow (E := E) (-(k : ℝ))).comp_clm
      (fun ξ ↦ bracket_rpow_nonneg _ _) (fun _ ↦ ContinuousLinearMap.fst ℝ E E) (A := 1) (by simp)
      zero_le_one fun _ q v ↦ ?_
    rw [bracketSeminorm_apply, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_bracket _))).trans
      (norm_fst_le v)
  have h2 : HasSymbolBounds (fun q : E × E ↦ bracket q.2 ^ (-(k : ℝ)))
      (fun _ ↦ normSeminorm ℝ (E × E)) fun (_ : Unit) q ↦ cutoffSnd n q.2 :=
    (hasSymbolBounds_of_hasCompactSupport (ι := Unit) (contDiff_cutoffSnd (E := E) n)
      (hasCompactSupport_cutoffSnd n) (contDiff_bracket_rpow (-(k : ℝ))).continuous
      fun ξ ↦ bracket_rpow_pos _ _).comp_clm
      (fun ξ ↦ bracket_rpow_nonneg _ _) (fun _ ↦ ContinuousLinearMap.snd ℝ E E) (A := 1) (by simp)
      zero_le_one fun _ q v ↦ by simpa using norm_snd_le v
  have h3 := h1.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h2 (fun q ↦ bracket_rpow_nonneg _ _)
    fun q ↦ bracket_rpow_nonneg _ _
  have h4 := h3.mono_weight
    (fun q ↦ mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _))
    (w₁ := fun q ↦ pairBracket q ^ (-(k : ℝ))) (A := 1) fun q ↦ by
      rw [one_mul, ← Real.mul_rpow (bracket_pos _).le (bracket_pos _).le]
      exact Real.rpow_le_rpow_of_nonpos (pairBracket_pos q) (pairBracket_le_mul q) (by simp)
  have h5 := IsAmplitude.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h4 (hB k)
  convert h5 using 3 with i q
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [mul_comm, mul_smul, smul_smul (bracket q.1 ^ (-(k : ℝ))), ← Real.rpow_add (bracket_pos _)]
  simp

/-- **Oscillatory integrals as iterated integrals.** If `B` decays rapidly in `y`, and if the
integral in `y` is integrable in `η`, then the oscillatory integral is the iterated integral. -/
theorem oscIntegral_eq_integral_integral (hB : ∀ k : ℕ, IsAmplitude M fun _ : Unit ↦
      fun q ↦ bracket q.1 ^ (k : ℝ) • B q)
    (hI : Integrable fun η : E ↦ ∫ y : E, oscPhase (y, η) • B (y, η)) :
    oscIntegral B = ∫ η : E, ∫ y : E, oscPhase (y, η) • B (y, η) := by
  have hB0 : IsAmplitude M fun _ : Unit ↦ B := by simpa using hB 0
  refine tendsto_nhds_unique
    (tendsto_oscIntegral_cutoffSnd hB0 (ContinuousLinearMap.snd ℝ E E)) ?_
  have h1 (n : ℕ) : (oscIntegral fun q ↦ cutoffSnd n (ContinuousLinearMap.snd ℝ E E q) • B q)
      = ∫ η : E, cutoffSnd n η • ∫ y : E, oscPhase (y, η) • B (y, η) := by
    obtain ⟨k, hk⟩ := exists_sub_lt_neg_finrank (E := E) M
    have h2 := isAmplitude_cutoffSnd_smul hB n k
    have h3 : -(k : ℝ) + M < -Module.finrank ℝ (E × E) := by linarith
    refine (h2.oscIntegral_eq_integral h3 ()).trans ?_
    refine (integral_prod_symm _ (h2.integrable_oscPhase_smul h3 ())).trans ?_
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    simp only [← integral_smul]
    exact integral_congr_ae (.of_forall fun y ↦ smul_comm _ _ _)
  simp only [h1]
  refine tendsto_integral_of_dominated_convergence _ (fun n ↦
    ((contDiff_cutoffSnd n).continuous.aestronglyMeasurable.smul hI.1)) hI.norm
    (fun n ↦ .of_forall fun η ↦ ?_) (.of_forall fun η ↦ ?_)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_oscCutoff_le n _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoffSnd_eq_one (ContinuousLinearMap.snd ℝ E E) (0, η)] with n hn
    simp [show cutoffSnd n η = 1 from hn.self_of_nhds]

/-! ### Functions of `y` -/

/-- **Evaluation at the origin**: the oscillatory integral of a function `C(y)` is `C(0)`. -/
theorem oscIntegral_comp_fst [CompleteSpace H] {C : E → H}
    (hC : IsAmplitude M fun _ : Unit ↦ fun q : E × E ↦ C q.1) :
    (oscIntegral fun q : E × E ↦ C q.1) = C 0 := by
  have hCs : ContDiff ℝ ∞ C :=
    (hC.contDiff ()).comp (contDiff_id.prodMk (contDiff_const (c := (0 : E))))
  have h0 : ∀ n : ℕ, (oscIntegral fun q : E × E ↦
      cutoffSnd n (ContinuousLinearMap.fst ℝ E E q) • C q.1)
        = cutoffSnd n (0 : E) • C 0 := fun n ↦ by
    let g : 𝓢(E, H) := (hasCompactSupport_cutoffSnd (E := E) n).smul_right.toSchwartzMap
      ((contDiff_cutoffSnd n).smul hCs)
    have hg (y : E) : g y = cutoffSnd n y • C y := rfl
    have h1 (k : ℕ) : IsAmplitude (0 : ℝ) fun _ : Unit ↦
        fun q : E × E ↦ bracket q.1 ^ (k : ℝ) • g q.1 :=
      (g.isSchwartzFamily.hasSymbolBounds_bracket_smul (k : ℝ)).comp_clm (fun _ ↦ zero_le_one)
        (fun _ ↦ ContinuousLinearMap.fst ℝ E E) (A := 1) (by simp) zero_le_one
        fun _ q v ↦ by simpa using norm_fst_le v
    have h2 (η : E) : ∫ y : E, oscPhase (y, η) • g y = 𝓕 g η := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      rfl
    have h3 := oscIntegral_eq_integral_integral (B := fun q ↦ g q.1) h1 (by
      simp only [h2]
      exact (𝓕 g : 𝓢(E, H)).integrable)
    simp only [h2] at h3
    refine h3.trans ?_
    have h4 : 𝓕⁻ (𝓕 g : 𝓢(E, H)) = g := FourierTransform.fourierInv_fourier_eq g
    have h5 := congrArg (fun f : 𝓢(E, H) ↦ f 0) h4
    simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h5
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h5
    exact h5.trans (hg 0)
  have h6 : Tendsto (fun n : ℕ ↦ cutoffSnd n (0 : E) • C 0) atTop (𝓝 (C 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_oscCutoff_eq_one (0 : E × E)] with n hn
    simp [show cutoffSnd n (0 : E) = 1 from hn.self_of_nhds]
  exact tendsto_nhds_unique
    ((tendsto_oscIntegral_cutoffSnd hC (ContinuousLinearMap.fst ℝ E E)).congr h0) h6

/-! ### Integration by parts -/

/-- **Integration by parts**: a factor `u·η` in an oscillatory integral can be replaced by the
derivative `(2πi)⁻¹ u·∂_y`. -/
theorem oscIntegral_inner_smul (hB : IsAmplitude M fun _ : Unit ↦ B) (u : E) :
    (oscIntegral fun q ↦ ⟪u, q.2⟫ • B q)
      = (2 * π * Complex.I)⁻¹ • oscIntegral fun q ↦ fderiv ℝ B q (u, 0) := by
  have hC := HasSymbolBounds.reindex hB.oscCutoff_smul fun n : ℕ ↦ (n, ())
  let ℓ : E × E →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ E E)
  have hev (q : E × E) : ∀ᶠ n : ℕ in atTop, (fun q ↦ oscCutoff n q • B q) =ᶠ[𝓝 q] B := by
    filter_upwards [eventually_oscCutoff_eq_one q] with n hn
    filter_upwards [hn] with r hr
    simp [hr]
  have h1 : Tendsto (fun n : ℕ ↦ oscIntegral fun q ↦ ℓ q • oscCutoff n q • B q) atTop
      (𝓝 (oscIntegral fun q ↦ ℓ q • B q)) := by
    refine (IsAmplitude.clm_smul hC ℓ).tendsto_oscIntegral (hB.clm_smul ℓ) fun q ↦ ?_
    filter_upwards [hev q] with n hn
    filter_upwards [hn] with r hr
    rw [hr]
  have h2 : Tendsto (fun n : ℕ ↦ oscIntegral fun q ↦
      fderiv ℝ (fun q ↦ oscCutoff n q • B q) q (u, 0)) atTop
      (𝓝 (oscIntegral fun q ↦ fderiv ℝ B q (u, 0))) := by
    refine (IsAmplitude.fderiv_apply hC (u, 0)).tendsto_oscIntegral (hB.fderiv_apply (u, 0))
      fun q ↦ ?_
    filter_upwards [hev q] with n hn
    filter_upwards [hn.eventuallyEq_nhds] with r hr
    rw [hr.fderiv_eq]
  refine tendsto_nhds_unique h1 ((h2.const_smul (2 * π * Complex.I)⁻¹).congr fun n ↦ ?_)
  -- The identity for amplitudes with compact support.
  have hD : IsAmplitude (-Module.finrank ℝ (E × E) - 2) fun _ : Unit ↦
      fun q ↦ oscCutoff n q • B q :=
    hasSymbolBounds_of_hasCompactSupport ((contDiff_oscCutoff n).smul (hB.contDiff ()))
      ((hasCompactSupport_oscCutoff n).smul_right) (continuous_pairBracket_rpow _)
      fun q ↦ Real.rpow_pos_of_pos (pairBracket_pos q) _
  have := isAddHaarMeasure_volume_prod (E := E)
  have hθ (q : E × E) : fderiv ℝ (fun q : E × E ↦ -⟪q.1, q.2⟫) q (u, 0) = -ℓ q := by
    rw [fderiv_fun_neg, neg_apply, fderiv_inner_apply ℝ differentiableAt_fst differentiableAt_snd,
      fderiv_fst, fderiv_snd]
    simp [ℓ]
  have h3 := hD.clm_smul ℓ
  have h4 := hD.fderiv_apply (u, 0)
  have hc (q : E × E) (v : H) : (2 * π * Complex.I * fderiv ℝ (fun q : E × E ↦ -⟪q.1, q.2⟫) q (u, 0)
      : ℂ) • oscPhase q • v = -((2 * π * Complex.I) • oscPhase q • ℓ q • v) := by
    rw [hθ, ← Complex.coe_smul (ℓ q), smul_smul, smul_smul, smul_smul, ← neg_smul]
    push_cast
    ring_nf
  have h5 := integral_fourierChar_smul_fderiv (μ := volume) (θ := fun q : E × E ↦ -⟪q.1, q.2⟫)
    (g := fun q ↦ oscCutoff n q • B q) (v := (u, 0))
    (differentiable_fst.inner ℝ differentiable_snd).neg
    ((hD.contDiff ()).differentiable (by simp)) (hD.integrable_oscPhase_smul (by linarith) ())
    (h4.integrable_oscPhase_smul (by linarith) ())
    (((h3.integrable_oscPhase_smul (by linarith) ()).smul (2 * π * Complex.I)).neg.congr
      (.of_forall fun q ↦ (hc q _).symm))
  rw [h3.oscIntegral_eq_integral (by linarith) (), h4.oscIntegral_eq_integral (by linarith) ()]
  have h6 : ∫ q, oscPhase q • fderiv ℝ (fun q ↦ oscCutoff n q • B q) q (u, 0)
      = (2 * π * Complex.I) • ∫ q, oscPhase q • ℓ q • oscCutoff n q • B q := by
    refine h5.trans ?_
    rw [← integral_neg, ← integral_smul]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    exact (congrArg Neg.neg (hc q _)).trans (neg_neg _)
  rw [h6, inv_smul_smul₀ Complex.two_pi_I_ne_zero]

/-! ### The formula for products and adjoints -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If the amplitudes `N ξ` decay rapidly in `ξ`, then so do `e^{2πi y·ξ} N ξ`. -/
theorem isAmplitude_fourierChar_smul {N : E → E × E → H}
    (hN : ∀ r : ℕ, IsAmplitude M fun ξ q ↦ bracket ξ ^ (r : ℝ) • N ξ q) (r : ℕ) :
    IsAmplitude M fun ξ q ↦ bracket ξ ^ (r : ℝ) • (𝐞 ⟪q.1, ξ⟫ : ℂ) • N ξ q := by
  have hs1 (ξ : E) : ContDiff ℝ ∞ fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ) :=
    contDiff_fourierChar.comp (contDiff_id.inner ℝ contDiff_const)
  have hs2 (ξ : E) : ContDiff ℝ ∞ fun q : E × E ↦ (𝐞 ⟪q.1, ξ⟫ : ℂ) := (hs1 ξ).comp contDiff_fst
  have hs3 (ξ : E) : ContDiff ℝ ∞ (N ξ) := by simpa using (hN 0).contDiff ξ
  refine ⟨fun ξ ↦ contDiff_const.smul ((hs2 ξ).smul (hs3 ξ)), fun n ↦ ?_⟩
  obtain ⟨A, hA0, hA⟩ := exists_norm_iteratedFDeriv_fourierChar_inner_le (E := E) n
  obtain ⟨C, hC1, hC⟩ := (hN (r + n)).exists_bound (fun q ↦ pairBracket_rpow_nonneg _ _) n
  let L : ℂ →L[ℝ] H →L[ℝ] H := ContinuousLinearMap.lsmul ℝ ℂ
  refine ⟨‖L‖ * (2 * n) ^ n * A * C, fun ξ q v ↦ ?_⟩
  have hξ := bracket_pos ξ
  have hw := pairBracket_rpow_nonneg q M
  have hp (u : E × E) : (‖bracket ξ‖₊ • normSeminorm ℝ (E × E)) u = bracket ξ * ‖u‖ := by
    change ‖bracket ξ‖ * ‖u‖ = _
    rw [Real.norm_of_nonneg hξ.le]
  have h1 := norm_iteratedFDeriv_bilinear_apply_le L (hs2 ξ) (hs3 ξ) (x := q)
    (p := ‖bracket ξ‖₊ • normSeminorm ℝ (E × E)) (n := n) (C := A)
    (D := (bracket ξ ^ ((r + n : ℕ) : ℝ))⁻¹ * (C * pairBracket q ^ M)) hA0 (by positivity)
    (fun k hk v ↦ ?_) (fun k hk v ↦ ?_) v
  · have h2 : iteratedFDeriv ℝ n (fun q ↦ bracket ξ ^ (r : ℝ) • (𝐞 ⟪q.1, ξ⟫ : ℂ) • N ξ q) q
        = bracket ξ ^ (r : ℝ) • iteratedFDeriv ℝ n (fun q ↦ (𝐞 ⟪q.1, ξ⟫ : ℂ) • N ξ q) q :=
      iteratedFDeriv_const_smul_apply' (((hs2 ξ).smul (hs3 ξ)).contDiffAt.of_le
        (by exact_mod_cast le_top))
    rw [h2, smul_apply, norm_smul,
      Real.norm_of_nonneg (bracket_rpow_nonneg ξ _)]
    refine (mul_le_mul_of_nonneg_left h1 (bracket_rpow_nonneg ξ _)).trans_eq ?_
    simp only [hp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      coe_normSeminorm]
    have h3 : bracket ξ ^ ((r + n : ℕ) : ℝ) = bracket ξ ^ (r : ℝ) * bracket ξ ^ n := by
      rw [← Real.rpow_natCast (bracket ξ) n, ← Real.rpow_add hξ]
      push_cast
      rfl
    rw [h3]
    field_simp
  · have h2 := (ContinuousLinearMap.fst ℝ E E).iteratedFDeriv_comp_right (hs1 ξ) q
      (i := k) (by exact_mod_cast le_top)
    have h3 : (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) ∘ ContinuousLinearMap.fst ℝ E E
        = fun q : E × E ↦ (𝐞 ⟪q.1, ξ⟫ : ℂ) := rfl
    rw [← h3, h2, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    refine (hA k hk ξ _ _).trans ?_
    gcongr with j
    rw [hp]
    change ‖bracket ξ‖ * ‖(v j).1‖ ≤ _
    rw [Real.norm_of_nonneg hξ.le]
    gcongr
    exact norm_fst_le _
  · have h2 := hC k hk ξ q v
    have h3 : iteratedFDeriv ℝ k (fun q ↦ bracket ξ ^ ((r + n : ℕ) : ℝ) • N ξ q) q
        = bracket ξ ^ ((r + n : ℕ) : ℝ) • iteratedFDeriv ℝ k (N ξ) q :=
      iteratedFDeriv_const_smul_apply' ((hs3 ξ).contDiffAt.of_le (by exact_mod_cast le_top))
    have h4 := bracket_rpow_pos ξ ((r + n : ℕ) : ℝ)
    rw [h3, smul_apply, norm_smul, Real.norm_of_nonneg h4.le] at h2
    rw [mul_assoc, le_inv_mul_iff₀ h4]
    refine h2.trans ?_
    gcongr with j
    rw [hp]
    exact le_mul_of_one_le_left (norm_nonneg (v j)) (one_le_bracket ξ)

/-- **The formula behind products and adjoints of pseudodifferential operators.** If the amplitudes
`N ξ` decay rapidly in `ξ`, the oscillatory integral of `∫ e^{2πi (x+y)·ξ} N_ξ(y, η) dξ` is the
integral of `e^{2πi x·ξ}` times the oscillatory integral of `N_ξ(y, ξ + η)`. -/
theorem oscIntegral_integral_fourierChar [CompleteSpace H] {N : E → E × E → H}
    (hN : ∀ r : ℕ, IsAmplitude M fun ξ q ↦ bracket ξ ^ (r : ℝ) • N ξ q)
    (hsm : ContDiff ℝ ∞ fun z : (E × E) × E ↦ N z.2 z.1) (x : E) :
    (oscIntegral fun q ↦ ∫ ξ, (𝐞 ⟪x + q.1, ξ⟫ : ℂ) • N ξ q)
      = ∫ ξ, (𝐞 ⟪x, ξ⟫ : ℂ) • oscIntegral fun q ↦ N ξ (q.1, ξ + q.2) := by
  let r : ℕ := Module.finrank ℝ E + 1
  have hr : Integrable fun ξ : E ↦ bracket ξ ^ (-(r : ℝ)) :=
    integrable_bracket_rpow (by simp [r])
  have hbr (ξ : E) (v : H) : bracket ξ ^ (-(r : ℝ)) • bracket ξ ^ (r : ℝ) • v = v := by
    rw [smul_smul, ← Real.rpow_add (bracket_pos ξ)]
    simp
  have h0 := isAmplitude_fourierChar_smul hN 0
  have h1 : IsAmplitude (0 + M) fun ξ q ↦
      (𝐞 ⟪x, ξ⟫ : ℂ) • bracket ξ ^ (r : ℝ) • (𝐞 ⟪q.1, ξ⟫ : ℂ) • N ξ q := by
    refine IsAmplitude.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) (g := fun ξ _ ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) ?_
      (isAmplitude_fourierChar_smul hN r)
    simpa only [Real.rpow_zero] using hasSymbolBounds_const (fun _ ↦ normSeminorm ℝ (E × E))
      (c := fun ξ : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) (C := 1) fun ξ ↦ (Circle.norm_coe _).le
  have hc {f : (E × E) × E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun z ↦ (𝐞 (f z) : ℂ) :=
    contDiff_fourierChar.comp hf
  have h2 : ContDiff ℝ ∞ fun z : (E × E) × E ↦
      (𝐞 ⟪x, z.2⟫ : ℂ) • bracket z.2 ^ (r : ℝ) • (𝐞 ⟪z.1.1, z.2⟫ : ℂ) • N z.2 z.1 :=
    (hc (contDiff_const.inner ℝ contDiff_snd)).smul
      (((contDiff_bracket_rpow _).comp contDiff_snd).smul
        ((hc ((contDiff_fst.comp contDiff_fst).inner ℝ contDiff_snd)).smul hsm))
  have h3 := oscIntegral_integral h1 hr (continuous_iteratedFDeriv_prodMk h2)
  have h4 (q : E × E) (ξ : E) : bracket ξ ^ (-(r : ℝ)) • (𝐞 ⟪x, ξ⟫ : ℂ) • bracket ξ ^ (r : ℝ)
      • (𝐞 ⟪q.1, ξ⟫ : ℂ) • N ξ q = (𝐞 ⟪x + q.1, ξ⟫ : ℂ) • N ξ q := by
    rw [smul_comm (𝐞 ⟪x, ξ⟫ : ℂ), hbr, smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      inner_add_left]
  simp only [h4] at h3
  rw [h3]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hNξ : IsAmplitude M fun _ : Unit ↦ N ξ := by
    simpa using HasSymbolBounds.reindex (hN 0) fun _ : Unit ↦ ξ
  have h5 : IsAmplitude M fun _ : Unit ↦ fun q ↦ (𝐞 ⟪q.1, ξ⟫ : ℂ) • N ξ q := by
    simpa using HasSymbolBounds.reindex h0 fun _ : Unit ↦ ξ
  have h6 := h5.oscIntegral_smul ((𝐞 ⟪x, ξ⟫ : ℂ) * ((bracket ξ ^ (r : ℝ) : ℝ) : ℂ)) ()
  simp only [mul_smul, Complex.coe_smul] at h6
  simp only [h6]
  rw [smul_comm (𝐞 ⟪x, ξ⟫ : ℂ), hbr, oscIntegral_fourierChar_smul hNξ]

end PDEResLib
