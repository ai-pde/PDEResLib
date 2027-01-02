import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Commutator
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Space
import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Dyadic
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz
import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity

/-!
# The commutator of `⟨D⟩^m` with multiplication by a Schwartz function

For `m ∈ ℝ`, a Schwartz multiplier `φ ∈ 𝓢(E, ℂ)` and `f ∈ 𝓢(E, F)` (`F` a complex Hilbert space),
the commutator `[⟨D⟩^m, φ] f = ⟨D⟩^m (φ f) − φ ⟨D⟩^m f` (`PDEResLib.besselPotentialCommutator`)
gains one derivative:

  `‖[⟨D⟩^m, φ] f‖_{H^s} ≤ C₀ (∫ |ζ| ⟨ζ⟩^{|m−1|+|s|} |𝓕φ(ζ)| dζ) ‖f‖_{H^{s+m−1}}`,
  `C₀ = |m| 2^{|m−1|/2} 2^{|s|/2}`,

for **all real** `m` and `s` (`enorm_ofSchwartz_besselPotentialCommutator_le`). For a dilate
`φ = ϕ(t⁻¹ ·)`, `t ≥ 1`, the first moment of `𝓕φ` is `t⁻¹` times that of `𝓕ϕ`; hence for the
dyadic cutoffs `θ_j = χ.block j` of a `Besov.Cutoff` used in **physical space**,

  `‖[⟨D⟩^m, θ_j] f‖_{H^s} ≤ C 2^{−j} ‖f‖_{H^{s+m−1}}`,  uniformly in `j`

(`exists_enorm_ofSchwartz_besselPotentialCommutator_blockSchwartz_le`). With `s = 0` this is the
commutator estimate behind the dyadic profile of weighted Sobolev spaces in L.-B. He, *Sharp bounds
for Boltzmann and Landau collision operators* (Ann. Sci. ÉNS 2018), Lemma 5.3 and the proof of
Theorem 5.1, in the case of the phase-space cutoffs `P_k = ϕ(2^{−k} ·)` of He (1.33).

The proof is on the Fourier side: `𝓕([⟨D⟩^m, φ] f)` is the commutator kernel
`besselCommConv B m (𝓕φ) (𝓕f)(ξ) = ∫ (⟨ξ⟩^m − ⟨ξ − ζ⟩^m) 𝓕φ(ζ) 𝓕f(ξ − ζ) dζ` of
`Sobolev/Bessel/Products/Commutator.lean` with `B = (·) • (·)`
(`fourier_besselPotentialCommutator_apply`). That file bounds the kernel for `m ≥ 1` (Kato–Ponce,
`[J^s, B(u, ·)]` with `u ∈ H^s`); here it is bounded for **every real `m`** when `G₁` has a first
moment (`lintegral_enorm_besselCommConv_sq_le`), from the mean value bound
`|⟨ξ⟩^m − ⟨η⟩^m| ≤ |m| 2^{|m−1|/2} |ξ − η| ⟨ξ − η⟩^{|m−1|} ⟨η⟩^{m−1}` (`abs_bracket_rpow_sub_le`),
Peetre's inequality and Young's inequality `L¹ ⋆ L² → L²`.

## Main definitions

* `PDEResLib.besselPotentialCommutator m φ : 𝓢(E, F) →L[ℂ] 𝓢(E, F)`, `f ↦ ⟨D⟩^m (φ f) − φ ⟨D⟩^m f`.

## Main results

* `PDEResLib.abs_bracket_rpow_sub_le`: the mean value bound for `⟨·⟩^m`, all real `m`.
* `PDEResLib.lintegral_mul_enorm_fourier_comp_smul`: dilation of weighted `L¹` norms of `𝓕φ`.
* `PDEResLib.lintegral_enorm_besselCommConv_sq_le`: the kernel estimate, all real orders.
* `PDEResLib.fourier_besselPotentialCommutator_apply`: the commutator on the Fourier side.
* `PDEResLib.enorm_ofSchwartz_besselPotentialCommutator_le`: the commutator estimate.
* `PDEResLib.enorm_ofSchwartz_besselPotentialCommutator_le_of_dilate`: the gain `t⁻¹` for dilates.
* `PDEResLib.exists_enorm_ofSchwartz_besselPotentialCommutator_blockSchwartz_le`: the dyadic form.
-/

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

/-! ### Mean value bounds -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Mean value bound for `⟨·⟩^m`**, every real `m`:
`|⟨ξ⟩^m − ⟨η⟩^m| ≤ |m| 2^{|m−1|/2} ‖ξ − η‖ ⟨ξ − η⟩^{|m−1|} ⟨η⟩^{m−1}`. -/
theorem abs_bracket_rpow_sub_le (ξ η : E) (m : ℝ) :
    |bracket ξ ^ m - bracket η ^ m| ≤
      |m| * 2 ^ (|m - 1| / 2) * ‖ξ - η‖ * bracket (ξ - η) ^ |m - 1| * bracket η ^ (m - 1) := by
  have hξ := bracket_pos ξ
  have hη := bracket_pos η
  have hd := bracket_pos (ξ - η)
  have h1 : 1 ≤ 2 ^ (|m - 1| / 2) * bracket (ξ - η) ^ |m - 1| :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by positivity))
      (Real.one_le_rpow (one_le_bracket _) (abs_nonneg _))
  calc |bracket ξ ^ m - bracket η ^ m|
      ≤ |m| * max (bracket ξ ^ (m - 1)) (bracket η ^ (m - 1)) * |bracket ξ - bracket η| :=
        abs_rpow_sub_rpow_le hξ hη m
    _ ≤ |m| * (2 ^ (|m - 1| / 2) * bracket (ξ - η) ^ |m - 1| * bracket η ^ (m - 1)) *
          ‖ξ - η‖ := by
        gcongr
        · exact max_le ((rpow_bracket_le_mul ξ η (m - 1)).trans_eq (by ring))
            (le_mul_of_one_le_left (by positivity) h1)
        · exact abs_sub_le_iff.2 ⟨by linarith [bracket_le_add_norm_sub ξ η],
            by linarith [bracket_le_add_norm_sub η ξ, norm_sub_rev ξ η]⟩
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- `⟨c ξ⟩ ≤ ⟨ξ⟩` for `|c| ≤ 1`. -/
theorem bracket_smul_le [NormedSpace ℝ E]
    {c : ℝ} (hc : |c| ≤ 1) (ξ : E) : bracket (c • ξ) ≤ bracket ξ := by
  refine Real.sqrt_le_sqrt ?_
  rw [norm_smul, Real.norm_eq_abs]
  have := norm_nonneg ξ
  have h : |c| * ‖ξ‖ ≤ ‖ξ‖ := mul_le_of_le_one_left this hc
  nlinarith [abs_nonneg c, mul_nonneg (abs_nonneg c) this]

/-! ### Dilations of weighted `L¹` norms on the Fourier side -/

/-- **Dilation**: for `t > 0`, the Fourier transform of `ϕ(t⁻¹ ·)` is `t^d 𝓕ϕ(t ·)`, so
`∫ w(ζ) |𝓕(ϕ(t⁻¹ ·))(ζ)| dζ = ∫ w(t⁻¹ u) |𝓕ϕ(u)| du` for every weight `w`. -/
theorem lintegral_mul_enorm_fourier_comp_smul (w : E → ℝ≥0∞) (ϕ : E → ℂ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ ζ, w ζ * ‖𝓕 (fun v ↦ ϕ (t⁻¹ • v)) ζ‖ₑ = ∫⁻ u, w (t⁻¹ • u) * ‖𝓕 ϕ u‖ₑ := by
  have h := lintegral_comp_inv_smul_of_pos (μ := volume) (fun ζ ↦ w ζ * ‖𝓕 ϕ (t • ζ)‖ₑ) ht
  simp only [smul_inv_smul₀ ht.ne'] at h
  rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ζ ↦ ?_
  rw [FourierSchwartz.fourier_comp_smul_apply ϕ (inv_ne_zero ht.ne') ζ, inv_inv, inv_pow, inv_inv,
    eNorm_smul, abs_of_pos (by positivity), Real.eNorm_of_nonneg (by positivity)]
  ring

/-! ### The commutator kernel on the Fourier side, all real orders -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise weight of the commutator kernel, every real `m, s`:
`⟨ξ⟩^s |⟨ξ⟩^m − ⟨ξ − η⟩^m| ≤ C₀ |η| ⟨η⟩^{|m−1|+|s|} ⟨ξ − η⟩^{s+m−1}`,
`C₀ = |m| 2^{|m−1|/2} 2^{|s|/2}`. -/
theorem bracket_rpow_mul_abs_bracket_rpow_sub_le (m s : ℝ) (ξ η : E) :
    bracket ξ ^ s * |bracket ξ ^ m - bracket (ξ - η) ^ m| ≤
      |m| * 2 ^ (|m - 1| / 2) * 2 ^ (|s| / 2) *
        (‖η‖ * bracket η ^ (|m - 1| + |s|)) * bracket (ξ - η) ^ (s + m - 1) := by
  have hξ := bracket_pos ξ
  have hη := bracket_pos η
  have hd := bracket_pos (ξ - η)
  have h1 := abs_bracket_rpow_sub_le ξ (ξ - η) m
  have h2 := rpow_bracket_le_mul ξ (ξ - η) s
  rw [sub_sub_cancel] at h1 h2
  rw [Real.rpow_add hη, add_sub_assoc, Real.rpow_add hd]
  exact (mul_le_mul h2 h1 (abs_nonneg _) (by positivity)).trans_eq (by ring)

section Kernel

variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℂ F₂] [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)

/-- **Commutator kernel estimate, all real orders.** For the Fourier side
`besselCommConv B m G₁ G₂ (ξ) = ∫ (⟨ξ⟩^m − ⟨ξ − η⟩^m) B(G₁(η), G₂(ξ − η)) dη` of `[J^m, B(f, ·)] g`
(`Sobolev/Bessel/Products/Commutator.lean`), every real `m, s`:
`‖⟨ξ⟩^s besselCommConv B m G₁ G₂‖_{L²} ≤ C₀ ‖B‖ (∫ |η| ⟨η⟩^{|m−1|+|s|} ‖G₁(η)‖ dη)
‖⟨ξ⟩^{s+m−1} G₂‖_{L²}`, `C₀ = |m| 2^{|m−1|/2} 2^{|s|/2}` (in squared, `lintegral` form). -/
theorem lintegral_enorm_besselCommConv_sq_le (m s : ℝ) {G₁ : E → F₁} {G₂ : E → F₂}
    (hG₁ : AEStronglyMeasurable G₁ volume) (hG₂ : AEStronglyMeasurable G₂ volume) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖besselCommConv B m G₁ G₂ ξ‖ₑ ^ 2 ≤
      (ENNReal.ofReal (|m| * 2 ^ (|m - 1| / 2) * 2 ^ (|s| / 2)) * ‖B‖ₑ *
        ∫⁻ η, ENNReal.ofReal (‖η‖ * bracket η ^ (|m - 1| + |s|)) * ‖G₁ η‖ₑ) ^ 2 *
        ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s + m - 1)) * ‖G₂ η‖ₑ ^ 2 := by
  have hw (t : ℝ) : AEMeasurable fun η : E ↦ ENNReal.ofReal (bracket η ^ t) :=
    (measurable_ofReal_bracket t).aemeasurable
  have hwK : AEMeasurable fun η : E ↦ ENNReal.ofReal (‖η‖ * bracket η ^ (|m - 1| + |s|)) :=
    (continuous_norm.mul (continuous_bracket_rpow _)).measurable.ennreal_ofReal.aemeasurable
  simp_rw [ofReal_one_add_norm_sq_rpow_eq_sq s, ofReal_one_add_norm_sq_rpow_eq_sq (s + m - 1),
    ← bracket_rpow_eq, ← mul_pow]
  refine lintegral_sq_le_of_le_lintegral_mul_sub (by finiteness) (hwK.mul hG₁.eNorm)
    ((hw _).mul hG₂.eNorm) fun ξ ↦ ?_
  calc _ ≤ ENNReal.ofReal (bracket ξ ^ s) * (‖B‖ₑ *
          ∫⁻ η, ENNReal.ofReal |bracket ξ ^ m - bracket (ξ - η) ^ m| *
            (‖G₁ η‖ₑ * ‖G₂ (ξ - η)‖ₑ)) := by
        gcongr; exact enorm_besselCommConv_le_lintegral B m G₁ G₂ ξ
    _ = ‖B‖ₑ * ∫⁻ η, ENNReal.ofReal (bracket ξ ^ s * |bracket ξ ^ m - bracket (ξ - η) ^ m|) *
          (‖G₁ η‖ₑ * ‖G₂ (ξ - η)‖ₑ) := by
        simp_rw [ENNReal.ofReal_mul (bracket_rpow_nonneg ξ s), mul_assoc]
        rw [mul_left_comm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ‖B‖ₑ * ∫⁻ η, ENNReal.ofReal (|m| * 2 ^ (|m - 1| / 2) * 2 ^ (|s| / 2)) *
          (ENNReal.ofReal (‖η‖ * bracket η ^ (|m - 1| + |s|)) * ‖G₁ η‖ₑ *
            (ENNReal.ofReal (bracket (ξ - η) ^ (s + m - 1)) * ‖G₂ (ξ - η)‖ₑ)) := by
        refine mul_le_mul_right (lintegral_mono fun η ↦ ?_) _
        have hη := bracket_pos η
        refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (bracket_rpow_mul_abs_bracket_rpow_sub_le m s ξ η)) _).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring

end Kernel

/-! ### The commutator with a Schwartz multiplier -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (F) in
/-- The **commutator of the Bessel potential `⟨D⟩^m` with multiplication by `φ`** on Schwartz
functions: `f ↦ ⟨D⟩^m (φ f) − φ ⟨D⟩^m f`. -/
def besselPotentialCommutator (m : ℝ) (φ : 𝓢(E, ℂ)) : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  SchwartzMap.fourierMultiplierCLM F (bracketWeight m) ∘L SchwartzMap.smulLeftCLM F (φ : E → ℂ) -
    SchwartzMap.smulLeftCLM F (φ : E → ℂ) ∘L SchwartzMap.fourierMultiplierCLM F (bracketWeight m)

omit [CompleteSpace F] in
/-- `besselPotentialCommutator F m φ f` equals `SchwartzMap.fourierMultiplierCLM F (bracketWeight
m) (SchwartzMap.smulLeftCLM F (φ : E → ℂ) f) - SchwartzMap.smulLeftCLM F (φ : E → ℂ)
(SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f)`. -/
theorem besselPotentialCommutator_apply (m : ℝ) (φ : 𝓢(E, ℂ)) (f : 𝓢(E, F)) :
    besselPotentialCommutator F m φ f =
      SchwartzMap.fourierMultiplierCLM F (bracketWeight m) (SchwartzMap.smulLeftCLM F (φ : E → ℂ) f)
        - SchwartzMap.smulLeftCLM F (φ : E → ℂ)
          (SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f) :=
  rfl

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- **Product–convolution formula** on Schwartz functions:
`𝓕(φ g)(ξ) = ∫ 𝓕φ(ζ) 𝓕g(ξ − ζ) dζ`. -/
theorem fourier_smulLeftCLM_apply [NormedSpace ℂ F] [CompleteSpace F] (φ : 𝓢(E, ℂ))
    (g : 𝓢(E, F)) (ξ : E) :
    𝓕 (SchwartzMap.smulLeftCLM F (φ : E → ℂ) g) ξ = ∫ ζ, 𝓕 φ ζ • 𝓕 g (ξ - ζ) := by
  have hfun : (SchwartzMap.smulLeftCLM F (φ : E → ℂ) g : E → F) =
      fun x ↦ 𝓕⁻ (𝓕 (φ : E → ℂ)) x • g x := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth,
      TemperedFourierInversion.fourierInv_fourier_schwartz]
  rw [SchwartzMap.fourier_coe, hfun, fourier_fourierInv_smul_eq_integral
    ((𝓕 φ).integrable.congr (ae_of_all _ fun ζ ↦ by rw [SchwartzMap.fourier_coe])) g.integrable]
  simp only [SchwartzMap.fourier_coe]

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- `fun ζ ↦ q ζ • g (ξ - ζ)` is integrable. -/
theorem integrable_smul_comp_sub [NormedSpace ℂ F] (q : 𝓢(E, ℂ)) (g : 𝓢(E, F)) (ξ : E) :
    Integrable fun ζ ↦ q ζ • g (ξ - ζ) := by
  refine Integrable.smul_of_top_left (f := fun ζ ↦ g (ξ - ζ)) q.integrable ?_
  exact memLp_top_of_bound
    ((g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (SchwartzMap.seminorm ℂ 0 0 g) (ae_of_all _ fun ζ ↦ SchwartzMap.norm_le_seminorm ℂ g _)

/-- **The commutator on the Fourier side**: `𝓕([⟨D⟩^m, φ] f)` is the commutator kernel
`besselCommConv` of `B = (·) • (·)`, `G₁ = 𝓕φ`, `G₂ = 𝓕f`:
`𝓕([⟨D⟩^m, φ] f)(ξ) = ∫ (⟨ξ⟩^m − ⟨ξ − ζ⟩^m) 𝓕φ(ζ) 𝓕f(ξ − ζ) dζ`. -/
theorem fourier_besselPotentialCommutator_apply (m : ℝ) (φ : 𝓢(E, ℂ)) (f : 𝓢(E, F)) (ξ : E) :
    𝓕 (besselPotentialCommutator F m φ f) ξ =
      besselCommConv (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F) m
        ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) ((𝓕 f : 𝓢(E, F)) : E → F) ξ := by
  set g := SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f
  have h1 : Integrable fun ζ ↦ bracketWeight m ξ • (𝓕 φ ζ • 𝓕 f (ξ - ζ)) :=
    Integrable.smul (bracketWeight m ξ) (integrable_smul_comp_sub (𝓕 φ) (𝓕 f) ξ)
  have h2 := integrable_smul_comp_sub (𝓕 φ) (𝓕 g) ξ
  rw [besselPotentialCommutator_apply, sub_eq_add_neg, FourierTransform.fourier_add,
    FourierTransform.fourier_neg, add_apply, neg_apply, ← sub_eq_add_neg,
    fourier_fourierMultiplierCLM_bracketWeight, fourier_smulLeftCLM_apply,
    fourier_smulLeftCLM_apply, ← integral_smul, ← integral_sub h1 h2, besselCommConv]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp only [g, fourier_fourierMultiplierCLM_bracketWeight, ContinuousLinearMap.lsmul_apply,
    bracketWeight_eq, Complex.ofReal_sub, sub_smul]
  rw [smul_comm (((bracket (ξ - ζ) ^ m : ℝ) : ℂ))]

/-- **Commutator estimate**, all real `m` and `s`:
`‖[⟨D⟩^m, φ] f‖_{H^s} ≤ |m| 2^{|m−1|/2} 2^{|s|/2} (∫ |ζ| ⟨ζ⟩^{|m−1|+|s|} |𝓕φ(ζ)| dζ)
‖f‖_{H^{s+m−1}}`
(He 2018, Lemma 5.3, for the symbol `⟨ξ⟩^m` and a Schwartz multiplier). -/
theorem enorm_ofSchwartz_besselPotentialCommutator_le (m s : ℝ) (φ : 𝓢(E, ℂ)) (f : 𝓢(E, F)) :
    ‖(BesselPotentialSpace.ofSchwartz (besselPotentialCommutator F m φ f) :
        BesselPotentialSpace E F s 2)‖ₑ ≤
      ENNReal.ofReal (|m| * 2 ^ (|m - 1| / 2) * 2 ^ (|s| / 2)) *
        (∫⁻ ζ, ENNReal.ofReal (‖ζ‖ * bracket ζ ^ (|m - 1| + |s|)) * ‖𝓕 (φ : E → ℂ) ζ‖ₑ) *
          ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (s + m - 1) 2)‖ₑ := by
  have hB : ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [BesselPotentialSpace.enorm_sq_ofSchwartz, mul_pow _ ‖_‖ₑ,
    BesselPotentialSpace.enorm_sq_ofSchwartz]
  simp_rw [fourier_besselPotentialCommutator_apply]
  refine (lintegral_enorm_besselCommConv_sq_le _ m s (𝓕 φ).continuous.aestronglyMeasurable
    (𝓕 f).continuous.aestronglyMeasurable).trans ?_
  simp only [SchwartzMap.fourier_coe]
  gcongr
  exact mul_le_of_le_one_right' hB

/-- **The commutator with a dilate gains `t⁻¹`**: if `φ = ϕ(t⁻¹ ·)` with `t ≥ 1`, then
`‖[⟨D⟩^m, φ] f‖_{H^s} ≤ C₀ t⁻¹ (∫ |u| ⟨u⟩^{|m−1|+|s|} |𝓕ϕ(u)| du) ‖f‖_{H^{s+m−1}}`. -/
theorem enorm_ofSchwartz_besselPotentialCommutator_le_of_dilate (m s : ℝ) {ϕ φ : 𝓢(E, ℂ)}
    {t : ℝ} (ht : 1 ≤ t) (hφ : ∀ v, φ v = ϕ (t⁻¹ • v)) (f : 𝓢(E, F)) :
    ‖(BesselPotentialSpace.ofSchwartz (besselPotentialCommutator F m φ f) :
        BesselPotentialSpace E F s 2)‖ₑ ≤
      ENNReal.ofReal (|m| * 2 ^ (|m - 1| / 2) * 2 ^ (|s| / 2)) * ENNReal.ofReal t⁻¹ *
        (∫⁻ u, ENNReal.ofReal (‖u‖ * bracket u ^ (|m - 1| + |s|)) * ‖𝓕 (ϕ : E → ℂ) u‖ₑ) *
          ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (s + m - 1) 2)‖ₑ := by
  have ht0 : 0 < t := one_pos.trans_le ht
  refine (enorm_ofSchwartz_besselPotentialCommutator_le m s φ f).trans ?_
  rw [mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal t⁻¹)]
  gcongr
  have hfun : (φ : E → ℂ) = fun v ↦ ϕ (t⁻¹ • v) := funext hφ
  rw [hfun, lintegral_mul_enorm_fourier_comp_smul _ _ ht0,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg u))
    (inv_nonneg.2 ht0.le)
  exact Real.rpow_le_rpow (bracket_pos _).le
    (bracket_smul_le (by rw [abs_of_pos (inv_pos.2 ht0)]; exact inv_le_one_of_one_le₀ ht) u)
    (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The first weighted moment of the Fourier transform of a Schwartz function is finite. -/
theorem lintegral_norm_mul_bracket_rpow_mul_enorm_fourier_lt_top [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a : ℝ) (ϕ : 𝓢(E, ℂ)) :
    ∫⁻ u, ENNReal.ofReal (‖u‖ * bracket u ^ a) * ‖𝓕 (ϕ : E → ℂ) u‖ₑ < ⊤ := by
  have hi := (integrable_one_add_norm_sq_rpow_mul_norm (a + 1) (𝓕 ϕ)).2
  refine lt_of_le_of_lt (lintegral_mono fun u ↦ ?_) hi
  rw [← SchwartzMap.fourier_coe, Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (norm_nonneg _)),
    ← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (bracket_rpow_pos _ _).le),
    ← bracket_rpow_eq]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Real.rpow_add (bracket_pos u), Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_bracket u) (bracket_rpow_pos u a).le

/-- **Dyadic commutator estimate** (He 2018, proof of Theorem 5.1, with `P_j = θ_j`): for the
phase-space dyadic cutoffs `θ_j = χ.block j` of a cutoff `χ`, all real `m, s`,
`‖[⟨D⟩^m, θ_j] f‖_{H^s} ≤ C 2^{−j} ‖f‖_{H^{s+m−1}}` with `C` independent of `j` and `f`. -/
theorem exists_enorm_ofSchwartz_besselPotentialCommutator_blockSchwartz_le
    (χ : Besov.Cutoff E) (m s : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (j : ℕ) (f : 𝓢(E, F)),
      ‖(BesselPotentialSpace.ofSchwartz (besselPotentialCommutator F m (χ.blockSchwartz j) f) :
          BesselPotentialSpace E F s 2)‖ₑ ≤
        C * ((2 : ℝ≥0∞) ^ j)⁻¹ *
          ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (s + m - 1) 2)‖ₑ := by
  set C₀ := ENNReal.ofReal (|m| * 2 ^ (|m - 1| / 2) * 2 ^ (|s| / 2))
  set M : 𝓢(E, ℂ) → ℝ≥0∞ := fun ϕ ↦
    ∫⁻ u, ENNReal.ofReal (‖u‖ * bracket u ^ (|m - 1| + |s|)) * ‖𝓕 (ϕ : E → ℂ) u‖ₑ
  have hM : ∀ ϕ, M ϕ ≠ ⊤ := fun ϕ ↦
    (lintegral_norm_mul_bracket_rpow_mul_enorm_fourier_lt_top _ ϕ).ne
  refine ⟨C₀ * (M (χ.blockSchwartz 0) + 2 * M (χ.blockSchwartz 1)), by
    have := hM (χ.blockSchwartz 0); have := hM (χ.blockSchwartz 1); finiteness, fun j f ↦ ?_⟩
  rcases j with _ | k
  · refine (enorm_ofSchwartz_besselPotentialCommutator_le m s _ f).trans ?_
    simp only [pow_zero, inv_one, mul_one]
    gcongr
    exact le_self_add
  · have ht : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    refine (enorm_ofSchwartz_besselPotentialCommutator_le_of_dilate m s
      (ϕ := χ.blockSchwartz 1) ht (fun v ↦ by
        rw [Besov.Cutoff.blockSchwartz_apply, Besov.Cutoff.blockSchwartz_apply,
          Besov.Cutoff.block_succ_eq]) f).trans ?_
    gcongr ?_ * _
    have e : ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ = 2 * ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, pow_succ, ENNReal.mul_inv (by simp) (by simp),
        ← mul_assoc, mul_comm 2, mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
        mul_one]
    rw [e]
    calc C₀ * (2 * ((2 : ℝ≥0∞) ^ (k + 1))⁻¹) * M (χ.blockSchwartz 1)
        = C₀ * (2 * M (χ.blockSchwartz 1)) * ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ := by ring
      _ ≤ C₀ * (M (χ.blockSchwartz 0) + 2 * M (χ.blockSchwartz 1)) *
          ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ := by gcongr; exact le_add_self

end PDEResLib
