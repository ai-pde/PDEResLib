import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Commutator
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Space
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Dyadic
import PDEResearchLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz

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

* `PDEResLib.abs_rpow_sub_rpow_le`: `|xᵐ − yᵐ| ≤ |m| max(x^{m−1}, y^{m−1}) |x − y|` (`x, y > 0`).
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

/-- Mean value bound for real powers: `|xᵐ − yᵐ| ≤ |m| max(x^{m−1}, y^{m−1}) |x − y|` for
`x, y > 0` and every real `m`. -/
theorem abs_rpow_sub_rpow_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m : ℝ) :
    |x ^ m - y ^ m| ≤ |m| * max (x ^ (m - 1)) (y ^ (m - 1)) * |x - y| := by
  wlog hyx : y ≤ x generalizing x y
  · have h := this hy hx (le_of_not_ge hyx)
    rwa [abs_sub_comm, max_comm, abs_sub_comm y] at h
  rcases hyx.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (fun t => t ^ m) (fun t => m * t ^ (m - 1))
    hlt (fun t ht => (Real.continuousAt_rpow_const _ _
      (Or.inl (hy.trans_le ht.1).ne')).continuousWithinAt)
    (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (hy.trans ht.1).ne'))
  have hc0 : 0 < c := hy.trans hc.1
  have hcmax : c ^ (m - 1) ≤ max (x ^ (m - 1)) (y ^ (m - 1)) := by
    rcases le_total 0 (m - 1) with h | h
    · exact le_max_of_le_left (Real.rpow_le_rpow hc0.le hc.2.le h)
    · exact le_max_of_le_right (Real.rpow_le_rpow_of_nonpos hy hc.1.le h)
  have hxy : (x - y) ≠ 0 := (sub_pos.2 hlt).ne'
  have e : x ^ m - y ^ m = m * c ^ (m - 1) * (x - y) := by
    rw [hd]
    field_simp
  rw [e, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc0 _)]
  gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Mean value bound for `⟨·⟩^m`**, every real `m`:
`|⟨ξ⟩^m − ⟨η⟩^m| ≤ |m| 2^{|m−1|/2} ‖ξ − η‖ ⟨ξ − η⟩^{|m−1|} ⟨η⟩^{m−1}`. -/
theorem abs_bracket_rpow_sub_le (ξ η : E) (m : ℝ) :
    |bracket ξ ^ m - bracket η ^ m| ≤
      |m| * 2 ^ (|m - 1| / 2) * ‖ξ - η‖ * bracket (ξ - η) ^ |m - 1| * bracket η ^ (m - 1) := by
  have h1 := abs_rpow_sub_rpow_le (bracket_pos ξ) (bracket_pos η) m
  have h2 : |bracket ξ - bracket η| ≤ ‖ξ - η‖ := by
    rw [abs_sub_le_iff]
    constructor
    · linarith [bracket_le_add_norm_sub ξ η]
    · have := bracket_le_add_norm_sub η ξ
      rw [norm_sub_rev] at this
      linarith
  have h3 : max (bracket ξ ^ (m - 1)) (bracket η ^ (m - 1)) ≤
      2 ^ (|m - 1| / 2) * bracket (ξ - η) ^ |m - 1| * bracket η ^ (m - 1) := by
    refine max_le ((rpow_bracket_le_mul ξ η (m - 1)).trans_eq (by ring)) ?_
    have h1 : 1 ≤ 2 ^ (|m - 1| / 2) * bracket (ξ - η) ^ |m - 1| :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by positivity))
        (Real.one_le_rpow (one_le_bracket _) (abs_nonneg _))
    calc bracket η ^ (m - 1) = 1 * bracket η ^ (m - 1) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (bracket_rpow_pos η _).le
  calc |bracket ξ ^ m - bracket η ^ m|
      ≤ |m| * max (bracket ξ ^ (m - 1)) (bracket η ^ (m - 1)) * |bracket ξ - bracket η| := h1
    _ ≤ |m| * (2 ^ (|m - 1| / 2) * bracket (ξ - η) ^ |m - 1| * bracket η ^ (m - 1)) *
          ‖ξ - η‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 (abs_nonneg m)) h2 (abs_nonneg _)
          (mul_nonneg (abs_nonneg m) (mul_nonneg (mul_nonneg (by positivity)
            (bracket_rpow_pos _ _).le) (bracket_rpow_pos _ _).le))
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `⟨c ξ⟩ ≤ ⟨ξ⟩` for `|c| ≤ 1`. -/
theorem bracket_smul_le {c : ℝ} (hc : |c| ≤ 1) (ξ : E) : bracket (c • ξ) ≤ bracket ξ := by
  refine Real.sqrt_le_sqrt ?_
  rw [norm_smul, Real.norm_eq_abs]
  have := norm_nonneg ξ
  have h : |c| * ‖ξ‖ ≤ ‖ξ‖ := mul_le_of_le_one_left this hc
  nlinarith [abs_nonneg c, mul_nonneg (abs_nonneg c) this]

/-! ### Dilations of weighted `L¹` norms on the Fourier side -/

/-- **Dilation**: for `t > 0`, the Fourier transform of `ϕ(t⁻¹ ·)` is `t^d 𝓕ϕ(t ·)`, so
`∫ w(ζ) |𝓕(ϕ(t⁻¹ ·))(ζ)| dζ = ∫ w(t⁻¹ u) |𝓕ϕ(u)| du` for every weight `w`. -/
theorem lintegral_mul_enorm_fourier_comp_smul (w : E → ℝ≥0∞) (ϕ : E → ℂ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ ζ, w ζ * ‖𝓕 (fun v => ϕ (t⁻¹ • v)) ζ‖ₑ = ∫⁻ u, w (t⁻¹ • u) * ‖𝓕 ϕ u‖ₑ := by
  set h : E → ℝ≥0∞ := fun u => w (t⁻¹ • u) * ‖𝓕 ϕ u‖ₑ
  have htd : 0 < t ^ Module.finrank ℝ E := pow_pos ht _
  have hpt : ∀ ζ, w ζ * ‖𝓕 (fun v => ϕ (t⁻¹ • v)) ζ‖ₑ =
      ENNReal.ofReal (t ^ Module.finrank ℝ E) * h (t • ζ) := fun ζ => by
    rw [FourierSchwartz.fourier_comp_smul_apply ϕ (inv_ne_zero ht.ne') ζ, inv_inv, enorm_smul,
      Real.enorm_eq_ofReal_abs, inv_pow, inv_inv]
    simp only [h, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have e1 : ENNReal.ofReal |t ^ Module.finrank ℝ E| = ENNReal.ofReal (t ^ Module.finrank ℝ E) :=
      congrArg ENNReal.ofReal (abs_of_pos htd)
    rw [abs_abs, e1]
    ring
  set e : E ≃ᵐ E := (Homeomorph.smulOfNeZero t ht.ne').toMeasurableEquiv
  have hmap := Measure.map_addHaar_smul (volume : Measure E) ht.ne'
  calc ∫⁻ ζ, w ζ * ‖𝓕 (fun v => ϕ (t⁻¹ • v)) ζ‖ₑ
      = ENNReal.ofReal (t ^ Module.finrank ℝ E) * ∫⁻ ζ, h (e ζ) := by
        simp_rw [hpt]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
    _ = ENNReal.ofReal (t ^ Module.finrank ℝ E) * ∫⁻ u, h u ∂(Measure.map e volume) := by
        rw [lintegral_map_equiv]
    _ = ∫⁻ u, h u := by
        have he : (e : E → E) = (t • ·) := rfl
        rw [he, hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul htd.le, abs_of_pos (inv_pos.2 htd), mul_inv_cancel₀ htd.ne',
          ENNReal.ofReal_one, one_mul]

/-! ### The commutator kernel on the Fourier side, all real orders -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise weight of the commutator kernel, every real `m, s`:
`⟨ξ⟩^s |⟨ξ⟩^m − ⟨ξ − η⟩^m| ≤ C₀ |η| ⟨η⟩^{|m−1|+|s|} ⟨ξ − η⟩^{s+m−1}`,
`C₀ = |m| 2^{|m−1|/2} 2^{|s|/2}`. -/
theorem bracket_rpow_mul_abs_bracket_rpow_sub_le (m s : ℝ) (ξ η : E) :
    bracket ξ ^ s * |bracket ξ ^ m - bracket (ξ - η) ^ m| ≤
      |m| * 2 ^ (|m - 1| / 2) * 2 ^ (|s| / 2) *
        (‖η‖ * bracket η ^ (|m - 1| + |s|)) * bracket (ξ - η) ^ (s + m - 1) := by
  have h1 := abs_bracket_rpow_sub_le ξ (ξ - η) m
  rw [sub_sub_cancel] at h1
  have h2 := rpow_bracket_le_mul ξ (ξ - η) s
  rw [sub_sub_cancel] at h2
  have e1 : bracket η ^ (|m - 1| + |s|) = bracket η ^ |m - 1| * bracket η ^ |s| :=
    Real.rpow_add (bracket_pos η) _ _
  have e2 : bracket (ξ - η) ^ (s + m - 1) = bracket (ξ - η) ^ s * bracket (ξ - η) ^ (m - 1) := by
    rw [← Real.rpow_add (bracket_pos _)]
    ring_nf
  rw [e1, e2]
  calc bracket ξ ^ s * |bracket ξ ^ m - bracket (ξ - η) ^ m|
      ≤ (2 ^ (|s| / 2) * bracket (ξ - η) ^ s * bracket η ^ |s|) *
          (|m| * 2 ^ (|m - 1| / 2) * ‖η‖ * bracket η ^ |m - 1| * bracket (ξ - η) ^ (m - 1)) :=
        mul_le_mul h2 h1 (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity)
          (bracket_rpow_pos _ _).le) (bracket_rpow_pos _ _).le)
    _ = _ := by ring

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
  set C₀ : ℝ := |m| * 2 ^ (|m - 1| / 2) * 2 ^ (|s| / 2)
  set a : ℝ := |m - 1| + |s|
  have i₁ : ∫⁻ η, ENNReal.ofReal (‖η‖ * bracket η ^ a) * ‖G₁ η‖ₑ =
      ∫⁻ η, ENNReal.ofReal (‖η‖ * bracket η ^ a) * ‖hG₁.mk G₁ η‖ₑ :=
    lintegral_congr_ae (hG₁.ae_eq_mk.mono fun η h => by simp only [h])
  have i₂ : ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s + m - 1)) * ‖G₂ η‖ₑ ^ 2 =
      ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s + m - 1)) * ‖hG₂.mk G₂ η‖ₑ ^ 2 :=
    lintegral_congr_ae (hG₂.ae_eq_mk.mono fun η h => by simp only [h])
  rw [besselCommConv_congr B hG₁.ae_eq_mk hG₂.ae_eq_mk, i₁, i₂]
  set g₁ := hG₁.mk G₁
  set g₂ := hG₂.mk G₂
  set K : E → ℝ≥0∞ := fun η => ENNReal.ofReal (‖η‖ * bracket η ^ a) * ‖g₁ η‖ₑ
  set G : E → ℝ≥0∞ := fun η => ENNReal.ofReal (bracket η ^ (s + m - 1)) * ‖g₂ η‖ₑ
  have hK : AEMeasurable K := ((ENNReal.measurable_ofReal.comp ((continuous_norm.mul
    (continuous_bracket_rpow a)).measurable)).mul hG₁.stronglyMeasurable_mk.enorm).aemeasurable
  have hG : Measurable G := (ENNReal.measurable_ofReal.comp
    (continuous_bracket_rpow _).measurable).mul hG₂.stronglyMeasurable_mk.enorm
  have hpt : ∀ ξ, ENNReal.ofReal (bracket ξ ^ s) * ‖besselCommConv B m g₁ g₂ ξ‖ₑ ≤
      ENNReal.ofReal C₀ * ‖B‖ₑ * ∫⁻ η, K η * G (ξ - η) := fun ξ => by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine (mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun η => ?_
    have h := bracket_rpow_mul_abs_bracket_rpow_sub_le m s ξ η
    have hC : 0 ≤ C₀ := by positivity
    have hz : 0 ≤ ‖η‖ * bracket η ^ a := mul_nonneg (norm_nonneg _) (bracket_rpow_pos _ _).le
    rw [enorm_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc,
      ← ENNReal.ofReal_mul (bracket_rpow_pos _ _).le]
    calc ENNReal.ofReal (bracket ξ ^ s * |bracket ξ ^ m - bracket (ξ - η) ^ m|) *
          ‖B (g₁ η) (g₂ (ξ - η))‖ₑ
        ≤ ENNReal.ofReal (C₀ * (‖η‖ * bracket η ^ a) * bracket (ξ - η) ^ (s + m - 1)) *
            (‖B‖ₑ * ‖g₁ η‖ₑ * ‖g₂ (ξ - η)‖ₑ) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal h) (B.le_opENorm₂ _ _)
      _ = _ := by
          simp only [K, G]
          rw [ENNReal.ofReal_mul (mul_nonneg hC hz), ENNReal.ofReal_mul hC]
          ring
  have hG2 : ∫⁻ η, G η ^ 2 =
      ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s + m - 1)) * ‖g₂ η‖ₑ ^ 2 := by
    refine lintegral_congr fun η => ?_
    rw [mul_pow, ofReal_one_add_norm_sq_rpow_eq_sq, bracket_rpow_eq]
  rw [← hG2]
  calc ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖besselCommConv B m g₁ g₂ ξ‖ₑ ^ 2
      = ∫⁻ ξ, (ENNReal.ofReal (bracket ξ ^ s) * ‖besselCommConv B m g₁ g₂ ξ‖ₑ) ^ 2 := by
        refine lintegral_congr fun ξ => ?_
        rw [mul_pow, ofReal_one_add_norm_sq_rpow_eq_sq, bracket_rpow_eq]
    _ ≤ ∫⁻ ξ, (ENNReal.ofReal C₀ * ‖B‖ₑ) ^ 2 * (∫⁻ η, K η * G (ξ - η)) ^ 2 :=
        lintegral_mono fun ξ => by
          rw [← mul_pow]
          exact pow_le_pow_left₀ bot_le (hpt ξ) 2
    _ = (ENNReal.ofReal C₀ * ‖B‖ₑ) ^ 2 * ∫⁻ ξ, (∫⁻ η, K η * G (ξ - η)) ^ 2 :=
        lintegral_const_mul' _ _ (by finiteness)
    _ ≤ (ENNReal.ofReal C₀ * ‖B‖ₑ) ^ 2 * ((∫⁻ η, K η) ^ 2 * ∫⁻ η, G η ^ 2) := by
        gcongr
        exact lintegral_convolution_sq_le hK hG
    _ = _ := by ring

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
      fun x => 𝓕⁻ (𝓕 (φ : E → ℂ)) x • g x := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth,
      TemperedFourierInversion.fourierInv_fourier_schwartz]
  rw [SchwartzMap.fourier_coe, hfun, fourier_fourierInv_smul_eq_integral
    ((𝓕 φ).integrable.congr (ae_of_all _ fun ζ => by rw [SchwartzMap.fourier_coe])) g.integrable]
  simp only [SchwartzMap.fourier_coe]

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- `fun ζ => q ζ • g (ξ - ζ)` is integrable. -/
theorem integrable_smul_comp_sub [NormedSpace ℂ F] (q : 𝓢(E, ℂ)) (g : 𝓢(E, F)) (ξ : E) :
    Integrable fun ζ => q ζ • g (ξ - ζ) := by
  refine Integrable.smul_of_top_left (f := fun ζ => g (ξ - ζ)) q.integrable ?_
  exact memLp_top_of_bound
    ((g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (SchwartzMap.seminorm ℂ 0 0 g) (ae_of_all _ fun ζ => SchwartzMap.norm_le_seminorm ℂ g _)

/-- **The commutator on the Fourier side**: `𝓕([⟨D⟩^m, φ] f)` is the commutator kernel
`besselCommConv` of `B = (·) • (·)`, `G₁ = 𝓕φ`, `G₂ = 𝓕f`:
`𝓕([⟨D⟩^m, φ] f)(ξ) = ∫ (⟨ξ⟩^m − ⟨ξ − ζ⟩^m) 𝓕φ(ζ) 𝓕f(ξ − ζ) dζ`. -/
theorem fourier_besselPotentialCommutator_apply (m : ℝ) (φ : 𝓢(E, ℂ)) (f : 𝓢(E, F)) (ξ : E) :
    𝓕 (besselPotentialCommutator F m φ f) ξ =
      besselCommConv (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F) m
        ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) ((𝓕 f : 𝓢(E, F)) : E → F) ξ := by
  set g := SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f
  have h1 : Integrable fun ζ => bracketWeight m ξ • (𝓕 φ ζ • 𝓕 f (ξ - ζ)) :=
    Integrable.smul (bracketWeight m ξ) (integrable_smul_comp_sub (𝓕 φ) (𝓕 f) ξ)
  have h2 := integrable_smul_comp_sub (𝓕 φ) (𝓕 g) ξ
  rw [besselPotentialCommutator_apply, sub_eq_add_neg, FourierTransform.fourier_add,
    FourierTransform.fourier_neg, add_apply, neg_apply, ← sub_eq_add_neg,
    fourier_fourierMultiplierCLM_bracketWeight, fourier_smulLeftCLM_apply,
    fourier_smulLeftCLM_apply, ← integral_smul, ← integral_sub h1 h2, besselCommConv]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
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
  have h := lintegral_enorm_besselCommConv_sq_le (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F)
    m s (𝓕 φ).continuous.aestronglyMeasurable (𝓕 f).continuous.aestronglyMeasurable
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [BesselPotentialSpace.enorm_sq_ofSchwartz, mul_pow _ ‖_‖ₑ,
    BesselPotentialSpace.enorm_sq_ofSchwartz]
  simp_rw [fourier_besselPotentialCommutator_apply]
  refine h.trans ?_
  simp only [SchwartzMap.fourier_coe]
  gcongr
  calc ENNReal.ofReal (|m| * 2 ^ (|m - 1| / 2) * 2 ^ (|s| / 2)) * ‖_‖ₑ
      ≤ ENNReal.ofReal (|m| * 2 ^ (|m - 1| / 2) * 2 ^ (|s| / 2)) * 1 := by gcongr
    _ = _ := mul_one _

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
  have hfun : (φ : E → ℂ) = fun v => ϕ (t⁻¹ • v) := funext hφ
  rw [hfun, lintegral_mul_enorm_fourier_comp_smul _ _ ht0,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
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
  refine lt_of_le_of_lt (lintegral_mono fun u => ?_) hi
  dsimp only
  rw [← SchwartzMap.fourier_coe, Real.enorm_eq_ofReal (mul_nonneg (by positivity) (norm_nonneg _)),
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
  set M : 𝓢(E, ℂ) → ℝ≥0∞ := fun ϕ =>
    ∫⁻ u, ENNReal.ofReal (‖u‖ * bracket u ^ (|m - 1| + |s|)) * ‖𝓕 (ϕ : E → ℂ) u‖ₑ
  have hM : ∀ ϕ, M ϕ ≠ ⊤ := fun ϕ =>
    (lintegral_norm_mul_bracket_rpow_mul_enorm_fourier_lt_top _ ϕ).ne
  refine ⟨C₀ * (M (χ.blockSchwartz 0) + 2 * M (χ.blockSchwartz 1)), by
    have := hM (χ.blockSchwartz 0); have := hM (χ.blockSchwartz 1); finiteness, fun j f => ?_⟩
  rcases j with _ | k
  · refine (enorm_ofSchwartz_besselPotentialCommutator_le m s _ f).trans ?_
    simp only [pow_zero, inv_one, mul_one]
    gcongr
    exact le_self_add
  · have ht : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    refine (enorm_ofSchwartz_besselPotentialCommutator_le_of_dilate m s
      (ϕ := χ.blockSchwartz 1) ht (fun v => by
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
