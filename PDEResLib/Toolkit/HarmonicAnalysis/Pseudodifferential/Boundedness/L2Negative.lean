import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Adjoint
import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity

/-!
# Boundedness on `L²` for symbols of negative order

This file proves the estimate `‖Op(a) f‖_{L²} ≤ C ‖f‖_{L²}` for Schwartz functions `f` and symbols
`a` of type `(1, 0)` and order `m < 0`.

## Main definitions

* `IsL2Bounded T`: the estimate `‖T f‖_{L²} ≤ C ‖f‖_{L²}` for an operator on Schwartz functions.

## Main results

* `IsSymbol.isL2Bounded_of_lt`: symbols of order less than minus the dimension.
* `IsSymbol.isL2Bounded_of_neg`: symbols of negative order.

## Implementation notes

For order less than minus the dimension the kernel is bounded by an integrable function of `x − y`,
and Young's inequality applies. If the estimate holds for symbols of order `2m`, then it holds for
symbols of order `m`, because `‖Op(a) f‖² = ⟨Op(a^* # a) f, f⟩`.
-/

open MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace Real ENNReal

noncomputable section

namespace PDEResLib

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Basic

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The operator `T` on Schwartz functions satisfies `‖T f‖_{L²} ≤ C ‖f‖_{L²}`. -/
def IsL2Bounded (T : 𝓢(E, F) →L[ℂ] 𝓢(E, G)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ‖(T f).toLp 2‖ ≤ C * ‖f.toLp 2‖

/-- Sums of bounded operators. -/
theorem IsL2Bounded.sum {κ : Type*} {s : Finset κ} {T : κ → 𝓢(E, F) →L[ℂ] 𝓢(E, G)}
    (hT : ∀ k ∈ s, IsL2Bounded (T k)) : IsL2Bounded (∑ k ∈ s, T k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun f ↦ ?_⟩
    have h : (0 : 𝓢(E, G)).toLp 2 volume = 0 := map_zero (SchwartzMap.toLpCLM ℂ G 2 volume)
    simp [h]
  | insert k s hk ih =>
    obtain ⟨C, hC0, hC⟩ := hT k (by simp)
    obtain ⟨D, hD0, hD⟩ := ih fun j hj ↦ hT j (by simp [hj])
    refine ⟨C + D, add_nonneg hC0 hD0, fun f ↦ ?_⟩
    rw [Finset.sum_insert hk, add_apply, add_mul]
    have h : ((T k f + (∑ j ∈ s, T j) f : 𝓢(E, G))).toLp 2 volume
        = (T k f).toLp 2 volume + ((∑ j ∈ s, T j) f).toLp 2 volume :=
      map_add (SchwartzMap.toLpCLM ℂ G 2 volume) _ _
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add (hC f) (hD f))

/-- The square of the `L²` norm of a Schwartz function. -/
theorem norm_toLp_two_sq (f : 𝓢(E, F)) : ‖f.toLp 2‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [SchwartzMap.norm_toLp' (by simp) (by simp)]
  have h : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x ↦ by positivity
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  simp

end Basic

/-! ### Very negative order -/

section VeryNegative

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {m : ℝ} {a : E × E → F →L[ℂ] G}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivatives in `ξ` of a symbol of order `m` are bounded by `C ⟨ξ⟩^m`. -/
private theorem IsSymbol.exists_norm_iteratedFDeriv_snd_le (ha : IsSymbol 1 0 m a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ‖iteratedFDeriv ℝ n (fun ξ ↦ a (x, ξ)) ξ‖ ≤ C * bracket ξ ^ m := by
  obtain ⟨C, hC1, hC⟩ := (isSymbol_iff_family.1 ha).exists_bound
    (fun z ↦ bracket_rpow_nonneg _ _) n
  refine ⟨C, by positivity, fun x ξ ↦ ?_⟩
  have h0 := bracket_rpow_nonneg ξ m
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [iteratedFDeriv_prodMk_right ha.contDiff]
  refine (hC n le_rfl () (x, ξ) _).trans ?_
  gcongr with i
  rw [symbolSeminorm_one_zero]
  simpa using mul_le_of_le_one_left (norm_nonneg (v i))
    (inv_le_one_of_one_le₀ (one_le_bracket ξ))

/-- The Fourier transform in `ξ` of a symbol of order `m < −dim` decays rapidly. -/
private theorem IsSymbol.exists_norm_fourier_snd_le (ha : IsSymbol 1 0 m a)
    (hm : m < -Module.finrank ℝ E) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x w, ‖𝓕 (fun ξ ↦ a (x, ξ)) w‖ ≤ C * bracket w ^ (-(n : ℝ)) := by
  choose C hC0 hC using ha.exists_norm_iteratedFDeriv_snd_le
  let I := ∫ ξ : E, bracket ξ ^ m
  have hI : 0 ≤ I := integral_nonneg fun ξ ↦ bracket_rpow_nonneg _ _
  have hsm (x : E) : ContDiff ℝ ∞ fun ξ ↦ a (x, ξ) := ha.contDiff.comp
    (contDiff_const.prodMk contDiff_id)
  have hint (x : E) (j : ℕ) : Integrable fun ξ ↦ ‖iteratedFDeriv ℝ j (fun ξ ↦ a (x, ξ)) ξ‖ :=
    ((integrable_bracket_rpow hm).const_mul (C j)).mono'
      ((hsm x).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.aestronglyMeasurable
      (.of_forall fun ξ ↦ by simpa using hC j x ξ)
  have h1 (l : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x w, ‖w‖ ^ l * ‖𝓕 (fun ξ ↦ a (x, ξ)) w‖ ≤ D := by
    refine ⟨2 ^ l * ∑ j ∈ Finset.range (l + 1), C j * I, mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC0 j) hI), fun x w ↦ ?_⟩
    have h2 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := ⊤) (k := 0) (n := l)
      (f := fun ξ ↦ a (x, ξ)) (hsm x) (fun k j hk _ ↦ by
        have hk0 : k = 0 := by simpa using hk
        simpa [hk0] using hint x j) le_rfl le_top w
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add,
      Finset.range_one, Finset.sum_product, Finset.sum_singleton] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity))
    rw [← integral_const_mul]
    exact integral_mono (hint x j) ((integrable_bracket_rpow hm).const_mul _) (hC j x)
  obtain ⟨A, hA0, hA⟩ := h1 0
  obtain ⟨B, hB0, hB⟩ := h1 n
  refine ⟨2 ^ n * (A + B), by positivity, fun x w ↦ ?_⟩
  have hw := bracket_pos w
  have h2 : bracket w ^ n ≤ 2 ^ n * (1 + ‖w‖ ^ n) := by
    calc bracket w ^ n ≤ (1 + ‖w‖) ^ n := by gcongr; exact bracket_le_one_add w
      _ ≤ 2 ^ (n - 1) * (1 ^ n + ‖w‖ ^ n) := add_pow_le zero_le_one (norm_nonneg w) n
      _ ≤ 2 ^ n * (1 + ‖w‖ ^ n) := by
          rw [one_pow]
          gcongr
          · exact one_le_two
          · exact Nat.sub_le _ _
  rw [Real.rpow_neg hw.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h3 := hA x w
  have h4 := hB x w
  rw [pow_zero, one_mul] at h3
  calc ‖𝓕 (fun ξ ↦ a (x, ξ)) w‖ * bracket w ^ n
      ≤ ‖𝓕 (fun ξ ↦ a (x, ξ)) w‖ * (2 ^ n * (1 + ‖w‖ ^ n)) := by gcongr
    _ = 2 ^ n * (‖𝓕 (fun ξ ↦ a (x, ξ)) w‖ + ‖w‖ ^ n * ‖𝓕 (fun ξ ↦ a (x, ξ)) w‖) := by ring
    _ ≤ 2 ^ n * (A + B) := by gcongr

variable [CompleteSpace F] [CompleteSpace G]

/-- **The kernel** of `Op(a)` for a symbol of order `m < −dim`: it is the Fourier transform of
`a(x, ·)` at `y − x`. -/
theorem IsSymbol.pseudodiffOp_eq_integral_kernel (ha : IsSymbol 1 0 m a)
    (hm : m < -Module.finrank ℝ E) (f : 𝓢(E, F)) (x : E) :
    pseudodiffOp a f x = ∫ y, 𝓕 (fun ξ ↦ a (x, ξ)) (y - x) (f y) := by
  obtain ⟨C, hC⟩ := (isSymbol_iff_family.1 ha).norm_le
  have hac : Continuous fun ξ ↦ a (x, ξ) := ha.contDiff.continuous.comp (Continuous.prodMk_right x)
  have hai : Integrable fun ξ ↦ a (x, ξ) := ((integrable_bracket_rpow hm).const_mul C).mono'
    hac.aestronglyMeasurable (.of_forall fun ξ ↦ hC () (x, ξ))
  have hph : Continuous fun z : E × E ↦ (𝐞 (-⟪z.2 - x, z.1⟫_ℝ) : ℂ) :=
    contDiff_fourierChar.continuous.comp ((continuous_snd.sub continuous_const).inner
      continuous_fst).neg
  have h1 : Integrable (fun z : E × E ↦ (𝐞 (-⟪z.2 - x, z.1⟫_ℝ) : ℂ) • a (x, z.1) (f z.2))
      (volume.prod volume) := by
    refine (hai.norm.mul_prod f.integrable.norm).mono' (hph.smul ((hac.comp
      continuous_fst).clm_apply (f.continuous.comp continuous_snd))).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [norm_smul, Circle.norm_coe, one_mul]
    exact (a (x, z.1)).le_opNorm _
  have h2 (y : E) : 𝓕 (fun ξ ↦ a (x, ξ)) (y - x) (f y)
      = ∫ ξ, (𝐞 (-⟪y - x, ξ⟫_ℝ) : ℂ) • a (x, ξ) (f y) := by
    have h3 : Integrable fun ξ ↦ (𝐞 (-⟪ξ, y - x⟫_ℝ)) • a (x, ξ) :=
      (Real.fourierIntegral_convergent_iff (y - x)).2 hai
    rw [Real.fourier_eq, ContinuousLinearMap.integral_apply h3]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [real_inner_comm ξ (y - x)]
    rfl
  simp only [h2]
  rw [← integral_integral_swap h1, pseudodiffOp_apply ha]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have h4 : Integrable fun y ↦ (𝐞 (-⟪y, ξ⟫_ℝ) : ℂ) • f y :=
    (Real.fourierIntegral_convergent_iff ξ).2 f.integrable
  have h5 : 𝓕 f ξ = ∫ y, (𝐞 (-⟪y, ξ⟫_ℝ) : ℂ) • f y := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    rfl
  simp only [h5]
  rw [← ContinuousLinearMap.integral_comp_comm _ h4, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [map_smul, smul_smul]
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_left]
  congr 4
  ring

/-- **Boundedness on `L²` for symbols of order less than minus the dimension.** -/
theorem IsSymbol.isL2Bounded_of_lt (ha : IsSymbol 1 0 m a) (hm : m < -Module.finrank ℝ E) :
    IsL2Bounded (pseudodiffOp a) := by
  let n : ℕ := Module.finrank ℝ E + 1
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_fourier_snd_le hm n
  let k : E → ℝ := fun z ↦ C * bracket z ^ (-(n : ℝ))
  have hk : Integrable k := (integrable_bracket_rpow (by simp [n])).const_mul C
  refine ⟨(∫⁻ z, ‖k z‖ₑ).toReal, ENNReal.toReal_nonneg, fun f ↦ ?_⟩
  -- The pointwise bound by a convolution.
  have h1 (x : E) : ‖pseudodiffOp a f x‖ ≤ ∫ t, k t * ‖f (x - t)‖ := by
    have h2 : ∫ t, k t * ‖f (x - t)‖ = ∫ y, k (x - y) * ‖f y‖ := by
      rw [← integral_sub_left_eq_self (fun y ↦ k (x - y) * ‖f y‖) volume x]
      simp
    have hkc : Continuous k := continuous_const.mul (contDiff_bracket_rpow _).continuous
    have h3 : Integrable fun y ↦ k (x - y) * ‖f y‖ := by
      refine (f.integrable.norm.const_mul C).mono' ((hkc.comp (continuous_const.sub
        continuous_id)).mul f.continuous.norm).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      have h4 : bracket (x - y) ^ (-(n : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by simp)
      have h5 := bracket_rpow_nonneg (x - y) (-(n : ℝ))
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact mul_le_of_le_one_right hC0 h4
    rw [ha.pseudodiffOp_eq_integral_kernel hm, h2]
    refine norm_integral_le_of_norm_le h3 (.of_forall fun y ↦ ?_)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    refine (hC x (y - x)).trans_eq ?_
    simp only [k, bracket_rpow_eq, norm_sub_rev]
  have h2 : eLpNorm (pseudodiffOp a f) 2 volume
      ≤ (∫⁻ z, ‖k z‖ₑ) * eLpNorm f 2 volume := by
    refine le_trans (eLpNorm_mono_real
      (pseudodiffOp a f).continuous.aestronglyMeasurable h1) ?_
    refine (eLpNorm_convolution_lsmul_le (μ := volume) (p := 2) hk.1
      f.continuous.norm.aestronglyMeasurable (by norm_num)).trans_eq ?_
    rw [eLpNorm_norm _ f.continuous.aestronglyMeasurable]
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top hk.2.ne (f.memLp 2 two_ne_zero volume).eLpNorm_ne_top) h2

end VeryNegative

/-! ### Negative order -/

section Negative

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {m : ℝ} {a : E × E → F →L[ℂ] G}

omit [CompleteSpace F] in
/-- The Cauchy–Schwarz inequality for Schwartz functions. -/
theorem norm_integral_inner_le (f g : 𝓢(E, F)) :
    ‖∫ x, ⟪f x, g x⟫_ℂ‖ ≤ ‖f.toLp 2‖ * ‖g.toLp 2‖ := by
  rw [← SchwartzMap.inner_toL2_toL2_eq f g volume]
  exact norm_inner_le_norm _ _

/-- The identity `‖Op(a) f‖² = ⟨Op(a^* # a) f, f⟩`. -/
theorem IsSymbol.norm_pseudodiffOp_sq (ha : IsSymbol 1 0 m a) (f : 𝓢(E, F)) :
    ((‖(pseudodiffOp a f).toLp 2‖ ^ 2 : ℝ) : ℂ)
      = ∫ x, ⟪pseudodiffOp (PDEResLib.symbolComp (PDEResLib.symbolAdjoint a) a) f x, f x⟫_ℂ := by
  rw [← pseudodiffOp_comp ha.symbolAdjoint ha, ContinuousLinearMap.comp_apply,
    ← integral_inner_pseudodiffOp ha, norm_toLp_two_sq, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- If `Op(a^* # a)` is bounded on `L²`, then so is `Op(a)`. -/
theorem IsSymbol.isL2Bounded_of_adjoint_comp (ha : IsSymbol 1 0 m a)
    (h : IsL2Bounded (pseudodiffOp (PDEResLib.symbolComp (PDEResLib.symbolAdjoint a) a))) :
    IsL2Bounded (pseudodiffOp a) := by
  obtain ⟨C, hC0, hC⟩ := h
  refine ⟨√C, Real.sqrt_nonneg C, fun f ↦ ?_⟩
  have h1 := congrArg norm (ha.norm_pseudodiffOp_sq f)
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
  have h2 := h1.trans_le (norm_integral_inner_le _ f)
  have h3 := h2.trans (mul_le_mul_of_nonneg_right (hC f) (norm_nonneg _))
  refine (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans h3)).2 h3 |>.trans_eq ?_
  rw [mul_assoc, Real.sqrt_mul hC0, Real.sqrt_mul_self (norm_nonneg _)]

/-- **Boundedness on `L²` for symbols of negative order.** -/
theorem IsSymbol.isL2Bounded_of_neg (ha : IsSymbol 1 0 m a) (hm : m < 0) :
    IsL2Bounded (pseudodiffOp a) := by
  -- The statement for `F`-valued symbols, by induction on the number of squarings.
  have h (k : ℕ) : ∀ {m : ℝ} {b : E × E → F →L[ℂ] F}, IsSymbol 1 0 m b →
      2 ^ k * m < -Module.finrank ℝ E → IsL2Bounded (pseudodiffOp b) := by
    induction k with
    | zero => exact fun hb hk ↦ hb.isL2Bounded_of_lt (by simpa using hk)
    | succ k ih =>
      refine fun {m b} hb hk ↦ hb.isL2Bounded_of_adjoint_comp
        (ih (hb.symbolAdjoint.symbolComp hb) ?_)
      rw [pow_succ] at hk
      linarith
  refine ha.isL2Bounded_of_adjoint_comp ?_
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Module.finrank ℝ E / (-m)) one_lt_two
  refine h k (ha.symbolAdjoint.symbolComp ha) ?_
  rw [div_lt_iff₀ (by linarith)] at hk
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  nlinarith

end Negative

end PDEResLib
