import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Adjoint
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierDecayTopOrder
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.FourierL1KernelBound
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz
import PDEResLib.Toolkit.MeasureTheory.Convolution.KernelYoung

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
and the Schur test applies. If the estimate holds for symbols of order `2m`, then it holds for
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
  have hsm (x : E) : ContDiff ℝ ∞ fun ξ ↦ a (x, ξ) := ha.contDiff.comp
    (contDiff_const.prodMk contDiff_id)
  have hint (x : E) (j : ℕ) : Integrable (iteratedFDeriv ℝ j fun ξ ↦ a (x, ξ)) :=
    ((integrable_bracket_rpow hm).const_mul (C j)).mono'
      ((hsm x).continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
      (.of_forall (hC j x))
  have h1 (l : ℕ) (x w : E) : ‖w‖ ^ l * ‖𝓕 (fun ξ ↦ a (x, ξ)) w‖ ≤ C l * I := by
    have h2 := FourierDecayTopOrder.pow_mul_norm_fourier_le (N := l)
      ((hsm x).of_le (by exact_mod_cast le_top)) (fun j _ ↦ hint x j) w
    have h3 : 1 ≤ (2 * π) ^ l := one_le_pow₀ (by linarith [Real.two_le_pi])
    rw [mul_assoc] at h2
    refine (le_mul_of_one_le_left (by positivity) h3).trans (h2.trans ?_)
    rw [← integral_const_mul]
    exact integral_mono (hint x l).norm ((integrable_bracket_rpow hm).const_mul _) (hC l x)
  have hI : 0 ≤ I := integral_nonneg fun ξ ↦ bracket_rpow_nonneg _ _
  refine ⟨2 ^ n * (C 0 * I + C n * I), by have := hC0 0; have := hC0 n; positivity, fun x w ↦ ?_⟩
  have hw := bracket_pos w
  rw [Real.rpow_neg hw.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖𝓕 (fun ξ ↦ a (x, ξ)) w‖ * bracket w ^ n
      ≤ ‖𝓕 (fun ξ ↦ a (x, ξ)) w‖ * (2 ^ n * (1 + ‖w‖ ^ n)) := by
        gcongr
        exact (pow_le_pow_left₀ hw.le (bracket_le_one_add w) n).trans
          (FourierL1Kernel.one_add_pow_le_two_pow_mul (norm_nonneg w) n)
    _ = 2 ^ n * (‖w‖ ^ 0 * ‖𝓕 (fun ξ ↦ a (x, ξ)) w‖
          + ‖w‖ ^ n * ‖𝓕 (fun ξ ↦ a (x, ξ)) w‖) := by ring
    _ ≤ 2 ^ n * (C 0 * I + C n * I) :=
        mul_le_mul_of_nonneg_left (add_le_add (h1 0 x w) (h1 n x w)) (by positivity)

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
  have hai' : Integrable fun ξ ↦ 𝐞 ⟪ξ, x⟫_ℝ • a (x, ξ) := by
    simpa using (Real.fourierIntegral_convergent_iff (-x)).2 hai
  -- The Fourier transform is self-adjoint.
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip (L := innerₗ E) (μ := volume)
    (ν := volume) (ContinuousLinearMap.id ℂ (F →L[ℂ] G)) Real.continuous_fourierChar
    continuous_inner hai' f.integrable
  simp only [flip_innerₗ] at h
  simp only [← FourierSchwartz.fourier_modulation_apply]
  refine (pseudodiffOp_apply ha f x).trans (Eq.trans (integral_congr_ae (.of_forall fun ξ ↦ ?_))
    h.symm)
  simp only [real_inner_comm ξ x]
  rfl

/-- **Boundedness on `L²` for symbols of order less than minus the dimension.** -/
theorem IsSymbol.isL2Bounded_of_lt (ha : IsSymbol 1 0 m a) (hm : m < -Module.finrank ℝ E) :
    IsL2Bounded (pseudodiffOp a) := by
  let n : ℕ := Module.finrank ℝ E + 1
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_fourier_snd_le hm n
  let k : E → ℝ := fun z ↦ C * bracket z ^ (-(n : ℝ))
  have hk : Integrable k := (integrable_bracket_rpow (by simp [n])).const_mul C
  have hkc : Continuous k := continuous_const.mul (contDiff_bracket_rpow _).continuous
  refine ⟨(∫⁻ z, ‖k z‖ₑ).toReal, ENNReal.toReal_nonneg, fun f ↦ ?_⟩
  -- The kernel is bounded by `k (y - x)`.
  have h1 (x : E) : ‖pseudodiffOp a f x‖ₑ ≤ ∫⁻ y, ‖k (y - x)‖ₑ * ‖f y‖ₑ := by
    rw [ha.pseudodiffOp_eq_integral_kernel hm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    refine (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul_left ?_ _)
    exact eNorm_le_iff_norm_le.2 ((hC x (y - x)).trans (le_abs_self _))
  have h2 : eLpNorm (pseudodiffOp a f) 2 volume
      ≤ (∫⁻ z, ‖k z‖ₑ) * eLpNorm f 2 volume := by
    refine (eLpNorm_mono_eNorm (pseudodiffOp a f).continuous.aestronglyMeasurable fun x ↦
      (h1 x).trans_eq (eNorm_eq_self _).symm).trans ?_
    rw [← eLpNorm_eNorm _ f.continuous.aestronglyMeasurable]
    exact eLpNorm_lintegral_mul_le_of_forall_lintegral_le (k := fun x y ↦ ‖k (y - x)‖ₑ)
      (hkc.measurable.comp (measurable_snd.sub measurable_fst)).eNorm
      (fun x ↦ (lintegral_sub_right_eq_self (fun z ↦ ‖k z‖ₑ) x).le)
      (fun y ↦ (lintegral_sub_left_eq_self (fun z ↦ ‖k z‖ₑ) y).le)
      f.continuous.eNorm.measurable.aemeasurable one_le_two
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
  simp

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
  linarith

end Negative

end PDEResLib
