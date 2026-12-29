import PDEResLib.Toolkit.Calculus.Differentiation.RadialContraction
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierDecayTopOrder
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz

/-!
# Inverse Fourier estimates for rescaled Schwartz profiles on annuli

A compact frequency cutoff away from zero sees arbitrarily fast decay of a
dilated Schwartz profile. Two frequency derivatives give physical weights up
to order two. These estimates are used in He, Proposition 2.2(i).
-/

open MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology

noncomputable section

namespace FourierDecayTopOrder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- The difference of a Schwartz function under radial contraction has arbitrary
decay away from the origin and vanishes linearly as the contraction tends to one. -/
theorem exists_norm_sub_smul_schwartz_le [NormedSpace ℝ V] (f : 𝓢(V, ℂ)) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {N c : ℝ}, 0 < N → 1 / 2 ≤ c → c ≤ 1 →
      ∀ x : V, N / 2 ≤ ‖x‖ →
        ‖f (c • x) - f x‖ ≤ A * (1 - c) * N⁻¹ ^ n := by
  let A := SchwartzMap.seminorm ℝ (n + 1) 1 f
  have hA : 0 ≤ A := apply_nonneg _ _
  refine ⟨A * 2 ^ (2 * n + 1 : ℕ), by positivity, ?_⟩
  intro N c hN hc hc₁ x hxN
  have hx : 0 < ‖x‖ := by
    exact (by positivity : 0 < N / 2).trans_le hxN
  have hb (t : ℝ) (ht : t ∈ Icc c 1) :
      ‖fderiv ℝ f (t • x)‖ ≤ A / (‖x‖ / 2) ^ (n + 1) := by
    have ht' : 1 / 2 ≤ t := hc.trans ht.1
    have htx : ‖x‖ / 2 ≤ ‖t • x‖ := by
      rw [norm_smul t, Real.norm_of_nonneg (by linarith : 0 ≤ t)]
      linarith [mul_le_mul_of_nonneg_right ht' hx.le]
    have hs := SchwartzMap.le_seminorm ℝ (n + 1) 1 f (t • x)
    rw [norm_iteratedFDeriv_one] at hs
    apply (le_div_iff₀ (by positivity)).2
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htx _) (norm_nonneg _)
      ).trans (by simpa only [mul_comm] using hs)
  have hd := norm_sub_smul_le_mul_of_norm_fderiv_le hc₁
    (fun _ _ ↦ f.differentiable _) hb
  have hform : A / (‖x‖ / 2) ^ (n + 1) * ((1 - c) * ‖x‖) =
      A * (1 - c) * 2 ^ (n + 1) * ‖x‖⁻¹ ^ n := by
    rw [div_pow, pow_succ ‖x‖, inv_pow]
    field_simp
  rw [hform] at hd
  refine hd.trans ?_
  have hinv : ‖x‖⁻¹ ≤ 2 * N⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hx hN]
    linarith
  calc
    _ ≤ A * (1 - c) * 2 ^ (n + 1) * (2 * N⁻¹) ^ n := by
      gcongr
    _ = _ := by rw [mul_pow, show 2 * n + 1 = n + 1 + n by omega, pow_add]; ring

/-- On a fixed compact annulus, the weighted inverse transform of a dilated
Schwartz profile has rapid decay in the dilation parameter. -/
theorem exists_rpow_mul_norm_fourierInv_mul_dilate_le_of_support_lower_bound
    (m f : 𝓢(V, ℂ)) (hm : HasCompactSupport (m : V → ℂ))
    {r : ℝ} (hr : 0 < r) (hm₀ : ∀ ξ ∈ tsupport (m : V → ℂ), r ≤ ‖ξ‖)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ), 1 ≤ ρ → ∀ (a : ℝ), 0 ≤ a → a ≤ 2 → ∀ x : V,
      ‖x‖ ^ a * ‖𝓕⁻ (fun ξ : V ↦ m ξ * f (ρ • ξ)) x‖ ≤ C / ρ ^ n := by
  let A (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i m *
      (SchwartzMap.seminorm ℝ (n + 2) (j - i) f / r ^ (n + 2))
  let S := tsupport (m : V → ℂ)
  have hS : IsCompact S := hm
  have hA (j : ℕ) : 0 ≤ A j := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨(A 0 + A 2) * (volume S).toReal, by positivity, ?_⟩
  intro ρ hρ a ha ha₂ x
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  let g : V → ℂ := fun ξ ↦ m ξ * f (ρ • ξ)
  have hg₂ : ContDiff ℝ (2 : ℕ) g :=
    (m.smooth 2).mul ((f.smooth 2).comp (contDiff_const_smul ρ))
  have hgs : tsupport g ⊆ S :=
    closure_mono (Function.support_mul_subset_left _ _)
  have hgc : HasCompactSupport g := hS.of_isClosed_subset isClosed_closure hgs
  have hgi (j : ℕ) (hj : j ≤ 2) : Integrable (iteratedFDeriv ℝ j g) :=
    (hg₂.continuous_iteratedFDeriv (by exact_mod_cast hj)).integrable_of_hasCompactSupport
      (hgc.iteratedFDeriv j)
  have hder (j : ℕ) (hj : j ≤ 2) (ξ : V) (hξ : ξ ∈ S) :
      ‖iteratedFDeriv ℝ j g ξ‖ ≤ A j / ρ ^ n := by
    have hξ₁ : r ≤ ‖ξ‖ := hm₀ ξ hξ
    refine (norm_iteratedFDeriv_mul_le (m.smooth 2)
      ((f.smooth 2).comp (contDiff_const_smul ρ)) ξ (by exact_mod_cast hj)).trans ?_
    dsimp only [A]
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    have hD : ‖iteratedFDeriv ℝ (j - i) (fun v : V ↦ f (ρ • v)) ξ‖ ≤
        (SchwartzMap.seminorm ℝ (n + 2) (j - i) f / r ^ (n + 2)) / ρ ^ n := by
      have h := SchwartzMap.le_seminorm ℝ (n + 2) (j - i) f (ρ • ξ)
      have hnorm : r * ρ ≤ ‖ρ • ξ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀]
        rw [mul_comm r ρ]
        exact mul_le_mul_of_nonneg_left hξ₁ hρ₀.le
      have hpow := pow_le_pow_left₀ (mul_nonneg hr.le hρ₀.le) hnorm (n + 2)
      have hfin : ρ ^ (j - i) ≤ ρ ^ 2 := pow_le_pow_right₀ hρ (by omega)
      rw [iteratedFDeriv_comp_const_smul ρ (f.smooth (j - i)), norm_smul,
        Real.norm_eq_abs, abs_of_pos (pow_pos hρ₀ _), le_div_iff₀ (pow_pos hρ₀ n),
        le_div_iff₀ (pow_pos hr (n + 2))]
      rw [mul_pow] at hpow
      calc
        _ ≤ (ρ ^ 2 * ‖iteratedFDeriv ℝ (j - i) f (ρ • ξ)‖ * ρ ^ n) * r ^ (n + 2) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfin (norm_nonneg _)) (by positivity)) (by positivity)
        _ = (r ^ (n + 2) * ρ ^ (n + 2)) * ‖iteratedFDeriv ℝ (j - i) f (ρ • ξ)‖ := by
          rw [pow_add]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans h
    rw [mul_div_assoc]
    refine mul_le_mul ?_ hD (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ m i ξ)
      (by positivity)
  have hInt (j : ℕ) (hj : j ≤ 2) :
      (∫ ξ, ‖iteratedFDeriv ℝ j g ξ‖) ≤ (A j / ρ ^ n) * (volume S).toReal := by
    have hzero : ∀ v ∉ S, ‖iteratedFDeriv ℝ j g v‖ = 0 := by
      intro v hv
      have ht : v ∉ Function.support (iteratedFDeriv ℝ j g) :=
        fun h ↦ hv (hgs (support_iteratedFDeriv_subset j h))
      rw [Function.notMem_support.mp ht, norm_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    refine (setIntegral_mono_on (hgi j hj).norm.integrableOn
      (integrableOn_const hS.measure_lt_top.ne) hS.isClosed.measurableSet
      (hder j hj)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  refine (rpow_mul_norm_fourierInv_le ha (by norm_num at ha₂ ⊢; exact ha₂) hg₂ hgi x).trans ?_
  have h₀ := hInt 0 (by decide)
  simp only [norm_iteratedFDeriv_zero] at h₀
  refine (add_le_add h₀ (hInt 2 le_rfl)).trans_eq ?_
  ring

/-- On a fixed compact annulus, the weighted inverse transform of a dilated
Schwartz profile has rapid decay in the dilation parameter. -/
theorem exists_rpow_mul_norm_fourierInv_mul_dilate_le
    (m f : 𝓢(V, ℂ)) (hm : HasCompactSupport (m : V → ℂ))
    (hm₀ : ∀ ξ ∈ tsupport (m : V → ℂ), 1 ≤ ‖ξ‖)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ), 1 ≤ ρ → ∀ (a : ℝ), 0 ≤ a → a ≤ 2 → ∀ x : V,
      ‖x‖ ^ a * ‖𝓕⁻ (fun ξ : V ↦ m ξ * f (ρ • ξ)) x‖ ≤ C / ρ ^ n :=
  exists_rpow_mul_norm_fourierInv_mul_dilate_le_of_support_lower_bound m f hm zero_lt_one hm₀ n

/-- Rescaling the frequency cutoff and the profile gives separate
rapid decay in both scales. -/
theorem exists_rpow_mul_norm_fourierInv_dilate_mul_dilate_le_of_support_lower_bound
    (m f : 𝓢(V, ℂ)) (hm : HasCompactSupport (m : V → ℂ))
    {r : ℝ} (hr : 0 < r) (hm₀ : ∀ ξ ∈ tsupport (m : V → ℂ), r ≤ ‖ξ‖) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L N : ℝ), 1 ≤ L → 1 ≤ N →
      ∀ (a : ℝ), 0 ≤ a → a ≤ 2 → ∀ x : V,
      ‖x‖ ^ a * ‖𝓕⁻ (fun ξ : V ↦ m (N⁻¹ • ξ) * f (L • ξ)) x‖ ≤
        C / (L ^ (Module.finrank ℝ V + n) * N ^ n) := by
  let d := Module.finrank ℝ V
  obtain ⟨C, hC, h⟩ :=
    exists_rpow_mul_norm_fourierInv_mul_dilate_le_of_support_lower_bound m f hm hr hm₀ (d + n)
  refine ⟨C, hC, fun L N hL hN a ha ha₂ x ↦ ?_⟩
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  let g : V → ℂ := fun ξ ↦ m ξ * f ((L * N) • ξ)
  have hg : (fun ξ : V ↦ m (N⁻¹ • ξ) * f (L • ξ)) = fun ξ ↦ g (N⁻¹ • ξ) := by
    funext ξ
    simp [g, smul_smul, mul_assoc, mul_inv_cancel₀ hN₀.ne']
  have hnorm : ‖x‖ ≤ ‖N • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN₀]
    exact le_mul_of_one_le_left (norm_nonneg _) hN
  rw [hg, FourierSchwartz.fourierInv_comp_smul_apply g (inv_ne_zero hN₀.ne'),
    inv_pow, inv_inv, inv_inv, abs_of_pos (pow_pos hN₀ _), norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos hN₀ _)]
  calc
    _ ≤ N ^ d * (‖N • x‖ ^ a * ‖𝓕⁻ g (N • x)‖) := by
      rw [mul_left_comm (‖x‖ ^ a)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hN₀.le d)
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hnorm ha)
        (norm_nonneg (𝓕⁻ g (N • x)))
    _ ≤ N ^ d * (C / (L * N) ^ (d + n)) :=
      mul_le_mul_of_nonneg_left (h (L * N) (one_le_mul_of_one_le_of_one_le hL hN) a ha ha₂ _)
        (by positivity)
    _ = _ := by
      change N ^ d * (C / (L * N) ^ (d + n)) = C / (L ^ (d + n) * N ^ n)
      rw [mul_pow, pow_add N]
      field_simp

/-- Rescaling the frequency cutoff and the profile gives separate
rapid decay in both scales. -/
theorem exists_rpow_mul_norm_fourierInv_dilate_mul_dilate_le
    (m f : 𝓢(V, ℂ)) (hm : HasCompactSupport (m : V → ℂ))
    (hm₀ : ∀ ξ ∈ tsupport (m : V → ℂ), 1 ≤ ‖ξ‖) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L N : ℝ), 1 ≤ L → 1 ≤ N →
      ∀ (a : ℝ), 0 ≤ a → a ≤ 2 → ∀ x : V,
      ‖x‖ ^ a * ‖𝓕⁻ (fun ξ : V ↦ m (N⁻¹ • ξ) * f (L • ξ)) x‖ ≤
        C / (L ^ (Module.finrank ℝ V + n) * N ^ n) :=
  exists_rpow_mul_norm_fourierInv_dilate_mul_dilate_le_of_support_lower_bound
    m f hm zero_lt_one hm₀ n

/-- Dilating a bounded continuous symbol toward its value at the origin
gives pointwise convergence of the inverse-transformed product. -/
theorem tendsto_fourierInv_mul_smul_of_eq_one (m f : 𝓢(V, ℂ)) (hm : m 0 = 1) (x : V) :
    Filter.Tendsto (fun t : ℝ ↦ 𝓕⁻ (fun ξ : V ↦ m (t • ξ) * f ξ) x) (𝓝 0)
      (𝓝 (𝓕⁻ (f : V → ℂ) x)) := by
  have h : ContinuousAt (fun t : ℝ ↦ 𝓕⁻ (fun ξ : V ↦ m (t • ξ) * f ξ) x) 0 := by
    simp only [Real.fourierInv_eq]
    let C := SchwartzMap.seminorm ℝ 0 0 m
    refine continuousAt_of_dominated (bound := fun ξ ↦ C * ‖f ξ‖) ?_ ?_
      (f.integrable.norm.const_mul C) ?_
    · exact Filter.Eventually.of_forall fun _ ↦ by
        apply Continuous.aestronglyMeasurable
        fun_prop
    · filter_upwards with t
      filter_upwards with ξ
      rw [Circle.norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ m _) (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun ξ ↦
        (continuous_const.smul ((m.continuous.comp (continuous_id.smul continuous_const)).mul
          continuous_const)).continuousAt
  simpa only [ContinuousAt, zero_smul, hm, one_mul] using h

/-- Uniform weighted inverse-transform bounds when a Schwartz symbol is
evaluated at scales at most one. The Schwartz profile supplies the integrable
derivatives, so this bound also applies to symbols supported near zero. -/
theorem exists_rpow_mul_norm_fourierInv_smul_mul_le (m f : 𝓢(V, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
      ∀ (a : ℝ), 0 ≤ a → a ≤ 2 → ∀ x : V,
      ‖x‖ ^ a * ‖𝓕⁻ (fun ξ : V ↦ m (t • ξ) * f ξ) x‖ ≤ C := by
  let M (j : ℕ) : V → ℝ := fun ξ ↦ ∑ i ∈ Finset.range (j + 1),
    ((j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i m) *
      ‖iteratedFDeriv ℝ (j - i) f ξ‖
  have hM (j : ℕ) : Integrable (M j) :=
    integrable_finsetSum _ fun i _ ↦
      ((SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f 0 (j - i)).congr
        (Filter.Eventually.of_forall fun ξ ↦ by simp)).const_mul _
  have hM₀ (j : ℕ) (ξ : V) : 0 ≤ M j ξ := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨(∫ ξ, M 0 ξ) + ∫ ξ, M 2 ξ,
    add_nonneg (integral_nonneg (hM₀ 0)) (integral_nonneg (hM₀ 2)), ?_⟩
  intro t ht h₁ a ha ha₂ x
  let g : V → ℂ := fun ξ ↦ m (t • ξ) * f ξ
  have hmt : ContDiff ℝ (2 : ℕ) (fun ξ : V ↦ m (t • ξ)) :=
    (m.smooth 2).comp (contDiff_const_smul t)
  have hg : ContDiff ℝ (2 : ℕ) g := hmt.mul (f.smooth 2)
  have hder (j : ℕ) (hj : j ≤ 2) (ξ : V) : ‖iteratedFDeriv ℝ j g ξ‖ ≤ M j ξ := by
    refine (norm_iteratedFDeriv_mul_le hmt (f.smooth 2) ξ (by exact_mod_cast hj)).trans ?_
    apply Finset.sum_le_sum
    intro i _
    gcongr
    rw [iteratedFDeriv_comp_const_smul t (m.smooth i), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg ht i)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht h₁)).trans
      (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ m i (t • ξ))
  have hgi (j : ℕ) (hj : j ≤ 2) : Integrable (iteratedFDeriv ℝ j g) :=
    (hM j).mono' (hg.continuous_iteratedFDeriv (by exact_mod_cast hj)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hder j hj))
  have hInt (j : ℕ) (hj : j ≤ 2) :
      (∫ ξ, ‖iteratedFDeriv ℝ j g ξ‖) ≤ ∫ ξ, M j ξ :=
    integral_mono (hgi j hj).norm (hM j) (hder j hj)
  refine (rpow_mul_norm_fourierInv_le ha (by simpa using ha₂) hg hgi x).trans ?_
  have h₀ := hInt 0 (by decide)
  simp only [norm_iteratedFDeriv_zero] at h₀
  exact add_le_add h₀ (hInt 2 le_rfl)

end FourierDecayTopOrder
