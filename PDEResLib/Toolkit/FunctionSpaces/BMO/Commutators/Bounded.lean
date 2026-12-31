import PDEResLib.Toolkit.FunctionSpaces.BMO.Commutators.Pointwise

/-!
# Commutators with functions of bounded mean oscillation

**Theorem** (Coifman–Rochberg–Weiss). Let `T f = K ∗ f` be a Calderón–Zygmund convolution operator
on `ℝⁿ` and `b ∈ BMO`. Then `[b, T] f = b T f - T (b f)` satisfies `‖[b, T] f‖_p ≤ C ‖b‖_BMO ‖f‖_p`
for `1 < p < ∞`.

As in the rest of the Calderón–Zygmund theory of the library, the kernel is `K = 𝓕⁻ m` with an
integrable symbol `m`, and the constant depends only on `n`, `p`, the bound of the symbol and the
constant in the bounds `|K(x)| ≤ A |x|^{-n}`, `|∇K(x)| ≤ A |x|^{-n-1}`.

## Main definitions

* `BMO.commutator K b f`: the commutator `b (K ∗ f) - K ∗ (b f)`.

## Main results

* `BMO.exists_sharpFun_commutator_le`: the pointwise bound of the sharp maximal function;
* `BMO.exists_lintegral_rpow_commutator_le_of_bounded`: the `Lᵖ` bound for bounded `b`;
* `BMO.exists_lintegral_rpow_commutator_le`: **the theorem of Coifman, Rochberg and Weiss**.
-/

open MeasureTheory Set Filter Topology ConvolutionL2
open scoped ENNReal NNReal FourierTransform

noncomputable section

namespace BMO

variable {n : ℕ}

/-- The commutator `[b, T] f = b T f - T (b f)` of the multiplication by `b` and of the convolution
`T f = K ∗ f`. -/
def commutator (K b f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  b x * conv K f x - conv K (fun y ↦ b y * f y) x

/-- **The splitting of the commutator** at the ball of radius `2ρ` around `c`, for a constant `l`.
-/
theorem commutator_eq_sub {K b f : EuclideanSpace ℝ (Fin n) → ℂ} (hKc : Continuous K) {M : ℝ}
    (hKb : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f) (hbf : Integrable fun y ↦ b y * f y) (l : ℂ)
    (c : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    commutator K b f x = (b x - l) * conv K f x -
      (conv K ({y | ‖y - c‖ ≤ 2 * ρ}.indicator fun y ↦ (b y - l) * f y) x +
        conv K ({y | 2 * ρ < ‖y - c‖}.indicator fun y ↦ (b y - l) * f y) x) := by
  set β : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ (b y - l) * f y
  have hβ : Integrable β := (hbf.sub (hf.const_mul l)).congr (ae_of_all _ fun y ↦ by
    simp only [β, Pi.sub_apply]; ring)
  set near : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖y - c‖ ≤ 2 * ρ}
  set far : Set (EuclideanSpace ℝ (Fin n)) := {y | 2 * ρ < ‖y - c‖}
  have hnear : MeasurableSet near := measurableSet_le (by fun_prop) measurable_const
  have hfar : MeasurableSet far := measurableSet_lt measurable_const (by fun_prop)
  have h1 : conv K (near.indicator β) + conv K (far.indicator β) = conv K β := by
    rw [← CZKernel.conv_add hKc.aestronglyMeasurable hKb (hβ.indicator hnear)
      (hβ.indicator hfar)]
    congr 1
    funext y
    by_cases hy : ‖y - c‖ ≤ 2 * ρ
    · simp [near, far, hy, not_lt.mpr hy]
    · simp [near, far, hy, not_le.mp hy]
  have h2 : conv K β x = conv K (fun y ↦ b y * f y) x - l * conv K f x := by
    unfold conv
    rw [← integral_const_mul, ← integral_sub
      (CZKernel.integrable_conv_integrand_of_continuous hKc hKb hbf x)
      ((CZKernel.integrable_conv_integrand_of_continuous hKc hKb hf x).const_mul l)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [β]
    ring
  rw [← Pi.add_apply (conv K (near.indicator β)), h1, h2, commutator]
  ring

/-- Jensen's inequality in the form `∫_Q u ≤ (∫_Q uᵗ)^{1/t} |Q|^{1 - 1/t}`. -/
theorem setLIntegral_le_rpow_mul {Q : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : AEMeasurable u (volume.restrict Q)) {t t' : ℝ}
    (hpq : t.HolderConjugate t') :
    ∫⁻ x in Q, u x ≤ (∫⁻ x in Q, u x ^ t) ^ (1 / t) * volume Q ^ (1 / t') := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q) hpq hu
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul] using h

/-- **The near part** of the commutator, on the cube `Q = cube c (8ρ)`. -/
theorem exists_lintegral_near_le (hn : 0 < n) {s : ℝ} (hs : 1 < s) (A C₀ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ b f : EuclideanSpace ℝ (Fin n) → ℂ, MemBMO b → Integrable f →
      Integrable (fun y ↦ b y * f y) →
      ∀ (c x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ → x ∈ cube c (8 * ρ) →
        ∫⁻ w in cube c (8 * ρ), ‖conv (𝓕⁻ m) ({y | ‖y - c‖ ≤ 2 * ρ}.indicator fun y ↦
            (b y - ⨍ z in cube c (8 * ρ), b z) * f y) w‖ₑ ≤
          C * (seminorm b * powMaximal s (fun y ↦ ‖f y‖ₑ) x) * volume (cube c (8 * ρ)) := by
  -- an exponent `1 < t < min s 2`
  obtain ⟨t, ht1, ht⟩ := exists_between (lt_min hs one_lt_two)
  have hts : t < s := ht.trans_le (min_le_left _ _)
  have ht2 : t < 2 := ht.trans_le (min_le_right _ _)
  have ht0 : 0 < t := by linarith
  obtain ⟨C₂, hC₂, h₂⟩ := exists_lintegral_mul_rpow_le n ht1.le hts
  obtain ⟨C₄, -, h₄⟩ := CZKernel.exists_lintegral_rpow_conv_le hn ht1 ht2 A C₀
  refine ⟨(ENNReal.ofReal C₄ * C₂) ^ (1 / t), ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₂),
    fun m hm hC₀ hK hA b f hb hf hbf c x₀ ρ hρ hx₀ ↦ ?_⟩
  have hR : 0 < 8 * ρ := by positivity
  set l := ⨍ z in cube c (8 * ρ), b z
  have h5' := h₂ b hb (fun y ↦ ‖f y‖ₑ) hf.aestronglyMeasurable.eNorm c x₀ (8 * ρ) hR hx₀ 0
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h5'
  generalize seminorm b * powMaximal s (fun y ↦ ‖f y‖ₑ) x₀ = σ at h5' ⊢
  set β : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ (b y - l) * f y
  have hβ : Integrable β := (hbf.sub (hf.const_mul l)).congr (ae_of_all _ fun y ↦ by
    simp only [β, Pi.sub_apply]; ring)
  set near : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖y - c‖ ≤ 2 * ρ}
  have hnear : MeasurableSet near := measurableSet_le (by fun_prop) measurable_const
  have hc₁ : Continuous (conv (𝓕⁻ m) (near.indicator β)) :=
    CZKernel.continuous_conv_fourierInv hm (hβ.indicator hnear)
  have h5 : ∫⁻ y, ‖near.indicator β y‖ₑ ^ t ≤ C₂ * σ ^ t * volume (cube c (8 * ρ)) := by
    calc ∫⁻ y, ‖near.indicator β y‖ₑ ^ t = ∫⁻ y in near, (‖b y - l‖ₑ * ‖f y‖ₑ) ^ t := by
          rw [← lintegral_indicator hnear]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ near
          · rw [indicator_of_mem hy, indicator_of_mem hy, eNorm_mul]
          · rw [indicator_of_notMem hy, indicator_of_notMem hy, eNorm_zero,
              ENNReal.zero_rpow_of_pos ht0]
      _ ≤ ∫⁻ y in cube c (8 * ρ), (‖b y - l‖ₑ * ‖f y‖ₑ) ^ t := by
          refine lintegral_mono_set fun y hy ↦ ball_subset_cube c _ ?_
          rw [mem_ball_iff_norm]
          exact lt_of_le_of_lt (show ‖y - c‖ ≤ 2 * ρ from hy) (by linarith)
      _ ≤ _ := h5'
  have h6 := h₄ m hm hC₀ hK hA _ (hβ.indicator hnear)
  have hpq : t.HolderConjugate (t / (t - 1)) := Real.HolderConjugate.conjExponent ht1
  have h7 := setLIntegral_le_rpow_mul (Q := cube c (8 * ρ))
    hc₁.measurable.eNorm.aemeasurable hpq
  have hsum : 1 / t + 1 / (t / (t - 1)) = 1 := by
    simpa only [one_div] using (Real.holderConjugate_iff.1 hpq).2
  have ht' : 0 < t / (t - 1) := hpq.symm.pos
  generalize t / (t - 1) = t' at h7 hsum ht'
  generalize volume (cube c (8 * ρ)) = V at h5 h7 ⊢
  refine h7.trans ?_
  calc _ ≤ (ENNReal.ofReal C₄ * (C₂ * σ ^ t * V)) ^ (1 / t) * V ^ (1 / t') := by
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans (h6.trans (by gcongr))
    _ = (ENNReal.ofReal C₄ * C₂) ^ (1 / t) * σ * (V ^ (1 / t) * V ^ (1 / t')) := by
        rw [show ENNReal.ofReal C₄ * (C₂ * σ ^ t * V) = ENNReal.ofReal C₄ * C₂ * σ ^ t * V by ring,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / t),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / t), ← ENNReal.rpow_mul σ,
          mul_one_div_cancel ht0.ne', ENNReal.rpow_one, mul_assoc]
    _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum,
          ENNReal.rpow_one]

/-- **The far part** of the commutator varies little on the ball of radius `ρ`. -/
theorem exists_eNorm_far_sub_le (hn : 0 < n) {s : ℝ} (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m →
      Differentiable ℝ (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ b f : EuclideanSpace ℝ (Fin n) → ℂ, MemBMO b → Integrable f →
      Integrable (fun y ↦ b y * f y) →
      ∀ (c x w : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ → x ∈ cube c (8 * ρ) → ‖w - c‖ ≤ ρ →
        ‖conv (𝓕⁻ m) ({y | 2 * ρ < ‖y - c‖}.indicator fun y ↦
            (b y - ⨍ z in cube c (8 * ρ), b z) * f y) w -
          conv (𝓕⁻ m) ({y | 2 * ρ < ‖y - c‖}.indicator fun y ↦
            (b y - ⨍ z in cube c (8 * ρ), b z) * f y) c‖ₑ ≤
          C * (seminorm b * powMaximal s (fun y ↦ ‖f y‖ₑ) x) := by
  obtain ⟨C₃, hC₃, h₃⟩ := exists_lintegral_far_le n hs A
  refine ⟨C₃, hC₃, fun m hm hK hA b f hb hf hbf c x₀ x ρ hρ hx₀ hxc ↦ ?_⟩
  have hA0 : 0 ≤ A := CZKernel.nonneg_of_kernel_bound hn fun z hz ↦ (hA z hz).1
  refine le_trans ?_ (h₃ (𝓕⁻ m) hK hA0 (fun z hz ↦ (hA z hz).2) b hb (fun y ↦ ‖f y‖ₑ)
    hf.aestronglyMeasurable.eNorm c x₀ x ρ hρ hx₀ hxc)
  set K := 𝓕⁻ m
  have hKc : Continuous K := FourierL2.continuous_fourierInv_of_integrable hm
  have hKb := FourierL2.norm_fourierInv_le m
  set l := ⨍ z in cube c (8 * ρ), b z
  set β : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ (b y - l) * f y
  have hβ : Integrable β := (hbf.sub (hf.const_mul l)).congr (ae_of_all _ fun y ↦ by
    simp only [β, Pi.sub_apply]; ring)
  set far : Set (EuclideanSpace ℝ (Fin n)) := {y | 2 * ρ < ‖y - c‖}
  have hfar : MeasurableSet far := measurableSet_lt measurable_const (by fun_prop)
  have hg := hβ.indicator hfar
  have hsub : conv K (far.indicator β) x - conv K (far.indicator β) c =
      ∫ y, (K (x - y) - K (c - y)) * far.indicator β y := by
    unfold conv
    rw [← integral_sub (CZKernel.integrable_conv_integrand_of_continuous hKc hKb hg x)
      (CZKernel.integrable_conv_integrand_of_continuous hKc hKb hg c)]
    simp_rw [sub_mul]
  rw [hsub]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  rw [← lintegral_indicator hfar]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ far
  · rw [indicator_of_mem hy, indicator_of_mem hy, eNorm_mul, eNorm_mul]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero, eNorm_zero]

/-- **The sharp maximal function of the commutator**, for bounded `b`:
`([b, T] f)^# ≤ C ‖b‖_BMO (M_s (T f) + M_s f)`, with `C` independent of the bound of `b`. -/
theorem exists_sharpFun_commutator_le (hn : 0 < n) {s : ℝ} (hs : 1 < s) (A C₀ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ b : EuclideanSpace ℝ (Fin n) → ℂ, MemBMO b → AEStronglyMeasurable b volume →
      ∀ B : ℝ, (∀ x, ‖b x‖ ≤ B) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f → ∀ x,
        sharpFun (commutator (𝓕⁻ m) b f) x ≤ C * (seminorm b *
          (powMaximal s (fun y ↦ ‖conv (𝓕⁻ m) f y‖ₑ) x + powMaximal s (fun y ↦ ‖f y‖ₑ) x)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lintegral_mul_rpow_le n le_rfl hs
  obtain ⟨C₅, hC₅, h₅⟩ := exists_lintegral_near_le hn hs A C₀
  obtain ⟨C₃, hC₃, h₃⟩ := exists_eNorm_far_sub_le hn hs A
  set κ : ℝ≥0∞ := ENNReal.ofReal ((8 * n) ^ n)
  refine ⟨2 * (κ * (C₁ + C₅) + C₃), by finiteness, fun m hm hC₀ hK hA b hb hbm B hB f hf x₀ ↦ ?_⟩
  refine iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun hx₀ ↦ ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbf : Integrable fun y ↦ b y * f y := hf.bdd_mul hbm (ae_of_all _ hB)
  have hTf : Continuous (conv (𝓕⁻ m) f) := CZKernel.continuous_conv_fourierInv hm hf
  have hρ : 0 < (n : ℝ) * r := by positivity
  have hrρ : r ≤ n * r := le_mul_of_one_le_left hr.le hn1
  have hR : 0 < 8 * (n * r) := by positivity
  have hQR : cube c r ⊆ cube c (8 * (n * r)) := cube_mono c (by linarith)
  have hx₀R := hQR hx₀
  have hV' : volume (cube c (8 * (n * r))) = κ * volume (cube c r) := by
    rw [volume_cube c hR.le, volume_cube c hr.le, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 2
    ring
  have hv0 : volume (cube c r) ≠ 0 := (volume_cube_pos c hr).ne'
  have hvt : volume (cube c r) ≠ ⊤ := volume_cube_ne_top c _
  have hI₁ := h₁ b hb (fun y ↦ ‖conv (𝓕⁻ m) f y‖ₑ) hTf.measurable.eNorm.aemeasurable c x₀
    (8 * (n * r)) hR hx₀R 0
  simp only [ENNReal.rpow_one, pow_zero, one_mul, Nat.cast_zero, zero_add] at hI₁
  have hI₂ := h₅ m hm hC₀ hK hA b f hb hf hbf c x₀ (n * r) hρ hx₀R
  have hI₃ (x) (hx : x ∈ cube c r) :=
    h₃ m hm hK hA b f hb hf hbf c x₀ x (n * r) hρ hx₀R (by
      have h3 : √(n : ℝ) ≤ n :=
        Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast Nat.le_self_pow two_ne_zero n⟩
      rw [← dist_eq_norm]
      exact (dist_le_of_mem_cube hr.le hx).trans (by gcongr))
  have hsplit := commutator_eq_sub (FourierL2.continuous_fourierInv_of_integrable hm)
    (FourierL2.norm_fourierInv_le m) hf hbf (⨍ z in cube c (8 * (n * r)), b z) c (n * r)
  have hint : IntegrableOn (commutator (𝓕⁻ m) b f) (cube c r) := by
    refine IntegrableOn.sub ?_ (integrableOn_conv_cube hm hbf c hr.le)
    exact (integrableOn_conv_cube hm hf c hr.le).bdd_mul hbm.restrict (ae_of_all _ hB)
  have hbm' : AEMeasurable (fun x ↦ ‖(b x - ⨍ z in cube c (8 * (n * r)), b z) *
      conv (𝓕⁻ m) f x‖ₑ) (volume.restrict (cube c r)) :=
    ((hbm.sub aestronglyMeasurable_const).mul hTf.aestronglyMeasurable).eNorm.restrict
  -- abbreviate the three terms
  generalize conv (𝓕⁻ m) ({y | ‖y - c‖ ≤ 2 * (n * r)}.indicator fun y ↦
    (b y - ⨍ z in cube c (8 * (n * r)), b z) * f y) = G₁ at hI₂ hsplit
  generalize conv (𝓕⁻ m) ({y | 2 * (n * r) < ‖y - c‖}.indicator fun y ↦
    (b y - ⨍ z in cube c (8 * (n * r)), b z) * f y) = G₂ at hI₃ hsplit
  generalize powMaximal s (fun y ↦ ‖f y‖ₑ) x₀ = M₂ at hI₂ hI₃ ⊢
  generalize powMaximal s (fun y ↦ ‖conv (𝓕⁻ m) f y‖ₑ) x₀ = M₁ at hI₁ ⊢
  generalize (⨍ z in cube c (8 * (n * r)), b z) = l at hI₁ hsplit hbm'
  generalize seminorm b = S at hI₁ hI₂ hI₃ ⊢
  generalize commutator (𝓕⁻ m) b f = Γ at hsplit hint ⊢
  generalize conv (𝓕⁻ m) f = T at hI₁ hsplit hbm'
  have htotal : ∫⁻ x in cube c r, ‖Γ x - -G₂ c‖ₑ ≤
      (κ * (C₁ + C₅) + C₃) * (S * (M₁ + M₂)) * volume (cube c r) := by
    calc ∫⁻ x in cube c r, ‖Γ x - -G₂ c‖ₑ
        ≤ ∫⁻ x in cube c r, (‖(b x - l) * T x‖ₑ + (‖G₁ x‖ₑ + C₃ * (S * M₂))) := by
          refine setLIntegral_mono' (measurableSet_cube c r) fun x hx ↦ ?_
          calc ‖Γ x - -G₂ c‖ₑ = ‖(b x - l) * T x - (G₁ x + (G₂ x - G₂ c))‖ₑ := by
                rw [hsplit]
                congr 1
                ring
            _ ≤ _ := eNorm_sub_le.trans (by
                gcongr
                exact (eNorm_add_le _ _).trans (by gcongr; exact hI₃ x hx))
      _ = (∫⁻ x in cube c r, ‖(b x - l) * T x‖ₑ) + ((∫⁻ x in cube c r, ‖G₁ x‖ₑ) +
            C₃ * (S * M₂) * volume (cube c r)) := by
          rw [lintegral_add_left' hbm', lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ C₁ * (S * M₁) * volume (cube c (8 * (n * r))) +
            (C₅ * (S * M₂) * volume (cube c (8 * (n * r))) +
              C₃ * (S * M₂) * volume (cube c r)) := by
          gcongr
          · refine (lintegral_mono_set hQR).trans ?_
            simpa only [eNorm_mul] using hI₁
          · exact (lintegral_mono_set hQR).trans hI₂
      _ ≤ C₁ * (S * (M₁ + M₂)) * volume (cube c (8 * (n * r))) +
            (C₅ * (S * (M₁ + M₂)) * volume (cube c (8 * (n * r))) +
              C₃ * (S * (M₁ + M₂)) * volume (cube c r)) := by
          gcongr
          exacts [le_self_add, le_add_self, le_add_self]
      _ = _ := by rw [hV']; ring
  calc meanOsc Γ (cube c r) ≤ 2 * ⨍⁻ x in cube c r, ‖Γ x - -G₂ c‖ₑ ∂volume :=
        meanOsc_le_two_mul hvt hint _
    _ ≤ 2 * ((κ * (C₁ + C₅) + C₃) * (S * (M₁ + M₂))) := by
        gcongr
        rw [setLAverage_eq]
        exact (ENNReal.div_le_iff hv0 hvt).2 htotal
    _ = _ := by ring

/-- The strong type `(p, p)` of a Calderón–Zygmund convolution operator, `1 < p < ∞`. -/
theorem exists_lintegral_rpow_conv_le_of_one_lt (hn : 0 < n) {p : ℝ} (hp : 1 < p) (A C₀ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f →
        ∫⁻ x, ‖conv (𝓕⁻ m) f x‖ₑ ^ p ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p := by
  rcases lt_trichotomy p 2 with h | h | h
  · obtain ⟨C, -, hC⟩ := CZKernel.exists_lintegral_rpow_conv_le hn hp h A C₀
    exact ⟨_, ENNReal.ofReal_ne_top, hC⟩
  · subst h
    refine ⟨ENNReal.ofReal (C₀ ^ 2), ENNReal.ofReal_ne_top, fun m hm hC₀ _ _ f hf ↦ ?_⟩
    simpa only [ENNReal.rpow_ofNat] using CZKernel.lintegral_enorm_conv_fourierInv_sq_le hm hC₀ hf
  · obtain ⟨C, -, hC⟩ := CZKernel.exists_lintegral_rpow_conv_le_of_two_lt hn h A C₀
    exact ⟨_, ENNReal.ofReal_ne_top, hC⟩

/-- The maximal function `M_s` is bounded on `Lᵖ` for `p > s ≥ 1`. -/
theorem exists_lintegral_rpow_powMaximal_le (n : ℕ) {s p : ℝ} (hs : 0 < s) (hsp : s < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, AEMeasurable g →
      ∫⁻ x, powMaximal s g x ^ p ≤ C * ∫⁻ x, g x ^ p := by
  have hps : 1 < p / s := (one_lt_div hs).2 hsp
  have h2 : (2 : ℝ≥0∞) ^ (p / s) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (by finiteness)
  refine ⟨2 ^ (p / s) * 3 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) *
    ENNReal.ofReal (p / s / (p / s - 1)), by finiteness, fun g hg ↦ ?_⟩
  have h := PDEResLib.lintegral_maximalFunction_rpow_le (μ := volume) (hg.pow_const s) hps
  simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ p hs.ne'] at h
  simp_rw [powMaximal, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  exact h

/-- **The `Lᵖ` bound of the commutator for bounded `b`** and an integrable kernel, with a constant
that depends on `b` only through its `BMO` seminorm. -/
theorem exists_lintegral_rpow_commutator_le_of_bounded (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    (A C₀ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) → Integrable (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ b : EuclideanSpace ℝ (Fin n) → ℂ, MemBMO b → AEStronglyMeasurable b volume →
      ∀ B : ℝ, (∀ x, ‖b x‖ ≤ B) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f →
        ∫⁻ x, ‖commutator (𝓕⁻ m) b f x‖ₑ ^ p ≤ C * seminorm b ^ p * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨s, hs1, hsp⟩ := exists_between hp
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lintegral_rpow_le_sharpFun hn hp
  obtain ⟨C₂, hC₂, h₂⟩ := exists_sharpFun_commutator_le hn hs1 A C₀
  obtain ⟨C₃, hC₃, h₃⟩ := exists_lintegral_rpow_powMaximal_le n (by linarith : 0 < s) hsp
  obtain ⟨C₄, hC₄, h₄⟩ := exists_lintegral_rpow_conv_le_of_one_lt hn hp A C₀
  have h2p : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (by finiteness)
  have hC₂p : C₂ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hC₂
  refine ⟨C₁ * (C₂ ^ p * (2 ^ (p - 1) * (C₃ * C₄ + C₃))), by finiteness,
    fun m hm hC₀ hK hKi hA b hb hbm B hB f hf ↦ ?_⟩
  set K := 𝓕⁻ m
  set S := seminorm b
  have hTf : Continuous (conv K f) := CZKernel.continuous_conv_fourierInv hm hf
  have hbf : Integrable fun y ↦ b y * f y := hf.bdd_mul hbm (ae_of_all _ hB)
  have hconv {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g) : Integrable (conv K g) := by
    rw [conv_eq_convolution]
    exact hg.integrable_convolution _ hKi
  have hint : Integrable (commutator K b f) :=
    ((hconv hf).bdd_mul hbm (ae_of_all _ hB)).sub (hconv hbf)
  set M₁ := powMaximal s fun y ↦ ‖conv K f y‖ₑ
  set M₂ := powMaximal s fun y ↦ ‖f y‖ₑ
  have hM₁ : Measurable M₁ := (PDEResLib.measurable_maximalFunction _).pow_const _
  have hSp : S ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hb.seminorm_ne_top
  calc ∫⁻ x, ‖commutator K b f x‖ₑ ^ p
      ≤ C₁ * ∫⁻ x, sharpFun (commutator K b f) x ^ p := h₁ _ hint
    _ ≤ C₁ * ∫⁻ x, C₂ ^ p * S ^ p * 2 ^ (p - 1) * (M₁ x ^ p + M₂ x ^ p) := by
        gcongr with x
        calc _ ≤ (C₂ * (S * (M₁ x + M₂ x))) ^ p := by
              gcongr; exact h₂ m hm hC₀ hK hA b hb hbm B hB f hf x
          _ = C₂ ^ p * S ^ p * (M₁ x + M₂ x) ^ p := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
                mul_assoc]
          _ ≤ C₂ ^ p * S ^ p * (2 ^ (p - 1) * (M₁ x ^ p + M₂ x ^ p)) := by
              gcongr; exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le
          _ = _ := by ring
    _ = C₁ * (C₂ ^ p * S ^ p * 2 ^ (p - 1) * ((∫⁻ x, M₁ x ^ p) + ∫⁻ x, M₂ x ^ p)) := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left (hM₁.pow_const p)]
    _ ≤ C₁ * (C₂ ^ p * S ^ p * 2 ^ (p - 1) *
          (C₃ * (C₄ * ∫⁻ x, ‖f x‖ₑ ^ p) + C₃ * ∫⁻ x, ‖f x‖ₑ ^ p)) := by
        gcongr
        · exact (h₃ _ hTf.measurable.eNorm.aemeasurable).trans
            (by gcongr; exact h₄ m hm hC₀ hK hA f hf)
        · exact h₃ _ hf.aestronglyMeasurable.eNorm
    _ = _ := by ring

/-! ### Truncation of `b` -/

/-- The truncation of the real and imaginary parts of a complex number at height `N`. -/
def clamp (N : ℕ) (z : ℂ) : ℂ :=
  ⟨max (-N) (min N z.re), max (-N) (min N z.im)⟩

/-- Truncation at height `N` of a real number is `1`-Lipschitz. -/
theorem abs_max_min_sub_le (N u v : ℝ) :
    |max (-N) (min N u) - max (-N) (min N v)| ≤ |u - v| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

/-- The truncation is `2`-Lipschitz. -/
theorem norm_clamp_sub_le (N : ℕ) (z w : ℂ) : ‖clamp N z - clamp N w‖ ≤ 2 * ‖z - w‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := abs_max_min_sub_le N z.re w.re
  have h2 := abs_max_min_sub_le N z.im w.im
  have h3 := Complex.abs_re_le_norm (z - w)
  have h4 := Complex.abs_im_le_norm (z - w)
  simp only [clamp, Complex.sub_re, Complex.sub_im] at *
  linarith

/-- The truncation is continuous. -/
theorem continuous_clamp (N : ℕ) : Continuous (clamp N) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun z w ↦ by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using norm_clamp_sub_le N z w).continuous

/-- The truncation vanishes at `0`. -/
@[simp] theorem clamp_zero (N : ℕ) : clamp N 0 = 0 := by
  apply Complex.ext <;> simp [clamp]

/-- The truncation at height `N` is bounded by `2 N`. -/
theorem norm_clamp_le (N : ℕ) (z : ℂ) : ‖clamp N z‖ ≤ 2 * N := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have h (u : ℝ) : |max (-(N : ℝ)) (min N u)| ≤ N :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [clamp]
  linarith [h z.re, h z.im]

/-- The truncation at height `N` does nothing if `|z| ≤ N`. -/
theorem clamp_eq_self {N : ℕ} {z : ℂ} (h : ‖z‖ ≤ N) : clamp N z = z := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans h)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans h)
  apply Complex.ext <;> simp [clamp, h1.1, h1.2, h2.1, h2.2]

/-- Truncation maps `BMO` into `BMO`, with norm at most `4`. -/
theorem MemBMO.clamp {b : EuclideanSpace ℝ (Fin n) → ℂ} (hb : MemBMO b) (N : ℕ) :
    MemBMO (fun x ↦ clamp N (b x)) ∧ seminorm (fun x ↦ BMO.clamp N (b x)) ≤ 4 * seminorm b := by
  have hint (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
      IntegrableOn (fun x ↦ BMO.clamp N (b x)) (cube c r) := by
    refine ((hb.integrableOn_cube c r).norm.const_mul 2).mono'
      ((continuous_clamp N).comp_aestronglyMeasurable
        (hb.integrableOn_cube c r).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    simpa using norm_clamp_sub_le N (b x) 0
  have hle : seminorm (fun x ↦ BMO.clamp N (b x)) ≤ 4 * seminorm b := by
    refine seminormOn_le_of_forall fun c r hr _ ↦ ?_
    set a := ⨍ y in cube c r, b y
    calc meanOsc (fun x ↦ BMO.clamp N (b x)) (cube c r)
        ≤ 2 * ⨍⁻ x in cube c r, ‖BMO.clamp N (b x) - BMO.clamp N a‖ₑ ∂volume :=
          meanOsc_le_two_mul (volume_cube_ne_top c r) (hint c r) _
      _ ≤ 2 * ⨍⁻ x in cube c r, 2 * ‖b x - a‖ₑ ∂volume := by
          gcongr 2 * ?_
          refine lintegral_mono fun x ↦ ?_
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by simp)]
          exact ENNReal.ofReal_le_ofReal (norm_clamp_sub_le N _ _)
      _ = 4 * meanOsc b (cube c r) := by
          rw [meanOsc]
          simp only [setLAverage_eq]
          rw [lintegral_const_mul' _ _ (by finiteness), mul_div_assoc, ← mul_assoc]
          norm_num
          rfl
      _ ≤ _ := by gcongr; exact meanOsc_le_seminormOn hr (subset_univ _)
  exact ⟨⟨fun c r _ _ ↦ hint c r, hle.trans_lt (ENNReal.mul_lt_top (by finiteness)
    hb.seminormOn_lt_top)⟩, hle⟩

/-- **The theorem of Coifman, Rochberg and Weiss**: for `1 < p < ∞`, `b ∈ BMO` and a
Calderón–Zygmund convolution operator `T` with an integrable kernel,
`∫ |[b, T] f|ᵖ ≤ C ‖b‖ᵖ_BMO ∫ |f|ᵖ` whenever `f` and `b f` are integrable. The constant depends only
on `n`, `p` and the constants `A`, `C₀` of the kernel. -/
theorem exists_lintegral_rpow_commutator_le (hn : 0 < n) {p : ℝ} (hp : 1 < p) (A C₀ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) → Integrable (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ b : EuclideanSpace ℝ (Fin n) → ℂ, MemBMO b → AEStronglyMeasurable b volume →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f → Integrable (fun x ↦ b x * f x) →
        ∫⁻ x, ‖commutator (𝓕⁻ m) b f x‖ₑ ^ p ≤ C * seminorm b ^ p * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, h⟩ := exists_lintegral_rpow_commutator_le_of_bounded hn hp A C₀
  refine ⟨C * 4 ^ p, ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg hp0.le (by finiteness)),
    fun m hm hC₀ hK hKi hA b hb hbm f hf hbf ↦ ?_⟩
  set K := 𝓕⁻ m
  have hKc : Continuous K := FourierL2.continuous_fourierInv_of_integrable hm
  have hKb := FourierL2.norm_fourierInv_le m
  set bN : ℕ → EuclideanSpace ℝ (Fin n) → ℂ := fun N x ↦ clamp N (b x)
  have hbNm (N : ℕ) : AEStronglyMeasurable (bN N) volume :=
    (continuous_clamp N).comp_aestronglyMeasurable hbm
  have hbN_le (N : ℕ) (x) : ‖bN N x‖ ≤ 2 * ‖b x‖ := by
    simpa using norm_clamp_sub_le N (b x) 0
  have hbN_lim (x) : ∀ᶠ N : ℕ in atTop, bN N x = b x := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖b x‖
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact clamp_eq_self (hN₀.trans (by exact_mod_cast hN))
  have hbound (N : ℕ) : ∫⁻ x, ‖commutator K (bN N) f x‖ₑ ^ p ≤
      C * 4 ^ p * seminorm b ^ p * ∫⁻ x, ‖f x‖ₑ ^ p := by
    obtain ⟨h1, h2⟩ := hb.clamp N
    refine (h m hm hC₀ hK hKi hA (bN N) h1 (hbNm N) _ (fun x ↦ norm_clamp_le N _) f hf).trans ?_
    rw [mul_assoc C (4 ^ p), ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    gcongr
  -- pointwise convergence
  have hlim (x) : Tendsto (fun N ↦ commutator K (bN N) f x) atTop (𝓝 (commutator K b f x)) := by
    refine Tendsto.sub ?_ ?_
    · exact (tendsto_const_nhds.congr' ((hbN_lim x).mono fun N hN ↦ hN.symm)).mul_const _
    · refine tendsto_integral_of_dominated_convergence
        (fun y ↦ (∫ ξ, ‖m ξ‖) * (2 * ‖b y * f y‖)) (fun N ↦ ?_)
        ((hbf.norm.const_mul 2).const_mul _) (fun N ↦ ae_of_all _ fun y ↦ ?_)
        (ae_of_all _ fun y ↦ ?_)
      · exact (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          ((hbNm N).mul hf.aestronglyMeasurable)
      · rw [norm_mul, norm_mul, norm_mul, ← mul_assoc 2]
        gcongr
        exacts [hKb _, hbN_le N y]
      · exact tendsto_const_nhds.congr' ((hbN_lim y).mono fun N hN ↦ by simp only [hN])
  calc ∫⁻ x, ‖commutator K b f x‖ₑ ^ p
      = ∫⁻ x, liminf (fun N ↦ ‖commutator K (bN N) f x‖ₑ ^ p) atTop :=
        lintegral_congr fun x ↦ (((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
          (hlim x).eNorm).liminf_eq.symm
    _ ≤ liminf (fun N ↦ ∫⁻ x, ‖commutator K (bN N) f x‖ₑ ^ p) atTop := by
        refine lintegral_liminf_le' fun N ↦ AEMeasurable.pow_const ?_ p
        have h1 : Integrable fun y ↦ bN N y * f y :=
          hf.bdd_mul (hbNm N) (ae_of_all _ fun x ↦ norm_clamp_le N _)
        exact (((hbNm N).mul (CZKernel.continuous_conv_fourierInv hm hf).aestronglyMeasurable).sub
          (CZKernel.continuous_conv_fourierInv hm h1).aestronglyMeasurable).eNorm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)

end BMO
