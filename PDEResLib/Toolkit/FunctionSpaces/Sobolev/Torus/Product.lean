import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.Embedding

/-!
# Products in `Hˢ(𝕋ᵈ)`

The product of two functions on the torus has Fourier coefficients the convolution of the
coefficient sequences, `(uv)^(k) = Σₘ û(m) v̂(k − m)`. Everything is first proved for sequences on
`ℤᵈ`, then for `Hˢ(𝕋ᵈ) = PDEResLib.TorusSobolev d s`.

## Main definitions

* `TorusSobolev.conv a b k = Σₘ a(m) b(k − m)`, `TorusSobolev.l1norm a = Σₖ |a(k)|` and
  `TorusSobolev.wnorm s a = (Σₖ ⟨k⟩^{2s} |a(k)|²)^{1/2}`, for sequences `a, b : ℤᵈ → ℂ`;
* `TorusSobolev.mul hs u v hu hv : Hˢ` — the product of `u, v ∈ Hˢ` (`s ≥ 0`) with summable
  coefficients;
* `TorusSobolev.mulCLM hs : Hˢ →L Hˢ →L Hˢ` — the product for `s > d/2`;
* `TorusSobolev.mulL2 u hu : H⁰ →L H⁰` — multiplication by `u` (summable coefficients) on `L²`.

## Main statements

* `tsum_sq_conv_le` — Young's inequality `ℓ¹ ⋆ ℓ² ⊂ ℓ²`: `‖a ⋆ b‖_{ℓ²} ≤ ‖a‖_{ℓ¹} ‖b‖_{ℓ²}`;
* `wnorm_conv_le` — the tame (Moser-type) estimate, `s ≥ 0`:
  `‖a ⋆ b‖_{s} ≤ 2ˢ (‖a‖_{ℓ¹} ‖b‖_{s} + ‖a‖_{s} ‖b‖_{ℓ¹})` (from `rpow_bracket_le_add`);
* `norm_mul_le_wiener` — the tame product estimate
  `‖uv‖_{Hˢ} ≤ 2ˢ (Σ|û| ‖v‖_{Hˢ} + ‖u‖_{Hˢ} Σ|v̂|)`;
* `norm_mulCLM_apply_le` — for `s > d/2`, `Hˢ` is a Banach algebra up to a constant:
  `‖uv‖_{Hˢ} ≤ 2^{s+1} sobolevConst d s ‖u‖_{Hˢ} ‖v‖_{Hˢ}`;
* `toC_mulCLM` — the product is the pointwise product of the continuous representatives;
* `norm_mulL2_apply_le` — `‖uv‖_{L²} ≤ Σ|û| ‖v‖_{L²}`.
* `PDEResLib.exists_finset_sum_frequency_product_le`,
  `PDEResLib.exists_norm_integral_finset_sum_mFourier_triple_le` — finite frequency products:
  `Σ_{n+m=k} A(n) B(m) C(k) ≲ ‖A‖_{Hʳ} ‖B‖_{Hᵗ} ‖C‖_{L²}` for `r, t ≥ 0`, `r + t > d/2`, and the
  same bound for the torus integral of three finite Fourier expansions
  (`PDEResLib.integral_finset_sum_mFourier_triple`).

## Implementation notes

Young's inequality `ℓ¹ ⋆ ℓᵖ ⊂ ℓᵖ` is Minkowski's inequality for the `ℓᵖ`-valued series
`Σₘ f(m) g(· − m)` of translates. The sequence-level results need no `Fintype` instance except
where the bracket `⟨k⟩` enters.
-/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal

namespace PDEResLib

namespace TorusSobolev

/-! ### Convolution of sequences -/

section Convolution

variable {d : Type*}

/-- The convolution `(a ⋆ b)(k) = Σₘ a(m) b(k − m)` of two sequences on `ℤᵈ`. -/
def conv (a b : (d → ℤ) → ℂ) (k : d → ℤ) : ℂ := ∑' m, a m * b (k - m)

/-- The `ℓ¹` norm `‖a‖_{ℓ¹} = Σₖ |a(k)|` of a sequence on `ℤᵈ`. -/
def l1norm (a : (d → ℤ) → ℂ) : ℝ := ∑' k, ‖a k‖

/-- The `ℓ¹` norm is nonnegative. -/
theorem l1norm_nonneg (a : (d → ℤ) → ℂ) : 0 ≤ l1norm a := tsum_nonneg fun _ ↦ norm_nonneg _

/-! #### Translations and Young's inequality in `ℓᵖ(ℤᵈ; ℝ)` -/

section Young

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Translation `g ↦ g(· − m)` on `ℓᵖ(ℤᵈ; ℝ)`. -/
private def shiftLp (hp : 0 < p.toReal) (m : d → ℤ) (g : lp (fun _ : d → ℤ ↦ ℝ) p) :
    lp (fun _ : d → ℤ ↦ ℝ) p :=
  ⟨fun j ↦ g (j - m), (memℓp_gen_iff hp).2
    ((Equiv.subRight m).summable_iff.2 ((memℓp_gen_iff hp).1 g.memℓp'))⟩

omit [Fact (1 ≤ p)] in
/-- If `0 < p.toReal`, then the norm of `shiftLp hp m g` equals the norm of `g`. -/
private theorem norm_shiftLp (hp : 0 < p.toReal) (m : d → ℤ) (g : lp (fun _ : d → ℤ ↦ ℝ) p) :
    ‖shiftLp hp m g‖ = ‖g‖ := by
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  congr 1
  exact (Equiv.subRight m).tsum_eq (fun j ↦ ‖g j‖ ^ p.toReal)

/-- Young's inequality `ℓ¹ ⋆ ℓᵖ ⊂ ℓᵖ` for real sequences (Minkowski for the `ℓᵖ`-valued series
`Σₘ f(m) g(· − m)`). -/
private theorem exists_hasSum_conv_norm_le (hp : 0 < p.toReal) {f : (d → ℤ) → ℝ}
    (hf : Summable fun m ↦ ‖f m‖)
    (g : lp (fun _ : d → ℤ ↦ ℝ) p) :
    ∃ Y : lp (fun _ : d → ℤ ↦ ℝ) p, (∀ k, HasSum (fun m ↦ f m * g (k - m)) (Y k)) ∧
      ‖Y‖ ≤ (∑' m, ‖f m‖) * ‖g‖ := by
  have hn : Summable fun m ↦ ‖f m • shiftLp hp m g‖ := by
    simpa only [norm_smul, norm_shiftLp] using hf.mul_right ‖g‖
  refine ⟨∑' m, f m • shiftLp hp m g, fun k ↦ ?_, ?_⟩
  · exact hn.of_norm.hasSum.map (lp.evalCLM ℝ (fun _ : d → ℤ ↦ ℝ) p k)
      (lp.evalCLM ℝ (fun _ : d → ℤ ↦ ℝ) p k).continuous
  · calc ‖∑' m, f m • shiftLp hp m g‖ ≤ ∑' m, ‖f m • shiftLp hp m g‖ := norm_tsum_le_tsum_norm hn
      _ = (∑' m, ‖f m‖) * ‖g‖ := by
        simp only [norm_smul, norm_shiftLp]
        exact tsum_mul_right

end Young

/-- `fun k ↦ Y k ^ 2` has sum `‖Y‖ ^ 2`. -/
private theorem hasSum_sq_l2 (Y : lp (fun _ : d → ℤ ↦ ℝ) 2) :
    HasSum (fun k ↦ Y k ^ 2) (‖Y‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    lp.hasSum_norm (p := 2) (by norm_num) Y

/-- The absolute values of an `ℓ¹` sequence sum to its norm. -/
private theorem hasSum_abs_l1 (Y : lp (fun _ : d → ℤ ↦ ℝ) 1) : HasSum (fun k ↦ |Y k|) ‖Y‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    lp.hasSum_norm (p := 1) (by norm_num) Y

/-- A real square-summable sequence as an element of `ℓ²`. -/
private def l2R (h : (d → ℤ) → ℝ) (hh : Summable fun k ↦ h k ^ 2) : lp (fun _ : d → ℤ ↦ ℝ) 2 :=
  ⟨h, (memℓp_gen_iff (by norm_num)).2 (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hh)⟩

/-- A real summable sequence as an element of `ℓ¹`. -/
private def l1R (h : (d → ℤ) → ℝ) (hh : Summable fun k ↦ ‖h k‖) : lp (fun _ : d → ℤ ↦ ℝ) 1 :=
  ⟨h, (memℓp_gen_iff (by norm_num)).2 (by simpa only [ENNReal.toReal_one, Real.rpow_one] using hh)⟩

/-- If the map `fun k ↦ h k ^ 2` is summable, then the norm of `l2R h hh` equals the square root
of `(∑' k, h k ^ 2)`. -/
private theorem norm_l2R (h : (d → ℤ) → ℝ) (hh : Summable fun k ↦ h k ^ 2) :
    ‖l2R h hh‖ = Real.sqrt (∑' k, h k ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (l2R h hh)), ← (hasSum_sq_l2 _).tsum_eq]
  rfl

/-- The norm in `ℓ¹` of a summable sequence is the sum of its absolute values. -/
private theorem norm_l1R (h : (d → ℤ) → ℝ) (hh : Summable fun k ↦ ‖h k‖) :
    ‖l1R h hh‖ = ∑' k, ‖h k‖ :=
  (hasSum_abs_l1 (l1R h hh)).tsum_eq.symm

/-- If the map `fun k ↦ ‖a k‖` is summable and `∀ j, ‖b j‖ ≤ C`, then the map `fun m ↦ ‖a m * b
(k - m)‖` is summable. -/
private theorem summable_norm_mul_shift_of_bdd {a b : (d → ℤ) → ℂ} {C : ℝ}
    (ha : Summable fun k ↦ ‖a k‖) (hb : ∀ j, ‖b j‖ ≤ C) (k : d → ℤ) :
    Summable fun m ↦ ‖a m * b (k - m)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
    (ha.mul_right C)

/-- If the map `fun k ↦ ‖a k‖` is summable, then the map `fun k ↦ ‖a k‖ ^ 2` is summable. -/
private theorem summable_sq_of_summable_norm {a : (d → ℤ) → ℂ} (ha : Summable fun k ↦ ‖a k‖) :
    Summable fun k ↦ ‖a k‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (ha.le_tsum k fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
    (ha.mul_right _)

/-- If `fun m ↦ ‖a m‖ * ‖b (k - m)‖` has sum `y`, then the norm of `conv a b k` is bounded above
by `y`. -/
private theorem norm_conv_le_of_hasSum {a b : (d → ℤ) → ℂ} {k : d → ℤ} {y : ℝ}
    (h : HasSum (fun m ↦ ‖a m‖ * ‖b (k - m)‖) y) : ‖conv a b k‖ ≤ y := by
  have hs : Summable fun m ↦ ‖a m * b (k - m)‖ := by simpa only [norm_mul] using h.summable
  calc ‖conv a b k‖ ≤ ∑' m, ‖a m * b (k - m)‖ := norm_tsum_le_tsum_norm hs
    _ = y := by simpa only [norm_mul] using h.tsum_eq

/-- For `a ∈ ℓ¹` and `b ∈ ℓ²` the series defining `(a ⋆ b)(k)` converges absolutely. -/
theorem summable_norm_mul_shift {a b : (d → ℤ) → ℂ} (ha : Summable fun k ↦ ‖a k‖)
    (hb : Summable fun k ↦ ‖b k‖ ^ 2) (k : d → ℤ) : Summable fun m ↦ ‖a m * b (k - m)‖ := by
  refine summable_norm_mul_shift_of_bdd ha (C := 1 + ∑' j, ‖b j‖ ^ 2) (fun j ↦ ?_) k
  have h1 : ‖b j‖ ^ 2 ≤ ∑' j, ‖b j‖ ^ 2 := hb.le_tsum j fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg (‖b j‖ - 1), norm_nonneg (b j)]

/-- If the map `fun k ↦ ‖a k‖` is summable and the map `fun k ↦ ‖b k‖ ^ 2` is summable, then the
map `fun k ↦ ‖conv a b k‖ ^ 2` is summable and `∑' k, ‖conv a b k‖ ^ 2` is bounded above by
`l1norm a ^ 2 * ∑' k, ‖b k‖ ^ 2`. -/
private theorem summable_sq_conv_and_tsum_sq_conv_le {a b : (d → ℤ) → ℂ}
    (ha : Summable fun k ↦ ‖a k‖)
    (hb : Summable fun k ↦ ‖b k‖ ^ 2) :
    Summable (fun k ↦ ‖conv a b k‖ ^ 2) ∧
      ∑' k, ‖conv a b k‖ ^ 2 ≤ l1norm a ^ 2 * ∑' k, ‖b k‖ ^ 2 := by
  have ha' : Summable fun m ↦ ‖‖a m‖‖ := by simpa only [norm_norm] using ha
  obtain ⟨Y, hY, hYn⟩ :=
    exists_hasSum_conv_norm_le (p := 2) (by norm_num) ha' (l2R (fun k ↦ ‖b k‖) hb)
  simp only [norm_norm, norm_l2R] at hYn
  have hle : ∀ k, ‖conv a b k‖ ^ 2 ≤ Y k ^ 2 := fun k ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_conv_le_of_hasSum (hY k)) 2
  have hS := hasSum_sq_l2 Y
  have hsum : Summable fun k ↦ ‖conv a b k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hS.summable
  refine ⟨hsum, ?_⟩
  calc ∑' k, ‖conv a b k‖ ^ 2 ≤ ‖Y‖ ^ 2 := hasSum_le hle hsum.hasSum hS
    _ ≤ (l1norm a * Real.sqrt (∑' k, ‖b k‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hYn 2
    _ = l1norm a ^ 2 * ∑' k, ‖b k‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]

/-- **Young's inequality** `ℓ¹ ⋆ ℓ² ⊂ ℓ²`, summability. -/
theorem summable_sq_conv {a b : (d → ℤ) → ℂ} (ha : Summable fun k ↦ ‖a k‖)
    (hb : Summable fun k ↦ ‖b k‖ ^ 2) : Summable fun k ↦ ‖conv a b k‖ ^ 2 :=
  (summable_sq_conv_and_tsum_sq_conv_le ha hb).1

/-- **Young's inequality** `‖a ⋆ b‖²_{ℓ²} ≤ ‖a‖²_{ℓ¹} ‖b‖²_{ℓ²}`. -/
theorem tsum_sq_conv_le {a b : (d → ℤ) → ℂ} (ha : Summable fun k ↦ ‖a k‖)
    (hb : Summable fun k ↦ ‖b k‖ ^ 2) :
    ∑' k, ‖conv a b k‖ ^ 2 ≤ l1norm a ^ 2 * ∑' k, ‖b k‖ ^ 2 :=
  (summable_sq_conv_and_tsum_sq_conv_le ha hb).2

/-- Young's inequality in `ℓ¹`: the convolution of two summable sequences is summable, with the
product bound. -/
private theorem summable_norm_conv_and_l1norm_conv_le {a b : (d → ℤ) → ℂ}
    (ha : Summable fun k ↦ ‖a k‖)
    (hb : Summable fun k ↦ ‖b k‖) :
    Summable (fun k ↦ ‖conv a b k‖) ∧ l1norm (conv a b) ≤ l1norm a * l1norm b := by
  have ha' : Summable fun m ↦ ‖‖a m‖‖ := by simpa only [norm_norm] using ha
  have hb' : Summable fun m ↦ ‖‖b m‖‖ := by simpa only [norm_norm] using hb
  obtain ⟨Y, hY, hYn⟩ :=
    exists_hasSum_conv_norm_le (p := 1) (by norm_num) ha' (l1R (fun k ↦ ‖b k‖) hb')
  simp only [norm_norm, norm_l1R] at hYn
  have hle : ∀ k, ‖conv a b k‖ ≤ |Y k| := fun k ↦
    (norm_conv_le_of_hasSum (hY k)).trans (le_abs_self _)
  have hS := hasSum_abs_l1 Y
  have hsum : Summable fun k ↦ ‖conv a b k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hS.summable
  exact ⟨hsum, (hasSum_le hle hsum.hasSum hS).trans hYn⟩

/-- **Young's inequality** `ℓ¹ ⋆ ℓ¹ ⊂ ℓ¹`, summability. -/
theorem summable_norm_conv {a b : (d → ℤ) → ℂ} (ha : Summable fun k ↦ ‖a k‖)
    (hb : Summable fun k ↦ ‖b k‖) : Summable fun k ↦ ‖conv a b k‖ :=
  (summable_norm_conv_and_l1norm_conv_le ha hb).1

/-- **Young's inequality** `‖a ⋆ b‖_{ℓ¹} ≤ ‖a‖_{ℓ¹} ‖b‖_{ℓ¹}`. -/
theorem l1norm_conv_le {a b : (d → ℤ) → ℂ} (ha : Summable fun k ↦ ‖a k‖)
    (hb : Summable fun k ↦ ‖b k‖) : l1norm (conv a b) ≤ l1norm a * l1norm b :=
  (summable_norm_conv_and_l1norm_conv_le ha hb).2

/-- Convolution is commutative (the reindexing `m ↦ k − m`; no summability is needed, since
`tsum` of a non-summable family is `0` on both sides). -/
theorem conv_comm (a b : (d → ℤ) → ℂ) : conv a b = conv b a := by
  funext k
  rw [conv, conv, ← (Equiv.subLeft k).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- Assume the map `fun m ↦ ‖a m * b (k - m)‖` is summable and the map `fun m ↦ ‖a' m * b (k -
m)‖` is summable. Then `conv` preserves addition in the first argument. -/
private theorem conv_add_left {a a' b : (d → ℤ) → ℂ} {k : d → ℤ}
    (h1 : Summable fun m ↦ ‖a m * b (k - m)‖) (h2 : Summable fun m ↦ ‖a' m * b (k - m)‖) :
    conv (a + a') b k = conv a b k + conv a' b k := by
  simp only [conv, Pi.add_apply, add_mul]
  exact h1.of_norm.tsum_add h2.of_norm

/-- Assume the map `fun m ↦ ‖a m * b (k - m)‖` is summable and the map `fun m ↦ ‖a m * b' (k -
m)‖` is summable. Then `conv` preserves addition in the second argument. -/
private theorem conv_add_right {a b b' : (d → ℤ) → ℂ} {k : d → ℤ}
    (h1 : Summable fun m ↦ ‖a m * b (k - m)‖) (h2 : Summable fun m ↦ ‖a m * b' (k - m)‖) :
    conv a (b + b') k = conv a b k + conv a b' k := by
  simp only [conv, Pi.add_apply, mul_add]
  exact h1.of_norm.tsum_add h2.of_norm

/-- `conv (c • a) b k` equals `c * conv a b k`. -/
private theorem conv_smul_left (c : ℂ) (a b : (d → ℤ) → ℂ) (k : d → ℤ) :
    conv (c • a) b k = c * conv a b k := by
  simp only [conv, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left, mul_assoc]

/-- `conv a (c • b) k` equals `c * conv a b k`. -/
private theorem conv_smul_right (c : ℂ) (a b : (d → ℤ) → ℂ) (k : d → ℤ) :
    conv a (c • b) k = c * conv a b k := by
  simp only [conv, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
  exact tsum_congr fun m ↦ by ring

end Convolution

/-! ### The weighted norm and the tame estimate -/

section Tame

variable {d : Type*} [Fintype d]

/-- The weighted `ℓ²` norm `‖a‖_s = (Σₖ ⟨k⟩^{2s} |a(k)|²)^{1/2}` of a sequence on `ℤᵈ` (the
`Hˢ(𝕋ᵈ)` norm of the function with coefficients `a`, see `TorusSobolev.norm_eq_wnorm`). -/
def wnorm (s : ℝ) (a : (d → ℤ) → ℂ) : ℝ := Real.sqrt (∑' k, bracket k ^ (2 * s) * ‖a k‖ ^ 2)

/-- The weighted norm is nonnegative. -/
theorem wnorm_nonneg (s : ℝ) (a : (d → ℤ) → ℂ) : 0 ≤ wnorm s a := Real.sqrt_nonneg _

/-- `(bracket k ^ s * x) ^ 2` equals `bracket k ^ (2 * s) * x ^ 2`. -/
private theorem sq_rpow_bracket_mul (k : d → ℤ) (s x : ℝ) :
    (bracket k ^ s * x) ^ 2 = bracket k ^ (2 * s) * x ^ 2 := by
  rw [mul_pow, rpow_bracket_sq]

/-- The weighted sequence `k ↦ ⟨k⟩ˢ |a(k)|` in `ℓ²`, of norm `wnorm s a`. -/
private theorem exists_weighted_l2 (s : ℝ) {a : (d → ℤ) → ℂ}
    (has : Summable fun k ↦ bracket k ^ (2 * s) * ‖a k‖ ^ 2) :
    ∃ g : lp (fun _ : d → ℤ ↦ ℝ) 2, (∀ k, g k = bracket k ^ s * ‖a k‖) ∧ ‖g‖ = wnorm s a := by
  have hh : Summable fun k ↦ (bracket k ^ s * ‖a k‖) ^ 2 := by
    simpa only [sq_rpow_bracket_mul] using has
  refine ⟨l2R _ hh, fun k ↦ rfl, ?_⟩
  rw [norm_l2R, wnorm]
  simp only [sq_rpow_bracket_mul]

/-- The tame estimate, squared. -/
private theorem tame_aux {s : ℝ} (hs : 0 ≤ s) {a b : (d → ℤ) → ℂ}
    (ha : Summable fun k ↦ ‖a k‖) (hb : Summable fun k ↦ ‖b k‖)
    (has : Summable fun k ↦ bracket k ^ (2 * s) * ‖a k‖ ^ 2)
    (hbs : Summable fun k ↦ bracket k ^ (2 * s) * ‖b k‖ ^ 2) :
    Summable (fun k ↦ bracket k ^ (2 * s) * ‖conv a b k‖ ^ 2) ∧
      ∑' k, bracket k ^ (2 * s) * ‖conv a b k‖ ^ 2
        ≤ (2 ^ s * (l1norm a * wnorm s b + wnorm s a * l1norm b)) ^ 2 := by
  have ha' : Summable fun m ↦ ‖‖a m‖‖ := by simpa only [norm_norm] using ha
  have hb' : Summable fun m ↦ ‖‖b m‖‖ := by simpa only [norm_norm] using hb
  obtain ⟨gA, hgA, hgAn⟩ := exists_weighted_l2 s has
  obtain ⟨gB, hgB, hgBn⟩ := exists_weighted_l2 s hbs
  -- `Q = |a| ⋆ ⟨·⟩ˢ|b|`, `P = |b| ⋆ ⟨·⟩ˢ|a|`
  obtain ⟨Q, hQ, hQn⟩ := exists_hasSum_conv_norm_le (p := 2) (by norm_num) ha' gB
  obtain ⟨P, hP, hPn⟩ := exists_hasSum_conv_norm_le (p := 2) (by norm_num) hb' gA
  simp only [norm_norm] at hQn hPn
  have hpt : ∀ k, bracket k ^ s * ‖conv a b k‖ ≤ 2 ^ s * (P k + Q k) := by
    intro k
    have hP' : HasSum (fun m ↦ bracket m ^ s * ‖a m‖ * ‖b (k - m)‖) (P k) := by
      have := (Equiv.subLeft k).hasSum_iff.2 (hP k)
      convert this using 1
      funext m
      simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel, hgA]
      ring
    have hQ' : HasSum (fun m ↦ ‖a m‖ * (bracket (k - m) ^ s * ‖b (k - m)‖)) (Q k) := by
      simpa only [hgB] using hQ k
    have hsum := (hP'.add hQ').mul_left (2 ^ s)
    have hle : ∀ m, bracket k ^ s * ‖a m * b (k - m)‖ ≤ 2 ^ s *
        (bracket m ^ s * ‖a m‖ * ‖b (k - m)‖ + ‖a m‖ * (bracket (k - m) ^ s * ‖b (k - m)‖)) := by
      intro m
      rw [norm_mul]
      have h := rpow_bracket_le_add k m hs
      have h0 : 0 ≤ ‖a m‖ * ‖b (k - m)‖ := by positivity
      calc bracket k ^ s * (‖a m‖ * ‖b (k - m)‖)
          ≤ 2 ^ s * (bracket m ^ s + bracket (k - m) ^ s) * (‖a m‖ * ‖b (k - m)‖) :=
            mul_le_mul_of_nonneg_right h h0
        _ = _ := by ring
    have hs1 : Summable fun m ↦ bracket k ^ s * ‖a m * b (k - m)‖ :=
      Summable.of_nonneg_of_le (fun m ↦ by have := rpow_bracket_pos k s; positivity) hle
        hsum.summable
    have h1 : 1 ≤ bracket k ^ s := Real.one_le_rpow (one_le_bracket k) hs
    have hs0 : Summable fun m ↦ ‖a m * b (k - m)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ le_mul_of_one_le_left (norm_nonneg _) h1) hs1
    calc bracket k ^ s * ‖conv a b k‖ ≤ bracket k ^ s * ∑' m, ‖a m * b (k - m)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs0) (rpow_bracket_pos k s).le
      _ = ∑' m, bracket k ^ s * ‖a m * b (k - m)‖ := tsum_mul_left.symm
      _ ≤ 2 ^ s * (P k + Q k) := hasSum_le hle hs1.hasSum hsum
  set R := P + Q
  have hR : ∀ k, R k = P k + Q k := fun k ↦ rfl
  have hle : ∀ k, bracket k ^ (2 * s) * ‖conv a b k‖ ^ 2 ≤ (2 ^ s) ^ 2 * R k ^ 2 := by
    intro k
    rw [← sq_rpow_bracket_mul, hR, ← mul_pow]
    exact pow_le_pow_left₀ (by have := rpow_bracket_pos k s; positivity) (hpt k) 2
  have hS := (hasSum_sq_l2 R).mul_left ((2 ^ s) ^ 2)
  have hsum : Summable fun k ↦ bracket k ^ (2 * s) * ‖conv a b k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ by have := rpow_bracket_pos k (2 * s); positivity) hle
      hS.summable
  refine ⟨hsum, (hasSum_le hle hsum.hasSum hS).trans ?_⟩
  rw [mul_pow]
  gcongr
  calc ‖R‖ ≤ ‖P‖ + ‖Q‖ := norm_add_le P Q
    _ ≤ l1norm b * wnorm s a + l1norm a * wnorm s b := by
        rw [← hgAn, ← hgBn]; exact add_le_add hPn hQn
    _ = l1norm a * wnorm s b + wnorm s a * l1norm b := by ring

/-- The tame estimate, summability (`s ≥ 0`): `a ⋆ b` has finite weighted norm. -/
theorem summable_weighted_sq_conv {s : ℝ} (hs : 0 ≤ s) {a b : (d → ℤ) → ℂ}
    (ha : Summable fun k ↦ ‖a k‖) (hb : Summable fun k ↦ ‖b k‖)
    (has : Summable fun k ↦ bracket k ^ (2 * s) * ‖a k‖ ^ 2)
    (hbs : Summable fun k ↦ bracket k ^ (2 * s) * ‖b k‖ ^ 2) :
    Summable fun k ↦ bracket k ^ (2 * s) * ‖conv a b k‖ ^ 2 :=
  (tame_aux hs ha hb has hbs).1

/-- **Tame estimate**: `‖a ⋆ b‖_s ≤ 2ˢ (‖a‖_{ℓ¹} ‖b‖_s + ‖a‖_s ‖b‖_{ℓ¹})` for `s ≥ 0`. -/
theorem wnorm_conv_le {s : ℝ} (hs : 0 ≤ s) {a b : (d → ℤ) → ℂ}
    (ha : Summable fun k ↦ ‖a k‖) (hb : Summable fun k ↦ ‖b k‖)
    (has : Summable fun k ↦ bracket k ^ (2 * s) * ‖a k‖ ^ 2)
    (hbs : Summable fun k ↦ bracket k ^ (2 * s) * ‖b k‖ ^ 2) :
    wnorm s (conv a b) ≤ 2 ^ s * (l1norm a * wnorm s b + wnorm s a * l1norm b) := by
  rw [wnorm]
  have h0 : 0 ≤ 2 ^ s * (l1norm a * wnorm s b + wnorm s a * l1norm b) := by
    have := l1norm_nonneg a; have := l1norm_nonneg b
    have := wnorm_nonneg s a; have := wnorm_nonneg s b
    positivity
  calc Real.sqrt (∑' k, bracket k ^ (2 * s) * ‖conv a b k‖ ^ 2)
      ≤ Real.sqrt ((2 ^ s * (l1norm a * wnorm s b + wnorm s a * l1norm b)) ^ 2) :=
        Real.sqrt_le_sqrt (tame_aux hs ha hb has hbs).2
    _ = _ := Real.sqrt_sq h0

end Tame

/-! ### Norms of `Hˢ(𝕋ᵈ)` in terms of sequences -/

variable {d : Type*} [Fintype d] {s t : ℝ}

/-- `‖u‖_{Hˢ} = ‖û‖_s`. -/
theorem norm_eq_wnorm (u : TorusSobolev d s) : ‖u‖ = wnorm s (coeff u) := by
  rw [wnorm, ← norm_sq_eq, Real.sqrt_sq (norm_nonneg u)]

/-- The Wiener norm of `u` is the `ℓ¹` norm of `û`. -/
theorem wiener_eq_l1norm (u : TorusSobolev d s) : wiener u = l1norm (coeff u) := rfl

/-- `coeff (u + v)` equals `coeff u + coeff v`. -/
private theorem coeff_add_fun (u v : TorusSobolev d s) : coeff (u + v) = coeff u + coeff v :=
  funext fun k ↦ coeff_add u v k

/-- `coeff (c • u)` equals `c • coeff u`. -/
private theorem coeff_smul_fun (c : ℂ) (u : TorusSobolev d s) : coeff (c • u) = c • coeff u :=
  funext fun k ↦ coeff_smul c u k

/-- If `(Fintype.card d : ℝ) / 2 < s`, then the map `fun m ↦ ‖coeff u m * coeff v (k - m)‖` is
summable. -/
private theorem summable_shift_coeff (hs : (Fintype.card d : ℝ) / 2 < s) (u v : TorusSobolev d s)
    (k : d → ℤ) : Summable fun m ↦ ‖coeff u m * coeff v (k - m)‖ :=
  summable_norm_mul_shift (summable_norm_coeff hs u)
    (summable_sq_of_summable_norm (summable_norm_coeff hs v)) k

/-! ### The product in `Hˢ` -/

/-- The product `uv ∈ Hˢ(𝕋ᵈ)` (`s ≥ 0`) of two elements with summable coefficients:
`(uv)^(k) = Σₘ û(m) v̂(k − m)`. -/
def mul (hs : 0 ≤ s) (u v : TorusSobolev d s) (hu : Summable fun k ↦ ‖coeff u k‖)
    (hv : Summable fun k ↦ ‖coeff v k‖) : TorusSobolev d s :=
  ofCoeff (conv (coeff u) (coeff v))
    (summable_weighted_sq_conv hs hu hv (summable_norm_sq u) (summable_norm_sq v))

/-- The coefficients of `uv` are the convolution `û ⋆ v̂`. -/
@[simp] theorem coeff_mul (hs : 0 ≤ s) (u v : TorusSobolev d s)
    (hu : Summable fun k ↦ ‖coeff u k‖) (hv : Summable fun k ↦ ‖coeff v k‖) (k : d → ℤ) :
    coeff (mul hs u v hu hv) k = conv (coeff u) (coeff v) k :=
  coeff_ofCoeff _ _ k

/-- **Tame product estimate** in `Hˢ`: `‖uv‖_{Hˢ} ≤ 2ˢ (Σ|û| ‖v‖_{Hˢ} + ‖u‖_{Hˢ} Σ|v̂|)`. -/
theorem norm_mul_le_wiener (hs : 0 ≤ s) (u v : TorusSobolev d s)
    (hu : Summable fun k ↦ ‖coeff u k‖) (hv : Summable fun k ↦ ‖coeff v k‖) :
    ‖mul hs u v hu hv‖ ≤ 2 ^ s * (wiener u * ‖v‖ + ‖u‖ * wiener v) := by
  have hc : coeff (mul hs u v hu hv) = conv (coeff u) (coeff v) :=
    funext fun k ↦ coeff_mul hs u v hu hv k
  rw [norm_eq_wnorm, hc, norm_eq_wnorm u, norm_eq_wnorm v, wiener_eq_l1norm, wiener_eq_l1norm]
  exact wnorm_conv_le hs hu hv (summable_norm_sq u) (summable_norm_sq v)

/-- If `(Fintype.card d : ℝ) / 2 < s`, then the norm of `mul (nonneg_of_half_card_lt hs) u v
(summable_norm_coeff hs u) (summable_norm_coeff hs v)` is bounded above by `2 ^ s * 2 *
sobolevConst d s * ‖u‖ * ‖v‖`. -/
private theorem norm_mul_le_of_half_card_lt (hs : (Fintype.card d : ℝ) / 2 < s)
    (u v : TorusSobolev d s) :
    ‖mul (nonneg_of_half_card_lt hs) u v (summable_norm_coeff hs u) (summable_norm_coeff hs v)‖
      ≤ 2 ^ s * 2 * sobolevConst d s * ‖u‖ * ‖v‖ := by
  refine (norm_mul_le_wiener _ u v _ _).trans ?_
  have hu := wiener_le hs u
  have hv := wiener_le hs v
  calc 2 ^ s * (wiener u * ‖v‖ + ‖u‖ * wiener v)
      ≤ 2 ^ s * (sobolevConst d s * ‖u‖ * ‖v‖ + ‖u‖ * (sobolevConst d s * ‖v‖)) := by
        gcongr
    _ = 2 ^ s * 2 * sobolevConst d s * ‖u‖ * ‖v‖ := by ring

/-- For `s > d/2`, the product as a continuous bilinear map `Hˢ × Hˢ → Hˢ`. -/
def mulCLM (hs : (Fintype.card d : ℝ) / 2 < s) :
    TorusSobolev d s →L[ℂ] TorusSobolev d s →L[ℂ] TorusSobolev d s :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ mul (nonneg_of_half_card_lt hs) u v (summable_norm_coeff hs u)
            (summable_norm_coeff hs v)
          map_add' := fun v w ↦ by
            ext k
            rw [coeff_add, coeff_mul, coeff_mul, coeff_mul, coeff_add_fun]
            exact conv_add_right (summable_shift_coeff hs u v k) (summable_shift_coeff hs u w k)
          map_smul' := fun c v ↦ by
            ext k
            rw [coeff_smul, coeff_mul, coeff_mul, coeff_smul_fun, RingHom.id_apply]
            exact conv_smul_right c _ _ k }
      map_add' := fun u u' ↦ by
        ext v k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, coeff_add, coeff_mul]
        rw [coeff_add_fun]
        exact conv_add_left (summable_shift_coeff hs u v k) (summable_shift_coeff hs u' v k)
      map_smul' := fun c u ↦ by
        ext v k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, coeff_smul, coeff_mul,
          RingHom.id_apply]
        rw [coeff_smul_fun]
        exact conv_smul_left c _ _ k }
    (2 ^ s * 2 * sobolevConst d s) fun u v ↦ norm_mul_le_of_half_card_lt hs u v

/-- The coefficients of `mulCLM hs u v` are the convolution `û ⋆ v̂`. -/
@[simp] theorem coeff_mulCLM (hs : (Fintype.card d : ℝ) / 2 < s) (u v : TorusSobolev d s)
    (k : d → ℤ) : coeff (mulCLM hs u v) k = conv (coeff u) (coeff v) k :=
  coeff_mul (nonneg_of_half_card_lt hs) u v (summable_norm_coeff hs u) (summable_norm_coeff hs v) k

/-- **`Hˢ` is an algebra** for `s > d/2`:
`‖uv‖_{Hˢ} ≤ 2^{s+1} sobolevConst d s ‖u‖_{Hˢ} ‖v‖_{Hˢ}`. -/
theorem norm_mulCLM_apply_le (hs : (Fintype.card d : ℝ) / 2 < s) (u v : TorusSobolev d s) :
    ‖mulCLM hs u v‖ ≤ 2 ^ s * 2 * sobolevConst d s * ‖u‖ * ‖v‖ :=
  norm_mul_le_of_half_card_lt hs u v

/-- The product in `Hˢ` is commutative. -/
theorem mulCLM_comm (hs : (Fintype.card d : ℝ) / 2 < s) (u v : TorusSobolev d s) :
    mulCLM hs u v = mulCLM hs v u := by
  ext k
  rw [coeff_mulCLM, coeff_mulCLM, conv_comm (coeff u) (coeff v)]

/-- The product in `Hˢ` is the pointwise product of the continuous representatives. -/
theorem toC_mulCLM (hs : (Fintype.card d : ℝ) / 2 < s) (u v : TorusSobolev d s) :
    toC hs (mulCLM hs u v) = toC hs u * toC hs v := by
  ext x
  rw [mul_apply, toC_apply, toC_apply, toC_apply]
  simp only [coeff_mulCLM]
  have hF : ∀ (w : TorusSobolev d s), Summable fun m ↦ ‖coeff w m * mFourier m x‖ := fun w ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ by
        rw [norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        exact ((mFourier m).norm_coe_le_norm x).trans mFourier_norm.le)
      (summable_norm_coeff hs w)
  rw [tsum_mul_tsum_of_summable_norm (hF u) (hF v)]
  -- reindex `ℤᵈ × ℤᵈ` by `(k, m) ↦ (m, k − m)`
  let e : ((d → ℤ) × (d → ℤ)) ≃ ((d → ℤ) × (d → ℤ)) :=
    { toFun := fun p ↦ (p.2, p.1 - p.2)
      invFun := fun q ↦ (q.1 + q.2, q.1)
      left_inv := fun p ↦ by simp
      right_inv := fun q ↦ by simp }
  have hsum := e.summable_iff.2 (summable_mul_of_summable_norm (hF u) (hF v))
  rw [← e.tsum_eq]
  refine Eq.trans ?_ hsum.tsum_prod.symm
  refine tsum_congr fun k ↦ ?_
  rw [conv, ← tsum_mul_right]
  refine tsum_congr fun m ↦ ?_
  have he : mFourier k x = mFourier m x * mFourier (k - m) x := by
    rw [← mFourier_add, add_sub_cancel]
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk, he]
  ring

/-! ### Multiplication on `L² = H⁰` -/

/-- The map `fun k ↦ ‖coeff v k‖ ^ 2` is summable. -/
private theorem summable_sq_coeff_zero (v : TorusSobolev d 0) :
    Summable fun k ↦ ‖coeff v k‖ ^ 2 := by
  simpa only [mul_zero, Real.rpow_zero, one_mul] using summable_norm_sq v

/-- If the map `fun k ↦ ‖coeff u k‖` is summable, then the map `fun k ↦ bracket k ^ (2 * (0 :
ℝ)) * ‖conv (coeff u) (coeff v) k‖ ^ 2` is summable. -/
private theorem summable_conv_L2 (u : TorusSobolev d t) (hu : Summable fun k ↦ ‖coeff u k‖)
    (v : TorusSobolev d 0) :
    Summable fun k ↦ bracket k ^ (2 * (0 : ℝ)) * ‖conv (coeff u) (coeff v) k‖ ^ 2 := by
  simpa only [mul_zero, Real.rpow_zero, one_mul] using
    summable_sq_conv hu (summable_sq_coeff_zero v)

/-- Assume the map `fun k ↦ ‖coeff u k‖` is summable and the map `fun k ↦ bracket k ^ (2 * (0 :
ℝ)) * ‖conv (coeff u) (coeff v) k‖ ^ 2` is summable. Then the norm of `(ofCoeff (conv (coeff u)
(coeff v)) hc : TorusSobolev d 0)` is bounded above by `wiener u * ‖v‖`. -/
private theorem norm_ofCoeff_conv_le (u : TorusSobolev d t) (hu : Summable fun k ↦ ‖coeff u k‖)
    (v : TorusSobolev d 0)
    (hc : Summable fun k ↦ bracket k ^ (2 * (0 : ℝ)) * ‖conv (coeff u) (coeff v) k‖ ^ 2) :
    ‖(ofCoeff (conv (coeff u) (coeff v)) hc : TorusSobolev d 0)‖ ≤ wiener u * ‖v‖ := by
  have hc' : coeff (ofCoeff (conv (coeff u) (coeff v)) hc) = conv (coeff u) (coeff v) :=
    funext fun k ↦ coeff_ofCoeff _ hc k
  rw [norm_eq_wnorm, hc', norm_eq_wnorm v, wiener_eq_l1norm, wnorm, wnorm]
  simp only [mul_zero, Real.rpow_zero, one_mul]
  calc Real.sqrt (∑' k, ‖conv (coeff u) (coeff v) k‖ ^ 2)
      ≤ Real.sqrt (l1norm (coeff u) ^ 2 * ∑' k, ‖coeff v k‖ ^ 2) :=
        Real.sqrt_le_sqrt (tsum_sq_conv_le hu (summable_sq_coeff_zero v))
    _ = l1norm (coeff u) * Real.sqrt (∑' k, ‖coeff v k‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (l1norm_nonneg _)]

/-- Multiplication by `u` (any `u ∈ Hᵗ` with summable coefficients) on `H⁰ = L²`. -/
def mulL2 (u : TorusSobolev d t) (hu : Summable fun k ↦ ‖coeff u k‖) :
    TorusSobolev d 0 →L[ℂ] TorusSobolev d 0 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ofCoeff (conv (coeff u) (coeff v)) (summable_conv_L2 u hu v)
      map_add' := fun v w ↦ by
        ext k
        rw [coeff_add, coeff_ofCoeff, coeff_ofCoeff, coeff_ofCoeff, coeff_add_fun]
        exact conv_add_right (summable_norm_mul_shift hu (summable_sq_coeff_zero v) k)
          (summable_norm_mul_shift hu (summable_sq_coeff_zero w) k)
      map_smul' := fun c v ↦ by
        ext k
        rw [coeff_smul, coeff_ofCoeff, coeff_ofCoeff, coeff_smul_fun, RingHom.id_apply]
        exact conv_smul_right c _ _ k }
    (wiener u) fun v ↦ norm_ofCoeff_conv_le u hu v (summable_conv_L2 u hu v)

/-- The coefficients of `mulL2 u hu v` are the convolution `û ⋆ v̂`. -/
@[simp] theorem coeff_mulL2 (u : TorusSobolev d t) (hu : Summable fun k ↦ ‖coeff u k‖)
    (v : TorusSobolev d 0) (k : d → ℤ) :
    coeff (mulL2 u hu v) k = conv (coeff u) (coeff v) k :=
  coeff_ofCoeff _ (summable_conv_L2 u hu v) k

/-- `‖uv‖_{L²} ≤ Σ|û| ‖v‖_{L²}`. -/
theorem norm_mulL2_apply_le (u : TorusSobolev d t) (hu : Summable fun k ↦ ‖coeff u k‖)
    (v : TorusSobolev d 0) : ‖mulL2 u hu v‖ ≤ wiener u * ‖v‖ :=
  norm_ofCoeff_conv_le u hu v (summable_conv_L2 u hu v)

end TorusSobolev

end PDEResLib

/-! ### Finite frequency products -/

namespace PDEResLib

section FrequencyProduct

open scoped TorusSobolev InnerProductSpace

variable {d : Type*} [Fintype d]

local notation "Λ" => (d → ℤ)
local notation "b" => TorusSobolev.bracket (d := d)

/-- A product of two negative powers of brackets is bounded by the sum of the powers with the total
exponent. -/
private theorem inv_power_mul_le_add {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (n m : Λ) :
    b n ^ (-2 * r) * b m ^ (-2 * t) ≤
      b n ^ (-2 * (r + t)) + b m ^ (-2 * (r + t)) := by
  have hn := TorusSobolev.bracket_pos n
  have hm := TorusSobolev.bracket_pos m
  by_cases h : b n ≤ b m
  · calc
      _ ≤ b n ^ (-2 * r) * b n ^ (-2 * t) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hn h (by linarith)) (Real.rpow_nonneg hn.le _)
      _ = b n ^ (-2 * (r + t)) := by rw [← Real.rpow_add hn]; congr 1; ring
      _ ≤ _ := le_add_of_nonneg_right (Real.rpow_nonneg hm.le _)
  · calc
      _ ≤ b m ^ (-2 * r) * b m ^ (-2 * t) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hm (le_of_not_ge h) (by linarith)) (Real.rpow_nonneg hm.le _)
      _ = b m ^ (-2 * (r + t)) := by rw [← Real.rpow_add hm]; congr 1; ring
      _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg hn.le _)

/-- For `r + t > d/2`, the sum of the two weights over all pairs `n + m = k` is bounded uniformly in
`k`. -/
private theorem sum_pair_fiber_inv_power_le {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hst : (Fintype.card d : ℝ) / 2 < r + t) (S : Finset (Λ × Λ)) (k : Λ) :
    (∑ nm ∈ S with nm.1 + nm.2 = k, b nm.1 ^ (-2 * r) * b nm.2 ^ (-2 * t)) ≤
      2 * ∑' n : Λ, b n ^ (-2 * (r + t)) := by
  classical
  let T := S.filter fun nm ↦ nm.1 + nm.2 = k
  let u (n : Λ) := b n ^ (-2 * (r + t))
  have hu (n : Λ) : 0 ≤ u n := Real.rpow_nonneg (TorusSobolev.bracket_pos n).le _
  have hsum : Summable u := by
    simpa only [u, neg_mul] using
      (TorusSobolev.summable_rpow_bracket_neg (d := d) (r := 2 * (r + t)) (by linarith))
  have injectFirst : Set.InjOn Prod.fst (T : Set (Λ × Λ)) := by
    rintro ⟨n, m⟩ hp ⟨n', m'⟩ hq hn
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    change n = n' at hn
    subst n'
    exact Prod.ext rfl (add_left_cancel (hp'.trans hq'.symm))
  have injectSecond : Set.InjOn Prod.snd (T : Set (Λ × Λ)) := by
    rintro ⟨n, m⟩ hp ⟨n', m'⟩ hq hm
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    change m = m' at hm
    subst m'
    exact Prod.ext (add_right_cancel (hp'.trans hq'.symm)) rfl
  change ∑ nm ∈ T, b nm.1 ^ (-2 * r) * b nm.2 ^ (-2 * t) ≤ _
  calc
    _ ≤ ∑ nm ∈ T, (u nm.1 + u nm.2) :=
      Finset.sum_le_sum fun nm _ ↦ inv_power_mul_le_add hr ht nm.1 nm.2
    _ = (∑ n ∈ T.image Prod.fst, u n) + ∑ m ∈ T.image Prod.snd, u m := by
      rw [Finset.sum_add_distrib, Finset.sum_image injectFirst, Finset.sum_image injectSecond]
    _ ≤ (∑' n, u n) + ∑' n, u n := add_le_add
      (hsum.sum_le_tsum _ fun n _ ↦ hu n) (hsum.sum_le_tsum _ fun n _ ↦ hu n)
    _ = _ := by rw [two_mul]

/-- The finite Fourier pairing bound for two spatial regularities whose sum
exceeds half the spatial dimension. The third factor is in L². -/
theorem exists_finset_sum_frequency_product_le {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hst : (Fintype.card d : ℝ) / 2 < r + t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (S T U : Finset Λ) (A B C : Λ → ℝ),
      (∀ n, 0 ≤ A n) → (∀ n, 0 ≤ B n) → (∀ n, 0 ≤ C n) →
      (∑ n ∈ S, ∑ m ∈ T with n + m ∈ U, A n * B m * C (n + m)) ≤
        D * Real.sqrt (∑ n ∈ S, b n ^ (2 * r) * A n ^ 2) *
          Real.sqrt (∑ m ∈ T, b m ^ (2 * t) * B m ^ 2) *
          Real.sqrt (∑ k ∈ U, C k ^ 2) := by
  classical
  let W : ℝ := 2 * ∑' n : Λ, b n ^ (-2 * (r + t))
  have hW : 0 ≤ W := mul_nonneg (by norm_num) (tsum_nonneg fun n ↦
    Real.rpow_nonneg (TorusSobolev.bracket_pos n).le _)
  refine ⟨Real.sqrt W, Real.sqrt_nonneg _, fun S T U A B C hA hB hC ↦ ?_⟩
  let addIndex (nm : Λ × Λ) := nm.1 + nm.2
  let R := (S ×ˢ T).filter fun nm ↦ addIndex nm ∈ U
  let X (nm : Λ × Λ) := (b nm.1 ^ r * A nm.1) * (b nm.2 ^ t * B nm.2)
  let Y (nm : Λ × Λ) := (b nm.1 ^ (-r) * b nm.2 ^ (-t)) * C (addIndex nm)
  have hx (nm : Λ × Λ) : X nm * Y nm = A nm.1 * B nm.2 * C (addIndex nm) := by
    have h (n : Λ) (z : ℝ) : b n ^ z * b n ^ (-z) = 1 := by
      rw [← Real.rpow_add (TorusSobolev.bracket_pos n), add_neg_cancel, Real.rpow_zero]
    dsimp only [X, Y]
    calc
      _ = (b nm.1 ^ r * b nm.1 ^ (-r)) * (b nm.2 ^ t * b nm.2 ^ (-t)) *
          (A nm.1 * B nm.2 * C (addIndex nm)) := by ring
      _ = _ := by simp only [h, one_mul]
  have hpow (n : Λ) (z : ℝ) : (b n ^ z) ^ (2 : ℕ) = b n ^ (2 * z) := by
    rw [← Real.rpow_natCast (b n ^ z) 2, ← Real.rpow_mul (TorusSobolev.bracket_pos n).le]
    congr 1
    push_cast
    ring
  have hX :
      (∑ nm ∈ R, X nm ^ 2) ≤ (∑ n ∈ S, b n ^ (2 * r) * A n ^ 2) *
        ∑ m ∈ T, b m ^ (2 * t) * B m ^ 2 := calc
    _ ≤ ∑ nm ∈ S ×ˢ T, X nm ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    _ = _ := by
      simp only [X, mul_pow, hpow, Finset.sum_product]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hY : (∑ nm ∈ R, Y nm ^ 2) ≤ W * ∑ k ∈ U, C k ^ 2 := by
    have hR : ∀ nm ∈ R, addIndex nm ∈ U := fun _ hn ↦ (Finset.mem_filter.mp hn).2
    rw [← Finset.sum_fiberwise_of_maps_to hR (fun nm ↦ Y nm ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have he :
        (∑ nm ∈ R with addIndex nm = k, Y nm ^ 2) =
          (∑ nm ∈ R with addIndex nm = k, b nm.1 ^ (-2 * r) * b nm.2 ^ (-2 * t)) *
            C k ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun nm hn ↦ ?_
      simp only [Y, mul_pow, hpow, (Finset.mem_filter.mp hn).2]
      simp only [mul_neg, neg_mul]
    rw [he]
    exact mul_le_mul_of_nonneg_right (sum_pair_fiber_inv_power_le hr ht hst R k) (sq_nonneg _)
  have hnon : 0 ≤ ∑ nm ∈ R, X nm * Y nm := Finset.sum_nonneg fun nm _ ↦ by
    rw [hx]
    exact mul_nonneg (mul_nonneg (hA _) (hB _)) (hC _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq R X Y
  have h := hc.trans (mul_le_mul hX hY (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ((Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hX))
  have h' := (Real.le_sqrt hnon ((sq_nonneg _).trans h)).mpr h
  have hsum :
      (∑ nm ∈ R, X nm * Y nm) =
        ∑ n ∈ S, ∑ m ∈ T with n + m ∈ U, A n * B m * C (n + m) := by
    simp only [R, hx, Finset.sum_filter, Finset.sum_product, addIndex]
  rw [hsum, Real.sqrt_mul
    (show 0 ≤ (∑ n ∈ S, b n ^ (2 * r) * A n ^ 2) * (∑ m ∈ T, b m ^ (2 * t) * B m ^ 2)
      from (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hX),
    Real.sqrt_mul (Finset.sum_nonneg fun n _ ↦
      mul_nonneg (Real.rpow_nonneg (TorusSobolev.bracket_pos n).le _) (sq_nonneg _)),
    Real.sqrt_mul hW] at h'
  exact h'.trans_eq (by ring)

/-- The integral of `e_n e_m e_{-k}` over the torus is `1` if `n + m = k` and `0` otherwise. -/
private theorem integral_mFourier_triple (n m k : Λ) [DecidableEq Λ] :
    (∫ x : UnitAddTorus d, UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x *
      UnitAddTorus.mFourier (-k) x) = if n + m = k then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := d))) k (n + m)
  rw [L2.inner_def] at h
  have he :
      (if k = n + m then (1 : ℂ) else 0) = if n + m = k then 1 else 0 := by
    by_cases h : k = n + m
    · simp only [ite_eq_left h, ite_eq_left h.symm]
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
  refine (integral_congr_ae ?_).trans (h.trans he)
  filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 k,
    UnitAddTorus.coeFn_mFourierLp 2 (n + m)] with x hx hy
  rw [RCLike.inner_apply, hx, hy, ← UnitAddTorus.mFourier_neg, UnitAddTorus.mFourier_add]

/-- Integrating three finite Fourier expansions pairs the test frequency
with the sum of the two input frequencies. -/
theorem integral_finset_sum_mFourier_triple (S T U : Finset Λ) (F : Λ → Λ → Λ → ℂ) :
    (∫ x : UnitAddTorus d, ∑ n ∈ S, ∑ m ∈ T, ∑ k ∈ U,
      (UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x *
        UnitAddTorus.mFourier (-k) x) * F n m k) =
      ∑ n ∈ S, ∑ m ∈ T with n + m ∈ U, F n m (n + m) := by
  classical
  let f (n m k : Λ) (x : UnitAddTorus d) :=
    (UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x *
      UnitAddTorus.mFourier (-k) x) * F n m k
  have hi (n m k : Λ) : Integrable (f n m k) :=
    (((UnitAddTorus.mFourier n).continuous.mul (UnitAddTorus.mFourier m).continuous).mul
      (UnitAddTorus.mFourier (-k)).continuous |>.mul continuous_const)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf (n m : Λ) :
      (∫ x : UnitAddTorus d, ∑ k ∈ U, f n m k x) =
        if n + m ∈ U then F n m (n + m) else 0 := by
    rw [integral_finsetSum _ fun k _ ↦ hi n m k]
    simp only [f, integral_mul_const, integral_mFourier_triple, ite_mul, one_mul, zero_mul]
    exact Finset.sum_ite_eq U (n + m) (F n m)
  change (∫ x : UnitAddTorus d, ∑ n ∈ S, ∑ m ∈ T, ∑ k ∈ U, f n m k x) = _
  rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦
    integrable_finsetSum _ fun k _ ↦ hi n m k]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun k _ ↦ hi n m k]
  simp only [hf, Finset.sum_filter]

/-- The integrated finite Fourier pairing bound: the integral over the torus of a product of
three finite Fourier expansions is bounded by `Hʳ × Hᵗ × L²` norms when `r + t > d/2`. -/
theorem exists_norm_integral_finset_sum_mFourier_triple_le {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hst : (Fintype.card d : ℝ) / 2 < r + t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (S T U : Finset Λ) (A B C : Λ → ℝ) (F : Λ → Λ → Λ → ℂ),
      (∀ n, 0 ≤ A n) → (∀ n, 0 ≤ B n) → (∀ n, 0 ≤ C n) →
      (∀ n m k, ‖F n m k‖ ≤ A n * B m * C k) →
      ‖∫ x : UnitAddTorus d, ∑ n ∈ S, ∑ m ∈ T, ∑ k ∈ U,
        (UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x *
          UnitAddTorus.mFourier (-k) x) * F n m k‖ ≤
        D * Real.sqrt (∑ n ∈ S, b n ^ (2 * r) * A n ^ 2) *
          Real.sqrt (∑ m ∈ T, b m ^ (2 * t) * B m ^ 2) *
          Real.sqrt (∑ k ∈ U, C k ^ 2) := by
  classical
  obtain ⟨D, hD, hbound⟩ := exists_finset_sum_frequency_product_le (d := d) hr ht hst
  refine ⟨D, hD, fun S T U A B C F hA hB hC hF ↦ ?_⟩
  rw [integral_finset_sum_mFourier_triple]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans
    (hbound S T U A B C hA hB hC))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ hF n m (n + m))

end FrequencyProduct

end PDEResLib
