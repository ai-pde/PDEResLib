import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.Product

/-!
# Commutator estimates for `Λˢ` on the torus

For functions `f, g` on `𝕋ᵈ`, the commutator `[Λˢ, f] g = Λˢ(fg) − f Λˢg` (with `Λˢ` the Bessel
potential `TorusSobolev.bessel s`, symbol `⟨k⟩ˢ`) has Fourier coefficients

  `commCoeff s f̂ ĝ (k) = Σₘ (⟨k⟩ˢ − ⟨m⟩ˢ) f̂(k − m) ĝ(m)`.

By `abs_rpow_bracket_sub_le`, `|⟨k⟩ˢ − ⟨m⟩ˢ| ≲ ⟨k − m⟩ˢ + ⟨k − m⟩ ⟨m⟩^{s−1}`: the commutator costs
one derivative less than the product, which is what makes energy estimates close.

## Main definitions

* `TorusSobolev.commCoeff s a b`: the coefficients of `[Λˢ, a] b`, for sequences `a, b` on `ℤᵈ`;
* `TorusSobolev.besselCommutator hs f g : H⁰` — for `s > d/2 + 1`, `f ∈ Hˢ`, `g ∈ H^{s−1}`, the
  commutator `[Λˢ, f] g ∈ L² = H⁰`.

## Main statements

* `sqrt_tsum_sq_commCoeff_le` — for sequences and `s ≥ 1`:
  `‖commCoeff s a b‖_{ℓ²} ≤ s 2ˢ (‖a‖_s ‖b‖_{ℓ¹} + ‖⟨·⟩a‖_{ℓ¹} ‖b‖_{s−1})`;
* `norm_besselCommutator_le` — the commutator estimate
  `‖[Λˢ, f] g‖_{L²} ≤ 2^{s+1} s · sobolevConst d (s−1) ‖f‖_{Hˢ} ‖g‖_{H^{s−1}}`;
* `coeff_besselCommutator_eq` — for `g ∈ Hˢ` the commutator is `Λˢ(fg) − f Λˢg`, on coefficients.
-/

noncomputable section

namespace PDEResLib

namespace TorusSobolev

variable {d : Type*} [Fintype d]

/-- The coefficients of the commutator `[Λˢ, a] b`: `k ↦ Σₘ (⟨k⟩ˢ − ⟨m⟩ˢ) a(k − m) b(m)`. -/
def commCoeff (s : ℝ) (a b : (d → ℤ) → ℂ) (k : d → ℤ) : ℂ :=
  ∑' m, ((bracket k ^ s - bracket m ^ s : ℝ) : ℂ) * a (k - m) * b m

/-! ### The estimate for sequences -/

section Sequences

omit [Fintype d] in
/-- Young's inequality for nonnegative real sequences, from `summable_sq_conv`/`tsum_sq_conv_le`. -/
private theorem sqrt_tsum_sq_conv_le_of_nonneg {x y : (d → ℤ) → ℝ} (hx0 : ∀ k, 0 ≤ x k) (hy0 : ∀ k, 0 ≤ y k)
    (hx : Summable x) (hy : Summable fun k => y k ^ 2) :
    (∀ k, Summable fun m => x m * y (k - m)) ∧
      (Summable fun k => (∑' m, x m * y (k - m)) ^ 2) ∧
      Real.sqrt (∑' k, (∑' m, x m * y (k - m)) ^ 2)
        ≤ (∑' k, x k) * Real.sqrt (∑' k, y k ^ 2) := by
  set a : (d → ℤ) → ℂ := fun k => (x k : ℂ)
  set b : (d → ℤ) → ℂ := fun k => (y k : ℂ)
  have hna : ∀ k, ‖a k‖ = x k := fun k => by
    simp [a, Complex.norm_real, Real.norm_of_nonneg (hx0 k)]
  have hnb : ∀ k, ‖b k‖ = y k := fun k => by
    simp [b, Complex.norm_real, Real.norm_of_nonneg (hy0 k)]
  have ha : Summable fun k => ‖a k‖ := by simpa [hna] using hx
  have hb : Summable fun k => ‖b k‖ ^ 2 := by simpa [hnb] using hy
  have hconv : ∀ k, ‖conv a b k‖ = ∑' m, x m * y (k - m) := fun k => by
    have : conv a b k = ((∑' m, x m * y (k - m) : ℝ) : ℂ) := by
      rw [conv, Complex.ofReal_tsum]
      simp [a, b]
    rw [this, Complex.norm_real, Real.norm_of_nonneg
      (tsum_nonneg fun m => mul_nonneg (hx0 m) (hy0 _))]
  refine ⟨fun k => ?_, ?_, ?_⟩
  · have := summable_norm_mul_shift ha hb k
    simpa [norm_mul, hna, hnb] using this
  · simpa [hconv] using summable_sq_conv ha hb
  · have h := tsum_sq_conv_le ha hb
    simp only [hconv, hnb, l1norm, hna] at h
    calc Real.sqrt (∑' k, (∑' m, x m * y (k - m)) ^ 2)
        ≤ Real.sqrt ((∑' k, x k) ^ 2 * ∑' k, y k ^ 2) := Real.sqrt_le_sqrt h
      _ = (∑' k, x k) * Real.sqrt (∑' k, y k ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (tsum_nonneg hx0)]

variable {s : ℝ} {a b : (d → ℤ) → ℂ}

/-- The pointwise bound on the terms of `commCoeff`. -/
private theorem norm_commTerm_le (hs : 1 ≤ s) (k m : d → ℤ) :
    ‖((bracket k ^ s - bracket m ^ s : ℝ) : ℂ) * a (k - m) * b m‖
      ≤ s * 2 ^ s * (‖b m‖ * (bracket (k - m) ^ s * ‖a (k - m)‖)
        + (bracket (k - m) * ‖a (k - m)‖) * (bracket m ^ (s - 1) * ‖b m‖)) := by
  have h := abs_rpow_bracket_sub_le k m hs
  have hkm : bracket (k - m) * bracket (k - m) ^ (s - 1) = bracket (k - m) ^ s := by
    rw [Real.rpow_sub_one (bracket_pos _).ne', mul_div_cancel₀ _ (bracket_pos _).ne']
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |bracket k ^ s - bracket m ^ s| * ‖a (k - m)‖ * ‖b m‖
      ≤ (s * 2 ^ s * bracket (k - m) * (bracket (k - m) ^ (s - 1) + bracket m ^ (s - 1)))
          * ‖a (k - m)‖ * ‖b m‖ := by gcongr
    _ = s * 2 ^ s * (‖b m‖ * ((bracket (k - m) * bracket (k - m) ^ (s - 1)) * ‖a (k - m)‖)
        + (bracket (k - m) * ‖a (k - m)‖) * (bracket m ^ (s - 1) * ‖b m‖)) := by ring
    _ = _ := by rw [hkm]

/-- The main sequence estimate, in the form: summability and the `ℓ²` bound. -/
private theorem commCoeff_main (hs : 1 ≤ s) (ha : Summable fun k => bracket k * ‖a k‖)
    (has : Summable fun k => bracket k ^ (2 * s) * ‖a k‖ ^ 2) (hb : Summable fun k => ‖b k‖)
    (hbs : Summable fun k => bracket k ^ (2 * (s - 1)) * ‖b k‖ ^ 2) :
    (Summable fun k => ‖commCoeff s a b k‖ ^ 2) ∧
    Real.sqrt (∑' k, ‖commCoeff s a b k‖ ^ 2)
      ≤ s * 2 ^ s * (wnorm s a * l1norm b + (∑' k, bracket k * ‖a k‖) * wnorm (s - 1) b) := by
  set P : (d → ℤ) → ℝ := fun j => bracket j ^ s * ‖a j‖ with hP
  set Q : (d → ℤ) → ℝ := fun m => ‖b m‖ with hQ
  set R : (d → ℤ) → ℝ := fun j => bracket j * ‖a j‖ with hR
  set T : (d → ℤ) → ℝ := fun m => bracket m ^ (s - 1) * ‖b m‖ with hT
  have hP0 : ∀ j, 0 ≤ P j := fun j => mul_nonneg (rpow_bracket_pos j s).le (norm_nonneg _)
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => norm_nonneg _
  have hR0 : ∀ j, 0 ≤ R j := fun j => mul_nonneg (bracket_pos j).le (norm_nonneg _)
  have hT0 : ∀ j, 0 ≤ T j := fun j => mul_nonneg (rpow_bracket_pos j _).le (norm_nonneg _)
  have hP2 : ∀ j, P j ^ 2 = bracket j ^ (2 * s) * ‖a j‖ ^ 2 := fun j => by
    rw [hP, mul_pow, rpow_bracket_sq]
  have hT2 : ∀ j, T j ^ 2 = bracket j ^ (2 * (s - 1)) * ‖b j‖ ^ 2 := fun j => by
    rw [hT, mul_pow, rpow_bracket_sq]
  have hPs : Summable fun j => P j ^ 2 := by simpa only [hP2] using has
  have hTs : Summable fun j => T j ^ 2 := by simpa only [hT2] using hbs
  obtain ⟨hF1, hF2, hF3⟩ := sqrt_tsum_sq_conv_le_of_nonneg hQ0 hP0 hb hPs
  obtain ⟨hG1, hG2, hG3⟩ := sqrt_tsum_sq_conv_le_of_nonneg hR0 hT0 ha hTs
  set F : (d → ℤ) → ℝ := fun k => ∑' m, Q m * P (k - m) with hF
  set G : (d → ℤ) → ℝ := fun k => ∑' m, R m * T (k - m) with hG
  have hF0 : ∀ k, 0 ≤ F k := fun k => tsum_nonneg fun m => mul_nonneg (hQ0 m) (hP0 _)
  have hG0 : ∀ k, 0 ≤ G k := fun k => tsum_nonneg fun m => mul_nonneg (hR0 m) (hT0 _)
  -- the substituted second sum
  have hG1' : ∀ k, Summable fun m => R (k - m) * T m := fun k => by
    have := (Equiv.subLeft k).summable_iff.2 (hG1 k)
    simpa [Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel] using this
  have hGeq : ∀ k, ∑' m, R (k - m) * T m = G k := fun k => by
    rw [hG, ← (Equiv.subLeft k).tsum_eq]
    simp [Equiv.subLeft_apply, sub_sub_cancel]
  have hC : 0 ≤ s * 2 ^ s := by positivity
  have hpt : ∀ k, ‖commCoeff s a b k‖ ≤ s * 2 ^ s * (F k + G k) := fun k => by
    have hbd : Summable fun m => s * 2 ^ s * (Q m * P (k - m) + R (k - m) * T m) :=
      ((hF1 k).add (hG1' k)).mul_left _
    have hterm := fun m => norm_commTerm_le (a := a) (b := b) hs k m
    have hsum :
        Summable fun m => ‖((bracket k ^ s - bracket m ^ s : ℝ) : ℂ) * a (k - m) * b m‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hbd
    calc ‖commCoeff s a b k‖
        ≤ ∑' m, ‖((bracket k ^ s - bracket m ^ s : ℝ) : ℂ) * a (k - m) * b m‖ :=
          norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' m, s * 2 ^ s * (Q m * P (k - m) + R (k - m) * T m) :=
          hsum.tsum_le_tsum hterm hbd
      _ = s * 2 ^ s * (F k + G k) := by
          rw [tsum_mul_left, (hF1 k).tsum_add (hG1' k), hGeq]
  -- Minkowski in `ℓ²` (`Real.Lp_add_le_tsum_of_nonneg` with `p = 2`)
  have hmink := Real.Lp_add_le_tsum_of_nonneg (p := 2) (by norm_num) hF0 hG0
    (by simpa [Real.rpow_two] using hF2) (by simpa [Real.rpow_two] using hG2)
  simp only [Real.rpow_two] at hmink
  have hFG1 : Summable fun k => (F k + G k) ^ 2 := hmink.1
  have hFG2 : Real.sqrt (∑' k, (F k + G k) ^ 2)
      ≤ Real.sqrt (∑' k, F k ^ 2) + Real.sqrt (∑' k, G k ^ 2) := by
    simpa [Real.sqrt_eq_rpow, one_div] using hmink.2
  have hpt2 : ∀ k, ‖commCoeff s a b k‖ ^ 2 ≤ (s * 2 ^ s) ^ 2 * (F k + G k) ^ 2 := fun k => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt k) 2
  have hsum2 : Summable fun k => ‖commCoeff s a b k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt2 (hFG1.mul_left _)
  refine ⟨hsum2, ?_⟩
  have hwa : Real.sqrt (∑' k, P k ^ 2) = wnorm s a := by simp only [hP2, wnorm]
  have hwb : Real.sqrt (∑' k, T k ^ 2) = wnorm (s - 1) b := by simp only [hT2, wnorm]
  rw [hwa] at hF3
  rw [hwb] at hG3
  calc Real.sqrt (∑' k, ‖commCoeff s a b k‖ ^ 2)
      ≤ Real.sqrt (∑' k, (s * 2 ^ s) ^ 2 * (F k + G k) ^ 2) :=
        Real.sqrt_le_sqrt (hsum2.tsum_le_tsum hpt2 (hFG1.mul_left _))
    _ = s * 2 ^ s * Real.sqrt (∑' k, (F k + G k) ^ 2) := by
        rw [tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]
    _ ≤ s * 2 ^ s * (Real.sqrt (∑' k, F k ^ 2) + Real.sqrt (∑' k, G k ^ 2)) := by gcongr
    _ ≤ s * 2 ^ s * (wnorm s a * l1norm b + (∑' k, bracket k * ‖a k‖) * wnorm (s - 1) b) := by
        have hF3' : Real.sqrt (∑' k, F k ^ 2) ≤ wnorm s a * l1norm b := by
          rw [mul_comm]; exact hF3
        gcongr

/-- The commutator coefficients are square-summable (`s ≥ 1`). -/
theorem summable_sq_commCoeff (hs : 1 ≤ s) (ha : Summable fun k => bracket k * ‖a k‖)
    (has : Summable fun k => bracket k ^ (2 * s) * ‖a k‖ ^ 2) (hb : Summable fun k => ‖b k‖)
    (hbs : Summable fun k => bracket k ^ (2 * (s - 1)) * ‖b k‖ ^ 2) :
    Summable fun k => ‖commCoeff s a b k‖ ^ 2 :=
  (commCoeff_main hs ha has hb hbs).1

/-- **Commutator estimate** for sequences, `s ≥ 1`:
`‖commCoeff s a b‖_{ℓ²} ≤ s 2ˢ (‖a‖_s ‖b‖_{ℓ¹} + ‖⟨·⟩a‖_{ℓ¹} ‖b‖_{s−1})`. -/
theorem sqrt_tsum_sq_commCoeff_le (hs : 1 ≤ s) (ha : Summable fun k => bracket k * ‖a k‖)
    (has : Summable fun k => bracket k ^ (2 * s) * ‖a k‖ ^ 2) (hb : Summable fun k => ‖b k‖)
    (hbs : Summable fun k => bracket k ^ (2 * (s - 1)) * ‖b k‖ ^ 2) :
    Real.sqrt (∑' k, ‖commCoeff s a b k‖ ^ 2)
      ≤ s * 2 ^ s * (wnorm s a * l1norm b + (∑' k, bracket k * ‖a k‖) * wnorm (s - 1) b) :=
  (commCoeff_main hs ha has hb hbs).2

end Sequences

/-! ### The commutator `[Λˢ, f] g` in `L²` -/

variable {s : ℝ}

/-- The norm of `coeff (bessel 1 f) k` equals `bracket k * ‖coeff f k‖`. -/
private theorem norm_coeff_bessel_one (f : TorusSobolev d s) (k : d → ℤ) :
    ‖coeff (bessel 1 f) k‖ = bracket k * ‖coeff f k‖ := by
  rw [coeff_bessel, norm_mul, Complex.norm_real, Real.rpow_one,
    Real.norm_of_nonneg (bracket_pos k).le]

/-- If `(Fintype.card d : ℝ) / 2 < s - 1`, then the map `fun k => bracket k * ‖coeff f k‖` is
summable. -/
private theorem summable_bracket_mul_norm_coeff (hs : (Fintype.card d : ℝ) / 2 < s - 1)
    (f : TorusSobolev d s) : Summable fun k => bracket k * ‖coeff f k‖ := by
  simpa only [norm_coeff_bessel_one] using summable_norm_coeff hs (bessel 1 f)

/-- `(∑' k, bracket k * ‖coeff f k‖)` equals `wiener (bessel 1 f)`. -/
private theorem tsum_bracket_mul_norm_coeff (f : TorusSobolev d s) :
    (∑' k, bracket k * ‖coeff f k‖) = wiener (bessel 1 f) := by
  simp only [wiener, norm_coeff_bessel_one]

/-- If `(Fintype.card d : ℝ) / 2 + 1 < s`, then `1` is bounded above by `s`. -/
private theorem one_le_of_half_card_add_one_lt (hs : (Fintype.card d : ℝ) / 2 + 1 < s) :
    1 ≤ s := by
  have : (0 : ℝ) ≤ (Fintype.card d : ℝ) / 2 := by positivity
  linarith

/-- For `s > d/2 + 1`, `f ∈ Hˢ` and `g ∈ H^{s−1}`, the commutator coefficients
`commCoeff s f̂ ĝ` are square-summable (with the weight `⟨k⟩^{2·0}` of `H⁰`). -/
theorem summable_sq_commCoeff_coeff (hs : (Fintype.card d : ℝ) / 2 + 1 < s)
    (f : TorusSobolev d s) (g : TorusSobolev d (s - 1)) :
    Summable fun k => bracket k ^ (2 * (0 : ℝ)) * ‖commCoeff s (coeff f) (coeff g) k‖ ^ 2 := by
  have hs1 : (Fintype.card d : ℝ) / 2 < s - 1 := by linarith
  simp only [mul_zero, Real.rpow_zero, one_mul]
  exact summable_sq_commCoeff (one_le_of_half_card_add_one_lt hs)
    (summable_bracket_mul_norm_coeff hs1 f) (summable_norm_sq f) (summable_norm_coeff hs1 g)
    (summable_norm_sq g)

/-- The commutator `[Λˢ, f] g ∈ L² = H⁰` for `f ∈ Hˢ`, `g ∈ H^{s−1}`, `s > d/2 + 1`. -/
def besselCommutator (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (f : TorusSobolev d s)
    (g : TorusSobolev d (s - 1)) : TorusSobolev d 0 :=
  ofCoeff (commCoeff s (coeff f) (coeff g)) (summable_sq_commCoeff_coeff hs f g)

/-- The coefficients of `[Λˢ, f] g` are `commCoeff s f̂ ĝ`. -/
@[simp] theorem coeff_besselCommutator (hs : (Fintype.card d : ℝ) / 2 + 1 < s)
    (f : TorusSobolev d s)
    (g : TorusSobolev d (s - 1)) (k : d → ℤ) :
    coeff (besselCommutator hs f g) k = commCoeff s (coeff f) (coeff g) k :=
  coeff_ofCoeff _ _ k

/-- **Commutator estimate** on `𝕋ᵈ` (Kato–Ponce type):
`‖[Λˢ, f] g‖_{L²} ≤ 2^{s+1} s · sobolevConst d (s−1) ‖f‖_{Hˢ} ‖g‖_{H^{s−1}}`. -/
theorem norm_besselCommutator_le (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (f : TorusSobolev d s)
    (g : TorusSobolev d (s - 1)) :
    ‖besselCommutator hs f g‖ ≤ s * 2 ^ s * 2 * sobolevConst d (s - 1) * ‖f‖ * ‖g‖ := by
  have hs1 : (Fintype.card d : ℝ) / 2 < s - 1 := by linarith
  have hnorm :
      ‖besselCommutator hs f g‖ = Real.sqrt (∑' k, ‖commCoeff s (coeff f) (coeff g) k‖ ^ 2) := by
    rw [norm_eq_wnorm, wnorm]
    simp only [mul_zero, Real.rpow_zero, one_mul, coeff_besselCommutator]
  have hmain := sqrt_tsum_sq_commCoeff_le (one_le_of_half_card_add_one_lt hs)
    (summable_bracket_mul_norm_coeff hs1 f) (summable_norm_sq f) (summable_norm_coeff hs1 g)
    (summable_norm_sq g)
  rw [← norm_eq_wnorm, ← norm_eq_wnorm, ← wiener_eq_l1norm] at hmain
  have hwf : (∑' k, bracket k * ‖coeff f k‖) ≤ sobolevConst d (s - 1) * ‖f‖ := by
    rw [tsum_bracket_mul_norm_coeff]
    calc wiener (bessel 1 f) ≤ sobolevConst d (s - 1) * ‖bessel 1 f‖ := wiener_le hs1 _
      _ = sobolevConst d (s - 1) * ‖f‖ := by rw [norm_bessel]
  have hwg := wiener_le hs1 g
  have hK := sobolevConst_nonneg (d := d) (s - 1)
  have hC : 0 ≤ s * 2 ^ s := by
    have := one_le_of_half_card_add_one_lt hs
    positivity
  rw [hnorm]
  refine hmain.trans ?_
  calc s * 2 ^ s * (‖f‖ * wiener g + (∑' k, bracket k * ‖coeff f k‖) * ‖g‖)
      ≤ s * 2 ^ s * (‖f‖ * (sobolevConst d (s - 1) * ‖g‖)
          + (sobolevConst d (s - 1) * ‖f‖) * ‖g‖) := by gcongr
    _ = s * 2 ^ s * 2 * sobolevConst d (s - 1) * ‖f‖ * ‖g‖ := by ring

/-- For `g ∈ Hˢ` the commutator is `Λˢ(fg) − f Λˢg`, on coefficients. -/
theorem coeff_besselCommutator_eq (hs : (Fintype.card d : ℝ) / 2 + 1 < s) (f g : TorusSobolev d s)
    (k : d → ℤ) :
    coeff (besselCommutator hs f (inclusion (by linarith) g)) k
      = ((bracket k ^ s : ℝ) : ℂ) * coeff (mulCLM (by linarith) f g) k
        - conv (coeff f) (fun m => ((bracket m ^ s : ℝ) : ℂ) * coeff g m) k := by
  have hs' : (Fintype.card d : ℝ) / 2 < s := by linarith
  have hs0 : 0 ≤ s := nonneg_of_half_card_lt hs'
  have hf := summable_norm_coeff hs' f
  have hg2 : Summable fun m => ‖coeff g m‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun m => le_mul_of_one_le_left (sq_nonneg _)
        (Real.one_le_rpow (one_le_bracket m) (by positivity)))
      (summable_norm_sq g)
  set w : (d → ℤ) → ℂ := fun m => ((bracket m ^ s : ℝ) : ℂ) * coeff g m with hw
  have hw2 : Summable fun m => ‖w m‖ ^ 2 := by
    refine (summable_norm_sq g).congr fun m => ?_
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_bracket_pos m s).le, mul_pow,
      rpow_bracket_sq]
  have h1 := (summable_norm_mul_shift hf hg2 k).of_norm
  have h2 := (summable_norm_mul_shift hf hw2 k).of_norm
  rw [coeff_besselCommutator, coeff_mulCLM, commCoeff, ← (Equiv.subLeft k).tsum_eq]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, coeff_inclusion]
  rw [conv, conv, ← tsum_mul_left, ← (h1.mul_left _).tsum_sub h2]
  refine tsum_congr fun m => ?_
  simp only [hw]
  push_cast
  ring

end TorusSobolev

end PDEResLib
