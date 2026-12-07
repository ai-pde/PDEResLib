import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import PDEResearchLib.Toolkit.FunctionalInequalities.Elementary

/-!
# The Japanese bracket `⟨ξ⟩ = (1 + ‖ξ‖²)^{1/2}`

The weight of the Bessel potential spaces `H^s = H^{s,2}(E; F)` (`PDEResLib.BesselPotentialSpace`)
on the Fourier side is `⟨ξ⟩^{2s} = (1 + ‖ξ‖²)^s` (`PDEResLib.hsMeasure`). This file collects the
elementary inequalities and the calculus of `⟨ξ⟩` and of its real powers `⟨ξ⟩^p`, for `ξ` in a real
(semi)normed group `E`, behind the multiplier, product and commutator estimates on `H^s`.

## Main definitions

* `PDEResLib.bracket ξ = √(1 + ‖ξ‖²)`; `bracket_rpow_eq`: `⟨ξ⟩^p = (1 + ‖ξ‖²)^{p/2}`, the form used
  in the rest of `Sobolev/Bessel`.

## Main results

* Triangle inequalities: `bracket_le_add` (`⟨ξ⟩ ≤ ⟨η⟩ + ⟨ξ − η⟩`), `abs_bracket_sub_le`
  (`|⟨ξ⟩ − ⟨η⟩| ≤ ⟨ξ − η⟩`), `bracket_le_add_norm_sub` (`⟨ξ⟩ ≤ ⟨η⟩ + ‖ξ − η‖`).
* `rpow_bracket_le_add`: `⟨ξ⟩ˢ ≤ 2ˢ (⟨η⟩ˢ + ⟨ξ − η⟩ˢ)` for `s ≥ 0` (the tame product estimate).
* `abs_rpow_bracket_sub_le` (the commutator bound):
  `|⟨ξ⟩ˢ − ⟨η⟩ˢ| ≤ s 2ˢ ⟨ξ − η⟩ (⟨ξ − η⟩^{s−1} + ⟨η⟩^{s−1})` for `s ≥ 1`.
* Elementary pointwise bounds (`bracket_le_one_add`, `one_add_norm_le_bracket`, …), algebraic
  identities and monotonicity of the real powers `⟨ξ⟩^p` (`bracket_rpow_sub_nat`,
  `bracket_rpow_mono`, `bracket_rpow_le_of_near`, …).
* Calculus: `continuous_bracket_rpow`, `contDiff_bracket_rpow`, `hasFDerivAt_bracket`,
  `hasFDerivAt_bracket_rpow` (`∂_u ⟨ξ⟩^η = η ⟨ξ⟩^{η−2} ⟪ξ, u⟫`), `fderiv_bracket_rpow`,
  `fderiv_bracket_apply_self` (`ξ · ∇⟨ξ⟩ − ⟨ξ⟩ = −⟨ξ⟩⁻¹`), and the Gaussian absorption bound
  `bracket_pow_mul_exp_le` (`⟨v⟩ᴺ e^{−b‖v‖²} ≤ K e^{−(b/2)‖v‖²}`).

Peetre's inequality for real powers of the bracket is `PDEResLib.rpow_bracket_le_mul`
(`Sobolev/Bessel/Products/Basic.lean`), a restatement of `PDEResLib.one_add_norm_sq_rpow_le_mul`
(`Sobolev/Bessel/Products/Multiplication.lean`).
-/

open scoped ContDiff

noncomputable section

namespace PDEResLib

section Elementary

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The **Japanese bracket** `⟨ξ⟩ = (1 + ‖ξ‖²)^{1/2}`. -/
def bracket (ξ : E) : ℝ := Real.sqrt (1 + ‖ξ‖ ^ 2)

/-- `1` is bounded above by the velocity bracket of `ξ`. -/
theorem one_le_bracket (ξ : E) : 1 ≤ bracket ξ :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖ξ‖])

/-- The velocity bracket of `ξ` is positive. -/
theorem bracket_pos (ξ : E) : 0 < bracket ξ :=
  zero_lt_one.trans_le (one_le_bracket ξ)

/-- The norm of `ξ` is bounded above by the velocity bracket of `ξ`. -/
theorem norm_le_bracket (ξ : E) : ‖ξ‖ ≤ bracket ξ :=
  Real.le_sqrt_of_sq_le (by linarith)

/-- `bracket ξ ^ 2` equals `1 + ‖ξ‖ ^ 2`. -/
theorem bracket_sq (ξ : E) : bracket ξ ^ 2 = 1 + ‖ξ‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `bracket ξ ^ (2 * s)` equals `(1 + ‖ξ‖ ^ 2) ^ s`. -/
theorem rpow_bracket_two_mul (ξ : E) (s : ℝ) : bracket ξ ^ (2 * s) = (1 + ‖ξ‖ ^ 2) ^ s := by
  rw [Real.rpow_mul (bracket_pos ξ).le, Real.rpow_two, bracket_sq]

/-- `⟨ξ⟩^g = (1 + ‖ξ‖²)^{g/2}`. -/
theorem bracket_rpow_eq (ξ : E) (g : ℝ) : bracket ξ ^ g = (1 + ‖ξ‖ ^ 2) ^ (g / 2) := by
  unfold bracket
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- The velocity bracket of `(0 : E)` equals one. -/
theorem bracket_zero : bracket (0 : E) = 1 := by
  simp [bracket]

/-- The velocity bracket of `-ξ` equals the velocity bracket of `ξ`. -/
theorem bracket_neg (ξ : E) : bracket (-ξ) = bracket ξ := by
  rw [bracket, bracket, norm_neg]

/-- `⟨ξ − η⟩ = ⟨η − ξ⟩`. -/
theorem bracket_sub_comm (ξ η : E) : bracket (ξ - η) = bracket (η - ξ) := by
  rw [bracket, bracket, norm_sub_rev]

/-- `(bracket : E → ℝ)` is continuous. -/
theorem continuous_bracket : Continuous (bracket : E → ℝ) :=
  (continuous_const.add (continuous_norm.pow 2)).sqrt

/-- **Triangle inequality**: `⟨ξ⟩ ≤ ⟨η⟩ + ⟨ξ − η⟩`. -/
theorem bracket_le_add (ξ η : E) : bracket ξ ≤ bracket η + bracket (ξ - η) := by
  have htri : ‖ξ‖ ≤ ‖η‖ + ‖ξ - η‖ := by
    simpa using norm_add_le η (ξ - η)
  set x := ‖η‖
  set y := ‖ξ - η‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hy' : y ≤ bracket (ξ - η) := norm_le_bracket _
  have hxs : x ≤ Real.sqrt (1 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  calc bracket ξ = Real.sqrt (1 + ‖ξ‖ ^ 2) := rfl
    _ ≤ Real.sqrt (1 + (x + y) ^ 2) := by gcongr
    _ ≤ Real.sqrt (1 + x ^ 2) + y := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hxs hy]
    _ ≤ bracket η + bracket (ξ - η) := by
        change _ ≤ Real.sqrt (1 + x ^ 2) + _; linarith

/-- `|⟨ξ⟩ − ⟨η⟩| ≤ ⟨ξ − η⟩`. -/
theorem abs_bracket_sub_le (ξ η : E) : |bracket ξ - bracket η| ≤ bracket (ξ - η) := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [bracket_le_add ξ η]
  · have := bracket_le_add η ξ
    rw [bracket_sub_comm] at this
    linarith

/-- `⟨ξ⟩ˢ ≤ 2ˢ (⟨η⟩ˢ + ⟨ξ − η⟩ˢ)` for `s ≥ 0`. -/
theorem rpow_bracket_le_add (ξ η : E) {s : ℝ} (hs : 0 ≤ s) :
    bracket ξ ^ s ≤ 2 ^ s * (bracket η ^ s + bracket (ξ - η) ^ s) := by
  calc bracket ξ ^ s ≤ (bracket η + bracket (ξ - η)) ^ s :=
        Real.rpow_le_rpow (bracket_pos ξ).le (bracket_le_add ξ η) hs
    _ ≤ 2 ^ s * (bracket η ^ s + bracket (ξ - η) ^ s) :=
        add_rpow_le_two_rpow_mul (bracket_pos η).le (bracket_pos _).le hs

/-- **The commutator bound**: `|⟨ξ⟩ˢ − ⟨η⟩ˢ| ≤ s 2ˢ ⟨ξ − η⟩ (⟨ξ − η⟩^{s−1} + ⟨η⟩^{s−1})` for
`s ≥ 1` (mean value theorem for `x ↦ xˢ`, then `bracket_le_add`). -/
theorem abs_rpow_bracket_sub_le (ξ η : E) {s : ℝ} (hs : 1 ≤ s) :
    |bracket ξ ^ s - bracket η ^ s|
      ≤ s * 2 ^ s * bracket (ξ - η) * (bracket (ξ - η) ^ (s - 1) + bracket η ^ (s - 1)) := by
  have hs0 : 0 ≤ s - 1 := by linarith
  have hd := abs_bracket_sub_le ξ η
  have hkm := bracket_pos (ξ - η)
  have hmax : max (bracket ξ) (bracket η) ≤ bracket η + bracket (ξ - η) :=
    max_le (bracket_le_add ξ η) (by linarith)
  have hpow : max (bracket ξ) (bracket η) ^ (s - 1)
      ≤ 2 ^ s * (bracket (ξ - η) ^ (s - 1) + bracket η ^ (s - 1)) := by
    calc max (bracket ξ) (bracket η) ^ (s - 1) ≤ (bracket η + bracket (ξ - η)) ^ (s - 1) :=
          Real.rpow_le_rpow (le_max_of_le_left (bracket_pos ξ).le) hmax hs0
      _ ≤ 2 ^ (s - 1) * (bracket η ^ (s - 1) + bracket (ξ - η) ^ (s - 1)) :=
          add_rpow_le_two_rpow_mul (bracket_pos η).le hkm.le hs0
      _ ≤ 2 ^ s * (bracket (ξ - η) ^ (s - 1) + bracket η ^ (s - 1)) := by
          rw [add_comm (bracket η ^ (s - 1))]
          have h2 : (2 : ℝ) ^ (s - 1) ≤ 2 ^ s :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          have h3 : 0 ≤ bracket (ξ - η) ^ (s - 1) + bracket η ^ (s - 1) := by
            have := Real.rpow_pos_of_pos hkm (s - 1)
            have := Real.rpow_pos_of_pos (bracket_pos η) (s - 1)
            linarith
          exact mul_le_mul_of_nonneg_right h2 h3
  have hmvt : |bracket ξ ^ s - bracket η ^ s|
      ≤ s * max (bracket ξ) (bracket η) ^ (s - 1) * |bracket ξ - bracket η| := by
    rcases le_total (bracket η) (bracket ξ) with h | h
    · have := Real.rpow_le_rpow (bracket_pos η).le h (by linarith : (0 : ℝ) ≤ s)
      rw [max_eq_left h, abs_of_nonneg (by linarith : 0 ≤ bracket ξ - bracket η),
        abs_of_nonneg (by linarith)]
      exact rpow_sub_rpow_le_mul (bracket_pos η) h hs
    · have := Real.rpow_le_rpow (bracket_pos ξ).le h (by linarith : (0 : ℝ) ≤ s)
      rw [max_eq_right h, abs_sub_comm, abs_sub_comm (bracket ξ),
        abs_of_nonneg (by linarith : 0 ≤ bracket η - bracket ξ), abs_of_nonneg (by linarith)]
      exact rpow_sub_rpow_le_mul (bracket_pos ξ) h hs
  have hs' : 0 ≤ s := by linarith
  have hM : 0 ≤ max (bracket ξ) (bracket η) ^ (s - 1) :=
    Real.rpow_nonneg (le_max_of_le_left (bracket_pos ξ).le) _
  calc |bracket ξ ^ s - bracket η ^ s|
      ≤ s * max (bracket ξ) (bracket η) ^ (s - 1) * |bracket ξ - bracket η| := hmvt
    _ ≤ s * max (bracket ξ) (bracket η) ^ (s - 1) * bracket (ξ - η) := by gcongr
    _ ≤ s * (2 ^ s * (bracket (ξ - η) ^ (s - 1) + bracket η ^ (s - 1)))
          * bracket (ξ - η) := by gcongr
    _ = s * 2 ^ s * bracket (ξ - η) * (bracket (ξ - η) ^ (s - 1) + bracket η ^ (s - 1)) := by
        ring

/-! ### Elementary bounds -/

/-- The velocity bracket of `ξ` is bounded above by `1 + ‖ξ‖`. -/
theorem bracket_le_one_add (ξ : E) : bracket ξ ≤ 1 + ‖ξ‖ :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg ξ]⟩

/-- `‖ξ‖ < ⟨ξ⟩`. -/
theorem norm_lt_bracket (ξ : E) : ‖ξ‖ < bracket ξ := by
  calc ‖ξ‖ = √(‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
    _ < √(1 + ‖ξ‖ ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- `1 + ‖ξ‖` is bounded above by `2 * bracket ξ`. -/
theorem one_add_norm_le_two_bracket (ξ : E) : 1 + ‖ξ‖ ≤ 2 * bracket ξ := by
  linarith [norm_le_bracket ξ, one_le_bracket ξ]

/-- `1 + ‖ξ‖ ≤ √2 ⟨ξ⟩`. -/
theorem one_add_norm_le_bracket (ξ : E) : 1 + ‖ξ‖ ≤ √2 * bracket ξ := by
  rw [bracket, ← Real.sqrt_mul (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (‖ξ‖ - 1)]

/-- `⟨ξ⟩ ≤ ⟨η⟩ + ‖ξ − η‖`. -/
theorem bracket_le_add_norm_sub (ξ η : E) : bracket ξ ≤ bracket η + ‖ξ - η‖ := by
  have hη := bracket_pos η
  have hnη := norm_le_bracket η
  have hξη : ‖ξ‖ ≤ ‖η‖ + ‖ξ - η‖ := by
    calc ‖ξ‖ = ‖η + (ξ - η)‖ := by rw [add_sub_cancel]
      _ ≤ ‖η‖ + ‖ξ - η‖ := norm_add_le _ _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h2 := bracket_sq η
  nlinarith [norm_nonneg ξ, norm_nonneg (ξ - η), norm_nonneg η]

/-- `⟨ξ⟩ ≤ 4 ⟨η⟩` for `‖η − ξ‖ ≤ 2`. -/
theorem bracket_le_four_mul {ξ η : E} (h : ‖η - ξ‖ ≤ 2) : bracket ξ ≤ 4 * bracket η := by
  have h1 : ‖ξ‖ ≤ ‖η‖ + 2 := by
    have := norm_sub_norm_le ξ η; rw [norm_sub_rev] at h; linarith
  linarith [bracket_le_one_add ξ, norm_le_bracket η, one_le_bracket η]

/-- If `‖ξ‖ ≤ 1`, then the velocity bracket of `ξ` is bounded above by `2`. -/
theorem bracket_le_two_of_norm_le_one {ξ : E} (h : ‖ξ‖ ≤ 1) : bracket ξ ≤ 2 := by
  unfold bracket
  rw [Real.sqrt_le_left (by norm_num)]
  nlinarith [norm_nonneg ξ]

/-- If `1 ≤ ‖ξ‖`, then the velocity bracket of `ξ` is bounded above by `2 * ‖ξ‖`. -/
theorem bracket_le_two_mul_norm {ξ : E} (h : 1 ≤ ‖ξ‖) : bracket ξ ≤ 2 * ‖ξ‖ := by
  unfold bracket
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- If `‖ξ‖ ≤ R + 2`, then the velocity bracket of `ξ` is bounded above by `R + 3`. -/
theorem bracket_le_add_three {ξ : E} {R : ℝ} (h : ‖ξ‖ ≤ R + 2) : bracket ξ ≤ R + 3 := by
  have h0 : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  unfold bracket
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- `‖ξ‖ ≤ kR` with `R, k ≥ 1` implies `⟨ξ⟩ ≤ √(1 + k²) R`. -/
theorem bracket_le_of_norm_le {ξ : E} {R : ℝ} (hR : 1 ≤ R) {k : ℝ} (hk : 1 ≤ k)
    (hξ : ‖ξ‖ ≤ k * R) : bracket ξ ≤ √(1 + k ^ 2) * R := by
  unfold bracket
  have h0 : 0 ≤ R := by linarith
  rw [show √(1 + k ^ 2) * R = √((1 + k ^ 2) * R ^ 2) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h0]]
  apply Real.sqrt_le_sqrt
  have : ‖ξ‖ ^ 2 ≤ (k * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ 2
  nlinarith [one_le_pow₀ (M₀ := ℝ) hR (n := 2)]

/-- `(⟨ξ⟩⁴)⁻¹ ≤ 4 (1 + ‖ξ‖)⁻⁴`. -/
theorem bracket_inv_four_le (ξ : E) : (bracket ξ ^ 4)⁻¹ ≤ 4 * (1 + ‖ξ‖) ^ (-(4 : ℝ)) := by
  have hJ := bracket_pos ξ
  have h1 : 0 < 1 + ‖ξ‖ := by positivity
  have hs : bracket ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := bracket_sq ξ
  have h2 : (1 + ‖ξ‖) ^ 2 ≤ 2 * bracket ξ ^ 2 := by rw [hs]; nlinarith [sq_nonneg (‖ξ‖ - 1)]
  have h3 : (1 + ‖ξ‖) ^ 4 ≤ 4 * bracket ξ ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h2 2
    calc (1 + ‖ξ‖) ^ 4 = ((1 + ‖ξ‖) ^ 2) ^ 2 := by ring
      _ ≤ (2 * bracket ξ ^ 2) ^ 2 := this
      _ = 4 * bracket ξ ^ 4 := by ring
  have e : (1 + ‖ξ‖) ^ (-(4 : ℝ)) = ((1 + ‖ξ‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg h1.le]; norm_cast
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

/-! ### Real powers -/

/-- `bracket ξ ^ p` is positive. -/
theorem bracket_rpow_pos (ξ : E) (p : ℝ) : 0 < bracket ξ ^ p :=
  Real.rpow_pos_of_pos (bracket_pos ξ) p

/-- `bracket ξ ^ p` is nonnegative. -/
theorem bracket_rpow_nonneg (ξ : E) (p : ℝ) : 0 ≤ bracket ξ ^ p :=
  (bracket_rpow_pos ξ p).le

/-- `bracket ξ ^ n` is nonnegative. -/
theorem bracket_pow_nonneg (ξ : E) (n : ℕ) : 0 ≤ bracket ξ ^ n :=
  pow_nonneg (bracket_pos ξ).le n

/-- If `a ≤ b`, then `bracket ξ ^ a` is bounded above by `bracket ξ ^ b`. -/
theorem bracket_rpow_mono {ξ : E} {a b : ℝ} (h : a ≤ b) : bracket ξ ^ a ≤ bracket ξ ^ b :=
  Real.rpow_le_rpow_of_exponent_le (one_le_bracket ξ) h

/-- `bracket ξ ^ g` is bounded above by `bracket ξ ^ (2 * ⌈|g|⌉₊)`. -/
theorem bracket_rpow_le_pow (ξ : E) (g : ℝ) : bracket ξ ^ g ≤ bracket ξ ^ (2 * ⌈|g|⌉₊) := by
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (one_le_bracket ξ) ?_
  push_cast
  have h1 := Nat.le_ceil |g|
  have h2 := le_abs_self g
  have h3 := abs_nonneg g
  linarith

/-- `bracket ξ ^ (e + 2)` equals `bracket ξ ^ e * bracket ξ ^ 2`. -/
theorem bracket_rpow_add_two (ξ : E) (e : ℝ) :
    bracket ξ ^ (e + 2) = bracket ξ ^ e * bracket ξ ^ 2 := by
  rw [Real.rpow_add (bracket_pos ξ), Real.rpow_two]

/-- `bracket ξ ^ (e - 2)` equals `bracket ξ ^ e / bracket ξ ^ 2`. -/
theorem bracket_rpow_sub_two (ξ : E) (e : ℝ) :
    bracket ξ ^ (e - 2) = bracket ξ ^ e / bracket ξ ^ 2 := by
  rw [Real.rpow_sub (bracket_pos ξ), Real.rpow_two]

/-- `bracket ξ ^ (e - 1)` equals `bracket ξ ^ e / bracket ξ`. -/
theorem bracket_rpow_sub_one (ξ : E) (e : ℝ) : bracket ξ ^ (e - 1) = bracket ξ ^ e / bracket ξ := by
  rw [Real.rpow_sub (bracket_pos ξ), Real.rpow_one]

/-- `bracket ξ ^ e * (bracket ξ)⁻¹` equals `bracket ξ ^ (e - 1)`. -/
theorem bracket_rpow_mul_inv (ξ : E) (e : ℝ) :
    bracket ξ ^ e * (bracket ξ)⁻¹ = bracket ξ ^ (e - 1) := by
  rw [Real.rpow_sub (bracket_pos ξ), Real.rpow_one, div_eq_mul_inv]

/-- `⟨ξ⟩^{e − k} = ⟨ξ⟩^e ⟨ξ⟩^{−k}`. -/
theorem bracket_rpow_sub_nat (ξ : E) (e : ℝ) (k : ℕ) :
    bracket ξ ^ (e - k) = bracket ξ ^ e * (bracket ξ)⁻¹ ^ k := by
  rw [Real.rpow_sub (bracket_pos ξ), Real.rpow_natCast, inv_pow, div_eq_mul_inv]

/-- `⟨ξ⟩^{η + 2n} = ⟨ξ⟩^η ⟨ξ⟩^{2n}`. -/
theorem bracket_rpow_add_two_mul (η : ℝ) (n : ℕ) (ξ : E) :
    bracket ξ ^ (η + 2 * (n : ℝ)) = bracket ξ ^ η * bracket ξ ^ (2 * n) := by
  rw [Real.rpow_add (bracket_pos ξ), show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by
    push_cast; ring, Real.rpow_natCast]

/-- `⟨ξ⟩^{η + 2(n + a)} (⟨ξ⟩⁻¹)^{2a} = ⟨ξ⟩^{η + 2n}`. -/
theorem bracket_weight_split (ξ : E) (η : ℝ) (n a : ℕ) :
    bracket ξ ^ (η + 2 * ((n + a : ℕ) : ℝ)) * ((bracket ξ)⁻¹ ^ a) ^ 2
      = bracket ξ ^ (η + 2 * (n : ℝ)) := by
  have hJ := bracket_pos ξ
  have e : bracket ξ ^ (η + 2 * ((n + a : ℕ) : ℝ))
      = bracket ξ ^ (η + 2 * (n : ℝ)) * (bracket ξ ^ a) ^ 2 := by
    rw [← pow_mul, ← Real.rpow_natCast (bracket ξ) (a * 2), ← Real.rpow_add hJ]
    congr 1; push_cast; ring
  rw [e, inv_pow, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- `bracket ξ ^ ((a + b + c + 3) / 2)` equals `bracket ξ ^ ((b + 3) / 2) * bracket ξ ^ (c / 2) *
bracket ξ ^ (a / 2)`. -/
theorem bracket_rpow_split (ξ : E) (a b c : ℝ) :
    bracket ξ ^ ((a + b + c + 3) / 2)
      = bracket ξ ^ ((b + 3) / 2) * bracket ξ ^ (c / 2) * bracket ξ ^ (a / 2) := by
  have hJ := bracket_pos ξ
  rw [← Real.rpow_add hJ, ← Real.rpow_add hJ]; congr 1; ring

/-- For `e ≤ 0` and `‖ξ‖ ≥ R > 0`: `⟨ξ⟩^e ≤ R^e`. -/
theorem bracket_rpow_le_rpow_of_le_norm {R e : ℝ} (hR : 0 < R) (he : e ≤ 0) {ξ : E}
    (hξ : R ≤ ‖ξ‖) : bracket ξ ^ e ≤ R ^ e :=
  Real.rpow_le_rpow_of_nonpos hR (hξ.trans (norm_le_bracket ξ)) he

/-- On `{‖ξ‖ ≥ 1}`: `⟨ξ⟩^e / ‖ξ‖ ≤ 2 ⟨ξ⟩^{e−1}`. -/
theorem bracket_rpow_div_norm_le {ξ : E} (h : 1 ≤ ‖ξ‖) (e : ℝ) :
    bracket ξ ^ e / ‖ξ‖ ≤ 2 * bracket ξ ^ (e - 1) := by
  have hj := bracket_pos ξ
  have hn : 0 < ‖ξ‖ := by linarith
  rw [← bracket_rpow_mul_inv, div_le_iff₀ hn]
  have hp := Real.rpow_pos_of_pos hj e
  have h2 := bracket_le_two_mul_norm h
  calc bracket ξ ^ e = 2 * (bracket ξ ^ e * (bracket ξ)⁻¹) * (bracket ξ / 2) := by field_simp
    _ ≤ 2 * (bracket ξ ^ e * (bracket ξ)⁻¹) * ‖ξ‖ := by gcongr; linarith

/-- `(1 + ‖ξ‖)^p ≤ 2^{p/2} ⟨ξ⟩^p` for `p ≥ 0`. -/
theorem one_add_norm_rpow_le_bracket {p : ℝ} (hp : 0 ≤ p) (ξ : E) :
    (1 + ‖ξ‖) ^ p ≤ 2 ^ (p / 2) * bracket ξ ^ p := by
  calc (1 + ‖ξ‖) ^ p ≤ (√2 * bracket ξ) ^ p :=
        Real.rpow_le_rpow (by positivity) (one_add_norm_le_bracket ξ) hp
    _ = 2 ^ (p / 2) * bracket ξ ^ p := by
        rw [Real.mul_rpow (by positivity) (bracket_pos ξ).le, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by norm_num)]
        ring_nf

/-- If `0 ≤ p`, then `bracket ξ ^ p` is bounded above by `(1 + ‖ξ‖) ^ p`. -/
theorem bracket_rpow_le_one_add_norm {p : ℝ} (hp : 0 ≤ p) (ξ : E) :
    bracket ξ ^ p ≤ (1 + ‖ξ‖) ^ p :=
  Real.rpow_le_rpow (bracket_pos ξ).le (bracket_le_one_add ξ) hp

/-- `⟨ξ⟩^p` is bounded below on bounded sets. -/
theorem exists_le_bracket_rpow (p R : ℝ) :
    ∃ c > 0, ∀ ξ : E, ‖ξ‖ ≤ R → c ≤ bracket ξ ^ p := by
  by_cases hp : 0 ≤ p
  · exact ⟨1, one_pos, fun ξ _ => Real.one_le_rpow (one_le_bracket ξ) hp⟩
  · refine ⟨(1 + max R 0) ^ p, Real.rpow_pos_of_pos (by positivity) _, fun ξ hξ => ?_⟩
    refine Real.rpow_le_rpow_of_nonpos (bracket_pos ξ) ?_ (not_le.1 hp).le
    linarith [bracket_le_one_add ξ, le_max_left R 0]

/-- `1 ≤ (R + 3)^{|η|} ⟨ξ⟩^{2n + η}` for `‖ξ‖ ≤ R + 2`, `R ≥ 0`. -/
theorem one_le_const_mul_bracket_rpow {R : ℝ} (hR : 0 ≤ R) (η : ℝ) (n : ℕ) {ξ : E}
    (hξ : ‖ξ‖ ≤ R + 2) : 1 ≤ (R + 3) ^ |η| * bracket ξ ^ (2 * (n : ℝ) + η) := by
  have hj1 := one_le_bracket ξ
  have hj := bracket_pos ξ
  have h3 : bracket ξ ≤ R + 3 := bracket_le_add_three hξ
  have e1 : bracket ξ ^ (-|η|) ≤ bracket ξ ^ (2 * (n : ℝ) + η) :=
    Real.rpow_le_rpow_of_exponent_le hj1 (by
      have := neg_abs_le η; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have e2 : (R + 3) ^ (-|η|) ≤ bracket ξ ^ (-|η|) :=
    Real.rpow_le_rpow_of_nonpos hj h3 (by simp)
  have hR3 : 0 < R + 3 := by linarith
  have e3 : (R + 3) ^ |η| * (R + 3) ^ (-|η|) = 1 := by
    rw [Real.rpow_neg hR3.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hR3 _).ne']
  have hp : 0 ≤ (R + 3) ^ |η| := (Real.rpow_pos_of_pos hR3 _).le
  calc (1 : ℝ) = (R + 3) ^ |η| * (R + 3) ^ (-|η|) := e3.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (e2.trans e1) hp

/-- `⟨ξ⟩^q ≤ (⟨ξ₀⟩ + 1)^{|q|}` on the ball `B(ξ₀, 1)`. -/
theorem bracket_rpow_le_ball (q : ℝ) {ξ₀ ξ : E} (hξ : ξ ∈ Metric.ball ξ₀ 1) :
    bracket ξ ^ q ≤ (bracket ξ₀ + 1) ^ |q| := by
  have hJ1 := one_le_bracket ξ
  have hle : bracket ξ ≤ bracket ξ₀ + 1 := by
    have hd : ‖ξ - ξ₀‖ < 1 := by rw [← dist_eq_norm]; exact hξ
    linarith [bracket_le_add_norm_sub ξ ξ₀]
  rcases le_or_gt 0 q with hq | hq
  · rw [abs_of_nonneg hq]
    exact Real.rpow_le_rpow (by linarith) hle hq
  · calc bracket ξ ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 hq.le
      _ ≤ (bracket ξ₀ + 1) ^ |q| :=
          Real.one_le_rpow (by linarith [one_le_bracket ξ₀]) (abs_nonneg _)

/-- `⟨η⟩^p ≤ 2^{|p|} ⟨ξ⟩^p` when `‖ξ − η‖ ≤ ⟨η⟩/2`. -/
theorem bracket_rpow_le_of_near {ξ η : E} (h : ‖ξ - η‖ ≤ bracket η / 2) (p : ℝ) :
    bracket η ^ p ≤ 2 ^ |p| * bracket ξ ^ p := by
  have hY := bracket_pos η
  have hX := bracket_pos ξ
  have h1 : bracket η / 2 ≤ bracket ξ := by
    have := bracket_le_add_norm_sub η ξ; rw [norm_sub_rev] at this; linarith
  have h2 : bracket ξ ≤ 2 * bracket η := by have := bracket_le_add_norm_sub ξ η; linarith
  rcases le_total 0 p with hp | hp
  · rw [abs_of_nonneg hp]
    calc bracket η ^ p ≤ (2 * bracket ξ) ^ p := Real.rpow_le_rpow hY.le (by linarith) hp
      _ = 2 ^ p * bracket ξ ^ p := Real.mul_rpow (by norm_num) hX.le
  · rw [abs_of_nonpos hp]
    calc bracket η ^ p = (2 * bracket η) ^ p * 2 ^ (-p) := by
          rw [Real.mul_rpow (by norm_num) hY.le, Real.rpow_neg (by norm_num)]
          field_simp
      _ ≤ bracket ξ ^ p * 2 ^ (-p) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hX h2 hp) (by positivity)
      _ = 2 ^ (-p) * bracket ξ ^ p := mul_comm _ _

end Elementary

/-! ### Calculus -/

section Calculus

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `fun ξ : E => bracket ξ ^ η` is continuous. -/
theorem continuous_bracket_rpow (η : ℝ) : Continuous fun ξ : E => bracket ξ ^ η :=
  continuous_bracket.rpow_const fun ξ => Or.inl (bracket_pos ξ).ne'

/-- `fun ξ : E => ENNReal.ofReal (bracket ξ ^ η)` is measurable. -/
theorem measurable_ofReal_bracket [MeasurableSpace E] [OpensMeasurableSpace E] (η : ℝ) :
    Measurable fun ξ : E => ENNReal.ofReal (bracket ξ ^ η) :=
  ENNReal.measurable_ofReal.comp (continuous_bracket_rpow η).measurable

/-- **Gaussian absorption**: `⟨v⟩^N e^{−b‖v‖²} ≤ K e^{−(b/2)‖v‖²}` for `b > 0`. -/
theorem bracket_pow_mul_exp_le (N : ℕ) {b : ℝ} (hb : 0 < b) : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : E,
    bracket v ^ N * Real.exp (-(b * ‖v‖ ^ 2)) ≤ K * Real.exp (-(b / 2 * ‖v‖ ^ 2)) := by
  refine ⟨(2 / b) ^ N * N.factorial * Real.exp (b / 2), by positivity, fun v => ?_⟩
  set y := b / 2 * (1 + ‖v‖ ^ 2) with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : bracket v ^ N ≤ (1 + ‖v‖ ^ 2) ^ N := by
    have hj := one_le_bracket v
    calc bracket v ^ N ≤ (bracket v ^ 2) ^ N :=
          pow_le_pow_left₀ (by linarith) (by nlinarith) N
      _ = (1 + ‖v‖ ^ 2) ^ N := by rw [bracket_sq]
  have h2 : (1 + ‖v‖ ^ 2) ^ N = (2 / b) ^ N * y ^ N := by
    rw [← mul_pow, hy]; congr 1; field_simp
  have h3 : y ^ N ≤ N.factorial * Real.exp y := by
    have := Real.pow_div_factorial_le_exp (x := y) hy0 N
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h4 : Real.exp y * Real.exp (-(b * ‖v‖ ^ 2)) =
      Real.exp (b / 2) * Real.exp (-(b / 2 * ‖v‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hy]; ring
  have he := Real.exp_pos (-(b * ‖v‖ ^ 2))
  calc bracket v ^ N * Real.exp (-(b * ‖v‖ ^ 2))
      ≤ ((2 / b) ^ N * (N.factorial * Real.exp y)) * Real.exp (-(b * ‖v‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_right (h1.trans ?_) he.le
        rw [h2]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (2 / b) ^ N * N.factorial * (Real.exp y * Real.exp (-(b * ‖v‖ ^ 2))) := by ring
    _ = _ := by rw [h4]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `(bracket : E → ℝ)` is smooth. -/
theorem contDiff_bracket : ContDiff ℝ ∞ (bracket : E → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun ξ => by positivity

/-- `fun ξ : E => bracket ξ ^ e` is smooth. -/
theorem contDiff_bracket_rpow (e : ℝ) : ContDiff ℝ ∞ fun ξ : E => bracket ξ ^ e :=
  contDiff_bracket.rpow_const_of_ne fun ξ => (bracket_pos ξ).ne'

/-- `D⟨ξ⟩ = ⟪ξ, ·⟫ / ⟨ξ⟩`, in the form `(1 / (2⟨ξ⟩)) • 2 ⟪ξ, ·⟫`. -/
theorem hasFDerivAt_bracket (ξ : E) :
    HasFDerivAt bracket ((1 / (2 * bracket ξ)) • (2 • (innerSL ℝ ξ))) ξ := by
  have h1 : HasFDerivAt (fun Y : E => 1 + ‖Y‖ ^ 2) (2 • (innerSL ℝ ξ)) ξ := by
    simpa using ((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt).const_add 1
  exact h1.sqrt (by positivity)

/-- `∂_u ⟨ξ⟩^η = η ⟨ξ⟩^η ⟪ξ, u⟫ / ⟨ξ⟩²`. -/
theorem hasFDerivAt_bracket_rpow (η : ℝ) (ξ : E) :
    HasFDerivAt (fun Y : E => bracket Y ^ η)
      ((η * bracket ξ ^ η / bracket ξ ^ 2) • innerSL ℝ ξ) ξ := by
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have h := (((hasFDerivAt_id ξ).norm_sq).const_add 1).rpow_const (p := η / 2)
    (Or.inl hpos.ne')
  have e : (fun Y : E => bracket Y ^ η) = fun Y => (1 + ‖id Y‖ ^ 2) ^ (η / 2) := by
    funext Y; rw [bracket_rpow_eq]; rfl
  rw [e]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  have hJ := bracket_pos ξ
  have hJ2 : bracket ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := bracket_sq ξ
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, id, ContinuousLinearMap.id_apply, nsmul_eq_mul]
  rw [Real.rpow_sub hpos, Real.rpow_one, ← hJ2, bracket_rpow_eq, hJ2]
  push_cast
  field_simp

/-- `∂ᵥ⟨ξ⟩^η = η ⟨ξ⟩^{η−1} ⟪ξ, v⟫ / ⟨ξ⟩`. -/
theorem fderiv_bracket_rpow (η : ℝ) (ξ v : E) :
    fderiv ℝ (fun Y => bracket Y ^ η) ξ v
      = η * bracket ξ ^ (η - 1) * (inner ℝ ξ v / bracket ξ) := by
  have h1 : HasFDerivAt (fun Y : E => 1 + ‖Y‖ ^ 2) (2 • innerSL ℝ ξ) ξ :=
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_add 1
  have h2 := h1.sqrt (by positivity)
  have h3 := h2.rpow_const (p := η) (Or.inl (bracket_pos ξ).ne')
  rw [HasFDerivAt.fderiv (f := fun Y => bracket Y ^ η) h3]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul]
  have : √(1 + ‖ξ‖ ^ 2) = bracket ξ := rfl
  rw [this]
  have hj := (bracket_pos ξ).ne'
  field_simp
  push_cast
  ring

/-- `ξ · ∇⟨ξ⟩ − ⟨ξ⟩ = −⟨ξ⟩⁻¹`. -/
theorem fderiv_bracket_apply_self (ξ : E) :
    fderiv ℝ (fun ξ : E => bracket ξ) ξ ξ - bracket ξ = -(bracket ξ)⁻¹ := by
  have h1 : HasFDerivAt (fun Y : E => 1 + ‖Y‖ ^ 2)
      (2 • (innerSL ℝ ((fun Y : E => Y) ξ)).comp (ContinuousLinearMap.id ℝ E)) ξ :=
    ((hasFDerivAt_id ξ).norm_sq).const_add 1
  have h2 := h1.sqrt (by positivity)
  have hJ : 0 < bracket ξ := bracket_pos ξ
  rw [show (fun ξ : E => bracket ξ) = fun Y => √(1 + ‖Y‖ ^ 2) from rfl, h2.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
    nsmul_eq_mul]
  have e : √(1 + ‖ξ‖ ^ 2) = bracket ξ := rfl
  rw [e]
  have hsq : bracket ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := bracket_sq ξ
  field_simp
  push_cast
  linarith

end Calculus

end PDEResLib
