import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Elementary inequalities: finite sums of powers and scalar bounds

Elementary real inequalities used to compare norms and to estimate Fourier weights.

## Main results

Finite sums, `a_i ≥ 0`, `p ≥ 1`:

* `PDEResLib.rpow_inv_sum_rpow_le_sum`: `(Σ a_iᵖ)^{1/p} ≤ Σ a_i`;
* `PDEResLib.sum_le_card_rpow_mul`: `Σ a_i ≤ #s^{1 - 1/p} (Σ a_iᵖ)^{1/p}` (Hölder).

Scalar bounds:

* `PDEResLib.add_rpow_le_two_rpow_mul`: `(x + y)ᵗ ≤ 2ᵗ (xᵗ + yᵗ)` for `x, y, t ≥ 0` (the
  `ℝ≥0∞` version is Mathlib's `ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow`);
* `PDEResLib.rpow_sub_rpow_le_mul`: `aˢ - bˢ ≤ s a^{s-1} (a - b)` for `0 < b ≤ a`, `s ≥ 1`;
* `PDEResLib.mul_rpow_le_mul_rpow`: `(c t)ˢ ≤ c tˢ` for `c ≥ 1`, `t ≥ 0`, `s ≤ 1`;
* `PDEResLib.tendsto_const_mul_rpow_nhdsGT_zero`: `c xᵃ → 0` as `x → 0⁺`, for `a > 0`;
* `PDEResLib.rpow_mul_rpow_le_add`: `m^{1-θ} l^θ ≤ m + l` in `ℝ≥0∞` for `0 ≤ θ ≤ 1`.

They are used for the Japanese bracket bounds of `Sobolev/Bessel/Bracket.lean` and
`Sobolev/Torus/Bracket.lean`.
-/

open Filter Finset
open scoped ENNReal Topology

namespace PDEResLib

/-! ### Finite sums of powers -/

section Sums

variable {ι : Type*} (s : Finset ι) {a : ι → ℝ} {p : ℝ}

/-- `(Σ a_iᵖ)^{1/p} ≤ Σ a_i` for `a_i ≥ 0` and `p ≥ 1`. -/
theorem rpow_inv_sum_rpow_le_sum (hp : 1 ≤ p) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i ^ p) ^ (1 / p) ≤ ∑ i ∈ s, a i := by
  have hp0 : 0 < p := by linarith
  calc (∑ i ∈ s, a i ^ p) ^ (1 / p) ≤ ((∑ i ∈ s, a i) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _)
          (Real.sum_rpow_le_rpow_sum s ha hp) (by positivity)
    _ = ∑ i ∈ s, a i := by
        rw [← Real.rpow_mul (sum_nonneg ha), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- **Hölder for finite sums**: `Σ a_i ≤ #s^{1 - 1/p} (Σ a_iᵖ)^{1/p}` for `a_i ≥ 0`, `p ≥ 1`. -/
theorem sum_le_card_rpow_mul (hp : 1 ≤ p) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ≤ (#s : ℝ) ^ (1 - 1 / p) * (∑ i ∈ s, a i ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s hp ha
  have hS : 0 ≤ ∑ i ∈ s, a i := sum_nonneg ha
  calc ∑ i ∈ s, a i = ((∑ i ∈ s, a i) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hS, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ ((#s : ℝ) ^ (p - 1) * ∑ i ∈ s, a i ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hS _) h (by positivity)
    _ = (#s : ℝ) ^ (1 - 1 / p) * (∑ i ∈ s, a i ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _),
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 2
        field_simp

end Sums

/-! ### Two scalar inequalities -/

/-- `(x + y)ᵗ ≤ 2ᵗ (xᵗ + yᵗ)` for `x, y, t ≥ 0`. -/
theorem add_rpow_le_two_rpow_mul {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    (x + y) ^ t ≤ 2 ^ t * (x ^ t + y ^ t) := by
  have hxt := Real.rpow_nonneg hx t
  have hyt := Real.rpow_nonneg hy t
  calc (x + y) ^ t ≤ (2 * max x y) ^ t := by
        refine Real.rpow_le_rpow (by positivity) ?_ ht
        linarith [le_max_left x y, le_max_right x y]
    _ = 2 ^ t * max x y ^ t := Real.mul_rpow zero_le_two (le_max_of_le_left hx)
    _ ≤ 2 ^ t * (x ^ t + y ^ t) := by
        gcongr
        rcases le_total x y with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith

/-- Mean value bound (Bernoulli): `aˢ - bˢ ≤ s a^{s-1} (a - b)` for `0 < b ≤ a` and `s ≥ 1`. -/
theorem rpow_sub_rpow_le_mul {a b s : ℝ} (hb : 0 < b) (hab : b ≤ a) (hs : 1 ≤ s) :
    a ^ s - b ^ s ≤ s * a ^ (s - 1) * (a - b) := by
  have ha : 0 < a := hb.trans_le hab
  have hB := one_add_mul_self_le_rpow_one_add (s := b / a - 1)
    (by have := div_pos hb ha; linarith) hs
  rw [add_sub_cancel, Real.div_rpow hb.le ha.le, le_div_iff₀ (Real.rpow_pos_of_pos ha s)] at hB
  have has : a ^ s = a ^ (s - 1) * a := by
    rw [← Real.rpow_add_one ha.ne']; ring_nf
  have key : (1 + s * (b / a - 1)) * a ^ s = a ^ s - s * a ^ (s - 1) * (a - b) := by
    rw [has]; field_simp; ring
  linarith

/-- Power differences at a positive base for exponents in `[0, 1]`
(He, *Sharp bounds for Boltzmann and Landau collision operators*, Proposition 2.1). -/
theorem abs_rpow_sub_rpow_le_mul_of_le_one {a b p : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |a ^ p - b ^ p| ≤ |a - b| * b ^ (p - 1) := by
  have hpow {t : ℝ} (ht : 0 < t) : t * t ^ (p - 1) = t ^ p := by
    rw [mul_comm, ← Real.rpow_add_one ht.ne', sub_add_cancel]
  have hanti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : y ^ (p - 1) ≤ x ^ (p - 1) :=
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
  rcases le_total a b with h | h
  · have h1 : a * b ^ (p - 1) ≤ a ^ p := by
      rcases ha.eq_or_lt with rfl | ha'
      · simpa using Real.rpow_nonneg le_rfl p
      · exact (mul_le_mul_of_nonneg_left (hanti ha' h) ha).trans_eq (hpow ha')
    rw [abs_of_nonpos (sub_nonpos.2 (Real.rpow_le_rpow ha h hp)), abs_of_nonpos (sub_nonpos.2 h)]
    linarith [hpow hb]
  · have h1 : a ^ p ≤ a * b ^ (p - 1) :=
      (hpow (hb.trans_le h)).symm.trans_le (mul_le_mul_of_nonneg_left (hanti hb h) ha)
    rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb.le h hp)), abs_of_nonneg (sub_nonneg.2 h)]
    linarith [hpow hb]

/-- Power differences at a positive base for exponents in `[1, 2]`
(He, *Sharp bounds for Boltzmann and Landau collision operators*, Proposition 2.1). -/
theorem abs_rpow_sub_rpow_le_mul_add_of_one_le {a b p : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    |a ^ p - b ^ p| ≤ p * (|a - b| * b ^ (p - 1) + |a - b| ^ p) := by
  have hpow (t : ℝ) (ht : 0 ≤ t) : t * t ^ (p - 1) = t ^ p := by
    by_cases h : t = 0
    · simp [h, Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [mul_comm, ← Real.rpow_add_one h, sub_add_cancel]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha hab (by linarith))),
      neg_sub, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    have h : b ^ p - a ^ p ≤ p * b ^ (p - 1) * (b - a) := by
      rcases ha.eq_or_lt with h | h
      · rw [← h, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, sub_zero, mul_right_comm,
          ← hpow b hb.le]
        simpa only [mul_assoc] using
          (le_mul_of_one_le_left (mul_nonneg hb.le (Real.rpow_nonneg hb.le (p - 1))) hp)
      · exact rpow_sub_rpow_le_mul h hab hp
    nlinarith [Real.rpow_nonneg (sub_nonneg.mpr hab) p]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hba (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    have h : a ^ (p - 1) ≤ b ^ (p - 1) + (a - b) ^ (p - 1) := by
      simpa [add_sub_cancel] using
        (Real.rpow_add_le_add_rpow hb.le (sub_nonneg.mpr hba)
          (sub_nonneg.mpr hp) (by linarith : p - 1 ≤ 1))
    calc
      a ^ p - b ^ p ≤ p * a ^ (p - 1) * (a - b) := rpow_sub_rpow_le_mul hb hba hp
      _ ≤ p * (b ^ (p - 1) + (a - b) ^ (p - 1)) * (a - b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by linarith)) (sub_nonneg.mpr hba)
      _ = _ := by rw [← hpow (a - b) (sub_nonneg.mpr hba)]; ring

/-- Proposition 2.1 of He for `0 < p ≤ 1`, with `p = 2ϖ`. -/
theorem abs_norm_rpow_sub_norm_rpow_le_mul_of_le_one
    {E : Type*} [SeminormedAddCommGroup E] {x y : E} {p : ℝ}
    (hy : 0 < ‖y‖) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |‖x‖ ^ p - ‖y‖ ^ p| ≤ ‖x - y‖ * ‖y‖ ^ (p - 1) :=
  (abs_rpow_sub_rpow_le_mul_of_le_one (norm_nonneg x) hy hp hp1).trans
    (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y) (Real.rpow_nonneg hy.le _))

/-- Proposition 2.1 of He for `1 ≤ p ≤ 2`, with `p = 2ϖ`. -/
theorem abs_norm_rpow_sub_norm_rpow_le_mul_add_of_one_le
    {E : Type*} [SeminormedAddCommGroup E] {x y : E} {p : ℝ}
    (hy : 0 < ‖y‖) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    |‖x‖ ^ p - ‖y‖ ^ p| ≤ p * (‖x - y‖ * ‖y‖ ^ (p - 1) + ‖x - y‖ ^ p) := by
  refine (abs_rpow_sub_rpow_le_mul_add_of_one_le (norm_nonneg x) hy hp hp2).trans ?_
  have h := abs_norm_sub_norm_le x y
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hy.le _))
      (Real.rpow_le_rpow (abs_nonneg _) h (by linarith))) (by linarith)

/-- Powers with exponent at most one: `(c t)^s ≤ c t^s` for `c ≥ 1`. -/
theorem mul_rpow_le_mul_rpow {c t s : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) (hs1 : s ≤ 1) :
    (c * t) ^ s ≤ c * t ^ s := by
  rw [Real.mul_rpow (by linarith) ht]
  gcongr
  exact Real.rpow_le_self_of_one_le hc hs1

/-- `c x^a → 0` as `x → 0`, `x > 0`, for `a > 0`. -/
theorem tendsto_const_mul_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ c * x ^ a) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Real.continuousAt_rpow_const 0 a (.inr ha.le)).tendsto.const_mul c).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [Real.zero_rpow ha.ne', mul_zero] at h

/-- `m^{1-θ} l^θ ≤ m + l` in `ℝ≥0∞` for `0 ≤ θ ≤ 1`. -/
theorem rpow_mul_rpow_le_add (m l : ℝ≥0∞) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    m ^ (1 - θ) * l ^ θ ≤ m + l := by
  calc m ^ (1 - θ) * l ^ θ ≤ max m l ^ (1 - θ) * max m l ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow (le_max_left _ _) (by linarith))
          (ENNReal.rpow_le_rpow (le_max_right _ _) hθ0)
    _ = max m l := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hθ0, sub_add_cancel,
          ENNReal.rpow_one]
    _ ≤ m + l := max_le le_self_add le_add_self

end PDEResLib
