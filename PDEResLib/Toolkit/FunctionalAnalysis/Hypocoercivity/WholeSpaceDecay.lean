import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Algebraic decay on `ℝ^d`: derivative gains, `L^q` data and sources

On `ℝ^d` the hypocoercive estimate holds mode by mode with the rate `λM(ξ) ≍ ρ(ξ) =
|ξ|²/(1 + |ξ|²)` (`Modes.lean`): `‖ĝ(t, ξ)‖² ≤ C e^{-2ctρ(ξ)} ‖f̂(ξ)‖²`. Integrating in `ξ` with the
weight `|ξ|^{2m}` (`m` derivatives) gives the **L^q–L² decay rates** of hypocoercive equations
([Duan11, (1.14)–(1.15)]):

  `‖∇^m g(t)‖² ≲ t^{-2σ_{q,m}} (low-frequency data in L^q) + e^{-ct} ‖∇^m f‖²`,
  `σ_{q,m} = d/2 (1/q - 1/2) + m/2`,   `1 ≤ q ≤ 2`.

The solution is measured in `L²` throughout (this is `L²` hypocoercivity); `q` only describes the
data at low frequencies. The file works on the Fourier side with `F = ‖f̂‖²`, so it applies to
any Hilbert-space-valued modes.

## Main results

* `integral_norm_rpow_mul_exp_neg_mul_sq`: `∫ |ξ|^a e^{-b|ξ|²} dξ = gaussMoment · b^{-(d+a)/2}`;
* `decayIntegral_le`: the split into the heat-kernel low frequencies and exponentially decaying
  high frequencies;
* `decayIntegral_le_of_le` (`q = 1`, rate `t^{-d/2-m}`), `decayIntegral_le_of_lintegral_rpow`
  (`1 < q < 2`, Hölder on the unit ball), `decayIntegral_le_of_l2` (`q = 2`, rate `t^{-m}`),
  `decayIntegral_le_of_le_of_nonneg` (bounded for short times);
* `lintegral_weight_le_of_duhamel`: the Duhamel term, as a time integral of decay integrals.

The per-mode estimate with a source is `GelfandTriple.MemW.entropy_le_exp_of_absorb`
(`Toolkit/PDE/Hypocoercivity/EntropyDecay.lean`).

## References

* [DMS15] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations
  conserving mass*, Trans. Amer. Math. Soc. 367 (2015) 3807–3828.
* [Duan11] R. Duan, *Hypocoercivity of linear degenerately dissipative kinetic equations*,
  Nonlinearity 24 (2011) 2165–2189.

## Tags

hypocoercivity, decay rates, Fourier modes, heat kernel, Duhamel formula
-/

open MeasureTheory Real Set Metric Module
open scoped ENNReal

noncomputable section

namespace Hypocoercivity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The constant in `∫ ‖ξ‖^a e^{-b‖ξ‖²} dξ = gaussMoment V a · b^{-(d+a)/2}`, `d = dim V`. -/
def gaussMoment (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (a : ℝ) : ℝ :=
  finrank ℝ V * (volume : Measure V).real (ball 0 1) * (1 / 2) * Gamma ((finrank ℝ V + a) / 2)

/-- The Gaussian moments are nonnegative. -/
theorem gaussMoment_nonneg (a : ℝ) (ha : 0 ≤ a) : 0 ≤ gaussMoment V a := by
  unfold gaussMoment
  have : 0 ≤ Gamma ((finrank ℝ V + a) / 2) := Gamma_nonneg_of_nonneg (by positivity)
  positivity

section GaussianMoment

variable [Nontrivial V]

omit [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The radial profile `y ↦ y^(d-1) • (y^a e^{-b y²})` combines into one power. -/
private theorem radial_profile_eq [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a b y : ℝ} (hy : 0 < y) :
    y ^ (finrank ℝ V - 1) • (y ^ a * rexp (-b * y ^ 2)) =
      y ^ ((finrank ℝ V : ℝ) - 1 + a) * rexp (-b * y ^ (2 : ℝ)) := by
  have hd : 1 ≤ finrank ℝ V := Module.finrank_pos
  rw [smul_eq_mul, ← mul_assoc, ← rpow_natCast, ← rpow_add hy, rpow_two]
  congr 2
  push_cast [Nat.cast_sub hd]
  ring

/-- The function `‖ξ‖^a exp (-b ‖ξ‖²)` is integrable for `a ≥ 0` and `b > 0`. -/
theorem integrable_norm_rpow_mul_exp_neg_mul_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Integrable (fun ξ : V ↦ ‖ξ‖ ^ a * rexp (-b * ‖ξ‖ ^ 2)) := by
  refine (integrable_fun_norm_addHaar volume (f := fun y ↦ y ^ a * rexp (-b * y ^ 2))).2 ?_
  have hd : (1 : ℝ) ≤ finrank ℝ V := by exact_mod_cast Module.finrank_pos
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := (finrank ℝ V : ℝ) - 1 + a)
    (by linarith) zero_lt_two hb).congr_fun (fun y hy ↦ (radial_profile_eq hy).symm)
    measurableSet_Ioi

/-- **Weighted Gaussian integral on `ℝ^d`.** -/
theorem integral_norm_rpow_mul_exp_neg_mul_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∫ ξ : V, ‖ξ‖ ^ a * rexp (-b * ‖ξ‖ ^ 2) =
      gaussMoment V a * b ^ (-((finrank ℝ V : ℝ) + a) / 2) := by
  have hd : (1 : ℝ) ≤ finrank ℝ V := by exact_mod_cast Module.finrank_pos
  rw [integral_fun_norm_addHaar volume (fun y ↦ y ^ a * rexp (-b * y ^ 2)),
    setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ radial_profile_eq hy),
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) hb]
  unfold gaussMoment
  rw [nsmul_eq_mul, smul_eq_mul]
  have : ((finrank ℝ V : ℝ) - 1 + a + 1) = finrank ℝ V + a := by ring
  rw [this]
  ring

end GaussianMoment

/-! ### The decay integral -/

section DecayIntegral

/-- The low-frequency rate `ρ(ξ) = |ξ|² / (1 + |ξ|²)` of hypocoercivity on `ℝ^d`. -/
def lowRate {W : Type*} [NormedAddCommGroup W] (ξ : W) : ℝ := ‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)

/-- The weighted decay integral `∫ |ξ|^{2m} e^{-2cτρ(ξ)} F(ξ) dξ`. For `F = ‖f̂‖²` it bounds
`‖|ξ|^m ĝ(τ)‖²_{L²}` when every mode decays like `‖ĝ(τ, ξ)‖ ≤ e^{-cτρ(ξ)} ‖f̂(ξ)‖`. -/
def decayIntegral (m c τ : ℝ) (F : V → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-(2 * (c * τ * lowRate ξ)))) * F ξ

/-- Low frequencies decay like the heat kernel, high frequencies exponentially. -/
theorem exp_lowRate_le {W : Type*} [NormedAddCommGroup W] {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (ξ : W) :
    rexp (-(2 * (c * τ * lowRate ξ))) ≤
      (closedBall (0 : W) 1).indicator (fun ξ ↦ rexp (-(c * τ) * ‖ξ‖ ^ 2)) ξ +
        rexp (-(c * τ)) := by
  have h1r : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hct : 0 ≤ c * τ := mul_nonneg hc hτ
  by_cases hr : ‖ξ‖ ≤ 1
  · have hmem : ξ ∈ closedBall (0 : W) 1 := mem_closedBall_zero_iff.2 hr
    rw [indicator_of_mem hmem]
    have hr2 : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
    have hρ : ‖ξ‖ ^ 2 / 2 ≤ lowRate ξ := by
      unfold lowRate
      rw [div_le_div_iff₀ two_pos h1r]
      nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg ‖ξ‖)]
    have : rexp (-(2 * (c * τ * lowRate ξ))) ≤ rexp (-(c * τ) * ‖ξ‖ ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hρ hct])
    linarith [Real.exp_pos (-(c * τ))]
  · have hmem : ξ ∉ closedBall (0 : W) 1 := fun h ↦ hr (mem_closedBall_zero_iff.1 h)
    simp only [indicator, hmem, ite_false, zero_add]
    push Not at hr
    have hρ : 1 / 2 ≤ lowRate ξ := by
      unfold lowRate
      rw [div_le_div_iff₀ two_pos h1r]
      nlinarith
    exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hρ hct])

/-- **Splitting the decay integral.** The low frequencies `|ξ| ≤ 1` carry the heat-kernel weight
`|ξ|^{2m} e^{-cτ|ξ|²}`; the high frequencies decay like `e^{-cτ}`. -/
theorem decayIntegral_le {m c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ) {F : V → ℝ≥0∞}
    (hF : AEMeasurable F) :
    decayIntegral m c τ F ≤
      (∫⁻ ξ in closedBall (0 : V) 1, ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-(c * τ) * ‖ξ‖ ^ 2)) *
        F ξ) + ENNReal.ofReal (rexp (-(c * τ))) * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * m)) * F ξ := by
  have hpt : ∀ ξ : V, ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-(2 * (c * τ * lowRate ξ)))) * F ξ ≤
      (closedBall (0 : V) 1).indicator (fun ξ ↦ ENNReal.ofReal
        (‖ξ‖ ^ (2 * m) * rexp (-(c * τ) * ‖ξ‖ ^ 2)) * F ξ) ξ +
      ENNReal.ofReal (rexp (-(c * τ))) * (ENNReal.ofReal (‖ξ‖ ^ (2 * m)) * F ξ) := by
    intro ξ
    have hw : 0 ≤ ‖ξ‖ ^ (2 * m) := rpow_nonneg (norm_nonneg _) _
    have h := mul_le_mul_of_nonneg_left (exp_lowRate_le hc hτ ξ) hw
    have hhi : ENNReal.ofReal (rexp (-(c * τ))) * (ENNReal.ofReal (‖ξ‖ ^ (2 * m)) * F ξ) =
        ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-(c * τ))) * F ξ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (rexp _)]
    rw [hhi]
    by_cases hmem : ξ ∈ closedBall (0 : V) 1
    · rw [indicator_of_mem hmem] at h ⊢
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      gcongr
      linarith
    · simp only [indicator, hmem, ite_false, zero_add] at h ⊢
      gcongr
  calc decayIntegral m c τ F ≤ ∫⁻ ξ, ((closedBall (0 : V) 1).indicator (fun ξ ↦ ENNReal.ofReal
        (‖ξ‖ ^ (2 * m) * rexp (-(c * τ) * ‖ξ‖ ^ 2)) * F ξ) ξ +
      ENNReal.ofReal (rexp (-(c * τ))) * (ENNReal.ofReal (‖ξ‖ ^ (2 * m)) * F ξ)) :=
        lintegral_mono hpt
    _ = _ := by
      have hmeas : AEMeasurable fun ξ : V ↦
          ENNReal.ofReal (rexp (-(c * τ))) * (ENNReal.ofReal (‖ξ‖ ^ (2 * m)) * F ξ) :=
        ((show AEMeasurable fun ξ : V ↦ ENNReal.ofReal (‖ξ‖ ^ (2 * m)) by fun_prop).mul
          hF).const_mul _
      rw [lintegral_add_right' _ hmeas, lintegral_indicator measurableSet_closedBall,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end DecayIntegral

/-! ### Low frequencies: three kinds of data -/

section LowFrequency

/-- The heat-kernel weight `w(ξ) = |ξ|^{2m} e^{-b|ξ|²}`. -/
private theorem heatWeight_nonneg {W : Type*} [NormedAddCommGroup W] (m b : ℝ) (ξ : W) :
    0 ≤ ‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2) :=
  mul_nonneg (rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le

/-- On the unit ball the heat-kernel weight is at most one. -/
theorem heatWeight_le_one {W : Type*} [NormedAddCommGroup W] {m b : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b)
    {ξ : W} (hξ : ξ ∈ closedBall (0 : W) 1) : ‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2) ≤ 1 := by
  have hr := mem_closedBall_zero_iff.1 hξ
  have h1 : ‖ξ‖ ^ (2 * m) ≤ 1 := rpow_le_one (norm_nonneg _) hr (by positivity)
  have h2 : rexp (-b * ‖ξ‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖ξ‖])
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

/-- **`L^∞` low-frequency data, short times.** The low-frequency part is at most `M² |B₁|`. -/
theorem setLIntegral_heatWeight_le_of_bounded {m b : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b)
    {F : V → ℝ≥0∞} {M : ℝ≥0∞} (hM : ∀ ξ ∈ closedBall (0 : V) 1, F ξ ≤ M) :
    ∫⁻ ξ in closedBall (0 : V) 1, ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2)) * F ξ ≤
      M * volume (closedBall (0 : V) 1) := by
  calc _ ≤ ∫⁻ _ in closedBall (0 : V) 1, M :=
        setLIntegral_mono' measurableSet_closedBall fun ξ hξ ↦ by
          calc ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2)) * F ξ ≤ 1 * M := by
                gcongr
                · exact ENNReal.ofReal_le_one.2 (heatWeight_le_one hm hb hξ)
                · exact hM ξ hξ
            _ = M := one_mul M
    _ = _ := by rw [setLIntegral_const]

/-- `x^m e^{-x} ≤ (m/e)^m` for `x, m ≥ 0`. -/
theorem rpow_mul_exp_neg_le {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    x ^ m * rexp (-x) ≤ (m / rexp 1) ^ m := by
  rcases hm.eq_or_lt with rfl | hm
  · simp [Real.exp_le_one_iff.2 (neg_nonpos.2 hx)]
  have h := Real.add_one_le_exp (x / m - 1)
  rw [sub_add_cancel] at h
  have h' : (x / m) ^ m ≤ rexp (x / m - 1) ^ m :=
    rpow_le_rpow (div_nonneg hx hm.le) h hm.le
  rw [← Real.exp_mul, div_rpow hx hm.le] at h'
  have he : rexp ((x / m - 1) * m) = rexp x * rexp (-m) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [he, div_le_iff₀ (rpow_pos_of_pos hm m)] at h'
  rw [div_rpow hm.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul, le_div_iff₀ (Real.exp_pos _)]
  have key : rexp x * rexp (-m) * m ^ m * rexp (-x) * rexp m = m ^ m := by
    rw [show rexp x * rexp (-m) * m ^ m * rexp (-x) * rexp m =
      m ^ m * (rexp x * rexp (-x)) * (rexp (-m) * rexp m) by ring, ← Real.exp_add,
      ← Real.exp_add]
    simp
  calc x ^ m * rexp (-x) * rexp m ≤ rexp x * rexp (-m) * m ^ m * rexp (-x) * rexp m := by
        gcongr
    _ = m ^ m := key

/-- The heat-kernel weight is at most `(m/(e b))^m`. -/
theorem heatWeight_le {W : Type*} [NormedAddCommGroup W] {m b : ℝ} (hm : 0 ≤ m) (hb : 0 < b)
    (ξ : W) : ‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2) ≤ (m / (rexp 1 * b)) ^ m := by
  have h := rpow_mul_exp_neg_le (x := b * ‖ξ‖ ^ 2) (by positivity) hm
  have h2 : (b * ‖ξ‖ ^ 2) ^ m = b ^ m * ‖ξ‖ ^ (2 * m) := by
    rw [mul_rpow hb.le (sq_nonneg _), rpow_mul (norm_nonneg _), rpow_two]
  rw [h2] at h
  rw [div_mul_eq_div_div, div_rpow (div_nonneg hm (Real.exp_pos 1).le) hb.le,
    le_div_iff₀ (rpow_pos_of_pos hb m)]
  calc ‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2) * b ^ m =
      b ^ m * ‖ξ‖ ^ (2 * m) * rexp (-(b * ‖ξ‖ ^ 2)) := by rw [neg_mul]; ring
    _ ≤ _ := h

/-- **`L²` low-frequency data.** The weight gains `(cτ)^{-m}` with no integrability gain. -/
theorem setLIntegral_heatWeight_le_of_l2 {m b : ℝ} (hm : 0 ≤ m) (hb : 0 < b) (F : V → ℝ≥0∞) :
    ∫⁻ ξ in closedBall (0 : V) 1, ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2)) * F ξ ≤
      ENNReal.ofReal ((m / (rexp 1 * b)) ^ m) * ∫⁻ ξ in closedBall (0 : V) 1, F ξ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ξ ↦ by gcongr; exact heatWeight_le hm hb ξ

variable [Nontrivial V]

/-- The lower integral of the heat-kernel weight over `ℝ^d`. -/
theorem lintegral_heatWeight {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∫⁻ ξ : V, ENNReal.ofReal (‖ξ‖ ^ a * rexp (-b * ‖ξ‖ ^ 2)) =
      ENNReal.ofReal (gaussMoment V a * b ^ (-((finrank ℝ V : ℝ) + a) / 2)) := by
  rw [← integral_norm_rpow_mul_exp_neg_mul_sq ha hb]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_mul_exp_neg_mul_sq ha hb)
    (Filter.Eventually.of_forall fun ξ ↦ mul_nonneg (rpow_nonneg (norm_nonneg _) _)
      (Real.exp_pos _).le)).symm

/-- **`L^∞` low-frequency data (`q = 1`).** If `F ≤ M` on the unit ball, the low-frequency part
decays like `(cτ)^{-(d+2m)/2}`, i.e. `‖|ξ|^m ĝ‖² ≲ M t^{-d/2-m}`. -/
theorem setLIntegral_heatWeight_le_of_le {m b : ℝ} (hm : 0 ≤ m) (hb : 0 < b)
    {F : V → ℝ≥0∞} {M : ℝ≥0∞} (hM : ∀ ξ ∈ closedBall (0 : V) 1, F ξ ≤ M) :
    ∫⁻ ξ in closedBall (0 : V) 1, ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2)) * F ξ ≤
      M * ENNReal.ofReal (gaussMoment V (2 * m) * b ^ (-((finrank ℝ V : ℝ) + 2 * m) / 2)) := by
  rw [← lintegral_heatWeight (by positivity) hb, ← lintegral_const_mul M (by fun_prop)]
  calc _ ≤ ∫⁻ ξ in closedBall (0 : V) 1, M * ENNReal.ofReal
        (‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2)) :=
        setLIntegral_mono' measurableSet_closedBall fun ξ hξ ↦ by
          rw [mul_comm]; gcongr; exact hM ξ hξ
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **`L^p` low-frequency data (`1 < q < 2`).** With `P = q'/2 ∈ (1, ∞)` and its conjugate `Q`,
Hölder's inequality on the unit ball gives the factor `‖F‖_{L^P(B₁)}` times
`(∫ |ξ|^{2mQ} e^{-Qb|ξ|²})^{1/Q} = (gaussMoment · (Qb)^{-(d+2mQ)/2})^{1/Q}`, i.e. the rate
`b^{-d/(2Q) - m}` with `d/(2Q) = d(1/q - 1/2)`. -/
theorem setLIntegral_heatWeight_le_of_lintegral_rpow {m b P Q : ℝ} (hm : 0 ≤ m) (hb : 0 < b)
    (hPQ : P.HolderConjugate Q) {F : V → ℝ≥0∞} (hF : AEMeasurable F) :
    ∫⁻ ξ in closedBall (0 : V) 1, ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2)) * F ξ ≤
      (∫⁻ ξ in closedBall (0 : V) 1, F ξ ^ P) ^ (1 / P) *
        ENNReal.ofReal (gaussMoment V (2 * m * Q) *
          (Q * b) ^ (-((finrank ℝ V : ℝ) + 2 * m * Q) / 2)) ^ (1 / Q) := by
  have hQ : 0 < Q := hPQ.symm.pos
  have hw : AEMeasurable (fun ξ : V ↦ ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2)))
      (volume.restrict (closedBall (0 : V) 1)) := by fun_prop
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq _ hPQ hF.restrict hw
  simp only [Pi.mul_apply] at hH
  calc _ = ∫⁻ ξ in closedBall (0 : V) 1,
        F ξ * ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2)) :=
        lintegral_congr fun ξ ↦ mul_comm _ _
    _ ≤ _ := hH
    _ ≤ _ := by
      gcongr
      calc ∫⁻ ξ in closedBall (0 : V) 1, ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-b * ‖ξ‖ ^ 2)) ^ Q
          = ∫⁻ ξ in closedBall (0 : V) 1,
              ENNReal.ofReal (‖ξ‖ ^ (2 * m * Q) * rexp (-(Q * b) * ‖ξ‖ ^ 2)) := by
            refine lintegral_congr fun ξ ↦ ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (heatWeight_nonneg m b ξ) hQ.le,
              mul_rpow (rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le,
              ← rpow_mul (norm_nonneg _), ← Real.exp_mul]
            congr 3; ring
        _ ≤ ∫⁻ ξ : V, ENNReal.ofReal (‖ξ‖ ^ (2 * m * Q) * rexp (-(Q * b) * ‖ξ‖ ^ 2)) :=
            setLIntegral_le_lintegral _ _
        _ = _ := lintegral_heatWeight (by positivity) (by positivity)

end LowFrequency

/-! ### Decay rates on `ℝ^d` and the Duhamel term -/

section Rates

variable [Nontrivial V] {m c τ : ℝ} {F : V → ℝ≥0∞}

/-- **Rate for `L^∞` low-frequency data (`q = 1`).** If `F ≤ M` on the unit ball,
`decayIntegral m c τ F ≤ M · gaussMoment · (cτ)^{-(d+2m)/2} + e^{-cτ} ∫ |ξ|^{2m} F`. For
`F = ‖f̂‖²` and `M = ‖f‖²_{L¹_x}` this is `‖∇^m g(τ)‖² ≲ τ^{-d/2-m}‖f‖²_{L¹} + e^{-cτ}‖∇^m f‖²`. -/
theorem decayIntegral_le_of_le (hm : 0 ≤ m) (hc : 0 < c) (hτ : 0 < τ) (hF : AEMeasurable F)
    {M : ℝ≥0∞} (hM : ∀ ξ ∈ closedBall (0 : V) 1, F ξ ≤ M) :
    decayIntegral m c τ F ≤
      M * ENNReal.ofReal (gaussMoment V (2 * m) * (c * τ) ^ (-((finrank ℝ V : ℝ) + 2 * m) / 2)) +
        ENNReal.ofReal (rexp (-(c * τ))) * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * m)) * F ξ :=
  (decayIntegral_le hc.le hτ.le hF).trans
    (add_le_add (setLIntegral_heatWeight_le_of_le hm (mul_pos hc hτ) hM) le_rfl)

/-- **Rate for `L^q` low-frequency data (`1 < q < 2`).** With `P = q'/2` and `Q` conjugate,
the low frequencies decay like `(Qcτ)^{-d/(2Q)-m}`, `d/(2Q) = d(1/q - 1/2)`. -/
theorem decayIntegral_le_of_lintegral_rpow (hm : 0 ≤ m) (hc : 0 < c) (hτ : 0 < τ)
    (hF : AEMeasurable F) {P Q : ℝ} (hPQ : P.HolderConjugate Q) :
    decayIntegral m c τ F ≤
      (∫⁻ ξ in closedBall (0 : V) 1, F ξ ^ P) ^ (1 / P) *
        ENNReal.ofReal (gaussMoment V (2 * m * Q) *
          (Q * (c * τ)) ^ (-((finrank ℝ V : ℝ) + 2 * m * Q) / 2)) ^ (1 / Q) +
        ENNReal.ofReal (rexp (-(c * τ))) * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * m)) * F ξ :=
  (decayIntegral_le hc.le hτ.le hF).trans
    (add_le_add (setLIntegral_heatWeight_le_of_lintegral_rpow hm (mul_pos hc hτ) hPQ hF) le_rfl)

omit [Nontrivial V] in
/-- **Rate for `L²` data (`q = 2`).** Only the derivative gain remains: `(m/(e cτ))^m`. -/
theorem decayIntegral_le_of_l2 (hm : 0 ≤ m) (hc : 0 < c) (hτ : 0 < τ) (hF : AEMeasurable F) :
    decayIntegral m c τ F ≤
      ENNReal.ofReal ((m / (rexp 1 * (c * τ))) ^ m) * (∫⁻ ξ in closedBall (0 : V) 1, F ξ) +
        ENNReal.ofReal (rexp (-(c * τ))) * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * m)) * F ξ :=
  (decayIntegral_le hc.le hτ.le hF).trans
    (add_le_add (setLIntegral_heatWeight_le_of_l2 hm (mul_pos hc hτ) F) le_rfl)

omit [Nontrivial V] in
/-- **Short times, `L^∞` low-frequency data.** No singularity at `τ = 0`: this is the bound to
use near `s = t` in the Duhamel term. -/
theorem decayIntegral_le_of_le_of_nonneg (hm : 0 ≤ m) (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (hF : AEMeasurable F) {M : ℝ≥0∞} (hM : ∀ ξ ∈ closedBall (0 : V) 1, F ξ ≤ M) :
    decayIntegral m c τ F ≤ M * volume (closedBall (0 : V) 1) +
      ENNReal.ofReal (rexp (-(c * τ))) * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * m)) * F ξ :=
  (decayIntegral_le hc hτ hF).trans
    (add_le_add (setLIntegral_heatWeight_le_of_bounded hm (mul_nonneg hc hτ) hM) le_rfl)

end Rates

section Duhamel

/-- **The Duhamel term on `ℝ^d`.** Suppose every mode of `g(t)` obeys the hypocoercive estimate
with a source,

  `G(ξ) ≤ e^{-2ctρ(ξ)} F(ξ) + ∫₀ᵗ e^{-2c(t-s)ρ(ξ)} H(s, ξ) ds`

(`G = ‖ĝ(t)‖²`, `F` the data, `H(s)` the source in the dual dissipation norm). Then the weighted
`L²` norm is the decay integral of the data plus the time integral of the decay integrals of the
source; each is then bounded by `decayIntegral_le_of_le` and its variants, at time `t - s`. -/
theorem lintegral_weight_le_of_duhamel {m c t : ℝ} {G F : V → ℝ≥0∞} {H : ℝ → V → ℝ≥0∞}
    (hF : AEMeasurable F)
    (hH : AEMeasurable (fun p : V × ℝ ↦ H p.2 p.1) (volume.prod (volume.restrict (Ioc 0 t))))
    (hG : ∀ ξ, G ξ ≤ ENNReal.ofReal (rexp (-(2 * (c * t * lowRate ξ)))) * F ξ +
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (rexp (-(2 * (c * (t - s) * lowRate ξ)))) * H s ξ) :
    ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * m)) * G ξ ≤
      decayIntegral m c t F + ∫⁻ s in Ioc 0 t, decayIntegral m c (t - s) (H s) := by
  have hw : ∀ ξ : V, ∀ a : ℝ, ENNReal.ofReal (‖ξ‖ ^ (2 * m)) * ENNReal.ofReal (rexp a) =
      ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp a) := fun ξ a ↦
    (ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg _) _)).symm
  have hk : AEMeasurable (fun p : V × ℝ ↦ ENNReal.ofReal (‖p.1‖ ^ (2 * m) *
      rexp (-(2 * (c * (t - p.2) * lowRate p.1)))) * H p.2 p.1)
      (volume.prod (volume.restrict (Ioc 0 t))) := by
    refine AEMeasurable.mul ?_ hH
    unfold lowRate
    fun_prop
  have hA : AEMeasurable fun ξ : V ↦ ENNReal.ofReal
      (‖ξ‖ ^ (2 * m) * rexp (-(2 * (c * t * lowRate ξ)))) * F ξ :=
    (show AEMeasurable fun ξ : V ↦ ENNReal.ofReal
      (‖ξ‖ ^ (2 * m) * rexp (-(2 * (c * t * lowRate ξ)))) by unfold lowRate; fun_prop).mul hF
  calc ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * m)) * G ξ
      ≤ ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ (2 * m) * rexp (-(2 * (c * t * lowRate ξ)))) * F ξ +
          ∫⁻ s in Ioc 0 t, ENNReal.ofReal
            (‖ξ‖ ^ (2 * m) * rexp (-(2 * (c * (t - s) * lowRate ξ)))) * H s ξ) :=
        lintegral_mono fun ξ ↦ (mul_le_mul_right (hG ξ) _).trans_eq (by
          rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hw]
          congr 1
          refine lintegral_congr fun s ↦ ?_
          rw [← mul_assoc, hw])
    _ = decayIntegral m c t F + ∫⁻ ξ, ∫⁻ s in Ioc 0 t, ENNReal.ofReal
          (‖ξ‖ ^ (2 * m) * rexp (-(2 * (c * (t - s) * lowRate ξ)))) * H s ξ := by
        rw [lintegral_add_left' hA]
        rfl
    _ = _ := by
        rw [lintegral_lintegral_swap hk]
        rfl

end Duhamel

end Hypocoercivity
