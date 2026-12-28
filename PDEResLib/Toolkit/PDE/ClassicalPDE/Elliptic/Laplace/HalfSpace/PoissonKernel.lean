import PDEResLib.Toolkit.Calculus.Integration.IntegralOneAddNormSqRpow
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Poisson kernel of the half-space

Let `E` be a finite-dimensional real inner product space of dimension `n`, with Lebesgue
measure, and `E × (0, ∞)` the upper half-space (points `(x, z)`, see `HalfSpace/Reflection.lean`).
The **Poisson kernel** of the half-space (Evans §2.2.4) is

  `P_z(x) = c_n z / (‖x‖² + z²)^{(n+1)/2}`,  `c_n = Γ((n+1)/2) / π^{(n+1)/2} = 2 / ((n+1) α(n+1))`,

`α(n+1)` the volume of the unit ball of `ℝ^{n+1}`; in Evans' notation
`K((x, z), y) = P_z(x − y)`. The Poisson integral `u(x, z) = (P_z ∗ g)(x)` is studied in
`HalfSpace/PoissonIntegral.lean`, where the semigroup law `P_z ∗ P_w = P_{z+w}` is also proved.

## Main definitions

* `PDEResLib.Laplace.halfSpacePoissonConst n`: the normalising constant `c_n`.
* `PDEResLib.Laplace.halfSpacePoissonKernel E z x`: the kernel `P_z(x)`.
* `PDEResLib.Laplace.poissonWeight n z t`: the subordination weight `A_z(t)`.

## Main results

* `halfSpacePoissonConst_eq_two_div`: Evans' form `c_n = 2 / ((n+1) α(n+1))` of the constant.
* `halfSpacePoissonKernel_pos`, `halfSpacePoissonKernel_neg`,
  `halfSpacePoissonKernel_linearIsometryEquiv`, `halfSpacePoissonKernel_smul` (scaling
  `P_{rz}(r x) = r^{−n} P_z(x)`), `continuous_halfSpacePoissonKernel`,
  `measurable_halfSpacePoissonKernel_uncurry`.
* Bounds: `halfSpacePoissonKernel_le` (`P_z ≤ c_n / zⁿ`),
  `halfSpacePoissonKernel_le_div_norm_pow` (`P_z(x) ≤ c_n z / ‖x‖^{n+1}`),
  `exists_halfSpacePoissonKernel_le_mul_of_le_norm` (an integrable tail bound uniform in `z`).
* `integrable_halfSpacePoissonKernel`, `memLp_halfSpacePoissonKernel`, and **unit mass**
  `integral_halfSpacePoissonKernel`: `∫ P_z = 1`.
* `integral_subordination`, `halfSpacePoissonKernel_eq_integral` (Gamma subordination
  `P_z(x) = ∫_0^∞ A_z(t) e^{−t‖x‖²} dt`) and `fourier_halfSpacePoissonKernel`:
  `𝓕 P_z (ξ) = e^{−2π z ‖ξ‖}`.

## Implementation notes

* **Basis-free.** The kernel only depends on `‖x‖` and on `n = finrank ℝ E`.
* **Unit mass.** The scaling law reduces `∫ P_z` to `∫ P_1 = c_n ∫ (1 + ‖v‖²)^{−(n+1)/2}`, which is
  `c_n π^{n/2} Γ(1/2) / Γ((n+1)/2) = 1` by `OneAddNormSqIntegral.integral_rpow_neg_one_add_norm_sq`.
* **Fourier transform.** Gamma subordination, Fubini, the Gaussian Fourier transform on `E`, and
  the subordination identity, proved with the substitution `v = s − c/s`
  (`integral_exp_neg_sub_div_sq`).
-/

open MeasureTheory FourierTransform Module Set
open scoped ENNReal RealInnerProductSpace Real

noncomputable section

namespace PDEResLib.Laplace

/-! ### The kernel -/

/-- The normalising constant `c_n = Γ((n+1)/2) / π^{(n+1)/2}` of the Poisson kernel of the
half-space `E × (0, ∞)`, `n = dim E`. -/
def halfSpacePoissonConst (n : ℕ) : ℝ := Real.Gamma ((n + 1 : ℝ) / 2) / π ^ ((n + 1 : ℝ) / 2)

/-- `halfSpacePoissonConst n` is positive. -/
theorem halfSpacePoissonConst_pos (n : ℕ) : 0 < halfSpacePoissonConst n :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity)

/-- **Evans' form of the constant**: `c_n = 2 / ((n + 1) α(n + 1))`, `α(n+1)` the volume of the
unit ball of any real inner product space `F` of dimension `n + 1`. -/
theorem halfSpacePoissonConst_eq_two_div {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    (hF : finrank ℝ F = n + 1) :
    halfSpacePoissonConst n = 2 / ((n + 1) * volume.real (Metric.ball (0 : F) 1)) := by
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  have hs : (0 : ℝ) < (n + 1 : ℝ) / 2 := by positivity
  have hΓ : 0 < Real.Gamma ((n + 1 : ℝ) / 2) := Real.Gamma_pos_of_pos hs
  have hπ : √π ^ (n + 1) = π ^ ((n + 1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    push_cast; ring_nf
  rw [measureReal_def, InnerProductSpace.volume_ball, hF, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity), hπ]
  push_cast
  rw [Real.Gamma_add_one hs.ne', halfSpacePoissonConst]
  have : 0 < π ^ ((n + 1 : ℝ) / 2) := by positivity
  field_simp

/-- The **Poisson kernel** of the half-space `E × (0, ∞)`,
`P_z(x) = c_n z / (‖x‖² + z²)^{(n+1)/2}` with `c_n = Γ((n+1)/2) / π^{(n+1)/2}`, `n = dim E`. -/
def halfSpacePoissonKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : ℝ)
    (x : E) : ℝ :=
  halfSpacePoissonConst (finrank ℝ E) * z / (‖x‖ ^ 2 + z ^ 2) ^ ((finrank ℝ E + 1 : ℝ) / 2)

/-- `(a²)^{(n+1)/2} = a^{n+1}` for `a ≥ 0`. -/
private theorem sq_rpow_succ_div_two {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (a ^ 2) ^ ((n + 1 : ℝ) / 2) = a ^ (n + 1) := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  have h : ((2 : ℕ) : ℝ) * ((n + 1 : ℝ) / 2) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h, Real.rpow_natCast]

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `P_z ≥ 0` for `z ≥ 0`. -/
theorem halfSpacePoissonKernel_nonneg {z : ℝ} (hz : 0 ≤ z) (x : E) :
    0 ≤ halfSpacePoissonKernel E z x :=
  div_nonneg (mul_nonneg (halfSpacePoissonConst_pos _).le hz) (Real.rpow_nonneg (by positivity) _)

/-- `P_z > 0` for `z > 0`. -/
theorem halfSpacePoissonKernel_pos {z : ℝ} (hz : 0 < z) (x : E) :
    0 < halfSpacePoissonKernel E z x :=
  div_pos (mul_pos (halfSpacePoissonConst_pos _) hz) (Real.rpow_pos_of_pos (by positivity) _)

/-- The kernel formula vanishes on the boundary `z = 0`. -/
theorem halfSpacePoissonKernel_zero_left (x : E) : halfSpacePoissonKernel E 0 x = 0 := by
  rw [halfSpacePoissonKernel, mul_zero, zero_div]

/-- `P_z` is even. -/
theorem halfSpacePoissonKernel_neg (z : ℝ) (x : E) :
    halfSpacePoissonKernel E z (-x) = halfSpacePoissonKernel E z x := by
  rw [halfSpacePoissonKernel, norm_neg, halfSpacePoissonKernel]

/-- `P_z(x − y) = P_z(y − x)`. -/
theorem halfSpacePoissonKernel_sub_comm (z : ℝ) (x y : E) :
    halfSpacePoissonKernel E z (x - y) = halfSpacePoissonKernel E z (y - x) := by
  rw [← neg_sub, halfSpacePoissonKernel_neg]

/-- The Poisson kernel is invariant under linear isometries: `P_z(L x) = P_z(x)`. -/
theorem halfSpacePoissonKernel_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] (L : E ≃ₗᵢ[ℝ] E') (z : ℝ) (x : E) :
    halfSpacePoissonKernel E' z (L x) = halfSpacePoissonKernel E z x := by
  simp only [halfSpacePoissonKernel, L.norm_map, ← L.toLinearEquiv.finrank_eq]

/-- **Scaling**: `P_{rz}(r x) = r^{−n} P_z(x)` for `r > 0`. -/
theorem halfSpacePoissonKernel_smul {r : ℝ} (hr : 0 < r) (z : ℝ) (x : E) :
    halfSpacePoissonKernel E (r * z) (r • x) =
      (r ^ finrank ℝ E)⁻¹ * halfSpacePoissonKernel E z x := by
  unfold halfSpacePoissonKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    show (r * ‖x‖) ^ 2 + (r * z) ^ 2 = r ^ 2 * (‖x‖ ^ 2 + z ^ 2) by ring,
    Real.mul_rpow (sq_nonneg r) (by positivity), sq_rpow_succ_div_two hr.le, pow_succ]
  have : 0 < (‖x‖ ^ 2 + z ^ 2) ^ ((finrank ℝ E + 1 : ℝ) / 2) ∨
      (‖x‖ ^ 2 + z ^ 2) ^ ((finrank ℝ E + 1 : ℝ) / 2) = 0 :=
    (Real.rpow_nonneg (by positivity) _).lt_or_eq'
  rcases this with h | h
  · field_simp
  · simp [h]

/-- `P_z(x) = c_n z / √(‖x‖² + z²)^{n+1}`. -/
theorem halfSpacePoissonKernel_eq_div_sqrt_pow (z : ℝ) (x : E) :
    halfSpacePoissonKernel E z x =
      halfSpacePoissonConst (finrank ℝ E) * z / √(‖x‖ ^ 2 + z ^ 2) ^ (finrank ℝ E + 1) := by
  rw [halfSpacePoissonKernel, ← sq_rpow_succ_div_two (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

/-- `P_z ≤ c_n / zⁿ` for `z > 0`. -/
theorem halfSpacePoissonKernel_le {z : ℝ} (hz : 0 < z) (x : E) :
    halfSpacePoissonKernel E z x ≤ halfSpacePoissonConst (finrank ℝ E) / z ^ finrank ℝ E := by
  have hc := halfSpacePoissonConst_pos (finrank ℝ E)
  have hD : z ^ (finrank ℝ E + 1) ≤ (‖x‖ ^ 2 + z ^ 2) ^ ((finrank ℝ E + 1 : ℝ) / 2) := by
    rw [← sq_rpow_succ_div_two hz.le]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg x]) (by positivity)
  calc halfSpacePoissonKernel E z x
      ≤ halfSpacePoissonConst (finrank ℝ E) * z / z ^ (finrank ℝ E + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    _ = halfSpacePoissonConst (finrank ℝ E) / z ^ finrank ℝ E := by
        rw [pow_succ]; field_simp

/-- `P_z(x) ≤ c_n z / ‖x‖^{n+1}` for `z ≥ 0` and `x ≠ 0`. -/
theorem halfSpacePoissonKernel_le_div_norm_pow {z : ℝ} (hz : 0 ≤ z) {x : E} (hx : x ≠ 0) :
    halfSpacePoissonKernel E z x ≤
      halfSpacePoissonConst (finrank ℝ E) * z / ‖x‖ ^ (finrank ℝ E + 1) := by
  have hc := halfSpacePoissonConst_pos (finrank ℝ E)
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hD : ‖x‖ ^ (finrank ℝ E + 1) ≤ (‖x‖ ^ 2 + z ^ 2) ^ ((finrank ℝ E + 1 : ℝ) / 2) := by
    rw [← sq_rpow_succ_div_two ha.le]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD

/-- `P_z` is continuous for `z > 0`. -/
theorem continuous_halfSpacePoissonKernel {z : ℝ} (hz : 0 < z) :
    Continuous (halfSpacePoissonKernel E z) :=
  continuous_const.div (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
    Or.inr (by positivity)) fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- `(z, x) ↦ P_z(x)` is measurable. -/
theorem measurable_halfSpacePoissonKernel_uncurry [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable fun w : ℝ × E ↦ halfSpacePoissonKernel E w.1 w.2 := by
  unfold halfSpacePoissonKernel
  fun_prop

/-- `P_1(v) = c_n (1 + ‖v‖²)^{−(n+1)/2}`. -/
private theorem halfSpacePoissonKernel_one (v : E) :
    halfSpacePoissonKernel E 1 v =
      halfSpacePoissonConst (finrank ℝ E) * (1 + ‖v‖ ^ 2) ^ (-((finrank ℝ E + 1 : ℝ) / 2)) := by
  rw [halfSpacePoissonKernel, one_pow, mul_one, add_comm, Real.rpow_neg (by positivity),
    div_eq_mul_inv]

/-- `P_z(x) = z^{−n} P_1(z⁻¹ x)` for `z > 0`. -/
private theorem halfSpacePoissonKernel_eq_one {z : ℝ} (hz : 0 < z) (x : E) :
    halfSpacePoissonKernel E z x = (z ^ finrank ℝ E)⁻¹ * halfSpacePoissonKernel E 1 (z⁻¹ • x) := by
  rw [← halfSpacePoissonKernel_smul hz, mul_one, smul_inv_smul₀ hz.ne']

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `P_z` is integrable for `z > 0`. -/
theorem integrable_halfSpacePoissonKernel {z : ℝ} (hz : 0 < z) :
    Integrable (halfSpacePoissonKernel E z) := by
  have h1 : Integrable (halfSpacePoissonKernel E 1) := by
    have h := (integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume)
      (r := finrank ℝ E + 1) (by simp)).const_mul (halfSpacePoissonConst (finrank ℝ E))
    refine h.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [halfSpacePoissonKernel_one, neg_div]
  refine ((h1.comp_smul (inv_ne_zero hz.ne')).const_mul (z ^ finrank ℝ E)⁻¹).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [halfSpacePoissonKernel_eq_one hz]

/-- **Unit mass**: `∫ P_z = 1` for `z > 0`. -/
theorem integral_halfSpacePoissonKernel {z : ℝ} (hz : 0 < z) :
    ∫ x, halfSpacePoissonKernel E z x = 1 := by
  set n := finrank ℝ E with hn
  simp_rw [halfSpacePoissonKernel_eq_one hz]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ hz.le, ← hn,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz.ne'), one_mul]
  simp_rw [halfSpacePoissonKernel_one]
  rw [integral_const_mul, OneAddNormSqIntegral.integral_rpow_neg_one_add_norm_sq
    (by rw [← hn]; linarith), ← hn, halfSpacePoissonConst]
  have e : (n + 1 : ℝ) / 2 - (n : ℝ) / 2 = 1 / 2 := by ring
  have hΓ : 0 < Real.Gamma ((n + 1 : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hπ : π ^ ((n + 1 : ℝ) / 2) = π ^ ((n : ℝ) / 2) * √π := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; ring_nf
  rw [e, Real.Gamma_one_half_eq, hπ]
  have hp : 0 < π ^ ((n : ℝ) / 2) := by positivity
  have hs : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

/-- `∫⁻ ‖P_z‖ₑ = 1` for `z > 0`. -/
theorem lintegral_enorm_halfSpacePoissonKernel {z : ℝ} (hz : 0 < z) :
    ∫⁻ y, ‖halfSpacePoissonKernel E z y‖ₑ = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_halfSpacePoissonKernel (E := E) hz)
    (Filter.Eventually.of_forall fun y ↦ (halfSpacePoissonKernel_pos hz y).le)
  rw [integral_halfSpacePoissonKernel hz, ENNReal.ofReal_one] at h
  rw [h]
  exact lintegral_congr fun y ↦ Real.eNorm_of_nonneg (halfSpacePoissonKernel_pos hz y).le

end Kernel

/-! ### Subordination -/

/-- `∫_0^∞ e^{−(s − c/s)²} ds = √π / 2` for `c ≥ 0` (substitution `v = s − c/s`). -/
theorem integral_exp_neg_sub_div_sq {c : ℝ} (hc : 0 ≤ c) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(s - c / s) ^ 2) = √π / 2 := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using integral_gaussian_Ioi 1
  set f : ℝ → ℝ := fun s ↦ s - c / s with hf
  have hf' : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt f (1 + c / s ^ 2) (Ioi 0) s := by
    intro s hs
    have h := (hasDerivAt_id' s).sub ((hasDerivAt_inv (mem_Ioi.1 hs).ne').const_mul c)
    have e : f = fun t ↦ t - c * t⁻¹ := by funext t; simp [hf, div_eq_mul_inv]
    rw [e]
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn f (Ioi 0) := StrictMonoOn.injOn fun s hs t ht hst ↦ by
    have : c / t < c / s := div_lt_div_of_pos_left hc hs hst
    simp only [hf]; linarith
  have himg : f '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun v ↦ ?_
    have hD := Real.sq_sqrt (show 0 ≤ v ^ 2 + 4 * c by positivity)
    have hlt : |v| < √(v ^ 2 + 4 * c) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hpos : 0 < (v + √(v ^ 2 + 4 * c)) / 2 := by linarith [neg_abs_le v]
    refine ⟨(v + √(v ^ 2 + 4 * c)) / 2, hpos, ?_⟩
    have key : c / ((v + √(v ^ 2 + 4 * c)) / 2) = (√(v ^ 2 + 4 * c) - v) / 2 := by
      rw [div_eq_iff hpos.ne']; linear_combination (-1 / 4 : ℝ) * hD
    simp only [hf, key]
    ring
  have hGi : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have hI : IntegrableOn (fun s ↦ |1 + c / s ^ 2| • Real.exp (-(f s) ^ 2)) (Ioi 0) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hinj _).1
      (by rw [himg]; exact hGi.integrableOn)
  have hsum : ∫ s in Ioi 0, |1 + c / s ^ 2| • Real.exp (-(f s) ^ 2) = √π := by
    rw [← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj
      (fun v ↦ Real.exp (-v ^ 2)), himg, Measure.restrict_univ]
    simpa using integral_gaussian 1
  -- the reflection `s ↦ c / s` exchanges the two halves of `(1 + c/s²) ds`
  have hψ' : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u ↦ c / u) (-(c / u ^ 2)) (Ioi 0) u := by
    intro u hu
    have h := (hasDerivAt_inv (mem_Ioi.1 hu).ne').const_mul c
    simp only [div_eq_mul_inv]
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  have hψinj : InjOn (fun u ↦ c / u) (Ioi 0) := StrictAntiOn.injOn fun s hs t ht hst ↦
    div_lt_div_of_pos_left hc hs hst
  have hψimg : (fun u ↦ c / u) '' Ioi 0 = Ioi 0 := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩; exact div_pos hc hu
    · intro hv; exact ⟨c / v, div_pos hc hv, div_div_cancel₀ hc.ne'⟩
  have hrefl : ∫ s in Ioi 0, Real.exp (-(f s) ^ 2) =
      ∫ u in Ioi 0, c / u ^ 2 * Real.exp (-(f u) ^ 2) := by
    conv_lhs =>
      rw [← hψimg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ' hψinj]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu : 0 < u := hu
    simp only [hf, smul_eq_mul, abs_neg, div_div_cancel₀ hc.ne',
      abs_of_pos (by positivity : 0 < c / u ^ 2)]
    congr 2
    ring
  have hmeas : Measurable fun s ↦ Real.exp (-(f s) ^ 2) := by
    simp only [hf]; fun_prop
  have hA : IntegrableOn (fun s ↦ Real.exp (-(f s) ^ 2)) (Ioi 0) := by
    refine hI.mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have : 0 ≤ c / s ^ 2 := by have : (0:ℝ) < s := hs; positivity
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, smul_eq_mul, abs_of_nonneg (by linarith)]
    nlinarith [Real.exp_pos (-(f s) ^ 2)]
  have hB : IntegrableOn (fun s ↦ c / s ^ 2 * Real.exp (-(f s) ^ 2)) (Ioi 0) := by
    refine hI.mono'
      ((by fun_prop : Measurable fun s : ℝ ↦ c / s ^ 2).mul hmeas).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have : 0 ≤ c / s ^ 2 := by have : (0:ℝ) < s := hs; positivity
    rw [Real.norm_of_nonneg (by positivity), smul_eq_mul, abs_of_nonneg (by linarith)]
    nlinarith [Real.exp_pos (-(f s) ^ 2)]
  have hsplit : ∫ s in Ioi 0, |1 + c / s ^ 2| • Real.exp (-(f s) ^ 2) =
      (∫ s in Ioi 0, Real.exp (-(f s) ^ 2)) +
        ∫ s in Ioi 0, c / s ^ 2 * Real.exp (-(f s) ^ 2) := by
    rw [← integral_add hA hB]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have : 0 ≤ c / s ^ 2 := by have : (0:ℝ) < s := hs; positivity
    simp only [smul_eq_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + c / s ^ 2)]
    ring
  rw [← hrefl, hsum] at hsplit
  linarith

/-- **Subordination**: `∫_0^∞ t^{−1/2} e^{−α²t} e^{−β²/t} dt = (√π/α) e^{−2αβ}` for `α > 0`,
`β ≥ 0` (substitution `t = (s/α)²`, then `integral_exp_neg_sub_div_sq`). -/
theorem integral_subordination {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(α ^ 2 * t)) * Real.exp (-(β ^ 2 / t)) =
      √π / α * Real.exp (-(2 * α * β)) := by
  have hφ' : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun s ↦ (s / α) ^ 2) (2 * s / α ^ 2) (Ioi 0) s := by
    intro s _
    have h := ((hasDerivAt_id' s).div_const α).pow 2
    have := hα.ne'
    exact (h.congr_deriv (by norm_num; field_simp)).hasDerivWithinAt
  have hφinj : InjOn (fun s ↦ (s / α) ^ 2) (Ioi 0) := StrictMonoOn.injOn fun s hs t ht hst ↦
    pow_lt_pow_left₀ (div_lt_div_of_pos_right hst hα) (div_pos hs hα).le two_ne_zero
  have hφimg : (fun s ↦ (s / α) ^ 2) '' Ioi 0 = Ioi 0 := by
    ext v
    constructor
    · rintro ⟨s, hs, rfl⟩; exact pow_pos (div_pos hs hα) 2
    · intro hv
      refine ⟨α * √v, mul_pos hα (Real.sqrt_pos.2 hv), ?_⟩
      change (α * √v / α) ^ 2 = v
      rw [mul_div_cancel_left₀ _ hα.ne', Real.sq_sqrt (le_of_lt hv)]
  rw [← hφimg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ' hφinj]
  have key : ∀ s ∈ Ioi (0 : ℝ), |2 * s / α ^ 2| • (((s / α) ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(α ^ 2 * (s / α) ^ 2)) * Real.exp (-(β ^ 2 / (s / α) ^ 2))) =
      2 / α * Real.exp (-(2 * α * β)) * Real.exp (-(s - α * β / s) ^ 2) := by
    intro s hs
    have hs : 0 < s := hs
    rw [abs_of_pos (by positivity), smul_eq_mul, Real.rpow_neg (sq_nonneg _),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (div_pos hs hα).le, inv_div]
    have he : Real.exp (-(α ^ 2 * (s / α) ^ 2)) * Real.exp (-(β ^ 2 / (s / α) ^ 2)) =
        Real.exp (-(2 * α * β)) * Real.exp (-(s - α * β / s) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    calc 2 * s / α ^ 2 * (α / s * Real.exp (-(α ^ 2 * (s / α) ^ 2)) *
          Real.exp (-(β ^ 2 / (s / α) ^ 2)))
        = 2 * s / α ^ 2 * (α / s) * (Real.exp (-(α ^ 2 * (s / α) ^ 2)) *
          Real.exp (-(β ^ 2 / (s / α) ^ 2))) := by ring
      _ = _ := by rw [he]; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_const_mul,
    integral_exp_neg_sub_div_sq (by positivity)]
  field_simp

/-! ### Fourier transform -/

/-- The subordination weight `A_z(t) = π^{−(n+1)/2} z t^{(n−1)/2} e^{−z²t}`. -/
def poissonWeight (n : ℕ) (z t : ℝ) : ℝ :=
  π ^ (-((n + 1 : ℝ) / 2)) * z * t ^ ((n + 1 : ℝ) / 2 - 1) * Real.exp (-(z ^ 2 * t))

section Fourier

variable {E : Type*} [NormedAddCommGroup E]

/-- `A_z(t) ≥ 0` for `z, t ≥ 0`. -/
theorem poissonWeight_nonneg {n : ℕ} {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    0 ≤ poissonWeight n z t := by
  unfold poissonWeight
  have := Real.rpow_nonneg ht ((n + 1 : ℝ) / 2 - 1)
  have := Real.rpow_nonneg Real.pi_pos.le (-((n + 1 : ℝ) / 2))
  positivity

/-- `A_z(t) e^{−t‖x‖²} = π^{−(n+1)/2} z t^{(n−1)/2} e^{−(‖x‖² + z²)t}`. -/
theorem poissonWeight_mul_exp (n : ℕ) (z t : ℝ) (x : E) :
    poissonWeight n z t * Real.exp (-(t * ‖x‖ ^ 2)) = π ^ (-((n + 1 : ℝ) / 2)) * z *
      (t ^ ((n + 1 : ℝ) / 2 - 1) * Real.exp (-((‖x‖ ^ 2 + z ^ 2) * t))) := by
  rw [poissonWeight, show -((‖x‖ ^ 2 + z ^ 2) * t) = -(z ^ 2 * t) + -(t * ‖x‖ ^ 2) by ring,
    Real.exp_add]
  ring

/-- `t ↦ A_z(t) e^{−t‖x‖²}` is integrable on `(0, ∞)` for `z > 0`. -/
theorem integrableOn_poissonWeight_mul_exp (n : ℕ) {z : ℝ} (hz : 0 < z) (x : E) :
    IntegrableOn (fun t ↦ poissonWeight n z t * Real.exp (-(t * ‖x‖ ^ 2))) (Ioi 0) := by
  simp_rw [poissonWeight_mul_exp]
  exact (OneAddNormSqIntegral.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity)
    (by positivity)).const_mul _

variable [InnerProductSpace ℝ E]

/-- **Gamma subordination of the kernel**: `P_z(x) = ∫_0^∞ A_z(t) e^{−t‖x‖²} dt`, `n = dim E`. -/
theorem halfSpacePoissonKernel_eq_integral {z : ℝ} (hz : 0 < z) (x : E) :
    halfSpacePoissonKernel E z x =
      ∫ t in Ioi 0, poissonWeight (finrank ℝ E) z t * Real.exp (-(t * ‖x‖ ^ 2)) := by
  simp_rw [poissonWeight_mul_exp]
  rw [integral_const_mul, OneAddNormSqIntegral.integral_rpow_mul_exp_neg_mul_Ioi_eq
    (by positivity) (by positivity), halfSpacePoissonKernel, halfSpacePoissonConst,
    Real.rpow_neg Real.pi_pos.le,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ ‖x‖ ^ 2 + z ^ 2)]
  field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Fourier transform of the Poisson kernel**: `𝓕 P_z (ξ) = e^{−2π z ‖ξ‖}` for `z > 0`. -/
theorem fourier_halfSpacePoissonKernel {z : ℝ} (hz : 0 < z) (ξ : E) :
    𝓕 (fun x ↦ (halfSpacePoissonKernel E z x : ℂ)) ξ = Real.exp (-(2 * π * z * ‖ξ‖)) := by
  set n := finrank ℝ E with hn
  set e : E → ℂ := fun x ↦ Complex.exp (↑(-2 * π * ⟪x, ξ⟫) * Complex.I)
  set F : ℝ → E → ℂ := fun t x ↦
    e x * ((poissonWeight n z t * Real.exp (-(t * ‖x‖ ^ 2)) : ℝ) : ℂ) with hF
  have hnorm : ∀ t ∈ Ioi (0 : ℝ), ∀ x,
      ‖F t x‖ = poissonWeight n z t * Real.exp (-(t * ‖x‖ ^ 2)) := by
    intro t ht x
    rw [hF, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg
        (mul_nonneg (poissonWeight_nonneg hz.le (le_of_lt ht)) (Real.exp_pos _).le)]
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hF, e, poissonWeight, Function.uncurry_def]
    fun_prop
  have h1 : ∀ᵐ x : E, IntegrableOn (fun t ↦ F t x) (Ioi 0) :=
    Filter.Eventually.of_forall fun x ↦
      ((integrableOn_poissonWeight_mul_exp n hz x).ofReal.const_mul (e x))
  have h2 : Integrable (fun x : E ↦ ∫ t in Ioi (0 : ℝ), ‖F t x‖) := by
    refine (integrable_halfSpacePoissonKernel (E := E) hz).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [halfSpacePoissonKernel_eq_integral hz]
    exact (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hnorm t ht x).symm
  have hrepr : ∀ x, e x • (halfSpacePoissonKernel E z x : ℂ) = ∫ t in Ioi 0, F t x := by
    intro x
    rw [halfSpacePoissonKernel_eq_integral hz, ← integral_complex_ofReal, smul_eq_mul,
      ← integral_const_mul]
  have hin : ∀ t ∈ Ioi (0 : ℝ), ∫ x, F t x =
      ((poissonWeight n z t * (π / t) ^ ((n : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) : ℝ) :
        ℂ) := by
    intro t ht
    have ht : 0 < t := ht
    have hg := fourier_gaussian_innerProductSpace (V := E) (b := (t : ℂ)) (by simpa using ht) ξ
    rw [Real.fourier_eq'] at hg
    have e1 : (fun x ↦ F t x) = fun x ↦ (poissonWeight n z t : ℂ) *
        (Complex.exp (↑(-2 * π * ⟪x, ξ⟫) * Complex.I) • Complex.exp (-(t : ℂ) * ‖x‖ ^ 2)) := by
      funext x
      simp only [hF, e, smul_eq_mul]
      push_cast
      ring_nf
    have hexp : ((n : ℕ) : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, integral_const_mul, hg, ← hn, ← Complex.ofReal_div, hexp,
      ← Complex.ofReal_cpow (div_pos Real.pi_pos ht).le]
    push_cast
    ring_nf
  have hF : 𝓕 (fun x ↦ (halfSpacePoissonKernel E z x : ℂ)) ξ = ∫ x, ∫ t in Ioi 0, F t x := by
    rw [Real.fourier_eq']; exact integral_congr_ae (Filter.Eventually.of_forall hrepr)
  have hswap : ∫ t in Ioi (0 : ℝ), ∫ x, F t x = ∫ x, ∫ t in Ioi (0 : ℝ), F t x :=
    integral_integral_swap ((integrable_prod_iff' hmeas).2 ⟨h1, h2⟩)
  rw [hF, ← hswap, setIntegral_congr_fun measurableSet_Ioi hin, integral_complex_ofReal]
  have hreal : ∀ t ∈ Ioi (0 : ℝ), poissonWeight n z t * (π / t) ^ ((n : ℝ) / 2) *
      Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) = π ^ (-(1 / 2 : ℝ)) * z *
      (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(z ^ 2 * t)) * Real.exp (-((π * ‖ξ‖) ^ 2 / t))) := by
    intro t ht
    have ht : 0 < t := ht
    rw [poissonWeight, Real.div_rpow Real.pi_pos.le ht.le, mul_pow]
    have h1 : π ^ (-((n + 1 : ℝ) / 2)) * π ^ ((n : ℝ) / 2) = π ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add Real.pi_pos]; ring_nf
    have h2 : t ^ ((n + 1 : ℝ) / 2 - 1) / t ^ ((n : ℝ) / 2) = t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_sub ht]; ring_nf
    rw [← h1, ← h2]
    have : t ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hreal, integral_const_mul,
    integral_subordination hz (by positivity)]
  congr 1
  rw [Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

end Fourier

/-! ### `Lᵖ` bounds of the kernel -/

/-- A bounded integrable function lies in every `Lʳ`, `1 ≤ r ≤ ∞`. -/
private theorem memLp_of_integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    MemLp f r μ := by
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact memLp_top_of_bound hf.1 C
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hρ : 1 ≤ r.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hrt hr
  rw [← integrable_norm_rpow_iff hf.1 hr0 hrt]
  refine (hf.norm.const_mul (C ^ (r.toReal - 1))).mono'
    (hf.1.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have ha : 0 ≤ ‖f x‖ := norm_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ha _)]
  calc ‖f x‖ ^ r.toReal = ‖f x‖ ^ (r.toReal - 1) * ‖f x‖ ^ (1 : ℝ) := by
        rw [← Real.rpow_add' ha (by linarith)]; ring_nf
    _ ≤ C ^ (r.toReal - 1) * ‖f x‖ := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow ha (by rw [Real.norm_eq_abs]; exact hC x) (by linarith)) ha

section Lp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `P_z ∈ Lʳ` for every `1 ≤ r ≤ ∞` and `z > 0`. -/
theorem memLp_halfSpacePoissonKernel {z : ℝ} (hz : 0 < z) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    MemLp (halfSpacePoissonKernel E z) r volume :=
  memLp_of_integrable_of_abs_le (integrable_halfSpacePoissonKernel hz)
    (fun x ↦ by
      rw [abs_of_pos (halfSpacePoissonKernel_pos hz x)]; exact halfSpacePoissonKernel_le hz x) hr

/-- **Tail bound**: for `δ > 0` there is an integrable `B` with `P_z(y) ≤ z B(y)` for all `z > 0`
and `‖y‖ ≥ δ`, namely `B(y) = c_n ((1 + δ²)/δ²)^{(n+1)/2} (1 + ‖y‖²)^{−(n+1)/2}`. -/
theorem exists_halfSpacePoissonKernel_le_mul_of_le_norm {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : E → ℝ, Integrable B ∧
      ∀ z, 0 < z → ∀ y, δ ≤ ‖y‖ → halfSpacePoissonKernel E z y ≤ z * B y := by
  set n := finrank ℝ E with hn
  have hs : (0 : ℝ) ≤ (n + 1 : ℝ) / 2 := by positivity
  have hc : 0 ≤ halfSpacePoissonConst n := (halfSpacePoissonConst_pos n).le
  refine ⟨fun y ↦ halfSpacePoissonConst n *
    ((1 + δ ^ 2) / δ ^ 2) ^ ((n + 1 : ℝ) / 2) * (1 + ‖y‖ ^ 2) ^ (-((n + 1 : ℝ) / 2)), ?_, ?_⟩
  · have h := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume)
      (r := n + 1) (by simp [hn])
    simp only [neg_div] at h
    exact h.const_mul _
  · intro z hz y hy
    have hy0 : 0 < ‖y‖ := hδ.trans_le hy
    rw [halfSpacePoissonKernel, ← hn, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    have h1 : (‖y‖ ^ 2 + z ^ 2) ^ (-((n + 1 : ℝ) / 2)) ≤ (‖y‖ ^ 2) ^ (-((n + 1 : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
    have hle : δ ^ 2 / (1 + δ ^ 2) * (1 + ‖y‖ ^ 2) ≤ ‖y‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have h2 : (‖y‖ ^ 2) ^ (-((n + 1 : ℝ) / 2)) ≤
        ((1 + δ ^ 2) / δ ^ 2) ^ ((n + 1 : ℝ) / 2) * (1 + ‖y‖ ^ 2) ^ (-((n + 1 : ℝ) / 2)) := by
      calc (‖y‖ ^ 2) ^ (-((n + 1 : ℝ) / 2))
          ≤ (δ ^ 2 / (1 + δ ^ 2) * (1 + ‖y‖ ^ 2)) ^ (-((n + 1 : ℝ) / 2)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
        _ = _ := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.rpow_neg (by positivity : (0 : ℝ) ≤ δ ^ 2 / (1 + δ ^ 2)),
              ← Real.inv_rpow (by positivity), inv_div]
    calc halfSpacePoissonConst n * z *
          (‖y‖ ^ 2 + z ^ 2) ^ (-((n + 1 : ℝ) / 2))
        ≤ halfSpacePoissonConst n * z *
          (((1 + δ ^ 2) / δ ^ 2) ^ ((n + 1 : ℝ) / 2) * (1 + ‖y‖ ^ 2) ^ (-((n + 1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = _ := by ring

end Lp

end PDEResLib.Laplace
