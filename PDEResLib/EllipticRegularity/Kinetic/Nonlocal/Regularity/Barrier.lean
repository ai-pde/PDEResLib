import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Regularity.BarrierProfile

/-!
# A barrier for kinetic equations with jumps

A subsolution `φ` with small support at time zero that is bounded below on a large set at later
times. It is a function of similarity variables: with `e = t + ε`, `X = (e/t₀)^{-1-1/2s} x` and
`V = (e/t₀)^{-1/2s} v`, it is `(ε/4e)ᵖ η(X) η(V - A X)` for the profile `η(y) = ((1 - |y|²)₊)²`.
Near the boundary of the support of `η` the jump operator is positive, and elsewhere the decay of
the factor `(ε/4e)ᵖ` is large enough. The slope `A` is of size `1/t₀`.

## Main results

* `exists_barrier`: the barrier.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s t₀ A ε : ℝ} {p : ℕ}

/-- A smooth positive function that equals `t + ε` for `t ≥ -ε/2`. -/
def clock (ε t : ℝ) : ℝ := ε + Real.smoothTransition (4 / ε * t + 3) * t

/-- The clock is smooth. -/
theorem contDiff_clock : ContDiff ℝ ∞ (clock ε) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_id)

/-- The clock is at least `ε/4`. -/
theorem le_clock (hε : 0 < ε) (t : ℝ) : ε / 4 ≤ clock ε t := by
  have h0 := Real.smoothTransition.nonneg (4 / ε * t + 3)
  have h1 := Real.smoothTransition.le_one (4 / ε * t + 3)
  rw [clock]
  rcases le_total 0 t with ht | ht
  · nlinarith [mul_nonneg h0 ht]
  rcases le_total (4 / ε * t + 3) 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h]; linarith
  · have h2 : -(3 / 4 * ε) ≤ t := by
      rw [div_mul_eq_mul_div, ← neg_le_iff_add_nonneg, le_div_iff₀ hε] at h
      linarith
    nlinarith

/-- The clock is `t + ε` for `t ≥ -ε/2`. -/
theorem clock_eq (hε : 0 < ε) {t : ℝ} (ht : -(ε / 2) ≤ t) : clock ε t = t + ε := by
  rw [clock, Real.smoothTransition.one_of_one_le, one_mul, add_comm]
  have h : 4 / ε * -(ε / 2) = -2 := by field_simp; norm_num
  linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4 / ε)]

/-- The position in similarity variables. -/
def similarityX (s t₀ ε : ℝ) (z : Phase d) : EuclideanSpace ℝ (Fin d) :=
  (clock ε z.1 / t₀) ^ (-(1 + 1 / (2 * s))) • z.2.1

/-- The velocity in similarity variables. -/
def similarityV (s t₀ ε : ℝ) (z : Phase d) : EuclideanSpace ℝ (Fin d) :=
  (clock ε z.1 / t₀) ^ (-(1 / (2 * s))) • z.2.2

/-- The barrier `(ε/4e)ᵖ η(X) η(V - A X)`. -/
def barrier (s t₀ A ε : ℝ) (p : ℕ) (z : Phase d) : ℝ :=
  (ε / (4 * clock ε z.1)) ^ p *
    (profile (similarityX s t₀ ε z) * profile (similarityV s t₀ ε z - A • similarityX s t₀ ε z))

/-- The prefactor of the barrier is in `(0, 1]`. -/
theorem prefactor_mem (hε : 0 < ε) (t : ℝ) : (ε / (4 * clock ε t)) ^ p ∈ Ioc (0 : ℝ) 1 := by
  have h := le_clock hε t
  have h0 : 0 < clock ε t := by linarith
  exact ⟨by positivity, pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith))⟩

/-- The barrier has values in `[0, 1]`. -/
theorem barrier_mem (hε : 0 < ε) (z : Phase d) : barrier s t₀ A ε p z ∈ Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem ⟨(prefactor_mem hε z.1).1.le, (prefactor_mem hε z.1).2⟩
    (unitInterval.mul_mem (profile_mem _) (profile_mem _))

/-- The barrier is continuously differentiable. -/
theorem contDiff_barrier (hε : 0 < ε) (ht₀ : 0 < t₀) :
    ContDiff ℝ 1 (barrier s t₀ A ε p : Phase d → ℝ) := by
  have h0 (t : ℝ) : 0 < clock ε t := by linarith [le_clock hε t]
  have hc : ContDiff ℝ 1 fun z : Phase d ↦ clock ε z.1 :=
    (contDiff_clock.of_le (by simp)).comp contDiff_fst
  have hr (κ : ℝ) : ContDiff ℝ 1 fun z : Phase d ↦ (clock ε z.1 / t₀) ^ κ :=
    (hc.div_const t₀).rpow_const_of_ne fun z ↦ (div_pos (h0 _) ht₀).ne'
  have hX : ContDiff ℝ 1 (similarityX s t₀ ε : Phase d → _) := (hr _).smul (by fun_prop)
  have hV : ContDiff ℝ 1 (similarityV s t₀ ε : Phase d → _) := (hr _).smul (by fun_prop)
  exact ((contDiff_const.div (contDiff_const.mul hc) fun z ↦ (mul_pos four_pos (h0 _)).ne').pow
    p).mul ((contDiff_profile.comp hX).mul (contDiff_profile.comp (hV.sub (hX.const_smul A))))

/-- The second differences of the barrier in the velocity are those of the profile. -/
theorem velocitySecondDiff_barrier (z : Phase d) (w : EuclideanSpace ℝ (Fin d)) :
    velocitySecondDiff (barrier s t₀ A ε p) z w =
      (ε / (4 * clock ε z.1)) ^ p * profile (similarityX s t₀ ε z) *
        (profile (similarityV s t₀ ε z - A • similarityX s t₀ ε z +
            (clock ε z.1 / t₀) ^ (-(1 / (2 * s))) • w) +
          profile (similarityV s t₀ ε z - A • similarityX s t₀ ε z -
            (clock ε z.1 / t₀) ^ (-(1 / (2 * s))) • w) -
          2 * profile (similarityV s t₀ ε z - A • similarityX s t₀ ε z)) := by
  simp only [velocitySecondDiff, barrier, similarityX, similarityV, jump, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero, smul_add, smul_sub,
    add_sub_right_comm, sub_right_comm]
  ring

/-- Where the barrier does not vanish, the arguments of the profiles are in the unit ball. -/
theorem norm_lt_one_of_barrier_ne_zero {z : Phase d} (hz : barrier s t₀ A ε p z ≠ 0) :
    ‖similarityX s t₀ ε z‖ < 1 ∧ ‖similarityV s t₀ ε z - A • similarityX s t₀ ε z‖ < 1 := by
  constructor <;> by_contra h <;> exact hz (by rw [barrier, profile_eq_zero (not_lt.1 h)]; ring)

/-- A bound for a velocity by the argument `V - A X` of the profile. -/
private theorem norm_le_of_norm_sub_smul_le (hA : 0 ≤ A) {X V : EuclideanSpace ℝ (Fin d)}
    (hX : ‖X‖ ≤ 1) (hV : ‖V - A • X‖ ≤ 1) : ‖V‖ ≤ 1 + A := by
  have h := norm_le_norm_sub_add V (A • X)
  rw [norm_smul, Real.norm_of_nonneg hA] at h
  linarith [mul_le_mul_of_nonneg_left hX hA]

/-- The support of the barrier at a given time. -/
theorem norm_le_of_barrier_ne_zero (hε : 0 < ε) (ht₀ : 0 < t₀) (hA : 0 ≤ A) {z : Phase d} {S : ℝ}
    (hS : 1 ≤ S) (hzS : clock ε z.1 / t₀ ≤ S) (hz : barrier s t₀ A ε p z ≠ 0) :
    ‖z.2‖ ≤ S * (clock ε z.1 / t₀) ^ (1 / (2 * s)) * (1 + A) := by
  have he : 0 < clock ε z.1 / t₀ := div_pos (by linarith [le_clock hε z.1]) ht₀
  set b := (clock ε z.1 / t₀) ^ (1 / (2 * s)) with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨hX, hy⟩ := norm_lt_one_of_barrier_ne_zero hz
  have hV := norm_le_of_norm_sub_smul_le hA hX.le hy.le
  replace hX := hX.le
  rw [similarityX, norm_smul, Real.norm_of_nonneg (by positivity), Real.rpow_neg he.le,
    Real.rpow_add he, Real.rpow_one, ← hb, inv_mul_le_iff₀ (by positivity), mul_one] at hX
  rw [similarityV, norm_smul, Real.norm_of_nonneg (by positivity), Real.rpow_neg he.le, ← hb,
    inv_mul_le_iff₀ hb0] at hV
  have h1 : b * (1 + A) ≤ S * b * (1 + A) := by gcongr; exact le_mul_of_one_le_left hb0.le hS
  have h2 : clock ε z.1 / t₀ * b ≤ S * b * (1 + A) :=
    (mul_le_mul_of_nonneg_right hzS hb0.le).trans (le_mul_of_one_le_right (by positivity)
      (by linarith))
  exact max_le (hX.trans h2) (hV.trans h1)

/-- The derivative of the clock along the transport field. -/
private theorem hasDerivAt_clock (hε : 0 < ε) {z : Phase d} (hz : -(ε / 2) < z.1) :
    HasDerivAt (fun τ : ℝ ↦ clock ε (z + τ • (1, z.2.2, 0)).1) 1 0 := by
  refine ((hasDerivAt_id (0 : ℝ)).const_add (z.1 + ε)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show -(ε / 2) - z.1 < 0 by linarith)] with τ hτ
  simp [clock_eq hε (by linarith : -(ε / 2) ≤ z.1 + τ)]
  ring

/-- The derivative of the powers of the clock along the transport field. -/
private theorem hasDerivAt_clock_rpow (hε : 0 < ε) (ht₀ : 0 < t₀) {z : Phase d}
    (hz : -(ε / 2) < z.1) (κ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (clock ε (z + τ • (1, z.2.2, 0)).1 / t₀) ^ (-κ))
      (-((clock ε z.1)⁻¹ * κ * (clock ε z.1 / t₀) ^ (-κ))) 0 := by
  have he : 0 < clock ε z.1 := by linarith [le_clock hε z.1]
  refine (((hasDerivAt_clock hε hz).div_const t₀).rpow_const (p := -κ)
    (Or.inl (by simpa using (div_pos he ht₀).ne'))).congr_deriv ?_
  simp only [zero_smul, add_zero]
  rw [Real.rpow_sub_one (div_pos he ht₀).ne']
  field_simp

/-- The derivative of the position in similarity variables along the transport field. -/
private theorem hasDerivAt_similarityX (hε : 0 < ε) (ht₀ : 0 < t₀) {z : Phase d}
    (hz : -(ε / 2) < z.1) :
    HasDerivAt (fun τ : ℝ ↦ similarityX s t₀ ε (z + τ • (1, z.2.2, 0))) ((clock ε z.1)⁻¹ •
      (-(1 + 1 / (2 * s)) • similarityX s t₀ ε z + t₀ • similarityV s t₀ ε z)) 0 := by
  have he : 0 < clock ε z.1 := by linarith [le_clock hε z.1]
  have hx : HasDerivAt (fun τ : ℝ ↦ (z + τ • ((1, z.2.2, 0) : Phase d)).2.1) z.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z.2.2).const_add z.2.1
  refine ((hasDerivAt_clock_rpow hε ht₀ hz _).smul hx).congr_deriv ?_
  have h : (clock ε z.1 / t₀) ^ (-(1 + 1 / (2 * s))) =
      (clock ε z.1)⁻¹ * t₀ * (clock ε z.1 / t₀) ^ (-(1 / (2 * s))) := by
    rw [neg_add, Real.rpow_add (div_pos he ht₀), Real.rpow_neg_one, inv_div]
    ring
  simp only [zero_smul, add_zero, similarityX, similarityV, h]
  module

/-- The derivative of the velocity in similarity variables along the transport field. -/
private theorem hasDerivAt_similarityV (hε : 0 < ε) (ht₀ : 0 < t₀) {z : Phase d}
    (hz : -(ε / 2) < z.1) :
    HasDerivAt (fun τ : ℝ ↦ similarityV s t₀ ε (z + τ • (1, z.2.2, 0)))
      ((clock ε z.1)⁻¹ • (-(1 / (2 * s)) • similarityV s t₀ ε z)) 0 := by
  refine ((hasDerivAt_clock_rpow hε ht₀ hz (1 / (2 * s))).smul_const z.2.2).congr_deriv ?_
    |>.congr_of_eventuallyEq (.of_forall fun τ ↦ by simp [similarityV])
  simp only [similarityV]
  module

/-- The derivative of the prefactor of the barrier along the transport field. -/
private theorem hasDerivAt_prefactor (hε : 0 < ε) {z : Phase d} (hz : -(ε / 2) < z.1) :
    HasDerivAt (fun τ : ℝ ↦ (ε / (4 * clock ε (z + τ • (1, z.2.2, 0)).1)) ^ p)
      (-((clock ε z.1)⁻¹ * (p * (ε / (4 * clock ε z.1)) ^ p))) 0 := by
  have he : 0 < clock ε z.1 := by linarith [le_clock hε z.1]
  have h := (((hasDerivAt_clock hε hz).const_mul 4).inv (by simpa using he.ne')).const_mul ε
    |>.pow p
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun τ ↦ by simp [div_eq_mul_inv])
  rcases p with _ | p
  · simp
  · simp only [zero_smul, add_zero, Nat.add_sub_cancel, pow_succ]
    field_simp
    simp [div_eq_mul_inv]

/-- The transport derivative of the barrier. -/
theorem transport_barrier (hε : 0 < ε) (ht₀ : 0 < t₀) {z : Phase d}
    (hz : -(ε / 2) < z.1) {X V X' : EuclideanSpace ℝ (Fin d)} (hX : X = similarityX s t₀ ε z)
    (hV : V = similarityV s t₀ ε z) (hX' : X' = -(1 + 1 / (2 * s)) • X + t₀ • V) :
    transport (barrier s t₀ A ε p) z = (clock ε z.1)⁻¹ * (ε / (4 * clock ε z.1)) ^ p *
      (-p * (profile X * profile (V - A • X)) -
        4 * max (1 - ‖X‖ ^ 2) 0 * inner ℝ X X' * profile (V - A • X) -
        4 * max (1 - ‖V - A • X‖ ^ 2) 0 *
          inner ℝ (V - A • X) (-(1 / (2 * s)) • V - A • X') * profile X) := by
  have h1 := hasDerivAt_similarityX (s := s) hε ht₀ hz
  have h2 := hasDerivAt_similarityV (s := s) hε ht₀ hz
  have h3 := hasDerivAt_prefactor (p := p) hε hz
  have e0 : z + (0 : ℝ) • ((1, z.2.2, 0) : Phase d) = z := by simp
  have h4 := h2.sub (h1.const_smul A)
  have h5 := h3.mul ((hasDerivAt_profile_comp h1).mul (hasDerivAt_profile_comp h4))
  have h6 := ((contDiff_barrier (s := s) (A := A) (p := p) hε ht₀).differentiable one_ne_zero
    z).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const ((1, z.2.2, 0) : Phase d)).const_add z) (by simp)
  rw [one_smul] at h6
  rw [transport, HasDerivAt.unique h6 h5]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, e0, ← hX, ← hV, ← hX', inner_smul_right]
  rw [show (clock ε z.1)⁻¹ • -(1 / (2 * s)) • V - A • (clock ε z.1)⁻¹ • X' =
    (clock ε z.1)⁻¹ • (-(1 / (2 * s)) • V - A • X') by module, inner_smul_right]
  ring

/-- **The algebraic inequality for the barrier.** With `α = 1 - |X|²` and `β = 1 - |y|²` the term
with `X` is at most `α² β² / 2`, because the slope satisfies `t₀ A = κ + 4`. The term with `y` is
compensated by the jump operator if `β ≤ δ`, and by the prefactor otherwise. -/
theorem barrier_drift_le {X y W : EuclideanSpace ℝ (Fin d)} {κ B C δ θ G p : ℝ}
    (hX : ‖X‖ ≤ 1) (hy : ‖y‖ ≤ 1) (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1) (hA : t₀ * A = κ + 4)
    (hB : ‖W‖ ≤ B) (hC : 0 ≤ C) (hδ : 0 < δ) (hδB : 4 * δ * B ≤ t₀ * θ)
    (hp : 1 + (4 * B + C) / δ ^ 2 ≤ p) (hG : -C ≤ G) (hG' : 1 - ‖y‖ ^ 2 ≤ δ → θ ≤ G) :
    -p * ((1 - ‖X‖ ^ 2) ^ 2 * (1 - ‖y‖ ^ 2) ^ 2) -
        4 * (1 - ‖X‖ ^ 2) * inner ℝ X (-κ • X + t₀ • (y + A • X)) * (1 - ‖y‖ ^ 2) ^ 2 -
        4 * (1 - ‖y‖ ^ 2) * inner ℝ y W * (1 - ‖X‖ ^ 2) ^ 2 ≤
      (1 - ‖X‖ ^ 2) ^ 2 * (t₀ * G) := by
  have hn := norm_nonneg X
  have hα : 0 ≤ 1 - ‖X‖ ^ 2 := by nlinarith
  have hβ : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hB0 : 0 ≤ B := (norm_nonneg W).trans hB
  have hXy : -‖X‖ ≤ inner ℝ X y := by
    linarith [(abs_le.1 (abs_real_inner_le_norm X y)).1, mul_le_mul_of_nonneg_left hy hn]
  have hyW : -B ≤ inner ℝ y W := by
    linarith [(abs_le.1 (abs_real_inner_le_norm y W)).1,
      mul_le_mul hy hB (norm_nonneg W) zero_le_one]
  have e : inner ℝ X (-κ • X + t₀ • (y + A • X)) = 4 * ‖X‖ ^ 2 + t₀ * inner ℝ X y := by
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    linear_combination ‖X‖ ^ 2 * hA
  have h1 : -(4 * (4 * ‖X‖ ^ 2 + t₀ * inner ℝ X y)) ≤ 1 / 2 * (1 - ‖X‖ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hXy ht₀.le, mul_le_mul_of_nonneg_right ht₁ hn,
      sq_nonneg (8 * ‖X‖ - 1)]
  have h2 : -(p - 1 / 2) * (1 - ‖y‖ ^ 2) ^ 2 + 4 * (1 - ‖y‖ ^ 2) * B ≤ t₀ * G := by
    have hq : 0 ≤ (4 * B + C) / δ ^ 2 := by positivity
    rcases le_total (1 - ‖y‖ ^ 2) δ with h | h
    · nlinarith [mul_le_mul_of_nonneg_left (hG' h) ht₀.le, mul_le_mul_of_nonneg_right h hB0,
        mul_nonneg (by linarith : 0 ≤ p - 1 / 2) (sq_nonneg (1 - ‖y‖ ^ 2))]
    · have h3 : 4 * B + C ≤ (p - 1 / 2) * (1 - ‖y‖ ^ 2) ^ 2 := by
        rw [← div_le_iff₀ (pow_pos (hδ.trans_le h) 2)]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hδ.le h 2)).trans (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hG ht₀.le, mul_le_mul_of_nonneg_right ht₁ hC,
        mul_nonneg (sq_nonneg ‖y‖) hB0]
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hα (sq_nonneg (1 - ‖y‖ ^ 2)))
  have h4 := mul_le_mul_of_nonneg_left hyW (mul_nonneg hβ (sq_nonneg (1 - ‖X‖ ^ 2)))
  have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 - ‖X‖ ^ 2))
  linarith

/-- **The barrier is a classical subsolution** where the clock is `t + ε`, if `M ≤ R` for the scale
`M = (e/t₀)^{1/2s}`. -/
theorem IsJumpKernel.transport_barrier_le {lam Lam R C δ θ B : ℝ}
    {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsJumpKernel s lam Lam R K) (hs : 0 < s)
    (hε : 0 < ε) (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1) (hA : t₀ * A = 1 + 1 / (2 * s) + 4)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hδB : 4 * δ * B ≤ t₀ * θ) (hp : 1 + (4 * B + C) / δ ^ 2 ≤ p)
    (hB : ∀ X V : EuclideanSpace ℝ (Fin d), ‖X‖ ≤ 1 → ‖V - A • X‖ ≤ 1 →
      ‖-(1 / (2 * s)) • V - A • (-(1 + 1 / (2 * s)) • X + t₀ • V)‖ ≤ B)
    (hprof : ∀ {z : Phase d} {M : ℝ} {y : EuclideanSpace ℝ (Fin d)}, z ∈ velocityBall d R →
      0 < M → M ≤ R → ‖y‖ ≤ 1 → -C ≤ M ^ (2 * s) * profileJump K z M y ∧
        (1 - ‖y‖ ^ 2 ≤ δ → θ ≤ M ^ (2 * s) * profileJump K z M y))
    {z : Phase d} (hz : -(ε / 2) < z.1) (hzR : barrier s t₀ A ε p z ≠ 0 → z ∈ velocityBall d R)
    (hMR : (clock ε z.1 / t₀) ^ (1 / (2 * s)) ≤ R) :
    transport (barrier s t₀ A ε p) z ≤ jumpOperator K (barrier s t₀ A ε p) z := by
  by_cases h0 : barrier s t₀ A ε p z = 0
  · have h1 : IsLocalMin (barrier s t₀ A ε p) z :=
      Eventually.of_forall fun y ↦ h0.trans_le (barrier_mem hε y).1
    rw [transport, h1.fderiv_eq_zero, jumpOperator]
    refine mul_nonneg (by norm_num) (integral_nonneg fun w ↦ mul_nonneg ?_ (hK.nonneg z w))
    rw [velocitySecondDiff, h0]
    linarith [(barrier_mem (s := s) (t₀ := t₀) (A := A) (p := p) hε (z + jump w)).1,
      (barrier_mem (s := s) (t₀ := t₀) (A := A) (p := p) hε (z - jump w)).1]
  have he : 0 < clock ε z.1 := by linarith [le_clock hε z.1]
  obtain ⟨hX, hy⟩ := norm_lt_one_of_barrier_ne_zero h0
  rw [transport_barrier hε ht₀ hz rfl rfl rfl]
  set X := similarityX s t₀ ε z
  set V := similarityV s t₀ ε z
  set M := (clock ε z.1 / t₀) ^ (1 / (2 * s)) with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos (div_pos he ht₀) _
  have hMs : M ^ (2 * s) = clock ε z.1 / t₀ := by
    rw [hM, ← Real.rpow_mul (div_pos he ht₀).le, one_div_mul_cancel (by positivity), Real.rpow_one]
  have hL : jumpOperator K (barrier s t₀ A ε p) z = (ε / (4 * clock ε z.1)) ^ p * profile X *
      profileJump K z M (V - A • X) := by
    simp only [jumpOperator, velocitySecondDiff_barrier, profileJump, hM, mul_assoc,
      integral_const_mul, Real.rpow_neg (div_pos he ht₀).le]
    ring
  obtain ⟨hG, hG'⟩ := hprof (hzR h0) hM0 hMR hy.le
  have h := barrier_drift_le hX.le hy.le ht₀ ht₁ hA (hB X V hX.le hy.le) hC hδ hδB hp hG hG'
  rw [sub_add_cancel] at h
  have hc : 0 ≤ (clock ε z.1)⁻¹ * (ε / (4 * clock ε z.1)) ^ p := by positivity
  rw [hL, profile, profile, max_eq_left (by nlinarith [norm_nonneg X]),
    max_eq_left (by nlinarith [norm_nonneg (V - A • X)])]
  refine (mul_le_mul_of_nonneg_left h hc).trans_eq ?_
  rw [hMs]
  field_simp

/-- The second differences of the barrier in the velocity are bounded. -/
theorem exists_abs_velocitySecondDiff_barrier_le (hs : 0 < s) (hε : 0 < ε) (ht₀ : 0 < t₀) :
    ∃ N : ℝ, ∀ (z : Phase d) (w : EuclideanSpace ℝ (Fin d)),
      |velocitySecondDiff (barrier s t₀ A ε p) z w| ≤ N * min 1 (‖w‖ ^ 2) := by
  refine ⟨54 * max 1 (((ε / 4 / t₀) ^ (-(1 / (2 * s)))) ^ 2), fun z w ↦ ?_⟩
  have hc := prefactor_mem (p := p) hε z.1
  have hP := profile_mem (similarityX s t₀ ε z)
  have he := le_clock hε z.1
  have he0 : 0 < clock ε z.1 := by linarith
  have h1 : (clock ε z.1 / t₀) ^ (-(1 / (2 * s))) ≤ (ε / 4 / t₀) ^ (-(1 / (2 * s))) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by simp; positivity)
  rw [velocitySecondDiff_barrier, abs_mul, abs_of_nonneg (mul_nonneg hc.1.le hP.1)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (unitInterval.mul_mem ⟨hc.1.le, hc.2⟩ hP).2).trans
    ((abs_profile_secondDiff_smul_le _ _ _).trans ?_)
  gcongr

/-- The lower bound for the barrier at later times. -/
theorem le_barrier (hs : 0 < s) (hε : 0 < ε) (hε1 : ε ≤ 1) (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1)
    {R₀ T : ℝ} (hA0 : 0 ≤ A) (hA : t₀ * A = 1 + 1 / (2 * s) + 4)
    (hR₀ : t₀ ^ (1 / (2 * s)) * (R₀ * (1 / (2 * s) + 6)) ≤ 1 / 2) {z : Phase d}
    (hz : z.1 ∈ Icc 1 T) (hzR : ‖z.2‖ ≤ R₀) :
    (ε / (4 * (T + 1))) ^ p * (1 / 4) ≤ barrier s t₀ A ε p z := by
  have hz1 := hz.1
  have he : clock ε z.1 = z.1 + ε := clock_eq hε (by linarith)
  have h1 : t₀⁻¹ ≤ clock ε z.1 / t₀ := by
    rw [inv_eq_one_div]; gcongr; linarith
  have hR : 0 ≤ R₀ := (norm_nonneg _).trans hzR
  have hκ : 0 < 1 / (2 * s) := by positivity
  have hp {κ : ℝ} (hκ : 0 ≤ κ) : (clock ε z.1 / t₀) ^ (-κ) ≤ t₀ ^ κ := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans_eq ?_
    rw [Real.inv_rpow ht₀.le, Real.rpow_neg ht₀.le, inv_inv]
  have hc0 : 0 ≤ clock ε z.1 / t₀ := (by positivity : 0 ≤ t₀⁻¹).trans h1
  have hX : ‖similarityX s t₀ ε z‖ ≤ t₀ * t₀ ^ (1 / (2 * s)) * R₀ := by
    rw [similarityX, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hc0 _)]
    refine mul_le_mul ((hp (by positivity)).trans_eq ?_) ((norm_fst_le z.2).trans hzR)
      (norm_nonneg _) (by positivity)
    rw [Real.rpow_add ht₀, Real.rpow_one]
  have hV : ‖similarityV s t₀ ε z‖ ≤ t₀ ^ (1 / (2 * s)) * R₀ := by
    rw [similarityV, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hc0 _)]
    exact mul_le_mul (hp hκ.le) ((norm_snd_le z.2).trans hzR) (norm_nonneg _) (by positivity)
  have hb : 0 ≤ t₀ ^ (1 / (2 * s)) * R₀ := by positivity
  have hX' : ‖similarityX s t₀ ε z‖ ≤ 1 / 2 := hX.trans (by
    nlinarith [mul_le_mul_of_nonneg_right ht₁ hb, mul_nonneg hb hκ.le])
  have hy : ‖similarityV s t₀ ε z - A • similarityX s t₀ ε z‖ ≤ 1 / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hA0]
    have h2 := mul_le_mul_of_nonneg_left hX hA0
    have h3 : A * (t₀ * t₀ ^ (1 / (2 * s)) * R₀) =
        (1 + 1 / (2 * s) + 4) * (t₀ ^ (1 / (2 * s)) * R₀) := by rw [← hA]; ring
    linarith
  rw [barrier, he, show (1 : ℝ) / 4 = 1 / 2 * (1 / 2) by norm_num]
  have hT : 0 < T + 1 := by linarith [hz.2]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ p)
    (mul_le_mul (half_le_profile hX') (half_le_profile hy) (by norm_num) (profile_mem _).1)
    (by norm_num) (by positivity)
  gcongr
  linarith [hz.2]

/-- The bound for the drift of the velocity variable `V - A X` on the support of the barrier. -/
private theorem norm_slope_drift_le {κ : ℝ} (hκ : 0 ≤ κ) (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ 1) (hA : 0 ≤ A)
    {X V : EuclideanSpace ℝ (Fin d)} (hX : ‖X‖ ≤ 1) (hy : ‖V - A • X‖ ≤ 1) :
    ‖-κ • V - A • (-(1 + κ) • X + t₀ • V)‖ ≤ κ * (1 + A) + A * ((1 + κ) + (1 + A)) := by
  have hV := norm_le_of_norm_sub_smul_le hA hX hy
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul A, norm_neg, Real.norm_of_nonneg hκ, Real.norm_of_nonneg hA]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ht₀]
  exact add_le_add (mul_le_of_le_one_right (by positivity) hX)
    ((mul_le_of_le_one_left (norm_nonneg _) ht₁).trans hV)

/-- The choice of the time scale `t₀`, the slope `A` and the initial time `ε` of the barrier. -/
private theorem exists_barrier_scales (hs : 0 < s) {r₀ : ℝ} (hr₀ : 0 < r₀) (Q : ℝ) :
    ∃ t₀ A ε : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ t₀ ^ (1 / (2 * s)) * Q ≤ 1 / 2 ∧ 0 ≤ A ∧
      t₀ * A = 1 + 1 / (2 * s) + 4 ∧ 0 < ε ∧ 2 * ε ≤ t₀ ∧
      (2 * ε / t₀) ^ (1 / (2 * s)) * (1 + A) ≤ r₀ := by
  have hκ : 0 < 1 / (2 * s) := by positivity
  obtain ⟨t₀, ht₀, ht₁, h⟩ := exists_rpow_mul_le hκ Q one_half_pos
  obtain ⟨r, hr, hr1, h'⟩ := exists_rpow_mul_le hκ (1 + (1 + 1 / (2 * s) + 4) / t₀) hr₀
  refine ⟨t₀, (1 + 1 / (2 * s) + 4) / t₀, t₀ / 2 * r, ht₀, ht₁, h, by positivity, by field_simp,
    by positivity, by nlinarith, ?_⟩
  rwa [show 2 * (t₀ / 2 * r) / t₀ = r by field_simp]

/-- **The barrier**: a `C¹` function `φ` with bounded second differences in velocity that is a
classical subsolution for times in `(-δ, T + 1)`, for every kernel of the class. Near time zero its
support is in a small ball, and it is at least `θ` for times in `[1, T]` and `|x|, |v| ≤ R₀`. -/
theorem exists_barrier (d : ℕ) {s lam Lam : ℝ} (hs : 0 < s) (hs1 : s < 1) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) {r₀ R₀ T : ℝ} (hr₀ : 0 < r₀) (hT : 1 ≤ T) :
    ∃ (R₁ θ δ N : ℝ) (φ : Phase d → ℝ), 0 < R₁ ∧ 0 < θ ∧ 0 < δ ∧ ContDiff ℝ 1 φ ∧
      (∀ z, φ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z w, |velocitySecondDiff φ z w| ≤ N * min 1 (‖w‖ ^ 2)) ∧
      (∀ z, z.1 ∈ Ioo (-δ) (T + 1) → R₁ ≤ ‖z.2‖ → φ z = 0) ∧
      (∀ z, z.1 ∈ Ioo (-δ) δ → r₀ ≤ ‖z.2‖ → φ z = 0) ∧
      (∀ z, z.1 ∈ Icc 1 T → ‖z.2‖ ≤ R₀ → θ ≤ φ z) ∧
      ∀ K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ, IsJumpKernel s lam Lam R₁ K →
        ∀ z, z.1 ∈ Ioo (-δ) (T + 1) → transport φ z ≤ jumpOperator K φ z := by
  obtain ⟨C, δ, θ, hC, hδ, -, hθ, hprof⟩ := IsJumpKernel.exists_le_profileJump hs hs1 hlam hLam
  have hκ : 0 < 1 / (2 * s) := by positivity
  obtain ⟨t₀, A, ε, ht₀, ht₁, htR, hA0, hA, hε, hε1, hεr⟩ :=
    exists_barrier_scales hs (half_pos hr₀) (R₀ * (1 / (2 * s) + 6))
  set B := 1 / (2 * s) * (1 + A) + A * ((1 + 1 / (2 * s)) + (1 + A))
  have hB0 : 0 < B := by positivity
  set δ₁ := min δ (t₀ * θ / (4 * B)) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδB : 4 * δ₁ * B ≤ t₀ * θ := by
    linarith [(le_div_iff₀ (by positivity)).1 (min_le_right δ (t₀ * θ / (4 * B)))]
  obtain ⟨p, hp⟩ := exists_nat_ge (1 + (4 * B + C) / δ₁ ^ 2)
  obtain ⟨N, hN⟩ := exists_abs_velocitySecondDiff_barrier_le (d := d) (A := A) (p := p) hs hε ht₀
  have hS : 1 ≤ (T + 2) / t₀ := (one_le_div ht₀).2 (by linarith)
  have hclock {z : Phase d} (h1 : -(ε / 2) < z.1) (h2 : z.1 < T + 1) :
      clock ε z.1 / t₀ ≤ (T + 2) / t₀ := by
    rw [clock_eq hε h1.le]; exact div_le_div_of_nonneg_right (by linarith) ht₀.le
  have hce (t : ℝ) : 0 ≤ clock ε t / t₀ := div_nonneg (by linarith [le_clock hε t]) ht₀.le
  have hRz {z : Phase d} (h1 : -(ε / 2) < z.1) (h2 : z.1 < T + 1)
      (h : barrier s t₀ A ε p z ≠ 0) :
      ‖z.2‖ ≤ (T + 2) / t₀ * ((T + 2) / t₀) ^ (1 / (2 * s)) * (1 + A) :=
    (norm_le_of_barrier_ne_zero hε ht₀ hA0 hS (hclock h1 h2) h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hce _)
        (hclock h1 h2) hκ.le) (by positivity)) (by positivity))
  refine ⟨(T + 2) / t₀ * ((T + 2) / t₀) ^ (1 / (2 * s)) * (1 + A) + 1,
    (ε / (4 * (T + 1))) ^ p * (1 / 4), ε / 2, N, barrier s t₀ A ε p, by positivity, by positivity,
    by positivity, contDiff_barrier hε ht₀, barrier_mem hε, hN,
    fun z hz h ↦ by_contra fun h0 ↦ h.not_gt ((hRz hz.1 hz.2 h0).trans_lt (lt_add_one _)),
    fun z hz h ↦ by_contra fun h0 ↦ h.not_gt ?_,
    fun z ↦ le_barrier hs hε (by linarith) ht₀ ht₁ hA0 hA htR, fun K hK z hz ↦ ?_⟩
  · have h1 : clock ε z.1 / t₀ ≤ 2 * ε / t₀ := by
      rw [clock_eq hε hz.1.le]; gcongr; linarith [hz.2]
    refine (norm_le_of_barrier_ne_zero hε ht₀ hA0 le_rfl
      (h1.trans ((div_le_one ht₀).2 hε1)) h0).trans_lt
        (lt_of_le_of_lt ?_ (hεr.trans_lt (half_lt_self hr₀)))
    rw [one_mul]
    gcongr
    exact hce _
  · refine hK.transport_barrier_le hs hε ht₀ ht₁ hA hC.le hδ₁0 hδB hp
      (fun X V ↦ norm_slope_drift_le hκ.le ht₀.le ht₁ hA0)
      (fun hz hM hMR hy ↦ (hprof hK hz hM hMR hy).imp id fun h h' ↦ h (h'.trans (min_le_left _ _)))
      hz.1 (fun h ↦ (norm_snd_le z.2).trans_lt ((hRz hz.1 hz.2 h).trans_lt (lt_add_one _))) ?_
    refine (Real.rpow_le_rpow (hce _) (hclock hz.1 hz.2) hκ.le).trans ?_
    exact ((le_mul_of_one_le_left (by positivity) hS).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))).trans (lt_add_one _).le

end EllipticRegularity.Kinetic.Nonlocal
