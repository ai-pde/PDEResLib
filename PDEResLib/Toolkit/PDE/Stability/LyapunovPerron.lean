import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.Semilinear
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.Inhomogeneous
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Finite-codimension nonlinear stability (Lyapunov–Perron)

Let `T` be a `C₀`-semigroup on a complex Banach space `X` with a finite-rank projection `P`
commuting with `T`, such that `T` decays at rate `ω` on `ker P` and the unstable part is
controlled backward: `‖y‖ ≤ M e^{νt} ‖T(t) y‖` on `range P` (`ν < ω₁ < ω`). Let `F` be a
nonlinearity with `F(0) = 0` whose Lipschitz constant on small balls tends to `0`. Then for every
small stable datum `x₀ ∈ ker P` there is a small unstable correction `a ∈ range P` such that the
mild solution of `u' = Au + F(u)` from `x₀ + a` exists globally and decays like `e^{−ω₁ t}`
(`exists_decaying_mildSolution`).

Proof: the Lyapunov–Perron integral equation
`u(t) = T(t)x₀ + ∫₀ᵗ T(t − s)(1 − P)F(u(s)) ds − ∫_t^∞ T(t − s)|_{range P} P F(u(s)) ds`
(the backward integral uses the inverse of `T` on the finite-dimensional `range P`) is a
contraction on `{u : sup e^{ω₁ t} ‖u(t)‖ ≤ 2Mδ}`; its solution is a mild solution with
`a = −∫₀^∞ T(−s)|_{range P} P F(u(s)) ds`.

In the formalization the map is written directly in mild form,
`Φ(u)(t) = T(t)(x₀ − c(u)) + ∫₀ᵗ T(t − s) F(u(s)) ds` with `c(u) = ∫₀^∞ S(s) P F(u(s)) ds`
(`S(s)` the inverse of `T(s)` on `range P`, `lpS`), and the splitting `lp_mild_eq` recovers the
Lyapunov–Perron form used for the estimates. The fixed point is taken in the closed ball of
`ℝ →ᵇ X` for the weighted unknown `v(t) = e^{ω₁ t} u(t)` (`ContractingWith.fixedPoint`).
The decay rate on `ker P` must be positive (`0 < ω`); see the counterexample in the docstring of
`exists_decaying_mildSolution`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace C0Semigroup

section Unstable

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (T : C0Semigroup ℂ X) (P : X →L[ℂ] X) (hcomm : ∀ t : ℝ, 0 ≤ t → Commute (T t) P)

local notation "𝒴" => LinearMap.range (P : X →ₗ[ℂ] X)

include hcomm in
/-- The semigroup commutes with the projection. -/
private theorem lp_T_P {t : ℝ} (ht : 0 ≤ t) (x : X) : T t (P x) = P (T t x) := by
  have := congrArg (fun A : X →L[ℂ] X ↦ A x) (hcomm t ht).eq
  simpa using this

/-- The projection is the identity on its range. -/
private theorem lp_P_of_mem (hP : P * P = P) {y : X} (hy : y ∈ 𝒴) : P y = y := by
  obtain ⟨z, rfl⟩ := hy
  have := congrArg (fun A : X →L[ℂ] X ↦ A z) hP
  simpa using this

/-- `T (max s 0)` restricted to the range of `P`. -/
private def lpTY (s : ℝ) : 𝒴 →L[ℂ] 𝒴 :=
  ((T (max s 0)).comp (𝒴).subtypeL).codRestrict 𝒴 fun y ↦ by
    obtain ⟨z, hz⟩ := y.property
    have hz' : P z = y := hz
    refine ⟨T (max s 0) z, ?_⟩
    change P (T (max s 0) z) = T (max s 0) (y : X)
    rw [← hz', lp_T_P T P hcomm (le_max_right s 0)]

/-- The restricted semigroup acts by the semigroup, for nonnegative times. -/
private theorem lpTY_coe (s : ℝ) (y : 𝒴) : (lpTY T P hcomm s y : X) = T (max s 0) y := rfl

/-- The semigroup is injective on the range of the projection. -/
private theorem lpTY_injective (hP : P * P = P) {M ν : ℝ}
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ y : X, P y = y → ‖y‖ ≤ M * Real.exp (ν * t) * ‖T t y‖) (s : ℝ) :
    Function.Injective (lpTY T P hcomm s) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  have h0 : T (max s 0) y = 0 := by
    have := congrArg (fun z : 𝒴 ↦ (z : X)) hy
    simpa [lpTY_coe] using this
  have := hu (max s 0) (le_max_right s 0) y (lp_P_of_mem P hP y.property)
  rw [h0, norm_zero, mul_zero] at this
  exact Subtype.ext (norm_le_zero_iff.1 this)

/-- On the finite-dimensional range of the projection the semigroup is invertible. -/
private theorem lpTY_isUnit [FiniteDimensional ℂ (LinearMap.range (P : X →ₗ[ℂ] X))]
    (hP : P * P = P) {M ν : ℝ}
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ y : X, P y = y → ‖y‖ ≤ M * Real.exp (ν * t) * ‖T t y‖) (s : ℝ) :
    IsUnit (lpTY T P hcomm s) := by
  let e := LinearEquiv.ofInjectiveEndo (lpTY T P hcomm s : 𝒴 →ₗ[ℂ] 𝒴)
    (lpTY_injective T P hcomm hP hu s)
  exact ⟨e.toContinuousLinearEquiv.toUnit, ContinuousLinearMap.ext fun y ↦ rfl⟩

/-- The inverse of `T s` on the range of `P`, composed with `P`. -/
private def lpS (s : ℝ) : X →L[ℂ] X :=
  (𝒴).subtypeL ∘L (Ring.inverse (lpTY T P hcomm s) ∘L
    P.codRestrict 𝒴 fun x ↦ LinearMap.mem_range_self (P : X →ₗ[ℂ] X) x)

/-- The backward operator takes values in the range of the projection. -/
private theorem lpS_mem (s : ℝ) (x : X) : lpS T P hcomm s x ∈ 𝒴 :=
  (Ring.inverse (lpTY T P hcomm s) _).property

variable [FiniteDimensional ℂ (LinearMap.range (P : X →ₗ[ℂ] X))] (hP : P * P = P) {M ν : ℝ}
  (hu : ∀ t : ℝ, 0 ≤ t → ∀ y : X, P y = y → ‖y‖ ≤ M * Real.exp (ν * t) * ‖T t y‖)

include hP hu

/-- The semigroup applied after the backward operator is the projection. -/
private theorem lp_T_lpS {s : ℝ} (hs : 0 ≤ s) (x : X) : T s (lpS T P hcomm s x) = P x := by
  have h1 := Ring.mul_inverse_cancel _ (lpTY_isUnit T P hcomm hP hu s)
  have h2 := congrArg (fun A : 𝒴 →L[ℂ] 𝒴 ↦ ((A ⟨P x, LinearMap.mem_range_self _ x⟩ : 𝒴) : X)) h1
  simp only [mul_apply_eq_comp, one_apply_eq_self, lpTY_coe,
    max_eq_left hs] at h2
  exact h2

/-- The backward operator inverts the semigroup on the range of the projection. -/
private theorem lp_lpS_T {s : ℝ} (hs : 0 ≤ s) {y : X} (hy : P y = y) :
    lpS T P hcomm s (T s y) = y := by
  have h1 := Ring.inverse_mul_cancel _ (lpTY_isUnit T P hcomm hP hu s)
  have hy' : y ∈ 𝒴 := ⟨y, hy⟩
  have h2 := congrArg (fun A : 𝒴 →L[ℂ] 𝒴 ↦ ((A ⟨y, hy'⟩ : 𝒴) : X)) h1
  simp only [mul_apply_eq_comp, one_apply_eq_self] at h2
  have h3 : P.codRestrict 𝒴 (fun x ↦ LinearMap.mem_range_self (P : X →ₗ[ℂ] X) x) (T s y) =
      lpTY T P hcomm s ⟨y, hy'⟩ := by
    apply Subtype.ext
    change P (T s y) = T (max s 0) y
    rw [max_eq_left hs, ← lp_T_P T P hcomm hs, hy]
  change ((Ring.inverse (lpTY T P hcomm s) _ : 𝒴) : X) = y
  erw [h3]
  exact h2

omit [FiniteDimensional ℂ (LinearMap.range (P : X →ₗ[ℂ] X))] hu in
/-- The projection does not change values of the backward operator. -/
private theorem lp_P_lpS (s : ℝ) (x : X) : P (lpS T P hcomm s x) = lpS T P hcomm s x :=
  lp_P_of_mem P hP (lpS_mem T P hcomm s x)

omit [FiniteDimensional ℂ (LinearMap.range (P : X →ₗ[ℂ] X))] hu in
/-- The backward operator only sees the projected part of its argument. -/
private theorem lp_lpS_P (s : ℝ) (x : X) : lpS T P hcomm s (P x) = lpS T P hcomm s x := by
  change ((Ring.inverse (lpTY T P hcomm s) _ : 𝒴) : X) =
    ((Ring.inverse (lpTY T P hcomm s) _ : 𝒴) : X)
  congr 2
  exact Subtype.ext (lp_P_of_mem P hP (LinearMap.mem_range_self _ x))

/-- The backward operator grows at most like `exp (ν s)`. -/
private theorem lp_norm_lpS_le (hM : 0 ≤ M) {s : ℝ} (hs : 0 ≤ s) (x : X) :
    ‖lpS T P hcomm s x‖ ≤ M * Real.exp (ν * s) * (‖P‖ * ‖x‖) := by
  have := hu s hs _ (lp_P_lpS T P hcomm hP s x)
  rw [lp_T_lpS T P hcomm hP hu hs] at this
  exact this.trans (mul_le_mul_of_nonneg_left (P.le_opNorm x)
    (mul_nonneg hM (Real.exp_pos _).le))

/-- `T t ∘ S s = T (t - s)` on the range of `P` for `s ≤ t`. -/
private theorem lp_T_lpS_of_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : X) :
    T t (lpS T P hcomm s x) = T (t - s) (P x) := by
  have : T t = T (t - s) * T s := by rw [← T.map_add (sub_nonneg.2 hst) hs, sub_add_cancel]
  rw [this, mul_apply_eq_comp, lp_T_lpS T P hcomm hP hu hs]

/-- `T t ∘ S s = S (s - t)` on the range of `P` for `t ≤ s`. -/
private theorem lp_T_lpS_of_ge {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (x : X) :
    T t (lpS T P hcomm s x) = lpS T P hcomm (s - t) x := by
  have hst : 0 ≤ s - t := sub_nonneg.2 hts
  have hPw : P (T t (lpS T P hcomm s x)) = T t (lpS T P hcomm s x) := by
    rw [← lp_T_P T P hcomm ht, lp_P_lpS T P hcomm hP]
  have hTw : T (s - t) (T t (lpS T P hcomm s x)) = P x := by
    rw [← mul_apply_eq_comp, ← T.map_add hst ht, sub_add_cancel,
      lp_T_lpS T P hcomm hP hu (ht.trans hts)]
  rw [← lp_lpS_T T P hcomm hP hu hst hPw, hTw, lp_lpS_P T P hcomm hP]

omit hP hu in
/-- The restricted semigroup is continuous in time. -/
private theorem lp_continuous_lpTY : Continuous (lpTY T P hcomm) := by
  refine continuous_clm_apply.2 fun y ↦ ?_
  refine continuous_induced_rng.2 ?_
  exact (T.continuousOn_apply (y : X)).comp_continuous (continuous_id.max continuous_const)
    fun s ↦ le_max_right s 0

/-- The backward operator is continuous in time. -/
private theorem lp_continuous_lpS : Continuous (lpS T P hcomm) := by
  have : CompleteSpace 𝒴 := FiniteDimensional.completeSpace ℂ 𝒴
  have hinv : Continuous fun s ↦ Ring.inverse (lpTY T P hcomm s) := by
    refine continuous_iff_continuousAt.2 fun s ↦ ?_
    have hU := lpTY_isUnit T P hcomm hP hu s
    have := NormedRing.inverse_continuousAt (R := 𝒴 →L[ℂ] 𝒴) hU.unit
    rw [hU.unit_spec] at this
    exact this.comp (lp_continuous_lpTY T P hcomm).continuousAt
  exact continuous_const.clm_comp (hinv.clm_comp continuous_const)

end Unstable


/-! ### Elementary exponential integrals -/

/-- The convolution of two decaying exponentials. -/
private theorem lp_integral_exp {ω ω₁ : ℝ} (hω₁ : ω₁ < ω) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s) - ω₁ * s) =
      (Real.exp (-ω₁ * t) - Real.exp (-ω * t)) / (ω - ω₁) := by
  have hne : ω - ω₁ ≠ 0 := (sub_pos.2 hω₁).ne'
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s ↦ Real.exp (-ω * (t - s) - ω₁ * s) / (ω - ω₁))
      (Real.exp (-ω * (t - s) - ω₁ * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s ↦ -ω * (t - s) - ω₁ * s) (ω - ω₁) s := by
      have := (((hasDerivAt_id s).const_sub t).const_mul (-ω)).sub ((hasDerivAt_id s).const_mul ω₁)
      exact this.congr_deriv (by ring)
    exact (h1.exp.div_const (ω - ω₁)).congr_deriv (mul_div_cancel_right₀ _ hne)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  rw [sub_self, mul_zero, zero_sub, sub_zero, mul_zero, sub_zero, ← sub_div]
  ring_nf

section Integrals

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [CompleteSpace X]
  (T : C0Semigroup ℂ X) (P : X →L[ℂ] X) (hcomm : ∀ t : ℝ, 0 ≤ t → Commute (T t) P)
  [FiniteDimensional ℂ (LinearMap.range (P : X →ₗ[ℂ] X))] (hP : P * P = P) {M ω ν ω₁ : ℝ}
  (hM : 0 ≤ M) (hν : ν < ω₁) (hω₁ : ω₁ < ω)
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ x : X, P x = 0 → ‖T t x‖ ≤ M * Real.exp (-ω * t) * ‖x‖)
  (hu : ∀ t : ℝ, 0 ≤ t → ∀ y : X, P y = y → ‖y‖ ≤ M * Real.exp (ν * t) * ‖T t y‖)

/-- The Lyapunov–Perron correction `∫₀^∞ S(s) P h(s) ds`. -/
private def lpC (h : ℝ → X) : X := ∫ s in Ioi (0 : ℝ), lpS T P hcomm s (h s)

omit [NormedSpace ℝ X] [CompleteSpace X] in
include hP hM hu in
/-- Bound for the backward operator applied to a decaying forcing. -/
private theorem lp_norm_lpS_shift_le {h : ℝ → X} {D : ℝ}
    (hD : ∀ s : ℝ, 0 ≤ s → ‖h s‖ ≤ D * Real.exp (-ω₁ * s)) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    ‖lpS T P hcomm (s - t) (h s)‖ ≤
      M * ‖P‖ * D * Real.exp (-ν * t) * Real.exp ((ν - ω₁) * s) := by
  have he : Real.exp (ν * (s - t)) * Real.exp (-ω₁ * s) =
      Real.exp (-ν * t) * Real.exp ((ν - ω₁) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc ‖lpS T P hcomm (s - t) (h s)‖ ≤ M * Real.exp (ν * (s - t)) * (‖P‖ * ‖h s‖) :=
        lp_norm_lpS_le T P hcomm hP hu hM (sub_nonneg.2 hts) _
    _ ≤ M * Real.exp (ν * (s - t)) * (‖P‖ * (D * Real.exp (-ω₁ * s))) := by
        gcongr
        exact hD s (ht.trans hts)
    _ = _ := by linear_combination (M * ‖P‖ * D) * he

omit [NormedSpace ℝ X] in
include hP hM hu hν in
omit [CompleteSpace X] in
/-- The integrand of the backward integral from `t` is integrable. -/
private theorem lp_integrableOn_lpS {h : ℝ → X} (hh : Continuous h) {D : ℝ}
    (hD : ∀ s : ℝ, 0 ≤ s → ‖h s‖ ≤ D * Real.exp (-ω₁ * s)) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ lpS T P hcomm (s - t) (h s)) (Ioi t) := by
  have hg := (integrableOn_exp_mul_Ioi (sub_neg.2 hν) t).const_mul
    (M * ‖P‖ * D * Real.exp (-ν * t))
  refine hg.mono' ?_ ?_
  · exact (((lp_continuous_lpS T P hcomm hP hu).comp (continuous_id.sub continuous_const)).clm_apply
      hh).aestronglyMeasurable
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      lp_norm_lpS_shift_le T P hcomm hP hM hu hD ht (le_of_lt hs)

omit [NormedSpace ℝ X] in
include hP hM hu hν in
omit [CompleteSpace X] in
/-- The integrand of the backward integral from `0` is integrable. -/
private theorem lp_integrableOn_lpS_zero {h : ℝ → X} (hh : Continuous h) {D : ℝ}
    (hD : ∀ s : ℝ, 0 ≤ s → ‖h s‖ ≤ D * Real.exp (-ω₁ * s)) :
    IntegrableOn (fun s ↦ lpS T P hcomm s (h s)) (Ioi 0) := by
  simpa only [sub_zero] using lp_integrableOn_lpS T P hcomm hP hM hν hu hh hD le_rfl

omit [CompleteSpace X] in
include hP hM hu hν in
/-- The backward integral of a decaying forcing decays at the same rate. -/
private theorem lp_norm_integral_lpS_le {h : ℝ → X} {D : ℝ}
    (hD : ∀ s : ℝ, 0 ≤ s → ‖h s‖ ≤ D * Real.exp (-ω₁ * s)) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in Ioi t, lpS T P hcomm (s - t) (h s)‖ ≤
      M * ‖P‖ * D / (ω₁ - ν) * Real.exp (-ω₁ * t) := by
  have hg := (integrableOn_exp_mul_Ioi (sub_neg.2 hν) t).const_mul
    (M * ‖P‖ * D * Real.exp (-ν * t))
  refine (norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi
    fun s hs ↦ lp_norm_lpS_shift_le T P hcomm hP hM hu hD ht (le_of_lt hs))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi (sub_neg.2 hν)]
  have he : Real.exp (-ν * t) * Real.exp ((ν - ω₁) * t) = Real.exp (-ω₁ * t) := by
    rw [← Real.exp_add]; ring_nf
  have hne : ν - ω₁ ≠ 0 := (sub_neg.2 hν).ne
  have hne' : ω₁ - ν ≠ 0 := (sub_pos.2 hν).ne'
  rw [← he]
  field_simp
  ring

omit [CompleteSpace X] [FiniteDimensional ℂ (LinearMap.range (P : X →ₗ[ℂ] X))] in
include hs in
/-- The forward integral of the complementary part of a decaying forcing decays at the same rate. -/
private theorem lp_norm_integral_Q_le {h : ℝ → X} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ s : ℝ, 0 ≤ s → ‖h s‖ ≤ D * Real.exp (-ω₁ * s)) (hPP : ∀ x, P (P x) = P x)
    (hω₁ : ω₁ < ω) (hM : 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in (0 : ℝ)..t, T (t - s) (h s - P (h s))‖ ≤
      M * (1 + ‖P‖) * D / (ω - ω₁) * Real.exp (-ω₁ * t) := by
  have hb : ∀ s ∈ Ioc (0 : ℝ) t, ‖T (t - s) (h s - P (h s))‖ ≤
      M * (1 + ‖P‖) * D * Real.exp (-ω * (t - s) - ω₁ * s) := by
    intro s hst
    have hker : P (h s - P (h s)) = 0 := by rw [map_sub, hPP, sub_self]
    have hQ : ‖h s - P (h s)‖ ≤ (1 + ‖P‖) * ‖h s‖ := by
      have := norm_sub_le (h s) (P (h s))
      have := P.le_opNorm (h s)
      linarith
    have he : Real.exp (-ω * (t - s) - ω₁ * s) = Real.exp (-ω * (t - s)) * Real.exp (-ω₁ * s) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    calc ‖T (t - s) (h s - P (h s))‖ ≤ M * Real.exp (-ω * (t - s)) * ‖h s - P (h s)‖ :=
          hs _ (sub_nonneg.2 hst.2) _ hker
      _ ≤ M * Real.exp (-ω * (t - s)) * ((1 + ‖P‖) * (D * Real.exp (-ω₁ * s))) := by
          gcongr
          exact hQ.trans (by gcongr; exact hD s hst.1.le)
      _ = _ := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall hb) (by
    apply Continuous.intervalIntegrable; fun_prop)).trans ?_
  rw [intervalIntegral.integral_const_mul, lp_integral_exp hω₁]
  have hpos : 0 < ω - ω₁ := sub_pos.2 hω₁
  rw [show M * (1 + ‖P‖) * D / (ω - ω₁) * Real.exp (-ω₁ * t) =
    M * (1 + ‖P‖) * D * (Real.exp (-ω₁ * t) / (ω - ω₁)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hpos.le



omit [NormedSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℂ (LinearMap.range (P : X →ₗ[ℂ] X))] in
/-- The integrand of the Duhamel term is integrable. -/
private theorem lp_intervalIntegrable_T [CompleteSpace X] {g : ℝ → X} (hg : Continuous g) {t : ℝ}
    (ht : 0 ≤ t) : IntervalIntegrable (fun s ↦ T (t - s) (g s)) volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le ht]
  exact T.continuousOn_uncurry.comp (f := fun s ↦ (t - s, g s))
    ((continuousOn_const.sub continuousOn_id).prodMk hg.continuousOn)
    fun s hs ↦ ⟨sub_nonneg.2 hs.2, mem_univ _⟩

include hP hM hu hν in
/-- `T t ∫₀^∞ S(s) P h(s) ds = ∫₀ᵗ T(t - s) P h(s) ds + ∫ₜ^∞ S(s - t) P h(s) ds`. -/
private theorem lp_T_lpC {h : ℝ → X} (hh : Continuous h) {D : ℝ}
    (hD : ∀ s : ℝ, 0 ≤ s → ‖h s‖ ≤ D * Real.exp (-ω₁ * s)) {t : ℝ} (ht : 0 ≤ t) :
    T t (lpC T P hcomm h) = (∫ s in (0 : ℝ)..t, T (t - s) (P (h s))) +
      ∫ s in Ioi t, lpS T P hcomm (s - t) (h s) := by
  have hint0 := lp_integrableOn_lpS_zero T P hcomm hP hM hν hu hh hD
  rw [lpC, ← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hint0.mono_set Ioc_subset_Ioi_self) (hint0.mono_set (Ioi_subset_Ioi ht)),
    _root_.map_add, ← (T t).integral_comp_comm (hint0.mono_set Ioc_subset_Ioi_self),
    ← (T t).integral_comp_comm (hint0.mono_set (Ioi_subset_Ioi ht)),
    intervalIntegral.integral_of_le ht]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      lp_T_lpS_of_le T P hcomm hP hu hs.1.le hs.2 _
  · exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      lp_T_lpS_of_ge T P hcomm hP hu ht (le_of_lt hs) _

include hP hM hu hν in
/-- The Lyapunov–Perron form of the mild solution with corrected datum `x₀ - lpC h`. -/
private theorem lp_mild_eq {h : ℝ → X} (hh : Continuous h) {D : ℝ}
    (hD : ∀ s : ℝ, 0 ≤ s → ‖h s‖ ≤ D * Real.exp (-ω₁ * s)) (x₀ : X) {t : ℝ} (ht : 0 ≤ t) :
    T.mild (x₀ - lpC T P hcomm h) h t = T t x₀ + (∫ s in (0 : ℝ)..t, T (t - s) (h s - P (h s))) -
      ∫ s in Ioi t, lpS T P hcomm (s - t) (h s) := by
  have hi1 := lp_intervalIntegrable_T T hh ht
  have hi2 := lp_intervalIntegrable_T T (g := fun s ↦ P (h s)) (P.continuous.comp hh) ht
  have hsub : (∫ s in (0 : ℝ)..t, T (t - s) (h s - P (h s))) =
      (∫ s in (0 : ℝ)..t, T (t - s) (h s)) - ∫ s in (0 : ℝ)..t, T (t - s) (P (h s)) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun s _ ↦ map_sub _ _ _
  rw [C0Semigroup.mild, map_sub, lp_T_lpC T P hcomm hP hM hν hu hh hD ht, hsub]
  abel

/-- The constant of the Lyapunov–Perron estimates. -/
private def lpκ (P : X →L[ℂ] X) (M ω ν ω₁ : ℝ) : ℝ :=
  M * (1 + ‖P‖) / (ω - ω₁) + M * ‖P‖ / (ω₁ - ν)

include hP hM hu hν hω₁ hs in
/-- With the corrected initial value, the mild solution decays like `exp (-ω₁ t)`. -/
private theorem lp_norm_mild_le {h : ℝ → X} (hh : Continuous h) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ s : ℝ, 0 ≤ s → ‖h s‖ ≤ D * Real.exp (-ω₁ * s)) {x₀ : X} (hx₀ : P x₀ = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖T.mild (x₀ - lpC T P hcomm h) h t‖ ≤
      (M * ‖x₀‖ + lpκ P M ω ν ω₁ * D) * Real.exp (-ω₁ * t) := by
  have hPP : ∀ x, P (P x) = P x := fun x ↦ lp_P_of_mem P hP (LinearMap.mem_range_self _ x)
  rw [lp_mild_eq T P hcomm hP hM hν hu hh hD x₀ ht]
  have h1 : ‖T t x₀‖ ≤ M * ‖x₀‖ * Real.exp (-ω₁ * t) := by
    calc ‖T t x₀‖ ≤ M * Real.exp (-ω * t) * ‖x₀‖ := hs t ht x₀ hx₀
      _ ≤ M * Real.exp (-ω₁ * t) * ‖x₀‖ := by gcongr
      _ = _ := by ring
  have h2 := lp_norm_integral_Q_le T P hs hD0 hD hPP hω₁ hM ht
  have h3 := lp_norm_integral_lpS_le T P hcomm hP hM hν hu hD ht
  calc _ ≤ ‖T t x₀‖ + ‖∫ s in (0 : ℝ)..t, T (t - s) (h s - P (h s))‖ +
        ‖∫ s in Ioi t, lpS T P hcomm (s - t) (h s)‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ ≤ M * ‖x₀‖ * Real.exp (-ω₁ * t) + M * (1 + ‖P‖) * D / (ω - ω₁) * Real.exp (-ω₁ * t) +
        M * ‖P‖ * D / (ω₁ - ν) * Real.exp (-ω₁ * t) := add_le_add (add_le_add h1 h2) h3
    _ = _ := by unfold lpκ; ring

include hP hM hu hν in
/-- The difference of two corrected mild solutions is the one for the difference of the forcings. -/
private theorem lp_mild_sub {h₁ h₂ : ℝ → X} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    {D₁ D₂ : ℝ} (hD₁ : ∀ s : ℝ, 0 ≤ s → ‖h₁ s‖ ≤ D₁ * Real.exp (-ω₁ * s))
    (hD₂ : ∀ s : ℝ, 0 ≤ s → ‖h₂ s‖ ≤ D₂ * Real.exp (-ω₁ * s)) (x₀ : X) {t : ℝ} (ht : 0 ≤ t) :
    T.mild (x₀ - lpC T P hcomm h₁) h₁ t - T.mild (x₀ - lpC T P hcomm h₂) h₂ t =
      T.mild (0 - lpC T P hcomm (fun s ↦ h₁ s - h₂ s)) (fun s ↦ h₁ s - h₂ s) t := by
  have hc : lpC T P hcomm (fun s ↦ h₁ s - h₂ s) = lpC T P hcomm h₁ - lpC T P hcomm h₂ := by
    rw [lpC, lpC, lpC, ← integral_sub (lp_integrableOn_lpS_zero T P hcomm hP hM hν hu hh₁ hD₁)
      (lp_integrableOn_lpS_zero T P hcomm hP hM hν hu hh₂ hD₂)]
    simp only [map_sub]
  have hi : (∫ s in (0 : ℝ)..t, T (t - s) (h₁ s - h₂ s)) =
      (∫ s in (0 : ℝ)..t, T (t - s) (h₁ s)) - ∫ s in (0 : ℝ)..t, T (t - s) (h₂ s) := by
    rw [← intervalIntegral.integral_sub (lp_intervalIntegrable_T T hh₁ ht)
      (lp_intervalIntegrable_T T hh₂ ht)]
    simp only [map_sub]
  rw [C0Semigroup.mild, C0Semigroup.mild, C0Semigroup.mild, hc, hi]
  simp only [map_sub, _root_.map_zero]
  abel

include hP hM hu hν in
/-- The correction lies in the range of the projection. -/
private theorem lp_P_lpC {h : ℝ → X} (hh : Continuous h) {D : ℝ}
    (hD : ∀ s : ℝ, 0 ≤ s → ‖h s‖ ≤ D * Real.exp (-ω₁ * s)) :
    P (lpC T P hcomm h) = lpC T P hcomm h := by
  rw [lpC, ← P.integral_comp_comm (lp_integrableOn_lpS_zero T P hcomm hP hM hν hu hh hD)]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ lp_P_lpS T P hcomm hP s (h s))

omit [CompleteSpace X] in
include hP hM hu hν in
/-- The correction is bounded by the size of the forcing. -/
private theorem lp_norm_lpC_le {h : ℝ → X} {D : ℝ}
    (hD : ∀ s : ℝ, 0 ≤ s → ‖h s‖ ≤ D * Real.exp (-ω₁ * s)) :
    ‖lpC T P hcomm h‖ ≤ M * ‖P‖ * D / (ω₁ - ν) := by
  have := lp_norm_integral_lpS_le T P hcomm hP hM hν hu hD (t := 0) le_rfl
  rw [lpC]
  simpa only [sub_zero, mul_zero, Real.exp_zero, mul_one] using this

omit [FiniteDimensional ℂ (LinearMap.range (P : X →ₗ[ℂ] X))] in
/-- The mild solution with continuous forcing is continuous on `[0, ∞)`. -/
private theorem lp_continuousOn_mild [IsScalarTower ℝ ℂ X] {h : ℝ → X} (hh : Continuous h)
    (x : X) : ContinuousOn (T.mild x h) (Ici 0) := by
  intro t ht
  have hc := T.continuousOn_mild (τ := t + 1) hh.continuousOn x t ⟨ht, by linarith⟩
  refine hc.mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

end Integrals


section Main

open scoped BoundedContinuousFunction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- The real structure of `X` is the restriction of the complex one (both are continuous). -/
private theorem lp_isScalarTower : IsScalarTower ℝ ℂ X := by
  refine ⟨fun r c x ↦ ?_⟩
  let φ : ℝ →+ X :=
    { toFun := fun r ↦ (r : ℂ) • (c • x), map_zero' := by rw [Complex.ofReal_zero, zero_smul],
      map_add' := fun a b ↦ by rw [Complex.ofReal_add, add_smul] }
  have hφ : Continuous φ := Complex.continuous_ofReal.smul continuous_const
  have h := map_real_smul φ hφ r 1
  change ((r • (1 : ℝ) : ℝ) : ℂ) • (c • x) = r • (((1 : ℝ) : ℂ) • (c • x)) at h
  rw [smul_eq_mul, mul_one, Complex.ofReal_one, one_smul] at h
  rw [Complex.real_smul, mul_smul, h]

/-- The core statement, with `1 ≤ M`, `0 ≤ ω₁` and a compatible real structure. -/
private theorem lp_core [IsScalarTower ℝ ℂ X] (T : C0Semigroup ℂ X) (P : X →L[ℂ] X)
    (hP : P * P = P) [FiniteDimensional ℂ (LinearMap.range (P : X →ₗ[ℂ] X))]
    (hcomm : ∀ t : ℝ, 0 ≤ t → Commute (T t) P) {M ω ν ω₁ : ℝ} (hM : 1 ≤ M) (hν : ν < ω₁)
    (hω₁ : ω₁ < ω) (hω₁0 : 0 ≤ ω₁)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x : X, P x = 0 → ‖T t x‖ ≤ M * Real.exp (-ω * t) * ‖x‖)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ y : X, P y = y → ‖y‖ ≤ M * Real.exp (ν * t) * ‖T t y‖)
    (F : X → X) (hF0 : F 0 = 0)
    (hFlip : ∀ ε > 0, ∃ r > 0, ∀ x y : X, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ ε * ‖x - y‖) :
    ∃ δ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ x₀ : X, P x₀ = 0 → ‖x₀‖ ≤ δ →
      ∃ a : X, P a = a ∧ ‖a‖ ≤ K * ‖x₀‖ ∧ ∃ u : ℝ → X,
        (∀ τ : ℝ, 0 ≤ τ → T.IsMildSolution F (x₀ + a) τ u) ∧
        ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ K * Real.exp (-ω₁ * t) * ‖x₀‖ := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  set κ := lpκ P M ω ν ω₁ with hκ
  have hκpos : 0 < κ := by
    have h1 : 0 < M * (1 + ‖P‖) / (ω - ω₁) := div_pos (by positivity) (sub_pos.2 hω₁)
    have h2 : 0 ≤ M * ‖P‖ / (ω₁ - ν) := div_nonneg (by positivity) (sub_pos.2 hν).le
    simp only [hκ, lpκ]; linarith
  set ε := 1 / (2 * κ) with hε
  have hεpos : 0 < ε := by positivity
  have hκε : κ * ε = 1 / 2 := by rw [hε]; field_simp
  obtain ⟨r, hr, hFr⟩ := hFlip ε hεpos
  have hFb : ∀ x : X, ‖x‖ ≤ r → ‖F x‖ ≤ ε * ‖x‖ := fun x hx ↦ by
    simpa [hF0] using hFr x 0 hx (by simp [hr.le])
  have hFc : ContinuousOn F (Metric.closedBall 0 r) := by
    have : LipschitzOnWith (Real.toNNReal ε) F (Metric.closedBall 0 r) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Real.coe_toNNReal _ hεpos.le, dist_eq_norm, dist_eq_norm]
      exact hFr x y (by simpa using hx) (by simpa using hy)
    exact this.continuousOn
  refine ⟨r / (2 * M), by positivity, 2 * M + 2 * M * M * ‖P‖ * ε / (ω₁ - ν),
    by have := (sub_pos.2 hν).le; positivity, fun x₀ hx₀ hx₀δ ↦ ?_⟩
  set R := 2 * M * ‖x₀‖ with hR
  have hR0 : 0 ≤ R := by positivity
  have hRr : R ≤ r := by
    have := mul_le_mul_of_nonneg_left hx₀δ (by positivity : (0 : ℝ) ≤ 2 * M)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  -- weighted unknowns `u(s) = e^{-ω₁ s} v(s)` (frozen for `s ≤ 0`)
  set uOf : (ℝ →ᵇ X) → ℝ → X := fun v s ↦ Real.exp (-ω₁ * max s 0) • v (max s 0) with huOf
  have hmax : Continuous fun s : ℝ ↦ max s 0 := continuous_id.max continuous_const
  have hexp1 : ∀ s : ℝ, Real.exp (-ω₁ * max s 0) ≤ 1 := fun s ↦
    Real.exp_le_one_iff.2 (by nlinarith [le_max_right s 0])
  have huc : ∀ v, Continuous (uOf v) := fun v ↦
    (Real.continuous_exp.comp (continuous_const.mul hmax)).smul (v.continuous.comp hmax)
  have hun : ∀ v s, ‖uOf v s‖ ≤ Real.exp (-ω₁ * max s 0) * ‖v‖ := fun v s ↦ by
    rw [huOf, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (Real.exp_pos _).le
  have hud : ∀ v w s, ‖uOf v s - uOf w s‖ ≤ Real.exp (-ω₁ * max s 0) * dist v w := by
    intro v w s
    rw [huOf, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (v.dist_coe_le_dist _) (Real.exp_pos _).le
  have hur : ∀ v ∈ Metric.closedBall (0 : ℝ →ᵇ X) R, ∀ s, ‖uOf v s‖ ≤ r := by
    intro v hv s
    have hv' : ‖v‖ ≤ R := mem_closedBall_zero_iff.1 hv
    calc ‖uOf v s‖ ≤ Real.exp (-ω₁ * max s 0) * ‖v‖ := hun v s
      _ ≤ 1 * R := mul_le_mul (hexp1 s) hv' (norm_nonneg _) zero_le_one
      _ ≤ r := by linarith
  -- the nonlinearity along `u`
  set hOf : (ℝ →ᵇ X) → ℝ → X := fun v s ↦ F (uOf v s) with hhOf
  have hhc : ∀ v ∈ Metric.closedBall (0 : ℝ →ᵇ X) R, Continuous (hOf v) := fun v hv ↦
    hFc.comp_continuous (huc v) fun s ↦ mem_closedBall_zero_iff.2 (hur v hv s)
  have hhb : ∀ v ∈ Metric.closedBall (0 : ℝ →ᵇ X) R, ∀ s : ℝ, 0 ≤ s →
      ‖hOf v s‖ ≤ ε * R * Real.exp (-ω₁ * s) := by
    intro v hv s hs0
    have h1 := hun v s
    rw [max_eq_left hs0] at h1
    calc ‖hOf v s‖ ≤ ε * ‖uOf v s‖ := hFb _ (hur v hv s)
      _ ≤ ε * (Real.exp (-ω₁ * s) * R) := by
          gcongr; exact h1.trans (by gcongr; exact mem_closedBall_zero_iff.1 hv)
      _ = _ := by ring
  have hhd : ∀ v ∈ Metric.closedBall (0 : ℝ →ᵇ X) R, ∀ w ∈ Metric.closedBall (0 : ℝ →ᵇ X) R,
      ∀ s : ℝ, 0 ≤ s → ‖hOf v s - hOf w s‖ ≤ ε * dist v w * Real.exp (-ω₁ * s) := by
    intro v hv w hw s hs0
    have h1 := hud v w s
    rw [max_eq_left hs0] at h1
    calc ‖hOf v s - hOf w s‖ ≤ ε * ‖uOf v s - uOf w s‖ := hFr _ _ (hur v hv s) (hur w hw s)
      _ ≤ ε * (Real.exp (-ω₁ * s) * dist v w) := by gcongr
      _ = _ := by ring
  -- the Lyapunov–Perron map in weighted form
  set ΦOf : (ℝ →ᵇ X) → ℝ → X := fun v t ↦ Real.exp (ω₁ * max t 0) •
    T.mild (x₀ - lpC T P hcomm (hOf v)) (hOf v) (max t 0) with hΦOf
  have hΦc : ∀ v ∈ Metric.closedBall (0 : ℝ →ᵇ X) R, Continuous (ΦOf v) := fun v hv ↦
    (Real.continuous_exp.comp (continuous_const.mul hmax)).smul
      ((lp_continuousOn_mild T (hhc v hv) _).comp_continuous hmax fun t ↦ le_max_right t 0)
  have hcancel : ∀ t : ℝ, Real.exp (ω₁ * t) * Real.exp (-ω₁ * t) = 1 := fun t ↦ by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hΦb : ∀ v ∈ Metric.closedBall (0 : ℝ →ᵇ X) R, ∀ t, ‖ΦOf v t‖ ≤ R := by
    intro v hv t
    have := lp_norm_mild_le T P hcomm hP hM0 hν hω₁ hs hu (hhc v hv)
      (by positivity : 0 ≤ ε * R) (hhb v hv) hx₀ (le_max_right t 0)
    rw [hΦOf, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp (ω₁ * max t 0) *
          ((M * ‖x₀‖ + κ * (ε * R)) * Real.exp (-ω₁ * max t 0)) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = M * ‖x₀‖ + κ * ε * R := by
          rw [mul_comm, mul_assoc, mul_comm (Real.exp _), hcancel]; ring
      _ = R := by rw [hκε, hR]; ring
  let B := Metric.closedBall (0 : ℝ →ᵇ X) R
  let Ψ : B → B := fun v ↦
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (ΦOf v) (hΦc v v.property) R (hΦb v v.property),
      mem_closedBall_zero_iff.2 ((BoundedContinuousFunction.norm_le hR0).2 (hΦb v v.property))⟩
  have hΨ : ContractingWith (1 / 2) Ψ := by
    refine ⟨by norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
    rw [Subtype.dist_eq, Subtype.dist_eq]
    have hd0 : 0 ≤ dist (v : ℝ →ᵇ X) w := dist_nonneg
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t ↦ ?_
    simp only [Ψ, BoundedContinuousFunction.coe_ofNormedAddCommGroup, hΦOf]
    rw [dist_eq_norm, ← smul_sub,
      lp_mild_sub T P hcomm hP hM0 hν hu (hhc v v.property) (hhc w w.property)
      (hhb v v.property) (hhb w w.property) x₀ (le_max_right t 0), norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have := lp_norm_mild_le T P hcomm hP hM0 hν hω₁ hs hu
      ((hhc v v.property).sub (hhc w w.property)) (by positivity : 0 ≤ ε * dist (v : ℝ →ᵇ X) w)
      (hhd v v.property w w.property) (_root_.map_zero P) (le_max_right t 0)
    calc _ ≤ Real.exp (ω₁ * max t 0) * ((M * ‖(0 : X)‖ + κ * (ε * dist (v : ℝ →ᵇ X) w)) *
          Real.exp (-ω₁ * max t 0)) := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = κ * ε * dist (v : ℝ →ᵇ X) w := by
          rw [mul_comm, mul_assoc, mul_comm (Real.exp _), hcancel, norm_zero]; ring
      _ = _ := by rw [hκε]; norm_num
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self hR0⟩⟩
  set v := ContractingWith.fixedPoint Ψ hΨ
  have hfix : Ψ v = v := ContractingWith.fixedPoint_isFixedPt hΨ
  set h := hOf v
  have hkey : ∀ t : ℝ, 0 ≤ t → uOf v t = T.mild (x₀ - lpC T P hcomm h) h t := by
    intro t ht
    have h1 := congrArg (fun z : B ↦ (z : ℝ →ᵇ X) t) hfix
    simp only [Ψ, BoundedContinuousFunction.coe_ofNormedAddCommGroup, hΦOf,
      max_eq_left ht] at h1
    rw [huOf]
    simp only [max_eq_left ht]
    rw [← h1, smul_smul, mul_comm, hcancel, one_smul]
  have hD := hhb v v.property
  refine ⟨-lpC T P hcomm h, by
    rw [map_neg, lp_P_lpC T P hcomm hP hM0 hν hu (hhc v v.property) hD], ?_,
    uOf v, fun τ _ ↦ ⟨(huc v).continuousOn, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rw [norm_neg]
    refine (lp_norm_lpC_le T P hcomm hP hM0 hν hu hD).trans ?_
    calc M * ‖P‖ * (ε * R) / (ω₁ - ν) = 2 * M * M * ‖P‖ * ε / (ω₁ - ν) * ‖x₀‖ := by
          rw [hR]; ring
      _ ≤ _ := by gcongr; linarith
  · rw [hkey t ht.1, C0Semigroup.mild, sub_eq_add_neg]
  · have h1 := hun v t
    rw [max_eq_left ht] at h1
    have hv' : ‖(v : ℝ →ᵇ X)‖ ≤ R := mem_closedBall_zero_iff.1 v.property
    calc ‖uOf v t‖ ≤ Real.exp (-ω₁ * t) * R := h1.trans (by gcongr)
      _ = 2 * M * Real.exp (-ω₁ * t) * ‖x₀‖ := by rw [hR]; ring
      _ ≤ _ := by
          gcongr
          have := (sub_pos.2 hν).le
          have : 0 ≤ 2 * M * M * ‖P‖ * ε / (ω₁ - ν) := by positivity
          linarith

end Main

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Lyapunov–Perron finite-codimension stability.**

The hypothesis `0 < ω` (decay on `ker P`) cannot be dropped: for `X = ℂ`, `P = 0`, `T t = e^{t}`,
`F x = x²`, `M = 1`, `ω = -1`, `ω₁ = -2`, `ν = -3`, all other hypotheses hold, but the solution
of `u' = u + u²` from any datum `x₀ > 0` blows up in finite time. -/
theorem exists_decaying_mildSolution (T : C0Semigroup ℂ X) (P : X →L[ℂ] X) (hP : P * P = P)
    (hPfin : FiniteDimensional ℂ (LinearMap.range (P : X →ₗ[ℂ] X)))
    (hcomm : ∀ t : ℝ, 0 ≤ t → Commute (T t) P) {M ω ν ω₁ : ℝ} (hν : ν < ω₁) (hω₁ : ω₁ < ω)
    (hω : 0 < ω)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x : X, P x = 0 → ‖T t x‖ ≤ M * Real.exp (-ω * t) * ‖x‖)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ y : X, P y = y → ‖y‖ ≤ M * Real.exp (ν * t) * ‖T t y‖)
    (F : X → X) (hF0 : F 0 = 0)
    (hFlip : ∀ ε > 0, ∃ r > 0, ∀ x y : X, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ ε * ‖x - y‖) :
    ∃ δ > 0, ∃ K : ℝ, ∀ x₀ : X, P x₀ = 0 → ‖x₀‖ ≤ δ →
      ∃ a : X, P a = a ∧ ‖a‖ ≤ K * ‖x₀‖ ∧ ∃ u : ℝ → X,
        (∀ τ : ℝ, 0 ≤ τ → T.IsMildSolution F (x₀ + a) τ u) ∧
        ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ K * Real.exp (-ω₁ * t) * ‖x₀‖ := by
  have : IsScalarTower ℝ ℂ X := lp_isScalarTower
  have hs' : ∀ t : ℝ, 0 ≤ t → ∀ x : X, P x = 0 →
      ‖T t x‖ ≤ max M 1 * Real.exp (-ω * t) * ‖x‖ :=
    fun t ht x hx ↦ (hs t ht x hx).trans (by gcongr; exact le_max_left M 1)
  have hu' : ∀ t : ℝ, 0 ≤ t → ∀ y : X, P y = y →
      ‖y‖ ≤ max M 1 * Real.exp (ν * t) * ‖T t y‖ :=
    fun t ht y hy ↦ (hu t ht y hy).trans (by gcongr; exact le_max_left M 1)
  obtain ⟨δ, hδ, K, hK0, hK⟩ := lp_core T P hP hcomm (le_max_right M 1)
    (hν.trans_le (le_max_left ω₁ 0)) (max_lt hω₁ hω) (le_max_right ω₁ 0) hs' hu' F hF0 hFlip
  refine ⟨δ, hδ, K, fun x₀ hx₀ hx₀δ ↦ ?_⟩
  obtain ⟨a, ha, haK, u, hmild, hdec⟩ := hK x₀ hx₀ hx₀δ
  refine ⟨a, ha, haK, u, hmild, fun t ht ↦ (hdec t ht).trans ?_⟩
  gcongr
  nlinarith [le_max_left ω₁ 0]

end C0Semigroup

end
