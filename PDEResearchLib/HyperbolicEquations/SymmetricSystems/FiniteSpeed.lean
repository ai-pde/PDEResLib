import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite speed of propagation for symmetric hyperbolic systems

For a linear symmetric system with coefficients depending on `(t, x)`,

  `∂_t U + Σ_k A_k(t, x) ∂_k U + B(t, x) U = 0`,   `A_k` symmetric,

on a real inner product space `E` of states, let `c` bound the characteristic speeds on the cone
`K = {(t, x) : 0 ≤ t ≤ T, ‖x − x₀‖ ≤ R − c t}`: `|Σ_k ν_k ⟨A_k ξ, ξ⟩| ≤ c ‖ξ‖²` for `‖ν‖ ≤ 1`.
If `U(0) = 0` on the ball `‖x − x₀‖ ≤ R`, then `U = 0` on `K` (`eq_zero_on_cone`).

The theorem is stated for `C¹` solutions on `[0, T] × ℝⁿ` (time derivative `Ut` given explicitly,
one-sided at the endpoints). It applies to quasilinear systems along a solution (freeze
`A_k(t, x) = A_k(U(t, x))`) and to differences of two solutions
(`Quasilinear/LocalExistence/DomainOfDependence.lean`).

Proof: with a smooth nondecreasing `ψ` vanishing on `(−∞, 0]` and
`φ(t, x) = ψ((R − ct)² − ‖x − x₀‖²)`, the weighted energy `E(t) = ∫ φ |U|²` satisfies (integration
by parts in `x`; `φ(t, ·)` is compactly supported in the cone)

  `E' = ∫ φ_t |U|² + Σ_k ∂_k φ ⟨A_k U, U⟩ + ∫ φ ⟨(Σ_k ∂_k A_k − 2B) U, U⟩`,

and `φ_t |U|² + Σ_k ∂_kφ ⟨A_k U, U⟩ = −2ψ' (c(R − ct)|U|² + ⟨A(x − x₀) U, U⟩) ≤ 0` on the cone. So
`E' ≤ C E`, `E(0) = 0`, and Grönwall gives `E ≡ 0`, hence `U = 0` where `φ > 0`, and on `K` by
continuity.

## Implementation notes

* `ψ = expNegInvGlue`; the hypotheses are bundled in `FiniteSpeed.Hyp`.
* `E'` is computed at interior times `t ∈ (0, T)` (differentiation under the integral sign,
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`); Grönwall is the monotonicity of
  `e^{−Mt} E(t)` (`FiniteSpeed.eq_zero_of_deriv_le`), which only needs continuity at `0`.
* Integration by parts is `∫ ∂_k(φ ⟨A_k U, U⟩) = 0`
  (`integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`).
* Boundary points of `K` are reached by continuity in time (`c > 0`) or in space (`c = 0`,
  `R > 0`). In the degenerate case `c = R = 0`, `K = [0, T] × {x₀}`, the speed bound forces
  `A_k(t, x₀) = 0` and `U(·, x₀)` solves `U_t = −B U` (`FiniteSpeed.degenerate`).
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace HyperbolicEquations

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The backward cone `{(t, x) : 0 ≤ t ≤ T, ‖x − x₀‖ ≤ R − c t}`. -/
def cone (x₀ : Sp n) (R c T : ℝ) : Set (ℝ × Sp n) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ T ∧ ‖p.2 - x₀‖ ≤ R - c * p.1}

namespace FiniteSpeed

/-! ### The cutoff profile `ψ = expNegInvGlue` -/

/-- The derivative of the cutoff profile. -/
def ψ' : ℝ → ℝ := deriv expNegInvGlue

/-- The derivative of `expNegInvGlue` at `s` is `ψ' s`. -/
lemma hasDerivAt_ψ (s : ℝ) : HasDerivAt expNegInvGlue (ψ' s) s :=
  ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt

/-- `expNegInvGlue` is continuous. -/
@[fun_prop] lemma continuous_ψ : Continuous expNegInvGlue :=
  (expNegInvGlue.contDiff (n := 0)).continuous

/-- `ψ'` is continuous. -/
@[fun_prop] lemma continuous_ψ' : Continuous ψ' :=
  (expNegInvGlue.contDiff (n := 1)).continuous_deriv le_rfl

/-- `ψ' s` is nonnegative. -/
lemma ψ'_nonneg (s : ℝ) : 0 ≤ ψ' s := expNegInvGlue.monotone.deriv_nonneg

/-- If `s ≤ 0`, then `ψ' s` vanishes. -/
lemma ψ'_eq_zero {s : ℝ} (hs : s ≤ 0) : ψ' s = 0 := by
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
  rw [expNegInvGlue.zero_of_nonpos hs]
  exact expNegInvGlue.nonneg y

/-! ### Generic lemmas -/

/-- If `f` is continuous on `Icc 0 T ×ˢ univ` and `t ∈ Icc 0 T`, then the map `fun x => f (t, x)`
is continuous. -/
lemma continuous_slice {F : Type*} [TopologicalSpace F] {f : ℝ × Sp n → F} {T t : ℝ}
    (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) (ht : t ∈ Icc 0 T) : Continuous fun x => f (t, x) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩

/-- If `f` is continuous on `Icc 0 T ×ˢ univ`, then `fun t => f (t, x)` is continuous on `Icc 0
T`. -/
lemma continuousOn_tslice {F : Type*} [TopologicalSpace F] {f : ℝ × Sp n → F} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) (x : Sp n) :
    ContinuousOn (fun t => f (t, x)) (Icc 0 T) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ht => ⟨ht, mem_univ x⟩

/-- If `f` is continuous on `Icc 0 T ×ˢ univ` and `∀ t ∈ Icc 0 T, ∀ x, R < ‖x - x₀‖ → f (t, x) =
0`, then there exists `C` such that for every `t ∈ Icc 0 T`, for every `x`, the norm of `f (t, x)`
is bounded above by `(Metric.closedBall x₀ R).indicator (fun _ => C) x`. -/
lemma exists_bound {f : ℝ × Sp n → ℝ} {x₀ : Sp n} {R T : ℝ}
    (hf : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hz : ∀ t ∈ Icc 0 T, ∀ x, R < ‖x - x₀‖ → f (t, x) = 0) :
    ∃ C, ∀ t ∈ Icc 0 T, ∀ x,
      ‖f (t, x)‖ ≤ (Metric.closedBall x₀ R).indicator (fun _ => C) x := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ R)).exists_bound_of_continuousOn
    (hf.mono (prod_mono subset_rfl (subset_univ _)))
  refine ⟨C, fun t ht x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall x₀ R
  · rw [indicator_of_mem hx]; exact hC _ ⟨ht, hx⟩
  · rw [indicator_of_notMem hx, hz t ht x (by simpa [dist_eq_norm] using hx), norm_zero]

/-- `(Metric.closedBall x₀ R).indicator fun _ => C` is integrable. -/
lemma integrable_indicator_closedBall (x₀ : Sp n) (R C : ℝ) :
    Integrable ((Metric.closedBall x₀ R).indicator fun _ => C) :=
  (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
    Metric.isClosed_closedBall.measurableSet

/-- If `h` is continuous and `∀ x, R < ‖x - x₀‖ → h x = 0`, then `h` is integrable. -/
lemma integrable_of_vanish {F : Type*} [NormedAddCommGroup F] {h : Sp n → F} {x₀ : Sp n} {R : ℝ}
    (hc : Continuous h) (hz : ∀ x, R < ‖x - x₀‖ → h x = 0) : Integrable h :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall x₀ R)
    fun x hx => hz x (by simpa [dist_eq_norm] using hx))

/-- Assume `∀ x, HasLineDerivAt ℝ F (F' x) x v`, `F` is integrable, and `F'` is integrable. Then
`∫ x, F' x` vanishes. -/
lemma integral_lineDeriv_eq_zero {F F' : Sp n → ℝ} {v : Sp n}
    (hF : ∀ x, HasLineDerivAt ℝ F (F' x) x v) (hFi : Integrable F) (hF'i : Integrable F') :
    ∫ x, F' x = 0 := by
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (f := fun _ => (1 : ℝ)) (f' := fun _ => 0) (g := F) (g' := F') (v := v) (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) (by simpa using hF'i) (by simpa using hFi)
    (fun x _ => by simpa using (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt v)
    (fun x _ => hF x)
  simpa using this

/-- Grönwall: `e ≥ 0`, `e(0) = 0`, `e' ≤ M e` ⇒ `e = 0`. -/
lemma eq_zero_of_deriv_le {e d : ℝ → ℝ} {M T : ℝ} (hc : ContinuousOn e (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt e (d t) t) (hle : ∀ t ∈ Ioo 0 T, d t ≤ M * e t)
    (h0 : e 0 = 0) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ e t) : ∀ t ∈ Icc 0 T, e t = 0 := by
  set h := fun t => Real.exp (-(M * t)) * e t with hh
  have hder : ∀ t ∈ Ioo 0 T, HasDerivAt h (Real.exp (-(M * t)) * (d t - M * e t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => Real.exp (-(M * s))) (Real.exp (-(M * t)) * -M) t := by
      have := ((hasDerivAt_id' t).const_mul (-M)).exp
      simp only [mul_one, neg_mul] at this
      exact this
    have h2 : HasDerivAt (fun s => Real.exp (-(M * s)) * e s)
        (Real.exp (-(M * t)) * -M * e t + Real.exp (-(M * t)) * d t) t := h1.mul (hd t ht)
    exact h2.congr_deriv (by ring)
  have hanti : AntitoneOn h (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul
        hc
    · rw [interior_Icc]
      exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hder t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle t ht])
  intro t ht
  have h1 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [hh, mul_zero, neg_zero, Real.exp_zero, h0] at h1
  have h2 := hnn t ht
  have h3 := Real.exp_pos (-(M * t))
  by_contra hne
  have : 0 < e t := lt_of_le_of_ne h2 (Ne.symm hne)
  nlinarith

/-- Speed bound for an arbitrary vector `w` (scaling of `hspeed`). -/
lemma speed_bound {A : Fin n → ℝ → Sp n → E →L[ℝ] E} {x₀ : Sp n} {R c T : ℝ} {p : ℝ × Sp n}
    (hspeed : ∀ p ∈ cone x₀ R c T, ∀ ν : Sp n, ‖ν‖ ≤ 1 → ∀ ξ : E,
      |∑ k, ν k * ⟪A k p.1 p.2 ξ, ξ⟫| ≤ c * ‖ξ‖ ^ 2)
    (hp : p ∈ cone x₀ R c T) (w : Sp n) (ξ : E) :
    |∑ k, w k * ⟪A k p.1 p.2 ξ, ξ⟫| ≤ c * ‖w‖ * ‖ξ‖ ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h := hspeed p hp (‖w‖⁻¹ • w)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']) ξ
  have : ∑ k, w k * ⟪A k p.1 p.2 ξ, ξ⟫ =
      ‖w‖ * ∑ k, (‖w‖⁻¹ • w) k * ⟪A k p.1 p.2 ξ, ξ⟫ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [this, abs_mul, abs_of_pos hw']
  calc ‖w‖ * |∑ k, (‖w‖⁻¹ • w) k * ⟪A k p.1 p.2 ξ, ξ⟫| ≤ ‖w‖ * (c * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h hw'.le
    _ = c * ‖w‖ * ‖ξ‖ ^ 2 := by ring


/-! ### The weighted energy -/

/-- The hypotheses of `eq_zero_on_cone`, bundled. -/
structure Hyp (A : Fin n → ℝ → Sp n → E →L[ℝ] E) (B : ℝ → Sp n → E →L[ℝ] E)
    (U Ut : ℝ → Sp n → E) (x₀ : Sp n) (R c T : ℝ) : Prop where
  /-- `c` is nonnegative. -/
  hc : 0 ≤ c
  /-- `T` is nonnegative. -/
  hT : 0 ≤ T
  /-- `c * T` is bounded above by `R`. -/
  hcT : c * T ≤ R
  /-- For every `t ∈ Icc 0 T`, `U t` is differentiable. -/
  hUx : ∀ t ∈ Icc 0 T, Differentiable ℝ (U t)
  /-- For every `t ∈ Icc 0 T`, for every `x`, the derivative of the map `fun τ => U τ x` within
  `Icc 0 T` at `t` is `Ut t x`. -/
  hUt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun τ => U τ x) (Ut t x) (Icc 0 T) t
  /-- `(fun p : ℝ × Sp n => U p.1 p.2)` is continuous on `Icc 0 T ×ˢ univ`. -/
  hcU : ContinuousOn (fun p : ℝ × Sp n => U p.1 p.2) (Icc 0 T ×ˢ univ)
  /-- `(fun p : ℝ × Sp n => Ut p.1 p.2)` is continuous on `Icc 0 T ×ˢ univ`. -/
  hcUt : ContinuousOn (fun p : ℝ × Sp n => Ut p.1 p.2) (Icc 0 T ×ˢ univ)
  /-- `(fun p : ℝ × Sp n => fderiv ℝ (U p.1) p.2)` is continuous on `Icc 0 T ×ˢ univ`. -/
  hcDU : ContinuousOn (fun p : ℝ × Sp n => fderiv ℝ (U p.1) p.2) (Icc 0 T ×ˢ univ)
  /-- For every `k`, for every `t ∈ Icc 0 T`, `A k t` is differentiable. -/
  hAx : ∀ k, ∀ t ∈ Icc 0 T, Differentiable ℝ (A k t)
  /-- For every `k`, `(fun p : ℝ × Sp n => A k p.1 p.2)` is continuous on `Icc 0 T ×ˢ univ`. -/
  hcA : ∀ k, ContinuousOn (fun p : ℝ × Sp n => A k p.1 p.2) (Icc 0 T ×ˢ univ)
  /-- For every `k`, `(fun p : ℝ × Sp n => fderiv ℝ (A k p.1) p.2)` is continuous on `Icc 0 T ×ˢ
  univ`. -/
  hcDA : ∀ k, ContinuousOn (fun p : ℝ × Sp n => fderiv ℝ (A k p.1) p.2) (Icc 0 T ×ˢ univ)
  /-- `(fun p : ℝ × Sp n => B p.1 p.2)` is continuous on `Icc 0 T ×ˢ univ`. -/
  hcB : ContinuousOn (fun p : ℝ × Sp n => B p.1 p.2) (Icc 0 T ×ˢ univ)
  /-- For every `k t x`, for every `ξ η : E`, `⟪A k t x ξ, η⟫` equals `⟪ξ, A k t x η⟫`. -/
  hsym : ∀ k t x, ∀ ξ η : E, ⟪A k t x ξ, η⟫ = ⟪ξ, A k t x η⟫
  /-- For every `p ∈ cone x₀ R c T`, for every `ν : Sp n`, if the norm of `ν` is bounded above by
  `1`, then for every `ξ : E`, the absolute value of `∑ k, ν k * ⟪A k p.1 p.2 ξ, ξ⟫` is bounded
  above by `c * ‖ξ‖ ^ 2`. -/
  hspeed : ∀ p ∈ cone x₀ R c T, ∀ ν : Sp n, ‖ν‖ ≤ 1 → ∀ ξ : E,
    |∑ k, ν k * ⟪A k p.1 p.2 ξ, ξ⟫| ≤ c * ‖ξ‖ ^ 2
  /-- For every `p ∈ cone x₀ R c T`, `Ut p.1 p.2 + ∑ k, A k p.1 p.2 (fderiv ℝ (U p.1) p.2
  (EuclideanSpace.single k 1)) + B p.1 p.2 (U p.1 p.2)` vanishes. -/
  heq : ∀ p ∈ cone x₀ R c T,
    Ut p.1 p.2 + ∑ k, A k p.1 p.2 (fderiv ℝ (U p.1) p.2 (EuclideanSpace.single k 1)) +
      B p.1 p.2 (U p.1 p.2) = 0
  /-- For every `x : Sp n`, if the norm of `x - x₀` is bounded above by `R`, then `U 0 x`
  vanishes. -/
  h0 : ∀ x : Sp n, ‖x - x₀‖ ≤ R → U 0 x = 0

/-- The argument `ρ(t)² − ‖x − x₀‖²` of the cutoff, `ρ(t) = R − c t`. -/
def sArg (x₀ : Sp n) (R c t : ℝ) (x : Sp n) : ℝ := (R - c * t) ^ 2 - ‖x - x₀‖ ^ 2

/-- `fun p : ℝ × Sp n => sArg x₀ R c p.1 p.2` is continuous. -/
@[fun_prop] lemma continuous_sArg (x₀ : Sp n) (R c : ℝ) :
    Continuous fun p : ℝ × Sp n => sArg x₀ R c p.1 p.2 := by
  unfold sArg; fun_prop

/-- Assume `0 ≤ c`, `c * T ≤ R`, `t ≤ T`, and `0 < sArg x₀ R c t x`. Then the norm of `x - x₀` is
strictly less than `R - c * t`. -/
lemma lt_of_sArg_pos {x₀ x : Sp n} {R c t T : ℝ} (hc : 0 ≤ c) (hcT : c * T ≤ R) (ht : t ≤ T)
    (h : 0 < sArg x₀ R c t x) : ‖x - x₀‖ < R - c * t := by
  unfold sArg at h
  have : 0 ≤ R - c * t := by nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) this two_ne_zero).1 (by linarith)

/-- Assume `0 ≤ c`, `c * T ≤ R`, `t ∈ Icc 0 T`, and `R < ‖x - x₀‖`. Then `sArg x₀ R c t x` is
negative. -/
lemma sArg_neg {x₀ x : Sp n} {R c t T : ℝ} (hc : 0 ≤ c) (hcT : c * T ≤ R) (ht : t ∈ Icc 0 T)
    (h : R < ‖x - x₀‖) : sArg x₀ R c t x < 0 := by
  unfold sArg
  have h1 : 0 ≤ R - c * t := by nlinarith [ht.2]
  have h2 : R - c * t ≤ R := by nlinarith [ht.1]
  nlinarith

/-- The energy density `φ |U|²`. -/
def dens (U : ℝ → Sp n → E) (x₀ : Sp n) (R c t : ℝ) (x : Sp n) : ℝ :=
  expNegInvGlue (sArg x₀ R c t x) * ‖U t x‖ ^ 2

/-- Its time derivative `φ_t |U|² + 2 φ ⟪U, U_t⟫`. -/
def ddens (U Ut : ℝ → Sp n → E) (x₀ : Sp n) (R c t : ℝ) (x : Sp n) : ℝ :=
  ψ' (sArg x₀ R c t x) * (2 * (R - c * t) * -c) * ‖U t x‖ ^ 2 +
    expNegInvGlue (sArg x₀ R c t x) * (2 * ⟪U t x, Ut t x⟫)

/-- The `k`-th coordinate vector. -/
abbrev ebasis (k : Fin n) : Sp n := EuclideanSpace.single k 1

/-- The flux `φ ⟪A_k U, U⟫`. -/
def flux (A : Fin n → ℝ → Sp n → E →L[ℝ] E) (U : ℝ → Sp n → E) (x₀ : Sp n) (R c t : ℝ)
    (k : Fin n) (x : Sp n) : ℝ :=
  expNegInvGlue (sArg x₀ R c t x) * ⟪A k t x (U t x), U t x⟫

/-- Its derivative `∂_k (φ ⟪A_k U, U⟫)`. -/
def dflux (A : Fin n → ℝ → Sp n → E →L[ℝ] E) (U : ℝ → Sp n → E) (x₀ : Sp n) (R c t : ℝ)
    (k : Fin n) (x : Sp n) : ℝ :=
  ψ' (sArg x₀ R c t x) * (-(2 * ⟪x - x₀, ebasis k⟫) * ⟪A k t x (U t x), U t x⟫) +
    expNegInvGlue (sArg x₀ R c t x) * (⟪fderiv ℝ (A k t) x (ebasis k) (U t x), U t x⟫ +
      2 * ⟪A k t x (fderiv ℝ (U t) x (ebasis k)), U t x⟫)

/-- If the derivative of `fun τ => U τ x` at `t` is `Ut t x`, then the derivative of `fun τ =>
dens U x₀ R c τ x` at `t` is `ddens U Ut x₀ R c t x`. -/
lemma hasDerivAt_dens {U Ut : ℝ → Sp n → E} {x₀ x : Sp n} {R c t : ℝ}
    (hU : HasDerivAt (fun τ => U τ x) (Ut t x) t) :
    HasDerivAt (fun τ => dens U x₀ R c τ x) (ddens U Ut x₀ R c t x) t := by
  have hs : HasDerivAt (fun τ => sArg x₀ R c τ x) (2 * (R - c * t) * -c) t := by
    have h1 : HasDerivAt (fun τ => R - c * τ) (-(c * 1)) t :=
      ((hasDerivAt_id' t).const_mul c).const_sub R
    have h2 : HasDerivAt (fun τ => (R - c * τ) ^ 2 - ‖x - x₀‖ ^ 2)
        (↑(2 : ℕ) * (R - c * t) ^ (2 - 1) * -(c * 1)) t := (h1.pow 2).sub_const _
    unfold sArg
    convert h2 using 1
    ring
  exact ((hasDerivAt_ψ _).comp t hs).mul hU.norm_sq

/-- Assume `∀ ξ η : E, ⟪A k t x ξ, η⟫ = ⟪ξ, A k t x η⟫`, `U t` is differentiable at `x`, and `A k
t` is differentiable at `x`. Then the derivative of `flux A U x₀ R c t k` along `x` at `ebasis k`
is `dflux A U x₀ R c t k x`. -/
lemma hasLineDerivAt_flux {A : Fin n → ℝ → Sp n → E →L[ℝ] E} {U : ℝ → Sp n → E}
    {x₀ x : Sp n} {R c t : ℝ} {k : Fin n}
    (hsym : ∀ ξ η : E, ⟪A k t x ξ, η⟫ = ⟪ξ, A k t x η⟫)
    (hUd : DifferentiableAt ℝ (U t) x) (hAd : DifferentiableAt ℝ (A k t) x) :
    HasLineDerivAt ℝ (flux A U x₀ R c t k) (dflux A U x₀ R c t k x) x (ebasis k) := by
  set v := ebasis k
  have hU : HasDerivAt (fun r : ℝ => U t (x + r • v)) (fderiv ℝ (U t) x v) 0 :=
    hUd.hasFDerivAt.hasLineDerivAt v
  have hA : HasDerivAt (fun r : ℝ => A k t (x + r • v)) (fderiv ℝ (A k t) x v) 0 :=
    hAd.hasFDerivAt.hasLineDerivAt v
  have hs : HasDerivAt (fun r : ℝ => sArg x₀ R c t (x + r • v)) (-(2 * ⟪x - x₀, v⟫)) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => x + r • v - x₀) ((1 : ℝ) • v) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x).sub_const x₀
    have h2 : HasDerivAt (fun r : ℝ => (R - c * t) ^ 2 - ‖x + r • v - x₀‖ ^ 2)
        (0 - 2 * ⟪x + (0 : ℝ) • v - x₀, (1 : ℝ) • v⟫) 0 := (hasDerivAt_const _ _).sub h1.norm_sq
    unfold sArg
    convert h2 using 1
    simp
  have hQ := (hA.clm_apply hU).inner ℝ hU
  have : HasDerivAt (fun r : ℝ => expNegInvGlue (sArg x₀ R c t (x + r • v)) *
      ⟪A k t (x + r • v) (U t (x + r • v)), U t (x + r • v)⟫) _ 0 :=
    ((hasDerivAt_ψ _).comp 0 hs).mul hQ
  unfold HasLineDerivAt flux dflux
  convert this using 1 <;> try rfl
  simp only [v, zero_smul, add_zero, Function.comp_apply, inner_add_left]
  rw [hsym (U t x) (fderiv ℝ (U t) x (ebasis k)),
    real_inner_comm ((A k t x) (fderiv ℝ (U t) x (ebasis k))) (U t x)]
  ring

/-- `sArg x₀ R c t` is continuous. -/
@[fun_prop] lemma continuous_sArg' (x₀ : Sp n) (R c t : ℝ) : Continuous (sArg x₀ R c t) := by
  unfold sArg; fun_prop

/-- The zeroth-order operator `Σ_k ∂_k A_k − 2 B`. -/
def lowOp (A : Fin n → ℝ → Sp n → E →L[ℝ] E) (B : ℝ → Sp n → E →L[ℝ] E) (t : ℝ) (x : Sp n) :
    E →L[ℝ] E :=
  ∑ k, fderiv ℝ (A k t) x (ebasis k) - (2 : ℝ) • B t x

variable {A : Fin n → ℝ → Sp n → E →L[ℝ] E} {B : ℝ → Sp n → E →L[ℝ] E} {U Ut : ℝ → Sp n → E}
  {x₀ : Sp n} {R c T : ℝ}

/-- If `Hyp A B U Ut x₀ R c T`, then `(fun p : ℝ × Sp n => lowOp A B p.1 p.2)` is continuous on
`Icc 0 T ×ˢ univ`. -/
lemma continuousOn_lowOp (H : Hyp A B U Ut x₀ R c T) :
    ContinuousOn (fun p : ℝ × Sp n => lowOp A B p.1 p.2) (Icc 0 T ×ˢ univ) :=
  (continuousOn_finsetSum _ fun k _ => (H.hcDA k).clm_apply continuousOn_const).sub
    (H.hcB.const_smul (2 : ℝ))

/-- The pointwise energy inequality `∂_t(φ|U|²) + Σ_k ∂_k(φ⟪A_k U, U⟫) ≤ M φ |U|²`. -/
lemma pointwise (H : Hyp A B U Ut x₀ R c T) {M t : ℝ} {x : Sp n} (ht : t ∈ Icc 0 T)
    (hM : (t, x) ∈ cone x₀ R c T → ‖lowOp A B t x‖ ≤ M) :
    ddens U Ut x₀ R c t x + ∑ k, dflux A U x₀ R c t k x ≤ M * dens U x₀ R c t x := by
  by_cases hs : sArg x₀ R c t x ≤ 0
  · simp [ddens, dflux, dens, expNegInvGlue.zero_of_nonpos hs, ψ'_eq_zero hs]
  push Not at hs
  have hlt := lt_of_sArg_pos H.hc H.hcT ht.2 hs
  have hp : (t, x) ∈ cone x₀ R c T := ⟨ht.1, ht.2, hlt.le⟩
  have hUt : Ut t x = -(∑ k, A k t x (fderiv ℝ (U t) x (ebasis k)) + B t x (U t x)) :=
    eq_neg_iff_add_eq_zero.2 (by rw [← add_assoc]; exact H.heq _ hp)
  have hsum : ∑ k, dflux A U x₀ R c t k x =
      ψ' (sArg x₀ R c t x) * (-2 * ∑ k, ⟪x - x₀, ebasis k⟫ * ⟪A k t x (U t x), U t x⟫) +
      expNegInvGlue (sArg x₀ R c t x) * ∑ k, (⟪fderiv ℝ (A k t) x (ebasis k) (U t x), U t x⟫ +
        2 * ⟪A k t x (fderiv ℝ (U t) x (ebasis k)), U t x⟫) := by
    simp only [dflux]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hX : -(c * (R - c * t) * ‖U t x‖ ^ 2) ≤
      ∑ k, ⟪x - x₀, ebasis k⟫ * ⟪A k t x (U t x), U t x⟫ := by
    have h1 := speed_bound H.hspeed hp (x - x₀) (U t x)
    have h2 : ∑ k, ⟪x - x₀, ebasis k⟫ * ⟪A k t x (U t x), U t x⟫ =
        ∑ k, (x - x₀) k * ⟪A k t x (U t x), U t x⟫ := by
      simp [EuclideanSpace.inner_single_right]
    have h3 : c * ‖x - x₀‖ * ‖U t x‖ ^ 2 ≤ c * (R - c * t) * ‖U t x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlt.le H.hc) (by positivity)
    rw [h2]
    linarith [neg_abs_le (∑ k, (x - x₀) k * ⟪A k t x (U t x), U t x⟫)]
  have hY : 2 * ⟪U t x, Ut t x⟫ + ∑ k, (⟪fderiv ℝ (A k t) x (ebasis k) (U t x), U t x⟫ +
        2 * ⟪A k t x (fderiv ℝ (U t) x (ebasis k)), U t x⟫) =
      ⟪lowOp A B t x (U t x), U t x⟫ := by
    rw [hUt]
    simp [lowOp, inner_add_right, inner_sub_right, inner_sum, real_inner_smul_right,
      Finset.sum_add_distrib, ← Finset.mul_sum, real_inner_comm (U t x)]
    ring
  have hY' : ⟪lowOp A B t x (U t x), U t x⟫ ≤ M * ‖U t x‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖lowOp A B t x (U t x)‖ * ‖U t x‖ ≤ ‖lowOp A B t x‖ * ‖U t x‖ * ‖U t x‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ M * ‖U t x‖ * ‖U t x‖ := by gcongr; exact hM hp
      _ = M * ‖U t x‖ ^ 2 := by ring
  rw [hsum]
  unfold ddens dens
  nlinarith [mul_nonneg (ψ'_nonneg (sArg x₀ R c t x))
      (show 0 ≤ c * (R - c * t) * ‖U t x‖ ^ 2 +
        ∑ k, ⟪x - x₀, ebasis k⟫ * ⟪A k t x (U t x), U t x⟫ by linarith),
    mul_le_mul_of_nonneg_left (hY.symm ▸ hY' :
      2 * ⟪U t x, Ut t x⟫ + ∑ k, (⟪fderiv ℝ (A k t) x (ebasis k) (U t x), U t x⟫ +
        2 * ⟪A k t x (fderiv ℝ (U t) x (ebasis k)), U t x⟫) ≤ M * ‖U t x‖ ^ 2)
      (expNegInvGlue.nonneg (sArg x₀ R c t x))]

/-- Assume `t ∈ Icc 0 T`, `R < ‖x - x₀‖`, and `Hyp A B U Ut x₀ R c T`. Then `dens U x₀ R c t x`
vanishes and `ddens U Ut x₀ R c t x` vanishes and `(∀ k, flux A U x₀ R c t k x = 0)` and for every
`k`, `dflux A U x₀ R c t k x` vanishes. -/
lemma vanish (H : Hyp A B U Ut x₀ R c T) {t : ℝ} {x : Sp n} (ht : t ∈ Icc 0 T)
    (hx : R < ‖x - x₀‖) :
    dens U x₀ R c t x = 0 ∧ ddens U Ut x₀ R c t x = 0 ∧ (∀ k, flux A U x₀ R c t k x = 0) ∧
      ∀ k, dflux A U x₀ R c t k x = 0 := by
  have hs := (sArg_neg H.hc H.hcT ht hx).le
  simp [dens, ddens, flux, dflux, expNegInvGlue.zero_of_nonpos hs, ψ'_eq_zero hs]

/-- If `t ∈ Icc 0 T` and `Hyp A B U Ut x₀ R c T`, then `dens U x₀ R c t` is continuous and `ddens
U Ut x₀ R c t` is continuous and `(∀ k, Continuous (flux A U x₀ R c t k))` and for every `k`,
`dflux A U x₀ R c t k` is continuous. -/
lemma continuous_all (H : Hyp A B U Ut x₀ R c T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (dens U x₀ R c t) ∧ Continuous (ddens U Ut x₀ R c t) ∧
      (∀ k, Continuous (flux A U x₀ R c t k)) ∧ ∀ k, Continuous (dflux A U x₀ R c t k) := by
  have hU : Continuous (U t) := continuous_slice H.hcU ht
  have hUt : Continuous (Ut t) := continuous_slice H.hcUt ht
  have hDU : Continuous fun x => fderiv ℝ (U t) x := continuous_slice H.hcDU ht
  refine ⟨?_, ?_, fun k => ?_, fun k => ?_⟩
  · unfold dens; fun_prop
  · unfold ddens; fun_prop
  · have hA : Continuous (A k t) := continuous_slice (H.hcA k) ht
    unfold flux; fun_prop
  · have hA : Continuous (A k t) := continuous_slice (H.hcA k) ht
    have hDA : Continuous fun x => fderiv ℝ (A k t) x := continuous_slice (H.hcDA k) ht
    unfold dflux; fun_prop

/-- If `Hyp A B U Ut x₀ R c T`, then `(fun p : ℝ × Sp n => dens U x₀ R c p.1 p.2)` is continuous
on `Icc 0 T ×ˢ univ`. -/
lemma continuousOn_dens (H : Hyp A B U Ut x₀ R c T) :
    ContinuousOn (fun p : ℝ × Sp n => dens U x₀ R c p.1 p.2) (Icc 0 T ×ˢ univ) := by
  have := H.hcU; unfold dens; fun_prop

/-- If `Hyp A B U Ut x₀ R c T`, then `(fun p : ℝ × Sp n => ddens U Ut x₀ R c p.1 p.2)` is
continuous on `Icc 0 T ×ˢ univ`. -/
lemma continuousOn_ddens (H : Hyp A B U Ut x₀ R c T) :
    ContinuousOn (fun p : ℝ × Sp n => ddens U Ut x₀ R c p.1 p.2) (Icc 0 T ×ˢ univ) := by
  have := H.hcU; have := H.hcUt; unfold ddens; fun_prop

/-- If `t ∈ Ioo 0 T` and `Hyp A B U Ut x₀ R c T`, then `ddens U Ut x₀ R c t` is integrable and the
derivative of `(fun τ => ∫ x, dens U x₀ R c τ x)` at `t` is `(∫ x, ddens U Ut x₀ R c t x)`. -/
lemma energy_hasDerivAt (H : Hyp A B U Ut x₀ R c T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Integrable (ddens U Ut x₀ R c t) ∧
      HasDerivAt (fun τ => ∫ x, dens U x₀ R c τ x) (∫ x, ddens U Ut x₀ R c t x) t := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨C, hC⟩ := exists_bound (continuousOn_ddens H) fun τ hτ x hx => (vanish H hτ hx).2.1
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds ht.1 ht.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ =>
      (continuous_all H (Ioo_subset_Icc_self hτ)).1.aestronglyMeasurable)
    (integrable_of_vanish (continuous_all H ht').1 fun x hx => (vanish H ht' hx).1)
    (continuous_all H ht').2.1.aestronglyMeasurable
    (Eventually.of_forall fun x τ hτ => hC τ (Ioo_subset_Icc_self hτ) x)
    (integrable_indicator_closedBall x₀ R C)
    (Eventually.of_forall fun x τ hτ => hasDerivAt_dens
      ((H.hUt τ (Ioo_subset_Icc_self hτ) x).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)))

/-- Assume `t ∈ Ioo 0 T`, `∀ p ∈ cone x₀ R c T, ‖lowOp A B p.1 p.2‖ ≤ M`, and `Hyp A B U Ut x₀ R c
T`. Then `∫ x, ddens U Ut x₀ R c t x` is bounded above by `M * ∫ x, dens U x₀ R c t x`. -/
lemma energy_deriv_le (H : Hyp A B U Ut x₀ R c T) {M t : ℝ} (ht : t ∈ Ioo 0 T)
    (hM : ∀ p ∈ cone x₀ R c T, ‖lowOp A B p.1 p.2‖ ≤ M) :
    ∫ x, ddens U Ut x₀ R c t x ≤ M * ∫ x, dens U x₀ R c t x := by
  have ht' := Ioo_subset_Icc_self ht
  have hc := continuous_all H ht'
  have hd := (energy_hasDerivAt H ht).1
  have hfl : ∀ k, Integrable (dflux A U x₀ R c t k) := fun k =>
    integrable_of_vanish (hc.2.2.2 k) fun x hx => (vanish H ht' hx).2.2.2 k
  have hz : ∀ k, ∫ x, dflux A U x₀ R c t k x = 0 := fun k =>
    integral_lineDeriv_eq_zero (fun x => hasLineDerivAt_flux (H.hsym k t x)
      ((H.hUx t ht').differentiableAt) ((H.hAx k t ht').differentiableAt))
      (integrable_of_vanish (hc.2.2.1 k) fun x hx => (vanish H ht' hx).2.2.1 k) (hfl k)
  have hsum : Integrable fun x => ∑ k, dflux A U x₀ R c t k x :=
    integrable_finsetSum _ fun k _ => hfl k
  calc ∫ x, ddens U Ut x₀ R c t x
      = ∫ x, (ddens U Ut x₀ R c t x + ∑ k, dflux A U x₀ R c t k x) := by
        rw [integral_add hd hsum, integral_finsetSum _ fun k _ => hfl k]
        simp [hz]
    _ ≤ ∫ x, M * dens U x₀ R c t x :=
        integral_mono (hd.add hsum)
          ((integrable_of_vanish hc.1 fun x hx => (vanish H ht' hx).1).const_mul M)
          fun x => pointwise H ht' fun hp => hM (t, x) hp
    _ = M * ∫ x, dens U x₀ R c t x := integral_const_mul _ _

/-- If `Hyp A B U Ut x₀ R c T`, then for every `t ∈ Icc 0 T`, `∫ x, dens U x₀ R c t x` vanishes.
-/
lemma energy_eq_zero (H : Hyp A B U Ut x₀ R c T) :
    ∀ t ∈ Icc 0 T, ∫ x, dens U x₀ R c t x = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ R)).exists_bound_of_continuousOn
    ((continuousOn_lowOp H).mono (prod_mono subset_rfl (subset_univ _)))
  have hM' : ∀ p ∈ cone x₀ R c T, ‖lowOp A B p.1 p.2‖ ≤ M := by
    intro p hp
    refine hM p ⟨⟨hp.1, hp.2.1⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith [hp.2.2, H.hc, hp.1]
  obtain ⟨C, hC⟩ := exists_bound (continuousOn_dens H) fun τ hτ x hx => (vanish H hτ hx).1
  refine eq_zero_of_deriv_le (M := M) ?_ (fun t ht => (energy_hasDerivAt H ht).2)
    (fun t ht => energy_deriv_le H ht hM') ?_ ?_
  · exact continuousOn_of_dominated (fun τ hτ => (continuous_all H hτ).1.aestronglyMeasurable)
      (fun τ hτ => Eventually.of_forall fun x => hC τ hτ x) (integrable_indicator_closedBall x₀ R C)
      (Eventually.of_forall fun x => continuousOn_tslice (continuousOn_dens H) x)
  · have : ∀ x, dens U x₀ R c 0 x = 0 := fun x => by
      by_cases hx : ‖x - x₀‖ ≤ R
      · simp [dens, H.h0 x hx]
      · exact (vanish H ⟨le_rfl, H.hT⟩ (not_le.1 hx)).1
    simp [this]
  · exact fun t _ => integral_nonneg fun x => mul_nonneg (expNegInvGlue.nonneg _) (by positivity)

/-- `U = 0` in the interior of the cone. -/
lemma eq_zero_of_lt (H : Hyp A B U Ut x₀ R c T) {t : ℝ} (ht : t ∈ Icc 0 T) {x : Sp n}
    (hx : ‖x - x₀‖ < R - c * t) : U t x = 0 := by
  have hc := (continuous_all H ht).1
  have h1 := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (expNegInvGlue.nonneg _) (by positivity))
    (integrable_of_vanish hc fun x hx => (vanish H ht hx).1)).1 (energy_eq_zero H t ht)
  have h2 := congrFun ((Continuous.ae_eq_iff_eq volume hc continuous_const).1 h1) x
  have hs : 0 < sArg x₀ R c t x := by unfold sArg; nlinarith [norm_nonneg (x - x₀)]
  simp only [dens] at h2
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h (expNegInvGlue.pos_of_pos hs).ne'
  · simpa using h

/-- The degenerate cone `c = R = 0` (the segment `[0, T] × {x₀}`): there `A_k = 0` and `U(·, x₀)`
solves the ODE `U_t = −B U`, so `U = 0` by Grönwall. -/
lemma degenerate (H : Hyp A B U Ut x₀ R c T) (hc0 : c = 0) (hR0 : R = 0) :
    ∀ t ∈ Icc 0 T, U t x₀ = 0 := by
  subst hc0 hR0
  have hcone : ∀ t ∈ Icc 0 T, (t, x₀) ∈ cone x₀ 0 0 T := fun t ht => ⟨ht.1, ht.2, by simp⟩
  have hq : ∀ t ∈ Icc 0 T, ∀ k ξ, ⟪A k t x₀ ξ, ξ⟫ = 0 := by
    intro t ht k ξ
    have h := speed_bound H.hspeed (hcone t ht) (ebasis k) ξ
    simpa [PiLp.single_apply] using h
  have hA0 : ∀ t ∈ Icc 0 T, ∀ k ξ η, ⟪A k t x₀ ξ, η⟫ = 0 := by
    intro t ht k ξ η
    have e1 := hq t ht k (ξ + η)
    have e2 := hq t ht k ξ
    have e3 := hq t ht k η
    have e4 := H.hsym k t x₀ η ξ
    have e5 := real_inner_comm (A k t x₀ ξ) η
    simp only [map_add, inner_add_left, inner_add_right] at e1
    linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_tslice H.hcB x₀)
  have key := eq_zero_of_deriv_le (e := fun τ => ‖U τ x₀‖ ^ 2)
    (d := fun τ => 2 * ⟪U τ x₀, Ut τ x₀⟫) (M := 2 * M)
    ((continuousOn_tslice H.hcU x₀).norm.pow 2)
    (fun τ hτ => ((H.hUt τ (Ioo_subset_Icc_self hτ) x₀).hasDerivAt
      (Icc_mem_nhds hτ.1 hτ.2)).norm_sq) ?_ (by simp [H.h0 x₀ (by simp)]) fun τ _ => by positivity
  · intro t ht
    simpa using key t ht
  intro τ hτ
  have hτ' := Ioo_subset_Icc_self hτ
  have hUt : Ut τ x₀ = -(∑ k, A k τ x₀ (fderiv ℝ (U τ) x₀ (ebasis k)) + B τ x₀ (U τ x₀)) :=
    eq_neg_iff_add_eq_zero.2 (by rw [← add_assoc]; exact H.heq _ (hcone τ hτ'))
  have h1 : ⟪U τ x₀, Ut τ x₀⟫ = -⟪U τ x₀, B τ x₀ (U τ x₀)⟫ := by
    rw [hUt, inner_neg_right, inner_add_right, inner_sum,
      Finset.sum_eq_zero fun k _ => by rw [real_inner_comm]; exact hA0 τ hτ' k _ _, zero_add]
  have h2 : |⟪U τ x₀, B τ x₀ (U τ x₀)⟫| ≤ M * ‖U τ x₀‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖U τ x₀‖ * ‖B τ x₀ (U τ x₀)‖ ≤ ‖U τ x₀‖ * (‖B τ x₀‖ * ‖U τ x₀‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖U τ x₀‖ * (M * ‖U τ x₀‖) := by gcongr; exact hM τ hτ'
      _ = M * ‖U τ x₀‖ ^ 2 := by ring
  show 2 * ⟪U τ x₀, Ut τ x₀⟫ ≤ 2 * M * ‖U τ x₀‖ ^ 2
  rw [h1]
  linarith [neg_abs_le ⟪U τ x₀, B τ x₀ (U τ x₀)⟫]

end FiniteSpeed

/-- **Finite speed of propagation.** -/
theorem eq_zero_on_cone {A : Fin n → ℝ → Sp n → E →L[ℝ] E} {B : ℝ → Sp n → E →L[ℝ] E}
    {U Ut : ℝ → Sp n → E} {x₀ : Sp n} {R c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (hcT : c * T ≤ R)
    (hUx : ∀ t ∈ Icc 0 T, Differentiable ℝ (U t))
    (hUt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun τ => U τ x) (Ut t x) (Icc 0 T) t)
    (hcU : ContinuousOn (fun p : ℝ × Sp n => U p.1 p.2) (Icc 0 T ×ˢ univ))
    (hcUt : ContinuousOn (fun p : ℝ × Sp n => Ut p.1 p.2) (Icc 0 T ×ˢ univ))
    (hcDU : ContinuousOn (fun p : ℝ × Sp n => fderiv ℝ (U p.1) p.2) (Icc 0 T ×ˢ univ))
    (hAx : ∀ k, ∀ t ∈ Icc 0 T, Differentiable ℝ (A k t))
    (hcA : ∀ k, ContinuousOn (fun p : ℝ × Sp n => A k p.1 p.2) (Icc 0 T ×ˢ univ))
    (hcDA : ∀ k, ContinuousOn (fun p : ℝ × Sp n => fderiv ℝ (A k p.1) p.2) (Icc 0 T ×ˢ univ))
    (hcB : ContinuousOn (fun p : ℝ × Sp n => B p.1 p.2) (Icc 0 T ×ˢ univ))
    (hsym : ∀ k t x, ∀ ξ η : E, ⟪A k t x ξ, η⟫ = ⟪ξ, A k t x η⟫)
    (hspeed : ∀ p ∈ cone x₀ R c T, ∀ ν : Sp n, ‖ν‖ ≤ 1 → ∀ ξ : E,
      |∑ k, ν k * ⟪A k p.1 p.2 ξ, ξ⟫| ≤ c * ‖ξ‖ ^ 2)
    (heq : ∀ p ∈ cone x₀ R c T,
      Ut p.1 p.2 + ∑ k, A k p.1 p.2 (fderiv ℝ (U p.1) p.2 (EuclideanSpace.single k 1)) +
        B p.1 p.2 (U p.1 p.2) = 0)
    (h0 : ∀ x : Sp n, ‖x - x₀‖ ≤ R → U 0 x = 0) :
    ∀ p ∈ cone x₀ R c T, U p.1 p.2 = 0 := by
  have H : FiniteSpeed.Hyp A B U Ut x₀ R c T :=
    ⟨hc, hT, hcT, hUx, hUt, hcU, hcUt, hcDU, hAx, hcA, hcDA, hcB, hsym, hspeed, heq, h0⟩
  rintro ⟨t, x⟩ ⟨ht0, htT, hx⟩
  have ht : t ∈ Icc 0 T := ⟨ht0, htT⟩
  dsimp only at ht0 htT hx ⊢
  rcases hx.lt_or_eq with hlt | hbd
  · exact FiniteSpeed.eq_zero_of_lt H ht hlt
  rcases ht0.eq_or_lt with rfl | htpos
  · exact h0 x (by simpa using hx)
  rcases hc.eq_or_lt with hc0 | hcpos
  · -- `c = 0`: closure in space, or the degenerate segment `R = 0`
    rcases (norm_nonneg (x - x₀)).eq_or_lt with hn | hn
    · have hR : R = 0 := by rw [← hc0] at hbd; linarith
      have hxx : x = x₀ := sub_eq_zero.1 (norm_eq_zero.1 hn.symm)
      subst hxx
      exact FiniteSpeed.degenerate H hc0.symm hR t ht
    · have hρ : 0 < R - c * t := by linarith
      have hclosed : IsClosed {y | U t y = 0} :=
        isClosed_eq (FiniteSpeed.continuous_slice hcU ht) continuous_const
      have hsub : Metric.ball x₀ (R - c * t) ⊆ {y | U t y = 0} := fun y hy =>
        FiniteSpeed.eq_zero_of_lt H ht (by rwa [Metric.mem_ball, dist_eq_norm] at hy)
      have := hclosed.closure_subset_iff.2 hsub
      rw [closure_ball x₀ hρ.ne'] at this
      exact this (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx)
  · -- `c > 0`, `t > 0`: closure in time
    have hEq : EqOn (fun τ => U τ x) (fun _ => 0) (Ico 0 t) := fun τ hτ =>
      FiniteSpeed.eq_zero_of_lt H ⟨hτ.1, hτ.2.le.trans htT⟩ (by rw [hbd]; nlinarith [hτ.2])
    have hcont : ContinuousOn (fun τ => U τ x) (Icc 0 t) :=
      (FiniteSpeed.continuousOn_tslice hcU x).mono (Icc_subset_Icc_right htT)
    exact hEq.of_subset_closure hcont continuousOn_const Ico_subset_Icc_self
      (by rw [closure_Ico htpos.ne]) ⟨ht0, le_rfl⟩

end HyperbolicEquations
