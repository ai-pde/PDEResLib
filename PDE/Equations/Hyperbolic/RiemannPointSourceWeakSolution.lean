import PDE.Equations.Hyperbolic.RiemannWeakSolution

/-!
# Riemann problems with a stationary point source: weak formulation and self-similar solutions

For the scalar conservation law with a point source of strength `s` at `x = 0`,

`u_t + F(u)_x = s δ₀` on `ℝ × (0, ∞)`, `u(x, 0) = g(x)`,

a bounded measurable `u` is an **integral solution** (`IsIntegralSolutionSource F g s u`) if

`∬_{t>0} (u φ_t + F(u) φ_x) dx dt + ∫ g(x) φ(x,0) dx + s ∫_0^∞ φ(0,t) dt = 0`

for every test function `φ ∈ C_c^∞(ℝ²)`. Coordinates are `p = (x, t)`; `φ_x = fderiv ℝ φ p (1,0)`,
`φ_t = fderiv ℝ φ p (0,1)`. This is the same test-function class as the homogeneous
`Hyperbolic.IsIntegralSolution` (which is the special case `s = 0`, `isIntegralSolutionSource_zero_iff`).
Testing against `C¹_c(ℝ × [0,∞))` functions, as in the informal weak formulation, is equivalent: every
such function extends to a `C¹_c(ℝ²)` function (and conversely restricts to one), and only the
restriction to `t ≥ 0` enters the identity; the restriction to `C^∞` test functions is the library's
convention.

## Self-similar profiles with a source breakpoint

`RiemannProfileSource F U n c P P' uL uR s j` is a piecewise-`C¹` profile `U(η)`, `η = x/t`, with
breakpoints `c 0 ≤ c 1 ≤ … ≤ c n` (non-strict, so that "intervals of zero width are omitted"
automatically), constant states / centred fans `P (k+1)` on `(c k, c (k+1))` solving
`(η − F'(U)) U' = 0`, and the **jump relation**

`c k [U] = [F(U)] + (if k = j then s else 0)` with `[X] = X(c k⁻) − X(c k⁺)`

at every breakpoint, where `c j = 0` is the source breakpoint. Away from the source this is the
Rankine–Hugoniot relation (`RiemannProfileSource.rh`), and at `η = 0` it is the **source jump relation**
`F(U(0⁺)) − F(U(0⁻)) = s` (`RiemannProfileSource.source`; for the Burgers flux with `s = 1`:
`½ u_R² − ½ u_L² = 1`). Coalescence of a shock with the source (a second breakpoint `c k = 0`,
`k ≠ j`) is allowed: the ordinary Rankine–Hugoniot relation is then required there.

The headline theorem `isIntegralSolutionSource_selfSimilar` shows that `u(x,t) = U(x/t)` is an integral
solution with the Riemann data `riemannData uL uR`. The proof follows `isIntegralSolution_selfSimilar`:
the one-dimensional similarity identity acquires the extra term `s ψ(0)` in the telescoping
(`integral_similarity_jump`), whence `J'(t) = ∫ (u φ_t + F(u) φ_x) dx + s φ(0,t)`; Fubini and the
fundamental theorem of calculus in `t` conclude.

## Burgers bookkeeping

`burgers_lax_iff`: the Lax entropy condition for a Burgers shock with speed `(u_L + u_R)/2` is `u_R < u_L`.
`SourceTrace uL uR` is the source jump relation `u_R² − u_L² = 2` for `s = 1`, and `CausalTracePair uL uR`
is the list of *causal* trace pairs at the source (transmission left-to-right for `u_L > 0`,
characteristics entering from both sides, the limiting zero-speed characteristic `u_L = 0`, transmission
right-to-left for `u_L < 0`); `causalTracePair_iff` characterises it as the source relation with the
non-causal choice `u_L < 0 < u_R` excluded. `IsBurgersPiece` packages the two admissible pieces
(constant state, fan `η ↦ η`) of a Burgers profile.
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff

namespace Hyperbolic.PointSource

open Hyperbolic

/-- **Integral (weak) solution** of `u_t + F(u)_x = s δ₀` on `ℝ × (0,∞)` with initial data `g`:
`u` is bounded and measurable on `t > 0`, and for every test function `φ ∈ C_c^∞(ℝ²)`
`∬_{t>0} (u φ_t + F(u) φ_x) + ∫ g(x) φ(x,0) dx + s ∫_0^∞ φ(0,t) dt = 0`. -/
structure IsIntegralSolutionSource (F g : ℝ → ℝ) (s : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  measurable : AEStronglyMeasurable (Function.uncurry u) (volume.restrict {p : ℝ × ℝ | 0 < p.2})
  bounded : ∃ C, ∀ x t, 0 < t → |u x t| ≤ C
  weak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ p in {p : ℝ × ℝ | 0 < p.2},
        (u p.1 p.2 * fderiv ℝ φ p (0, 1) + F (u p.1 p.2) * fderiv ℝ φ p (1, 0))) +
      (∫ x, g x * φ (x, 0)) + s * (∫ t in Ioi (0 : ℝ), φ (0, t)) = 0

/-- Without a source (`s = 0`) the notion coincides with `Hyperbolic.IsIntegralSolution`. -/
theorem isIntegralSolutionSource_zero_iff (F g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsIntegralSolutionSource F g 0 u ↔ IsIntegralSolution F g u := by
  constructor
  · rintro ⟨hm, hb, hw⟩
    refine ⟨hm, hb, fun φ h1 h2 => ?_⟩
    have := hw φ h1 h2
    rwa [zero_mul, add_zero] at this
  · rintro ⟨hm, hb, hw⟩
    refine ⟨hm, hb, fun φ h1 h2 => ?_⟩
    rw [zero_mul, add_zero]
    exact hw φ h1 h2

/-! ### The similarity identity with jump defects -/

/-- **Similarity identity with jump defects.** For a piecewise-`C¹` profile `U` with breakpoints
`c 0 ≤ … ≤ c n`, pieces `P (k+1)` on `(c k, c (k+1))` solving `(η − F'(P)) P' = 0`, and the jump
relation `c k [U] = [F(U)] + σ k` at every breakpoint,
`∫_{c 0}^{c n} (U ψ + (η U − F(U)) ψ') dη = [(η U − F(U)) ψ] + ∑_{k ≤ n} σ k ψ(c k)`. -/
theorem integral_similarity_jump {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {U : ℝ → ℝ} (hU : Measurable U)
    {C : ℝ} (hUb : ∀ η, |U η| ≤ C) {n : ℕ} {c : ℕ → ℝ} {P P' : ℕ → ℝ → ℝ} {σ : ℕ → ℝ}
    (hc : ∀ k < n, c k ≤ c (k + 1))
    (hmid : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), U η = P (k + 1) η)
    (hcont : ∀ k < n, ContinuousOn (P (k + 1)) (Icc (c k) (c (k + 1))))
    (hderiv : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), HasDerivAt (P (k + 1)) (P' (k + 1) η) η)
    (hode : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), (η - deriv F (P (k + 1) η)) * P' (k + 1) η = 0)
    (hjump : ∀ k ≤ n, c k * (P k (c k) - P (k + 1) (c k)) =
      F (P k (c k)) - F (P (k + 1) (c k)) + σ k)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ η, HasDerivAt ψ (ψ' η) η) (hψ' : Continuous ψ') :
    ∫ η in c 0..c n, (U η * ψ η + (η * U η - F (U η)) * ψ' η) =
      (c n * P (n + 1) (c n) - F (P (n + 1) (c n))) * ψ (c n) -
        (c 0 * P 0 (c 0) - F (P 0 (c 0))) * ψ (c 0) +
        ∑ k ∈ Finset.range (n + 1), σ k * ψ (c k) := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun η => (hψ η).continuousAt
  have hFU : Measurable (fun η => F (U η)) := hF.continuous.measurable.comp hU
  obtain ⟨C', hC'⟩ : ∃ C', ∀ η, |F (U η)| ≤ C' := by
    obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-C) C) hF.continuous.continuousOn
    exact ⟨C', fun η => by
      have := hC' (U η) (abs_le.mp (hUb η))
      rwa [Real.norm_eq_abs] at this⟩
  have hint : ∀ a b, IntervalIntegrable (fun η => U η * ψ η + (η * U η - F (U η)) * ψ' η)
      volume a b := fun a b => by
    have h1 := (intervalIntegrable_of_bounded hU hUb a b).mul_continuousOn hψc.continuousOn
    have h2 := ((intervalIntegrable_of_bounded hU hUb a b).continuousOn_mul continuousOn_id).sub
      (intervalIntegrable_of_bounded hFU hC' a b)
    exact h1.add (h2.mul_continuousOn hψ'.continuousOn)
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hint (c k) (c (k + 1)))]
  have hpiece : ∀ k ∈ Finset.range n,
      ∫ η in c k..c (k + 1), (U η * ψ η + (η * U η - F (U η)) * ψ' η) =
        ((c (k + 1) * P (k + 1) (c (k + 1)) - F (P (k + 1) (c (k + 1)))) * ψ (c (k + 1)) -
          (c k * P k (c k) - F (P k (c k))) * ψ (c k)) + σ k * ψ (c k) := by
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    rw [integral_piece hF (hc k hk') (hmid k hk') (hcont k hk') (hderiv k hk')
      (hode k hk') hψ hψ']
    have := hjump k hk'.le
    linear_combination ψ (c k) * this
  rw [Finset.sum_congr rfl hpiece, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun k => (c k * P k (c k) - F (P k (c k))) * ψ (c k)),
    Finset.sum_range_succ]
  have := hjump n le_rfl
  linear_combination ψ (c n) * this

/-! ### Self-similar profiles with a source breakpoint -/

/-- A piecewise-`C¹` **Riemann profile with a point source**: `U` is measurable and bounded, equals
`uL` left of `c 0`, `uR` right of `c n`, and the piece `P (k+1)` on `(c k, c (k+1))`; the breakpoints
are non-decreasing (zero-width intervals allowed); each piece is continuous on the closed interval,
differentiable inside with derivative `P' (k+1)`, and satisfies the self-similar equation
`(η − F'(P)) P' = 0`; `P 0 ≡ uL`, `P (n+1) ≡ uR`; the breakpoint `c j = 0` (`j ≤ n`) is the source,
and at every breakpoint `c k` the jump relation `c k [U] = [F(U)] + (if k = j then s else 0)` holds
(Rankine–Hugoniot for `k ≠ j`, the source relation `F(U(0⁺)) − F(U(0⁻)) = s` for `k = j`). -/
structure RiemannProfileSource (F U : ℝ → ℝ) (n : ℕ) (c : ℕ → ℝ) (P P' : ℕ → ℝ → ℝ)
    (uL uR s : ℝ) (j : ℕ) : Prop where
  measurable : Measurable U
  bounded : ∃ C, ∀ η, |U η| ≤ C
  mono : ∀ k < n, c k ≤ c (k + 1)
  left : ∀ η, η < c 0 → U η = uL
  right : ∀ η, c n < η → U η = uR
  mid : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), U η = P (k + 1) η
  cont : ∀ k < n, ContinuousOn (P (k + 1)) (Icc (c k) (c (k + 1)))
  hasDerivAt : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), HasDerivAt (P (k + 1)) (P' (k + 1) η) η
  ode : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), (η - deriv F (P (k + 1) η)) * P' (k + 1) η = 0
  P_zero : ∀ η, P 0 η = uL
  P_last : ∀ η, P (n + 1) η = uR
  j_le : j ≤ n
  c_j : c j = 0
  jump : ∀ k ≤ n, c k * (P k (c k) - P (k + 1) (c k)) =
    F (P k (c k)) - F (P (k + 1) (c k)) + if k = j then s else 0

namespace RiemannProfileSource

variable {F U : ℝ → ℝ} {n : ℕ} {c : ℕ → ℝ} {P P' : ℕ → ℝ → ℝ} {uL uR s : ℝ} {j : ℕ}

/-- **Source jump relation** at `η = 0`: `F(U(0⁺)) − F(U(0⁻)) = s`. -/
theorem source (h : RiemannProfileSource F U n c P P' uL uR s j) :
    F (P (j + 1) 0) - F (P j 0) = s := by
  have := h.jump j h.j_le
  rw [h.c_j, if_pos rfl] at this
  linarith

/-- **Rankine–Hugoniot** at every breakpoint other than the source. -/
theorem rh (h : RiemannProfileSource F U n c P P' uL uR s j) {k : ℕ} (hk : k ≤ n) (hkj : k ≠ j) :
    c k * (P k (c k) - P (k + 1) (c k)) = F (P k (c k)) - F (P (k + 1) (c k)) := by
  have := h.jump k hk
  rwa [if_neg hkj, add_zero] at this

theorem c_zero_le (h : RiemannProfileSource F U n c P P' uL uR s j) : ∀ k ≤ n, c 0 ≤ c k := by
  intro k hk
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (by omega)).trans (h.mono k (by omega))

theorem c_zero_le_c_n (h : RiemannProfileSource F U n c P P' uL uR s j) : c 0 ≤ c n :=
  h.c_zero_le n le_rfl

/-- The similarity identity for a profile with a point source: the boundary terms plus `s ψ(0)`. -/
theorem integral_similarity (hF : ContDiff ℝ 1 F) (h : RiemannProfileSource F U n c P P' uL uR s j)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ η, HasDerivAt ψ (ψ' η) η) (hψ' : Continuous ψ') :
    ∫ η in c 0..c n, (U η * ψ η + (η * U η - F (U η)) * ψ' η) =
      (c n * uR - F uR) * ψ (c n) - (c 0 * uL - F uL) * ψ (c 0) + s * ψ 0 := by
  obtain ⟨C, hC⟩ := h.bounded
  have key := integral_similarity_jump hF h.measurable hC h.mono h.mid h.cont h.hasDerivAt h.ode
    h.jump hψ hψ'
  rw [h.P_last, h.P_zero] at key
  rw [key]
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, h.c_j]
  · intro b _ hb
    rw [if_neg hb, zero_mul]
  · intro hj
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h.j_le)) hj

end RiemannProfileSource

/-- A `RiemannProfile` (strict breakpoints, Rankine–Hugoniot everywhere) with a breakpoint `c j = 0`
is a profile with a point source of strength `0`. -/
theorem _root_.Hyperbolic.RiemannProfile.toPointSource {F U : ℝ → ℝ} {n : ℕ} {c : ℕ → ℝ}
    {P P' : ℕ → ℝ → ℝ} {uL uR : ℝ} (h : RiemannProfile F U n c P P' uL uR) {j : ℕ} (hj : j ≤ n)
    (hcj : c j = 0) : RiemannProfileSource F U n c P P' uL uR 0 j where
  measurable := h.measurable
  bounded := h.bounded
  mono := fun k hk => (h.mono k hk).le
  left := h.left
  right := h.right
  mid := h.mid
  cont := h.cont
  hasDerivAt := h.hasDerivAt
  ode := h.ode
  P_zero := h.P_zero
  P_last := h.P_last
  j_le := hj
  c_j := hcj
  jump := fun k hk => by rw [ite_self, add_zero]; exact h.rh k hk

/-! ### The weak identity for self-similar solutions -/

/-- The `x`-slice of the weak-form integrand for a self-similar function `U(x/t)` which equals `uL`
left of `t · c₀` and `uR` right of `t · cₙ`, at a fixed time `t > 0`, split into the two constant
regions and the fan region (in the similarity variable). -/
theorem slice_integral_eq_of {F U : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hU : Measurable U) {C : ℝ}
    (hC : ∀ η, |U η| ≤ C) {c₀ cₙ uL uR : ℝ} (hcn : c₀ ≤ cₙ)
    (hleft : ∀ η, η < c₀ → U η = uL) (hright : ∀ η, cₙ < η → U η = uR) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {r : ℝ}
    (hr : tsupport φ ⊆ Metric.closedBall 0 r) {R t : ℝ} (hR : r < R) (ht : 0 < t)
    (hR0 : -R ≤ t * c₀) (hRn : t * cₙ ≤ R) :
    ∫ x, (U (x / t) * fderiv ℝ φ (x, t) (0, 1) + F (U (x / t)) * fderiv ℝ φ (x, t) (1, 0)) =
      uL * (∫ x in (-R)..(t * c₀), fderiv ℝ φ (x, t) (0, 1)) + F uL * φ (t * c₀, t) +
      (uR * (∫ x in (t * cₙ)..R, fderiv ℝ φ (x, t) (0, 1)) - F uR * φ (t * cₙ, t)) +
      t * ∫ η in c₀..cₙ,
        (U η * fderiv ℝ φ (t * η, t) (0, 1) + F (U η) * fderiv ℝ φ (t * η, t) (1, 0)) := by
  obtain ⟨Cφ', hCφ'⟩ := (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
  obtain ⟨C', hC'⟩ : ∃ C', ∀ η, |F (U η)| ≤ C' := by
    obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-C) C) hF.continuous.continuousOn
    exact ⟨C', fun η => by
      have := hC' (U η) (abs_le.mp (hC η))
      rwa [Real.norm_eq_abs] at this⟩
  have hcn' : t * c₀ ≤ t * cₙ := mul_le_mul_of_nonneg_left hcn ht.le
  set G : ℝ → ℝ := fun x =>
    U (x / t) * fderiv ℝ φ (x, t) (0, 1) + F (U (x / t)) * fderiv ℝ φ (x, t) (1, 0) with hG
  have hφt : Continuous fun x => fderiv ℝ φ (x, t) (0, 1) :=
    continuous_fderiv_comp_apply hφ (continuous_slice t) continuous_const
  have hφx : Continuous fun x => fderiv ℝ φ (x, t) (1, 0) :=
    continuous_fderiv_comp_apply hφ (continuous_slice t) continuous_const
  have hbd : ∀ (v : ℝ × ℝ) (p : ℝ × ℝ), |fderiv ℝ φ p v| ≤ Cφ' * ‖v‖ := fun v p => by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hCφ' p) (norm_nonneg _))
  have hvan : ∀ x, R ≤ |x| → G x = 0 := fun x hx => by
    have hn : r < ‖((x, t) : ℝ × ℝ)‖ := lt_of_lt_of_le (hR.trans_le hx) (abs_fst_le_norm x t)
    simp [G, (eq_zero_of_norm_gt hr hn).2]
  have hGm : Measurable G := by
    have h1 : Measurable fun x => U (x / t) := hU.comp (measurable_id.div_const t)
    exact (h1.mul hφt.measurable).add ((hF.continuous.measurable.comp h1).mul hφx.measurable)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hC'0 : 0 ≤ C' := le_trans (abs_nonneg _) (hC' 0)
  have hGb : ∀ x, |G x| ≤ C * (Cφ' * 1) + C' * (Cφ' * 1) := fun x => by
    have e1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have e2 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have h1 := hbd (0, 1) (x, t)
    have h2 := hbd (1, 0) (x, t)
    rw [e1] at h1; rw [e2] at h2
    calc |G x| ≤ |U (x / t) * fderiv ℝ φ (x, t) (0, 1)| +
          |F (U (x / t)) * fderiv ℝ φ (x, t) (1, 0)| := abs_add_le _ _
      _ ≤ C * (Cφ' * 1) + C' * (Cφ' * 1) := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul (hC _) h1 (abs_nonneg _) hC0)
            (mul_le_mul (hC' _) h2 (abs_nonneg _) hC'0)
  have hGint : ∀ a b, IntervalIntegrable G volume a b := intervalIntegrable_of_bounded hGm hGb
  have hstep1 : ∫ x, G x = ∫ x in (-R)..R, G x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply hvan
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hx.le
  have hstep2 : ∫ x in (-R)..R, G x = (∫ x in (-R)..(t * c₀), G x) +
      (∫ x in (t * c₀)..(t * cₙ), G x) + ∫ x in (t * cₙ)..R, G x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hGint _ _) (hGint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hGint _ _) (hGint _ _)]
  have hftc : ∀ a b, ∫ x in a..b, fderiv ℝ φ (x, t) (1, 0) = φ (b, t) - φ (a, t) := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_slice_x hφ x t)
      (hφx.intervalIntegrable _ _)
  have hleft' : ∫ x in (-R)..(t * c₀), G x =
      uL * (∫ x in (-R)..(t * c₀), fderiv ℝ φ (x, t) (0, 1)) + F uL * φ (t * c₀, t) := by
    have hcongr : EqOn G (fun x => uL * fderiv ℝ φ (x, t) (0, 1) + F uL * fderiv ℝ φ (x, t) (1, 0))
        (uIoo (-R) (t * c₀)) := by
      intro x hx
      rw [uIoo_of_le hR0] at hx
      have : x / t < c₀ := by rw [div_lt_iff₀ ht]; linarith [hx.2]
      simp only [G, hleft _ this]
    rw [intervalIntegral.integral_congr_uIoo hcongr, intervalIntegral.integral_add ((hφt.intervalIntegrable _ _).const_mul _)
      ((hφx.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc]
    have hφR : φ (-R, t) = 0 := by
      apply (eq_zero_of_norm_gt hr _).1
      refine lt_of_lt_of_le ?_ (abs_fst_le_norm (-R) t)
      rw [abs_neg, abs_of_nonneg (by linarith)]; exact hR
    rw [hφR, sub_zero]
  have hright' : ∫ x in (t * cₙ)..R, G x =
      uR * (∫ x in (t * cₙ)..R, fderiv ℝ φ (x, t) (0, 1)) - F uR * φ (t * cₙ, t) := by
    have hcongr : EqOn G (fun x => uR * fderiv ℝ φ (x, t) (0, 1) + F uR * fderiv ℝ φ (x, t) (1, 0))
        (uIoo (t * cₙ) R) := by
      intro x hx
      rw [uIoo_of_le hRn] at hx
      have : cₙ < x / t := by rw [lt_div_iff₀ ht]; linarith [hx.1]
      simp only [G, hright _ this]
    rw [intervalIntegral.integral_congr_uIoo hcongr, intervalIntegral.integral_add ((hφt.intervalIntegrable _ _).const_mul _)
      ((hφx.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc]
    have hφR : φ (R, t) = 0 := by
      apply (eq_zero_of_norm_gt hr _).1
      refine lt_of_lt_of_le ?_ (abs_fst_le_norm R t)
      rw [abs_of_nonneg (by linarith)]; exact hR
    rw [hφR, zero_sub]
    ring
  have hmid : ∫ x in (t * c₀)..(t * cₙ), G x = t * ∫ η in c₀..cₙ,
      (U η * fderiv ℝ φ (t * η, t) (0, 1) + F (U η) * fderiv ℝ φ (t * η, t) (1, 0)) := by
    rw [← intervalIntegral.smul_integral_comp_mul_left (f := G) t, smul_eq_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro η _
    simp only [G, mul_div_cancel_left₀ η ht.ne']
  rw [hstep1, hstep2, hleft', hright', hmid]
  ring

/-- **Weak identity for self-similar profiles with a point source, `C¹` test functions.** If `U` is
a Riemann profile with a source breakpoint for the flux `F ∈ C¹` (piecewise `C¹`, constant states /
centred fans, Rankine–Hugoniot at every jump away from `η = 0`, the source jump relation
`F(U(0⁺)) − F(U(0⁻)) = s` at `η = 0`), then `u(x,t) = U(x/t)` satisfies, for every
`φ ∈ C¹_c(ℝ²)`,
`∬_{t>0} (u φ_t + F(u) φ_x) + ∫ g(x) φ(x,0) dx + s ∫_0^∞ φ(0,t) dt = 0`
with the Riemann data `g = riemannData uL uR`. This is the test-function class of the informal weak
formulation (restricted to `t ≥ 0`); `isIntegralSolutionSource_selfSimilar` specialises it to
`C_c^∞` test functions. -/
theorem weak_identity_selfSimilar {F U : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {n : ℕ}
    {c : ℕ → ℝ} {P P' : ℕ → ℝ → ℝ} {uL uR s : ℝ} {j : ℕ}
    (h : RiemannProfileSource F U n c P P' uL uR s j) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    (∫ p in {p : ℝ × ℝ | 0 < p.2},
        (U (p.1 / p.2) * fderiv ℝ φ p (0, 1) + F (U (p.1 / p.2)) * fderiv ℝ φ p (1, 0))) +
      (∫ x, riemannData uL uR x * φ (x, 0)) + s * (∫ t in Ioi (0 : ℝ), φ (0, t)) = 0 := by
  obtain ⟨C, hC⟩ := h.bounded
  have hUm : Measurable fun p : ℝ × ℝ => U (p.1 / p.2) :=
    h.measurable.comp (measurable_fst.div measurable_snd)
  obtain ⟨C', hC'⟩ : ∃ C', ∀ η, |F (U η)| ≤ C' := by
    obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-C) C) hF.continuous.continuousOn
    exact ⟨C', fun η => by
      have := hC' (U η) (abs_le.mp (hC η))
      rwa [Real.norm_eq_abs] at this⟩
  obtain ⟨r, hr⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  -- time horizon `T` and spatial radius `R`
  set T : ℝ := max r 0 + 1 with hT
  set R : ℝ := T * (1 + |c 0| + |c n|) with hRdef
  have hT1 : 1 ≤ T := by have := le_max_right r 0; linarith
  have hrT : r < T := by have := le_max_left r 0; linarith
  have hTR : T ≤ R := by
    have : 1 ≤ 1 + |c 0| + |c n| := by linarith [abs_nonneg (c 0), abs_nonneg (c n)]
    nlinarith
  have hrR : r < R := hrT.trans_le hTR
  have hRc0 : ∀ t ∈ Icc (0 : ℝ) T, -R ≤ t * c 0 := fun t ht => by
    have h1 : |t * c 0| ≤ T * |c 0| := by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    have h2 : T * |c 0| ≤ R := by
      rw [hRdef]; nlinarith [abs_nonneg (c 0), abs_nonneg (c n)]
    linarith [neg_abs_le (t * c 0)]
  have hRcn : ∀ t ∈ Icc (0 : ℝ) T, t * c n ≤ R := fun t ht => by
    have h1 : |t * c n| ≤ T * |c n| := by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    have h2 : T * |c n| ≤ R := by
      rw [hRdef]; nlinarith [abs_nonneg (c 0), abs_nonneg (c n)]
    linarith [le_abs_self (t * c n)]
  -- the weak-form integrand `G` and its time slices `K`
  set G : ℝ × ℝ → ℝ := fun p =>
    U (p.1 / p.2) * fderiv ℝ φ p (0, 1) + F (U (p.1 / p.2)) * fderiv ℝ φ p (1, 0) with hG
  set K : ℝ → ℝ := fun t => ∫ x, G (x, t) with hK
  have hGi : Integrable G := by
    have h1 : Integrable fun p : ℝ × ℝ => fderiv ℝ φ p (0, 1) :=
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) _)
    have h2 : Integrable fun p : ℝ × ℝ => fderiv ℝ φ p (1, 0) :=
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) _)
    exact (h1.bdd_mul hUm.aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]; exact hC _)).add
      (h2.bdd_mul (hF.continuous.measurable.comp hUm).aestronglyMeasurable
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC' _))
  -- Fubini
  have hS : {p : ℝ × ℝ | 0 < p.2} = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by ext p; simp
  have hfub : ∫ p in {p : ℝ × ℝ | 0 < p.2}, G p = ∫ t in Ioi (0 : ℝ), K t := by
    rw [hS]
    have hi : Integrable G ((volume.restrict (univ : Set ℝ)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [Measure.prod_restrict]; exact hGi.integrableOn
    have := integral_prod_symm G hi
    rw [Measure.prod_restrict, Measure.restrict_univ] at this
    exact this
  -- `K` and `φ(0, ·)` vanish for `t > T`
  have hφvan : ∀ x t, T < t → φ (x, t) = 0 := fun x t ht => by
    apply (eq_zero_of_norm_gt hr _).1
    refine lt_of_lt_of_le ?_ (abs_snd_le_norm x t)
    rw [abs_of_pos (by linarith)]; linarith
  have hKvan : ∀ t, T < t → K t = 0 := fun t ht => by
    have : ∀ x, G (x, t) = 0 := fun x => by
      have hn : r < ‖((x, t) : ℝ × ℝ)‖ := by
        refine lt_of_lt_of_le ?_ (abs_snd_le_norm x t)
        rw [abs_of_pos (by linarith)]; linarith
      simp [G, (eq_zero_of_norm_gt hr hn).2]
    simp [K, this]
  have hKint : IntervalIntegrable K volume 0 T := hGi.integral_prod_right.intervalIntegrable
  have hφ0c : Continuous fun t => φ (0, t) := hφ.continuous.comp (by fun_prop)
  have hφ0int : IntervalIntegrable (fun t => φ (0, t)) volume 0 T := hφ0c.intervalIntegrable _ _
  have hstep : ∫ t in Ioi (0 : ℝ), K t = ∫ t in (0 : ℝ)..T, K t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun t ht => hKvan t (by
        simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht
        exact ht.2 ht.1)
  have hstepφ : ∫ t in Ioi (0 : ℝ), φ (0, t) = ∫ t in (0 : ℝ)..T, φ (0, t) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun t ht => hφvan 0 t (by
        simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht
        exact ht.2 ht.1)
  -- the primitive `J`
  set B : ℝ → ℝ := fun t => ∫ η in c 0..c n, U η * φ (t * η, t) with hB
  set J : ℝ → ℝ := fun t => uL * (∫ x in (-R)..(t * c 0), φ (x, t)) +
    uR * (∫ x in (t * c n)..R, φ (x, t)) + t * B t with hJ
  have hJd : ∀ t, HasDerivAt J
      (uL * (φ (t * c 0, t) * c 0 - φ (-R, t) * 0 + ∫ x in (-R)..(t * c 0), fderiv ℝ φ (x, t) (0, 1)) +
        uR * (φ (R, t) * 0 - φ (t * c n, t) * c n + ∫ x in (t * c n)..R, fderiv ℝ φ (x, t) (0, 1)) +
        (1 * B t + t * ∫ η in c 0..c n, U η * fderiv ℝ φ (t * η, t) (η, 1))) t := fun t => by
    have h1 := LeibnizIntegralRule.hasDerivAt_intervalIntegral_moving hφ (hasDerivAt_const t (-R))
      (hasDerivAt_mul_const (c 0))
    have h2 := LeibnizIntegralRule.hasDerivAt_intervalIntegral_moving hφ (hasDerivAt_mul_const (c n))
      (hasDerivAt_const t R)
    have h3 := hasDerivAt_fan_integral h.measurable hC hφ hφc (c 0) (c n) t
    exact ((h1.const_mul uL).add (h2.const_mul uR)).add ((hasDerivAt_id' t).mul h3)
  have hJcont : ContinuousOn J (Icc 0 T) := fun t _ => (hJd t).continuousAt.continuousWithinAt
  -- `J' = K + s φ(0, ·)` on `(0, T)`
  have hJK : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt J (K t + s * φ (0, t)) t := fun t ht => by
    refine (hJd t).congr_deriv ?_
    have hslice := slice_integral_eq_of hF h.measurable hC h.c_zero_le_c_n h.left h.right hφ hφc hr
      hrR ht.1 (hRc0 t ⟨ht.1.le, ht.2.le⟩) (hRcn t ⟨ht.1.le, ht.2.le⟩)
    -- the similarity identity with `ψ(η) = φ(tη, t)`
    have hcurve : Continuous (fun η : ℝ => ((t * η, t) : ℝ × ℝ)) := continuous_curve t
    have hc1 : Continuous fun η => φ (t * η, t) := hφ.continuous.comp hcurve
    have hc2 : Continuous fun η => fderiv ℝ φ (t * η, t) (1, 0) :=
      continuous_fderiv_comp_apply hφ hcurve continuous_const
    have hc3 : Continuous fun η => fderiv ℝ φ (t * η, t) (0, 1) :=
      continuous_fderiv_comp_apply hφ hcurve continuous_const
    have hψ : ∀ η, HasDerivAt (fun η => φ (t * η, t)) (t * fderiv ℝ φ (t * η, t) (1, 0)) η :=
      fun η => by
      have hγ : HasDerivAt (fun η => (t * η, t)) ((t, 0) : ℝ × ℝ) η := by
        have := ((hasDerivAt_id' η).const_mul t).prodMk (hasDerivAt_const η t)
        rw [mul_one] at this
        exact this
      have h1 := HasFDerivAt.comp_hasDerivAt (f := fun η : ℝ => ((t * η, t) : ℝ × ℝ)) η
        (hφ.differentiable one_ne_zero (t * η, t)).hasFDerivAt hγ
      rw [fderiv_apply_t_zero] at h1
      exact h1
    have hψ' : Continuous fun η => t * fderiv ℝ φ (t * η, t) (1, 0) := continuous_const.mul hc2
    have hsim := h.integral_similarity hF hψ hψ'
    rw [mul_zero] at hsim
    -- integrability facts on `[c 0, c n]`
    have hUint := intervalIntegrable_of_bounded h.measurable hC (c 0) (c n)
    have hFUint := intervalIntegrable_of_bounded (hF.continuous.measurable.comp h.measurable) hC'
      (c 0) (c n)
    -- rewrite `B t + t B' t − t M` as the similarity integral
    have hcomb : B t + t * (∫ η in c 0..c n, U η * fderiv ℝ φ (t * η, t) (η, 1)) -
        t * (∫ η in c 0..c n,
          (U η * fderiv ℝ φ (t * η, t) (0, 1) + F (U η) * fderiv ℝ φ (t * η, t) (1, 0))) =
        ∫ η in c 0..c n, (U η * φ (t * η, t) +
          (η * U η - F (U η)) * (t * fderiv ℝ φ (t * η, t) (1, 0))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add, ← intervalIntegral.integral_sub]
      · apply intervalIntegral.integral_congr
        intro η _
        beta_reduce
        rw [fderiv_apply_eta_one (t * η, t) η]
        ring
      · exact (hUint.mul_continuousOn hc1.continuousOn).add
          ((hUint.mul_continuousOn (by fun_prop)).const_mul t)
      · exact ((hUint.mul_continuousOn hc3.continuousOn).add
          (hFUint.mul_continuousOn hc2.continuousOn)).const_mul t
      · exact hUint.mul_continuousOn hc1.continuousOn
      · exact (hUint.mul_continuousOn (by fun_prop)).const_mul t
    simp only [K]
    rw [hslice]
    have : B t + t * (∫ η in c 0..c n, U η * fderiv ℝ φ (t * η, t) (η, 1)) =
        t * (∫ η in c 0..c n,
          (U η * fderiv ℝ φ (t * η, t) (0, 1) + F (U η) * fderiv ℝ φ (t * η, t) (1, 0))) +
        ((c n * uR - F uR) * φ (t * c n, t) - (c 0 * uL - F uL) * φ (t * c 0, t) + s * φ (0, t)) := by
      rw [← hsim, ← hcomb]; ring
    linear_combination this
  -- boundary values of `J`
  have hJT : J T = 0 := by
    have hz : ∀ x, φ (x, T) = 0 := fun x => by
      apply (eq_zero_of_norm_gt hr _).1
      refine lt_of_lt_of_le ?_ (abs_snd_le_norm x T)
      rw [abs_of_pos (by linarith)]; exact hrT
    have hB0 : B T = 0 := by simp [B, hz]
    simp [J, hz, hB0]
  have hJ0 : J 0 = ∫ x, riemannData uL uR x * φ (x, 0) := by
    have hgm : Measurable (riemannData uL uR) :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    have hgb : ∀ x, |riemannData uL uR x| ≤ max |uL| |uR| := fun x => by
      unfold riemannData; split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hφ0c' : Continuous fun x => φ (x, 0) := hφ.continuous.comp (by fun_prop)
    have hint : ∀ a b, IntervalIntegrable (fun x => riemannData uL uR x * φ (x, 0)) volume a b :=
      fun a b => (intervalIntegrable_of_bounded hgm hgb a b).mul_continuousOn hφ0c'.continuousOn
    have hvan : ∀ x, x ∉ Ioc (-R) R → riemannData uL uR x * φ (x, 0) = 0 := fun x hx => by
      have hn : r < ‖((x, 0) : ℝ × ℝ)‖ := by
        refine lt_of_lt_of_le ?_ (abs_fst_le_norm x 0)
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hx | hx
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [(eq_zero_of_norm_gt hr hn).1, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-R) 0) (hint 0 R)]
    have hl : ∫ x in (-R)..0, riemannData uL uR x * φ (x, 0) = uL * ∫ x in (-R)..0, φ (x, 0) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_uIoo
      intro x hx
      rw [uIoo_of_le (by linarith)] at hx
      simp only [riemannData_of_neg hx.2]
    have hr' : ∫ x in (0 : ℝ)..R, riemannData uL uR x * φ (x, 0) = uR * ∫ x in (0 : ℝ)..R, φ (x, 0) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_uIoo
      intro x hx
      rw [uIoo_of_le (by linarith)] at hx
      simp only [riemannData_of_pos hx.1]
    rw [hl, hr']
    simp [J, B]
  -- assemble: `∫_0^T (K + s φ(0,·)) = J T − J 0`
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : (0 : ℝ) ≤ T)
    hJcont hJK (hKint.add (hφ0int.const_mul s))
  rw [intervalIntegral.integral_add hKint (hφ0int.const_mul s),
    intervalIntegral.integral_const_mul] at hftc
  show (∫ p in {p : ℝ × ℝ | 0 < p.2}, G p) + (∫ x, riemannData uL uR x * φ (x, 0)) +
    s * (∫ t in Ioi (0 : ℝ), φ (0, t)) = 0
  rw [hfub, hstep, hstepφ, ← hJ0]
  rw [hJT] at hftc
  linear_combination hftc

/-- **Self-similar Riemann solutions with a point source are integral solutions.** If `U` is a
Riemann profile with a source breakpoint for the flux `F ∈ C¹` (piecewise `C¹`, constant states /
centred fans, Rankine–Hugoniot at every jump away from `η = 0`, the source jump relation
`F(U(0⁺)) − F(U(0⁻)) = s` at `η = 0`), then `u(x,t) = U(x/t)` is an integral solution of
`u_t + F(u)_x = s δ₀` with the Riemann initial data `uL` (`x < 0`), `uR` (`x ≥ 0`). -/
theorem isIntegralSolutionSource_selfSimilar {F U : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {n : ℕ}
    {c : ℕ → ℝ} {P P' : ℕ → ℝ → ℝ} {uL uR s : ℝ} {j : ℕ}
    (h : RiemannProfileSource F U n c P P' uL uR s j) :
    IsIntegralSolutionSource F (riemannData uL uR) s (fun x t => U (x / t)) := by
  obtain ⟨C, hC⟩ := h.bounded
  have hUm : Measurable fun p : ℝ × ℝ => U (p.1 / p.2) :=
    h.measurable.comp (measurable_fst.div measurable_snd)
  exact ⟨hUm.aestronglyMeasurable, ⟨C, fun x t _ => hC _⟩, fun φ hφs hφc =>
    weak_identity_selfSimilar hF h (hφs.of_le (WithTop.coe_le_coe.mpr le_top)) hφc⟩

/-! ### Burgers bookkeeping -/

/-- A piece of a Burgers profile: a constant state or the centred fan `η ↦ η` (with the
corresponding derivative `0` or `1`). -/
def IsBurgersPiece (P P' : ℝ → ℝ) : Prop :=
  (∃ v, (∀ η, P η = v) ∧ ∀ η, P' η = 0) ∨ ((∀ η, P η = η) ∧ ∀ η, P' η = 1)

theorem IsBurgersPiece.const (v : ℝ) : IsBurgersPiece (fun _ => v) (fun _ => 0) :=
  Or.inl ⟨v, fun _ => rfl, fun _ => rfl⟩

theorem IsBurgersPiece.fan : IsBurgersPiece (fun η => η) (fun _ => 1) :=
  Or.inr ⟨fun _ => rfl, fun _ => rfl⟩

theorem IsBurgersPiece.continuousOn {P P' : ℝ → ℝ} (h : IsBurgersPiece P P') (s : Set ℝ) :
    ContinuousOn P s := by
  rcases h with ⟨v, hP, -⟩ | ⟨hP, -⟩
  · rw [show P = fun _ => v from funext hP]; exact continuousOn_const
  · rw [show P = fun η => η from funext hP]; exact continuousOn_id

theorem IsBurgersPiece.hasDerivAt {P P' : ℝ → ℝ} (h : IsBurgersPiece P P') (η : ℝ) :
    HasDerivAt P (P' η) η := by
  rcases h with ⟨v, hP, hP'⟩ | ⟨hP, hP'⟩
  · rw [show P = fun _ => v from funext hP, hP']; exact hasDerivAt_const η v
  · rw [show P = fun η => η from funext hP, hP']; exact hasDerivAt_id η

/-- Both admissible pieces satisfy the self-similar Burgers equation `(η − U) U' = 0`. -/
theorem IsBurgersPiece.ode {P P' : ℝ → ℝ} (h : IsBurgersPiece P P') (η : ℝ) :
    (η - deriv burgersFlux (P η)) * P' η = 0 := by
  rw [deriv_burgersFlux]
  rcases h with ⟨v, hP, hP'⟩ | ⟨hP, hP'⟩
  · rw [hP', mul_zero]
  · rw [hP, sub_self, zero_mul]

/-- Constructor for Burgers profiles with a source: the pieces are given as `IsBurgersPiece`s
(constant states or fans), which supplies continuity, differentiability and the self-similar
equation. -/
theorem RiemannProfileSource.ofBurgersPieces {U : ℝ → ℝ} {n : ℕ} {c : ℕ → ℝ}
    {P P' : ℕ → ℝ → ℝ} {uL uR s : ℝ} {j : ℕ}
    (measurable : Measurable U) (bounded : ∃ C, ∀ η, |U η| ≤ C)
    (mono : ∀ k < n, c k ≤ c (k + 1))
    (left : ∀ η, η < c 0 → U η = uL) (right : ∀ η, c n < η → U η = uR)
    (mid : ∀ k < n, ∀ η ∈ Ioo (c k) (c (k + 1)), U η = P (k + 1) η)
    (piece : ∀ k < n, IsBurgersPiece (P (k + 1)) (P' (k + 1)))
    (P_zero : ∀ η, P 0 η = uL) (P_last : ∀ η, P (n + 1) η = uR)
    (j_le : j ≤ n) (c_j : c j = 0)
    (jump : ∀ k ≤ n, c k * (P k (c k) - P (k + 1) (c k)) =
      burgersFlux (P k (c k)) - burgersFlux (P (k + 1) (c k)) + if k = j then s else 0) :
    RiemannProfileSource burgersFlux U n c P P' uL uR s j where
  measurable := measurable
  bounded := bounded
  mono := mono
  left := left
  right := right
  mid := mid
  cont := fun k hk => (piece k hk).continuousOn _
  hasDerivAt := fun k hk η _ => (piece k hk).hasDerivAt η
  ode := fun k hk η _ => (piece k hk).ode η
  P_zero := P_zero
  P_last := P_last
  j_le := j_le
  c_j := c_j
  jump := jump

/-- **Lax entropy condition for Burgers shocks.** A jump from `uL` to `uR` moving with the
Rankine–Hugoniot speed `(uL + uR)/2` is entropy-admissible iff `uR < uL`. -/
theorem burgers_lax_iff (uL uR : ℝ) :
    LaxEntropy burgersFlux uL uR ((uL + uR) / 2) ↔ uR < uL := by
  unfold LaxEntropy
  rw [deriv_burgersFlux, deriv_burgersFlux]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; constructor <;> linarith

/-- The **source trace relation** for Burgers with unit source strength: `u_R² − u_L² = 2`. -/
def SourceTrace (uL uR : ℝ) : Prop := uR ^ 2 - uL ^ 2 = 2

/-- `u_R² − u_L² = 2` is the source jump relation `F(u_R) − F(u_L) = 1` for the Burgers flux. -/
theorem sourceTrace_iff_burgersFlux (uL uR : ℝ) :
    SourceTrace uL uR ↔ burgersFlux uR - burgersFlux uL = 1 := by
  unfold SourceTrace burgersFlux
  constructor <;> intro h <;> linarith

/-- The **causal trace pairs** `(u_L, u_R)` at the point source: transmission from left to right
(`u_L > 0`, `u_R = √(u_L² + 2)`), characteristics entering from both sides (`u_L > 0`,
`u_R = −√(u_L² + 2)`), a limiting characteristic of zero speed (`u_L = 0`, `u_R = ±√2`), and
transmission from right to left (`u_L < 0`, `u_R = −√(u_L² + 2)`). The remaining algebraic solution
`u_L < 0 < u_R` of the source relation is excluded (characteristics leave `x = 0` on both sides). -/
def CausalTracePair (uL uR : ℝ) : Prop :=
  (0 < uL ∧ uR = Real.sqrt (uL ^ 2 + 2)) ∨ (0 < uL ∧ uR = -Real.sqrt (uL ^ 2 + 2)) ∨
    (uL = 0 ∧ (uR = Real.sqrt 2 ∨ uR = -Real.sqrt 2)) ∨
    (uL < 0 ∧ uR = -Real.sqrt (uL ^ 2 + 2))

/-- Every causal trace pair satisfies the source relation (5). -/
theorem CausalTracePair.sourceTrace {uL uR : ℝ} (h : CausalTracePair uL uR) :
    SourceTrace uL uR := by
  have hsq : Real.sqrt (uL ^ 2 + 2) ^ 2 = uL ^ 2 + 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold SourceTrace
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h0, h | h⟩ | ⟨-, h⟩
  · rw [h, hsq]; ring
  · rw [h, neg_sq, hsq]; ring
  · rw [h, h0, h2]; ring
  · rw [h, h0, neg_sq, h2]; ring
  · rw [h, neg_sq, hsq]; ring

/-- Causal trace pairs never have `u_L < 0 < u_R`. -/
theorem CausalTracePair.not_outgoing {uL uR : ℝ} (h : CausalTracePair uL uR) :
    ¬ (uL < 0 ∧ 0 < uR) := by
  rintro ⟨hL, hR⟩
  rcases h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h⟩
  · linarith
  · linarith
  · linarith
  · rw [h] at hR; linarith [Real.sqrt_nonneg (uL ^ 2 + 2)]

/-- **Characterisation of the causal list (9)**: a trace pair is causal iff it satisfies the source
relation `u_R² − u_L² = 2` and is not the outgoing configuration `u_L < 0 < u_R`. -/
theorem causalTracePair_iff (uL uR : ℝ) :
    CausalTracePair uL uR ↔ SourceTrace uL uR ∧ ¬ (uL < 0 ∧ 0 < uR) := by
  refine ⟨fun h => ⟨h.sourceTrace, h.not_outgoing⟩, fun ⟨hs, hno⟩ => ?_⟩
  unfold SourceTrace at hs
  have hsq : Real.sqrt (uL ^ 2 + 2) = |uR| := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
  rcases lt_trichotomy uL 0 with hL | hL | hL
  · right; right; right
    refine ⟨hL, ?_⟩
    have hR : uR ≤ 0 := not_lt.mp fun h => hno ⟨hL, h⟩
    rw [hsq, abs_of_nonpos hR, neg_neg]
  · right; right; left
    refine ⟨hL, ?_⟩
    rw [hL] at hsq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsq
    rcases le_or_gt 0 uR with hR | hR
    · left; rw [hsq, abs_of_nonneg hR]
    · right; rw [hsq, abs_of_neg hR, neg_neg]
  · rcases le_or_gt 0 uR with hR | hR
    · left; exact ⟨hL, by rw [hsq, abs_of_nonneg hR]⟩
    · right; left; exact ⟨hL, by rw [hsq, abs_of_neg hR, neg_neg]⟩

end Hyperbolic.PointSource
