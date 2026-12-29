import PDEResLib.Toolkit.FunctionalAnalysis.Hypocoercivity.MacroscopicTransport
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Hypocoercive compensators, the modified entropy and its dissipation

For the kinetic-type generator `L - T` (collision `L`, skew transport `T`) and the orthogonal
projection `P` onto the macroscopic subspace `U`, the modified entropy is

  `H[f] = ½ ‖f‖² + ε re ⟪(A + K) f, f⟫ = re ⟪Q f, f⟫`,   `Q = ½ + ε (A + K)`,

where `A` compensates the transport of macroscopic states into the microscopic subspace and
`K = P K P` compensates the macroscopic transport `P T P`. Along `f' = (L - T) f` it decays at the
rate `D[f] = -(re ⟪Q g, f⟫ + re ⟪Q f, g⟫)`, `g = L f - T f`. This file states what the proof needs
from `(A, K)` as the predicate `LinearPMap.IsHypocoerciveCompensator`, and proves the dissipation
identity and the lower bound

  `D[f] ≥ (λm (1 - ε C₁/(2δ₁)) - ε (β + C/(2δ))) m(f)² + ε (λM - C δ/2 - C₁ δ₁/2) ‖P f‖²`,

`C = C_M + γ`, `δ, δ₁ > 0` free, for a single vector `f`; the semigroup statement is in
`Hypocoercivity.Semigroup`. The compensator of [DMS15] is an instance
(`Hypocoercivity.OffDiagonal`).

## Main definitions

* `LinearPMap.IsHypocoerciveCompensator T U m A K k β γ λM`: `(A, K)` is a hypocoercive
  compensator for `T` and `U`, relative to the microscopic seminorm `m`;
* `ContinuousLinearMap.modifiedEntropyOperator A K ε`: the operator `Q = ½ + ε (A + K)`;
* `Submodule.orthogonalSeminorm U`: the seminorm `f ↦ ‖f - P f‖`.

## Main results

* `ContinuousLinearMap.re_inner_modifiedEntropyOperator`:
  `re ⟪Q f, f⟫ = ½ ‖f‖² + ε (re ⟪A f, f⟫ + re ⟪K f, f⟫)`;
* `LinearPMap.IsHypocoerciveCompensator.re_inner_modifiedEntropyOperator_le`,
  `LinearPMap.IsHypocoerciveCompensator.le_re_inner_modifiedEntropyOperator`:
  `(½ - ε k) ‖f‖² ≤ H[f] ≤ (½ + ε k) ‖f‖²`;
* `LinearPMap.IsHypocoerciveCompensator.re_inner_modifiedEntropyOperator_add_eq`: the dissipation
  identity;
* `LinearPMap.IsHypocoerciveCompensator.re_inner_modifiedEntropyOperator_add_le`: the lower bound.

## The hypotheses

The fields of `IsHypocoerciveCompensator` are exactly what the proof uses:
`A f ∈ U ∩ D(T)`, the entropy bound `|re ⟪(A + K) f, f⟫| ≤ k ‖f‖²`, the transport bound
`re ⟪T A f, f⟫ ≤ β m(f)² + γ m(f) ‖P f‖`, `K = P K P`, and macroscopic coercivity
`λM ‖u‖² ≤ re ⟪A T u, u⟫ + re ⟪K T u, u⟫ + re ⟪K u, T u⟫` on `U ∩ D(T)`. The hypotheses that
involve the collision operator are those of the lower bound:

* (H1) a dissipation `d` with `λm m(f)² ≤ d ≤ -re ⟪L f, f⟫`, and `P L = 0`;
* (H4) `‖A (L f - T (1 - P) f)‖ + ‖(K + K†) T (1 - P) f‖ ≤ C₁ √d + C_M m(f)`; [DMS15] (H4) is the
  case `C₁ = 0`, `K = 0`; the term `C₁ √d` admits collision operators that are bounded only
  relative to their Dirichlet form.

The microscopic seminorm `m` is `‖(1 - P) f‖` for the exponential decay theorem; a weaker `m`
(e.g. `‖(1 - P) f‖_{L²_{s+γ/2}}` for non-cutoff soft potentials, where there is no `L²` spectral
gap) keeps the dissipation inequality and the weak-solution entropy inequality.

## Implementation notes

The collision operator enters only through the vector `l = L f`.
Since `A f, K f ∈ U` and `K = K P`, every compensator term pairs a macroscopic vector with `P f`,
so the cross terms are bounded by `m(f) ‖P f‖`. For the [DMS15] compensator under parity this
gives the coefficient `λm - ε (1 + C_M/(2δ))` of `‖(1 - P) f‖²`, compared with
`λm - ε (1 + C_M) (1 + 1/(2δ))` from the argument of [DMS15, Theorem 2].

## References

* [DMS15] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations
  conserving mass*, Trans. Amer. Math. Soc. 367 (2015) 3807–3828, §1.3, proof of Theorem 2.
* S. Kawashima, *The Boltzmann equation and thirteen moments*, Japan J. Appl. Math. 7 (1990)
  301–320.
-/

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-! ### Projections -/

namespace Submodule

variable (U : Submodule 𝕜 H) [U.HasOrthogonalProjection]

/-- For `v ∈ U`, `⟪v, P x⟫ = ⟪v, x⟫`. -/
theorem inner_starProjection_eq_of_mem_left {v : H} (hv : v ∈ U) (x : H) :
    ⟪v, U.starProjection x⟫_𝕜 = ⟪v, x⟫_𝕜 := by
  rw [← U.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hv]

/-- The seminorm `f ↦ ‖f - P f‖ = ‖P_{U^⊥} f‖`. -/
noncomputable def orthogonalSeminorm : Seminorm 𝕜 H :=
  (normSeminorm 𝕜 H).comp (Uᗮ.starProjection : H →ₗ[𝕜] H)

/-- The orthogonal seminorm of `f` is the distance from `f` to its projection. -/
@[simp] theorem orthogonalSeminorm_apply (f : H) :
    U.orthogonalSeminorm f = ‖f - U.starProjection f‖ := by
  simp [orthogonalSeminorm, Submodule.starProjection_orthogonal_val]

end Submodule

/-! ### The modified entropy -/

namespace ContinuousLinearMap

/-- The operator `Q = ½ + ε (A + K)` of the **modified entropy** `H[f] = re ⟪Q f, f⟫`. -/
noncomputable def modifiedEntropyOperator (A K : H →L[𝕜] H) (ε : ℝ) : H →L[𝕜] H :=
  ((2⁻¹ : ℝ) : 𝕜) • 1 + (ε : 𝕜) • (A + K)

variable (A K : H →L[𝕜] H)

/-- `re ⟪Q f, g⟫ = ½ re ⟪f, g⟫ + ε (re ⟪A f, g⟫ + re ⟪K f, g⟫)`. -/
theorem re_inner_modifiedEntropyOperator_left (ε : ℝ) (f g : H) :
    RCLike.re ⟪A.modifiedEntropyOperator K ε f, g⟫_𝕜 =
      2⁻¹ * RCLike.re ⟪f, g⟫_𝕜 + ε * (RCLike.re ⟪A f, g⟫_𝕜 + RCLike.re ⟪K f, g⟫_𝕜) := by
  change RCLike.re ⟪((2⁻¹ : ℝ) : 𝕜) • f + (ε : 𝕜) • (A f + K f), g⟫_𝕜 = _
  rw [inner_add_left, inner_smul_real_left, inner_smul_real_left, inner_add_left,
    AddMonoidHom.map_add (@RCLike.re 𝕜 _), RCLike.smul_re, RCLike.smul_re,
    AddMonoidHom.map_add (@RCLike.re 𝕜 _)]

/-- The modified entropy: `re ⟪Q f, f⟫ = ½ ‖f‖² + ε (re ⟪A f, f⟫ + re ⟪K f, f⟫)`. -/
theorem re_inner_modifiedEntropyOperator (ε : ℝ) (f : H) :
    RCLike.re ⟪A.modifiedEntropyOperator K ε f, f⟫_𝕜 =
      1 / 2 * ‖f‖ ^ 2 + ε * (RCLike.re ⟪A f, f⟫_𝕜 + RCLike.re ⟪K f, f⟫_𝕜) := by
  rw [re_inner_modifiedEntropyOperator_left, inner_self_eq_norm_sq]
  ring

end ContinuousLinearMap

/-! ### Hypocoercive compensators -/

namespace LinearPMap

/-- `(A, K)` is a **hypocoercive compensator** for the transport `T` and the macroscopic subspace
`U` (`P` the orthogonal projection onto `U`), with entropy constant `k`, transport constants
`β, γ` and macroscopic coercivity constant `λM`, relative to the microscopic seminorm `m`: `A`
compensates the transport out of `U`, `K = P K P` the transport inside `U`. -/
structure IsHypocoerciveCompensator (T : H →ₗ.[𝕜] H) (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] (m : Seminorm 𝕜 H) (A K : H →L[𝕜] H) (k β γ lM : ℝ) : Prop where
  /-- `A = P A`. -/
  mem : ∀ f, A f ∈ U
  /-- `A` takes values in `D(T)`. -/
  mem_domain : ∀ f, A f ∈ T.domain
  /-- The entropy bound `|re ⟪(A + K) f, f⟫| ≤ k ‖f‖²`. -/
  abs_re_inner_add_le : ∀ f, |RCLike.re ⟪A f, f⟫_𝕜 + RCLike.re ⟪K f, f⟫_𝕜| ≤ k * ‖f‖ ^ 2
  /-- The transport bound `re ⟪T A f, f⟫ ≤ β m(f)² + γ m(f) ‖P f‖`. -/
  re_inner_apply_le : ∀ f, RCLike.re ⟪T ⟨A f, mem_domain f⟩, f⟫_𝕜 ≤
    β * m f ^ 2 + γ * m f * ‖U.starProjection f‖
  /-- `K = K P`. -/
  macro_apply_starProjection : ∀ f, K (U.starProjection f) = K f
  /-- `K = P K`. -/
  macro_mem : ∀ f, K f ∈ U
  /-- Macroscopic coercivity (H2). -/
  coercive : ∀ u : T.domain, (u : H) ∈ U → lM * ‖(u : H)‖ ^ 2 ≤
    RCLike.re ⟪A (T u), (u : H)⟫_𝕜 + RCLike.re ⟪K (T u), (u : H)⟫_𝕜 + RCLike.re ⟪K u, T u⟫_𝕜

namespace IsHypocoerciveCompensator

variable {T : H →ₗ.[𝕜] H} {U : Submodule 𝕜 H} [U.HasOrthogonalProjection] {m : Seminorm 𝕜 H}
  {A K : H →L[𝕜] H} {k β γ lM : ℝ}

/-- Weakening the constants. -/
theorem mono (hA : T.IsHypocoerciveCompensator U m A K k β γ lM) {k' β' γ' lM' : ℝ}
    (hk : k ≤ k') (hβ : β ≤ β') (hγ : γ ≤ γ') (hlM : lM' ≤ lM) :
    T.IsHypocoerciveCompensator U m A K k' β' γ' lM' where
  mem := hA.mem
  mem_domain := hA.mem_domain
  abs_re_inner_add_le f :=
    (hA.abs_re_inner_add_le f).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  re_inner_apply_le f := (hA.re_inner_apply_le f).trans (by
    have h1 := mul_le_mul_of_nonneg_right hβ (sq_nonneg (m f))
    have h2 := mul_le_mul_of_nonneg_right hγ
      (mul_nonneg (apply_nonneg m f) (norm_nonneg (U.starProjection f)))
    nlinarith)
  macro_apply_starProjection := hA.macro_apply_starProjection
  macro_mem := hA.macro_mem
  coercive u hu := (mul_le_mul_of_nonneg_right hlM (sq_nonneg _)).trans (hA.coercive u hu)

variable (hA : T.IsHypocoerciveCompensator U m A K k β γ lM)
include hA

/-- Upper equivalence bound: `H[f] ≤ (½ + ε k) ‖f‖²` for `ε ≥ 0`. -/
theorem re_inner_modifiedEntropyOperator_le {ε : ℝ} (hε : 0 ≤ ε) (f : H) :
    RCLike.re ⟪A.modifiedEntropyOperator K ε f, f⟫_𝕜 ≤ (1 / 2 + ε * k) * ‖f‖ ^ 2 := by
  rw [ContinuousLinearMap.re_inner_modifiedEntropyOperator]
  have h := (le_abs_self _).trans (hA.abs_re_inner_add_le f)
  nlinarith [mul_le_mul_of_nonneg_left h hε]

/-- Lower equivalence bound: `(½ - ε k) ‖f‖² ≤ H[f]` for `ε ≥ 0`. -/
theorem le_re_inner_modifiedEntropyOperator {ε : ℝ} (hε : 0 ≤ ε) (f : H) :
    (1 / 2 - ε * k) * ‖f‖ ^ 2 ≤ RCLike.re ⟪A.modifiedEntropyOperator K ε f, f⟫_𝕜 := by
  rw [ContinuousLinearMap.re_inner_modifiedEntropyOperator]
  have h := neg_le_of_abs_le (hA.abs_re_inner_add_le f)
  nlinarith [mul_le_mul_of_nonneg_left h hε]

/-- **The dissipation identity.** For `x ∈ D(T)` with `P x ∈ D(T)`, a vector `l` (the collision
term `L x`) with `P l = 0`, and `g = l - T x`,

  `re ⟪Q g, x⟫ + re ⟪Q x, g⟫ = re ⟪l, x⟫ - ε M + ε R + ε re ⟪T A x, x⟫`,

with the macroscopic term `M = re ⟪A T P x, x⟫ + re ⟪K T P x, x⟫ + re ⟪K x, T P x⟫` and the
remainder `R = re ⟪A l, x⟫ - re ⟪A T (1 - P) x, x⟫ - re ⟪K T (1 - P) x, x⟫ -
re ⟪K x, T (1 - P) x⟫`. -/
theorem re_inner_modifiedEntropyOperator_add_eq
    (hskew : ∀ u v : T.domain, ⟪T u, (v : H)⟫_𝕜 = -⟪(u : H), T v⟫_𝕜) (ε : ℝ) (x : T.domain)
    (hx : U.starProjection x ∈ T.domain) {l : H} (hl : U.starProjection l = 0) :
    RCLike.re ⟪A.modifiedEntropyOperator K ε (l - T x), (x : H)⟫_𝕜 +
        RCLike.re ⟪A.modifiedEntropyOperator K ε x, l - T x⟫_𝕜 =
      RCLike.re ⟪l, (x : H)⟫_𝕜
        - ε * (RCLike.re ⟪A (T ⟨U.starProjection x, hx⟩), (x : H)⟫_𝕜 +
          RCLike.re ⟪K (T ⟨U.starProjection x, hx⟩), (x : H)⟫_𝕜 +
          RCLike.re ⟪K x, T ⟨U.starProjection x, hx⟩⟫_𝕜)
        + ε * (RCLike.re ⟪A l, (x : H)⟫_𝕜 -
          RCLike.re ⟪A (T x - T ⟨U.starProjection x, hx⟩), (x : H)⟫_𝕜 -
          RCLike.re ⟪K (T x - T ⟨U.starProjection x, hx⟩), (x : H)⟫_𝕜 -
          RCLike.re ⟪K x, T x - T ⟨U.starProjection x, hx⟩⟫_𝕜)
        + ε * RCLike.re ⟪T ⟨A x, hA.mem_domain x⟩, (x : H)⟫_𝕜 := by
  set y := T ⟨U.starProjection x, hx⟩
  have hl' : l ∈ Uᗮ := (Submodule.starProjection_apply_eq_zero_iff U).1 hl
  -- transport is skew: `re ⟪T x, x⟫ = 0`
  have hTx : RCLike.re ⟪T x, (x : H)⟫_𝕜 = 0 := by
    have h := congrArg RCLike.re (hskew x x)
    rw [_root_.map_neg, inner_re_symm (x : H)] at h
    linarith
  -- `A x, K x ∈ U` are orthogonal to `l`, and `K l = 0`
  have hAl : ⟪A x, l⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal (hA.mem _) hl'
  have hKl : ⟪K x, l⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal (hA.macro_mem _) hl'
  have hKl' : K l = 0 := by rw [← hA.macro_apply_starProjection l, hl, _root_.map_zero]
  -- `⟪A x, T x⟫ = -⟪T A x, x⟫`
  have hAT : ⟪A x, T x⟫_𝕜 = -⟪T ⟨A x, hA.mem_domain x⟩, (x : H)⟫_𝕜 := by
    rw [hskew ⟨A x, hA.mem_domain x⟩ x, neg_neg]
  have hsplit : T x = y + (T x - y) := by abel
  rw [ContinuousLinearMap.re_inner_modifiedEntropyOperator_left,
    ContinuousLinearMap.re_inner_modifiedEntropyOperator_left, inner_re_symm (x : H) (l - T x)]
  conv_lhs => rw [hsplit]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, _root_.map_sub,
    _root_.map_add, hAl, hKl, hKl', hAT, _root_.map_neg, _root_.map_zero, inner_zero_left]
  linear_combination -hTx

/-- **The hypocoercive lower bound** (single vector). Let `d` be a dissipation with
`λm m(x)² ≤ d ≤ -re ⟪l, x⟫` ((H1); `d = -re ⟪l, x⟫` is allowed) and assume (H4)
`‖A (l - T (1 - P) x)‖ + ‖(K + K†) T (1 - P) x‖ ≤ C₁ √d + C_M m(x)`. For all `δ, δ₁ > 0` with
`ε C₁ ≤ 2 δ₁`, with `C = C_M + γ`,

  `D[x] ≥ (λm (1 - ε C₁/(2δ₁)) - ε (β + C/(2δ))) m(x)² + ε (λM - C δ/2 - C₁ δ₁/2) ‖P x‖²`. -/
theorem re_inner_modifiedEntropyOperator_add_le [CompleteSpace H]
    (hskew : ∀ u v : T.domain, ⟪T u, (v : H)⟫_𝕜 = -⟪(u : H), T v⟫_𝕜)
    {lm C₁ CM ε δ δ₁ d : ℝ} (hlm : 0 ≤ lm) (hγ : 0 ≤ γ) (hC₁ : 0 ≤ C₁) (hCM : 0 ≤ CM)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hεC₁ : ε * C₁ ≤ 2 * δ₁)
    (x : T.domain) (hx : U.starProjection x ∈ T.domain) {l : H} (hl : U.starProjection l = 0)
    (hd : d ≤ -RCLike.re ⟪l, (x : H)⟫_𝕜) (hmicro : lm * m x ^ 2 ≤ d)
    (haux : ‖A (l - (T x - T ⟨U.starProjection x, hx⟩))‖ +
      ‖(K + ContinuousLinearMap.adjoint K) (T x - T ⟨U.starProjection x, hx⟩)‖ ≤
        C₁ * √d + CM * m x) :
    RCLike.re ⟪A.modifiedEntropyOperator K ε (l - T x), (x : H)⟫_𝕜 +
        RCLike.re ⟪A.modifiedEntropyOperator K ε x, l - T x⟫_𝕜 ≤
      -((lm * (1 - ε * C₁ / (2 * δ₁)) - ε * (β + (CM + γ) / (2 * δ))) * m x ^ 2 +
        ε * (lM - (CM + γ) * δ / 2 - C₁ * δ₁ / 2) * ‖U.starProjection (x : H)‖ ^ 2) := by
  rw [hA.re_inner_modifiedEntropyOperator_add_eq hskew ε x hx hl]
  set y := T x - T ⟨U.starProjection x, hx⟩
  set Px := U.starProjection (x : H)
  set a := m x with hadef
  set b := ‖Px‖ with hbdef
  set R := √d
  have ha : 0 ≤ a := apply_nonneg m _
  have hb : 0 ≤ b := norm_nonneg _
  have hd0 : 0 ≤ d := (mul_nonneg hlm (sq_nonneg a)).trans hmicro
  have hR2 : R ^ 2 = d := Real.sq_sqrt hd0
  have hKx : K x = K Px := (hA.macro_apply_starProjection x).symm
  have h2 : ∀ v ∈ U, RCLike.re ⟪v, (x : H)⟫_𝕜 = RCLike.re ⟪v, Px⟫_𝕜 := fun v hv ↦ by
    rw [U.inner_starProjection_eq_of_mem_left hv (x : H)]
  -- (H2): the macroscopic term
  have m2 : lM * b ^ 2 ≤ RCLike.re ⟪A (T ⟨Px, hx⟩), (x : H)⟫_𝕜 +
      RCLike.re ⟪K (T ⟨Px, hx⟩), (x : H)⟫_𝕜 + RCLike.re ⟪K x, T ⟨Px, hx⟩⟫_𝕜 := by
    rw [h2 _ (hA.mem _), h2 _ (hA.macro_mem _), hKx]
    exact hA.coercive ⟨Px, hx⟩ (U.starProjection_apply_mem _)
  -- (H4): the remainder pairs `A (l - y) - (K + K†) y ∈ U` with `P x`
  have m3 : RCLike.re ⟪A l, (x : H)⟫_𝕜 - RCLike.re ⟪A y, (x : H)⟫_𝕜 -
      RCLike.re ⟪K y, (x : H)⟫_𝕜 - RCLike.re ⟪K x, y⟫_𝕜 ≤ (C₁ * R + CM * a) * b := by
    have e : RCLike.re ⟪A l, (x : H)⟫_𝕜 - RCLike.re ⟪A y, (x : H)⟫_𝕜 -
        RCLike.re ⟪K y, (x : H)⟫_𝕜 - RCLike.re ⟪K x, y⟫_𝕜 =
        RCLike.re ⟪A (l - y), Px⟫_𝕜 -
          RCLike.re ⟪(K + ContinuousLinearMap.adjoint K) y, Px⟫_𝕜 := by
      have h1 : RCLike.re ⟪ContinuousLinearMap.adjoint K y, Px⟫_𝕜 = RCLike.re ⟪K Px, y⟫_𝕜 := by
        rw [ContinuousLinearMap.adjoint_inner_left, inner_re_symm]
      rw [h2 _ (hA.mem l), h2 _ (hA.mem y), h2 _ (hA.macro_mem y), hKx, _root_.map_sub A l y,
        inner_sub_left, _root_.add_apply, inner_add_left, AddMonoidHom.map_sub,
        AddMonoidHom.map_add, h1]
      ring
    rw [e]
    have e1 := (RCLike.abs_re_le_norm ⟪A (l - y), Px⟫_𝕜).trans (norm_inner_le_norm _ _)
    have e2 := (RCLike.abs_re_le_norm ⟪(K + ContinuousLinearMap.adjoint K) y, Px⟫_𝕜).trans
      (norm_inner_le_norm _ _)
    rw [abs_le, ← hbdef] at e1 e2
    have e3 := mul_le_mul_of_nonneg_right haux hb
    nlinarith
  -- the transport bound on `T A x`
  have m4 : RCLike.re ⟪T ⟨A x, hA.mem_domain x⟩, (x : H)⟫_𝕜 ≤ β * a ^ 2 + γ * a * b :=
    hA.re_inner_apply_le x
  -- the splittings `a b ≤ a²/(2δ) + δ b²/2` and `R b ≤ R²/(2δ₁) + δ₁ b²/2`
  have hsplit : ∀ {z e : ℝ}, 0 < e → z * b ≤ z ^ 2 / (2 * e) + e * b ^ 2 / 2 := fun {z e} he ↦ by
    have h : 2 * e * (z * b) ≤ z ^ 2 + e ^ 2 * b ^ 2 := by nlinarith [sq_nonneg (z - e * b)]
    rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
    nlinarith
  have hab := hsplit (z := a) hδ
  have hRb := hsplit (z := R) hδ₁
  rw [hR2] at hRb
  have hC : 0 ≤ CM + γ := by positivity
  have hθ : 0 ≤ 1 - ε * C₁ / (2 * δ₁) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hεC₁
  have t2 := mul_le_mul_of_nonneg_left m2 hε
  have t3 := mul_le_mul_of_nonneg_left m3 hε
  have t4 := mul_le_mul_of_nonneg_left m4 hε
  have t5 := mul_le_mul_of_nonneg_left hab (mul_nonneg hε hC)
  have t6 := mul_le_mul_of_nonneg_left hRb (mul_nonneg hε hC₁)
  have t7 := mul_le_mul_of_nonneg_left hmicro hθ
  linear_combination hd + t2 + t3 + t4 + t5 + t6 + t7

end IsHypocoerciveCompensator

end LinearPMap
