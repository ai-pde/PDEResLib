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
* `LinearPMap.IsHypocoerciveCompensator.re_inner_compensator_add_le`: the compensator inequality
  for `re ⟪(A + K) g, f⟫ + re ⟪(A + K) f, g⟫`, before Young's inequality;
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

/-- `re ⟪Q g, f⟫ + re ⟪Q f, g⟫ = re ⟪g, f⟫ + ε (re ⟪(A + K) g, f⟫ + re ⟪(A + K) f, g⟫)`; for
`f' = g` this is the time derivative of the modified entropy. -/
theorem re_inner_modifiedEntropyOperator_add (ε : ℝ) (f g : H) :
    RCLike.re ⟪A.modifiedEntropyOperator K ε g, f⟫_𝕜 +
        RCLike.re ⟪A.modifiedEntropyOperator K ε f, g⟫_𝕜 =
      RCLike.re ⟪g, f⟫_𝕜 + ε * (RCLike.re ⟪A g, f⟫_𝕜 + RCLike.re ⟪K g, f⟫_𝕜 +
        RCLike.re ⟪A f, g⟫_𝕜 + RCLike.re ⟪K f, g⟫_𝕜) := by
  rw [re_inner_modifiedEntropyOperator_left, re_inner_modifiedEntropyOperator_left,
    inner_re_symm f g]
  ring

end ContinuousLinearMap

/-- **The dissipation of a modified entropy.** Let `p ≤ -d` be the entropy production, with
`λm a² ≤ d`, and let the compensator term satisfy `q ≤ -λM b² + β a² + (C₁ √d + C₂ a) b`. Then, by
Young's inequality with parameters `δ, δ₁`, for `ε C₁ ≤ 2 δ₁`

  `p + ε q ≤ -((λm (1 - ε C₁/(2δ₁)) - ε (β + C₂/(2δ))) a² + ε (λM - C₂ δ/2 - C₁ δ₁/2) b²)`. -/
theorem add_mul_le_of_dissipation_of_compensator {lm lM β C₁ C₂ ε δ δ₁ a b d p q : ℝ}
    (hlm : 0 ≤ lm) (hε : 0 ≤ ε) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδ : 0 < δ) (hδ₁ : 0 < δ₁)
    (hεC₁ : ε * C₁ ≤ 2 * δ₁) (hp : p ≤ -d) (hmicro : lm * a ^ 2 ≤ d)
    (hq : q ≤ -lM * b ^ 2 + β * a ^ 2 + (C₁ * √d + C₂ * a) * b) :
    p + ε * q ≤ -((lm * (1 - ε * C₁ / (2 * δ₁)) - ε * (β + C₂ / (2 * δ))) * a ^ 2 +
      ε * (lM - C₂ * δ / 2 - C₁ * δ₁ / 2) * b ^ 2) := by
  have young {e : ℝ} (he : 0 < e) (z : ℝ) : z * b ≤ z ^ 2 / (2 * e) + e * b ^ 2 / 2 := by
    have h : z ^ 2 / (2 * e) + e * b ^ 2 / 2 - z * b = (z - e * b) ^ 2 / (2 * e) := by
      field_simp; ring
    linarith [div_nonneg (sq_nonneg (z - e * b)) (mul_pos two_pos he).le]
  have h₁ := young hδ₁ √d
  rw [Real.sq_sqrt ((mul_nonneg hlm (sq_nonneg a)).trans hmicro)] at h₁
  have hθ : 0 ≤ 1 - ε * C₁ / (2 * δ₁) := by
    rwa [sub_nonneg, div_le_one (by positivity)]
  linear_combination hp + ε * hq + ε * C₂ * young hδ a + ε * C₁ * h₁ + hmicro *
    (1 - ε * C₁ / (2 * δ₁))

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

omit [U.HasOrthogonalProjection] in
/-- A skew operator satisfies `re ⟪T x, x⟫ = 0`. -/
private theorem re_inner_apply_self_of_skew
    (hskew : ∀ u v : T.domain, ⟪T u, (v : H)⟫_𝕜 = -⟪(u : H), T v⟫_𝕜) (x : T.domain) :
    RCLike.re ⟪T x, (x : H)⟫_𝕜 = 0 := by
  have h := congrArg RCLike.re (hskew x x)
  rw [_root_.map_neg, inner_re_symm (x : H)] at h
  linarith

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

/-- **The compensator identity.** For `x ∈ D(T)` with `P x ∈ D(T)`, a vector `l` with `P l = 0`
and `g = l - T x`,

  `re ⟪(A + K) g, x⟫ + re ⟪(A + K) x, g⟫ = -M + R + re ⟪T A x, x⟫`,

with the macroscopic term `M` and the remainder `R` of `re_inner_modifiedEntropyOperator_add_eq`. -/
theorem re_inner_compensator_add_eq
    (hskew : ∀ u v : T.domain, ⟪T u, (v : H)⟫_𝕜 = -⟪(u : H), T v⟫_𝕜) (x : T.domain)
    (hx : U.starProjection x ∈ T.domain) {l : H} (hl : U.starProjection l = 0) :
    RCLike.re ⟪A (l - T x), (x : H)⟫_𝕜 + RCLike.re ⟪K (l - T x), (x : H)⟫_𝕜 +
        RCLike.re ⟪A x, l - T x⟫_𝕜 + RCLike.re ⟪K x, l - T x⟫_𝕜 =
      -(RCLike.re ⟪A (T ⟨U.starProjection x, hx⟩), (x : H)⟫_𝕜 +
          RCLike.re ⟪K (T ⟨U.starProjection x, hx⟩), (x : H)⟫_𝕜 +
          RCLike.re ⟪K x, T ⟨U.starProjection x, hx⟩⟫_𝕜)
        + (RCLike.re ⟪A l, (x : H)⟫_𝕜 -
          RCLike.re ⟪A (T x - T ⟨U.starProjection x, hx⟩), (x : H)⟫_𝕜 -
          RCLike.re ⟪K (T x - T ⟨U.starProjection x, hx⟩), (x : H)⟫_𝕜 -
          RCLike.re ⟪K x, T x - T ⟨U.starProjection x, hx⟩⟫_𝕜)
        + RCLike.re ⟪T ⟨A x, hA.mem_domain x⟩, (x : H)⟫_𝕜 := by
  have hl' : l ∈ Uᗮ := (Submodule.starProjection_apply_eq_zero_iff U).1 hl
  -- `A x, K x ∈ U` are orthogonal to `l`, and `K l = 0`
  have hAl : ⟪A x, l⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal (hA.mem _) hl'
  have hKl : ⟪K x, l⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal (hA.macro_mem _) hl'
  have hKl' : K l = 0 := by rw [← hA.macro_apply_starProjection l, hl, _root_.map_zero]
  have hAT : ⟪A x, T x⟫_𝕜 = -⟪T ⟨A x, hA.mem_domain x⟩, (x : H)⟫_𝕜 := by
    rw [hskew ⟨A x, hA.mem_domain x⟩ x, neg_neg]
  simp only [inner_sub_left, inner_sub_right, _root_.map_sub, hAl, hKl, hKl', hAT,
    _root_.map_neg, _root_.map_zero, inner_zero_left]
  ring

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
  rw [ContinuousLinearMap.re_inner_modifiedEntropyOperator_add,
    hA.re_inner_compensator_add_eq hskew x hx hl, inner_sub_left, _root_.map_sub,
    re_inner_apply_self_of_skew hskew]
  ring

end IsHypocoerciveCompensator

section Compensator

variable [CompleteSpace H] {T : H →ₗ.[𝕜] H} {U : Submodule 𝕜 H} [U.HasOrthogonalProjection]
  {m : Seminorm 𝕜 H} {A K : H →L[𝕜] H} {k β γ lM : ℝ}

/-- **The compensator inequality for `L - T`.** For an abstract hypocoercive compensator `(A, K)`
of the skew transport `T`, `x ∈ D(T)` with `P x ∈ D(T)`, a vector `l` (the collision term `L x`)
with `P l = 0`, and the auxiliary bound (H4) with a quantity `d`, the generator action
`g = l - T x` satisfies

  `re ⟪(A + K) g, x⟫ + re ⟪(A + K) x, g⟫ ≤ -λM ‖P x‖² + β m(x)² + (C₁ √d + (C_M + γ) m(x)) ‖P x‖`.

This is the hypothesis of `C0Semigroup.norm_apply_le_of_generator_compensator` in the setting of
`C0Semigroup.norm_apply_le_of_hypocoercive_compensator`. -/
theorem IsHypocoerciveCompensator.re_inner_compensator_add_le
    (hA : T.IsHypocoerciveCompensator U m A K k β γ lM)
    (hskew : ∀ u v : T.domain, ⟪T u, (v : H)⟫_𝕜 = -⟪(u : H), T v⟫_𝕜)
    {C₁ CM d : ℝ} (x : T.domain) (hx : U.starProjection x ∈ T.domain) {l : H}
    (hl : U.starProjection l = 0)
    (haux : ‖A (l - (T x - T ⟨U.starProjection x, hx⟩))‖ +
      ‖(K + ContinuousLinearMap.adjoint K) (T x - T ⟨U.starProjection x, hx⟩)‖ ≤
        C₁ * √d + CM * m x) :
    RCLike.re ⟪A (l - T x), (x : H)⟫_𝕜 + RCLike.re ⟪K (l - T x), (x : H)⟫_𝕜 +
        RCLike.re ⟪A x, l - T x⟫_𝕜 + RCLike.re ⟪K x, l - T x⟫_𝕜 ≤
      -lM * ‖U.starProjection (x : H)‖ ^ 2 + β * m x ^ 2 +
        (C₁ * √d + (CM + γ) * m x) * ‖U.starProjection (x : H)‖ := by
  have h2 : ∀ v ∈ U, RCLike.re ⟪v, (x : H)⟫_𝕜 = RCLike.re ⟪v, U.starProjection (x : H)⟫_𝕜 :=
    fun v hv ↦ by rw [U.inner_starProjection_eq_of_mem_left hv (x : H)]
  have hKx : K x = K (U.starProjection x) := (hA.macro_apply_starProjection x).symm
  rw [hA.re_inner_compensator_add_eq hskew x hx hl]
  -- (H2): the macroscopic term
  have m2 := hA.coercive ⟨_, hx⟩ (U.starProjection_apply_mem _)
  rw [← h2 _ (hA.mem _), ← h2 _ (hA.macro_mem _), ← hKx] at m2
  -- (H4): the remainder pairs `A (l - y) - (K + K†) y ∈ U`, `y = T (1 - P) x`, with `P x`
  set y := T x - T ⟨U.starProjection x, hx⟩
  have e : RCLike.re ⟪A l, (x : H)⟫_𝕜 - RCLike.re ⟪A y, (x : H)⟫_𝕜 -
      RCLike.re ⟪K y, (x : H)⟫_𝕜 - RCLike.re ⟪K x, y⟫_𝕜 =
      RCLike.re ⟪A (l - y) - (K + ContinuousLinearMap.adjoint K) y,
        U.starProjection (x : H)⟫_𝕜 := by
    rw [h2 _ (hA.mem l), h2 _ (hA.mem y), h2 _ (hA.macro_mem y), hKx, _root_.map_sub A l y,
      _root_.add_apply, inner_sub_left, inner_sub_left, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, AddMonoidHom.map_sub, AddMonoidHom.map_sub,
      AddMonoidHom.map_add, inner_re_symm y]
    ring
  have m3 := (RCLike.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := 𝕜) _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans haux)
      (norm_nonneg (U.starProjection (x : H)))))
  rw [e]
  linarith [hA.re_inner_apply_le x]

end Compensator

namespace IsHypocoerciveCompensator

variable {T : H →ₗ.[𝕜] H} {U : Submodule 𝕜 H} [U.HasOrthogonalProjection] {m : Seminorm 𝕜 H}
  {A K : H →L[𝕜] H} {k β γ lM : ℝ}
  (hA : T.IsHypocoerciveCompensator U m A K k β γ lM)
include hA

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
  rw [ContinuousLinearMap.re_inner_modifiedEntropyOperator_add, inner_sub_left, _root_.map_sub,
    re_inner_apply_self_of_skew hskew, sub_zero]
  exact add_mul_le_of_dissipation_of_compensator hlm hε hC₁ (add_nonneg hCM hγ) hδ hδ₁ hεC₁
    (le_neg_of_le_neg hd) hmicro (hA.re_inner_compensator_add_le hskew x hx hl haux)

end IsHypocoerciveCompensator

end LinearPMap
