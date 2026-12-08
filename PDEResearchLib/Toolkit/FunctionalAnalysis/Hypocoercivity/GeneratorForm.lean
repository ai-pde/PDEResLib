import PDEResearchLib.Toolkit.FunctionalAnalysis.Hypocoercivity.Semigroup

/-!
# Hypocoercive decay from the generator

`C0Semigroup.norm_apply_le_of_hypocoercive_compensator` (`Semigroup.lean`) assumes that the
generator `G` of the semigroup is `L - T` on a core, with `L` and `T` each defined there. Some
generators are only known as a whole, for instance a maximal (weak) realization of a kinetic
operator on one Fourier mode. This file proves the same decay with hypotheses on `G` itself:

* dissipation `re ⟪G f, f⟫ ≤ -D(f)` and microscopic coercivity `λm m(f)² ≤ D(f)`;
* the **compensator inequality** for bounded operators `A`, `K` (the compensator of the modified
  entropy `½ ‖f‖² + ε re ⟪(A + K) f, f⟫`):

    `re ⟪(A + K) G f, f⟫ + re ⟪(A + K) f, G f⟫ ≤ -λM ‖P f‖² + β m(f)² + (C₁ √D(f) + C₂ m(f)) ‖P f‖`,

on a core of `G`. Both earlier settings are instances: an abstract hypocoercive compensator for
`G = L - T` on a core (`LinearPMap.IsHypocoerciveCompensator.re_inner_compensator_add_le`), and a
bounded compensator `B† + A` built from the off-diagonal transport `B = (1 - P) B P` and a
Kawashima-type `A = P A P` (`LinearPMap.re_inner_bounded_compensator_le`).

## Main results

* `C0Semigroup.norm_apply_le_of_generator_compensator`: hypocoercive decay from hypotheses on the
  generator, `‖S t f‖ ≤ √((1 + 2εk)/(1 - 2εk)) e^{-κ t/(1 + 2εk)} ‖f‖`;
* `LinearPMap.IsHypocoerciveCompensator.re_inner_compensator_add_le` and
  `C0Semigroup.re_inner_generator_compensator_le_of_hasCore`: an abstract hypocoercive compensator
  for `L - T` on a core satisfies the compensator inequality, with `C₂ = C_M + γ`, so
  `C0Semigroup.norm_apply_le_of_hypocoercive_compensator` is a case of the generator form;
* `LinearPMap.re_inner_bounded_compensator_le`: the bounded compensator `B† + A` satisfies it,
  with `β = b ν` and `C₂ = K₂ + (b + 2a) ν`;
* `C0Semigroup.norm_apply_le_of_bounded_compensator`: decay in the bounded setting.

## Implementation notes

The microscopic seminorm `m` may be any seminorm with `‖f - P f‖ ≤ m(f)`, so that the dissipated
quantity `m(f)² + ‖P f‖²` controls `‖f‖²`. The compensator inequality is the only place where the
transport enters; the time derivative of the modified entropy is
`re ⟪G f, f⟫ + ε (re ⟪(A + K) G f, f⟫ + re ⟪(A + K) f, G f⟫)`, and the rest of the proof is
Young's inequality and the Lyapunov lemma `C0Semigroup.norm_apply_le_of_lyapunov_of_hasCore`.

## References

* [DMS15] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations
  conserving mass*, Trans. Amer. Math. Soc. 367 (2015) 3807–3828.
* S. Kawashima, *The Boltzmann equation and thirteen moments*, Japan J. Appl. Math. 7 (1990)
  301–320.
-/

open Set
open scoped InnerProductSpace

/-! ### The compensator inequality for an abstract hypocoercive compensator -/

namespace LinearPMap.IsHypocoerciveCompensator

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {T : H →ₗ.[𝕜] H} {U : Submodule 𝕜 H} [U.HasOrthogonalProjection] {m : Seminorm 𝕜 H}
  {A K : H →L[𝕜] H} {k β γ lM : ℝ}

/-- **The compensator inequality for `L - T`.** For an abstract hypocoercive compensator `(A, K)`
of the skew transport `T`, `x ∈ D(T)` with `P x ∈ D(T)`, a vector `l` (the collision term `L x`)
with `P l = 0`, and the auxiliary bound (H4) with a quantity `d`, the generator action
`g = l - T x` satisfies

  `re ⟪(A + K) g, x⟫ + re ⟪(A + K) x, g⟫ ≤ -λM ‖P x‖² + β m(x)² + (C₁ √d + (C_M + γ) m(x)) ‖P x‖`.

This is the hypothesis of `C0Semigroup.norm_apply_le_of_generator_compensator` in the setting of
`C0Semigroup.norm_apply_le_of_hypocoercive_compensator`. -/
theorem re_inner_compensator_add_le (hA : T.IsHypocoerciveCompensator U m A K k β γ lM)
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
  have hid := hA.re_inner_modifiedEntropyOperator_add_eq hskew 1 x hx hl
  rw [ContinuousLinearMap.re_inner_modifiedEntropyOperator_left,
    ContinuousLinearMap.re_inner_modifiedEntropyOperator_left] at hid
  set y := T x - T ⟨U.starProjection x, hx⟩
  set Px := U.starProjection (x : H)
  set a := m x
  set b := ‖Px‖ with hbdef
  -- the skew transport does not contribute to `re ⟪g, x⟫`
  have hTx : RCLike.re ⟪T x, (x : H)⟫_𝕜 = 0 := by
    have h := congrArg RCLike.re (hskew x x)
    rw [_root_.map_neg, inner_re_symm (x : H)] at h
    linarith
  have hgx : RCLike.re ⟪l - T x, (x : H)⟫_𝕜 = RCLike.re ⟪l, (x : H)⟫_𝕜 := by
    rw [inner_sub_left, AddMonoidHom.map_sub, hTx, sub_zero]
  have hxg : RCLike.re ⟪(x : H), l - T x⟫_𝕜 = RCLike.re ⟪l, (x : H)⟫_𝕜 := by
    rw [inner_re_symm]; exact hgx
  have hKx : K x = K Px := (hA.macro_apply_starProjection x).symm
  have h2 : ∀ v ∈ U, RCLike.re ⟪v, (x : H)⟫_𝕜 = RCLike.re ⟪v, Px⟫_𝕜 := fun v hv => by
    rw [U.inner_starProjection_eq_of_mem_left hv (x : H)]
  -- (H2): the macroscopic term
  have m2 : lM * b ^ 2 ≤ RCLike.re ⟪A (T ⟨Px, hx⟩), (x : H)⟫_𝕜 +
      RCLike.re ⟪K (T ⟨Px, hx⟩), (x : H)⟫_𝕜 + RCLike.re ⟪K x, T ⟨Px, hx⟩⟫_𝕜 := by
    rw [h2 _ (hA.mem _), h2 _ (hA.macro_mem _), hKx]
    exact hA.coercive ⟨Px, hx⟩ (U.starProjection_apply_mem _)
  -- (H4): the remainder pairs `A (l - y) - (K + K†) y ∈ U` with `P x`
  have m3 : RCLike.re ⟪A l, (x : H)⟫_𝕜 - RCLike.re ⟪A y, (x : H)⟫_𝕜 -
      RCLike.re ⟪K y, (x : H)⟫_𝕜 - RCLike.re ⟪K x, y⟫_𝕜 ≤ (C₁ * √d + CM * a) * b := by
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
    have hb : 0 ≤ b := norm_nonneg _
    have e1 := (RCLike.abs_re_le_norm ⟪A (l - y), Px⟫_𝕜).trans (norm_inner_le_norm _ _)
    have e2 := (RCLike.abs_re_le_norm ⟪(K + ContinuousLinearMap.adjoint K) y, Px⟫_𝕜).trans
      (norm_inner_le_norm _ _)
    rw [abs_le, ← hbdef] at e1 e2
    have e3 := mul_le_mul_of_nonneg_right haux hb
    nlinarith
  -- the transport bound on `T A x`
  have m4 : RCLike.re ⟪T ⟨A x, hA.mem_domain x⟩, (x : H)⟫_𝕜 ≤ β * a ^ 2 + γ * a * b :=
    hA.re_inner_apply_le x
  simp only [one_mul] at hid
  rw [hgx, hxg] at hid
  linarith

end LinearPMap.IsHypocoerciveCompensator

/-! ### The compensator inequality for a bounded compensator -/

namespace LinearPMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **The compensator inequality for a bounded compensator.** Let `G` be an operator, `P` the
orthogonal projection onto `U`, and `B = (1 - P) B P` (the off-diagonal transport), `N` with
`P G = N` (the macroscopic dynamics) and `A = P A P` (a Kawashima-type compensator) bounded
operators, with `‖B‖ ≤ b`, `‖N‖ ≤ ν`, `‖A‖ ≤ a`. Assume the auxiliary bound
`‖B† (G x) + B† (B x)‖ ≤ K₁ √D(x) + K₂ ‖x - P x‖` and the macroscopic coercivity
`λM ‖P f‖² + re (⟪A N P f, P f⟫ + ⟪A P f, N P f⟫) ≤ ‖B P f‖²`. Then the compensator `B† + A`
satisfies

  `re ⟪(B† + A) G x, x⟫ + re ⟪(B† + A) x, G x⟫ ≤
    -λM ‖P x‖² + b ν ‖x - P x‖² + (K₁ √D(x) + (K₂ + (b + 2a) ν) ‖x - P x‖) ‖P x‖`. -/
theorem re_inner_bounded_compensator_le (G : H →ₗ.[𝕜] H) (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] (B N A : H →L[𝕜] H) (D : H → ℝ) {lM K₁ K₂ b ν a : ℝ}
    (hB₁ : ∀ f, B (U.starProjection f) = B f) (hB₂ : ∀ f, U.starProjection (B f) = 0)
    (hA₁ : ∀ f, A (U.starProjection f) = A f) (hA₂ : ∀ f, U.starProjection (A f) = A f)
    (hmacro : ∀ x : G.domain, U.starProjection (G x) = N x)
    (haux : ∀ x : G.domain,
      ‖ContinuousLinearMap.adjoint B (G x) + ContinuousLinearMap.adjoint B (B x)‖ ≤
        K₁ * √(D x) + K₂ * ‖(x : H) - U.starProjection x‖)
    (hcoer : ∀ f, lM * ‖U.starProjection f‖ ^ 2 +
      RCLike.re (⟪A (N (U.starProjection f)), U.starProjection f⟫_𝕜 +
        ⟪A (U.starProjection f), N (U.starProjection f)⟫_𝕜) ≤ ‖B (U.starProjection f)‖ ^ 2)
    (hb : ‖B‖ ≤ b) (hν : ‖N‖ ≤ ν) (ha : ‖A‖ ≤ a) (x : G.domain) :
    RCLike.re ⟪ContinuousLinearMap.adjoint B (G x), (x : H)⟫_𝕜 + RCLike.re ⟪A (G x), (x : H)⟫_𝕜 +
        RCLike.re ⟪ContinuousLinearMap.adjoint B x, G x⟫_𝕜 + RCLike.re ⟪A x, G x⟫_𝕜 ≤
      -lM * ‖U.starProjection (x : H)‖ ^ 2 + b * ν * ‖(x : H) - U.starProjection x‖ ^ 2 +
        (K₁ * √(D x) + (K₂ + (b + 2 * a) * ν) * ‖(x : H) - U.starProjection x‖) *
          ‖U.starProjection (x : H)‖ := by
  set P := U.starProjection with hP
  set B' := ContinuousLinearMap.adjoint B
  set g := G x
  set f₀ : H := (x : H)
  set X := ‖P f₀‖
  set Y := ‖f₀ - P f₀‖
  set R := √(D x)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hν
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  have hU : ∀ u ∈ U, ∀ w : H, ⟪u, w⟫_𝕜 = ⟪u, P w⟫_𝕜 := fun u hu w =>
    (U.inner_starProjection_eq_of_mem_left hu w).symm
  have hn : ∀ z w : H, RCLike.re ⟪z, w⟫_𝕜 ≤ ‖z‖ * ‖w‖ := fun z w =>
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  -- structure of `B†`: values in `U`, and `B† P = 0`
  have hB'mem : ∀ g, B' g ∈ U := by
    intro g
    rw [← Submodule.starProjection_eq_self_iff (K := U)]
    refine ext_inner_left 𝕜 fun w => ?_
    rw [← Submodule.inner_starProjection_left_eq_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, hB₁]
  have hB'P : ∀ g, B' (P g) = 0 := by
    intro g
    refine ext_inner_left 𝕜 fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, ← hB₁ w,
      ← Submodule.inner_starProjection_left_eq_right, hB₂, inner_zero_left]
  have hAmem : ∀ g, A g ∈ U := fun g => by rw [← hA₂]; exact U.starProjection_apply_mem _
  have hnB' : ‖B'‖ ≤ b := by rw [LinearIsometryEquiv.norm_map]; exact hb
  have hBf : B f₀ = B (P f₀) := (hB₁ f₀).symm
  -- the term `re ⟪B† g, f⟫`
  have hT1 : RCLike.re ⟪B' g, f₀⟫_𝕜 ≤ -‖B (P f₀)‖ ^ 2 + (K₁ * R + K₂ * Y) * X := by
    set E := B' g + B' (B f₀)
    have hE : ‖E‖ ≤ K₁ * R + K₂ * Y := haux x
    have hg : B' g = E - B' (B f₀) := by simp [E]
    have h2 : ⟪B' (B f₀), P f₀⟫_𝕜 = ⟪B (P f₀), B (P f₀)⟫_𝕜 := by
      rw [ContinuousLinearMap.adjoint_inner_left, hBf]
    rw [hU _ (hB'mem g), hg, inner_sub_left, AddMonoidHom.map_sub, h2, inner_self_eq_norm_sq]
    have h3 : RCLike.re ⟪E, P f₀⟫_𝕜 ≤ (K₁ * R + K₂ * Y) * X :=
      (hn _ _).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
    linarith
  -- the term `re ⟪B† f, g⟫`
  have hT2 : RCLike.re ⟪B' f₀, g⟫_𝕜 ≤ b * ν * Y * (X + Y) := by
    have h2 : B' f₀ = B' (f₀ - P f₀) := by rw [_root_.map_sub, hB'P, sub_zero]
    rw [hU _ (hB'mem f₀), hmacro x, h2]
    refine (hn _ _).trans ?_
    have hn1 : ‖B' (f₀ - P f₀)‖ ≤ b * Y :=
      (B'.le_opNorm _).trans (mul_le_mul_of_nonneg_right hnB' (norm_nonneg _))
    have hn2 : ‖N f₀‖ ≤ ν * (X + Y) := by
      refine (N.le_opNorm _).trans (mul_le_mul hν ?_ (norm_nonneg _) hν0)
      calc ‖f₀‖ = ‖P f₀ + (f₀ - P f₀)‖ := by rw [add_sub_cancel]
        _ ≤ X + Y := norm_add_le _ _
    calc ‖B' (f₀ - P f₀)‖ * ‖N f₀‖ ≤ (b * Y) * (ν * (X + Y)) :=
          mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
      _ = b * ν * Y * (X + Y) := by ring
  -- the Kawashima-type terms
  have hT34 : RCLike.re ⟪A g, f₀⟫_𝕜 + RCLike.re ⟪A f₀, g⟫_𝕜 ≤
      ‖B (P f₀)‖ ^ 2 - lM * X ^ 2 + 2 * a * ν * X * Y := by
    have hAg : A g = A (N (P f₀)) + A (N (f₀ - P f₀)) := by
      rw [← hA₁ g, hmacro x, ← _root_.map_add, ← _root_.map_add, add_sub_cancel]
    have hAf : A f₀ = A (P f₀) := (hA₁ f₀).symm
    have h2 : ⟪A f₀, g⟫_𝕜 = ⟪A (P f₀), N (P f₀)⟫_𝕜 + ⟪A (P f₀), N (f₀ - P f₀)⟫_𝕜 := by
      rw [hU _ (hAmem f₀), hmacro x, hAf, ← inner_add_right, ← _root_.map_add, add_sub_cancel]
    rw [hU _ (hAmem g), hAg, inner_add_left, h2, AddMonoidHom.map_add, AddMonoidHom.map_add]
    have hc := hcoer f₀
    have hNy : ‖N (f₀ - P f₀)‖ ≤ ν * Y :=
      (N.le_opNorm _).trans (mul_le_mul_of_nonneg_right hν (norm_nonneg _))
    have hA1 : ‖A (N (f₀ - P f₀))‖ ≤ a * (ν * Y) :=
      (A.le_opNorm _).trans (mul_le_mul ha hNy (norm_nonneg _) ha0)
    have hA2 : ‖A (P f₀)‖ ≤ a * X :=
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    have e1 := hn (A (N (f₀ - P f₀))) (P f₀)
    have e2 := hn (A (P f₀)) (N (f₀ - P f₀))
    have e3 : ‖A (N (f₀ - P f₀))‖ * ‖P f₀‖ ≤ a * (ν * Y) * X :=
      mul_le_mul_of_nonneg_right hA1 (norm_nonneg _)
    have e4 : ‖A (P f₀)‖ * ‖N (f₀ - P f₀)‖ ≤ a * X * (ν * Y) :=
      mul_le_mul hA2 hNy (norm_nonneg _) (by positivity)
    rw [AddMonoidHom.map_add] at hc
    linarith
  linear_combination hT1 + hT2 + hT34

end LinearPMap

/-! ### Decay -/

namespace C0Semigroup

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]

/-- **Hypocoercive decay from the generator.** Let `S` be a `C₀`-semigroup with generator `G`,
`C` a core of `G`, `P` the orthogonal projection onto `U`, `m` a seminorm with
`‖f - P f‖ ≤ m(f)`, and `A`, `K` bounded operators with `|re ⟪(A + K) f, f⟫| ≤ k ‖f‖²`. Assume,
for `x ∈ C`, the dissipation `re ⟪G x, x⟫ ≤ -D(x)`, `λm m(x)² ≤ D(x)`, and the compensator
inequality

  `re ⟪(A + K) G x, x⟫ + re ⟪(A + K) x, G x⟫ ≤
    -λM ‖P x‖² + β m(x)² + (C₁ √D(x) + C₂ m(x)) ‖P x‖`.

Then for `ε ≥ 0` with `2 ε k < 1`, `δ, δ₁ > 0` with `ε C₁ ≤ 2 δ₁`, and
`0 ≤ κ ≤ min (λm (1 - ε C₁/(2δ₁)) - ε (β + C₂/(2δ))) (ε (λM - C₂ δ/2 - C₁ δ₁/2))`,

  `‖S t f‖ ≤ √((1 + 2εk)/(1 - 2εk)) e^{-κ t/(1 + 2εk)} ‖f‖`. -/
theorem norm_apply_le_of_generator_compensator (S : C0Semigroup 𝕜 H) {C : Submodule 𝕜 H}
    (hC : S.generator.HasCore C) (U : Submodule 𝕜 H) [U.HasOrthogonalProjection]
    (m : Seminorm 𝕜 H) (A K : H →L[𝕜] H) (D : H → ℝ) {k lm lM β C₁ C₂ ε δ δ₁ κ : ℝ}
    (hm : ∀ f, ‖f - U.starProjection f‖ ≤ m f)
    (hk : ∀ f, |RCLike.re ⟪A f, f⟫_𝕜 + RCLike.re ⟪K f, f⟫_𝕜| ≤ k * ‖f‖ ^ 2)
    (hdiss : ∀ x : S.generator.domain, (x : H) ∈ C →
      RCLike.re ⟪S.generator x, (x : H)⟫_𝕜 ≤ -D x)
    (hmicro : ∀ x : S.generator.domain, (x : H) ∈ C → lm * m x ^ 2 ≤ D x)
    (hcomp : ∀ x : S.generator.domain, (x : H) ∈ C →
      RCLike.re ⟪A (S.generator x), (x : H)⟫_𝕜 + RCLike.re ⟪K (S.generator x), (x : H)⟫_𝕜 +
          RCLike.re ⟪A x, S.generator x⟫_𝕜 + RCLike.re ⟪K x, S.generator x⟫_𝕜 ≤
        -lM * ‖U.starProjection (x : H)‖ ^ 2 + β * m x ^ 2 +
          (C₁ * √(D x) + C₂ * m x) * ‖U.starProjection (x : H)‖)
    (hk0 : 0 ≤ k) (hlm : 0 ≤ lm) (hε : 0 ≤ ε) (hεk : 2 * ε * k < 1) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hεC₁ : ε * C₁ ≤ 2 * δ₁) (hκ : 0 ≤ κ)
    (hκ₁ : κ ≤ lm * (1 - ε * C₁ / (2 * δ₁)) - ε * (β + C₂ / (2 * δ)))
    (hκ₂ : κ ≤ ε * (lM - C₂ * δ / 2 - C₁ * δ₁ / 2)) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    ‖S t f‖ ≤ √((1 + 2 * ε * k) / (1 - 2 * ε * k)) * Real.exp (-(κ / (1 + 2 * ε * k)) * t) *
      ‖f‖ := by
  set Q := A.modifiedEntropyOperator K ε
  have hlo : ∀ f, (1 - 2 * ε * k) / 2 * ‖f‖ ^ 2 ≤ RCLike.re ⟪Q f, f⟫_𝕜 := fun f => by
    rw [ContinuousLinearMap.re_inner_modifiedEntropyOperator]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hk f)) hε]
  have hhi : ∀ f, RCLike.re ⟪Q f, f⟫_𝕜 ≤ (1 + 2 * ε * k) / 2 * ‖f‖ ^ 2 := fun f => by
    rw [ContinuousLinearMap.re_inner_modifiedEntropyOperator]
    nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hk f)) hε]
  -- the dissipation inequality on the core
  have hcore : ∀ x : S.generator.domain, (x : H) ∈ C →
      RCLike.re ⟪Q (S.generator x), (x : H)⟫_𝕜 + RCLike.re ⟪Q x, S.generator x⟫_𝕜 ≤
        -κ * ‖(x : H)‖ ^ 2 := by
    intro x hx
    set g := S.generator x
    set a := m x
    set b := ‖U.starProjection (x : H)‖
    set R := √(D x)
    have ha : 0 ≤ a := apply_nonneg m _
    have hb : 0 ≤ b := norm_nonneg _
    have hD0 : 0 ≤ D x := (mul_nonneg hlm (sq_nonneg a)).trans (hmicro x hx)
    have hR2 : R ^ 2 = D x := Real.sq_sqrt hD0
    have hLHS : RCLike.re ⟪Q g, (x : H)⟫_𝕜 + RCLike.re ⟪Q x, g⟫_𝕜 =
        RCLike.re ⟪g, (x : H)⟫_𝕜 + ε * (RCLike.re ⟪A g, (x : H)⟫_𝕜 +
          RCLike.re ⟪K g, (x : H)⟫_𝕜 + RCLike.re ⟪A x, g⟫_𝕜 + RCLike.re ⟪K x, g⟫_𝕜) := by
      rw [ContinuousLinearMap.re_inner_modifiedEntropyOperator_left,
        ContinuousLinearMap.re_inner_modifiedEntropyOperator_left, inner_re_symm (x : H) g]
      ring
    have hsplit : ∀ {z e : ℝ}, 0 < e → z * b ≤ z ^ 2 / (2 * e) + e * b ^ 2 / 2 :=
      fun {z e} he => by
        have h : 2 * e * (z * b) ≤ z ^ 2 + e ^ 2 * b ^ 2 := by nlinarith [sq_nonneg (z - e * b)]
        rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
        nlinarith
    have hab := hsplit (z := a) hδ
    have hRb := hsplit (z := R) hδ₁
    rw [hR2] at hRb
    have hθ : 0 ≤ 1 - ε * C₁ / (2 * δ₁) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact hεC₁
    have t1 := hdiss x hx
    have t2 := mul_le_mul_of_nonneg_left (hcomp x hx) hε
    have t5 := mul_le_mul_of_nonneg_left hab (mul_nonneg hε hC₂)
    have t6 := mul_le_mul_of_nonneg_left hRb (mul_nonneg hε hC₁)
    have t7 := mul_le_mul_of_nonneg_left (hmicro x hx) hθ
    have hbound : RCLike.re ⟪g, (x : H)⟫_𝕜 + ε * (RCLike.re ⟪A g, (x : H)⟫_𝕜 +
          RCLike.re ⟪K g, (x : H)⟫_𝕜 + RCLike.re ⟪A x, g⟫_𝕜 + RCLike.re ⟪K x, g⟫_𝕜) ≤
        -((lm * (1 - ε * C₁ / (2 * δ₁)) - ε * (β + C₂ / (2 * δ))) * a ^ 2 +
          ε * (lM - C₂ * δ / 2 - C₁ * δ₁ / 2) * b ^ 2) := by
      linear_combination t1 + t2 + t5 + t6 + t7
    have hpy : ‖(x : H)‖ ^ 2 = b ^ 2 + ‖(x : H) - U.starProjection x‖ ^ 2 := by
      have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (x : H) U
      rwa [Submodule.starProjection_orthogonal_val] at h
    have hma : ‖(x : H) - U.starProjection x‖ ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hm x) 2
    rw [hLHS]
    nlinarith [mul_le_mul_of_nonneg_right hκ₁ (sq_nonneg a),
      mul_le_mul_of_nonneg_right hκ₂ (sq_nonneg b), mul_le_mul_of_nonneg_left hma hκ]
  have h1 : 0 < (1 - 2 * ε * k) / 2 := by linarith
  have h2 : (1 - 2 * ε * k) / 2 ≤ (1 + 2 * ε * k) / 2 := by nlinarith [mul_nonneg hε hk0]
  have h := S.norm_apply_le_of_lyapunov_of_hasCore Q hC h1 h2 hκ hlo hhi hcore ht f
  have e1 : (1 + 2 * ε * k) / 2 / ((1 - 2 * ε * k) / 2) = (1 + 2 * ε * k) / (1 - 2 * ε * k) := by
    field_simp
  have e2 : κ / (2 * ((1 + 2 * ε * k) / 2)) = κ / (1 + 2 * ε * k) := by ring
  rwa [e1, e2] at h

/-- **The core setting gives the compensator inequality.** Under the hypotheses of
`norm_apply_le_of_hypocoercive_compensator` (the generator is `L - T` on a core `C`,
`(A, K)` an abstract hypocoercive compensator, (H4) with `D`), every `x ∈ C` satisfies the
compensator inequality of `norm_apply_le_of_generator_compensator`, with `m = ‖· - P ·‖` and
`C₂ = C_M + γ`. So the core theorem is a case of the generator form. -/
theorem re_inner_generator_compensator_le_of_hasCore (S : C0Semigroup 𝕜 H) {C : Submodule 𝕜 H}
    {L T : H →ₗ.[𝕜] H} {U : Submodule 𝕜 H} [U.HasOrthogonalProjection] {A K : H →L[𝕜] H}
    {k β γ lM : ℝ} (hA : T.IsHypocoerciveCompensator U U.orthogonalSeminorm A K k β γ lM)
    (hskew : ∀ u v : T.domain, ⟪T u, (v : H)⟫_𝕜 = -⟪(u : H), T v⟫_𝕜)
    (hCL : C ≤ L.domain) (hCT : C ≤ T.domain) (hCP : ∀ x ∈ C, U.starProjection x ∈ T.domain)
    (hgen : ∀ (x : S.generator.domain) (hL : (x : H) ∈ L.domain) (hT : (x : H) ∈ T.domain),
      (x : H) ∈ C → S.generator x = L ⟨x, hL⟩ - T ⟨x, hT⟩)
    (hPL : ∀ x : L.domain, U.starProjection (L x) = 0) (D : H → ℝ) {C₁ CM : ℝ}
    (haux : ∀ (x : L.domain) (hT : (x : H) ∈ T.domain)
      (hP : U.starProjection x ∈ T.domain),
      ‖A (L x - (T ⟨x, hT⟩ - T ⟨U.starProjection x, hP⟩))‖ +
        ‖(K + ContinuousLinearMap.adjoint K) (T ⟨x, hT⟩ - T ⟨U.starProjection x, hP⟩)‖ ≤
          C₁ * √(D x) + CM * ‖(x : H) - U.starProjection x‖)
    (x : S.generator.domain) (hx : (x : H) ∈ C) :
    RCLike.re ⟪A (S.generator x), (x : H)⟫_𝕜 + RCLike.re ⟪K (S.generator x), (x : H)⟫_𝕜 +
        RCLike.re ⟪A x, S.generator x⟫_𝕜 + RCLike.re ⟪K x, S.generator x⟫_𝕜 ≤
      -lM * ‖U.starProjection (x : H)‖ ^ 2 + β * U.orthogonalSeminorm x ^ 2 +
        (C₁ * √(D x) + (CM + γ) * U.orthogonalSeminorm x) * ‖U.starProjection (x : H)‖ := by
  have hxL := hCL hx
  have hxT := hCT hx
  have hxP := hCP x hx
  rw [hgen x hxL hxT hx]
  exact hA.re_inner_compensator_add_le hskew ⟨x, hxT⟩ hxP (hPL ⟨x, hxL⟩)
    (by rw [Submodule.orthogonalSeminorm_apply]; exact haux ⟨x, hxL⟩ hxT hxP)

/-- **Hypocoercive decay with a bounded compensator.** The instance of
`norm_apply_le_of_generator_compensator` with the compensator `B† + A` of
`LinearPMap.re_inner_bounded_compensator_le` (off-diagonal transport `B = (1 - P) B P`,
macroscopic dynamics `P G = N`, Kawashima-type `A = P A P`), the seminorm `‖f - P f‖`, the core
`D(G)`, and the constants `k = b + a`, `β = b ν`, `C₁ = K₁`, `C₂ = K₂ + (b + 2a) ν`. -/
theorem norm_apply_le_of_bounded_compensator (S : C0Semigroup 𝕜 H) (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] (B N A : H →L[𝕜] H) (D : H → ℝ)
    {lm lM K₁ K₂ b ν a ε δ δ₁ κ : ℝ}
    (hB₁ : ∀ f, B (U.starProjection f) = B f) (hB₂ : ∀ f, U.starProjection (B f) = 0)
    (hA₁ : ∀ f, A (U.starProjection f) = A f) (hA₂ : ∀ f, U.starProjection (A f) = A f)
    (hdiss : ∀ x : S.generator.domain, RCLike.re ⟪S.generator x, (x : H)⟫_𝕜 ≤ -D x)
    (hmicro : ∀ x : S.generator.domain, lm * ‖(x : H) - U.starProjection x‖ ^ 2 ≤ D x)
    (hmacro : ∀ x : S.generator.domain, U.starProjection (S.generator x) = N x)
    (haux : ∀ x : S.generator.domain,
      ‖ContinuousLinearMap.adjoint B (S.generator x) + ContinuousLinearMap.adjoint B (B x)‖ ≤
        K₁ * √(D x) + K₂ * ‖(x : H) - U.starProjection x‖)
    (hcoer : ∀ f, lM * ‖U.starProjection f‖ ^ 2 +
      RCLike.re (⟪A (N (U.starProjection f)), U.starProjection f⟫_𝕜 +
        ⟪A (U.starProjection f), N (U.starProjection f)⟫_𝕜) ≤ ‖B (U.starProjection f)‖ ^ 2)
    (hb : ‖B‖ ≤ b) (hν : ‖N‖ ≤ ν) (ha : ‖A‖ ≤ a) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hlm : 0 ≤ lm) (hε : 0 ≤ ε) (hεk : 2 * ε * (b + a) < 1) (hδ : 0 < δ) (hδ₁ : 0 < δ₁)
    (hεC₁ : ε * K₁ ≤ 2 * δ₁) (hκ : 0 ≤ κ)
    (hκ₁ : κ ≤ lm * (1 - ε * K₁ / (2 * δ₁)) -
      ε * (b * ν + (K₂ + (b + 2 * a) * ν) / (2 * δ)))
    (hκ₂ : κ ≤ ε * (lM - (K₂ + (b + 2 * a) * ν) * δ / 2 - K₁ * δ₁ / 2)) {t : ℝ} (ht : 0 ≤ t)
    (f : H) :
    ‖S t f‖ ≤ √((1 + 2 * ε * (b + a)) / (1 - 2 * ε * (b + a))) *
      Real.exp (-(κ / (1 + 2 * ε * (b + a))) * t) * ‖f‖ := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hν
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  set B' := ContinuousLinearMap.adjoint B
  have hnB' : ‖B'‖ ≤ b := by rw [LinearIsometryEquiv.norm_map]; exact hb
  have hk : ∀ g, |RCLike.re ⟪B' g, g⟫_𝕜 + RCLike.re ⟪A g, g⟫_𝕜| ≤ (b + a) * ‖g‖ ^ 2 := by
    intro g
    rw [← AddMonoidHom.map_add, ← inner_add_left]
    refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have : ‖B' g + A g‖ ≤ (b + a) * ‖g‖ :=
      (norm_add_le _ _).trans (by
        rw [add_mul]
        exact add_le_add ((B'.le_opNorm g).trans (mul_le_mul_of_nonneg_right hnB' (norm_nonneg _)))
          ((A.le_opNorm g).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))))
    calc ‖B' g + A g‖ * ‖g‖ ≤ (b + a) * ‖g‖ * ‖g‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = (b + a) * ‖g‖ ^ 2 := by ring
  refine S.norm_apply_le_of_generator_compensator S.generator_hasCore_domain U
    U.orthogonalSeminorm B' A D (fun g => by rw [Submodule.orthogonalSeminorm_apply]) hk
    (fun x _ => hdiss x) (fun x _ => by rw [Submodule.orthogonalSeminorm_apply]; exact hmicro x)
    (fun x _ => by
      rw [Submodule.orthogonalSeminorm_apply]
      exact LinearPMap.re_inner_bounded_compensator_le S.generator U B N A D hB₁ hB₂ hA₁ hA₂
        hmacro haux hcoer hb hν ha x)
    (by positivity) hlm hε hεk hK₁ (by positivity) hδ hδ₁ hεC₁ hκ hκ₁ hκ₂ ht f

end C0Semigroup
