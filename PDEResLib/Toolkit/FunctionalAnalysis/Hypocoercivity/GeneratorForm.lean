import PDEResLib.Toolkit.FunctionalAnalysis.Hypocoercivity.Semigroup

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
* `C0Semigroup.re_inner_generator_compensator_le_of_hasCore`: an abstract hypocoercive compensator
  for `L - T` on a core satisfies the compensator inequality, with `C₂ = C_M + γ`
  (`LinearPMap.IsHypocoerciveCompensator.re_inner_compensator_add_le`), so
  `C0Semigroup.norm_apply_le_of_hypocoercive_compensator` is a case of the generator form;
* `LinearPMap.re_inner_bounded_compensator_le`: the bounded compensator `B† + A` satisfies it,
  with `β = b ν` and `C₂ = K₂ + (b + 2a) ν`;
* `C0Semigroup.norm_apply_le_of_bounded_compensator`: decay in the bounded setting.

## Implementation notes

The microscopic seminorm `m` may be any seminorm with `‖f - P f‖ ≤ m(f)`, so that the dissipated
quantity `m(f)² + ‖P f‖²` controls `‖f‖²`. The compensator inequality is the only place where the
transport enters; the time derivative of the modified entropy is
`re ⟪G f, f⟫ + ε (re ⟪(A + K) G f, f⟫ + re ⟪(A + K) f, G f⟫)`, and the rest of the proof is
Young's inequality (`add_mul_le_of_dissipation_of_compensator`) and the decay lemma
`C0Semigroup.norm_apply_le_of_modifiedEntropyOperator`.

## References

* [DMS15] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations
  conserving mass*, Trans. Amer. Math. Soc. 367 (2015) 3807–3828.
* S. Kawashima, *The Boltzmann equation and thirteen moments*, Japan J. Appl. Math. 7 (1990)
  301–320.
-/

open Set
open scoped InnerProductSpace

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
  set u := P (x : H)
  set z := (x : H) - u
  have hx : (x : H) = u + z := (add_sub_cancel _ _).symm
  have hU {v : H} (hv : v ∈ U) (w : H) : RCLike.re ⟪v, w⟫_𝕜 = RCLike.re ⟪v, P w⟫_𝕜 := by
    rw [U.inner_starProjection_eq_of_mem_left hv]
  have hAmem (g : H) : A g ∈ U := hA₂ g ▸ U.starProjection_apply_mem _
  -- `B†` takes values in `U` and `B† P = 0`
  have hB'mem (g : H) : B' g ∈ U := by
    refine Submodule.starProjection_eq_self_iff.1 (ext_inner_left 𝕜 fun w ↦ ?_)
    rw [← Submodule.inner_starProjection_left_eq_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, hB₁]
  have hB'x : B' x = B' z := by
    refine ext_inner_left 𝕜 fun w ↦ ?_
    rw [_root_.map_sub, inner_sub_right, ContinuousLinearMap.adjoint_inner_right _ _ u, ← hB₁ w,
      ← Submodule.inner_starProjection_left_eq_right, hB₂, inner_zero_left, sub_zero]
  -- split `x = P x + z` in the four terms
  have e₁ : RCLike.re ⟪B' (G x), (x : H)⟫_𝕜 =
      RCLike.re ⟪B' (G x) + B' (B x), u⟫_𝕜 - ‖B u‖ ^ 2 := by
    rw [hU (hB'mem _), inner_add_left, ContinuousLinearMap.adjoint_inner_left B u (B x), ← hB₁ x,
      AddMonoidHom.map_add, inner_self_eq_norm_sq, add_sub_cancel_right]
  have e₂ : RCLike.re ⟪B' x, G x⟫_𝕜 = RCLike.re ⟪B' z, N x⟫_𝕜 := by
    rw [hU (hB'mem _), hmacro, hB'x]
  have hN : N x = N u + N z := by rw [← _root_.map_add, ← hx]
  have e₃ : RCLike.re ⟪A (G x), (x : H)⟫_𝕜 =
      RCLike.re ⟪A (N u), u⟫_𝕜 + RCLike.re ⟪A (N z), u⟫_𝕜 := by
    rw [hU (hAmem _), ← hA₁ (G x), hmacro, hN, _root_.map_add, inner_add_left,
      AddMonoidHom.map_add]
  have e₄ : RCLike.re ⟪A x, G x⟫_𝕜 = RCLike.re ⟪A u, N u⟫_𝕜 + RCLike.re ⟪A u, N z⟫_𝕜 := by
    rw [hU (hAmem _), hmacro, hN, inner_add_right, AddMonoidHom.map_add, hA₁]
  -- Cauchy–Schwarz for the remaining terms
  have hcs {v w : H} {r s : ℝ} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ s) : RCLike.re ⟪v, w⟫_𝕜 ≤ r * s :=
    (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul hv hw (norm_nonneg _) ((norm_nonneg _).trans hv)))
  have hNz := N.le_of_opNorm_le hν z
  have b₁ := hcs (haux x) (le_refl ‖u‖)
  have b₂ := hcs (B'.le_of_opNorm_le ((LinearIsometryEquiv.norm_map _ B).trans_le hb) z)
    (N.le_of_opNorm_le_of_le hν (hx ▸ norm_add_le u z))
  have b₃ := hcs (A.le_of_opNorm_le_of_le ha hNz) (le_refl ‖u‖)
  have b₄ := hcs (A.le_of_opNorm_le ha u) hNz
  have hc := hcoer x
  rw [AddMonoidHom.map_add] at hc
  rw [e₁, e₂, e₃, e₄]
  linear_combination b₁ + b₂ + b₃ + b₄ + hc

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
  refine S.norm_apply_le_of_modifiedEntropyOperator hC U m A K hm hk hk0 hε hεk hκ hκ₁ hκ₂
    (fun x hx ↦ ?_) ht f
  rw [ContinuousLinearMap.re_inner_modifiedEntropyOperator_add]
  exact add_mul_le_of_dissipation_of_compensator hlm hε hC₁ hC₂ hδ hδ₁ hεC₁ (hdiss x hx)
    (hmicro x hx) (hcomp x hx)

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
  have hk (g : H) : |RCLike.re ⟪B' g, g⟫_𝕜 + RCLike.re ⟪A g, g⟫_𝕜| ≤ (b + a) * ‖g‖ ^ 2 := by
    rw [← AddMonoidHom.map_add, ← inner_add_left, pow_two, ← mul_assoc]
    exact (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((B' + A).le_of_opNorm_le ((norm_add_le _ _).trans
        (add_le_add ((LinearIsometryEquiv.norm_map _ B).trans_le hb) ha)) g) (norm_nonneg _)))
  refine S.norm_apply_le_of_generator_compensator S.generator_hasCore_domain U
    U.orthogonalSeminorm B' A D (fun g ↦ by rw [Submodule.orthogonalSeminorm_apply]) hk
    (fun x _ ↦ hdiss x) (fun x _ ↦ by rw [Submodule.orthogonalSeminorm_apply]; exact hmicro x)
    (fun x _ ↦ by
      rw [Submodule.orthogonalSeminorm_apply]
      exact LinearPMap.re_inner_bounded_compensator_le S.generator U B N A D hB₁ hB₂ hA₁ hA₂
        hmacro haux hcoer hb hν ha x)
    (by positivity) hlm hε hεk hK₁ (by positivity) hδ hδ₁ hεC₁ hκ hκ₁ hκ₂ ht f

end C0Semigroup
