# [11] Theorem 1.2 without §5: a splitting proof based on the DMS decay

Status: proof sketch for formalization (coordinator, 2026-12-02). It replaces [11] §5 (Thms 5.1–5.8,
App. B.4) **and** the semigroup part of Thm 6.1 (step 2, (6.11)–(6.12), the norm |||·||| of (1.7)).
Everything else in [11] §§2–3, 6 step 1, 7 is used as in the paper.

## 0. Why not "Thm 5.8 from Thm 4.3 by duality" (correction)

An earlier note suggested deriving Thm 5.8's bound (i) `∫₀^{T₀}‖S_L(τ)Q‖² ≤ C‖Q‖²_{H^{−s}}` from the H^s
gain of B (Thm 4.3) by duality. That is not valid: the duality step needs maximal L² regularity for the
form, and the transport `v·∇ₓ` is not bounded on the energy space `V = H^s_{γ/2}` (it grows like ⟨v⟩ and
`γ/2 < 1`). Smoothing H^{−s} data through the semigroup is exactly what §5's time-dependent multiplier
does. The route below never puts H^{−s} data into a semigroup.

## 1. Setting and notation ([11] §1)

- `F = µ + f`, `∂ₜf + v·∇ₓf = Lf + Q(f, f)`, `L = Q(µ, ·) + Q(·, µ)`, `𝓛 = L − v·∇ₓ`.
- `W = ⟨v⟩^{m₀}`, `m₀ > max{4s, 1}`; `‖f‖²_{Y_l} = Σ_{|α|≤2} ‖W^{l−|α|}∂ₓ^α f‖²_{L²_{x,v}}`.
- Dissipation `D_l(f) = Σ_{|α|≤2} ‖W^{l−|α|}∂ₓ^α f‖²_{L²_x H^s_{γ/2}}` (the integrand of (1.9)).
  Since `γ > 0`, `‖f‖²_{Y_l} ≤ D_l(f)`.
- Gaussian space with two x-derivatives: `‖h‖²_G = Σ_{|α|≤2} ‖µ^{−1/2}∂ₓ^α h‖²_{L²_{x,v}}`, and its
  dissipation `D_G(h) = Σ_{|α|≤2} ‖µ^{−1/2}∂ₓ^α h‖²_{L²_x H^s_{γ/2}}`. For `l` fixed, `‖h‖_{Y_l} ≲ ‖h‖_G`
  and `D_l(h) ≲ D_G(h)`.
- Conservation: (1.7) `∫∫ f (1, v, |v|²) = 0`; it holds for all `t` if it holds at `t = 0`. With the
  projection `P` of `Spectral/WeightedMacroProjection` (`P f = Σᵢ (∫∫ pᵢ f) pᵢ µ`, bounded on `Y_l` for
  `m₀ (l − 2) > 7/2`), (1.7) says `P f = 0`.
- Velocity cutoff `χ_R(v) = 1_{|v| ≤ R}` (or a smooth version), `M > 0` large.

## 2. The splitting

Given the solution `f` on `[0, T]` (local existence, Thm 7.1), let `f₁` solve the **linear** problem

    ∂ₜf₁ + v·∇ₓf₁ = L f₁ − M χ_R f₁ + Q(f, f),        f₁(0) = f_in,                     (S1)

and set `f₂ = f − f₁`. Then

    ∂ₜf₂ + v·∇ₓf₂ = L f₂ + M χ_R f₁,                   f₂(0) = 0.                         (S2)

Equivalently `f₂(t) = ∫₀ᵗ S_G(t − τ) M χ_R f₁(τ) dτ`, with `S_G` the semigroup of `𝓛` on the Gaussian
space (DMS). `M χ_R f₁` lies in the Gaussian space because `χ_R` has compact support:
`‖M χ_R g‖_G ≤ M e^{R²/4}(2π)^{3/4} ‖g‖_{L²(dv; H²_x)}`. Uniqueness for (S1) in `Y_l` (energy estimate
below, linear) shows the two definitions of `f₂` agree.

Triangular structure: (S1) depends on `f₂` only through the quadratic term `Q(f, f) = Q(f, f₁) + Q(f, f₂)`
(small); (S2) depends on `f₁` linearly (not small) but lives in the Gaussian space, where DMS gives decay.

## 3. Estimate for f₁ in Y_l (the paper's Thm 6.1 step 1, with one extra term)

Write the right side of (S1) as `Q(µ + f, f₁) + Q(f₁, µ) − M χ_R f₁ + Q(f, f₂)`. Apply `∂ₓ^α`, test
with `W^{2(l−|α|)} ∂ₓ^α f₁`, sum over `|α| ≤ 2`, exactly as in (6.2)–(6.10):

- `Q(µ + f, ∂^α f₁)`: Prop 3.2 with `F = µ + f`, `g = f` (smallness `‖f‖_{Y_l} ≤ ε₀` gives
  `sup_x ‖f‖_{L¹_{3+γ+2s}} ≤ δ`), giving `−(γ₀/4)‖W^{l−|α|}∂^α f₁‖²_{L²_{γ/2}} − c D` plus
  `C_l ‖∂^α f₁‖²_{L²(W^{l−|α|})}` plus the partner term (bounded by `C‖f‖_{Y_l} D_l(f₁)`).
- x-commutators `∂^α Q(µ + f, f₁) − Q(µ + f, ∂^α f₁)`: Prop 3.4, bounded by
  `C ‖f‖_{Y_l} (D_l(f₁) + D_l(f))^{1/2} D_l(f₁)^{1/2}`, and `D_l(f) ≤ 2D_l(f₁) + 2C D_G(f₂)`.
- `Q(∂^α f₁, µ)`: the paper's bound for `Q(·, µ)` (used in (6.10)), giving `C_l ‖∂^α f₁‖²_{L²(W^{l−|α|})}`.
- `Q(f, f₂)` term: Prop 2.2 with `σ = 0` (revised range R1) puts the weight loss `2s` on `f₂`, whose
  Gaussian weight absorbs it: `|⟨∂^α Q(f, f₂), W^{2(l−|α|)}∂^α f₁⟩| ≤ C ‖f‖_{Y_l} D_G(f₂)^{1/2} D_l(f₁)^{1/2}`
  (sum over the Leibniz terms; `H²_x ⊂ L^∞_x` for the lower-order factor, `Spaces/TorusEmbedding`).
  **Correction (2026-12-03, found during formalization):** at the top derivative the first slot
  `∂^α f` has only weight `w` in the energy, while Prop 2.2 with `σ = 0` asks for `w + γ/2 + 2s`
  there. Use the mixed (Prop 3.3-type) form instead: the collision moves weight to the first slot
  only through the partner term, giving
  `≤ C (‖f‖_low D_G(f₂)^{1/2} + ‖f₂‖_{G,low} D_l(f)^{1/2}) D_l(f₁)^{1/2}`
  (`Existence/IterationPhaseCollision.exists_iteration_phase_mixed_collision_bound`). The second
  term needs `sup_t ‖f₂(t)‖_G` small, which holds in the bootstrap since `‖f₂‖_G ≤ C‖f₁‖_{Y_l}`;
  (E1) and the closing argument are otherwise unchanged (the extra term is cubic in `X^{1/2}`).
- `−M χ_R` term: `−M ‖χ_R^{1/2} W^{l−|α|}∂^α f₁‖²`.

**Absorbing the growth term.** All growth terms are `C_l ‖W^{l−|α|}∂^α f₁‖²_{L²}`. On `{|v| > R}`,
`⟨v⟩^γ ≥ 8 C_l / γ₀` for `R` large (needs `γ > 0`), so the `γ₀` term absorbs them; on `{|v| ≤ R}` take
`M ≥ 2 C_l W(R)^{2l}`. Result, for `‖f‖_{Y_l} ≤ ε₀`:

    ½ d/dt ‖f₁‖²_{Y_l} + c₁ D_l(f₁) ≤ C ‖f‖_{Y_l} (D_l(f₁) + D_G(f₂)).                     (E1)

## 4. Estimates for f₂ in the Gaussian space

(a) **Decay (DMS).** Let `p` be the Gaussian macroscopic projection (`Spectral/PhaseMacroProjection`,
x-constant, orthonormal). DMS (`Spectral/DMS/GaussianDecay.exists_phaseSemigroup_decay`, mode-wise, hence
also with the `⟨n⟩⁴` weights of `H²_x`) gives `‖(1 − p) S_G(t)h‖_G ≤ 2e^{−κt}‖h‖_G`. Conservation:
`P f = 0`, so `p f₂ = P f₂ = −P f₁` (`P ∘ i = i ∘ p`, S4c). Hence, for `0 ≤ λ < κ`,

    e^{λt}‖f₂(t)‖_G ≤ C_M ∫₀ᵗ e^{−(κ−λ)(t−τ)} e^{λτ}‖f₁(τ)‖_{Y_l} dτ + C e^{λt}‖f₁(t)‖_{Y_l},

so by Young's inequality in time:
`sup_{[0,T]} e^{λt}‖f₂‖_G ≤ C sup_{[0,T]} e^{λt}‖f₁‖_{Y_l}` and
`∫₀ᵀ e^{2λt}‖f₂‖²_G ≤ C ∫₀ᵀ e^{2λt}‖f₁‖²_{Y_l}`.

(b) **H^s dissipation.** Energy identity for (S2) in the Gaussian space (transport is skew):
`½ d/dt ‖f₂‖²_G = −Σ_α 𝒟(∂^α f₂) + ⟨M χ_R f₁, f₂⟩_G`, with `𝒟` the Dirichlet form. By B3
(`TripleNormCoercivity`, lower bound of (2.2)), `𝒟(h) ≥ c ‖(I − P_v)h‖²_{H^s_{γ/2}}` on the microscopic
part (`P_v` = velocity macroscopic projection at each x); the macroscopic part is a Gaussian times a
quadratic polynomial, so its H^s norm is `≤ C` times its L² norm. Hence

    ∫₀ᵀ e^{2λt} D_G(f₂) ≤ C ∫₀ᵀ e^{2λt} (‖f₂‖²_G + ‖f₁‖²_{Y_l}) ≤ C ∫₀ᵀ e^{2λt} D_l(f₁).            (E2)

(The B3 H^s lower bound is proved on Schwartz functions; extend it to the form domain by lower
semicontinuity of the weighted H^s norm, as done for Thm 4.1 in `Dissipation.lean`.)

## 5. Closing the estimate; global existence and decay

Multiply (E1) by `e^{2λt}` with `λ ≤ c₁/4` (so that `λ‖f₁‖²_{Y_l} ≤ (c₁/4) D_l(f₁)`), integrate, and use
(E2) and 4(a):

    X(T) := sup_{[0,T]} e^{2λt}‖f₁‖²_{Y_l} + ∫₀ᵀ e^{2λt} D_l(f₁)  ≤  ‖f_in‖²_{Y_l} + C X(T)^{3/2},

since `‖f‖_{Y_l} ≤ ‖f₁‖_{Y_l} + C‖f₂‖_G ≤ C X^{1/2}`. A continuity argument gives `X(T) ≤ 2‖f_in‖²_{Y_l}`
for all `T` once `‖f_in‖_{Y_l} ≤ ε₀`. Then
`‖f(t)‖_{Y_l} ≤ ‖f₁(t)‖_{Y_l} + C‖f₂(t)‖_G ≤ C e^{−λt}‖f_in‖_{Y_l}`, and `∫₀^∞ D_l(f) < ∞`. With
local existence and uniqueness (Thm 7.1) and non-negativity (§7), the continuation argument gives
Thm 1.2 with rate `λ = min(κ, c₁/4)/2` (any rate below `min(κ, c₁/4)`).

## 6. Ingredients and where they come from

| Ingredient | Source | Status |
|---|---|---|
| Prop 3.2 (self-coercive, `F = µ + f`) | other AI, `Coercivity/WeightedCoercivity` | done on the Schwartz core; extension to `Y_l` needed (also for Thm 1.1) |
| Prop 3.4 (x-commutators), `Q(·, µ)` bound, (6.2)–(6.10) machinery | other AI, Thm 1.1 line | in progress |
| Prop 2.2 at `σ = 0` with Gaussian weight on one input | `Preliminaries/CollisionUpper` | done |
| Linear existence and uniqueness for (S1), source `Q(f, f) ∈ L²_t H^{−s}` | as Lemma 7.1 (Hahn–Banach duality + energy) | to do; same technique as Lemma 7.1 |
| DMS decay in the Gaussian space, mode-wise | `Spectral/DMS/GaussianDecay` | done (lift to `H²_x` weights: small lemma) |
| `p`, `P`, `P ∘ i = i ∘ p`; conservation ⇒ `P f = 0` | `Spectral/{Phase,Weighted}MacroProjection` | done; conservation lemma to do |
| H^s lower bound of the Dirichlet form on the microscopic part | B3 `TripleNormCoercivity` | done on Schwartz; extension by l.s.c. to do |
| Local existence, uniqueness, non-negativity | Thm 7.1, §7 | other AI |

Not needed on this route: §5 entirely, Lemma B.4, Thm 6.1 step 2, the norm |||·||| of (1.7), and (for Thm
1.2) Thm 4.3 and the enlargement to `L²(⟨v⟩^k)` (they remain part of Thm 4.4 / Cor 4.2).

## 7. Points to check during formalization

1. The constant `C_l` of the growth terms is independent of `R`, `M` (it comes from Prop 3.2 and the
   `Q(·, µ)` bound only), so `R` then `M` can be chosen afterwards.
2. Prop 3.2's smallness uses `sup_x ‖f(x)‖_{L¹_{3+γ+2s}}`, controlled by `‖f‖_{Y_l}` via `H²_x ⊂ L^∞_x` and
   `m₀(l − 2) > 3 + γ + 2s + 3/2`.
3. The weak formulation of (S1) and its energy identity use the same pairing as Prop 3.2 (the other AI's
   `weightedSelfCollision`); the source `Q(f, f)` is paired through Prop 2.2.
4. Uniqueness for (S1) in `Y_l`, so that `f − f₁` equals the Duhamel formula (S2).

Estimate: 3–6k bottom-up, about 5–10k realized (instead of 15–30k for §5 plus about 2–4k for step 2).
