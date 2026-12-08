# Abstract existence for linear kinetic Cauchy problems (Lions duality)

Design note, 2026-12-03. Status: proposal, for review by the user before a pilot.

## 1. Purpose

[11] §7 proves existence for a linear kinetic equation by duality: a backward energy estimate on
smooth tests, a Riesz representation, a viscous regularization, a Galerkin truncation in x, and
the limits. In `Equations/Boltzmann/Papers/AMSY-Hk/Existence/` this takes most of about 20k lines, written
for the concrete torus jets. The same scheme is needed again for [11] Theorem 1.2 (the f₁
solver), for the local existence of AMUXY (CMP 2011 §4, JFA 2012, AA 2011, on ℝ³ₓ), and for
other kinetic models (Landau, Fokker–Planck type).

Goal: state and prove the scheme once, for abstract spaces and operators, so that each paper only
proves the estimates that are genuinely paper-specific: a Gårding inequality for its collision
operator, skewness of transport on a core, coercivity of the viscosity, and the commutation of
its truncations with transport.

Non-goals: nonlinear iteration and non-negativity (separate layers); semigroup theory (the
framework is variational); complex scalars (the framework is real, see §7).

## 2. What already exists

| Piece | Where |
|---|---|
| Gelfand triple `V ↪ H ≅ H' ↪ V'` (`GelfandTriple`, `j`, `jι`) | `Toolkit/FunctionalAnalysis/Duality/GelfandTriple.lean` |
| `W^{1,p}(a, b; X)`, `MemW`, continuous representative, energy identity (`absolutelyContinuousOnInterval_norm_sq`, `ae_hasDerivAt_norm_sq`, `inner_continuousRep_eq`) | `Toolkit/FunctionSpaces/TimeDependent/{Basic, Continuous, Calculus, LionsMagenes}.lean` |
| Duality existence: Hahn–Banach forms, Hilbert form `exists_inner_eq_of_norm_le`, weak form `exists_apply_eq_of_norm_le`, Lions projection lemma `exists_apply_eq_of_coercive`, uniqueness `eq_of_apply_eq` | `Toolkit/FunctionalAnalysis/Duality/DualityExistence.lean`, `Toolkit/PDE/LinearEvolution/Duality/DualityExistence.lean` |
| Weak compactness in Hilbert spaces and `Lᵖ` | `Toolkit/FunctionalAnalysis/WeakConvergence/` |
| Grönwall for absolutely continuous functions | `Toolkit/ODE/AbsolutelyContinuous` |
| Generic lemmas written in [11] (promote, see §8) | `Energy/ShortTime` (`energy_add_integral_dissipation_le_exp`), `Existence/AdjointHilbertEstimate` (`backward_viscous_energy_le_hilbert`), `Existence/InviscidCompactness`, `Existence/InviscidWeakForm` (`inviscid_test_eq_of_weakTendsto`), `Existence/IterationContraction`, `Existence/GlobalGaussianMild` (`exists_gaussianVolterra`), `Existence/GlobalGaussianDecayEstimate` |

## 3. Abstract setting

All spaces are real Hilbert spaces, with continuous dense injections

    V ↪ W ↪ H,

- `H` (pivot, energy): in [11] the space `Y_l`.
- `W` (dissipation): in [11] the (1.9) space, `Σ_α ‖W^{l−|α|}∂ₓ^α f‖²_{L²ₓH^s_{γ/2}}`.
- `V` (viscous): in [11] the (7.10) space, where transport is admissible.

and a dense subspace `D ⊂ V` (core). Tests are finite sums `Σ ηᵢ(t) dᵢ` with `ηᵢ` smooth,
compactly supported in `(−∞, T)` (so `h(T) = 0`), `dᵢ ∈ D`.

Operators, given as bilinear forms (the weak formulation never needs operator domains):

- **Transport** `τ : D × D → ℝ`, quasi-skew: `|τ(d, d)| ≤ C_τ′ ‖d‖²_H` (skew, `C_τ′ = 0`, in [11];
  a lower-order error appears when `H` has derivatives in `v` as well, as in AMUXY `H^N_ℓ(ℝ⁶)`); extends to `V × H` continuously
  (`|τ(u, h)| ≤ C_τ ‖u‖_V ‖h‖_H`). In [11]: `(v·∇ₓ u, h)_{Y_l}` (the extra weight in `V` is
  what makes this bounded).
- **Collision part** `b(t) : V × W → ℝ`, measurable in `t`, with
  - boundedness `|b(t; u, w)| ≤ M(t) ‖u‖_V ‖w‖_W`, `M ∈ L²(0, T)`;
  - Gårding: `b(t; u, u) ≥ c ‖u‖²_W − a(t) ‖u‖²_H` for `u ∈ V`, with `c > 0`, `a ∈ L¹(0, T)`, `a ≥ 0`.

  In [11]: `b(t; u, w) = −(Q(μ + g(t), u), w)_{Y_l}` plus, for Theorem 1.2, `−(Q(u, μ), w)` and
  `M (χ_R u, w)`. The Gårding inequality is (7.6) with `a(t) = C(1 + ‖g(t)‖²_W)`.
- **Viscosity** `λ : V × V → ℝ`, symmetric, bounded, coercive: `λ(u, u) ≥ ‖u‖²_V − C_λ ‖u‖²_H`.
  In [11]: `(2W⁶(λ₀ − Δᵥ)u, u)_{Y_l}`, (7.5).
- **Truncations** `P_N : H → H`, orthogonal projections, `P_N V ⊂ V`, `P_N D ⊂ D`,
  `P_N → 1` strongly in `H`, `W` and `V`; commuting with transport
  (`τ(P_N u, h) = τ(u, P_N h)`); and on each range the transport is bounded on the weaker space
  (`|τ(P_N u, P_N h)| ≤ C_N ‖u‖_W ‖h‖_W`), so the truncated problem lives in the triple
  `(W, H)`. In [11]: Fourier projections on symmetric finite mode sets. On ℝ³ₓ: the multiplier
  `1_{|ξ| ≤ N}`.

Data: `u₀ ∈ H`, source `F ∈ L²(0, T; W')` (in [11]: `Q(g, μ)`, and `Q(f, f₂)` for Thm 1.2).

Weak solution: `u ∈ L²(0, T; W) ∩ L^∞(0, T; H)` with, for every test `h`,

    ∫₀ᵀ [ −(u, ∂ₜh)_H + τ(u, h) + b(t; u, h) ] dt = (u₀, h(0))_H + ∫₀ᵀ ⟨F, h⟩ dt.

(With `τ(u, h)` read through the skew extension on the test side: `τ(u, h) = −τ(h, u)`, which
is defined for `u ∈ H`, `h ∈ D`.)

## 4. Theorems

Constants depend only on `c`, `C_τ`, `C_λ`, `‖M‖_{L²}`, `‖a‖_{L¹}`, `T` unless stated.

1. **Backward estimate** (`backward_energy_le`). For the adjoint operator
   `𝒬_κ h = −∂ₜh − τ(·, h)-adjoint + b(t)^* h + κ λ h` and every test `h`:
   `‖h(0)‖²_H + κ ∫‖h‖²_V + c ∫‖h‖²_W ≤ C_κ ‖𝒬_κ h‖²_{L²(0,T;V')}`.
   Proof: skewness, Gårding, coercivity of `λ`, backward Grönwall with `a(t)`.
   This is (7.6)–(7.9) and `backward_viscous_energy_le_hilbert`.
2. **Viscous existence** (`exists_viscous_weak_solution`). For `κ > 0` there is
   `u_κ ∈ L²(0, T; V)` solving the weak form with the extra term `κ λ(u, h)`. Proof:
   `exists_apply_eq_of_norm_le` on `L²(0, T; V)` with the bound of Theorem 1 (the Riesz bypass of
   the Hahn–Banach gap G1 in [11]).
3. **Truncated energy identity** (`truncated_energy_le`). On the range of `P_N` the projected
   problem has a solution in `MemW` of the triple `(W, H)`, and
   `sup ‖u‖²_H + c ∫‖u‖²_W ≤ e^{2∫a} (‖u₀‖²_H + C ∫‖F‖²_{W'})`, uniformly in `N` and `κ`.
   Proof: Theorems 1–2 on the range, `ae_hasDerivAt_norm_sq`, Gårding, `energy_add_integral_dissipation_le_exp`.
4. **Limit** (`exists_weak_solution`). As `N → ∞`, `κ → 0`, a subsequence converges weakly in
   `L²(0, T; W)` and weak-* in `L^∞(0, T; H)` to a weak solution with the same bound (lower
   semicontinuity). Proof: `InviscidCompactness`, `inviscid_test_eq_of_weakTendsto`.
5. **Uniqueness in a weaker norm** (`eq_of_weak_solution`). Given a second triple
   `W ↪ V₋ ↪ H₋` (in [11]: weight `l − 2`) on which transport maps `W` into `V₋'` boundedly and
   `b(t)` satisfies Gårding with respect to `(V₋, H₋)`, two weak solutions with the same data
   coincide. Proof: the difference is in `MemW` of `(V₋, H₋)`; energy identity and Grönwall.
   This is `frozenDifferenceEquation_memW` / `exists_frozen_difference_contraction` in [11].

Lean shape of the main statement (sketch; final form decided in the pilot):

```lean
structure LinearKineticProblem (V W H : Type*) [...] where
  incVW : V →L[ℝ] W
  incWH : W →L[ℝ] H
  core : Submodule ℝ V
  dense_core : Dense (core : Set V)
  transport : core →ₗ[ℝ] core →ₗ[ℝ] ℝ
  transport_skew : ∀ d, transport d d = 0
  collision : ℝ → V →L[ℝ] W →L[ℝ] ℝ
  garding : ∀ᵐ t, ∀ u, c * ‖incVW u‖ ^ 2 - a t * ‖incWH (incVW u)‖ ^ 2 ≤ collision t u (incVW u)
  -- boundedness, measurability, viscosity, truncations …

theorem LinearKineticProblem.exists_weak_solution (P : LinearKineticProblem V W H) …
    (u₀ : H) (F : Lp (StrongDual ℝ W) 2 (volume.restrict (Ioo 0 T))) :
    ∃ u, P.IsWeakSolution u₀ F u ∧ P.EnergyBound u₀ F u
```

## 5. Instances

| | [11] Lemma 7.1 | [11] Thm 1.2, f₁ | AMUXY (CMP 2011 §4, JFA 2012, AA 2011) |
|---|---|---|---|
| `H` | `Y_l` (real jets) | same | `H^k_ℓ(ℝ⁶ₓ,ᵥ)` with the Gaussian perturbation |
| `W` | (1.9) | same | triple-norm (non-isotropic) space |
| `V` | (7.10) | same | weighted `H¹ᵥ` regularization |
| core `D` | finite Fourier sums, Schwartz coefficients | same | frequency-truncated Schwartz in x |
| `b(t)` | `−Q(μ + g(t), ·)` | `−Q(μ + f, ·) − Q(·, μ) + Mχ_R` | `L − Γ(g(t), ·)` |
| Gårding source | Props 3.2–3.4 | same + Prop 3.3 + cutoff | coercivity B3 + trilinear bounds |
| `P_N` | symmetric mode sets | same | `1_{|ξ|≤N}` |
| uniqueness triple | `Y_{l−2}` | same | lower `ℓ` |

The x- and v-derivative structure lives entirely inside `H`, `W`, `V`: the framework does not
know about derivatives, weights, the torus or ℝ³.

## 6. Real scalars

The framework is over `ℝ`, matching the Toolkit duality theorems. Complex spaces enter only
through the complexification needed for Fourier analysis: real jets are the fixed points of the
conjugation of `Spaces/RealStructure.lean` (see the real-space discussion in the [11] cleanup).
Until the real redesign, [11] instantiates it on the real subspaces (`WeightedJet.realSubmodule`)
with the underlying real inner product.

## 7. Layout

- `Toolkit/PDE/LinearEvolution/` (created 2026-12-03, sibling of `Toolkit/PDE/ClassicalPDE/`; it
  already holds the time layer `DualityExistence.lean`)
  - `Setting.lean`: the structure, weak solutions, tests.
  - `BackwardEstimate.lean`: Theorem 1.
  - `ViscousExistence.lean`: Theorem 2.
  - `Truncation.lean`: Theorem 3.
  - `Limit.lean`: Theorem 4.
  - `Uniqueness.lean`: Theorem 5.
- Promoted from [11] (moves happen in the [11] cleanup, as agreed): `ShortTime`,
  `AdjointHilbertEstimate`, `InviscidCompactness`, the abstract part of `InviscidWeakForm`,
  `IterationContraction` (to `Toolkit/FunctionalAnalysis/FixedPoint/` or similar),
  `exists_gaussianVolterra` and the Duhamel decay bound (to `Semigroup/`).

## 8. Plan

1. **Pilot** (3–5 hours, 2–4k lines): Theorems 1–4 in the abstract setting, plus a toy
   instance to test the interface (a finite-dimensional or a heat-type problem on a Hilbert
   space). No paper files touched.
2. **[11] retrofit**, in one pass with the space refactor (real spaces, `PhaseSobolev` rename,
   bundled kernel hypotheses): Lemma 7.1 and the Theorem 1.2 f₁ solver as instances; delete the
   duplicated plumbing in `Existence/` (5–8 hours).
3. **AMUXY**: local existence by instantiation (about 3–6k lines per paper instead of a new §7).

## 9. Decisions for the user

1. Location: decided by the user on 2026-12-03: `Toolkit/PDE/LinearEvolution/`, next to
   `Toolkit/PDE/ClassicalPDE/`.
2. Timing: start the pilot after [11] Theorem 1.2 (proposed), or in parallel now (it touches no
   paper files, so it would not interfere with the other AI).
3. Scope of the pilot: Theorems 1–4 only (proposed), or include Theorem 5 (uniqueness).

## 10. Uses in the literature (checked 2026-12-03)

- AMUXY, CMP 304 (2011), §4.2, Theorem 4.2: local existence "by using the Hahn-Banach theorem",
  adjoint in `L²([0,T]; H^N_ℓ(ℝ⁶))`, tests `h ∈ C^∞([0,T]; 𝒮(ℝ⁶))`, `h(T) = 0`.
- AMUXY, JFA 262 (2012), §5: local existence "as in [9]" from the energy estimate (5.5).
- AMUXY, Anal. Appl. (2011): linear energy estimate, then the standard argument (Part I, ARMA 2010).
- [11] §7, Lemma 7.1: the same scheme (with the gaps G1–G3 recorded in `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/THM-1.1-COMPLETION.md`).
