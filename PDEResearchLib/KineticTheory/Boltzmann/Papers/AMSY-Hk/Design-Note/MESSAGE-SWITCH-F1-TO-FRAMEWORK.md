# Message for the AI formalizing Thm 1.2 of [11]: switch the f₁ solver to the framework

Written 2026-12-04. Send when the user decides to switch to the framework route.

---

Stop extending the projected (Galerkin-in-`x`) chain for f₁. The remaining obligations
`PolynomialMixedTrialBound`, `ProjectedPolynomialForwardBound` and `PolynomialLowerDifferenceMemW`
exist only because the f₁ equation is solved through Fourier truncations in `x`. Solve f₁ with the
base framework `Toolkit/PDE/LinearEvolution` instead (`LinearEvolutionData`, no projections). Read
`Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/REFACTOR-ROADMAP.md` §4A ("Design change (2026-12-04)") and §8 item 3 first.

Why Galerkin is not needed: the transport is unbounded on the viscous class (7.10) only because
(7.10) has no extra `x`-derivative. Put one more `x`-derivative into `V`. Then the duality step runs
in `L²(0, T; V)` (Riesz; no `L^∞_t`), the viscous solution satisfies the energy identity by the
Gelfand chain rule in `(V, H)`, the `L²`-in-time collision coefficient is handled by the framework's
time truncation, and the `L^∞(Y_l) ∩ L²(1.9)` bound comes out in the limit `κ → 0`.

Steps (new files only, in `AMSY-Hk/LinearInstance/`; do not edit or delete existing files; Stage B
of the refactor removes the superseded ones):

1. **Spaces.** `H` = real `Y_l`, `W` = real (1.9) space, `V` = the real (7.10) class with one more
   `x`-derivative on the top (order-2) `x`-components: `Σₙ ⟨n⟩² ‖û_a(n)‖² < ∞` for `a.order = 2`.
   `WeightedJet` fixes `x`-order ≤ 2, so define `V` as a closed subspace (graph of the extra
   multiplier `n ↦ 2πi n` on the top components, as `weightedJetSubmodule` does). Inclusions
   `V → W → H`; dense core of finite Fourier sums with Schwartz coefficients.
2. **Forms.** Skew form `σ(u, h) = (v·∇ₓu, h)_{Y_l}`: exactly skew on the core
   (`re_inner_weighted_transportTest_self`), bounded on `V × H` (extra `x`-derivative and weight
   gap). Viscosity `r` = (7.5) plus `Σ |2πn|² ‖û_a(n)‖²` on the top components (coercive on `V`).
   Gårding form for f₁: `b(t)(w, h) = −(Q(μ + g(t), w), h) − (Q(w, μ), h) + M(χ_R w, h)` with the
   Gårding inequality `c‖w‖²_W − a(t)‖w‖²_H ≤ b(t)(w, w)`, `a(t) = C(1 + D_l(g(t)))`, proved
   **once for the forward form** from the estimates you already have (`Energy/ContinuousCoercivity`,
   Prop 3.3, Prop 3.4 commutators, cutoff absorption — the content of your
   `exists_projectedPolynomial_cutoff_absorption` and `projectedPolynomialRHS_diagonal_le`, but
   stated on `V` instead of on a projected trial space). Source `F = Q(f, f₂)` in `L²(0, T; W′)`
   (your `memLp_projectedMixedForce` work gives the bound; state it on `W` directly).
3. **f₁.** `LinearEvolutionData.exists_weak_solution` gives f₁ with the energy bound; that bound is
   (E1). The `e^{λt}`-weighted version: apply it to `e^{λt} f₁` (the weight adds `λ‖·‖²_H` to
   `a(t)`), or use `projected_polynomial_energy_of_diagonal`'s argument at the framework level.
4. **Identification f₁ = f − f₂** and lower-weight uniqueness:
   `LinearEvolutionData.ae_eq_of_isWeakSolution` (`Uniqueness.lean`, `WeakerTriple` with
   `H₋ = Y_{l−2}`). This replaces `PolynomialLowerDifferenceMemW`.
5. Then prove the `hSplit` premise of `finiteHorizonSplittingEstimate_of_energy_bounds` with the
   Step C results, and state `globalStabilityDecay` with the hypotheses of `localWellPosedness`.

Expected size: instance and Gårding proof 1–1.5k lines, f₁ extension 300–600, identification
150–300, wiring 250–500. Prove the Gårding inequality on `V` as part of the forward construction.
Use no sorry/axiom, keep heartbeats ≤ 1M, use no names with "jet", log new declarations in
`LOCAL-STATEMENTS.tsv`, never import `Supplementary/`, stay inside `/Users/weiran/pde_ai`.
