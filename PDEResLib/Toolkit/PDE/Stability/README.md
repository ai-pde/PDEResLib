# Nonlinear stability of evolution equations

Abstract results about solutions of semilinear evolution equations `u' = Au + F(u)` near an
equilibrium. Placement rule D1 (2026-12-05): operator-level results live in
`Toolkit/FunctionalAnalysis/`, results about solutions of evolution equations here. Formerly part of
`Toolkit/NonlinearStability/` (split 2026-12-05).

```
lake build PDEResLib.Toolkit.PDE.Stability.All
```

| File | Lines | Main theorem |
|---|---|---|
| [LyapunovPerron.lean](LyapunovPerron.lean) | 623 | **`C0Semigroup.exists_decaying_mildSolution`**: `C₀`-semigroup with a finite-rank projection `P` commuting with it, decay `M e^{−ωt}` on `ker P` (`ω > 0`), backward bound `‖y‖ ≤ M e^{νt}‖T(t)y‖` on `range P` (`ν < ω₁ < ω`), nonlinearity with `F(0) = 0` and small Lipschitz constant on small balls: every small `x₀ ∈ ker P` has a small correction `a ∈ range P` such that the mild solution from `x₀ + a` is global and `‖u(t)‖ ≤ K e^{−ω₁ t}‖x₀‖`. Banach fixed point for the Lyapunov–Perron equation in a weighted sup norm |

The hypothesis `0 < ω` is necessary: for `X = ℂ`, `P = 0`, `T(t) = eᵗ`, `F(x) = x²` the other
hypotheses hold but `u' = u + u²` blows up.

## Two routes to finite-codimension stability

1. **Lyapunov–Perron** (semilinear problems): this folder. Linear input:
   `C0Semigroup.exists_stable_splitting_of_dissipative`
   (`Toolkit/FunctionalAnalysis/Semigroup/Stability/DissipativeCompact.lean`) produces the
   projection `P` and the decay on `ker P` assumed here.
2. **Topological selection of the unstable directions** (quasilinear problems, energy bounds from
   the problem): `FixedPoint.Brouwer.exists_forall_norm_lt_of_outgoing`
   (`Toolkit/FunctionalAnalysis/FixedPoint/Brouwer/Wazewski.lean`), proved from the continuous
   no-retraction theorem `FixedPoint.Brouwer.not_exists_retraction` (`Brouwer/Ball.lean`).

## Planned

F3 nonlinear enlargement via splitting (`Toolkit/PDE/STABILITY-FRAMEWORK-PROGRAMME-2026-12-05.md`).
