# Abstract nonlinear stability (K6)

Built 2026-11-15. Every file compiles with no `sorry` and no warnings and uses only the standard
axioms. Lines are at most 100 characters. Only Mathlib and pde_ai are imported, and only the modules
needed. Nothing from `Problems` or `Tests`. Namespace `NonlinearStability`.

```
lake build Toolkit.NonlinearStability.All
```

The two mechanisms by which finite-codimension stability is proved for self-similar blowup
profiles: topological selection of the unstable directions (quasilinear problems, where the energy
bounds come from the problem), and the Lyapunov–Perron fixed point (semilinear problems).

| File | Lines | Main theorem |
|---|---|---|
| [Retraction.lean](Retraction.lean) | 37 | `not_exists_retraction`: no continuous retraction of the closed ball of `ℝⁿ` onto the sphere (from Brouwer, `Toolkit/FixedPoint/Brouwer`) |
| [Wazewski.lean](Wazewski.lean) | 120 | **`exists_forall_norm_lt_of_outgoing`** (Ważewski–Brouwer): if the unstable coordinates `κ(a, t) ∈ ℝᴺ` are continuous in `(a, t)`, start at `κ(a, 0) = a`, and are strictly outgoing when they first reach the unit sphere, then some `a` in the open ball keeps `‖κ(a, t)‖ < 1` for all `t ≥ 0`. Proof: the first exit time is continuous, so otherwise `a ↦ κ(a, T(a))` would be a retraction |
| [LyapunovPerron.lean](LyapunovPerron.lean) | 623 | **`exists_decaying_mildSolution`**: `C₀`-semigroup with a finite-rank projection `P` commuting with it, decay `M e^{−ωt}` on `ker P` (`ω > 0`), backward bound `‖y‖ ≤ M e^{νt}‖T(t)y‖` on `range P` (`ν < ω₁ < ω`), nonlinearity with `F(0) = 0` and small Lipschitz constant on small balls: every small `x₀ ∈ ker P` has a small correction `a ∈ range P` such that the mild solution from `x₀ + a` is global and `‖u(t)‖ ≤ K e^{−ω₁ t}‖x₀‖`. Banach fixed point for the Lyapunov–Perron equation in a weighted sup norm |
| `All.lean` | 3 | |
| **Total** | **783** | |

Note: the hypothesis `0 < ω` in `exists_decaying_mildSolution` is necessary. Without it,
`X = ℂ`, `P = 0`, `T(t) = eᵗ`, `F(x) = x²` satisfies the other hypotheses but `u' = u + u²` blows up.

## Uses and plans

- Linear input: `C0Semigroup.exists_stable_splitting_of_dissipative`
  (`Toolkit/Semigroup/Stability/DissipativeCompact.lean`) produces exactly the projection `P` and the decay
  on `ker P` assumed here.
- Planned: an abstract quasilinear stability theorem combining Ważewski selection with a
  high-norm energy bound taken as a hypothesis (designed against a concrete implosion instance).
