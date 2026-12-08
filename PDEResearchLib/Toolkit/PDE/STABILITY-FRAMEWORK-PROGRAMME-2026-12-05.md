# Abstract stability framework F0–F4 — programme (approved by the user 2026-12-05)

Goal: prove once, at the abstract level, the steps that every near-equilibrium global-existence
and decay proof repeats (kinetic equations, and semilinear evolution equations generally), so that
papers only verify hypotheses. Each layer follows the library practice: design note → pilot →
batches; library grade and Mathlib grade.

| Layer | Content | Placement | Status |
|---|---|---|---|
| **F0** Weak-solutions framework | paper-form weak formulations ⇒ weak time derivatives, transfer through bounded and closed operators, energy identities with interaction terms, test separation, spatial principle | `Toolkit/PDE/WeakSolutions/` | **built** (1,266 lines; design note, PDF) |
| **F1** Small-data global existence by continuation | local existence with lifespan uniform on a small ball + a priori estimate (energy + integrated dissipation ≤ C · initial energy while small) + restart/gluing in time ⇒ global solution with bounds; built on `Toolkit/ODE/Inequalities/ContinuityBootstrap` | `Toolkit/PDE/Continuation/` | design note done (`DESIGN-CONTINUATION-2026-12-05.md`; decisions C1–C12 approved by the user 2026-12-05: segment predicate `IsSegmentFamily`, Theorems A–E); **pilot built 2026-12-05** (1,273 lines incl. damped-quadratic example; Theorems A–E, classical-ODE instance); Batch 2: C′, mild and F0 instances, uniqueness |
| **F2** Generalized DMS hypocoercivity | (A) compensator and Lemma 1, (B) dissipation identity, (C) DMS Theorem 2, (D) parity-free version (promotion of AMSY's theorem), (E) energy inequality with a source term for weak solutions, (F) whole space without spectral gap, mode by mode with explicit ξ-dependence | `Toolkit/FunctionalAnalysis/Hypocoercivity/` (operator level: (A)–(D), (F)); (E) in `Toolkit/PDE/Hypocoercivity/` (D1, user 2026-12-05) | design note done (compared with DMS 2009 and Trans. AMS 2015); **pilot (A)–(C) built 2026-12-05** (note §8); **Batch 2 (D)–(F) built 2026-12-05** (note §9): parity-free theorem with unbounded transport and Kawashima compensator, DMS15 Theorem 2 as its parity case, explicit per-mode rate, `ℓ²` diagonal semigroup, `t^{−d/4}` whole-space bound, entropy inequality with a source for weak solutions; validations DMS09 relaxation, Cattaneo end to end, JFA (6.8) on paper. **Batch 3 built 2026-12-05** (note §10): abstract compensator `LinearPMap.IsHypocoerciveCompensator` with a microscopic `Seminorm` (settles D4; JFA (6.8) is an instance on paper, soft potentials included; DMS, parity, AMSY instances). Totals 2,366 lines (1,524 code): library 2,061, validation 305. Open: AMSY bridge in Lean, candidate JFA (6.8) weight correction (on paper) |
| **F3** Nonlinear enlargement via splitting | abstract semilinear stability `u' = ℒu + N(u)` on `E ↪ ℰ`: split `ℒ = 𝒜 + ℬ` (`ℬ` dissipative in `ℰ`, `𝒜 : ℰ → E`), small-space decay from F2, `u = u₁ + u₂`, bootstrap via F1; energy form (Hilbert, AMSY's use) and mild form (Banach, L¹-type); `Π` a general finite-rank spectral projection (neutral modes; symmetry modes needing modulation are out of scope) | `Toolkit/PDE/Stability/` (D1), next to `LyapunovPerron.lean`; the linear `Enlargement.lean` stays in `Semigroup/Stability/` (operator level) | design note next |
| **F4** Vector-valued Sobolev multilinear estimate | `Σ_{|α|≤N} ⟨∂^α N(u, u), ∂^α h⟩ ≲ ‖u‖ ‖u‖_D ‖h‖_D` for `H^N(ℝ^d; X)` with a pointwise bounded multilinear form, `N > d/2`; supplies the nonlinear hypothesis of F1/F3 for every collision operator and for Navier–Stokes | `Toolkit/FunctionSpaces/Sobolev/` (to be decided in its note) | design note next |

**Dependencies and build order:** F0 (done) → F2 → F1 → F3; F4 independent.

**Users:** JFA, AA, ARMA (micro–macro in `H^N_x`): F2 energy form + F1 (+ F4).
AMSY (Gaussian small space, weighted large space): F2 + F3 + F1. Landau near-Maxwellian stability
in polynomial weights: F2 + F3 + F1 (+ F4). Uptake in running papers waits for their checkpoints
(JFA: after Phase 7; AMSY: after its run).

**Placement rule (D1, user 2026-12-05):** operator-level results in `Toolkit/FunctionalAnalysis/`;
anything about solutions of evolution equations (F2 (E), F1, F3) in `Toolkit/PDE/`; imports go
FunctionalAnalysis → PDE only.

**Rules:** Toolkit-only edits while the JFA and AMSY runs are active (their files are read-only);
existing paper-folder versions (AMSY `Spectral/DMS/`, JFA `Section6/Continuation/`) are promoted
and repointed only after those runs end.
