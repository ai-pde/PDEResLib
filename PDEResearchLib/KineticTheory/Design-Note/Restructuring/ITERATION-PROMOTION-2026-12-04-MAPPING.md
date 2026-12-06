# Promotion of the iteration lemmas to Toolkit (2026-12-04, user request)

| Old (namespace `KineticTheory.Boltzmann.AMSY`, AMSY-Hk `Existence/`) | New |
|---|---|
| `cauchySeq_of_iteration_energy` (IterationContraction) | `FixedPoint.cauchySeq_of_sq_dist_le_contracting` (`Toolkit/FunctionalAnalysis/FixedPoint/Iteration.lean`) |
| `exists_frozen_iteration_of_contraction` (IterationContraction) | `FixedPoint.exists_iterates_tendsto_of_contraction` (same file) |
| `exists_iteration_limit_of_energy` (IterationContraction) | `FixedPoint.exists_tendsto_lift_of_contraction` (same file) |
| `eq_of_iteration_energy_self` (IterationContraction) | `FixedPoint.eq_of_sq_norm_sub_le_contracting` (same file) |
| `exists_high_weight_lift_in_convex_of_strong_limit` (InviscidCompactness) | `PDEResLib.exists_mem_lift_of_tendsto_of_norm_le` (`Toolkit/FunctionalAnalysis/WeakConvergence/BoundedLift.lean`) |
| `exists_high_weight_lift_of_strong_limit` (InviscidCompactness) | `PDEResLib.exists_lift_of_tendsto_of_norm_le` (same file) |
| private `eq_of_weakTendsto` (InviscidCompactness) | private `eq_of_weakTendsto_of_weakTendsto` (same file) |
| `PDEResLib.exists_weakTendsto_subseq_of_norm_le` (`Toolkit/PDE/LinearEvolution/Duality/Limit.lean`) | same name, moved to `WeakConvergence/BoundedLift.lean` |

Kept in AMSY-Hk (`IterationContraction.lean`, paper-specific): `iteration_energy_contracts`,
`exists_iteration_smallness`, `integral_iteration_collision_profiles_le`.

Callers repointed: `Existence/LocalTheorem.lean`, `Existence/IterationLift.lean`; imports in
`InviscidCompactness.lean`, `IterationContraction.lean`, `LinearEvolution/Duality/Limit.lean`;
`FixedPoint/All.lean` lists the new module. Build: all 13 direct importers (3,903 jobs);
`localWellPosedness`, `LinearEvolutionData.exists_weak_solution` and
`FixedPoint.exists_tendsto_lift_of_contraction` depend on standard axioms only.

Remaining duplicates (for the cleanup plan): AMSY `exists_weak_subseq_of_bounded_span`
(InviscidCompactness; users InviscidCompactness, InviscidExistence, GlobalPolynomialCompactness) has
the statement of `PDEResLib.exists_weakTendsto_subseq_of_norm_le`; the private uniqueness of weak
limits duplicates `PDEResLib.weakTendsto_unique` (`Toolkit/FunctionSpaces/Sobolev/Compactness/Weak/
Basic.lean`), which belongs in `FunctionalAnalysis/WeakConvergence/`.
