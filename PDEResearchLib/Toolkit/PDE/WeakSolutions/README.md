# Weak solutions: computing as if smooth

Design note: [DESIGN-WEAK-SOLUTIONS-2026-12-05.md](DESIGN-WEAK-SOLUTIONS-2026-12-05.md). Built on
`Toolkit/FunctionSpaces/TimeDependent/` (Lions–Magenes, `GelfandTriple.MemW`, `continuousRep`,
`Calculus`, `JointLp`); no new notion of solution.

| File | Lines | Contents |
|---|---|---|
| [TestedWeakForm.lean](TestedWeakForm.lean) | 245 | scalar paper-form identity ⇒ weak derivative (`hasWeakLineDeriv_of_forall_integral_mul_deriv_eq`); tested weak derivatives on a set with dense span ⇒ `G.MemW` (`GelfandTriple.memW_of_forall_hasWeakLineDeriv_apply`, `memW_of_forall_weak_initial`); initial value of any continuous representative (`eq_left_of_forall_weak_initial`, `MemW.continuousRep_left_eq_of_forall_weak_initial`); Hilbert-valued weak equations are primitives (`ae_eq_add_intervalIntegral_of_forall_weak_initial`) |
| [Transfer.lean](Transfer.lean) | 216 | transfer of `u' = w` through a compatible pair (`MemW.map`), an adjoint pair (`MemW.map_of_inner_eq`), a self-adjoint operator preserving `V` (`MemW.map_of_isSelfAdjoint`); bounded real weights on `L²` (`MemW.map_mulL2`); velocity moments (`TimeDependent.momentL2`, `tensorL2`, `inner_momentL2_eq`; triple level `MemW.map_momentL2`); orthogonal projections (`MemW.map_starProjection`) |
| [EnergyIdentity.lean](EnergyIdentity.lean) | 169 | energy identity and absolute continuity for `Σₖ cₖ ‖Pₖ ũ‖²` (`MemW.sum_norm_continuousRep_map_sq_sub_eq`, `MemW.absolutelyContinuousOnInterval_sum_norm_sq_map`); with interaction terms `Σₗ dₗ ⟪Qₗ ũ, Rₗ ũ⟫` (`MemW.energy_sub_eq`, `MemW.intervalIntegrable_cross`); energies over several triples (`TimeDependent.finsetSum_sub_eq_intervalIntegral`) |
| [ClosedOperators.lean](ClosedOperators.lean) | 273 | closed subspaces and Hille's theorem for closed `LinearPMap`s (`integral_mem_of_ae_mem`, `LinearPMap.IsClosed.integral_mem_graph`, `.intervalIntegral_mem_graph`); closed operators through time primitives (`LinearPMap.IsClosed.ae_eq_add_intervalIntegral`); the weak derivative on `L²` as a closed operator (`weakLineDerivL2`, `mem_graph_weakLineDerivL2`, `isClosed_weakLineDerivL2`); weak spatial derivatives through time primitives, single and iterated (`ae_eq_add_intervalIntegral_of_hasWeakLineDeriv`, `ae_eq_add_intervalIntegral_of_iterated_hasWeakLineDeriv`) |
| [TestSeparation.lean](TestSeparation.lean) | 194 | separated tests are Schwartz tests (`exists_schwartz_eq_mul_of_hasCompactSupport`); space-time weak identities give the separated identity (`integral_tensor_eq_of_forall_weak_schwartz`) and, for `L²(μ)`-valued unknowns, the time primitive (`ae_eq_add_intervalIntegral_of_forall_weak_schwartz`) |
| [SpatialPrinciple.lean](SpatialPrinciple.lean) | 170 | bilinear identities extend from dense sets (`ContinuousLinearMap.ext₂_on`); smooth compactly supported functions are dense in `Lᵖ` (`dense_range_toLp_of_hasCompactSupport`); limits of pairings (`tendsto_integral_mul_of_tendsto_eLpNorm`); integration by parts in `W^{1,2}` (`integral_weakFDeriv_apply_mul_eq_neg`) |

Status: pilot, Batch 2 and Batch 3 (2026-12-05); 1,266 lines (797 without comments and blank
lines). All declarations use the standard axioms only, no heartbeat raises, Mathlib standard
linters clean, Batteries `#lint` with no findings in this folder.
Open: moving `C0Semigroup.mulL2` to `Toolkit/MeasureTheory` and deriving
`ClosedOperator.integral_mem_and_map_eq` (semigroup folder) from `integral_mem_of_ae_mem` (both
deferred: those files are imported by the active JFA and AMSY runs); promoting JFA's
`MacroMicro/MomentTime` and deleting its `TimeTest` after the JFA run; a packaged closed-operator
instance for `∂^α` (the iterated corollary covers the time-primitive use).
