import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.FiniteRank
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.TestFields
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Bridge.Package

/-!
# The bridge from the Euler linear stability (part B) to the kinetic framework (part C)

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981.

`landau_implosion_of_framework` (`Construction.lean`) proves Theorem 1.1 from a spatial weight
`Wt`, parameters `Par`, the macroscopic package `H : MacroStability` (BCGJVY §4, Lemma 9.8), its
support property `MacroInitialSupport H`, the condition `ν ≤ ν_k` and Theorem 10.1. This file
builds all of these from part B (`FluidEquations/Euler/Compressible/Implosion/LinearStability`)
and derives `landau_implosion_of_assumptions`: Theorem 1.1 from the Euler profile, Guo's
coercivity and local well-posedness only.

## Contents

Sections 1–2 (the weight `φ₁` as a `SpatialWeight`; translation of fields, of `L_{E,s}` and of
the `X`-norms between parts B and C) are in `Bridge/Fields.lean`; the approximation of
`IsMacroRegular` fields by real radial test fields (`cutApprox`, dominated convergence
`tendsto_XnInner`) is in `Bridge/Density.lean`; part B's weighted jets and coefficient symbols
(`jet_LEs_le`, `jet_LE_le`) and (4.5c) for every `ϖ` (`coercivity_critical_varpi`) are in
`LinearStability/Jets.lean`.

3. **The finite-rank compact part** (Prop. 4.6): `CompactData` re-exposes the finite-rank data of
   part B's `compact_perturbation` and (4.5c) at `η̄` with the same `ϖ` (`crit`)
   (`nonempty_compactData`, proved from part B); `finRankK`, `finRankK_finiteRank`,
   `finRankK_regular`, and (c) `bridge_K_bound` (proved).
4. **Parameters** (proved): `stdParams`, `stdParams_nuAdmissible`.
4b. **Part B's estimates on real radial test fields** (proved): `bridge_error_test` (Prop. 4.10,
   all even orders), `coercive_test` ((9.8) and (4.18)), `critical_test` ((4.5c)); the density
   argument: admissible local operators `AdmOp` (`admOp_stdLEs`, `admOp_stdLE`, `admOp_id`),
   `tendsto_XnInner_cut`, `tendsto_wL2_cut`, `stdKop_cutApprox_eventually` (`K fₙ = K f` for
   large `n`).
5. **The package** `bridgeMacro : MacroStability …`; `bridge_coercive_Z`, `bridge_coercive_low`,
   `bridge_critical`, `bridge_error` are **proved** (test-field estimates + density);
   `bridge_initialSupport`.
6. **`landau_implosion_of_assumptions`** (proved from the above and
   `landau_implosion_of_framework`), with the local well-posedness hypothesis
   `BridgeLocalWellPosed γ P` (BCGJVY Theorem 10.1 for the package built here).

## Former gaps (all proved)

* `bridge_macro_identity` — (3.11), BCGJVY Appendix A.2 (`Bridge/MomentIdentity/MacroIdentity.lean`).
* `exists_bridgeA2` — the map `A₂` (9.4) with all fields of `MacroStability` concerning it
  (`Bridge/A2*.lean`; `A2_uniform` in `Bridge/A2/A2Uniform.lean`, 2026-11-17). The former concern
  (smoothness of the unstable modes, representation of part B's completions) is resolved by the
  representation theorem `A2Repr` and part B's `unstable_smooth`.
-/
