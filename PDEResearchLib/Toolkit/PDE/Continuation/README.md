# Small-data global existence by continuation (F1)

Design note: [DESIGN-CONTINUATION-2026-12-05.md](DESIGN-CONTINUATION-2026-12-05.md) (decisions
C1–C12 approved by the user 2026-12-05). Programme: `../STABILITY-FRAMEWORK-PROGRAMME-2026-12-05.md`.

```
lake build PDEResLib.Toolkit.PDE.Continuation.All
```

A solution notion is a **segment family** `P a b x u y`: `u` solves the problem on `[a, b]` from
the state `x` to the state `y`. Its only axioms are locality and concatenation. Papers verify:

* the segment-family instance;
* local existence with margin;
* the a priori estimate under the bootstrap assumption.

The theorems here do the rest. No uniqueness, continuity in time or restriction is assumed for
existence; uniqueness of the global trajectory (`SegmentUniqueness.lean`) adds restriction to
subintervals and uniqueness on short segments.

| File | Lines | Contents |
|---|---|---|
| [SegmentFamily.lean](SegmentFamily.lean) | 145 | `IsSegmentFamily` (`congr`, `glue` with `(Iic b).piecewise u v`); closure under `and`, a.e. constraints (`ae`), a.e. measurability (`aemeasurable`); `IsAutonomous`; splitting `Ioo a c` at `b` (`ae_restrict_Ioo_iff_of_le`, `setLIntegral_Ioo_eq_add`, `aemeasurable_restrict_Ioo_iff_of_le`) |
| [UniformStep.lean](UniformStep.lean) | 151 | the extension principle `exists_forall_exists_le_of_extend`; **Theorem A** `IsSegmentFamily.exists_forall_of_uniformStep`; from arbitrarily long intervals to `(0, ∞)` (`ae_restrict_Ioi_of_forall_exists_le`, `setLIntegral_Ioi_le_of_forall_exists_le`, `aemeasurable_restrict_Ioi_of_forall_exists_le`) |
| [Bootstrap.lean](Bootstrap.lean) | 311 | `SegmentBound` (regime `(δ, κ)`), `HasUniformLocalExistence`, `HasAprioriEstimate`; **Theorem B** `exists_global_of_dissipative_steps`; **Theorem C** `exists_global_of_bootstrap`; `exists_global_of_closed_estimate` (`δ = κ = ⊤`); `exists_pos_forall_global_of_bootstrap` (explicit `ε = min (min εL εA) (min (εL/C₁) (min (δ/C₁) (κ/2/C₂)))`) |
| [EnergyClosure.lean](EnergyClosure.lean) | 149 | **(D)** `add_mul_integral_le_of_le_add_integral` (absorption), `add_mul_integral_le_of_nonlinear_le` (`𝒩 ≤ ω(M) 𝒟`, `ω η ≤ θ`), `HasAprioriEstimate.of_energy_inequality` (modified energies, `C₁ = c₂/c₁`, `C₂ = c₂/(1 − θ)`) |
| [EnergyHierarchy.lean](EnergyHierarchy.lean) | 108 | **(E)** `exists_pos_weights_triangular_le`, `exists_pos_weights_energy_combination`: triangular absorption with coefficients `A i j` and any fraction `θ > 0` |
| [SegmentUniqueness.lean](SegmentUniqueness.lean) | 113 | uniqueness by segments: with restriction to subintervals and uniqueness on segments of length `τ`, global trajectories from the same admissible state agree a.e. on `(0, ∞)` (`ae_eq_of_uniqueStep`); with Theorem A, a global trajectory unique a.e. (`IsSegmentFamily.exists_ae_unique_of_uniformStep`) |
| [ClassicalODE.lean](ClassicalODE.lean) | 54 | instance I1: `IsClassicalSegment`, `isSegmentFamily_isClassicalSegment` |
| [DampedQuadraticExample.lean](DampedQuadraticExample.lean) | 348 | validation: `u' = −ν u + B(u, u)` on a real Hilbert space, global for `‖x‖ ≤ ν / (4 (‖B‖ + 1))`, by Theorem B (`exists_global_of_norm_le`) and by Theorem C with (D) (`exists_global_of_norm_le_of_bootstrap`) |

**Status:** pilot built 2026-12-05.

* Size: 1,273 lines (832 without comments and blank lines).
* Standard axioms only; no `sorry` or heartbeat raises.
* The Mathlib standard linters are clean, and Batteries `#lint` reports no findings.
* All lines are at most 100 characters.

**Planned (Batch 2):**

* the continuous-time variant (C′), with an order-topology `ContinuityBootstrap`;
* mild segments (I2; needs `IsMildSolution.concat` public);
* integral-form segments (I3, promoting JFA's generic files after the JFA run);
* F0 weak segments (I4);
* uniqueness propagation;
* toy 2 (non-normal damping).
