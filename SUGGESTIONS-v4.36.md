# Suggestions for the PDEResLib v4.36 migration

Instructions for the agent migrating PDEResLib from Lean/Mathlib v4.33.0-rc1 to v4.36.0. The goal is to change proofs only where v4.36 requires it, and never to change what the library states. These rules apply from now on and take priority over the plan in `MIGRATION-v4.36.md` where they conflict.

**Update 2026-12-09, about 22:45:** the user has decided the `eLpNorm` question. Section 4 now gives the plan for moving back to Mathlib's `eLpNorm`.

**Update 2026-12-09, about 23:35:** section 8 gives the next steps once the full build passes: save the passing state, clean up the heartbeat increases, then start the `eLpNorm` conversion.

## State when this was written (2026-12-09, about 21:10)

- Branch `main`, nothing committed since `a0a849d`. About 161 source files changed, plus the untracked `NormWithoutMeasurability.lean`.
- Latest build log (`wave3a.log`): 34 errors in 13 modules.
- 20 new `set_option maxHeartbeats … in` lines added during the migration.
- Comparison of every changed declaration against `a0a849d`:
  - about 46 statements changed, all by swapping `eLpNorm` for `eLpNormWithoutMeasurability`, adding `noncomputable`, or shortening `Measure.QuasiMeasurePreserving`;
  - no hypothesis added or removed;
  - no declaration deleted;
  - no new `sorry`, `admit` or `axiom`.

## 1. Commit in reviewable steps

- Before any other edit, create a branch `migrate-v4.36` from the current state. Commit the work done so far as one commit: "WIP: first-pass v4.36 repairs".
- After that, make one commit per logical group of fixes, for example "Replace Finset.prod_le_one with prod_le_one₀" or "Fix whnf timeouts in KernelHessian". Each message should say which Mathlib/Lean change made the fix necessary.
- Never push, rewrite history or commit to `main`.

## 2. No new heartbeat increases

The heartbeat increases added so far hide real problems:

- Several proofs still time out at 650000.
- In each case, tactic time before the timeout is only a few seconds. That points to Lean unfolding something it shouldn't, not to a long proof.

**Confirmed example:** `differentiableAt_kernelDeriv` in `PDEResLib/KineticTheory/Landau/KernelHessian.lean`.
- In v4.36, `innerSL` is conjugate-linear, so the local `set L := (ContinuousLinearMap.smulRightL ℝ (Vel d) (Vel d)).comp (innerSL ℝ …)` has type `Vel d →L⋆[ℝ] …`. Unification then unfolds `L` and works through `starRingEnd ℝ`.
- Adding `clear_value L` right after the `hL` proof makes the whole theorem pass at the default 200000. The slowest `exact` drops from 5.3s and a timeout to about 150ms.

Do the following:

1. Remove every heartbeat increase added during the migration. Leave the increases that were in the original code.
2. For each proof that then fails, find the cause before changing anything:
   - Wrap the theorem in `set_option profiler true in`. For `whnf`/`isDefEq` timeouts, also use `set_option diagnostics true in`.
   - Use `count_heartbeats in` to see what the proof actually needs.
3. Fix the cause. Typical fixes:
   - Hide local definitions with `clear_value` (or use `obtain ⟨L, hL⟩ : ∃ L, L = …` in place of `set`/`let`).
   - Write out the types or implicit arguments that Lean struggles to infer.
   - Narrow `simp` to `simp only […]`.
   - Split a large `fun_prop`, `gcongr` or `positivity` goal into smaller `have`s.
   - Look for the same v4.36 type changes, such as `innerSL` now being `→L⋆`, in other slow proofs.
4. Add a heartbeat increase back only if profiling shows the proof is honestly long. Put a comment on the line before it with the measured heartbeats and the reason, and put the `set_option … in` line above the doc comment and above any `omit … in`.

## 3. Don't change what the library states

- Don't add, remove or weaken any hypothesis, conclusion or type of a theorem or lemma.
- Don't delete or rename any declaration.
- Don't change any `def`, `abbrev`, `instance` or `structure` in a way that changes its meaning.
- No `sorry`, `admit`, `axiom`, `native_decide` or `@[implemented_by]`. The only allowed `sorry` is the existing one in `deltaW_inner_k_pos` (`PDEResLib/KineticTheory/Landau/Implosion/LocalExistence/Lemma104.lean`).
- If a proof seems to need a statement change, stop working on that theorem. Report it with the old statement, the proposed statement and the reason, and wait for approval.

## 4. `eLpNorm`: the user's decision is to move back to Mathlib's `eLpNorm`

*Added 2026-12-09, about 22:45. This replaces the earlier "pending decision" version of this section.*

Mathlib v4.36 defines `eLpNorm f p μ = ∞` when `f` is not almost-everywhere strongly measurable. Through v4.33 it was the integral formula for every function. The migration so far keeps the old meaning by using `PDEResLib.eLpNormWithoutMeasurability` (the old definition). At about 22:30 that covered 45 theorems and 6 definitions.

**Decision:** move all of these to Mathlib's `eLpNorm`. Where measurability is needed, prove `AEStronglyMeasurable` instead of keeping the library-only norm. In the end, `eLpNormWithoutMeasurability` should be deleted, or made `private` if something really still needs it.

### 4.1 When to do it

Not now. First finish the current migration with the existing approach, until the full default-target build passes. Commit that state, or save a copy if the user hasn't approved commits. Then do this conversion as a separate phase, so the two large changes can be checked separately.

Until then:
- Don't extend `eLpNormWithoutMeasurability` to any new declaration, unless the build can't pass without it. If it can't, list the declaration in your round report.
- Don't mix the two norms in one statement. The four convolution lemmas in `PDEResLib/Toolkit/MeasureTheory/Library/LpInequalities.lean` (`eLpNorm_convolution_le_top_left/right`, `eLpNorm_convolution_le_bilin_top_left/right`) currently do.

### 4.2 Order of work

1. **Definitions first.** Everything downstream depends on them; see group D below. Report the plan for each definition before changing it.
2. **Groups A and B.** These need no change to any statement.
3. **Group C last.** These add a hypothesis, which section 3 counts as a statement change. Send the user the full list of proposed new hypotheses, with the number of call sites each one affects. Apply them only after approval.
4. **Delete `eLpNormWithoutMeasurability` and its bridge lemmas.** Then run the checks in section 7 again.

### 4.3 How to treat each kind of declaration

- **A. Existing hypotheses already give measurability.** Prove `AEStronglyMeasurable` inside the proof, from continuity, `ContDiffOn`, `MemLp`, `Integrable`, `AEStronglyMeasurable` or a similar hypothesis. The statement stays exactly as it was at `a0a849d`. This is the same pattern already used for `enorm_le_of_ball` and `enorm_sub_le_of_ball`.
  - `fderiv 𝕜 f` is measurable for every `f` when the domain is finite-dimensional (`measurable_fderiv`). Statements about `fderiv` usually need nothing extra.
- **B. Still true with Mathlib's `eLpNorm`, so no new hypothesis.** Mathlib's value is never smaller than the old one, and is `∞` exactly when measurability fails. So:
  - Statements with the norm only on the larger side (`x ≤ eLpNorm f`) stay true.
  - Statements that only assume `eLpNorm f ≤ ε` stay true.
  - Equalities where both sides are measurable or non-measurable together stay true: composition with an invertible measure-preserving map, a linear isometry equivalence such as `toFrobenius`, or multiplication by a constant `c ≠ 0, ∞`.
  - Inequalities where measurability of the right-hand function implies measurability of the left-hand one stay true. Examples: restriction to a smaller set, or composition with a quasi-measure-preserving map. The edge cases with `0 * ∞ = 0` in `ℝ≥0∞` need an explicit check.
- **C. Needs a new `AEStronglyMeasurable` hypothesis.** This covers upper bounds and identities that become false for non-measurable functions. Examples: `eLpNorm f p μ ≤ C` from a pointwise bound, or `eLpNorm f p μ = (∫⁻ ‖f‖ₑ ^ p) ^ (1/p)`. Add the hypothesis in the weakest useful form, usually `AEStronglyMeasurable f μ` for the relevant measure. Supply it at every call site.
- **D. Definitions.** Switching changes the value only for non-measurable inputs, which then become `∞`.
  - Where the input is always measurable (`Lp` elements, weak derivatives that exist), prove that the two versions agree. The external meaning then doesn't change.
  - Otherwise, explain to the user what changes and wait for approval.

### 4.4 Starting classification (verify each one)

This is a first pass from reading the statements as text. It is not checked by Lean, so confirm each entry and report any you place differently. Use counts are from `git grep` at 22:30.

| Declaration | File (under `PDEResLib/`) | Expected group | Note |
|---|---|---|---|
| `homogeneousWkpENorm` | `Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean` | D | 32 uses. Weak derivatives that exist are probably measurable, so the value may not change. Prove it. |
| `fracDiffENorm` | `Toolkit/FunctionSpaces/Sobolev/Fractional/Defs.lean` | D | 155 uses in 21 files. Non-measurable `g` would get norm `∞`, which suits a Sobolev–Slobodeckij norm. Needs approval. |
| `slobENorm` | `Toolkit/FunctionSpaces/Sobolev/Library/FractionalSobolev.lean` | D | 8 uses |
| `lowNorm` | `Toolkit/FunctionSpaces/Sobolev/Library/HomogeneousSobolev.lean` | D | 4 uses |
| `sqrtWeightIso` | `Toolkit/FunctionSpaces/Sobolev/Weighted/SqrtIso.lean` | D | Works on `Lp` elements; probably an internal-only change |
| `mulCLM` | `Toolkit/FunctionalAnalysis/Library/IntegralOperatorsL2.lean` | D | Works on `Lp` elements; probably an internal-only change |
| `memLp_iff_eLpNorm_toFrobenius_lt_top` | `Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean` | A | Already assumes `AEStronglyMeasurable A` |
| `homogeneousWkpENorm_of_contDiffOn` | `Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean` | A (after D) | `ContDiffOn` |
| `eLpNorm_fderiv_restrict_eq_of_tsupport_subset` | `Toolkit/FunctionSpaces/Sobolev/Basic/Zero.lean` | A | `measurable_fderiv` |
| `eLpNorm_smul_le` | `Toolkit/FunctionSpaces/Sobolev/Bessel/Multipliers/Basic.lean` | A or C | Check whether `IsMultiplier` gives measurability of `m`. `G` is arbitrary. |
| `eLpNorm_convolution_le_top_left/right`, `eLpNorm_convolution_le_bilin_top_left/right` | `Toolkit/MeasureTheory/Library/LpInequalities.lean` | A or C | One factor already has a measurability hypothesis; check the other and the convolution itself |
| `eLpNorm_add_left`, `eLpNorm_add_right` | `ConvexIntegration/Torus/LpNorm.lean` | B | Translation is invertible and measure-preserving |
| `eLpNorm_nsmul` | `ConvexIntegration/Torus/LpNorm.lean` | B or C | `x ↦ n • x` isn't invertible on the cube; check |
| `eLpNorm_comp` | `ConvexIntegration/Diffeo/Integral.lean` | B | Diffeomorphism, if invertible and measure-preserving |
| `eLpNorm_pullback_le` | `ConvexIntegration/Diffeo/Pullback.lean` | B or C | Check that measurability transfers through the pullback |
| `eLpNorm_comp_affine` | `EllipticRegularity/Affine.lean` | B | Invertible affine map (`r > 0`) |
| `eLpNorm_comp_homothety_le`, `eLpNorm_comp_add_smul_le` | `Toolkit/FunctionSpaces/Sobolev/Calculus/ChangeOfVariables/Linear.lean` | B | Measurability on `B` transfers to `A`; otherwise the right side is `∞` |
| `sum_eLpNorm_rpow_restrict_le` | `Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean` | B | Measurable on `T` implies measurable on each `S i ⊆ T` |
| `eLpNorm_const_mul_ennreal` | `Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean` | B | `c ≠ ∞`; check `c = 0` |
| `eLpNorm_weakFDeriv` | `Toolkit/FunctionSpaces/Sobolev/Basic/MemWkp.lean` | B | Related by a linear isometry equivalence |
| `tendsto_eLpNorm_toFrobenius_iff` | `Toolkit/FunctionSpaces/Sobolev/Basic/Zero.lean` | B | `toFrobenius` is a linear equivalence |
| `measure_estimate_isPucciSuper_unit`, `measure_estimate_isPucciSuper` | `EllipticRegularity/Elliptic/Viscosity/MeasureEstimate.lean` | B | The norm appears only in a hypothesis |
| `dyadicPointEstimate_of_isPucciSuper` | `EllipticRegularity/Elliptic/Viscosity/PointEstimate.lean` | B (check) | Same pattern as the measure estimate |
| `homothety_lintegral_fderiv_le` | `Toolkit/FunctionSpaces/Sobolev/Embeddings/Holder/OscillationEstimate.lean` | A/B | `fderiv`; the norm is on the larger side |
| `eLpNorm_two_sq` | `Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean` | C | 38 uses in 25 files: the largest single change |
| `eLpNorm_rpow_toReal_eq_lintegral` | `Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean` | C | 10 uses |
| `eLpNorm_le_of_norm_le_of_support_subset` | `Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean` | C | Pointwise bound gives an upper bound |
| `eLpNorm_restrict_iUnion_le` | `Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean` | C (check) | 6 uses |
| `eLpNorm_rpow_smul` | `Toolkit/FunctionSpaces/Sobolev/Basic/Lp.lean` | B or C | Check measurability of `g` with respect to `μ.withDensity …` |
| `eLpNorm_sqrt_smul` | `Toolkit/FunctionSpaces/Sobolev/Weighted/SqrtIso.lean` | B or C | Same as `eLpNorm_rpow_smul` |
| `eLpNorm_le_of_forall_le`, `eLpNorm_le_of_forall_mem_cube_le` | `ConvexIntegration/Torus/LpNorm.lean` | C | Pointwise bound gives an upper bound |
| `eLpNorm_le_supNorm` | `ConvexIntegration/Torus/SmoothNorms.lean` | C | Only 3 uses; the callers' functions are probably smooth |
| `eLpNorm_apply_le` | `ConvexIntegration/Torus/LpTools.lean` | C (check) | No uses outside its file |
| `eLpNorm_mul_le_of_ae_bound` | `Toolkit/FunctionalAnalysis/Library/IntegralOperatorsL2.lean` | C | Needs measurability of `a` |
| `eLpNorm_prod_le_of_le_mul` | `Toolkit/MeasureTheory/Integrals/RadialIntegrals.lean` | C | `F` is arbitrary |
| `eLpNorm_two_hsMeasure` | `Toolkit/FunctionSpaces/Sobolev/Bessel/Fourier.lean` | C | Identity with an integral formula |
| `eLpNorm_two_eq` | `Toolkit/HarmonicAnalysis/Fourier/ConvolutionL2Fourier.lean`, `Toolkit/HarmonicAnalysis/Library/FourierTransform.lean` | C (check) | Identity with an integral formula |
| `tendsto_eLpNorm_zero_of_ae_le_mul` | `Toolkit/FunctionSpaces/Sobolev/Basic/Zero.lean` | C | `b` is bounded by `a` but not assumed measurable. The `…_of_aestronglyMeasurable` variant already exists. |
| `tendsto_eLpNorm_apply_sub` | `Toolkit/FunctionSpaces/Sobolev/Basic/WeakDerivatives/LaplacianHessian.lean` | check | |
| `homogeneousWkpENorm_of_exists`, `HasWeakFTaylorSeriesUpTo.homogeneousWkpENorm_eq`, `homogeneousWkpENorm_zero_order` | `Toolkit/FunctionSpaces/Sobolev/Basic/Homogeneous.lean` | follows D | Decide after `homogeneousWkpENorm` |
| `fracDiffENorm_univ` | `Toolkit/FunctionSpaces/Sobolev/Fractional/Seminorm.lean` | follows D | Decide after `fracDiffENorm` |

Also check the helper theorems added during the migration (the `…_of_aestronglyMeasurable` and `…_of_continuous` variants). Once the main theorem uses Mathlib's `eLpNorm`, some may be redundant; remove those that are.

## 5. Other changes that need a stated reason

- For each `open scoped Pointwise` added, give the v4.36 change that made it necessary in the commit message. Check that no proof in that file now reads `•`, `+`, `-` or `*` on sets differently.
- For each `noncomputable` added, give the reason in the commit message.

## 6. Report after each round

End each round with a short report containing:

1. the error count and failing modules, compared with the previous round;
2. the commits made;
3. a list of every statement, definition, hypothesis or `open` change. Write "none" if there were none;
4. each heartbeat increase still present, with the profiling evidence;
5. any open questions for the user.

## 7. Before declaring the migration done

1. Run a full `lake build` of the default target with no errors.
2. Run `#print axioms` on the library's main theorems. Only `propext`, `Classical.choice` and `Quot.sound` are allowed, plus `sorryAx` for theorems that depend on the one known `sorry`.
3. Compare every declaration's statement against commit `a0a849d` and list every difference.
4. Scan again for `sorry`, `admit` and `axiom`.
5. Write a summary in `MIGRATION-v4.36.md` of the Mathlib API changes and the fix used for each.

## 8. Next steps once the full build passes

*Added 2026-12-09, about 23:35. State at that time:*
- *Build round 16 was running with 2 errors after 19,968 of 21,373 jobs.*
- *21 heartbeat increases had been added during the migration.*
- *`eLpNormWithoutMeasurability` appeared in 51 files (313 occurrences).*
- *The statement comparison against `a0a849d` showed 70 statements changed by the `eLpNorm` swap or cosmetic edits, 16 added helper theorems, no other statement changes, and no removals.*

Do these steps in order, and finish each before starting the next.

### 8.1 Save the passing state

As soon as the full default-target `lake build` passes with no errors:
- If the user has approved commits, commit the state on the branch `migrate-v4.36`, with the message "v4.36: full build passes (before heartbeat cleanup and eLpNorm conversion)".
- If not, save the state without touching `main` or the working tree:
  - write `git diff a0a849d` to `.lake/migration-v4.36/passing-state/tracked.patch`;
  - copy every untracked source file into the same folder;
  - record the commit hash and the date in a `README` there.
- Record the build's job count and its log file name in `MIGRATION-v4.36.md`.

From then on, every later change must be checked against this saved state. If a later step breaks the build and can't be fixed quickly, go back to this state.

### 8.2 Clean up the heartbeat increases

This covers all 21 increases added during the migration, not only the 8 in the current table.

1. **Profile the 8 earlier ones that haven't been profiled yet.** These are the `ABP`, `Moments`, `Conservation`, `DivergenceTheoremApparatus`, `TrotterKato`, `Resolvent`, `NeumannWeakForm` and `DampedQuadraticExample` entries in the current heartbeat table. Use `set_option profiler true in`, `set_option diagnostics true in`, and `count_heartbeats in`, as in section 2.
2. **Fix the slow steps that profiling has already found, instead of keeping the higher limit.** Examples from the notes:
   - **`TensorTransport`** (two increases at 800,000): the integral congruence and the distributional rewrites are slow.
     - State the congruence explicitly, for example with `integral_congr_ae` and an explicitly typed integrand.
     - Prove pointwise equalities as separate `have`s.
     - Replace `rw` under binders with `simp only [...]` or an explicit `funext`/`congrArg`.
   - **`RobinHeatUniqueness`** (three at 800,000): elaborating the integral differentiation is slow.
     - Give the function being differentiated a name and a type, and use `clear_value` on it.
     - Apply the differentiation lemma with its arguments given explicitly.
   - **`DivergenceTheorem`, `AntidivergenceParam`** (1,000,000) and **`MildEnergy`** (900,000): find the single slowest tactic first. These limits are 4.5–5 times the default, which usually means a specific step is doing too much unfolding.
3. **For each increase that is still needed after a real attempt to fix it:**
   - Set the limit to the measured value from `count_heartbeats in`, rounded up by about 20%, not to a round number like 1,000,000.
   - Put a comment directly above the `set_option … in` line, in this format:
     `-- v4.36: needs about N heartbeats (count_heartbeats). Slow step: <tactic and what it does>. Tried: <fixes attempted>.`
4. **Replace the heartbeat table in `MIGRATION-v4.36.md` with one covering all 21 original entries.** Use these columns: file, declaration, current limit (or "removed"), measured heartbeats, slow step, fixes tried. Every entry needs a final status.
5. **Rebuild the affected modules and their dependents with Lake.** Then run the full build again before moving to 8.3.

### 8.3 Start the `eLpNorm` conversion (section 4)

Follow section 4, beginning with the definitions (group D). Then:

- **Extend the section 4.4 table** with every declaration that switched to `eLpNormWithoutMeasurability` after 22:30, which brought it from 32 to 51 files. Give each the same group classification and note.
- **Report these as design questions for the user, not routine conversions.** Present the options for each and wait for a decision:
  - **Endpoint estimates over an arbitrary measure** in `EllipticRegularity/Kinetic/KernelConvolution.lean`, where the Fubini measurability theorem needs `SFinite`. The options are adding `[SFinite μ]`, adding a measurability hypothesis, or keeping the integral formula for these few statements.
  - **`ContinuousLp`** in `Transport/LpContinuity.lean`, which uses the integral formula for arbitrary time slices. Should time slices be required to be measurable as part of the definition?
  - **Estimates that assume only a pointwise bound on an arbitrary function.** Examples are `Sobolev.eLpNorm_mul_le_of_abs_le` in `SobolevBallExtension.lean`, the bump bound in `BumpEstimates.lean`, the bounded multiplication estimates in `BilinearAntidivergenceBounds.lean` and `DirectionalAntidiv.lean`, and the bounds in `Transport/Limit.lean`. These are expected to be group C (needs a new `AEStronglyMeasurable` hypothesis). Count their call sites before proposing.
- **Update the file-list entries in `MIGRATION-v4.36.md`** that still say "Preserve the integral formula on arbitrary functions or convert it…", so they describe the planned conversion.
