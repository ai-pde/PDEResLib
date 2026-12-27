# Port to Lean and Mathlib v4.37.1: progress report

Branch `lean-v4.37`, in the separate folder `PDEResLib-v4.37`. Nothing has been pushed.

## Checkpoint 1 (27 December 2026)

**The port does not build yet.** The clean-up and the merge are done; repairing proofs against
v4.37.1 comes next.

### Done

- `main` as it was before this work is tagged `v4.33-final` (local tag).
- Removed the 506 original-layout duplicates and the 297 merged Toolkit files.
  `PDEResLib` went from 2,294 to 1,491 `.lean` files, and every import resolves.
- The duplicate folders also held 14 notes. Twelve were identical to notes in the reorganised
  folders. The other two had no counterpart there and were moved:
  `EllipticRegularity/Kinetic/README.md` and `KineticTheory/Landau/Implosion/README.md`.
- Merged the v4.36 fixes. A name comparison over 1,793 files finds every declaration of `main`.
  `BMO/Hardy.lean` is now `BMO/Hardy/Duality.lean`.
- Deleted `NormWithoutMeasurability.lean` and every use of it.

### Statements that change

- The seven norm definitions now use Mathlib's `eLpNorm`.
- Lemmas that need measurability now say so. The v4.36 port had 18 such lemmas in two versions,
  with and without the hypothesis; one version of each remains, with the hypothesis.
- `w1pNorm`, `LocBddLp` and `StepEstimatesLp` take `.toReal` of a norm. Mathlib now gives a
  non-measurable function the norm `∞`, and `∞.toReal = 0`, so for such functions these
  conditions hold trivially. Measurable functions are unaffected.

The full list of changed statements comes with the final report.

### Known before the port

- One incomplete proof was already on `main`: `deltaW_inner_k_pos` in
  `KineticTheory/Landau/Implosion/LocalExistence/Lemma104.lean`.
- `PDE` is not a default build target on this branch until it is ported.
