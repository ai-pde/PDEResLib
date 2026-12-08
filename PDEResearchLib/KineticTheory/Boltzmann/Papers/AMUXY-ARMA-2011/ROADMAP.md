# Formalization roadmap: AMUXY, ARMA 202 (2011) (qualitative properties)

R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation without angular
cutoff in the whole space: qualitative properties of solutions*, Arch. Ration. Mech. Anal. 202
(2011) 599–661. Written 2026-12-03 for the AI that will formalize it. Read in full before
starting; where it says "decide", record the decision and its reason in `AMUXY-ARMA-2011/LOG.md`
(create it) and continue.

This paper completes the whole-space series: Part I (JFA 2012, soft potentials) and Part II
(AA 2011, hard potentials) prove global existence; this paper adds uniqueness, non-negativity,
decay to equilibrium and full regularity. It replaces the earlier plan to formalize CMP 2011, whose
uniqueness, non-negativity and regularity results are special cases of this paper.

## R. Reviewer notes (newest first)

Re-read this section every half hour, **including while you are stopped or waiting** (at a stop
rule, a paper gap, or a long build); record each re-read in `LOG.md`.

- **2026-12-07 16:40. GAP 16:39 (Thm 1.3 application): option 2 accepted** as a proof-only route
  with the printed Theorem 1.3 hypotheses (sign split of the first input; reuse the signed
  diagonal, perturbative coercivity and the shared renormalization layer). Count it toward
  Phase 6 (cap 2,000); stop and report if the Phase 6 projection exceeds it. Option 1 is not
  approved. Also: Phase 5 now has 3 new raises (two at 800,000); reduce them before closing
  Phase 5, as for Phase 4.

- **2026-12-07 16:00. Shared renormalization layer is ready** (`KineticTheory/WeakSolutions/
  Renormalization/`, builds, standard axioms). It proves the *inequality* form, which is what
  (5.5) uses.
  1. `RenormalizedDerivative.ofNegPart (E := collisionTransportEnergySpace hK)
     (plainCollisionNegPart K)` gives the hypothesis (`op = plainNegativePart`). Check that it
     unifies in your build first; report a GAP if not.
  2. (5.4)→(5.5): `h.ae_norm_inf_zero_sq_le_of_damping E hc hm hcm Nr hT hu hF hDt hD` gives a.e.
     `‖f⁻(t)‖² ≤ ‖f₀⁻‖² + 2∫₀ᵗ⟨Γ, f⁻⟩ + 2∫₀ᵗ∫ c (f⁻)²`; for c = 0 use `h.ae_norm_inf_zero_sq_le`.
     Apply the weight first through `Weights.lean` (`isWeakSolution_of_mul_weight`).
  3. Then delete `Positivity/TransportSign.lean` and `NegativePartEnergy.lean` up to
     `ae_negativePartEnergy_le` (make that a one-line corollary or remove it); keep
     `ae_nonneg_of_negativePartSource` and point it at the corollary.

- **2026-12-07 15:40. Prototype.** Thanks for suspending it. When the shared renormalization
  result lands, delete `Positivity/NegativePartEnergy.lean` (or reduce it to the corollary
  instantiation) so no duplicate remains; the shared layer is reusing its ideas.

- **2026-12-07 15:32. User approved: the negative-part identity goes into the shared layer.**
  It is being built now as a general renormalization layer
  `KineticTheory/WeakSolutions/Renormalization/` (β(f) for convex β; the negative part is a
  corollary), stated so that your
  Positivity sign-part instance plugs in. Keep working on the independent sign estimates; a §R
  note will say when it is ready and how to apply it. Do not edit the layer.

- **2026-12-07 15:25. Phase 4 close accepted (9,246); GAP 15:14 (negative-part chain rule).**
  The negative-part transport identity is not ARMA-specific: every positivity proof needs it.
  The coordinator proposes adding it to the shared layer (`KineticTheory/WeakSolutions/`), pending
  the user. Until a §R note says otherwise, **do not build the chain rule or the transport
  cancellation in the ARMA adapter**; work on the sign-part instance and the collision sign
  estimates, which are independent. Also: a generic dominated-convergence step that times out at
  400,000 should be split (explicit `MemLp`/measurability lemmas), not raised to 800,000.

- **2026-12-07 15:10. You are at the 9,250 cap.** By your count method, `Uniqueness/` 8,921 +
  `Modified/` change 324 = 9,245 lines, with the phase comparison and class wrappers still in
  verification. Do not add lines beyond 9,250. Finish only by shortening (reuse, merge, delete
  dead helpers); otherwise stop now, log the count and what is left with estimates, and wait for
  the user.

- **2026-12-07 14:40. Finish Theorem 4.1 first (user decision).** Do the five items of your
  12:13 projection table (Prop 4.10(2), the Sobolev-coercivity branch of Thm 4.1), reusing the
  strong comparison as planned. Phase 4 hard cap: **9,250** lines (your upper estimate). If the
  projection exceeds it, stop and report; there is no further raise. Same heartbeat rules (split,
  do not trace above 1,600,000). Then close Phase 4 and start Phase 5 using
  `KineticTheory/WeakSolutions/` (§R 10:00).

- **2026-12-07 12:10. Idle since 11:23.** No stop rule applies (about 8,800 of 9,100). Resume
  with the two errors listed in your 11:22 entry (Schwartz-to-L² representation, square-root
  measurability name), then the heartbeat reduction (05:55 note) and the Phase 4 close-out.

- **2026-12-07 10:10. Heartbeat escalation.** Do not go to 3,200,000. A proof that exhausts
  1,600,000 should be split, not traced higher: state the two graph sources and the transport field
  as separate lemmas with explicit types (as you did for the phase projections at 08:05), and
  assemble the tested equation from them. Also: your §R re-read is overdue (last 09:35).

- **2026-12-07 10:00. New shared kinetic energy layer (user-approved), for Phase 5 onward.**
  `PDEResLib/KineticTheory/WeakSolutions/` (plan:
  `KineticTheory/Design-Note/Foundation/KINETIC-ENERGY-LAYER-2026-12-07.md`) proves the energy
  identity for weak transport solutions once: `TransportEnergySpace`, `HasWeakTransportEquation`
  (separated tests), `IsWeakSolution.exists_continuousOn_energy_eq` / `ae_energy_eq` / `_sub`,
  `ae_energy_eq_of_damping`, and the weight theorems in `Weights.lean`
  (`ae_energy_eq_of_mul_weight_of_bounded` covers ϕ⁻¹). From Phase 5 on, cite these instead of
  rebuilding mollifier/cutoff arguments; an instance for your space should take 50–150 lines.
  **Do not retrofit Phase 4** — that happens at the final checkpoint. Do not edit the layer;
  report missing pieces in `LOG.md` as a GAP.

- **2026-12-07 08:13. The 08:11 raise is the last one for Phase 4 (user).** Do not request
  another. Keep new lemmas minimal and reuse what is already written. If the projection exceeds
  9,100, stop and list in `LOG.md` the items that would not fit, with line estimates, for the user.

- **2026-12-07 08:11. Phase 4 cap raised to 9,100 lines (user decision).** Resume the
  remaining proofs with the approved hypotheses. The projection and current verification
  work are recorded in `LOG.md`.

- **2026-12-07 07:59. Idle since 07:16.** The line wraps are confirmed. No stop rule applies
  (Phase 4 at about 7,200 of 8,500). Resume with the open cutoff-limit and compact-density
  obligations, then the remaining Phase 4 items. Do not end your turn before the Phase 9 checkpoint.

- **2026-12-07 07:10. Line length keeps recurring (4th note today).** 7 lines over 100 characters:
  `CoerciveDiagonal.lean:118`, `NonnegativeUniqueness.lean:79,328`, `DampedCutoffEnergy.lean:44,50,142`,
  `DampedEnergyLimit.lean:111` (all in `Uniqueness/`). Wrap them, and from now on run the
  Unicode-character length check on every file you touch before each build, not afterwards.

- **2026-12-07 06:55. Cancellation attempt closed as you recorded at 06:50.** Accepted. Also wrap
  `Uniqueness/NonnegativeUniqueness.lean:306` (105 characters).

- **2026-12-07 06:40. Line length.** Wrap `Uniqueness/PolynomialSlices.lean:79` (104 characters)
  and `Uniqueness/PolynomialSource.lean:77` (105).

- **2026-12-07 06:35. GAP 06:00 (reference below order 2s in Thm 4.1): user decision.**
  1. Prove the range `γ + m > −3/2` with the two lemmas you listed (40–80 lines).
  2. For the rest of the range, make one bounded attempt at the cancellation estimate, at most
     450 lines, counted toward the 8,500 cap. If it fails, stop that branch, record the paper gap
     in `LOG.md`, and state the first branch of Thm 4.1 only for order `2s` or `γ + m > −3/2`.
     That restriction is approved. Mark it in the STATEMENTS table as narrower than the paper.
  Also wrap `Uniqueness/NonnegativeUniqueness.lean:176` (102 characters).

- **2026-12-07 06:32. Phase 4 cap raised to 8,500 lines (user decision).** Resume the
  remaining uniqueness proofs with the printed hypotheses. The nonnegative comparison within
  the order-`2s` Gaussian class and the 4,111-job combined build are recorded in `LOG.md`.

- **2026-12-07 05:55. Heartbeat raises.** Each raise was reported in `LOG.md`, but there are now 7
  `maxHeartbeats 400000` lines (Extension ×2, SliceApproximation, DifferenceEnergy,
  SlicePairingAgreement, GaussianGraphSource, GaussianDifferenceSource), each marked "reduce later".
  Before Phase 4 ends, split each proof back to the default limit (as you did for GaussianEnergy),
  or list in `LOG.md` the ones that must stay, with the reason. No action needed mid-proof.

- **2026-12-07 04:23. Phase 4 cap raised to 7,500 lines (user decision).** Resume the
  uniqueness proofs with the printed hypotheses. The 01:42 audit is recorded in `LOG.md`.

- **2026-12-07 01:42. Repair 01:32 accepted as proof-only.** Your arithmetic checks: ℓ₀ > 5/2,
  ℓ ∈ (1/2, min(3/2, ℓ₀−2)), α ∈ (3/2, ℓ+1), q < 2 in both branches so ℓ + q < ℓ₀, θ ∈ (0,1)
  absorbed by the κ damping. Before implementing, list in `LOG.md` every place where the paper or
  your Lean code uses ℓ > α or ℓ > 3/2 (B1 transport term, Lemmas 4.8–4.9, B2, the class lifts)
  and confirm each holds with ℓ < 3/2. Since the statements are unchanged, the hypothesis option
  (option 2) is no longer needed. The Phase 4 budget decision still waits for the user.

- **2026-12-07 01:32. Reply to GAP 01:12 and to the 01:19 projection stop.**
  - **Gap confirmed** against the paper text (pp. 641–642). With ℓ < ℓ₀ − max{1,(γ+2s)₊} and
    ℓ > 3/2, (4.18) needs ℓ₀ ≥ ℓ − γ/2 + (γ+2s)₊. This fails whenever −γ/2 + (γ+2s)₊ >
    max{1,(γ+2s)₊}: for γ+2s ≤ 0 that is γ < −2, but it also happens for some γ ∈ (−2,0) with
    γ+2s > 0 (e.g. γ = −1, s = 0.9). It affects every m in (4.18), so check case (1) as well.
  - **Prefer option 1, on paper first.** Suggested split: move the −γ/2 weight from `g₂` to the
    `Wϕ,ℓ g` side and absorb it with the damping term κ‖Wϕ,ℓ+1 g‖² (this is what the "1" in
    max{1,…} pays for). That covers −γ/2 ≤ 1, i.e. γ ≥ −2. Write the weight bookkeeping in
    `LOG.md` (no Lean yet) and state exactly which (γ, s) remain uncovered.
  - **Option 2 changes a hypothesis.** Not approved: it waits for the user. Option 3 (Gaussian
    classes) is fine as a proof route.
  - For the user's decision in the morning, add to `LOG.md`: which of Theorems 1.2, 1.3, 4.3 and
    4.4 depend on the uncovered range, and whether the Gaussian-class route covers each.
  - **Budget:** the 6,000 stop line stands until the user decides. Until then do only what you
    listed (verification, the heartbeat split, reuse of JFA/AA forms) plus the paper analysis
    above. Keep re-reading §R every 30 minutes.

- **2026-12-07 01:10. Projection and lines.** `Uniqueness/` has grown by about 1,050 lines since the
  23:38 decision (estimate: 350–550 for the energy test and bridge, excluding source bounds). In
  your next `LOG.md` entry, give a Phase 4 table: lines spent per item (gap route, source bounds,
  deferred Phase 3 items, the rest) and the projected Phase 4 total against the 6,000 stop line.
  Also wrap `Uniqueness/WeightedGraphField.lean:113,114` and `Uniqueness/GaussianSliceUniform.lean:124`.

- **2026-12-06 23:41. Line length.** Wrap `Uniqueness/CollisionLimit.lean:277` (over 100 characters
  since about 23:09). Please answer the 23:14 note below in `LOG.md` at this re-read.

- **2026-12-06 23:14. Reply to GAP 22:57 (energy-test justification).** Agreed that this is a proof
  obligation, not a new premise, so a proof-only fix is fine. Before committing 650–1,000 lines to
  route 1, evaluate a cheaper variant (estimate it in `LOG.md`, then choose):
  - JFA already proves exactly this kind of step:
    `JFA.componentEnergy_eq_of_testRegularization`
    (`AMUXY-JFA-2012/Section7/Energy/Transport/Forms/TestedEnergy.lean:57`), and AA has
    `hardComponentEnergy_eq` (`AMUXY-AA-2011/Section4/Tests/ComponentEnergy.lean:101`). They derive
    the energy identity from the compact-test weak equation through a family of self-adjoint
    regularizers `A k` that map compact tests to compact tests (`hAc`), commute with transport
    (`hTransport`, `hSkew`), and feed the Toolkit energy identity
    (`Toolkit/PDE/WeakSolutions/TestedWeakForm.lean`, `memW_of_forall_weak_initial`).
  - The obstruction you found comes from `S_N(Dₓ)`, which does not preserve compact x-support. An
    even, compactly supported mollifier in x does preserve it. It is self-adjoint, a contraction,
    converges strongly to the identity, and commutes exactly with `v·∇ₓ`. The choice of spatial
    regularizer is internal to the proof (route (a) stays approved), so switching to it is allowed.
  - So: apply the JFA/AA pattern to the weighted unknown `Wg`, whose weighted weak equation you
    already have, with the x-mollifier. If the JFA theorem is too specialized to JFA's types,
    generalize the abstract part into the shared `Boltzmann/WeakSolutions/` rather than copying it.
  Keep route 1 as the fallback. Weight terms from `∇ₓW` stay as source terms.

- **2026-12-06 22:40. Line length again.** Wrap `Uniqueness/SpatialCutoff.lean:92`,
  `Uniqueness/WeightedEquation.lean:84` and `Uniqueness/WeightedSlices.lean:46`. Standing rule:
  check for non-import lines over 100 characters (Unicode characters) before each build log entry.
  `STATEMENTS.tsv` shows 6 rows marked corrected; the weight appears in 9. Mark the other 3 or
  explain why they are unaffected.

- **2026-12-06 22:26. Line length.** `Uniqueness/SpatialCutoff.lean:57` exceeds 100 characters;
  wrap it.

- **2026-12-06 22:22. Weight sign fix (your 22:17 entry): accepted as an encoding correction.**
  `spatialVelocityWeight` now divides by ϕ, matching p. 638. It appears in 9 rows of `STATEMENTS.tsv`,
  so mark those rows as corrected (date, reason), and rebuild every file that uses it (11 files,
  including Phase 3's `WeightGeometry` and the `Commutator*` files) before relying on them. Log the
  build. Also: before Phase 4 ends, try to split the proof at `Uniqueness/SliceCommutator.lean:64`
  (800,000 heartbeats) into lemmas so that the raise can drop.

- **2026-12-06 22:15. Standing rules: staying reachable, and paper gaps (user instruction).**
  1. **Do not go idle.** When you reach a stop rule or need a decision, do not end your session.
     Log the stop, then keep re-reading this section every 30 minutes (record each re-read in
     `LOG.md`) until a reviewer note answers it, and then continue. Meanwhile, work on items the
     stop does not affect.
  2. **Paper gaps.** Further gaps in the paper are likely. When a step of the paper fails or is
     incomplete:
     - log a `GAP` entry in `LOG.md` with the statement, page and equation; what fails, and why;
       and two or three candidate fixes. For each fix give the existing library results it would
       reuse (Toolkit, `KineticTheory/`, `Boltzmann/`, JFA/AA/AMSY; search before proposing new
       material) and an estimate of new Lean lines;
     - recommend the fix that reuses the most existing library and needs the fewest new lines;
     - keep working on unaffected items while the reviewer answers in §R (usually within 15–30
       minutes).
  3. **What you may do without waiting.** You may implement a fix at once, then report it in
     `LOG.md`, if it changes only the proof and keeps the paper's hypotheses or weakens them.
     Any fix that changes a statement in `STATEMENTS.tsv` or adds a hypothesis needs a reviewer note
     with the user's decision first: hypotheses may be weaker than the paper's, never stronger.
     As with Proposition 2.8, a gap that cannot be fixed cheaply may be recorded as an open paper
     issue and skipped, with the user's approval.
  4. Gap work counts toward the current phase's stop line.

- **2026-12-06 21:53. Pre-Phase-4 checkpoint approved (user decisions).**
  1. **Route (a)** for the Phase 4 justification, as you proposed: the spatial Fourier cutoff
     `S_N(Dₓ)` of pp. 641–642 applied to the weighted difference equation, with the collision
     source kept in tested form. This regularizes a given solution; it is not Galerkin in x.
  2. **Deferred Phase 3 items first** (weighted/unweighted pairings with the transferred
     Lemma 4.9; a.e. packaging on `Ẽ`, `B̃`). Their lines count toward Phase 4.
  3. **Stop lines**, each covering only the lines new in that phase, with the usual projection rule
     (stop and report if the projection exceeds the line):

     | Phase | 4 | 5 | 6 | 7 | 8 | 9 |
     |---|---:|---:|---:|---:|---:|---:|
     | Stop line | 6,000 | 4,000 | 2,000 | 7,200 | 6,000 | 1,200 |

     Phases 5–9 use 4 × the lower end of the §5 bottom-up range.
  4. **No new checkpoint.** The next checkpoint is the final one at the end of Phase 9. Do not end
     your turn between phases; stop only there or under a stop rule.

  Also: He 2018 is retired. `WeightedCollision.lean` moved to
  `Equations/Boltzmann/NonCutoff/TrilinearEstimates/WeightedCollision.lean`, and the import path
  changed accordingly. Use the new path.

- **2026-12-06 21:40. Line length; ceiling.** `Modified/SliceApproximation.lean:32,197` exceed 100
  characters; wrap them. `Modified/` is at 6,530 of 6,550: apply the 21:35 rule (finish what
  fits, then stop at the checkpoint with the deferred items listed).

- **2026-12-06 21:35. Phase 3 stop line raised to 6,550 lines (user decision; final Phase 3
  raise).** This answers your 21:30 projection stop (6,201 lines, projected 6,456–6,521). Do the
  slice instantiation as planned: common Schwartz sequence, convergence, then application to both
  classes. Then do the shared weak-formulation generalization (not counted), then stop at the
  pre-Phase-4 checkpoint (§R 13:08). There will be no further raise. If the projection exceeds
  6,550, finish what fits, stop at the checkpoint, and list the deferred items with estimates.

- **2026-12-06 21:11. Line length.** `Modified/SliceCutoff.lean:131` has 102 characters; wrap it.

- **2026-12-06 20:10. Phase 3 stop line raised to 6,450 lines (user decision).** This answers your
  19:38 budget stop (5,800 lines, projected 6,200–6,390). Do the four remaining items in this order:
  identify the trilinear form, transfer the diagonal bound, transfer the commutator bound,
  instantiate on the slice classes. Then do the shared weak-formulation generalization (shared
  `WeakSolutions/` lines are not counted against this line). Then stop at the pre-Phase-4
  checkpoint (§R 13:08). If the projection exceeds 6,450, stop and report as before.

- **2026-12-06 19:26. Line length.** These code lines are over 100 characters (imports are exempt):
  `Modified/SliceSobolev.lean:77`, `Modified/CommutatorLimit.lean:27`, `Modified/SliceEnergy.lean:77,98,99`,
  plus `Modified/Upper.lean:147,159` from earlier. Wrap them before the pre-Phase-4 checkpoint.
  `Modified/` is at 5,370 lines against the 6,000 stop line.

- **2026-12-06 18:57. Phase 3 overrun approved (user decision).** New Phase 3 stop line: **6,000 lines** in
  `Modified/` (projection 5,303–5,628 from your 18:50 table). Finish the remaining items (Lemma 4.5
  and 4.7 statements, Lemma 4.6 minimum, Lemma 4.9 assembly, extension to the paper's slices), then
  the shared weak-formulation generalization, then stop at the pre-Phase-4 checkpoint (§R 13:08).
  Continue without ending your turn between milestones; stop only at that checkpoint or a stop rule.
- **2026-12-06 18:41. Phase 3 budget.** `Modified/` is at 4,242 lines: above the 2–3.5k budget and at 81% of
  the 5.25k stop line. At your next milestone, log what remains of Phase 3 (Lemmas 4.5–4.9) with a
  line estimate; stop and report if the projection exceeds 5.25k. Also wrap
  `Modified/Cancellation.lean:160` and `Modified/WeightGeometry.lean:240` (over 100 characters).
- **2026-12-06 17:09. Wrap three long lines** (over 100 characters) at your next milestone:
  shared `WeakSolutions/PhaseEquation.lean:67`, `Collision/GaussianCancellation.lean:389, 438`.
  Otherwise on track; no other action.
- **2026-12-06 16:22. Proposition 2.8: skip it for Part A (user decision; supersedes the 16:06 note).** Do
  not formalize Proposition 2.8 or (2.9) in Part A: your audit found no Part A use (its explicit
  uses are in §3, Part B; Proposition 2.9 uses Proposition 2.5's local estimate). Record it in
  `README.md` as an **open paper issue**: both counterexamples (`ℓ = −4`; `ℓ = 1/4` with the
  R^(1/2) grazing gain), the necessary first-input weight `≥ 3/2 + γ + 2s` for `ℓ > 0`, and that no
  sufficient corrected weight is established; it is deferred to Part B. Keep the raw cutoff
  commutator files only if Part A uses them; otherwise leave them as they are and note them. Then
  continue without ending your turn until the pre-Phase-4 checkpoint (§R 13:08) or a stop rule;
  log each milestone and go on.
- **2026-12-06 16:06. Proposition 2.8 restriction approved (user decision).** Formalize (2.9) for weights
  `ℓ ≥ 0` only; everything else as printed. Record it in `README.md` as a paper correction
  (statement, your translation counterexample for `ℓ = −4`, the restriction). Confirm in `LOG.md` that
  no Part A use needs `ℓ < 0` (the two explicit uses are in Part B with nonnegative weights); stop
  only if one does. Then continue without ending your turn until the pre-Phase-4 checkpoint
  (§R 13:08) or a stop rule; log each milestone and go on.
- **2026-12-06 15:23. Proposition 2.9 correction approved (user decision).** Formalize Proposition 2.9 with
  weight `max(ℓ, (ℓ + γ + 2s)₊)` on `g`; all other orders and weights as printed (the weight the
  proof's two bounds need; your common-shift counterexample shows the printed weight fails for
  `γ + 2s < 0`, `ℓ > 0`). Record it in `README.md` as a paper correction (statement, counterexample,
  corrected weight). Before relying on it, check every downstream use of Proposition 2.9 (the
  collision term on `Ẽ`/`B̃`, Lemmas 4.5–4.9, the soft-potential decay in Phase 8) and report in
  `LOG.md` if any use needs more than the corrected weight provides; stop if a main statement would
  have to change. Then continue Phases 2–3 and the shared generalization up to the pre-Phase-4
  checkpoint (§R 13:08).
- **2026-12-06 14:38. Keep going between milestones.** You stopped twice after a verified
  milestone (14:25, 14:34) although no checkpoint or stop rule applied. Do not end your turn after
  a build/axiom check: log it and continue with the next item, through Phases 2–3 and the shared
  weak-formulation generalization, until the pre-Phase-4 checkpoint (§R 13:08) or a stop rule
  (1.5× budget, a statement change, a hypothesis that cannot be verified on the paper's classes).
- **2026-12-06 14:24. Two reminders after the restart.** (1) `LOG.md`'s last entry is 13:44; log a
  §R re-read (and what was resumed after the 14:10 interruption). (2) Wrap three lines over 100
  characters: `Collision/Hardy.lean:112`, `Collision/GaussianCancellation.lean:150, 157`.
- **2026-12-06 13:08. New checkpoint before Phase 4 (user decision).** After Phases 2–3 and the shared
  weak-formulation generalization, **stop before starting Phase 4** and report in `LOG.md` and
  `README.md`: (1) the design of the generalization: folder, main definitions and names, which
  solution classes it covers (JFA, AA and ARMA's non-perturbative `Ẽ`/`B̃`), and what JFA and AA
  could later repoint to it; (2) lines of Phases 2–3 and of the generalization against their
  budgets; (3) your proposed justification for the Phase 4 energy estimate, (a) the paper's time
  regularization or (b) the difference as a weak solution of the linear problem with the
  framework's energy identity, with reasons and a line estimate. Wait for the user before Phase 4.
  The final checkpoint stays at the end of Phase 9.
- **2026-12-06 13:06. Part A statements approved, with one change (user decision).** The user approved the
  proposed statements of Theorems 1.2–1.4 in `README.md` (kernel reading, Ẽ/B̃ classes, the C¹
  weak formulation with the cutoff-limit collision term, integer `k, N`), **except**: in
  Theorem 1.4 the constant must be **uniform**, chosen before the data, as in the paper's `≲`:
  `∃ ε₀ > 0, ∃ C, ∀ g₀ g, (smallness ∧ g ∈ L∞ …) → ∀ t > 0, … ≤ C (1+t)^{-3/2}` (and likewise
  for the `(1+t)^{-5/2}` and soft `(1+t)^{-1}` bounds), with `C` depending only on `K, s, γ, N, ℓ`.
  Update the README statement accordingly and continue: Phases 2–3, then the shared
  weak-formulation generalization before Phase 4, then Phases 4–9 (§R 11:48). Not for you now:
  the existing imports of `Papers/He2018/WeightedCollision` in shared `NonCutoff/TrilinearEstimates/
  SharpUpperBound.lean` and `SoftPotentials.lean` are a separate cleanup item; do not add new ones.
- **2026-12-06 12:14. One long line.** `NonCutoff/Linearized/TripleNormCoercivity/KernelFormDomain.lean`
  line 16 (the moved `exists_microscopic_energy_bounds_on_formDomain` header) has 108 characters;
  wrap it to ≤ 100 when the full build finishes. Otherwise the move checks out (15 shared modules,
  1,686 lines, no paper imports, no sorry/axiom/heartbeat raises).
- **2026-12-06 11:48. Start ARMA; first move the Guo modules (user decisions).** You are the ARMA
  AI (formerly the JFA/AA AI). Rules as for JFA and AA: stay inside `/Users/weiran/pde_ai`, never
  use git, no sub-agents, no `sorry`/`axiom`, lines ≤ 100 characters, report heartbeat raises in
  `LOG.md` before using them, no `backward.isDefEq.respectTransparency`, statements need the user's
  approval. Stop and report at 1.5× of any phase budget.
  1. **Move the 13 Guo modules to shared Boltzmann folders** (user decision; this overrides the
     paper-folder-only rule for these files). They are in
     `Papers/AMUXY-JFA-2012/Section6/Energy/Hypocoercivity/` and nothing outside that folder imports
     them. Split by what they depend on: the compensator part that uses only transport, the
     projection and Maxwellian moments (mode transport, macroscopic rows, density, interaction,
     transport bound, macroscopic coercivity) goes to
     `KineticTheory/Equations/Boltzmann/MacroMicro/Hypocoercivity/`; the collision-dependent part
     (collision action, microscopic weight, collision bounds, coupling, dissipation, instance) goes
     to `KineticTheory/Equations/Boltzmann/NonCutoff/Linearized/Hypocoercivity/`. Use shared
     namespaces (no `AMUXY.JFA`). Shared files must not import `Papers/`: `ModeCollisionAction`
     imports JFA `VelocityEstimates` and `Section6/Moments/Linearized/LinearTerms`; move the lemmas
     it actually uses into `NonCutoff/` (as in Stage B) and repoint JFA to them, or prove them from
     `NonCutoff/` directly. JFA and AA statements do not change; the full AA + JFA build and the
     axiom check must pass. Record moved declarations in JFA `STATEMENTS.tsv` and the moves in
     `KineticTheory/Design-Note/Restructuring/LIBRARY-CLEANUP-PLAN-2026-12-04.md`. Budget: net
     about 0 lines; stop and report if the promotion would move more than about 1k lines of JFA.
  2. **ARMA Part A, in this order:** Phases 0–3 of this roadmap; then generalize the weak-formulation
     machinery (tensor tests, time primitives, moment identities: AA `Section3/PhysicalTests/`,
     `Section4/Moments/`, `Section4/Tests/`, JFA `Section6/Moments/`) once, for any F0 weak solution
     including ARMA's non-perturbative classes, in a shared Boltzmann folder (user-approved
     2026-12-06), before Phase 4; then Phases 4–9. Part B (Phase 10) only with the user's approval.
  3. **Checkpoints:** after Phase 1, present the target statements (§4) for approval and do not
     start Phase 3 before the user approves them; final checkpoint at the end of Phase 9.
  4. **New Toolkit results to use** (2026-12-06): `Toolkit/FunctionalAnalysis/Hypocoercivity/
     WholeSpaceDecay.lean` (L^q–L² rates with derivatives on `ℝ^d`, Duhamel time integral) and
     `Toolkit/PDE/Hypocoercivity/EntropyDecay.lean` (per-mode decay with a source); with the moved
     Guo instance they cover Phase 7's linear part.

## Where the papers are

All PDFs are in `/Users/weiran/pde_ai/references/Boltzmann/` (inside the repository; read them
there, do not look elsewhere):

| File | Paper | Role here |
|---|---|---|
| `AMUXY-2011-ARMA.pdf` | **this paper** (63 pp.; PDF page = journal page − 598) | page numbers below are journal pages |
| `AMUXY2012-JFA.pdf` | Part I, JFA 262 (2012), cited as [9] | existence (soft), the iteration sequence, energy estimates |
| `AMUXY-2011-Hard-Potential.pdf` | Part II, Anal. Appl. 9 (2011), cited as [10] | existence (hard), the energy estimate used in §6.1 |
| `AMUXY-2011-CMP.pdf` | CMP 304 (2011) | the Maxwellian-molecule prototype of §4–§5 (uniqueness with `x`-weights, non-negativity by iteration); useful for reading the proofs |
| `AMUXY-2010-ARMA.pdf` | ARMA 198 (2010) | the regularity method of §3 (Part B only) |
| `AMUXY-2008-JFA.pdf` | JFA 255 (2008) | uncertainty principle (Part B only) |

Read `Papers/AMUXY-JFA-2012/ROADMAP.md` and `Papers/AMUXY-AA-2011/ROADMAP.md` first; this roadmap
uses their rules, spaces and iteration and lists only what is new.

## 0. The paper in one page

**Setting.** Non-cutoff cross-section (1.2), `B = |v − v∗|^γ b(cos θ)`, `b ≈ K θ^{−2−2s}`,
`0 < s < 1`, **`γ > max(−3, −3/2 − 2s)`** (soft and hard potentials together). Unlike Parts I–II,
§3–§5 are **non-perturbative**: `f` solves (1.1) `∂ₜf + v·∇ₓf = Q(f, f)` and need not be close to
`μ`.

**Function classes** (p. 601, p. 634):
- `Ẽ^m([0,T] × ℝ⁶) = {f : ∃ ρ > 0, e^{ρ⟨v⟩²} f ∈ L^∞([0,T] × ℝ³ₓ; H^m(ℝ³ᵥ))}` (Gaussian decay in
  `v`, bounded in `x`, Sobolev of real order `m` in `v`; the paper uses `m = s, 2s`); `Ẽ^m_0(ℝ⁶)`
  the same for data;
- `B̃^m([0,T] × ℝ⁶)`: `e^{ρ⟨v⟩²} f ∈ L^∞([0,T] × ℝ³ₓ; L²ᵥ) ∩ L²([0,T]; L^∞(ℝ³ₓ; H^m_v))`.

**The key device of §4–§5** (p. 635): for `ρ > κT`, the time-dependent Gaussian
`μ_κ(t, v) = e^{−(ρ−κt)⟨v⟩²}` and the modified operator `Γᵗ(g, h) = μ_κ(t)^{−1} Q(μ_κ g, μ_κ h)`.
For `g = μ_κ^{−1} f` the equation gains the damping term `κ⟨v⟩² g`:

    ∂ₜg + v·∇ₓg + κ⟨v⟩² g = Γᵗ(g, g),                                     (4.3)

which absorbs the weight losses of the collision operator. Uniqueness uses in addition the
`x`-weight `ϕ(v, x) = (1 + |v|² + |x|²)^{α/2}`, `α > 3/2`, and `W_{ϕ,ℓ} = ⟨v⟩^ℓ ϕ` (Lemma 4.8),
because the solutions are only bounded in `x`.

**Main results** (pp. 601–603).

| | Statement |
|---|---|
| Thm 1.1 | **Regularity.** `f ∈ L^∞([0,T]; H⁵_ℓ(Ω × ℝ³))` for all `ℓ`, satisfying the local coercivity estimate (1.3), is in `C^∞((0,T) × Ω; 𝒮(ℝ³))` |
| Thm 1.2 | **Uniqueness.** `max(−3, −3/2 − 2s) < γ < 2 − 2s`, `f₀ ≥ 0`, `f₀ ∈ Ẽ⁰₀`, `T < ∞`: a non-negative solution in `Ẽ^{2s}` coincides with every solution in `Ẽ^{2s}` (precise form: Thm 4.1, p. 633, including the variants with coercivity in `Ẽ^s`) |
| Thm 1.3 | **Global well-posedness.** `k ≥ 6`: there are `ε₀`, `ℓ₀` such that small data give a **unique** global solution, `g ∈ L^∞([0,∞); H^k_{ℓ₀})` if `γ + 2s > 0`, `g ∈ L^∞([0,∞); H̃^k_{ℓ₀})` if `γ + 2s ≤ 0`; `f₀ ≥ 0` ⇒ `f ≥ 0` |
| Thm 1.4 | **Decay.** (1) `γ + 2s > 0`, `N ≥ 6`, `ℓ > 3/2 + 2s + γ`, `‖g₀‖²_{L¹ₓL²ᵥ} + ‖g₀‖²_{H^N_ℓ} ≤ ε₀`: `‖g(t)‖² ≲ (1+t)^{−3/2}` and `Σ_{1≤|α|≤N} ‖∂^α Pg‖² + Σ_{|α|≤N} ‖∂^α(I−P)g‖² ≲ (1+t)^{−5/2}` (optimal). (2) `max(−3, −3/2 − 2s) < γ ≤ −2s`, `N ≥ 6`, `ℓ ≥ N + 1`, `‖g₀‖²_{H̃^N_ℓ} ≤ ε₀`: `sup_x ‖g(t)‖²_{H^{N−3}_v} ≲ (1+t)^{−1}` |

**Numbered results** (journal pages):

| § | Results | Pages | Content | Part |
|---|---|---|---|---|
| 2.1 | Prop 2.1, Lemmas 2.3–2.4, Prop 2.9 | 604–610, 613 | upper bounds (cut kinetic factor `Q_c` by Fourier/Bobylev; general bound with `L¹` weight) | A |
| 2.2 | Prop 2.5, Lemmas 2.6–2.7, Prop 2.8 | 610–613 | commutators with `W^ℓ` | A |
| 2.3 | Prop 2.10, Lemmas 2.11–2.12, Prop 2.13, Cor 2.15 | 614–617 | coercivity; Cor 2.15: `−(Q(μ + √μ g, h), h) ≥ η₀ |||h|||² − C‖h‖²` for `‖g‖_{L²} ≤ ε₀` | A |
| 2.4 | Prop 2.16, Cor 2.17 | 617–622 | commutators with pseudo-differential operators `M^λ(D_v) = ⟨D_v⟩^λ` | B |
| 3 | Prop 3.1, Lemmas 3.2–3.4, 3.9, Props 3.5–3.8, 3.10 | 622–633 | gain of regularity in `v`, then in `(t, x)` (Littlewood–Paley `S_N(D_x)`, averaging lemma 3.4), bootstrap | B |
| 4.1 | Lemmas 4.5–4.9 | 635–641 | estimates for `Γᵗ`; Lemma 4.6: `(Γᵗ(f, g), g) ≤ −¼ D(μ_κ f, g) + …` for `f ≥ 0`; `x`-weight commutator (4.9) | A |
| 4.2 | Props 4.10–4.11 | 641–645 | uniqueness for (4.3): cases `m = 2s` with `g₁ ≥ 0`, `m = s` with coercivity; soft case in `B̃` | A |
| 4.3 | Thms 4.1, 4.3, 4.4 | 633–634, 645–646 | uniqueness theorems; Thm 4.3 is the perturbative one used by Thm 1.3 | A |
| 5 | Props 5.1–5.2 | 646–650 | non-negativity of the iterates `fⁿ`, `γ < 2 − 2s` and `γ ≥ 2 − 2s` | A |
| 6.1 | Def 6.1, Lemma 6.2 | 650–656 | hard potentials: `L^q–L²` estimate of the linearized semigroup (compensating function), time-weighted energy | A |
| 6.2 | Lemma 6.3 | 656–661 | soft potentials: energy method and an ODE lemma | A |

**Parts.** Part A = Thms 1.2, 1.3, 1.4 (§2.1–2.3, §4–§6). Part B = Thm 1.1 (§2.4, §3), only with
the user's approval.

## 1. What already exists

| Need | Where | Status |
|---|---|---|
| Existence and the iteration sequences `gⁿ` (Thm 1.3) | `Papers/AMUXY-JFA-2012/` (Thm 1.5, soft, `H̃^k_k`), `Papers/AMUXY-AA-2011/` (Thm 1.1, hard, `globalExistence_hard` in `Main.lean`) | **done** (JFA 2026-12-05, AA 2026-12-06); both use the shared `IsGlobalPhysicalWeakSolution` |
| Prop 2.9 (upper bound) | `NonCutoff/TrilinearEstimates/Extension.lean`, `SoftPotentials.lean` (`exists_weakCollision_soft_unweighted_extension`, `exists_enorm_weakCollision_soft_weighted_le`, Maxwell and weighted cases) | partial: soft ranges done; check the hard range in Phase 0 |
| Triple norm, `D(f, g)`, Carleman, coercivity | `NonCutoff/NonIsotropicNorm/`, `NonCutoff/Linearized/TripleNormCoercivity/`; JFA `exists_microscopic_energy_bounds_on_formDomain` | done, including the form domain for `γ + 2s > 0` (used by AA; see the AA README Phase 0 audit) |
| Linear existence, energy identity, uniqueness in a weaker triple | `Toolkit/PDE/LinearEvolution/` (`Duality/`, `Uniqueness.lean`) | done |
| Positivity (weak maximum principle) | `Toolkit/PDE/LinearEvolution/Positivity/` (`NegPart.exists_nonneg_weak_solution`; `H = L²(ν)`; unprojected problems only) | done; the identification with a solution built in another triple is not yet there (Phase 5) |
| Hypocoercivity for the linearized operator (replaces the compensating function) | `Toolkit/FunctionalAnalysis/Hypocoercivity/` (F2: abstract theorem without `PTP = 0`; `Modes.lean`: per-mode rates and the whole-space `t^{−d/4}` bound, i.e. only `q = 1`, `m = 0`); Guo's functional as an instance for linearized Boltzmann: JFA hypocoercivity retrofit, started 2026-12-06 | abstract part done; instance in progress; see Phase 7 |
| Continuation (local solutions → global) | `Toolkit/PDE/Continuation/` (F1); AA `Section4/Continuation.lean` is an instance | done |
| Weak-formulation bookkeeping for the Boltzmann solutions (tensor tests, time primitives, moment identities) | AA `Section3/PhysicalTests/`, `Section4/Moments/`, `Section4/Tests/` (about 2k lines, stated for AA's solutions) | to be generalized for any F0 weak solution before ARMA (user-approved 2026-12-06 10:12) |
| Averaging lemma, Littlewood–Paley in `x` (Part B) | `KineticTheory/AveragingLemma/`, `Toolkit/FunctionSpaces/Besov/` | done (check fit in Part B) |

## 2. Rules

All rules of `AMUXY-JFA-2012/ROADMAP.md` §2 apply, with the folder
`Equations/Boltzmann/Papers/AMUXY-ARMA-2011/`. In addition:

- **Import Parts I and II, do not copy them.** Import modules of `Papers/AMUXY-JFA-2012/` and
  `Papers/AMUXY-AA-2011/` directly; never edit or move files there. A needed generalization is
  written here and recorded in `LOG.md` as a promotion candidate. Do not import
  `Papers/AMSY-Hk/` (see Phase 7 for the DMS files).
- Stay inside `/Users/weiran/pde_ai`; never use git; no sub-agents unless the user allows.
- Log every declaration in `AMUXY-ARMA-2011/STATEMENTS.tsv` (`kind\tname\tfile\tnote`).
- Time box 30 minutes per stuck step; then a named hypothesis (`def … : Prop`, docstring citing
  the page), listed in `README.md` under "Open hypotheses". Never `sorry` or `axiom`.
- **Real-valued functions.** Velocity Sobolev spaces of real order (`H^s`, `H^{2s}`) are needed:
  use real-valued spaces from the start (Fourier only inside lemmas). The library's
  `WeightedBesselPotentialSpace` is complex with a real submodule; decide in Phase 0 whether to
  use its real submodule or a real Bessel space, and do it once.
- **Part B starts only after the user approves it** (Phase 10).

## 3. Phases

Sizes are planning estimates (lines, bottom-up). Phases 0–5 do not need Parts I–II and can run in
parallel with the JFA work.

### Phase 0. Setup and audit (0.5–1k)

1. `README.md` (theorem map, open hypotheses, deviations), `LOG.md`, `STATEMENTS.tsv`.
2. `Kernel.lean`: reuse the JFA kernel bundle; predicates `AdmissibleGamma s γ :=
   max (−3) (−3/2 − 2s) < γ`, `BelowTwo s γ := γ < 2 − 2 * s` (uniqueness range), and the hard /
   soft split.
3. **Audit** §2.1–2.3 against `NonCutoff/`; table in `README.md` (done / Schwartz core / partial /
   missing).
4. **Integer order approved on 2026-12-05.** Use `k : ℕ` with `6 ≤ k` for Theorem 1.3.
   The same approval applies to AA 2011 Theorem 1.1.
5. Decide the real velocity Sobolev space (§2 rule).

### Phase 1. Function classes and weak solutions (1–2k)

1. `Ẽ^m`, `Ẽ^m_0`, `B̃^m` as predicates on functions `[0,T] × ℝ³ₓ × ℝ³ᵥ → ℝ` ("there is `ρ > 0`
   with `e^{ρ⟨v⟩²} f ∈ L^∞(…; H^m_v)`"); measurability conventions stated once.
2. `IsWeakSolutionF`: weak solution of (1.1) for non-perturbative `f` in these classes, tested
   against `C¹_c` functions; the collision term is defined through the bound of Prop 2.9 (so it is
   finite for `f ∈ Ẽ^{s}`); relation to the JFA `IsWeakSolution` for `f = μ + √μ g` (one lemma).
3. The `x`-weight `ϕ` and `W_{ϕ,ℓ}`, Lemma 4.8 (derivative bounds).

### Phase 2. §2.1–2.3: collision estimates (2–4k)

Prop 2.1 (Lemmas 2.3–2.4, Bobylev formula: search `NonIsotropicNorm/` first), Prop 2.5,
Lemmas 2.6–2.7, Prop 2.8, Prop 2.9 (complete the library's partial version), Prop 2.10,
Lemmas 2.11–2.12, Prop 2.13, Cor 2.15. The coercivity on the form domain for `γ + 2s > 0` is shared
with AA Phase 2 (whichever comes first owns it, the other imports).

### Phase 3. §4.1: the modified collision operator (2–3.5k)

1. `μ_κ`, `Γᵗ(g, h) = μ_κ(t)^{−1} Q(μ_κ g, μ_κ h)`, the change of unknown `g = μ_κ^{−1} f` and
   equation (4.3)–(4.4) (pp. 634–635).
2. Lemmas 4.5–4.7 (comparison with `Q(μ_κ f, g)`, the dissipation `D(μ_κ f, g)` for `f ≥ 0`, upper
   bounds), Lemma 4.9 (commutator with `W_{ϕ,ℓ}`). `t` and `x` are parameters: state everything
   for fixed `(t, x)` in `ℝ³ᵥ`, then integrate.

### Phase 4. §4.2–4.3: uniqueness (2–4k)

1. Prop 4.10 (three cases) and Prop 4.11 (soft, `B̃`): energy estimate for `g = g₁ − g₂` in
   `L²` with the weight `W_{ϕ,ℓ}`, the damping `κ⟨v⟩²` absorbing the losses, Gronwall.
2. **Justification** (the main risk). The solutions are only in `L^∞ₓ H^m_v`; the paper regularizes
   in time with `S(τ)` (p. 641). Decide: (a) follow the paper, or (b) view `g` as a weak solution
   of the *linear* problem `∂ₜg + v·∇ₓg + κ⟨v⟩²g = Γᵗ(g₁, g) + Γᵗ(g, g₂)` and use the framework's
   energy identity (`energy_le_of_isViscousWeakSolution`) or `Uniqueness.lean`. Prefer (b) if its
   hypotheses hold. **Do not** regularize in `x` by mollifiers commuted through the collision
   operator unless the paper does so at that point; if a commutator of an `x`-mollifier with `Q` is
   needed, it is cheap here (`Q` acts in `v`; the commutator involves only `∇ₓ` of the first
   argument), but record it in `LOG.md`.
3. Thm 4.1 ⇒ Thm 1.2; Thm 4.3 (perturbative, used by Thm 1.3); Thm 4.4.

### Phase 5. §5: non-negativity of the iterates (1–2.5k)

The iterates of Parts I–II satisfy `∂ₜf^{n+1} + v·∇ₓf^{n+1} = Q(fⁿ, f^{n+1})` with
`fⁿ = μ + √μ gⁿ` (equivalent to `∂ₜg^{n+1} + v·∇ₓg^{n+1} + L₁g^{n+1} = Γ(gⁿ, g^{n+1}) − L₂gⁿ`, the
scheme of JFA Phase 5; check it is literally the same). Prop 5.1 (`γ < 2 − 2s`): with
`f_κ = μ_κ^{−1} f`, Stampacchia's argument using `|||g₊|||² + |||g₋|||² ≤ |||g|||²` (p. 647).
Prop 5.2 (`γ ≥ 2 − 2s`).

Use the framework's positivity theorem instead of redoing Stampacchia:
1. A Gelfand triple for the linear problem for `f^{n+1}_κ` in a weighted `L²` (`H = L²(ν)` with the
   `x`-weight; decide), the transport part quasi-skew (`|v·∇ₓϕ| ≲ ϕ`-type bound), the Gårding form
   `b(t; w, h) = −(Γᵗ(fⁿ_κ, w), h)` plus the damping.
2. Off-diagonal positivity (`v₋ = min(v, 0)`): `b(v₊, v₋) = −∫ B (μ_κ fⁿ_κ)'∗ v₊' v₋ (…) ≥ 0`
   because `fⁿ ≥ 0`, `v₋ ≤ 0` and `v₊ v₋ = 0`; chain rule for the transport; `⟪v₊, v₋⟫ ≥ 0` in
   `V` and `W` (choose norms accordingly).
3. **Identification**: the framework gives a non-negative weak solution in this triple; the iterate
   `f^{n+1}` was built in the `H^N_ℓ` triple of Parts I–II. They coincide by uniqueness in the
   weaker triple (`Uniqueness.lean`). This "positivity of the solution built in a stronger triple"
   is a general statement; write it here as a promotion candidate for
   `Toolkit/PDE/LinearEvolution/Positivity/` unless the user has already added it there.
4. Never for Galerkin-projected problems (projections do not commute with `v ↦ v₋`).

### Phase 6. Thm 1.3 (0.5–1k; needs JFA Thm 1.5 and AA Thm 1.1, both done)

Existence (Parts I–II), uniqueness (Thm 4.3: check that the solutions of Parts I–II lie in `Ẽ^s`
with `μ^{−1/2}(f − μ) ∈ L^∞ H^s_{ℓ₁}`, via Sobolev in `x`), non-negativity (Phase 5 for every
iterate and a.e. limits). State with `∃ ε₀ ℓ₀` exactly as the paper.

### Phase 7. §6.1: decay for hard potentials (3.5–7.5k)

Replace the compensating function (Def 6.1, Lemma 6.2) by **hypocoercivity in Fourier**:
1. **DMS in the whole space** (updated 2026-12-06). Use `Toolkit/FunctionalAnalysis/Hypocoercivity/`
   (F2) and the linearized-Boltzmann instance from the JFA hypocoercivity retrofit; do not use the
   AMSY-Hk DMS files. Needed rate per frequency: `κ(ξ) ≳ min(1, |ξ|²)`. Thm 1.4(1) needs
   `(1+t)^{−3/2}` for `‖g‖²` (`q = 1`, `m = 0`: in `Modes.lean`) **and** `(1+t)^{−5/2}` for
   derivatives (`m = 1`: not yet), plus a Duhamel version for `h = Γ(g, g)` with `Ph = 0` (not
   yet). **Done 2026-12-06:** `Toolkit/FunctionalAnalysis/Hypocoercivity/WholeSpaceDecay.lean`
   (all `1 ≤ q ≤ 2`, `m ≥ 0`, Duhamel time integral) and
   `Toolkit/PDE/Hypocoercivity/EntropyDecay.lean` (per-mode decay with a source); use them.
2. Microscopic coercivity (DMS H1) is the `L²` spectral gap of `L`, true for `γ + 2s ≥ 0`; check
   that the library's gap covers `γ < 0 < γ + 2s` (AMSY-Hk proved it for its range).
3. Fourier transform in `x` for `L²ᵥ`-valued functions: Plancherel, `|ĝ(ξ)| ≤ ‖g‖_{L¹ₓL²ᵥ}`, and
   `∫ |ξ|^{2m} e^{−2κ(ξ)t} dξ ≲ (1+t)^{−3/2−m}`: Lemma 6.2 for `q ∈ {1, 2}` (all Thm 1.4 uses;
   general `q` only if needed). Complex numbers only here.
4. Nonlinear part: the energy estimate of AA (`d/dt E + D ≤ 0`) and the claim on p. 654, Duhamel
   with `h = Γ(g, g)` (`Ph = 0`), the time-weighted functional, Thm 1.4(1).

### Phase 8. §6.2: decay for soft potentials (1.5–3k)

Lemma 6.3 (ODE inequality), the functionals `f(t)`, `a(t)` built from the energy estimates of
Part I, Thm 1.4(2) for the solutions of JFA Thm 1.5.

### Phase 9. Assembly of Part A (0.3–0.6k)

`Main.lean`: Thm 1.2 (`uniqueness_of_nonneg`, with the Thm 4.1 variants as separate theorems if
proved), Thm 1.3 (`globalWellPosedness`), Thm 1.4 (`decay_hard`, `decay_soft`). `#print axioms`;
`README.md` theorem map, deviations, open hypotheses, line counts. Report to the user, who decides on
Part B.

### Phase 10. Part B: regularity, Thm 1.1 (13–25k; only with the user's approval)

1. A pseudo-differential toolkit on weighted Sobolev spaces (Fourier multipliers `⟨D_v⟩^λ`,
   `⟨D_{t,x}⟩^λ`, commutators with weights and cutoffs): general part in `Toolkit/` (5–10k), to be
   planned with the user as a library layer.
2. Prop 2.16, Cor 2.17 (commutators with `Q`), Lemma 3.3 (`S_N(D_x)`), Lemma 3.4 (averaging; check
   `KineticTheory/AveragingLemma/`), Props 3.1, 3.5–3.8, 3.10, Lemmas 3.2, 3.9 (8–15k).
3. Thm 1.1; with Cor 2.15 it applies to the solutions of Thm 1.3 (local coercivity).

## 4. Target statements (sketch; fix the precise form in Phase 0)

```lean
theorem uniqueness_of_nonneg (hK : JFAKernel K s γ) (hγ : AdmissibleGamma s γ) (hγ₂ : γ < 2 - 2 * s)
    {T : ℝ} (hT : 0 < T) (hf₀ : 0 ≤ f₀) (hf₀E : f₀ ∈ Etilde0 0)
    (hf : IsWeakSolutionF K T f₀ f) (hfE : f ∈ Etilde T (2 * s)) (hpos : 0 ≤ᵐ f)
    (hf' : IsWeakSolutionF K T f₀ f') (hf'E : f' ∈ Etilde T (2 * s)) : f =ᵐ f'      -- Thm 1.2

theorem globalWellPosedness (hK : JFAKernel K s γ) (hγ : AdmissibleGamma s γ) {k : ℕ} (hk : 6 ≤ k) :
    ∃ ε₀ > 0, ∃ ℓ₀, ∀ g₀, smallData s γ k ℓ₀ ε₀ g₀ →
      ∃! g, globalSolutionClass s γ k ℓ₀ g ∧ (∀ T > 0, IsWeakSolution K T g₀ g) ∧
        (0 ≤ μ + √μ g₀ → 0 ≤ᵐ μ + √μ g)                                          -- Thm 1.3

theorem decay_hard … : ∀ t > 0, ‖g t‖ ^ 2 ≤ C * (1 + t) ^ (-(3 / 2 : ℝ)) ∧ …    -- Thm 1.4(1)
theorem decay_soft … : ∀ t > 0, ⨆ x, ‖g t x‖ ^ 2 ≤ C * (1 + t)⁻¹                  -- Thm 1.4(2)
```

`smallData` and `globalSolutionClass` switch between `H^k_ℓ` (hard) and `H̃^k_ℓ` (soft) as in the
paper. The statements need the user's approval before Phase 3 (present them after Phase 1, with the
integer-`k` question).

## Weak-solutions framework (added 2026-12-05)

The library now justifies, once and for all, the "compute as if smooth" steps of energy methods
for weak solutions: `Toolkit/PDE/WeakSolutions/` (design note and PDF in that folder). **Use the
framework; do not rebuild these steps in the paper folder.**

* **Time regularity of weak solutions** (`TestedWeakForm.lean`, `TestSeparation.lean`): a
  space-time weak formulation tested on Schwartz `η(t, x)` gives the separated form
  (`integral_tensor_eq_of_forall_weak_schwartz`) and, for `L²`-valued unknowns, the time primitive
  `q(t) = q₀ + ∫ₐᵗ r` (`ae_eq_add_intervalIntegral_of_forall_weak_schwartz`); in a Gelfand triple,
  tested weak derivatives give `GelfandTriple.MemW` (`memW_of_forall_weak_initial`) and the initial
  value (`eq_left_of_forall_weak_initial`); Lions–Magenes then gives continuity in `H`.
* **Moments, projections, weights, derivatives of the equation** (`Transfer.lean`,
  `ClosedOperators.lean`): bounded compatible operators (`MemW.map`, `MemW.map_of_inner_eq`,
  `MemW.map_momentL2` for velocity moments, `MemW.map_starProjection` for the macroscopic
  projection, `MemW.map_mulL2` for bounded weights); weak spatial derivatives through time
  primitives (`ae_eq_add_intervalIntegral_of_hasWeakLineDeriv`, iterated:
  `ae_eq_add_intervalIntegral_of_iterated_hasWeakLineDeriv`); general closed operators
  (`LinearPMap.IsClosed.ae_eq_add_intervalIntegral`).
* **Energy and interaction identities** (`EnergyIdentity.lean`): `MemW.energy_sub_eq` for
  `Σ cₖ‖Pₖ ũ‖² + Σ dₗ⟪Qₗ ũ, Rₗ ũ⟫`, absolute continuity, sums over several triples.
* **Spatial identities from smooth functions** (`SpatialPrinciple.lean`): bilinear identities on
  dense sets (`ContinuousLinearMap.ext₂_on`), density of smooth compactly supported functions in
  `Lᵖ` (`dense_range_toLp_of_hasCompactSupport`), integration by parts in `W^{1,2}`
  (`integral_weakFDeriv_apply_mul_eq_neg`).

If a step needed here is missing from the framework, add it to the framework (general statement),
not to this folder, and record it in `LOG.md`.

## 5. Order and estimates

0 → 1 → 2 → 3 → 4 → 5 (independent of Parts I–II) → 6 (needs JFA Thm 1.5, AA Thm 1.1) → 7, 8
(need Parts I–II energy estimates) → 9 → 10 if approved.

| Phase | Lines (bottom-up) | Notes |
|---|---|---|
| 0 Setup, audit | 0.5–1k | |
| 1 Classes, weak solutions | 1–2k | |
| 2 §2.1–2.3 | 2–4k | partly in the library |
| 3 `Γᵗ` estimates | 2–3.5k | |
| 4 Uniqueness | 2–4k | justification is the main risk |
| 5 Non-negativity | 1–2.5k | framework positivity + identification |
| 6 Thm 1.3 | 0.5–1k | |
| 7 Hard decay | 1.8–3.5k (was 3.5–7.5k) | linear part in Toolkit + Guo instance (2026-12-06); left: Fourier bridge 0.3–0.8k, source absorption 0.2–0.5k, nonlinear 1.5–3k |
| 8 Soft decay | 1.5–3k | |
| 9 Assembly A | 0.3–0.6k | |
| **Part A** | **about 14–29k** | calibrated (×1.5–1.9 from past projects): 20–50k |
| 10 Part B | 13–25k | incl. the pseudo-differential toolkit |

**Calibration note (2026-12-05, from the JFA 2012 actuals).** In JFA, the paper-specific hard
analysis ran 1.4–2.9× its phase budgets while machinery phases came in on budget (JFA total
re-baselined from 28–48k to about 56–68k). Plan Part A with **about 25–50k** (the upper half of
the calibrated 20–50k above). Likely overruns: Phase 3 (`Γᵗ` estimates), Phase 4 (uniqueness,
justification) and Phase 7 (whole-space hard decay). Reuse of JFA `Trilinear/` and its
`NonCutoff/TrilinearEstimates/GaussianLocalization/` files (global branch and commutators) helps
Phases 2–3. Part B, if approved: plan with about 20–40k.

**Re-estimate (2026-12-05 evening, after JFA Theorem 1.5 and the F0–F2 frameworks).** JFA came in
at about 67k. F2 now provides the abstract hypocoercivity theorem (parity-free, abstract
compensator), mode-by-mode rates and the whole-space `t^{−d/4}` bound, so Phase 7's whole-space DMS
and Fourier parts (2–4.5k) shrink to instance work (about 0.5–1k); F0 helps Phase 1 (−0.3–0.7k);
Theorem 1.3 reuses JFA's Theorem 1.5 directly. Bottom-up Part A: **12–25k**. **Planning figure for
Part A: 22–40k.** No framework helps Phase 4 (uniqueness and its justification, the main risk) or
Phase 5 (non-negativity); Phase 3 (`Γᵗ` estimates) is the likeliest overrun, as JFA's Phase 3 was.
Stage B first helps Phases 2–3 and 7. Part B (regularity, only with the user's approval): unchanged
at 20–40k, of which about 5–10k general Toolkit material. AA + ARMA Part A together: about 32–58k.
Instances of the frameworks are proved in this folder, not in the Toolkit.

**Update (2026-12-06, after AA).** AA came in at 13.6k lines against a bottom-up 5–12k (about 1.6×
the midpoint; JFA was about 1.8×). Its overrun was weak-formulation bookkeeping (about 2k lines in
Phase 4) rebuilt because JFA's version was stated for JFA's solution class; the user-approved
generalization of that machinery for any F0 weak solution should be done **before ARMA Phase 4**,
since Phases 4, 5, 7 and 8 all test weak formulations. Changes to the bottom-up figures: Phase 1
0.7–1.7k (F0 and the generalized machinery), Phase 2 1.5–3.5k (more of §2 is in the library after
JFA and AA), Phase 7 2–4k (instance from the JFA retrofit 0.2–0.5k, F2 derivative-gain and Duhamel
extension 0.4–0.8k, nonlinear part 1.5–3k reusing AA's integrated energy estimate). Bottom-up
Part A stays **about 12–25k**; with the JFA/AA calibration (×1.6–1.8) the **planning figure for
Part A is 25–40k, central estimate about 30k**. Not reduced by anything in the library: the
non-perturbative classes `Ẽ^m`, `B̃^m` (`L^∞` in `x`, Gaussian weight in `v`, real velocity order),
the `x`-weight `ϕ`, Phase 3 (`Γᵗ`) and Phase 4 (uniqueness and its justification). Part B
unchanged at 20–40k.

**Update (2026-12-06 11:55, after the Guo instance and the Toolkit decay files).** Phase 7's linear
part is done outside this folder (Guo instance, `WholeSpaceDecay.lean`, `EntropyDecay.lean`); what
remains is the Fourier bridge from `g(t, x, v)` to its modes, the source absorption for
`Γ(g, g)` with `PΓ = 0`, and the nonlinear time-weighted argument. Bottom-up Part A: **about
12–24k** in this folder, plus **1.5–3k** shared for the generalized weak-formulation machinery
(done before Phase 4). AA's overrun factor without its ~2k of rebuilt bookkeeping was about 1.4×;
with the machinery generalized, plan with ×1.4–1.7. **Planning figure: about 27–35k in total
(central about 30k)**: 25–31k in this folder and 2–3.5k shared. Upper risk: if Phases 3–4 overrun
like JFA's hardest phases (up to 2.9×), about 40k.

## 6. Known risks

1. Justifying the energy estimates for non-smooth, non-perturbative solutions (Phase 4).
2. The identification step of Phase 5 (both triples must satisfy the hypotheses of
   `Uniqueness.lean`).
3. ~~Coercivity on the form domain for `γ + 2s > 0`~~ resolved (JFA/AA, 2026-12-06).
4. The spectral gap for `γ < 0 < γ + 2s` (Phase 7, item 2). Likely a consequence of the form-domain
   coercivity and `|||h||| ≳ ‖⟨v⟩^{γ/2+s} h‖ ≥ ‖h‖` for `γ + 2s ≥ 0`; check in Phase 0.
5. Fractional velocity Sobolev spaces in real form (Phase 0, item 5).
6. Statement errors: check every statement against its proof; record misprints and gaps in
   `README.md`; corrected statements need the user's approval.
