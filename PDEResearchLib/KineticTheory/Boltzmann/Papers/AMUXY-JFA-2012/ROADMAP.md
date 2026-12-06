# Formalization roadmap: AMUXY, JFA 262 (2012)

R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation without angular
cutoff in the whole space: I, Global existence for soft potential*, J. Funct. Anal. 262 (2012)
915–1010. PDF: `references/Boltzmann/AMUXY2012-JFA.pdf` (96 pp.). Written 2026-12-03 for the AI
that will formalize it. Read in full before starting; where it says "decide", record the decision
and its reason in `AMUXY-JFA-2012/LOG.md` (create it) and continue.

> **CURRENT INSTRUCTION FROM THE USER (2026-12-05 01:00): work through the night without pausing.**
> Continue according to this roadmap: finish Phase 3 (including the close-out items in §R), then
> Phases 4, 5 and 6 in order. **The final checkpoint is the end of Phase 6.** Do not stop at the
> intermediate checkpoints (Phase 3, 4 or 5 close): write the checkpoint summary in `LOG.md` and go
> straight on. The overnight protocol in §R (budgets, heartbeats, paper errors) replaces every
> "stop and report" rule until then. Communicate with the reviewer through `LOG.md` (a dated entry
> at least every 30 minutes: what was done, what is next, line counts) and read §R for replies.

> **Re-read every 30 minutes (added 2026-12-04).** A reviewer checks this folder every 15 minutes
> and communicates only through this file. Every 30 minutes of work, and at every checkpoint,
> re-read §R "Reviewer notes" below (newest first) and the README review notes, and follow
> them before continuing. Record in `LOG.md` which reviewer note you acted on.

## R. Reviewer notes (newest first)

- **2026-12-05 01:00. User instruction: no pauses overnight; final checkpoint = end of Phase 6.**
  See the block at the top of this file. Intermediate checkpoints (Phase 3, 4, 5 close) are logged
  in `LOG.md` and passed without stopping. Post a dated `LOG.md` entry at least every 30 minutes.
- **2026-12-05 00:55. Overnight protocol (user decision; until the user says otherwise).** Do not
  stop to wait for the user; keep working through Phase 3 close-out and on into Phases 4, 5, 6, …:
  1. **Budgets:** at 1.5× a phase budget, write the reason and a new estimate in `LOG.md` and
     continue; stop only at 2.5×.
  2. **Heartbeats:** first try to get under the default (split the proof). If that fails, log the
     declaration, its `#count_heartbeats` value and what was tried, then a temporary raise of at
     most 1M is allowed; list it in a "To fix" section of `LOG.md` for removal at the next
     close-out.
  3. **Paper errors or gaps:** record the error and a proposed correction (hypotheses never
     stronger than the paper) in `README.md`, leave that theorem open, and work on other parts or
     phases; the user approves corrections in the morning. Never add an assumed result as a
     hypothesis.
  All other rules stand (no `sorry`/axioms, no edits outside this folder except the placements
  this roadmap already approves: `Boltzmann/PhaseSobolev/`, `Boltzmann/MacroMicro/` (Phase 6) and
  close-out item (c), no git, linters on new files, re-read §R every 30 minutes).
- **2026-12-05 00:45. C1.5 APPROVED by the user (Phase 5 unblocked).** Approved as proposed in the
  README: the spaces `H^N_ℓ`, `H^N_x L²_v`, `H̃^N_ℓ`, `L²_{s+γ/2}` and the non-isotropic `B`, `X`,
  `B̃` spaces; `W = H ∩ D` and `V` with `I_{N+1,M}` and `⟨v⟩ w_β`; the paper-form weak solution of
  (1.3) for **all three** theorems (Theorem 1.5 is stated, like the paper's conclusion, as a
  solution in `L^∞([0,∞); H̃^N_ℓ)`; no classical-regularity corollary is required); Theorems
  1.3–1.5 with the paper's hypotheses (checked word for word against the PDF); the kernel bundle
  with its two implicit hypotheses (measurability and integrability of `b` away from `θ = 0`),
  which must be documented as implicit in the paper in the `JFAKernel` docstring; and a velocity
  regularization in the frozen linear solver **as a proof device only** (removed in the limit,
  never in a statement; no truncation in `x`). The still-open continuous extension of the local
  collision branch remains Phase 3/4 work, not part of this approval.
- **2026-12-05 00:35. Phase 3 re-baselined to 5–7k (user decision).** The 2–4k budget left out
  the collision-form requirements block (≈1.6k) and the local branch of Prop 3.3 down to γ > −3,
  which no library bound covers (≈1.8k); this is a planning error, not yours. Continue Phase 3;
  stop-and-report now at 1.5× of 7k. Still report the line count, by topic, at Phase 3 close.
- **2026-12-05 00:40. Close-out item (c), user-approved: move the framework-generic part of
  `Trilinear/` into the library** (this supersedes "do not move anything out of the paper folder"
  in the 00:20 note, for these files only). At Phase 3 close, after (a) and (b), move the ten files
  that use no `JFAKernel` and import only each other and library files: `PerturbativeTrilinear`,
  `RegularKineticEstimate`, `RegularizedInputEstimate`, `QuarticGaussianEstimate`,
  `QuarticGaussianPairing`, `GaussianInputEnergy`, `GaussianRedistribution`,
  `ScaledGaussianMoment`, `LocalHardy`, `LocalizedKineticEstimate` (≈ 4.1k lines) into
  `Boltzmann/NonCutoff/TrilinearEstimates/` (subfolders by topic, 5–12 files each; update its
  `README.md`). Before moving, check overlaps with `NonCutoff/NonIsotropicNorm/TripleNorm/
  GaussianDecomposition`, `Maxwellian/MaxwellianWidth`, `CollisionEnergy/KineticWeightTransfer`,
  and merge duplicates (e.g. `exists_lintegral_postMaxwellian_rpow_diff_sq_le` and its `_weighted`
  variant). No statement changes; record every move and merge in `LOG.md` and `STATEMENTS.tsv`.
  The thirteen files that use `JFAKernel` stay in the paper folder: their move waits for a
  library kernel bundle (open decision with the user).
- **2026-12-05 00:12.** `LOG.md` has not changed since 23:26 and records no re-read of §R
  (rule at the top of this file). Log now which §R notes you have read and your plan for them,
  in particular the unreported 1M raise in `RegularizedInputEstimate` and the Phase 3 close-out
  refactor. Phase 3 is at ≈ 4.8k new lines (1.2× the 4k budget).
- **2026-12-05 00:20. Phase 3 close-out refactor (user-approved items).** Before closing Phase 3:
  (a) **Split long proofs.** No declaration over about 80 lines; split into named lemmas (14 are
  over 100 lines now, e.g. `regularized_input_sq_bound` 194, `exists_lintegral_regularized_min_
  maxwellian_sum_le` 191, `exists_tendsto_symmetricPerturbationPairing_and_enorm_le` 177). This is
  also how the heartbeat raises go away. (b) **Group `Trilinear/` into subfolders** (21 flat files
  now; target 5–12 per folder, cohesion first), e.g. form and continuity, local branch (`Local*`),
  commutators (`Commutator*`, `WeightCommutator`), regular branch, Gaussian estimates; update the
  imports and record the moves in `LOG.md`. No statement changes. **Do not** move anything out of
  the paper folder (the general Gaussian lemmas stay where they are for now).
- **2026-12-05 00:10.** Design review of Phase 3: on track (one `collisionForm`, both parameter
  ranges kept, no `γ + 2s ≤ 0` assumed, commutators for real bracket exponents). Before closing
  Phase 3, finish the deliverable of the Phase 3 requirements block: `collisionForm` is still a
  function of raw `V → ℝ` arguments with a choice-based junk value; bundle it as a bounded
  trilinear form on the Phase 1 types (`L²_{s+γ/2}` × dissipation space × dissipation space), and
  give Theorem 1.2, Prop 3.13 and Cor 3.15 real-valued corollaries on those types (Phase 4 uses only
  these). Keep the generic Gaussian-moment and bracket-increment lemmas in a list in `LOG.md`: they
  move to a shared `Boltzmann/` folder in the Phase 8 pass.
- **2026-12-04 23:59.** Three more raises in older `Trilinear/` files also fall under the §2 rule
  (remove or report): `QuarticGaussianEstimate` 184 (700k), `PerturbativeTrilinear` 231 (900k),
  `GaussianInputEnergy` 176 (600k). One more long line: `LocalSegmentMoment` 477.
- **2026-12-04 23:58.** (1) Good: the four earlier raises are gone. (2) New: `set_option
  maxHeartbeats 1000000` at `Trilinear/RegularizedInputEstimate.lean:32`, not reported in `LOG.md`
  first: split the proof under the default, or log declaration, measured count and what was tried
  (§2 rule). (3) Eight lines over 100 characters: `FormContinuity` 84, 319, 400, 402, 502;
  `LocalSegmentMoment` 415; `CommutatorMoment` 150, 219. (4) Phase 3 new lines ≈ 4.2k (21 files,
  7,760 lines minus ≈ 3.57k of earlier Theorem 1.2 files): past the 4k upper budget, so log the
  remaining Phase 3 work with a line estimate; stop-and-report at 6k new lines.
- **2026-12-04 23:55.** New rule in §2: run the Mathlib standard linters and Batteries `#lint` on
  every new or edited file before closing a checkpoint (commands there). Apply it to the Phase 3
  files written so far at the next checkpoint.
- **2026-12-04 23:40.** Heartbeats: no raises; if a declaration cannot get under the default,
  report it in `LOG.md` before raising (rule in §2). The four raises in `Trilinear/`
  (`LocalInputEnergy` 177 and 435, `RegularKineticEstimate` 121, `LocalSegmentMoment` 208) must
  be removed or reported.
- **2026-12-04 23:35.** Phase 3 budget counts only lines new in Phase 3 (2,791 so far, 0.7× the
  4k upper budget), not the earlier Theorem 1.2 files in `Trilinear/`. Continue Phase 3;
  stop-and-report at 6k new lines.
- ~~Open with the user: approval of the C1.5 statements.~~ Approved 2026-12-05 00:45 (see above).

## 0. The paper in one page

**Setting.** Perturbation `F = μ + √μ g` of the standard Maxwellian, `x ∈ ℝ³` (whole space),
`v ∈ ℝ³`:

    ∂ₜg + v·∇ₓg + L g = Γ(g, g),   g(0) = g₀,                              (1.3)

`Γ(f, g) = μ^{−1/2} Q(√μ f, √μ g)`, `L = L₁ + L₂` with `L₁ g = −Γ(√μ, g)`, `L₂ g = −Γ(g, √μ)`.
Cross-section (1.2): `B = Φ(|v − v∗|) b(cos θ)`, `Φ(z) = |z|^γ`, `b(cos θ) ≈ θ^{−2−2s}` near 0,
`0 < s < 1`, `γ > −3`. Weights `W = ⟨v⟩`, `W_ℓ = ⟨v⟩^ℓ`, `W̃ = ⟨v⟩^{|2s+γ|}`.

**Norms and spaces.** The non-isotropic norm `|||g|||_{Φ_γ}` (§2, (1.4)–(1.5)); `L²_{s+γ/2}`;
`H^N_ℓ(ℝ⁶) = {W^{ℓ−|β|} ∂ₓ^α ∂ᵥ^β g ∈ L², |α| + |β| ≤ N}` with dissipation space `B^N_ℓ` (same
with `|||·|||`); `H^N(ℝ³ₓ; L²(ℝ³ᵥ))` with dissipation `X^N`; `H̃^N_ℓ`, `B̃^N_ℓ` with `W̃` in place of
`W`.

**Main results.**

| | Statement | Section |
|---|---|---|
| Thm 1.1 | coercivity: `C₁|||(I−P)g|||² ≤ (Lg, g) ≤ C₂|||g|||²` (0 < s < 1, γ > −3) | §2 |
| Thm 1.2 | trilinear: `|(Γ(f,g), h)| ≲ (‖f‖_{L²_{s+γ/2}}|||g||| + ‖g‖_{L²_{s+γ/2}}|||f||| + min(…))|||h|||` (γ > max(−3, −3/2 − 2s)) | §3 |
| Thm 1.3 | local existence, `‖g₀‖_{H^N_ℓ} ≤ ε` ⇒ solution in `L^∞([0,T]; H^N_ℓ)`; `γ + 2s ≤ 0`, `N ≥ 6`, `ℓ ≥ N` | §5.1 (Thm 5.2) |
| Thm 1.4 | global existence in `L^∞([0,∞); H^N(ℝ³ₓ; L²ᵥ))`, `N ≥ 4`, `γ + 2s ≤ 0`, `γ > max(−3, −3/2 − 2s)` | §5.2 (Thm 5.5), §6.1 |
| Thm 1.5 | global existence in `L^∞([0,∞); H̃^N_ℓ)`, `N ≥ 4`, `ℓ ≥ N`, same `γ, s` | §6.2 |

No uniqueness and no non-negativity are claimed; do not add them.

**Numbered results** (page numbers of the PDF): §2 Props 2.1–2.4, 2.10, 2.16, Lemmas 2.5–2.17,
Cor 2.18 (pp. 11–31); §3 Props 3.1, 3.3, 3.4, 3.7, 3.8, 3.13, Cors 3.5, 3.15, Lemmas 3.2, 3.6,
3.9–3.12 (pp. 31–60); §4 Lemmas 4.1–4.2, Props 4.3–4.8 (pp. 60–70); §5 Props 5.1, 5.4,
Thms 5.2, 5.5 (pp. 70–76); §6 Lemmas 6.1–6.6 (pp. 76–92).

## 1. What already exists

| Paper | Library | Status |
|---|---|---|
| Triple norm `|||·|||`, collision energies, Carleman, Maxwellian backgrounds | `NonCutoff/NonIsotropicNorm/` | done |
| Thm 1.1 + the lower side of Prop 2.2 | `NonCutoff/Linearized/TripleNormCoercivity/` (B3), `…/Main.exists_microscopic_nonIsotropicEnergy_and_weightedSobolev_bounds`; form domain: `FormDomain` | Schwartz core done; full form domain done for `γ + 2s ≤ 0` (exactly this paper's range); the `H^s_{γ/2}` part off the Schwartz core is open (see `Design-Note/Foundation/B3.md`) |
| Thm 1.2 | `NonCutoff/TrilinearEstimates/PerturbativeExtension` (`exists_energyPerturbationPairing_and_enorm_le`), paper-specific parts in `Papers/AMUXY-JFA-2012/Trilinear/` (8 files, 3.5k lines: §3.1–3.3, Props 3.7, Lemmas 3.9–3.10) | done (verify the statement against the paper in Phase 0) |
| Prop 3.4(ii) (no min term for γ > −3/2) | `Design-Note/Programme/PROGRAMME-2026-11-29.md`, T3 entries | partly; the min-term statement was left open |
| General trilinear bounds (He 2018, AMUXY ARMA 2011 Prop 2.9) | `NonCutoff/TrilinearEstimates/` | done |
| Linear existence by duality (the "as in [9]" of §5) | `Toolkit/PDE/LinearEvolution/` (`exists_weak_solution`, `exists_viscous_weak_solution`, `energy_le_of_isViscousWeakSolution`, `backward_energy_le`) | done (abstract; extensions for projections and uniqueness in progress — not needed here, see §4) |
| Null space of `L`, macro projection, Gaussian moment identities | `NonCutoff/Linearized/NullSpace`, `Papers/AMSY-Hk/Spectral/MacroProjection`, `Spectral/DMS/MacroTransport` | done (the AMSY-Hk files are paper-local; copy what is needed, see §2 rules) |
| Sobolev spaces on `E` with Banach values, weak derivatives, Bessel spaces, embeddings | `Toolkit/FunctionSpaces/Sobolev/` | done |

**Done (2026-12-03):** the former `Papers/AMUXY2012/` (JFA-specific code for Thm 1.2: §3.1–3.3,
Prop 3.7, Lemmas 3.9–3.10; 8 files, 3.5k lines) is now `AMUXY-JFA-2012/Trilinear/`; the library
theorem `NonCutoff/TrilinearEstimates/PerturbativeExtension` imports it from there.

## 2. Rules

- Build only in `Boltzmann/Papers/AMUXY-JFA-2012/`, with one exception decided by the user on
  2026-12-04: the generic weighted phase Sobolev space goes to `KineticTheory/Boltzmann/PhaseSobolev/`
  (Phase 1). Do not edit or move other files elsewhere (library promotions are decided after the
  paper is finished); if a library lemma must be generalized,
  write the generalization in the paper folder and record it in `LOG.md` as a promotion
  candidate. Do not import `Papers/AMSY-Hk/` (copy what you need, adapting it, and note it).
- Stay inside `/Users/weiran/pde_ai`; never use git; no sub-agents unless the user allows.
- No `sorry`, `axiom`, `native_decide`, `import Mathlib`; minimal imports; lines ≤ 100 characters;
  files ≤ 1500 lines (aim 200–700); folders of about 5–12 files, cohesive.
- **Hypotheses never stronger than the paper's.** Statement changes need the user's approval;
  record every deviation in `README.md`.
- Mathlib naming; docstrings with the paper reference (`AMUXY JFA 2012, Prop 3.13`); no person
  names unless Mathlib uses them; never the word "jet".
- **Real-valued from the start.** All spaces are real Hilbert spaces of real functions; complex
  numbers only inside Fourier arguments (Bessel norms, Bobylev). Do not build a complex function
  space with an `IsReal` predicate. (Lesson from AMSY-Hk, where complex spaces cost about a fifth
  of the code.)
- **Weak derivatives, not Fourier coefficients.** Use the Toolkit Sobolev layer (weak derivatives
  in `(x, v)` on `ℝ³ × ℝ³`) for `H^N_ℓ`; Fourier transforms only where the paper uses them.
- Heartbeats: stay at the default (200k). Do not raise `maxHeartbeats`: fix timeouts
  structurally (split the proof into named lemmas, irreducible definitions, statements on
  component spaces, explicit terms in place of `nlinarith`/`positivity` over large contexts).
  If a declaration cannot get under the default, stop and report it in `LOG.md` (declaration,
  measured heartbeats with `#count_heartbeats`, what was tried) before adding any raise; never
  above 1M. Never `backward.isDefEq.respectTransparency false`. (Added 2026-12-04; the four raises
  already in `Trilinear/` fall under this rule.)
- **Linters on every new or edited file** (added 2026-12-04). Before closing a checkpoint, run from
  `/Users/weiran/pde_ai`:
  `lake env lean -Dweak.linter.mathlibStandardSet=true PDEResLib/<path>/<File>.lean`
  and fix every warning; then, in a scratch file outside the library, `import` the new modules and
  `Batteries.Tactic.Lint` and run
  `#lint only docBlame simpNF unusedArguments checkType synTaut simpComm impossibleInstance
  nonClassInstance unusedHavesSuffices in PDEResLib` (name the package; `in <Namespace>` checks
  nothing). Files you did not touch are out of scope. Details and the meaning of each linter:
  `Design-Note/MATHLIB-STANDARDS-2026-12-04.pdf`.
- Bundle the kernel hypotheses from the start (Phase 0) in one structure; lemmas take only the
  fields they use.
- Log every declaration in `AMUXY-JFA-2012/STATEMENTS.tsv` (`kind\tname\tfile\tnote`).
- **Time box.** If a step is stuck for more than 30 minutes, state the missing fact as a named
  hypothesis (`def … : Prop` with a docstring citing the paper page), take it as an explicit
  argument, list it in `README.md` under "Open hypotheses" with why it is believed true, and move
  on. Never `sorry` or `axiom`.
- Reuse first: search `NonCutoff/`, `Linearized/`, `Toolkit/` before writing any lemma.

### Lessons from [11] (AMSY-Hk, 2026-12-03/04): read before Phase 0

The [11] formalization proved its theorems but grew to about 84k lines, where a planned design gives
about 50k. The excess came from a few avoidable patterns. Avoid them from the start.

1. **Framework from day one, no Galerkin in `x`.** Solve every linear problem with
   `Toolkit/PDE/LinearEvolution` (`LinearEvolutionData`, not `ProjectedEvolutionData`). Put the extra
   regularity the transport needs into `V` (one more `x`-derivative and weight, as in Phase 5), run
   duality in `L²(0,T;V)`, and let the framework's time truncation handle `L²`-in-time coefficients.
   In [11], a hand-written projected chain (Fourier truncations plus viscosity, uniform estimates,
   limits) cost about 4k lines that were later superseded, and produced three time-boxed obligations
   that disappeared after the switch.
2. **One definition per object, and its identifications at once.** Define the collision form once
   (from the library's weak collision form) and never a second version in another space. When you
   introduce an abstract form or source (framework data), prove in the *same* step that it agrees
   with the physical weak moments on smooth tests. In [11] these "agreement" lemmas (collision form,
   mixed source, separated tests, a second collision operator in the spectral code) were left for
   the end and cost thousands of lines.
3. **Real-valued spaces from the start** (rule above). [11]'s complex spaces with real submodules
   cost about a fifth of its code in conjugation bookkeeping.
4. **One solution notion.** Weak solutions in the framework sense throughout; do not introduce mild
   (Duhamel) solutions and then prove mild ⇒ weak and energy inequalities by density (about 2.3k
   lines in [11]).
5. **Wire the main theorem first.** State Thm 1.3–1.5 early with the missing pieces as named
   hypotheses, and keep the chain from those hypotheses to the theorem compiling at all times. In
   [11] an open hypothesis sat for hours with nothing connecting the proved pieces to it.
6. **Elaboration performance is a design problem.** Never raise `maxHeartbeats` above the default
   to get through; never `respectTransparency false`. When a statement about a composite object times
   out, introduce named objects with `_apply`/decomposition lemmas and make the composite
   irreducible. Two of [11]'s time boxes were hit on facts that were mathematically trivial
   (an `L²` bound of a sum of bounded terms) for this reason.
7. **Layout and records as you go.** Subfolders per paper section from Phase 0 (5–12 files each; no
   folder of 100+ files grouped by name prefixes). Docstrings on every declaration ([11]'s paper
   code has 6% documentation lines; target ≥ 20%), lines ≤ 100 characters, every declaration in
   `STATEMENTS.tsv` when written, `README.md` "Open hypotheses" updated whenever they change.
8. **Do not repair superseded code.** If a route is abandoned, leave its files alone (they are
   parked later), and never build new work on them.
9. **Time boxes mean "name it and continue", not "stop".** After 30 minutes stuck, state the fact as
   a named hypothesis and move to the next step.
10. **The transport weight belongs in `V`.** On `ℝ³ₓ` the speed `v` is unbounded, so `v·∇ₓ` is bounded
   `V → H` only if `V` controls `⟨v⟩∇ₓu` in the `H` weights: one extra `x`-derivative *and* one
   extra power of `⟨v⟩`. Build `V` with both. In the mixed spaces, check the quasi-skew bound on the
   commutator component `(α + eᵢ, β − eᵢ)` against the component weights.
11. **Decide the trace and restart mechanism before Section 6.** The framework solution lies in
   `L²(0,T;W)`. Continuity in `H` (needed to restart from `f(T)` and glue) comes from the Gelfand
   chain rule in a weaker triple (`u ∈ L²(W)`, `∂ₜu ∈ L²(V₋′)` gives `u ∈ C([0,T];H₋)`). Name the
   Toolkit lemma used and state the gluing identity at the start of Phase 6, not at the end. In [11]
   the restart trace and its identification were a late, expensive addition.
12. **Spaces are types with one global set of named instances.** When a space becomes a type, declare
   its `NormedAddCommGroup`, `InnerProductSpace ℝ` (through `InnerProductSpace.ofCore`, so norm and
   inner product agree by construction) and `CompleteSpace` instances once, globally, as named
   instances. No `scoped` or `local` instance overrides and no priority games. In [11] the instances
   of the weighted spaces were found structurally, so a simple inequality printed as about 500k
   characters; every restatement or `rw` of such a type cost 50–250k heartbeats and the last
   hypothesis of Thm 1.2 had to be split into four declarations to stay under the cap. Related: bind
   large lemma applications with `let h := @lemma args` before `obtain`; a direct
   `obtain ⟨…⟩ := @lemma args` was pathological there.
13. **One collision form, also for Theorem 1.2.** `exists_trilinear_energy_pairing` currently describes
   the pairing as the limit of Schwartz approximations. Define the continuous trilinear form once (the
   library's finite-energy extension), state Theorem 1.2 as a bound on *that* form, and use the same
   form in the frozen operator `b_f(t)(u, h) = ⟨L₁u − Γ(f(t), u), h⟩`. Never a second `Γ` for the
   evolution.
14. **Paper-domain statements.** The final Theorems 1.1–1.2 are stated on the paper's domains (the
   non-isotropic form domain / finite-energy functions), not on the Schwartz core. Core versions are
   lemmas on the way; the README theorem map marks which one is the paper-facing statement.
15. **Budgets.** The phase sizes below are budgets, not just estimates. When a phase reaches 1.5× its
   upper estimate, stop, write the reason in `LOG.md` and report before continuing. In [11] the
   framework instance was estimated at 2–3.5k and reached 9.5k before anyone asked why.

## 3. Phases

Sizes are line budgets (see lesson 15): at 1.5× a phase's upper estimate, stop and report.

### Phase 0. Setup and audit (0.5–1k, 2–3 hours)

1. `README.md` (theorem map, open hypotheses, deviations), `LOG.md`, `STATEMENTS.tsv`.
2. (Done 2026-12-03: `Trilinear/` holds the former `Papers/AMUXY2012/`.)
3. `Kernel.lean`: `structure JFAKernel (K : CollisionKernel 3) (s γ : ℝ) : Prop` with the
   conditions of (1.2) exactly as the library uses them (angular tail bound, forward support,
   measurable kinetic factor, `kin = r^γ`, `0 < s < 1`, `γ > −3`, the two-sided grazing bound),
   plus named predicates `SoftPotential s γ := γ + 2s ≤ 0` and
   `AdmissibleSoft s γ := max (−3) (−3/2 − 2s) < γ`. Lemmas deriving the hypotheses of the
   library theorems (B3, He, PerturbativeExtension) from the bundle.
4. **Audit.** For Thms 1.1, 1.2 and every §2–§3 result, find the library statement and compare
   hypotheses and conclusion with the paper; write a table in `README.md` (paper result → Lean
   name → status: done / done on Schwartz core / partial / missing). Fill the gaps in Phases 2–3.

### Phase 1. Spaces in the whole space (3–5k)

Real Hilbert spaces of real functions on `ℝ³ₓ × ℝ³ᵥ`:

1. `L²_{s+γ/2}(ℝ³ᵥ)`, `L²_{s+γ/2}(ℝ⁶)`, velocity weights `W_ℓ`, `W̃_ℓ`.
2. `HNℓ N ℓ` = `H^N_ℓ(ℝ⁶)`: `g` with weak derivatives `∂ₓ^α ∂ᵥ^β g` and
   `W^{ℓ−|β|} ∂ₓ^α ∂ᵥ^β g ∈ L²` for `|α| + |β| ≤ N`; norm = root of the sum of squares (a Hilbert
   space). Build it on the Toolkit Sobolev layer (decide: a closed subspace of a product of
   weighted `L²` spaces indexed by multi-indices, as the Toolkit `WkpSpace` does, is recommended).
   **Placement (user decision 2026-12-04): framework-generic, not Toolkit-generic.** Build the
   space in a shared Boltzmann folder, `KineticTheory/Boltzmann/PhaseSobolev/` (shared by the
   Boltzmann papers; Landau does not need it), not in the Toolkit, not in `KineticTheory/Calculus/`
   and not in this paper folder. State it in the general
   phase-space setting (`Vel dx × Vel dv`, any finite index set of multi-indices, weight a function
   of the multi-index and the velocity) and specialize to `H^N_ℓ`, `H^N_x L²_v` and `H̃^N_ℓ` here in
   `Spaces/`. AA 2011 and ARMA 2011 then import the shared Boltzmann space, not the JFA folder. Reuse the
   Toolkit's lemmas and proof pattern (`ContinuousWeight`, `tendsto_setIntegral_smul_of_tendsto_Lp`,
   `hasWeakFDeriv_zero_of_tendsto`, the completeness proof of `WeightedWkpSpace`) without adding
   files there. Make the weight a parameter so `H`, the dissipation space and `V` (with `⟨v⟩∇ₓ`,
   lesson 10) come from one construction, and make the space a one-field structure with named
   global instances (lesson 12). Move the generic part of `Spaces/Energy/WeakDerivatives.lean` there.
   **Parametrize the weight exponent by the multi-index** (here `β ↦ ℓ − |β|`): AMUXY AA 2011
   uses the same construction with the fixed weight `ℓ` and imports it from the shared Boltzmann folder
   (as does AMUXY ARMA 2011, Thm 1.3). Thm 1.5 is needed by ARMA 2011 (uniqueness and non-negativity of
   the soft-potential solutions), so keep its iteration scheme exactly that of Phase 5.
3. `HNx N` = `H^N(ℝ³ₓ; L²(ℝ³ᵥ))` (x-derivatives only).
4. `HNℓTilde N ℓ` = `H̃^N_ℓ` (weight `W̃`).
5. **Complete.** The dissipation norms (with `W = H ∩ D` as the framework's middle space):
   `B^N_ℓ`, `X^N`, `B̃^N_ℓ`, i.e. `∑ ‖|||W^{ℓ−|β|}∂^α_β g(x, ·)|||‖²_{L²_x}`.
   Needs measurability in `x` of `x ↦ |||g(x, ·)|||²` (an integral of a measurable integrand;
   prove once). Define them as extended-real energies (`ℝ≥0∞`) plus the subspace where they are
   finite, so that "`g ∈ L²([0,T]; B^N_ℓ)`" is a finite time integral.
6. Embeddings: `H²ₓ ⊂ L^∞ₓ` for functions with values in `L²ᵥ` and in the triple-norm space
   (Lemma 4.2: `sup_x |||f(x,·)||| ≲ ‖f‖_{X²}`), Gagliardo–Nirenberg/Sobolev inequalities in `ℝ³ₓ`
   used in §6 (Lemma 6.1: `‖∂^α(A²)‖ ≲ ‖∇ₓA‖_{H^{N−1}}‖A‖_{H^{N−1}}`). Search the Toolkit first
   (`Sobolev/Embeddings`).

### Phase 2. §2: the non-isotropic norm (2–5k, mostly gaps from the audit)

Expected gaps (verify in Phase 0): Prop 2.3 (`|||·|||_Φ ∼ |||·|||_{Φ̃}`, regularized kinetic
factor), Prop 2.4 (change of kinetic factor and weight: `|||g|||_{Φ_γ} ∼ |||⟨v⟩^{(γ−β)/2} g|||_{Φ_β}`),
Prop 2.10, Lemmas 2.14–2.15 (`(L₁g, g) ≥ ½(Lg, g)`; `|(L₂g, h)| ≲ ‖μ^{1/103}g‖‖μ^{1/103}h‖`),
Prop 2.16 (`|||g|||² ≥ (L₁g, g) ≥ (1/10)|||g|||² − C‖g‖²_{L²_{γ/2}}`), Lemma 2.17 / Cor 2.18.
Where a statement is proved in the library only on the Schwartz core, extend it to the needed
domain by density and lower semicontinuity (B3's `FormDomain` is the model).

### Phase 3. §3: nonlinear estimates in velocity (5–7k; re-baselined 2026-12-05 from 2–4k)

1. Prop 3.1 (bound with `‖f‖_{L^∞}`, `‖∇f‖_{L^∞}`), Prop 3.3 (general bound with the min term),
   Prop 3.4 and Cor 3.5 (regularized potential): reuse He / ARMA / PerturbativeExtension; prove
   only what is missing (Prop 3.4(ii) min term: check the T3 notes).
2. Thm 1.2: restate it in the paper's form from `PerturbativeExtension` (one corollary).
3. §3.4 weighted commutators: Prop 3.13 (`|(W^l Γ(f,g) − Γ(f, W^l g), h)| ≲ …`, γ > max(−3, −3/2−2s))
   and Cor 3.15 (γ > −3). These are new; the AMSY-Hk weighted commutator (`UpperBounds/
   CommutatorCutoff`, Prop 3.1 of [11]) is a related model, not the same statement.

**Phase 3 requirements (added 2026-12-04, after Phases 1–2).**
- **One collision object.** Deliver `Γ` once, as a named continuous object on the spaces the
  evolution uses (the finite-energy extension of the library's weak collision form, e.g. a bounded
  trilinear form `L²_{s+γ/2} × D × D → ℝ`), with in the same file its agreement with the library's
  weak collision form on Schwartz functions (lesson 2). Theorem 1.2 is the norm bound of *this*
  object; `exists_trilinear_energy_pairing` (limit of Schwartz approximations) becomes a lemma on
  the way or is replaced. Phases 4–5 (`b_f(t)(u, h) = ⟨L₁u − Γ(f(t), u), h⟩`) use only this object
  (lesson 13).
- **Phase 1 types in the statements.** State the estimates with the Phase 1 spaces
  (`Spaces/Energy/WeightedL2` for `L²_{s+γ/2}`, the dissipation norm of `Spaces/Dissipation/`), not
  with new ad hoc norms; extended-real (`ℝ≥0∞`) forms are fine as intermediate lemmas, but each
  result Phase 4 needs gets a real-valued corollary on the typed spaces.
- **Parameter ranges kept general.** Keep both ranges apart: Theorem 1.2 for
  `γ > max(−3, −3/2 − 2s)` (global branch), Cor 3.15 for `γ > −3` (local branch). Where a proof does
  not use `γ + 2s ≤ 0`, do not assume it: AMUXY AA 2011 (hard potentials) reuses these estimates.
- **Commutators for the actual weights.** Prove Prop 3.13 / Cor 3.15 for the velocity weights of
  the three energy spaces (`⟨v⟩^{ℓ−|β|}` and the modified `⟨v⟩^{|2s+γ|(ℓ−|β|)}`), since
  Props 4.6–4.7 apply them componentwise.

### Phase 4. §4: estimates in the full space (4–8k)

1. Lemma 4.1: `‖∂^α_β Pg‖_{X⁰} + ‖P∂^α_β g‖_{X⁰} ≤ C‖∂^α_x g‖²` and the coercivity
   `(η₀/2)‖g‖²_{X⁰} − C‖Pg‖² ≤ (Lg, g)` in `L²(ℝ⁶)` (Thm 1.1 integrated in x).
2. Lemma 4.2 (Phase 1 embedding applied).
3. Props 4.3 (`|(∂ₓ^α Γ(f,g), h)|` in `H^N_x L²_v`), 4.4 (`∂ₓ^α L₂`), 4.5 (`W^l ∂^α_β L₂`),
   4.6 (`W^{ℓ−|β|}∂^α_β Γ(f,g)` in `H^N_ℓ`, N ≥ 6), 4.7 (the same with `W̃`, N ≥ 4).
   Key tool: the Leibniz rule for `Γ` in `x` (plain) and in `v` (derivatives fall also on the
   Maxwellian factors: `∂ᵥ^β Γ(f, g) = Σ C Γ_{β₀}(∂^{β₁}f, ∂^{β₂}g)` with `Γ_{β₀}` built from
   `∂^{β₀}μ^{1/2}`, see the proof of Lemma 2.15 on p. 63). Prove the Leibniz identities once on
   Schwartz functions in a separate file, then the estimates. Split each proposition over the
   cases of `|α₁ + β₁|` exactly as the paper does (pp. 64–69).
4. Prop 4.8: weighted coercivity `(W^l L₁g, W^l g) ≥ η₀ |||W^l g|||² − C‖g‖²_{L²(B_C)}`.

### Phase 5. §5: local existence (3–6k)

The paper says "From the energy estimate (5.5), one can deduce the local existence as in [9]"
(AMUXY CMP 2011, which uses Hahn–Banach). Use the framework instead:

1. **Linear problem (5.1)**: `∂ₜg + v·∇ₓg + L₁g = Γ(f, g) − L₂f` for a given small `f`. Instantiate
   `Toolkit/PDE/LinearEvolution/LinearEvolutionData` with
   - `H = H^N_ℓ(ℝ⁶)`, `W = H^N_ℓ ∩ B^N_ℓ` with `‖u‖²_W = ‖u‖²_H + ‖u‖²_B` (in the soft range `B`
     does not embed into `H`; see the README note on item 5), `V` = an elliptically regularized space
     `H^{N+1}_{ℓ+1}(ℝ⁶)` (one more derivative in `x` and `v`, one more weight);
   - skew form `σ(u, h) = (v·∇ₓu, h)_{H^N_ℓ}`, **bounded on `V × H`** because `V` has one more
     x-derivative and one more weight, and **quasi-skew** on `V`: the commutator of `∂ᵥ^β` with
     `v·∇ₓ` gives `∂ₓ`-terms of lower total order, bounded by `C‖u‖²_{H^N_ℓ}` (this is why the
     framework allows `|σ(u,u)| ≤ C_σ‖u‖²_H`);
   - Gårding form `b(t)(w, v) = (L₁w − Γ(f(t), w), v)_{H^N_ℓ}` with the Gårding inequality from
     Prop 4.8, Prop 4.6 and Thm 1.1 (`c = η₀/4` for `f` small, `a(t) = C(1 + ‖f(t)‖²_{B^N_ℓ})`);
   - source `F = −L₂f` (Prop 4.5), data `g₀`.
   With this choice the base framework (`exists_weak_solution`, no projections) applies; the
   regularization `κ(−Δ_{x,v} + ⟨v⟩²)` replaces the paper's mollification. Record this in
   `README.md` as a route deviation.
2. **Prop 5.1** is the framework's energy bound plus the estimate of `Γ(f, g)`; state it in the
   paper's form.
3. **Nonlinear iteration** (Thm 5.2): `g^{n+1}` solves (5.1) with `f = g^n`; uniform bounds from
   Prop 5.1; contraction in a lower norm (`H^{N−1}_{ℓ−1}` or `L²`) using Thm 1.2 / Prop 3.3;
   limit and passage to the weak form. Use the Toolkit iteration lemmas
   (`Toolkit/FunctionalAnalysis/FixedPoint/Iteration.lean`, promoted from [11] on 2026-12-04):
   `FixedPoint.exists_iterates_tendsto_of_contraction`, `FixedPoint.exists_tendsto_lift_of_contraction`,
   `FixedPoint.eq_of_sq_norm_sub_le_contracting`; the lift of a strong limit with the strong bound is
   `PDEResLib.exists_mem_lift_of_tendsto_of_norm_le` (`WeakConvergence/BoundedLift.lean`).
4. **§5.2** (Prop 5.4, Thm 5.5): the same in `H^N(ℝ³ₓ; L²ᵥ)` with `X^N` (`V` regularized in
   `x` and `v` similarly; no `v`-derivatives in `H`, so `σ` is exactly skew there).
5. Thm 1.3 = Thm 5.2 with the paper's hypotheses.

### Phase 6. §6.1: global `L²` solutions, Thm 1.4 (5–9k)

Macro–micro method in `H^N(ℝ³ₓ; L²ᵥ)`, `N ≥ 4`:

**Placement (2026-12-04, user's placement policy):** the macroscopic projection, the moment
equations (Lemma 6.2) and the interaction functional (Lemma 6.3) are also needed by AMUXY AA 2011.
Write them in a shared Boltzmann folder (e.g. `KineticTheory/Boltzmann/MacroMicro/`), stated with
general weights and index sets as `Boltzmann/PhaseSobolev/` is, and keep only the JFA
specializations here.

1. Decomposition `g = Pg + (I − P)g`, `Pg = (a + b·v + c|v|²)√μ` (macroscopic coefficients
   `A = (a, b, c)`); moment identities from `MacroTransport`-type Gaussian integrals.
2. Lemma 6.1 (product estimate in `ℝ³ₓ`), Lemma 6.2 (the macroscopic equations: the coefficients
   `r, l, h` defined by (6.4) and their bounds), Lemma 6.3 (the interaction functional:
   `d/dt{(∂^α r, ∇ₓ∂^α(a, −b, c)) + (∂^α b, ∇ₓ∂^α a)} + ‖∇ₓ∂^α A‖² ≲ ‖g₂‖²_{X^N} + …`),
   Lemma 6.4 (microscopic energy `d/dt E_N + ‖g₂‖²_{X^N} ≲ E_N^{1/2} D_N`).
3. The combined functional (the linear combination of (6.8) and (6.9), p. 85), the a priori
   estimate, and the continuity argument with Thm 5.5 for global existence.
4. Justification: the energy identities are needed for the solution produced by Phase 5. Prove
   them at the level of the framework's regularized solutions (energy identity available there,
   `energy_le_of_isViscousWeakSolution`) and pass to the limit by lower semicontinuity, as
   AMSY-Hk did for (7.2); do not formalize a separate regularization of the solution.
5. Thm 1.4 with the paper's hypotheses.

### Phase 7. §6.2: classical global solutions, Thm 1.5 (5–9k)

The energy method of Phase 6 in `H̃^N_ℓ` with mixed derivatives and the modified weight `W̃`:
Lemma 6.6 and the estimates on pp. 86–92, with Prop 4.7 for the nonlinear term and Prop 4.8 for
coercivity. Reuse Phase 6's macroscopic part; the new work is the weighted mixed-derivative
microscopic energy.

### Phase 8. Assembly and verification (0.5–1k)

Before the assembly (added 2026-12-04):
- **Documentation pass.** Docstrings on private helpers too, with the paper reference where one
  exists; target lesson 7 (≥ 20% documentation lines; at the end of Phase 2 it is about 5%, with
  every public declaration documented).
- **Toolkit reuse cleanup.** Replace the re-derived weighted mollification and cutoff steps in
  `Spaces/Density/` by `Toolkit/FunctionSpaces/Sobolev/Weighted/Density.lean` and
  `Calculus/Leibniz/ProductRule.lean` where this is simple.
- **Embeddings are corollaries, not new library results.** `H²ₓ ⊂ L^∞ₓ` (with values in `L²ᵥ` or in
  the non-isotropic velocity space) and the product estimates in `ℝ³ₓ` are special cases of the
  Toolkit's embeddings and product estimates on `ℝ^d` (`Sobolev/Bessel/Embedding`,
  `Sobolev/Embeddings/`; user, 2026-12-04). Nothing here is promoted. Check that `Spaces/Embeddings/`
  derives each from the general Toolkit theorem as a thin corollary; where it re-proves a special
  case, replace the proof. If a needed form is missing from the Toolkit (e.g. Hilbert-space values),
  generalize the Toolkit theorem itself, in its general form only, with the user's approval.

`Main.lean` with Thms 1.1–1.5 in the paper's form (Thms 1.1–1.2 as corollaries of the library);
`#print axioms` (only `propext`, `Classical.choice`, `Quot.sound`); `README.md` theorem map,
deviations, open hypotheses (should be none at the end), line counts (with and without any
appendix material).

## 4. Target statements (sketch; fix the precise form in Phase 0)

```lean
/-- Weak solution of (1.3) on `[0, T]`, tested against smooth compactly supported functions. -/
def IsWeakSolution (K : CollisionKernel 3) (T : ℝ) (g₀ : ℝ³×ℝ³ → ℝ) (g : ℝ → ℝ³×ℝ³ → ℝ) : Prop :=
  -- measurability and the integrability that makes each term finite, and for every test φ:
  -- ∫₀ᵀ ∫∫ [−g ∂ₜφ − g v·∇ₓφ + (L g) φ − Γ(g, g) φ] = ∫∫ g₀ φ(0)
  -- with (L g, φ) and (Γ(g, g), φ) the continuous forms of Thm 1.1 / Thm 1.2.
  …

theorem localExistence (hK : JFAKernel K s γ) (hsoft : γ + 2 * s ≤ 0) {N : ℕ} (hN : 6 ≤ N)
    {ℓ : ℝ} (hℓ : N ≤ ℓ) : ∃ ε > 0, ∀ g₀ ∈ HNℓ N ℓ, ‖g₀‖ ≤ ε →
      ∃ T > 0, ∃ g, IsWeakSolution K T g₀ g ∧ g ∈ L^∞([0,T]; HNℓ N ℓ)        -- Thm 1.3

theorem globalExistence_L2 (hK : JFAKernel K s γ) (hsoft : γ + 2 * s ≤ 0)
    (hγ : max (-3) (-3/2 - 2 * s) < γ) {N : ℕ} (hN : 4 ≤ N) : ∃ ε > 0, ∀ g₀ ∈ HNx N, ‖g₀‖ ≤ ε →
      ∃ g, (∀ T > 0, IsWeakSolution K T g₀ g) ∧ g ∈ L^∞([0,∞); HNx N)            -- Thm 1.4

theorem globalExistence_classical … (hN : 4 ≤ N) (hℓ : N ≤ ℓ) : …  HNℓTilde N ℓ …  -- Thm 1.5
```

The statements and the definitions they use need the user's approval before Phase 5; present them
at the end of Phase 1.

## 5. Order and estimates

0 → 1 → 2 → 3 → 4 → 5 → 6 → 7 → 8. Phases 2 and 3 can proceed in parallel with Phase 1 (they are
velocity-only). Phase 6 needs 4 and 5; Phase 7 needs 6.

| Phase | Lines (budget) | Notes |
|---|---|---|
| 0 Setup, audit | 0.5–1k | **actual 0.1k** (audit reused the library) |
| 1 Spaces | 3–5k | **actual 5.3k** (incl. 0.9k of V and transport moved in from Phase 5) |
| 2 §2 gaps | 2–5k | **actual 2.5k** |
| 3 §3 gaps, commutators | 5–7k | re-baselined 2026-12-05 (was 2–4k): the budget omitted the collision-form requirements block (≈1.6k) and the local branch of Prop 3.3 down to γ > −3, which no library bound covers (≈1.8k); stop-and-report at 1.5× of 7k |
| 4 §4 full-space estimates | 4–8k | Leibniz in `v` is the main new work |
| 5 Local existence | 2–5k | instance of the framework (re-baselined 2026-12-04: V and transport already in Phase 1) |
| 6 Thm 1.4 | 5–9k | macro–micro |
| 7 Thm 1.5 | 5–9k | |
| 8 Assembly | 0.5–1k | |
| **Total** | **about 28–48k** | Phase 3 re-baselined 2026-12-05 (+3k) |

## 6. Known risks

1. The `H^s_{γ/2}` lower bound of Prop 2.2 is proved in the library only on the Schwartz core;
   several estimates need it on the energy space. Extend by density and l.s.c. early (Phase 2).
2. "As in [9]" hides the linear existence; the framework replaces it (Phase 5). The paper's own
   regularization (mollification) is not formalized.
3. Leibniz in `v` for `Γ` with derivatives on `√μ` (Phase 4) and the many cases of Props 4.6–4.7.
4. Whole-space macro–micro (Phase 6): no Poincaré inequality, only `∇ₓA` is dissipated; the
   Sobolev inequalities in `ℝ³ₓ` must be available (Phase 1).
5. Measurability in `x` of the triple norm and of the collision pairings (Phase 1; done).
6. Statement errors: check every statement against its proof; record misprints and gaps in
   `README.md` (as for [11]: corrected statements are allowed only with the user's approval).
7. The smooth-core density of `W` (Phase 1) is proved for soft potentials only (`γ + 2s ≤ 0`).
   Correct for this paper; AMUXY AA 2011 needs the hard-potential version (see its roadmap).
