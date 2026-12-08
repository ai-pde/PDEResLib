# AMSY-Hk Stage 2: design note (2026-12-06)

Status: **proposal for the user's decision.** Decided so far (2026-12-06): S2.1 approved and done;
**D3 approved** (solution notion: the paper's weak form, the mode-wise notion kept only as one
Fourier-characterization theorem, the rest deleted, not moved to Supplementary); D4, D5 done in S2.1.
**D1 approved: (B), built A-ready** (user, 2026-12-06): AMSY's phase space becomes a real
`structure` with named instances, local to AMSY; its API mirrors the shared `PhaseSobolevSpace`
(components, weak derivatives, inclusions, weights) and the Fourier construction stays behind one
characterization theorem, so a later move to (A) is one isomorphism plus renames.
**D2 approved: real public type** (user, 2026-12-06). D6 open. Earlier D1 discussion: for D1 the user asked
whether the shared generalization complicates JFA/AA/ARMA: keep `PhaseSobolevSpace` as the
whole-space specialization of a domain-generic `PhaseSobolevSpaceOn X`, so the three papers'
files do not change; pilot the domain interface (ℝᵈ, 𝕋ᵈ) before committing, (B) as fallback.

**S2.4 result (2026-12-06 16:45).** (a) done: AMSY's DMS now uses the generator form; the promoted
Toolkit DMS file (442 lines) deleted. (b) partial: the restart smallness is a property of the whole
trajectory (global estimate from time 0), which the state-level hypothesis of uniqueness-by-segments
cannot express; the ~100-line combined induction stays. (c) not started: needs a real Gelfand triple
on 𝕋³×ℝ³ and the full-space compensator (1.5–3k lines; depends on D1/D2, S2.2). (d) not started:
`PaperWeakForm/` (3.5k) *is* the proof of the Fourier characterization (both directions), so D3 saves
only ~0.1k; §2's estimate of "delete the bridge" was wrong. Remaining Stage 2 value: the typed space
(D1/D2) for the rule violations, not line savings. Nothing here is implemented. Decisions are marked
**D1–D6**; each has a recommendation.

## 0. Starting point

The refactored AMSY-Hk is ported and builds (294 main files, 65,987 lines; both theorems with the
standard axioms; see `REFACTOR-LOG.md`, "Port to the current library layout"). Stage 1's three
substitutions were not possible as mechanical changes:

| Stage 1 item | Blocker | Resolved here by |
|---|---|---|
| (a) own DMS theorem → Toolkit generalized DMS | AMSY's mode operator is a maximal (weak) realization; the Toolkit theorem needs `G = L − T` on a core | §3, generator-form generalized DMS |
| (b) Gaussian part f₂ → `EntropyDecay` | f₂ is a complex mild solution; `EntropyDecay` needs a real weak solution | §1 + §2 |
| (c) bootstrap → shared continuation (F1) | F1 proves existence only; AMSY needs existence and uniqueness per horizon | §4, uniqueness by segments |

Remaining rule violations, all from one cause (§1): 99 `maxHeartbeats` options, 98
`synthInstance.maxHeartbeats`, 31 `backward.isDefEq.respectTransparency`. Remaining duplication:
the 3.4k-line `Spaces/PaperWeakForm/` bridge and the mode-wise `IsWeakSolution` used internally in
17 files (§2).

## 1. The phase space type

### Today

| | AMSY `PhaseSobolev s m₀ k` | Shared `PhaseSobolevSpace I weight` (JFA, AA, ARMA) |
|---|---|---|
| Domain | `𝕋³ × ℝ³` | `ℝ^dx × ℝ^dv` (`PhaseSpace dx dv := Vel dx × Vel dv`) |
| Construction | `abbrev` of a submodule of a product of Fourier-coefficient spaces (`phaseSobolevSubmodule`, coefficients over `n : Fin 3 → ℤ`) | `structure` wrapping a graph element, with named instances (`AddCommGroup`, `Module ℝ`, …) |
| Scalars | complex (`RealPhaseSobolev` is a separate real type) | real |
| Derivatives | Fourier symbols in `x` | weak derivatives in `x` and `v` |

The `abbrev` is the cause of the heartbeat options: instance search unfolds the submodule and the
`PiLp` product at every use (measured by the refactor's helpers A and E).

### Options

- **(A) One shared type, generic in the spatial domain.** Generalize `PhaseSobolevSpace` from
  `ℝ^dx` to a spatial domain `X` (`ℝ^d` or `𝕋^d`, with its Haar measure), keeping the definition by
  weak derivatives. AMSY's type becomes the instance `X = 𝕋³`. AMSY's Fourier-coefficient
  description becomes a theorem: an isometric isomorphism onto the coefficient space, through which
  the mode-level proofs (per-mode DMS, `spatialMode`) keep working.
- **(B) Typed AMSY space only.** Turn AMSY's `abbrev` into a `structure`/`def` with named
  instances (the pattern of `RealPhaseSobolev` and of the shared type), keeping the Fourier
  construction. Local to AMSY; no shared change.
- **(C) (B) now, (A) later.**

**D1 (recommended: A, implemented in two steps).** (A) is the permanent design and follows the
standing policy of one canonical setting per notion ([[sobolev-type-fragmentation]]); (B) alone
would leave two phase-space types with a bridge. Steps: (A1) generalize the shared type to `X`
without changing it for `X = ℝ^d` (JFA, AA, ARMA unaffected except for one extra implicit
argument, which a scripted pass inserts); (A2) build the `𝕋³` instance with its Fourier
isomorphism and move AMSY onto it. If (A2) turns out to be too costly, (B) is the fallback for AMSY
alone; record it as an exception.

**D2 (recommended: real public type).** The public space is real-valued. Complex scalars appear
only inside the Fourier isomorphism and the per-mode statements (as `RealPhaseSobolev` does now).

Estimate: (A1) 3–6 h; (A2) 12–20 h, of which most is re-elaborating AMSY files after the type
change (scripted first pass, then file-by-file fixes; one full AMSY build is about 4.3k jobs).

## 2. The solution notion

Today the main statements use the paper's weak formulation, but the proofs use the mode-wise
`IsWeakSolution` and translate through `Spaces/PaperWeakForm/` (3.4k lines). Two shared layers now
exist:

- `Toolkit/PDE/WeakSolutions/` (F0): weak solutions in a Gelfand triple (`GelfandTriple.MemW`),
  the energy identity, transfer of moments and projections;
- `Equations/Boltzmann/WeakSolutions/` (new, written by the ARMA AI): `PhaseTest`,
  `HasPhaseWeakEquation`, tensor tests, moment identities, time primitives; currently on `ℝ^d × ℝ^d`.

**D3 (recommended).** State AMSY's solutions with the shared Boltzmann weak equation on the domain
`X = 𝕋³` (generalize `PhaseTest` and `HasPhaseWeakEquation` to `X` together with §1's step A1),
and derive the Gelfand-triple form (F0) for the energy arguments. Restate the 17 internal consumers
on this form; delete `PaperWeakForm/` except the one equivalence theorem kept as documentation.
f₂ (the Gaussian part) becomes a real weak solution of its linear problem in a Gelfand triple; its
decay then comes from `GelfandTriple.MemW.entropy_le_exp_of_absorb`
(`Toolkit/PDE/Hypocoercivity/EntropyDecay.lean`), which resolves Stage 1 (b).

Estimate: 8–14 h (the refactor log measured 20–100 lines of re-proof per consumer).

## 3. Generator-form generalized DMS (Toolkit)

**Statement sketch.** As `C0Semigroup.norm_apply_le_of_hypocoercive_compensator`
(`Toolkit/FunctionalAnalysis/Hypocoercivity/Semigroup.lean`), but with the hypotheses on the
generator `G` and its domain instead of on `L`, `T` and a core:

- dissipation on `D(G)`: `re ⟪G f, f⟫ ≤ −D(f)` and `λm m(f)² ≤ D(f)`;
- the compensator conditions of `LinearPMap.IsHypocoerciveCompensator` whose proofs use `T` only
  through the pairing with `G f`, stated with `G` (the macroscopic coercivity stays on `U ∩ D(T)`
  or is stated for the macroscopic part `P G P`);
- the auxiliary bound (H4) with `G` in place of `L − T`.

The current core theorem becomes a corollary: its proof already proves the inequality on the core
and extends it to `D(G)` by closedness. AMSY's DMS is an instance (bounded `B = (1 − P) B P`,
`N = P G`, Kawashima-type `A = P A P`, the `L²` seminorm). The promoted file
`Toolkit/FunctionalAnalysis/Semigroup/Stability/Hypocoercivity.lean` is then deleted.

**D4 (recommended).** Add it in `Toolkit/FunctionalAnalysis/Hypocoercivity/` without changing any
existing statement; the Guo instance and the examples keep working.

Estimate: 0.3–0.6k lines, 3–5 h. Resolves Stage 1 (a).

## 4. Uniqueness by segments (Toolkit, next to F1)

**Statement sketch.** Let `𝒮(t₀)` be the solutions starting at time `t₀`, and `C(t₀)` a class of
data. If (i) solutions from data in `C(t₀)` are unique on `[t₀, t₀ + τ]` for a fixed `τ > 0`, and
(ii) every solution in the class stays in `C(t)` at every time, then two global solutions with the
same initial value agree on `[0, ∞)`. Induction over the segments `[kτ, (k+1)τ]`.

F1 (`IsSegmentFamily.exists_forall_of_uniformStep`) then gives existence and this lemma gives
uniqueness, separately. AMSY's `GlobalExistence/Bootstrap/` becomes two instances. ARMA's
Theorem 1.3 can use the same lemma.

**D5 (recommended).** Add it in `Toolkit/PDE/Continuation/`. Estimate: 0.1–0.2k lines, 1–2 h.
Resolves Stage 1 (c).

## 5. Optional: audits that save lines but fix no rule violation

- **Collision estimates.** `UpperBounds/` (4.5k) and `Coercivity/` (1.3k) predate the shared
  `NonCutoff/` trilinear estimates (Stage B) and overlap AA's hard-potential estimates. Audit each
  proposition against the shared statements, repoint where the hypotheses match. Caution: AMSY
  assumes only an angular tail bound (`AMSYKernel`), weaker than `IsPowerLawNonCutoff`; never switch
  AMSY to the stronger bundle ([[no-stronger-than-paper]]). Prefer stating the shared estimates under
  the tail bound where their proofs allow.
- **Local existence and non-negativity** (`LocalExistence/`, 7.2k): compare with AA's local
  existence and the framework positivity theorem used by ARMA Phase 5.

**D6 (recommended: after §§1–4, only if the user wants the line savings).** Estimate 11–21 h,
saving roughly 2–5k lines.

## 6. Small items (no decision needed)

- Lint leftovers: 3 names with underscores, 1 `simpNF` finding (`RealPhaseSobolev.norm_toComplex`),
  4 unused arguments.
- Deferred shared-file changes from the port (listed in `REFACTOR-LOG.md`): moving
  `FourierCharacter` to `NonCutoff/BobylevFormula/`, four small Toolkit merges, import-only edits.
  Apply when no AI edits those folders.
- `Supplementary/`: about half does not build. Decide before the public release whether to repair,
  archive privately or delete it.

## 7. Order, effort and acceptance

| Step | Content | Hours | Touches |
|---|---|---|---|
| S2.1 | §3 generator-form DMS, §4 uniqueness by segments | 4–7 | Toolkit only (new theorems) |
| S2.2 | §1 step A1: shared phase space and shared weak tests generic in `X` | 3–6 | shared Boltzmann folders used by JFA, AA, ARMA |
| S2.3 | §1 step A2: AMSY on the shared type (`X = 𝕋³`) | 12–20 | AMSY |
| S2.4 | §2 solution notion; f₂ via `EntropyDecay`; switch AMSY to §3 and §4 | 10–17 | AMSY |
| S2.5 | §6 small items | 2–3 | AMSY, Toolkit |
| (S2.6) | §5 audits, if approved | 11–21 | AMSY, shared |

Total S2.1–S2.5: about 31–53 h (calibrated from past refactors; bottom-up figures ran 1.5–1.9×
low). With two agents on disjoint steps, about 2–3 days.

**Coordination.** S2.1 can start at once (new Toolkit theorems only). S2.2 changes shared folders
the ARMA AI uses; schedule it at the ARMA AI's pre-Phase-4 checkpoint, or let the ARMA AI do it as
part of its shared weak-formulation step. S2.3–S2.5 touch only AMSY after S2.2.

**Acceptance (all in AMSY main):** no `maxHeartbeats` option above the default without a recorded
reason, no `synthInstance` option, no `respectTransparency`; one phase-space type shared with JFA,
AA and ARMA; the mode-wise `IsWeakSolution` gone (or only inside the Fourier isomorphism); no
mild-solution files; AMSY's DMS an instance of the Toolkit theorem; `Bootstrap/` as F1 + §4
instances; both theorems unchanged in statement (up to the type rename) with the standard axioms;
`#lint` clean except recorded exceptions. Expected size after S2.1–S2.5: about 58–62k lines
(48–51k code); with S2.6, about 55–58k.

## Decisions requested

| | Question | Recommendation |
|---|---|---|
| D1 | One shared phase space generic in the spatial domain, or a typed AMSY-only space | shared (A), in two steps; (B) as fallback |
| D2 | Public space real or complex | real; complex only inside the Fourier isomorphism |
| D3 | AMSY's solution notion | the shared Boltzmann weak equation on `𝕋³` + F0 for energy arguments |
| D4 | Generator-form generalized DMS in the Toolkit | yes, current theorem as corollary |
| D5 | Uniqueness by segments next to F1 | yes |
| D6 | Collision and local-existence audits | after S2.1–S2.5, only for the line savings |
