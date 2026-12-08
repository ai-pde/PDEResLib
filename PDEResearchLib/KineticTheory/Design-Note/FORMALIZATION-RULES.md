# Formalization rules

The rules every batch in PDEResLib follows (agents included). They come from the user's instructions
and from decisions made in the project; where a rule comes from a specific decision, it says so.

## 1. Where to work

1. Work only inside `/Users/weiran/pde_ai`; never look at other folders.
2. PDEResLib is the canonical library; edit it directly. It will become the public library **Meso**,
   so every design must be principled and permanent, with no seams or workarounds. New areas go
   through a design note, then a pilot, then batches.
3. Library code never imports `Problems.*` or `Galerkin.Tests.*`; anything reusable from there is
   copied into a library folder.
4. Paper PDFs stay out of PDEResLib, in `pde_ai/references/<topic>/`.
5. Leave `formalization/`, `PDE/`, `Problems/`, `Notes/` and `Pitfall/` alone in cleanups.
6. Before designing anything, search what pde_ai already has (`PDE/`, `Toolkit/`, Galerkin's
   abstract layer, …) and reuse as much as possible.

## 2. Statements and hypotheses

1. **Never stronger than the paper.** Hypotheses may be weaker than the source, never stronger, and
   are weakened actively as far as the proof allows. Docstrings say where a statement is weaker than
   the source and why.
2. **Kernel hypotheses:** assume only the bound the proof uses, and only where the singularity is
   (near θ = 0). For He's Theorem 1.1 the sole angular hypothesis is `HasAngularTailBound`, with no
   pointwise bound on `b` (user decision, 2026-11-29). Forward support is a separate class
   (`IsForwardSupported`); for the bilinear `Q` it is not without loss of generality.
3. **Function classes:** mainly the spaces named in the final inequality (decision 15).
4. **No edits to existing statements or definitions without asking the user.** Re-proving a lemma
   with its statement unchanged is allowed. Every new declaration, rename, move, generalization or
   deletion is logged in a statement-log TSV next to the design note
   (`kind  name  file  source  note`).
5. **Assumed results** appear only as explicit hypotheses, and only by user decision (e.g. Guo
   coercivity, the Landau local well-posedness theorem). They are documented as assumed, never
   hidden.
6. **Paper errors are reported**, not silently fixed: they go into the design note and the reports.
7. **Statement pitfalls to avoid:**
   - `ContDiff ℝ ⊤` means analytic; use `∞` for smooth;
   - `∫⁻` without `∂` swallows a following `+`;
   - a dimension binder `d` can be shadowed;
   - `Measurable θ₀` must not be dropped;
   - add `AEMeasurable` hypotheses when a statement compares lower integrals of arbitrary functions.
8. **Project conventions for kinetic theory:**
   - the non-cutoff operator is defined in cancellation form, with a truncation-limit theorem;
   - estimates are proved for truncated kernels and passed to the limit;
   - signed kinetic factors go through `signedWeakCollision`;
   - general dimension `d` everywhere, `d = 3` for the AMUXY theorems;
   - weighted Sobolev spaces `H^m_ℓ = {f ∈ 𝓢′ : ⟨v⟩^ℓ f ∈ H^m}`, built on Mathlib's `MemSobolev`.

## 3. Code quality

The Mathlib linters, naming and documentation conventions, and the check commands are in
`MATHLIB-STANDARDS-2026-12-04.pdf` (source `.tex` beside it).

1. No `sorry`, `axiom` or `native_decide`. `#print axioms` must show only `propext`,
   `Classical.choice` and `Quot.sound`.
2. Never `import Mathlib` wholesale, not even in demos. Minimize imports with `#min_imports` (then
   delete the command) and recompile.
3. Lines at most **100 characters** (counted as characters, not bytes); files at most **1,500
   lines**, longer ones split by section.
4. **No duplicates.** Search Mathlib and PDEResLib before writing any lemma:
   - a lemma that duplicates Mathlib is deleted and its callers repointed, with no alias;
   - internal duplicates are merged into one lemma in the right place.
5. **Naming follows Mathlib.** Theorem names describe the statement; the classical name goes in the
   docstring. A person's name appears in a declaration only where Mathlib itself uses one
   (`young_*`, `SchwartzMap`, …). Renames are logged.
6. **Placement:**
   - generic mathematics goes in `Toolkit/`, which never imports KineticTheory or the other research
     areas;
   - phase-space calculus goes in `KineticTheory/Calculus`;
   - Toolkit docstrings use neutral wording, with kinetic terms only in citations.
7. **Folder size:** review any folder with more than about 15 flat `.lean` files and propose a
   regrouping into subfolders of 5–12, by cohesion rather than count. Never regroup without the
   user's approval.
8. **Cleanups are for structure**, not line savings, so they are done even when the gain is small.
9. **Sobolev spaces:** one canonical setting in Meso, to avoid parallel versions that need bridges.
   Core Sobolev decisions (general `E`, Haar measure, `MemWkp`/`Wkp`/…) live only in `Core/`.
10. **Littlewood–Paley blocks of Schwartz functions** are written `χ.schwartzBlockOp j` /
    `χ.schwartzLowOp N` (and `separatedOutputOp` in the dyadic method), never as an explicit
    `fourierMultiplierCLM` (user decision, 2026-12-02).

## 4. Process

1. Agents never spawn agents of their own.
2. **Builds:** each agent builds only its own modules; the coordinator runs the integration and full
   builds between batches. No build is reported green unless it was actually seen to pass.
3. **Batch size:** each batch has a line budget (usually 250–800) and stops at a clean checkpoint
   rather than leaving work half done.
4. **Agent briefs** say what is already built and give exact file pointers and these rules. Every
   report is reviewed: build, sorries, line widths, duplicates; logs archived in the design-note
   folder.
5. **Coordination lessons:** audit targets before building; build foundations before their
   consumers; fix a recurring flaw once, at the source; no statement changes without approval.
6. **Estimates** give the bottom-up figure plus a calibrated one (×1.5–1.9, since bottom-up has run
   low). Sizes are reported both including and excluding appendices.
7. **Never commit.** The user commits.
7a. **Reports show paths.** Every report of finished work (coordinator or agent) lists every new
   and edited file with its path from the repository root, and each main theorem with its
   `file:line`, including validation and example files, so the user can open them directly
   (user, 2026-12-05).
8. **Records:** the design note (`BOLTZMANN-PROGRAMME-*.md`, §4c for the He chain) and the statement
   logs are kept current; reports (PDF, LaTeX, Markdown) are updated on request.
9. **Privacy:** none of the user's personal information goes to any outside service.
