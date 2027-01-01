# Formalization rules

The rules for all Lean code in PDEResLib. They combine the project's own decisions with the Mathlib
standards that fit them. Where the two differ, the project rule is the one written here. A rule that
comes from a specific decision says so.

**Contents:** 1 Scope · 2 Hard rules · 3 Statements and hypotheses · 4 Names · 5 Style ·
6 Documentation · 7 Proofs and performance · 8 Reuse, placement and folders · 9 Checks ·
10 Design (guidance)

## 1. Scope

1. PDEResLib is the canonical library; edit it directly. Every design must be principled and
   permanent, with no seams or workarounds. New areas go through a design note with exact Lean
   statements, then a pilot, then batches.
2. Library code never imports problem or test files. Anything reusable in them is copied into a
   library folder.
3. Paper PDFs stay out of PDEResLib.
4. Leave `PDE/` alone in cleanups of `PDEResLib/`.

## 2. Hard rules

Work is not finished until all of these hold for every new or edited file.

1. The file compiles with no errors and **no warnings**.
2. No `sorry`, `axiom`, `admit` or `native_decide`. `#print axioms` shows only `propext`,
   `Classical.choice` and `Quot.sound`.
3. No `import Mathlib`, not even in demos. Imports are minimal.
4. Lines have at most **100 characters**, counted as characters and not bytes; import lines are
   exempt. Files have at most **1,500 lines**; longer ones are split by section.
5. Heartbeats stay at the default (200,000). Fix a slow proof (section 7) instead of raising the
   limit. If that fails, report the declaration, the measured count and what was tried before
   raising it, and never go above 1,000,000.
6. Never `set_option backward.isDefEq.respectTransparency false`. No local or scoped instance
   overrides, such as `attribute [local instance]`, to force elaboration.
7. Every declaration has a docstring and every file has a module docstring (section 6).
8. Existing statements and definitions are not changed without the user's approval.

## 3. Statements and hypotheses

1. **Never stronger than the source.** Hypotheses may be weaker than in the paper, never stronger,
   and are weakened actively as far as the proof allows. The docstring says where a statement is
   weaker than the source and why.
2. **As general as the proof allows.** Use an arbitrary `Filter` rather than sequences, `RCLike`
   when the proof works for both `ℝ` and `ℂ`, and the weakest type classes the proof uses.
3. **No unused assumptions**, neither hypotheses nor type class arguments.
4. **No proof terms in statements.** State results with plain functions and predicates
   (`T.resolvent lam x`), not with objects that carry proofs (`T.resolventCLM hT hlam`).
5. **Use Mathlib's notions** for standard concepts (`TendstoUniformlyOn`, `Equicontinuous`,
   `IsCompact`). A new notion needs a reason.
6. **Norms and measurability:** use Mathlib's `eLpNorm` together with measurability assumptions, not
   the `NormWithoutMeasurability` workaround.
7. **Approval.** Re-proving a lemma with its statement unchanged is allowed. New declarations,
   renames, moves, generalizations and deletions are recorded in the design note or statement log,
   if the area keeps one.
8. **Assumed results** appear only as explicit hypotheses, and only by user decision (e.g. Guo
   coercivity, the Landau local well-posedness theorem). They are documented as assumed, never
   hidden.
9. **Errors in papers are reported**, not silently fixed.
10. **Pitfalls:**
    - `ContDiff ℝ ⊤` means analytic; use `∞` for smooth;
    - `∫⁻` without `∂` swallows a following `+`;
    - a dimension binder `d` can be shadowed;
    - `Measurable θ₀` must not be dropped;
    - add `AEMeasurable` hypotheses when a statement compares lower integrals of arbitrary
      functions.

### Function spaces

1. Use mainly the spaces named in the final inequality (decision 15).
2. **Sobolev spaces** have one canonical setting, to avoid parallel versions that need bridges. The
   core choices (general `E`, Haar measure, `MemWkp`, …) are made in one place,
   `Toolkit/FunctionSpaces/Sobolev/Basic/`.
3. **Littlewood–Paley blocks of Schwartz functions** are written `χ.schwartzBlockOp j` and
   `χ.schwartzLowOp N` (and `separatedOutputOp` in the dyadic method), never as an explicit
   `fourierMultiplierCLM` (user decision, 2026-12-02).

### Kinetic theory

1. **Kernel hypotheses:** assume only the bound the proof uses, and only where the singularity is
   (near θ = 0). For He's Theorem 1.1 the sole angular hypothesis is `HasAngularTailBound`, with no
   pointwise bound on `b` (user decision, 2026-11-29). Forward support is a separate class
   (`IsForwardSupported`); for the bilinear `Q` it is not without loss of generality.
2. The non-cutoff operator is defined in cancellation form, with a truncation-limit theorem.
3. Estimates are proved for truncated kernels and passed to the limit.
4. Signed kinetic factors go through `signedWeakCollision`.
5. Use general dimension `d` everywhere, and `d = 3` for the AMUXY theorems.
6. Weighted Sobolev spaces are `H^m_ℓ = {f ∈ 𝓢′ : ⟨v⟩^ℓ f ∈ H^m}`, built on Mathlib's `MemSobolev`.

## 4. Names

1. **Case:** `snake_case` for theorems, `UpperCamelCase` for types, structures, classes and
   `Prop`-valued definitions, `lowerCamelCase` for other definitions. Inside a `snake_case` name, an
   `UpperCamelCase` object becomes `lowerCamelCase` (`tendstoUniformlyOn`, `hasCore`).
2. **A theorem name describes its statement**, conclusion first. Hypotheses follow `_of_`, and the
   relation is `_le`, `_lt`, `_eq`, `_iff`, `_comm` or `_mono`: `norm_resolventCLM_le`,
   `tendsto_resolvent_of_hasCore`. Keep names short.
3. **Namespace:** put a lemma in the namespace of the head symbol of its main hypothesis or
   conclusion, so that dot notation works. A general lemma declared inside a project namespace uses
   `_root_.`.
4. **People's names:** prefer a descriptive name. A person's name is allowed when Mathlib uses it
   (`SchwartzMap`, `young_*`), or when it is the standard name of the result and a descriptive name
   would be long or unclear. In every case the docstring gives the classical name. File names may
   use people's names freely.
5. **Hypothesis names** start with `h` and say what they are about (`hlam : ω < lam`).
6. No "jet" in new names.

## 5. Style

1. **Notation:** use standard Unicode notation (`ℝ`, `∀`, `≤`, `∫`, `‖f‖`). Write lambdas as
   `fun x ↦ …`, not `fun x => …` or `λ x`. `λ` is a keyword, so a variable is called `lam`.
2. `<|` instead of `$`.
3. **One goal at a time.** Focus each goal with `·`, on the same line as its first tactic.
4. **No Lean 3 tactics:** use `refine ?_`, `obtain`, `rcases`, `cases … with` and
   `induction … with` instead of `refine'`, `cases'` and `induction'`. Write
   `obtain ⟨…⟩ := proof`, not `obtain h : P` with the proof on later lines.
5. `change` alters a goal by unfolding; `show` only restates the current goal.
6. `simp` without a lemma list only closes goals. Elsewhere use `simp only [...]`.
7. On subtypes write `.val` and `.property`, not `.1` and `.2`.
8. No `open Classical` for a whole file. Use `open scoped Classical in` for one declaration, or
   `classical` inside the proof.
9. No `#check`, `#eval`, `#print`, `#min_imports` or debugging options (`pp.*`, `trace.*`,
   `profiler`) left in library files.
10. Close every `section` and `namespace`. No trailing whitespace, and no empty lines inside a
    declaration.
11. Break long lines after an operator or before `:=`. Indent continuation lines by 4 spaces in
    signatures and 2 in proofs.
12. Replace deprecated names with the ones the warning gives.
13. Never refer to generated names such as `_proof_1` or `match_1`.

## 6. Documentation

Each file starts, after the imports, with a module docstring. Leave out headings that have nothing
to say.

```lean
/-!
# Title

One paragraph: the mathematics, in words and formulas.

## Main definitions
## Main results          (each item: `name`: statement in words)
## Implementation notes  (why this proof, this generality)
## References            (author, title, journal or publisher, year; section numbers)
-/
```

1. A docstring states the result in mathematical language, starts with a capital letter or code, and
   ends with a full stop. Private helpers get one line.
2. A classical name is in bold: `**Trotter–Kato approximation theorem.**`
3. Sections inside a file use `/-! ### Heading -/`.
4. Docstrings in `Toolkit/` use neutral wording, with kinetic terms only in citations.

## 7. Proofs and performance

1. **Over 30 lines, search for a general theorem first.** Before writing a proof that will take more
   than 30 lines, or keeping one that has grown past that, search Mathlib and then PDEResLib for a
   general theorem that already gives the result or its main step. If there is one, use it.
2. **Split long proofs.** Over about 50 lines, look for lemmas to extract. No declaration is longer
   than 200 lines.
3. **Measure before optimizing**, in a scratch copy: `#count_heartbeats in` (with
   `import Mathlib.Util.CountHeartbeats` and `set_option Elab.async false in`), or
   `set_option profiler true in`.
4. **Usual causes of slow proofs:**
   - `nlinarith` with many hypotheses: supply the nonlinear fact and use `linarith`;
   - `positivity` on a constant defined by `set`: prove nonnegativity once and reuse it;
   - `gcongr` on a large goal: give the monotonicity lemma directly;
   - a long `refine (a.trans (b …))`: split it into named `have`s or separate lemmas;
   - a statement about a composite object: name the intermediate objects, give them `_apply` lemmas,
     and make the composite `irreducible`;
   - `obtain … := @lemma args` with large instance terms: write `have h := @lemma args` first.
5. **Use the specialized tactics** for their domains: `fun_prop`, `positivity`, `gcongr`, `module`,
   `abel`, `ring`, `field_simp`.
6. **No new `grind` or `simp_all`.** Name the lemma that does the work, or use one of the tactics
   above. These two hide the reason a step holds and break more easily when Mathlib changes. Uses
   that are already in the library may stay.
7. "Motive is not type correct" means the rewritten term occurs in a dependent argument. Use
   `congrArg` with `exact`, or restate the equation.
8. Inside a namespace that defines `map_add` or `map_sub`, the general lemma is `_root_.map_add`.

## 8. Reuse, placement and folders

1. **Search first**, in Mathlib and then in PDEResLib, before writing any lemma or designing
   anything.
2. **No duplicates.** A lemma that duplicates Mathlib is deleted and its callers repointed, with no
   alias. Internal duplicates are merged into one lemma in the right place. A private helper that
   turns out to be general is made public there.
3. **Placement:** generic mathematics goes in `Toolkit/`, which never imports the research areas. A
   result specific to one equation stays with that equation. Phase-space calculus goes in
   `KineticTheory/Foundations/PhaseSpace`.
4. **Folders:** no loose files next to subfolders, except `All.lean` and `README.md`, and no folders
   named `Library/`.
5. **Folder size:** review any folder with more than about 15 Lean files and propose a regrouping
   into subfolders of 5–12, by cohesion rather than count. Never regroup without the user's
   approval.
6. **`All.lean`**, where a folder has one, is updated when files are added, moved or removed.
7. **Cleanups are for structure**, not line savings, so they are done even when the gain is small.

## 9. Checks

Run everything from the repository root.

**Build**, including the modules that depend on the change:

```sh
lake build PDEResLib.<Module>
```

**Style linters**, on every new or edited file. They cover most of section 5, the line and file
lengths, and unused `Decidable` and `Fintype` arguments:

```sh
lake env lean -Dweak.linter.mathlibStandardSet=true PDEResLib/<path>/<File>.lean
```

**Declaration linters and axioms**, from a scratch file outside the library. After `in` comes the
package name, not a namespace:

```lean
import PDEResLib.<Module>
import Batteries.Linter

#lint only docBlame docBlameThm simpNF unusedArguments checkType synTaut simpComm
  impossibleInstance nonClassInstance unusedHavesSuffices in PDEResLib
#print axioms <main theorem>
```

| Linter | What it finds |
| --- | --- |
| `docBlame`, `docBlameThm` | public definitions and theorems without a docstring |
| `simpNF`, `simpComm` | `@[simp]` lemmas that are not in normal form, or that loop |
| `unusedArguments` | hypotheses and arguments never used |
| `checkType`, `synTaut` | ill-formed statements, and statements true by syntax alone |
| `impossibleInstance`, `nonClassInstance` | instances that can never apply, or are not of a class |
| `unusedHavesSuffices` | `have` and `suffices` steps never used |

**Imports:** `#min_imports` suggests a list. Confirm it by recompiling the file and everything that
depends on it, since other files may rely on an import indirectly.

**Checklist before calling work done**

- [ ] The build passes with no warnings.
- [ ] Both sets of linters report nothing.
- [ ] Main theorems use only the three standard axioms.
- [ ] No `sorry`, `maxHeartbeats` or `respectTransparency` in the changed files.
- [ ] Docstrings and module docstrings are complete.
- [ ] For every new or changed proof over 30 lines, a general theorem was searched for first.
- [ ] No new `grind` or `simp_all`.
- [ ] No existing statement changed without approval.
- [ ] `All.lean`, `README.md` and design notes are updated where they exist.

## 10. Design (guidance)

Considerations to weigh, not rules to check. Sections 2 and 3 take precedence.

1. **Plan from the mathematics** and from what the library already has. Other libraries are useful
   to consult, but they do not set the plan, and overlap with them is fine.
2. **Abstract where it is natural**, that is, where several proofs really use the same argument. Do
   not force different subjects into one general theory.
3. **Different proofs of the same result are welcome** when the methods are really different. This
   is not the duplication meant in section 8.
4. **Write for reuse.** Keep the equation out of a step that does not use it, and make each place
   where the equation enters a separate lemma, so that a related theory can replace only those.
