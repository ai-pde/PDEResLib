# Structural refactor of AMSY-Hk: roadmap

Written 2026-12-03 for the AI that will carry out the refactor; revised 2026-12-04 (evening). Read this note in full before
starting; it is the specification. Where it says "decide", record the decision and its reason in
`Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/REFACTOR-LOG.md` (create it) and continue.

**Goal.** Turn the formalization of [11] (Alonso–Morimoto–Sun–Yang, non-cutoff Boltzmann with
polynomial-decay perturbations; folder `PDEResLib/KineticTheory/Boltzmann/Papers/AMSY-Hk/`) into
clean, readable, reusable library code, without changing what is proved:

1. the main theorems `localWellPosedness` (Thm 1.1) and `globalStabilityDecay` (Thm 1.2) keep
   their mathematical content (only the approved changes of §3 are allowed);
2. everything that does not contribute to them leaves the main code (already moved to the frozen
   `AMSY-Hk/Supplementary/` on 2026-12-04; from now on unused code is deleted);
3. linear existence uses the abstract framework `Toolkit/PDE/LinearEvolution/`;
4. the spaces become real Hilbert spaces named in PDE terms (`PhaseSobolev`), with complex numbers
   only inside Fourier arguments;
5. kernel hypotheses are bundled; statements are readable; folders are cohesive; heartbeats are
   at default wherever possible; generic results move to the library.

## Revision of 2026-12-04 (evening): read this first

**Status.**
- Thm 1.1 (`localWellPosedness`, `Existence/LocalTheorem.lean`) and Thm 1.2 (`globalStabilityDecay`,
  `Existence/GlobalFramework.lean`) are proved, standard axioms, no open hypotheses. AMSY-Hk had
  88,977 lines before the split.
- Phase 1 (framework extensions): done. Stage A (§4A) is partly superseded: `LinearInstance/` (about
  10k lines) instantiates the projection-free framework for **Thm 1.2's f₁**, with the extra
  `x`-derivative in `V`. **Lemma 7.1 (Thm 1.1) still runs on the Galerkin-in-`x` chain**; replacing it
  is Phase 5.
- Phase 3 (move non-contributing code to `Supplementary/`) is **done** (2026-12-04; "SPLIT DONE" in
  `WORK-LOG-2026-12-04.md`; record `SUPPLEMENTARY-MOVES-2026-12-04.md`). After it, main is 70,419
  lines in 305 files; both theorems rebuilt with standard axioms.

**Design problems this refactor must resolve** (user, 2026-12-04: "a full scale refactoring to
resolve the design problems"). Each is a phase or an item below:

| Problem | Where in this roadmap |
|---|---|
| Solution notion defined one Fourier mode at a time (`IsWeakSolution`), not as in the paper | Phase 4A (new; approval gate) |
| Galerkin truncation in `x` for the linear problem of Thm 1.1 | Phase 5 (Lemma 7.1 from the framework) |
| Complex spaces with real submodules, conjugation bookkeeping | Phase 4 |
| Spaces whose instances are found structurally (huge terms, heartbeat blow-up) | Phase 4, rule "typed spaces" |
| Two definitions of the linearized collision operator; a bridge between them | Phase 5A, U2 |
| Two solution notions for f₂ (mild and weak) | Phase 5A, U3 |
| Bridging layer in `LinearInstance/` (about 46% of its 10k lines translate framework objects back to mode moments) | removed by Phases 4A and 5 |
| Two conjugation APIs (`RealStructure` and the Gaussian `gaussianLpConj`/`gaussianPhaseConj`) | Phase 5A, U1 (or removed by Phase 4) |
| Lower-weight uniqueness plumbing duplicated in `Iteration*` next to the framework's uniqueness | Phase 5, item 4 |
| Duplicate coordinates and spaces: `torusModeCoeff` vs `phaseFourierCoeff`, `GaussianPhaseSpace` vs `GaussianSpatialSpace`, several velocity cutoffs | Phase 6, §9.3 |
| About 500 `maxHeartbeats` options, some at 2–7M; `respectTransparency false` options | Phase 6, §9.2 (after Phase 4 removes the cause) |
| `jet` names, unbundled kernel hypotheses, `let`-heavy statements | Phase 2 |
| Folder layout (`Existence/` with 140+ files) | Phase 6 |
| Kinetic-specific files in the Toolkit; generic files in the paper folder | Phase 7 (promotions and Toolkit cleanup) |

Each problem has an acceptance test in Phase 8 (§11, item 7). The refactor is finished only when
all of them pass, or when the user has accepted a recorded exception.

**Supplementary is out of scope** (user, 2026-12-04). Work on the main code only: do not build,
edit, repair or import anything in `AMSY-Hk/Supplementary/`, and do not move code into it. Build
targets are the main AMSY-Hk modules and the two theorems. If a change in main breaks a
Supplementary file, ignore it; the folder is frozen (its README lists the files that do not
compile). Unused code found later in main is deleted, not moved to Supplementary.

**Two stages** (historical; Stage A is no longer the next step).

- **Stage A — while Thm 1.2 is still being written by another AI** (§4A): instantiate the
  framework for Lemma 7.1 in **new files only**. No existing AMSY-Hk file is edited, renamed,
  moved or deleted in Stage A, so the other AI's work is never disturbed.
- **Stage B — after Thm 1.2 is proved** (Phases 0, 2–8): switch the main theorems to the new
  solver, delete the old chain, and do the full structural refactor.

**Preconditions for Stage A:** the framework extensions of §4 (projection truncation,
uniqueness) are finished and verified by the coordinator; `Toolkit/PDE/LinearEvolution/README.md`
lists them. Read the actual statements there; names in this note may differ.

**Preconditions for Stage B** (check before Phase 0; stop and report if one fails):

- Thm 1.2 is proved: `globalStabilityDecay` builds, `#print axioms` shows only `propext`,
  `Classical.choice`, `Quot.sound`, and `AMSY-Hk/README.md` lists no open hypotheses.
- No other AI is editing AMSY-Hk.

## 1. Rules

- Stay inside `/Users/weiran/pde_ai`. Never use git (the user commits). No sub-agents unless the
  user allows them.
- No `sorry`, `axiom`, `native_decide`, `import Mathlib` (minimal imports; check with
  `#min_imports` when an import list changes). Non-import lines ≤ 100 characters; files ≤ 1500
  lines (aim for 200–700).
- Mathlib naming and style. Descriptive names; no person names unless Mathlib uses them; never
  the word "jet". Docstrings on every public declaration, stating the paper reference.
- **Hypotheses never stronger than the paper's.** Main-theorem statements change only as in §3.
- **No duplicates and no aliases.** When a lemma duplicates Mathlib or the library, delete it and
  repoint callers; do not keep a renamed copy.
- Heartbeats: target default. Any `maxHeartbeats` above 400k needs a one-line justification in
  `REFACTOR-LOG.md`; nothing above 1M. Fix timeouts structurally (irreducible definitions with
  `_apply` lemmas, intermediate statements on component spaces, explicit type ascriptions), not
  by raising limits. Never use `backward.isDefEq.respectTransparency false`.
- Folder rule: about 5–12 direct `.lean` files per folder, more if cohesive (up to ~15–20);
  no folders with fewer than 3 files unless more are coming; a folder is describable in one
  sentence.
- Log every new, renamed, moved or deleted declaration in
  `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/statements/REFACTOR.tsv` (columns `action\told name\tnew name\told file\tnew file\tnote`).
- Build after each step; full build of `PDEResLib.KineticTheory.Equations.Boltzmann.Papers.«AMSY-Hk»`
  modules and the main theorems at the end of each phase. A phase is finished only when both main
  theorems build with standard axioms.

## 2. Baseline (Phase 0, 1–2 hours)

1. **Statement snapshot.** In a scratch file under `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/`, `#print` and save to
   `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/refactor-baseline/` the full statements of: `localWellPosedness`,
   `globalStabilityDecay`, `LocalWellPosedness`, `GlobalStabilityDecay`, `IsLocalSolution`,
   `IsWeakSolution`, `HasVelocityDissipation`, `WeightedJet.HasZeroHydroMoments`,
   `WeightedJet.HasNonnegativeDensity`, and the `#print axioms` output of both main theorems.
   Every later phase compares against this snapshot (§3 lists the only allowed differences).
2. **Line counts.** Per folder and total (`find … -name '*.lean' -exec cat {} + | wc -l`), and the
   number of `set_option maxHeartbeats` lines. Record in `REFACTOR-LOG.md`.
3. **Contribution closure.** Compute the declarations the main theorems depend on, transitively
   through types and proofs. Scratch file (adapt names; the Thm 1.2 file name may differ):

   ```lean
   import PDEResLib.KineticTheory.Equations.Boltzmann.Papers.«AMSY-Hk».Existence.LocalTheorem
   import PDEResLib.KineticTheory.Equations.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalTheorem
   open Lean

   partial def reach (env : Environment) : List Name → NameSet → NameSet
     | [], seen => seen
     | n :: rest, seen =>
       if seen.contains n then reach env rest seen else
       match env.find? n with
       | none => reach env rest (seen.insert n)
       | some ci =>
         let deps := ci.type.getUsedConstants ++
           ((ci.value?).map (·.getUsedConstants)).getD #[]
         reach env (deps.toList ++ rest) (seen.insert n)

   #eval show CoreM Unit from do
     let env ← getEnv
     let used := reach env [`KineticTheory.Boltzmann.AMSY.localWellPosedness,
       `KineticTheory.Boltzmann.AMSY.globalStabilityDecay] {}
     let pref := `PDEResLib.KineticTheory.Equations.Boltzmann.Papers.«AMSY-Hk»
     for (n, _) in env.constants.toList do
       if let some idx := env.getModuleIdxFor? n then
         let m := env.header.moduleNames[idx.toNat]!
         if pref.isPrefixOf m && !used.contains n && !n.isInternal then
           IO.println s!"{m}\t{n}"
   ```

   **Bug in the sketch above:** in this Lean version `ConstantInfo.value?` skips theorem bodies, so
   the closure stops early. Match on the constant instead:
   `match ci with | .thmInfo t => some t.value | .defnInfo d => some d.value | .opaqueInfo o => some o.value | _ => none`.
   The coordinator's working version is `refactor-baseline/` (closure output `decls.tsv` with line
   ranges); recompute it after Phase 2, because the split changed files. **Caveat:** the closure
   misses names used only inside tactics (`simp [foo]`, `linarith [foo]`) and instances found by
   search; a declaration is unused only if its name also appears nowhere else in main code, and
   instances never count as unused.

   Save the output (module, unused declaration) to `refactor-baseline/unused.tsv`. Ignore
   compiler-generated names (`match_`, `_proof_`, `eq_1`, `.proof_`, instances generated by
   `deriving`). Also save the list of AMSY-Hk modules with **no** used declaration (whole-file
   candidates) and with **some** unused declarations (split candidates).

   For orientation (measured 2026-12-03 for Thm 1.1 alone): 178 of 256 files are imported by
   `localWellPosedness`; outside `Spectral/` and the Thm 1.2 files only about 1.2k lines sit in
   unimported files (`Energy/CutoffLimit`, `Energy/CollisionDifferenceBound`,
   `Coercivity/WeightedSpatial`, `Energy/SpatialVelocityDissipation`, `Energy/SpatialCommutator`,
   …). Most of `Spectral/` (about 21k of 22.5k lines) is not used by Thm 1.1; Thm 1.2 uses the
   operator setup, the projections and the DMS decay.

## 3. Allowed changes to the main statements

These are approved by the user with this roadmap. Any other change needs the user's approval
first.

1. **Renames** (§5.1): `WeightedJet` → `PhaseSobolev` and the related names.
2. **Kernel bundling** (§5.2): the kernel hypotheses of both main theorems become one hypothesis
   `hK : AMSYKernel K s γ …` whose fields are exactly the current hypotheses (no field added,
   none strengthened).
3. **Real spaces** (Phase 4): if the real redesign is done, `f₀.IsReal` disappears because real
   is part of the type; everything else unchanged.
4. **The paper's weak formulation** (Phase 4A): `IsWeakSolution` becomes the integrated weak
   identity of [11] with real smooth test functions, not one Fourier mode at a time. **This change
   needs the user's approval of the new definition and of the equivalence statement before any
   main statement is switched** (present them in `REFACTOR-LOG.md` and stop for approval).

After each phase, compare the printed statements with the baseline: the only differences are
these. Write the comparison into `REFACTOR-LOG.md`.

## 4. Phase 1: framework extensions (abstract; done by the coordinator before Stage A)

The framework (`Toolkit/PDE/LinearEvolution/`, 1747 lines, verified 2026-12-03; read its
`README.md` and `KineticTheory/Design-Note/Foundation/LINEAR-EVOLUTION-FRAMEWORK.md`) assumes the
skew form `σ` is bounded on `V × H`. In [11] it is not: `H = Y_l` has two x-derivatives,
`σ(u, h) = (v·∇ₓu, h)_{Y_l}` needs a third one at the top order, and the viscous class (7.10)
regularizes only in v. [11] handled this by Galerkin truncation in x. Add, **abstractly** (no
kinetic content in these files):

1. **Projection truncation** (`Toolkit/PDE/LinearEvolution/Duality/Projection.lean`): orthogonal
   projections `P N` on `H` mapping `V`, `W` into themselves, `P N → 1` strongly on `V`, `W`, `H`,
   self-adjoint; `σ` given only on `⋃ range (P N)` (or on a dense core) with
   `|σ(P N u, P N h)| ≤ C N ‖u‖_V ‖h‖_H` and quasi-skew with a constant independent of `N`;
   `σ(P N u, h) = σ(u, P N h)`. Prove: the projected problems satisfy the existing hypotheses on
   `range (P N)` (so Theorems 1–3 apply there), the energy bound is uniform in `N`, and the limit
   `N → ∞` gives a weak solution tested on the core (as `Limit.lean` does for the time
   truncation). Reuse `Limit.lean`'s compactness lemmas.
2. **Uniqueness in a weaker norm** (`Uniqueness.lean`, framework Theorem 5): a second triple
   `W ↪ V₋ ↪ H₋` with `σ` bounded `W × V₋ → ℝ` and quasi-skew on `W` in `H₋`, and `b` Gårding with
   respect to `(V₋, H₋)`: two weak solutions in `L²(0,T;W) ∩ L^∞(0,T;H)` with the same data
   coincide. In [11] this is the lower weight `l − 2` (`frozenDifferenceEquation_memW`).
3. **Combined bound** (optional, `Limit.lean` follow-up): `‖u(t)‖²_H + c∫₀ᵗ‖u‖²_W ≤ E` a.e.
   (weakly closed convex set argument, about 150–250 lines). Only if (1)–(2) are done; [11] can
   live with the two separate bounds (it costs a factor 2 in constants).
4. Promote `exists_weakTendsto_subseq_of_norm_le` (in `Limit.lean`) to
   `Toolkit/FunctionalAnalysis/WeakConvergence/` if no equivalent exists there.

Same rules as the framework pilot: abstract only, default heartbeats, docstrings, log in
`KineticTheory/Design-Note/Foundation/statements/LINEAR-EVOLUTION.tsv`.

**Status: DONE and verified by the coordinator (2026-12-03, 20:00).** Files in
`Toolkit/PDE/LinearEvolution/`: `Projection.lean`, `Uniqueness.lean`, `EnergyLimit.lean`,
`ExtensionExample.lean` (1148 lines; build 3127 jobs; standard axioms; default heartbeats).
Read the files; the interface differs from the sketch above in these points:

- `ProjectedEvolutionData V W H`: as `LinearEvolutionData`, but the skew form is a partially
  defined map `skewForm : V →ₗ.[ℝ] StrongDual ℝ H` (its domain is the core), with projections
  `proj N : H →L[ℝ] H` and `projV N : V →ₗ[ℝ] V`. Hypotheses to verify: `proj_proj`,
  `inner_proj_left`, `tendsto_proj` (strong convergence on `H` only), `incWH_incVW_projV`,
  `projV_mem_domain`, `skewForm_projV`, `exists_norm_skewForm_projV_le` (bound depending on `N`),
  `abs_skewForm_self_le` (quasi-skew, constant independent of `N`). No projections on `W` needed.
- The projected problems live on the full spaces (`projected N : LinearEvolutionData`, with
  `σ(P_V N ·)`), so Theorems 1–4 apply without subtypes;
  `ProjectedEvolutionData.exists_weak_solution` is the existence theorem (weak form tested on
  `C¹` tests with values in the domain of `σ`).
- Uniqueness: `LinearEvolutionData.ae_eq_of_isWeakSolution` and
  `ProjectedEvolutionData.ae_eq_of_isWeakSolution`, with a `WeakerTriple W Vm Hm T`
  (`W ↪ V₋ ↪ H₋`) and a representation hypothesis `hrep`: every `φ` in a set `D ⊆ V₋` of dense span
  has a test vector `ψ` of the original problem with `⟪w, ψ⟫_H = ⟪w, φ⟫_{H₋}`, `σ(ψ, w) = σ₋(φ, w)`
  and `b(t; w, ψ) = b₋(t; w, φ)` (in [11]: `ψ` = `φ` times the inverse weight ratio
  `W^{2(l−2−|α|)}/W^{2(l−|α|)}`). **The weaker Gårding form must be essentially bounded in time
  (`MemLp ∞`)**; in [11] this holds because the background is in `L^∞(0, T; Y_l)`.
- The energy bound comes as two separate bounds (ess sup and time integral). The combined form is
  available only as the limit lemma `TimeDependent.ae_norm_sq_add_integral_le_of_weakTendsto`
  (`EnergyLimit.lean`); [11] does not need more.

## 4A. Stage A: Lemma 7.1 from the framework, in new files (4–6 hours, parallel with Thm 1.2)

**Status 2026-12-04: partly superseded.** The framework instance was built in `LinearInstance/`
for Thm 1.2's f₁ (spaces, forms, Gårding inequality, lower-weight uniqueness triple), not for
Lemma 7.1. The specification below remains the specification for Lemma 7.1, which is now done in
Phase 5 by reusing `LinearInstance/` (its spaces, `Transport`, `Garding`, `LowerInstance`) and
deleting the Galerkin chain. Read `LinearInstance/README.md` and `ProfileHypotheses.lean` first.

Goal: a complete proof of [11] Lemma 7.1 (existence for the frozen linear problem (7.1) with the
energy bound (7.2)) as an instance of the Hahn–Banach/Lions framework, next to the existing
proof, without touching it.

**Decision (user, 2026-12-04): this is the route for the refactoring.** One extra `x`-derivative
in `V`; transport bounded on `V × H`; duality in `L²(0,T;V)`; energy identity by the Gelfand chain
rule; the bound in the limit. No Fourier truncation in `x` anywhere in the refactored code.

**Design change (2026-12-04): no Galerkin truncation in `x`.** The existing chain truncates the
Fourier modes in `x` because the viscous class (7.10) has velocity regularity but no extra
`x`-derivative, so the transport `(v·∇ₓu, h)_{Y_l}` is not bounded on `V × H` (at the top
`x`-order it needs one more derivative). Put the extra `x`-derivative into `V` instead. Then the
base framework applies without projections: the duality step runs in the Hilbert space
`L²(0, T; V)` by Riesz (no `L^∞_t` space, which is how gap G1 is bypassed), the viscous solution has
`u ∈ L²(V)`, `∂ₜu ∈ L²(V′)` and its energy identity is the Gelfand chain rule in `(V, H)`, the
`L²`-in-time collision coefficient is handled by the framework's time truncation of `b`, and the
`L^∞(H) ∩ L²(W)` bound appears only in the limit `κ → 0` (lower semicontinuity). The collision
estimates of [11] act in `v` and commute with `∂ₓ`, so they hold on the larger `V` by density. Use
`LinearEvolutionData` (`Duality/Limit.lean`: `exists_weak_solution`), **not**
`ProjectedEvolutionData`. This removes the projection plumbing (commutation with transport,
convergence on symmetric mode sets, reality of truncations) and, for Thm 1.2, the projected
trial-space obligations.

**Where.** New folder `AMSY-Hk/LinearInstance/` (it becomes `LocalExistence/Linear/` in Phase 6).
Only new files. You may import any existing AMSY-Hk module; never edit one. If an existing lemma
needs generalizing, write the general version in your new file (the old one is deleted in
Stage B). Do not use names containing "jet" in new declarations even though the existing types
are still called `WeightedJet`.

**Spaces** (real Hilbert spaces, as the framework requires; use the real submodules
`WeightedJet.realSubmodule` from `Spaces/RealJet.lean` with the underlying real inner product,
and the conjugation API of `Spaces/RealStructure.lean`):

| Framework | [11] | Existing Lean object |
|---|---|---|
| `H` | `Y_l` | real part of `WeightedJet 0 m₀ k` |
| `W` | dissipation space (1.9) | real part of `WeightedJet s m₀ (k + γ/2)` |
| `V` | viscous class (7.10) **with one more `x`-derivative** | new: `u` in the real part of `WeightedJet 1 m₀ (k + 3m₀)` whose top (order-2) `x`-derivative components have one further `x`-derivative at the same velocity weight, i.e. `Σₙ ⟨n⟩² ‖û_a(n)‖² < ∞` for `a.order = 2`. `WeightedJet` hard-codes `x`-order ≤ 2 (`SpatialDerivative.order_le_two`), so define it as a closed subspace (graph of the extra multiplier `n ↦ 2πi n` on the top components, as `weightedJetSubmodule` does); decide the exact encoding in the first hour and record it |
| inclusions | weight/order inclusions | `WeightedJet.inclusion`, `viscousJetToCollisionTest` (composed with the inclusion of the new `V`) |
| core (dense only; no projections) | finite Fourier sums in `x` with Schwartz velocity coefficients | `spatialMode` sums; `WeightedJet.IsReal.sum_spatialMode`; density from `tendsto_eLpNorm_spatialProjection_sub` |

**Forms.**

1. *Skew form* `σ(u, h) = (v·∇ₓu, h)_{Y_l}`: exactly skew on the core (`skewConst = 0`) by the
   mode-wise cancellation in `Energy/Transport.lean` (`re_inner_weighted_transportTest_self`);
   **bounded on `V × H` with a constant independent of any truncation**, because `V` has the extra
   `x`-derivative (the factor `2πi v·n` on mode `n`) and the weight gap between `V` and `H` absorbs
   `|v|`. Extend from the core by continuity.
2. *Gårding form* `b(t)(w, v) = −(Q(μ + g(t), w), v)_{Y_l}` for the frozen background `g`
   (Lemma 7.1's hypotheses: `‖g‖_{L^∞Y_l} ≤ τ₀`, `μ + g ≥ 0`, `∫ D_l(g) ≤ τ₀²`). Continuity from
   Prop 2.2 (`Preliminaries/CollisionUpper`, the continuous forms used in `Existence/FrozenCollisionTest`);
   the `L²`-in-time operator bound from the background bound; strong measurability by composing the
   continuous map `g ↦ b` with the measurable background.
   **Gårding inequality** `c‖w‖²_W − a(t)‖w‖²_H ≤ b(t)(w, w)` with `a(t) = C(1 + D_l(g(t)))`: prove it
   once, forward, from the estimates the adjoint chain already uses —
   `Energy/ContinuousCoercivity` (continuous Prop 3.2), Prop 3.4 for the x-commutators
   (`Energy/SpatialCommutator` / `UpperBounds/SpatialCollisionJetExtension`), Prop 3.3 for the
   Maxwellian term, absorption (`Energy/AngularAbsorption`, `Energy/CollisionProfiles`). The
   adjoint-side files `Existence/AdjointCollisionEnergy`, `AdjointSecondDiagonal`,
   `AdjointTopDiagonal`, `AdjointTopProfiles`, `AdjointProfileNorms`, `AdjointDiagonalSum` contain
   the same estimates organized for the adjoint test; read them and reorganize the argument for
   the forward form (the framework supplies the adjoint direction). Smallness of `τ₀` enters only
   through `c > 0`.
3. *Regularizing form* `r = (2W⁶(λ₀ − Δᵥ)·, ·)_{Y_l}` plus the `x`-part
   `Σ_{a.order = 2} Σₙ |2πn|² ‖û_a(n)‖²` (weighted as in `V`), coercive on the new `V` by (7.5)
   (`Energy/Viscosity.lean`) and Parseval.
4. *Data* `u₀ = f₀`, source `F = Q(g, μ)` as an element of `L²(0, T; W′)` (Prop 3.3 /
   `Existence/MaxwellianSourceBound`).

**Results to prove.**

1. `exists_frozen_linear_solution_of_framework`: existence of a weak solution of (7.1) with the
   energy bound (7.2) (two separate bounds are acceptable: `ess sup ‖f(t)‖²_{Y_l} ≤ E` and
   `∫ D_l(f) ≤ E/c`), from `LinearEvolutionData.exists_weak_solution` (base framework, no
   projections).
2. `isWeakSolution_iff_framework`: the framework's weak solution is a weak solution in the sense
   of the existing frozen solver (`Existence/FrozenGalerkinLimit`, `exists_frozen_galerkin_limit`,
   and the weak form it uses), so that Stage B can switch the callers without changing any other
   statement. If the two weak formulations differ (test classes, pairing), prove the implication
   needed by the callers of `exists_frozen_galerkin_limit` and document the difference.
3. Uniqueness of (7.1) in the class, from `LinearEvolutionData.ae_eq_of_isWeakSolution`
   (`Uniqueness.lean`, `WeakerTriple`) with `H₋ = Y_{l−2}`, `V₋`, `W` as in the lower-weight energy
   of `frozenDifferenceEquation_memW`.

**Positivity.** `Toolkit/PDE/LinearEvolution/Positivity/` (verified 2026-12-03) proves the `L²`
weak maximum principle for unprojected problems (`NegPart.exists_nonneg_weak_solution`); the
projection-free instance removes the obstruction that Fourier projections do not commute with
`v ↦ v₋`. It still does not apply in the `Y_l` triple itself: the negative part of a function with
two `x`-derivatives need not have two `x`-derivatives, and `⟪v₊, v₋⟫ ≥ 0` fails for second-order
norms. So in Stage A keep [11]'s own non-negativity proof (`Existence/NonNegativity`,
`FrozenDensityPositivity`, the `*Sign*` files), adapted only to the new solution. In Stage B the
alternative is: the framework's positivity in an `L²`-type triple (weighted `L²` in `v`, no
`x`-derivatives) plus identification with the `Y_l` solution by uniqueness in the weaker triple
(the "positivity of a solution built in a stronger triple" lemma proposed for
`Positivity/`); adopt it only if it is shorter than the adapted [11] proof.

**Rules for Stage A.** Those of §1, plus: new files only; build only your own modules; if a build
fails because the other AI is mid-edit in a file you import, wait and retry, do not fix its file.
Log declarations in `REFACTOR.tsv` with action `new (Stage A)`. Time box: if the Gårding inequality
does not close within 3 hours, state precisely which estimate is missing, prove everything else
with the Gårding inequality as an explicit hypothesis of the instance, and report.

**Done when:** the three results build with standard axioms, `REFACTOR-LOG.md` records the
instance and the line count, and nothing outside `AMSY-Hk/LinearInstance/` changed.

## 5. Phase 2: names, kernel bundle, statements (3–5 hours)

### 5.1 Renames (mechanical; one scripted pass, then build)

| Current | New |
|---|---|
| `WeightedJet s m₀ k` | `PhaseSobolev s m₀ k` ("phase" = phase space (x, v)) |
| `WeightedJet.component a` | `PhaseSobolev.derivative a` |
| `WeightedJet.SameTopCoeffs` | `PhaseSobolev.SameFunction` |
| `WeightedJet.energy` | `PhaseSobolev.energy` |
| `weightedJetSubmodule` | `phaseSobolevSubmodule` |
| `interpolatedJetWeight` | `interpolatedDerivativeWeight` |
| `weightedJetGelfand` | `phaseSobolevGelfand` |
| `RJet`, `PhaseJet` | `RealPhaseSobolev`, (decide from use) |
| `spatialCollisionJetModes` | `spatialCollisionModes` |
| `exists_inviscid_jet_limit`, `adjointTimeTestJet`, `realViscousJetToEnergyPhase`, `*_jet_*` | drop "jet" (e.g. `exists_inviscid_limit`, `adjointTimeTest`, `realViscousToEnergyPhase`) |
| docstrings "jet(s)" | "phase Sobolev field", or the paper's `Y_l` / (1.9) / (7.10) |
| file names `JetEmbedding`, `JetProduct`, `JetEnergy`, `SpatialCollisionJetExtension` | `PhaseSobolevEmbedding`, `PhaseSobolevProduct`, `PhaseSobolevEnergy`, `SpatialCollisionExtension…` (merge if a target exists) |

After the pass: `grep -rn -i "jet"` in AMSY-Hk returns nothing.

### 5.2 Kernel bundle

Create `AMSY-Hk/Preliminaries/Kernel.lean`:

```lean
/-- The collision kernel hypotheses of [11]: (1.2)–(1.3) and the conditions used in §§2–7. -/
structure AMSYKernel (K : CollisionKernel 3) (s γ : ℝ) : Prop where
  tail : ∃ B, HasAngularTailBound K s B
  forward : IsForwardSupported K
  measurable_kin : Measurable K.kin
  kin_eq : ∀ r ≥ 0, K.kin r = r ^ γ
  s_pos : 0 < s
  s_lt_one : s < 1
  γ_pos : 0 < γ
  γ_le_one : γ ≤ 1
  grazing : ∃ a c C, a ∈ Ioc 0 (π / 2) ∧ 0 < c ∧ 0 < C ∧
    ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (cos θ) ∧ K.ang (cos θ) ≤ C * θ ^ (-2 - 2 * s)
```

(Decide whether the existentials `B`, `a`, `c`, `C` are better as explicit parameters; existential
is simpler for users, explicit keeps constants trackable. Pick one and use it everywhere.)
Derive once, as lemmas on `AMSYKernel`, every consequence currently re-derived locally: the DMS
grazing lower bound (`angularSurfaceLowerBound`), `HasFiniteMomentumTransfer`, the weight
thresholds, `γ + 2s > 0`, etc. Then replace the repeated hypothesis blocks (`hK hfwd hk hkin hs₀
hs hγ hγ₁ ha hc hC hang`, about 300 theorems) by `(hK : AMSYKernel K s γ)`. Lemmas that need only
part of the bundle keep only those hypotheses (do not make a lemma depend on more than it uses).

### 5.3 Readable statements

- Lift `let`s in statements (875 `let` lines measured) into named definitions with `_def`/`_apply`
  lemmas when the same expression recurs (weights `k − 2m₀ + γ/2`, the frozen background `μ + g`,
  test families). Keep a `let` only when it is used once and short.
- Weight conditions: collect the threshold inequalities (`3/2 + max (4+γ) (3+γ+2s) < k − 2m₀`,
  `(1/2)(w − (3+γ)/2 − 2) ≥ 2·2²`, `9 + γ ≤ l′`, Remark 7.1, …) into named predicates
  (`AMSYWeight k m₀ s γ`) with one lemma deriving each use.

## 6. Phase 3: classify and move non-contributing code (2–3 hours)

**Status: done by the coordinator (2026-12-04; see "SPLIT DONE" in the work log and
`SUPPLEMENTARY-MOVES-2026-12-04.md`).** Whole files with no used declaration were moved (the
superseded projected f₁ chain to `Supplementary/ProjectedPolynomial/`), and unused declarations of
mixed files with at least 50 unused lines were moved to same-topic files under `Supplementary/`.
Left in main on purpose: unused declarations in files with fewer than 50 unused lines (about 2k
lines over about 200 files) and declarations still named in main code. Remove them during the
phases that rewrite those files (Phases 4–6), and recompute the closure at the end (Phase 8).
The text below is the original specification.

Using the Phase 0 closure (recompute after Phase 2 renames):

1. Create `AMSY-Hk/Supplementary/` with a `README.md`: "Results of [11] and auxiliary results
   formalized during the project that the main theorems do not use; kept compiling for future
   use." Mirror the origin folders inside it (`Supplementary/Spectral/`, `Supplementary/Coercivity/`,
   …) so a reader can find where something came from.
2. **Whole files** with no used declaration move as they are.
3. **Mixed files**: move the unused declarations into a file of the same topic under
   `Supplementary/` (e.g. `Supplementary/Coercivity/WeightedPairing.lean`); keep the used ones.
   Never duplicate a declaration to make both sides compile: Supplementary may import main files,
   main files never import Supplementary.
4. Expected content (verify with the closure): most of `Spectral/` — the paper route of §4.1
   (`GaussianSpectrum/`: Thm 4.1, Props 4.3–4.5, Lemma 4.1 repair, Thm 4.2), `WeightedDissipation/`
   (Thm 4.3, conditional), the Thm 4.4 / Cor 4.2 assembly (`DMS/GeneratorModes`,
   `DMS/Enlargement`, `Splitting`, `BoundedPart`, `EnlargedOperator`, `WeightedEmbedding` if unused,
   `CutoffIdentity`), `GrazingCommutator`; the extended-real Prop 3.2 machinery
   (`Coercivity/WeightedPairing`, `WeightedCutoffDissipation`, `WeightedSpatial`, parts of
   `WeightedSobolev`), `Energy/CutoffLimit`, `Energy/CollisionDifferenceBound`,
   `Energy/SpatialVelocityDissipation`, `Energy/SpatialCommutator`, and any Thm 1.1/1.2 helpers
   that ended up unused. The load-bearing spectral part stays in main: the operator `L(μ)` (S1),
   the macro projections (`PhaseMacroProjection`, `WeightedMacroProjection`), the DMS decay chain
   (`DMS/Hypocoercivity`, `ModeOperator`, `ModeGeneration`, `MacroTransport`,
   `HypocoercivityModes`, `GaussianDecay`, …).
5. Supplementary code receives only the mechanical changes of later phases needed to compile
   (renames, moved imports); no restructuring. Its declarations keep their names.
6. Record the classification (file → main/Supplementary, with line counts) in `REFACTOR-LOG.md`.

## 7. Phase 4: real spaces (6–10 hours; decision point)

Goal: `PhaseSobolev` and the spaces used in statements are real Hilbert spaces; complex numbers
appear only inside Fourier arguments.

Design (recommended): the real space is the fixed-point subspace of the conjugation of
`Spaces/RealStructure.lean` (`WeightedJet.conjugation`, `conjugation_eq_self_iff`):

```lean
def PhaseSobolev (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Submodule ℝ (PhaseSobolevℂ s m₀ k) :=
  { carrier := {f | conjugation f = f}, … }   -- closed, hence a real Hilbert space
```

with the complex space renamed `PhaseSobolevℂ` (internal; used by Fourier-mode proofs). Then:

- statements take `f : PhaseSobolev s m₀ k`; `IsReal` hypotheses disappear (§3.3);
- operators on real fields are restrictions of complex operators commuting with the conjugation
  (`WeightedJet.IsReal.map` gives the restriction);
- pairings are real inner products (`WeightedJet.inner_eq_ofReal_re` relates them);
- the `_neg_conj`, `IsReal`, `realFrozenSlice`, `realComponent` bookkeeping in proofs goes away;
  mode-level lemmas (Prop 3.4, Galerkin) stay complex and are applied to the complexification.

**Typed spaces with named instances (required).** Each space used in statements is a type
(a one-field structure, as the Toolkit's `WkpSpace`), with its `NormedAddCommGroup`,
`InnerProductSpace ℝ` (through `InnerProductSpace.ofCore` or `Submodule.innerProductSpace` stated
once) and `CompleteSpace` instances declared once, globally, with names. Remove every `scoped` and
`local` instance override (`ProjectedSpace.*`, `ForwardProfileInstances.*`, `ForwardFormInstances.*`,
`attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace`) and every priority
game. Measured on 2026-12-04: with structurally found instances, a simple inequality about a
forward-record object prints as about 500k characters (nested `Submodule`/`PiLp`/`Option`-sum
instance terms plus per-declaration `_proof_n` constants), and each restatement, `rw` or argument
handover of such a type costs 50–250k heartbeats; the last hypothesis of Thm 1.2 had to be split
into four declarations (`ProfileMixedSource.lean`) to stay under the cap. After this phase,
re-measure one of those declarations (`exists_mixed_force_clause`) and record the heartbeats.

Also decide, and record, how these spaces relate to `KineticTheory/Equations/Boltzmann/PhaseSobolev/`, the
shared weighted phase Sobolev space being built for AMUXY JFA 2012 on `ℝ³ₓ × ℝ³ᵥ` (user decision
2026-12-04: Boltzmann-specific shared infrastructure goes to a shared Boltzmann folder, not the
Toolkit and not `KineticTheory/Calculus/`). If that construction admits `𝕋³ₓ` as the spatial
domain without delaying this phase, define [11]'s real spaces through it; otherwise keep them in
`AMSY-Hk/Spaces/` and record the unification as future work.

Procedure: introduce the real type and the restriction lemmas first (`Spaces/`), then convert
statements bottom-up (Spaces → Energy → Existence → main theorems), building after each file.
**Time box**: if after 4 hours fewer than half of the `Existence/` statements are converted, stop
and report to the user with what blocks the conversion (do not fall back to the complex spaces on
your own: real spaces are one of the design problems this refactor must resolve; the user decides
any exception).

## 7A. Phase 4A: the paper's weak formulation (4–8 hours; approval gate)

The current `IsWeakSolution` (`Spaces/WeakForm.lean`) tests the equation one spatial Fourier mode at
a time with complex Schwartz velocity tests. [11] states its solutions with the integrated weak
identity tested against real smooth functions of `(t, x, v)`. The mode-wise notion is the root of
the bridging layer in `LinearInstance/` (framework objects translated back to mode moments) and of
the complex bookkeeping in the Thm 1.2 assembly.

1. Define `IsPaperWeakSolution` exactly as [11] states it (real, smooth compactly supported tests in
   time × torus × velocity, the collision term through the continuous form of Prop 2.2, initial
   trace as in the paper). Write it next to the old definition; do not switch anything yet.
2. Prove the equivalence `IsWeakSolution ↔ IsPaperWeakSolution` on the solution class of the main
   theorems (density of finite Fourier–Schwartz sums in the real test space; this is the
   identification [11] uses implicitly).
3. **Stop and present** the definition, the equivalence and the proposed switched statements of
   `LocalWellPosedness` and `GlobalStabilityDecay` in `REFACTOR-LOG.md`; wait for the user's approval
   (§3.4).
4. After approval: switch the definitions in the statements, re-prove the main theorems through
   the equivalence, then rewrite the consumers in `LinearInstance/` against the paper form directly
   (the framework's weak equation and the paper identity agree on real smooth tests), deleting the
   mode-moment translations (`ForwardMixedForceAgreement`, `PolynomialWeakEquation.real_mode_test`,
   `forward_rhs_sum*`, the `SeparatedTests`/`ForwardPhysicalTests` mode plumbing) where they become
   unused. Expected saving: 2–4k lines.

Time box 8 hours. If the equivalence does not close, keep both definitions with the proved
direction, record what is missing, and continue with Phase 5.

## 8. Phase 5: switch to the framework solver and delete the old chain (3–5 hours, Stage B)

**Status 2026-12-04:** item 3 (Thm 1.2's f₁ solver on the framework) is done, in `LinearInstance/`;
the projected f₁ chain is in `Supplementary/ProjectedPolynomial/`. Items 1, 2, 4 and 5 for
Lemma 7.1 / Thm 1.1 remain: reuse `LinearInstance/` (its `V` already carries the extra
`x`-derivative), then delete the Galerkin-in-`x` chain of Thm 1.1 (user decision 2026-12-04: one
extra `x`-derivative in `V`, duality in `L²(0,T;V)`, energy identity by the Gelfand chain rule, the
bound in the limit; no Fourier truncation in `x` anywhere in the refactored code).

Stage A built the instance in `AMSY-Hk/LinearInstance/`. In Stage B:

- Repoint every caller of `exists_frozen_galerkin_limit` (Lemma 7.1: the local iteration,
  `FrozenIterationBall`, `LocalTheorem`) to `exists_frozen_linear_solution_of_framework`.
- Do the same for Thm 1.2's f₁ solver (item 3 below), reusing the Stage A Gårding proof.
- Replace the lower-weight uniqueness plumbing by the Stage A uniqueness result.
- Then delete the superseded chain (item 5). If Phase 4 converted the spaces to real types,
  first adapt the instance to them (it was written on the real submodules).

For reference, the instance as specified in §4A:

1. **Instance file** `LocalExistence/Linear/Instance.lean`:
   - `H` = real `Y_l` (`PhaseSobolev 0 m₀ k`), `W` = real (1.9) space (`PhaseSobolev s m₀ (k+γ/2)`),
     `V` = real (7.10) viscous class **with one more `x`-derivative** (§4A); inclusions from
     `Spaces/` (`viscousJetToCollisionTest` renamed);
   - `σ` = the transport pairing `(v·∇ₓu, h)_{Y_l}`, exactly skew on the core of finite Fourier
     sums (`skewConst = 0`; `Energy/Transport` has the mode-wise cancellation) and bounded on
     `V × H`;
   - **no projections**: `LinearEvolutionData`, not `ProjectedEvolutionData` (§4A, design change
     2026-12-04); finite Fourier sums serve only as the dense core;
   - `b(t)(w, v) = −(Q(μ + g(t), w), v)_{Y_l}` (continuous form via Prop 2.2), its
     `L²`-in-time bound from the background bound, and **Gårding** from the existing estimates:
     the continuous Prop 3.2 (`Energy/ContinuousCoercivity`), the commutator (3.26) (Prop 3.4),
     the Maxwellian term (Prop 3.3), and the absorption (`Energy/AngularAbsorption`,
     `CollisionProfiles`); `a(t) = C(1 + ‖g(t)‖²_W)`. This is the content of
     `AdjointCollisionEnergyBound` and the `Adjoint*Diagonal*`/`*Profiles` files, now proved once
     for the forward form (the adjoint direction comes from the framework);
   - the regularizing form `r = 2W⁶(λ₀ − Δᵥ)` (`Energy/Viscosity`, (7.5)) plus `−Δₓ` on the top
     `x`-components.
2. **Lemma 7.1 from the framework**: existence and the energy bound (7.2) from
   `LinearEvolutionData.exists_weak_solution`; the J-bound (7.3) and non-negativity stay as they
   are (`*Sign*`, `NonNegativity`, `FrozenDensityPositivity`), adapted to the new solution type.
3. **Thm 1.2 f₁ solver**: the same instance with `b(t)` extended by `−(Q(·, μ), ·)` and
   `M(χ_R ·, ·)` (bounded, nonnegative) and the source `Q(f, f₂)`; reuse the Gårding proof. This
   replaces the projected f₁ chain of Thm 1.2 (`GlobalPolynomial*` trial-space files: the mixed
   trial bound, the projected forward bound uniform in modes and viscosity, the projected traces);
   the (E1) energy estimate becomes the framework's energy bound for this instance.
4. **Uniqueness** (Thm 1.1 and the identification f₁ = f − f₂ in Thm 1.2): the framework's
   Theorem 5 with `H₋ = Y_{l−2}`.
5. **Delete** the superseded plumbing once nothing uses it (recompute the closure): expected the
   `Adjoint*` test-mode/residual/Riesz/time-test/data files (keep or move the collision-estimate
   content into the Gårding proof), `Projected*` plumbing, `Viscous*`, `Inviscid*`, the solver
   assembly in `Frozen*`, the forward-energy plumbing in `Phase*`, `Energy/WeakTimeEnergy`,
   `Energy/ShortTime` (replaced by framework/Toolkit lemmas), and the lower-weight uniqueness
   plumbing in `Iteration*`. Deleted declarations go in `REFACTOR.tsv` with action `deleted`.
   Expected net saving: about 5–7k lines.

## 8A. Phase 5A: unifications found in the Thm 1.2 review (5–9 hours, Stage B)

Added 2026-12-03 after the review of the Thm 1.2 code. Three duplications in the Gaussian part
(Step C, about 5.5k lines against a planned 1.5–3k) and its interface with the rest. Do them after
Phase 5 (the framework solver is in place) and before Phase 6 (folders). Each item: build, axioms,
`REFACTOR.tsv` entries (`merged` / `deleted`), line counts before and after in `REFACTOR-LOG.md`.

**U1. One conjugation API for `L²(ν)`-type spaces** (expected saving 200–300 lines).
`Spaces/RealStructure.lean` defines the conjugation on tempered distributions, the weighted Bessel
spaces, the phase `L²` and `WeightedJet`, with the transfer lemma `intertwine_of_map_fixed` and
`IsConjSymmetricFamily`. The Gaussian spaces of the DMS code (`GaussianVelocitySpace`, the
Gaussian phase space) are not covered, so `Existence/GlobalGaussianReal.lean` (510 lines) defines
its own `gaussianLpConj`, `gaussianPhaseConj` and proves commutation with collision, transport,
mode operator, semigroup, cutoff and Volterra solution by hand.
1. Generalize the conjugation to `Lp ℂ p ν` for any measure `ν` (pointwise `conj`; isometry,
   involution, fixed points = a.e. real functions) and to Fourier-mode families on the torus (the
   `phaseConjugation` pattern: `n ↦ conj (û (−n))`). The existing instances (`temperedConjugation_lp`,
   `phaseConjugation`) become special cases; the Gaussian ones are new instances.
2. Rewrite the commutation lemmas of `GlobalGaussianReal` through `intertwine_of_map_fixed`
   (operators commuting with the conjugation map real fields to real fields) and the closure lemmas
   of `IsConjSymmetricFamily` (`comp`, `add`, `sub`, …). Keep only the operator-specific facts
   (symbol identities such as `transportSymbol_neg_mode`).
3. If Phase 4 made the spaces real, most of these lemmas become restriction lemmas; do U1 in the
   form that matches the outcome of Phase 4.

**U2. One definition of the linearized collision operator** (expected saving 400–600 lines).
The linearized operator is defined twice: in the spectral code (`Spectral/DMS/ModeOperator`,
`FormCore`, on the Gaussian space) and in the existence code (the physical collision forms,
`weakCollision`-based, on `Y_l`). `Existence/GlobalGaussianCollisionBridge.lean` (695 lines) proves
they agree on the tests used.
1. Choose the canonical object: the continuous bilinear collision form on Schwartz functions (the
   library's `weakCollision`), extended by density to the spaces in use. The spectral code's mode
   operator is then *defined* from it (mode by mode, with the Gaussian weight), and its form-core
   lemmas become consequences.
2. Move the identities still needed (Gaussian conjugation of the form, mode decomposition) next to
   the definition; delete the bridge. Do not change the statements of `Spectral/` theorems used
   by Thm 1.2 (they are paper-local and may be reformulated only in their proofs).
3. Time box 3 hours; if the spectral code depends on its own definition in ways that do not
   transfer, keep the bridge, but move it to `Spaces/` (or `Spectral/`) as the single documented
   interface, and record why.

**U3. One notion of solution for f₂: weak solutions only** (expected saving 1.3–1.7k lines; the
largest item). Thm 1.2's plan defined f₂ as the mild solution of the Volterra equation
`f₂(t) = ∫₀ᵗ S(t − τ) M χ_R (f − f₂)(τ) dτ`, because the decay came from the DMS semigroup bound
`‖S(t)‖ ≤ 2 e^{−κt}`. The rest of the proof uses weak solutions, so the code proves an energy
inequality for the mild solution by density and l.s.c. and then mild ⇒ weak (about 2.3k lines:
`GlobalGaussianForcedEnergy`, `ModeEnergy`, `Dissipation`, `WeakEquation`, `Test`, `Cutoff`, `Mild`,
`DampedMild`, …).
1. **Construct f₂ with the framework.** The Volterra equation is the linear problem
   `∂ₜ f₂ + (B + M χ_R) f₂ = M χ_R f`, `f₂(0) = 0`, with `B` the linearized operator (transport +
   collision) on the Gaussian space with two `x`-derivatives and `M χ_R` bounded: a
   `LinearEvolutionData` instance (H = G₂, V = the Gaussian form domain, Gårding form from the
   Gaussian coercivity; no projection needed). Existence, uniqueness and the energy inequality come
   from the framework.
2. **Decay from the DMS functional along weak solutions** (new abstract lemma, 300–500 lines, in
   `Toolkit/PDE/LinearEvolution/` or next to the DMS theorem): for the modified entropy
   `H(f) = ½‖f‖² + ε re⟪(B† + A) f, f⟫`, if the auxiliary operators `B†`, `A` map `H` into `V`
   boundedly, then for a weak solution with source `F`, `t ↦ H(f(t))` is absolutely continuous and
   `d/dt H(f) ≤ −c H(f) + C ‖F‖²` (via the framework's chain rule on the Gelfand triple); hence
   `e^{λt}`-weighted bounds of `f₂` by the source. This replaces `re_inner_apply_le_of_lyapunov`
   along semigroup trajectories.
   **Check first:** that the auxiliary operators of `Spectral/DMS/HypocoercivityModes.lean` map into
   `V` uniformly in the mode `n` (their range is a fixed finite set of Gaussian polynomials on each
   mode, so this should hold). If it fails, use the fallback.
3. **Fallback (U3′):** keep the semigroup and prove once, abstractly in
   `Toolkit/PDE/LinearEvolution/`, that for a Gårding-form problem whose operator generates a
   `C₀`-semigroup the mild (Duhamel) solution is the unique weak solution and satisfies the energy
   inequality; the Thm 1.2 files become an instance (expected saving about 1–1.3k lines).
4. Reuse: the weak-solution DMS lemma is also what the whole-space decay of AMUXY ARMA 2011
   (Phase 7 of its roadmap) needs, frequency by frequency; write it in the general form there.
5. Delete the mild-solution energy and mild ⇒ weak files once the closure shows them unused.

Expected total of Phase 5A: about 1.9–2.6k lines saved (U3′ instead of U3: about 1.6–2.2k).

## 9. Phase 6: folders, heartbeats, duplicates (3–5 hours)

### 9.1 Target layout of AMSY-Hk

```
AMSY-Hk/
  README.md                 theorem map: paper result → Lean declaration, deviations, revisions
  Main/                     LocalStatement, GlobalStatement, LocalTheorem, GlobalTheorem, Kernel bundle use
  Spaces/                   PhaseSobolev (real/complex), real structure, weak form, embeddings, products
  Preliminaries/            §2: Props 2.2–2.4, App. B, kernel bundle (`Kernel.lean`)
  UpperBounds/              §3: Props 3.1, 3.3, 3.4
  Coercivity/               §3: Prop 3.2 (continuous form; Schwartz version)
  Energy/                   §6: energy estimates (6.3)–(6.10)
  Spectral/                 the load-bearing operator, projections, DMS decay
  LocalExistence/           §7
    Linear/                 framework instance, Lemma 7.1
    NonNegativity/          sign tests, negative parts, positivity
    Iteration/              (7.18)–(7.29), contraction, uniqueness, local theorem assembly
  GlobalExistence/          Thm 1.2
    Conservation/           hydrodynamic moments
    Gaussian/               G₂, f₂ as a framework (weak) solution, DMS decay along weak solutions,
                            dissipation (E2) (after Phase 5A: no mild-solution files)
    Polynomial/             f₁ equation and (E1)
    Bootstrap/              continuation, smallness, closing, assembly
  Supplementary/            non-contributing results (Phase 3)
```

Map today's `Existence/` (142 files) by prefix: `Adjoint*`, `Projected*`, `Viscous*`, `Inviscid*`,
`Frozen*` (solver part) → `LocalExistence/Linear/` (most deleted in Phase 5); `*Sign*`,
`Negative*`, `Smooth*`, `NonNegativity`, `FrozenDensityPositivity`, `Velocity*` →
`LocalExistence/NonNegativity/`; `Iteration*`, `Local*`, `FrozenIterationBall`, `DensityLimit` →
`LocalExistence/Iteration/`; `Global*` → `GlobalExistence/…` by topic; `Phase*` → the folder of
the step it serves; `Maxwellian*` → `UpperBounds/` or `GlobalExistence/Gaussian/` by use.
Rename files when the new folder makes a prefix redundant (`GlobalGaussianDecayEstimate` →
`GlobalExistence/Gaussian/DecayEstimate`).

### 9.2 Heartbeats

Findings of 2026-12-04 (Thm 1.2 assembly): bind each large lemma application with
`let h := @lemma args` and then `obtain ⟨…⟩ := h`; a direct `obtain ⟨…⟩ := @lemma args` was
pathological (more than 10× slower). `linarith`/`nlinarith` late in a proof scan every hypothesis,
including huge ones: prepare the arithmetic facts at the start. Avoid `rw` on goals with big types;
rewrite a small equation and use `trans_eq`. The typed-space rule of Phase 4 removes the cause.

Baseline: about 500 `maxHeartbeats` options in the Thm 1.1 code (2026-12-03), some at 2–7M. For
each: delete it and build; if it still builds, it was stale. Otherwise apply the structural fixes
of §1. Record every remaining option above default with its reason.

### 9.3 Duplicates and leftovers (known items)

- `measurable_angularTruncation_ang` in `Spectral/GaussianSpectrum` duplicates
  `CollisionKernel.measurable_angularTruncation_ang`: delete, repoint.
- `Spectral/WeightedDissipation/FormDomain`: `mem_collisionDifferenceDomain_of_ne_top`,
  `exists_mem_domain_of_complexDirichletForm_le` generalize two private lemmas of
  `DMS/CutoffStability`: keep the general ones, delete the private ones.
- `Spaces/RealStructure.lean`: private copies of `symbol_neg` and of YSpace's private
  `phaseFourierCoeff_mode` and integrability lemma; make the originals public, delete the copies.
- Old operator-by-operator conjugation lemmas (`Existence/AdjointConjugation`:
  `collisionMoment_neg_conj`, `transportTest_neg_conj`, `viscosityTest_conj`,
  `weightedAdjointModeTest_neg_conj`; `RealAdjointModes.isReal_add_conjugate_mode`): replace by the
  `RealStructure`/`RealOperators` corollaries (or delete if Phase 4 removed their uses).
- `torusModeCoeff` (spectral line) vs `phaseFourierCoeff` (Thm 1.1 line); the Gaussian spaces
  `GaussianPhaseSpace` (spectral) vs `GaussianSpatialSpace` / G₂ (Thm 1.2); velocity cutoffs:
  decide one canonical version each, repoint, delete the others.
- Search for Mathlib duplicates of small lemmas (`exact?` on each statement of ≤ 3 lines) and
  delete those that Mathlib has.

## 10. Phase 7: promotions to the library (2–4 hours)

Move (not copy) generic results; repoint imports; log in `REFACTOR.tsv` with action `moved`.

| Result | Target |
|---|---|
| `exists_gaussianVolterra`, the projected Duhamel decay bound (`exp_mul_norm_projected_duhamel_le`) | `Toolkit/FunctionalAnalysis/Semigroup/` |
| ~~`cauchySeq_of_iteration_energy`, `exists_iteration_limit_of_energy`, `eq_of_iteration_energy_self`~~ **DONE 2026-12-04** (`Restructuring/ITERATION-PROMOTION-2026-12-04-MAPPING.md`; remaining duplicate `exists_weak_subseq_of_bounded_span` → repoint to `PDEResLib.exists_weakTendsto_subseq_of_norm_le` in Phase 6) | `Toolkit/FunctionalAnalysis/FixedPoint/Iteration.lean` |
| `energy_add_integral_dissipation_le_exp` (`Energy/ShortTime`), if still used | `Toolkit/ODE/` (next to the Grönwall lemmas) |
| `temperedConjugation`, `weightedConjugation` (general in `E`, `p`) | `Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/Real.lean` |
| Hilbert-valued torus Sobolev embedding (`Spaces/TorusEmbedding`), torus frequency products (`Spaces/TorusProduct`) | `Toolkit/HarmonicAnalysis/Fourier/` (or the torus Sobolev folder) |
| Abstract DMS hypocoercivity (`Spectral/DMS/Hypocoercivity`, the abstract part) | `Toolkit/FunctionalAnalysis/Semigroup/Hypocoercivity/` |
| Phase-space calculus: transport skewness on Fourier–Schwartz cores, symmetric Fourier projections commuting with transport, weighted velocity viscosity coercivity (7.5), the phase conjugation and mode symmetry of `RealStructure` | `KineticTheory/Calculus/` |
| The closability lemma `isClosable_of_re_inner_le` and `forall_closure_of_forall` (premise (C) of Thm 4.4) | `Toolkit/FunctionalAnalysis/` (then Thm 4.4 / Cor 4.2 in Supplementary lose premise (C)) |

**Toolkit cleanup (added 2026-12-04; audit of the Toolkit files created 11-29 to 12-02).** Toolkit
holds domain-independent analysis only; kinetic-specific pieces go to `KineticTheory/` (stated in
the family's general setting), tiny fragments are merged, unused material is recorded. For each
item: check importers first (`grep` over `PDEResLib/`, excluding `.build/`), move or merge, repoint,
build the importers, log in `REFACTOR.tsv` (`moved` / `merged`).

| Item | Action |
|---|---|
| `Toolkit/HarmonicAnalysis/Fourier/FourierCharacter.lean` (182 lines; the two computations behind Bobylev's formula; only user `KineticTheory/Equations/Boltzmann/Bobylev`) | move next to its user (`KineticTheory/Equations/Boltzmann/Bobylev/`) |
| `Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/{DyadicPartition, DyadicProfile}.lean`, `.../Bessel/Products/MultiplicationCommutator.lean` (≈1.6k lines; He 2018 dyadic velocity cutoffs) | look at their one Toolkit importer each: if that importer is itself kinetic-only, move the group to `KineticTheory/Calculus/` (velocity-space dyadic calculus); otherwise keep and record why |
| `Toolkit/MeasureTheory/Lp/LpTensorProduct.lean` (36 lines, `MemLp.mul_prod`) | check Mathlib first (delete if duplicated, per the no-duplicates rule); else merge into the nearest `MeasureTheory/` product/`Lp` file |
| `Toolkit/FunctionSpaces/Besov/LittlewoodPaley/WindowSums.lean` (66 lines, 2 lemmas) | merge into `Besov/LittlewoodPaley/Dyadic.lean` (or `Blocks.lean`) |
| `Toolkit/HarmonicAnalysis/Fourier/FourierL2CompLp.lean` (78 lines, 3 lemmas) | merge into the `L²` Fourier file it extends |
| `Toolkit/FunctionalAnalysis/Compactness/Coercivity.lean` (98 lines, 2 lemmas) | merge into `Compactness/SequentialCompactOperator.lean` or the folder's main file |
| `Toolkit/HarmonicAnalysis/Pseudodifferential/{Cordes, CordesLocalization, MixedSymbolDerivatives}.lean`, `Fourier/BlockFourier.lean`, `MeasureTheory/Kernels/MixedKernelL2Bound.lean` (≈1.3k lines; created 12-01; no importer outside the cluster) | keep as library material (the Cordes estimate is general), but add a folder `README.md` stating that it is currently unused and intended for the pseudo-differential toolkit of AMUXY ARMA 2011 Part B; do not delete |
| `Toolkit/FunctionalAnalysis/{Semigroup/Stability/Enlargement, SpectralTheory/Enlargement, SpectralTheory/RelativeCompact}.lean` (≈970 lines; general enlargement theory; now used only by `AMSY-Hk/Supplementary/`) | keep; remove the [11]-specific wording from the docstrings ("used by Alonso–Morimoto–Sun–Yang §4.2" → a neutral reference) |
| **Overlap check:** `Toolkit/FunctionSpaces/Sobolev/Bessel/Weighted/Real.lean` (175 lines, 11-30) vs `Toolkit/FunctionSpaces/Sobolev/Bessel/Real.lean` (475 lines, 11-25), both real submodules of Bessel spaces | if one is a special case of the other, keep the general one, derive the other as a corollary or delete it (repoint importers, no alias); coordinate with the conjugation generalization of Phase 5A (U1) and the `temperedConjugation` promotion above |

**Placement policy (user, 2026-12-04).** Domain-independent analysis goes to the Toolkit;
Boltzmann-specific infrastructure shared by several papers goes to a shared Boltzmann folder
(`KineticTheory/Equations/Boltzmann/…`), not to the Toolkit and not to `KineticTheory/Calculus/` (Landau does
not need it). The weighted phase Sobolev space is in `KineticTheory/Equations/Boltzmann/PhaseSobolev/` (built
for AMUXY JFA 2012); see Phase 4 for [11]'s relation to it. Candidates from [11] for the shared
Boltzmann layer, in **real-valued** form: the macroscopic projection and the Gaussian moment
identities (`Spectral/MacroProjection`, `Spectral/DMS/MacroTransport`), which AMUXY JFA 2012 Phase 6
needs; move them only after Phase 4 has made them real.

## 11. Phase 8: final verification and report (1–2 hours)

1. Full build of all main AMSY-Hk modules (not `Supplementary/`) and of every module outside
   AMSY-Hk that imports one of them.
2. `#print axioms` of both main theorems: only the three standard axioms.
3. Statement comparison with the baseline: only the changes of §3.
4. Recompute the contribution closure: main folders contain no unused declarations (except
   documented API lemmas); Supplementary contains no declaration used by the main theorems.
5. Line counts per folder, total, main vs Supplementary; heartbeat options left; a table
   "paper result → Lean declaration → file" in `AMSY-Hk/README.md` (Thms 1.1, 1.2, Props 2.2–3.4,
   §4 results in Supplementary, Lemma 7.1, Thm 7.1, the revisions R1–R3, I3, and the route
   deviations: continuous pairings, Riesz instead of Hahn–Banach, Galerkin instead of [8], DMS
   and splitting instead of §5).
6. Update `Equations/Boltzmann/Papers/AMSY-Hk/Design-Note/README.md` indexes and the Design-Note index.
7. **Design acceptance tests** (all in main AMSY-Hk folders, `Supplementary/` excluded; record the
   output of each in `REFACTOR-LOG.md`):
   - *Solution notion:* the main statements use the paper's weak formulation (Phase 4A); the
     mode-wise `IsWeakSolution` is gone from main or appears only in the equivalence file.
   - *No Galerkin in `x`:* `grep -rn "ProjectedEvolutionData\|FrozenGalerkin\|galerkin"` finds
     nothing in main; Lemma 7.1 comes from `LinearEvolutionData.exists_weak_solution`.
   - *Real, typed spaces:* no `IsReal` hypotheses in the main statements; every space in a statement
     is a type with named global instances; `grep -rn "scoped instance\|attribute \[local instance"`
     finds nothing in main.
   - *Performance:* no `maxHeartbeats` above 400k without a one-line reason in `REFACTOR-LOG.md`,
     none above 1M; `grep -rn "respectTransparency"` finds nothing; `exists_mixed_force_clause` (or
     its successor) re-measured.
   - *One collision operator:* the spectral mode operator is defined from the library's collision
     form; `GlobalGaussianCollisionBridge` is gone (or is the single documented interface, U2
     fallback).
   - *One solution notion for f₂:* no mild-solution energy or mild ⇒ weak files in main (U3), or the
     abstract fallback U3′ in `Toolkit/PDE/LinearEvolution/`.
   - *One conjugation API, one Fourier coefficient, one Gaussian space, one velocity cutoff*
     (U1, §9.3).
   - *Names and statements:* `grep -rni "jet"` finds nothing; kernel hypotheses bundled
     (`AMSYKernel`); weight thresholds named.
   - *Layout:* no folder above about 20 files; `Existence/` replaced by `LocalExistence/` and
     `GlobalExistence/` as in §9.1.
   - *Closure:* main contains no unused declarations except documented API lemmas; Supplementary
     contains nothing used by the main theorems.

Expected result (2026-12-03 estimate): contributing code about 45–50k lines (from about 57k),
Supplementary about 18–20k, plus 1.5–3k in the library. Phase 5A (about 2–2.6k saved) keeps the 45–50k target reachable now that Thm 1.2 lands near 13–14k.

## 12. Order, checkpoints, stopping

Current order (2026-12-04): 0 → 2 → 4 → 4A → 5 → 5A → 6 → 7 → 8 (Phase 1 and Phase 3 are done;
Stage A is folded into Phase 5). No phase falls back to a design the table at the top lists as a
problem without the user's approval. Phase 4 comes before Phases 4A and 5 so that the weak
formulation and the framework are built on the final types.

After each phase: build, axioms, statement comparison, `REFACTOR-LOG.md` entry with line counts.
Stop and report to the user (do not improvise) if: a phase cannot resolve its design problem
without an exception; a main statement would have to change beyond §3; a hypothesis would have to be strengthened; a phase exceeds twice its estimate; or a deletion
would remove something the closure says is used.

Total estimate: about 35–57 hours of work (including Phase 4A, 4–8 hours, and Phase 5A, 5–9 hours).
Earlier estimates ran 1.5–1.9× low; report against these figures after each phase.
