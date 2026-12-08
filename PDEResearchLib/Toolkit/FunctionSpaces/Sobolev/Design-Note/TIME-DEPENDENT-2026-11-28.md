# Time-dependent function spaces: design note (2026-11-28)

Status: **approved 2026-11-28** (T1, T3–T5 as proposed; T2 Banach `V`; T6 dropped). Pilot, B1, B2, B3 done (§8–§9). Survey evidence (file:line) is summarised in
§1–§3; the old layer `Sobolev/Legacy/TimeDependent/` is being deleted with the rest of Legacy and
is kept in git history as reference.

## 0. Goal

A general theory of vector-valued functions of time on the new Sobolev core and Mathlib, serving
parabolic/Galerkin theory now and the non-cutoff Boltzmann / kinetic programme next:

* `W^{1,p}(a,b; X)` and its continuous representative in `C([a,b]; X)`;
* Gelfand triples `V ⊂ H ⊂ V'` and the Lions–Magenes theorem (continuity in `H`, energy identity);
* compactness in time (Aubin–Lions–Simon);
* the calculus that energy methods need (product rule for `‖u‖²`, integral Grönwall).

One notion per concept, no seams, hypotheses no stronger than the literature.

## 1. What already exists

**The core already contains `W^{1,p}(a,b; X)`.** `HasWeakLineDeriv`, `HasWeakFDeriv`, `MemWkp`
(`Sobolev/Basic/Defs.lean`) need only `[NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]`,
and `WkpSpace` (`Sobolev/Basic/Space.lean:276`) is normed and complete for any Banach `F` and
Hilbert for `p = 2`, Hilbert `F`. A scratch test elaborates
`WkpSpace (volume : Measure ℝ) ⟨Ioo 0 T, isOpen_Ioo⟩ 2 1 X` for an arbitrary Hilbert `X` with
`NormedAddCommGroup`, `CompleteSpace`, `InnerProductSpace ℝ`; no separability or
finite-dimensionality is required. `HasWeakLineDeriv` builds in local integrability (no junk
values), and its docstring already anticipates time derivatives.

Banach-valued one-dimensional results already in the core
(`Sobolev/Embeddings/Representatives/OneDimensional.lean`): continuous representative on the
**open** interval with the fundamental theorem of calculus (`MemWkp.exists_continuousOn_ae_eq_integral`
:273, `HasWeakFDeriv.…` :245), `hasWeakLineDeriv_intervalIntegral` (:283),
`HasWeakLineDeriv.exists_ae_eq_add_intervalIntegral(_of_integrableOn)` (:291, :310); uniqueness
`HasWeakLineDeriv.ae_eq` (`WeakDeriv.lean:275`), composition with continuous linear maps (:551),
testing by functionals (`Calculus/Product/Sobolev.lean:77`), mollification and Meyers–Serrin.
Caveat: all of `Sobolev/Compactness/*` (Rellich etc.) requires `[FiniteDimensional ℝ F]` — fine
for spatial embeddings (`F = ℝ`), not usable for compactness in time.

**Mathlib** (checked): Banach-valued `Lp` on an interval and its completeness; `L²` Hilbert;
Hölder pairings (`ContinuousLinearMap.lpPairing`); Banach-valued FTC
(`intervalIntegral.integral_hasDerivAt_right`, `integral_eq_sub_of_hasDerivAt`) and Lebesgue
differentiation (`IntervalIntegrable.ae_hasDerivAt_integral`); `C(Icc a b, X)` complete;
vector-valued Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli₂`,
`ArzelaAscoli.isCompact_of_equicontinuous`); `IsCompactOperator`; Banach–Alaoglu
(`WeakDual.isCompact_closedBall`); convolution with a bilinear map. **Absent:** Gelfand triples,
Lions–Magenes, Aubin–Lions, `Lᵖ` duality beyond `p = 2`, integral-form Grönwall; Mathlib's
absolutely-continuous calculus is scalar-only.

**PDEResLib elsewhere:** `Toolkit/FunctionalAnalysis/Compactness/EhrlingLemma.lean:34` (`Ehrling`),
`TotallyBoundedApproximation.lean:45`, `WeakConvergence/HilbertWeakCompactness.lean:383`
(separable), `Toolkit/ODE/{GronwallInequalities, AbsolutelyContinuous}` (differential forms only).

## 2. Galerkin's private copies (to be absorbed)

`Galerkin/Abstract/` has its own time theory, independent of Legacy:
`Setting.lean:29 GelfandTriple V H` (Hilbert `V`, `H`, `ι : V →L H` injective with dense range;
`V' = StrongDual ℝ V`), `IsTimeTest` (:127, C¹ vanishing at `T`);
`Parabolic/Uniqueness.lean:42 IsWeakDeriv` (no integrability clause) and **`exists_continuous_rep`
(:105): Lions–Magenes with the energy identity `‖ũ t‖² = ‖ũ s‖² + 2∫ₛᵗ w(u)`, without
separability — the strongest version anywhere**; `Parabolic/Primitive.lean` (energy identity for
primitives :75, Hilbert vector FTC without separability :168); Hyperbolic `IsWeakVelocity`,
`IsWeakDerivDual`. Users outside Galerkin: the quasilinear hyperbolic and Euler torus local
existence (`exists_pointwiseSolution_hyperbolic`), Navier–Stokes torus and CV2010 Appendix C
(`ParabolicForm`, `exists_weakSolution`). `IsWeakDeriv`, `exists_continuous_rep`, `Primitive` have
no users outside `Galerkin/Abstract/Parabolic`.

## 3. Lessons from the old layer

The old `TimeDependent/` (13 files, 3,072 lines, no live consumers) had: three interval
conventions (`Ioo`, `Icc`, `Ioc`); four test-function classes (C^∞_c, C¹_c, C¹ vanishing at `T`,
C²); four or five weak-time-derivative notions; definitions without integrability clauses (junk
values); separability hypotheses stronger than needed; a Lions–Magenes with a trace *estimate* but
no energy identity; and Aubin–Lions never proved. Reusable mathematics: Banach-valued reflection +
mollification + Young bounds (~700 lines), the Lions–Magenes analysis.

## 4. Design

**D1. No new Bochner type.** `Lᵖ(a,b; X)` is Mathlib's `Lp X p (volume.restrict (Ioo a b))`;
function-level statements use `MemLp u p (volume.restrict (Ioo a b))`.

**D2. One interval convention: open `Ioo a b`, general endpoints `a < b`.** This is the core's
convention (domains are open sets, tests `𝓓(Ω, ℝ)`). Conversions to `Ioc`/`Icc` measures are
a.e. lemmas (`Measure.restrict_congr_set Ioo_ae_eq_Ioc`), proved once.

**D3. One weak time derivative: the core's `HasWeakLineDeriv volume ⟨Ioo a b, _⟩ u 1 w`.** No
new predicate. `W^{1,p}(a,b; X) := WkpSpace volume ⟨Ioo a b, _⟩ p 1 X` (an `abbrev` with notation,
not a new type). For Gelfand triples the derivative lives in another space: "`u ∈ L²(V)`,
`u' ∈ L²(V')`" is `MemLp u 2 ∧ HasWeakLineDeriv … (j ∘ ι ∘ u) 1 w ∧ MemLp w 2` with
`j : H →L V'` the triple's map; packaged as a predicate `MemW` (bundled space only if a consumer
needs it).

**D4. Gelfand triple: one structure, abstract, Banach `V` (user decision T2).** `V` Banach, `H`
Hilbert, `ι : V →L[ℝ] H` injective with dense range; derived `j : H →L[ℝ] StrongDual ℝ V`,
`j h = ⟪h, ι ·⟫`, injective because `ι` has dense range, with `⟨j(ι u), v⟩ = ⟪ι u, ι v⟫`.
Galerkin's Hilbert triple is the special case `V` Hilbert. Reflexivity / separability of `V` are
**not** part of the structure; they are added as hypotheses only on the theorems whose proofs need
them (never stronger than the literature).

**D5. Continuous representative on the closed interval.** For `u ∈ W^{1,p}(a,b; X)`, a
representative continuous on `Icc a b`, with FTC and `sup ‖ũ‖ ≤ C(a,b,p) ‖u‖_{W^{1,p}}`, packaged
as a continuous linear map `W^{1,p}(a,b; X) →L C(Icc a b, X)`. Extends the core's open-interval
result; no external `ū` as input (the old formulation's flaw).

**D6. Lions–Magenes on the triple, Banach form.** For `1 < p < ∞`: if `u ∈ Lᵖ(V)` and
`u' ∈ L^{p'}(V')`, then `ι ∘ u` has a representative in `C([a,b]; H)` and
`‖ũ t‖² = ‖ũ s‖² + 2∫ₛᵗ ⟨u', u⟩`. Proof by mollification in time and density (the Hilbert proof via
the Riesz map, Galerkin's, does not extend); Galerkin's Hilbert `p = 2` theorem becomes a
corollary. Hypotheses: only those the proof uses.

**D7. Compactness in time (Aubin–Lions–Simon), general Banach version.** `X ⋐ B ⊂ Y` Banach
(compact `X →L B` as `IsCompactOperator`, continuous injective `B →L Y`): a family bounded in
`Lᵖ(a,b; X)` with `∂ₜ` bounded in `Lʳ(a,b; Y)` is relatively compact in `Lᵖ(a,b; B)` for `p < ∞`,
and in `C([a,b]; B)` for `p = ∞`, `r > 1`. Proof via Ehrling + time translations / mollification
+ vector-valued Arzelà–Ascoli. No finite-dimensionality of the codomain.

**D8. Energy calculus.** Product rule `d/dt ‖u‖²_H = 2⟨u', u⟩` (from D6) and the symmetric-form
version (Galerkin's `energy_identity_of_primitive`, made public and general); integral-form
Grönwall in `Toolkit/ODE/`.

**D9. Names.** Mathlib's convention (library-wide since 2026-11-28): theorems are named after
their statements, person names only where Mathlib keeps them (e.g. Lions–Magenes →
`GelfandTriple.exists_continuous_rep` / `energy_identity`; Aubin–Lions–Simon →
`isCompact_closure_of_bounded_of_bounded_deriv`); the classical names go in docstrings. Ehrling's
lemma is now `IsCompactOperator.exists_norm_le_mul_add_mul_norm_comp`.

**D10. Out of scope.** Landau (its assumed local well-posedness hypothesis) is not on the agenda;
nothing in this layer targets it.

## 5. Placement

* `Toolkit/FunctionalAnalysis/Duality/GelfandTriple.lean` — the abstract triple (D4).
* `Toolkit/FunctionSpaces/TimeDependent/` (new folder, sibling of `Sobolev/`):
  `Basic.lean` (notation, interval conversions, D1–D3), `Continuous.lean` (D5),
  `LionsMagenes.lean` (D6), `Calculus.lean` (D8 product rule), `Compactness/` (D7: `Mollification`,
  `Translation`, `Theorem`).
* `Toolkit/ODE/Inequalities/GronwallInequalities.lean` — integral Grönwall.
* `Galerkin/Abstract/` — repointed: `GelfandTriple`, `IsWeakDeriv`, `IsWeakVelocity`,
  `IsWeakDerivDual`, `exists_continuous_rep`, `Primitive` replaced by the layer (mechanical
  statement changes, logged).

## 6. Decisions for the user

* **T1** Placement as in §5 (abstract triple in `FunctionalAnalysis/`, the rest in a new
  `FunctionSpaces/TimeDependent/`).
* **T2** ~~Hilbert `V` now~~ — **decided 2026-11-28: Banach `V`** (needed soon).
* **T3** Aubin–Lions–Simon in the general Banach form (D7) rather than the Hilbert `p = 2` case.
* **T4** Open interval `Ioo a b` with general endpoints as the single convention.
* **T5** Galerkin's private time notions are absorbed (statement changes mechanical and logged).
* ~~**T6**~~ dropped (Landau not on the agenda).

## 7. Batches and size

| Batch | Content | Bottom-up lines |
|---|---|---|
| P (pilot) | D1–D3 notation + interval conversions; D4 triple; D5 closed-interval representative as a CLM | 450–650 |
| B1 | D6 Lions–Magenes on the Banach triple (time mollification + density); D8 product rule; integral Grönwall | 1,100–1,700 |
| B2 | Galerkin migration onto the layer; delete private copies | 300–500 edited, ~500 deleted |
| B3 | D7 Aubin–Lions–Simon (translations / mollification, Ehrling, Arzelà–Ascoli) | 1,200–1,800 |
| **total** | | **3.1–4.7k** (calibrated ×1.5–1.9: **4.7–9k**) |

The pilot tests the two load-bearing choices — that the core `WkpSpace` on `Ioo a b` works smoothly
as `W^{1,p}(a,b; X)` in practice, and that the triple + core weak derivative express "`u' ∈ V'`"
without friction — before B1–B3 commit to them. B3 is independent of B1/B2 and can run in
parallel.

## 8. Pilot outcome (2026-11-28)

Built and green: `FunctionalAnalysis/GelfandTriple.lean` (147 lines; Banach `V`, `j`, `jι`,
`refl H`), `FunctionSpaces/TimeDependent/Basic.lean` (295; notation, interval lemmas, `MemW`),
`TimeDependent/Continuous.lean` (303; `continuousRep : W^{1,p}(a,b;X) →L[ℝ] C(Icc a b, X)` with
`‖continuousRep‖ ≤ (b−a)^{−1/p} + (b−a)^{1−1/p}`, FTC, uniqueness). Test file: no instance search
over 11 ms; total typeclass inference 0.82 s. Design changes adopted:

* **D3:** `W^{k,p}(a,b;X)` is scoped *notation* (not an abbrev), so every core instance applies.
* **D3:** `MemW` takes two independent exponents `p q`; conjugacy is a hypothesis of Lions–Magenes
  (non-conjugate pairs occur, e.g. 3D Navier–Stokes `u′ ∈ L^{4/3}(V′)`).
* **D2:** statements write `volume.restrict (Ioo a b)`; core outputs are wrapped, because
  `IsFiniteMeasure` is not found through the `Opens` coercion.
* **D5:** no extension argument needed (constant + primitive of `u′` is continuous on `Icc`).

Follow-ups: make `WkpSpace.coeFn_add`/`coeFn_smul` public in `Sobolev/Basic/Space.lean` (now private
in `Zero.lean`); `MemLp.add`/`MemLp.zero` for `StrongDual`-valued maps time out (Mathlib-level;
keep behind the `MemW` API; candidate for an upstream report).

## 9. B1 and B3 outcome (2026-11-28)

Both built and green; standard axioms only; no Galerkin imports in Toolkit.

**B1** (1,468 new lines): `TimeDependent/Reflection.lean` (even/odd extension across `a`, `b`),
`TimeDependent/LionsMagenes.lean`, `TimeDependent/Calculus.lean`, `Toolkit/ODE/GronwallIntegral.lean`;
`WkpSpace.coeFn_add`/`coeFn_smul` now public (`Sobolev/Basic/Space.lean`);
`AbsolutelyContinuousOnInterval.of_dist_le_mul` added to `Toolkit/ODE/AbsolutelyContinuous.lean`.

* Lions–Magenes (D6): `GelfandTriple.MemW.exists_continuousOn_norm_sq_eq [p.HolderConjugate q]
  (hab : a < b) (h : G.MemW a b p q u w)` — all Hölder-conjugate pairs, `1 ≤ p ≤ ∞` (endpoints
  added 2026-11-28 at the user's request, log `LM-ENDPOINTS-STATEMENTS-2026-11-28.tsv`): a representative of `ι ∘ u`
  continuous on `Icc a b` with `‖ũ t‖² = ‖ũ s‖² + 2 ∫ₛᵗ ⟨w, u⟩`. Banach `V`, no reflexivity or
  separability. Proof: reflection, core Banach-valued mollifiers, uniform Cauchy argument.
  API: `GelfandTriple.continuousRep` (+ spec, uniqueness, energy identity, sup bound).
  Endpoints: mollifiers converge in L¹ always and stay bounded in the infinite exponent; the
  cross term is (bounded) × (→ 0); the limit `∫ wₙ(uₙ) → ∫ w(u)` uses Hölder or dominated
  convergence (`TimeDependent.tendsto_integral_norm_mul_norm`). Follow-up: move
  `eLpNorm_restrict_normed_convolution_le` (stated on ℝ) to `MeasureTheory/Convolution/Mollifier`
  in general `E`.
* Energy calculus (D8): product rule for a bounded bilinear map (`integral_eq_sub_of_bilinear`,
  symmetric form `two_mul_integral_eq_sub_of_bilinear_symm`), `MemW.hasWeakLineDeriv_norm_sq`,
  integration by parts `MemW.inner_continuousRep_eq`.
* Integral Grönwall: `le_add_integral_mul_exp_of_le_add_integral_mul` (general `α`),
  `le_mul_exp_of_le_add_integral_mul` (monotone `α`), `nonpos_of_le_integral_mul`; no continuity
  or sign on `φ`, `α`; `β ≥ 0` a.e.

**B3** (1,117 lines, `TimeDependent/Compactness/{CellAverage,Criterion,Theorem,Uniform}`):
Aubin–Lions–Simon in Simon's general form (D7). `i : X →L B` compact, `j : B →L Y` injective, no
reflexivity/separability/finite-dimensionality; `r = 1` allowed for `p < ∞`, `r > 1` for the
`C([a,b]; B)` case. Set forms (`totallyBounded_…`, `isCompact_closure_of_bounded_of_bounded_deriv`)
and sequential forms (`exists_subseq_tendsto_…`, `exists_subseq_tendstoUniformly_…`). Route: averages
over uniform partitions (a conditional expectation onto cells) instead of translations — no Fubini,
handles `r = 1`. Building blocks: the cell-average API and the criterion
`totallyBounded_of_integral_of_cellAverage`.

**B2** (Galerkin migration, done): Galerkin's `GelfandTriple` is now the Toolkit structure with `V`
Hilbert; `toDual` → `G.j`; `IsWeakDeriv`, `IsWeakVelocity`, `IsWeakDerivDual` → core
`HasWeakLineDeriv` (of `jι ∘ u`, `ι ∘ u`, `j ∘ w`); `exists_continuous_rep` → Lions–Magenes with
`p = q = 2`; `Parabolic/Primitive.lean`, `Parabolic/Resolvent.lean` deleted (Galerkin/Abstract
+433/−1178 lines). Bridges: `TimeDependent.hasWeakLineDeriv_iff_forall_apply`,
`GelfandTriple.hasWeakLineDeriv_iff_j`, C¹-test characterisations in
`Toolkit/FunctionSpaces/TimeDependent/WeakDerivative.lean`. No hypothesis became stronger (log
`MIGRATION-B2-GALERKIN-STATEMENTS-2026-11-28.tsv`). **Kept:** `IsTimeTest`/`IsTimeTest₂` (test classes
of the initial-value weak formulations; replacing them changes definitions) and Galerkin's `Ioc`
interval convention (conversions inside proofs). Interval Hölder helpers of B1/B3 now live in
`Basic.lean`.
