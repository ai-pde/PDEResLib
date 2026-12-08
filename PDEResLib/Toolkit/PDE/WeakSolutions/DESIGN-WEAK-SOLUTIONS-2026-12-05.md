# Weak solutions with regularity: computing as if smooth — design note (2026-12-05)

Status: **design + pilot approved by the user (2026-12-05); pilot done 2026-12-05 (§7).** Target: library grade and Mathlib
grade. Placement: `Toolkit/PDE/WeakSolutions/`.

## 1. The problem

Paper proofs of a priori estimates (energy estimates, moment equations, macro–micro
interaction functionals, continuation arguments) differentiate in time, integrate by parts, and
apply derivatives, moments and projections to the equation as if the solution were smooth. For a
weak solution each of these steps must be justified. Today every paper formalization does this
by hand:

* JFA 2012, Section 6: time primitives of the 13 velocity moments, their weak derivatives, and the
  differentiated moment equations (`Section6/Moments/`, about 44 files; `MacroMicro/MomentTime*`);
* AMSY-Hk and the Landau implosion work: the same pattern (the Landau project lost about 24k
  lines to implicit time regularity).

The mathematics is always the same: a weak formulation tested on smooth functions, plus enough
integrability of the solution and of the right-hand side, implies (i) a weak time derivative in a
dual space, (ii) continuity in the pivot space and the energy identity, (iii) the same facts for
everything obtained from the solution by a bounded operator compatible with the equation
(derivatives, moments, projections, weights), and (iv) the energy identity for any finite sum of
such quadratic quantities. This note designs that layer once.

## 2. What already exists (nothing is reproved)

| Need | Library |
|---|---|
| weak derivative (one notion) | `PDEResLib.HasWeakLineDeriv` (`Sobolev/Basic/Defs`), `.add`, `.const_smul`, `.congr_ae`, `.continuousLinearMap_comp` |
| Gelfand triple `V ⊂ H ⊂ V′` | `PDEResLib.GelfandTriple` (`ι`, `j`, `jι`) in `Toolkit/FunctionalAnalysis/Duality/GelfandTriple` |
| `u ∈ Lᵖ(V)`, `u′ ∈ L^q(V′)` | `GelfandTriple.MemW a b p q u w` (`TimeDependent/Basic`) |
| testing a `V′`-valued weak derivative pointwise | `TimeDependent.hasWeakLineDeriv_iff_forall_apply` |
| continuity in `H`, energy identity | `GelfandTriple.MemW.exists_continuousOn_norm_sq_eq`, `continuousRep` (`TimeDependent/LionsMagenes`) |
| `d/dt‖ũ‖² = 2⟨w, u⟩`, polarized form, product rule for primitives | `TimeDependent/Calculus` (`norm_continuousRep_sq_sub_eq`, `inner_continuousRep_eq`, `integral_eq_sub_of_bilinear`) |
| chain rule for convex functionals | `LinearEvolution/Positivity/ChainRule` (`MemW.le_add_two_mul_integral_of_subgradient`) |
| initial datum from the weak form (du Bois-Reymond with boundary term) | `LinearEvolution/Duality/DualityExistence` (`ae_eq_add_integral_of_forall_integral_mul_deriv_eq`) |
| `L²(L²) ≅ L²` of the product | `TimeDependent/JointLp` (`lpUncurry`) |
| a Hilbert-valued moment tested on dense fixed tests is a primitive | `Equations/Boltzmann/MacroMicro/MomentTime.ae_eq_moment_primitive_of_dense_tests` (JFA; generic, see D2) |

## 3. Statements (Lean)

Setting: `G : GelfandTriple V H`, an interval `(a, b)`, exponents `p q : ℝ≥0∞`.

**(A) Tested weak formulation ⇒ `MemW`.** The paper form of an evolution equation is a family of
scalar identities, one per fixed test `v` in a dense set `S ⊆ V`:

```lean
theorem GelfandTriple.memW_of_forall_hasWeakLineDeriv_apply {S : Set V}
    (hS : Dense (Submodule.span ℝ S : Set V))
    (hu : MemLp u p (volume.restrict (Ioo a b))) (hw : MemLp w q (volume.restrict (Ioo a b)))
    (h : ∀ v ∈ S, HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t => G.jι (u t) v) 1 (fun t => w t v)) :
    G.MemW a b p q u w
```

and the initial-value version (test functions not vanishing at `a`; identifies
`G.continuousRep a b u a = ι u₀`):

```lean
theorem GelfandTriple.continuousRep_left_eq_of_weak_initial (hW : G.MemW a b p q u w) …
    (h₀ : ∀ v ∈ S, ∀ η, ContDiff ℝ ∞ η → (∀ t, b ≤ t → η t = 0) →
      -∫ t in Ioo a b, G.jι (u t) v * deriv η t = η a * ⟪ι u₀, ι v⟫ + ∫ t in Ioo a b, w t v * η t) :
    G.continuousRep a b u a = G.ι u₀
```

**(B) Transfer through compatible operators.** A bounded `P : V₁ →L[ℝ] V₂` between two triples
is *compatible* with a dual map `P♯ : StrongDual ℝ V₁ →L[ℝ] StrongDual ℝ V₂` if
`P♯ ∘ G₁.jι = G₂.jι ∘ P`. Then

```lean
theorem GelfandTriple.MemW.map (hW : G₁.MemW a b p q u w) (P : V₁ →L[ℝ] V₂)
    (P♯ : StrongDual ℝ V₁ →L[ℝ] StrongDual ℝ V₂) (hP : ∀ x, P♯ (G₁.jι x) = G₂.jι (P x)) :
    G₂.MemW a b p q (fun t => P (u t)) (fun t => P♯ (w t))
```

Instances to provide in the library (each a short lemma giving `P♯` and `hP`): spatial
derivatives `∂^α` on Sobolev scales, velocity moments `⟨·, ψ⟩_v` (a phase-space triple to a
spatial one), orthogonal projections commuting with the triple (macroscopic projection),
multiplication by a bounded weight. The paper-specific instances (the 13 macroscopic moments,
the `H̃^N_ℓ` weights) are then one-line uses in the paper folders.

**(C) Energy functionals.** For a finite family of compatible maps `Pₖ` into triples `Gₖ` and
bounded bilinear forms (interaction terms), the functional
`E(t) = Σₖ cₖ ‖ιₖ (Pₖ ũ(t))‖² + Σₗ Bₗ(Qₗ ũ(t), Rₗ ũ(t))` is absolutely continuous on `[a, b]` and

```lean
theorem … : E t - E s = ∫ τ in s..t, (Σₖ 2 cₖ (Pₖ♯ (w τ)) (Pₖ (u τ)) + Σₗ (bilinear terms)) …
```

(an assembly of (B) with `norm_continuousRep_sq_sub_eq` and `integral_eq_sub_of_bilinear`). This
is the identity on which a priori estimates, Grönwall and continuation run "as if smooth".

**(D) Spatial version of the same principle.** An identity between two expressions continuous
in an energy norm that holds on a dense smooth core holds on the whole space
(`Continuous.ext_on`); the layer provides ready-made density and continuity lemmas for the
library's standard spaces (Sobolev `Wkp`, weighted `L²`), so integration by parts and Leibniz
identities on weak solutions become one-line instances. Batch 2 only; not in the pilot.

## 4. Decisions

* **D1. Placement** `Toolkit/PDE/WeakSolutions/` (the abstract time results (A)–(C) could also sit
  in `FunctionSpaces/TimeDependent/`; they are placed with PDE because their purpose is to
  justify computations on weak solutions). *Proposed.*
* **D2. Promote the generic `MacroMicro/MomentTime` theorem** into this layer as a corollary of
  (A) once the JFA run has passed Phase 7 (it is an active JFA file now). *Proposed, later.*
* **D3. No new notions.** Everything is stated with `HasWeakLineDeriv`, `GelfandTriple.MemW`,
  `continuousRep`. The only new definition is the compatibility predicate in (B), if a structure
  turns out cleaner than the explicit hypothesis `hP`.
* **D4. Uptake.** After the pilot: usage notes in the AA and ARMA roadmaps; JFA Phase 7 switches to
  the framework when it lands (its 12:20 interface requirement stands either way); AMSY and Landau
  migrate in the cleanup plan.

## 5. Pilot (this batch)

1. (A) `memW_of_forall_hasWeakLineDeriv_apply` (density extension of tested weak derivatives),
   with the initial-value companion.
2. (B) `MemW.map` and two library instances: a velocity moment (phase-space `L²` to spatial
   `L²`) and a bounded multiplier.
3. (C) the sum-of-squares energy identity (no bilinear terms yet).
4. **Validation against JFA:** in a scratch file (outside the library and outside the JFA folder),
   re-derive two JFA Section 6 / `MacroMicro` moment–time statements as corollaries of (A)–(B),
   and compare their line counts with the JFA proofs. JFA files are not edited.

Pilot gates: standard axioms, no heartbeat raises, lines ≤ 100 characters, Mathlib standard
linters and Batteries `#lint` clean, docstrings, module docstrings with references (Lions–Magenes
1972, Vol. I, Ch. 1 §2–3; Evans §5.9; Temam, *Navier–Stokes Equations*, Ch. III Lemma 1.2).

## 6. Size

Pilot ≈ 500–800 lines bottom-up; abstract functional analysis on existing machinery has run at
0.4–0.9× bottom-up here, so expect ≈ 0.4–0.7k. Full framework with (D) and the standard instances:
≈ 1.5–3k.

## 7. Pilot results (2026-12-05)

**Files** (`Toolkit/PDE/WeakSolutions/`): `TestedWeakForm.lean` 245 lines (167 without comments
and blank lines), `Transfer.lean` 177 (96), `EnergyIdentity.lean` 82 (38); total **504 (301)**,
inside the 0.4–0.7k expectation. Standard axioms only; no heartbeat raises; Mathlib standard
linters and Batteries `#lint` clean on the new declarations; all lines ≤ 100 characters.

**Built** (statements as in §3 unless noted):
* (A) `hasWeakLineDeriv_of_forall_integral_mul_deriv_eq` (scalar paper form ⇒ weak derivative),
  `GelfandTriple.memW_of_forall_hasWeakLineDeriv_apply`, `GelfandTriple.memW_of_forall_weak_initial`,
  `GelfandTriple.eq_left_of_forall_weak_initial` (initial value of **any** continuous representative,
  no Lions–Magenes hypotheses), `MemW.continuousRep_left_eq_of_forall_weak_initial`, and the
  Hilbert-valued `ae_eq_add_intervalIntegral_of_forall_weak_initial` (added during validation, see
  below).
* (B) `MemW.map` (compatible pair), `MemW.map_of_inner_eq` (adjoint pair `Q`, `T`: the form in
  which the instances come), `MemW.map_of_isSelfAdjoint`; instance (ii) in full:
  `TimeDependent.isSelfAdjoint_mulL2`, `MemW.map_mulL2`; instance (i) at pivot level:
  `TimeDependent.momentL2`, `tensorL2`, `inner_momentL2_eq` (`⟪M_ψ f, φ⟫ = ⟪f, φ ⊗ ψ⟫`), i.e. the
  `hQT` hypothesis of `map_of_inner_eq`; the triple-level moment instance needs the application's
  `V₁`, `V₂`.
* (C) `MemW.sum_norm_continuousRep_map_sq_sub_eq`, `MemW.absolutelyContinuousOnInterval_sum_norm_sq_map`.

**Deviations from §3.** (1) (A) needs `1 ≤ p, q` (local integrability), and the paper-form
versions `a < b`. (2) The initial value is stated for any continuous representative
(`eq_left_…`), so it also serves `p = q = 1`; the Lions–Magenes form is a corollary. (3) (B) is
organized around adjoint pairs, which is how moments, weights and projections present themselves.
(4) Energies with images in several different triples, and bilinear interaction terms, are not
in the pilot (§3 (C) second sum).

**Validation against JFA** (scratch file, JFA files untouched):
1. `MacroMicro.ae_eq_moment_primitive_of_dense_tests` (JFA: 28-line proof, assumes
   `SeparableSpace E`): first attempt through (A) on the trivial triple took ≈ 30 lines, no gain,
   because (A) produces `V'`-valued derivatives and the moment is `H`-valued (Riesz map there and
   back). After adding the Hilbert-valued theorem `ae_eq_add_intervalIntegral_of_forall_weak_initial`
   to the library, the JFA statement is a **2-line corollary**, and **without** the separability
   assumption.
2. `MacroMicro.ae_eq_spatialDerivative_of_moment_primitive` (a weak spatial derivative passes
   through a time primitive; 76-line file): **not** a corollary. `∂ₓ` is unbounded on `L²`, and the
   pilot's transfer theorems need bounded `P`. Gap G1.
3. `Section6/Moments/SchwartzMomentPrimitive.ae_eq_moment_primitive_of_schwartz_tests` (67 lines):
   only its last step is covered; the step from spacetime Schwartz tests `η(t, x)` to tensor tests
   `ρ(t) φ(x)` (JFA's `MacroMicro/TimeTest`) is not in the framework. Gap G2.
4. `Section6/Energy/ViscousIdentity` already uses `MemW.norm_continuousRep_sq_eq` from the
   library (15 lines); nothing to gain.

**Gaps (Batch 2 scope, in priority order).**
* **G1. Closed (unbounded) operators.** If `q = q₀ + ∫ₐᵗ w` (Bochner, in `H`), `D` is a closed
  operator with `q(t), w(t) ∈ dom D` a.e. and `D w` integrable, then `D q = D q₀ + ∫ₐᵗ D w`
  (Hille's theorem; the library already has it as
  `Semigroup/ClosedOperatorIntegral.integral_mem_and_map_eq`), with the weak spatial derivative on
  `L²` as the standard instance (graph closedness from `HasWeakLineDeriv`). This is the
  spatial-derivative half of every JFA moment and energy argument.
* **G2. Spacetime tests to tensor tests.** From an identity for all `η ∈ 𝓢(ℝ × X)` (or `𝓓`)
  vanishing after `b`, to the tested form for `ρ(t) φ(x)` with `ρ` smooth up to `a`; promote
  JFA's `MacroMicro/TimeTest` once JFA passes Phase 7 (D2).
* **G3. Bilinear interaction terms** in (C) (`integral_eq_sub_of_bilinear` exists), and energies
  over several target triples.
* **G4. Instances**: the triple-level moment instance on the standard kinetic energy spaces, the
  macroscopic projection, Sobolev derivatives `∂^α : H^N → H^{N-|α|}`; move
  `C0Semigroup.mulL2` (now in `Semigroup/Constructions/Multiplication`) to `Toolkit/MeasureTheory`
  so that `Transfer.lean` does not import semigroup theory.
* **G5.** (D) the spatial principle, as planned.

Recommendation: Batch 2 = G1 + G2 + G4 (the pieces JFA Section 6 rebuilt by hand), then G3, G5;
≈ 1–2k lines at the observed rate.

## 8. Batch 2 (2026-12-05): G1, G3, G4

**Files.** New `ClosedOperators.lean` 236 lines (149 without comments and blank lines);
`Transfer.lean` 177 → 216 (96 → 117); `EnergyIdentity.lean` 82 → 169 (38 → 96). Batch 2 adds
**363 lines (228 code)**; the folder is now **865 (529)**. Standard axioms only, no heartbeat raises,
Mathlib standard linters clean, Batteries `#lint` with no findings in the new declarations (the 11
library-wide findings are in pre-existing files), all lines ≤ 100 characters.

**G1 (closed operators): closed.** `MeasureTheory.integral_mem_of_ae_mem` (integrals stay in
closed subspaces, any measure); `LinearPMap.IsClosed.integral_mem_graph` and
`.intervalIntegral_mem_graph` (Hille's theorem for Mathlib's `LinearPMap`, graph-membership form);
`LinearPMap.IsClosed.ae_eq_add_intervalIntegral` (if `q = q₀ + ∫ₐᵗ w` and `A q = r`, `A w = z`,
`A q₀ = r₀`, then `r = r₀ + ∫ₐᵗ z`); the instance `weakLineDerivL2 μ v` (weak derivative along `v`
on `L²(μ)`, `μ` locally finite on a finite-dimensional space) with `mem_graph_weakLineDerivL2`
(graph = `HasWeakLineDeriv`) and `isClosed_weakLineDerivL2`.
*JFA re-check:* `MacroMicro.ae_eq_spatialDerivative_of_moment_primitive` (76-line file: a
38-line theorem plus a 15-line private helper) is now a **4-line corollary with the same statement**
(`example : @check = @KineticTheory.Boltzmann.ae_eq_spatialDerivative_of_moment_primitive := rfl`
compiles), and the framework version needs only a locally finite `μ` where JFA assumed an
additive Haar measure with temperate growth.

**G4 (instances): mostly closed.** `MemW.map_momentL2` (velocity moments at triple level: the
application supplies the restricted moment and tensor maps and two restriction identities);
`MemW.map_starProjection` (orthogonal projections, e.g. the macroscopic projection).
*Not done:* `∂^α` on Sobolev scales (iterate G1; not needed by the JFA re-check); moving
`C0Semigroup.mulL2` to `Toolkit/MeasureTheory` is **deferred** because
`Semigroup/Constructions/Multiplication.lean` is imported by the active JFA run
(`Spaces/Transport/EnergyRestriction`) and AMSY-Hk; editing it now would rebuild their trees.

**G3 (bilinear and multi-space energies): closed.** `MemW.intervalIntegrable_cross` (cross
pairings are integrable, by polarization), `MemW.energy_sub_eq` (energy identity for
`Σₖ cₖ ‖Pₖ ũ‖² + Σₗ dₗ ⟪Qₗ ũ, Rₗ ũ⟫`; a bounded bilinear `B(x, y) = ⟪x, K y⟫` is the case `K ∘ R`),
`TimeDependent.finsetSum_sub_eq_intervalIntegral` (identities add up, for energies over several
triples).

**Remaining.** G2 (spacetime tests to tensor tests; promote JFA's `MacroMicro/TimeTest` after the
JFA run), G5 (spatial principle, §3 (D)), `∂^α` on Sobolev scales, the `mulL2` move, and D2
(promote `MacroMicro/MomentTime` and derive `ClosedOperator.integral_mem_and_map_eq` in
`Semigroup/ClosedOperatorIntegral` from `integral_mem_of_ae_mem`, both after the JFA run).

## 9. Batch 3 (2026-12-05): G2, G5 (D), ∂^α, uptake

**Files.** New `TestSeparation.lean` 194 lines (134 without comments and blank lines), new
`SpatialPrinciple.lean` 170 (106), `ClosedOperators.lean` 236 → 273 (149 → 177). Batch 3 adds
**401 lines (268 code)**; the folder is now **1,266 (797)**. Standard axioms only (9 `#print axioms`
checks), no heartbeat raises, Mathlib standard linters clean, Batteries `#lint` with no findings in
the new declarations (the 11 library-wide findings are the pre-existing ones), all lines ≤ 100
characters.

**G2 (test separation): closed, fresh and general.** `exists_schwartz_eq_mul_of_hasCompactSupport`
(for `ρ` smooth vanishing on `[b, ∞)` and `φ` smooth with compact support on any real normed `X`,
a Schwartz test on `ℝ × X` vanishing for `t ≥ b` that equals `ρ(t) φ(x)` with time derivative
`ρ'(t) φ(x)` on `[a, b] × X`; built by a cutoff in time and `HasCompactSupport.toSchwartzMap`, so
no decay estimate for tensor products), `integral_tensor_eq_of_forall_weak_schwartz` (space-time
weak identity ⇒ separated identity), `ae_eq_add_intervalIntegral_of_forall_weak_schwartz` (for
`q, r ∈ L¹(a, b; L²(μ))`, `X` finite dimensional, `μ` finite on compact sets: the space-time weak
equation gives `q(t) = q₀ + ∫ₐᵗ r`).
*JFA re-check:* `Section6/Moments/Time/SchwartzMomentPrimitive.ae_eq_moment_primitive_of_schwartz_tests`
(67-line file: an 8-line helper and a 38-line proof) is a **one-line corollary**; its statement was
copied verbatim into a scratch file (with `Vel 3 = EuclideanSpace ℝ (Fin 3)`) and proved by
`PDEResLib.ae_eq_add_intervalIntegral_of_forall_weak_schwartz hT hq hr hQ hR h₀ he`, standard
axioms. (A `rfl` comparison was not run: the regrouped JFA module has no current `.olean`, and a
build inside the active JFA tree was avoided.) The framework version works on any interval, any
finite-dimensional `X` and any measure finite on compact sets; JFA's is `X = ℝ³`, Lebesgue, `a = 0`,
and needs a separability argument.

**G5 / (D) (spatial principle): closed in the planned scope.** `ContinuousLinearMap.ext₂_on`
(bilinear identities from sets of dense span; Mathlib has only the linear `ext_on`),
`dense_range_toLp_of_hasCompactSupport` (smooth compactly supported functions dense in `Lᵖ`,
`1 ≤ p < ∞`, any measure finite on compacts; previously only Schwartz density with temperate
growth), `tendsto_integral_mul_of_tendsto_eLpNorm` (the limit step), and the worked instance
`integral_weakFDeriv_apply_mul_eq_neg`: `∫ (∂ᵥ g) f = -∫ g f'` for `f ∈ L²` with weak derivative
`f' ∈ L²` along `v` and `g ∈ W^{1,2}(E)` (additive Haar), from the defining identity on test
functions and the library's `MemWkp.exists_testFunction_tendsto`. The library previously had
integration by parts only against smooth or Schwartz test functions.

**∂^α: closed in iterated form.** `ae_eq_add_intervalIntegral_of_hasWeakLineDeriv` (public form of
the JFA step 4 corollary) and `ae_eq_add_intervalIntegral_of_iterated_hasWeakLineDeriv` (weak
derivatives along successive directions `v 0, …, v (k-1)` pass through time primitives; with
coordinate directions this is `∂^α`, `|α| ≤ k`). A packaged closed `LinearPMap` for `∂^α` was not
built: compositions of closed operators need not be closed, and the time-primitive use (JFA's
`DifferentiatedMomentTime`) only needs the iterated corollary.

**Uptake.** "Weak-solutions framework" notes added to the AA 2011 and ARMA 2011 roadmaps (which
theorem to use for time regularity, transfer through moments/projections/derivatives, energy and
interaction identities, spatial identities; rule: use the framework, do not rebuild).

**Remaining.** After the JFA run: promote `MacroMicro/MomentTime` (its theorem is now a corollary
of (A)) and retire JFA's `MacroMicro/TimeTest` (superseded by G2); move `C0Semigroup.mulL2` to
`Toolkit/MeasureTheory`; derive the semigroup folder's `ClosedOperator.integral_mem_and_map_eq`
from `integral_mem_of_ae_mem`; the JFA retrofit. Optional: a packaged `∂^α` operator, and the
spatial principle for weighted `L²` and the kinetic energy spaces once an application needs it.
