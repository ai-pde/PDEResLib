# Small-data global existence by continuation (F1): design note (2026-12-05)

Status: **design approved by the user 2026-12-05 (decisions C1–C12 as recommended, §3); pilot
built 2026-12-05 (§6).**
Programme: `Toolkit/PDE/STABILITY-FRAMEWORK-PROGRAMME-2026-12-05.md` (layer F1).
Placement: `Toolkit/PDE/Continuation/` (rule D1: results about solutions of evolution equations
live in `Toolkit/PDE/`). Target: library grade and Mathlib grade.

## 0. Summary

Every near-equilibrium global-existence proof repeats the same four steps:

1. local existence, with a lifespan that is uniform on a small ball of data;
2. an a priori estimate (energy + ∫ dissipation ≤ C · initial energy) that holds while the
   solution stays small;
3. restarting and gluing in time;
4. the conclusion: a global solution with a uniform bound and an integrated dissipation bound.

The library already proves this four times by hand: JFA, AMSY-Hk, the ODE continuation criterion,
and the semigroup and quasilinear maximal solutions. All of the analysis is paper-specific. The
gluing, the induction and the ε/δ bookkeeping are not.

**Proposal.** The core is an abstract *segment family*:

* `P a b x u y` says that the trajectory `u` solves the problem on `[a, b]`, from the state `x`
  to the state `y`.
* It has two axioms: locality (`congr`) and concatenation (`glue`).
* There are three continuation theorems on top of it:
  - (A) uniform steps on an invariant set;
  - (B) steps that do not increase the energy;
  - (C) the bootstrap from the initial time, with explicit constants.
* It also provides a lemma that closes the energy estimate (D), the promoted hierarchy lemma (E),
  and a continuous-time variant built on `ContinuityBootstrap` (C′).
* Mild, classical-ODE, integral-form and weak solutions are *instances* of the segment family.

Papers only verify the following:

* local existence with a margin;
* the a priori estimate under the bootstrap assumption;
* the instance of the segment family for their solution class.

The main design point is that the discrete route (A)–(C) needs none of the following:

* continuity in time;
* uniqueness;
* maximal solutions;
* restriction to arbitrary subintervals.

This is exactly why JFA and AMSY, whose solutions are only defined almost everywhere in time,
could not use the continuous-time argument and rebuilt the discrete one.

## 1. Survey

### 1.1 Continuation arguments in the library

Sizes are total lines / lines without comments and blank lines.

| # | Where | Lines | What it proves | How |
|---|---|---|---|---|
| S1 | JFA `Section6/Continuation/` (12 files) | 1,001 / 839 | Thm 1.4 continuation: `exists_globalEvolution_of_local` (`GlobalContinuation.lean`). A family of `EvolutionSegment`s (`EvolutionSegments.lean`) is glued into a global trajectory, with the trace equation and `energy (u t) ≤ energy u₀` on every horizon | **Non-increasing modified energy**: every local segment from the sublevel set `{E ≤ ε²/2}` ends in the same sublevel set (`SpatialRestart.lean`). A restart time is chosen a.e. in `(T/2, T)` (`exists_evolutionSegment_of_local`). Induction with `Nat.rec` and `choose` |
| S1′ | JFA `Section6/GlobalSpatialExistence.lean` | 75 / 64 | Thm 1.4 assembly: ε chain, joint measurable representative, `L∞(0,∞)` bound | ε/δ by hand (`nlinarith`); `memLp_top_of_finiteHorizon_bound` |
| S1″ | JFA `Section7/Energy/DissipationHierarchy.lean` | 74 / 61 | `exists_positive_dissipationWeights`, `exists_weightedComponent_energy_combination`: a positive combination absorbs triangular lower-rank dissipation (JFA (6.16)) | Geometric weights `r^{rank i}`, `r = c / (2(A n + c))`. Already abstract, with no kinetic content |
| S2 | AMSY `Existence/GlobalContinuation.lean` | 342 / 316 | `IsWeakSolution.paste`, `IsLocalSolution.paste` (dissipation budgets add: `δ₁² + δ₂² ≤ δ²`), `.restart` (tail as a solution from the endpoint trace), `paste_unique_of_ae` | Measure splitting `restrict_Ioo_split`, time shifts `shiftTime_measurePreserving`, `pasting_integral`. `maxHeartbeats 900000` |
| S2′ | AMSY `Existence/GlobalBootstrap.lean` | 207 / 187 | `exists_allHorizons_of_splitting`: solutions on `[0, (n+1)τ]` with uniqueness in the class; `globalStabilityDecay_of_finiteHorizonSplitting`: Thm 1.2 from the finite-horizon estimate | **Bootstrap from time 0**: the estimate (decay `C e^{−rate·t}‖f₀‖`, dissipation `D‖f₀‖²`) is applied to the *glued* solution on `[0, S]`. It shrinks the radius to `δ/2`; the solution is restarted and pasted. The ε chain is `min δ₀ (min (A/C) (δ/(4√D)))` |
| S2″ | AMSY `Existence/GlobalAssembly.lean` | 94 / 75 | `exists_globalSolution_of_compatible`, `exists_globalSolution_of_finite_horizon`: compatible finite-horizon solutions give one global solution, and a.e. bounds pass to `(0, ∞)` | `u ⌊t⌋₊ t` |
| S2‴ | AMSY `Existence/GlobalRestartTrace.lean` | 212 / 197 | `IsLocalSolution.exists_restartTrace`: an endpoint datum at `T` that inherits the bound, sign, conservation laws and moment identity | The solution is only `L∞` in time, so the endpoint is a **weak cluster point** in a closed, convex, bounded set (about 100 lines of generic functional-analysis helpers) |
| S3 | `Toolkit/ODE/Existence/ContinuationCriterion.lean` | 565 / 428 | ODE: `exists_uniform_step`, `glue_Icc`, `exists_forall_hasDerivWithinAt_Icc_of_bound` (global under an a priori bound), linear growth, `ℝ` | Uniform step on a ball, then induction on `n` steps (`key`) |
| S4 | `Toolkit/FunctionalAnalysis/Semigroup/CauchyProblem/Semilinear.lean` | 466 / 391 | Mild solutions of `u' = Au + F(u)`: `exists_isMildSolution` (time uniform on balls), `IsMildSolution.eqOn`, `IsMildSolution.concat` (**private**), `exists_maximal` (blowup alternative) | Supremum of solution lengths, uniqueness, concat |
| S5 | `HyperbolicEquations/SymmetricSystems/Quasilinear/Continuation/Maximal.lean` (+ `LocalExistence/Solution.lean`: `IsSolutionOn.shift`, `.glue`) | 153 / 121 | `quasilinear_maximal`: maximal solution, uniqueness, `‖w t‖ ≥ c/(T* − t) − 1` | The same supremum construction as S4; extension by restart with lifespan `c/(1 + ‖w T‖)`. Euler (`Euler/Compressible/.../Maximal.lean`) consumes it and repeats nothing |
| S6 | `Toolkit/ODE/Inequalities/ContinuityBootstrap.lean` | 87 / 60 | `Bootstrap.forall_dist_le_of_continuousOn`: continuous induction (first-hitting argument) | `IsClosed.Icc_subset_of_forall_mem_nhdsWithin` |
| S6′ | Users of S6: `Galerkin/Examples/Problem107/Galerkin.lean`, `FluidEquations/.../FourierGalerkinTorus/Scheme.lean` | 453 each | Local a priori bound `‖u_N‖ ≤ 2‖u₀‖` for Galerkin ODEs (bootstrap with Grönwall), then S3 | These two files are near-duplicates. That is out of scope here, but should be reported to the cleanup plan |

**Not continuation arguments** (checked and excluded):

* `Toolkit/PDE/Stability/LyapunovPerron.lean` (623) and the Landau `KineticTheory/Implosion/Bootstrap*` use the **fixed-point** route. They give global solutions directly in a weighted space, with no restart.
* JFA `Section6/Interface/` (6 files, 582 lines) is the weighted macro–micro interface consumed by §7: the dissipation restriction, macroscopic profiles and the weighted interaction estimate. It contains no continuation material, so F1 does not touch it.

**Mathlib analogues.**

* `Mathlib/Geometry/Manifold/IntegralCurve/UniformTime.lean`, `exists_isMIntegralCurve_of_isMIntegralCurveOn`: the *uniform time lemma*. Integral curves defined on a uniform interval `Ioo (−ε) ε` around every point are global. It is autonomous, on manifolds, and glues using uniqueness. It is the closest analogue of (A).
* `IsPicardLindelof` and `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`: local existence for every initial point in `closedBall x₀ r` on one time interval. This *is* uniform local existence.
* `ODE_solution_unique*`; `gronwallBound` and `norm_le_gronwallBound_of_norm_deriv_right_le`.
* `IsClosed.Icc_subset_of_forall_mem_nhdsWithin`, the continuous-induction principle.
* `setLIntegral_iUnion_of_directed` and `lintegral_union`. Both hold for **any** `f : α → ℝ≥0∞`, so additivity of the dissipation under gluing needs no integrability.
* There is **no** maximal-solution API for ODEs in normed spaces in Mathlib.

### 1.2 What is repeated

| Repeated piece | Occurrences |
|---|---|
| R1. Gluing on adjacent intervals (null junction point, `MemLp` and integrals over the union) | JFA `TraceGluing`, `EvolutionSegments.join`; AMSY `paste` (+ `restrict_Ioo_split`, `memLp_top_add_measure`, `pasting_integral`); ODE `glue_Icc`; mild `concat`; quasilinear `glue` (**5**) |
| R2. Time translation of an autonomous segment | JFA `TraceTime.translate`, `measurePreserving_sub_restrict_Ioo`; AMSY `shiftTime_/forwardTime_measurePreserving`, `.restart`; quasilinear `shift` (**3**) |
| R3. Induction over uniform steps | JFA `exists_globalEvolution_of_local`; AMSY `exists_allHorizons_of_splitting`; ODE `key` in `exists_forall_hasDerivWithinAt_Icc_of_bound` (**3**) |
| R4. Nested finite-horizon solutions → one global function; a.e. bounds on `(0, ∞)` | JFA `GlobalContinuation` (tail), `GlobalEnergySpace`; AMSY `GlobalAssembly` (**2**) |
| R5. The ε/δ chain | JFA `exists_spatialRestart` + `globalExistence_L2`; AMSY `globalStabilityDecay_of_finiteHorizonSplitting` (**2**, and every future paper) |
| R6. Maximal time as a supremum of solution lengths | Semigroup `exists_maximal`; `quasilinear_maximal` (**2**) |

### 1.3 What JFA and AMSY become as instances

Instances are proved **in the paper folders, never in the library**. Uptake waits for the end of
the JFA and AMSY runs (programme rule); until then their files stay read-only.

**JFA `Section6/Continuation/`.**

* **Generic, moves to the library:** 397 / 329 lines in five files.
  - `TraceGluing` (100), `TraceTime` (54), `EvolutionSegments` (125), `GlobalContinuation` (90) and `GlobalEnergySpace` (28).
  - None of them has kinetic content. The data `A, j, r, f, energy` are abstract.
  - They become the library's integral-form segment family (§2.7, instance I3), theorem (A)/(B), and the global-bound helpers.
  - `exists_evolutionSegment_of_local` (an a.e. restart time) becomes a library lemma of I3.
* **Generic linear-evolution bridges:** 382 / 324 lines in four files.
  - `EvolutionTrace` (165), `TraceWeakEquation` (73), `AutonomousEvolution` (66) and `EndpointTest` (78).
  - They are already in the namespace `PDEResLib.LinearEvolutionData`.
  - They belong to `Toolkit/PDE/LinearEvolution/`, as an F0 follow-up, and are not part of F1.
  - They supply I3 for `LinearEvolutionData` weak solutions.
* **Paper-specific, stays:** 222 / 186 lines.
  - `FrozenTrace` (59), `SpatialRestart` (110) and `GlobalRepresentative` (53).
  - `SpatialRestart` then only states the per-step hypothesis of (B). It is the existing body without the segment construction, and shrinks by about 20 lines.
* **Instance overhead:** about 40–60 lines. These cover `P :=` the I3 family `∧` `MemLp u 2` `∧` `MemLp (f ∘ u) 2`, autonomy, and `E :=` the modified energy.
* **`DissipationHierarchy.lean`** (74) moves to the library as (E).
* **Net JFA saving from F1:** about **−420 to −450 lines** (about −360 code lines).
  - The F0 follow-up for the linear-evolution bridges moves another 382 lines out of the paper folder.
  - Phase 7 (Thm 1.5) then gets its continuation as an instance of (B) or (C) in about 60–80 lines, instead of a second `SpatialRestart` / `GlobalExistence` (about 150–250 lines).
  - JFA also gains the global dissipation bound `c ∫₀^∞ D ≤ E(x)` for free.

**AMSY `Existence/Global*`.**

| AMSY file | Replaced by | Change |
|---|---|---|
| `GlobalAssembly` (94) | the library (R4) | −94 |
| `GlobalBootstrap` (207) | about 90–140 lines: segment-family instance from `paste`/`restart` (about 40), the LE/AE mapping (about 35), the packaged ε corollary (about 15); uniqueness bookkeeping (about 50) stays unless the library's uniqueness propagation (Batch 2) lands | −70 to −117 |
| `GlobalContinuation` (342) | the generic measure helpers (`restrict_Ioo_split`, `shiftTime_measurePreserving`, `memLp_top_add_measure`, `pasting_integral`; about 85 lines) are replaced by the segment-family API | about −80 |
| `GlobalRestartTrace` (212) | optional (Batch 2): promote the weak-cluster endpoint helpers (about 100 lines) | 0 or −100 |
| new, in AMSY | pointwise dissipation `D` (uniqueness of the lift in `HasVelocityDissipation`, about 30 lines); endpoint bound by weak lower semicontinuity (about 20 lines) | +50 |

Net AMSY saving: about **−200 to −350 lines**. The gain is structural more than numerical:
AMSY's theorem becomes "LE with margin + finite-horizon estimate ⇒ Thm 1.2" by one library call.

## 2. The abstract statements (Lean sketches)

Notation used in all sketches:

```lean
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace PDEResLib
variable {X Y : Type*}
```

* `X` is the state space: data, restart data and endpoints.
* `Y` is the space where the trajectory takes values. JFA has `X = H`, `Y = W` (the dissipation
  graph space); otherwise usually `X = Y`.
* All time sets are `Ioo` with Lebesgue measure.

### 2.1 Level of abstraction

| Option | Covers | Misses |
|---|---|---|
| (a) Abstract segment predicate `P a b x u y` with locality and gluing | all of S1–S5; F0 weak solutions; integral-form, mild and classical solutions | nothing structural |
| (b) Semigroup / mild form (`C0Semigroup.IsMildSolution`) | semilinear problems with a nonlinearity Lipschitz on the same Banach space (S4; F3 mild form) | JFA and AMSY (weak or a.e. solutions; the nonlinearity is unbounded on the energy space), quasilinear problems, F0 |
| (c) Both | — | — |

Recommendation: **(c), organized as (a) with (b) as an instance** (§2.7, instance I2). The
abstract segment predicate is the only form JFA and AMSY fit without rewriting their solution
classes. The mild form is a three-line instance once `IsMildSolution.concat` is public.

Why the predicate carries **both endpoints** (and not just `(t₀, t₁, u)` with restriction,
translation and gluing axioms):

* For a.e. solution classes there is no pointwise value `u b`.
* The restart datum must be part of the data. JFA chooses an a.e. good time; AMSY obtains a weak
  cluster point.
* Restriction to an arbitrary subinterval would require a trace at *every* time. JFA has traces
  only a.e., and AMSY's cost 212 lines.
* The discrete theorems never need restriction. Only the continuous variant (C′) assumes it, for
  continuous classes, where it is free.
* Time translation is an optional property (`IsAutonomous`). Local existence is assumed at every
  initial time `a ≥ 0`, which covers non-autonomous problems; for autonomous ones it follows from
  time `0`.

### 2.2 The segment family (`SegmentFamily.lean`)

```lean
/-- A *segment family*. `P a b x u y` means that `u` solves the evolution problem on the time
interval `[a, b]`, from the state `x` at time `a` to the state `y` at time `b`. The family is
local in time and closed under concatenation. For classes defined almost everywhere in time only
the values of `u` on `(a, b)` matter. For continuous classes `P` implies `u a = x`, `u b = y`. -/
structure IsSegmentFamily (P : ℝ → ℝ → X → (ℝ → Y) → X → Prop) : Prop where
  /-- Locality: only the trajectory on `[a, b]` matters. -/
  congr ⦃a b : ℝ⦄ ⦃x y : X⦄ ⦃u v : ℝ → Y⦄ : P a b x u y → EqOn u v (Icc a b) → P a b x v y
  /-- Concatenation at a common state. -/
  glue ⦃a b c : ℝ⦄ ⦃x y z : X⦄ ⦃u v : ℝ → Y⦄ : a < b → b < c → P a b x u y → P b c y v z →
    P a c x ((Iic b).piecewise u v) z

namespace IsSegmentFamily

theorem and (hP : IsSegmentFamily P) (hQ : IsSegmentFamily Q) :
    IsSegmentFamily fun a b x u y => P a b x u y ∧ Q a b x u y

/-- Time-local constraints (signs, conservation laws, bounds) form a segment family. -/
theorem ae (C : Y → Prop) :
    IsSegmentFamily fun a b (_ : X) u (_ : X) => ∀ᵐ t ∂volume.restrict (Ioo a b), C (u t)

theorem memLp [NormedAddCommGroup Y] (p : ℝ≥0∞) :
    IsSegmentFamily fun a b (_ : X) u (_ : X) => MemLp u p (volume.restrict (Ioo a b))

/-- Autonomous families: a segment can start at any time. -/
def IsAutonomous (P : ℝ → ℝ → X → (ℝ → Y) → X → Prop) : Prop :=
  ∀ ⦃a b x u y⦄ (d : ℝ), P a b x u y → P (a + d) (b + d) x (fun t => u (t - d)) y

end IsSegmentFamily
```

The glued trajectory is the canonical `(Iic b).piecewise u v`. Every instance satisfies this, and
it makes segment families closed under `∧` (decision C3).

### 2.3 Theorem A: uniform steps on an invariant set (`UniformStep.lean`)

```lean
/-- **Continuation by uniform steps.** If every admissible state starts, at every time `a ≥ 0`, a
segment of length at least `τ > 0` that ends in an admissible state, then every admissible state
starts a global trajectory: segments from time `0` reach every horizon. No uniqueness, continuity
or restriction is assumed. -/
theorem IsSegmentFamily.exists_forall_of_uniformStep (hP : IsSegmentFamily P) {I : Set X}
    {τ : ℝ} (hτ : 0 < τ)
    (hstep : ∀ a, 0 ≤ a → ∀ x ∈ I, ∃ b, a + τ ≤ b ∧ ∃ u y, P a b x u y ∧ y ∈ I)
    {x : X} (hx : x ∈ I) :
    ∃ u : ℝ → Y, ∀ T : ℝ, ∃ b, T ≤ b ∧ ∃ y ∈ I, P 0 b x u y

/-- Solutions on every horizon, for a class `Q` without endpoints that is closed under restriction
(AMSY's `IsLocalSolution`, JFA's trace equation on `(0, S)`). -/
theorem IsSegmentFamily.forall_pos_of_uniformStep … (hPQ : ∀ ⦃a b x u y⦄, P a b x u y → Q a b x u)
    (hQ : ∀ ⦃c x u⦄, Q 0 c x u → ∀ b ∈ Ioc 0 c, Q 0 b x u) … : ∃ u, ∀ T > 0, Q 0 T x u
```

Helpers (R4), stated for arbitrary `f : ℝ → ℝ≥0∞` and predicates:

* a.e. statements on `Ioo 0 b` for unbounded `b` hold a.e. on `Ioi 0`;
* `∫⁻ t in Ioi 0, f t = ⨆ n, ∫⁻ t in Ioo 0 (b n), f t` for `b n → ∞` (`setLIntegral_iUnion_of_directed`).

### 2.4 Bounds, local existence and the a priori estimate (`Bootstrap.lean`)

The quantities are:

* `E : X → ℝ≥0∞`, the energy of a state;
* `e : Y → ℝ≥0∞`, the energy along the trajectory (often `e = E`; JFA uses `E ∘ A`);
* `D : Y → ℝ≥0∞`, the dissipation density. It is an *extended* quantity, equal to `⊤` off the
  dissipation space.

```lean
variable (E : X → ℝ≥0∞) (e D : Y → ℝ≥0∞)

/-- The regime `(δ, κ)` on `[a, b]`: trajectory energy at most `δ` a.e., final energy at most
`δ`, dissipation a.e.-measurable with integral at most `κ`. `κ = ⊤` means no dissipation
budget. -/
def SegmentBound (δ κ : ℝ≥0∞) (a b : ℝ) (u : ℝ → Y) (y : X) : Prop :=
  (∀ᵐ t ∂volume.restrict (Ioo a b), e (u t) ≤ δ) ∧ E y ≤ δ ∧
    AEMeasurable (fun t => D (u t)) (volume.restrict (Ioo a b)) ∧
    ∫⁻ t in Ioo a b, D (u t) ≤ κ

/-- **Uniform local existence with margin.** From every time `a ≥ 0`, every admissible state of
energy at most `ε` starts a segment of length at least `τ` that ends in `I` and stays in the
regime `(δ, κ)`. -/
def HasUniformLocalExistence (P : ℝ → ℝ → X → (ℝ → Y) → X → Prop) (I : Set X)
    (ε : ℝ≥0∞) (τ : ℝ) (δ κ : ℝ≥0∞) : Prop :=
  ∀ a, 0 ≤ a → ∀ x ∈ I, E x ≤ ε → ∃ b, a + τ ≤ b ∧ ∃ u y, y ∈ I ∧ P a b x u y ∧
    SegmentBound E e D δ κ a b u y

/-- **A priori estimate from the initial time under the bootstrap assumption `(δ, κ)`**, with
energy constant `C₁`, dissipation constant `C₂` and decay profile `g` (`g = 1`: none). Only
segments from time `0` and admissible data of energy at most `ε` are concerned. -/
def HasAprioriEstimate (P : ℝ → ℝ → X → (ℝ → Y) → X → Prop) (I : Set X)
    (ε δ κ : ℝ≥0∞) (C₁ C₂ : ℝ≥0) (g : ℝ → ℝ≥0∞) : Prop :=
  ∀ ⦃b x u y⦄, 0 < b → x ∈ I → E x ≤ ε → P 0 b x u y → SegmentBound E e D δ κ 0 b u y →
    (∀ᵐ t ∂volume.restrict (Ioo 0 b), e (u t) ≤ g t * (C₁ * E x)) ∧ E y ≤ C₁ * E x ∧
      ∫⁻ t in Ioo 0 b, D (u t) ≤ C₂ * E x
```

`I` is the admissible set. It holds conservation laws (AMSY: zero mass, momentum and energy),
signs (AMSY: nonnegative density), reality, constraints and sublevel sets.

### 2.5 The continuation theorems

**Theorem C: bootstrap from the initial time.** This is the usual case: constants `C₁ ≥ 1` are
allowed, and the estimate needs smallness.

```lean
theorem IsSegmentFamily.exists_global_of_bootstrap (hP : IsSegmentFamily P) (hτ : 0 < τ)
    (hloc : HasUniformLocalExistence E e D P I εL τ δ κL)
    (hest : HasAprioriEstimate E e D P I εA δ κ C₁ C₂ g) (hg : ∀ t, g t ≤ 1)
    {x : X} (hx : x ∈ I) (hxL : E x ≤ εL) (hxA : E x ≤ εA)
    (h_restart : C₁ * E x ≤ εL) (h_sup : C₁ * E x ≤ δ) (h_diss : C₂ * E x + κL ≤ κ) :
    ∃ u : ℝ → Y,
      (∀ T : ℝ, ∃ b, T ≤ b ∧ ∃ y ∈ I, P 0 b x u y ∧ E y ≤ C₁ * E x) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), e (u t) ≤ g t * (C₁ * E x)) ∧
      AEMeasurable (fun t => D (u t)) (volume.restrict (Ioi 0)) ∧
      ∫⁻ t in Ioi 0, D (u t) ≤ C₂ * E x
```

The proof is an induction over segments `[0, bₙ]`, `bₙ ≥ nτ`, each in the regime `(δ, κ)`:

1. The estimate on the glued segment `[0, bₙ]` gives:
   - `e ≤ C₁ E x ≤ δ` a.e.;
   - `E yₙ ≤ C₁ E x ≤ εL`, so the solution can be restarted;
   - `∫ D ≤ C₂ E x`.
2. Local existence from `yₙ` at time `bₙ` gives a piece in `(δ, κL)`.
3. The glued segment is in `(δ, κ)`: its dissipation is at most `C₂ E x + κL ≤ κ`. The junction
   point is a null set, and the `∫⁻` are additive (`lintegral_union`).
4. Apply the estimate again.

**Why from time `0`.** A per-segment estimate with `C₁ > 1` compounds as `C₁ⁿ`. Applying it to
the glued segment from `0` does not, which is how AMSY proceeds. When `C₁ = 1` a per-segment
estimate is enough; that is Theorem B.

**Packaged form with explicit ε.** This is what papers call.

```lean
theorem IsSegmentFamily.exists_pos_forall_global_of_bootstrap (hP : IsSegmentFamily P)
    (hloc : ∀ δ' > 0, ∀ κ' > 0, ∃ εL > 0, ∃ τ > 0, HasUniformLocalExistence E e D P I εL τ δ' κ')
    (hest : HasAprioriEstimate E e D P I εA δ κ C₁ C₂ g)
    (hεA : 0 < εA) (hδ : 0 < δ) (hκ : 0 < κ) (hg : ∀ t, g t ≤ 1) :
    ∃ ε > 0, ∀ x ∈ I, E x ≤ ε → ∃ u : ℝ → Y, (same conclusion as above)
```

**The ε/δ bookkeeping (explicit).** Work in `ℝ≥0∞`, where `r / 0 = ⊤`.

1. The estimate fixes `(εA, δ, κ, C₁, C₂, g)`.
2. Apply local existence with `δ' := δ` and `κ' := κ / 2`. This gives `(εL, τ)`.
3. Set
   `ε := min (min εL εA) (min (εL / C₁) (min (δ / C₁) (κ / 2 / C₂)))`.
   Then `ε > 0`, because every term is positive and `C₁, C₂ < ⊤`.
4. If `E x ≤ ε`, the side conditions hold:
   - `E x ≤ εL` and `E x ≤ εA`;
   - `C₁ E x ≤ εL` (restart) and `C₁ E x ≤ δ` (bootstrap). Both use `ENNReal.mul_div_le`.
   - `C₂ E x + κ/2 ≤ κ/2 + κ/2 = κ` (`ENNReal.add_halves`).

   With `κ = ⊤` the dissipation condition disappears; with `δ = ⊤` there is no bootstrap.

**Closed estimate** (the estimate holds without smallness: `δ = κ = ⊤`). This is a one-line
corollary with `ε = min (min εL εA) (εL / C₁)`. The only condition left is the restart condition.

**Theorem B: steps that do not increase the energy** (JFA's route, `C₁ = 1`, any initial time).

```lean
theorem IsSegmentFamily.exists_global_of_dissipative_steps (hP : IsSegmentFamily P)
    {η : ℝ≥0∞} {c : ℝ≥0} (hτ : 0 < τ)
    (hstep : ∀ a, 0 ≤ a → ∀ x ∈ I, E x ≤ η → ∃ b, a + τ ≤ b ∧ ∃ u y, y ∈ I ∧ P a b x u y ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), e (u t) ≤ E x) ∧
      AEMeasurable (fun t => D (u t)) (volume.restrict (Ioo a b)) ∧
      E y + c * ∫⁻ t in Ioo a b, D (u t) ≤ E x)
    {x : X} (hx : x ∈ I) (hxη : E x ≤ η) :
    ∃ u : ℝ → Y, (∀ T, ∃ b, T ≤ b ∧ ∃ y ∈ I, P 0 b x u y ∧ E y ≤ E x) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), e (u t) ≤ E x) ∧
      AEMeasurable (fun t => D (u t)) (volume.restrict (Ioi 0)) ∧
      c * ∫⁻ t in Ioi 0, D (u t) ≤ E x
```

The proof applies (A) to the family `P ∧ (energy bound) ∧ (energy–dissipation inequality)`,
which is itself a segment family, with invariant set `I ∩ {E ≤ η}`. `hstep` splits into local
existence in a regime plus a per-segment estimate; that split is a two-line corollary.

**Theorem C′: continuous-time bootstrap** (built on `ContinuityBootstrap`; Batch 2). This is for
continuous classes (`X = Y`, `P a b x u y → u a = x ∧ u b = y`) whose local existence has **no
margin**: a lifespan `τ(ρ)` for data with `E ≤ ρ`, and no smallness of the output (the semigroup
`exists_isMildSolution`, `exists_uniform_step` for ODEs). It assumes:

* restriction from time `0`: `P 0 c x u z → b ∈ Ioc 0 c → P 0 b x u (u b)`;
* `ContinuousOn (fun t => E (u t)) (Icc 0 b)`;
* the estimate of §2.4 with `κ = ⊤`;
* `1 ≤ C₁` and `C₁ E x < δ`.

The step on `[0, bₙ₊₁]` is `Bootstrap.forall_le_of_continuousOn`, with `q t = E (u t)`, `r = C₁ E x`
and `R = δ`. This requires an order-topology version of S6 (decision C10).

### 2.6 Closing the energy estimate (`EnergyClosure.lean`)

This is the paper-generic last step, as in JFA Prop. 6.5 and 6.7, AA, ARMA, and Guo's method:
`d/dt 𝓔 + 𝒟 ≤ C 𝓔^{1/2} 𝒟` while `𝓔 ≤ 1`.

```lean
/-- **Absorption.** If `𝓔 t + ∫₀ᵗ 𝒟 ≤ 𝓔₀ + ∫₀ᵗ 𝒩` for a.e. `t ∈ (0, b)` and `𝒩 ≤ θ 𝒟` a.e. with
`0 ≤ θ < 1` and `𝒟 ≥ 0` integrable, then `𝓔 t + (1 - θ) ∫₀ᵗ 𝒟 ≤ 𝓔₀` for a.e. `t`. -/
theorem add_mul_integral_le_of_le_add_integral_of_le_mul …

/-- **Nonlinear absorption under smallness.** If `𝒩 τ ≤ ω (𝓔 τ) * 𝒟 τ` with `ω` monotone, and
`𝓔 ≤ η` a.e., with `ω η ≤ θ < 1`. The paper form is `ω r = C √r`, `η = 1 / (4C²)`, `θ = 1/2`. -/
theorem add_mul_integral_le_of_nonlinear_absorb …

/-- Bridge to §2.4. A modified energy `M` with `c₁ e ≤ M ≤ c₂ e` and `c₁ E ≤ M₀ ≤ c₂ E`, satisfying
the integrated inequality with a nonlinear term bounded by `ω(M) 𝒟` on every segment from `0`,
gives `HasAprioriEstimate` with regime `δ = η / c₂`, `κ = ⊤`, `C₁ = c₂ / c₁` and
`C₂ = c₂ / (1 - θ)`. -/
theorem HasAprioriEstimate.of_energy_inequality …
```

The integrated inequality is exactly what F2 (E) produces:
`GelfandTriple.MemW.entropy_sub_add_integral_le`, with the source `S = N(u)`. The bound
`𝒩 ≤ ω(𝓔) 𝒟` is what F4 will produce. So the pipeline for JFA, AA, ARMA and Landau is:

F0/F2 (energy inequality) → F4 (nonlinear bound) → F1-D (closure) → F1-C (continuation).

A paper example with constants:

* `c₁ E ≤ 𝓔 ≤ c₂ E` and `d/dt 𝓔 + 𝒟 ≤ C 𝓔^{1/2} 𝒟`.
* `η = min 1 (1/(4C²))`, so the regime is `δ = η / c₂`.
* `C₁ = c₂ / c₁` and `C₂ = 2 c₂`.
* `ε = min (min εL εA) (min (εL c₁ / c₂) (η c₁ / c₂²))`.

### 2.7 Hierarchy lemma and instances

**(E) Hierarchy lemma** (`EnergyHierarchy.lean`, promotion of S1″, generalized):

```lean
/-- **Triangular absorption.** For a finite family with ranks and nonnegative coefficients
`A i j` (used only when `rank j < rank i`), there are positive weights such that the lower-rank
terms are at most a fraction `θ` of the weighted diagonal. -/
theorem exists_pos_weights_triangular_le {ι : Type*} [Fintype ι] (rank : ι → ℕ)
    (A : ι → ι → ℝ) (hA : ∀ i j, 0 ≤ A i j) {θ : ℝ} (hθ : 0 < θ) :
    ∃ η : ι → ℝ, (∀ i, 0 < η i) ∧ ∀ D : ι → ℝ, (∀ i, 0 ≤ D i) →
      ∑ i, η i * ∑ j, (if rank j < rank i then A i j * D j else 0) ≤ θ * ∑ i, η i * D i

/-- Combination of component inequalities
`Eᵢ + c Dᵢ ≤ E₀ᵢ + F + Σ_{rank j < rank i} A i j Dⱼ`. -/
theorem exists_pos_weights_energy_combination …
```

The generalization from JFA's uniform `A` and `c/2` to `A i j` and `θ` costs nothing in the proof
(the weights become `r^{rank i}` with `r = θ / (n · max A + θ)`).

**Instances.** The library instances are generic; paper instances live in the paper folders.

| # | Instance | Source | Batch |
|---|---|---|---|
| I1 | classical ODE segments `u a = x ∧ u b = y ∧ ∀ t ∈ Icc a b, HasDerivWithinAt u (F t (u t)) (Icc a b) t` | `ODEContinuation.glue_Icc`, Mathlib `HasDerivWithinAt.union` | pilot |
| I2 | mild segments `T.IsMildSolution F x (b − a) (u ∘ (· + a)) ∧ u b = y` | `Semilinear.lean`; make `IsMildSolution.concat` public. That file is not imported by the JFA or AMSY runs, so the edit is safe | 2 |
| I3 | integral-form segments in a Banach space `𝔼`: `IntegrableOn (r ∘ u) (Ioo a b) ∧ (∀ᵐ t ∈ (a, b), q (u t) = j x + ∫ₐᵗ r (u s)) ∧ j y = j x + ∫ₐᵇ r (u s)`, plus a.e. restart times and autonomy | promotion of JFA `TraceGluing`, `TraceTime`, `EvolutionSegments` (after the JFA run) | 2 |
| I4 | F0 weak segments: `G.MemW a b 2 2 u w` with `w = 𝒜 u + N(u)` a.e. and `continuousRep` equal to `ι x`, `ι y` at the ends | needs `MemW` gluing across a junction with matching traces, and translation (new in `TimeDependent/`) | 2 |

## 3. Design decisions for the user

Decisions are numbered C1–C12 to avoid a clash with the programme's placement rule D1.

**Approved by the user on 2026-12-05: C1–C12 as recommended below.**

| # | Question | Options | Recommendation |
|---|---|---|---|
| **C1** | Level of abstraction | (a) segment predicate; (b) mild/semigroup form; (c) both | **(c)**: (a) as the core and (b) as instance I2 (§2.1) |
| **C2** | Shape of the solution notion | (i) `P a b x u y` with both end states; (ii) `Sol a b u` with restriction, translation and trace axioms | **(i)**. a.e. classes have no pointwise end values; restriction is not needed by (A)–(C) and is expensive for JFA and AMSY. Translation stays an optional property |
| **C3** | Gluing axiom | (i) canonical `(Iic b).piecewise u v` + `congr` on `Icc a b`; (ii) existential glued trajectory | **(i)**. It is closed under `∧`, `ae` and `memLp`, and all five existing gluings already produce it |
| **C4** | Type of energies and dissipation | (i) `ℝ≥0∞` and `∫⁻`; (ii) `ℝ` and Bochner integrals with integrability hypotheses | **(i)**. Additivity holds for any function; `⊤` encodes "outside the dissipation space" (AMSY's lift) and "no budget" (`κ = ⊤`). AEMeasurable is carried in `SegmentBound` and returned in the conclusions, so the statements are not about lower integrals of wild functions (memory rule). Real-valued bridges are given in `EnergyClosure.lean` |
| **C5** | Discrete vs continuous bootstrap | (i) discrete only; (ii) continuous only; (iii) both | **(iii)**. Discrete (C) is the main theorem: JFA and AMSY need it, with no continuity or uniqueness. Continuous (C′) is for continuous classes without margin; it is built on `ContinuityBootstrap` and goes in Batch 2 |
| **C6** | Bookkeeping parameters | single constant; vs `C₁` (energy), `C₂` (dissipation), decay profile `g ≤ 1`, admissible set `I`, estimate from time `0`, local existence at every `a ≥ 0` | **The latter.** Each is needed by AMSY (decay `e^{−2·rate·t}`, quadratic dissipation, conservation laws) or by non-autonomous problems, and each makes the hypotheses weaker, never stronger |
| **C7** | Uniqueness | in the core theorem; separate propagation lemma; none | **Separate lemma, Batch 2**: local uniqueness for small data + splitting ⇒ uniqueness of the global solution (AMSY's Thm 1.2 states it). The existence theorems do not assume uniqueness |
| **C8** | Maximal solutions and the blowup alternative (R6) | in F1; later; never | **Later (Batch 3, optional)**. It deduplicates S4 and S5 (and S3's (iii)), but needs uniqueness and is a large-data topic |
| **C9** | Placement of the hierarchy lemma | `Toolkit/PDE/Continuation/EnergyHierarchy.lean`; `Toolkit/ODE/Inequalities/`; a general analysis folder | **`Toolkit/PDE/Continuation/`**. It is an energy-method lemma whose users are energy estimates. Generalize to `A i j` and `θ` (§2.7) |
| **C10** | `ContinuityBootstrap` for `ℝ≥0∞`-valued energies | (i) add an order-topology version (`q : ℝ → α`, `[LinearOrder α] [OrderTopology α]`) and keep the `dist` version as a corollary; (ii) work with `toReal` | **(i)**. About 30 lines. The users (the two Galerkin files) are unaffected |
| **C11** | Names | as sketched: `IsSegmentFamily`, `SegmentBound`, `HasUniformLocalExistence`, `HasAprioriEstimate`, `exists_forall_of_uniformStep`, `exists_global_of_bootstrap`, `exists_global_of_dissipative_steps` | Approve or amend. No person names ("Lyapunov" is not in Mathlib, so it is avoided); no "jet" |
| **C12** | Uptake | instances now; vs after the runs | **After the JFA run (Phase 7) and the AMSY run**, per the programme. Library-only work until then. JFA Phase 7 should use F1 if it lands first |

## 4. Validation plan

### 4.1 Toy 1: damped quadratic ODE in a Hilbert space (pilot; Theorems B and C, closure D)

The equation is `u' = −λu + B(u, u)` on a real Hilbert space `𝕍`, with `λ > 0` and
`B : 𝕍 →L[ℝ] 𝕍 →L[ℝ] 𝕍`. The space is not finite dimensional, and nothing is kinetic.

**Segments.** I1, for `F t v = −λv + B v v`.

**Local existence with margin.** Mathlib's `IsPicardLindelof` on `closedBall 0 (2ρ)` gives one
time `τ(ρ)` for all data in `closedBall 0 ρ`, with the output in `closedBall 0 (2ρ)`. The library's
`ODEContinuation.exists_uniform_step` gives the same at every initial time. Margin: data with
`‖x‖ ≤ ρ` give `e ≤ 4ρ² ≤ δ` for `ρ = √δ / 2`.

**Energy.**

* `E = e = ‖·‖ₑ²` and `D = λ ‖·‖ₑ²`.
* Along a solution, `d/dt ‖u‖² = −2λ‖u‖² + 2⟪u, B u u⟫ ≤ −2λ‖u‖² + 2‖B‖‖u‖³`.
* While `‖u‖ ≤ λ / (2‖B‖)`, this gives `‖u t‖² + λ ∫₀ᵗ ‖u‖² ≤ ‖x‖²`.
* So the hypotheses of (B) hold with `c = 1`, `η = λ² / (4‖B‖²)`; and (C) holds with `C₁ = 1`,
  `C₂ = 1`.
* The same inequality validates (D): `𝒩 = 2⟪u, B u u⟫`, `ω(r) = 2‖B‖√r`.

**Conclusion checked.** `‖x‖ ≤ ε` implies a global classical solution with `‖u(t)‖ ≤ ‖x‖` and
`λ ∫₀^∞ ‖u‖² ≤ ‖x‖²`. Here `δ = λ²/(4‖B‖²)` and `ε = √δ/2 = λ/(4‖B‖)`. In energy this is
`E x ≤ min(εL, εA, εL/C₁, δ/C₁) = δ/4`.

**Sanity check.** `u' = u + u²` on `ℂ`, the counterexample in `Stability/README.md`, blows up. The
estimate hypothesis fails (`λ < 0`), and a short lemma records that no `HasAprioriEstimate` holds.
This guards against vacuous hypotheses.

### 4.2 Toy 2: non-normal damping, mild form (Batch 2; Theorem C′ with `C₁ > 1`)

The equation is `u' = Au + B(u, u)`, with:

* `A` bounded and `‖e^{tA}‖ ≤ M e^{−ωt}`, `M > 1` (for example a 2×2 Jordan block with
  eigenvalue `−1`);
* mild solutions via `C0Semigroup.ofBounded A` (`Semigroup/Constructions/Exponential.lean`) and
  `exists_isMildSolution`.

The energy `‖u‖²` *grows* transiently, so per-segment monotonicity fails: (B) does not apply, and
the test shows why (C) and (C′) apply the estimate from time `0`.

**Estimate.** While `‖u‖ ≤ δ` with `M ‖B‖ δ / ω ≤ 1/2`, the Duhamel formula gives
`sup ‖u‖ ≤ 2M‖x‖`. So `C₁ = 4M²`, `κ = ⊤`, `D = 0`.

**Local existence has no margin.** It is the library's `exists_isMildSolution`, which bounds the
output only by `K R + 1`. So this toy validates (C′) on `ContinuityBootstrap`. It uses
`IsMildSolution.mono` (restriction) and the continuity of mild solutions.

A weighted variant `sup e^{ωt/2}‖u‖` validates the decay profile `g(t) = e^{−ωt}`.

### 4.3 JFA on paper (Thm 1.4 now, Thm 1.5 in Phase 7)

| F1 ingredient | JFA |
|---|---|
| `X`, `Y` | `H N = PhaseSobolevSpace …` (energy), `W K N = PhaseDissipationSpace …` |
| `P` | I3 with `q = j ∘ toEnergy`, `r = P.autonomousDeriv f`, `j = P.gelfand.j`, `∧ MemLp u 2 ∧ MemLp (f ∘ u) 2`. `IsAutonomous` holds (today's `EvolutionSegment` without its energy fields) |
| Theorem | (B), `c = c` of `exists_integrated_spatialModifiedEnergy` |
| `E`, `e`, `D` | `ofReal ∘ spatialModifiedEnergy δ θ`, `E ∘ toEnergy`, `ofReal ∘ spatialMacroMicroDissipation` |
| `I`, `η` | `univ`, `ε²/2` |
| per-step hypothesis | the body of `JFAKernel.exists_spatialRestart`: local solution in the ball (`exists_nonlinearEnergySolution_below`, `ρ ≤ r`), then the integrated modified energy, then the a.e. restart time (I3 lemma) |
| conclusion → Thm 1.4 | the `Q`-corollary of (A) gives the weak equation on every `(0, S)`; the a.e. bound gives `L∞(0, ∞)` (via `hCompare`: `‖·‖²/2 ≤ E ≤ 3‖·‖²/2`; ε chain `ε/2`), plus the new `∫₀^∞ D ≤ E/c` |
| Thm 1.5 (Phase 7) | the same with Prop. 6.7's `𝓔_{N,ℓ}`, `𝒟_{N,ℓ}`. The hierarchy step (6.16) is (E); closure is (D) with `ω r = C√r` and the condition `E_N ≤ 1` |

### 4.4 AMSY on paper (Thm 1.2)

| F1 ingredient | AMSY |
|---|---|
| `X = Y` | `WeightedJet 0 m₀ k` |
| `P a b x u y` | `(∃ δ', IsLocalSolution K s γ (b − a) δ' x (u ∘ (· + a)))` `∧` moment identity of `y` (`hm`) `∧` `y` is a weak cluster endpoint. Glue: `IsLocalSolution.paste` with `δ' = √(δ₁² + δ₂²)`; congr: `.congr_ae`. Translation is built into `P` |
| `I` | `IsReal ∧ HasNonnegativeDensity ∧ HasZeroHydroMoments` |
| `E = e`, `D` | `‖·‖ₑ²`; `D f = ‖lift f‖ₑ²` (`⊤` without a lift; lift uniqueness about 30 lines) |
| Theorem | (C), packaged form |
| local existence with margin | `localWellPosedness_uniformWithMargin` (`δ < ρ`, radius `δ/2`, budget `< δ²/4`), plus `exists_restartTrace` for `y ∈ I` and `E y ≤ δ²/4` |
| estimate | `FiniteHorizonSplittingEstimate` at `ρ`. Regime `δ = ρ²`, `κ = ρ²/2`, so `IsLocalSolution T ρ` holds (strict budget). `C₁ = C²`, `C₂ = D`, `g t = e^{−2·rate·t}`; `E y ≤ C₁ E x` by weak lower semicontinuity at the cluster endpoint |
| conclusion → `GlobalStabilityDecay` | decay a.e. on `Ioi 0`, the class on every `T` (`Q`-corollary); uniqueness from the Batch 2 lemma, or from the retained 50 lines |

## 5. Pilot proposal and line estimate

### 5.1 Pilot (after approval)

| File (`Toolkit/PDE/Continuation/`) | Contents | Bottom-up |
|---|---|---|
| `SegmentFamily.lean` | `IsSegmentFamily`, `and`, `ae`, `memLp`, `IsAutonomous`; null-junction and a.e.-split lemmas | 150 |
| `UniformStep.lean` | Theorem A, the `Q`-corollary, R4 helpers (a.e. on `Ioi 0`, `∫⁻` over `Ioi 0`) | 140 |
| `Bootstrap.lean` | `SegmentBound`, `HasUniformLocalExistence`, `HasAprioriEstimate`, Theorems B and C, the closed corollary, the packaged ε corollary | 300 |
| `EnergyClosure.lean` | the absorption lemmas, the bridge `HasAprioriEstimate.of_energy_inequality`, the real/`ℝ≥0∞` bridges | 140 |
| `EnergyHierarchy.lean` | (E), generalized | 90 |
| `ClassicalODE.lean` | instance I1 | 70 |
| `DampedQuadraticExample.lean` | Toy 1 end to end, and the blowup sanity check | 150 |
| **Pilot total** | | **1,040** |

Pilot gates (as for F0 and F2):

* standard axioms only; no heartbeat raises; lines ≤ 100 characters;
* the Mathlib standard linters and Batteries `#lint` are clean;
* docstrings everywhere;
* module docstrings with references: Tao, *Nonlinear Dispersive Equations*, §1.3 (bootstrap); Guo (2003/2004) and AMUXY (2012) §6 for the energy method; Lee, *Introduction to Smooth Manifolds*, uniform time lemma.
* minimal imports (`#min_imports`).

### 5.2 Later batches

* **Batch 2**, about 1,100 bottom-up:
  - (C′) + the order-topology `ContinuityBootstrap` (150);
  - I2 + making `concat` public (90);
  - Toy 2 (180);
  - I3, the promotion of JFA's generic files, after the JFA run (200);
  - I4, `MemW` gluing and translation (250);
  - uniqueness propagation (120);
  - optional: the weak-cluster endpoint, promoted from AMSY (110).
* **Batch 3** (optional, C8): abstract maximal solution and blowup alternative, about 250 new
  lines, then refactor S4 and S5 (about −150 there).

### 5.3 Estimates

| Scope | Bottom-up | Calibrated (× 1.5–1.9, past bottom-up estimates ran low) | F0/F2 experience (abstract layers ran 0.6–1.5× bottom-up: F0 pilot 504 vs 500–800, F2 pilot 1,166 vs 800–1,200) |
|---|---|---|---|
| Pilot | 1.04k | **1.55–2.0k** | 0.6–1.55k |
| Pilot + Batch 2 | 2.14k | **3.2–4.1k** | 1.3–3.2k |
| Pilot + Batches 2–3 | 2.39k | **3.6–4.5k** | 1.45–3.6k |

* All figures are total lines including comments and docstrings.
* Code-only lines have been about 60–65% of the total in F0 and F2.
* The note has no appendix, so totals with and without appendices coincide.

**Expected net effect on the paper folders** (after the runs end): JFA about −420 to −450 lines
(plus the 382-line F0 follow-up moved out), AMSY about −200 to −350 lines. JFA Phase 7 avoids
writing a second continuation of about 150–250 lines.

### 5.4 Risks and open points

* **AMSY's dissipation.** `HasVelocityDissipation` is "there is a lift with `∫ < A`" rather than
  a pointwise density. The instance needs uniqueness of the lift, which is assumed to be about
  30 lines. If the lift is not unique, the alternative is a general additive segment functional
  in place of `∫⁻ D ∘ u`; it is more abstract and needs a re-design of `SegmentBound`.
* **Endpoint bounds for a.e. classes.** The estimate must bound `E y`. JFA gets it from the
  a.e.-chosen restart time; AMSY from weak lower semicontinuity at the cluster endpoint. Both are
  available, but they are instance work.
* **Heavy instance types.** AMSY's paste and restart need `maxHeartbeats 900000`. The library
  statements are type-generic, so only instance proofs carry the cost.
* **`MemW` gluing (I4)** is genuinely new: weak derivatives across a junction with matching
  Lions–Magenes traces. It is not needed by JFA (I3) or AMSY (its own class), so it is placed in
  Batch 2 with Toy 3 (a damped semilinear parabolic equation through the F0 → F2 → F1 pipeline).

## 6. Pilot results (2026-12-05)

### 6.1 Files

All files are in `Toolkit/PDE/Continuation/`, built by
`lake build PDEResLib.Toolkit.PDE.Continuation.All`.

| File | Lines | Without comments and blanks | Estimate (§5.1) | Contents |
|---|---|---|---|---|
| `SegmentFamily.lean` | 145 | 72 | 150 | `IsSegmentFamily`; `and`, `ae`, `aemeasurable`; `IsAutonomous`; the splitting lemmas |
| `UniformStep.lean` | 151 | 91 | 140 | `exists_forall_exists_le_of_extend`; Theorem A; the half-line helpers |
| `Bootstrap.lean` | 311 | 207 | 300 | `SegmentBound` (`mono`, `congr`, `piecewise`), `HasUniformLocalExistence`, `HasAprioriEstimate`; Theorems B and C; the closed and packaged corollaries |
| `EnergyClosure.lean` | 149 | 92 | 140 | (D): the two absorption lemmas and `HasAprioriEstimate.of_energy_inequality` |
| `EnergyHierarchy.lean` | 108 | 64 | 90 | (E), generalized to `A i j` and `θ` |
| `ClassicalODE.lean` | 54 | 30 | 70 | I1 |
| `DampedQuadraticExample.lean` | 348 | 269 | 150 | Toy 1, by Theorem B **and** by Theorem C with (D) |
| `All.lean` | 7 | 7 | — | |
| **Total** | **1,273** | **832** | **1,040** | |

`README.md` is new. No file outside this folder was edited.

### 6.2 Size against the estimate

* Actual size is **1.22× the bottom-up estimate**: 1,273 lines against 1,040.
* That is below the calibrated range (1.55–2.0k) and inside the F0/F2 range (0.6–1.55k).
* The library files are within ±20% of their estimates (1.04× together: 925 against 890).
* The example came out 2.3× its estimate, because it was extended to validate Theorem C and (D)
  as well (about 117 extra lines).

### 6.3 Checks

* Standard axioms only. `#print axioms` on the 14 main declarations returns `propext`,
  `Classical.choice` and `Quot.sound`.
* No `sorry`, no `native_decide`, no heartbeat raises, no `backward.isDefEq.respectTransparency`.
* The Mathlib standard linters (`-Dweak.linter.mathlibStandardSet=true`) report nothing.
* Batteries `#lint` reports no findings in any of the seven modules.
* All lines are at most 100 characters.
* Imports were checked with `#min_imports` and trimmed. The tactic front-ends (`linarith`,
  `positivity`) are kept in `EnergyHierarchy.lean`, because `#min_imports` does not account for
  tactic syntax.

### 6.4 What the validation shows

**`exists_global_of_norm_le` (Theorem B).**

* The equation is `u' = −ν u + B(u, u)` on any real Hilbert space, with `‖x‖ ≤ ν / (4(‖B‖ + 1))`.
* The result is a classical solution on every `[0, T]` with `‖u t‖ ≤ ‖x‖` a.e. and
  `∫₀^∞ ν ‖u‖² ≤ ‖x‖²`.
* Local existence is Mathlib's `IsPicardLindelof.of_time_independent`, with the library's
  ball-preserving Picard–Lindelöf lemma.

**`exists_global_of_norm_le_of_bootstrap` (Theorem C with (D)).**

* The same equation, through the energy identity and `HasAprioriEstimate.of_energy_inequality`,
  with `ω s = ‖B‖/ν · √s`, `θ = 1/2`, `C₁ = 1` and `C₂ = 2`.
* The a priori estimate uses **only** the a.e. bootstrap bound on `(0, b)`. No continuity of the
  glued trajectory is used, which confirms that (C) serves a.e. classes.

### 6.5 Deviations from the note

1. **Extension principle, in place of the restriction corollary.** The induction is isolated as
   `exists_forall_exists_le_of_extend`, from which both Theorem A and Theorem C are proved
   (Theorem C needs segments from `0`, not restarts from arbitrary times).
   The "`Q`-corollary" of §2.3 (solutions of a restriction-closed class on every horizon) was not
   built. It is a two-line consequence that every instance can do inline.
2. **`IsSegmentFamily.aemeasurable` was added**, because the dissipation regimes need it.
   `IsSegmentFamily.memLp` was not built; it goes with I3 in Batch 2.
3. **Weaker hypotheses than sketched:**
   - The absorption lemma works on any `[s, t]` and needs neither `θ < 1` nor `𝒟 ≥ 0`.
   - `HasAprioriEstimate.of_energy_inequality` drops the hypothesis `e' ≥ 0`, which turned out to
     be unused. It needs no smallness of the data (`εA = ⊤`).
   - The packaged corollary `exists_pos_forall_global_of_bootstrap` assumes local existence only
     in the one regime it uses, `(δ, κ/2)`, and not in every regime as sketched in §2.5.
4. **(E)** takes the dissipation coefficient `c` as a universally quantified argument and
   concludes with `(c − θ) Σ ηᵢ Dᵢ`. JFA's form is `θ = c/2`.
5. **The blowup sanity check was not built.** It would be a lemma that no `HasAprioriEstimate`
   holds for `u' = u + u²`, and needs a blowup analysis. It is deferred to Batch 2 with Toy 2.
6. **Corollaries not exercised by the example:** the closed-estimate corollary and the packaged
   ε corollary. The example uses the explicit Theorem C with `κ = κL = ⊤`.

### 6.6 Reported, not changed

Per the rules, nothing in `Toolkit/FunctionalAnalysis/Semigroup/` or `Toolkit/ODE/` was edited.

* `IsMildSolution.concat` (`Semigroup/CauchyProblem/Semilinear.lean`) must become public for
  instance I2 (Batch 2).
* The order-topology version of `ContinuityBootstrap` (C10) is needed for (C′) (Batch 2).
* No paper folder was touched. JFA's `Section7/Energy/DissipationHierarchy.lean` is to be
  repointed to `exists_pos_weights_energy_combination` at its retrofit.
