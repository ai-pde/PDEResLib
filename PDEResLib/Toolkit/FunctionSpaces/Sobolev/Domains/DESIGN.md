# Lipschitz, C¹ and Cᵏ domains in Core: survey and design

Status: design note (read-only survey, 2026-11-22). Target: `Sobolev/Domains/` and later
`Core/Extension/`, `Core/Traces/`. Prerequisite of the waves L0–L2 in `Core/Design-Note/FRACTIONAL-DESIGN.md`
(its §4–§5).

**Top-level recommendation.**
- Define **one** generic local-graph predicate, `HasGraphBoundary R Ω`, basis-free, on a
  finite-dimensional real *normed* space `E`. Near each frontier point, `Ω` is the region above the
  graph of a continuous function `g ∈ R` over a closed hyperplane `ker ℓ`, along a transversal
  vector `v` with `ℓ v = 1`.
- Specialise it as `HasLipschitzBoundary Ω` (`R` = globally Lipschitz) and `HasCkBoundary k Ω`
  (`R` = `ContDiff ℝ k`). A "Lipschitz domain" is then `Ω : Opens E` together with
  `HasLipschitzBoundary (Ω : Set E)`.
- The inner-product form, a graph over `(ℝ ∙ ν)ᗮ` with `‖ν‖ = 1`, becomes a **theorem**, not a
  second definition.
- The uniform version (finite atlas with uniform constants) is a **data structure**
  `LipschitzAtlas Ω`, which exists for every bounded `Ω` (a theorem). Cone condition, interior shift,
  shift paths, partition of unity and flattening are **theorems** about these definitions.
- Old ⇔ new holds exactly on the old model space `EN m`, with no extra hypotheses (§2.3).
- The Lipschitz layer needed by Fractional L1–L2 is about 6.7k effective old lines in three waves
  (13 agents). It needs no bi-Lipschitz Sobolev pullback, so no Rademacher-based chain rule.

Questions for the user are in §7.

---

## 1. Inventory

### 1.1 Old domain-regularity definitions

All of the following live in `PDEResLib/Toolkit/…` unless marked `PDE/` (the frozen historical copy).
"EN m" is `WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` (`horiz`, `vert` coordinates); "RN m" is
`Fin (m+1) → ℝ` with the **sup norm**.

| # | name | exact content | where |
|---|---|---|---|
| D1 | `CylinderChart Ω`, `HasC1Boundary Ω` (`Ω : Set (EN m)`) | data `T : EN m ≃ᵃⁱ[ℝ] EN m` (rigid motion, reflections allowed), `g : EM m → ℝ` with `ContDiff ℝ 1 g` (global), `r, ht > 0`; for `x ∈ cylinder g r ht = {‖horiz x‖ < r ∧ |vert x − g (horiz x)| < ht}`: `vert x = g ⇒ T x ∈ frontier Ω`, `vert x < g ⇒ T x ∈ Ω`, `vert x > g ⇒ T x ∉ Ω`. `HasC1Boundary Ω := ∀ x₀ ∈ frontier Ω, ∃ c, x₀ ∈ c.T '' cylinder` | `Calculus/DivergenceTheorem/GeneralizedDivergenceCharts.lean:218, :315` |
| D2 | `HasCkBoundary k Ω` (`k : WithTop ℕ∞`), `HasSmoothBoundary := HasCkBoundary ∞` | `∀ x₀ ∈ frontier Ω, ∃ c : CylinderChart Ω, ContDiff ℝ k c.g ∧ x₀ ∈ c.U` | `Calculus/DivergenceTheorem/SmoothBoundary.lean:31, :36` |
| D3 | `LipschitzCylinderChart Ω`, `HasLipschitzBoundary Ω` | as D1, with `L : ℝ≥0`, `LipschitzWith L g` (global) instead of `C¹` | `Calculus/DivergenceTheorem/LipschitzBoundary.lean:35, :72` |
| D4 | `PDEDomain.HasC1Boundary (s : Set (EuclideanSpace ℝ (Fin 3)))`; classes `HasDivergenceTheoremDomain`, `HasPDEDomain` | `HasC1Boundary (E_to_EN2 '' s)`; the classes ask for a continuous outward normal, openness, connectedness and `UniqueDiffOn` of the closure | `Calculus/Domains/PDEDomains.lean:63, :113, :116` (deleted 2026-11-26 with the `ℝ³` layer) |
| D5 | `Sobolev.HasConeCondition U A w Λ r₀` (`Fin d → ℝ`) | `∀ ρ ∈ (0,r₀), ∀ x ∈ A, ∀ h, ‖h + Λρ w‖ ≤ ρ → ∀ t ∈ [0,1], x + t h ∈ U` (sup-norm cube) | `Sobolev/Embeddings/ConeAveragingEmbedding.lean:41` |
| D6 | `Sobolev.HasSegmentEstimate U g p G` | function-level: `‖g(·+h) − g‖_{Lᵖ(B)} ≤ ‖h‖ G` whenever all segments `[x, x+h]`, `x ∈ B`, lie in `U` | `Sobolev/Embeddings/ConeAveragingEmbeddingLp.lean:51` |
| D7 | `FractionalRellich.HasUniformInteriorShift U` | `∃ R ≥ 0, ρ₀ > 0, ∀ ρ ∈ (0,ρ₀], ∃ ψ measurable, ∀ x ∈ U, closedBall (ψ x) ρ ⊆ U ∧ ‖ψ x − x‖ ≤ Rρ` (sup norm) | `Sobolev/Fractional/FractionalRellichMollification.lean:420` |
| D8 | `Sobolev.BandData m`, `chartBand T g r a b` | chart band below a Lipschitz graph (data for the strip estimate) | `Sobolev/Compactness/RellichKondrachovLipschitzDomain.lean:84`, `Sobolev/Domains/LipschitzBoundaryStrip.lean:45` |
| D9 | `Laplace.BarrierND.HasC2Boundary` | definitionally `HasCkBoundary 2` | `PDE/Basics/Laplace/BarrierExteriorSphereND.lean:365` (old copy only) |

There is no segment condition, no Cᵏ,α condition and no "uniform Lipschitz domain" for unbounded sets.

Old defects that matter here:
- D1–D3 do **not** imply openness: the closed half-space satisfies `HasLipschitzBoundary`. Every
  analytic consumer therefore adds `hΩ : IsOpen Ω`. A few geometric lemmas do not, for example
  `DomainEN.exists_finite_ck_chart_cover`.
- `mem_frontier` is redundant: it follows from the other two fields because `g` is continuous.
- D4 exists only in dimension 3.
- D5 and D7 are stated in the sup norm.

### 1.2 Consumers (PDEResLib; line counts with `wc -l`)

The consumers are grouped by folder below. "→" names the planned Core counterpart (wave in §4).

**Sobolev/Domains, Lipschitz geometry (2,603 lines)**
- LipschitzChartCones 285 and ConesClosure 170: `exists_local_cone`, `exists_cone_cover_*`,
  `…_lebesgue_…` → D1A.
- LipschitzChartPaths 313 and PathsShift 319: `exists_local_path(_shift)`, `exists_path_cover`,
  `exists_shift_cover` → D1B.
- LipschitzBandEstimate 382 and Lp 288, LipschitzBoundaryStrip 493 and Lp 353:
  `band_top_layer_{sq,rpow}_le`, `strip_{sq,rpow}_le` → D2E.

**Sobolev/Domains, C¹ flattening (2,730 lines)**
- C1DiffeoPullback 603, DiffeoPullback 718 and DiffeoPullbackHigher 135 are already superseded by
  `Core/ChangeOfVariables/{Diffeo,DiffeoHigher,Lp}`.
- ChartFlatteningGeometry 292 and ChartVolDiffeo 462 (shear and chart maps) → D0D and E2.
- BoundaryC2Representative 218 and H1DomainEN 302 (EN-model plumbing) → E2, partly obsolete.

**Sobolev/Embeddings (5,186 lines)**
- Cone averaging:
  - ConeAveragingEmbedding 848, Lp 800 and Holder 648 (all intrinsic; they use D5 and D6) → D2A–D2C.
  - H1LinftyOneDim 223 → D2B.
  - LipschitzRepresentativeLipschitzDomain 114 → D2D.
- C¹-domain results:
  - GeneralSobolevEmbeddingC1Domain 580 (`general_sobolev_{sub,super}critical`) and
    MorreyEstimateC1Domain 469 (`morrey_estimate_W1p`).
  - SobolevEmbeddingC0C1Domain 208, LipschitzRepresentativeC1Domain 150, LipschitzW1inftyC1Domain 239
    and LogLogSobolevC1Domain 136 (a counterexample on a specific ball).
  - SobolevEmbeddingEuclideanBall 361.
  - All of these → E1, restated for Lipschitz boundaries, which is a weaker hypothesis.

**Sobolev/Compactness (1,433 lines)**
- RellichKondrachovLipschitzDomain 569, Lp 384, All 85: `compactEmbeddingW1pLp_of_hasLipschitzBoundary`
  for all `1 ≤ p ≤ ∞`; `exists_band_cover`, `exists_strip_bound` → D1C, D2D.
- HkCompactLowerOrderGeneral 61 → D2D.
- RellichKondrachovC1Domain 65, C1DomainLp 105, C1DomainSubcritical 164 → E1, as corollaries.

**Sobolev/Approximation (1,033 lines)**
- SmoothApproximationUpToBoundaryWkp 806 (`global_approx_smooth_up_to_boundary`, stated for C¹;
  the proof uses only `HasLipschitzBoundary`) → D2F.
- SmoothApproximationC1Domain 102, H1BarDenseC1Domain 74 and SmoothApproximationEball 51 → D2F, E1.

**Sobolev/Extension (1,633 lines, plus 3,124 lines of helpers)**
- SobolevExtensionC1Domain 760 (`C1Domain.exists_extension_operator`) and
  HkExtensionOperatorSmoothDomain 873 (`exists_extension_operator_Hk`) → E2.
- Helpers: SobolevExtensionBall 1,779, ReflectionExtensionElem 379, ExtensionGluing 103 and
  HalfSpaceHigherReflection 863.

**Sobolev/Poincare**: PoincareWirtingerC1Domain 132 → E1.

**Sobolev/Traces (4,677 lines)**
- 12 files on `EN m` with C¹ boundaries: TraceOperatorEN, TraceOperatorLpC1Domain (`trace_theorem`),
  TraceZeroW0LpC1Domain (`trace_zero_iff`), TracePairingVolumeEN, TraceInequality(Divergence),
  TraceIntegrationByPartsLp, TraceGreenFormulaEN, NormalDerivativeTraceEN, TracePoincareDivergence,
  TraceOperatorH1Full and FlatTraceDomainsEN.
- TraceZeroPoincareLipschitzDomain 104.
- All → wave T.

**Sobolev/TimeDependent**: HkTimeTraceBetterSpaces 576 (`HasSmoothBoundary`) → after E2.

**Sobolev/Fractional (31 files, 10,823 lines with `HasLipschitzBoundary`)**
- These are Fractional groups T11–T16.
- FractionalRellichMollification and LipschitzShift (851 lines) use D7.
- FractionalHolder, SourceLq/Linfty and NearPartBallRoom use D5.
- They are covered by Fractional waves L1–L2, which consume D0–D2.

**Outside Sobolev, in PDEResLib/Toolkit**
- `Calculus/DivergenceTheorem`: 8 files, about 3.6k lines (the divergence theorem and Green
  identities on `HasC1Boundary`).
- `Calculus/Domains`: BallBoundaryND 473, BallEN 321. (C1BoundaryGeometry, PDEDomains,
  UnitBallEN2 and DomainGeometry, the `ℝ³` layer using `HasPDEDomain`, were deleted on
  2026-11-26.)
- `ClassicalPDE`:
  - Elliptic/Laplace: 7 files, 3,391 lines (Green's identities, representation formula, Dirichlet
    principle).
  - Robin, Neumann and Mixed: 8 files, 2,357 lines.
  - Parabolic (DirichletDrift, DynamicBoundary, RobinHeat): 3 files, 1,159 lines.
  - Integration/SphereSurfaceMeasure (`HasPDEDomain`): deleted on 2026-11-26.
- `Geometry/ConvexLipschitz` 297: `hasLipschitzBoundary_of_convex`, `hasLipschitzBoundary_box` → D0C.

**Research folders**
- EllipticRegularity, Galerkin, FluidEquations, KineticTheory, HyperbolicEquations and
  ConvexIntegration: **no** use of any D1–D9. They import only regularity-free modules
  (BoundedDomainElementsLp, WkpUAffineInvariance, CompactSupportInW0, 1-D traces).

**Problems and the top-level `Toolkit/`**
- `Problems/` (statements; they import the `PDE/` copy): about 200 files use `HasC1Boundary`, 218 use
  `HasSmoothBoundary`/`HasCkBoundary` and 16 use `HasLipschitzBoundary`.
- Top-level `Toolkit/`: 2 files, both copies.
- None of these are Core consumers, but the bridges in §2.3 must cover their notions.

---

## 2. Proposed Core definitions

### 2.1 The definition (checked in Lean with `lake env lean --stdin`; it compiles)

```lean
namespace PDEResLib
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The projection `x ↦ x - ℓ x • v` onto `ker ℓ` along `v` (`ℓ v = 1`). -/
noncomputable def kerProjAlong (ℓ : E →L[ℝ] ℝ) {v : E} (hv : ℓ v = 1) :
    E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
  (ContinuousLinearMap.id ℝ E - ℓ.smulRight v).codRestrict _ (fun x => by simp [hv])

/-- Near `x₀`, `Ω` is the region above the graph of `g ∈ R` over the hyperplane `ker ℓ`, along
the transversal direction `v`: it contains the strict supergraph and lies in the closed one. -/
def IsLocalSupergraph (R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop) (Ω : Set E) (x₀ : E) : Prop :=
  ∃ (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v = 1) (g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ) (U : Set E),
    Continuous g ∧ R _ g ∧ IsOpen U ∧ x₀ ∈ U ∧
    {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x} ⊆ Ω ∧
    Ω ∩ U ⊆ {x | g (kerProjAlong ℓ hv x) ≤ ℓ x}

def HasGraphBoundary (R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop) (Ω : Set E) : Prop :=
  ∀ x₀ ∈ frontier Ω, IsLocalSupergraph R Ω x₀

def HasLipschitzBoundary (Ω : Set E) : Prop :=
  HasGraphBoundary (fun _ g => ∃ L, LipschitzWith L g) Ω

def HasCkBoundary (k : ℕ∞) (Ω : Set E) : Prop :=
  HasGraphBoundary (fun _ g => ContDiff ℝ k g) Ω
```

The following were also checked and compile: `HasGraphBoundary.mono`, `HasCkBoundary.mono`, and
`hasGraphBoundary_univ`.

A check of an earlier variant (the equation form `Ω ∩ U = {g < ℓ}`) also proved
`HasGraphBoundary.isOpen`: the equation form forces openness. Smoothness is
`HasCkBoundary ⊤` with `⊤ : ℕ∞` (decision of 24 Nov 2026: `k : ℕ∞`, no analytic class, because a
graph function analytic on the whole hyperplane cannot describe even a ball).

Why these choices:
- **Sandwich, not equation.** "Strict supergraph ⊆ Ω ⊆ closed supergraph" on `U` is exactly the old
  chart condition. `mem_frontier` is automatic, and openness is not forced. For open `Ω` it is
  equivalent to `Ω ∩ U = {x ∈ U | g (π x) < ℓ x}`
  (`isLocalSupergraph_iff_inter_eq_of_isOpen`). This keeps the old non-open geometric lemmas
  (`exists_finite_ck_chart_cover`) without new hypotheses.
- **Open neighbourhood `U`, not a cylinder, in the definition.** It is the weakest form and the easiest
  to verify (convex sets, balls, images). The cylinder form is derived data (§2.2).
- **Normed `E`, oblique graph `(ℓ, v)`.**
  - This matches `MemWkp`, which lives on normed `E`.
  - Invariance under every `E ≃L[ℝ] E'` is immediate (pull back `ℓ` and `v`).
  - The classes "∃ L, LipschitzWith L" and `ContDiff ℝ k` do not depend on the choice of norm in
    finite dimension.
  - The inner-product statement is a theorem:
    `isLocalSupergraph_iff_orthogonal [InnerProductSpace ℝ E]`. One may take
    `ℓ = ⟪·, ν⟫`, `v = ν`, `‖ν‖ = 1`, so that `ker ℓ = (ℝ ∙ ν)ᗮ` and `π` is
    `(ℝ ∙ ν)ᗮ.orthogonalProjectionOnto` (the current Mathlib name).
  - Proof of that theorem: put `x = y + t v` with `y ⊥ v`. Then `ℓ x = ℓ y + t`, so `g(πx) < ℓ x` is
    equivalent to `t > g̃(y)` with `g̃(y) := g(y − ℓ(y) v) − ℓ(y)`. `g̃` is Lipschitz, resp. `Cᵏ`,
    because it is `g` composed with a continuous affine map plus a linear form. Finally rescale `v` to
    `ν = v/‖v‖`.
  - The orthogonal version therefore works in the **same** direction `v`, with the hyperplane `v^⊥`.
- **Generic `R`.** One API (openness criterion, local frontier = graph, cylinders, atlas, `mono`,
  invariance) serves Lipschitz, Cᵏ and later Cᵏ,α. It is also proved once.
- **"Above the graph", `v` pointing into `Ω`.** Cones then open along `+v`, and interior shifts are
  `x ↦ x + s v`. The old files use "below"; the bridge flips the sign.

Basic API (D0A), all as theorems:
- `HasGraphBoundary.mono`;
- `HasCkBoundary.hasLipschitzBoundary` (`1 ≤ k`; cut-off of `g`, as in old `LipschitzBoundaryOfC1`);
- `frontier_inter_eq` (`frontier Ω ∩ U` is the graph);
- `isOpen_iff_inter_eq`;
- `image_continuousLinearEquiv` and `image_affineEquiv`;
- `measure_frontier_eq_zero` for any additive Haar `μ` (D0D);
- `hasLipschitzBoundary_of_convex`, `hasLipschitzBoundary_ball`, `hasCkBoundary_ball`,
  half-spaces and boxes (D0C).

### 2.2 Charts and the uniform version (data, not a second predicate)

```lean
/-- A cylinder chart centred at a frontier point (the norm is that of `E`). -/
structure GraphChart (R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop) (Ω : Set E) where
  center : E
  ℓ : E →L[ℝ] ℝ
  v : E
  hv : ℓ v = 1
  g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ
  continuous_g : Continuous g
  mem_R : R _ g
  r : ℝ
  h : ℝ
  r_pos : 0 < r
  h_pos : 0 < h
  graph_center : g (kerProjAlong ℓ hv center) = ℓ center
  supergraph_subset : {x ∈ cyl | g (π x) < ℓ x} ⊆ Ω     -- cyl = {‖π (x - center)‖ < r ∧ |ℓ x - g (π x)| < h}
  subset_supergraph : Ω ∩ cyl ⊆ {x | g (π x) ≤ ℓ x}

structure LipschitzChart (Ω : Set E) extends GraphChart (fun _ g => True) Ω where
  L : ℝ≥0
  lipschitz : LipschitzWith L g

/-- A finite Lipschitz atlas with uniform constants: every frontier point lies in the
half-size cylinder of some chart; one compact interior piece covers the rest of `closure Ω`. -/
structure LipschitzAtlas (Ω : Set E) where
  ι : Type
  [fintype : Fintype ι]
  chart : ι → LipschitzChart Ω
  L : ℝ≥0
  r h : ℝ
  lip_le : ∀ i, (chart i).L ≤ L
  r_eq : ∀ i, (chart i).r = r      -- uniform sizes
  h_eq : ∀ i, (chart i).h = h
  frontier_subset : frontier Ω ⊆ ⋃ i, (chart i).cylinder (r / 2) (h / 2)
  interior : Set E                 -- compact, ⊆ Ω, with closure Ω ⊆ interior ∪ ⋃ cylinders
  …
```

Theorems:
- `HasGraphBoundary.exists_chart` (`∀ x₀ ∈ frontier Ω, ∃ c, c.center = x₀`): shrink `U` to a
  cylinder of radius `r` and height `h` with `r(1 + L) + h < dist(x₀, Uᶜ)`, about 120 lines.
- `HasLipschitzBoundary.nonempty_atlas (hb : IsBounded Ω) : Nonempty (LipschitzAtlas Ω)`:
  the frontier is compact; take a finite subcover, the minimum of the radii and the maximum of the
  constants.
- The analogous `CkAtlas`, with the bounds `‖D^j g‖ ≤ M`, `j ≤ k`, uniform for finite `k`; this is
  needed by E2.

### 2.3 Old ⇒ new (and the converse)

**Theorem A.** On `EN m`, for every `Ω`:
- `GeneralizedDivergenceStandalone.HasLipschitzBoundary Ω ↔ PDEResLib.HasLipschitzBoundary Ω`;
- likewise D2 `HasCkBoundary k ↔ HasCkBoundary k` (hence `HasC1Boundary`, `HasSmoothBoundary`).

`EN m` is a finite-dimensional inner-product space (`WithLp.instProdInnerProductSpace`, checked), so
no transport is needed.

*Old ⇒ new.* Let `c` be an old chart at `x₀`.
1. Write `T z = A z + b` with `A` a linear isometry, and set `w = A eₙ` and `v := −w`, `ℓ := ⟪·, v⟫`.
2. `φ : ker ℓ → EM m`, `y ↦ horiz (A⁻¹ y)`, is a linear isometry onto `EM m`, because
   `vert (A⁻¹ y) = −⟪y, v⟫ = 0`.
3. For `x = T z`: `vert z = ⟪x − b, w⟫` and `horiz z = φ(πx) − z_b`, where `z_b = horiz (A⁻¹ b)`.
   The old conditions `vert z < g(horiz z)`, resp. `>`, become `ℓ x > g̃(πx)`, resp. `<`, with
   `g̃(y) = ⟪b, v⟫ − g(φ y − z_b)`.
4. `g̃` is `L`-Lipschitz, resp. `Cᵏ` (it is `g` composed with an affine isometry).
5. Take `U = T '' cylinder` (open, contains `x₀`). `mem_inside` gives "strict supergraph ⊆ Ω", and
   `mem_outside` gives "`Ω ∩ U ⊆` closed supergraph". The constants `L`, `r` and `ht` are unchanged.

*New ⇒ old.*
1. Take a linear isometry `A` of `EN m` with `A eₙ = −ν`, using the inner-product form with
   `‖ν‖ = 1`. A Householder reflection works; old charts allow reflections.
2. Set `b` so that `x₀ = T z₀` with `horiz z₀ = 0`.
3. A cylinder of radius `r` and height `ht` lies in `B(x₀, r + Lr + ht) ⊆ U` for small `r` and `ht`.
4. `mem_frontier` follows from `frontier_inter_eq`.

So the converse holds: the two notions are **equivalent** on `EN m`.

**Corollaries.**
- `PDEDomain.HasC1Boundary s ↔ HasCkBoundary 1 s` on `EuclideanSpace ℝ (Fin 3)` (via
  `E_to_EN2`, a linear isometry). Moot since 2026-11-26: `PDEDomain` and its bridge
  `Domains/Legacy/PDEDomain.lean` are deleted.
- `HasC2Boundary` (`PDE/` only) is D2 with `k = 2`.
- Problems statements are covered through D1–D3.

D5 and D7 are *outputs*: old D7 (sup-norm balls) implies the Euclidean statement, because a
Euclidean ball of radius `ρ` lies inside the sup ball. D6 is a function property, replaced by the
Core translation estimate. These need no bridge, only counterpart theorems (§2.4).

Where the bridge file lives is open: Core must not import the old layer. See Q5.

### 2.4 Derived geometry (theorems; no new predicates)

Write `B(c, ρ)` for the `E`-norm ball. All statements are for bounded `Ω` with
`HasLipschitzBoundary Ω` (and `IsOpen Ω` where `Ω : Set E`).

```lean
-- cone condition with a finite cover and a Lebesgue number (old D5 outputs, both files)
theorem HasLipschitzBoundary.exists_cone_cover (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → Set E) (w : ι → E) (Λ r₀ δ : ℝ),
      0 < r₀ ∧ 0 < δ ∧ 0 ≤ Λ ∧ (∀ i, IsOpen (R i)) ∧ (∀ i, ‖w i‖ ≤ 1) ∧
      closure Ω ⊆ ⋃ i, R i ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < δ → ∃ i, x ∈ R i ∧ y ∈ R i) ∧
      ∀ i, ∀ ρ ∈ Ioo 0 r₀, ∀ x ∈ Ω ∩ R i, ∀ h ∈ closedBall ((Λ * ρ) • w i) ρ,
        ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω
-- shift paths: [x, x+Λρw], [x+Λρw, y+Λρw], [y+Λρw, y] ⊆ Ω for ‖x − y‖ ≤ ρ  (old PathsShift)
theorem HasLipschitzBoundary.exists_shift_cover …
-- short polygonal paths of length ≤ Λ‖x − y‖ (old ChartPaths)
theorem HasLipschitzBoundary.exists_path_cover …
-- uniform interior shift (old D7 output); ψ is piecewise a translation x ↦ x + Λρ w_i
theorem HasLipschitzBoundary.exists_interior_shift … :
    ∃ R ρ₀ : ℝ, 0 ≤ R ∧ 0 < ρ₀ ∧ ∀ ρ ∈ Ioc 0 ρ₀, ∃ ψ : E → E, Measurable ψ ∧
      ∀ x ∈ Ω, closedBall (ψ x) ρ ⊆ Ω ∧ ‖ψ x - x‖ ≤ R * ρ
-- boundary layer {x ∈ Ω | infDist x (frontier Ω) < δ} covered by chart bands (old exists_band_cover)
theorem HasLipschitzBoundary.exists_band_cover …
-- finite smooth partition of unity subordinate to an atlas and an open W ⊇ closure Ω
theorem LipschitzAtlas.exists_smooth_partition (A : LipschitzAtlas Ω) (hW : IsOpen W)
    (hΩW : closure Ω ⊆ W) : ∃ ψ : Option A.ι → E → ℝ, (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
      (∀ i, HasCompactSupport (ψ i)) ∧ (∀ i x, 0 ≤ ψ i x) ∧ (∀ x ∈ closure Ω, ∑ i, ψ i x = 1) ∧
      tsupport (ψ none) ⊆ Ω ∧ ∀ i, tsupport (ψ (some i)) ⊆ (A.chart i).cylinder ∩ W
-- local flattening: shear and reflection across the graph
def LipschitzChart.shear (c) : E ≃ₜ E      -- x ↦ x − (g (π x) − ℓ c.center) • v
theorem LipschitzChart.shear_image : shear '' (Ω ∩ cyl) = {ℓ > ℓ center} ∩ flatCyl
theorem LipschitzChart.measurePreserving_shear (μ) [μ.IsAddHaarMeasure] : MeasurePreserving shear μ μ
theorem LipschitzChart.lipschitzWith_shear / _symm   -- bi-Lipschitz, constants in L, ‖v‖, ‖ℓ‖
def LipschitzChart.reflect (c) : E → E     -- x ↦ x + 2 (g (π x) − ℓ x) • v
theorem LipschitzChart.dist_le_dist_reflect -- |x − R y| ≤ (4 + 2L′)|x − y|, x below, y above (DNPV 5.2)
```

The bi-Lipschitz flattening is stated geometrically and measure-theoretically only. Sobolev functions
are pulled back through it only in C¹/Cᵏ charts (E2), where Core `Calculus/ChangeOfVariables/Diffeo*` applies.

---

## 3. Dependency analysis

| need | status | where / plan |
|---|---|---|
| orthogonal projection, `ℝ ∙ ν`, `ᗮ` | Mathlib ✓ | `Submodule.orthogonalProjectionOnto` (`orthogonalProjection` is deprecated) |
| McShane extension (Lipschitz on a ball → global) | Mathlib ✓ | `LipschitzOnWith.extend_real` |
| C¹ ⇒ locally Lipschitz | Mathlib ✓ | `ContDiff.lipschitzWith_of_hasCompactSupport` (old cut-off proof) |
| Lebesgue number, compact frontier | Mathlib ✓ | `lebesgue_number_lemma_of_metric` |
| smooth Urysohn, partition of unity | Core ✓ and Mathlib ✓ | Core `exists_contDiff_eqOn_one_tsupport_subset` (MeyersSerrin); Mathlib `SmoothPartitionOfUnity.exists_isSubordinate` |
| `E ≃L ker ℓ × ℝ`, Haar = c·(product), Fubini, shear by a measurable `g` preserves Haar | **missing** (~250) | D0D: via Core `exists_map_continuousLinearEquiv_eq_smul` and translation invariance in `t` for each fixed `y` (Tonelli). Mathlib `measurePreserving_prod_add` covers only group shears |
| graph of a continuous `g` is Haar-null | **missing** (~60) | D0D, from the Fubini step |
| C¹/Cᵏ change of variables for `W^{k,p}` | Core ✓ (written) | `Calculus/ChangeOfVariables/{Diffeo,DiffeoHigher,Lp}`: `MemWkp.comp_contDiffOn`, `comp_of_leftInvOn` |
| bi-Lipschitz change of variables for `W^{1,p}` | **DONE 25 Nov 2026** (`Calculus/ChangeOfVariables/{BiLipschitz,Lipschitz,LipschitzSpace}.lean`) | Rademacher is in Mathlib (`LipschitzWith.ae_differentiableAt`, `Analysis/Calculus/Rademacher.lean`). Missing: Lusin (N) for Lipschitz maps (~150 via `LipschitzOnWith.hausdorffMeasure_image_le` + `hausdorffMeasure_pi_real` through a linear equivalence) and the a.e.-differentiable change of variables (Mathlib's `lintegral_image_eq_lintegral_abs_det_fderiv_mul` needs a derivative at **every** point). Total ~0.8–1.2k; only for W^{1,p} extension or traces on *Lipschitz* domains (new scope) |
| translation / segment estimate `MemWkp.eLpNorm_sub_comp_add_le` (`A + [0,1]h ⊆ Ω`) | **placeholder** (`Core/TranslationEstimate.lean`, "docstring placeholder") | Fractional plan foundation, ~350; replaces old D6 and SegmentTranslationEstimate{H1,W1p} (970). **Blocks D2** |
| first-order Leibniz `HasWeakFDeriv.contDiff_smul` | Core ✓ | localisation `ψ_i u` |
| `MemWkp.weakFDeriv_memWkp` (derivatives of `W^{k+1}` lie in `W^k`) | **missing** (~200) | Fractional plan; needed for `H^k ⋐ H^{k−1}` (D2D) |
| chain rule (Lipschitz `G ∘ u`) | being written (`Core/Calculus/ChainRule.lean`, draft) | not needed for D0–D2; traces need it |
| interior approximation, Meyers–Serrin, totally-bounded criterion, Rellich on `W₀` | Core ✓ | `Calculus/Approximation/{Interior,MeyersSerrin}`, `Compactness/{TotallyBounded,Zero}` |
| surface measure, area formula for graphs | Mathlib `μH` ✓; area formula **missing in Core** | old `Calculus/GraphHausdorffMeasure` (4,377, C¹ graphs, `EN m`). Wave T, separate note |

**Rellich route (recommended).** Port Rellich on Lipschitz domains along the
"uniform interior shift + translation estimate" route, which mirrors Core `Compactness/Convex`:
1. Localise with the partition: `u = Σ ψ_i u`.
2. On each chart piece compare `ψ_i u` with its inward translate along `w_i`; the segments lie in
   `Ω` by the cone cover. Then apply `totallyBounded_setOf_contDiffOn` after mollification.

This avoids strips, Fubini and traces on the critical path. The strip/band estimates (headlines)
are still ported, as their own file D2E, off the critical path.

---

## 4. Wave plan (≤ 6 agents per wave, disjoint new files)

Old-line figures are the files each agent replaces. Paths are relative to `Sobolev/`.

### Wave D0: definitions and chart machinery (Mathlib + Core only; 4 agents)

| agent | new files | replaces (old lines) |
|---|---|---|
| D0A | `Domains/Graph/Defs.lean`, `Domains/Graph/Basic.lean`: §2.1 defs, `mono`, openness criterion, local frontier = graph, linear/affine invariance, orthogonal form, `HasCkBoundary.hasLipschitzBoundary` | LipschitzBoundary 93, SmoothBoundary 66, LipschitzBoundaryOfC1 116, chart API of GeneralizedDivergenceCharts ~250, PDEDomains defs ~60 (≈ 590) |
| D0B | `Domains/Atlas/Chart.lean`, `Domains/Atlas/Basic.lean`, `Domains/Atlas/PartitionOfUnity.lean`: `GraphChart`, `LipschitzChart`, `exists_chart`, `LipschitzAtlas`, `CkAtlas`, `nonempty_atlas`, smooth partition | chart-cover halves of the cone/path files ~200, SmoothChartPartition 82, `exists_partition_of_unity` in GeneralizedDivergenceLocal ~300, `exists_finite_ck_chart_cover` ~150 (≈ 730) |
| D0C | `Domains/Examples/Convex.lean`, `Domains/Examples/Basic.lean`: convex sets, balls (Lipschitz and C^∞), half-spaces, boxes | ConvexLipschitz 297, hasC1Boundary_ball parts of C1BoundaryGeometry/BallEN/BallBoundaryND ~500 (≈ 800) |
| D0D | `Domains/Graph/GraphCoordinates.lean`, `Domains/Graph/Flatten.lean`: `E ≃L ker ℓ × ℝ`, Haar factorisation and Fubini, null graphs, shear and reflection (measure preserving, bi-Lipschitz, DNPV 5.2 bound) | shear part of ChartVolDiffeo ~200, ChartFlatteningGeometry 292, Reflection geometry ~180, ENCoordinates 277 (obsolete) (≈ 950) |

D0A goes first, or the others start from its stub with signatures pasted in the briefs. D0B, D0C and
D0D only need the definitions.

### Wave D1: Lipschitz geometry (after D0B; 3 agents, plus foundations in parallel)

| agent | new files | replaces |
|---|---|---|
| D1A | **DONE 24 Nov 2026** as `Domains/Cone/LipschitzCone.lean` (+ `Fractional/Cone/LipschitzDomain.lean`): `HasLipschitzBoundary.hasConeCondition`, local cone, cone cover, closure cover, Lebesgue number | LipschitzChartCones 285, ConesClosure 170 (455) |
| D1B | **DONE 24 Nov 2026** as `Domains/Cone/LipschitzPaths.lean`: local paths, path cover, shift paths, `HasLipschitzBoundary.exists_shift_cover` (no new predicate); consumer `Fractional/Embeddings/LipschitzEmbedding.lean` (`W^{1,p} ⊂ W^{σ,p}`) done | LipschitzChartPaths 313, PathsShift 319 (632) |
| D1C | interior shift **DONE** via cone (`HasConeCondition.hasUniformInteriorShift`, `Fractional/Cone/Compactness.lean`); remaining: `Domains/BoundaryLayer/Cover.lean`: `exists_local_band`, `exists_band_cover` | geometric parts of FractionalRellichLipschitzShift ~200 and RellichKondrachovLipschitzDomain ~300 (≈ 500) |
| F1, F2 (if the Fractional waves have not done them) | `Calculus/TranslationEstimate.lean`; `MemWkpDeriv` additions (`weakFDeriv_memWkp`) | SegmentTranslationEstimateH1/W1p 970; implicit plumbing |

### Wave D2: analysis on Lipschitz domains (after D1, F1, F2; 6 agents)

| agent | new files | replaces |
|---|---|---|
| D2A | `Embeddings/ConeAveraging/Basic.lean`: shifted-ball averages, bounds (a)–(d), basis-free (cone hypothesis inline, `E`-norm balls) | ConeAveragingEmbeddingLp bounds part ~600 + ConeAveragingEmbedding aux ~200 (≈ 800) |
| D2B | `Embeddings/ConeAveraging/Lq.lean`: dyadic summation, `‖g‖_{L^q(A)} ≤ C(‖g‖_{Lᵖ} + G)`; `p = 2` as a corollary; 1-D `L^∞` | rest of ConeAveragingEmbeddingLp ~200, ConeAveragingEmbedding main ~650, H1LinftyOneDim 223 (≈ 1,070) |
| D2C | `Embeddings/ConeAveraging/Holder.lean` (ball-translation hypothesis, θ > 0) | ConeAveragingEmbeddingHolder 648 |
| D2D | `Compactness/Lipschitz.lean`: `W^{1,p}(Ω) ⋐ Lᵖ(Ω)` for `1 ≤ p < ∞` (shift route), `p = ∞` (uniformly locally Lipschitz representatives + Core Arzelà–Ascoli), `W^{k,p} ⋐ W^{k−1,p}` | RellichKondrachovLipschitzDomain 569, Lp 384, All 85, LipschitzRepresentativeLipschitzDomain 114, HkCompactLowerOrderGeneral 61 (1,213) |
| D2E | `Domains/BoundaryLayer/Estimate.lean`: band and strip estimates in `Lᵖ` (`p = 2` merged), and the global layer bound `∫_{dist(·,∂Ω)<δ} ‖u‖ᵖ ≤ C δ ‖u‖ᵖ_{W^{1,p}}` | LipschitzBandEstimate 382 + Lp 288, LipschitzBoundaryStrip 493 + Lp 353 (1,516, merged) |
| D2F | `Calculus/Approximation/SegmentCondition.lean`: test functions on `E` are dense in `W^{k,p}(Ω)`, `p < ∞`, for open `Ω` with `HasSegmentCondition Ω` (`Domains/Cone/Segment.lean`, done 2026-11-24; no boundedness; Adams–Fournier 3.22). Lipschitz and `C^k` versions are one-line corollaries. The uniform-convergence remark stays for bounded `Ω` | SmoothApproximationUpToBoundaryWkp 806, SmoothApproximationC1Domain 102, H1BarDenseC1Domain 74 (982) |

Fractional L1 needs D1A, D1B, D1C, D2A–D2D and D2F (density for L1F). L1F's fractional extension
also needs D0D (reflection) and D0B (partition). L2 needs D2D.

### Later waves (not needed by Fractional L1–L2)

- **E1. C¹ results restated for Lipschitz boundaries** (after Fractional L1A/L1B, 3–4 agents).
  - Ports: GeneralSobolevEmbeddingC1Domain 580, Morrey 469, C0C1Domain 208, LipschitzRep(C1) 150,
    W1∞ 239, LogLog 136 (prove that its domain is Lipschitz), PoincareWirtingerC1 132,
    RK C1/Lp/Subcritical 334, SobolevEmbeddingEuclideanBall 361.
  - Old ≈ 2.6k; mostly corollaries of the Lipschitz versions, so new ≈ 1.2–2.0k.
- **E2. Extension operators** (5–6 agents). They build on Core `Calculus/ChangeOfVariables/Diffeo*`,
  `CkAtlas` and D0D.
  - W^{1,p} extension for C¹ domains: SobolevExtensionC1Domain 760, SobolevExtensionBall 1,779,
    ReflectionExtensionElem 379, ExtensionGluing 103.
  - W^{k,2} extension for C^k/C^∞ domains: HkExtensionOperatorSmoothDomain 873,
    HalfSpaceHigherReflection 863.
  - BoundaryC2Representative 218.
  - Old ≈ 5.0k; new 4.5–8.0k.
  - Stein's extension for *Lipschitz* domains is new scope (Q6).
- **T. Divergence theorem, surface measure and traces.** This needs a separate design note.
  - Basis-free area formula for C¹ graphs, then the divergence theorem on `HasCkBoundary 1`, then
    traces (`trace_theorem`, `trace_zero_iff`, trace Poincaré).
  - Old: GraphHausdorffMeasure 4,377 + DivergenceTheorem 4,226 + Traces about 5.5k.
  - The ClassicalPDE consumers (about 10k lines on `EN m`) stay on the old layer until then; they
    reach Core through Theorem A.
  - Lipschitz-boundary traces additionally need the bi-Lipschitz/area-formula foundations of §3.

---

## 5. Estimates (port ratio 0.9–1.6; 20–60 min per agent, slower where a foundation is missing)

| wave | old lines (effective, after merges) | new lines | agents | agent time | wall clock |
|---|---|---|---|---|---|
| D0 | ≈ 3.1k (about half is new content: openness, oblique/orthogonal, Fubini) | 2.0–3.5k | 4 | 45–75 min each (new foundations) | ≈ 1.25 h |
| D1 | ≈ 1.6k | 1.4–2.5k | 3 (+F1, F2) | 25–50 min | ≈ 0.75 h |
| D2 | ≈ 6.4k raw, ≈ 4.6k after the `p=2` merges | 4.1–7.4k | 6 | 35–60 min | ≈ 1 h |
| **D0–D2** | **≈ 9.3k effective** | **7.5–13.4k** | **13** | **≈ 7.5–13.5 agent-hours** | **≈ 3–4 h** with builds |
| E1 / E2 / T | 2.6k / 5.0k / ≈ 14k | 1.2–2.0k / 4.5–8.0k / separate note | 4 / 6 / — | | |

- The D0–D2 core matches Fractional §4's figure: 7.1k old lines, excluding D0's new foundations.
- Calibration (memory): bottom-up port estimates have run 1.5–1.9× low. Expect D0–D2 near the
  top of the range, about 12–14k new lines.
- Line counts exclude the bridge file (Q5), which is ~250–400 lines for Theorem A and corollaries.

---

## 6. Risks

1. **Statements that could become stronger.**
   - Requiring openness: avoided by the sandwich form.
   - Requiring an inner product: avoided by the normed `E`.
   - Requiring boundedness: only where the old statement had it.
   - The old Lipschitz chart demands a *global* `LipschitzWith`. The new one does too, which is
     equivalent by McShane, so it is not stronger.
   - Old `HasCkBoundary` allows `k = ω` (analytic), but its chart function is global, so that case
     is degenerate (no ball satisfies it) and unused. New `k : ℕ∞` (decided 24 Nov 2026); the old
     `ω` case still maps to the new `⊤` through `HasCkBoundary.mono`, so nothing is lost.
2. **Sup-norm leakage (`Fin d → ℝ`, `toPi m ''`).**
   - Old cone apertures and interior shifts use sup-norm cubes `‖h + Λρw‖∞ ≤ ρ`. Several proofs carry
     `√(m+1)` factors (`hsq`), and the strip constants `3/h + 1 + (m+1)` and `(m+1)^{q−1} Σᵢ ‖∂ᵢu‖`
     are basis-dependent.
   - The new statements use `E`-norm balls and `‖Du‖`. Existential statements are unaffected
     (rescale `ρ ↦ √d ρ`).
   - Headline lemmas with explicit constants get new, coordinate-free constants. Record this in the
     ledger's `note` column as "constants rescaled, not comparable".
   - The old `toPi m '' Ω` statements map to statements on `Ω ⊆ EN m` (an inner-product space)
     through the Core `WkpU`↔`MemWkp` bridge. That bridge is outside this note.
3. **The Lipschitz constant is not intrinsic.** It depends on the direction and the norm. Atlas
   constants are relative to `E`'s norm, so never state results with a specific `L` in the
   hypothesis.
4. **Old defects to fix, not copy.**
   - Non-open sets satisfy D1–D3; the redundant `mem_frontier` field.
   - `exists_eLpNorm_top_le_enorm_of_hasLipschitzBoundary_one_dim (hm : m = 0)`: restate it with
     `finrank ℝ E = 1`.
   - `PDEDomain.HasC1Boundary` exists only in dimension 3 (deleted 2026-11-26).
   - The duplicate `HasC2Boundary` in `PDE/`.
   - The two old Rellich proofs (strip and shift) duplicate each other.
5. **Missing foundations.**
   - The translation estimate is still a placeholder and blocks D2.
   - Haar/product Fubini for `ker ℓ × ℝ` is missing and on D0D's path.
   - Lusin (N) and an a.e. change of variables are missing, but needed only later.
   - If D0D stalls, D1 can still proceed: cones and paths need no measure theory.
6. **Measurability of selectors.** The interior shift `ψ` must be measurable. Build it piecewise
   from the finite cover by measurable sets (`R i \ ⋃_{j<i} R j`), as the old `exists_measurable_selector`.
7. **Unbounded domains.** Half-spaces and exterior domains satisfy `HasLipschitzBoundary` but have no
   finite atlas. Uniform constants for unbounded domains (Stein's "minimally smooth") are a different
   notion; it is not defined here (Q4).
8. **Name coexistence.** `PDEResLib.HasLipschitzBoundary` and
   `GeneralizedDivergenceStandalone.HasLipschitzBoundary` coexist until the old layer retires.
   Never `open` both namespaces in a bridge file.

---

## 7. Questions for the user (with recommendations)

1. **Ambient space.**
   - Normed `E` with an oblique graph `(ℓ, v)`, as proposed: weakest structure, invariant under all
     linear equivalences, consistent with `MemWkp`. The orthogonal `(ℝ ∙ ν)ᗮ` form is then a theorem.
   - Alternatively the inner-product `E` with the orthogonal graph, as in the brief.
   - `EuclideanSpace` only is ruled out by the basis-free rule.
   - **Recommend normed `E`.**
2. **Name and openness.**
   - (a) `HasLipschitzBoundary (Ω : Set E)` in sandwich form, with Lipschitz domain meaning
     `Ω : Opens E` together with it, as proposed. It is the exact counterpart of the old notion and
     keeps the old non-open lemmas.
   - (b) `IsLipschitzDomain Ω`, which includes openness (the brief's name). It adds a hypothesis to
     `exists_finite_ck_chart_cover`.
   - Not both: that would be two definitions of one object. **Recommend (a).**
3. **Measurable instead of open `Ω`?** The geometry needs a topological boundary. For Sobolev on
   non-open sets use `interior`. **Recommend no.**
4. **Bounded or uniform in the definition?** **Recommend no.** Boundedness stays a hypothesis, and
   the uniform version is the data `LipschitzAtlas` with an existence theorem. A predicate for
   unbounded uniformly Lipschitz domains is deferred until a consumer needs it.
5. **Where do the old ⇒ new bridges live?** Core must not import the old layer, and tonight nothing
   may be written outside `Core/`. Options:
   - (a) `Core/Domains/Legacy/OldBoundary.lean`, excluded from Core's `All` and deleted when the old
     layer retires;
   - (b) a `Sobolev/Bridges/` folder outside Core, once permitted.
   - **Recommend (b), with (a) as a stop-gap.**
6. **Extra scope.** Stein's `W^{k,p}` extension and traces for *Lipschitz* (not only C¹) domains
   need ~1k of bi-Lipschitz foundations (§3). **Recommend deferring** until after E2/T.
7. **Connectedness in "domain".** The old layer never required it; Poincaré–Wirtinger adds
   `IsConnected`. **Recommend not including it.**
8. **Sign convention.** Is "Ω above the graph, `v` pointing inward" acceptable? The old layer uses
   "below"; the bridge flips the sign. **Recommend "above".**

## 8. Segment condition (added 24 Nov 2026)

`Domains/Cone/Segment.lean`: `HasSegmentCondition Ω` (Adams–Fournier §4.11, basis-free, `Ω` not assumed
open). Proved: every graph boundary satisfies it (so Lipschitz and `C^k` do), convex sets with
nonempty interior, clopen sets, invariance under continuous affine equivalences. It is independent
of the cone condition (outward cusp / slit disk). It is the hypothesis for density up to the
boundary (D2F, now `Calculus/Approximation/SegmentCondition.lean`, no boundedness).

## 9. Deletion (approved and DONE 24 Nov 2026)

`Poincare/Compactness/Extension.lean` (Poincaré under an extension hypothesis) is to be deleted once
D2D gives Poincaré for `p = ∞` on bounded Lipschitz domains; `p < ∞` already follows from
`HasLipschitzBoundary.hasConeCondition` and `Compactness/Cone/Poincare.lean`.

Done: D2D (`Compactness/Lipschitz/{Rellich,RellichLq,LowerOrder,Poincare}.lean`, `Embeddings/Representatives/LipschitzDomain.lean`) covers both of its statements for bounded Lipschitz domains, all `1 ≤ p ≤ ∞`; the file is deleted.

## 10. Boundary layer (DONE 25 Nov 2026)

D1C band cover and D2E band/strip estimates are done, placed as geometry in
`Domains/BoundaryLayer/Cover.lean` and Sobolev estimates in `Traces/BoundaryLayer.lean` (keeping
`Domains/` free of Sobolev spaces). The layer is `Ω ∩ thickening δ (frontier Ω)`; the old
`infDist` form follows from `setOf_infDist_frontier_lt_subset`. Global bound
`HasLipschitzBoundary.exists_lintegral_layer_le` holds for every δ.

