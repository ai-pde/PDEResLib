# Traces in Core: design note (25 Nov 2026)

Status: **for review**; no trace code is written before approval. Step (c) of the approved plan.
Scope: theme T of `COVERAGE-A-2026-11-25` (70 rows, ≈ 5.7k old lines), plus the parts of the old
divergence theorem (`Toolkit/Calculus/DivergenceTheorem`, 4.2k) and area formula
(`Toolkit/Calculus/GraphHausdorffMeasure`, 4.4k) that the trace rows depend on.

**Top-level recommendation.**
- Surface measure: Mathlib's Euclidean Hausdorff measure, `σ = μHE[finrank ℝ E - 1].restrict (frontier Ω)`.
  This adds no new measure and works on a normed `E`.
- On a Lipschitz chart, σ is comparable to the pushforward of Haar measure on `ker ℓ`, with constants
  `(1 + L‖v‖)^d` and `‖π‖^{-d}`. Both bounds come from Mathlib's Lipschitz bounds for Hausdorff
  measure. **No area formula is needed for this.**
- Hence the trace operator, `W₀^{1,p} = ker trace`, trace Poincaré and Poincaré with zero trace on
  `S ⊆ ∂Ω` can all be proved on **bounded Lipschitz** domains (weaker than the old C¹), for
  `1 ≤ p < ∞`, any Banach `F`, and any dimension `n ≥ 1`. They need **no normal, no area formula,
  no Rademacher and no divergence theorem** (waves T0–T2, about 2.2–3.4k lines bottom-up).
- Only the rows with the **unit outward normal** need the area formula and the exact divergence
  identity: the identity with traces, the normal-derivative trace, the explicit constants and the
  volume form. They form a separate wave T3 on C¹ domains in an inner-product `E` (2.2–3.4k).
  Its area formula is proved by local linearisation from Mathlib's `LinearMap.normDet`, not by porting
  the old 4.4k-line Riemann-sum proof.

---

## 1. Inventory

### 1.1 Old `Sobolev/Traces/` (23 files, 6.9k lines) → new wave

| old files (lines) | content | new |
|---|---|---|
| FlatTraceDomainsEN 215, TraceInequalityCylinder 149, TraceInequalityCylinderEN 203 | flat cylinder/half-ball, flat trace, cylinder inequality without compact support | T0b. The cylinder is Core's `graphCylinder` (g constant); no new domain definitions |
| TraceInequality 580, TraceInequalityLp 685 | L²/Lᵖ trace inequality on half-space and in a C¹ chart; `p = 1` by √-smoothing | T0b: one chart inequality for **Lipschitz** graphs, all `p ≥ 1`; `p = 1` needs no smoothing |
| HalfLineTraceInequality 191 | half-line inequalities | covered (`Fractional/Extension/Slices.lean`) |
| TraceInequalityDivergence 387 | `∫_{∂Ω}|u|^p ≤ C ∫_Ω(|Du|^p+|u|^p)` via a transversal field, explicit `C = pA + D` | existence form: T1a; explicit form: T3d |
| TraceInequalityBall 252 | trace on spheres, radial derivative | T3d (identity with the field `x`) |
| TraceOperatorEN 460, TraceOperatorH1Full 79, TraceOperatorLpC1Domain 375 | H¹ trace on `H1Bar`, on all H¹; Evans 5.5 Thm 1 for `1 ≤ p < ∞` | T1a (all of `W^{1,p}`; `H1Bar` is superseded by Core density) |
| TraceZeroW0LpC1Domain 428 | Evans 5.5 Thm 2 `u ∈ W₀ ↔ Tu = 0` | T0c + T2a |
| NormalDerivativeTraceEN 135 | `Tr = 0` on H¹₀; `∂_ν w` for `w ∈ H²`, zero on H²₀ | first part T1a; normal derivative T3d |
| TracePoincareDivergence 255 | trace Poincaré and Dirichlet Poincaré, explicit `2R/n`, `4R²/n²` | existence forms and the Dirichlet constant: T2b; explicit trace constant: T3d |
| TraceZeroPoincareLipschitzDomain 104, TraceZeroPoincareLp 173 | Poincaré with zero trace on `S ⊆ ∂Ω`, σ(S) > 0 (old: `p = 2`, T a hypothesis) | T2b (all `1 ≤ p < ∞`, Core's trace) |
| TraceIntegrationByPartsLp 443, TraceGreenFormulaEN 304, TracePairingVolumeEN 627 | integration by parts with traces, weighted boundary pairing, unit transversal field on C² domains, volume form | T3c/T3d |
| ZeroTraceContinuousRep1D, ZeroTraceGradientH2, TracePoincareCompactEmbedding, ZeroTraceSpaces | 1-D, H²₀, abstract Poincaré | already covered or corollary (audit) |

The old layer has **no** fractional trace `W^{1,p}(Ω) → W^{1−1/p,p}(∂Ω)`. Its only `H^{1/2}` trace
is the half-space one, already in Core (`homogeneousSobolevENorm_trace_sq_le`).

Old dependencies: `μHE[m]` on `EN m`; the divergence theorem `GeneralizedDivergence` (C¹ cylinder
charts, outward normal `IsOutwardNormal`); the C¹-graph area formula `RnGraphHausdorffMeasure`.
The old trace inequality goes through a transversal field and the divergence theorem. The old
`trace_zero_iff` step A uses integration by parts with traces.

### 1.2 Consumers outside the old `Traces/` folder

| consumer | uses | unblocked by |
|---|---|---|
| `ClassicalPDE/Elliptic/RobinWeakSolutionEN` (387) | `L2Boundary`, `traceC1`, `traceOp`, `norm_traceOp_le`, `tracePoincare`, `inner_traceC1` | T1a + T2b |
| `ClassicalPDE/Elliptic/RobinInteriorRegularityEN` | `traceC1` (zero when `tsupport ⊆ Ω`) | T1a |
| `ClassicalPDE/Elliptic/RobinClassicalND` (185) | `TraceDivergence.exists_trace_const` (C¹ Lᵖ trace inequality) | T1a (corollary) |
| row 5151 `Elliptic.RobinND.IsWeakSolution.volume_form` (defined inside TracePairingVolumeEN) | volume form of the boundary pairing | T3d |
| `Sobolev/Approximation/H1BarDenseC1Domain` (74) | `traceOpFull` | superseded (Core density + T1a) |
| `Sobolev/Compactness/RellichKondrachovLipschitzDomain` | H¹ norm plumbing only | covered (Core D2D) |
| `Sobolev/Domains/LipschitzBandEstimate` (theme M1) | flat-cylinder coordinate helpers | T0b's cylinder Fubini (used by the M1 port) |
| `PoincareWirtingerLinfty`, `SmoothMultiplierH2`, `H2CompactH1Ehrling`, `RellichKondrachov`, `GelfandTriple`, `HarmonicExtension/Slices`, `EllipticRegularity/Tests/CV2010_GPT` (2) | covered rows only | nothing to do |
| old divergence-theorem users (ClassicalPDE Laplace ×3, `NeumannWeakForm`, `Calculus/Domains` ×6) | `GeneralizedDivergence`, not traces | T3c, only if ClassicalPDE migrates (not Core scope) |

The research folders (Galerkin, Fluid, Kinetic, Hyperbolic, ConvexIntegration) use no trace result.

### 1.3 What Core and Mathlib already give

- **Core.**
  - `HasLipschitzBoundary`, `HasCkBoundary k` (oblique graphs over `ker ℓ` along `v`) and
    `GraphChart`/`LipschitzChart`/`LipschitzAtlas`/`CkAtlas` with existence on bounded sets.
  - `GraphAtlas.exists_smooth_partition`.
  - `kerProdEquivAlong`, Fubini in graph coordinates, `measurePreserving_shearAlong` (any
    measurable `g`), `addHaar_graph_eq_zero`, `reflectAlong`.
  - The orthogonal form of graphs (`Domains/Graph/Orthogonal.lean`).
  - Density of `𝓓(E)|_Ω` up to the boundary, also uniformly on `closure Ω`
    (`Calculus/Approximation/SegmentCondition.lean`, Lipschitz, no boundedness).
  - `HasLipschitzBoundary.exists_shift_cover`, `MemWkp.memWkpZero_of_ae_eq_zero` (compact support
    inside Ω ⇒ W₀), `MemWkp.weakFDeriv_memWkp`.
  - Rellich and abstract Poincaré on bounded Lipschitz domains for all `p`
    (`Compactness/Lipschitz/`, `exists_eLpNorm_le_of_isClosed_of_compact`).
  - Half-line inequalities (`Slices.lean`).
- **Mathlib.** All names below were checked with `#check`.
  - Hausdorff measure: `μH[d]` and `μHE[d]` on any (e)metric space.
  - Lipschitz and antilipschitz bounds: `LipschitzOnWith.hausdorffMeasure_image_le`,
    `AntilipschitzWith.le_hausdorffMeasure_image`, `Isometry.hausdorffMeasure_image`.
  - `isAddHaarMeasure_hausdorffMeasure` (`μH[finrank]` is Haar on any finite-dimensional normed
    space) and `InnerProductSpace.euclideanHausdorffMeasure_eq_volume`.
  - The **linear** area formula `LinearMap.euclideanHausdorffMeasure_image` via
    `LinearMap.normDet` (inner-product spaces).
  - The C¹ change of variables and its partition lemma (`MeasureTheory/Function/Jacobian.lean`),
    Rademacher (`LipschitzWith.ae_differentiableAt`), and `LinearMap.extendOfNorm`.
- **Missing in Mathlib:** a nonlinear area formula, and the divergence theorem except on boxes
  (`integral_divergence_of_hasFDerivAt_off_countable…`).

---

## 2. Decisions

### D1. Boundary measure — recommend (a′)

| option | content | cost | verdict |
|---|---|---|---|
| (a) `μHE[n−1]` on an inner-product `E` | true surface area; matches old `μHE[m]` | area formula needed even for the trace bound (old route) | too costly as a prerequisite |
| **(a′) `μHE[n−1]` on a normed `E`** | the same Mathlib measure for the metric of `E`; on inner-product `E` it is (a) | chart comparison from Mathlib's Lipschitz bounds, ~0.4k | **recommended** |
| (b) Σ of chart pushforwards `J dν`, glued with a partition of unity | needs chart independence, which is the area formula in disguise; atlas-dependent until then | ≥ (a) | no |
| (c) no global σ, chart-wise traces | Robin/Neumann consumers need one `L²(∂Ω)` | cheap now, debt later | no |

```lean
/-- The surface measure on `∂Ω`: `(n-1)`-dimensional Euclidean Hausdorff measure on the frontier. -/
noncomputable abbrev boundaryMeasure (Ω : Set E) : Measure E :=
  (μHE[finrank ℝ E - 1] : Measure E).restrict (frontier Ω)
```

- It is a measure on `E`, like the old `μHE[m].restrict (frontier Ω)`, so the codomain is
  `Lp F p (boundaryMeasure Ω)`. On `EN m` the definitions agree after rewriting `finrank`, so the
  bridge is trivial.
- For `n = 1`, `μHE[0]` is counting measure (`hausdorffMeasure_zero_singleton`), so the old `0 < m`
  hypothesis is dropped.
- For a non-Euclidean norm, σ is that norm's Hausdorff measure. The trace results only use σ up to
  constants, so they hold as stated. Identities with a unit normal (T3) assume `[InnerProductSpace ℝ E]`.

**Key lemma (T0a).** Let `c` be a Lipschitz chart with constant `L` and graph map
`Φ y = y + g y • v` on `ker ℓ`. Let `ν = μHE[n−1]` on `ker ℓ`, which is a Haar measure.
- Then `‖π‖^{-d} Φ_*ν ≤ σ ≤ (1 + L‖v‖)^d Φ_*ν` on the cylinder.
- Proof: `Φ` is `(1 + L‖v‖)`-Lipschitz and `π ∘ Φ = id`, with `π` `‖π‖`-Lipschitz.
- Consequences:
  - `σ(∂Ω) < ∞` for bounded Lipschitz Ω;
  - `σ(∂Ω ∩ U) > 0` for open `U` meeting `∂Ω`;
  - continuous functions are in `Lᵖ(σ)`.

### D2. Trace operator — recommend a characterising predicate plus a total definition

```lean
/-- `T` is a trace: it restricts (restrictions of) test functions on `E` to `∂Ω`. -/
def IsTrace (μ) (Ω : Opens E) (p) (T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (boundaryMeasure Ω)) : Prop :=
  ∀ (φ : 𝓓((⊤ : Opens E), F)) (u : WkpSpace μ Ω p 1 F),
    (u : E → F) =ᵐ[μ.restrict Ω] φ → (T u : E → F) =ᵐ[boundaryMeasure Ω] φ

noncomputable def trace (μ Ω p F) : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (boundaryMeasure Ω) :=
  if h : ∃ T, IsTrace μ Ω p T then h.choose else 0
```

Theorems, for an additive Haar `μ`, `1 ≤ p < ∞` and Banach `F`:
- `isTrace_trace`: holds when `Ω` is bounded with `HasLipschitzBoundary`. The construction is
  `LinearMap.extendOfNorm` from the dense test functions.
- `IsTrace.unique`: by density under `HasSegmentCondition`.
- `trace_eq_of_continuousOn` (**restriction property**): if `u = v` a.e. with `v` continuous on
  `closure Ω`, then `trace u = v` σ-a.e. This uses Core's uniform approximants.
- `trace_eq_zero_of_memWkpZero`.
- For `p = 2`: `inner_trace_trace` (`= ∫_{∂Ω} ⟪u, v⟫ dσ` for continuous representatives).

Why this shape:
- There is one definition and no proof arguments, the same pattern as `fderiv`.
- Every old statement that takes "any `T` with `IsTraceRestriction`" becomes a statement about any
  `T` with `IsTrace`, which is a weaker hypothesis, or about `trace`.
- Rejected alternative: a `def` with `(hb) (hΩ) (hp)` arguments, which threads proofs through every
  consumer.

Higher order: `trace ∘ inclusion` on `W^{k,p}`, `k ≥ 1`.

### D3. Domain class — recommend bounded Lipschitz for T0–T2, C¹ for T3

- **T0–T2 need nothing extra for Lipschitz.**
  - The chart inequality integrates along the transversal `v` from `Φ y`. It uses only
    `{Φ y + t v : 0 < t < h} ⊆ Ω` and Fubini/shear for measurable `g`. No derivative of `g` is used.
  - The measure comparison is D1.
  - The Gauss–Green *inequality* below uses difference quotients. On a chart, `Ω Δ (Ω + t w)` lies in
    a band `|ℓx − g(πx)| ≤ C t`.
  - The old C¹ statements are corollaries via `HasCkBoundary.hasLipschitzBoundary`.
- **T3 (unit normal).** It stays on C¹ (Cᵏ), as in the old layer. Lipschitz there would need:
  - the area formula on Rademacher points (≈ +0.15k);
  - an a.e. normal;
  - the divergence identity for Lipschitz graphs (approximation of `g`, ≈ +0.5–0.9k).
  - Deferred (Q3).

### D4. W₀ = ker(trace), Gauss–Green, Poincaré variants — scope and route

- **Gauss–Green inequality (T1b), no normal.** For bounded Lipschitz Ω, there is `C` such that
  `‖∫_Ω Dψ(x) w dμ‖ ≤ C ‖w‖ ∫_{∂Ω} ‖ψ‖ dσ` for every `ψ` C¹ near `closure Ω` with compact support.
  - The divergence form `|∫_Ω div F| ≤ C ∫_{∂Ω} ‖F‖ dσ` uses the basis-free `div F = trace (DF)`.
  - With zero boundary values this gives `∫_Ω div F = 0`.
  - Proof: partition of unity; on a chart, a difference quotient in `w` plus the band estimate in
    graph coordinates; continuity of ψ.
- **`W₀^{1,p} = ker trace` (T2a), bounded Lipschitz, `1 ≤ p < ∞`.**
  - (⇒) From `trace_eq_zero_of_memWkpZero`.
  - (⇐) Step A: if `Tu = 0`, the zero extension `ũ` is in `W^{1,p}(E)`. Take test approximants
    `u_k`; then `|∫_Ω D(φ u_k) w| ≤ C ∫_{∂Ω}|φ u_k| dσ → 0`. This is the T1b inequality, not
    integration by parts with traces.
  - (⇐) Step B (T0c, general): if `Ω` has the segment condition and `f`'s zero extension is in
    `W^{k,p}(E)`, then `f ∈ W₀^{k,p}(Ω)`. Proof: cutoff, partition of unity, inward translation along
    the segment directions, and `memWkpZero_of_ae_eq_zero`.
- **Trace Poincaré (T2b), all `1 ≤ p < ∞`, bounded Lipschitz, no connectedness.**
  - Statement: `‖u‖_{Lᵖ(Ω)} ≤ C (‖trace u‖_{Lᵖ(σ)} + ‖Du‖_{Lᵖ(Ω)})`.
  - Proof: T1b applied to `F = |u|^p (x − x₀)` (`div (x − x₀) = n`), then density.
  - The old Dirichlet constant `4R²/n²` (C¹(Ω̄), `u = 0` on ∂Ω) follows from the same identity
    with a zero boundary term.
- **Poincaré with zero trace on `S ⊆ ∂Ω` (T2b).**
  - Hypotheses: bounded, connected, Lipschitz, `S` measurable with σ(S) > 0, `1 ≤ p < ∞`.
  - Proof: Core's abstract compactness Poincaré on the closed set `{u | trace u = 0 σ-a.e. on S}`.
    Constants are excluded by the restriction property and σ(S) > 0.
  - Also stated for any `T` with `IsTrace`.
- **In T3 only (normal needed):**
  - the divergence identity `∫_Ω div F dvol = ∫_{∂Ω} ⟪F, ν⟫ dσ` (C¹ bounded, inner-product `E`);
  - integration by parts with traces (old `TraceIntegrationByPartsLp`);
  - Green's formula with traces and the weighted pairing (`TraceGreenFormulaEN`);
  - the normal-derivative trace `∂_ν w := (trace (D w))(·)(ν ·)`. It is the trace of the
    `E →L[ℝ] F`-valued `Dw ∈ W^{1,p}`, so it is basis-free, and it vanishes on `W₀^{2,p}` via
    `weakFDeriv_memWkp`;
  - explicit trace constants (`2R/n`, transversal field `pA + D`, sphere);
  - the unit transversal field on C² domains and the volume form (row 5151).
  - Route: area formula for C¹ graphs by **local linearisation**. Use Mathlib's
    `exists_partition_approximatesLinearOn_of_hasFDerivWithinAt` with `normDet` and the
    Lipschitz/antilipschitz Hausdorff bounds, giving `μHE[d](Φ B) = ∫_B normDet(DΦ) dν`. Then the
    chart divergence identity uses the shear (already Haar-preserving in Core) and FTC in `v`.
    The old 4.4k + 4.2k lines are not ported.

### D5. Fractional trace — recommend out of scope now

The old layer has none beyond the half-space Ḣ^{1/2}, which Core has. A Lipschitz-domain trace into
`W^{1−1/p,p}(∂Ω, σ)` needs a Gagliardo seminorm over `(∂Ω, σ)` with exponent `n−1+sp`. Core's
`fracDiffENorm` hard-codes `finrank E`, so it would need generalising. Estimate: 1.5–2.5k, plus about
1–2k for the right inverse. σ as a measure on `E` (D1) is compatible with this later.

### D6. Placement and naming

| file | content | wave |
|---|---|---|
| `Core/Domains/Boundary/Measure.lean` | `boundaryMeasure`, chart comparison, finiteness, positivity, `Lᵖ(σ)` of continuous functions | T0a |
| `Core/Domains/Boundary/GaussGreenBound.lean` | the inequality of D4 (directional and divergence forms) | T1b |
| `Core/Domains/Boundary/AreaFormula.lean` | C¹ (and Lipschitz) graphs over `ker ℓ`, inner-product `E` | T3a |
| `Core/Domains/Boundary/Normal.lean` | `outwardNormal Ω` on C¹ domains (chart-independent, continuous) | T3b |
| `Core/Domains/Boundary/Divergence.lean` | the divergence identity on bounded C¹ domains | T3c |
| `Core/Approximation/SegmentConditionZero.lean` | zero extension in `W^{k,p}(E)` ⇒ `W₀^{k,p}` | T0c |
| `Core/Traces/ChartInequality.lean` | 1-D inequality on `[0,h]` (no compact support) and chart inequality in graph coordinates | T0b |
| `Core/Traces/Operator.lean` | `IsTrace`, `trace`, restriction property, uniqueness, bounds, `p = 2` API | T1a |
| `Core/Traces/Kernel.lean` | `WkpZero = ker trace` | T2a |
| `Core/Traces/Poincare.lean` | trace Poincaré, the Dirichlet constant, zero trace on `S` | T2b |
| `Core/Traces/Normal.lean` | integration by parts with traces, pairings, `∂_ν`, explicit constants, volume form | T3d |

Naming and definition rules:
- One definition per notion: `boundaryMeasure`, `IsTrace`/`trace`, `outwardNormal`.
- No `L2Boundary`, `TraceBound`, `H1Bar`, `traceC1` or flat-cylinder definitions. Use
  `Lp F 2 (boundaryMeasure Ω)`, `graphCylinder`, and restriction lemmas instead.
- Declarations are descriptive and contain no person names (`norm_setIntegral_fderiv_le_boundary`,
  `setIntegral_divergence_eq`, `WkpZero_eq_ker_trace`). "Gauss–Green" appears only in docstrings and
  file names.

---

## 3. Waves, sizes, order

Bottom-up new lines, then calibrated ×1.5–1.9. At most 8 agents at once; disjoint files.

| wave | items | depends on | bottom-up | calibrated | unblocks |
|---|---|---|---|---|---|
| T0 (3 agents, parallel) | T0a measure 350–500; T0b chart inequality 300–450; T0c segment-condition W₀ 200–350 | Core, Mathlib | 0.85–1.3k | 1.3–2.5k | M1 band port (T0b) |
| T1 (2 agents) | T1a trace operator 400–600 (T0a, T0b); T1b Gauss–Green inequality 350–550 (T0a) | T0 | 0.75–1.15k | 1.1–2.2k | RobinInteriorRegularityEN, RobinClassicalND, H1BarDense |
| T2 (2 agents) | T2a `W₀ = ker` 200–350; T2b Poincaré variants and H¹ API 350–550 | T1, T0c | 0.55–0.9k | 0.8–1.7k | RobinWeakSolutionEN; all T rows except the normal ones |
| **T0–T2** | | | **2.15–3.35k** | **3.2–6.4k** | |
| T3a, T3b (2 agents; may run alongside T0/T1) | area formula 700–1100; normal 250–400 | Core Domains, Mathlib | 0.95–1.5k | 1.4–2.9k | |
| T3c (1–2 agents) | divergence identity 500–800 | T3a, T3b, T0a | 0.5–0.8k | 0.75–1.5k | old divergence-theorem users, if migrated |
| T3d (2 agents) | normal-dependent trace rows 700–1100 | T3c, T1a, T2a | 0.7–1.1k | 1.05–2.1k | row 5151 (volume form) |
| **T3** | | | **2.15–3.4k** | **3.2–6.5k** | |
| **Total** | | | **4.3–6.75k** | **6.4–12.9k** | |

- The audit's 3.5–5k → 5–8k for theme T excluded the area-formula and divergence foundations (old
  8.6k lines). Here they are the T3a–c rows.
- Wall clock: T0 ≈ 1 h, T1 ≈ 1 h, T2 ≈ 0.75 h. T3a/b run alongside; T3c and T3d ≈ 1 h each.
  Total ≈ 4–5 h with builds.
- Hypotheses versus the old statements (never stronger):
  - C¹ → Lipschitz (T0–T2);
  - `0 < m` dropped;
  - `IsTraceRestriction T` → `IsTrace T` (weaker), or Core's `trace`;
  - zero-trace Poincaré: `p = 2` → `1 ≤ p < ∞`;
  - `ℝ` → Banach `F`;
  - `EN m` → normed `E` (inner-product `E` in T3);
  - `H1Bar` → all of `W^{1,2}`.

## 4. Risks

- `finrank (ker ℓ) = finrank E − 1` and the `ℝ`/`ℕ` casts of `d` in `μH[d]` instances are
  bookkeeping, about 50 lines in T0a.
- The Gauss–Green inequality's band estimate needs the Fubini/shear lemmas of `GraphCoordinates`
  for *measurable* `g`. They exist.
- T3a is new mathematics in Lean, not a port. If local linearisation stalls, the fallback is porting
  the old `RnGraphHausdorffMeasure` through an isometry `E ≃ EN m` (≈ 2.5k).

## 5. Questions for the user

1. **Boundary measure.**
   - (a′) `μHE[finrank E − 1].restrict (frontier Ω)` on normed `E`, as an `abbrev boundaryMeasure`
     (recommended);
   - (a) the same, but require `InnerProductSpace` everywhere;
   - (b) chart-glued pushforward;
   - (c) chart-wise only.
   - Sub-question: an `abbrev`, or write the Mathlib term in every statement? **Recommend the abbrev.**
2. **Domain class for T0–T2.** Bounded Lipschitz (recommended; costs nothing extra), or bounded C¹
   as in Evans and the old layer.
3. **T3 scope.**
   - (a) Do T3 right after T2, with the C¹ area formula by local linearisation (recommended:
     coverage needs these rows, and a public library needs the divergence theorem).
   - (b) Defer T3 until ClassicalPDE migrates.
   - (c) Also do Lipschitz in T3 (≈ +0.7–1k).
4. **Trace definition style.** `IsTrace` predicate plus a total `trace` defined by choice
   (recommended), or a `def` with hypothesis arguments.
5. **Fractional trace** `W^{1,p} → W^{1−1/p,p}(∂Ω)`: out of scope now (recommended; the old layer
   had none), or schedule after T3 with a generalised Gagliardo seminorm.
6. **Placement.** Geometric files in `Core/Domains/Boundary/` and Sobolev traces in `Core/Traces/`
   (recommended), or everything in `Core/Traces/`.
7. **Explicit constants.** Port the old explicit-constant forms as T3d corollaries (recommended;
   cheap once the identity exists), or mark them superseded by the existence forms.
   - Exception: the Dirichlet `4R²/n²` constant is in T2b either way.

---

## Decisions (user, 25 Nov 2026)

Recommendations approved: (1) boundary measure = Mathlib's Hausdorff measure `μH[dim E − 1]`
restricted to the frontier, behind one abbrev; (2) T0–T2 on bounded **Lipschitz** domains; (3) T3
(normal-dependent results) right after T2, on C¹ domains in an inner-product `E`; (4) `IsTrace`
predicate + total `trace` by choice; (5) fractional trace out of the current waves; (6) placement
`Core/Domains/Boundary/` + `Core/Traces/`; (7) the old explicit constants ported as T3 corollaries.

**Wanted later (user):** the fractional trace `W^{1,p}(Ω) → W^{1−1/p,p}(∂Ω)`, after T3.

## Progress

- T0 done 25 Nov 2026: `Domains/Boundary/Measure.lean` (`boundaryMeasure Ω := μHE[dim E − 1]|∂Ω`,
  two-sided chart comparison with explicit constants, finiteness/positivity, continuous ⇒ Lᵖ),
  `Traces/ChartInequality.lean` (1-D inequality, reusable graph-region Fubini for cylinders and bands,
  explicit chart inequality for C¹ functions), `Calculus/Approximation/SegmentConditionZero.lean` (segment
  condition: zero extension in W^{k,p}(E) ⇒ W₀^{k,p}(Ω), any k, unbounded Ω allowed).
  Normalisation: `μHE` (Euclidean-normalised Hausdorff measure, as in this note's code and the old
  layer), a positive constant multiple of `μH`.
- T1 done 25 Nov 2026: `Traces/Operator.lean` (trace inequality on bounded Lipschitz Ω for C¹ functions,
  `IsTrace`, `trace`, `isTrace_trace`, uniqueness under the segment condition, restriction property for
  representatives continuous on `closure Ω`, traces vanish on W₀ for any open Ω, p = 2 inner-product
  formula), `Domains/Boundary/GaussGreenBound.lean` (Gauss–Green inequality for every C¹ ψ on any bounded
  Lipschitz set, divergence and operator-norm forms, difference-quotient form for Lipschitz ψ).
  Note for T2b: |u|ᵖ is not C¹ (p = 1, non-smooth norms) — use the difference-quotient form or smoothing.
- T2 done 25 Nov 2026: `Traces/Kernel.lean` (W₀^{1,p} = ker trace on bounded Lipschitz Ω, Banach F;
  zero-trace integration by parts; zero extension), `Traces/Poincare.lean` (Dirichlet constant 4R²/n² —
  for W₀ on ANY bounded open Ω, no normal needed; trace Poincaré by compactness, finite-dimensional F,
  Ω need not be connected; zero trace on a part Γ of positive σ-measure, 1 ≤ p < ∞, preconnected Ω).
  T0–T2 complete. Remaining: T3 (normal-dependent: rows 5070, explicit trace constant 5163/5164, …).
- T3a, T3b done 25 Nov 2026: `Domains/Boundary/AreaFormula.lean` (general area formula for injective-derivative
  maps between inner-product spaces; graph area formula needing only differentiability within a measurable set;
  closed-form oblique Jacobian ‖Dg∘π − ℓ‖/‖ℓ‖, = √(1+‖Dg‖²) for orthogonal charts; boundary measure in a chart),
  `Domains/Boundary/Normal.lean` (`IsOutwardNormal` + `outwardNormal` by choice; uniqueness; chart formula;
  continuity and measurability on Cᵏ boundaries, k ≥ 1). Sard part (needed only for a Lipschitz T3) deferred.
  Kept in Core (no upstreaming to Mathlib, per the 21 Nov decision).
- T3c done 25 Nov 2026: `Domains/Boundary/Divergence.lean` (volume = ‖ℓ‖⁻¹ · μHE[n−1] ⊗ dt in graph
  coordinates; divergence theorem on bounded C¹ domains, F-valued and vector-field forms, Ω need not be open;
  integration by parts incl. bilinear form; Green's first and second identities), `Domains/Boundary/TangentCone.lean`
  (tangent cone of a C¹ boundary = ν⊥; the old `IsOutwardNormalAt` characterises `outwardNormal`).
- T3d done 25 Nov 2026 (6 files, 1,752 lines): integration by parts and Green's formula with traces (Hölder pairs,
  bilinear forms), volume form, normal-derivative trace `normalDerivTrace` (zero on W₀^{2,p}), explicit constants
  (2R/n, 4R²/n², transversal pA + D, sphere n/r + 1), divergence theorem on balls, `tr(D∇u) = Δu`, transversal and
  unit transversal fields. **All trace waves T0–T3 complete.** Wanted later: fractional trace W^{1−1/p,p}(∂Ω);
  optional: Sobolev/Banach form of the pA + D inequality.
