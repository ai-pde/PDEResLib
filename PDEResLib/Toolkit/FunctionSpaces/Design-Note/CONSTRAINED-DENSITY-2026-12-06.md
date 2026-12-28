# Constrained density and transfer of inequalities: design note (2026-12-06)

Status: design only. No Lean code has been written for this note. Audience: the PDEResLib
maintainer and the agents who will implement it.

## 0. Goal

PDE proofs repeatedly establish an inequality `Φ(f) ≤ Ψ(f)` for smooth, compactly supported or
Schwartz `f`, and then extend it to every `f` in the spaces that the norms of the inequality
define. Three situations need care:
- the inputs are constrained, for example `f ≥ 0` (a background, a density, a solution);
- several inputs are related, for example `g` and `⟨v⟩^ℓ g`;
- one side is only lower semicontinuous, for example collision energies (Fatou).

At present every paper folder re-proves its own instance of this; §5 lists 15 local copies.
This note proposes a reusable Toolkit layer with three parts:

1. an **abstract transfer theorem**, with a reparametrized multi-input form (§2.6);
2. **one explicit approximant**, the cut-off mollification `ρ_ε ⋆ (χ(·/R) f)`. It is smooth with
   compact support, preserves sign and support, and converges in every standard space that `f`
   lies in, so **one sequence serves all spaces at once** (§2.1–§2.5);
3. a **catalogue of continuous input maps** (§3). With it, users can assemble the continuity of
   the reparametrization from library lemmas.

## 1. Survey: what exists

### 1.1 Mathlib

| Fact | Name |
|---|---|
| C_c continuous dense in Lᵖ, with the approximant continuous | `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` (`MeasureTheory/Function/ContinuousMapDense.lean:135`) |
| C_c^∞ dense in Lᵖ (unconstrained) | `ContDiff.exist_eLpNorm_sub_le`, `MeasureTheory.Lp.dense_hasCompactSupport_contDiff` (`Analysis/Normed/Lp/SmoothApprox.lean:82, 97`) |
| Schwartz dense in Lᵖ | `SchwartzMap.denseRange_toLpCLM` (`Analysis/Distribution/SchwartzSpace/Basic.lean:1383`) |
| Lᵖ is an ordered space whose positive cone is closed | `instance : OrderClosedTopology (Lp E p μ)`, `Lp.coeFn_nonneg` (`MeasureTheory/Function/LpOrder.lean:48, 64`) |
| Convolution with a bump: continuity and a.e. convergence | `ContDiffBump.convolution_tendsto_right_of_continuous`, `ae_convolution_tendsto_right_of_locallyIntegrable` (`Analysis/Calculus/BumpFunction/Convolution.lean`) |
| Monotonicity of convolution | `convolution_mono_right_of_nonneg` (`Analysis/Convolution.lean:485`) |
| Closed property on a dense range | `DenseRange.induction_on{,₂,₃}` (`Topology/DenseEmbedding.lean:359`) |
| `{f ≤ g}` is closed for continuous `f`, `g` | `isClosed_le`, `closure_le_eq` (`Topology/Order/OrderClosed.lean:446, 484`) |
| Equality extends from a set to its closure | `Set.EqOn.of_subset_closure` (`Topology/Separation/Hausdorff.lean:527`), the naming model for §2.6 |
| Semicontinuity and closed sets | `LowerSemicontinuous.isClosed_preimage`, `lowerSemicontinuousOn_iff_isClosed_epigraph`, `UpperSemicontinuous.isClosed_preimage`, `LowerSemicontinuous.add` (`Topology/Semicontinuity/Basic.lean`) |
| "Eventually, then eventually" filter | `Filter.curry`, `eventually_curry_iff`, `Tendsto.curry` (`Order/Filter/Curry.lean`). There is **no** `IsCountablyGenerated` instance for `curry`, so the diagonal sequence of §2.6c is proved directly. |
| Hölder product on Lp | `MeasureTheory.Lp.holderL` (`MeasureTheory/Function/Holder.lean:125`) |

Mathlib has **no** sign-constrained density statement, and no abstract "inequality on a dense
subset transfers" lemma for semicontinuous sides.

### 1.2 PDEResLib Toolkit (canonical spaces)

| Fact | Name and place |
|---|---|
| Weighted Lᵖ mollification for comparable weights (Young's inequality, convergence) | `ContinuousWeight.eLpNorm_normed_convolution_le`, `tendsto_eLpNorm_normed_convolution_sub{,_of_isCompact}` (`Sobolev/Weighted/Density.lean:225, 311, 364`) |
| **Test functions are dense in `W^{k,p}(E, w)`**, unconstrained, by cut-off then mollification | `MemWeightedWkp.exists_testFunction_eLpNorm_sub_le`, `exists_testFunction_tendsto` (`Sobolev/Weighted/Density.lean:549, 609`); space level: `WeightedWkpSpace.denseRange_ofTestFunction`, `dense_setOf_testFunction`, `extendOfTestFunction` (`Weighted/TestFunction.lean:237–306`) |
| Cut-off convergence in `W^{k,p}_w` | `MemWeightedWkp.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub` (`Weighted/Multiplier.lean:154`) |
| Approximate identities, nonnegative kernels | `tendsto_eLpNorm_convolution_sub_of_nonneg`, `_of_support_subset` (`MeasureTheory/Convolution/ApproximateIdentity.lean:357, 385`); fractional analogue `tendsto_fracDiffENorm_convolution_sub_of_nonneg` (`Sobolev/Fractional/Calculus/DensityGeneral.lean:158`) |
| Smooth positive part | `posApprox`, `posApprox_nonneg`, `posApprox_le_posPart` (`Sobolev/Calculus/Truncation.lean:145–214`) |
| Schwartz dense in `H^{s,p}` (unconstrained), induction and extension | `BesselPotentialSpace.denseRange_ofSchwartz`, `induction_on_ofSchwartz`, `extendOfSchwartz` (`Sobolev/Bessel/Density.lean:136–203`); weighted `WeightedBesselPotentialSpace.denseRange_ofSchwartz` (used in AMSY) |
| Multiplication by `𝓕⁻q` bounded on `H^s`, constant `∫⟨ζ⟩^a‖q‖` | `BesselPotentialSpace.smulLeftFourierInv` (`Sobolev/Bessel/Products/Multiplication.lean:467`). This is the tool for cut-off bounds in `H^s` that are **uniform in R** (§2.4). |
| Fourier multipliers | `BesselPotentialSpace.mult`, `IsMultiplier` (`Bessel/Multipliers/Basic.lean:260`). This is the tool for mollification in `H^s` (`ρ̂(εξ)`). |
| Weighted Lᵖ intersections, Schwartz dense | `denseRange_weightedSchwartzToLp`, `denseRange_weightedSchwartzToIntersection` (`MeasureTheory/Lp/WeightedLpIntersection.lean:45, 127`) |
| Reality of distributions | `TemperedDistribution.IsReal` (`Sobolev/Basic/Distribution/TemperedReal.lean`), `BesselPotentialSpace.IsReal`, `realSubmodule` (`Bessel/Real.lean`) |

**Missing:** any sign-constrained density, i.e. no `Nonneg` or cone statement in Toolkit; a
positivity predicate for tempered distributions; a statement that **one** approximating
sequence converges in several spaces; an abstract semicontinuous transfer; a multiplication
isometry `Lᵖ(⟨v⟩^{pℓ} μ) → Lᵖ(μ)` on functions; and a phase-space slice map in Toolkit.

## 2. Proposed statements

Names follow Mathlib conventions. Statements are sketches: binders abbreviated, `E` a
finite-dimensional real normed space with an additive Haar measure `μ`, and `F = ℝ` wherever a
sign appears. They use the canonical types `WeightedWkpSpace μ w p k F`, `MemWeightedWkp`,
`WeightedBesselPotentialSpace E F m ℓ p`, `BesselPotentialSpace`, `Lp`, `𝓓(Ω, F)` and `𝓢(E, F)`.
**No new space types are introduced** (Core/ Sobolev decision).

### 2.1 The approximant (file `CutoffMollify.lean`)

```lean
/-- `ρ_ε ⋆ (χ(·/R) • f)`, with the fixed cut-off `χ` (= 1 on the unit ball, support in the
ball of radius 2) and the normed bump `ρ_ε` of radius `ε`. -/
noncomputable def cutoffMollify (μ : Measure E) (R ε : ℝ) (f : E → F) : E → F :=
  (bumpOfRadius E ε).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
    fun x => cutoffBump E (R⁻¹ • x) • f x

theorem contDiff_cutoffMollify (hf : LocallyIntegrable f μ) (hR : 0 < R) (hε : 0 < ε) :
    ContDiff ℝ ∞ (cutoffMollify μ R ε f)
theorem hasCompactSupport_cutoffMollify (hR : 0 < R) (hε : 0 < ε) :
    HasCompactSupport (cutoffMollify μ R ε f)
theorem cutoffMollify_nonneg {f : E → ℝ} (hf : 0 ≤ᵐ[μ] f) : 0 ≤ cutoffMollify μ R ε f
theorem tsupport_cutoffMollify_subset :
    tsupport (cutoffMollify μ R ε f) ⊆ Metric.cthickening ε (tsupport f ∩ closedBall 0 (2 * R))
theorem cutoffMollify_le_of_le {f g : E → ℝ} (h : f ≤ᵐ[μ] g) :          -- monotone
    cutoffMollify μ R ε f ≤ cutoffMollify μ R ε g
/-- Bundled forms: the test-function and Schwartz versions (`HasCompactSupport.toSchwartzMap`). -/
noncomputable def cutoffMollifyTestFunction (hf) (hR) (hε) : 𝓓((⊤ : Opens E), F)
noncomputable def cutoffMollifySchwartz (hf) (hR) (hε) : 𝓢(E, F)
```

Proof plan: this is exactly the construction inside `MemWeightedWkp.exists_testFunction_eLpNorm_sub_le`.
Extract it from there and reprove that theorem as a corollary, which also removes its inline
`let ψ`. Sign and monotonicity follow from `convolution_mono_right_of_nonneg` and
`(bumpOfRadius E ε).normed` being nonnegative.

**Convergence mode.** All convergence statements use the filter
`atTop.curry (𝓝[>] 0)`: first `R` large, then `ε` small. This is the order the proof needs,
since the cut-off makes the support compact before mollifying (implementation note of
`Weighted/Density.lean`).

### 2.2 (i) Lᵖ and weighted Lᵖ, `1 ≤ p < ∞` (file `LpCone.lean`)

```lean
theorem MemLp.tendsto_cutoffMollify [IsFiniteMeasureOnCompacts ν] (hf : MemLp f p ν)
    (hp : p ≠ ⊤) (hp1 : 1 ≤ p) :     -- ν any locally finite Borel measure on E
    Tendsto (fun q : ℝ × ℝ => eLpNorm (cutoffMollify μ q.1 q.2 f - f) p ν)
      (atTop.curry (𝓝[>] 0)) (𝓝 0)

theorem MemLp.exists_nonneg_testFunction_tendsto {f : E → ℝ} (hf : MemLp f p ν)
    (hf0 : 0 ≤ᵐ[ν] f) (hp : p ≠ ⊤) (hp1 : 1 ≤ p) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), ℝ), (∀ n, 0 ≤ ⇑(φ n)) ∧
      Tendsto (fun n => eLpNorm (⇑(φ n) - f) p ν) atTop (𝓝 0)

/-- Space level: the nonnegative cone of `Lᵖ(ν)` is the closure of the nonnegative test
functions. -/
theorem Lp.closure_nonneg_testFunction (hp : p ≠ ⊤) :
    closure ((fun φ : 𝓓((⊤ : Opens E), ℝ) => (φ : E → ℝ).toLp p ν) '' {φ | 0 ≤ ⇑φ}) =
      {u : Lp ℝ p ν | 0 ≤ u}
```

Proof plan. For a general `ν` (not translation-invariant), the route is:
1. Mathlib's `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` gives continuous `g` with compact
   support.
2. Replace `g` by `g⁺`. Since `f ≥ 0`, `|g⁺ − f| ≤ |g − f|` pointwise, a one-line lemma.
3. `cutoffMollify` applied to continuous `g⁺` with compact support converges uniformly, with
   support in a fixed compact set, hence in `Lᵖ(ν)`.

For `ν = w.measure μ` with a comparable weight, the direct route through
`tendsto_eLpNorm_normed_convolution_sub` also works. The `⊇` inclusion uses `OrderClosedTopology`.

### 2.3 (iii) Integer-order weighted Sobolev `W^{k,p}_w` (append to `Sobolev/Weighted/Density.lean`, or a new sibling `Sobolev/Weighted/Cone.lean`)

```lean
theorem MemWeightedWkp.tendsto_cutoffMollify (hf : MemWeightedWkp μ w p k f) (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {j : ℕ} (hj : j ≤ k) :
    Tendsto (fun q : ℝ × ℝ => eLpNorm (fun x => iteratedFDeriv ℝ j (cutoffMollify μ q.1 q.2 f) x
      - weakIteratedFDeriv μ ⊤ j f x) p (w.measure μ)) (atTop.curry (𝓝[>] 0)) (𝓝 0)

theorem MemWeightedWkp.exists_nonneg_testFunction_tendsto {f : E → ℝ}
    (hf : MemWeightedWkp μ w p k f) (hf0 : 0 ≤ᵐ[μ] f) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), ℝ), (∀ n, 0 ≤ ⇑(φ n)) ∧ ∀ j ≤ k,
      Tendsto (fun n => eLpNorm (fun x => iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ ⊤ j f x) p (w.measure μ)) atTop (𝓝 0)

theorem WeightedWkpSpace.closure_nonneg_testFunction (hp : p ≠ ⊤) :
    closure (ofTestFunction '' {φ : 𝓓((⊤ : Opens E), ℝ) | 0 ≤ ⇑φ}) =
      {u : WeightedWkpSpace μ w p k ℝ | 0 ≤ᵐ[w.measure μ] u}
```

Proof plan: reorganize the existing quantitative proof into the `curry` form. It already proves
"∀ δ, eventually in R, eventually in ε". Nonnegativity comes from §2.1.

### 2.4 (iv) Weighted Bessel `H^s_ℓ`, `s ≥ 0`, `p = 2` (new file `Sobolev/Bessel/Weighted/Density.lean`; positivity predicate next to `TemperedReal.lean`)

```lean
/-- Positivity of a tempered distribution: `u φ ≥ 0` for every real nonnegative Schwartz `φ`. -/
def TemperedDistribution.IsNonneg (u : 𝓢'(E, ℂ)) : Prop :=
  ∀ φ : 𝓢(E, ℝ), 0 ≤ ⇑φ → 0 ≤ (u (SchwartzMap.ofReal φ)).re ∧ (u (SchwartzMap.ofReal φ)).im = 0
theorem TemperedDistribution.isClosed_setOf_isNonneg : IsClosed {u : 𝓢'(E, ℂ) | u.IsNonneg}
theorem WeightedBesselPotentialSpace.isNonneg_iff_ae (hs : 0 ≤ s) (u) :      -- s ≥ 0: function
    u.toDistribution.IsNonneg ↔ 0 ≤ᵐ[volume] (re ∘ representative) ∧ im = 0 a.e.

theorem WeightedBesselPotentialSpace.tendsto_cutoffMollify (hs : 0 ≤ s) (u : H^s_ℓ) :
    Tendsto (fun q : ℝ × ℝ => ‖ofCutoffMollify q.1 q.2 u - u‖) (atTop.curry (𝓝[>] 0)) (𝓝 0)
theorem WeightedBesselPotentialSpace.closure_nonneg_schwartz (hs : 0 ≤ s) :
    closure (ofSchwartz '' {φ : 𝓢(E, ℂ) | φ real and 0 ≤ re φ}) =
      {u : WeightedBesselPotentialSpace E ℂ s ℓ 2 | u.toDistribution.IsNonneg}
```

Proof plan, all on the `H^s` side through `toBesselₗᵢ` (multiplication by `⟨v⟩^ℓ`):
1. **Cut-off.** `χ(·/R) = 𝓕⁻(R^d q(R·))` and `∫⟨ζ⟩^a‖R^d q(Rζ)‖ ≤ ∫⟨ζ⟩^a‖q‖` for `R ≥ 1`. So
   `smulLeftFourierInv` gives a cut-off bound on `H^s` that is uniform in `R`. Convergence holds
   on Schwartz functions, then on all of `H^s` by density (an ε/3 argument). The weight
   commutes with the cut-off: `⟨v⟩^ℓ(χ_R f) = χ_R(⟨v⟩^ℓ f)`.
2. **Mollification.** For `g = χ_R f` with compact support,
   `⟨v⟩^ℓ(ρ_ε ⋆ g) − ⟨v⟩^ℓ g = θ (ρ_ε ⋆ g − g)`, where `θ = ⟨v⟩^ℓ χ̃` is smooth with compact
   support and `χ̃ = 1` on the 1-neighbourhood of the support. Multiplication by `θ` is bounded
   on `H^s` (Schwartz symbol). `ρ_ε ⋆ g → g` in `H^s` is the Fourier multiplier `ρ̂(εξ)`, with
   `|ρ̂| ≤ 1` and `ρ̂(εξ) → 1`, by dominated convergence.
3. **Sign.** From §2.1 and `isNonneg_iff_ae`. The cone is closed by `isClosed_setOf_isNonneg`
   and continuity of `toDistribution`.

`s < 0` is out of scope: elements are then not functions, and the cone is approximated by
mollified nonnegative measures (decision D4).

### 2.5 (ii) A common sequence for finitely many spaces, and (v) Schwartz-valued versions

```lean
/-- One nonnegative test-function sequence converging in every space of a finite family
(Lᵖ(ν_i), W^{k_i,p_i}_{w_i}, H^{s_i}_{ℓ_i}) that `f` belongs to. -/
theorem exists_nonneg_testFunction_tendsto_of_forall {ι : Type*} [Finite ι]
    {err : ι → ℝ × ℝ → ℝ≥0∞} (h : ∀ i, Tendsto (err i) (atTop.curry (𝓝[>] 0)) (𝓝 0)) :
    ∃ q : ℕ → ℝ × ℝ, (∀ n, 0 < (q n).1 ∧ 0 < (q n).2) ∧ ∀ i, Tendsto (err i ∘ q) atTop (𝓝 0)
```

This is applied with `err i (R, ε)` the error of `cutoffMollify μ R ε f` in the `i`-th space.
It is the whole content of "a common approximation sequence": because the approximant is
explicit, the problem reduces to a diagonal choice of `(R_n, ε_n)`. The Schwartz-valued
versions (`exists_nonneg_schwartz_tendsto…`) are one-line corollaries through
`cutoffMollifySchwartz`.

### 2.6 (vi) Abstract transfer (file `Transfer.lean`)

```lean
variable {X γ : Type*} [TopologicalSpace X] [LinearOrder γ] [TopologicalSpace γ] [OrderTopology γ]

/-- (a) An inequality between a lower and an upper semicontinuous function on `C` that holds on
a subset `D` with `C ⊆ closure D` holds on `C`. -/
theorem LowerSemicontinuousOn.le_of_subset_closure {C D : Set X} {Φ Ψ : X → γ}
    (hΦ : LowerSemicontinuousOn Φ C) (hΨ : UpperSemicontinuousOn Ψ C)
    (hDC : D ⊆ C) (hCD : C ⊆ closure D) (h : ∀ x ∈ D, Φ x ≤ Ψ x) : ∀ x ∈ C, Φ x ≤ Ψ x

/-- (b) Reparametrized form. The inputs of the inequality live in `Y` (all inputs, e.g.
`(g, ⟨v⟩^ℓ g, f, h)`); the independent inputs live in `X`; the input map `M : X → Y` is
continuous on `C ⊆ X`. Only `D ⊆ C` needs to be dense in `C`. -/
theorem LowerSemicontinuousOn.le_comp_of_subset_closure {Y : Type*} [TopologicalSpace Y]
    {C D : Set X} {C' : Set Y} {M : X → Y} {Φ Ψ : Y → γ}
    (hM : ContinuousOn M C) (hMC : Set.MapsTo M C C')
    (hΦ : LowerSemicontinuousOn Φ C') (hΨ : UpperSemicontinuousOn Ψ C')
    (hDC : D ⊆ C) (hCD : C ⊆ closure D) (h : ∀ x ∈ D, Φ (M x) ≤ Ψ (M x)) :
    ∀ x ∈ C, Φ (M x) ≤ Ψ (M x)

/-- (c) Sequential form for users who have explicit sequences (first countable `X`). -/
theorem le_of_tendsto_of_lowerSemicontinuousWithinAt {x : ℕ → X} {x₀ : X} …
```

(b) is (a) applied to `Φ ∘ M` and `Ψ ∘ M`, plus semicontinuity under composition with a map
that is continuous on `C`. That composition lemma has to be checked in Mathlib and added if
missing (about 15 lines). The library's contribution here is not (b) itself but the catalogue
of §3. Typical use: `X = H^s_ℓ ∩ {g ≥ 0} × L²_ℓ' × …`, `M (g, f, h) = (g, ⟨v⟩^ℓ g, f, h)`.
A single sequence in `X` then serves every input, and continuity of `M` is assembled from §3 with
`ContinuousOn.prodMk`.

### 2.7 (vii) Other constraints (optional, second batch)

- **Support in a closed set.** `tsupport_cutoffMollify_subset` gives support in the
  ε-thickening of the support, which suffices when the constraint set is open or closed under
  thickening (for example `{f = 0 on |v| > R}` becomes `R + ε`). Exact support in a fixed
  closed `K` needs `K = closure (interior K)` and an inward shift (decision D5).
- **Real-valuedness** for complex `H^s_ℓ`: closed (`isClosed_setOf_isReal`), and `cutoffMollify`
  preserves it.
- **Two-sided order `0 ≤ f ≤ h`, and dominated pointwise approximations of `|f|`:**
  `cutoffMollify_le_of_le` handles them. This replaces the "Schwartz approximations of `|f|` from
  below" lemmas (§5).

## 3. Catalogue of continuous input maps (for §2.6b)

| Map | Toolkit name | Status |
|---|---|---|
| `⟨v⟩^ℓ : H^{m,p}_ℓ → H^{m,p}` (isometry) | `WeightedBesselPotentialSpace.toBesselₗᵢ` (`Bessel/Weighted/Space.lean:416`) | exists |
| `u ↦ ⟨v⟩^ℓ ⟨D⟩^m u : H^m_ℓ ≃L L²` | `WeightedBesselPotentialSpace.bracketBesselLpₗ` (`Bessel/Weighted/OrderEquivalence.lean`) | exists |
| `H^m_{ℓ'} → H^m_ℓ` for `ℓ ≤ ℓ'`; `H^{m'}_ℓ → H^m_ℓ` | `inclusionWeight` (OrderEquivalence); `WeightedBesselPotentialSpace.inclusion` (`Weighted/Space.lean:527`) | exists |
| `H^{0,p}_0 ≃ Lᵖ` | `WeightedBesselPotentialSpace.lpₗᵢ` (`Weighted/Space.lean:493`) | exists |
| Bessel lift `⟨D⟩^r : H^s → H^{s−r}`; `H^s → H^{s'}` | `BesselPotentialSpace.bessel`, `besselₗᵢ`, `inclusion` (`Bessel/Space.lean`, `Bessel/Inclusion.lean`) | exists |
| Directional derivative `H^s → H^{s−1}`; Fourier multipliers; frequency projections | `lineDerivCLM`, `mult`, `proj`, `projSmooth` (`Bessel/Multipliers/Basic.lean`) | exists |
| `W^{k,p}_w → Lᵖ(w μ)`, `j`-th derivative | `WeightedWkpSpace.toLpCLM`, `derivLpCLM` (`Weighted/Space.lean:649, 664`) | exists |
| Multiplication by a bounded smooth `ψ` on `W^{k,p}_w` | `WeightedWkpSpace.smulCLM` (`Weighted/Multiplier.lean:345`) | exists |
| Multiplication by `𝓕⁻q` on `H^s` | `BesselPotentialSpace.smulLeftFourierInv` (`Bessel/Products/Multiplication.lean:467`) | exists |
| Products: `H^s × H^s → H^s` (`s` large), `L² ×` bounded `→ L²` | `bilinMulCLM`, `bilinMulL2` (`Bessel/Products/Basic.lean:514, 670`) | exists |
| Hölder `Lᵖ × L^q → L^r`, in particular `L² × L² → L¹` | `MeasureTheory.Lp.holderL` (Mathlib) | exists (Mathlib) |
| `⟨v⟩^ℓ : Lᵖ(⟨v⟩^{pℓ} μ) → Lᵖ(μ)` on functions | — | **missing** (only Schwartz-level `weightedSchwartzToLp`); about 60 lines |
| Phase-space slice `f ↦ f(x, ·)`, `L²_{x,v} → L²_x(L²_v)` | — | **missing in Toolkit** (local in KineticTheory and the paper folders); belongs to `KineticTheory/Calculus` (placement rule), about 120 lines |
| Restriction to an open set | `MemWkp` on `Ω` (Core) | exists for `W^{k,p}`; not for `H^s` |
| Fourier mode on the torus | `TorusSobolev.fourierMode` (`Sobolev/Torus/Basic.lean:435`); coefficient map through Mathlib `fourierBasis.repr` | element exists; coefficient CLM to be checked |
| Composition and products | `ContinuousOn.comp`, `ContinuousOn.prodMk`, `Continuous.prodMk` (Mathlib) | exists |

### 3.1 Limit of the method: relations that are constraints, not functions

The reparametrization in §2.6b works only when the dependent inputs are **functions** of the
independent ones. The following relations are constraints, so `D` must be shown dense in the
constraint set itself. Each needs its own density lemma, and the library can supply only the
common ones:

1. **Moment and normalization constraints** jointly with sign: `f ≥ 0`, `∫ f (1, v, |v|²) = c`.
   Approximants must be corrected by a finite-dimensional combination of fixed nonnegative
   bumps, which needs `c` in the interior of the moment cone (a Slater condition). This is a
   candidate for a second batch (about 150 lines).
2. **Equation constraints:** one input solves an equation driven by another (`h = S(t) g`, or `f`
   is a weak solution with data `g`). This needs stability of the solution map, which is
   problem-specific.
3. **Pointwise order between inputs** (`0 ≤ g ≤ h`, or `f ≥ c μ` for a Maxwellian lower bound).
   This works if the same monotone approximant is applied to both (`cutoffMollify_le_of_le`),
   but lower bounds by a non-compactly-supported `c μ` are lost under the cut-off. The fix is
   `f_n = c μ + cutoffMollify (f − c μ)`.
4. **Exact support in a closed set** and **boundary conditions** (trace zero). This uses the
   Core `WkpZero` density, not this layer.
5. **Identification:** the physical quantity (an integral or a cutoff limit) agrees with the
   continuous extension on the larger class. This is not a density question; it stays a
   per-problem lemma (ARMA's "compact-test identification").

## 4. Placement and file split

Recommendation (decision D1): put the space-specific cone theorems **next to the spaces**
(Mathlib style), with a small new thematic folder for the parts that are not tied to one space:

| File | Content | Est. lines |
|---|---|---:|
| `Toolkit/FunctionSpaces/Density/Transfer.lean` (new folder) | §2.6 (a)(b)(c), the semicontinuity composition lemma, §2.5 diagonal lemma | 110 |
| `Toolkit/FunctionSpaces/Density/CutoffMollify.lean` | §2.1 approximant and its pointwise properties, bundled test and Schwartz forms | 170 |
| `Toolkit/FunctionSpaces/Density/LpCone.lean` | §2.2 for general locally finite `ν` | 130 |
| `Toolkit/FunctionSpaces/Density/README.md` | the §3 catalogue and §3.1 limits, for users | — |
| `Sobolev/Weighted/Density.lean` (edit) and `Sobolev/Weighted/Cone.lean` (new) | §2.3, with `exists_testFunction_eLpNorm_sub_le` rederived from §2.1 | 120 (+40 / −50 edit) |
| `Sobolev/Basic/Distribution/TemperedNonneg.lean` (new, beside `TemperedReal.lean`) | `IsNonneg`, closedness, `ae` characterization for functions | 90 |
| `Sobolev/Bessel/Weighted/Density.lean` (new) | §2.4: uniform cut-off bound, mollifier convergence, cone closure | 300 |
| `MeasureTheory/Lp/WeightedLpIntersection.lean` (edit) or a new `WeightedMul.lean` | missing weight-multiplication isometry on functions | 60 |
| §2.7 extras (support, real, two-sided order, `|f|`) | spread over the files above | 90 |

The new `Density/` folder has 3 Lean files plus a README, below the 5–12 guideline. It could
instead live inside an existing folder (D1).

## 5. Local copies that would be replaced afterwards

| Place | What it proves | Lines | Replaceable part |
|---|---|---:|---|
| `AMSY-Hk/Preliminaries/CompactCollisionEnergy.lean:82, 136, 149` | Schwartz (and nonnegative Schwartz) approximation in L² and the fractional `fracDiff` norm for compactly supported `u`, support in `R + 1` | ~80 | all (§2.2, §2.7 support; the fracDiff norm via `tendsto_fracDiffENorm_convolution_sub_of_nonneg`) |
| `AMSY-Hk/Preliminaries/CompactWeightedEnergy.lean:147` | the same, weighted, in the collision difference energy | ~53 | generic half (~25) |
| `AMSY-Hk/LocalExistence/NonNegativity/SignedCollisionEnergy.lean:27` | nonnegative Schwartz sequence converging in `H_r^0_w` | ~31 | all (§2.4) |
| `AMSY-Hk/UpperBounds/CommutatorDiagonal.lean:224` | Schwartz `u_n` with `0 ≤ re u_n ≤ |re f|`, pointwise convergence to `|re f|` | ~54 | all (§2.7) |
| `NonCutoff/TrilinearEstimates/Commutators/NearVelocity/TestAbsolute.lean:42` | the same for real Schwartz `f` | ~31 | all (§2.7) |
| `AMSY-Hk/UpperBounds/SpatialCollisionExtension.lean:30`, `AMSY-Hk/Spectral/LinearizedOperator.lean:60`, `AMSY-Hk/Spaces/YSpace.lean:537`, `AMSY-Hk/LocalExistence/Linear/Instance/GraphCore.lean:133, 183` | Schwartz density in paper-specific spaces | ~60 | partial (wrappers) |
| `AMSY-Hk/Spectral/DMS/CutoffStability.lean:314` | graph-norm Schwartz approximation for the collision operator | — | no (operator-specific) |
| `JFA-2012/Section7/Energy/Nonlinear/MacroCoreExpansion.lean:109` | compactly supported Schwartz `→ ψ` in 𝓢 | ~18 | all (§2.5 Schwartz form, or Mathlib) |
| `JFA-2012/Section7/Energy/Transport/Mollification/SpatialMollifier.lean:146–203` | position mollifier in the paper's spaces | ~60 | generic part, partial |
| `Boltzmann/MacroMicro/Stress/StressPairing.lean:21` | Schwartz approximations of `W^{1,2}` derivatives | ~23 | all (corollary of §2.3) |
| `Landau/Linearized/CoercivityDensity.lean` | cut-off `χ_n g → g` in weighted `H¹` for Schwartz `g` | 247 | the cut-off part (~100), §2.3 |
| `NonCutoff/NonIsotropicNorm/CollisionEnergy/EnergyDensity.lean:87`, `Carleman/CompactSupportEnergy.lean:524`, `CollisionEnergy/EnergyVelocityCutoff.lean:153` | Schwartz / compact approximation in the non-isotropic energy | ~107 + ~60 + ~50 | generic approximant only (~60); the energy convergence is problem-specific |
| `AMUXY-ARMA-2011/Modified/SliceApproximation.lean:35, 77, 111`; `SliceTransfer.lean:29, 123`; `SliceCutoff.lean:128, 350, 365` | slice Schwartz approximation, common sequence for a slice and its weighted product, transfer of the diagonal and commutator bounds along strong approximations | ~115 + ~180 + ~250 | approximation and common sequence (~110) by §2.4, §2.5 and the §3 weight map; transfer skeleton (~60) by §2.6. **Not to be touched while the ARMA AI is active.** |

Estimated saving after retrofits: **400–600 lines** across the paper folders. Most copies mix
a generic approximation (replaceable) with a problem-specific energy convergence (not
replaceable).

## 6. Line estimate

| Batch | Items | Bottom-up | Calibrated (×1.4–1.8) |
|---|---|---:|---:|
| B1 | §2.1 approximant, §2.2 Lᵖ, §2.3 `W^{k,p}_w`, §2.5 common sequence and Schwartz forms, §2.6 transfer | 530 | 740–950 |
| B2 | §2.4 tempered positivity and `H^s_ℓ`, weight-multiplication isometry | 450 | 630–810 |
| B3 (optional) | §2.7 extras, moment-constraint correction (§3.1.1), slice map in `KineticTheory/Calculus` | 360 | 500–650 |
| **Total** | | **1,340** | **1,870–2,410** |

Retrofits of the §5 copies are separate, net negative, and run after each batch: about −400 to
−600 lines.

## 7. Open decisions

- **D1 Placement.** New `Toolkit/FunctionSpaces/Density/` folder for the approximant, the Lᵖ
  cone, the transfer and the README, with the space-specific cones beside their spaces
  (recommended). Alternatives: everything thematic in `Density/`, or the transfer lemma in a new
  `Toolkit/Topology/` (Mathlib-upstreamable).
- **D2 Convergence mode.** `atTop.curry (𝓝[>] 0)` statements plus a diagonal lemma (recommended:
  this makes "common sequence" automatic), or sequences only.
- **D3 Positivity predicate for distributions.** `TemperedDistribution.IsNonneg` defined by
  testing against nonnegative real Schwartz functions (works for every `s`, closed); for
  `s ≥ 0` equivalent to a.e. nonnegativity. Alternatively define the cone only for `s ≥ 0`
  through the L² representative.
- **D4 Scope in `s`.** Only `s ≥ 0` for `H^s_ℓ` (recommended), or also `s < 0` (positive measures).
- **D5 Support constraints.** Thickened support only (recommended), or exact support in
  `closure (interior K)`.
- **D6 Second batch.** Whether moment-constrained density (§3.1.1) and the phase-space slice map
  are wanted now.
- **D7 Retrofit order.** AMSY and NonCutoff first; ARMA only after its Part A is finished.
