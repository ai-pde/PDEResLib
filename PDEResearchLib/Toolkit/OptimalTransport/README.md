# Optimal transport

Built 2026-11-14. Every file compiles with no `sorry` and uses only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). All lines are at most 100 characters. Only Mathlib
and pde_ai are imported, and only the modules that are needed (no `import Mathlib`).

Build with:

```
lake build Toolkit.OptimalTransport.All
```

Before this folder, neither Mathlib nor pde_ai had any optimal-transport content: no couplings, no
Kantorovich problem, no Wasserstein distance. (`PDE/Basics/Transport/` is about transport
*equations*, and `Problems/GraduateTrain/Problem206` is about a Monge–Ampère-*type* PDE. Neither
overlaps with this folder.)

---

## 1. What is in this folder

| File | Lines | Contents |
|---|---|---|
| [Basic.lean](Basic.lean) | 156 | `IsCoupling`, `couplings`, `transportCost`, `optimalCost`, `IsOptimal`, `distCost`, `wasserstein`; the product, swapped and diagonal couplings; `W_p(μ,μ) = 0`; symmetry of `W_p` |
| [Existence.lean](Existence.lean) | 329 | The set of couplings is compact (Prokhorov). `π ↦ ∫ c dπ` is lower semicontinuous when `c` is. **Existence of optimal couplings.** `W_p` is attained. |
| [Wasserstein.lean](Wasserstein.lean) | 289 | The gluing lemma; the **triangle inequality**; definiteness; monotonicity in `p`; the `EMetricSpace` instance on `WassersteinSpace p X` |
| [CyclicalMonotone.lean](CyclicalMonotone.lean) | 323 | `IsCCyclicallyMonotone`; **optimal plans have `c`-cyclically monotone support**; weak duality |
| [Rockafellar.lean](Rockafellar.lean) | 243 | **Rockafellar's theorem**; for the quadratic cost, cyclical monotonicity is the same as `c`-cyclical monotonicity |
| [ConvexAE.lean](ConvexAE.lean) | 100 | Rademacher on open sets; convex functions are differentiable a.e.; a subgradient at a point of differentiability is the gradient |
| [Brenier.lean](Brenier.lean) | 198 | **Brenier's theorem**, with uniqueness |
| [CConcave.lean](CConcave.lean) | 311 | Rüschendorf's `c`-concave potential and `c`-transforms; dual attainment for bounded costs |
| [Duality.lean](Duality.lean) | 275 | **Strong Kantorovich duality** for continuous costs; **Kantorovich–Rubinstein** |
| [All.lean](All.lean) | 9 | Imports everything above |
| **Total** | **2,233** | |

Imports between the files:

- `Existence`, `Wasserstein` and `CyclicalMonotone` import `Basic`;
- `Rockafellar` imports `CyclicalMonotone`;
- `ConvexAE` imports only Mathlib;
- `Brenier` imports `Existence`, `Rockafellar` and `ConvexAE`;
- `CConcave` imports `Existence` and `CyclicalMonotone`;
- `Duality` imports `CConcave`.

---

## 2. Conventions

- **Costs take values in `ℝ≥0∞`.** `transportCost c π = ∫⁻ c dπ`, and
  `optimalCost c μ ν = ⨅ π ∈ couplings μ ν, transportCost c π`. Both always exist, so no statement
  needs an integrability or moment hypothesis. An infinite cost is simply `∞`.
- **The Wasserstein distance:** `wasserstein p μ ν = optimalCost (distCost p) μ ν ^ (1/p)`, with
  `distCost p (x, y) = edist x y ^ p`. It is defined for all measures, not only those with finite
  `p`-th moment, and two measures may be at distance `∞`.
- **Settings:**
  - existence and duality: Polish spaces with Borel σ-algebras and probability measures;
  - the metric properties of `W_p`: pseudo-e-metric spaces that are standard Borel and second
    countable;
  - Brenier: a finite-dimensional real inner product space with any additive Haar measure `ℓ`.

---

## 3. Main statements

### Existence

- `exists_isOptimal`: if `c : X × Y → ℝ≥0∞` is lower semicontinuous, then
  `∃ π, IsOptimal c μ ν π`.
- `isCompact_couplingSet`: the couplings form a compact subset of `ProbabilityMeasure (X × Y)`.
- `lowerSemicontinuous_lintegral`: `π ↦ ∫ c dπ` is lower semicontinuous on
  `ProbabilityMeasure Ω` for lower-semicontinuous `c ≥ 0`. Mathlib did not have this.
- `exists_wasserstein_eq`: `W_p(μ, ν) = (∫ d^p dπ)^{1/p}` for some coupling `π`.

### The Wasserstein space

- `exists_gluing`: two couplings that share a middle marginal can be glued (by disintegration).
- `wasserstein_triangle`: `W_p(μ₁, μ₃) ≤ W_p(μ₁, μ₂) + W_p(μ₂, μ₃)` for `p ≥ 1`.
- `eq_of_wasserstein_eq_zero`: `W_p(μ, ν) = 0 → μ = ν` for `p ≥ 1`.
- `wasserstein_mono`: `W_p ≤ W_q` for `0 < p ≤ q`.
- `WassersteinSpace p X` has an `EMetricSpace` instance with `edist = W_p`.

### Cyclical monotonicity, Rockafellar, Brenier

- `isCCyclicallyMonotone_support`: let `c : X × Y → ℝ≥0` be continuous and `π` optimal with finite
  cost. Then `supp π` is `c`-cyclically monotone. The proof builds an explicit cheaper competitor
  (`exists_cheaper_coupling`).
- `isCyclicallyMonotone_iff_exists_potential` (Rockafellar): `Γ ⊆ V × V` is cyclically monotone
  if and only if there is a lower-semicontinuous convex `φ : V → EReal` such that
  `φ(x) + ⟪y, w − x⟫ ≤ φ(w)` for all `(x, y) ∈ Γ` and all `w`.
- `exists_convexOn_isOptimal_map_gradient` (Brenier): suppose `μ ≪ ℓ` and the quadratic cost is finite. Then:
  - there are an open convex set `U` with `μ(Uᶜ) = 0`, a function `φ` convex on `U`, and a
    measurable `T` with `T = ∇φ` μ-a.e.;
  - `(id, T)_# μ` is optimal, and `T_# μ = ν`;
  - every optimal coupling equals `(id, T)_# μ`.

  `distCost_two_eq_quadCost` shows that the same `T` realises `W₂(μ, ν)`.

### Duality

- `dualValue c μ ν`: the supremum of `∫ φ dμ + ∫ ψ dν` over integrable `φ`, `ψ` with
  `φ(x) + ψ(y) ≤ c(x, y)`.
- `dualValue_le_optimalCost`: weak duality, for any cost.
- `optimalCost_eq_dualValue`: **strong duality** for every continuous `c : X × Y → ℝ≥0`. Either
  side may be `∞`.
- `exists_dual_pair_of_bounded`: for a bounded continuous cost, the supremum is attained by a
  bounded `c`-concave pair `(φ, φ^c)`.
- `optimalCost_eq_iSup_trunc`: `optimalCost c = sup_k optimalCost (min c k)`.
- `wasserstein_one_eq_iSup` (**Kantorovich–Rubinstein**): on a Polish metric space,
  `W₁(μ, ν) = sup { ∫ f dμ − ∫ f dν : f 1-Lipschitz and integrable }`. There is no moment
  assumption; both sides may be `∞`.

---

## 4. Proof routes

| Result | Route |
|---|---|
| Existence | The direct method. Compactness comes from Prokhorov, using that each marginal is tight. Lower semicontinuity comes from step-function approximation and the portmanteau theorem. |
| Triangle inequality | Glue with `Measure.condKernel`, then apply Minkowski in `L^p(γ)`. |
| Definiteness | `W_p = 0` gives `W₁ = 0`, so `∫ f dμ = ∫ f dν` for Lipschitz `f`. Thickened indicators then show that μ and ν agree on closed sets. |
| Cyclical monotonicity | A cheaper coupling is built by perturbing π on small boxes around the points of a bad cycle. |
| Rockafellar | The chain supremum `φ(w) = sup [⟪yₙ, w − xₙ⟫ + Σ ⟪yᵢ, xᵢ₊₁ − xᵢ⟫]`. |
| Brenier | Optimal π, then Rockafellar's `φ`. `ℓ(∂ dom φ) = 0` by `Convex.addHaar_frontier`. Rademacher on `U`. The subgradient at a point of differentiability is `∇φ`. For uniqueness, `(π + π')/2` is optimal, so both are concentrated on one graph. |
| Duality, bounded `c` | The `c`-concave potential on `supp π` has `φ ⊕ φ^c = c` on the support. |
| Duality, general `c` | Truncate to `min(c, k)` and take a cluster point of the optimal plans. Lower semicontinuity and monotone convergence finish it. |
| Kantorovich–Rubinstein | For the cost `min(d, k)`, the `c`-transform is 1-Lipschitz, so `f = −φ^c` does at least as well as the dual pair. |

### What Mathlib supplied

- **Weak topology:** Prokhorov (`isCompact_closure_of_isTightMeasureSet`), the portmanteau theorem,
  and tightness (`IsTightMeasureSet.prodMk`).
- **Disintegration:** `Measure.condKernel`, on standard Borel spaces.
- **Convex analysis:** Rademacher (`LipschitzOnWith.ae_differentiableWithinAt_of_mem`),
  `ConvexOn.locallyLipschitzOn` and `Convex.addHaar_frontier`.
- **Measures:** `ENNReal.lintegral_Lp_add_le` (Minkowski), the support of a measure, and measure
  subtraction.

---

## 5. Not done

- **Dual attainment for unbounded costs.** Strong duality holds as an equality of values for every
  continuous cost, but the supremum is shown to be attained only for bounded costs. Attainment
  under an integrable bound `c(x, y) ≤ a(x) + b(y)` would need one more limiting argument.
- **Topology of `W_p`.** Convergence in `W_p` is not yet shown to be equivalent to weak
  convergence plus convergence of `p`-th moments. Completeness and separability of
  `WassersteinSpace` are also not done.
- **Applications.** None of these are started:
  - the JKO scheme, i.e. gradient flows in `W₂`;
  - McCann's displacement convexity;
  - the Benamou–Brenier formula;
  - Brenier/Monge–Ampère weak solutions;
  - Caffarelli regularity.

---

## 6. Estimate versus actual

| | Lines |
|---|---|
| Bottom-up estimate for the core (existence, `W_p` metric, cyclical monotonicity, Rockafellar, Brenier) | 4.8k |
| Calibrated estimate | 5–7k |
| Actual, core plus strong duality plus Kantorovich–Rubinstein | **2.2k** |

The actual size is about 0.45× the bottom-up estimate, even though duality was added. Mathlib's
Prokhorov, disintegration, Rademacher and convex-Lipschitz results did most of the heavy work.

`Basic.lean` was written first, in the main session, to fix the shared definitions. The other
files were written by agents against fixed statements. Independent files ran in parallel, and
`Brenier`, `CConcave` and `Duality` started once the files they depend on were done.
