# Test: Caffarelli–Vasseur, *Drift diffusion equations with fractional diffusion and the quasi-geostrophic equation*

Ann. of Math. 171 (2010) 1903–1930. Working copy: arXiv math/0608447v1 (2006), 25 pp.; section and
theorem numbers below refer to that version.

## Test protocol

1. The core (`EllipticRegularity/Abstract`, `Toolkit`) is **frozen**: code for this test is written only
   in this folder.
2. Each ingredient of the paper is classified as **generic** (reusable machinery) or **paper-specific**.
3. **Coverage**: the generic ingredients already provided by the frozen core.
4. **Gap log**: every generic ingredient missing from the core is written here, marked *core-gap
   candidate*, to be considered for extraction into the core after the test.

Bias: Toolkit's BMO, Hardy duality and harmonic extension were built with this paper in mind (textbook
results, but the test is only semi-blind).

**Scope:** the whole paper, including the appendices. Appendix A (isoperimetric lemma) is used by
Lemma 8; Appendix B (C^{1,β}) gives the smoothness claimed in the abstract; Appendix C (existence)
shows that solutions satisfying the energy inequalities exist. Appendix C is only a sketch, so it has
to be completed, not transcribed. This folder **may import `Galerkin`** (an exception to the rule that
topic libraries import only Toolkit, PDE and Mathlib).

## The paper

Equation (1): `∂ₜθ + v·∇θ = −Λθ` in `ℝᴺ`, `div v = 0`, `Λ = (−Δ)^{1/2}`.

| # | Result | Content |
|---|---|---|
| Thm 1 / §2 | L² → L^∞ | level-set energy inequalities ⇒ `‖θ(T)‖_∞ ≤ C ‖θ₀‖₂ / T^{N/2}` (De Giorgi in time, global in space) |
| Cor 4 | QG satisfies Thm 1 | Córdoba–Córdoba: `φ'(θ)Λθ ≥ Λφ(θ)` for convex `φ`; Riesz: `L^∞ → BMO` |
| Prop 5 / §3 | local energy inequality | harmonic extension `θ*`, `Λθ = ∂_ν θ*`; drift term bounded by trace + Sobolev + `v ∈ L^∞(BMO)` |
| Lemma 6 / §4 | local L² → L^∞ | De Giorgi iteration for the extended problem; barriers `b₁, b₂` (harmonic in half-cubes), Poisson-kernel bounds, support propagation in `z` |
| Lemma 8 / §5 | second lemma | De Giorgi isoperimetric inequality on `(x, z)`-slices, propagation in time |
| Prop 9 / §6 | oscillation lemma | iteration of Lemmas 6 and 8, barrier `b₃` |
| Thm 2 / §7 | L^∞ → C^α | rescaling along **moving frames** `x_k(s)` (mean drift subtracted), BMO scale invariance |
| Thm 3 | QG is C^α | Thm 1 + Riesz BMO + Thm 2 |
| App. A | isoperimetric lemma | `|A||B| ≤ C ‖∇ω‖₂ |C|^{1/2}` on a cube |
| App. B | C^{1,β} | potential theory for `∂ₜ + Λ` (Poisson kernel) |
| App. C | existence | Galerkin approximation with artificial diffusion (sketch) |

## Coverage by the frozen core

| Ingredient | Generic? | In the core? |
|---|---|---|
| De Giorgi numerics (level/radius recurrences) | generic | **yes**: `Abstract/Iteration` |
| BMO, John–Nirenberg, `L^p` characterization | generic | **yes**: `Toolkit/BMO` |
| Riesz transforms `L² ∩ L^∞ → BMO` | generic | **yes**: `Toolkit/BMO/Riesz` |
| Poisson kernel, harmonic extension, energy identity, trace inequality, Dirichlet-to-Neumann | generic | **yes** for `L²` data: `Toolkit/PDE/ClassicalPDE/Elliptic/Laplace/HalfSpace/{PoissonKernel,PoissonIntegral}` and `Toolkit/FunctionSpaces/Sobolev/Fractional/Extension/Harmonic` |
| Fractional Sobolev `Ḣ^{1/2} ⊂ L^{2N/(N−1)}` | generic | **yes**: `Toolkit/FunctionSpaces/Sobolev/Fractional/Embeddings/SobolevInequality` (general space `E`, so no transport is needed) |
| De Giorgi isoperimetric inequality (App. A) | generic | **partly**: `Toolkit/FunctionSpaces/Sobolev/Poincare/Mean/Isoperimetric` is a stronger inequality (exponent `1 − 1/d` on `|A|`, L¹ of the gradient), but only on **balls**. App. A is needed on the box `[−1,1]^N × (0,1)` of the extension. The proof (convex zero-set Poincaré) works for bounded convex sets. Core-gap candidate: state it for bounded convex domains |
| Galerkin approximation (App. C) | generic | **yes** in `Galerkin/Abstract` (imports allowed for this test); the fit with the spectral half-Laplacian on `B₁` plus `εΔ` still has to be checked |
| Truncations `(θ* − k)₊` of the extension in `H¹` of the half-space | generic | **no**: core-gap candidate (the harmonic-extension file says these are not treated) |
| Parabolic fractional embedding `L^∞(L²) ∩ L²(Ḣ^{1/2}) ⊂ L^{2(N+1)/N}` | generic | **no**: core-gap candidate (only the `H¹` version exists) |
| Córdoba–Córdoba pointwise inequality | generic | **no**: core-gap candidate |
| **Boundary–bulk parabolic De Giorgi class**: the time term on the trace `θ(t,x)`, the gradient in the bulk `θ*(t,x,z)` | generic (Duvaut–Lions boundary-parabolic problems, nonlocal parabolic via extension) | **no**: `Abstract/Parabolic` assumes the time term and the gradient live on the same space. **Main core gap.** |
| Hölder iteration along moving frames (Galilean recentering by the mean drift) | generic (critical drift-diffusion) | **no**: `exists_holder_region` uses fixed centers. Core-gap candidate |
| Barriers `b₁, b₂, b₃` and the support-propagation scheme of Lemma 6 | paper-specific | not expected |
| QG application (Thm 3, Cor 4 assembly) | paper-specific | not expected |
| App. B (C^{1,β}), App. C (existence) | separate topics | out of scope unless requested |

**Test result (final, Appendix C parked):** the whole paper except Appendix C is proved. As
predicted: the elliptic and harmonic-analysis tools are covered. The parabolic De
Giorgi layer is **not** directly applicable, because the energy structure of the extended problem
puts the time derivative on the boundary and the gradient in the bulk. That points to one
generalization of `ParabolicEnergySetting` (a trace space and a bulk space), plus a moving-frame
Hölder engine.

## Statements (files) and deviations from the paper

| File / folder | Paper | Status | Lines |
|---|---|---|---|
| `Basic.lean`, `Extension.lean`, `Equation.lean` | shared definitions: `halfEnergy`, `LevelSetEnergy`, `θ*`, cylinders, `LocalEnergyDrift`, `LocalEnergy` (= (9)), `Λ`, weak solutions, `u = A R θ` | — | 207 |
| `Theorem1/` | Theorem 1 | **proved** | 655 |
| `Proposition5/` | Proposition 5 | **proved** | 832 |
| `Oscillation/` | Lemma 6, Lemma 8, Proposition 9 | **proved** | 6,639 |
| `Theorem2/` | Theorem 2 | **proved** | 3,712 |
| `Theorem3/` | Córdoba–Córdoba, Corollary 4, Theorem 3 | **proved** | 1,017 |
| `AppendixA/` | Appendix A, on bounded convex domains | **proved** | 134 |
| `AppendixB/` (+ `EnergyInequality/`) | Theorem 10 (`C^{1,β}`) | **proved** | 7,957 |
| `AppendixC/` | existence (Corollaries 11–13, final remark) | **stated, not proved (parked)**; partial proof in `AppendixC/Unfinished/` | 425 |

Every main result (`theorem1`, `appendixA`, `proposition5`, `corollary4`, `cordobaCordoba`, `lemma6`,
`lemma8`, `proposition9`, `theorem2`, `theorem3`, `theorem10`) depends only on `propext`,
`Classical.choice`, `Quot.sound`. Size: 21,578 lines including appendices, 13,062 excluding them.
The core is unchanged (frozen at c4457991); generic material proved locally is in `Gaps/`.

Deviations:
1. **Levels and times.** The paper's level-set inequalities are for `λ > 0`, `t₁ > 0`; its proof uses
   `λ = 0` and `t₁ = 0`. Both are included. All energy inequalities hold for `t₁ = 0` (where relevant)
   and **almost every** `t₁`, and every later `t₂`: that is what the weak limits of Appendix C satisfy.
2. **`N ≥ 2`** in Proposition 5 through Theorem 3 and Theorem 10. The paper claims every dimension,
   but Proposition 5's proof uses `Ḣ^{1/2} ⊂ L^{2N/(N−1)}`, which fails for `N = 1`.
3. **Solution concept.** Theorems 2 and 3 assume the localized truncated energy inequalities with
   drift (`LocalEnergyDrift`) instead of "`θ` solves (1)", as the paper's Remark 2 allows. Appendix C
   proves them for the solutions it constructs.
4. **Local BMO.** Proposition 5 and Theorem 2 assume BMO bounds only on `B₂`, `B₁` (the paper uses
   `BMO(ℝᴺ)` in (8)); only these cubes enter the proofs.
5. **Velocity.** `u = A R θ` with a matrix `A` (antisymmetric gives `div u = 0`); critical SQG is
   `N = 2`, `A = !![0, -1; 1, 0]`.
6. **Corollary 4** assumes the level-set inequalities. The paper derives them for smooth solutions
   with Córdoba–Córdoba (stated separately as `cordobaCordoba`); for weak solutions they come from
   Appendix C.
7. **Theorem 2 bounds the mean of `v`** (`‖v(t)‖_{BMO(B₁)} + |⨍_{B₁} v(t)| ≤ C_v`), not only the
   BMO seminorm. With the seminorm alone the quantitative statement is false (a constant drift
   transports `θ` arbitrarily fast); the paper's §7, Step 3 needs the bound, and it holds for QG.
8. **Theorem 2 assumes `θ(t) ∈ L²`** besides boundedness: the paper's Theorem 2 says "bounded" only,
   but its proof uses Proposition 5, stated for `L^∞(L²)` solutions; Theorem 3 applies it to such `θ`
   (bounded by Theorem 1). Inside the proof the lemmas are applied to `θ ∈ L² + constants` (the §7
   normalizations), handled by level shifts.
9. **Theorem 10 is stronger than the paper's**: the paper assumes `θ ∈ L^∞(0, ∞; L²)`; we assume only
   weak solutions on each `(0, T)` plus Hölder regularity, and prove the uniform `L²` bound
   (`AppendixB/EnergyInequality/`: Hölder weak solutions satisfy the energy inequality, via the
   Constantin–E–Titi commutator). Decision (user): keep it, no extra hypothesis.
10. **Appendix C** treats the linear equation (1) with a given divergence-free drift, as the paper
    does, but assumes `v ∈ L²((0, T) × ℝᴺ)` for every `T` (user decision) instead of `L²_loc`: the
    paper's final remark (the limit satisfies the global level-set inequalities) has no argument,
    and the limit passage needs tightness, which the global hypothesis gives. Corollaries 11–13
    (`L^∞` bounds) hold for `L²_loc` drifts as stated. Existence for the nonlinear QG system itself
    is not in the paper (it cites Resnick).

## Gap log

(Filled in as the formalization proceeds: each entry gives the statement, why it is generic, and
where it is used.)
