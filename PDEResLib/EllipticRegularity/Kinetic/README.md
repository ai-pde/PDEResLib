# Kinetic De Giorgi: formalized results and planning notes

Notes from the session of 2026-11-12. The session covered:

- Imbert's book *De Giorgi's regularity theory for elliptic, parabolic and kinetic equations* (arXiv 2601.15238);
- the Brigati–Mouhot notes on De Giorgi methods (arXiv 2510.11481, 86 pages);
- how far the generic parts of the two would carry the wider kinetic De Giorgi literature and the Landau equation.

All line counts are Lean lines. Neither source has appendices, so the counts with and without appendices are the same.

Paper attributions in §§6–7 are from memory and have not been re-checked.

---

## 1. What is in this folder

| File | Lines | Contents |
|---|---|---|
| [Geometry/MaximalInequality.lean](Geometry/MaximalInequality.lean) | 226 | Lemma 4.10.4 (kinetic maximal inequality), Lemma 4.10.2 (overlapping cylinders), `\|Q_r(z)\| = r^{4d+2}\|Q_1\|` |
| [Geometry/LebesgueDifferentiation.lean](Geometry/LebesgueDifferentiation.lean) | 158 | Theorem 4.10.3 (Lebesgue differentiation along kinetic cylinders) |
| [Convolution/Young.lean](Convolution/Young.lean) | 149 | The Galilean law `ζ⁻¹∘z` is a convolution kernel in the sense of `Toolkit/MeasureTheory/Convolution/KernelConvolution.lean`; Lemma 4.2.8 |
| **Total** | **533** | |

The regularity theory is in these subfolders:

| Folder | Contents |
|---|---|
| [Geometry/](Geometry/) | Maximal inequality, Lebesgue differentiation and a covering lemma with a time delay for kinetic cylinders, Galilean group law, product rules for `T = ∂ₜ + v·∇ₓ` and `∇ᵥ`, integration by parts |
| [Equation/](Equation/) | Weak subsolutions `T f ≤ ∇ᵥ·S + g`, mollification by left translations, chain rule, cutoffs, energy estimate, truncation, logarithm, scaling, weak solutions with coefficients and with a source in divergence form |
| [Trajectories/](Trajectories/) | Kinetic trajectories, the bound of a subsolution by its averages over trajectories, `L² → Lᵖ` bound of these averages |
| [Regularity/](Regularity/) | Gain of integrability, bound of the gradient of solutions, local boundedness, from measure to pointwise bounds, oscillation decay, Hölder continuity |
| [Harnack/](Harnack/) | Lower bounds of supersolutions at later times, weak Harnack inequality, local boundedness by small powers, Harnack inequality |
| [Schauder/](Schauder/) | Kolmogorov operator with constant coefficients, gradient bounds, solution operator, polynomials of kinetic degree two, interior Schauder estimates with Hölder continuous coefficients; for equations in divergence form, interior Hölder estimates of `∇ᵥ f` |
| [Nonlocal/](Nonlocal/) | Equations `T f = L f + h` with integral operators in the velocity, of order `2s` with `0 < s < 1`, with measurable kernels: scaling and trajectories of order `2s`, kernels and their bilinear forms, weak subsolutions, local boundedness, barriers, Hölder continuity |

None of the files contains `sorry`. They use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). They are imported from `EllipticRegularity/All.lean`.

### Main statements

- `Kinetic.IsWeakSolution.exists_holder`: weak solutions of `T f = ∇ᵥ·(A ∇ᵥ f) + b·∇ᵥ f + g` with measurable elliptic `A` and bounded `b`, `g` are Hölder continuous, with a bound by `‖f‖_{L²} + ‖g‖_∞`.
- `Kinetic.IsWeakSolution.exists_harnack`: nonnegative weak solutions satisfy the Harnack inequality, at every point and every scale.
- `Kinetic.exists_kinetic_schauder_estimate`: for solutions of `T f = tr(A ∇ᵥ² f) + b·∇ᵥ f + c f + g` with Hölder continuous `A`, `b`, `c`, `g`, interior bounds and Hölder continuity of `∇ᵥ² f` and `T f`.
- `Kinetic.exists_velocity_gradient_holder`: weak solutions of `T f = ∇ᵥ·(A ∇ᵥ f) + b·∇ᵥ f + g` with Hölder continuous `A` and bounded `b`, `g` are differentiable in the velocity, with interior bounds and Hölder continuity of `∇ᵥ f`.
- `Kinetic.Nonlocal.exists_holder_of_isJumpSub`: bounded solutions of `T f = L f + h`, with `L` an integral operator in the velocity of order `2s`, `0 < s < 1`, and bounded `h`, are Hölder continuous.
- `Kinetic.exists_weakHarnack_of_isEllipticSub_neg`: the weak Harnack inequality for nonnegative supersolutions.
- `Kinetic.exists_ae_le_of_isEllipticSub`: local boundedness of subsolutions.
- `Kinetic.exists_ae_le_one_sub_of_isEllipticSub`: a subsolution `f ≤ 1` that is nonpositive on a given proportion of a set of earlier times is at most `1 - θ` near the origin.
- The proof uses trajectories in place of the Kolmogorov fundamental solution, and the logarithm of a subsolution in place of an intermediate value lemma.
- `Kinetic.ae_tendsto_average`: for integrable `f` and a.e. `z`, `(∫⁻_{Q_r(z)} |f − f(z)|) / |Q_r(z)| → 0` as `r → 0⁺`.
- `Kinetic.ae_tendsto_setAverage`: the same statement, using Mathlib's `⨍`.
- `Kinetic.mul_volume_lt_maximalFunction_le`: `κ · |{M g > κ}| ≤ 5^{4d+2} ∫ |g|`.
- `Kinetic.eLpNorm_kconv_le`, Lemma 4.2.8(i): `‖f ⋆_kin g‖_r ≤ ‖f‖_p ‖g‖_q`, where `p, q ∈ [1,∞]` and `1 + 1/r = 1/p + 1/q`.
- `Kinetic.eLpNorm_kconvMeasure_le`, the strong part of 4.2.8(ii): `‖f ⋆_kin m‖_p ≤ ‖f‖_p ‖m‖`. Proved for all `p ∈ [1,∞]`; the book claims only `(1,∞)`.
- `Kinetic.wnorm_kconvMeasure_le`, the weak part of 4.2.8(ii), with the corrected constant `p/(p−1)`.

### Reused code

- `EllipticRegularity.kinetic` and `measurePreserving_galileanShear`.
- Mathlib's `Vitali.exists_disjoint_subfamily_covering_enlargement`.
- Mathlib's `Integrable.exists_hasCompactSupport_lintegral_sub_le`, for continuous approximation.
- Toolkit `PDEResLib.eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le` (Young's inequality for positive kernels), of which Young's inequality here is the case `K(x, t) = |f(T x t)|`.
- Toolkit `MinkowskiIntegral.eLpNorm_integral_le` and `WeakLp.wnorm`.

### Errors found in Imbert's book

- **Lemma 4.10.4, constant.** The constant should be `5^{4d+2}`, not `2·5^{1+2d}`, because `4d+2` is the homogeneous dimension.
- **Lemma 4.10.4, enlarged cylinder.** `Q_{5r}(t₀+12r², x₀, v₀)` works only when `v₀ = 0`. Use the Galilean-shifted centre `(t₀+4r², x₀+4r²v₀, v₀)`.
- **Lemma 4.2.8(ii), weak part.** The bound is false with constant 1, because the weak quasinorm is not a norm.
  - Counterexample on ℝ: take `g = |x|^{-1/2}` and `m = ½(δ₀+δ₁)`. Then `‖g‖_{2,weak} = √2`, but `g∗m > √2` on a set of measure 1.53, so `‖g∗m‖_{2,weak} ≥ 1.75`.
  - It carries over to the kinetic group, because x-translations are group translations there.
  - The correct constant is `p/(p−1)`, obtained by comparing with the norm `sup_E |E|^{1/p−1} ∫_E |g|`.
  - The counterexample is written up in the docstrings, not formalized.
- **Cor 2.3.7.** `ε̄₀` should be `1/(4C)`, not `C/4`.
- **Proof of Thm 4.9.2.** It cites Thm 2.5.2 instead of 4.9.1.
- **Lem 4.5.5.** `v·∇_v` should be `v·∇_x`.
- **Def 15.** `1_{u≥κ}` should be `1_{f≥κ}`.
- **Prop 4.6.2.** Its constant depends on the domain.

### Estimate versus actual

| Item | Estimated | Actual (first version) |
|---|---|---|
| 4.10.3 and 4.10.4 | 250 | 467 |
| 4.2.8 | 450 | 791 |

Bottom-up estimates ran **1.5–1.9× too low**. All later "calibrated" figures apply this factor.

---

## 2. Imbert's book: three-layer estimate

The count uses only existing code in `Toolkit`, `EllipticRegularity/Foundations` and Mathlib, not `Tests/`. `Galerkin/Abstract` contributes essentially nothing, because it is existence theory.

### Starting point

- **The elliptic and parabolic engines mostly exist.** That covers local boundedness, the second lemma, Hölder continuity, and in `Foundations/Mechanisms/Harnack.lean` the L^ε lemma and "weak Harnack + local bound ⇒ Harnack".
- **The existing classes have no source term S.** Adding S is the main framework cost before Chapter 4, and it is a refactor rather than an addition.
- **Chapter 4 (kinetic) is almost entirely new.**

### Layer 1: Toolkit, ≈1,350 new lines (+250 optional)

About 4k existing lines are reused:

- iteration lemmas;
- Stampacchia truncation;
- Sobolev, Poincaré and isoperimetric inequalities;
- cutoffs;
- `ParabolicEmbedding`;
- layer cake;
- Minkowski, Young and Steklov.

| # | New statement | Lines |
|---|---|---|
| T1 | Lebesgue differentiation for parabolic and kinetic cylinders (**kinetic part now done**) | 250 |
| T2 | Oscillation decay ⇒ a.e. Hölder bound for a generic `CylinderGeometry` | 200 |
| T3 | Union of time intervals (Lem 3.7.6) | 150 |
| T4 | Convolution on a unimodular group: duality, Young, Lᵖ ∗ measure (**4.2.8 now done**) | 450 |
| T5 | Integrability of time-scaled kernels (Lem 4.3.2) | 180 |
| T6 | Riesz–Markov and H¹₀ localization glue | 120 |

### Layer 2: Framework, ≈10,750 new lines (+250 optional)

| Block | Lines | Main items |
|---|---|---|
| Geometry and covering | 2,100 | Kinetic group law; parabolic and kinetic distances with doubling; Vitali; crawling ink spots; stacked cylinders; ink spots in the wind and leaking ink spots; Hölder engine with a source |
| Elliptic classes (reuses about 1.9k) | 1,580 | DG±(B,S); local maximum principle with source; upside-down principle; infimum lift; oscillation; weak Harnack and Harnack |
| Parabolic classes (reuses about 2.8k) | 2,500 | pDG± with source; local maximum principle; expansion of positivity (650); oscillation; weak Harnack and Harnack (900) |
| Kinetic classes and Kolmogorov operator | 4,570 | Γ (550); integrability; Γ̌ ∗ K\*φ = −φ; uniqueness (450); representation; kDG±; local maximum principle; intermediate value (450); expansion of positivity; oscillation; weak Harnack and Harnack (1,000) |

### Layer 3: Paper-specific, ≈4,500 new lines (+300 optional)

| Setting | Lines | Main items |
|---|---|---|
| Elliptic | 500 | Weak solutions ∈ DG |
| Parabolic | 1,350 | H⁻¹ setting, time chain rule, energy estimates |
| Kinetic | 2,650 | Energy estimates (650), representation of sub-solutions, gain of integrability, weak Poincaré ⇒ kDG⁻ (750) |

### Totals

| Layer | Main line | Optional |
|---|---|---|
| Toolkit | 1,350 | +250 |
| Framework | 10,750 | +250 |
| Paper-specific | 4,500 | +300 |
| **Bottom-up** | **≈16,600** | ≈17,400 |

- **Realistic range:** 20–25k likely, 28k pessimistic. With the 1.5–1.9× calibration, plan for the upper end.
- **By chapter:** Ch. 2 ≈ 2–3k, Ch. 3 ≈ 5–7k, Ch. 4 ≈ 10–14k.
- **Comparison:** the Caffarelli–Vasseur 2010 test, about 25 pages, came to 21,578 lines (13,062 excluding appendices). Imbert's book is 116 pages.

### Design calls

1. **Source terms.** Generalise `EnergySetting` and `ParabolicEnergySetting` to carry S. For parabolic and kinetic sub-solutions, the alternative is the shift `u ∓ ‖S‖∞ t`. It saves about 400 lines but does not work in the elliptic chapter.
2. **§4.11.** Avoid the fractional Laplacian route (Prop 4.11.1: 1.5–2.5k lines, with a doubtful p = 1 endpoint). Use `τ_h(Γ ∗ S) = (τ_hΓ) ∗ S` plus Minkowski instead.
3. **Interface.** kDG⁻ takes the weak Poincaré inequality as an axiom. Other proof routes (trajectories, log-transform, averaging lemmas) then plug in as new proofs of class membership, without touching the regularity engine.

---

## 3. Brigati–Mouhot notes: three-layer estimate

### How the notes differ from the book

- **Three model equations.** They treat sub-solutions and solutions of `∇·(A∇f)=0`, `∂ₜf=∇·(A∇f)` and `𝒯f=∇ᵥ·(A∇ᵥf)`, with no lower-order terms. Their Remark 25(1) says no kinetic De Giorgi class is known, but Imbert's kDG± is one.
- **New content: the quantitative trajectory method.** Lemma 14 proof B, Theorem 26 and Theorem 41 use critical trajectories with `g₀ = s^{3/2} cos ln s` and `g₁ = s^{3/2} sin ln s`.
- **Several alternative proofs of the same lemmas.** These are compactness, Moser, Kruzhkov, and the averaging-lemma route. Only one constructive main line is counted.
- **An application:** the reduction of Hilbert's 19th problem (Lemma 3).

### Layer 1: Toolkit, ≈500 new lines

Reused:
- iteration;
- Sobolev, Poincaré and cutoffs;
- `SmoothPotential` and `RieszPotential` (the straight-line trajectory argument);
- John–Nirenberg;
- the Kinetic files above;
- difference quotients;
- weak Lᵖ and Minkowski.

New:
- T1: time-scaled kernel integrability, 180.
- T2: changes of variables under s-dependent affine maps, with Jacobian bounds, 200.
- T3: H² from difference quotients, Riesz–Markov, 120.

Optional:

| Item | Lines |
|---|---|
| O'Neil weak Young (endpoint `L^{2+1/d}` in (68)) | 800–1,200 |
| Averaging lemma | 1,500–2,500 |
| `L¹W^{σ,1}` | ~1,000 |
| Aubin–Lions | 800 |
| Bombieri–Giusti | 400 |
| Indicator ∉ Hˢ for s > ½ (**done**: [Toolkit/Sobolev/Fractional/Indicator.lean](../../../Toolkit/Sobolev/Fractional/Indicator.lean), 338 lines, for general `s p > 1` on convex Ω) | 250 |

### Layer 2: Framework, ≈5,900 new lines

| Block | Lines | Main items |
|---|---|---|
| Elliptic glue to existing DG code | 590 | First lemma, improved first lemma, squared Poincaré, glue to Hölder |
| Shared engines (stated once, used three times) | 1,600 | Trajectory-Poincaré engine (500); intermediate value from Poincaré + Caccioppoli (300); decrease of supremum (350); oscillation ⇒ Hölder on the parabolic and kinetic geometries (450) |
| Parabolic | 550 | First lemma glue, improved first lemma, trajectories (50)–(51) |
| Kinetic | 3,200 | Kolmogorov G (700); Ǧ lemma and uniqueness (700); Lemma 32 at a non-endpoint exponent (400); first lemma (450); improved first lemma (150); critical trajectories (700); geometry glue (100) |

### Layer 3: Paper-specific, ≈5,000 new lines

| Part | Lines |
|---|---|
| Hilbert 19, Lemma 3 | 850 |
| Elliptic: weak solutions, Caccioppoli, Theorem 4 | 600 |
| Parabolic: functional setting, Caccioppoli (40), Theorem 26, Theorem 18, Cor 22 | 1,600 |
| Kinetic: functional setting, Caccioppoli (60), representation (71), Theorem 41, Theorem 28, Cor 36 | 1,950 |

### Totals

| | Lines |
|---|---|
| Bottom-up main line | ≈11,400 |
| **Calibrated** | **≈17,000–21,000** |
| Whole paper including alternative routes (calibrated) | ≈35–40k |

Optional extras, bottom-up:

| Item | Lines |
|---|---|
| Compactness proofs (elliptic 400, parabolic with Aubin–Lions 1,200, kinetic with averaging lemma 2,500) | ≈4,100 |
| Moser and Kruzhkov routes | ≈4,200 |
| Explicit constants | ≈1,000 |
| Endpoint estimates | ≈2,000 |
| Counterexamples | ≈450 |

- **Overlap with the Imbert plan:** about 3k bottom-up lines, namely Kolmogorov G, uniqueness, representation, kinetic Caccioppoli and the first lemma. The trajectory and intermediate-value engines would also supply Imbert's kDG⁻ Poincaré axiom.
- **Lines per page:** about 20k for 86 pages looks like 230 lines per page. The 20k covers only the main line, so the real cost per page is higher.
- **Without existing pde_ai code:** the main line would be closer to 30k.

### Issues in the notes

- **Sketched steps.** The kinetic decrease of supremum and the kinetic intermediate-value lemma ("exactly similar, not repeated") and the parabolic Poincaré ("refer to the kinetic case") are only sketched. The uniqueness behind (71) is assumed.
- **Unquantified radius.** The trajectory radius r is never quantified.
- **(96).** It gives `det W(s) = s^{2d}`; it is actually `(−s²)^d`. Harmless, since only |det| is used.
- **Lemma 29.** ∇ₓ is written where ∇ᵥ is meant.
- **Cor 11.** It defines `g̃ₖ` but then uses `gₖ`.
- **Hölder exponents.** Cor 22 and Cor 36 give (α, 2α) and (3α, 2α, 6α), which is consistent after relabelling. Use one kinetic Hölder norm in Lean.

### Main risks for the estimate

1. Sketched steps can cost as much as fully written ones.
2. Critical trajectories (92)–(97): plan for 700 to double.
3. The functional settings (L²H⁻¹, Steklov averaging, the chain rule for sub-solutions) are typically underestimated.

---

## 4. Is this a foundation for other kinetic De Giorgi works?

**Yes** for kinetic Fokker–Planck equations with local diffusion in v and rough coefficients. That line covers:
- Golse–Imbert–Mouhot–Vasseur;
- Guerand–Imbert (log-transform);
- Guerand–Mouhot (quantitative);
- the Pascucci–Polidoro and Wang–Zhang ultraparabolic results.

**No** for nonlocal (Boltzmann-type) equations, higher regularity and boundary problems.

### The generic stock after both sources

- **Kinetic geometry:** group law, dilations, cylinders, coverings, the maximal function and Lebesgue differentiation (the last two done).
- **Analysis on the group:** Young (done), the Kolmogorov fundamental solution, representation, gain of integrability.
- **kDG± classes:** first lemma, intermediate value, oscillation decay, Hölder conclusion.
- **Trajectory-Poincaré engine** and critical trajectories.
- **Weak Harnack** via the stacked or ink-spots covering, plus the L^ε lemma (exists).

### Gaps

These are rough top-down guesses. Two answers in the session gave different ranges for some rows; the table gives both, and planning should use the larger.

| Gap | Typical works | Rough size |
|---|---|---|
| Nonlocal diffusion in v: fractional Sobolev in v, tail terms, kernel coercivity and cancellation | Imbert–Silvestre, Stokols, Loher | 8–20k |
| General Kolmogorov / Hörmander groups with several dilation weights | Lanconelli–Polidoro type, Anceschi–Rebucci, Dietert–Hirsch | 3–5k if generic from the start, a refactor otherwise |
| Weak-solution theory and kinetic Sobolev spaces (both sources assume uniqueness) | Auscher–Imbert–Niebel; Albritton–Armstrong–Mourrat–Novack | 2–10k |
| Lᵖ lower-order terms at scaling-critical exponents | Landau conditional regularity | 1.5–2.5k |
| Fundamental solutions with rough coefficients, Gaussian bounds | Auscher–Imbert–Niebel, Dietert–Niebel | 3–5k |
| Kinetic Schauder / higher regularity | Imbert–Mouhot, Imbert–Silvestre, Henderson–Snelson | 3–12k |
| Boundary regularity | Silvestre, Zhu, Litsgård–Nyström | 5k+ |

### Design choices that decide reusability

1. **Parametrize over an abstract homogeneous group**, not the Galilean law specifically. `CylinderGeometry` and `KernelConvolution` already are generic. Γ and the trajectories are the parts at risk.
2. **Define the DG classes by the energy inequality**, with lower-order terms in Lᵖ at exponents tied to the homogeneous dimension. Don't define them through the PDE.
3. **Keep the ink-spots / stacked covering separate from weak Harnack.** Nonlocal works reuse it with leakage.
4. **State the trajectory-Poincaré engine for abstract curve families with Jacobian bounds.**

Retrofitting these later would mean redoing much of Chapter 4.

---

## 5. Landau equation

The Landau equation is

```
∂ₜf + v·∇ₓf = ∇ᵥ·(A[f]∇ᵥf − b[f]f),   A[f] = a ∗ f,   a(z) = |z|^{γ+2}(I − z⊗z/|z|²).
```

A conditional-regularity argument has three stages:

1. analysis of the collision coefficients;
2. linear kinetic De Giorgi, **which the generic layer covers**;
3. the nonlinear bootstrap.

In a typical Landau paper, most of the work is in stages 1 and 3.

**Correction from the session.** Golse–Gualdani–Imbert–Vasseur's partial regularity is for the *spatially homogeneous* Landau–Coulomb equation. That is parabolic in v, so it runs on the existing parabolic De Giorgi framework, not the kinetic one.

| Topic | Representative works | Covered? | Missing | Rough size |
|---|---|---|---|---|
| Coefficient bounds and ellipticity | Desvillettes–Villani; Silvestre; Cameron–Silvestre–Snelson | Partly (Riesz potentials and HLS in Toolkit) | Matrix kernel bounds; the lower bound A[f] ≳ (1+\|v\|)^γ, and (1+\|v\|)^{γ+2} ⊥ v, from mass, energy and entropy | 2–3k |
| Large-velocity change of variables | Cameron–Silvestre–Snelson | Geometry, if linear maps in v are allowed | The map, its Jacobian, and the transformed equation | 1–1.5k |
| Conditional Hölder / Harnack | above; GIMV applied | Yes, if kDG± allows b·∇ᵥf and cf | Glue; lower-order terms | 1–2k |
| L∞ bounds and decay in v | Silvestre; CSS; Henderson–Snelson–Tarfulea | First lemma | Weighted barriers; comparison principle (needs weak-solution theory) | 2–4k |
| Lower bounds (spreading of positivity) | Henderson–Snelson–Tarfulea | Harnack | Spreading along transport | 1.5–3k |
| C^∞ smoothing | Henderson–Snelson; Imbert–Mouhot | No | Kinetic Schauder | 8–12k |
| Local existence and continuation | Henderson–Snelson–Tarfulea; Snelson | No | Weighted energy estimates, approximation | 10k+ |
| Homogeneous Coulomb partial regularity | GGIV | Parabolic DG exists | ε-regularity; parabolic Hausdorff measure of the singular set | 3–6k |
| Homogeneous Coulomb global regularity | Guillen–Silvestre | No | Fisher-information monotonicity; a separate subject | about a paper |
| Near equilibrium | Kim–Guo–Hwang | Hölder step | Linearized operator, spectral gap, hypocoercivity | 5–10k |

### Verdict

- **Conditional regularity is the closest target.** A reusable Landau toolkit would unlock most of it, Schauder excepted, for about 5–8k. It needs coefficient bounds, the ellipticity lower bound, the change of variables and a comparison principle.
- **C^∞ smoothing and existence** need the Schauder and weak-solution toolkits.
- **Guillen–Silvestre style results** need different analysis; the De Giorgi foundation does not help.

### Check first

- Does Imbert's kDG allow a drift and a zeroth-order term, and with which exponents?
- For very soft potentials and Coulomb in the inhomogeneous case, the conditional theory needs extra Lᵖ hypotheses on f to keep b[f] and c[f] admissible.

---

## 6. Possible next steps

- Remaining Imbert Toolkit items: T2 (oscillation ⇒ Hölder for a generic geometry), T5 (kernel integrability, shared with Brigati–Mouhot) and the parabolic half of T1.
- Harnack inequality for the kinetic equation.
- The Kolmogorov fundamental solution Γ (Imbert K1–K4 / Brigati–Mouhot kinetic block). The Hölder theorem does not need it.
