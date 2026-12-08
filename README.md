# PDEResLib

<p align="left"><strong><a href="https://ai-pde.github.io/pdereslib/docs/" target="_blank" rel="noopener noreferrer">[API Docs]</a> <a href="https://ai-pde.github.io/pdereslib/blueprint/" target="_blank" rel="noopener noreferrer">[Blueprint]</a></strong></p>

The PDE Research Library is a reusable Lean library for PDE analysis driven by research problems and curated by mathematicians.

Build the library with `lake build` and import individual modules, for example `import PDEResLib.Toolkit.FunctionalAnalysis.Duality.GelfandTriple`. Build the [curated API and mathematical blueprint](docs/README.md) with `./scripts/docs build`. The blueprint is available in HTML and PDF.

## Challenges

Some features and challenges of PDEs and their formalization

- **Highly sensitive to small changes.** Compare the two equations on the same domain.

  $$\partial_t u + u\cdot\nabla_x u = \epsilon\Delta_x u, \qquad x\in\Omega$$

  $$\partial_t u + u\cdot\nabla_x u = 0, \qquad x\in\Omega$$

- **Many notions of solutions for the same equation.** Weak, strong, classical, local, global.
- **Highly quantitative.** Inequalities and estimates play a central role.
- PDE analysts really like to use phrases like “It is classical to prove...” and “By the standard density argument...” while neither “classical” nor “standard” analysis can be easily found in textbooks.

## Our plan

Build a reusable Lean library for PDE analysis driven by research problems and curated by mathematicians.

- **Foundations (Toolkit)** cover function spaces, measure theory, functional analysis, harmonic analysis, and abstract ODE and PDE frameworks.
- **Research streams** include kinetic theory, elliptic theory, and fluid equations.
  - Framework-level tools, concepts, methods and results
  - Paper-specific results
- **Built from the most recent works backwards**
- **Unidirectional** dependency structure: Foundations → Framework → Paper

## Overview of PDEResLib

![Library structure showing the Toolkit foundations and PDE research streams](docs/figures/LIBRARY-STRUCTURE-2026-12-07.png)

## PDEResLib

PDEResLib is more than a passive collection of existing results:

- Fix gaps in papers: *To err is human*.
- Dependency graph
- Develop abstract settings applicable across research works
  - Modularize classical arguments in PDE analysis
  - Generalize existing settings
  - Unify different methods

### PDEResLib: Example of Abstraction

**Galerkin.** The abstract Galerkin method for linear problems provides a common pipeline for parabolic, first-order hyperbolic, second-order hyperbolic, and elliptic problems.

![Abstract Galerkin pipeline from a Gelfand triple to uniqueness, with problem classes and applications to Navier-Stokes, Euler, and numerical approximation](docs/figures/galerkin.png)

### Example: abstract parabolic ⇒ Navier-Stokes LWP

**Abstract.** For a Gelfand triple $V\subset H\subset V'$ and a bounded form $a(t;\cdot,\cdot)$ satisfying Gårding, the equation

$$u'+A(t)u=f$$

has a unique solution, with an energy bound. The slide uses the following abbreviated Lean notation.

```lean
structure ParabolicForm (G : GelfandTriple V H) (a : ℝ → V →L V →L ℝ) (M θ γ : ℝ) where
  bound   : ∀ t u v, |a t u v| ≤ M * ‖u‖ * ‖v‖
  garding : ∀ t v, θ * ‖v‖ ^ 2 - γ * ‖G.ι v‖ ^ 2 ≤ a t v v

theorem exists_unique_pointwiseSolution (G) (B : Basis G) (ha : ParabolicForm G a M θ γ)
    (hT : 0 < T) (hf : f ∈ L²(0,T;V')) (u₀ : H) :
    (∃ u, IsPointwiseSolution G a f u₀ T u) ∧ (uniqueness a.e.)
```

**Navier-Stokes.** Choose $V=H^{s+1}_\sigma$, $H=H^s_\sigma$ and the form

$$a(t;u,w)=\nu\langle\nabla u,\nabla w\rangle_{H^s}+\mathrm{Re}\langle(v(t)\cdot\nabla)u,w\rangle_{H^s}.$$

```lean
theorem linNS_existence ... := by
  obtain ⟨B⟩ := exists_solenoidalBasis hd       -- basis of H^{s+1}_σ
  have ha := parabolicForm_linNS hs hν hv hK    -- bound + Gårding
  obtain ⟨⟨u, hu⟩, -⟩ := exists_unique_pointwiseSolution (solenoidalTriple d s) B ha hT
    (memLp_zero_dual _) u₀
  ...
```

### PDEResLib: Example of Generalization

**Hypocoercivity: DMS and its generalization.** The generalized framework recovers the Dolbeault-Mouhot-Schmeiser theorem in the parity case. The figure tracks which hypotheses and proof steps carry over, including how the off-diagonal operator yields bounds without parity.

![The original DMS hypotheses, compensator, entropy, and decay theorem alongside the generalized operators and two kinetic equations](docs/figures/hypocoercivity.png)

### PDEResLib: Example of Unification

![Structure of the near-equilibrium theory in PDEResLib](docs/figures/NEAR-EQUILIBRIUM-STRUCTURE-2026-12-05.png)

## Statistics of PDEResLib

Lines of Lean code and declarations in the top-level directories of PDEResLib on December 8, 2026. Counts cover 1,689 tracked Lean files. LOC excludes blank lines and comment-only lines.

| Subdirectory | LOC | Declarations |
| --- | ---: | ---: |
| [`Toolkit`](PDEResLib/Toolkit/) | 174,000 | 11,957 |
| [`KineticTheory`](PDEResLib/KineticTheory/) | 138,718 | 7,102 |
| [`FluidEquations`](PDEResLib/FluidEquations/) | 19,946 | 1,289 |
| [`EllipticRegularity`](PDEResLib/EllipticRegularity/) | 15,150 | 686 |
| [`ConvexIntegration`](PDEResLib/ConvexIntegration/) | 12,746 | 1,475 |
| [`HyperbolicEquations`](PDEResLib/HyperbolicEquations/) | 9,883 | 776 |
| [`Galerkin`](PDEResLib/Galerkin/) | 3,694 | 115 |
| **Total** | **374,137** | **23,400** |

## Reusable Lean Library for PDE Analysis

**Problem-driven autoformalization**

- Curate a large number of target PDE analysis problems (undergrad, grad, research).
- Align PDEResLib with actual uses in target problems by exposing necessary definitions, lemmas, and theorems.
- Assumptions and statements of target problems are fixed while formalizing PDEResLib ($\mathcal L$).

$$
\begin{aligned}
\max_{\mathcal{L}}\quad & \mathrm{Reusability}(\mathcal{L}) \\
\text{s.t.}\quad & \text{Lean compiles}, \\
& \text{Target problems solved}.
\end{aligned}
$$

Reusability is measured by (1) transitive uses and (2) direct imports.

## Maximize Reusability by “Morphing” Proof Paths

![Proof-tree alignment across target problems](docs/figures/proof-alignment.png)

1. Decomposed proof trees → group high-similarity trees (rooted in different problems).
2. “Morph” the proof tree of low similarity to better match other trees, keeping the “morph” only if the proof remains valid and similarity improves.
3. Proof steps of “morphed” trees will be formalized into the library.

**Outcome:** reduced total number of declarations, increased reusability of declarations.

## Acknowledgment

<p align="center">
  <img src="docs/figures/ai-for-math-fund.png" alt="AI for Math Fund" width="60%">
</p>

Licensed under the [Apache License 2.0](LICENSE).
