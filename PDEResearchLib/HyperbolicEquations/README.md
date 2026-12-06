# Hyperbolic equations

Built 2026-11-15. Every file compiles with no `sorry` and uses only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). All lines are at most 100 characters. Only Mathlib
and pde_ai are imported, and only the modules that are needed (no `import Mathlib`). Nothing from
`Problems` or `Tests` is used.

Build with:

```
lake build HyperbolicEquations.All
```

This folder holds the theory of symmetric hyperbolic systems (track K5 of the blowup roadmap): the
linear theory with variable coefficients that may grow linearly, and the quasilinear local and
maximal theory on `ℝⁿ`. Generic functional analysis used here lives in `Toolkit` (semigroups,
spectral theory, Sobolev spaces), not in this folder.

---

## 1. Layout

```
HyperbolicEquations/
  SymmetricSystems/
    Linear/
      Basic.lean          systems, test functions, the operator on L²
      L2/                 energy identity, Friedrichs' lemma, generation    (batch 1, done)
      WeightedL2/         generation in weighted L²                          (batch 1, done)
      Hk/                 Hᵏ_w energy estimate, generation in Hᵏ and Hᵏ_w, stability   (done)
    FiniteSpeed.lean      finite speed of propagation (linear, (t,x)-dependent coefficients)
    Quasilinear/          ∂ₜU + Σ Aₖ(U) ∂ₖU = 0 on ℝⁿ                         (done)
      Basic, Energy, EnergyIdentity   the operator and the energy estimates
      LocalExistence/     Hˢ well-posedness, classical solutions, C([0,T]; Hˢ)
      Continuation/       maximal solution, blowup alternative, Beale–Kato–Majda
```

---

## 2. Linear symmetric hyperbolic systems (batch 1)

The system is `∂ₜU = L U`, `L U = −(Σₖ Aₖ(x) ∂ₖU + B(x) U)`, for `U : ℝⁿ → ℂᵐ`, with `Aₖ` smooth and
self-adjoint and `B` smooth. `Regular C` asks `‖∂Aₖ‖ ≤ C` and `‖B‖ ≤ C`, so `Aₖ` itself may grow
linearly (as in self-similar variables). Namespace `HyperbolicEquations`.

| File | Lines | Contents |
|---|---|---|
| [Linear/Basic.lean](SymmetricSystems/Linear/Basic.lean) | 276 | `SymmetricSystem n m`; `pd`, `IsTest`, `op`; the formal adjoint system (`A' = −A`, `B' = B* − div A`) and `Regular.adjoint`; `testToLp`, `dense_testDomain`; `preOp : L² →ₗ.[ℂ] L²` on test functions |
| [Linear/L2/EnergyIdentity.lean](SymmetricSystems/Linear/L2/EnergyIdentity.lean) | 178 | Green's formula `integral_inner_op`; **energy identity** `Re ⟪LU, U⟫ = Re ⟪(½ div A − B) U, U⟫` (`re_integral_inner_op_self`); `re_inner_preOp_le` |
| [Linear/L2/Friedrichs.lean](SymmetricSystems/Linear/L2/Friedrichs.lean) | 646 | **Friedrichs' lemma** (weak = strong), `mem_closure_of_weak`: if `⟪U, L'φ⟫ = ⟪F, φ⟫` for all test `φ`, then `U` is in the domain of the closure and `L̄U = F`. Mollify and cut off; the commutator stays bounded, and weak compactness finishes |
| [Linear/L2/Generation.lean](SymmetricSystems/Linear/L2/Generation.lean) | 240 | **Generation** `exists_c0Semigroup`: the closure of `L` generates a `C₀`-semigroup with `‖T t‖ ≤ e^{rate·t}`, `rate = (n/2 + 1)(n + 1)C`, by Lumer–Phillips; the range condition comes from Friedrichs for the adjoint system |
| [Linear/WeightedL2/Generation.lean](SymmetricSystems/Linear/WeightedL2/Generation.lean) | 294 | Weighted `L²(w dx)` with `‖Aₖ‖ ‖∇w‖ ≤ C w`: `V = w^{1/2} U` turns `L` into a symmetric system with a modified `B`; the semigroup is transported back (`exists_c0Semigroup_weighted`) |
| `All.lean` files | 9 | |
| **Total** | **1,643** | |

Generic pieces written for K5 were moved to Toolkit (2026-11-15), shrinking this folder from 2,011
to 1,590 lines:
- "dissipative modulo compact ⇒ finite-codimension stability":
  `Toolkit/Semigroup/Stability/DissipativeCompact.lean` (`C0Semigroup.exists_stable_splitting_of_dissipative`);
- vector-valued convolution and mollifiers (`Lᵖ` approximation): first
  `Toolkit/Sobolev/Euclidean/Mollifier.lean`; since 2026-11-26 the folder uses the canonical
  mollification framework `Toolkit/FunctionSpaces/Sobolev/Calculus/Mollification` (Mathlib's
  convolution `ρ_ε ⋆[lsmul ℝ ℝ, volume] U` with `ρ_ε = (PDEResLib.bumpOfRadius (Sp n) ε).normed
  volume`), which grew `L2/Friedrichs.lean` to 646 lines;
- transport of closed operators and semigroups through an isomorphism:
  `Toolkit/Semigroup/Perturbation/Conjugation.lean`; the map `L²(w dx) ≅ L²`: `Toolkit/Sobolev/Weighted/L2Iso.lean`.

### What was reused

| From | Used for |
|---|---|
| `Toolkit/Semigroup` | `C0Semigroup`, `exists_generator_eq_of_re_inner_le` (Lumer–Phillips) |
| `Toolkit/FunctionSpaces/Sobolev/Calculus/Mollification` (`bumpOfRadius`, Young, `Lᵖ` convergence, box kernel), pde_ai `EuclideanBallCutoff.cutoff` | Friedrichs' lemma |
| `Toolkit/Semigroup/Conjugation`, `Toolkit/Sobolev/Weighted/L2Iso` | Weighted generation |
| Mathlib | `LinearPMap` (closure, adjoint, `IsFormalAdjoint`), `Lp.dense_hasCompactSupport_contDiff`, integration by parts (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`), convolution API, `orthogonal_orthogonal_eq_closure` |

---

## 2b. Batch 2a: finite speed, weighted `Hᵏ` energy (built 2026-11-15)

| File | Lines | Main theorem |
|---|---|---|
| [FiniteSpeed.lean](SymmetricSystems/FiniteSpeed.lean) | 568 | **`eq_zero_on_cone`**: for `∂ₜU + Σₖ Aₖ(t,x)∂ₖU + B(t,x)U = 0` (`Aₖ` symmetric on a real inner product space, `C¹` solution on `[0,T] × ℝⁿ`), if `U(0) = 0` on `‖x − x₀‖ ≤ R` and `c` bounds the characteristic speeds (`|Σ νₖ⟨Aₖξ,ξ⟩| ≤ c‖ξ‖²`, `‖ν‖ ≤ 1`) on the cone, then `U = 0` on the cone `‖x − x₀‖ ≤ R − ct`. Weighted energy `∫ ψ((R−ct)² − ‖x−x₀‖²)|U|²`, integration by parts, Grönwall |
| [Quasilinear/LocalExistence/DomainOfDependence.lean](SymmetricSystems/Quasilinear/LocalExistence/DomainOfDependence.lean) | 257 | **`IsSolutionOn.pointwise_eq_on_cone`**: two quasilinear solutions with equal data on a ball agree on the cone (speed bounded by the first solution's characteristic speeds) |
| [Linear/Hk/Energy.lean](SymmetricSystems/Linear/Hk/Energy.lean) | 370 | **`SymmetricSystem.exists_re_hkInner_op_le`**: `Re⟨LU,U⟩_{Hᵏ_w} ≤ ω‖U‖²_{Hᵏ_w}` for test `U`, coefficients with bounded derivatives up to order `k` (`Aₖ` may grow linearly), weight compatible with `A` |

### Batch 2b: generation in `Hᵏ` and `Hᵏ_W` (built 2026-11-16)

| File | Lines | Main theorem |
|---|---|---|
| [Linear/Hk/Basic.lean](SymmetricSystems/Linear/Hk/Basic.lean) | 101 | `preOpHk` (L on test functions as an operator on `Hᵏ_W`), `Hk` (unweighted), `toL2one` |
| [Linear/Hk/Mollifier.lean](SymmetricSystems/Linear/Hk/Mollifier.lean) | 655 | Mollifier on `Hᵏ` (self-adjoint contraction, gains a derivative, `→ id`), cutoffs `χ_R` with `‖Dʲχ_R‖ ≲ R^{−j}` |
| [Linear/Hk/Friedrichs.lean](SymmetricSystems/Linear/Hk/Friedrichs.lean) | 1193 | **`mem_closure_preOpHk`**: weak solutions `LU = F` with `U, F ∈ Hᵏ` lie in the domain of the `Hᵏ`-closure (mollify and cut off; `‖Lψ‖_{Hᵏ}` bounded uniformly) |
| [Linear/Hk/Generation.lean](SymmetricSystems/Linear/Hk/Generation.lean) | 1084 | **`exists_c0Semigroup_hk`**: the `Hᵏ`-closure of `L` generates a `C₀`-semigroup with `‖T(t)‖ ≤ e^{ωt}` (Lumer–Phillips; range via the bounded regularizations `J_ε χ_R L χ_R J_ε`, uniformly dissipative, a weak limit, and Friedrichs) |
| [Linear/Hk/Weighted.lean](SymmetricSystems/Linear/Hk/Weighted.lean) | 551 | **`exists_c0Semigroup_hkw`** (weights with `‖A‖‖Dʲ log W‖ ≤ C`, by `√W`-conjugation) and **`exists_stable_splitting_hkw`**: from `Re⟨LU,U⟩_{Hᵏ_W} ≤ −λ‖U‖² + K‖χU‖²_{H^{k−1}_W}` on test functions, finite-codimension stability at every rate `ω' > −λ` (compact `J` from Rellich) |

Batch 2b estimate: 1.5–2.5k; actual 3.6k plus 0.1k in `Toolkit/Semigroup`
(`Stability/DissipativeCore`, `Approximation/ResolventApprox`). With batch 2b, K5 is complete.

---

## 3. Quasilinear systems on `ℝⁿ`

The system `∂ₜU + Σₖ Aₖ(U) ∂ₖU = 0` with affine coefficients `Aₖ(U) = A⁰ₖ + Σⱼ Uⱼ Aʲₖ`
(`AffineCoeff`: real symmetric matrices), for real `U : ℝⁿ → ℝᵐ` in `Hˢ`, `s > n/2 + 1`. Isentropic
compressible Euler in sound-speed variables has this form (a constant background state is absorbed
into `A⁰`). Namespace `HyperbolicEquations.Quasilinear`; fields are elements of the Bessel potential
space `𝐇[n, m] s = BesselPotentialSpace (Sp n) (EuclideanSpace ℂ (Fin m)) s 2`
(`Toolkit/FunctionSpaces/Sobolev/Bessel`, built on Mathlib's `MemSobolev`), real fields those of
`𝐇ᵣ[n, m] s` (`BesselPotentialSpace.realSubmodule`); both notations are scoped in the namespace.
`pointwise` values use the continuous representative `BesselPotentialSpace.toZeroAtInfty`.

### Main theorems

| Theorem | File | Statement |
|---|---|---|
| `quasilinear_localWellPosed` | `LocalExistence/Uniqueness` | Solution `u ∈ L^∞(0,T; Hˢ) ∩ C([0,T]; L²)` on `T = c/(1 + ‖u₀‖)` (identity `u(t) = u₀ − ∫₀ᵗ Σ Aₖ(u)∂ₖu` in `H^{s−1}` for a.e. `t`), bound `2‖u₀‖ + 1`, unique among bounded solutions |
| `quasilinear_classicalWellPosed` | `LocalExistence/Classical` | For every `T ≤ c/(1 + ‖u₀‖)`: the pointwise values `U(t,x)` are `C¹` in `x`, continuous in `t`, differentiable in `t` on `(0,T)` and solve the system at every point; `|U(t) − U(0)| ≤ K(1 + ‖u₀‖)² t`; unique among classical solutions bounded in `Hˢ` |
| `IsSolutionOn.continuousOn`, `.hasDerivWithinAt` | `LocalExistence/Continuity` | Solutions are in `C([0,T]; Hˢ) ∩ C¹([0,T]; H^{s−1})`; energy inequality `‖w(t)‖² ≤ e^{(2CR+1)t}‖w(0)‖²` (`norm_sq_le`) |
| `IsMaximalSolution.lintegral_lipNorm_eq_top`, `.eq_top_of_bounded` | `Continuation/BKM` | **Beale–Kato–Majda**: if `T* < ∞` then `∫₀^{T*} ‖∇U(t)‖_∞ dt = ∞`; if the solution stays bounded in `H^{s₀}` for some `n/2+1 < s₀ ≤ s` then `T* = ∞` (the maximal time does not depend on `s`) |
| `quasilinear_maximal` | `Continuation/Maximal` | Maximal time `T* ∈ (c/(1+‖u₀‖), ∞]` and a solution on every `[0,T]`, `T < T*`, continuous into `Hˢ`; every solution with the same data lives on some `[0,T]`, `T < T*`, and agrees with it; if `T* < ∞` then `‖w(t)‖_{Hˢ} ≥ c/(T* − t) − 1 → ∞` |

`IsSolutionOn a hs T w` (`LocalExistence/Solution`) is the solution class at every time: bounded and
measurable, with the identity in `H^{s−1}` for every `t ∈ [0,T]`. It is equivalent to being a classical
solution bounded in `Hˢ`, and it supports restarting (`shift`), time reversal (`reverse`, with
coefficients `−Aₖ`, `AffineCoeff.neg`) and gluing (`glue`).

### Files

| File | Lines | Contents |
|---|---|---|
| [Basic.lean](SymmetricSystems/Quasilinear/Basic.lean) | 313 | `AffineCoeff`, `matMap`, `opConst`, `opVar`, `quasiOp` (`u ↦ Σₖ Aₖ(v)∂ₖu : H^{r+1} → Hʳ`), `opVarL2`; bounds, compatibility between levels, preservation of real fields |
| [Energy.lean](SymmetricSystems/Quasilinear/Energy.lean) | 656 | **Energy estimates**: `|Re⟨Σ Aₖ(v)∂ₖw, w⟩_{L²}| ≤ C‖v‖_{Hˢ}‖w‖²` (Fourier-side symmetrization) and `Re⟨Σ Aₖ(v)∂ₖw, w⟩_{Hˢ} ≥ −C‖v‖‖w‖²` (Kato–Ponce) |
| [EnergyIdentity.lean](SymmetricSystems/Quasilinear/EnergyIdentity.lean) | 152 | `L²` energy identity for `Hˢ`-valued primitives |
| [LocalExistence/Linear.lean](SymmetricSystems/Quasilinear/LocalExistence/Linear.lean) | 397 | The linearized problem: existence via the abstract Galerkin theorem on `H^{s+1}_ℝ ⊂ Hˢ_ℝ` with the energy bound; uniqueness by Grönwall |
| [LocalExistence/Space.lean](SymmetricSystems/Quasilinear/LocalExistence/Space.lean) | 164 | `l2emb`, `ballL2`, measurability of lifts |
| [LocalExistence/Difference.lean](SymmetricSystems/Quasilinear/LocalExistence/Difference.lean) | 183 | Difference estimate for two linearized solutions |
| [LocalExistence/SolutionMap.lean](SymmetricSystems/Quasilinear/LocalExistence/SolutionMap.lean) | 83 | The solution map on `X_{T,R}` |
| [LocalExistence/Existence.lean](SymmetricSystems/Quasilinear/LocalExistence/Existence.lean) | 186 | `IsQuasiSolution`; `quasi_existence` (Kato's two-norm scheme, `Toolkit/Kato`) |
| [LocalExistence/Uniqueness.lean](SymmetricSystems/Quasilinear/LocalExistence/Uniqueness.lean) | 96 | `quasi_uniqueness`, `quasilinear_localWellPosed` |
| [LocalExistence/Pointwise.lean](SymmetricSystems/Quasilinear/LocalExistence/Pointwise.lean) | 185 | `pointwise`, `fderiv_pointwise_apply`, `AffineCoeff.eval`, `classicalOp`, `pointwise_quasiOp`, `IsClassicalSolution` |
| [LocalExistence/Classical.lean](SymmetricSystems/Quasilinear/LocalExistence/Classical.lean) | 407 | `Hˢ` solutions are classical and conversely; `quasilinear_classicalWellPosed` |
| [LocalExistence/Solution.lean](SymmetricSystems/Quasilinear/LocalExistence/Solution.lean) | 369 | `IsSolutionOn`; equivalence with classical solutions; local existence, uniqueness; `shift`, `reverse`, `glue` |
| [LocalExistence/Continuity.lean](SymmetricSystems/Quasilinear/LocalExistence/Continuity.lean) | 229 | Energy inequality; weak continuity; continuity into `Hˢ`; `C¹` into `H^{s−1}` |
| [Continuation/Maximal.lean](SymmetricSystems/Quasilinear/Continuation/Maximal.lean) | 153 | `quasilinear_maximal` |
| [Continuation/LipNorm.lean](SymmetricSystems/Quasilinear/Continuation/LipNorm.lean) | 118 | `lipNorm` (`‖∇U‖_∞`): bounded by `‖v‖_{Hˢ}`, level-independent, continuous along solutions |
| [Continuation/BlockEnergy.lean](SymmetricSystems/Quasilinear/Continuation/BlockEnergy.lean) | 1008 | Energy of one dyadic block: `E_j(t) ≤ E_j(0) + ∫₀ᵗ (C‖∇U‖_∞ E_j + 2 c_j √E_j)` (symmetric term by integration by parts, `c_j` the block commutators) |
| [Continuation/TameEnergy.lean](SymmetricSystems/Quasilinear/Continuation/TameEnergy.lean) | 691 | **Tame energy inequality** `‖w(t)‖_{Hˢ} ≤ C‖w(0)‖ exp(C ∫₀ᵗ ‖∇U‖_∞)` (commutator estimate in `B^s_{2,2}`, Cauchy–Schwarz, Grönwall) |
| [Continuation/BKM.lean](SymmetricSystems/Quasilinear/Continuation/BKM.lean) | 152 | `IsMaximalSolution` (existence, uniqueness); **BKM criterion** `T* < ∞ ⇒ ∫₀^{T*} ‖∇U‖_∞ = ∞`; persistence: bounded in `H^{s₀}` ⇒ global |
| `All.lean` | 19 | |
| **Total** | **5,805** | plus `Toolkit/FunctionSpaces/Sobolev/Bessel` (`Real`, `VectorField`, `Products`, `Embeddings`, `Identification/Besov`) and `Toolkit/Besov/Paraproduct` (2,591) |

### How the proofs go

- **Existence and uniqueness** mirror the library's incompressible Euler on the torus. With no
  divergence-free condition the `L²` term `Re⟨Σ Aₖ(v)∂ₖw, w⟩` does not cancel; it is bounded by
  `‖∇v‖_∞‖w‖²`, absorbed into the lifespan for existence and handled by Grönwall for uniqueness.
- **Classical solutions.** `u₀ − ∫₀ᵗ Σ Aₖ(u)∂ₖu` is continuous into `H^{s−1}` and lies in the closed
  `Hˢ`-ball at every time; interpolation gives continuity into `H^{s'}`, `s' < s`, so the integrand is
  continuous with values in `C₀` and the fundamental theorem of calculus applies pointwise.
- **Continuity in `Hˢ`.** The energy inequality (from `lin_existence` and `lin_uniqueness`) gives
  `limsup ‖w(t)‖ ≤ ‖w(t₀)‖` from the right after `shift`, and from the left after `reverse`; with
  weak continuity this gives norm convergence.
- **Beale–Kato–Majda.** Apply `Δ_j` to the system: `∂_tΔ_jU + Σ A_k(U)∂_kΔ_jU = Σ A^{j'}_k[U_{j'}, Δ_j]∂_kU`. The symmetric term gives `C‖∇U‖_∞‖Δ_jU‖²`, the commutators are estimated in `B^s_{2,2}` by `Toolkit/Besov/Paraproduct` (`‖∇U‖_∞‖U‖_{B^s}`), and `B^s_{2,2} = Hˢ` (`Sobolev/Bessel/Identification/Besov`); Grönwall gives the tame bound, and the blowup bound of `quasilinear_maximal` gives the criterion.
- **Maximal solution.** `T*` is the supremum of solution lengths; solutions agree by uniqueness, and
  a solution on `[0,T]` extends by `c/(1 + ‖w(T)‖)` (restart and `glue`), which gives the blowup
  bound.

### Estimates versus actual

| Part | Estimate | Actual |
|---|---|---|
| Local well-posedness (with `VectorField`) | 2–2.6k | 2.8k |
| Classical solutions (with `Representative`) | 0.8k | 0.72k |
| Continuity, maximal solution, blowup alternative | 1.4–1.8k bottom-up | 0.76k (`Solution`, `Continuity`, `Maximal`) |
| BKM with general-`Lᵖ` paraproducts | 2.6–3k bottom-up (3.2–4.5k calibrated) | 4.83k (paraproducts 2.59k, bridge 0.2k, energy and BKM 1.98k, Euler 0.05k) |

Not yet included: coefficients that are not affine in `U` (needs Moser estimates, which the
paraproduct layer now supports).

---

## 4. Planned

- **Euler domain of dependence**: corollary of `IsSolutionOn.pointwise_eq_on_cone` with speed
  `|u| + c`.
- **Isentropic compressible Euler**: done (2026-11-15) as a corollary of
  `quasilinear_localWellPosed`, in `FluidEquations/Euler/Compressible/LocalExistence/EuclideanHs`.
- **Quasilinear follow-ups**: Moser estimates for non-affine coefficients.
