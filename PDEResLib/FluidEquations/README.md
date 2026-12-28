# Fluid equations

Formalized results on the equations of fluid dynamics, organized by equation and then by result,
so that later work can cite them by stable module and declaration names. Only Mathlib and pde_ai
are imported; no module imports `Galerkin.Tests.*` or `Problems.*`.

Build with:

```
lake build FluidEquations.All
```

Every file compiles with no `sorry`; the main theorems use only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). All lines are at most 100 characters.

---

## 1. Layout

Each result lives in its own folder with an `All.lean`. Future results on the same equation go in
new sibling folders. Euler and Navier–Stokes are organized the same way: first compressible or
incompressible, then the kind of result (`LocalExistence`, `SpectralMethod`, …), then one folder
per result.

```
FluidEquations/
  All.lean
  Euler/
    Compressible/
      LocalExistence/
        EuclideanHs/             -- isentropic Euler: local well-posedness in Hˢ(ℝⁿ)
          Coefficients.lean, SoundSpeed.lean, LocalWellPosed.lean, FluidVariables.lean,
          Maximal.lean, BKM.lean
    Incompressible/
      LocalExistence/
        LinearizedTorusHs/       -- linearized incompressible Euler in Hˢ(𝕋ᵈ)
          Leray.lean, Transport.lean, EnergyIdentity.lean, Existence.lean, Uniqueness.lean
        TorusHs/                 -- incompressible Euler: local well-posedness in Hˢ(𝕋ᵈ)
          Difference.lean, Space.lean, SolutionMap.lean, Existence.lean, Uniqueness.lean
  NavierStokes/
    Compressible/                -- (reserved; see its own README)
    Incompressible/
      LocalExistence/
        TorusHs/                 -- PDE theory: local well-posedness in Hˢ(𝕋ᵈ), uniform in ν
          Linearized.lean, Difference.lean, SolutionMap.lean, Existence.lean, Uniqueness.lean
      SpectralMethod/
        FourierGalerkinTorus/    -- numerical analysis: spectral convergence of Fourier–Galerkin
          Scheme.lean, Error.lean, Convergence.lean
  MHD/                           -- (reserved)
```

`NavierStokes/Incompressible/LocalExistence` holds PDE theory (existence and uniqueness of
solutions); `NavierStokes/Incompressible/SpectralMethod` holds numerical analysis (convergence of
discretizations).

The incompressible torus results are in the namespace `FluidEquations.IncompressibleTorus`. Functions live in pde_ai's
Fourier-side Sobolev spaces on the torus (`Toolkit/Sobolev/Torus`: `VHs d s`, `Solenoidal d s`).
Compressible Euler on `ℝⁿ` is in `FluidEquations.CompressibleEuler`, on `Hˢ(ℝⁿ)`
(`Toolkit/Sobolev/Euclidean`), as a corollary of the quasilinear theory in
`HyperbolicEquations/SymmetricSystems/Quasilinear`.

---

## 2. Main theorems

| Declaration | Folder | Meaning |
|---|---|---|
| `linEuler_existence`, `linEuler_uniqueness`, `linEuler_wellPosed` | `Euler/…/LocalExistence/LinearizedTorusHs` | The linearized incompressible Euler equations `∂ₜu + ℙ((v·∇)u) = f` with a given divergence-free drift `v` bounded in `Hˢ` (`s > d/2 + 1`) are well posed in `Hˢ_σ` |
| `euler_existence`, `euler_uniqueness`, `euler_localWellPosed` | `Euler/…/LocalExistence/TorusHs` | Local well-posedness of incompressible Euler in `Hˢ(𝕋ᵈ)`, with lifespan `c/(1 + ‖u₀‖_{Hˢ})` (Kato's two-norm scheme, `Hyperbolic/Kato/Basic.lean`) |
| `linNS_existence`, `linNS_uniqueness` | `NavierStokes/…/TorusHs` (`Linearized.lean`, `Difference.lean`) | The linearized Navier–Stokes equations, with a `ν`-uniform energy bound |
| `ns_existence`, `ns_uniqueness`, `ns_localWellPosed` | `NavierStokes/…/TorusHs` | Local well-posedness of incompressible Navier–Stokes in `Hˢ(𝕋ᵈ)`, lifespan uniform in `ν` |
| `fourierGalerkin_convergence` | `NavierStokes/…/FourierGalerkinTorus` | Spectral convergence of the Fourier–Galerkin semi-discretization of Navier–Stokes |
| `isentropicEuler_localWellPosed` | `Euler/Compressible/LocalExistence/EuclideanHs` | Local well-posedness of isentropic compressible Euler (`p = κρ^γ`) in sound-speed variables, for `Hˢ(ℝⁿ)` perturbations of a constant state, `s > n/2 + 1` |
| `isentropicEuler_fluidWellPosed` | `Euler/Compressible/…/EuclideanHs/FluidVariables.lean` | The same in the fluid variables: classical solutions `(ρ, u)` of conservative isentropic Euler with `ρ` bounded below, unique among classical solutions bounded in `Hˢ` |
| `isentropicEuler_maximal` | `Euler/Compressible/…/EuclideanHs/Maximal.lean` | Maximal solution, continuity in `Hˢ`, blowup alternative `‖U(t)‖_{Hˢ} → ∞` as `t → T* < ∞`; classical Euler wherever the density is positive |
| `isentropicEuler_bkm`, `isentropicEuler_eq_top_of_bounded` | `Euler/Compressible/…/EuclideanHs/BKM.lean` | Beale–Kato–Majda criterion and persistence of regularity for isentropic Euler |
| `isEulerAt_iff_isSoundSystemAt`, `isSoundSystemAt_iff_isEulerAt`, `isSoundSystemAt_iff_matrix` | `Euler/Compressible/…/EuclideanHs/SoundSpeed.lean` | Pointwise: conservative isentropic Euler with `ρ > 0` ⇔ the sound-speed system ⇔ `∂ₜU + Σₖ Aₖ(U)∂ₖU = 0` with the symmetric matrices `eulerMatrix` |

Supporting objects: `leray` (the Leray projector), `transport` (the transport operator `(v·∇)u`, with
Kato–Ponce-type bounds), the `L²` energy identity for `Hˢ`-valued primitives
(`ae_norm_sq_eq_of_primitive`), `solenoidalTriple` (the Gelfand triple `H^{s+1}_σ ⊂ Hˢ_σ`),
`eulerSpace` (the fixed-point space of Kato's scheme).

---

## 3. Provenance

The files are copies of `Galerkin/Tests/Problem104`–`Problem107` (which remain unchanged), with
problem numbers removed from all names. Each module docstring records its source file.

| Original | New |
|---|---|
| `Galerkin/Tests/Problem104/*` | `Euler/Incompressible/LocalExistence/LinearizedTorusHs/*` (`Energy` → `EnergyIdentity`) |
| `Galerkin/Tests/Problem105/*` | `Euler/Incompressible/LocalExistence/TorusHs/*` |
| `Galerkin/Tests/Problem106/*` | `NavierStokes/Incompressible/LocalExistence/TorusHs/*` (`Linear` → `Linearized`) |
| `Galerkin/Tests/Problem107/*` | `NavierStokes/Incompressible/SpectralMethod/FourierGalerkinTorus/*` (`Galerkin` → `Scheme`, `Main` → `Convergence`) |
| namespace `GalerkinTests`, `TorusSobolev.VHs` (Leray, transport) | `FluidEquations.IncompressibleTorus` |

| Original declaration | New declaration |
|---|---|
| `problem104_existence`, `problem104_uniqueness`, `problem104` | `linEuler_existence`, `linEuler_uniqueness`, `linEuler_wellPosed` |
| `IsSolution104`, `form104`, `rhs104`, `drift104`, `triple104` | `IsLinEulerSolution`, `linEulerForm`, `linEulerRhs`, `drift`, `solenoidalTriple` |
| `exists_basis104`, `hyperbolicForm104`, `isSolution104_of_pointwise` | `exists_solenoidalBasis`, `hyperbolicForm_linEuler`, `isLinEulerSolution_of_pointwise` |
| `problem105_existence`, `problem105_uniqueness`, `problem105` | `euler_existence`, `euler_uniqueness`, `euler_localWellPosed` |
| `IsSolution105`, `space105`, `l2emb105`, `ae_norm_sq_sub_le105`, `dist_le105` | `IsEulerSolution`, `eulerSpace`, `l2emb`, `ae_norm_sq_sub_le_euler`, `dist_le_euler` |
| `problem106_linear`, `problem106_linear_uniqueness` | `linNS_existence`, `linNS_uniqueness` |
| `problem106_existence`, `problem106_uniqueness`, `problem106` | `ns_existence`, `ns_uniqueness`, `ns_localWellPosed` |
| `IsSolution106`, `IsSolution106NS`, `form106`, `rhs106`, `viscForm106`, `transportForm106` | `IsLinNSSolution`, `IsNSSolution`, `linNSForm`, `linNSRhs`, `viscForm`, `transportForm` |
| `problem107` | `fourierGalerkin_convergence` |

Derived lemmas follow the same pattern (e.g. `drift104_apply` → `drift_apply`,
`form106_apply` → `linNSForm_apply`).

---

## 4. Sizes

| Folder | Lines |
|---|---|
| `Euler/Incompressible/LocalExistence/LinearizedTorusHs` | 1,163 |
| `Euler/Incompressible/LocalExistence/TorusHs` | 712 |
| `NavierStokes/Incompressible/LocalExistence/TorusHs` | 974 |
| `NavierStokes/Incompressible/SpectralMethod/FourierGalerkinTorus` | 960 |
| `Euler/Compressible/LocalExistence/EuclideanHs` | 755 |
| **Total** (with `All.lean` files) | **4,568** |
