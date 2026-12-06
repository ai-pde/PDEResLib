# Compressible Euler

Results on the compressible Euler equations, one folder per result. Every file compiles with no
`sorry` and uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
Namespace `FluidEquations.CompressibleEuler`. Incompressible Euler results are in
`../Incompressible/`.

```
lake build FluidEquations.Euler.Compressible.LocalExistence.EuclideanHs.All
```

---

## 1. `LocalExistence/EuclideanHs`: isentropic Euler in `Hˢ(ℝⁿ)` (built 2026-11-15)

Isentropic Euler with `p(ρ) = κρ^γ` (`κ > 0`, `γ > 1`). With the sound speed `c = √(p'(ρ))`, the
variable `σ = 2c/(γ − 1)` and `δ = (γ − 1)/2`, the equations become the symmetric system

  `∂ₜσ + u·∇σ + δσ div u = 0`,   `∂ₜu + (u·∇)u + δσ∇σ = 0`,

i.e. `∂ₜU + Σₖ Aₖ(U)∂ₖU = 0` for `U = (σ, u)`, `Aₖ(σ, u) = uₖ I + δσ(E_{0,k+1} + E_{k+1,0})`.
`Aₖ` is affine in `U`, so the result is a corollary of
`HyperbolicEquations.Quasilinear.quasilinear_localWellPosed` (no Moser estimates needed).

| File | Lines | Contents |
|---|---|---|
| [Coefficients.lean](LocalExistence/EuclideanHs/Coefficients.lean) | 92 | `eulerMatrix γ σ u k` (symmetric); `eulerCoeff γ σ̄ ū : AffineCoeff n (n+1)` around a constant state; `eulerCoeff_eval` (`A⁰ₖ + Σⱼ U'ⱼAʲₖ = Aₖ(Ū + U')`); the rows of `Aₖ(U)V` |
| [SoundSpeed.lean](LocalExistence/EuclideanHs/SoundSpeed.lean) | 279 | Pointwise classical equivalences for functions differentiable in `t` and in `x` at the point: `isEulerAt_iff_isSoundSystemAt` (conservative Euler with `ρ > 0` ⇔ the sound-speed system for `σ = soundVar ρ`), `isSoundSystemAt_iff_isEulerAt` (for `σ > 0` near the point, with `ρ = densityOf σ`), `isSoundSystemAt_iff_matrix` (⇔ `∂ₜU + Σₖ Aₖ(U)∂ₖU = 0`) |
| [FluidVariables.lean](LocalExistence/EuclideanHs/FluidVariables.lean) | 191 | **`isentropicEuler_fluidWellPosed`**: for data with `σ̄ + σ'₀ ≥ m₀ > 0`, on `T = c min(1, m₀)/(1 + ‖U₀‖)²`: `ρ = densityOf(σ̄ + σ')`, `u = ū + u'` solve conservative isentropic Euler classically at every point of `(0, T) × ℝⁿ` (`C¹` in `x`, continuous in `t` on `[0, T]`), with `σ̄ + σ' ≥ m₀/2`; unique among classical solutions with positive density whose perturbation is bounded and measurable in `Hˢ`. Helper `isEulerAt_iff_hasDerivAt` |
| [Maximal.lean](LocalExistence/EuclideanHs/Maximal.lean) | 88 | **`isentropicEuler_maximal`**: maximal time `T* > c/(1 + ‖U₀‖)`, solution on every `[0,T]`, `T < T*`, continuous into `Hˢ`; if `T* < ∞` then `‖U(t)‖_{Hˢ} ≥ c/(T* − t) − 1 → ∞`; on every `[0,T] ⊂ [0,T*)` where `σ̄ + σ' > 0`, `(ρ, u)` solves Euler classically; every classical fluid solution with positive density bounded in `Hˢ` lives on some `[0,T]`, `T < T*`, and coincides with it |
| [LocalWellPosed.lean](LocalExistence/EuclideanHs/LocalWellPosed.lean) | 45 | **`isentropicEuler_localWellPosed`**: for `Hˢ` perturbations `U'` of a constant state, `s > n/2 + 1`: existence on `[0, c/(1 + ‖U'₀‖)]`, bound `2‖U'₀‖ + 1`, continuity into `L²`, uniqueness among bounded solutions |
| [BKM.lean](LocalExistence/EuclideanHs/BKM.lean) | 54 | `isentropicEuler_exists_maximal`; **`isentropicEuler_bkm`**: if `T* < ∞` then `∫₀^{T*} ‖∇(σ', u')‖_∞ = ∞`; `isentropicEuler_eq_top_of_bounded` (persistence of regularity) |
| `All.lean` | 6 | |
| **Total** | **755** | |

Estimate: about 0.5k for the symmetric form (actual 0.41k); fluid form 0.2k on top of the generic
classical bridge in `HyperbolicEquations/SymmetricSystems/Quasilinear`.

Two forms are kept: `isentropicEuler_localWellPosed` (the symmetric system, `Hˢ` framework; the
form used by later analysis) and `isentropicEuler_fluidWellPosed` (classical solutions in the fluid
variables; the form to cite). The fluid theorem still measures data in sound-speed variables
(`σ(ρ₀) − σ̄ ∈ Hˢ`); stating it with `ρ₀ − ρ̄ ∈ Hˢ` needs composition (Moser) estimates.

## 2. Planned

Positivity of the density up to `T*` (transport of `σ` along the flow of `u`; currently the
fluid solution is stated on intervals where `σ̄ + σ' > 0`), finite propagation speed, smooth self-similar implosion
profiles, and implosion (blowup) theorems.
