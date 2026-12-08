# Kinetic theory

Foundations of collisional kinetic theory, built to support formalizations of the Landau and
Boltzmann finite-time blowup papers. Only Mathlib and pde_ai are imported, and only the modules
that are needed (no `import Mathlib`). Every file is meant to compile with no `sorry`, standard
axioms only, and lines of at most 100 characters.

Build with:

```
lake build KineticTheory.All
```

---

## 1. Layout

```
KineticTheory/
  Basic.lean                  -- velocity space, moments, collision invariants, Maxwellians
  PhaseSpace.lean             -- test functions, v·∇ₓ, E·∇ᵥ, density and current
  Landau/
    Basic.lean                -- Landau kernel Φ, A[f], b[f], the operator Q(f, g)
  Boltzmann/
    Basic.lean                -- σ-representation, collision kernels
    Geometry.lean             -- collision identities; the change of variables v ↦ v′
    Involution.lean           -- the pre/post-collisional exchange (v, v⋆) ↔ (v′, v⋆′)
    WeakForm.lean             -- the weak form Q(f, g) in cancellation form; truncation theorem
    CollisionAdjoint.lean     -- the adjoint Q*_F φ of g ↦ Q(F, g); ⟨Q(F, g), φ⟩ = ∫ g Q*_F φ
    Conservation.lean         -- conservation of mass, momentum, energy in weak form
    Cutoff/
      Basic.lean              -- Grad's angular cutoff; gain, loss, collision frequency; naive weak form
      StrongForm.lean         -- strong form Q⁺ − g L f = weak form
    NonCutoff/
      Basic.lean              -- angular singularity of order s ∈ (0, 1)
      Cancellation.lean       -- the cancellation lemma (ADVW Lemma 1, Remark 6, Corollary 2)
      KernelClasses.lean      -- angular tail bound, near-zero upper bound, forward support
      SignedForm.lean         -- weak form with a signed kinetic factor; assembly lemmas
      AngularMoments.lean     -- angular moments under the tail bound (He (2.9), (2.11), (2.13))
  AveragingLemma/
    Basic.lean                -- velocity averages; weak stationary transport
  Vlasov/
    Basic.lean                -- weak Vlasov equation; Coulomb field; Vlasov–Poisson
  Design-Note/                -- design notes and statement logs (not Lean)
  All.lean
```

Design notes: `Design-Note/Programme/PROGRAMME-2026-11-29.md` (non-cutoff Boltzmann foundation,
Bobylev and the cancellation lemma, spectral gap / coercivity for Boltzmann and Landau, AMUXY
trilinear estimates; decisions pending) with its statement logs `BOLTZMANN-*-STATEMENTS-*.tsv`, and the overnight report
`Design-Note/Programme/PROGRESS-REPORT-2026-11-29.pdf` (source `.tex` alongside).

## 2. Conventions

- Velocity space is `Vel d = EuclideanSpace ℝ (Fin d)`. Physical results take `d = 3`.
- A velocity distribution is `f : Vel d → ℝ`. Space and time variables are added by the
  equations that need them.
- The Landau kernel is `Φ(z) = |z|^{γ+2}(I − ẑ⊗ẑ)`, acting on vectors (`Landau.kernel γ z w`).
- A Boltzmann collision kernel is `B(z, σ) = Φ(|z|) b(⟪ẑ, σ⟫)` (`CollisionKernel`, with fields
  `kin` and `ang`). The Boltzmann operator is defined in weak form, in cancellation form
  (`weakCollision`, for test functions `φ ∈ W^{2,∞}` valued in a Banach space); under Grad's
  cutoff it equals the naive weak form `Cutoff.weakCollision` and the strong gain–loss form.

## 3. What is in place

| File | Contents |
|---|---|
| `Basic` | `Vel d`; `mass`, `momentum`, `energy`; `IsCollisionInvariant`; `maxwellian`; `divergence`. Positivity and mass of the Maxwellian; `log M` is a collision invariant. |
| `Equations/Landau/Basic` | `perpProj`, `kernel`, `kernelDiv`, `diffMatrix` (`A[f]`), `drift` (`b[f]`), `collision` (`Q(f, g)`). `Φ(z)z = 0`; `Φ(z)` is symmetric and positive semidefinite. |
| `Equations/Boltzmann/Basic` | `postVel`, `postVelStar`, `sphereMeasure`, `CollisionKernel`, `CollisionKernel.B`. Conservation of momentum and energy in a collision; `|v′ − v⋆′| = |v − v⋆|`. |
| `Equations/Boltzmann/Geometry` | `v′ − v`, `|v′ − v|² = |u|²(1 − cos θ)/2`, Bobylev's `ξ^± = postVel/postVelStar ξ 0 σ` and the phase identity. The change of variables `u ↦ (u + |u|σ)/2` on `{⟪u, σ⟫ > 0}` (Jacobian `2^{−d}(1 + ⟪û, σ⟫)`, image `{⟪ŵ, σ⟫ > 1/√2}`) as lintegral identities for `v ↦ v′` (ADVW §3) and `v⋆ ↦ v⋆′`, and Bochner forms for `v ↦ v′`. |
| `Equations/Boltzmann/Involution` | The pre/post-collisional exchange `∫∫∫ B H(v, v⋆, v′, v⋆′) = ∫∫∫ B H(v′, v⋆′, v, v⋆)` (lower-integral, image-measure and Bochner forms), via center-of-mass variables and the polar exchange `(u, σ) ↦ (|u|σ, û)`. |
| `Equations/Boltzmann/WeakForm` | Decision D2: `HasFiniteMomentumTransfer` (ADVW (10)), `CollisionKernel.angularTruncation` (`b 1_{θ > ε}`, linked to `angularTruncation`), `momentumTransfer` `M(z)`, `angularRemainder`, `remainderWeight`, `weakCollision` (cancellation form). Absolute convergence of the inner integrals; cutoff consistency `weakCollision = Cutoff.weakCollision` under Grad's cutoff; the truncation theorem `Cutoff.weakCollision (K.angularTruncation ε) → weakCollision` as `ε → 0⁺` (moment `f ⊗ g ∈ L¹((1 + |z|⁻¹) w(z))`, i.e. `L¹_{(γ+2s)⁺}` for AMUXY kernels; and `Φ(|z|)(|z| + |z|²)` from ADVW (10) alone). |
| `Equations/Boltzmann/Conservation` | `momentumTransferCrossSection` `Λ`; closed forms of `⟨Q(f, g), ⟪e, ·⟫⟩` and `⟨Q(f, g), |·|²⟩`; mass conserved for every `f, g`; momentum and energy for `Q(f, g) + Q(g, f)` and `Q(f, f)`. |
| `Equations/Boltzmann/Cutoff/Basic` | `IsGradCutoff`; `gain`, `collisionFreq`, `collision` (`Q = Q⁺ − g · L f`); the naive weak form `Cutoff.weakCollision` (`E`-valued). |
| `Equations/Boltzmann/Cutoff/StrongForm` | `∫ Q(f, g) φ = Cutoff.weakCollision` when the loss term converges absolutely; `= weakCollision` under Grad's cutoff. |
| `PhaseSpace` | `IsTestFunction`, `transportDeriv` (`v·∇ₓψ`), `forceDeriv` (`E·∇ᵥψ`), `density`, `current`. Shared by free transport, Vlasov and the averaging lemmas. |
| `AveragingLemma/Basic` | `velAverage` (`∫ f(x, v) φ(v) dv`). |
| `AveragingLemma/WholeSpace`, `Periodic` | Bouchut (2002), Prop. 1.1: `s` velocity derivatives and an `L²` source give `s/(1+s)` spatial derivatives, on `ℝ_t × ℝᵈ_x × ℝᵈ_v` and (stationary) on `𝕋ᵈ × ℝᵈ`. |
| `AveragingLemma/WeakSolutionBridge` | Weak solutions of free transport on `(0, T)` (`LinearCauchy.IsWeakSolution`) cut off in time satisfy the whole-space equation of Bouchut's estimate. |
| `TimeSpace` | `TimeSpace d` (time and space as one Euclidean space), `timeSpaceEquiv : ℝ × Vel d ≃L[ℝ] TimeSpace d` (measure preserving). |
| `Equations/Vlasov/Basic` | `IsTimeTestFunction`, `IsWeakVlasov` (`∂ₜf + v·∇ₓf + E·∇ᵥf = 0` weakly), `coulombField` (`κ \|S^{d−1}\|⁻¹ ∫ ρ(y)(x−y)/\|x−y\|ᵈ dy`, `\|S^{d−1}\| = UnitSphereArea.unitSphereArea d`), `IsWeakVlasovPoisson` (`κ = +1` plasma, `κ = −1` gravitation). |
| `Equations/Boltzmann/NonCutoff/Basic` | `IsNonCutoff K s`: the angular singularity `sin^{d−2}θ · b(cos θ) ≍ θ^{−1−2s}` on `(0, π/2]`, and `b(cos θ) = 0` for `θ > π/2`. |
| `Equations/Boltzmann/NonCutoff/Cancellation` | The cancellation lemma (ADVW Lemma 1, (27)–(28)) for a general measurable forward-supported kernel `B(|z|, cos θ)`, `d ≥ 2`: exact identity `∫∫ B_ε (f′ − f) = f ∗ S_ε` for each angular truncation, ADVW (27) as the limit `ε → 0⁺`, the form at fixed `v` (`f(v⋆′) − f(v⋆)`, AMUXY), integrability transfer `(v, σ) ↔ (v, θ)`; Remark 6 (`S = c|z|^γ`, `c ≥ 0` for `γ ≥ −d`); Corollary 2(1) for `f ∈ L¹₂`. |
| `Equations/Boltzmann/NonCutoff/KernelClasses` | `IsForwardSupported K` (`b(cos θ) = 0` for `θ > π/2`); `HasAngularTailBound K s C` (`b` measurable, `∫_x^π sin^{d−2}θ b(cos θ) dθ ≤ C x^{−2s}`, the weakest class used by He 2018 §2); `IsAngularUpperBoundNearZero K s` (upper bound on some `(0, θ₀]` + integrability on `(θ₀, π]`). Implications `IsNonCutoff → IsAngularUpperBoundNearZero → HasAngularTailBound` (`s > 0`), `IsNonCutoff → IsForwardSupported`; closure under smaller angular parts and angular truncations with the same constant. |
| `Equations/Boltzmann/NonCutoff/SignedForm` | `CollisionKernel.angularKernel` (`Φ ≡ 1`); `signedWeakCollision K Φ` (cancellation form, `Φ : ℝ → ℝ` signed, He's `F̃_pΦ_k`) and the naive `Cutoff.signedWeakCollision`; `= weakCollision` for `Φ = K.kin`, `= naive` under Grad's cutoff; absolute bound, additivity in `Φ`; truncation theorem; assembly lemmas (a bound for all truncations passes to `weakCollision` / `signedWeakCollision`). |
| `Equations/Boltzmann/NonCutoff/AngularMoments` | Under `HasAngularTailBound K s C`, `s < 1`, by layer-cake (`lintegral_Ioc_rpow_mul_le_of_tail`): `∫_0^y θ^a b ≲ C y^{a−2s}` (`a > 2s`); `∫ b min(\|v′−v\|², r²) dσ ≤ c C r^{2−2s}\|z\|^{2s}` with He (2.9)/(2.13) (small deviations) and (2.11) (large deviations, and `∫ b 1_{θ>ε} ≲ ε^{−2s}`), `c = angularMomentConst d s`; finite momentum transfer; `remainderWeight K z ≤ c C Φ(\|z\|) min(\|z\|², \|z\|^{2s})`; truncation theorems with moment `Φ(\|z\|)(\|z\| + \|z\|^{2s})`; assembly over the class (bounds for all cutoff forward-supported kernels with tail constant `C` pass to the limit). |

## 4. Fundamentals still to build (planned)

| Area | Content | Bottom-up |
|---|---|---|
| Maxwellian calculus | Momentum `ρu` and energy `ρ(\|u\|² + dθ)` of the Maxwellian; higher moments; translation and dilation; derivative bounds | 0.5–0.8k |
| Hydrodynamic fields | `(ρ, u, θ)` of `f`; the local Maxwellian `M_f`; projection onto the collision invariants | 0.8–1.2k |
| Entropy | `H(f) = ∫ f log f`; relative entropy; the Gibbs inequality (Maxwellian minimizer) | 0.6–1k |
| Free transport | `∂ₜf + v·∇ₓf`: characteristics, Duhamel formula, positivity, conservation of moments | 0.8–1.2k |
| Landau kernel calculus | `∇·Φ = −(d−1)\|z\|^γ z`; homogeneity; bounds on `A[f]` and `b[f]` by moments | 1–1.5k |
| Landau operator | Weak form; conservation laws; `Q(M, M) = 0`; the H-theorem | 1.5–2.5k |
| Linearized Landau | The operator around `μ`; its kernel is the collision invariants times `√μ` | 0.8–1.2k |
| Boltzmann collision geometry | ~~The pre/post-collisional change of variables~~ (done: `Equations/Boltzmann/Involution`); link to the ω-representation | 1.5–2.5k |
| Boltzmann weak-form identities | Symmetrizations; ~~`⟨Q(f, f), ψ⟩ = 0` for collision invariants~~ (done: `Equations/Boltzmann/Conservation`); `Q(M, M) = 0`; the H-theorem | 1–1.5k |
| Cutoff | ~~Strong form = weak form~~ (done: `Equations/Boltzmann/Cutoff/StrongForm`); collision frequency `ν ≍ ⟨v⟩^γ` against a Maxwellian; Grad's splitting `L = ν − K` | 1.5–2.5k |
| Non-cutoff | ~~Weak form well defined for `W^{2,∞}` test functions (cancellation of order `θ²` by azimuthal averaging)~~ (done: `Equations/Boltzmann/WeakForm`); ~~the cancellation lemma~~ (done); `Q(M, M) = 0` | 1.5–2.5k |
| **Total, collisional fundamentals** | | **≈11–17k** |

### Averaging lemmas (planned)

| Topic | Content | Bottom-up |
|---|---|---|
| Velocity slabs | `\|{v ∈ B_R : \|⟪v, e⟫ − a\| < ε}\| ≤ C_d R^{d−1} ε`, the nondegeneracy behind all averaging lemmas | 0.3–0.5k |
| `L²` averaging lemma | `v·∇ₓf = g` and `∂ₜf + v·∇ₓf = g` with `f, g ∈ L²` give `ρ_φ ∈ H^{1/2}`, via the Fourier transform in `x` (Mathlib Plancherel; pde_ai's Fourier `Hˢ` and the Sobolev bridges) | 1–1.5k |
| Sources with velocity derivatives | `g = ∂ᵥᵏ h` gives `H^{s}`, `s = 1/(2(1+k))` | 1–1.5k |
| `Lᵖ` averaging (DiPerna–Lions–Meyer) | Gain in `W^{s,p}` by interpolation (reuses `Toolkit/Besov`) | 1.5–2.5k |
| Compactness | Golse–Lions–Perthame–Sentis compactness; `L¹` version via equi-integrability (Golse–Saint-Raymond) | 1.5–2.5k |
| **Total** | | **≈5–8k** |

### Vlasov (planned)

| Topic | Content | Bottom-up |
|---|---|---|
| Characteristics | The flow of `ẋ = v, v̇ = E(t, x)` for Lipschitz `E`; it preserves phase-space volume (Liouville); `f(t) = f₀ ∘ Φ_{t}⁻¹` solves the Vlasov equation | 1–1.5k |
| Conservation | Mass, `Lᵖ` norms, momentum; energy for Vlasov–Poisson | 0.8–1.2k |
| Coulomb field | Bridge to pde_ai's Newtonian potential: `∇·E[ρ] = κρ`; bounds `‖E‖_∞ ≲ ‖ρ‖_∞^{1−1/d} ‖ρ‖_1^{1/d}` | 1–1.5k |
| Local well-posedness | Classical solutions of Vlasov–Poisson for smooth compactly supported data (fixed point on characteristics) | 2–3k |
| **Total** | | **≈5–7k** |

The Gaussian/Maxwellian calculus and the free-transport items correspond to items K7 and K8 of
the generic-tool plan. They live here rather than in `Toolkit`, since they are kinetic-specific.
