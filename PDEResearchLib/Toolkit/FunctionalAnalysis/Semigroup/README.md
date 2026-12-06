# Strongly continuous semigroups (batches 1 and 2)

Built 2026-11-14. Every file compiles with no `sorry` and uses only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). All lines are at most 100 characters. Only Mathlib
and pde_ai are imported, and only the modules that are needed (no `import Mathlib`).

Build with:

```
lake build Toolkit.Semigroup.All
```

pde_ai already had contraction semigroups over ℝ (`PDE/Background/FunctionalAnalysis/`:
`ContractionSemigroup`, `SemigroupGenerator`, `SemigroupLaplaceTransform`, `StoneTheorem`) and
Picard–Duhamel mild solutions for contraction families (`PDE/Methods/Semigroup/`). This folder
generalizes to `C₀`-semigroups with `‖T t‖ ≤ M e^{ωt}` over `ℝ` or `ℂ`, and adds the generation
theorems, perturbation theory, and the inhomogeneous and semilinear problems. The pde_ai
contraction semigroups and Stone groups embed through bridge theorems; nothing there is reproved.

---

## 0. Layout (reorganized 2026-11-16)

```
Toolkit/Semigroup/
  Basic, Generator, Resolvent        core: C₀-semigroups, the generator, the resolvent
  Generation/      HilleYosida (general M), PseudoResolvent, LumerPhillips
  Perturbation/    Bounded, Compact (Voigt), Conjugation
  Approximation/   ResolventApprox, TrotterKato (Trotter–Kato theorem), ProductFormula (Chernoff, Trotter)
  CauchyProblem/   Inhomogeneous (u' = Au + f), Semilinear (u' = Au + F(u))
  Spectral/        Bridge (spectrum of the generator), Inclusion (e^{tσ(A)} ⊆ σ(T t))
  Stability/       CompactPerturbation, DissipativeCompact, DissipativeCore
  Constructions/   Exponential (exp(tB)), IsometryGroup (Stone), Multiplication (e^{tm} on L²)
```

Module names are `Toolkit.Semigroup.<Folder>.<File>`; all declarations stay in the namespace
`C0Semigroup`. Total 5,364 lines (with `All.lean`).

## 1. What is in this folder

| File | Lines | Contents |
|---|---|---|
| [Basic.lean](Basic.lean) | 224 | `C0Semigroup 𝕜 X`; `IsBound T M ω`; **exponential bound** `exists_isBound` (Banach–Steinhaus); joint continuity of `(t, x) ↦ T t x`; rescaling `e^{−μt} T t`; bridge `ofContraction` from pde_ai |
| [Generator.lean](Generator.lean) | 331 | The generator as a Mathlib `LinearPMap`; `T t D(A) ⊆ D(A)`, `A T t = T t A`; `d/dt T t x = T t A x`; `T t x − x = ∫₀ᵗ T s A x ds`; `∫₀ᵗ T s x ds ∈ D(A)`; **`D(A)` dense**; **`A` closed**; bridge to pde_ai's contraction generator |
| [Resolvent.lean](Resolvent.lean) | 443 | `R(λ) = ∫₀^∞ e^{−λt} T t dt` for `λ > ω`; `(λ − A) R(λ) = 1`, `R(λ)(λ − A) = 1`; `‖R(λ)ⁿ‖ ≤ M/(λ − ω)ⁿ`; resolvent identity; **a semigroup is determined by its generator** |
| [Generation/HilleYosida.lean](Generation/HilleYosida.lean) | 856 | **Hille–Yosida** with general constant: `HYPowerConditions A M ω` (dense domain, `‖R(λ)ⁿ‖ ≤ M/(λ−ω)ⁿ`) ⇔ `A` generates `T` with `‖T t‖ ≤ M e^{ωt}` (`generates_iff_hyPowerConditions`); the `M = 1` form `HYConditions` / `generates_iff` derived from it |
| [Generation/PseudoResolvent.lean](Generation/PseudoResolvent.lean) | 205 | A pseudo-resolvent with power bounds and one dense range is the resolvent of a generator (`exists_resolvent_eq_of_pseudoResolvent`) |
| [Generation/LumerPhillips.lean](Generation/LumerPhillips.lean) | 187 | **Lumer–Phillips** in Hilbert space (dissipativity plus one range condition; density of `D(A)` is proved, not assumed); generators of quasi-contractions are dissipative |
| [Perturbation/Bounded.lean](Perturbation/Bounded.lean) | 498 | **Bounded perturbation:** `A + B` generates `S` with `‖S t‖ ≤ M e^{(ω+M‖B‖)t}`, and `S t x = T t x + ∫₀ᵗ T(t−s) B S s x ds` |
| [CauchyProblem/Inhomogeneous.lean](CauchyProblem/Inhomogeneous.lean) | 402 | `u' = Au + f`: mild solution, continuity, **classical regularity** for `x ∈ D(A)` and `f ∈ C¹`, **uniqueness** (classical = mild) |
| [CauchyProblem/Semilinear.lean](CauchyProblem/Semilinear.lean) | 466 | `u' = Au + F(u)` with `F` Lipschitz on balls: local existence with a time uniform on balls, uniqueness, **maximal solution and blowup alternative** |
| [Constructions/Exponential.lean](Constructions/Exponential.lean) | 91 | `exp(tB)` for bounded `B` (generator `B` on all of `X`, `‖exp(tB)‖ ≤ e^{t‖B‖}`) |
| [Constructions/IsometryGroup.lean](Constructions/IsometryGroup.lean) | 73 | Bridge from pde_ai's Stone isometry groups, with generator equal to `A` exactly |
| [Constructions/Multiplication.lean](Constructions/Multiplication.lean) | 418 | Multiplication semigroup `e^{tm}` on `L²(μ)` for a symbol with `Re m ≤ ω`: `‖T t‖ ≤ e^{ωt}`, **`D(A) = {f : mf ∈ L²}`, `Af = mf`** |
| [All.lean](All.lean) | 10 | Imports everything above |
| **Total** | **3,900** | |

Imports between the files: `Generator` → `Basic`; `Resolvent` → `Generator`; `HilleYosida` →
`Resolvent`; `LumerPhillips` → `HilleYosida`; `Perturbation` → `Resolvent`; `Inhomogeneous` →
`Generator`; `Semilinear` → `Basic`; `Examples` → `LumerPhillips`; `Multiplication` → `Generator`.

---

## 2. Conventions

- **Scalars.** `[RCLike 𝕜] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]`. The
  operators are `𝕜`-linear; derivatives and Bochner integrals in `t` use the real structure. For
  `𝕜 = ℂ` the real structure is automatic; for `𝕜 = ℝ` the same instance is used twice.
- **Time.** `T : ℝ → X →L[𝕜] X`; values for `t < 0` are not constrained, and every statement
  quantifies over `t ≥ 0`.
- **Bounds.** `T.IsBound M ω` means `‖T t‖ ≤ M e^{ωt}` for `t ≥ 0`. Hille–Yosida and
  Lumer–Phillips are stated for `M = 1`.
- **Generator.** `T.generator : X →ₗ.[𝕜] X`, with domain `{x | ∃ y, T.HasGenAt x y}` and
  `HasGenAt x y` meaning `h⁻¹(T h x − x) → y` as `h ↓ 0`. `T.generator = A` is equality of
  partial linear maps, including domains.
- **Resolvent.** Real `λ > ω` only (complex `λ` belongs to batch 2).

---

## 3. Main statements

- `exists_isBound`: every `C₀`-semigroup on a Banach space has `‖T t‖ ≤ M e^{ωt}`, `M ≥ 1`.
- `dense_domain`, `isClosed_generator`, `hasDerivAt_apply`, `sub_eq_integral`,
  `generator_integral`.
- `resolventCLM`, `smul_sub_generator_resolvent`, `resolvent_smul_sub_generator`,
  `norm_resolventCLM_pow_le`, `resolvent_sub_resolvent`, `eq_of_generator_eq`.
- `generates_iff A ω`: `(∃ T, T.generator = A ∧ T.IsBound 1 ω) ↔ HYConditions A ω` (dense
  domain; `(λ − ω)‖x‖ ≤ ‖λx − Ax‖`; `λ − A` onto, for all real `λ > ω`).
- `exists_generator_eq_of_re_inner_le` (Lumer–Phillips): in Hilbert space, `re⟪Ax, x⟫ ≤ ω‖x‖²` and `Ran(λ₀ − A) = X` for one `λ₀ > ω`
  give a semigroup with `‖T t‖ ≤ e^{ωt}`.
- `exists_perturbation`: bounded perturbations, with the variation-of-constants formula.
- `mild_classical`, `eq_mild_of_classical`: the inhomogeneous Cauchy problem.
- `exists_isMildSolution`, `IsMildSolution.eqOn`, `exists_maximal`: the semilinear problem and
  the blowup alternative.
- `ofBounded`, `ofIsometryGroup_generator`, `ofMultiplier_mem_domain_iff`,
  `ofMultiplier_generator_ae`: the examples.

---

## 4. What was reused

| From | Used for |
|---|---|
| pde_ai `ContractionSemigroup`, `SemigroupGenerator` | Bridge `ofContraction`; the generator bridge is `rfl`. Proof patterns for `Generator.lean`. |
| pde_ai `StoneTheorem` | Bridge `ofIsometryGroup`; its Yosida scheme is the template for Hille–Yosida |
| pde_ai `Duhamel.TimeDependent` (`exists_mildSolution_td`, `eqOn_of_eq_add_integral`, `continuousOn_duhamelForcing`) | Semilinear existence and uniqueness, the perturbation semigroup, continuity of Duhamel terms (via a clamped, rescaled real family `K⁻¹ T(clamp s)`) |
| pde_ai `Gronwall.le_mul_exp_of_hasDerivAt_le_Icc` | The perturbation bound |
| Mathlib | `banach_steinhaus`, `continuousLinearMapOfTendsto`, `LinearPMap`, `NormedSpace.exp` and `hasDerivAt_exp_smul_const`, FTC and dominated convergence, `ContractingWith` (Lumer–Phillips range continuation), the `Lp` API and Hölder (`MemLp.mul`), `TendstoInMeasure.exists_seq_tendsto_ae'` |

Local re-proofs, for the record:
- `HilleYosida` has Banach-space versions of two density lemmas from `StoneTheorem`, which are
  stated only for real inner product spaces.
- `HilleYosida` proves `‖exp (s K)‖ ≤ M e^{sc}` from power bounds `‖K ^ k‖ ≤ M c ^ k` for the
  `ℝ`-linear operator algebra (under a local normed `ℚ`-algebra instance); `Examples` proves
  `‖exp K‖ ≤ e^{‖K‖}` for the `𝕜`-linear one.
- pde_ai's `L2Mul.mulCLM` covers only real multipliers on real `L²`, so `Multiplication` builds
  its own `𝕜`-valued `mulL2` on Mathlib's Hölder inequality.

---

## 5. Batch 2: spectrum and finite-codimension stability (complex scalars)

Built on `Toolkit/SpectralTheory` (batch S1 and `QuasiCompact`).

| File | Lines | Contents |
|---|---|---|
| [Spectral/Bridge.lean](Spectral/Bridge.lean) | 253 | Complex rescaling `cRescale T z = e^{−zt} T t` (generator `A − z`); `Re z > ω` lies in the resolvent set of the generator, with `R(z) = ∫₀^∞ e^{−zt} T t dt` and `‖R(z)‖ ≤ M/(Re z − ω)`; agreement with batch 1 for real `z`; `σ(A) ⊆ {Re z ≤ ω}` |
| [Spectral/Inclusion.lean](Spectral/Inclusion.lean) | 185 | `z ∈ σ(A) ⇒ e^{tz} ∈ σ(T t)`; eigenvectors of `A` are eigenvectors of `T t` |
| [Perturbation/Compact.lean](Perturbation/Compact.lean) | 96 | **Voigt:** `A + K` with `K` compact generates `S` with `S t − T t` compact |
| [Stability/CompactPerturbation.lean](Stability/CompactPerturbation.lean) | 491 | **Finite-codimension stability** (`exists_stable_splitting`): for `ω' > ω`, a finite-rank projection `P` commuting with `S`, `ran P ⊆ D(A)`, `‖S t x‖ ≤ C e^{ω' t}‖x‖` on `ker P`; the spectrum with `Re z > ω'` is a finite set of eigenvalues |
| [Stability/DissipativeCompact.lean](Stability/DissipativeCompact.lean) | 145 | **Dissipative modulo compact** (Hilbert space): `Re ⟪Ax, x⟫ ≤ ω‖x‖²` gives `‖T t‖ ≤ e^{ωt}` (`isBound_of_re_inner_le`); from `Re ⟪Ax, x⟫ ≤ −λ‖x‖² + ‖Jx‖²` with `J` compact, `A = (A − K) + K` with `K` compact and `‖e^{t(A−K)}‖ ≤ e^{(−λ+ε)t}` (`exists_dissipative_compact_split`), hence finite-codimension stability at every rate `ω' > −λ` (`exists_stable_splitting_of_dissipative`) |
| [Stability/DissipativeCore.lean](Stability/DissipativeCore.lean) | 68 | The dissipative-modulo-compact splitting from an energy inequality on a **core**: if the generator is the closure of `P`, the inequality on `D(P)` suffices (`exists_stable_splitting_of_dissipative_core`; used for weighted `Hᵏ` in K5) |
| [Approximation/ResolventApprox.lean](Approximation/ResolventApprox.lean) | 47 | Strong convergence of resolvents `(λ − B_n)⁻¹ → (λ − A)⁻¹` when `B_n x → A x` on `D(A)` with uniformly bounded inverses (`tendsto_resolvent_of_tendsto`) |
| [Approximation/TrotterKato.lean](Approximation/TrotterKato.lean) | 459 | **Trotter–Kato approximation theorem**: for a common bound `M e^{ωt}`, resolvents converge at one `λ > ω` ⇔ `S i t x → T t x` uniformly on compact `t`-intervals, along any filter; generator convergence on a core implies both; variation identity `R_S (S t − T t) R_T x = ∫₀ᵗ S(t−s)(R_S − R_T) T s x ds`; generator form for a set `D` with `(λ − A) D` dense (`tendstoUniformlyOn_of_hasGenAt`); a core is dense |
| [Approximation/ProductFormula.lean](Approximation/ProductFormula.lean) | 483 | **Chernoff's lemma** `‖exp(n(L−1))x − Lⁿx‖ ≤ √n M ‖Lx − x‖` for `‖Lᵏ‖ ≤ M`; **Chernoff product formula** `F(t/n)ⁿ x → T t x` (`F 0 = 1`, `‖F hⁿ‖ ≤ M e^{ωnh}`, `h⁻¹(F h x − x) → A x` on a core); **Trotter product formula** `(S(t/n) U(t/n))ⁿ x → T t x` under stability, and for quasi-contractions; all uniform on compact `t`-intervals |
| [Approximation/TrotterKatoLimit.lean](Approximation/TrotterKatoLimit.lean) | 249 | **Trotter–Kato, existence of the limit**: resolvents converging at one `λ₀ > ω` to an operator with dense range give a limit semigroup `T` with the same bound, `R(λ₀, A) = R₀`, and `S i t x → T t x` uniformly on compact intervals (`exists_tendstoUniformlyOn_of_tendsto_resolvent`); Neumann series `hasSum_resolvent_iterate` |
| [Perturbation/Conjugation.lean](Perturbation/Conjugation.lean) | 162 | Transport through an isomorphism `Φ : E ≃L[𝕜] F`: `LinearPMap.conj` (graph, `closure_conj`, `IsClosable.conj`) and `C0Semigroup.conj` with `generator_conj`, `IsBound.conj` (bound `‖Φ⁻¹‖ M ‖Φ‖`) and `IsBound.conj_isometry` (written for weighted K5 generation, moved here because it is generic) |

**Route.** Voigt makes `S t₀ = T t₀ + (compact)` quasi-compact (`Spectral.finite_spectrum_add_compact`,
proved by the analytic Fredholm theorem); the Riesz projection onto its outer spectrum has finite
rank; Gelfand's formula gives decay on the complement. No essential-spectrum theory and no
Gearhart–Prüss theorem are needed, and everything holds in Banach spaces.

Batch 2 estimate: 2.5–4k bottom-up; actual 1.2k in `Toolkit/Semigroup` (including
`DissipativeCompact`, written for K5 and moved here because it is generic) plus 0.3k
(`QuasiCompact`) in `Toolkit/SpectralTheory`.

## 6. Not done (planned)

- Hille–Yosida for general `M ≥ 1` (renorming); iterated domains `D(Aᵏ)` for `C₀`-semigroups
  (pde_ai has them for contractions only).
- Analytic semigroups; evolution families for time-dependent generators.

---

## 7. Estimate versus actual (batch 1)

| | Lines |
|---|---|
| Bottom-up estimate, items 1–8 (without the multiplication example) | 4–6k |
| Expected actual | 3.5–6k |
| Actual, items 1–8 | **3.5k** |
| Actual, with the multiplication example | **3.9k** |

`Basic.lean` and every statement were written first, in the main session, to fix the interfaces.
Proofs were then written by parallel agents, one or two files each, against those fixed
statements.
