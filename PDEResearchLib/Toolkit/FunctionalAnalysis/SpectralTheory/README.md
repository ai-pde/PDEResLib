# Spectral theory (batch S1: the non-self-adjoint core)

Built 2026-11-14. Every file compiles with no `sorry` and uses only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). All lines are at most 100 characters. Only Mathlib
and pde_ai are imported, and only the modules that are needed (no `import Mathlib`).

Build with:

```
lake build Toolkit.SpectralTheory.All
```

Mathlib has spectral theory for elements of Banach algebras (spectrum, resolvent, Gelfand's
formula), the Fredholm alternative for compact operators, the spectral theorem for compact
self-adjoint operators, and the continuous functional calculus. It has no spectral theory for
unbounded operators and no Riesz projections. This folder adds both, plus Riesz–Schauder theory
and the analytic Fredholm theorem. The declarations live in the namespace `Spectral` (and
`RieszSchauder`).

---

## 1. What is in this folder

| File | Lines | Contents |
|---|---|---|
| [RieszSchauder.lean](RieszSchauder.lean) | 583 | Compact `T`, `μ ≠ 0`: `ker (T − μ)ⁿ` finite-dimensional (for complete `𝕜`); `ran (T − μ)ⁿ` closed; finite ascent and descent; **Riesz decomposition** `X = ker (T − μ)ⁿ ⊕ ran (T − μ)ⁿ` for all large `n`; the spectrum accumulates only at `0` and is countable |
| [Closed.lean](Closed.lean) | 395 | Partial linear maps `A : X →ₗ.[ℂ] X`: `resolventSet`, `spectrum`, `resolvent`, `HasEigenvalue`. Resolvent set open; spectrum closed; a nonempty resolvent set forces `A` closed; resolvent identity; `‖R(z)‖ ≥ 1/dist(z, σ)`; **the resolvent is analytic**; spectral mapping `μ ∈ σ(R(z₀)) ↔ z₀ − μ⁻¹ ∈ σ(A)`; **compact resolvent ⇒ discrete spectrum of eigenvalues**; agreement with Mathlib for bounded operators |
| [RieszProjection.lean](RieszProjection.lean) | 734 | Bounded `T`: the **Riesz projection** `P = (2πi)⁻¹ ∮ (z − T)⁻¹ dz`; `P² = P`; `P` commutes with `T`; `P = 0` / `P = 1` in the extreme cases; spectral splitting on `ran P` and `ker P`; for compact `T` and isolated `μ ≠ 0`, `ran P` is the generalized eigenspace, finite-dimensional |
| [ClosedRiesz.lean](ClosedRiesz.lean) | 672 | Closed unbounded `A`: the Riesz projection; `ran P ⊆ D(A)`; `A P` bounded; commutation; spectral splitting; a finite-rank projection isolates finitely many eigenvalues |
| [AnalyticFredholm.lean](AnalyticFredholm.lean) | 727 | **Analytic Fredholm theorem** on a connected open set: either `1 − F(z)` is nowhere invertible, or it fails only on a set finite in every compact subset, with `(1 − F)⁻¹` meromorphic and **finite-rank residues** |
| [QuasiCompact.lean](QuasiCompact.lean) | 317 | `U = V + C`, `‖V‖ < r`, `C` compact: finitely many spectral points outside every larger circle, all eigenvalues; the Riesz projection onto the outer part has finite rank (added with semigroup batch 2) |
| [All.lean](All.lean) | 6 | Imports everything above |
| **Total** | **3,442** | |

Imports between the files: `Closed`, `RieszProjection` and `AnalyticFredholm` import
`RieszSchauder`; `ClosedRiesz` imports `Closed`.

---

## 2. Conventions

- **Closed operators** are Mathlib partial linear maps `A : X →ₗ.[ℂ] X` on a complex Banach space.
  `z ∈ resolventSet A` means `z − A : D(A) → X` has a bounded two-sided inverse (`HasResolventAt`);
  closedness is not assumed, and follows when the resolvent set is nonempty.
- **Riesz–Schauder** works over any nontrivially normed field; finite-dimensionality of kernels
  needs `[CompleteSpace 𝕜]` (over `ℚ`, the identity of `ℝ` is compact with an infinite-dimensional
  kernel).
- **Contours** are circles (`circleIntegral`); annulus invariance comes from Mathlib's Cauchy
  theorem on annuli.

---

## 3. How the proofs go

- **Riesz–Schauder:** `(T − μ)ⁿ = K − ν` with `K` compact and `ν ≠ 0`. Closed range is proved by a
  lower bound modulo the kernel; ascent, descent and discreteness of the spectrum use two
  Riesz-lemma chain lemmas (increasing and decreasing), which contradict compactness.
- **Closed operators:** a Neumann perturbation `R (1 − (z − w) R)⁻¹` gives openness, the norm bound
  and analyticity (via Mathlib's `analyticAt_inverse`).
- **Riesz projections (bounded):** products of circle integrals are reduced through the
  holomorphy of the Cauchy integral (no Fubini). `P = 1` uses annulus invariance out to a large
  circle. The compact case shows `ran P` is finite-dimensional via the open mapping theorem.
- **Riesz projections (closed):** the factorization `R(z) = R(z₀)(1 − (z − z₀) R(z))` with `z₀` on
  the circle reduces everything to bounded operators.
- **Analytic Fredholm:** no finite-rank approximation of compact operators (which fails in general
  Banach spaces). At each point, the Riesz decomposition of `F(z₁)` gives a finite-rank `Q` with
  `1 − F(z₁) + Q` invertible; invertibility of `1 − F(z)` then reduces to an analytic determinant,
  and the inverse is given by an adjugate formula.

---

## 4. Not done (planned)

- **S2:** Fredholm operators and index, Atkinson's theorem, Calkin quotient; essential spectrum,
  Weyl's theorem and Weyl's criterion.
- **S3:** unbounded self-adjoint operators (criterion, real spectrum, numerical range); Friedrichs
  extension; Kato–Rellich; general min-max (extending pde_ai's `CourantMinimax`).
- **S4:** projection-valued measures; the spectral theorem (bounded and unbounded); Borel
  functional calculus; Stone's formula and the unitary group.
- Semigroup batch 2 (in `Toolkit/Semigroup`): spectral inclusion, growth bounds, finite-codimension
  stability, and the identification of the semigroup resolvent with `Spectral.resolvent`.

---

## 5. Estimate versus actual

| | Lines |
|---|---|
| Bottom-up estimate, S1 | 6–9k |
| Expected actual | 4.5–8k |
| Actual | **3.1k** |

The statements of every file were written first, in the main session. Five agents then filled the
proofs in parallel, one file each. Two statements were corrected during the build:
`finiteDimensional_ker_pow` gained `[CompleteSpace 𝕜]` (false without it), and `exists_isCompl`
was strengthened to "for all large `n`" (as first written it held trivially with `n = 0`).
