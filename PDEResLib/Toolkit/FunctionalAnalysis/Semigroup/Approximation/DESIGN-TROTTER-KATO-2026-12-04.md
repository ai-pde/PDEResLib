# Trotter–Kato approximation theorem: design note (2026-12-04)

Status: D1–D4 decided. **Batches 1, 2 and 3 done** (2026-12-04/05; §9, §10, §11).

## 1. What "Trotter–Kato" means here

The **approximation theorem** for `C₀`-semigroups (Trotter 1958, Kato 1959; Pazy §3.4,
Engel–Nagel III.4.8–4.9), not the Trotter product formula. Let `S i`, `T` be `C₀`-semigroups
on a Banach space `X` with generators `A i`, `A`, and a **uniform** bound
`‖S i t‖, ‖T t‖ ≤ M e^{ωt}`. Then

* **(R)** `R(λ, A i) x → R(λ, A) x` for every `x`, for one `λ > ω`;
* **(R')** the same for every `λ > ω`;
* **(S)** `S i t x → T t x` for every `x`, uniformly for `t` in compact intervals,

are equivalent, and **(C)** convergence of the generators on a core of `A` implies them.

The second Trotter–Kato theorem (the limit semigroup *exists* when only the resolvents converge to
a pseudo-resolvent with dense range) is Batch 2, see §6.

## 2. What we reuse (nothing is reproved)

| Need | Source |
|---|---|
| `C0Semigroup 𝕜 X`, `IsBound T M ω`, joint continuity | `Semigroup/Basic` |
| generator as `X →ₗ.[𝕜] X`, `HasGenAt`, derivative of `t ↦ T t x`, `D(A)` dense | `Semigroup/Generator` |
| `resolvent λ x = ∫₀^∞ e^{−λt} T t x dt`, `‖R(λ)‖ ≤ M/(λ−ω)`, `(λ−A)R(λ) = 1`, `R(λ)(λ−A) = 1` | `Semigroup/Resolvent` |
| uniform bound ⇒ equicontinuity | Mathlib `NormedSpace.equicontinuous_TFAE` |
| pointwise ⇒ uniform convergence on compact sets, for equicontinuous families | Mathlib `EquicontinuousOn.tendsto_uniformOnFun_iff_pi'` (Ascoli) |
| convergence on a dense set ⇒ everywhere, for equicontinuous families | Mathlib `Equicontinuous.isClosed_setOf_tendsto` |
| cores | Mathlib `LinearPMap.HasCore` |

Because the equicontinuity route gives uniform convergence on compacts directly, **no dominated
convergence is needed**, and the theorems hold along **any filter** `l` (no countability).

## 3. Statements (Lean)

Setting, as in `Resolvent.lean`:
`{𝕜 X} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
[IsScalarTower ℝ 𝕜 X] [CompleteSpace X]`, `{ι} {l : Filter ι}`, `S : ι → C0Semigroup 𝕜 X`,
`T : C0Semigroup 𝕜 X`, `hS : ∀ i, (S i).IsBound M ω`, `hT : T.IsBound M ω`.
One pair `(M, ω)` for all: different bounds are merged by `IsBound.mono`, as in Engel–Nagel.
Resolvents are stated with the function `resolvent lam` (no proof terms in statements); `λ` is a
Lean keyword, so the library writes `lam`.

```lean
/-- (S) ⇒ (R'). -/
theorem tendsto_resolvent_of_tendstoUniformlyOn
    (h : ∀ x τ, TendstoUniformlyOn (fun i t => S i t x) (fun t => T t x) l (Icc 0 τ))
    {lam : ℝ} (hlam : ω < lam) (x : X) :
    Tendsto (fun i => (S i).resolvent lam x) l (𝓝 (T.resolvent lam x))

/-- (R) ⇒ (S): the Trotter–Kato approximation theorem. -/
theorem tendstoUniformlyOn_of_tendsto_resolvent {lam : ℝ} (hlam : ω < lam)
    (h : ∀ x, Tendsto (fun i => (S i).resolvent lam x) l (𝓝 (T.resolvent lam x))) (x : X) (τ : ℝ) :
    TendstoUniformlyOn (fun i t => S i t x) (fun t => T t x) l (Icc 0 τ)

/-- (R) ⇔ (S), packaged. -/
theorem tendsto_resolvent_iff_tendstoUniformlyOn {lam : ℝ} (hlam : ω < lam) :
    (∀ x, Tendsto (fun i => (S i).resolvent lam x) l (𝓝 (T.resolvent lam x))) ↔
      ∀ x τ, TendstoUniformlyOn (fun i t => S i t x) (fun t => T t x) l (Icc 0 τ)

/-- (C) ⇒ (R'): generator convergence on a core. -/
theorem tendsto_resolvent_of_hasCore {D : Submodule 𝕜 X} (hD : T.generator.HasCore D)
    (hA : ∀ x ∈ D, ∃ y : ι → X, (∀ i, (S i).HasGenAt x (y i)) ∧
      Tendsto y l (𝓝 (T.generator ⟨x, hD.le_domain ‹_›⟩)))
    {lam : ℝ} (hlam : ω < lam) (x : X) :
    Tendsto (fun i => (S i).resolvent lam x) l (𝓝 (T.resolvent lam x))
```

`(S i).HasGenAt x (y i)` says "`x ∈ D(A i)` and `A i x = y i`" without dependent types; this is the
library's existing predicate.

Corollary (one line each): (C) ⇒ (S).

## 4. Proof plan

**Helper A (general, file `StrongConvergence.lean`, see D2).** For `F : ι → E →L[𝕜] F'` with
`‖F i‖ ≤ C`, `F i y → G y` for all `y`, and `K` compact: `F i → G` uniformly on `K`. For a family
`G : ι → ℝ → E →L[𝕜] F'` with `‖G i t‖ ≤ C` on `Icc 0 τ`: uniform-in-`t` convergence on a dense set
of `y` extends to every `y`. Both come from the Mathlib equicontinuity lemmas in §2.

**Helper B (variation identity).** For `λ > ω`, `t ≥ 0`, `Rᵢ = R(λ, A i)`, `R = R(λ, A)`:

`Rᵢ (S i t − T t) R x = ∫₀ᵗ S i (t − s) (Rᵢ − R) T s x ds`.

This is the derivative of `s ↦ S i (t − s) Rᵢ T s R x`. It uses `A i Rᵢ = λRᵢ − 1`,
`A R = λR − 1` and `R T s = T s R`. It needs the product rule
`hasDerivWithinAt_clm_apply`, now `private` in `Resolvent.lean`; it becomes public (D3).

**(R) ⇒ (S).** This is Pazy Thm 3.4.2.
1. Take `K = {T s x : s ∈ [0, τ]}`, which is compact. By Helper A, `Rᵢ − R → 0` uniformly on `K`.
   Helper B then bounds `‖Rᵢ (S i t − T t) R x‖ ≤ τ M e^{|ω|τ} sup_K ‖(Rᵢ − R)·‖`, so it tends to 0
   uniformly for `t ∈ [0, τ]`.
2. `range R = D(A)` is dense, so the dense extension (Helper A) gives `Rᵢ (S i t − T t) y → 0`
   uniformly on `[0, τ]` for every `y`.
3. Split `(S i t − T t) R y = S i t (R − Rᵢ) y + Rᵢ (S i t − T t) y + (Rᵢ − R) T t y`. Each term
   tends to 0 uniformly on `[0, τ]`: the first by the uniform bound, the second by step 2, the third
   by Helper A on `{T t y}`.
4. Apply the dense extension again on `range R`.

**(S) ⇒ (R').** `Rᵢ x − R x = ∫₀^∞ e^{−λt} (S i t − T t) x dt`. Split it at `τ`. The tail is at
most `2M‖x‖ e^{−(λ−ω)τ}/(λ−ω)`. The head is at most `τ · sup_{[0,τ]} ‖(S i t − T t) x‖`.

**(C) ⇒ (R').** For `x ∈ D`:
`Rᵢ (λ − A) x − R (λ − A) x = Rᵢ (λ − A) x − x = Rᵢ (A i x − A x)`, which tends to 0. Here
`‖Rᵢ‖ ≤ M/(λ−ω)`. Also `(λ − A) D` is dense: the core gives the graph approximation, and
`(λ − A) D(A) = X`. Then apply the dense extension.

## 5. Files and placement

```
Toolkit/FunctionalAnalysis/Semigroup/Approximation/
  TrotterKato.lean        (R) ⇔ (S), (C) ⇒ (R), variation identity
  ResolventApprox.lean    moved from Perturbation/ (D1)
  DESIGN-TROTTER-KATO-2026-12-04.md   this note
```

Module docstring with `## Main results`, `## Implementation notes` (equicontinuity, any filter) and
`## References` (Pazy 1983 §3.4; Engel–Nagel 2000 III.4.8–4.9; Kato 1959; Trotter 1958). Every
public declaration has a docstring. Lines are at most 100 characters. Proofs stay under about 50
lines each, with named intermediate lemmas. No heartbeat raises. Minimal imports. Names follow the
Mathlib convention (descriptive; "Trotter–Kato" in docstrings and the file name only).

## 6. Decisions for review

* **D1.** Move `Perturbation/ResolventApprox.lean` into `Approximation/` (it is an approximation
  result, imported only by `Semigroup/All`). *Proposed: yes.*
* **D2.** Helper A is general functional analysis, not semigroup theory. It goes in
  `Toolkit/FunctionalAnalysis/Operators/StrongConvergence.lean`. Later, replace the private
  `hy_tendsto_apply_of_dense` in `Generation/HilleYosida.lean` with it. *Proposed: yes; the
  replacement goes in the same batch.*
* **D3.** Make `hasDerivWithinAt_clm_apply` public in `Resolvent.lean`, under a descriptive name
  (`HasDerivWithinAt.clm_apply_of_bounded`). Mathlib's `HasDerivWithinAt.clm_apply` needs norm
  differentiability of `B`, which semigroups do not have. *Proposed: yes.*
* **D4.** *Decided 2026-12-04 (user): option (b), general `M` first.* Batch 2: second Trotter–Kato theorem (limit existence). The library's Hille–Yosida covers
  only `M = 1`. Two options: (a) state Batch 2 for quasi-contractions (`M = 1`), which is enough for
  dissipative PDE operators; (b) first extend Hille–Yosida to general `M` by renorming
  (`|x| = sup e^{−ωt}‖T t x‖`, which exists as `wnorm` in `Resolvent.lean`). *Proposed: (b),
  because Mathlib grade wants the general statement. Decide after Batch 1.*
  **Decided 2026-12-04 (user): (b)** — general-`M` Hille–Yosida first, then Batch 2; after Batch 3.
* **D5.** ~~Product formulas out of scope.~~ The user asked for the Trotter product formula
  (2026-12-04): Batch 3, planned in §10, via Chernoff's product formula.

## 7. Size

Bottom-up, Batch 1:

| Part | Lines |
|---|---|
| Helper A | 100 |
| Helper B | 150 |
| (R) ⇒ (S) | 150 |
| (S) ⇒ (R') | 100 |
| (C) ⇒ (R') | 80 |
| Wrappers and docs | 90 |
| **Total** | **≈ 670** |

Calibrated (×1.5–1.9): **1.0–1.3k**. Batch 2: 0.6–1.2k with D4 (b).

## 8. Order

Pilot = Helper A and Helper B. Each builds on its own. Then (R) ⇒ (S) and the rest. After that:
`#print axioms` on the four main theorems, the Mathlib style linters, Batteries `#lint`, and the
`Semigroup/README.md` update.

## 9. Progress

* 2026-12-04, pilot. Every declaration uses only standard axioms, every line is at most 100
  characters, and there are no heartbeat raises.
  * D1: `ResolventApprox.lean` moved to `Approximation/`.
  * D2: `Toolkit/FunctionalAnalysis/Operators/StrongConvergence.lean` (88 lines) holds
    `equicontinuous_of_norm_le`, `tendsto_apply_of_dense`,
    `tendstoUniformlyOn_apply_of_isCompact` and `tendstoUniformlyOn_apply_of_dense`. All are proved
    from Mathlib's equicontinuity results, except the parametric one, which is a direct ε/3
    argument.
  * D3: `HasDerivWithinAt.clm_apply_of_bounded` is public, with general codomain `Y`.
  * Also new: `C0Semigroup.apply_resolvent_comm` in `Resolvent.lean`.
  * Helper B: `C0Semigroup.resolvent_apply_sub_eq_integral` in `Approximation/TrotterKato.lean`
    (120 lines with its two auxiliary lemmas).
  * Dependents of `Resolvent.lean` build (3300 jobs).
* 2026-12-04, Batch 1 (`Approximation/TrotterKato.lean`, 401 lines). Standard axioms, Batteries
  lint clean (`docBlame`, `simpNF`, `unusedArguments`), Mathlib style linters clean, no raises.
  * `tendstoUniformlyOn_of_tendsto_resolvent` ((R) ⇒ (S)), `tendsto_resolvent_of_tendstoUniformlyOn`
    ((S) ⇒ (R') for every `λ > ω`), `tendsto_resolvent_iff_tendstoUniformlyOn`;
  * `dense_smul_sub_generator_of_hasCore`, `tendsto_resolvent_of_hasCore`,
    `tendstoUniformlyOn_of_hasCore` (generators converge on a core, eventually in `i`);
  * in `Resolvent.lean`: `norm_resolventCLM_le`, `dense_range_resolvent`, and the public
    `norm_setIntegral_Ioi_le_of_norm_le_exp` (was private).
  * D2 finished: the private `hy_tendsto_apply_of_dense` in `Generation/HilleYosida.lean` is
    deleted; the file uses `ContinuousLinearMap.tendsto_apply_of_dense`. Follow-up:
    `hy_cauchySeq_apply_of_dense` there and `StoneTheorem.tendsto_apply_of_dense` are further
    copies of the same density argument.
  * All results hold along any filter, as planned (no dominated convergence).

## 10. Batch 3: Chernoff and Trotter product formulas (planned 2026-12-04)

**Chernoff product formula** (Chernoff 1968; Engel–Nagel III.5.2; Pazy 3.5.2). Let
`F : ℝ → X →L[𝕜] X` with `F 0 = 1`, `‖F h ^ n‖ ≤ M e^{ωnh}` for `h ≥ 0`, and `T` a `C₀`-semigroup
whose generator `A` has a core `D` with `h⁻¹ (F h x − x) → A x` as `h → 0⁺` for `x ∈ D`. Then
`F (t/n) ^ n x → T t x` uniformly for `t ∈ [0, τ]`.

**Trotter product formula** (Trotter 1959; Engel–Nagel III.5.8). For `C₀`-semigroups `S`, `U` with
generators `A`, `B`, stability `‖(S h * U h) ^ n‖ ≤ M e^{ωnh}`, and `T` whose generator `C` has a
core `D ⊆ D(A) ∩ D(B)` with `C x = A x + B x`: `(S (t/n) * U (t/n)) ^ n x → T t x` uniformly for
`t ∈ [0, τ]`. Corollary: stability is automatic for quasi-contractions (`‖S t‖ ≤ e^{ωt}`,
`‖U t‖ ≤ e^{ω't}`).

Proof plan, reusing Batch 1:
1. **Chernoff's √n lemma.** `‖L ^ k‖ ≤ M` for all `k` gives
   `‖(e^{n(L−1)} − L ^ n) x‖ ≤ √n M ‖L x − x‖` (Poisson weights, Cauchy–Schwarz with the Poisson
   variance `n`). Uses Mathlib `NormedSpace.exp`.
2. **Bounded generators.** `C_h = h⁻¹ (F h − 1)` generates `exp(t C_h)`
   (`Constructions/Exponential.lean`), with `‖exp(t C_h)‖ ≤ M e^{ω' t}` uniformly for `h ∈ (0, 1]`.
3. **Trotter–Kato** (`tendstoUniformlyOn_of_hasCore`, filter `𝓝[>] 0`): `exp(t C_h) x → T t x`
   uniformly on `[0, τ]`.
4. **Combine** at `h = t/n`: the √n lemma bounds `F h ^ n − exp(n h C_h)` on `D` by
   `t M ‖C_h x‖ / √n`; the uniform-in-`t` Trotter–Kato limit handles the rest; extend from `D` with
   `tendstoUniformlyOn_apply_of_dense`. Reduce to `ω = 0` by rescaling (make the rescaled-generator
   lemma in `Resolvent.lean` public).
5. **Trotter.** `h⁻¹ (S h U h x − x) = S h (h⁻¹ (U h x − x)) + h⁻¹ (S h x − x) → B x + A x`.

File: `Approximation/ProductFormula.lean`. Size: ≈ 750 lines bottom-up, 1.1–1.4k calibrated.

### Batch 3 progress (2026-12-05)

Done, as planned. `Approximation/ProductFormula.lean` has 483 lines. It uses only standard axioms,
passes the Mathlib standard linters and Batteries `#lint` (`docBlame`, `simpNF`, `unusedArguments`,
`checkType`, `synTaut`, `simpComm`, `unusedHavesSuffices`; the only report is the pre-existing
`synTaut` on `C0Semigroup.toFun_eq_coe` in `Basic.lean`), and has no heartbeat raises. The largest
declaration uses about 21k heartbeats.

* **Poisson weights:** `poissonWeight`, `hasSum_poissonWeight`, `hasSum_poissonWeight_mul_sq`
  (variance `a`) and `hasSum_poissonWeight_smul_pow_apply`
  (`exp (a (L − 1)) x = ∑ p_k(a) Lᵏ x`).
* **Operator bounds:** `norm_pow_apply_sub_pow_apply_le` (telescoping),
  `norm_exp_smul_sub_one_apply_sub_pow_apply_le` (**Chernoff's lemma**) and
  `norm_exp_smul_sub_one_le`.
* **Product formulas:** `tendstoUniformlyOn_pow_of_hasCore` (**Chernoff's product formula**,
  general `ω`, no bound assumed on `T`), `tendstoUniformlyOn_mul_pow_of_hasCore` (**Trotter**,
  under stability) and `tendstoUniformlyOn_mul_pow_of_hasCore_of_isBound` (quasi-contractions).
* **Helper:** `tendsto_apply_of_tendsto` (`S h (y h) → b` when `y h → b`).
* **Supporting changes in other files:**
  * `TrotterKato.lean` (459 lines) gains the generator form `tendsto_resolvent_of_hasGenAt` /
    `tendstoUniformlyOn_of_hasGenAt`, now used to prove `tendsto_resolvent_of_hasCore` (statement
    unchanged), plus `mem_closure_graph_domRestrict_of_hasCore` and `dense_of_hasCore`. Its module
    docstring now lists the Batch 1 results.
  * `Resolvent.lean`: the private `hasGenAt_rescale` is now public as `HasGenAt.rescale`, and a
    `show` became `change` (linter).
  * `Constructions/Exponential.lean`: `ofBounded_hasGenAt` is public.

**Deviation from §10:** the rescaled semigroup's core is not transferred. Instead, Trotter–Kato was
factored into the dense-range `HasGenAt` form, which needs only `T.HasGenAt x z ↦
(T.rescale ω).HasGenAt x (z − ω x)`.

## 11. Batch 2: general-`M` Hille–Yosida and the limit theorem (done 2026-12-05)

D4 = (b). Standard axioms; Mathlib style linters clean on every edited file; Batteries lint
(`docBlame`, `simpNF`, `unusedArguments`) finds nothing in 161 declarations; no heartbeat raises (all
files compile at the default 200k); no line over 100 characters. Lines: total (code without
comments and blank lines).

| File | Lines | Change |
|---|---|---|
| `Generation/HilleYosida.lean` | 856 (663) | was 738 (577): general-`M` theorem; M = 1 derived |
| `Generation/PseudoResolvent.lean` | 205 (146) | new |
| `Approximation/TrotterKatoLimit.lean` | 249 (179) | new |
| `../StrongConvergence.lean` | 130 (83) | was 88: four lemmas added |
| **Batch 2 total** | **≈ 614 (≈ 440)** | estimate was 0.75–1.1k bottom-up (≈ 0.6–0.8×) |

* **General-`M` Hille–Yosida** (`HilleYosida.lean`): `HasRealResolventAt A λ R` (`R` is a bounded
  two-sided inverse of `λ − A`); `HYPowerConditions A M ω` (dense domain, resolvent for every real
  `λ > ω` with `‖R(λ) ^ n‖ ≤ M / (λ − ω) ^ n`); `exists_of_hyPowerConditions` (sufficiency, bound
  `M e^{ωt}`), `hyPowerConditions_generator` (necessity), `generates_iff_hyPowerConditions`;
  `HYConditions.hyPowerConditions` (the `M = 1` conditions are the case `M = 1`),
  `HYPowerConditions.nonneg`. The old `exists_of_resolvent`, `resolvent_conditions` and
  `generates_iff` keep their statements; sufficiency is now derived from the general theorem. The
  Yosida machinery is parametrized by the power conditions; the `M = 1` bound
  `‖exp K‖ ≤ e^{‖K‖}` is replaced by `‖exp (s K)‖ ≤ M e^{sc}` when `‖K ^ k‖ ≤ M c ^ k`.
* **Pseudo-resolvents** (`PseudoResolvent.lean`): `exists_resolvent_eq_of_pseudoResolvent`: a
  family `R : ℝ → X →L[𝕜] X` with the resolvent identity and the power bounds on `(ω, ∞)`, and one
  dense range, is the resolvent of a `C₀`-semigroup with `‖T t‖ ≤ M e^{ωt}`. Generator
  `A = λ₀ − R(λ₀)⁻¹` on `range R(λ₀)`; injectivity from `μ R(μ) y → y`.
* **Second Trotter–Kato theorem** (`TrotterKatoLimit.lean`): `hasSum_resolvent_iterate` (Neumann
  series `R(λ) x = ∑ (μ − λ)ⁿ R(μ)^[n+1] x` for `|μ − λ| < μ − ω`) and
  `exists_tendstoUniformlyOn_of_tendsto_resolvent`: if the resolvents converge at one `λ₀ > ω` to
  `R₀` with dense range, there is `T` with the same bound, `R(λ₀, A) = R₀`, and `S i t x → T t x`
  uniformly on `[0, τ]`, along any nontrivial filter. Spreading from `λ₀` to all `λ > ω` uses the
  Neumann series with Mathlib's Tannery theorem (`tendsto_tsum_of_dominated_convergence`, any
  filter) and steps of ratio `3/2`.
* **StrongConvergence.lean:** `tendsto_apply_apply_of_norm_le` (composition),
  `tendsto_pow_apply_of_norm_le` (powers), `exists_coe_eq_of_tendsto` (a strong limit of a
  uniformly bounded family is a continuous linear map; no countability, unlike Mathlib's
  `continuousLinearMapOfTendsto`), `opNorm_le_of_tendsto`.
* **Deviation from the plan:** none of substance. The pseudo-resolvent result is a public
  generation theorem in `Generation/` (it is reusable without approximation), and the Neumann
  series is stated with `Function.iterate` of `T.resolvent μ` so the statement carries no proof
  terms.
* **Open:** the private `hy_cauchySeq_apply_of_dense` in `HilleYosida.lean` remains (follow-up noted
  in §9).
