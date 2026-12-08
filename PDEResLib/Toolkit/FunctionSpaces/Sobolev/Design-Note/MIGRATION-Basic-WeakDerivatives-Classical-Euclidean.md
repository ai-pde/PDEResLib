> **Superseded (25 Nov 2026):** the coverage status in this file is out of date. See
> `Design-Note/COVERAGE-SUMMARY-2026-11-25.md` and `Design-Note/COVERAGE-B-2026-11-25.tsv`.

# Migration map: `Basic/`, `WeakDerivatives/`, `Classical/`, `Euclidean/` → `Sobolev/`

This file maps every headline of the four old folders `Sobolev/Basic/`, `Sobolev/WeakDerivatives/`,
`Sobolev/Classical/` and `Sobolev/Euclidean/` (the rows with `headline = Y` of the ledger
`PDEResLib/tools/sobolev-coverage.tsv`, ids below) onto the core `Sobolev/`. It stands in for
the ledger, which lives outside `Core/` and is not edited. Names are in namespace `PDEResLib` unless
they are marked as Mathlib.

Categories:

* **Superseded**: the headline has a Core (or Mathlib) counterpart, the same or more general. Old
  coordinate statements on `Fin d → ℝ` correspond to basis-free statements, or to statements on
  `EuclideanSpace ℝ (Fin n)` in `Core/Euclidean/`.
* **Bridge/convention**: exists only to translate between old definitions or conventions; to be deleted.
* **Ported**: real content that was missing from Core; ported into `Core/Basic/` (file named in the
  row; names are new).
* **Missing, deferred**: real content missing from Core that was **not** ported in this pass (reason given).
* **Blocked**: needs time-dependent machinery (or domains, traces, extension, torus).

Conventions of the comparison. Core's weak derivatives are tested against smooth test functions
(Mathlib's `TestFunction`); old statements tested against `C¹_c` functions are matched with the Core
notion (the two agree by mollification). Old norms on `W^{k,p}` were sums or suprema over ordered
tuples of coordinate directions; Core's bundled norm uses the Frobenius norm of `D^j u`, so
identities about the old norms are conventions (rows marked Bridge/convention), while the
comparisons with constants are in `Core/Euclidean/Norm.lean`. Old constants `C(d)` become constants
`C(E, μ)` for a finite-dimensional space `E` with an additive Haar measure `μ` (Lebesgue measure on
`EuclideanSpace ℝ (Fin d)` recovers the old setting). Where the old constant was explicit, the Core
counterpart also has an explicit constant, a closed formula in `n = dim E`, the exponents and
`μ(B(0,1))`, next to the existential form (rows 431, 926–929, 939, 945); its value on `ℝⁿ` is in
`Core/Poincare/Mean/Constants.lean`.

## Summary (headline rows)

| folder | Superseded | Bridge/convention | Ported | Missing, deferred | Blocked | total |
|---|---|---|---|---|---|---|
| `Basic` | 41 | 16 | 18 | 1 | 0 | 76 |
| `WeakDerivatives` | 41 | 6 | 7 | 3 | 0 | 57 |
| `Classical` | 14 | 27 | 19 | 0 | 2 | 62 |
| `Euclidean` | 33 | 3 | 5 | 43 | 0 | 84 |
| **all** | 129 | 52 | 49 | 47 | 2 | 279 |

## Ported files (`Core/Basic/`)

| file | content |
|---|---|
| `Basic/WeakDerivatives/OneDimensional.lean`, `Embeddings/Representatives/OneDimensional.lean`, `Embeddings/SobolevInequality/OneDimensional.lean` (formerly `Embeddings/Representatives/OneDimensionalWeak.lean`) | jumps exclude weak derivatives (Heaviside in `Basic/`; `not_hasWeakLineDeriv_of_jump`, sign in `Representatives/`); primitives (`hasWeakLineDeriv_intervalIntegral`, `HasWeakLineDeriv.exists_ae_eq_add_intervalIntegral`, in `Representatives/`); `W₀^{1,1} ⊂ L^∞` on `ℝ` (in `SobolevInequality/`) |
| `Embeddings/SobolevInequality/Support.lean` | `MemWkpZero.mono_exponent`; Hölder on the support; `W₀^{1,1} ⊂ L^∞` in dimension one; the Sobolev inequality on the support (GT (7.44)) |
| `Embeddings/Cone/RieszPotential.lean` | Riesz kernel `‖y‖^{1-n}`: kernel bound, Schur test (Young for positive kernels: `Toolkit/MeasureTheory/YoungConvolutionENNReal.lean`) |
| `Poincare/Mean/PotentialEstimate.lean` | potential estimate on convex sets (GT Lemma 7.16), `C¹` and `W^{1,1}` |
| `Poincare/Mean/Basic.lean` | Poincaré with the mean over a subset, vanishing on a set, Poincaré–Wirtinger, explicit in `D` and `μ(S)` |
| `Poincare/Mean/Isoperimetric.lean` | De Giorgi's isoperimetric inequality on balls |
| `Embeddings/SobolevInequality/GagliardoNirenberg.lean` | multiplicative test-function bounds pass to `W₀^{1,p}`; Gagliardo–Nirenberg on `W₀^{1,2}` |
| `Toolkit/FunctionalInequalities/Elementary.lean` | finite sums of powers; `(x + y)ᵗ ≤ 2ᵗ (xᵗ + yᵗ)`, Bernoulli mean value bound (Japanese bracket inequalities: `Bessel/Bracket.lean`) |
| `Toolkit/Calculus/Cutoffs/ConcentricBallCutoff.lean` | cutoffs between concentric balls with `‖Dζ‖ ≤ C₀/(r - ρ)` |
| `Embeddings/Sharpness/RadialPower.lean` | radial powers `‖x‖^α`: integrability, weak gradient across the origin, `W^{1,p}` membership, unboundedness, a series singular on a dense set |
| `Poincare/Mean/Constants.lean` | the explicit constants of `Embeddings/Cone/RieszPotential.lean` and `Poincare/Mean/Basic.lean` evaluated for Lebesgue measure on `ℝⁿ` (`|B(0,1)| = π^{n/2} / Γ(n/2 + 1)`) |
| `Basic/Euclidean/PartialDerivNorm.lean` | `‖∂^α u‖_{Lᵖ} ≤ ‖u‖_{W^{k,p}}` on `EuclideanSpace` (every `p`, in particular `p = ∞`) |

## Per file

### `Basic/ContDiffOnClosureSobolev.lean`

Headlines: Missing, deferred: 1, Bridge/convention: 2, Superseded: 6.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 234 | `Sobolev.exists_norm_iteratedFDeriv_le_of_contDiffOn_closure` | Missing, deferred | Bounded derivatives up to the boundary for `u ∈ Cⁿ(Ū)` (Evans's `Cⁿ(Ū)`, `ContDiffOn` on `closure U`). Core only has `memWkp_of_contDiffOn_of_isCompact` (`Cⁿ` on an open set containing a compact `K ⊇ Ω'`). Needs a `ContDiffWithinAt` compactness argument; not ported (time). |
| 243 | `Sobolev.multiDeriv_eq_iteratedFDeriv` | Bridge/convention | Relates the old coordinate derivative `multiDeriv` to `iteratedFDeriv`; Core evaluates `iteratedFDeriv` on `EuclideanSpace.single` vectors directly. |
| 244 | `Sobolev.abs_multiDeriv_le` | Bridge/convention | Bound of the old `multiDeriv` by `‖iteratedFDeriv‖`; Mathlib `ContinuousMultilinearMap.le_opNorm` with unit vectors. |
| 251 | `Sobolev.isWeakMultiDerivU_locClass` | Superseded | `memWkp_of_contDiffOn` (C^k on Ω with Lᵖ derivatives) and `weakIteratedFDeriv_ae_eq_iteratedFDeriv` (more general: no coordinates, any `p`). |
| 263 | `Sobolev.closureElem_coe` | Superseded | `WkpSpace.ofMemWkp`, `WkpSpace.coeFn_ofMemWkp` (bundling a `MemWkp` function); membership from `memWkp_of_contDiffOn` (the closure hypothesis is row 234). |
| 264 | `Sobolev.closureElem_weakDeriv` | Superseded | `weakIteratedFDeriv_ae_eq_iteratedFDeriv` (evaluate at `EuclideanSpace.single` vectors). |
| 265 | `Sobolev.closureElem_toLower` | Superseded | `WkpSpace.inclusion` (`W^{k',p} → W^{k,p}`, identity on functions). |
| 266 | `Sobolev.norm_toLp_closureElem` | Superseded | Mathlib `MeasureTheory.Lp.norm_toLp` with `WkpSpace.coeFn_ofMemWkp`. |
| 267 | `Sobolev.WkpU.norm_eq_norm_toLp_zero` | Superseded | `WkpSpace.norm_eq_sum` for `k = 0` with `FrobeniusMultilinear.norm_toFrobenius_of_fin_zero`. |

### `Basic/HkMultiIndexInner.lean`

Headlines: Superseded: 9, Bridge/convention: 7.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 268 | `Sobolev.WkpU.multiWeakDeriv_ae_eq_of_isWeakMultiDerivU` | Superseded | `HasWeakFTaylorSeriesUpTo.ae_eq_apply_single_of_partials`, `MemWkp.weakPartialDeriv_ae_eq` (uniqueness of iterated weak partials). |
| 269 | `Sobolev.WkpU.multiWeakDeriv_add` | Superseded | `MemWkp.weakIteratedFDeriv_add` (evaluated at `EuclideanSpace.single` tuples). |
| 270 | `Sobolev.WkpU.multiWeakDeriv_smul` | Superseded | `MemWkp.weakIteratedFDeriv_const_smul` (evaluated at `EuclideanSpace.single` tuples). |
| 272 | `Sobolev.WkpU.multiWeakDeriv_zero_ae` | Superseded | `weakPartialDeriv_zero`. |
| 275 | `Sobolev.HkU.integrable_multiWeakDeriv_mul` | Superseded | Mathlib `MemLp.integrable_mul` (Hölder `L² × L² → L¹`) with `MemWkp.memLp_weakPartialDeriv`. |
| 276 | `Sobolev.HkU.integrable_mul_of_isWeakMultiDerivU` | Superseded | Mathlib `MemLp.integrable_mul` with `MemWkp.memLp_weakPartialDeriv`. |
| 277 | `Sobolev.HkU.multiInner_eq_sum_of_isWeakMultiDerivU` | Bridge/convention | Second (unweighted, equivalent) inner product `Σ_α ⟨∂^α u, ∂^α v⟩` on the old `HkU`. Core fixes one Hilbert structure: `WkpSpace.inner_def` (Frobenius), with `WkpSpace.norm_sq_eq_sum_multinomial_mul_lpNorm_weakPartialDeriv` (`‖u‖² = Σ (\|α\|!/α!) ‖∂^α u‖²`). |
| 278 | `Sobolev.HkU.multiInner_comm` | Bridge/convention | Algebra of the old second inner product (row 277); Core: `real_inner_comm` for `WkpSpace.instInnerProductSpace`. |
| 279 | `Sobolev.HkU.multiInner_add_left` | Bridge/convention | As row 278 (`inner_add_left`). |
| 280 | `Sobolev.HkU.multiInner_smul_left` | Bridge/convention | As row 278 (`real_inner_smul_left`). |
| 282 | `Sobolev.HkU.multiInner_self_eq_sum_sq` | Bridge/convention | As row 277; Core identity `WkpSpace.norm_sq_eq_sum_multinomial_mul_lpNorm_weakPartialDeriv`. |
| 284 | `Sobolev.HkU.multiInner_self_nonneg` | Bridge/convention | As row 278 (`real_inner_self_nonneg`). |
| 285 | `Sobolev.HkU.eq_zero_of_multiInner_self_eq_zero` | Bridge/convention | As row 278 (`inner_self_eq_zero`). |
| 290 | `Sobolev.HkU.norm_le_multiNorm` | Superseded | `WkpSpace.norm_sq_eq_sum_multinomial_mul_lpNorm_weakPartialDeriv` (identity; weights `\|α\|!/α! ∈ [1, nᵏ]`) and `WkpSpace.norm_rpow_le_sum_lpNorm_weakPartialDeriv`. |
| 291 | `Sobolev.HkU.multiNorm_le_norm` | Superseded | `WkpSpace.norm_sq_eq_sum_multinomial_mul_lpNorm_weakPartialDeriv` (gives `Σ‖∂^α u‖² ≤ ‖u‖²`, a better constant) and `WkpSpace.sum_lpNorm_weakPartialDeriv_rpow_le`. |
| 292 | `Sobolev.HkU.exists_limit_of_cauchy_multiNorm` | Superseded | `WkpSpace.instCompleteSpace` with the norm equivalence of rows 290–291. |

### `Basic/HkSpaces.lean`

No headline rows. File category: **Superseded**. Old definitions `HkU`, `Hk`, the inner product formula and `WkpU0`; Core: `WkpSpace μ Ω 2 k F` (`H^k`, `WkpSpace.instInnerProductSpace`), `MemWkpZero`/`WkpZero`/`HkZero`.

### `Basic/LocalSobolevFunctions.lean`

Headlines: Superseded: 3.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 374 | `Sobolev.weakDeriv_locCutoffMulElem_ae` | Superseded | `MemWkp.memWkp_indicator_contDiffOn_smul` (cutoff localization) and `HasWeakFDeriv.weakFDeriv_smul_of_contDiffOn` (`D(ψ f) = ψ Df + Dψ ⊗ f`). |
| 375 | `Sobolev.HasWeakGradientOn.ae_eq` | Superseded | `HasWeakFDeriv.ae_eq` / `HasWeakLineDeriv.ae_eq` (uniqueness; vector-valued, any measure). |
| 376 | `Sobolev.IsW1pLoc.grad_ae_eq` | Superseded | `HasWeakFDeriv.ae_eq`. |

### `Basic/LpFunctionSpaces.lean`

No headline rows. File category: **Superseded**. Old definitions `Cc_inftyU`, `μU`, `Lp_locU`; Core uses Mathlib's `TestFunction` (`𝓓(Ω, F)`), `μ.restrict Ω` and `LocallyIntegrableOn`.

### `Basic/NormEquivalence.lean`

Headlines: Ported: 3, Superseded: 4.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 386 | `Sobolev.sum_rpow_le_rpow_sum` | Ported | `sum_rpow_le_rpow_sum` (`Toolkit/FunctionalInequalities/Elementary.lean`). |
| 387 | `Sobolev.rpow_inv_sum_rpow_le_sum` | Ported | `rpow_inv_sum_rpow_le_sum`. |
| 388 | `Sobolev.sum_le_card_rpow_mul` | Ported | `sum_le_card_rpow_mul`. |
| 393 | `WkpU.eNorm_le_eNormOne` | Superseded | `WkpSpace.norm_le_sum_eLpNorm` (`‖w‖ ≤ Σ_j √(nʲ) ‖Dʲ w‖_{Lᵖ}`) and `WkpSpace.toReal_eLpNorm_le_norm`; the old `eNormOne` is a convention of the old tuple norm. |
| 394 | `WkpU.eNormOne_le_eNorm` | Superseded | `WkpSpace.norm_eq_sum`, `WkpSpace.toReal_eLpNorm_le_norm` with `sum_le_card_rpow_mul`. |
| 400 | `WkpU.multi_rpow_sum_le_sum` | Superseded | Instance of the ported `rpow_inv_sum_rpow_le_sum` applied to `‖∂^α u‖_{Lᵖ}`. |
| 401 | `WkpU.multi_sum_le_choose_rpow_mul` | Superseded | Instance of the ported `sum_le_card_rpow_mul` (`#{\|α\| ≤ k} = C(n+k, k)`). |

### `Basic/RadialPowerSeriesSobolev.lean`

Headlines: Superseded: 1, Ported: 5.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 404 | `Sobolev.RadialSeries.eLpNorm_comp_sub_le` | Superseded | Translation invariance `eLpNorm_comp_add_right` (and `eLpNorm_mono_measure`). |
| 415 | `Sobolev.RadialSeries.integral_vα_mul_fderiv` | Ported | `hasWeakFDeriv_norm_sub_rpow` (`Core/Embeddings/Sharpness/RadialPower.lean`; any open set, basis-free). |
| 431 | `Sobolev.RadialSeries.norm_vW_le` | Ported | `norm_ofMemWkp_norm_sub_rpow_le` (uniform `W^{1,p}(B(0,1))` bound of the translates, constant in closed form; existential form `exists_norm_ofMemWkp_norm_sub_rpow_le`). |
| 435 | `Sobolev.RadialSeries.cauchySeq_partialSum` | Ported | Part of `exists_memWkp_tsum_norm_sub_rpow` (the series is summable in the Banach space `WkpSpace`; partial sums converge). |
| 440 | `Sobolev.RadialSeries.exists_limit_ae_eq_tsum` | Ported | `exists_memWkp_tsum_norm_sub_rpow` (limit in `W^{1,p}(B(0,1))`, a.e. equal to the pointwise sum). |
| 441 | `Sobolev.RadialSeries.exists_limit_ae_summable_ae_eq_tsum` | Ported | `exists_memWkp_tsum_norm_sub_rpow` (includes a.e. summability). |

### `Basic/RadialPowerSobolevLp.lean`

Headlines: Ported: 9.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 454 | `RadialPowerLp.integrableOn_rpow_ρ_iff` | Ported | `integrableOn_ball_norm_rpow_iff`. |
| 472 | `RadialPowerLp.integral_uα_mul_fderiv` | Ported | `hasWeakFDeriv_norm_rpow` (weak differential across the origin, `α > 1 - n`, every open set). |
| 474 | `RadialPowerLp.memLp_uα_iff` | Ported | `memLp_norm_rpow_iff`. |
| 476 | `RadialPowerLp.memLp_gα` | Ported | `memLp_grad_norm_rpow`. |
| 484 | `RadialPowerLp.uLoc_mem_W1p` | Ported | `memWkp_norm_rpow`. |
| 487 | `RadialPowerLp.weakDeriv_uW_ae_eq` | Ported | `hasWeakFDeriv_norm_rpow` with `HasWeakFDeriv.weakFDeriv_ae_eq` (the chosen weak differential is a.e. the explicit one). |
| 488 | `RadialPowerLp.eLpNorm_uα_top_eq_top` | Ported | `eLpNorm_norm_rpow_top_eq_top`. |
| 489 | `RadialPowerLp.not_memLp_top_uα` | Ported | `not_memLp_top_norm_rpow`. |
| 490 | `RadialPowerLp.not_exists_bounded_ae_rep` | Ported | `not_exists_bounded_ae_eq_norm_rpow`. |

### `Basic/SmoothClassNorms.lean`

Headlines: Superseded: 3.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 492 | `Sobolev.WkpU_H1_norm_sq_split` | Superseded | `WkpSpace.norm_sq_eq_sum_lpNorm_apply_single` with `k = 1`. |
| 493 | `Sobolev.norm_toLp_smoothClass_sq` | Superseded | Mathlib `MeasureTheory.Lp.norm_toLp`/`eLpNorm` of `C¹` functions; bundling via `WkpSpace.coeFn_ofMemWkp`. |
| 494 | `Sobolev.norm_derivtoLp_smoothClass_sq` | Superseded | `weakFDeriv_ae_eq_fderiv` (weak = classical derivative) with `WkpSpace.norm_sq_eq_sum_lpNorm_apply_single`. |

### `Basic/SobolevSpaces.lean`

No headline rows. File category: **Superseded**. Old definitions `WkpU`, `Wkp`, `WkpU.weakDeriv`, the tuple norm and completeness; Core: `MemWkp`/`Wkp`/`WkpSpace`, `weakIteratedFDeriv`, `WkpSpace.instCompleteSpace`.

### `Basic/W1pNormExplicit.lean`

Headlines: Superseded: 1, Bridge/convention: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 558 | `Sobolev.WkpU.weakDeriv_fin_one_spec` | Superseded | `MemWkp.setIntegral_iteratedFDeriv_smul_eq_weakPartialDeriv` (Evans's definition of `∂^α u`). |
| 561 | `Sobolev.WkpU.norm_eq_of_ne_top` | Bridge/convention | Explicit formula for the old tuple norm; Core's norm is `WkpSpace.norm_eq_sum` (Frobenius), compared in `Core/Euclidean/Norm.lean`. |

### `Basic/WkinftyMultiIndexNorm.lean`

Headlines: Superseded: 9, Bridge/convention: 4, Ported: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 562 | `Sobolev.isWeakMultiDerivU_self_of_eq_zero` | Superseded | `weakIteratedFDeriv_zero_apply`, `weakPartialDeriv_zero`. |
| 563 | `Sobolev.isWeakMultiDerivU_comp_cast` | Bridge/convention | `Fin.cast` bookkeeping for the old tuple-indexed definition. |
| 564 | `Sobolev.WkpU.hasWeakMultiDerivU_of_le` | Superseded | `MemWkp.of_le`, `memWkp_iff_exists_partials`. |
| 565 | `Sobolev.WkpU.eLpNorm_eq_derivELpNorm_of_isWeakMultiDerivU` | Superseded | `HasWeakFTaylorSeriesUpTo.ae_eq_apply_single_of_partials` with Mathlib `eLpNorm_congr_ae`. |
| 566 | `Sobolev.WkpU.eLpNorm_eq_multiDerivELpNorm_of_isWeakMultiDerivU` | Superseded | `MemWkp.weakPartialDeriv_ae_eq` with Mathlib `eLpNorm_congr_ae`. |
| 568 | `Sobolev.WkpU.isWeakMultiDerivU_multiWeakDeriv` | Superseded | `MemWkp.hasWeakLineDeriv_weakPartialDeriv`, `memWkp_iff_weakPartialDeriv`. |
| 570 | `Sobolev.WkpU.memLp_multiWeakDeriv` | Superseded | `MemWkp.memLp_weakPartialDeriv`. |
| 571 | `Sobolev.mem_WkpU_iff_multi` | Superseded | `memWkp_iff_exists_multiIndex` (`n ≥ 1`). |
| 572 | `Sobolev.WkpU.iSup_derivELpNorm_eq_sup_multi` | Bridge/convention | The old `W^{k,∞}` norm is defined as a sup over tuples; this identity is about that definition. Core's `W^{k,∞}` norm is `WkpSpace.norm_eq_iSup` (Frobenius). |
| 573 | `Sobolev.WkpU.norm_eq_sup_multi_top` | Bridge/convention | As row 572. |
| 574 | `Sobolev.WkpU.norm_eq_sup_eLpNorm_top` | Bridge/convention | As row 572. |
| 575 | `Sobolev.WkpU.multiDerivLpNorm_le_norm_top` | Ported | `WkpSpace.toReal_eLpNorm_weakPartialDeriv_le_norm` (`Core/Basic/Euclidean/PartialDerivNorm.lean`; every `1 ≤ p ≤ ∞`). |
| 576 | `Sobolev.exists_norm_tendsto_of_cauchy_norm` | Superseded | Mathlib `cauchySeq_tendsto_of_complete` with `Metric.cauchySeq_iff`. |
| 577 | `Sobolev.WkpU.exists_limit_of_cauchy_top` | Superseded | `WkpSpace.instCompleteSpace`. |

### `Basic/WkpUComponentBookkeeping.lean`

Headlines: Bridge/convention: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 578 | `SobolevClassical.BoundaryApprox.coeFn_finset_sum` | Bridge/convention | Coercion bookkeeping for sums in the old `WkpU` (Mathlib `MeasureTheory.Lp.coeFn_add`). |
| 588 | `SobolevClassical.sum_smul_proj_apply_single` | Bridge/convention | Coordinate bookkeeping on `Fin d → ℝ`. |

### `Basic/WkpUSuccInduction.lean`

Headlines: Superseded: 5.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 589 | `Sobolev.isWeakMultiDerivU_cons` | Superseded | `HasWeakFTaylorSeriesUpTo.hasWeakLineDeriv_apply_single`. |
| 590 | `Sobolev.WkpU.mem_of_le` | Superseded | `MemWkp.of_le`. |
| 591 | `Sobolev.mem_WkpU_zero_iff` | Superseded | `memWkp_zero_iff`. |
| 592 | `Sobolev.WkpU.isWeakMultiDerivU_derivElem` | Superseded | `MemWkp.hasWeakFDeriv_weakFDeriv`, `MemWkp.weakPartialDeriv_single_ae_eq`. |
| 593 | `Sobolev.mem_WkpU_succ_of_forall` | Superseded | `memWkp_succ_iff`. |

### `Classical/Basic.lean`

Headlines: Superseded: 5, Ported: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 897 | `ClassicalSobolev.euclidBallAt_mono` | Superseded | Mathlib `Metric.ball_subset_ball`. |
| 898 | `ClassicalSobolev.eucDist_le_of_mem_euclidBallAt` | Superseded | Mathlib `dist_triangle_right` with `Metric.mem_ball`. |
| 899 | `ClassicalSobolev.volume_euclidBallAt` | Superseded | Mathlib `EuclideanSpace.volume_ball` (`InnerProductSpace.volume_ball`). |
| 900 | `ClassicalSobolev.volume_euclidBallAt_eq_mul` | Superseded | Mathlib `MeasureTheory.Measure.addHaar_ball`. |
| 901 | `ClassicalSobolev.exists_cutoff_euclidBallAt` | Ported | `exists_cutoff_ball` (`Toolkit/Calculus/Cutoffs/ConcentricBallCutoff.lean`): `‖Dζ‖ ≤ C₀/(r - ρ)`, `C₀` universal; implies the old `\|∂ᵢζ\|` bound. |
| 902 | `ClassicalSobolev.gradNormW1_restrictTo_ae` | Superseded | `MemWkp.weakIteratedFDeriv_mono_set_ae_eq` (`j = 1`). |

### `Classical/Bridge/All.lean`

No headline rows. File category: **Bridge/convention**. Import aggregator of `Classical/Bridge` (not in the ledger).

### `Classical/Bridge/Conventions.lean`

Headlines: Bridge/convention: 9.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 958 | `MathlibSobolevBridge.hsENormSqU_le` | Bridge/convention | Compares the Fourier/Bessel-potential conventions of three old Hˢ definitions (`FourierSobolevL2`, `HsUnitaryL2`, `BesselPotentialLp`). Core has one `BesselPotentialSpace` over Mathlib's `MemSobolev`. |
| 959 | `MathlibSobolevBridge.hsENormSq_le` | Bridge/convention | Compares the Fourier/Bessel-potential conventions of three old Hˢ definitions (`FourierSobolevL2`, `HsUnitaryL2`, `BesselPotentialLp`). Core has one `BesselPotentialSpace` over Mathlib's `MemSobolev`. |
| 960 | `MathlibSobolevBridge.memHsU_iff_memHs` | Bridge/convention | Compares the Fourier/Bessel-potential conventions of three old Hˢ definitions (`FourierSobolevL2`, `HsUnitaryL2`, `BesselPotentialLp`). Core has one `BesselPotentialSpace` over Mathlib's `MemSobolev`. |
| 962 | `MathlibSobolevBridge.distLpNorm_two_fourierMultiplierCLM_le` | Bridge/convention | Compares the Fourier/Bessel-potential conventions of three old Hˢ definitions (`FourierSobolevL2`, `HsUnitaryL2`, `BesselPotentialLp`). Core has one `BesselPotentialSpace` over Mathlib's `MemSobolev`. |
| 972 | `MathlibSobolevBridge.distLpNorm_op_le` | Bridge/convention | Compares the Fourier/Bessel-potential conventions of three old Hˢ definitions (`FourierSobolevL2`, `HsUnitaryL2`, `BesselPotentialLp`). Core has one `BesselPotentialSpace` over Mathlib's `MemSobolev`. |
| 973 | `MathlibSobolevBridge.distLpNorm_besselPotential_le` | Bridge/convention | Compares the Fourier/Bessel-potential conventions of three old Hˢ definitions (`FourierSobolevL2`, `HsUnitaryL2`, `BesselPotentialLp`). Core has one `BesselPotentialSpace` over Mathlib's `MemSobolev`. |
| 974 | `MathlibSobolevBridge.hasBesselRep_two_iff` | Bridge/convention | Compares the Fourier/Bessel-potential conventions of three old Hˢ definitions (`FourierSobolevL2`, `HsUnitaryL2`, `BesselPotentialLp`). Core has one `BesselPotentialSpace` over Mathlib's `MemSobolev`. |
| 975 | `MathlibSobolevBridge.eLpNorm_eq_distLpNorm_of_hasBesselRep` | Bridge/convention | Compares the Fourier/Bessel-potential conventions of three old Hˢ definitions (`FourierSobolevL2`, `HsUnitaryL2`, `BesselPotentialLp`). Core has one `BesselPotentialSpace` over Mathlib's `MemSobolev`. |
| 977 | `MathlibSobolevBridge.memSobolev_iff_exists_hasBesselRep` | Bridge/convention | Compares the Fourier/Bessel-potential conventions of three old Hˢ definitions (`FourierSobolevL2`, `HsUnitaryL2`, `BesselPotentialLp`). Core has one `BesselPotentialSpace` over Mathlib's `MemSobolev`. |

### `Classical/Bridge/ConventionsLp.lean`

Headlines: Bridge/convention: 3.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 985 | `MathlibSobolevBridge.exists_distLpNorm_op_le` | Bridge/convention | Compares the old `BesselPotentialLp.op` with Mathlib's `besselPotential` (`p ≠ 2`). Core uses Mathlib's `besselPotential` only. |
| 986 | `MathlibSobolevBridge.exists_distLpNorm_besselPotential_le_op` | Bridge/convention | Compares the old `BesselPotentialLp.op` with Mathlib's `besselPotential` (`p ≠ 2`). Core uses Mathlib's `besselPotential` only. |
| 987 | `MathlibSobolevBridge.memSobolev_iff_exists_hasBesselRep_of_lt` | Bridge/convention | Compares the old `BesselPotentialLp.op` with Mathlib's `besselPotential` (`p ≠ 2`). Core uses Mathlib's `besselPotential` only. |

### `Classical/Bridge/Fractional.lean`

Headlines: Bridge/convention: 4.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 988 | `MathlibSobolevBridge.mem_Wsp_two_iff_memSobolev` | Bridge/convention | Identifies the old fractional `Wsp` (on `Fin d → ℝ`) with `MemSobolev`; Core's fractional spaces live in `Core/Fractional/`. |
| 989 | `MathlibSobolevBridge.W.distLpNorm_besselPotential_le` | Bridge/convention | Identifies the old fractional `Wsp` (on `Fin d → ℝ`) with `MemSobolev`; Core's fractional spaces live in `Core/Fractional/`. |
| 990 | `MathlibSobolevBridge.W.norm_le_distLpNorm_besselPotential` | Bridge/convention | Identifies the old fractional `Wsp` (on `Fin d → ℝ`) with `MemSobolev`; Core's fractional spaces live in `Core/Fractional/`. |
| 991 | `MathlibSobolevBridge.mem_Wsp_two_iff_besovNorm` | Bridge/convention | Identifies the old fractional `Wsp` (on `Fin d → ℝ`) with `MemSobolev`; Core's fractional spaces live in `Core/Fractional/`. |

### `Classical/Bridge/L2.lean`

Headlines: Bridge/convention: 4.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 1001 | `MathlibSobolevBridge.smulLeft_fourier_apply` | Bridge/convention | Identifies Mathlib's `MemSobolev s 2` with the old `FourierSobolevL2.MemHs`; Core: `memSobolev_two_iff_lintegral`, `memSobolev_two_iff_lintegral_lt_top`. |
| 1005 | `MathlibSobolevBridge.memSobolev_iff_memHs` | Bridge/convention | Identifies Mathlib's `MemSobolev s 2` with the old `FourierSobolevL2.MemHs`; Core: `memSobolev_two_iff_lintegral`, `memSobolev_two_iff_lintegral_lt_top`. |
| 1006 | `MathlibSobolevBridge.distLpNorm_besselPotential_eq` | Bridge/convention | Identifies Mathlib's `MemSobolev s 2` with the old `FourierSobolevL2.MemHs`; Core: `memSobolev_two_iff_lintegral`, `memSobolev_two_iff_lintegral_lt_top`. |
| 1007 | `MathlibSobolevBridge.besovNorm_lt_top_iff_memHs` | Bridge/convention | Identifies Mathlib's `MemSobolev s 2` with the old `FourierSobolevL2.MemHs`; Core: `memSobolev_two_iff_lintegral`, `memSobolev_two_iff_lintegral_lt_top`. |

### `Classical/Bridge/Tempered.lean`

Headlines: Bridge/convention: 5.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 1015 | `MathlibSobolevBridge.Tempered.exists_besselPotential_eq_of_memHs` | Bridge/convention | Identifies the old `EllipticRegularityTempered.MemHs` with `MemSobolev`; Core: `memSobolev_two_iff_lintegral`. |
| 1016 | `MathlibSobolevBridge.Tempered.memSobolev_of_memHs` | Bridge/convention | Identifies the old `EllipticRegularityTempered.MemHs` with `MemSobolev`; Core: `memSobolev_two_iff_lintegral`. |
| 1017 | `MathlibSobolevBridge.Tempered.distLpNorm_besselPotential_eq` | Bridge/convention | Identifies the old `EllipticRegularityTempered.MemHs` with `MemSobolev`; Core: `memSobolev_two_iff_lintegral`. |
| 1018 | `MathlibSobolevBridge.Tempered.exists_memHs_of_memSobolev` | Bridge/convention | Identifies the old `EllipticRegularityTempered.MemHs` with `MemSobolev`; Core: `memSobolev_two_iff_lintegral`. |
| 1019 | `MathlibSobolevBridge.Tempered.memSobolev_two_iff_exists_memHs` | Bridge/convention | Identifies the old `EllipticRegularityTempered.MemHs` with `MemSobolev`; Core: `memSobolev_two_iff_lintegral`. |

### `Classical/Bridge/WeakDeriv.lean`

Headlines: Superseded: 2, Bridge/convention: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 1026 | `MathlibSobolevBridge.fourierFn_toL2C_of_isWeakMultiDerivU` | Superseded | `hasWeakLineDeriv_iff_fourier` / `hasWeakLineDeriv_coeFn_iff_fourier` (`𝓕(∂ᵥf) = 2πi⟪ξ, v⟫ 𝓕f`). |
| 1029 | `MathlibSobolevBridge.exists_isWeakMultiDerivU_of_memLp` | Superseded | `exists_hasWeakLineDeriv_of_memLp_fourier`. |
| 1037 | `MathlibSobolevBridge.hsENormSq_succ` | Bridge/convention | Recursion for the old Fourier-side norm `hsENormSq`; Core computes `‖u‖²_{W^{k,2}}` on the Fourier side in `WkpSpace.ofReal_norm_sq_eq_lintegral`. |
| 1051 | `MathlibSobolevBridge.mem_wkp_iff_memHs` | Bridge/convention | `W^{k,2}(ℝᵈ) = Hᵏ` stated between two old definitions; Core: `memWkp_two_iff_memSobolev`. |

### `Classical/Isoperimetric.lean`

Headlines: Superseded: 2, Ported: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 903 | `ClassicalSobolev.ae_eq_inter_setOf` | Superseded | Mathlib `measure_congr` / `ae_eq_set` (helper). |
| 904 | `ClassicalSobolev.setLIntegral_inter_setOf_congr` | Superseded | Mathlib `Measure.restrict_congr_set`, `lintegral_congr_ae` (helper). |
| 905 | `ClassicalSobolev.isoperimetric` | Ported | `exists_isoperimetric` (`Core/Poincare/Mean/Isoperimetric.lean`). |
| 906 | `ClassicalSobolev.isoperimetric_of_subset` | Ported | `exists_isoperimetric_of_subset`. |

### `Classical/ParabolicEmbedding.lean`

Headlines: Ported: 2, Blocked: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 914 | `ClassicalSobolev.eLpNorm_le_mul_rpow_of_mem_WkpU0` | Ported | `MemWkpZero.eLpNorm_le_mul_rpow_of_forall_testFunction` (`Core/Embeddings/SobolevInequality/GagliardoNirenberg.lean`; any `p ≥ 1`, Banach values). |
| 917 | `ClassicalSobolev.eLpNorm_le_gagliardoNirenberg` | Ported | `exists_eLpNorm_le_gagliardoNirenberg`. |
| 918 | `ClassicalSobolev.eLpNorm_le_parabolic_mul` | Blocked | Parabolic embedding `L^∞(L²) ∩ L²(W₀^{1,2}) ⊂ L^{2(n+2)/n}`: time-dependent (functions on `I × U`). The spatial input (row 917) is ported. |
| 919 | `ClassicalSobolev.eLpNorm_le_parabolic` | Blocked | As row 918 (additive form). |

### `Classical/Poincare.lean`

Headlines: Ported: 4.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 926 | `ClassicalSobolev.eLpNorm_sub_setAverage_le_of_ρ` | Ported | `MemWkp.eLpNorm_sub_setAverage_le` (`Core/Poincare/Mean/Basic.lean`; constant `2 (n μ(B(0,1)) + 2) / n`, smaller than the old `poincareConst d`; on `ℝⁿ`: `MemWkp.eLpNorm_sub_setAverage_le_euclideanSpace`) and `eLpNorm_sub_setAverage_le_of_kernel_bound`. |
| 927 | `ClassicalSobolev.eLpNorm_sub_setAverage_le` | Ported | `exists_eLpNorm_sub_setAverage_le`, explicit `MemWkp.eLpNorm_sub_setAverage_le` (`S` need not be measurable; no `D > 0` hypothesis). |
| 928 | `ClassicalSobolev.eLpNorm_le_of_ae_eq_zero` | Ported | `exists_eLpNorm_le_of_ae_eq_zero`, explicit `MemWkp.eLpNorm_le_of_ae_eq_zero`. |
| 929 | `ClassicalSobolev.eLpNorm_sub_average_le` | Ported | `exists_eLpNorm_sub_average_le`, explicit `MemWkp.eLpNorm_sub_average_le`. |

### `Classical/Poincare/SmoothPotential.lean`

Headlines: Ported: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 1057 | `ClassicalSobolev.enorm_sub_setAverage_le_of_contDiffOn` | Ported | `enorm_sub_setAverage_le_of_contDiffOn` (`Core/Poincare/Mean/PotentialEstimate.lean`; constant `Dⁿ/n` instead of `(2D)ⁿ/n`). |

### `Classical/Poincare/SobolevPotential.lean`

Headlines: Ported: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 1072 | `ClassicalSobolev.ae_enorm_sub_setAverage_le_of_tendsto` | Ported | The limit argument is part of `MemWkp.ae_enorm_sub_setAverage_le`. |
| 1074 | `ClassicalSobolev.ae_enorm_sub_setAverage_le` | Ported | `MemWkp.ae_enorm_sub_setAverage_le` (any measurable `S ⊆ Ω`, no inner set needed). |

### `Classical/RieszPotential.lean`

Headlines: Ported: 4.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 939 | `ClassicalSobolev.lintegral_rieszKer_le` | Ported | `lintegral_rieszKernel_le` (`Core/Embeddings/Cone/RieszPotential.lean`; constant `n Î¼(B(0,1)) + 1`, smaller than the old `kerConst d`; on `ââ¿`: `lintegral_rieszKernel_le_euclideanSpace`) and `exists_lintegral_rieszKernel_le`. |
| 943 | `ClassicalSobolev.eLpNorm_rieszPot_le` | Ported | `eLpNorm_lintegral_rieszKernel_le` (Schur test). |
| 944 | `ClassicalSobolev.setLIntegral_rieszPot_le` | Ported | `setLIntegral_lintegral_rieszKernel_le`. |
| 945 | `ClassicalSobolev.eLpNorm_rieszPot_le_volume_rpow` | Ported | `eLpNorm_lintegral_rieszKernel_le_measure_rpow` (constant `n Î¼(B(0,1)) + 1`) and `exists_eLpNorm_lintegral_rieszKernel_le_measure_rpow`. |

### `Classical/Sobolev.lean`

Headlines: Ported: 3, Superseded: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 946 | `ClassicalSobolev.toLowerExp_mem_WkpU0` | Ported | `MemWkpZero.mono_exponent` (`Core/Embeddings/SobolevInequality/Support.lean`; any `k`, `μ Ω < ∞` instead of bounded). |
| 947 | `ClassicalSobolev.eLpNorm_le_gradNorm_of_mem_WkpU0` | Superseded | `MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_sobolevConjugate` (constant independent of `Ω`). |
| 948 | `ClassicalSobolev.eLpNorm_top_le_of_mem_WkpU0_one_dim` | Ported | `MemWkpZero.eLpNorm_top_le_of_real` (`Core/Embeddings/SobolevInequality/OneDimensional.lean`, `Ω ⊆ ℝ`) and `exists_eLpNorm_top_le_of_finrank_eq_one` (`dim E = 1`). |
| 949 | `ClassicalSobolev.eLpNorm_le_volume_rpow_mul_of_ae_eq_zero` | Ported | `exists_eLpNorm_le_measure_rpow_mul_of_ae_eq_zero` (`μ Ω < ∞` instead of bounded). |

### `Classical/Truncation.lean`

Headlines: Superseded: 4.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 951 | `ClassicalSobolev.posPartSub_coe` | Superseded | `MemWkp.posPart_sub_const_of_measure_ne_top`. |
| 952 | `ClassicalSobolev.weakDeriv_posPartSub_ae` | Superseded | `MemWkp.weakFDeriv_posPart_sub_const`. |
| 953 | `ClassicalSobolev.gradNormW1_posPartSub_ae` | Superseded | `MemWkp.weakFDeriv_posPart_sub_const` (norms). |
| 954 | `ClassicalSobolev.exists_truncation` | Superseded | `MemWkp.min_max_sub_const_of_measure_ne_top`, `MemWkp.weakFDeriv_min_max_sub_const`. |

### `Euclidean/All.lean`

No headline rows. File category: **Bridge/convention**. Import aggregator of `Euclidean` (not in the ledger).

### `Euclidean/BesovNorm.lean`

Headlines: Missing, deferred: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 2458 | `EuclideanSobolev.exists_besovNorm_toL2_equiv` | Missing, deferred | `Hˢ = B^s_{2,2}` with norm equivalence (link to `Toolkit/FunctionSpaces/Besov`); Core has no Besov norm on `BesselPotentialSpace`. Not ported. |

### `Euclidean/Bracket.lean`

Headlines: Ported: 4, Superseded: 5.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 2466 | `EuclideanSobolev.bracket_le_add` | Ported | `bracket_le_add` (`Bessel/Bracket.lean`). |
| 2467 | `EuclideanSobolev.rpow_bracket_le_add` | Ported | `rpow_bracket_le_add`. |
| 2468 | `EuclideanSobolev.abs_rpow_bracket_sub_le` | Ported | `abs_rpow_bracket_sub_le`. |
| 2469 | `EuclideanSobolev.bracket_le_one_add` | Superseded | Mathlib `sqrt_one_add_norm_sq_le`. |
| 2472 | `EuclideanSobolev.one_add_norm_le_bracket` | Superseded | Mathlib `one_add_norm_le_sqrt_two_mul_sqrt`. |
| 2473 | `EuclideanSobolev.bracket_le_add_norm_sub` | Ported | `bracket_le_add_norm_sub` (`Bessel/Bracket.lean`). |
| 2483 | `EuclideanSobolev.bracket_rpow_eq` | Superseded | Mathlib `Real.sqrt_eq_rpow` with `Real.rpow_mul`. |
| 2484 | `EuclideanSobolev.bracket_rpow_mono` | Superseded | Mathlib `Real.rpow_le_rpow_of_exponent_le` (`1 ≤ ⟨ξ⟩`). |
| 2490 | `EuclideanSobolev.bracket_rpow_sub_nat` | Superseded | Mathlib `Real.rpow_sub`, `Real.rpow_natCast`. |

### `Euclidean/BracketCalculus.lean`

No headline rows. File category: **Superseded**. Calculus of `⟨ξ⟩^p` (no headlines); Mathlib `Real.sqrt`/`rpow` calculus and `Mathlib/Analysis/SpecialFunctions/JapaneseBracket.lean`.

### `Euclidean/Commutator.lean`

Headlines: Missing, deferred: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 2520 | `EuclideanSobolev.norm_commutator_le` | Missing, deferred | Kato–Ponce commutator `[Λˢ, f] g` on the Fourier side; needs a product on `BesselPotentialSpace` (not in Core). Not ported. |
| 2521 | `EuclideanSobolev.commFn_eq` | Missing, deferred | As row 2520. |

### `Euclidean/Embedding.lean`

Headlines: Superseded: 5, Missing, deferred: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 2528 | `EuclideanSobolev.wiener_le` | Superseded | `BesselPotentialSpace.lintegral_enorm_fourierRep_le` (`‖𝓕u‖_{L¹} ≤ C ‖u‖_{Hˢ}`). |
| 2532 | `EuclideanSobolev.norm_toC_le_wiener` | Superseded | Mathlib `VectorFourier.norm_fourierIntegral_le_integral_norm`. |
| 2533 | `EuclideanSobolev.norm_toC_le` | Superseded | `BesselPotentialSpace.norm_toZeroAtInfty_le`. |
| 2534 | `EuclideanSobolev.toL2_ae_eq_toC` | Superseded | `BesselPotentialSpace.ae_eq_fourierInv_fourierRep`. |
| 2535 | `EuclideanSobolev.toC_injective` | Missing, deferred | Injectivity of the continuous representative; a corollary of `BesselPotentialSpace.toDistribution_apply_eq_integral` but not stated in Core. Not ported. |
| 2536 | `EuclideanSobolev.contDiff_toC` | Superseded | `BesselPotentialSpace.contDiff_fourierInv` / `exists_contDiff_rep` (`Cⁿ` for `s > n + d/2`). |
| 2537 | `EuclideanSobolev.fderiv_toC` | Missing, deferred | Formula `∂ᵥ(𝓕⁻F) = 𝓕⁻(∂ᵥF)` for the continuous representative; not in Core. Not ported. |

### `Euclidean/Mollifier.lean`

The file was deleted on 2026-11-26 (mollifier consolidation, batch B4); its users now use the
Core counterparts below.

Headlines: Bridge/convention: 1, Superseded: 16, Ported: 1, Missing, deferred: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 2539 | `EuclideanSobolev.kerConv_eq` | Bridge/convention | Unfolds the old `kerConv` into Mathlib's convolution. |
| 2540 | `EuclideanSobolev.enorm_kerConv_le` | Superseded | Mathlib `enorm_integral_le_lintegral_enorm`. |
| 2541 | `EuclideanSobolev.integrable_kerConv` | Superseded | Mathlib `HasCompactSupport.convolutionExists_left` (`ConvolutionExistsAt`). |
| 2542 | `EuclideanSobolev.continuous_kerConv` | Superseded | Mathlib `HasCompactSupport.continuous_convolution_left`. |
| 2544 | `EuclideanSobolev.integrable_inner_kernel` | Superseded | Mathlib `integral_inner` (integrability of `⟪w, ·⟫ ∘ f`). |
| 2545 | `EuclideanSobolev.inner_kerConv` | Superseded | Mathlib `integral_inner`. |
| 2546 | `EuclideanSobolev.contDiff_kerConv` | Superseded | `contDiffOn_convolution_left_of_locallyIntegrableOn` (Mathlib `HasCompactSupport.contDiff_convolution_left`). |
| 2547 | `EuclideanSobolev.fderiv_kerConv_apply` | Superseded | `fderiv_normed_convolution_apply`, `hasFDerivAt_convolution_left_of_locallyIntegrableOn`. |
| 2548 | `EuclideanSobolev.eLpNorm_le_lintegral_mul_of_enorm_le` | Ported | `eLpNorm_le_lintegral_mul_of_enorm_le` (`Toolkit/MeasureTheory/YoungConvolutionENNReal.lean`; also `p = ∞`). |
| 2554 | `EuclideanSobolev.mollifier_nonneg` | Superseded | Mathlib `ContDiffBump.nonneg_normed` (Core's mollifiers are `ContDiffBump.normed`, `bumpOfRadius`). |
| 2558 | `EuclideanSobolev.lintegral_mollifier` | Superseded | Mathlib `ContDiffBump.integral_normed`. |
| 2560 | `EuclideanSobolev.mollifier_eq_zero` | Superseded | Mathlib `ContDiffBump.support_normed_eq`. |
| 2561 | `EuclideanSobolev.fderiv_mollifier_eq_zero` | Superseded | Mathlib `tsupport_fderiv_subset` with `ContDiffBump.support_normed_eq`. |
| 2562 | `EuclideanSobolev.exists_mollifier_bound` | Superseded | Mathlib `ContDiffBump.normed_le_div_measure_closedBall_rOut`. |
| 2563 | `EuclideanSobolev.exists_fderiv_mollifier_bound` | Missing, deferred | `\|∇ρ_ε\| ≤ M ε^{-n-1}` uniformly in `ε` for a fixed-shape mollifier family; not in Core/Mathlib. Not ported (time). |
| 2564 | `EuclideanSobolev.eLpNorm_kerConv_mollifier_le` | Superseded | `eLpNorm_normed_convolution_le` (Young for a normalized bump). |
| 2567 | `EuclideanSobolev.lintegral_boxKernel` | Superseded | Mathlib `MeasureTheory.Measure.addHaar_ball`. |
| 2569 | `EuclideanSobolev.exists_eLpNorm_kerConv_mollifier_sub_le` | Superseded | `tendsto_eLpNorm_normed_convolution_sub` (every `g ∈ Lᵖ`, more general). |
| 2570 | `EuclideanSobolev.tendsto_eLpNorm_kerConv_mollifier_sub` | Superseded | `tendsto_eLpNorm_normed_convolution_sub`. |

### `Euclidean/Multiplier.lean`

Headlines: Missing, deferred: 10, Superseded: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 2574 | `EuclideanSobolev.coeFn_mult` | Missing, deferred | Fourier multipliers `Hˢ → Hᵗ` with symbol bounds; Core has `fourierRepₗᵢ` but no multiplier operator. Not ported. |
| 2575 | `EuclideanSobolev.norm_mult_le` | Missing, deferred | As row 2574. |
| 2576 | `EuclideanSobolev.mult_mult` | Missing, deferred | As row 2574. |
| 2577 | `EuclideanSobolev.inner_mult_left` | Missing, deferred | As row 2574. |
| 2582 | `EuclideanSobolev.incl_injective` | Superseded | `BesselPotentialSpace.inclusion` is the identity on the underlying distributions (`toDistribution`), hence injective. |
| 2586 | `EuclideanSobolev.norm_bessel` | Missing, deferred | `Λʳ : Hˢ → H^{s-r}` as an isometry; Core has `BesselPotentialSpace.besselLpₗᵢ` (`Hˢ ≃ L²`) only. Not ported. |
| 2597 | `EuclideanSobolev.proj_proj` | Missing, deferred | Fourier truncation `P_R` on `Hˢ`; not in Core. Not ported. |
| 2598 | `EuclideanSobolev.inner_proj_left` | Missing, deferred | As row 2597. |
| 2599 | `EuclideanSobolev.norm_proj_le` | Missing, deferred | As row 2597. |
| 2600 | `EuclideanSobolev.tendsto_proj` | Missing, deferred | As row 2597. |
| 2605 | `EuclideanSobolev.norm_projSmooth_le` | Missing, deferred | As row 2597. |

### `Euclidean/PointwiseBound.lean`

Headlines: Superseded: 4, Bridge/convention: 2, Missing, deferred: 4.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 2614 | `EuclideanSobolev.dirDL_perm` | Superseded | Mathlib `ContDiffAt.iteratedFDeriv_comp_perm` (symmetry of iterated derivatives). |
| 2615 | `EuclideanSobolev.dirDL_eq` | Bridge/convention | Unfolds the old iterated directional derivative `dirDL` into `iteratedFDeriv`. |
| 2616 | `EuclideanSobolev.dirDL_ofFn` | Bridge/convention | As row 2615. |
| 2617 | `EuclideanSobolev.dirDL_comp_affine` | Superseded | Mathlib `ContinuousLinearMap.iteratedFDeriv_comp_right` with `iteratedFDeriv_comp_add_left`. |
| 2618 | `EuclideanSobolev.dirDL_comp_clm` | Superseded | Mathlib `ContinuousLinearMap.iteratedFDeriv_comp_right`. |
| 2619 | `EuclideanSobolev.enorm_le_lintegral_Icc` | Missing, deferred | One-dimensional bound `\|f(a)\| ≤ ∫_a^{a+1} (\|f\| + \|f'\|)` (input of row 2631). Not ported (time). |
| 2627 | `EuclideanSobolev.enorm_le_sum_lintegral_unitCube_of_family` | Missing, deferred | Pointwise unit-cube Sobolev bound `\|u(x)\| ≤ Σ_T ∫_{x+[0,1]^ι} \|∂_T u\|`; stated on `ι → ℝ` (coordinates must go on `EuclideanSpace`). Not ported (time). |
| 2631 | `EuclideanSobolev.enorm_le_sum_lintegral_unitCube` | Missing, deferred | As row 2627. |
| 2633 | `EuclideanSobolev.mul_enorm_le_sum_sqrt_lintegral` | Missing, deferred | Weighted `L²` version of row 2627. Not ported (time). |
| 2634 | `EuclideanSobolev.norm_le_sum_basis` | Superseded | `norm_le_sum_norm_apply_single` (`Core/Euclidean/Norm.lean`). |

### `Euclidean/Product.lean`

Headlines: Superseded: 2, Missing, deferred: 4.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 2637 | `EuclideanSobolev.conv_comm` | Superseded | Mathlib `MeasureTheory.convolution_comm`. |
| 2640 | `EuclideanSobolev.integrable_conv` | Superseded | Mathlib `MeasureTheory.Integrable.integrable_convolution`. |
| 2674 | `EuclideanSobolev.norm_mul_le` | Missing, deferred | Tame product estimate in `Hˢ` (Fourier side); no product on `BesselPotentialSpace` in Core. Not ported. |
| 2683 | `EuclideanSobolev.norm_mulCLM_apply_le` | Missing, deferred | `Hˢ` is an algebra for `s > n/2`; not in Core. Not ported. |
| 2684 | `EuclideanSobolev.mulCLM_comm` | Missing, deferred | As row 2683. |
| 2685 | `EuclideanSobolev.toC_mulCLM` | Missing, deferred | As row 2683. |

### `Euclidean/Representative.lean`

Headlines: Missing, deferred: 5.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 2695 | `EuclideanSobolev.toC_incl` | Missing, deferred | Compatibility of the continuous representative with `BesselPotentialSpace.inclusion`; not stated in Core. Not ported. |
| 2696 | `EuclideanSobolev.im_toC_of_isReal` | Missing, deferred | Real elements have real representatives; Core has no real-part structure on `Hˢ`. Not ported. |
| 2697 | `EuclideanSobolev.norm_incl_sq_le_interp` | Missing, deferred | Additive interpolation `‖F‖²_{Hᵗ} ≤ R^{2(t-r)} ‖F‖²_{Hʳ} + R^{-2(s-t)} ‖F‖²_{Hˢ}`; follows from `BesselPotentialSpace.norm_le_norm_rpow_mul_norm_rpow` plus Young but is not stated. Not ported. |
| 2698 | `EuclideanSobolev.VHs.norm_incl_sq_le_interp` | Missing, deferred | Vector version of row 2697. Not ported. |
| 2699 | `EuclideanSobolev.VHs.continuousOn_incl_of_bounded` | Missing, deferred | Continuity of `Hˢ`-bounded paths into `Hᵗ` (`t < s`); not in Core. Not ported. |

### `Euclidean/VectorField.lean`

Headlines: Missing, deferred: 14.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 2701 | `EuclideanSobolev.Hs.IsReal.incl` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2702 | `EuclideanSobolev.Hs.IsReal.bessel` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2704 | `EuclideanSobolev.Hs.IsReal.projSmooth` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2705 | `EuclideanSobolev.Hs.IsReal.mulCLM` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2731 | `EuclideanSobolev.VHs.tendsto_projSmooth_incl` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2733 | `EuclideanSobolev.VHs.IsReal.incl` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2734 | `EuclideanSobolev.VHs.IsReal.bessel` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2735 | `EuclideanSobolev.VHs.IsReal.pderiv` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2736 | `EuclideanSobolev.VHs.IsReal.projSmooth` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2739 | `EuclideanSobolev.VHs.isClosed_realPart` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2745 | `EuclideanSobolev.VHs.eq_zero_of_re_pair` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2746 | `EuclideanSobolev.VHs.isClosed_incl_image_realPart_closedBall` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2753 | `EuclideanSobolev.RVHs.denseRange_incl` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |
| 2754 | `EuclideanSobolev.RVHs.not_finiteDimensional` | Missing, deferred | Vector-valued `Hˢ(V; ℂᵐ)` and its real part (`IsReal`, `RVHs`), built on the old Fourier-side `HsSpace.Hs`; Core has no real-part structure on `BesselPotentialSpace`. Not ported. |

### `WeakDerivatives/AbsWeakDerivative1D.lean`

Headlines: Superseded: 4, Ported: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5218 | `WeakDeriv1D.IsWeakDerivOn.congr_left` | Superseded | `HasWeakLineDeriv.congr_ae`. |
| 5219 | `WeakDeriv1D.IsWeakDerivOn.const_mul_add_const` | Superseded | `HasWeakLineDeriv.const_smul`, `HasWeakLineDeriv.add`, `hasWeakFDeriv_const`. |
| 5222 | `WeakDeriv1D.integral_abs_mul_deriv` | Superseded | `HasWeakFDeriv.abs` applied to `id` (`hasWeakFDeriv_of_contDiff`). |
| 5223 | `WeakDeriv1D.abs_isWeakDerivOn` | Superseded | `HasWeakFDeriv.abs` (`D\|u\| = sign u • Du`, any open set, vector of directions). |
| 5224 | `WeakDeriv1D.sign_not_isWeakDerivOn` | Ported | `not_hasWeakLineDeriv_sign` (`Core/Embeddings/Representatives/OneDimensional.lean`). |

### `WeakDerivatives/ClassicalWeakDerivatives.lean`

Headlines: Superseded: 3.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5235 | `Sobolev.integral_mul_iterDerivAlong_eq` | Superseded | `HasWeakFTaylorSeriesUpTo.setIntegral_iteratedFDeriv_smul_eq` with `memWkp_of_contDiffOn`. |
| 5236 | `Sobolev.iterDerivAlong_rev_two` | Superseded | Mathlib `ContDiffAt.isSymmSndFDerivAt`. |
| 5237 | `Sobolev.isWeakMultiDerivU_contClass_iter` | Superseded | `weakIteratedFDeriv_ae_eq_iteratedFDeriv`, `memWkp_of_contDiffOn`. |

### `WeakDerivatives/ConstantOfZeroGradient.lean`

Headlines: Superseded: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5239 | `Sobolev.WkpU.exists_ae_eq_const_of_weakDeriv_zero` | Superseded | `exists_ae_eq_const_of_hasWeakFDeriv_zero` (any preconnected open set). |

### `WeakDerivatives/ContDiffOnWeakDerivative.lean`

Headlines: Superseded: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5244 | `Sobolev.isWeakMultiDerivU_boundedClass` | Superseded | `hasWeakFDeriv_of_contDiffOn` (no boundedness needed). |
| 5247 | `Sobolev.weakDeriv_contDiffOnElem_ae` | Superseded | `weakFDeriv_ae_eq_fderiv`. |

### `WeakDerivatives/HasWeakGradientOnBridges.lean`

Headlines: Superseded: 4.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5248 | `Sobolev.hasWeakGradientOn_of_integral_eq` | Superseded | `hasWeakLineDeriv_iff` (test functions are `C¹_c`). |
| 5249 | `Sobolev.WkpU.weakDeriv_ae_eq_fderiv_of_contDiffOn_subset` | Superseded | `MemWkp.weakIteratedFDeriv_mono_set_ae_eq` with `weakFDeriv_ae_eq_fderiv`. |
| 5250 | `Sobolev.HasWeakGradientOn.congr_grad` | Superseded | `HasWeakFDeriv.congr_ae`. |
| 5251 | `Sobolev.HasWeakGradientOn.of_tendsto` | Superseded | `hasWeakFDeriv_of_tendsto_lintegral`. |

### `WeakDerivatives/IteratedWeakDerivative.lean`

Headlines: Superseded: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5252 | `Sobolev.isWeakMultiDerivU_tail` | Superseded | `HasWeakFTaylorSeriesUpTo.hasWeakLineDeriv_apply_single` with uniqueness `HasWeakLineDeriv.ae_eq`. |
| 5253 | `Sobolev.WkpU.isWeakMultiDerivU_weakDerivClass_tail` | Superseded | `HasWeakFTaylorSeriesUpTo.hasWeakLineDeriv_apply_single`. |

### `WeakDerivatives/JumpNoWeakDerivative.lean`

Headlines: Ported: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5254 | `WeakDeriv1D.indicator_Ioi_not_isWeakDerivOn` | Ported | `not_hasWeakLineDeriv_of_jump` (`G + 1_{(c,∞)} F` with `G, F ∈ C¹` at `c`, `F c ≠ 0`). |

### `WeakDerivatives/LaplacianHessianIdentity.lean`

No headline rows. File category: **Missing, deferred**. `∫ (Δu)² = Σᵢⱼ ∫ (∂ᵢⱼu)²` on `H²₀(Ω)` (two integrations by parts on test functions, then density). The ledger lists no headline here; the identity is not in Core and was not ported (see Questions).

### `WeakDerivatives/SmoothMulWeakDerivAE.lean`

Headlines: Superseded: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5272 | `Sobolev.WkpU.weakDeriv_ae_of_coe_ae_eq_smooth_mul` | Superseded | `HasWeakFDeriv.weakFDeriv_smul_of_contDiffOn`. |
| 5273 | `Sobolev.WkpU.weakDeriv_ae_of_coe_ae_eq_sq_mul` | Superseded | `HasWeakFDeriv.weakFDeriv_smul_of_contDiffOn` with `ψ = η²`. |

### `WeakDerivatives/StepFunctionNoWeakDerivative.lean`

Headlines: Ported: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5275 | `WeakDeriv1D.step_not_isWeakDerivOn` | Ported | `not_hasWeakLineDeriv_of_jump` (`G = 1`, `F = -1`). |

### `WeakDerivatives/W1pOfWeakGradient.lean`

Headlines: Superseded: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5278 | `Sobolev.WkpU_weakDeriv_ae_eq_of_hasWeakGradientOn` | Superseded | `HasWeakFDeriv.weakFDeriv_ae_eq`. |
| 5280 | `Sobolev.exists_WkpU_of_hasWeakGradientOn` | Superseded | `memWkp_one_iff`. |

### `WeakDerivatives/WeakDerivCLM.lean`

Headlines: Superseded: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5286 | `Sobolev.WkpU.derivtoLp_const_smul` | Superseded | `WkpSpace.derivLp` is linear (`WkpSpace.derivLp_sub`, `WkpSpace.continuous_derivLp`). |
| 5287 | `Sobolev.WkpU.derivtoLp_add` | Superseded | As row 5286. |

### `WeakDerivatives/WeakDerivative.lean`

No headline rows. File category: **Superseded**. Old definitions `IsWeakMultiDerivU`, `HasWeakMultiDerivU`, `HasWeakGradientOn`, ...; Core: `HasWeakLineDeriv`, `HasWeakFDeriv`, `weakIteratedFDeriv`.

### `WeakDerivatives/WeakDerivative1D.lean`

Headlines: Bridge/convention: 1, Superseded: 2, Ported: 2.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5318 | `WeakDeriv1D.isWeakDerivOn_iff_setIntegral` | Bridge/convention | Unfolds the old `IsWeakDerivOn`; Core form `hasWeakLineDeriv_iff`. |
| 5320 | `WeakDeriv1D.isWeakDerivOn_of_contDiff` | Superseded | `hasWeakFDeriv_of_contDiff`. |
| 5324 | `WeakDeriv1D.heaviside_hasDerivAt` | Superseded | Mathlib `hasDerivAt_const` with `Filter.EventuallyEq.hasDerivAt_iff` (locally constant). |
| 5328 | `WeakDeriv1D.integral_heaviside_mul_deriv` | Ported | `integral_Ioi_deriv_eq_neg` (vector-valued). |
| 5330 | `WeakDeriv1D.heaviside_not_isWeakDerivOn` | Ported | `not_hasWeakLineDeriv_indicator_Ioi`. |

### `WeakDerivatives/WeakDerivative1DBridge.lean`

Headlines: Bridge/convention: 5.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5339 | `SobolevOneDim.ae_restrict_Ioo_comp_emb` | Bridge/convention | Transfers the old 1D notion `IsWeakDerivOn` to the old `IsWeakMultiDerivU` on `Fin 1 → ℝ`; Core has one notion (`HasWeakLineDeriv` on `Opens ℝ`). |
| 5340 | `SobolevOneDim.locallyIntegrableOn_ofLine` | Bridge/convention | Transfers the old 1D notion `IsWeakDerivOn` to the old `IsWeakMultiDerivU` on `Fin 1 → ℝ`; Core has one notion (`HasWeakLineDeriv` on `Opens ℝ`). |
| 5341 | `SobolevOneDim.locallyIntegrableOn_gExt` | Bridge/convention | Transfers the old 1D notion `IsWeakDerivOn` to the old `IsWeakMultiDerivU` on `Fin 1 → ℝ`; Core has one notion (`HasWeakLineDeriv` on `Opens ℝ`). |
| 5345 | `SobolevOneDim.isWeakMultiDerivU_of_isWeakDerivOn` | Bridge/convention | Transfers the old 1D notion `IsWeakDerivOn` to the old `IsWeakMultiDerivU` on `Fin 1 → ℝ`; Core has one notion (`HasWeakLineDeriv` on `Opens ℝ`). |
| 5346 | `SobolevOneDim.isWeakDerivOn_of_isWeakMultiDerivU` | Bridge/convention | Transfers the old 1D notion `IsWeakDerivOn` to the old `IsWeakMultiDerivU` on `Fin 1 → ℝ`; Core has one notion (`HasWeakLineDeriv` on `Opens ℝ`). |

### `WeakDerivatives/WeakDerivativeElementaryProperties.lean`

Headlines: Superseded: 4, Ported: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5351 | `SobolevClassical.example_one_weak_derivative` | Superseded | `HasWeakFDeriv.min_const` applied to `id`. |
| 5352 | `SobolevClassical.example_two_no_weak_derivative` | Ported | `not_hasWeakLineDeriv_of_jump` (`G = id`, `F = 2 - x`, `c = 1`). |
| 5353 | `SobolevClassical.multiWeakDeriv_mem` | Superseded | `MemWkp.weakIteratedFDeriv_apply_memWkp` (`∂^α u ∈ W^{k-\|α\|,p}`). |
| 5354 | `MultiIndex.order_add'` | Superseded | Mathlib `Finset.sum_add_distrib`. |
| 5355 | `SobolevClassical.multiWeakDeriv_comm` | Superseded | `memWkp_iff_exists_multiIndex` (`∂ᵢ ∂^α u = ∂^{α+eᵢ} u` weakly), iterated over the entries of `β`. |

### `WeakDerivatives/WeakDerivativeIntervalPrimitive.lean`

Headlines: Ported: 1.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5356 | `SobolevOneDim.ae_eq_const_add_integral_of_weak_deriv` | Ported | `HasWeakLineDeriv.exists_ae_eq_add_intervalIntegral_of_integrableOn` (and `..._intervalIntegral` for any connected open `Ω ⊆ ℝ`, `g ∈ L¹_loc`). |

### `WeakDerivatives/WeakDerivativePermutation.lean`

Headlines: Superseded: 12.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5358 | `MultiIndex.order_ofTuple` | Superseded | `sum_multiIndexOf`. |
| 5366 | `MultiIndex.exists_perm_comp_eq_toTuple` | Superseded | `HasWeakFTaylorSeriesUpTo.ae_apply_single_eq_of_multiIndexOf_eq` with `multiIndexTuple`. |
| 5376 | `Sobolev.iterDerivAlong_comp_swap_adj` | Superseded | Mathlib `ContDiffAt.iteratedFDeriv_comp_perm`. |
| 5377 | `Sobolev.iterDerivAlong_comp_perm` | Superseded | Mathlib `ContDiffAt.iteratedFDeriv_comp_perm`. |
| 5378 | `Sobolev.isWeakMultiDerivU_comp_perm` | Superseded | `MemWkp.ae_weakIteratedFDeriv_apply_comp_perm`. |
| 5384 | `Sobolev.WkpU.weakDeriv_comp_perm` | Superseded | `MemWkp.ae_weakIteratedFDeriv_apply_comp_perm`. |
| 5385 | `Sobolev.WkpU.derivELpNorm_comp_perm` | Superseded | `MemWkp.ae_weakIteratedFDeriv_apply_comp_perm` with Mathlib `eLpNorm_congr_ae`. |
| 5387 | `Sobolev.WkpU.derivELpNorm_eq_multi` | Superseded | `MemWkp.weakPartialDeriv_ae_eq` with `eLpNorm_congr_ae`. |
| 5388 | `Sobolev.WkpU.sum_tuple_sq_le` | Superseded | `sum_comp_multiIndexOf` with `WkpSpace.norm_sq_eq_sum_lpNorm_apply_single`. |
| 5390 | `Sobolev.WkpU.multiDerivLpNorm_le_norm` | Superseded | `WkpSpace.norm_sq_eq_sum_multinomial_mul_lpNorm_weakPartialDeriv` (each term is `≤ ‖u‖²`). |
| 5391 | `Sobolev.WkpU.sum_multi_sq_le_norm_sq` | Superseded | `WkpSpace.norm_sq_eq_sum_multinomial_mul_lpNorm_weakPartialDeriv` (constant `1`). |
| 5392 | `Sobolev.WkpU.norm_sq_le_sum_multi_sq` | Superseded | `WkpSpace.norm_sq_eq_sum_multinomial_mul_lpNorm_weakPartialDeriv` (`\|α\|!/α! ≤ nᵏ`). |

### `WeakDerivatives/WeakDerivativeProductRule.lean`

No headline rows. File category: **Superseded**. Product rule with smooth functions; Core: `HasWeakLineDeriv.smul_of_contDiffOn`, `HasWeakFDeriv.smul_of_contDiffOn` (`Core/Leibniz/ProductRule.lean`).

### `WeakDerivatives/WeakDerivativeProductRuleExplicit.lean`

No headline rows. File category: **Superseded**. Explicit product rule; Core: `HasWeakFDeriv.weakFDeriv_smul_of_contDiffOn`, `HasWeakFTaylorSeriesUpTo.contDiffOn_smul` (Leibniz).

### `WeakDerivatives/WeakLaplacianElem.lean`

Headlines: Superseded: 1, Missing, deferred: 3.

| id | old headline | category | Core counterpart / reason |
|---|---|---|---|
| 5410 | `Sobolev.WkpU.norm_toLower_le_of_le` | Superseded | `WkpSpace.norm_inclusion_le`. |
| 5415 | `Sobolev.WkpU.toLp_laplacianElem` | Missing, deferred | The weak Laplacian `Σᵢ D²u(bᵢ, bᵢ)` of `u ∈ W^{k+2,2}(Ω)` as an element of `W^{k,2}(Ω)`; Core has `MemWkp.laplacian_toTemperedDistribution` (whole space) and `BesselPotentialSpace.laplacian` only. Membership follows from `MemWkp.weakIteratedFDeriv_apply_memWkp`; not packaged. Not ported (time). |
| 5416 | `Sobolev.WkpU.coeFn_laplacianElem` | Missing, deferred | As row 5415. |
| 5417 | `Sobolev.WkpU.norm_laplacianElem_le` | Missing, deferred | `‖Δu‖_{H^k} ≤ n ‖u‖_{H^{k+2}}` on `Ω`; as row 5415. Not ported (time). |


## Deferred items and open questions

* `Euclidean/` (43 rows): the Fourier-side `Hˢ` toolkit of the old `HsSpace.Hs V s` (products and
  the algebra property for `s > n/2`, Kato–Ponce commutators, Fourier multipliers and truncations,
  real parts and vector-valued `Hˢ(V; ℂᵐ)`, `Hˢ = B^s_{2,2}`) is real content with no Core
  counterpart. Porting it means building these operators on `BesselPotentialSpace` (via
  `fourierRepₗᵢ : Hˢ ≃ₗᵢ L²((1 + ‖ξ‖²)ˢ dξ)`); it was not attempted in this pass. The elementary
  bracket inequalities it uses (commutator bound) are ported.
* `Basic/ContDiffOnClosureSobolev.lean` (row 234): bounded derivatives on `U` of `u ∈ Cⁿ(Ū)`
  (`ContDiffOn` on `closure U`, which need not have unique differentials); not ported.
* `WeakDerivatives/WeakLaplacianElem.lean` (rows 5415–5417): the weak Laplacian on `W^{k+2,2}(Ω)`
  with the bound `‖Δu‖_{H^k} ≤ n ‖u‖_{H^{k+2}}` in the bundled norms; it needs a lemma
  `‖A ∘ u‖_{W^{k,p}} ≤ ‖A‖ ‖u‖_{W^{k,p}}` for the Frobenius-normed bundled spaces, not in Core.
* `WeakDerivatives/LaplacianHessianIdentity.lean` has no headline rows in the ledger, but its
  identity `∫ (Δu)² = Σᵢⱼ ∫ (∂ᵢⱼu)²` on `H²₀(Ω)` is not in Core. Should it be promoted to a headline?
* Row 2563 (scaled derivative bound of a fixed-shape mollifier family), rows 2619–2633 (pointwise
  unit-cube bound) and the Fourier-side representative facts (2535, 2537, 2695–2699) are deferred.
