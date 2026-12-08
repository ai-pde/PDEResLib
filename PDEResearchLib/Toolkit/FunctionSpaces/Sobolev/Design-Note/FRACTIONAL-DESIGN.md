# Fractional Sobolev spaces in Core — survey and migration design

Status: design note (read-only survey, 2026-11-22). Old folder: `Sobolev/Fractional/` (60 files,
20,428 lines including `All.lean`; 724 ledger rows, 259 headline rows). Target: `Sobolev/Fractional/`
plus a few Core foundations elsewhere in `Core/`.

**Top-level recommendation.** One function-level seminorm `fracDiffENorm` (junk-free ENNReal, on a
`Set`, values in any normed space, `1 ≤ p ≤ ∞`, `p = ∞` being the a.e. Hölder seminorm), one
real-order homogeneous seminorm `homogeneousWspENorm` (`s = k + σ` via `weakIteratedFDeriv`,
integer `s` = Core's `homogeneousWkpENorm`), one predicate `MemWsp`, one `Lp` submodule `Wsp`, one
bundled Banach space `WspSpace` (Hilbert for `p = 2`). `W^{s,2}(E) = H^s` is a theorem about
Mathlib's `MemSobolev`. About half of the old folder (~9.9k lines: definitions, whole-space theory,
Fourier, intrinsic tools, Poisson/harmonic extension, indicators) can be ported now in 3 waves.
The other half (~10.4k lines: everything on bounded Lipschitz domains, including the long
"Problem-1267" compact-embedding assembly) is blocked on porting the Lipschitz-domain machinery
(~7k old lines outside the folder). The ~25 problem-shaped `tendstoWsq_*` statements should become one
general compact-embedding theorem. Questions for the user are in §8.

---

## 1. Content map (old files, by theme)

Notation: `[g]_{σ,q,U}` is the old `Sobolev.slobENorm σ q U g`; `seminorm` is `[·]_{s,p,ℝᵈ}`;
`seminormOn` is `[·]_{s,p,Ω}`. All old files use `Fin d → ℝ` with the sup norm and an explicit
Euclidean `eucDist`, and real-valued functions. "Deps" lists old **non-Fractional** imports only.

### T1. Definitions and Banach structure (1,302 lines)
- **SlobodeckijDomain** (186): the kernel `slobKernel`, `slobENorm σ q U g` (Lᵠ(U×U) norm of
  `(g x−g y)/|x−y|^{σ+d/q}`; `q=∞` gives the ess-sup Hölder seminorm through `d/0=0`), `topComponent`,
  `wsqENorm s u` (real `s`: `‖u‖_{W^{⌊s⌋,q}} + Σ_{|t|=⌊s⌋}[D^t u]`), `MemWsq`, `TendstoWsq`, exponent
  arithmetic. Headlines: `two_le_floor_two_add`, `sobolev_exponent_iff`. Deps: `Basic.HkSpaces`.
- **Basic** (336): `W^{s,p}(ℝᵈ)`, `0<s<1`: `seminorm`, `Wsp` (Lp submodule), `W` (norm `‖u‖_p+[u]`).
  Headlines: `seminorm_eq_lintegral`, `_congr_ae`, `_add_le`, `_neg`, `_smul`, `_comp_add` (translation),
  `_comp_smul` (scaling `λ^{s−d/p}`), `seminorm_le_liminf` (Fatou), `W.instCompleteSpace`.
- **Domain** (374): `seminormOn` on an arbitrary measurable set, `WOn` (Banach), `W.restrict`.
  Headlines: `seminormOn_mono/_congr_ae/_add_le/_smul/_le_liminf`; `eLpNorm_sub_average_le`
  (Poincaré on bounded sets, constant `D^{s+d/p}|Ω|^{-1/p}`).
- **SlobodeckijBanach** (406): `W^{s,2}(U)` for real `s ≥ 0` as a normed space `WsqU`, complete.
  Headlines: `slobENorm_smul`, `wsqENorm_smul/_add_le/_neg/_zero`, `wsqENorm_le_of_tendsto`
  (lower semicontinuity with constant `1+dᴺ`), `coeFn_topComponent_smul`.

### T2. Seminorm calculus: a.e., sets, scaling, pullbacks (778)
- **SlobodeckijScaling** (158): `slobENorm_mono_set`, `_congr_ae`, `slobENorm_comp_affMap_const`
  (dilation scaling), `measurable_slobKernel`. Deps: `Domains.WkpUAffineInvariance`.
- **SlobodeckijMeasurePreservingPullback** (172): `[g∘Ψ]_{σ,q,V} ≤ L^{σ+d/q}[g]_{σ,q,U}` for
  measure-preserving `Ψ` that is Lipschitz on `V` (`slobENorm_comp_le_of_measurePreserving`,
  `abs_slobKernel_comp_le_of_eucDist_le`, `VolDiffeo.slobENorm_comp_le`). Deps: `Domains.DiffeoPullback`.
- **LipschitzExtension/Pullback** (290): two-sheeted maps (`σ_* vol|_N ≤ k vol|_U`):
  `eLpNorm_comp_le_of_map_le`, `slobENorm_comp_le_of_map_le`, `map_ite_le_two_smul`,
  `exists_localizedPullback` (`u ↦ ψ(u∘σ)` bounded `W^{s,p}(U)→W^{s,p}(ℝᵈ)`),
  `exists_extension_of_localizedPullbacks`. Intrinsic (no chart geometry).
- **ConcentratingBumpSobolev** (158): `C^k_c` elements of old `W^{k,p}(U)`, their derivatives,
  dilation identities (`iterDerivAlong_comp_affMap_const`, `eLpNorm_comp_affMap_const_volume`,
  `slobENorm_comp_affMap_const_univ`, `slobENorm_const_smul`). Deps: `Approximation.ContDiffCompactSupportWkpU`,
  `WeakDerivatives.WeakDerivCLM`.

### T3. Kernel integrals, Lipschitz functions, multipliers, localization (1,524)
- **Interpolation** (309): translation form `[u]^p = ∫‖u(·+h)−u‖_p^p/|h|^{d+sp}dh`;
  `seminorm_le_of_translation` (`[u] ≤ C‖u‖_p^{1−s}A^s` if `‖u(·+h)−u‖_p ≤ A|h|`, hence `W^{1,p}⊂W^{s,p}`);
  `seminorm_le_of_le` (monotone in `s`); `truncKernel`, `lintegral_truncKernel_lt_top`,
  `lintegral_min_rpow_div_eq`. Deps: Toolkit `MeasureTheory.DyadicShellWeightedBound`.
- **SlobodeckijBumpFinite** (310): `[g]_{σ,2,ℝᵈ} < ∞` for `C¹_c` g (`slobBump_kernel_sq_le`,
  `slobBump_lintegral_radial_lt_top`, `slobENorm_univ_lt_top_of_contDiff`). Deps: Toolkit
  `Riesz.RieszPotentialFourierTransform`, `CalderonZygmund.HomogeneousKernelAnnulusBounds`.
- **SlobodeckijLipschitzBound** (302): quantitative `[g]² ≤ 2|K|(L²A_σ+M²B_σ)` and the scaled version;
  `eLpNorm_le_of_abs_le_of_support_subset`, `sum_eLpNorm_rpow_restrict_le`.
- **SlobodeckijLipschitzMultiplier** (252): `[φg]²_{σ,2,U} ≤ 2(M²[g]² + (L²A_σ+M²B_σ)‖g‖²_2)`
  (`slobKernel_mul`, `slobKernel_sq_le_profile`, `slobENorm_two_sq_mul_le_of_lipschitzOn`, `_lt_top`).
- **Localization** (351): general `p`: `seminorm_mul_le` (`[φu] ≤ M[u] + C L^s M^{1−s}‖u‖_p`),
  `seminorm_mul_le_of_domain` (cut-off from `U` to `ℝᵈ`), `eLpNorm_lipKernel(_one_lt_top)`,
  `eLpNorm_prod_le_of_le_mul`. (LipschitzMultiplier is its `p = 2` case on sets.)

### T4. Fourier / L² characterization (861)
- **SlobodeckijSeminormFourier** (479): `∫∫|f(x+y)−f(x)|²/|y|^{d+2s} ≤ C∫|ξ|^{2s}|𝓕f|²`
  (`multiplier_diffSymbol_eq`, `lintegral_translate_sub_sq`, `enorm_diffSymbol_sq_le`,
  `lintegral_kernel_eq`, `slobConst_lt_top`, `lintegral_slobodeckij_le/_lt_top`). Deps:
  `FourierHs.HomogeneousSobolevL2`, Toolkit `MultiplierComparisonL2`, `SchwartzTranslationModulation`, `RieszPotentialFourierTransform`.
- **L2** (382): `seminorm_two_sq_eq` (`[u]²_{s,2} = c_{d,s}‖u‖²_{Ḣˢ}`, all `s > 0`), `fourierConst_pos/_lt_top`,
  `mem_Wsp_two_iff` (`W^{s,2} = Hˢ`, `0<s<1`), `W.hsENorm_le_norm`, `W.norm_le_hsENorm`; `toEuc` transport.

### T5. Interpolation and exponent change on finite-measure sets (699)
- **SlobodeckijL2Interpolation** (318): `[g]²_{σ,2,U} ≤ δ^{2(ε−σ)}[g]²_{ε,2,U} + 4|U|δ^{−(2σ+d)}‖g‖²`
  (`slobENorm_two_sq_le_interp`), `tendsto_slobENorm_two_of_tendsto_eLpNorm`, `slobENorm_two_le_of_tendsto_ae`,
  `slobENorm_sub_le`, `aemeasurable_slobKernel`.
- **SlobodeckijLowerExponent** (381): `[g]_{σ,q,U} ≤ C[g]_{σ',2,U}`, `q<2`, `σ<σ'`, bounded `U`
  (`slobKernel_eq_weight_smul`, `lintegral_prod_eucDist_rpow_neg_lt_top`, `eucDist_rpow_neg_le`);
  `tendstoWsq_of_tendsto_of_top_slob`, `tendstoWsq_of_tendstoWsq_two`, `coeFn_topComponent_toLowerExp`.
  Deps: `Approximation.ExponentLoweringWkpU`, `WeakDerivatives.WeakDerivCLM`.

### T6. Density (407)
- **Density**: `seminorm_lt_top_of_lipschitz`, `exists_eLpNorm_convolution_translate_sub_le`,
  `tendsto_seminorm_convolution_sub`, `tendsto_truncation`, `W.dense_smooth` (`C_c^∞` dense in
  `W^{s,p}(ℝᵈ)`, `p<∞`). Deps: Toolkit `ApproximateIdentityLp`, `MollifiersAndConvolution` (both deleted 2026-11-28; use
  `MeasureTheory/Convolution/ApproximateIdentity`).

### T7. Embeddings on the whole space (595)
- **SobolevInequality**: `eLpNorm_le_seminorm` (`‖u‖_{p*_s} ≤ C[u]_{s,p}`, `sp<d`, `u ∈ Lᵖ`),
  `W.eLpNorm_le_norm` (`p ≤ q ≤ p*_s`); level-set machinery `le_gagliardo_of_level`, `tsum_gagliardo_le`,
  `tsum_le_of_le_half`, `rpow_one_sub_le`, `lintegral_rpow_le_dyadic`. Deps: Toolkit `LpInterpolation`, `ENNRealTsumRpowLe`.

### T8. Indicator functions (338)
- **Indicator**: `[1_B]_{s,p,Ω} = ∞` if `sp>1`, `Ω` convex and `B` splits `Ω`
  (`setLIntegral_comp_midpoint_le`, `volume_inter_eq_zero_or_volume_diff_eq_zero`,
  `seminormOn_indicator_eq_top`, `WOn.not_ae_eq_indicator`).

### T9. Hölder seminorm and continuous representatives (361)
- **FractionalEmbeddingContinuousRep**: `ae_prod_abs_sub_le_of_slobENorm_top`,
  `exists_subset_ae_holder_of_ae_prod`, `exists_holder_extension` (McShane, scalar),
  `exists_continuous_ae_eq_of_slobENorm_top_lt_top` (all intrinsic), and
  `C1Domain.exists_continuous_rep_of_memWsq` (`W^{r,2}(Ω) ⊂ C⁰`, `r>d/2`, bounded C¹ domain). Deps:
  `Embeddings.SobolevEmbeddingC0C1Domain`, Toolkit `LipschitzBoundaryOfC1`.

### T10. Domain toolkit with abstract geometric hypotheses (1,105) — intrinsic
- **SlobodeckijTranslationEstimate** (315): ball-averaging `∫_A|g(x+h)−g|^p ≲ R^{σp+d}|B₀|⁻¹[g]^p`
  (`enorm_sub_rpow_le_of_eucDist_le`, `lintegral_sub_comp_add_rpow_le_of_closedBall_subset`,
  `_of_midpoint_ball_subset`).
- **SlobodeckijNearPartAbstract** (218): `exists_slobENorm_rpow_le_of_near_bound` (far/near split).
- **FractionalRellichMollification** (572): `W^{ε,2}(U) ⋐ L²(U)` under the abstract uniform interior
  shift property (`HasUniformInteriorShift`): `eLpNorm_sub_moll_comp_le`,
  `totallyBounded_compLp_image_of_lipschitz`, `exists_subseq_tendsto_of_slobENorm_le`. Deps: Toolkit
  `TotallyBoundedApproximation`.

### T11. Integer-order embeddings on bounded Lipschitz domains (1,349) — not fractional
- **H1LqLipschitz** (99) `W^{1,2}↪Lᵠ`; **H2LqLipschitz** (170) `W^{2,2}↪Lᵠ` (`two_step_exponents`);
  **HkLqLipschitz** (270) `W^{k,2}↪Lᵠ` incl. `q=∞`, `W^{1,p}↪Lᵠ` (`exists_intermediate_exponent`);
  **W1pLinftyLipschitz** (335) Morrey `W^{1,p}↪L^∞` (`p>d`), `W^{2,2}↪L^∞` (`d≤3`);
  **WkpLqLipschitz** (475) `W^{k,p}↪Lᵠ` in component form, `raiseExp*`, `derivELpNorm_*`.
  Deps: `Domains.LipschitzChartCones`, `Embeddings.ConeAveraging*`, `Embeddings.H1LinftyOneDim`,
  `Approximation.SegmentTranslationEstimateW1p`.

### T12. Fractional embeddings on bounded Lipschitz domains (3,829)
- **H1SlobodeckijLipschitz** (669) `H¹↪W^{σ,2}`; **W1pSlobodeckijLipschitz** (857) `W^{1,p}↪W^{σ,p}`
  (shift cover, dyadic annuli; `lintegral_prod_sub_rpow_le_of_shift_cover`). Deps:
  `SegmentTranslationEstimate{H1,W1p}`, `Domains.LipschitzChartPathsShift`.
- **FractionalSourceLqLipschitz** (201) `W^{θ,p}↪Lᵠ` (`hasBallTranslationEstimate_of_slobENorm`);
  **FractionalSourceLinftyLipschitz** (447) `W^{θ,p}↪L^∞`, `θp>d`; **FractionalHolderLipschitz** (467)
  `W^{θ,p}↪C^{0,θ−d/p}` (`exists_slobENorm_top_le_of_hasLipschitzBoundary_slob`). Deps:
  `ConeAveragingEmbeddingHolder`, `Domains.LipschitzChartCones(Closure)`.
- **SlobodeckijNearPartBallRoom** (464) cone-cover near part, `W^{θ,p}↪W^{σ,p}`;
  **FractionalSourceSlobodeckijLipschitz** (724) `W^{θ,p}↪W^{σ,p}`, Lyapunov `W^{θ,p}∩L^{q₂}↪W^{σ,q}`.

### T13. Fractional Rellich on Lipschitz domains (399)
- **FractionalRellichLipschitzShift** (279): Lipschitz ⇒ uniform interior shift; `W^{σ,2}(Ω)⋐L²`.
- **FractionalRellichLipschitz** (120): `W^{n+σ,2}⋐Hⁿ`; `fractionalRellich_two_add` (`H^{2+ε}⋐H²`, `0<ε<1`).
  Deps: `Compactness.RellichKondrachovLipschitzDomain`, `HkCompactLowerOrderGeneral`, `WeakDerivativePermutation`.

### T14. Compact embedding `H^{2+ε}(Ω) ⋐ W^{s,q}(Ω)` assembly ("Problem 1267") (4,262)
13 files, each one exponent regime, each ending in a `tendstoWsq_*` statement "a sequence bounded in
`H^{2+ε}` whose `H²`-restrictions converge converges in `W^{s,q}`": **IntegerOrderLowExponent** (149,
`q≤2`), **IntegerOrderHighExponent** (212), **IntegerOrderMultiDerivative** (252),
**IntegerOrderFractionalGain** (238), **TopOrderL2** (171), **TopOrderH1** (126), **TopOrderLq** (468),
**TopOrderLinfty** (634), **TopOrderHolder** (429), **TopOrderHolderGain** (690, also Morrey
`W^{K,p}↪C^{0,α}`), **LowOrderLinfty** (303, also the Lyapunov kernel bound `slobENorm_rpow_le_of_ae_le`),
**W1qSlobodeckij** (217), **SharpSlobodeckij** (373). Generic pieces (open `U` of finite measure):
`tendstoWsq_two_of_tendsto_of_top_slob_le`, `tendstoWsq_of_fract_{eq,ne}_zero_of_components_tendsto`,
`tendsto_toLower_of_forall_exists_subseq`, `raiseExp*`. Deps: `ExponentLoweringWkpU`,
`HkCompactLowerOrder(General)`, `H1LinftyOneDim`, `WeakLaplacianElem`.

### T15. Smooth multipliers for `s ≥ 1` (254)
- **SlobodeckijSmoothMultiplier**: C¹ functions on bounded sets are bounded Lipschitz; `[φg]<∞`;
  element-level induction `derivElem_contMulElem`; `memWsq_contMulElem_of_hasLipschitzBoundary`.
  Deps: `Calculus.SmoothMultiplierH2`.

### T16. Extension from Lipschitz domains (369)
- **LipschitzExtension/Reflection** (253): reflection across a Lipschitz graph (`exists_chartPullback`, `cutoff_toPi`).
- **LipschitzExtension/LipschitzExtension** (116): `exists_extension` (`0<s<1`, DNPV 5.4),
  `WOn.eLpNorm_le_norm_of_lipschitz` (Sobolev on Ω), `WOn.dense_restrict_smooth`.
  Deps: Toolkit `SmoothChartPartition`, `ENCoordinates`, `LipschitzBoundary`.

### T17. Poisson and harmonic extension (1,980) — whole space, no Gagliardo seminorm
- **PoissonExtension** (752): `P_z`, `∫P_z=1`, `𝓕P_z = e^{−2πz|ξ|}`, semigroup, harmonicity,
  `‖Θ(·,z)‖_p ≤ ‖θ‖_p`, `Θ(·,z)→θ`, maximum principle. Deps: Toolkit `ClassicalPDE.Elliptic.Laplace.*`,
  `ApproximateIdentityLp` (deleted 2026-11-28; now `Convolution/ApproximateIdentity`), `RieszPotentialFourierTransform` (no old Sobolev).
- **HarmonicExtension/Prelim** (194), **Slices** (351, partial FT of `C¹_c`, trace inequality via
  `Traces.HalfLineTraceInequality`), **FourierRep** (338, `Θ = 𝓕⁻[e^{−2πz|ξ|}θ̂]`, energy),
  **HarmonicExtension** (345): energy identity `∫|∇Θ|² = 2π‖θ‖²_{Ḣ^{1/2}}`, trace inequality
  `homHsENormSq_restrict_le`, Dirichlet-to-Neumann. Deps: `FourierHs.{HomogeneousSobolevL2,FourierSobolevL2}`.

---

## 2. Consumers and the declarations they use

| consumer | Fractional declarations used |
|---|---|
| CV2010_GPT/Extension | `poissonKernel`, `poissonKernel_pos`, `integrable_poissonKernel(_sub_mul)`, `integral_poissonKernel`, `poissonExt`, `poissonExt_toLp`, `upperHalfSpace` |
| CV2010_GPT/Basic | `upperHalfSpace`, `poissonExt`, `ofRealL2`, `lintegral_fderiv_poissonExt`, `seminorm` |
| CV2010_GPT/GlobalSobolev | `seminorm`, `eLpNorm_le_seminorm`, `sobolevExponent`, `seminorm_two_sq_eq`, `fourierConst(_pos,_lt_top)`, `toEuc` (+`enorm_map`, `coeFn_toEuc`), `ofRealL2`, `coeFn_ofRealL2`, `eLpNorm_rpow_toReal_eq_lintegral` |
| CV2010_GPT/Drift | `seminorm`, `seminormOn`, `seminormOn_mono`, `WOn.seminormOn_lt_top`, `ofRealL2`, `coeFn_ofRealL2` |
| CaffarelliVasseur2010/Extension | `poissonExt`, `upperHalfSpace` |
| …/Theorem1/Thm1Embedding | `seminorm`, `seminorm_eq_lintegral`, `seminorm_rpow_eq_lintegral_translation`, `eLpNorm_translate_sub_le`, `truncKernel`, `lintegral_truncKernel_lt_top`, `lintegral_min_rpow_div_eq`, `measurable_eucDist_zero`, `gagliardo`, `gagliardoKernel`, `lintegral_rpow_le_gagliardo`, `sobConst(_ne_top)`, `eucDist(_nonneg,_eq_zero_iff)`, `eLpNorm_rpow_toReal_eq_lintegral` |
| …/Proposition5/Prop5Trace | `seminorm`, `seminorm_congr_ae`, `seminorm_two_sq_eq`, `eLpNorm_le_seminorm`, `sobolevExponent`, `fourierConst(_lt_top)`, `toEuc`, `coeFn_toEuc`, `ofRealL2`, `coeFn_ofRealL2`, `homHsENormSq_restrict_le`, `hasCompactSupport_slice`, `upperHalfSpace` |
| …/AppendixA | `eucDist_le_sqrt_mul_norm'` only |
| …/Oscillation/OscTrace | `dz`, `hasDerivAt_toLp_snd`, `isOpen_lt_snd`, `poissonExt`, `upperHalfSpace` |
| …/AppendixB/AppBDefs | `poissonKernel` |
| Classical/Bridge/Fractional | `Wsp`, `W`, `W.toLp`, `mem_Wsp_two_iff`, `W.hsENorm_le_norm`, `W.norm_le_hsENorm`, `toEuc`, `seminorm` (→ `MemSobolev`, Besov `B^s_{2,2}`) |
| Classical/Bridge/WeakDeriv | `toEuc`, `coeFn_toEuc` |
| Classical/Basic, Classical/Poincare | `eucDist` only (import of `SlobodeckijDomain`) |
| Embeddings/GeneralSobolevEmbeddingC1Domain | `exists_eLpNorm_le_of_hasLipschitzBoundary_Wkp`, `WkpU.exists_ae_eq_weakDeriv_of_derivELpNorm_le`, `inv_toReal_eq_one_div` (WkpLqLipschitz) |
| Embeddings/H1LinftyOneDim | nothing named; transitive import (cone cover) through `H1LqLipschitz` |
| Approximation/ExponentLoweringWkpU | `TendstoWsq`, `WkpU.wsqENorm`, `wsqENorm_of_fract_eq_zero` |
| Approximation/SegmentTranslationEstimateH1 | `eLpNorm_two_sq_eq_lintegral`, `ennreal_sq_rpow_half` |

Observations. The CV2010 tests use only T1/T3/T4/T7/T17 (all doable now) plus `eucDist`. Three old
modules form **import cycles** with the folder (`ExponentLoweringWkpU`, `SegmentTranslationEstimateH1`,
`H1LinftyOneDim` import Fractional files and are imported by Fractional files). The port must
break these cycles, which it does by construction because Core imports none of them.

---

## 3. Proposed Core definitions

All in namespace `PDEResLib`, file `Core/Fractional/Defs.lean`. All four definitions below were
type-checked against the current Core oleans (via `lake env lean --stdin`). `homogeneousWspENorm`
needs `open Classical in`, as in `Homogeneous.lean`.

```lean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The difference quotient of order `s` and exponent `p` (`n = dim E`, `1/∞ = 0`):
`(x, y) ↦ ‖x - y‖^{-(s + n/p)} • (g x - g y)`, linear in `g`. On the diagonal it is `0`. -/
def fracDiffQuot (p : ℝ≥0∞) (s : ℝ) (g : E → G) (z : E × E) : G :=
  (‖z.1 - z.2‖ ^ (-(s + Module.finrank ℝ E * p⁻¹.toReal)) : ℝ) • (g z.1 - g z.2)

/-- `[g]_{W^{s,p}(Ω)} = ‖fracDiffQuot p s g‖_{Lᵖ(Ω × Ω)}`: for `p < ∞`,
`(∫_Ω ∫_Ω ‖g x - g y‖ᵖ / ‖x - y‖^{n + sp})^{1/p}`; for `p = ∞`, the a.e. `s`-Hölder seminorm. -/
def fracDiffENorm (μ : Measure E) (Ω : Set E) (p : ℝ≥0∞) (s : ℝ) (g : E → G) : ℝ≥0∞ :=
  eLpNorm (fracDiffQuot p s g) p ((μ.restrict Ω).prod (μ.restrict Ω))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `f ∈ W^{s,p}(Ω; F)`, `s = k + σ`, `k = ⌊s⌋₊`, `σ = fract s`: `f ∈ W^{k,p}(Ω)` and, if `σ ≠ 0`,
`[D^k f]_{W^{σ,p}(Ω)} < ∞` (`D^k f` measured in the operator norm; no inner product on `E`). -/
def MemWsp (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) (s : ℝ) (f : E → F) : Prop :=
  MemWkp μ Ω p ⌊s⌋₊ f ∧
    (Int.fract s ≠ 0 → fracDiffENorm μ Ω p (Int.fract s) (weakIteratedFDeriv μ Ω ⌊s⌋₊ f) < ⊤)

-- with [InnerProductSpace ℝ E], as in `Homogeneous.lean`:
/-- Homogeneous seminorm of real order `s`: Core's `homogeneousWkpENorm` for integer `s`;
otherwise `[D^k f]_{W^{σ,p}(Ω)}` with `D^k f` in the Frobenius norm, or `∞` if `f` has no weak
differentials up to order `k`. Junk-free, seminorm-only. -/
def homogeneousWspENorm (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) (s : ℝ) (f : E → F) : ℝ≥0∞ :=
  if Int.fract s = 0 then homogeneousWkpENorm μ Ω p ⌊s⌋₊ f
  else if ∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ f D then
    fracDiffENorm μ Ω p (Int.fract s)
      (fun x => FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω ⌊s⌋₊ f x))
  else ⊤
```

`Core/Fractional/Space.lean`, following the pattern of `Wkp` and `WkpSpace`:

```lean
def Wsp (μ) (Ω : Opens E) (p : ℝ≥0∞) (s : ℝ) (F) : Submodule ℝ (Lp F p (μ.restrict Ω))
  -- carrier {u | MemWsp μ Ω p s u}
structure WspSpace (μ) (Ω) (p) (s) (F) where ofWsp :: toWsp : Wsp μ Ω p s F   -- as WkpSpace
-- [InnerProductSpace ℝ E]: the norm is induced by the injective linear map
WspSpace.toProdLp : WspSpace μ Ω p s F →ₗ[ℝ]
  WithLp p (WkpSpace μ Ω p ⌊s⌋₊ F × Lp (FrobeniusMultilinear E F ⌊s⌋₊) p ((μ.restrict Ω).prod (μ.restrict Ω)))
  -- u ↦ (u, fracDiffQuot p σ (toFrobenius ∘ D^k u)); second component 0 when σ = 0
-- ‖u‖ = (‖u‖_{W^{k,p}}ᵖ + [D^k u]ᵖ)^{1/p}, max for p = ∞;
-- instances: NormedAddCommGroup, NormedSpace, CompleteSpace (1 ≤ p, Haar μ),
-- InnerProductSpace (p = 2, F Hilbert); WspSpace.toWkpSpace (norm ≤ 1); WspSpace.restrict (Ω' ≤ Ω).
```

**Design points.**
- *Junk-freeness.* `eLpNorm` is a lower integral, so `fracDiffENorm` is defined for every `g`.
  The hypothesis-free identities are `congr_ae`, `zero`, `neg`, `smul`, `mono_set`, `comp_add`
  and scaling. The triangle inequality and Fatou need `AEStronglyMeasurable g (μ.restrict Ω)`,
  as in the old files. For `k ≥ 1`, `homogeneousWspENorm_add_le` needs no hypothesis, because weak
  differentials are a.e. strongly measurable; this mirrors `homogeneousWkpENorm_add_le`.
- *`Set` vs `Opens`.* The function-level seminorm takes `Ω : Set E`. This keeps the scope of the
  old results on arbitrary measurable sets: Domain, Indicator (convex), Poincaré,
  L2Interpolation and LowerExponent. `MemWsp` and `WspSpace` take `Opens E`, as `MemWkp` does.
- *`s ≥ 1`.* The old folder covers real `s ≥ 0` (T1 `wsqENorm`, T13–T15) with `q ∈ [1, ∞]`, so the
  real-order layer is needed. The old norm sums over `d^k` ordered tuples; the new one uses the
  single basis-free `D^k f`. The two agree up to dimensional constants, and a coordinate comparison
  `Σ_{|α|=k}[∂^α u] ≍ [D^k u]` goes in `Core/Fractional/Euclidean.lean`, using `weakPartialDeriv`.
- *Integer `s`.* `MemWsp μ Ω p k f ↔ MemWkp μ Ω p k f` and `homogeneousWspENorm … (k:ℝ) = homogeneousWkpENorm … k`
  hold by unfolding, and `WspSpace μ Ω p k F ≃ₗᵢ WkpSpace μ Ω p k F`. These are theorems relating
  objects defined through `MemWkp`, not a second definition of `W^{k,p}`.
- *`p = 2`, whole space, vs `MemSobolev`* (`Fractional/Fourier/Basic.lean`, with `volume`, `F` a complex Hilbert space):
  `homogeneousWspENorm_two_eq : MemLp f 2 → homogeneousWspENorm volume ⊤ 2 s f =
   (fracFourierConst n σ)^{1/2} * (2π)^k * homogeneousSobolevENorm s (hf.toLp f : 𝓢'(E,F))`
  (`0 ≤ s`, `σ = fract s ≠ 0`). It combines Core `homogeneousWkpENorm_eq_two_pi_pow_mul` with the
  difference-quotient multiplier. Then
  `memWsp_two_iff_memSobolev (hs : 0 ≤ s) (hf : MemLp f 2) : MemWsp volume ⊤ 2 s f ↔ MemSobolev s 2 (hf.toLp f)`
  follows via `memSobolev_two_iff_homogeneousSobolevENorm` (`H^s = L² ∩ Ḣ^s`). Add
  `memWsp_two_iff_memSobolev_ofReal`, mirroring `memWkp_two_iff_memSobolev_ofReal`, and
  `WspSpace.equivBesselPotentialSpace : W^{s,2}(E;F) ≃L[ℝ] H^s(E;F)`. `H^s` stays defined only by
  `MemSobolev`. The constant is `fracFourierConst n σ = ∫ |e^{2πi⟪z,e⟫}−1|² ‖z‖^{−n−2σ} dz`, which
  does not depend on the unit vector `e` (`fracFourierConst_pos`, `_lt_top` for `0<σ<1`).
- *Mathlib check (pinned version).* There is no Gagliardo/Slobodeckij/fractional Sobolev definition
  (`grep` only finds the Gagliardo–Nirenberg–Sobolev inequality). There is
  `Topology/MetricSpace/HolderNorm.lean` (`eHolderNorm`, `MemHolder`, `HolderOnWith`): the `p = ∞`
  layer is related to it by theorems (`fracDiffENorm_top_lt_top_iff`: a.e. equal to a function
  that is `HolderOnWith` on Ω), not by a second Hölder space.
- *Name clashes.* `MemWsp`, `WspSpace`, `homogeneousWspENorm`, `fracDiffQuot`, `fracDiffENorm` and
  `fracFourierConst` are unused in PDEResLib and Mathlib. `Wsp` exists only as the old
  `FractionalSobolev.Wsp`, in a different namespace. `HasUniformInteriorShift` exists only as old
  `Sobolev.FractionalRellich.HasUniformInteriorShift`. No person names are used:
  "Gagliardo"/"Slobodeckij" appear only in docstrings.
- Further definitions:
  - `fracSobolevConjugate n s p : ℝ≥0`, the exponent `np/(n − sp)`, with `fracSobolevConjugate_one = sobolevConjugate` (Q8);
  - `HasUniformInteriorShift (Ω : Set E)` (T10);
  - `HasBallTranslationEstimate` (basis-free, T10/T12).
  
  There is no `TendstoWsq` (Q9) and no full ENNReal norm `wsqENorm`: convergence statements go
  through `WspSpace` or through the seminorms.

---

## 4. Dependency analysis (old non-Fractional modules used by Fractional)

| old module (lines) | status | Core counterpart / plan |
|---|---|---|
| Basic.HkSpaces (692) | Core has it | `MemWkp`, `Wkp`, `WkpSpace`, `weakIteratedFDeriv`, `WkpSpace.derivLp`, `.inclusion` |
| WeakDerivatives.WeakDerivCLM (81), WeakDerivativePermutation (476) | Core has it | `MemWkp.continuousLinearMap_comp`, `MemWkp.ae_weakIteratedFDeriv_apply_comp_perm`, `Basic/Euclidean/PartialDeriv` |
| WeakDerivatives.WeakLaplacianElem (113) | Core has it | `MemWkp.laplacian_toTemperedDistribution` (Bessel/Identification/IntegerOrder) |
| Approximation.ContDiffCompactSupportWkpU (52) | Core has it | `memWkp_of_contDiffOn`, `weakIteratedFDeriv_ae_eq_iteratedFDeriv` |
| Domains.WkpUAffineInvariance (603) | Core has it | `ChangeOfVariables` (`comp_continuousLinearEquiv`, `lintegral_comp_homothety`, `memWkp_comp_smul_iff`) |
| Domains.DiffeoPullback (718) | foundation tonight | nonlinear change of variables; only the `VolDiffeo` corollary needs it, since the seminorm statement only needs a measure-preserving Lipschitz map |
| FourierHs.HomogeneousSobolevL2 (232), FourierSobolevL2 (404) | Core has it | `homogeneousSobolevENorm`, `fourierRep`, `hsMeasure`, `memSobolev_two_iff_homogeneousSobolevENorm` |
| Approximation.ExponentLoweringWkpU (125) | needs Core foundation (~60) | `MemWkp.mono_exponent` on finite-measure `Ω` (Mathlib `MemLp.mono_exponent`) |
| (implicit) derivatives of Sobolev functions | needs Core foundation (~200) | `MemWkp.weakFDeriv_memWkp : MemWkp μ Ω p (k+1) f → MemWkp μ Ω p k (weakFDeriv μ Ω f)` and `memWkp_succ_iff`; replaces `exists_H1_ae_eq_weakDeriv`, `exists_Hk_ae_eq_*`, `raiseExp*` plumbing |
| Approximation.SegmentTranslationEstimateW1p (491), …H1 (479) | needs Core foundation (~350) | `MemWkp.eLpNorm_sub_comp_add_le` : `‖f(·+h)−f‖_{Lᵖ(A)} ≤ ‖h‖ ‖Df‖_{Lᵖ(Ω)}` if `A + [0,1]h ⊆ Ω`, proved as in `Calculus/Approximation/Dilation/Convex.lean` (interior mollification + monotone exhaustion; no Meyers–Serrin) |
| Calculus.SmoothMultiplierH2 (319) | needs Core foundation (~250) | Leibniz: `MemWkp.contDiff_smul` for `C^∞` multipliers at all orders (Core has only first-order `HasWeakFDeriv.contDiff_smul`). Check whether tonight's chain-rule agent delivers it |
| Compactness.HkCompactLowerOrder(General) (242) | needs Core foundation (~250) on convex sets; Lipschitz version blocked | `W^{k,p}(Ω) ⋐ W^{k−1,p}(Ω)` from Core `Compactness/Convex` applied to each `D^j f` (needs the derivative lemma above) |
| Traces.HalfLineTraceInequality (191) | port in place (~150) | elementary 1-D trace inequality, copied into `Fractional/Extension/` |
| Toolkit MeasureTheory / HarmonicAnalysis / ClassicalPDE.Laplace / FunctionalAnalysis files | importable (no old-Sobolev imports) | except `MeasureTheory.MollifiersAndConvolution`, which imports old Sobolev → use Core `Mollification` |
| Domains.LipschitzChartCones (285), ConesClosure (170), PathsShift (319) (+ ChartPaths 313, BoundaryStrip 493, BandEstimate 382, Toolkit LipschitzBoundary 93, ENCoordinates 277, SmoothChartPartition 82, cylinder geometry ~400) | **whole old folder first** | Lipschitz-domain geometry: charts, cone condition and cone cover, shift cover, uniform interior shift, partition of unity. Old ≈ 2.8k |
| Embeddings.ConeAveragingEmbedding (848), …Lp (800), …Holder (648), H1LinftyOneDim (223) | **whole old folder first** | cone-averaging embeddings (the averaging is intrinsic given a cone condition). Old ≈ 2.5k |
| Compactness.RellichKondrachovLipschitzDomain (569) | **whole old folder first** | Rellich on Lipschitz domains; reprove via uniform interior shift + Core dilation idea rather than strips/traces. Old ≈ 0.6k (+0.24k HkCompactLower) |
| Embeddings.SobolevEmbeddingC0C1Domain (208, closure 33k) | blocked; avoid | restate T9's domain result for **Lipschitz** domains (weaker hypothesis) after the machinery exists |
| Toolkit LipschitzBoundaryOfC1, `HasC1Boundary` | avoid | as above |

**Lipschitz-domain prerequisite.** Old ≈ 7.1k lines (2.8k geometry + 2.5k cone averaging + 0.8k
Rellich + ~1k segment/strip pieces that are not in Core). New: 6.4k–11.4k at port ratio 0.9–1.6.
It needs its own design note first. The old `HasLipschitzBoundary` lives on `EN m = WithLp 2 (EM m × ℝ)`,
which is neither basis-free nor `EuclideanSpace ℝ (Fin n)`. The proposal is a basis-free
`IsLipschitzDomain Ω` on an inner-product `E`: local graphs of Lipschitz functions over
hyperplanes `(ℝ ∙ ν)ᗮ`. The old definition must imply the new one (rule: never stronger).

---

## 5. Wave plan

Files are under `Core/Fractional/` unless marked `Core/…`. Each agent writes disjoint new files.
"now" = whole-space or intrinsic, so it can be done before the Lipschitz port; "L" = blocked on it.
Tonight's chain rule, nonlinear change of variables and Meyers–Serrin are assumed to exist.

### Wave 1 — definitions, basic API, and Defs-independent groundwork (now; 6 agents)
| agent | new files | replaces (old lines) |
|---|---|---|
| 1A (critical path) | `Defs.lean`, `Seminorm.lean`: §3 definitions; algebra; `congr_ae`, `mono_set`; Fatou/lsc; lintegral and translation forms; kernel measurability; linear changes of variables (translation, dilation `λ^{s−n/p}`, isometries); measure-preserving Lipschitz and two-sheeted (`map_le`) pullbacks; `homogeneousWspENorm` basics (integer case, `k=0` case) | SlobodeckijDomain (defs), Basic (seminorm), Domain (seminormOn), SlobodeckijScaling, SlobodeckijMeasurePreservingPullback, Pullback (3 headlines), L2Interpolation (triangle, Fatou, measurability), ConcentratingBump (scaling) — ≈1,150 |
| 1B | `Toolkit/MeasureTheory/Integrals/RadialIntegrals.lean`: `∫ min(a‖h‖,b)^q/‖h‖^{n+sq}`, `truncKernel`, near/far radial integrals `A_σ, B_σ`, Lipschitz-kernel Lᵖ norms, `eLpNorm_prod_le_of_le_mul`, `∫∫_{U×U}‖x−y‖^{−a} < ∞` on bounded `U` (no Defs needed) | parts of Interpolation, BumpFinite, LipschitzBound, Localization, LowerExponent — ≈600 |
| 1C | `Core/TranslationEstimate.lean` (W^{1,p} segment translation estimate), `Core/MemWkpDeriv.lean` (`weakFDeriv_memWkp`, `memWkp_succ_iff`, `MemWkp.mono_exponent`) | SegmentTranslationEstimate{W1p,H1} core, ExponentLoweringWkpU, `exists_H*_ae_eq_*` — ≈700 equivalent |
| 1D | `Fourier/Kernel.lean`: translation-difference multiplier, `∫‖f(·+h)−f‖² = ∫|e^{2πi⟪h,ξ⟫}−1|²‖𝓕f‖²`, `fracFourierConst` (finite, positive, rotation-invariant) | SlobodeckijSeminormFourier, L2 (constant) — ≈630 |
| 1E | `Extension/Poisson.lean` (moved 2026-11-28 to `ClassicalPDE/Elliptic/Laplace/HalfSpace/PoissonIntegral.lean`, kernel to `HalfSpace/PoissonKernel.lean`) | PoissonExtension — 752 |
| 1F | `Extension/HarmonicPrelim.lean`, `Extension/Slices.lean` (with the half-line trace lemma) | Prelim, Slices, Traces.HalfLineTraceInequality — ≈736 |

### Wave 2 — spaces and whole-space analysis (now; 6 agents)
| agent | new files | replaces |
|---|---|---|
| 2A | `Space.lean` (`Wsp`, `WspSpace`, completeness, Hilbert `p=2`, `toWkpSpace`, `restrict`, integer `s`, lsc), `Euclidean.lean` (coordinate comparison) | Basic (W), Domain (WOn), SlobodeckijBanach, SlobodeckijDomain (rest), TopOrderL2 aux — ≈900 |
| 2B | `Interpolation/Basic.lean`: translation interpolation, monotonicity in `s` on `E`, `W^{1,p}(E)⊂W^{s,p}(E)`, finite-measure interpolation (`σ<ε`, general `p`), lower exponent `[g]_{σ,q} ≤ C[g]_{σ',2}`, Lyapunov `[g]^q_{s,q} ≤ (2‖g‖_∞)^{q−2}[g]²_{σ',2}`, slower Hölder exponent | Interpolation, L2Interpolation, LowerExponent (seminorm), LowOrderLinfty (kernel), TopOrderHolder (`slobENorm_top_le_of_le`) — ≈900 |
| 2C | `Calculus/Multiplier.lean`: Lipschitz multipliers on `E` and on sets (general `p`), localization set→`E`, finiteness and quantitative bounds for compactly supported Lipschitz/C¹ functions, C¹ on bounded sets | Localization, LipschitzMultiplier, BumpFinite, LipschitzBound, SmoothMultiplier (4 headlines) — ≈1,100 |
| 2D | `Fourier/Basic.lean`: `homogeneousWspENorm_two_eq`, `memWsp_two_iff_memSobolev(_ofReal)` for `0 ≤ s` (old: `0<s<1`) | L2, SeminormFourier (final) — ≈480 (+300 for general `s`) |
| 2E | `Extension/Harmonic.lean`: Fourier representation, energy identity, trace inequality, Dirichlet-to-Neumann with `homogeneousSobolevENorm (1/2)` | FourierRep, HarmonicExtension — 683 |
| 2F | `Indicator.lean` (+ fractional Poincaré on bounded sets), `Embeddings/Holder.lean` (`p=∞` layer, a.e. Hölder → Hölder on a full-measure set → continuous representative, relation to `HolderOnWith`) | Indicator, Domain (Poincaré), ContinuousRep (intrinsic 4) — ≈750 |

### Wave 3 — density, embeddings, compactness, tools (now; 5 agents)
| agent | new files | replaces |
|---|---|---|
| 3A | `Calculus/Density.lean`: test functions dense in `W^{s,p}(E)`, `p<∞` (`0<s<1` as old; general `s` optional) | Density — 407 |
| 3B | `Embeddings/SobolevInequality.lean`: `‖u‖_{p*_s} ≤ C[u]_{s,p}` (vector-valued via `‖u‖`), `WspSpace` embedding `p≤q≤p*_s`, `fracSobolevConjugate` | SobolevInequality — 595 |
| 3C | `Compactness/Rellich.lean`: abstract uniform-interior-shift Rellich `W^{σ,p}⋐Lᵖ`; instance for bounded convex open sets (new); `W^{k+σ,p} ⋐ W^{k,p}` on convex sets; compact `WspSpace → WkpSpace` | FractionalRellichMollification, FractionalRellichLipschitz (abstract part) — ≈700 (+ convex extras) |
| 3D | `Interpolation/TranslationEstimate.lean`: ball-averaging translation estimate, `HasBallTranslationEstimate`, Lyapunov interpolation of translation estimates, near-part theorem, shift-cover near part, convex-domain `W^{1,p}(Ω)↪W^{σ,p}(Ω)` (new) | SlobodeckijTranslationEstimate, NearPartAbstract, SourceSlob (Lyapunov), W1pSlob (abstract) — ≈1,000 |
| 3E | `Fourier/Basic.lean` companion `Fourier/Space.lean` (`WspSpace.equivBesselPotentialSpace`), `Calculus/SmoothMultiplier.lean` (`MemWsp.contDiff_smul`, needs the Leibniz foundation), `Convergence.lean` (generic "converge in `W^{k,p}` + bounded top seminorm ⇒ converge in `W^{s,q}`" lemmas on finite-measure `Ω`, stated for `WspSpace`) | SmoothMultiplier (intrinsic), TopOrderL2/LowerExponent/TopOrderHolder/TopOrderLinfty generic pieces — ≈900 |

### Wave L0 — Lipschitz-domain machinery (blocked prerequisite, outside `Fractional/`)
Design note first, then 6 agents: (i) definition, charts, partition of unity; (ii) cone condition,
cone cover, Lebesgue number; (iii) paths, shift cover, band cover, uniform interior shift;
(iv) cone averaging `Lᵖ→Lᵠ/L^∞` (incl. 1-D); (v) cone averaging Hölder; (vi) Rellich–Kondrachov
and `H^k⋐H^{k−1}` on Lipschitz domains. Old ≈7.1k lines.

### Wave L1 — fractional and integer embeddings on Lipschitz domains (L; 6 agents)
| agent | new files | replaces |
|---|---|---|
| L1A, L1B | `Core/Embeddings/Lipschitz/{Lq,Linfty}.lean` (not Fractional) | H1Lq, H2Lq, HkLq, WkpLq; W1pLinfty — 1,349 |
| L1C | `Lipschitz/W1pFrac.lean` (`W^{1,p}↪W^{σ,p}`; `p=2` is a corollary) | H1Slob, W1pSlob (domain parts) — ≈1,100 |
| L1D | `Lipschitz/FracSource.lean` (`W^{θ,p}↪Lᵠ, L^∞`) | SourceLq, SourceLinfty — 648 |
| L1E | `Lipschitz/Holder.lean`, `Lipschitz/NearPart.lean` | FractionalHolderLipschitz, NearPartBallRoom — 931 |
| L1F | `Lipschitz/Rellich.lean`, `Lipschitz/Extension.lean` (`0<s<1` extension, domain Sobolev inequality, density) | RellichShift, RellichLipschitz, LipschitzExtension, Reflection — ≈770 |

### Wave L2 — compact embedding `H^t(Ω) ⋐ W^{s,q}(Ω)` (L; 5 agents)
One general theorem `WspSpace.isCompactOperator_inclusion` (bounded Lipschitz `Ω`, `0≤s<t`,
`s − n/q < t − n/2`, `1≤q≤∞`) plus a sequence corollary, assembled by regime:
- L2A: integer target, `q<∞` (IntegerOrder ×4, TopOrderLq);
- L2B: fractional target, `q<∞` (SharpSlob, W1qSlob, LowOrderLinfty, TopOrderL2/H1, SourceSlob);
- L2C: `q=∞` targets (TopOrderLinfty, TopOrderHolder, HolderGain, ContinuousRep on Lipschitz domains);
- L2D: `MemWsp.contDiff_smul` on Lipschitz domains for all `s ≥ 0` (SmoothMultiplier final);
- L2E: `Core/Fractional/CompactEmbedding.lean`, which assembles the theorem.

Old ≈ 5.2k lines.

---

## 6. Estimates (port ratio 0.9–1.6; agent time 20–60 min, more when a foundation is missing)

| wave | old lines | new lines (0.9–1.6×) | agents | wall time |
|---|---|---|---|---|
| 1 | ≈4,570 | 4.1k–7.3k | 6 | 60–75 min (1A is the critical path) |
| 2 | ≈5,100 | 4.6k–8.2k | 6 | 45–60 min |
| 3 | ≈3,700 (+~400 new convex material) | 3.7k–6.6k | 5 | 50–70 min (3E slower if Leibniz is missing) |
| **now subtotal** | ≈13.4k incl. prerequisites (9.95k from Fractional) | **12.4k–22k** (mid ≈ 16k) | 17 runs | ≈3–3.5 h |
| L0 | ≈7,100 | 6.4k–11.4k | 6 (+design) | 1.5–2 h |
| L1 | ≈4,800 | 4.3k–7.7k | 6 | 1–1.5 h |
| L2 | ≈5,200 | 3.5k–8k (the general theorem compresses 13 regime files) | 5 | 1.5–2 h |
| **blocked subtotal** | ≈17k | 14k–27k | | |

Calibration: bottom-up estimates have run 1.5–1.9× low (memory). Treat the upper column as the
calibrated figure: ~20k new lines for the "now" part, ~25k for the blocked part. The "now" waves
replace ≈9.95k of the 20.4k old Fractional lines; the blocked waves replace the other ≈10.4k plus
≈7k of non-Fractional old modules.

---

## 7. Risks

**Defects and smells in the old files.**
- *Problem-shaped statements.* About 25 `tendstoWsq_*` theorems and `fractionalRellich_two_add`
  encode one exercise ("bounded in `H^{2+ε}` with an `H²`-convergent subsequence"). They carry
  needless restrictions (`0<ε<1`, `t = 2+ε`) and docstrings cite Problems 1267/1250 and a UT Austin
  prelim. A public library should state the general compact embedding instead (Q9).
- *Constants tied to coordinates.* Some constants depend on the sup norm or on ordered tuples
  (`(1+dᴺ)S` in `wsqENorm_le_of_tendsto`, the `d²` in the segment estimates, the `√d` factors in
  `eucDist`). The new constants differ: such statements become "∃ C" or carry different explicit
  constants. That is a statement change, not a strengthening, but it needs approval
  (no unapproved statement edits).
- *Measurability.* `seminorm_eq_lintegral`, `_add_le` and Fatou need measurability, which is correct
  because of the lower integral. Keep the hypothesis-free lemmas hypothesis-free; do not add
  measurability where the old version had none (`congr_ae`, `smul`, `neg`, `comp_add`).
- *Duplication* to merge, the counterpart being the general version:
  - H1Slob = `p=2` case of W1pSlob;
  - LipschitzMultiplier = `p=2` case of Localization;
  - BumpFinite ⊂ LipschitzBound;
  - H1Lq/H2Lq/HkLq ⊂ WkpLq.
  
  Record each merge in the ledger's `new_name` column so that every headline has a counterpart.
- *Import cycles* through `ExponentLoweringWkpU`, `SegmentTranslationEstimateH1` and
  `H1LinftyOneDim` (see §2).
- *`q=∞` via junk.* The old exponent `σ + d/q.toReal` gets `q=∞` right only because `d/0 = 0`.
  The new `p⁻¹.toReal` makes this intentional.

**Statements that need changing (user approval).**
- `WkpU`/`HkU` elements become functions with `MemWkp`, or `WkpSpace` elements.
- `TendstoWsq` becomes convergence in `WspSpace`, or `IsCompactOperator`.
- `Fin d → ℝ` with `eucDist` becomes `E` with an inner product (`EuclideanSpace ℝ (Fin n)` for
  coordinate statements).
- The norm `‖u‖_p + [u]` becomes the ℓᵖ form (equivalent).
- `C1Domain.exists_continuous_rep_of_memWsq` becomes a Lipschitz-domain version (weaker hypothesis).
- `toEuc`/`ofRealL2` transport disappears (Core is basis-free; real-valued via `ofReal`).

**"Stronger than the old file" traps.**
1. Taking `Ω : Opens E` in seminorm-level results. The old ones hold on arbitrary
   measurable/convex/finite-measure sets, so use `Set E`.
2. Requiring `InnerProductSpace E` or `CompleteSpace` for `MemWsp` or `fracDiffENorm`. Avoid: use
   the operator norm, and any normed `G`.
3. Restricting to `p<∞`. The old folder uses `q=∞` (Hölder targets).
4. Restricting to `0<s<1` where the old file covers real `s ≥ 0` (SlobodeckijBanach, T13–T15).
5. Vector-valued generalizations that are false or hard: the McShane Hölder extension to all of `E`
   is scalar-only, and indicators and level sets are scalar. Keep those statements for `F = ℝ` (or
   continuity on `Ω` for Banach `F`) rather than claiming more.
6. Dimension: the old `d : ℕ+` corresponds to `[Nontrivial E]`, which is not stronger. Do not
   require `n ≥ 2` anywhere the old file allows `d = 1`.
7. The new Lipschitz-domain definition must be implied by old `HasLipschitzBoundary` (global
   Lipschitz `g`, rigid motions including reflections).
8. Fourier results need `volume` and complex `F`, as in Core Bessel. The old results were real
   scalar on `volume`, so this is not stronger once the `ofReal` variants are provided.

**Process risks.**
- 1A is the critical path for Waves 2–3. Freeze the §3 signatures before Wave 1, so that
  1B/1D/1E/1F need nothing from 1A.
- 3E depends on a Leibniz rule that may not come from tonight's agents. If it is missing, add it as
  a Wave 2 Core foundation agent (~250 lines).
- CV2010 tests import Poisson/harmonic/whole-space results. Keep the old folder alive until the
  tests are re-pointed (they are Tests, not library).

---

## 8. Questions for the user (with recommendations)

1. **Names.** Proposed:
   - `fracDiffQuot` and `fracDiffENorm` for the function-level kernel and seminorm;
   - `homogeneousWspENorm`, `MemWsp`, `Wsp`, `WspSpace`;
   - `fracFourierConst`, `fracSobolevConjugate`, `HasUniformInteriorShift`, `HasBallTranslationEstimate`.

   Alternatives: `diffQuotENorm`/`fractionalENorm`. Person names are not allowed.
   *Recommend as proposed.*
2. **`Set` vs `Opens`.** Should the seminorm take `Ω : Set E` while `MemWsp`/`WspSpace` take
   `Opens E`? The consequence: the old bundled `WOn` on non-open measurable sets survives only at
   seminorm level. *Recommend yes.*
3. **`p = ∞` in the same definition** (a.e. Hölder seminorm), related to Mathlib
   `HolderOnWith`/`eHolderNorm` by theorems, with no separate Hölder-space type. *Recommend yes.*
4. **Real order** `s : ℝ`, with `k = ⌊s⌋₊`, `σ = fract s` and `0 ≤ s` hypotheses, versus a pair `(k, σ)`.
   *Recommend real `s`* (papers write `H^{2+ε}`), with `memWsp_natCast_iff` and
   `memWsp_add_iff (k + σ)` lemmas.
5. **Pointwise norm of `D^k f`.** Operator norm in `MemWsp` (like `MemWkp`/`MemWkpZero`); Frobenius in
   `homogeneousWspENorm`/`WspSpace` (like `homogeneousWkpENorm`/`WkpSpace`). *Recommend.*
6. **Bundled norm.** `(‖u‖ᵖ_{W^{k,p}} + [D^k u]ᵖ)^{1/p}` (Hilbert for `p=2`, matches `WkpSpace`) versus
   the old sum `‖u‖ + [u]`. *Recommend the ℓᵖ form.*
7. **`W^{s,2}(E) = H^s` for all `s ≥ 0`** (old: `0<s<1`), plus `WspSpace ≃L BesselPotentialSpace`.
   *Recommend yes* (weaker hypotheses are allowed, and it is cheap given `Bessel/Identification/IntegerOrder`).
8. **Fractional Sobolev exponent.** Either a new `fracSobolevConjugate n s p` with
   `fracSobolevConjugate_one = sobolevConjugate`, or generalize Core's `sobolevConjugate` to real
   order (a Core statement edit). *Recommend the new def + bridge*, unless you consider it a second
   definition of `p*`.
9. **Problem-shaped statements.** Replace the ~25 `tendstoWsq_*` regimes and
   `fractionalRellich_two_add` by `WspSpace.isCompactOperator_inclusion` plus one sequence
   corollary? There would be no `TendstoWsq` predicate. *Recommend yes*, mapping each old headline
   to the general theorem in the ledger.
10. **Placement.**
    - The integer-order Lipschitz embeddings (T11) would go to `Core/Embeddings/Lipschitz/`, not
      `Fractional/`.
    - The Poisson kernel / harmonic extension (T17) would go to `Core/Fractional/Extension/`. It
      contains no Sobolev seminorm; the alternative is `Toolkit/PDE/ClassicalPDE/Elliptic/Laplace/`,
      outside Core.

    *Recommend Core/Embeddings for T11, and Core/Fractional/Extension for T17* (because of the
    write-only-in-Core rule).
11. **Lipschitz-domain machinery.**
    - Approve a separate design note: basis-free `IsLipschitzDomain` on an inner-product `E`, local
      Lipschitz graphs over `(ℝ∙ν)ᗮ`, ported as Wave L0 before Waves L1–L2.
    - Meanwhile, add **convex-domain** versions now (Rellich `W^{σ,p}⋐Lᵖ`, `W^{1,p}↪W^{σ,p}`)?
      These are extra scope, not replacements.

    *Recommend both.*
12. **Vector-valued scope.** Generalize to Banach `F` where the proof allows it (seminorm algebra,
    interpolation, Fourier with complex Hilbert `F`, the Sobolev inequality through `‖u‖`). Keep
    `F = ℝ` for McShane, indicators and level-set arguments. *Recommend.*
13. **Leibniz foundation.** If tonight's chain-rule work does not include `MemWkp.contDiff_smul` for
    all orders, may a Wave 2 agent add it to Core (`Core/Leibniz.lean`, ~250 lines)? *Recommend yes.*

---

## 9. Domain hypotheses for the fractional results (decided 24 Nov 2026)

Principle: each result is stated under the weakest hypothesis that is affordable now, with the
sharp hypothesis recorded where it is not yet affordable. Range `0 < s < 1`, `1 ≤ p < ∞`.

| Result | Hypothesis in Core | Sharp hypothesis (target) |
|---|---|---|
| Rellich `W^{s,p}(Ω) ⋐ Lᵖ` | bounded + `HasConeCondition` (via cone ⇒ `HasUniformInteriorShift`) | bounded + measure density |
| Embedding `W^{s,p} ⊂ Lᵠ` | bounded + `HasConeCondition` (cone averaging + `HasBallTranslationEstimate`) | measure density (sharp, Zhou 2015) |
| Density of `𝓓(E)|_Ω` | `HasSegmentCondition` (translations; covers Lipschitz, `C^k`, convex) | measure density (via extension) |
| Extension `W^{s,p}(Ω) → W^{s,p}(E)` | `HasLipschitzBoundary` (reflection + partition; T16) — **not sharp** | measure density `|B(x,r) ∩ Ω| ≥ c rⁿ` (sharp: Zhou, Trans. AMS 367 (2015)); needs Whitney decomposition, deferred |
| `W^{1,p}(Ω) ⊂ W^{σ,p}(Ω)` | Lipschitz (via shift cover); the extension-domain form once `W^{1,p}` extension exists | `W^{1,p}`-extension domains (e.g. Jones uniform domains). False under the cone condition alone (slit disk, `σp ≥ 1`) |
| Traces on `∂Ω` | Lipschitz (design note T pending) | d-sets (Jonsson–Wallin), out of scope |

Notes.
* The cone condition implies measure density (a cone of fixed size fills a fixed fraction of
  every small ball), so all "measure density" rows hold on cone domains once the sharp extension
  exists.
* Correction of an earlier claim: fractional extension does **not** fail on the slit disk for
  `0 < s < 1` (the slit disk has measure density). What fails there is `W^{1,p} ⊂ W^{σ,p}` for
  `σp ≥ 1` and `W^{1,p}` extension.
* `W^{θ,p}(Ω) ⊂ W^{σ,p}(Ω)` for `σ < θ`, same `p`, needs no hypothesis on `Ω` at all (split the
  Gagliardo integral at `‖x − y‖ = 1`).
* Hölder embeddings (`θp > n`): **resolved 25 Nov 2026** — on cone-condition domains by the pairwise
  (Campanato) route, `HasConeCondition.exists_fracDiffENorm_top_le` (`Fractional/Cone/Holder.lean`), all orders
  τ with τp > n, no boundedness; the Gagliardo seminorm over Ω × Ω sees across slits. (The translation route
  remains unclear across slits.) The
  `L^∞` *bound* (`q = ∞`, `sp > n`) does hold under the cone condition and is included in
  `HasConeCondition.exists_eLpNorm_le_fracDiffENorm`.

### Status (24 Nov 2026)

| Result | Cone condition | Lipschitz corollary | Convex |
|---|---|---|---|
| Rellich of order `σ` (`W^{σ,p} ⋐ Lᵖ`) | `Cone/Compactness.lean` | `Cone/LipschitzDomain.lean` | `Compactness/Rellich.lean` |
| Higher order `W^{k+σ,p} ⋐ W^{k,p}` (incl. `H^{2+ε} ⋐ H²`), bundled compact operators | `Cone/Compactness.lean` | `Cone/LipschitzDomain.lean` | `Compactness/Rellich.lean`, `Compactness/RellichSpace.lean` |
| Embedding `W^{s,p} ⊂ Lᵠ`, `1/p − s/n < 1/q`, `q ≤ ∞` (no boundedness for cone) | `Cone/Embedding.lean` | `Cone/LipschitzDomain.lean` | via cone |
| Density of `𝓓(E)|_Ω` | — (segment condition, to do for `W^{s,p}`) | — | `Density*.lean` |
| `W^{1,p} ⊂ W^{σ,p}`, `W^{m,p} ⊂ W^{s,p}` | false in general | `Embeddings/LipschitzEmbedding.lean` | `Embeddings/ConvexEmbedding.lean` |
| Extension (bounded linear, compact support; **not sharp**) | — (measure density, deferred) | `Extension/Lipschitz.lean`, `LipschitzExtension/Reflection.lean` | — |
| Density of `𝓓(E)|_Ω` in `W^{s,p}`; embedding up to `q = p*_s` (endpoint) | — | `Extension/Lipschitz.lean` | — |
| Cross-exponent W^{t,p} ⊂ W^{s,q} and compactness (all real orders, q ≤ ∞) | Lᵠ part only (`Cone/HigherOrder.lean`) | `CrossExponent*.lean` | via cone |
| Lyapunov W^{θ,p} ∩ L^{q₂} ⊂ W^{σ,q} | any bounded set (`Interpolation/Lyapunov.lean`) | — | — |
| Hölder (endpoint α = 1 − n/p), traces | — | to do | partly |

The domain-independent reductions (`totallyBounded_setOf_weakIteratedFDeriv_of_totallyBounded`,
`MemWkp.exists_subseq_tendsto_of_totallyBounded`, `WspSpace.*_of_totallyBounded`) make every
domain class a 2–4 line wrapper.

