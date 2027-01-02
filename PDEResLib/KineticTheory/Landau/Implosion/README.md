# Landau implosion: the paper-specific part (part D)

Blueprint of the Landau-specific part of Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981
("BCGJVY"): the Landau instance of the kinetic implosion framework (`KineticTheory/Implosion/`,
part C), §5, §6.2, §8, §9.3, §9.5–9.6, §10 and App. C.4, and the assembly of Theorem 1.1.

Namespace: `KineticTheory.Landau.Implosion`. Build with `lake build KineticTheory.Landau.Implosion.All`.

Imports: Mathlib, `KineticTheory.Implosion.*` (part C), `KineticTheory.Landau.{Scaling,
MaxwellianEquilibrium,Equation}` and `Statement.lean`. The generic Landau files
`KineticTheory/Equations/Landau/{Linearized,Coercivity,Trilinear}.lean` (being written by part A) are **not**
imported; their content enters as the two hypotheses `LandauCoercive γ`, `LandauTrilinear γ`.

## Status (2026-11-17, ≈ 23:45)

**Theorem 1.1 is proved**: `landau_implosion` (`Statement.lean`) and
`landau_implosion_of_assumptions` (`Bridge/Main/Package.lean`) depend only on `propext`,
`Classical.choice`, `Quot.sound`. The three assumptions enter as hypotheses: the Euler profile
`P : ImplodingProfile`, Guo's coercivity `hcoer`, and Theorem 10.1 `hlwp : BridgeLocalWellPosed γ P`
(local well-posedness, assumed by user decision). The only `sorry` left in this folder is
`deltaW_inner_k_pos` (`LocalExistence/Lemma104.lean`, §10, on hold; not used by Theorem 1.1).
The per-file tables below are a snapshot of 2026-11-16 and are superseded (their `sorry` counts
and status codes are historical); see `REPORT_NOTES.md` §38 and `EFFORT.md` for the current
record.

## 1. Files

Line counts and `sorry` tokens in code as of 2026-11-16 (after the file reorganizations of that
date; the last one, in integration round 4, split `LocalExistence.lean` and `Bridge.lean` into
pieces, keeping the old paths as umbrellas that only import them).

| File | Lines | Contents | `sorry`s |
|---|---|---|---|
| `Statement/Statement.lean` | 94 | Theorem 1.1 (`landau_implosion`) | 0 |
| `Setup/Parameters.lean` | 265 | parameter choices and their arithmetic | 0 |
| `CollisionEnergy/LocalMaxwellian.lean` | 1282 | `kappa2`, `landauDissNormSq` (moved from `Instance`); local Maxwellians; Lemma 5.1, Cor. 5.3; Schwartz functions in the reference variables (upstream of `Instance`) | 0 |
| `CollisionEnergy/Decomposition.lean` | 694 | (5.10): `Aloc`, `bloc`, `nonlinLoc`, `Nloc`; auxiliary bounds (upstream of `Instance`) | 0 |
| `CollisionEnergy/Lemma54.lean` | 907 | Lemma 5.4 (`Nloc_core`, `Nloc_le`, `nonlinLoc_eq_sum`) (upstream of `Instance`) | 0 |
| `Setup/Instance.lean` | 1133 | the `CollisionOperator` instance `landau`; transport admissibility; `exists_trilinear_schwartz` (proved from `Nloc_le`) | 0 |
| `Setup/MicroCollision.lean` | 723 | §6.2: Lemma 6.4 (local), Lemma 6.5 | 0 |
| `Setup/SliceEmbedding.lean` | 755 | (B.7b): the weighted Sobolev embedding in `X` (`SliceEmb`) | 0 |
| `CollisionEnergy/All.lean` | 85 | umbrella (imports `CollisionEnergy/*`) and overview | 0 |
| `CollisionEnergy/L55Local.lean` | 683 | `sigmaNormSq_landau`, `abs_integral_nonlinColl_le`; Lemma 5.5: local part, Leibniz rule | 0 |
| `CollisionEnergy/L55Coords.lean` | 1046 | Lemma 5.5: coordinates, (5.10) in phase-space coordinates, coefficient bounds | 0 |
| `CollisionEnergy/L55Terms.lean` | 1025 | Lemma 5.5: local norms, pieces, term bounds | 0 |
| `CollisionEnergy/L55Commutator.lean` | 1057 | Lemma 5.5: the commutator estimates and statements | 0 |
| `CollisionEnergy/Lemma65.lean` | 1315 | (6.11): one weighted derivative of `L_M` (`Dab_linColl_estimate'`) | 0 |
| `CollisionEnergy/ProjMacroRep.lean` | 181 | weighted derivatives of `P_M` (`PMRep.Dab_projMacro_repr`, `sigma_Dab_projMacro_le`) | 0 |
| `CollisionEnergy/ProjMacroRegular.lean` | 319 | `P_M` preserves phase regularity (`PMReg.isPhaseRegular_projMacro'`) | 0 |
| `CollisionEnergy/T81Embedding.lean` | 775 | Theorem 8.1: coefficients, embeddings (B.7b), (B.7c) | 0 |
| `CollisionEnergy/T81Macro.lean` | 786 | Theorem 8.1: the macroscopic estimates (8.4a), (8.4b) | 0 |
| `CollisionEnergy/Theorem81.lean` | 1084 | Theorem 8.1: (8.5), (8.2a)–(8.2b), (8.4a)–(8.4b), `landauYEstimates` | 0 |
| `LocalExistence/All.lean` | 53 | umbrella (imports `LocalExistence/*`) and overview of §10 | 0 |
| `LocalExistence/Theorem101.lean` | 307 | continuation principle, (10.1), Theorem 10.1 (`LWPHolds`, `LandauLocalWellPosed`, assumed), `augmented_global` | 0 |
| `LocalExistence/Lemma104.lean` | 421 | auxiliary phase-space calculus; Lemma 10.4 (`deltaW`, `deltaW_inner`, `deltaW_inner_k`) | 1 |
| `LocalExistence/Lemma105.lean` | 457 | kernel bounds, `lwp_slice_L2_le`, `phase_pointwise_le`, Lemma 10.5 (`parabolicity`) | 0 |
| `LocalExistence/Comparison.lean` | 277 | Prop. 10.2: `gaussBarrier`, subsolutions, first touching point, comparison | 1 |
| `LocalExistence/BarrierAux.lean` | 664 | §10.5: `lwp_errorM_le`, transport of the barrier, slice bounds, `Σ` | 0 |
| `LocalExistence/Barrier.lean` | 482 | §10.5: collision term, `gaussBarrier_subsolution`, Prop. 10.2 (`gaussian_lower_bound`) | 0 |
| `Statement/ProfileMaxwellian.lean` | 24 | the profile Maxwellian | 0 |
| `Construction/All.lean` | 95 | umbrella (imports `Construction/*`) and overview | 0 |
| `Construction/InitialData/Background.lean` | 611 | §9.3: background, `FmRaw`, `FmPos`, velocity moments | 0 |
| `Construction/InitialData/DerivAux.lean` | 530 | derivative bounds for `F_{m,pos}` (auxiliary) | 0 |
| `Construction/InitialData/Norms.lean` | 1137 | norms of the initial datum, `macro_pointwise_le`, finiteness | 0 |
| `Construction/Solution/Solution.lean` | 1363 | §9.5: solvability of (9.39) (`fixedPoint_solvable`), the constructed solution, Steps 1–3 | 3 |
| `Construction/Solution/Theorem11.lean` | 861 | §9.6: long-time limit, regularity and blowup, Theorem 1.1 (`landau_implosion_of_framework`) | 1 |
| `Bridge/All.lean` | 57 | umbrella (imports `Bridge/*`) and overview of the bridge to `Statement.lean` | 0 |
| `Bridge/Fields/Fields.lean` | 455 | the weight `φ₁`; translation of fields, `L_{E,s}` and norms between parts B and C | 0 |
| `Bridge/Fields/Density.lean` | 504 | approximation of regular fields by radial test fields, `tendsto_XnInner` | 0 |
| `Bridge/Fields/FiniteRank.lean` | 368 | §3: the finite-rank `K` (Prop. 4.6), Cauchy–Schwarz for `X⁰`, Prop. 4.6 (c) | 0 |
| `Bridge/Fields/TestFields.lean` | 825 | §4: standard weight, data, parameters; §4b: part B's estimates on test fields | 0 |
| `Bridge/Main/Package.lean` | 471 | §5: gaps, `bridgeMacro : MacroStability`; §6: `landau_implosion_of_assumptions` | 2 |
| `All.lean` | 12 | imports | 0 |

Everything compiles; the only warnings are `declaration uses 'sorry'`; all lines ≤ 100 characters;
no axioms beyond `propext`, `Classical.choice`, `Quot.sound` (and `sorryAx` where marked).

Status codes: **P** proved; **P\*** proved from named `sorry`'d statements; **S** `sorry`;
**D** definition; **H** hypothesis (a `Prop` to be discharged by another part).

## 2. Inventory

### `Parameters.lean` (all proved)

| Declaration | Paper | Status |
|---|---|---|
| `rStar = 3 − √3`, `kL = 2·3 + 16`, `lInit r = 3(r−1) + 1` | Remark 2.5, (4.36a), (9.15a) | D |
| `kL_eq` (`= 22`), `kL_ge`, `lInit_gt` | (4.36a), Lemma 10.5, (9.15a), Prop. 10.2 | P |
| `sqrt_three_gt/lt`, `rStar_bounds` (`1.267 < r* < 1.268`), `rStar_lt_four_thirds` | — | P |
| `typeII_window_iff`: `(γ+3)/(γ+2) < 3 − √3 ⟺ γ > √3` | why `γ > √3` (after Remark 2.5) | P |
| `Admissible γ r` (`√3 < γ ≤ 2`, `(γ+3)/(γ+2) < r < r*`) | Theorem 1.1 | D |
| `Admissible.{one_lt_γ, one_lt_r, r_lt_four_thirds, r_lt_three_halves, omega_pos, omega_lt_one_seventh, omega_le}` | (2.11a), Lemma 6.1, (6.8e) | P |
| `Admissible.omega_lt` (`ω < 0.06`) | Remark 2.5 | P |
| `Admissible.r_mul_one_add_omega` (`r(1+ω) = (γ+3)(r−1)`) | proof of (8.4b) | P |
| `Admissible.two_lt_ellR`, `two_lt_r_mul_ellR`, `ellR_pos` | (2.44) | P |
| `one_le_R0` (`δ^{−ℓ_r} ≥ 1`), `Rs_neg_r_le` (`R_s^{−r} ≤ ε_s²`) | (2.43a), (2.44) | P |
| `ell_lt`, `ell_pos` | (9.46) | P |
| `omega_lt_lamEta` (`η̄ − η > 4ωr ⇒ λ_η > ω`) | (2.42a) | P |
| `mkParameters` (a `Parameters` for any `k`, `ν ∈ (0,1]`, `0 < ω < 1/7`) | (9.6), (9.9) | D (all fields P) |
| `parameters_etaLow_window` | (8.1) from (9.6) | P |

### `Instance.lean`

(`kappa2`, `landauDissNormSq`, `kernel_sub_apply_left`, `inner_kernel_sub_self`,
`landauDissNormSq_smul`, `landauDiss_integrand_ge` are now defined in
`CollisionEnergy/LocalMaxwellian.lean`, which `Instance.lean` imports; names unchanged.
`exists_trilinear_schwartz` is proved (Lemma 5.4 at `c = 1`, `u = 0`), so `landauTrilinear_of_le`
no longer depends on `sorry` through it.)

| Declaration | Paper | Status |
|---|---|---|
| `kappa2 = 5/6`, `landauDissNormSq` (Guo's σ-norm at `µ`) | (2.16), (2.28) | D |
| `kernel_sub_apply_left`, `inner_kernel_comm`, `inner_kernel_sub_self` (`A[µ w⊗w](v) = ⟪A[µ]v, v⟫`) | (2.28) | P |
| `landauDissNormSq_smul` | — | P |
| `collision_schwartz`, `collision_add_left`, `collision_add_right`, `collision_rotation`, `integral_collision`, `integral_collision_symm_mul` | generic Landau | S |
| `collision_schwartz_continuous` (`Q` continuous `𝓢 × 𝓢 → 𝓢`, seminorm form; field `schwartz_continuous`, added 2026-11-16) | generic Landau | S |
| `landauDissNormSq_lt_top`, `landau_gain_le`, `landauDissNormSq_le_H1` | Guo Cor. 1; (5.7)–(5.8) | S |
| `landauDissNorm_add_le_schwartz` (triangle inequality on Schwartz functions; the former `landauDissNorm_add_le` for arbitrary `f`, `g` was false and is deleted) | (2.28) | P |
| `LandauCoercive γ` | Lemma 6.4 at `µ` (Guo) | H |
| `LandauTrilinear γ` | Guo Thm. 3; Lemma 5.4 at `µ` | H |
| `landau γ hγ hc ht : CollisionOperator` | — | D (`smul_*`, `dilation`, `translation`, `maxwellian_self`, `dissNormSq_smul` proved from `Landau.{Scaling,MaxwellianEquilibrium}`; others from the S lemmas; `coercive`, `trilinear` = H) |
| `landau_Q`, `landau_γ`, `landau_gain`, `landau_dissNormSq` | — | P (rfl) |
| `landau_transportAdmissible` | Lemma 6.1 | P |
| `LandauCoercive.const`, `const_pos`, `spec` (`C̄_γ`) | Lemma 6.4 | D, P |

### `MicroCollision.lean` (§6.2)

| Declaration | Paper | Status |
|---|---|---|
| `mem_miPairs`, `miPairs_mono`, `yCoeff_pred`, `yCoeff_nonneg` | (2.29b) bookkeeping | P |
| `YkLamNormSq_pred_le` (`‖g‖²_{Y^{k−1}_Λ} ≤ ν‖g‖²_{Y^k_Λ}`) | end of proof of Lemma 6.5 | P |
| `linColl_eq_nonlinColl` (`L_M g = N(ρ̄_s M₁^{1/2}, g) + N(g, ρ̄_s M₁^{1/2})`) | proof of Lemma 6.5 | P |
| `integral_comp_ring`, `ring_cancel`, `basis_eq_refBasis`, `projMicro_rescale` | change of variables `V = Ū + C̄_s V̊` | P |
| `linColl_coercive_local` | **Lemma 6.4** | P\* (framework `scaledLin_eq`, itself P\*) |
| `Dab_linColl_estimate` | (6.11), with arbitrary `δ > 0` in place of `C̄_γ/6` (exactly tight) | S |
| `linColl_Yk_estimate` | **Lemma 6.5**, first claim | S |
| `YkLamNormSq_lt_top` | finiteness (8.6) | S |
| `landau_hk_coercive` | **Lemma 6.5**, second claim (= `CollisionYEstimates.hk_coercive`) | P\* (`linColl_Yk_estimate`, `YkLamNormSq_lt_top`) |

### `CollisionEnergy/All.lean` (§5, §8; files `CollisionEnergy/*`)

| Declaration | Paper | Status |
|---|---|---|
| `ringV`, `M1loc`, `Mloc`, `sigmaForm` (`Σ`), `LamLoc` (`Λ`), `sigmaLocSq`, `sigmaLoc`, `wL2`, `lamL2` | (2.15), (2.17), (5.1a), (5.7), (2.28) | D |
| `sigmaNormSq_landau` (framework σ-norm = `sigmaLocSq` at `(C̄_s, Ū)`) | (2.28) | P |
| `diffMatrix_sqrtM1_le` | **Lemma 5.1**, (5.2a) | S |
| `diffMatrix_M_comparable` | **Lemma 5.1**, (5.2b) | S |
| `deriv_diffMatrix_sqrtM1_le` | **Lemma 5.1**, (5.3) (`j = 0`) | S |
| `sigmaLocSq_comparable` | **Corollary 5.3**, (5.8) | S |
| `Aloc`, `bloc`, `nonlinLoc`, `Nloc` (the six pieces) | (2.22b), (5.10) | D |
| `nonlinLoc_eq_sum` | (5.10) | S |
| `Nloc_le`, `Nloc_le_Lam` | **Lemma 5.4** | S |
| `leibnizPairs` | — | D |
| `commutator_nonlinColl_right`, `commutator_nonlinColl_left` | **Lemma 5.5** | S |
| `EtaWindow` | Theorem 8.1 | D |
| `nonlinear_low` | **Theorem 8.1**, (8.2a) | S |
| `nonlinear_high` | **Theorem 8.1**, (8.2b) | S |
| `nonlinear_macro`, `nonlinear_macro'` (= `CollisionYEstimates.nonlinear_macro`, `nonlinear_macro'`, fields added 2026-11-16) | **Theorem 8.1**, (8.4a), (8.4b) | S |
| `landau_nonlinear` (= `CollisionYEstimates.nonlinear`) | Theorem 8.1 | P\* (`nonlinear_low`, `nonlinear_high`) |
| `landauYEstimates : CollisionYEstimates` | Lemma 6.5 + Theorem 8.1 | D (all fields provided) |

### `LocalExistence/All.lean` (§10, App. C.4; files `LocalExistence/*`)

| Declaration | Paper | Status |
|---|---|---|
| `exists_global_of_continuation` (local existence + uniqueness + continuation ⇒ global) | §9.4 after (9.40) | P |
| `augRHS`, `IsAugmentedSolutionOn`, `ykL` | (10.1) | D |
| `IsAugmentedSolutionOn.mono`, `.congr`, `.of_forall_lt` | — | P |
| `LWPHolds` (content of Theorem 10.1 for named constants `ζ₁ ζ₂ c C_b`; since round 4 the uniform clause is uniform over data bounded in `Y^N_{η̄}` and bounds all time derivatives `∂_s^j F̃`, for inputs with bounded `∂_s^i W₁`, `i < j`) | **Theorem 10.1**, §10.2–10.4, Remark 10.3, (10.77) | D |
| `LandauLocalWellPosed` (existence with (10.6), uniqueness, continuation (10.7); since 2026-11-16 also persistence of regularity and uniform higher-order bounds over the ball of `W₁`) | **Theorem 10.1** + §10.2–10.4 + Remark 10.3 | H |
| `local_wellposed` | Theorem 10.1 | P (from the hypothesis) |
| `augmented_global` (global solution of (10.1) under an a priori bound; for the constants of `LWPHolds`) | §9.4 | P\* (`LWPHolds`) |
| `gaussian_lower_bound` | **Proposition 10.2**, (10.10) | S |
| `deltaW`, `diffWeight` | (10.24), (C.37) | D |
| `deltaW_inner`, `deltaW_inner_k` | **Lemma 10.4**, (10.25a), (10.25b) (App. C.4) | S |
| `parabolicity` | **Lemma 10.5** | S |

### `Construction/All.lean` (§9.3, §9.5–9.6; files `Construction/*`)

(`constructed_W_decay` takes `hk : kL ≤ Par.k` like its siblings since 2026-11-16; the `k = 0`
helper `macro_pointwise_le_two` is deleted.)

| Declaration | Paper | Status |
|---|---|---|
| `stdCutoff`, `contDiff_stdCutoff`, `stdBackground` (`R₀ = 1`) | §2.2.2 | D, P |
| `stdBackground_r`, `sibling_atScale`, `nonneg_of_sqrt3_lt` | — | P |
| `FmRaw`, `FmPos` (`P_m[⟨X⟩^{−l}C̄_s^{−3/2}µ(V̊)^{1/4}]`) | (9.15) (modified, see §3) | D |
| `projMicro_smul`, `isRotInvariant_smul`, `pdX_smul`, `pdV_smul`, `pdXV_smul`, `IsPhaseRegular.const_smul` | — | P |
| `lapIter_zero`, `XnNorm_zero`, `Dab_smul`, `YNormSq_smul`, `YkNormSq_smul`, `YkNormSq_mono_eta` | — | P |
| `FmPos_regular`, `FmPos_micro`, `FmPos_rot` | (9.15)–(9.17) | S |
| `FmPos_normSq_le` | (9.18) | S |
| `isMacroRegular_zero`, `isRadialMacro_zero` | — | P |
| `initialSmall_construction` (`(0, δ^{2/3}F_{m,pos})` satisfies (9.10)) | (9.19) | P\* (`FmPos_normSq_le`) |
| `augmented_apriori` (with `hν`, `hk22`, constants of `LWPHolds`) | (9.40) + Prop. 9.5 | S |
| `system_of_augmented` (with `SolutionBounds` in all space and time orders for inputs with `InputBounds`; derivable in principle since round 4) | §10.1 reformulation | S |
| `fixedPoint_solvable` (the framework's `hsolve`, with `SolutionBounds`/`InputBounds`; takes `hν`, `hk22`) | Thm. 10.1 + (10.7) + Prop. 9.5 + §10.2–10.3 | P\* (`augmented_global`, `augmented_apriori`, `system_of_augmented`) |
| `MacroInitialSupport` | (9.4d), (9.19d) | H (part B) |
| `solF`, `solf`, `IsConstructed` | (9.1)–(9.2), (2.1), output of Thm. 9.2 | D |
| `constructed_pos` | (9.20)–(9.22) + Prop. 10.2 | S |
| `landauSolution_of_constructed` (the lift is a positive smooth Landau solution) | §9.1, §9.3 Step 2 | P\* (framework `selfSimilar_of_system`; positivity is a hypothesis, supplied by `constructed_pos`) |
| `initial_data_properties` | Thm. 1.1 data; §9.3 Step 1, (9.20)–(9.25) | S |
| `regularity_properties` | Thm. 1.1 (a); Step 3, (9.26)–(9.34) | S |
| `hydrodynamic_limit` | Thm. 1.1 (b), (1.6); Step 2 | S |
| `implosion_fields` | Thm. 1.1 (c), (1.7); Step 2 | S |
| **`landau_implosion_of_framework`** | **Theorem 1.1** (energy conjunct corrected) | P\* (see §4) |

## 3. Deviations from the paper and interface problems

1. **Initial micro-perturbation.** BCGJVY (9.15a) use `F_{m,pos} ∼ ⟨X⟩^{−l}C̄_s^{−3/2}⟨V̊⟩^{−2}`.
   This is not in the framework's class `IsPhaseRegular` (all velocity moments) and not even in
   `Y_Λ`. `FmPos` uses `µ(V̊)^{1/4}` instead; (9.22) goes through since `µ^{3/4}` dominates
   `⟨V̊⟩²µ`. BCGJVY's `H`, `ω` in (9.19a) are taken to be `0`, and `δ₁ = δ^{2/3}`.
2. **Energy at infinity (likely erratum in Theorem 1.1).** Theorem 1.1 says `e_in(x) → 0` as
   `|x| → ∞`. But the construction has `f_in ≥ M/2` (9.20) and `C̄_0 = R₀^{−(r−1)}` for `|x| ≥ 2R₀`
   (2.14a), so `e_in(x) → (9/5) R₀^{−5(r−1)} > 0`. This is forced by `ϱ_in ≥ c₁ > 0` together with
   `ρ̄_s = C̄_s³`, `Θ̄_s = (3/5)C̄_s²`. `landau_implosion_of_framework` therefore concludes
   `∃ e > 0, e_in → e` in place of `e_in → 0`. All other conjuncts are exactly those of
   `Statement.lean`. (`Statement.lean`'s energy conjunct has since been corrected to
   `e_in → e∞ > 0`.)
3. **`nonlinear_stability` (part C) has a defective `hsolve`.**
   - Its `hsolve` lacks `IsPhaseRegular η̄ F̃_in`, `P_m F̃_in = F̃_in` and `IsRotInvariant F̃_in`.
     Without them it is unsatisfiable for `δ₁ > 0`, since `IsSystem` forces `F̃_m(0)` to be
     microscopic.
   - Its `δ₀` is not tied to `δ₁`, so the hypothesis can be discharged vacuously with `δ₁ = 0`.
     `landau_implosion_of_framework` does exactly this.
   - The correct statement is `fixedPoint_solvable`. Suggested fix: add these three hypotheses to
     `hsolve`, and conclude only for `δ < min δ₀ δ₁`.
4. **Prop. 9.5 on finite intervals** (fixed 2026-11-16). The continuation argument needs the a
   priori bound on finite intervals; the framework now states it as `fixedPoint_invariant_on`
   (`IsSystemOn`, `[0, T)`) and proves the global `fixedPoint_invariant` from it. (The unused
   bootstrap form `fixedPoint_apriori` was deleted on 2026-11-17.)
5. **(9.39) with input or output `W₁` in `F̃_M`.** The framework's `IsSystem` builds `F̃_M` from the
   output `W₁` (as BCGJVY's (10.1)–(10.3), `W = W₁ + W₂`). `fixedPoint_solvable` states the
   solvability needed in the framework's form.
5a. **Interface corrections of 2026-11-16** (integration round 2):
   - `LandauLocalWellPosed` additionally assumes what §10.2–10.4 and Remark 10.3 give: persistence
     of regularity (solutions are restrictions of `IsRegularFamily` families, rotation invariant
     for invariant data) and uniform higher-order bounds (10.77) over the ball of `W₁`. With
     these, `system_of_augmented` and `augmented_apriori` are derivable in principle.
   - The framework's `hsolve` (and `fixedPoint_solvable`) provide `SolutionBounds` (all
     `Xⁿ_{η̄}`/`Yⁿ_{η̄}` norms of `W₁, ∂_sW₁, F̃_m, ∂_sF̃_m` on `[0, T]`, uniform over the ball),
     which `exists_fixedPoint_bs` needs for the limit of the iteration.
   - `IsSystem` requires `IsMacroFamilyLoc` for `W₁`; `CollisionYEstimates` has (8.4a)–(8.4b);
     `MacroStability` has `R01`, the corrected (4.5c), Prop. 4.10 at even orders, `A2_uniform`;
     `CollisionOperator` has `schwartz_continuous`.
   - `constructed_Fm_decay`, `constructed_bounded`, `constructed_smooth_away`, `solF_tendsto` take
     `hk : kL ≤ Par.k`; the `constructed_*_low_k` sorry helpers are deleted.
5b. **Interface corrections of integration round 4:**
   - `LWPHolds`' uniform clause is uniform over bounded data (BCGJVY (10.77) depends on `F̃(0)` only
     through its norms): `∀ n j T M Min, ∃ N C, ∀ F₀, ‖F₀‖_{Y^N_{η̄}} ≤ M → ∀ W₁ …,
     (∀ i < j, ‖∂_s^i W₁‖_{X⁰_{η̄}} ≤ Min i on [0, T]) → … → ‖∂_s^j F̃(s)‖_{Yⁿ_{η̄}} ≤ C` on `(0, T)`
     (before: `∀ F₀, ∀ n T, ∃ C`, which made the `SolutionBounds` part of `system_of_augmented`
     underivable, its datum depending on `Ŵ₁`).
   - The framework's `SolutionBounds` bounds all time derivatives, the solvability hypothesis is
     for inputs with the same bounds (`InputBounds`), `A2_uniform` bounds all `∂_s^j W₂`
     (`exists_bridgeA2` updated); Props. 9.5–9.6 take `hgain : Q.gain ≤ 6`, supplied at the
     Landau call sites (`augmented_apriori`, `landau_implosion_of_framework`) from
     `gain = γ + 2 ≤ 4`.
6. **Missing part-B input.** Positivity of the initial datum (9.21) needs `W₂(0) = A₂(W₁)(0)` to be
   compactly supported, uniformly in `W₁` (from the cutoff `χ(y/8R_η)` in (9.4a)). `MacroStability`
   does not provide this, so it is the extra hypothesis `MacroInitialSupport H`.
7. **Profile property** `r < 3 − √3`: formerly an explicit hypothesis (`hrs`), now the field
   `ImplodingProfile.r_lt`.
8. **Smaller points.**
   - The constants of (8.2) are allowed to depend on `ν`. BCGJVY claim they are absolute for
     `k ≤ k_L`; the framework only needs fixed `ν`.
   - Uniqueness in Theorem 10.1 is stated in the small class `‖F̃‖_{Y^{k_L}_{η̄}} ≤ ζ₁`. Outside it,
     `A[M + M₁^{1/2}F̃]` need not be elliptic.
   - Solutions in §10 are classical, not `L∞Yᵏ ∩ L²Yᵏ_Λ` (cf. BCGJVY Remark 10.3).
   - (8.4b) is stated with only `g` macroscopic (as in the paper's statement), with `f`, `g` at
     the lower weight `η_` and `h` at `η ∈ [η_, η̄]` (as printed; 2026-11-17, replacing a
     transcription with `η₁ = η₂ = η`).

## 4. The assembly theorem

```lean
theorem landau_implosion_of_framework {γ : ℝ} (hγ : √3 < γ) (hγ2 : γ ≤ 2) (P : ImplodingProfile)
    (hr : (γ + 3) / (γ + 2) < P.r)
    (hc : LandauCoercive γ) (ht : LandauTrilinear γ) (Wt : SpatialWeight)
    (Par : Parameters (stdBackground P) (landau γ (nonneg_of_sqrt3_lt hγ) hc ht))
    (H : MacroStability (stdBackground P) (landau γ (nonneg_of_sqrt3_lt hγ) hc ht) Wt Par)
    (hsupp : MacroInitialSupport H) (hν : Par.NuAdmissible Wt hc.const)
    (hlwp : LandauLocalWellPosed H) (hk : kL ≤ Par.k) :
    ∃ εs, 0 < εs ∧ ∀ ε₀, 0 < ε₀ → ε₀ ≤ εs → ∃ fin f, ... -- Theorem 1.1, energy conjunct corrected
```

**Hypotheses:**
- (`r < 3 − √3` is the profile field `r_lt`; `K_k` is linear by `MacroStability.K`, so the former
  `hrs` and `MacroKAdditive` hypotheses are gone.)
- `hc`, `ht`: part A (Guo's coercivity and trilinear estimate at `µ`).
- `Wt`: the weight `φ₁` of Lemma 4.1 (part B).
- `Par`: the parameters, with `k ≥ k_L = 22`; `mkParameters` builds one for any `k`, `ν`.
- `H`: macroscopic stability (part B).
- `hsupp`: (9.4d) (part B).
- `hν`: `ν ≤ ν_k` (Theorem 6.3/Lemma 6.5 coercivity at `Par.ν` in `Y^{2k+2}_{η_}`, `Y^{2k+2}_{η̄}`),
  needed by Props. 9.5–9.6.
- `hlwp`: Theorem 10.1 (`LandauLocalWellPosed`, assumed).

**Proof (proved):**
1. `nonlinear_stability` (part C, `sorry` there) with `landauYEstimates` and
   `landau_transportAdmissible`.
2. The data `(0, δ^{2/3} F_{m,pos})` at scale `R₀ = δ^{−ℓ_r}`, `ε₀ = δ`, via
   `initialSmall_construction` and `FmPos_{regular,micro,rot}`.
3. `landauSolution_of_constructed`, `constructed_pos`.
4. Steps 1–3: `initial_data_properties`, `regularity_properties`, `hydrodynamic_limit`,
   `implosion_fields`.

**Remaining `sorry` dependencies:**
- **This folder:**
  - `FmPos_regular`, `FmPos_micro`, `FmPos_rot`, `FmPos_normSq_le`;
  - `constructed_pos`;
  - the four Step lemmas;
  - through `landauYEstimates`: `linColl_Yk_estimate`, `YkLamNormSq_lt_top`, `nonlinear_low`,
    `nonlinear_high`;
  - the `sorry` lemmas of `Instance.lean`, through the instance.
- **Part C:** `nonlinear_stability`, `selfSimilar_of_system`, and through `scaledLin_eq`,
  `isSchwartzFn_mu` and `isSchwartzFn_sqrt_mu_mul`.

When `Statement.lean` is corrected as in §3.2, `landau_implosion` follows by instantiating `Wt`,
`Par`, `H`, `hsupp` from part B and `hc`, `ht` from part A.

## Files added 2026-11-17 (rounds 14–15)

All are reached from `KineticTheory.Landau.Implosion.All` through imports (the umbrellas
`Bridge/All.lean`, `Construction/All.lean` import the entry points only).

- `Bridge/`: the map `A₂` — `A2{Sobolev, Eval, Repr, Norm, Unstable, Spectral, Orbit, Duhamel,
  Ode, Speed, OrbitFun, Coef, Linear, Assembly, Macro, Main}` and `A2Uniform` (`A2_uniform`);
  `Borel`/`SmoothGluing` moved to `Toolkit/Calculus`.
- `Construction/`: the reformulation §10.1 — `Augmented`, `AugmentedBounds`,
  `AugmentedDt{∅, X, Y, Bound}`, `AugmentedFinal`, `ResidualExact`,
  `RfFamily{Calc, Joint, Bounds, Coef, FE, Micro}`.
- Generic: `KineticTheory/Equations/Landau/GammaContinuity.lean` (`gamma_continuous` for Landau).
