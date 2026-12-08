# Kinetic implosion framework (part C)

Blueprint of the part of the Landau implosion paper that does not depend on the collision
operator. The paper is Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981 ("BCGJVY").

The collision operator enters only through `CollisionOperator` and `TransportAdmissible`, and
through the `Y`-norm estimates `Background.CollisionYEstimates` (BCGJVY Lemma 6.5 and Theorem 8.1).
The Euler profile enters only through `ImplodingProfile`. The macroscopic linear stability of part B
enters only through `MacroStability` (the paper's fixed-point route).

Namespace: `KineticTheory.Implosion`. Build with `lake build KineticTheory.Implosion.All`.

Imports are Mathlib, `KineticTheory.Basic` and
`FluidEquations.Euler.Compressible.Implosion.Profile`. Nothing from `Problems.*`, `*.Tests.*`
or modules still being written.

## 1. Files

Line counts as of 2026-11-16 (after the file reorganizations of that date; the last one, in
integration round 4, split every file over 1,500 lines into pieces, keeping the old path as an
umbrella that only imports them). The dimension-generic phase-space calculus (`∂^α_X ∂^β_V`,
Leibniz rules, rescalings, derivative bounds `BDn`, the weighted symbol calculus `IsSymbol`) is in
`KineticTheory/Calculus/PhaseSpace/` (see its README); `Spaces/Calculus.lean` is its `d = 3`
specialization (namespace `PhaseCalc`), and `Calculus/` holds the implosion instances of the two
proof tools (symbol calculus, scaling transfer; see `Calculus/README.md`).

| File | Lines | Contents |
|---|---|---|
| `CollisionInterface.lean` | 237 | `CollisionOperator`, `TransportAdmissible`, the reference Gaussian `µ` and basis, `refLin` (`L_µ`), `refGamma` (`Γ`) |
| `SelfSimilar.lean` | 55 | umbrella (imports `SelfSimilar/*`) and overview of §2.1–2.2 |
| `SelfSimilar/Ansatz.lean` | 410 | self-similar ansatz, `collision_rescale`, `ε_s`, `ω`, `η̄`; `Background` (profile + far-field cutoff + `R₀`); `C̄_s`, `ρ̄_s`, `Θ̄_s`, `V̊`, `M₁`, `M` |
| `SelfSimilar/SoundSpeed.lean` | 465 | Lemma 3.2 (`Cs_comparable`, `Cs_deriv_le`); errors `E_M, E_ρ, E_U, E_P, E_C`; calculus along characteristics, Gaussian moments |
| `SelfSimilar/ErrorsClosedForm.lean` | 459 | App. A.1: closed forms of the errors, (A.3), `errorC_eq_zero` |
| `SelfSimilar/ErrorBounds.lean` | 738 | weighted Leibniz bounds, the cut-off error, (A.4)–(A.5) (`errorC_errorU_deriv_le`) |
| `Decomposition.lean` | 932 | §2.3, §3.3: basis `Φᵢ`, `P_M`, `P_m`, `T`, `L_M`, `N`, `I₁`, `I₂`, `d_M`, `d̃_M`, `F_E`, `F_M`; the perturbation equation (2.23b) |
| `PhaseEmbedding.lean` | 342 | weighted Sobolev embedding in phase space (slices are Schwartz, locally uniform bounds) |
| `Spaces.lean` | 72 | umbrella (imports `Spaces/*`) and overview of §2.4, Lemma 6.1, App. C.1–C.3, (A.6) |
| `Spaces/Calculus.lean` | 286 | `MI`, `MI.abs`, `MI.fact`, `miPairs`, `pdX`, `pdV`, `pdXV`; `PhaseCalc` (`d = 3` specialization of `Calculus/PhaseSpace/Partials`) |
| `Spaces/Basic.lean` | 191 | `SpatialWeight`, `IsPhaseRegular`, `IsRegularFamily`, `IsMacroRegular`, `D_{α,β}`, σ-norm, `Λ`, `Y_η`, `Y_{Λ,η}`, `Y^k_η`, `Y^k_{Λ,η}`, `⟨·,·⟩_{Y^k_η}`, `Xⁿ_η`; `IsPhaseRegular.schwartzFn` |
| `Spaces/ProfileBounds.lean` | 1207 | `SpAux`: uniform profile bounds; `BD` bounds of `Λ`, of the rescalings, of `M₁` |
| `Spaces/Commutators.lean` | 772 | Lemma 6.1; (C.19), (C.21); Corollary C.3; (C.9), (C.10) |
| `Spaces/ProjMacroAux.lean` | 1372 | `FMAux`: the basis through `D_{0,β}M₁^{1/2}`, slices, parametric integrals, integration by parts in `V` |
| `Spaces/ProjMacro.lean` | 1104 | (C.12)–(C.15) |
| `Spaces/DerivDM.lean` | 571 | `d_M`, `d̃_M` in closed form; (C.16) |
| `Spaces/FMComparableAux.lean` | 906 | `LapAux`, `SpAux` (A.1), Lemma C.13 auxiliary material |
| `Spaces/WeightedElliptic.lean` | 1464 | `WEAux`: the weighted elliptic estimate (cutoff `ζ(φ₁/R)`) |
| `Spaces/FMComparable.lean` | 513 | Lemma C.13 (`YNorm_FM_comparable`), Lemma A.1 (A.6) (`XnNorm_error_le`) |
| `Calculus/VelocityScaling.lean` | 486 | generic velocity scaling `V = u + cW`, transfer principle `ScaleHomogeneous` |
| `Calculus/ScalingTransfer.lean` | 403 | scaling transfer `µ` → local Maxwellians for the framework objects; Lemma 6.4 for every `CollisionOperator` |
| `Calculus/SymbolCalculus.lean` | 476 | the BCGJVY instance of the symbol calculus (`ImpSym`, `GaussSym`, bridges to `D_{α,β}`, building blocks) |
| `Calculus/SymbolCalculusDemo.lean` | 166 | `⟨X⟩^{−r}` coefficients, `gsym_errorForcing`, (6.8e) re-proved |
| `MicroLinear.lean` | 80 | umbrella (imports `MicroLinear/*`) and overview of §6 |
| `MicroLinear/Helpers.lean` | 1389 | `θ = 3/gain`; `k = 0` norms, interpolation, iterated integrals, Leibniz rules |
| `MicroLinear/Transport.lean` | 810 | §6.1, §6.3: `eps`, `lamEta`, `L_mic`, `CollisionYEstimates`, Lemma 6.2, Lemma 6.6, Cor. 6.7 |
| `MicroLinear/Theorem63.lean` | 809 | §6.4: Lemma 6.8/Cor. 6.9; Theorem 6.3 (6.8a)–(6.8b); helpers for (6.8c) |
| `MicroLinear/MacroForcing.lean` | 960 | §6.5: `P_m[(2d_M + d̃_M)F_M]`, (6.8c)–(6.8d) |
| `MicroLinear/ErrorForcing.lean` | 595 | §6.6: the error forcing in closed form, (6.8e) |
| `CrossTerms.lean` | 36 | umbrella (imports `CrossTerms/*`), overview and status of §7 |
| `CrossTerms/FMBounds.lean` | 813 | `CrossAux`: negation, `‖F_M(W)‖_{Y^k} ≲ ‖W‖_{X^k}`, the top-order cross term, Lemma C.13 at odd order |
| `CrossTerms/Main.lean` | 887 | `microForcing`, `DleL2Sq`, `DleSigmaSq`; Lemma 7.2, Proposition 7.1 |
| `EnergyIdentity.lean` | 747 | the `Y^k` energy identity |
| `Bootstrap.lean` | 69 | umbrella (imports `Bootstrap/*`) and overview of §2.5.1, §9 |
| `Bootstrap/Setup/TransportFM.lean` | 266 | `integrable_transportPart_FM_basis_aux_bs` |
| `Bootstrap/Setup/Interface.lean` | 485 | parameters, macro families, `iterDtW`/`iterDtF`, `MacroStability`, energies, system (9.39)/(9.3), `InitialSmall`, `SolutionBounds`, `InputBounds` |
| `Bootstrap/Setup/SystemAux.lean` | 940 | §9.1 auxiliaries: `F_M`, `F_E`, moment identities, `LEs_add_bs`, scalar Grönwall/bootstrap lemmas |
| `Bootstrap/Setup/LEsRegular.lean` | 973 | regularity of `L_{E,s}` on macro-regular fields, derived from `macro_identity` (`MacroStability.LEs_isMacroRegular_lr`) |
| `Bootstrap/Prop95/Prop95Aux.lean` | 687 | §9.5 auxiliaries: bilinearity/Cauchy–Schwarz/nestedness of `Xⁿ_η`, regularity of the forcings, the energy identity of (9.61a) |
| `Bootstrap/Theorem92/FixedPoint.lean` | 602 | `atScale`, Props. 9.5–9.6, the fixed point, Thm. 9.2, `selfSimilar_of_system` |
| `All.lean` | 14 | imports |

Everything compiles, with no `sorry` in this folder (2026-11-17, after the fixed point
`exists_fixedPoint_bs` was proved in `Bootstrap/Theorem92/FixedPoint{Iter, Conv, Ext, Reg, Main}.lean`).
All lines are at most 100 characters. `nonlinear_stability` (Theorem 9.2) depends only on
`propext`, `Classical.choice`, `Quot.sound`. (The per-file tables of the first blueprint,
46 `sorry`s, and of integration round 4, 19, are superseded.)

## 2. The collision interface

`CollisionOperator` is a structure. `Q : (Vel 3 → ℝ) → (Vel 3 → ℝ) → Vel 3 → ℝ`, and every
property is stated on Schwartz inputs (`IsSchwartzFn`) at the reference Gaussian
`µ = M_{1,0,3/5}` (BCGJVY (2.16)). Dilation and translation transport it to the local Maxwellians:
`L_M g(V) = C̄_s^{γ+3} (L_µ g̊)(V̊)` (`Background.scaledLin_eq`).

| Field | Content | Used in |
|---|---|---|
| `Q`, `γ` | operator and homogeneity exponent | everywhere |
| `schwartz` | `Q(𝓢, 𝓢) ⊂ 𝓢` | well-definedness |
| `schwartz_continuous` | `Q` jointly continuous `𝓢 × 𝓢 → 𝓢` (seminorm bound; added 2026-11-16) | `Lmic_pairing_split` (differentiating `L_M g` in `(s, X)`) |
| `add_left`, `smul_left`, `add_right`, `smul_right` | bilinearity | (2.23), (5.10)-type expansions |
| `dilation` | `Q(f(l·), g(l·))(v) = l^{−(γ+3)} Q(f, g)(lv)` | §2.1, (2.2c), the scaling of `L_M`, `σ` |
| `translation` | `Q(f(·+u), g(·+u))(v) = Q(f, g)(v+u)` | change of variables `V ↦ V̊`; Leibniz rule in `V` |
| `rotation` | `Q(f∘R, g∘R) = Q(f, g)∘R` | preservation of the radial symmetry of (4.6) |
| `maxwellian_self` | `Q(M, M) = 0` | (2.23a) |
| `mass` | `∫ Q(f, g) = 0` | (3.14) |
| `conservation` | `∫ (Q(f, g) + Q(g, f)) ψ = 0` for collision invariants `ψ` | `N(F̃, F̃) ⊥ Φᵢ`, `P_m L_M = L_M P_m` (Lemma 6.2), (3.11) |
| `dissNormSq`, `dissNormSq_lt_top`, `dissNormSq_smul`, `dissNorm_add_le` | reference dissipation seminorm `‖·‖_σ` (Landau: (2.28) at `C̄_s = 1`, `Ū = 0`); the triangle inequality is stated for Schwartz `f`, `g` only (false in general for Landau: `gradient` is `0` at non-differentiable points) | `Y_{Λ,η}` (2.29) |
| `gain`, `gain_le_dissNormSq` | `‖⟨v⟩^{gain/2} g‖² ≲ ‖g‖²_σ` (Landau `gain = γ + 2`, (5.7)–(5.8)) | Lemma 6.1, Thm. 6.3 |
| `dissNormSq_le_H1` | `‖g‖²_σ ≲ ∫ ⟨v⟩^{gain}(g² + \|∇g\|²)` | macro parts in `Y_Λ` ((C.13), (C.32b)) |
| `coercive` | `⟨L_µ g, g⟩ ≤ −C̄_γ ‖P_m g‖²_σ` | Lemma 6.4 → Lemma 6.5 |
| `trilinear` | `\|⟨Γ(f, g), h⟩\| ≲ (‖f‖₂‖g‖_σ + ‖f‖_σ‖g‖₂)‖h‖_σ` | Theorem 8.1 (velocity input) |

There are two further hypotheses besides the structure.

**`TransportAdmissible Q r`** (BCGJVY Lemma 6.1):
- `3 < gain`;
- `(r − 1)(3(γ+3)/gain − 1) ≤ 1`;
- `(r − 1)(γ+3)/2 ≤ 1`;
- `γ ≤ 3`.

The dissipation `ε_s⁻¹‖·‖²_{Y_Λ}` absorbs the cubic velocity growth `⟨V̊⟩³` of `d_M`, `d̃_M`
through the interpolation exponent `θ = 3/gain < 1`. The theorem
`transportAdmissible_of_landauType` (proved) gives this for `gain = γ + 2`, `1 < γ ≤ 2` and
`1 < r < 4/3`.

**`CollisionYEstimates`** (in `MicroLinear.lean`) carries the `Y^k` estimates that part D proves
for Landau:
- `hk_coercive` is BCGJVY Lemma 6.5;
- `nonlinear` is Theorem 8.1, (8.2a)–(8.2b);
- `nonlinear_macro`, `nonlinear_macro'` are Theorem 8.1, (8.4a)–(8.4b) (macroscopic second
  argument; added 2026-11-16, needed for the macro–macro term of (9.54) in Prop. 9.5);
  `nonlinear_macro'` is (8.4b) as printed, `f`, `g` at the lower weight `η_` and `h` at
  `η ∈ [η_, η̄]` (2026-11-17; the first version put `f`, `g` at `η`, a transcription error);
- it also carries the decay exponent `η_` of (8.1).

### Notes on the interface

- **Momentum and energy are conserved only by the symmetrized operator.** For bilinear `Q(f, g)`
  with `f ≠ g`, momentum and energy are not conserved. For Landau,
  `∫ Q(f, g) v = 2 ∫∫ (∇·Φ)(v−w) f(w) g(v)`. The interface therefore states conservation for
  `Q(f, g) + Q(g, f)`. That is all the paper uses.
- **Radial symmetry is an implicit hypothesis of BCGJVY.** The spaces `Xⁿ_η` are completions of
  radial fields (4.6). The bootstrap therefore needs rotation-invariant `F̃_m` and an
  equivariant `Q`. The interface has a `rotation` field, and the bootstrap statements carry
  `IsRotInvariant` and `IsRadialMacro`.

## 3. Statement inventory

Status codes:
- **P**: proved;
- **P\***: proved from `sorry`'d lemmas of this folder (named);
- **S**: `sorry`;
- **D**: definition.

### `CollisionInterface.lean`

| Declaration | Paper | Status |
|---|---|---|
| `CollisionOperator`, `refLin`, `refGamma`, `refPoly`, `refBasis`, `refProjMacro/Micro`, `mu` | (2.16), (2.20)–(2.22) at `µ` | D |
| `integral_mul_collisionInvariant_self` | conservation for `Q(f, f)` | P |
| `refLin_coercive`, `refGamma_trilinear` | Lemma 6.4, Thm. 8.1 input | P |
| `TransportAdmissible` | Lemma 6.1 hypotheses | D |
| `transportAdmissible_of_landauType` | Lemma 6.1, proof | P |

### `SelfSimilar.lean` (files `SelfSimilar/*`)

| Declaration | Paper | Status |
|---|---|---|
| `IsKineticSolution`, `IsSelfSimilarSolution`, `ssLift`, `ssKnudsen` | (1.1), (2.1), (2.2) | D |
| `collision_rescale` | §2.1 (`Q(f,f) = (1−t)^{2c_f+(γ+3)c_v} Q(F,F)`) | P |
| `isSchwartzFn_comp_smul`, `isSchwartzFn_const_mul`, `partials_of_contDiff` | helpers | P |
| `isKineticSolution_of_selfSimilar` | §2.1 (2.2b) ⇒ (1.1) | P |
| `omega_eq`, `ssKnudsen_eq`, `omega_pos_iff` | (2.11a) | P |
| `etaBar`, `cx_mul_etaBar` | (2.31), proof of Lemma 6.6 | D, P |
| `critical_scaling` | (2.32) | P |
| `Background`, `Rs`, `Cs`, `rhoS`, `thetaS`, `Ubar`, `Vring`, `M1`, `M` | (2.13)–(2.17) | D |
| `Rs_pos`, `soundField_pos`, `Cs_pos` | — | P |
| `M1_eq_mu`, `M_eq_mu` | (2.17b) | P |
| `Cs_comparable`, `Cs_deriv_le` | Lemma 3.2 (3.3a) | S |
| `errorM`, `errorRho`, `errorU`, `errorP`, `errorC` | (2.18) | D |
| `errorRho_eq` | (A.3) | S |
| `errorC_eq_zero` | §2.2 (errors supported in `\|X\| ≥ R_s`) | S |
| `errorC_errorU_deriv_le` | (A.4)–(A.5) | S |

### `Decomposition.lean`

| Declaration | Paper | Status |
|---|---|---|
| `basis`, `projMacro`, `projMicro`, `transport`, `freeTransport`, `linColl`, `nonlinColl`, `momentI1/2`, `dM`, `dMtilde`, `FE`, `rhoTilde`, `FM`, `fmCoef` | (2.20)–(2.22c), (3.8), (3.15), (6.3) | D |
| `basis_orthonormal` | (2.20) | S (Gaussian moments) |
| `continuous_basis`, `integrable_basis_mul`, `memLp_basis`, `pairV_sum_basis`, `pairV_FM`, `FE_eq_coords` | (3.12) | P\* (`basis_orthonormal`) |
| `pairV_basis_FM` | (3.13) | P\* |
| `FE_FM`, `FM_FE` | (3.16) | P\* |
| `pairV_transport_micro` | (3.14) | S |
| `isSchwartzFn_comp_add` | helper | P |
| `isSchwartzFn_mu`, `isSchwartzFn_sqrt_mu_mul` | the Gaussian is Schwartz | S |
| `scaledLin_eq` | reduction of Lemma 6.4 to `µ` | P\* (`isSchwartzFn_mu`, `isSchwartzFn_sqrt_mu_mul`) |
| `IsPerturbationSolution`, `isPerturbationSolution_iff` | (2.19), (2.23) | D, S |

### `Spaces.lean` (files `Spaces/*`)

Definitions in `Spaces/Calculus.lean` and `Spaces/Basic.lean`; Lemma 6.1, (C.9)–(C.10), (C.19),
(C.21) and Cor. C.3 in `Spaces/Commutators.lean`; (C.14)–(C.15) in `Spaces/ProjMacro.lean`; (C.16)
in `Spaces/DerivDM.lean`; Lemma C.13 and (A.6) in `Spaces/FMComparable.lean`.

| Declaration | Paper | Status |
|---|---|---|
| `MI`, `miPairs`, `pdX`, `pdV`, `pdXV`, `SpatialWeight`, `Dab`, `Lam`, `sigmaNormSq`, `YNormSq`, `YLamNormSq`, `yCoeff`, `YkNormSq`, `YkLamNormSq`, `YkInner`, `lapIter`, `topPair`, `XnInner`, `XnNorm` | (2.24)–(2.29), (4.4a), (4.6), (5.7) | D |
| `IsPhaseRegular`, `IsRegularFamily`, `IsMacroRegular` | regularity classes | D |
| `IsPhaseRegular.schwartzFn` | Sobolev embedding | S |
| `lam_interp_cubic`, `lam_interp_linear` | Lemma 6.1 (6.1a), (6.1b) | S |
| `deriv_Lam_le`, `deriv_sqrtM1_le` | (C.19), (C.21) | S |
| `Dab_comp` | Corollary C.3 | S |
| `commutator_freeTransport`, `commutator_selfSimilar` | Lemma C.10(2) (C.9), (C.10) | S |
| `commutator_projMacro_Y`, `commutator_projMacro_YLam` | (C.14), (C.15) | S |
| `deriv_dM_le` | (C.16) | S |
| `YNorm_FM_comparable` | Lemma C.13, footnote 20 | S |
| `XnNorm_error_le` | Lemma A.1 (A.6) | S |

### `MicroLinear.lean` (files `MicroLinear/*`)

| Declaration | Paper | Status |
|---|---|---|
| `eps`, `lamEta`, `CollisionOperator.theta`, `Lmic`, `macroForcing`, `errorForcing`, `crossTop` | (2.43), (4.5b), (6.7), (6.8d) | D |
| `CollisionYEstimates` | Lemma 6.5, Theorem 8.1 (part D input) | D |
| `transport_estimate`, `dM_estimate` | Lemma 6.6 (6.12), (6.13) | S |
| `transport_estimate_k` | Corollary 6.7 | S |
| `projMacro_transport_estimate`, `projMacro_dM_estimate` | Lemma 6.8, Cor. 6.9 (6.18)–(6.19) | S |
| `Lmic_estimate`, `Lmic_estimate'` | Theorem 6.3 (6.8a), (6.8b) | S |
| `macro_dM_estimate`, `macro_transport_estimate`, `error_estimate` | Theorem 6.3 (6.8c), (6.8d), (6.8e) | S |

### `CrossTerms.lean` (files `CrossTerms/*`)

| Declaration | Paper | Status |
|---|---|---|
| `microForcing`, `DleL2Sq`, `DleSigmaSq` | (3.11), (2.25) | D |
| `cross_main_terms` | Lemma 7.2 | S |
| `cross_cancellation`, `cross_dM`, `cross_macro_loss`, `cross_micro_loss` | Prop. 7.1 (7.1a)–(7.1d) | S |

### `Bootstrap.lean` (files `Bootstrap/*`)

| Declaration | Paper | Status |
|---|---|---|
| `ell`, `ellR`, `Parameters` | (2.33a), (2.42), (2.43), (9.6), (9.9) | D |
| `omega_lt_one_seventh` | Remark 2.5 (`ω < 0.06`) | P |
| `exists_etaLow` | (9.6) window non-empty | P |
| `Rs_eq_eps_rpow` | (2.43b) | P |
| `IsRotInvariant`, `IsRadialMacro`, `IsMacroFamily`, `errorMacro`, `residual` | (3.11), (2.23b) | D |
| `MacroStability` | Thm. 4.2/(9.8), (4.5c), Prop. 4.10, (9.43a), Lemma 9.8, (9.44a), (3.11); `K` linear, finite rank, smoothing (Prop. 4.6); since 2026-11-16: threshold `R01` (`coercive_Z`, `critical` for `R₀ ≥ R₀₁`), corrected (4.5c) (extra `R_s^{−r+1}⟨X⟩^{η̄−1}` term), Prop. 4.10 at even orders, `A2_solves` with `IsMacroFamilyLoc`, `A2_uniform` (since round 4: all time derivatives `∂_s^j W₂`, for inputs with bounded lower time derivatives), `coercive_low` ((4.18) in `X^{2k}_{η_}`) | D (part B input) |
| `MacroStability.exists_delta_R01`, `Background.integral_Rs_rpow_le`, `IsMacroFamilyLoc.mono_eta` | `R₀ = δ^{−ℓ_r} ≥ R₀₁` for small `δ`; `∫₀^∞ R_s^{−r+1} ≤ r/(r−1)` | P |
| `Background.YCoerciveAt`, `Parameters.NuAdmissible` | `ν ≤ ν_k` (Thm. 6.3, Lemma 6.5, (9.9)) | D |
| `Background.r_lt_three_halves` | `r < 3/2` from the profile field `r_lt` | P |
| `iterDtW`, `iterDtF`, `ZNormSq`, `energyLow`, `energyBar`, `IsSystem`, `IsSystemOn`, `InitialSmall`, `SolutionBounds`, `InputBounds`, `atScale` | `∂_s^j`; (9.7), (9.37), (9.39)/(9.3) (globally / on `[0, T)`; `IsMacroFamilyLoc` for `W₁`), (9.10), (10.77) (all space and time orders since round 4), (2.43a) | D |
| `SolutionBounds.inputBounds` | outputs obey the input bounds | P |
| `fixedPoint_invariant_on` | Prop. 9.5 on `[0, T)` (a priori form; with `hν : P.NuAdmissible Wt E.Cγ`, `hk22 : 22 ≤ 2k + 2`, `hgain : Q.gain ≤ 6`) | P (`Bootstrap/Prop95/Prop95*.lean`) |
| `fixedPoint_invariant` | Prop. 9.5 for global solutions | P |
| `fixedPoint_contraction` | Prop. 9.6 (with `hν`, `hk22`, `hgain`) | P (`Bootstrap/Prop96/Prop96.lean`, difference system `Bootstrap/Diff*.lean`) |
| `exists_fixedPoint_bs` | the fixed point (proof of Thm. 9.2; `hsolve` with `SolutionBounds` in all space and time orders for inputs with `InputBounds`) | P (`Bootstrap/Theorem92/FixedPoint*.lean`) |
| `nonlinear_stability` | Thm. 9.2 (given solvability of (9.39) with `SolutionBounds` for inputs with `InputBounds`, one bound function for the whole ball, i.e. Thm. 10.1 + §10.2–10.3 + continuation; with `hν`, `hk22`, `hgain`) | P |
| `selfSimilar_of_system` | §9.1 ((9.2)–(9.3) ⇒ (2.2)) | P\* (`isPerturbationSolution_iff`, `isRegularFamily_add_FM_bs`, …) |

## 4. Design decisions

- **Stated at the reference Gaussian.** The interface is stated at `µ`, not at the local
  Maxwellians. The local σ-norm is *defined* by the change of variables:
  `‖h‖²_σ = C̄_s^{γ+6} ‖h(Ū + C̄_s ·)‖²_{σ,µ}`. This is exactly BCGJVY (2.28) for Landau, and it
  is how the cutoff paper transfers its Prop. 2.5 (by translation and dilation).
- **Regularity classes.** Solutions of the perturbation equation are not Schwartz in `X`, because
  the profile error decays only polynomially (A.4). So the framework estimates are stated for:
  - `IsPhaseRegular η`: smooth, all `⟨X⟩^{η/2+|α|} ⟨V⟩^m ∂^α_X ∂^β_V g ∈ L²`;
  - `IsRegularFamily η`: the same, locally uniformly in `s`, so the energies are differentiable;
  - `IsMacroRegular η`: the analogue for macro fields.

  Pointwise identities only need Schwartz-in-`V` (`IsSchwartzFn (g X)`).
- **Uniformity in `R₀`.** Constants that the bootstrap needs uniform in `R₀ = δ^{−ℓ_r}` are
  stated as `∃ C, ∀ B', B.Sibling B' → …`. Here `B'` has the same profile and cutoff and any
  `R₀ ≥ 1`.
- **Local definitions owned by other parts.** `Background.Cs` (the modified profile), `XnInner`
  and `XnNorm` (BCGJVY (4.6)) and `SpatialWeight` (`φ₁`, Lemma 4.1) are local definitions here.
  They are to be identified with part B's.
  - `XnInner` with `n = 0` is `(1 + ϖ)` times BCGJVY's `X⁰_η`.
  - The linearized Euler operator `L_{E,s}` is never defined here. It is the field
    `MacroStability.LEs`, pinned down by the moment identity (3.11) (`macro_identity`, derived in
    BCGJVY App. A.2). Part B must supply it.
- **Bootstrap route.** The paper's fixed point (§9.4). `MacroStability` lists what §9.5–9.6 use
  from §4. Props. 9.5 and 9.6 and Thm. 9.2 are stated with it. Solvability of (9.39) (Thm. 10.1
  and the continuation criterion, part D) is an explicit hypothesis of `nonlinear_stability`. (An
  optional Ważewski route, `MacroFiniteCodim`/`kinetic_selection`, unused by the Landau proof, was
  deleted on 2026-11-17; the abstract selection lemma remains in the toolkit as
  `FixedPoint.Brouwer.exists_forall_norm_lt_of_outgoing`.)

## 5. Profile properties used, against `ImplodingProfile`

Properties used by §§2, 6, 7, 9.1–9.4 and App. A.1, C, and whether `ImplodingProfile` has them:

| Property | Where used | Field of `ImplodingProfile` |
|---|---|---|
| `1 < r` | everywhere | `one_lt_r` |
| smoothness, radial form `Ū = Ū(ξ)e_R`, `C̄ = C̄(ξ)` | `Background`, (2.14) | `contDiff_*`, `velField`, `soundField` |
| `Ū(0) = 0`, `\|∇ᵏŪ\| ≲ ⟨X⟩^{−r+1−k}` | Lemma C.2, (C.16), Lemma 6.1 (`\|V\| ≲ C̄_s⟨V̊⟩`) | `U_zero`, `vel_decay` |
| `C̄ ≍ ⟨X⟩^{−r+1}`, `\|∇ᵏC̄\| ≲ ⟨X⟩^{−r+1−k}` | (3.3a), Lemma 6.1, (C.17) | `sound_comparable`, `sound_decay` |
| self-similar equations (2.9)/(3.7) | `E_C = E_U = 0` for `\|X\| < R_s`; Lemma C.9 | `euler_sound`, `euler_vel` |
| refined asymptotics (3.4) | Lemma A.1 (errors in the annulus) | `asymptotics` |
| repulsivity (3.1b), sonic point (3.2) | only through `φ₁` (Lemma 4.1) and part B | `repulsive`, `sonic` (not used directly here) |
| **upper bound on `r`** | Lemma 6.1 (`r < 4/3`), (6.8e) (`r < 3/2`), Remark 2.5 / (9.6) (`ω < 1/7` needs `r < 35/27`); the paper takes `r ∈ (r* − 0.01, r*)`, `r* = 3 − √3` | `r_lt` (added) |

**Field `r_lt : r < 3 − √3`** (added; formerly missing). The SWWZ profiles have
`r_n → (3 − √3)⁻`. Consequences: `ImplodingProfile.r_lt_three_halves`, `r_le_two`,
`Background.r_lt_three_halves`. Framework statements written before the field was added still take
the upper bound as an explicit hypothesis:
- `TransportAdmissible`, via `transportAdmissible_of_landauType` (`r < 4/3`);
- `error_estimate` (`r < 3/2`);
- `omega_lt_one_seventh` (`r < 3 − √3`).

The weight `φ₁` with (4.4a) is not a profile field. It is constructed in part B (Lemma 4.1) and
appears here as `SpatialWeight`.

## 6. Comparison with the cutoff Boltzmann paper

The paper is Jiang–Shao–Wei–Zhang–Zhou, arXiv 2611.02970: `B = |v − v⋆|^γ/(4π)`, `√3 < γ ≤ 2`,
same SWWZ profile.

**The interface `CollisionOperator` is satisfiable** for their operator:
- bilinear; Schwartz-preserving;
- homogeneous of degree `γ` under dilations; translation and rotation invariant;
- `Q(M, M) = 0`; mass conservation; symmetrized conservation;
- `dissNormSq g = ‖ν^{1/2} g‖²`, `ν = ∫|v − v⋆|^γ µ⋆ ≍ ⟨v⟩^γ`, with `gain = γ`; `dissNormSq_le_H1`
  is trivial;
- `coercive`: their Gaussian gap (4.12), transported from the unit Gaussian to temperature 3/5 by
  `dilation`;
- `trilinear`: their (2.47) at `w = √µ`, in exactly the symmetric form chosen here. The cutoff
  paper proves only this symmetric form; the asymmetric form `‖f‖₂‖g‖_σ‖h‖_σ` that BCGJVY's
  Thm. 8.1 rests on is not available there. That is why the interface uses the symmetric one.

**`TransportAdmissible` fails** for cutoff Boltzmann: `gain = γ ≤ 2 < 3`.
- In the `M₁^{1/2}`-normalized framework, `d_M`, `d̃_M` grow like `⟨V̊⟩³` (C.16).
- With dissipation weight `⟨V̊⟩^γ`, `γ ≤ 2`, the interpolation (6.1a) and hence Theorem 6.3 break
  down.
- This is precisely the "cubic velocity difficulty" of the cutoff paper (their Remark 1.4,
  ll. 355–365: `θ_p⟨v⟩³/(ε⁻¹θ^{3+γ}⟨v⟩^γ) → ∞`).

**Further structural differences** in the cutoff paper, beyond the transport condition:
1. It linearizes around the solution's own local Maxwellian `M(ρ_f, u_f, T_f)`, not around the
   profile Maxwellian.
   - `H = f − M` has exactly vanishing moments, so there is no `P_M F̃`.
   - The macro unknown is the nonlinear `z = (V, B, S)`.
2. It normalizes by the non-Gaussian weights `w_{m,ℓ}`: Gaussian core, polynomial tail, adaptive
   radius `m_ε(t, x)`.
   - All collision constants must be uniform in `m`.
   - The linearized operator is not self-adjoint, so coercivity is for `Re⟨L_w g, g⟩` under a
     moment constraint, plus a weighted Gårding inequality (their Lemma 4.2).
3. It works in physical variables (only the Euler block is self-similar), with spatial weights
   built from `d = ((T − t)^{2/r} + |x|²)^{1/2}`.
4. The far field is an exact backward-in-time Euler correction plus a weight `J_x ≍ ⟨x⟩^{M_x}`,
   instead of the modified sound speed `C̄_s`.
5. Its local theory (App. A) is cutoff-specific: gain/loss splitting and weighted-`L^∞` kernel row
   bounds.

**Common ground with BCGJVY:**
- the Euler layer: `L_E`, `X^{2k}_ϖ`, `φ₁`, Thm. 4.2/Props. 4.6–4.7 are quoted from BCGJVY;
- the Type II Knudsen exponent: their `η = α_ss(3 + γ − p)` equals BCGJVY's `ω`;
- a Brouwer/Ważewski-type selection of the unstable modes (their §10.2: barrier
  `Q_sh = (T−t)^{−d*}|a|²_P − k*E` with a strictly outward exit).

A Ważewski route modelled on that selection (`exists_global_of_bootstrap`, `MacroFiniteCodim`)
was formalized here earlier and deleted on 2026-11-17 (unused by the Landau proof); the abstract
selection lemma is `FixedPoint.Brouwer.exists_forall_norm_lt_of_outgoing`
(`Toolkit/FunctionalAnalysis/FixedPoint/Brouwer/Wazewski.lean`).

**What the cutoff paper needs on top of this interface:**
- collision estimates for a family of weights `w_{m,ℓ}`, uniform in `m`;
- `Re`-coercivity under moment constraints;
- velocity-weighted bilinear bounds with `⟨v⟩^s`, `s ≤ 2K + 8`;
- the H-theorem;
- positivity of `Q⁺`.

Generalizing the interface would mean replacing `M₁^{1/2}` by an abstract weight family and stating
`gain_le_dissNormSq`, `coercive` and `trilinear` uniformly over it. The present interface
deliberately follows BCGJVY.

**Non-cutoff Boltzmann** (not available here): the dissipation `|g|_{N^{s,γ}}` has `gain = γ + 2s`.
`TransportAdmissible` then needs `γ + 2s > 3` and `(r−1)(3(γ+3)/(γ+2s) − 1) ≤ 1`. That is
plausible for hard potentials with strong angular singularity (`γ > 1`, `s` close to 1). The
trilinear bound in symmetric form (Gressman–Strain, AMUXY) and `dissNormSq_le_H1` hold.

## 7. Possible errata found in BCGJVY

- **(2.18a) and (A.1a).** Both write `E_M = (∂_s + c̄_x X·∇_X + c̄_x V·∇_V + V·∇_X) M`. The
  equation (2.2b) and the text ("`E_M = (∂_s + T)M`") require `c̄_v V·∇_V`. `errorM` uses `c̄_v`.
- **Corollary 6.7.** It is stated "for `η ≤ 0`". Lemma 6.6 holds for all `η`, and Theorem 6.3 uses
  `η ≤ η̄`. `transport_estimate_k` is stated for `η ≤ η̄`.
- **Conservation.** The paper writes `N(f, g) ⊥ Φᵢ` for general `f, g` (proof of Lemma 6.2). This
  holds only for `f = g`, or after symmetrization. It is harmless where it is used, since it is
  applied to `N(F̃, F̃)`.
- **Radial symmetry.** Rotation invariance of `F̃_m` is needed (radial `Xⁿ_η`) but never stated
  in Theorem 9.2.
- **(9.39b).** After text extraction, the hats are lost, so it is ambiguous whether `F̃_M` is
  built from the input `Ŵ₁` or the output `W₁`. `MacroStability.IsSystem` uses the output `W₁`
  (with the input the micro forcing loses a derivative of `Ŵ₁`); the two agree at the fixed point.
- **(4.5c)** (found in part B). For the modified profile (`C̄_s = R_s^{−r+1}` in the far field) the
  right side needs the extra term `R_s^{−r+1}∫⟨X⟩^{η̄−1}|W|²`; `MacroStability.critical` carries
  it (harmless in Prop. 9.5: `∫₀^∞ R_s^{−r+1} ds < ∞`).

## Files added 2026-11-17 (rounds 14–15)

All are reached from `KineticTheory.Implosion.All` through imports (the folder umbrellas import
the entry points only).

- `Bootstrap/`: Prop 9.5 pieces `Prop95{Aux, Base, Low, Bar}`, `Low{Aux2, Macro, Micro}`,
  `Bar{Aux, Forcing, Macro, Micro, MicroBound, Nonlin}`, `LEsRegular`, `LinBasis`,
  `BasisTransport`, `Regular{FM, Time}`, `ResidualMicro`, `TransportFM`; Prop 9.6:
  `Diff{Aux, System, Core, Nonlin, Lyapunov, Energy}`, `Prop96`; the fixed point:
  `FixedPoint{Iter, Conv, Ext, Reg, Main}`.
- `Spaces/`: `ProjMacroRep`, `ProjMacroRegular` (moved from the Landau folder),
  `MacroPointwise` (local sup bounds by one `X^{2K}_η` norm), `MacroLimit` (Fatou for `XnNorm`,
  regular limits; imports `CrossTerms/FMBounds` for odd orders).
- `MicroLinear/`: `MacroTransport{Gauss, Pt, Top, Main}` ((6.8d)), `PairingSplit`.
- `CrossTerms/`: `TopIBP{Calc, Kernel, Glue, Alpha}`, `TopIBP` (`top_cross_ibp`).
- Generic tools used here (outside this folder): `KineticTheory/Calculus/` (phase-space
  calculus, incl. `SymbolCalculusTimeAll`, `CollisionSmooth*`, `CollisionWeighted*`) and
  `Toolkit/Calculus/{Borel, SmoothGluing, LocalSmoothSeries, JointGluing, JointBorel,
  ForwardInterpolation}`.
