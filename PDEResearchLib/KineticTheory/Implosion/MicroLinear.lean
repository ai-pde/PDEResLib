import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Helpers
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Transport
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.ProjTerms
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Leibniz
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.EnergyAux
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.TransportK
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.ProjTransport
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.TopTerms
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Theorem63
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.MacroForcing
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.ErrorForcing

/-!
# Linear estimates for the micro-perturbation

BCGJVY §6.1, §6.3–6.6 (arXiv 2602.05981), for an abstract collision operator.

The micro-perturbation `F̃_m = P_m F̃` solves (Lemma 6.2, (6.7b))

  `∂_s F̃_m = L_mic F̃_m − P_m[(V·∇_X + 2d_M + d̃_M) F̃_M] + ε_s⁻¹ N(F̃, F̃) − P_m[M₁^{−1/2}E_M]`,
  `L_mic g = ε_s⁻¹ L_M g − (T + d_M − (3/2)c̄_v) g + P_M[(V·∇_X − d̃_M) g]` (6.7a),

with the coefficient of the `P_M`-term corrected (BCGJVY print `P_M[(V·∇_X − 2d_M − d̃_M) g]`;
see `Lmic`).

`CollisionYEstimates` packages the estimates of the operator-specific part that the framework
consumes: the `Y^k` coercivity of `L_M` (BCGJVY Lemma 6.5) and the nonlinear estimates (BCGJVY
Theorem 8.1, (8.2) and, for a macroscopic second argument, (8.4a)–(8.4b)). For Landau these are
proved in part D (§6.2, §8).

The interpolation exponent `θ = 3/gain` replaces BCGJVY's `3/(γ + 2)`: the terms
`‖g‖^{2(γ−1)/(γ+2)}_{Y} ‖g‖^{6/(γ+2)}_{Y_Λ}` of (6.8a), (6.13), (6.19) are
`‖g‖^{2(1−θ)}_{Y} ‖g‖^{2θ}_{Y_Λ}`.

## Main statements

* `transport_estimate`, `dM_estimate`: Lemma 6.6, (6.12)–(6.13);
* `transport_estimate_k`: Corollary 6.7;
* `projMacro_transport_estimate`, `projMacro_dM_estimate`: Lemma 6.8 and Corollary 6.9,
  (6.18)–(6.19);
* `Lmic_estimate`, `Lmic_estimate'`: Theorem 6.3, (6.8a)–(6.8b);
* `macro_dM_estimate`, `macro_transport_estimate`, `error_estimate`: Theorem 6.3, (6.8c)–(6.8e).

## Status

No `sorry` in `MicroLinear/*` (2026-11-17). Lemma 6.2 is not stated in this folder: the former
`micro_equation` (`sorry`, unused; its hypotheses lacked the locally uniform `V`-decay needed to
differentiate the moments `⟨F̃, Φᵢ⟩_V` under the integral sign) was deleted on 2026-11-17. Its
content, Lemma 6.2 exactly, is `rf_projMicro_residual_exact`
(`Landau/Implosion/Construction/Augmented/Reformulation.lean`) for the regular families used in the
construction. The statements are proved from the statements of `Spaces`/`Decomposition`/
`SelfSimilar`; the former helper `sorry`s (since proved) were:

* `Lmic_pairing_split` (linearity of the pairing on the parts of `L_mic`; it needs the joint
  smoothness of `(X, V) ↦ L_M g(X, V)` and finite weighted norms of its derivatives; since
  2026-11-16 the collision interface provides the needed continuity of `Q` on `𝓢 × 𝓢`,
  `CollisionOperator.schwartz_continuous`, so it is derivable in principle);
* `macro_transport_term_le` (6.8d). Note: the statement is (most likely) true but BCGJVY's proof
  is incomplete: for `|α| = k`, `β = 0`, the subtracted cross term leaves
  `⟨V·∇_X D_{α,0}F_M, P_M D_{α,0}g⟩`, with `k + 1` derivatives on `F_M`; bounding it by
  `‖F_M‖_{Y^k}‖D_{α,0}g‖_{Y_Λ}` needs (since `P_M D_{α,0} g` is of lower order, `g` micro)
  integrations by parts in `X` that trade derivatives between `F_M` and `g`.

Proved 2026-11-17 (agent w12C17): `projMacro_dM_term_le` (moments of `g` against the Gaussian
test functions `d̃_M Φᵢ`, `ProjTerms.lean`; no commutator, no micro condition needed),
`transport_term_ge` (`TransportK.lean`: energy identity `EnergyAux.lean`, commutators (C.9)–(C.10),
the Leibniz bound for symbol multipliers `abs_Dab_mul_le_of_sym`, `Leibniz.lean`), and
`projMacro_transport_term_le` (`ProjTransport.lean`); `top_terms_le` (agent W14-C22a, one
integration by parts in `X` plus the micro condition, `TopTerms.lean`).

`deriv_errorForcing_le` (§6.6) is proved from the closed form `errorForcing_eq_ml`
(`P_m[M₁^{−1/2}E_M] = (5/3)C̄_s³M₁^{1/2}[⟪∇C̄_s, V̊⟫(|V̊|² − 3) + ⟪V̊, ∇Ū V̊⟫ − ⅓(∇·Ū)|V̊|²]`,
from `errorM_eq_poly`, `errorC_formula`, `errorU_formula` and the macro moments
`pairV_errorM_basis_ml`) and the symbol calculus (`gsym_errorForcing`) for the derivative bounds
of (C.16)/(C.21). `macro_dM_term_le` (6.8c) is proved from
`P_m[(2d_M + d̃_M)F_M(W)] = Σᵢ cᵢ(W) Ψᵢ` (`projMicro_dd_FM_eq`), the pointwise bound
`|D_{α,β}Ψᵢ| ≲ ⟨X⟩⁻¹C̄_s⟨V̊⟩^N M₁^{1/2}` (`deriv_ddMicro_le`; the macro part of
`(2d_M + d̃_M)Φᵢ` is a combination of the coefficients of `2d_M + d̃_M` with Gaussian moments as
weights, `integral_ddPoly_mu`), the Leibniz rule in `X` for the coefficients
(`FMAux.Dab_mulX_eq`), Lemma C.13 (`FMAux.TL`), (6.1b) and `abs_pairing_le_lam`.

(6.8b) carries the hypothesis `gain ≤ 6` (Landau: `gain = γ + 2 ≤ 5`) under which it follows from
(6.8a) by Young's inequality. `L_mic` carries the corrected coefficient of its `P_M`-term (see
`Lmic`), and (6.19) is stated, two-sided, for the multiplier `d̃_M` that enters it.

The `k = 0` estimates (Lemma 6.6), the summation over `(α, β)` (`sum_terms_le`,
`abs_YkInner_le_of_terms`), the interpolation `‖Λ^θ g‖ ≤ ‖g‖^{1−θ}_Y ‖g‖^θ_{Y_Λ}` and the
finiteness `‖g‖_{Y_{Λ,η}} < ∞` are proved here, as are `transport_ibp` (Euler's scaling identity
`integral_fderiv_apply_self_eq_neg_three_mul_integral` for `X·∇_X`, `V·∇_V` and integration by parts
for `V·∇_X`),
`isPhaseRegular_Dab` (Leibniz rule `pdXV_mulX_pdXV_ml`) and `YNormSq_Dab_FM_lt_top` (`Φᵢ` as a
combination of `D_{0,β}M₁^{1/2}`, `|β| ≤ 2`, `FMAux.basis_repr`, with Corollary C.3 and (C.21)).

## Layout

`MicroLinear/` (this file only imports the pieces): `Helpers` (the `k = 0` norms, interpolation,
iterated integrals, Leibniz rules), `Transport` (§6.1, §6.3, Lemma 6.6), `ProjTerms` (moments
against Gaussian test functions with `Λ^{±θ}` Cauchy–Schwarz; symbols `d_M`, `d̃_M`; (6.16)
helpers), `Leibniz` (Leibniz bound for symbol multipliers), `EnergyAux` (copy of the `Y_η`
energy identity, since `EnergyIdentity.lean` imports this umbrella), `TransportK` (Corollary
6.7), `ProjTransport` ((6.14) helpers), `Theorem63` (§6.4, (6.8a)–(6.8b)), `MacroForcing` (§6.5,
(6.8c)–(6.8d)), `ErrorForcing` (§6.6, (6.8e)).
-/
