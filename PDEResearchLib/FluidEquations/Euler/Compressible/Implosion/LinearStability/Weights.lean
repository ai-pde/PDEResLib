import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Weights.Profile
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Weights.CutoffErrors
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Weights.Phi1

/-!
# Parameters, the modified profile, and the weight `φ₁` (BCGJVY §2.4, §3.1, Lemma 4.1)

Blueprint for §4 of Bedrossian–Chen–Gualdani–Ji–Vicol–Yang (arXiv 2602.05981, "BCGJVY"). This file
collects the scalar ingredients of the weighted `H^{2k}` stability estimates of §4:

* the exponents `η̄ = −3 + 6(r − 1)` (2.31) and `λ_η = −½(3c̄_v + ½c̄_x(η + 3)) = ¼c̄_x(η̄ − η)`
  (4.5b), (4.19) (`etaBar`, `lamEta`, `lamEta_eq`, `lamEta_pos`);
* the sonic point `ξ*` (3.2) (`sonicPt`);
* the hypotheses on the cutoff `χ` of (2.14) (`IsRadialCutoff`), the radial profile of a radial
  field (`radAt`), and the modified sound speed `C̄_s` of `Linearized.lean` (`modSound`);
* **Lemma 3.2** (properties of `C̄_s`): (3.3a) `modSound_comparable`, `modSound_iteratedFDeriv_le`;
  (3.3b) `modSound_repulsive`; (3.3c) `modSound_outgoing`; (3.3d) `cx_add_U_div_gt`; and the
  integrated repulsivity (3.5a), (3.5b) `repulsive_integrated`, `outgoing_integrated` (proved);
* **Lemma A.1** (cut-off errors, (A.4), (A.5)): `EC_eq_zero_of_lt`, `EU_eq_zero_of_lt`,
  `EC_iteratedFDeriv_le`, `EU_iteratedFDeriv_le`;
* **Lemma 4.1** (the weight `φ₁`): `Phi1Weight` (properties (4.1a), (4.1b), (4.2a)),
  `exists_phi1Weight`, and its consequences (4.4a) (`Phi1Weight.comparable`, ...).

All statements are proved. Higher-order bounds use the pointwise symbol calculus `Symb.SymbAt` of
`Bracket.lean` (Leibniz, Faà di Bruno for `1/C̄_s`). For `E_C`, `E_U` one writes
`1/C̄_s = R_s^{r−1}·(R_s^{r−1}C̄_s)⁻¹` with `R_s^{r−1}C̄_s ≥ c` and works on `{|X| ≥ R_s}`.
**Construction of `φ₁`** (the paper omits it): `φ_b(ξ) = 1 − T(ξ² − (ξ* + 1)²)/2` with `T` Mathlib's
`smoothTransition`, `c₂ = 1`, and `c₃` small. Since `ImplodingProfile` has repulsivity (3.1b) on all
of `[0, ∞)`, the `φ_b` term in (4.2a) only has to have the right sign (by (3.3c)); the decay
`−c̄_x/(1 + c₃⟨ξ⟩)` comes from `φ_f = 1 + c₃⟨ξ⟩` (`exists_coercive`).

## Conventions and corrections

* The paper writes (4.2a) with `ξ + Ū` and `1 + ∂_ξŪ`; the proof of Theorem 4.2 ((4.11a), (4.13))
  shows that `c̄_x ξ + Ū` and `c̄_x + ∂_ξŪ` are meant. We state (4.2a) with `c̄_x`.
* Radial derivatives `∂_ξ` of radial fields are taken along the ray `ξ ↦ ξ e₀` (`radAt`); for the
  profile, `radAt (soundField C) ξ = C ξ` for `ξ ≥ 0`.
-/
