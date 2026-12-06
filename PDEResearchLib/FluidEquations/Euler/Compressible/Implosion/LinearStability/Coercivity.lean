import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Coercivity.WeightedL2
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Coercivity.InterpB
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Coercivity.PrincipalPart
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Coercivity.Theorem42

/-!
# Weighted `H^{2k}` coercivity (BCGJVY §4.1, Theorem 4.2)

**Theorem 4.2.** There is `k₀ ≥ 6` such that for `η ∈ [−6, η̄)` and `k ≥ k₀` there are `R_η > 0`
(independent of `k`), `C̄_{k,η}` and `ϖ_{k,η} > 0` with

  `⟨L_{E,s}W, W⟩_{X^{2k}_η} ≤ −λ_η ‖W‖²_{X^{2k}_η} + C̄_{k,η} ∫_{|X| ≤ R_η} |W|²`   (4.5a)

for all radially symmetric `W` and all `s ≥ 0`, `R₀ ≥ R₀₁`; and for `η = η̄`,
`⟨L_{E,s}W, W⟩_{X^{2k}_{η̄}} ≤ C̄ ∫ ⟨X⟩^{η̄−r}|W|²` (4.5c).

The proof (paper) has three steps, stated separately here:

* (4.15) **top order** (`coercivity_top`):
  `∫ Δᵏ(L_{E,s}W)·ΔᵏW φ₁^{4k}⟨X⟩^η ≤ −2λ_η ∫ |ΔᵏW|²φ₁^{4k}⟨X⟩^η
  + C_{k,η} ∫ |W|²⟨X⟩^{η−r}` — from the transport/stretching structure (4.7), the radial Leibniz
  rule (Lemma B.1), the interpolation (Lemmas B.2, B.3) and the weight condition (4.2a);
* (4.16) **weighted `L²`** (`coercivity_l2`): `⟨L_{E,s}W, W⟩_{X^0_η} ≤ ∫ (3c̄_v + ½c̄_x(η + 3) +
  C e(X)) |W|²_w ⟨X⟩^η`;
* (4.17) **localized `L²`** (`coercivity_l2_local`): `⟨L_{E,s}W, W⟩_{X^0_η} ≤ −(3/2)λ_η ‖W‖²_{X^0_η}
  + C̄_η ∫_{|X| ≤ R_η} |W|²`;

and the choice of `ϖ_{k,η}`.

## Status

* **Proved** (no `sorry` in the dependency cone): (4.16) for `L_E` (`coercivity_l2_LE`) and for
  `L_{E,s}` (`coercivity_l2`), (4.17) (`coercivity_l2_local`), `LEs_eq_LE`, and (4.5a) for `L_E`
  from (4.5a) for `L_{E,s}` (`coercivity_LE`). The integration by parts is K5's energy identity
  (`L2Energy.lean`); the coefficient bounds are Lemma 3.2 / Lemma A.1 at order `≤ 1`
  (`ModifiedProfile.lean`).
* **Proved from (4.15)**: (4.5a) `coercivity` (via `coercivity_strong`: rate `5λ_η/4` for all
  `ϖ ≥ ϖ₁`, localized constant `ϖC_η`, used for Proposition 4.6) and (4.5c) `coercivity_critical`.
* **(4.15) `coercivity_top`**: proved. (4.8) `topRem_le` is **proved** (no `sorry`): the
  Cartesian Leibniz rule for `Δᵏ` (`LaplacianLeibniz.lean`: Taylor splitting of the coefficient,
  `norm_lapIter_opE_sub_le`), the all-order coefficient bounds (`Acoef_iteratedFDeriv_le`,
  `Zcoef_iteratedFDeriv_le`), and the radial cancellation of the top-order commutator
  (`norm_commErr_le`, from the radial structure `RadStr` preserved by `Δ`, with the decay
  `exists_U_aniso_le`, `exists_Cs_grad_le` of `(∂_ξŪ − Ū/ξ)/ξ` and `∇C̄_s/ξ`). Also proved:
  `top_principal_le`
  ((4.9)–(4.13) with (4.2a): the energy identity with the weight `φ₁^{4k}⟨X⟩^η` from
  `WeightedEnergy.lean` and the pointwise bound `principal_density_le`), `interp_B2`,
  `interp_B3` (Lemmas B.2, B.3, by weighted integration by parts: `interp_step`, `lap_chain`),
  the absorption (4.14) (`remainder_absorb`) and the choice of `k₀`.

## Correction (found while formalizing)

In (4.11a) the paper bounds `C̄_s |∇⟨X⟩^η|/⟨X⟩^η ≲ ⟨ξ⟩^{−r}`, using `C̄_s ≲ ⟨X⟩^{−r+1}`. For the
*modified* profile this is false in the far field: `C̄_s = R_s^{−r+1}` for `|X| ≥ 2R_s` (Lemma 3.2,
(3.3a)), so the term is `≍ R_s^{−r+1}⟨X⟩^{−1}`, which is not `O(⟨X⟩^{−r})` uniformly. Consequently
(4.16) holds with the error `e(X) = ⟨X⟩^{−r} + R_s^{−r+1}⟨X⟩^{−1}` (for `L_E`, `e = ⟨X⟩^{−r}`), and
(4.5c) holds with right side `C̄ ∫ (⟨X⟩^{η̄−r} + R_s^{−r+1}⟨X⟩^{η̄−1})|W|²` (we state this
corrected form). (4.5a) and (4.17) are unaffected (the extra term is `≤ ⟨X⟩^{−1}` since `R_s ≥ 1`;
at top order it is absorbed by `−2kμ₁⟨ξ⟩^{−1}` for `k ≥ k₀`, at order `0` by `|X| ≥ R_η`).

We also assume `r ≤ 2` (BCGJVY use `r < 2`, from (2.10); the profile has `r ∈ (1.25, 1.3)`), so that
`⟨X⟩^{−2} ≤ ⟨X⟩^{−r}`.

## Layout

`Coercivity/` (this file only imports the pieces): `WeightedL2` ((4.16), (4.17)), `InterpB`
(Lemmas B.2, B.3), `PrincipalPart` ((4.9)–(4.13), (4.8)), `Theorem42` ((4.14), (4.15),
Theorem 4.2).
-/
