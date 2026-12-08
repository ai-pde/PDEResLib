import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.Interface
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.SystemAux
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.LEsRegular
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.Prop95Aux
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.Prop95Base
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaLow.Prop95Low
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.Prop95Bar
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.Prop95
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Theorem92.FixedPoint

/-!
# Nonlinear stability: decomposition, parameters, bootstrap and fixed point

BCGJVY §2.5.1, §9.1–9.2, §9.4 (arXiv 2602.05981), for an abstract collision operator.

## The paper's route (fixed point, §9.4)

`W = W₁ + W₂` (9.2): `W₂ = A₂(W₁)` is given by backward/forward Duhamel formulas for the limiting
Euler operator `L_E` forced by the compact part `K_k W₁` ((9.4), (9.43a)); `(W₁, F̃_m)` solve
(9.3a), (9.3c). With input `Ŵ₁`, (9.39) defines `A_W(Ŵ₁) = W₁`; Propositions 9.5 (the ball of
`Y` (9.36) is invariant, with the energy bounds (9.44)) and 9.6 (contraction) give the fixed point,
Theorem 9.2. The macro input is `MacroStability` (part B: Theorem 4.2/(9.8), (4.5c),
Proposition 4.10, Lemma 9.8, and the identity (3.11) pinning down `L_{E,s}`).

An optional Ważewski route (`MacroFiniteCodim`, `kinetic_selection`; unused by the Landau proof,
which uses the fixed-point route only) was deleted on 2026-11-17; the abstract selection lemma
remains as `FixedPoint.Brouwer.exists_forall_norm_lt_of_outgoing`
(`Toolkit/FunctionalAnalysis/FixedPoint/Brouwer/Wazewski.lean`).

## Main statements

* `omega_lt_one_seventh`, `exists_etaLow`, `Rs_eq_eps_rpow`: parameter algebra (proved);
* `fixedPoint_invariant_on` (Prop. 9.5 on `[0, T)`, proved in `Bootstrap/Prop95/Prop95*.lean`;
  `fixedPoint_invariant`, the global form, is proved from it), `fixedPoint_contraction`
  (Prop. 9.6, proved in `Bootstrap/Prop96/Prop96.lean` from the difference system `Bootstrap/Diff*.lean`;
  the integrated bound (9.70d), a Bochner integral without proved integrability, is replaced by a
  Lyapunov function built from the pointwise (9.66)–(9.68), `DiffLyapunov.lean`),
  `exists_fixedPoint_bs` (the fixed point, proved in `Bootstrap/Theorem92/FixedPoint{Iter, Conv, Ext, Reg,
Main}.lean`), `nonlinear_stability` (Thm. 9.2, proved), `selfSimilar_of_system` ((9.2)–(9.3) ⇒
  (2.2));
  Props. 9.5–9.6 (and their users) take the parameter
  conditions `hν : P.NuAdmissible Wt E.Cγ` (`ν ≤ ν_k`, Theorem 6.3) and `hk22 : 22 ≤ 2k + 2`
  (Theorem 8.1); `r < 3/2` comes from the profile (`Background.r_lt_three_halves`);
* `MacroStability.LEs_add_bs` (additivity of `L_{E,s}`, proved from `LEs_eq_bs` (3.11),
  `residual_FM_add_bs`, `pairV_nonlinSym_bs` (conservation), `FE_errorTerm_bs` (`E_ρ = E_P`)),
  with `isRegularFamily_add_FM_bs` (proved; `integrable_transportPart_FM_basis_aux_bs` in
  `Bootstrap/Setup/TransportFM.lean`);
  `MacroStability.hasDerivAt_ZNormSq_bs` (the `Z`-energy identity, from `EnergyIdentity.lean`).
* Interface corrections of 2026-11-16 (so that `fixedPoint_invariant`, `fixedPoint_contraction`
  become derivable in principle): (8.4a)–(8.4b) are fields of `CollisionYEstimates`;
  `IsSystem` requires `IsMacroFamilyLoc` for `W₁` and `A2_solves` provides it for `W₂`;
  `MacroStability` has the threshold `R01` (coercivity only for `R₀ ≥ R₀₁`), the corrected
  (4.5c) (`critical`, extra term `R_s^{−r+1}⟨X⟩^{η̄−1}`), Prop. 4.10 at even orders only
  (`error`) and the `X^{2k}_{η_}` coercivity (4.18) (`coercive_low`, supplied for Landau by
  `bridge_coercive_low`; this closed the last known gap of Props. 9.5–9.6); proved helpers
  `MacroStability.exists_delta_R01`, `Background.integral_Rs_rpow_le`,
  `IsMacroFamilyLoc.mono_eta`.
* Interface corrections of integration round 4: Props. 9.5–9.6 (and `fixedPoint_normLow_bs`,
  `exists_fixedPoint_bs`, `nonlinear_stability`) take `hgain : Q.gain ≤ 6` ((6.8b) needs
  `θ = 3/gain ≥ 1/2`; Landau `gain = γ + 2 ≤ 4`). `SolutionBounds` bounds all time derivatives
  `∂_s^j` (`iterDtW`, `iterDtF`), and the solvability hypothesis `hsolve` is stated for inputs
  obeying the same bounds (`InputBounds`; time derivatives of order `≥ 2` of the output depend
  on those of the input, so they cannot be uniform over the whole ball); `A2_uniform` bounds all
  `∂_s^j W₂`. With these, `exists_fixedPoint_bs` is proved (2026-11-17; forward interpolation and a
  joint Borel extension to `s < 0` instead of a Seeley extension; see its docstring).
  The classes `IsMacroFamily`, `IsMacroFamilyLoc`, `IsRegularFamily` remain families on all of
  `ℝ` (weakening them to `s ≥ 0` would not remove the need for the time-derivative bounds and
  would require reworking the proved energy identities of `EnergyIdentity.lean`).
-/
