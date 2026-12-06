import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.Prop95
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop96.Prop96
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Theorem92.FixedPointMain

/-!
# Nonlinear stability: Propositions 9.5–9.6 and Theorem 9.2 (BCGJVY §9.4–9.6)

Part of `KineticTheory/Implosion/Bootstrap.lean`. Proposition 9.5 (`fixedPoint_invariant_on`,
proved in `Bootstrap/Prop95/Prop95.lean` modulo its helpers, and `fixedPoint_invariant`),
Proposition 9.6 (`fixedPoint_contraction`), the fixed point (`exists_fixedPoint_bs`), Theorem
9.2 (`nonlinear_stability`) and §9.1 (`selfSimilar_of_system`).
-/

open MeasureTheory Real Set Finset Metric
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- **BCGJVY Proposition 9.5 on finite intervals** (a priori form): for `δ < δ₀`, inputs `Ŵ₁` in
the unit ball of `Y` (9.36) and data satisfying (9.10), every solution of (9.39) on `[0, T)`
(`IsSystemOn`) satisfies (9.44a)–(9.44c) on `[0, T)`, with `δ₀`, `C` independent of `T`. This is
the form proved by the bootstrap of BCGJVY §9.5 (energy identities (9.37) on `[0, T)`, continuity
argument from (9.45)), and the form needed with Theorem 10.1 and the continuation criterion
(10.7) (`augmented_apriori`); the global `fixedPoint_invariant` follows (stated 2026-11-16; before,
only the global form existed).

Parameter conditions (added; the energy argument needs them and `Parameters` does not provide
them): `hν : P.NuAdmissible Wt E.Cγ` (`ν ≤ ν_k`, Theorem 6.3), `hk22 : 22 ≤ 2k + 2` (Theorem 8.1
bounds by the `Y^{max(k,22)}` norm, so at order `2k + 2` the nonlinear estimate closes in the
energy norm). The third condition, `r < 3/2` ((6.8e), (A.6)), now follows from the profile field
`ImplodingProfile.r_lt` (`Background.r_lt_three_halves`).

*Macro input at `R₀ ≥ R₀₁`* (2026-11-16): `MacroStability.coercive_Z`, `critical` hold only for
`H.R01 ≤ B'.R0`; the `δ₀` here is chosen below the threshold of `MacroStability.exists_delta_R01`
so that `B' = B.atScale Q δ hR` (`R₀ = δ^{−ℓ_r}`) qualifies. The corrected `critical` carries the
extra term `R_s^{−r+1}‖W‖²_{X⁰_{η̄}}`; in the `η̄`-energy estimate (9.44c) it enters the Grönwall
inequality as `R_s^{−r+1}·E`, with `∫₀^∞ R_s^{−r+1} ds ≤ r/(r−1)` (`integral_Rs_rpow_le`), so
it only changes the constant.

**Interface corrections (2026-11-16).** The analysis of 2026-11-16 found the statement not
derivable from the interface for two reasons; both are now fixed:
1. *(8.4a)–(8.4b).* The macro–macro nonlinear term `ε_s⁻¹⟨N(F̃_M, F̃_M), F̃_m⟩_{Y^{2k+2}_{η_}}`
   of (9.54) needs BCGJVY (8.4b), whose low-order factor `‖F̃_M‖_{Y^{2k−2}} ≲ ε_s^{2/3−ℓ}` makes it
   `O(ε_s)` after Young; with (8.2) alone (first factor in the full `Y^{2k+2}` norm) the forcing
   is `δ^{2ℓ}ε_s^{−2ℓ} ≫ ε_s` and (9.58a) fails. (8.4a)/(8.4b) are now the fields
   `CollisionYEstimates.nonlinear_macro`, `nonlinear_macro'` (Landau: `nonlinear_macro`,
   `nonlinear_macro'` in `CollisionEnergy.lean`).
2. *Time regularity of `W₁`.* The energy identity `d/ds‖W₁‖²_Z = 2⟨∂_sW₁, W₁⟩_Z`
   (`MacroStability.hasDerivAt_ZNormSq_bs`) needs locally uniform bounds; `IsSystem` now includes
   `IsMacroFamilyLoc (etaBar B'.r) W1` (use `IsMacroFamilyLoc.mono_eta` for `η_`), and
   `MacroStability.A2_solves` gives `IsMacroFamilyLoc` for `W₂ = A₂(Ŵ₁)` (for `E_{k+1,η̄}` of
   `W₁ + W₂`). The micro side is available: `Background.hasDerivAt_YkNormSq` (along
   `IsRegularFamily`).

3. *`X^{2k}_{η_}` coercivity* (closed in integration round 3). The conclusion
   `‖W₁(s)‖_{X^{2k}_{η_}} ≤ Cδ^ℓ ε_s^{2/3}` ((9.44b), and the bootstrap bound (9.45b) that feeds
   `‖F̃_M‖_{Y^{2k−2}} ≲ ε_s^{2/3−ℓ}` in the `(8.4b)` estimate of `I_{N,MM}`) is proved in BCGJVY
   §9.5.2 from (9.61a), i.e. (4.18) in `X^{2k}_{η_}` alone; the combined `Z`-coercivity
   `coercive_Z` does not imply it. It is the field `MacroStability.coercive_low` (supplied for
   Landau by part B's `CompactData.dissip` through `bridge_coercive_low`, proved).
4. *`gain ≤ 6`* (integration round 4). (6.8b) (`Lmic_estimate'`) needs `θ = 3/gain ≥ 1/2`, i.e.
   `Q.gain ≤ 6`; it is now the hypothesis `hgain` (Landau: `gain = γ + 2 ≤ 4`).

Theorem 6.3 is used at the given `P.ν` through `hν` (`Background.Lmic_estimate_at_bs`, proved).

**Proof status (2026-11-17).** Proved (`prop95_on_bs`, `Bootstrap/Prop95/Prop95.lean`: initial bounds,
Grönwall, continuity argument) from four named helpers: the pointwise differential inequalities
`boot_low_deriv_bs` ((9.58a)), `boot_mix_deriv_bs` ((9.61a)), `boot_bar_deriv_bs` ((9.66)–(9.68))
and the right-continuity at `s = 0` of `‖F̃_m(s)‖²_{Y^k}` (`continuousWithinAt_YkNormSq_zero_bs`).
5. *(8.4b) weights, fixed 2026-11-17* (in `boot_bar_deriv_bs`): the `η̄`-energy needs (8.4b)
   with the two macroscopic factors in the `η_` weight, as BCGJVY print it. The field
   `CollisionYEstimates.nonlinear_macro'` had all factors at the same `η` (a transcription error,
   which at `η = η̄` left the non-integrable forcing `δ^{4ℓ}ε_s⁻¹`); it now has `f`, `g` at
   `etaLow`, `h` at `η ∈ [η_, η̄]`, proved for Landau (`T81Macro.lean`). -/
theorem fixedPoint_invariant_on (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ (T : ℝ) W1 Fm, H.IsSystemOn B' δ W1hat W1 Fm T → H.InitialSmall B' δ (W1 0) (Fm 0) →
      ∀ s ∈ Ico 0 T,
        H.X (2 * P.k + 6) P.etaLow (H.A2 W1hat s) ≤ C * (B'.eps Q δ s) ^ (2 / 3 - ell) ∧
        H.X (2 * P.k) P.etaLow (W1 s) ≤ C * δ ^ ell * (B'.eps Q δ s) ^ (2 / 3 : ℝ) ∧
        H.energyLow B' s (W1 s) (Fm s) < (B'.eps Q δ s) ^ (1 - 2 * ell) ∧
        H.energyBar B' s (W1 s + H.A2 W1hat s) (Fm s) < δ ^ (2 * ell) ∧
        ∫ τ in (0 : ℝ)..s, (B'.eps Q δ τ)⁻¹ *
          B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fm τ) ^ 2 ≤ C * δ ^ (2 * ell) :=
  prop95_on_bs hQ E H hEta hν hk22 hgain

/-- **BCGJVY Proposition 9.5** (a priori form, global solutions): for `δ < δ₀`, inputs `Ŵ₁` in
the unit ball of `Y` (9.36) and data satisfying (9.10), every global solution of (9.39) satisfies
(9.44a)–(9.44c). Proved from the finite-interval form `fixedPoint_invariant_on` (apply it on
`[0, s + 1)`, `IsSystem.isSystemOn`); see there for the parameter conditions and the interface
corrections. -/
theorem fixedPoint_invariant (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ W1 Fm, H.IsSystem B' δ W1hat W1 Fm → H.InitialSmall B' δ (W1 0) (Fm 0) →
      ∀ s, 0 ≤ s →
        H.X (2 * P.k + 6) P.etaLow (H.A2 W1hat s) ≤ C * (B'.eps Q δ s) ^ (2 / 3 - ell) ∧
        H.X (2 * P.k) P.etaLow (W1 s) ≤ C * δ ^ ell * (B'.eps Q δ s) ^ (2 / 3 : ℝ) ∧
        H.energyLow B' s (W1 s) (Fm s) < (B'.eps Q δ s) ^ (1 - 2 * ell) ∧
        H.energyBar B' s (W1 s + H.A2 W1hat s) (Fm s) < δ ^ (2 * ell) ∧
        ∫ τ in (0 : ℝ)..s, (B'.eps Q δ τ)⁻¹ *
          B'.YkLamNorm Q Wt τ P.ν (2 * P.k + 2) (etaBar B.r) (Fm τ) ^ 2 ≤ C * δ ^ (2 * ell) := by
  obtain ⟨δ₀, C, hδ₀, h⟩ := fixedPoint_invariant_on hQ E H hEta hν hk22 hgain
  refine ⟨δ₀, C, hδ₀, fun δ hδ hδ0 hR => ?_⟩
  intro B' W1hat hW hball W1 Fm hsys hinit s hs
  exact h δ hδ hδ0 hR W1hat hW hball (s + 1) W1 Fm (hsys.isSystemOn H (s + 1)) hinit s
    ⟨hs, by linarith⟩

/-- **BCGJVY Proposition 9.6** (contraction in `Y`): two inputs in the unit ball of `Y` with the
same data give outputs at `Y`-distance at most half the input distance.

Parameter conditions (added; the energy argument needs them and `Parameters` does not provide
them): `hν : P.NuAdmissible Wt E.Cγ` (`ν ≤ ν_k`, Theorem 6.3), `hk22 : 22 ≤ 2k + 2` (Theorem 8.1
bounds by the `Y^{max(k,22)}` norm, so at order `2k + 2` the nonlinear estimate closes in the
energy norm). The third condition, `r < 3/2` ((6.8e), (A.6)), now follows from the profile field
`ImplodingProfile.r_lt` (`Background.r_lt_three_halves`).

Formerly not derivable for the reasons 1–3 of `fixedPoint_invariant_on` (the difference
equations contain the bilinear macro–macro terms `N(F̃_M^a − F̃_M^b, F̃_M^{a/b})`, needing (8.4b)
with its low-order factor; the `Z`-energy identity for `W₁ᵃ − W₁ᵇ`; and the conclusion, an
`X^{2k}_{η_}` bound on `W₁ᵃ − W₁ᵇ`, needs the `X^{2k}_{η_}` coercivity of `L_{E,s} − K_k`, as in
§9.5.2); all are supplied (`CollisionYEstimates.nonlinear_macro'`, `IsMacroFamilyLoc` in
`IsSystem`, `MacroStability.coercive_low`). `hgain : Q.gain ≤ 6` is needed for (6.8b), as in
`fixedPoint_invariant_on`.

**Interface gap found 2026-11-17 (closed, see below).** The difference `W₂ᵃ − W₂ᵇ = A₂(Ŵᵃ) − A₂(Ŵᵇ)`
forces `W₁ᵃ − W₁ᵇ` (through `(L_{E,s} − L_E)(W₂ᵃ − W₂ᵇ)` and `F_M(W₂ᵃ − W₂ᵇ)` in the micro
equation), and BCGJVY bound it by Lemma 9.8 applied to `Ŵᵃ − Ŵᵇ`, using that `A₂` (9.5) is
*linear*. In `MacroStability`, `A2 : (ℝ → MacroField) → ℝ → MacroField` and
`LE : MacroField → MacroField` are arbitrary maps: `A2_bound`, `A2_solves` do not control
`A₂(Ŵᵃ) − A₂(Ŵᵇ)` by `Ŵᵃ − Ŵᵇ` (a non-Lipschitz perturbation `A₂(W) + g(W)` by a decaying
homogeneous solution of `∂_s g = L_E g` with `|g(W)(0)| ≲ sup e^{(2/3)ωs}‖W‖` keeps all four
`A2_*` fields), and `A₂` may even depend on the inputs at `s < 0` (then for `Ŵᵃ = Ŵᵇ` on
`[0, ∞)`, `M = 0`, the conclusion forces `W₁ᵃ = W₁ᵇ` on `[0, ∞)`, which nothing implies).

**Gap closed 2026-11-17 (user decision)** by the fields `MacroStability.LE_sub` (`L_E` additive
on macro-regular fields) and `MacroStability.A2_sub` (`A₂(Ŵᵃ − Ŵᵇ)(s) = A₂(Ŵᵃ)(s) − A₂(Ŵᵇ)(s)`,
`s ≥ 0`, for macro families whose `X^{2k}_{η_}` norms decay like `e^{−(2/3)ωs}`; the inputs of
this proposition do, by the ball (9.36)), both proved for the bridge package (`bridgeMacro`): the
unstable correction is now the canonical integral `∫₀^∞ e^{−s'L_E} Q K Ŵ(s') ds'`
(`exists_unstable_correction`), not a choice per input. With `A2_sub`, `A₂(Ŵᵃ) − A₂(Ŵᵇ)` is
bounded by `A2_bound` applied to `Ŵᵃ − Ŵᵇ`. Moreover, for the bridge's `A₂`, `A₂(Ŵ)(s)` for
`s ≥ 0` depends only on `Ŵ` on `[0, ∞)` (the unstable correction integrates over `(0, ∞)`, the
Duhamel term over `[0, s]`); this is not an interface field, and it is not needed: with `A2_sub`
the second pathology above disappears: if `Ŵᵃ = Ŵᵇ` on `[0, ∞)`, then
`A₂(Ŵᵃ)(s) − A₂(Ŵᵇ)(s) = A₂(Ŵᵃ − Ŵᵇ)(s)` has `X^{2k+6}_{η_}` norm `0` for `s ≥ 0` (`A2_bound`
with `M = 0`, given `IsMacroFamily η̄ (Ŵᵃ − Ŵᵇ)`).

**Proved** (2026-11-17, W15-C27): `MacroStability.prop96_bs` (`Bootstrap/Prop96/Prop96.lean`), from
the difference system `Bootstrap/Diff*.lean`; the integrated bound (9.70d) is replaced by a Lyapunov
function built from the pointwise (9.66)–(9.68) (`DiffLyapunov.lean`). -/
theorem fixedPoint_contraction (hQ : TransportAdmissible Q B.r)
    (E : B.CollisionYEstimates Q Wt) (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow)
    (hν : P.NuAdmissible Wt E.Cγ) (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ Wa Wb, IsMacroFamily (etaBar B.r) Wa → IsMacroFamily (etaBar B.r) Wb →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wa s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wb s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ W1a Fma W1b Fmb, H.IsSystem B' δ Wa W1a Fma → H.IsSystem B' δ Wb W1b Fmb →
      W1a 0 = W1b 0 → Fma 0 = Fmb 0 → H.InitialSmall B' δ (W1a 0) (Fma 0) →
      ∀ M : ℝ, (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wa s - Wb s) ≤
        M * (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1a s - W1b s) ≤
        M / 2 * (B'.eps Q δ s) ^ (2 / 3 : ℝ) :=
  MacroStability.prop96_bs hQ E H hEta hν hk22 hgain

/-- `x + y ≤ √2 √e` when `x² + y² ≤ e`. -/
theorem add_le_sqrt_two_mul_sqrt_bs {x y e : ℝ} (h : x ^ 2 + y ^ 2 ≤ e) :
    x + y ≤ √2 * √e := by
  rw [← Real.sqrt_mul (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (x - y)]


/-- **(9.11a) for solutions of (9.3) in the ball of `Y`** (the norm form of the energy bound
(9.44b) of Proposition 9.5): `‖W₁‖_{X^{2k+2}_{η_}} + ‖F̃_m‖_{Y^{2k+2}_{η_}} ≲ ε_s^{1/2−ℓ}`.
Proved from `fixedPoint_invariant`: since `ϖ > 0` (`MacroStability.ϖ_pos`), `E_{k+1,η_}`
dominates the squared norms. (Takes the parameter conditions `hν`, `hk22` of
`fixedPoint_invariant`.) -/
theorem fixedPoint_normLow_bs (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1 Fm, IsMacroFamily (etaBar B.r) W1 →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1 s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      H.IsSystem B' δ W1 W1 Fm → H.InitialSmall B' δ (W1 0) (Fm 0) → ∀ s, 0 ≤ s →
        H.X (2 * P.k + 2) P.etaLow (W1 s) + B'.YkNorm Wt s P.ν (2 * P.k + 2) P.etaLow (Fm s) ≤
          C * (B'.eps Q δ s) ^ (1 / 2 - ell) := by
  obtain ⟨δ₀, C, hδ₀, hinv⟩ := fixedPoint_invariant hQ E H hEta hν hk22 hgain
  refine ⟨δ₀, √2, hδ₀, ?_⟩
  intro δ hδ hδ0 hR B' W1 Fm hW1 hball hsys hinit s hs
  have hϖ : 0 ≤ H.ϖ (2 * P.k) P.etaLow ∧ 0 ≤ H.ϖ (2 * P.k + 2) P.etaLow :=
    ⟨(H.ϖ_pos _ _).le, (H.ϖ_pos _ _).le⟩
  obtain ⟨-, -, hEL, -, -⟩ := hinv δ hδ hδ0 hR W1 hW1 hball W1 Fm hsys hinit s hs
  have hε : 0 < B'.eps Q δ s := mul_pos hδ (Real.exp_pos _)
  set I2 := XnInner Wt (2 * P.k + 2) P.etaLow (H.ϖ (2 * P.k + 2) P.etaLow) (W1 s) (W1 s)
  set I0 := XnInner Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W1 s) (W1 s)
  have hI2 : 0 ≤ I2 := XnInner_self_nonneg_bs Wt _ _ hϖ.2 _
  have hI0 : 0 ≤ I0 := XnInner_self_nonneg_bs Wt _ _ hϖ.1 _
  have hX2 : H.X (2 * P.k + 2) P.etaLow (W1 s) ^ 2 = I2 := Real.sq_sqrt hI2
  have hEL' : kappa * (I2 + H.ϖZ * I0) +
      B'.YkNorm Wt s P.ν (2 * P.k + 2) P.etaLow (Fm s) ^ 2 < (B'.eps Q δ s) ^ (1 - 2 * ell) :=
    hEL
  have hZ : 0 ≤ H.ϖZ * I0 := mul_nonneg H.ϖZ_pos.le hI0
  have hk : kappa = 5 / 3 := rfl
  have hsq : √((B'.eps Q δ s) ^ (1 - 2 * ell)) = (B'.eps Q δ s) ^ (1 / 2 - ell) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]; congr 1; ring
  rw [← hsq]
  refine add_le_sqrt_two_mul_sqrt_bs ?_
  rw [hX2]
  nlinarith

/-- **Existence of the fixed point** of `Ŵ₁ ↦ W₁` (BCGJVY proof of Theorem 9.2): given
the solvability of (9.39) for inputs in the ball of `Y` (9.36), the iteration `Ŵ₁ⁿ⁺¹ = W₁(Ŵ₁ⁿ)`
stays in the ball (Proposition 9.5, `fixedPoint_invariant`) and contracts in the weighted norm
`sup_s ε_s^{−2/3}‖·‖_{X^{2k}_{η_}}` (Proposition 9.6, `fixedPoint_contraction`); the limit is a
global solution of (9.3) in the ball. Takes the parameter conditions `hν`, `hk22` of
Propositions 9.5–9.6.

**Solvability hypothesis strengthened (2026-11-16, and in integration round 4).** Formerly not
derivable: `hsolve` and Proposition 9.5 bounded only finitely many norms of the outputs, so the
limit `W∞` of the iterates (which converge in the weighted `X^{2k}_{η_}` norm) need not be smooth
in `(s, X)` nor have finite `Xⁿ_η` norms, i.e. need not be an admissible input. `hsolve` now
provides a bound function `C_b(n, j, T) ≥ 0` chosen *before* the input `Ŵ₁` such that every
input of the ball (9.36) with `MacroStability.InputBounds C_b` has an output with
`MacroStability.SolutionBounds C_b`: `‖∂_s^j W₁‖` in every `Xⁿ_{η̄}` and `‖∂_s^j F̃_m‖` in every
`Yⁿ_{η̄}` on `[0, T]`, for all `j` (BCGJVY §10.2.4–10.2.5, (10.77), Remark 10.3; for Landau
supplied by `fixedPoint_solvable` from `LandauLocalWellPosed`). Bounds on `∂_s^j`, `j ≥ 2`,
cannot be uniform over the whole ball (they involve `∂_s^{j−1}Ŵ₁` through `K_k`, see
`MacroStability.A2_uniform`); since the output's `j`-th derivative depends only on the input's
derivatives of order `< j`, a bound function that the map preserves exists (by recursion on `j`),
and `SolutionBounds.inputBounds` keeps the iterates admissible (start from `Ŵ₁ = 0`, admissible
as `C_b ≥ 0`).

**Proved** (2026-11-17, W15-C28; `exists_fixedPoint_main`, `Bootstrap/Theorem92/FixedPointMain.lean`).
The iterates (`FixedPointIter`) stay in the ball with margin and contract; every mixed derivative
of `Dₙ = Ŵⁿ⁺¹ − Ŵⁿ` decays geometrically on boxes in `s ≥ 0` (forward interpolation between the
contraction and the uniform `InputBounds`, `FixedPointConv`). The limit is not formed by one-sided
limits: each `Dₙ` is glued at `s = 0` to a joint Borel series of its own `s`-jets (same scales for
all `n`; `Toolkit/Calculus/{JointBorel, JointGluing}`), and `W∞ := Σₙ` of these is jointly `C^∞`
on `ℝ × ℝ³` (`Toolkit/Calculus/LocalSmoothSeries`, `FixedPointExt`); on `s ≥ 0` it is the limit
of the iterates with all derivatives. `W∞` is an admissible input (Fatou, `Spaces/MacroLimit`;
`FixedPointReg`); its output agrees with `W∞` on `[0, ∞)` by Proposition 9.6, and by `A2_sub`
the output is itself a fixed point. (The values for `s < 0` are an artifact of the classes on all
of `ℝ`, kept by user decision; the equations of `IsSystem` are only imposed for `s > 0`.) -/
theorem exists_fixedPoint_bs (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) (δ₁ : ℝ) (hδ₁ : 0 < δ₁)
    (hsolve : ∀ δ, 0 < δ → δ < δ₁ → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1in Fmin, H.InitialSmall B' δ W1in Fmin → IsMacroRegular (etaBar B.r) W1in →
      IsRadialMacro W1in →
      IsPhaseRegular (etaBar B.r) Fmin → B'.projMicro 0 Fmin = Fmin → IsRotInvariant Fmin →
      ∃ Cb : ℕ → ℕ → ℝ → ℝ, (∀ n j T, 0 ≤ Cb n j T) ∧
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      H.InputBounds Cb W1hat →
      ∃ W1 Fm, H.IsSystem B' δ W1hat W1 Fm ∧ W1 0 = W1in ∧ Fm 0 = Fmin ∧
        H.SolutionBounds B' Cb W1 Fm) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ δ₁ ∧ ∀ δ, 0 < δ → δ < δ₀ → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1in Fmin, H.InitialSmall B' δ W1in Fmin → IsMacroRegular (etaBar B.r) W1in →
      IsRadialMacro W1in →
      IsPhaseRegular (etaBar B.r) Fmin → B'.projMicro 0 Fmin = Fmin → IsRotInvariant Fmin →
      ∃ W1 Fm, H.IsSystem B' δ W1 W1 Fm ∧ W1 0 = W1in ∧ Fm 0 = Fmin ∧
        ∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1 s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ) :=
  exists_fixedPoint_main hQ E H hEta hν hk22 hgain δ₁ hδ₁ hsolve

/-- **BCGJVY Theorem 9.2** (nonlinear stability), framework form: given the solvability of (9.39)
for inputs in the ball of `Y` (local well-posedness, BCGJVY Theorem 10.1, plus the continuation by
Proposition 9.5), with the uniform higher-order bounds `MacroStability.SolutionBounds` (BCGJVY
§10.2–10.3; required since 2026-11-16, see `exists_fixedPoint_bs`), for every datum satisfying
(9.10) there is a global solution of (9.3) with the bounds (9.11)–(9.13). The `δ₀` of the proof
lies below the threshold `R₀ = δ^{−ℓ_r} ≥ R₀₁` of `MacroStability.exists_delta_R01` (inherited
from Propositions 9.5–9.6, which use `coercive_Z`, `critical` at `R₀ ≥ R₀₁`). The solvability
hypothesis is assumed for `0 < δ < δ₁` with `0 < δ₁`, and
the conclusion holds for `δ < δ₀ ≤ δ₁`, so it cannot be met vacuously. Takes the parameter
conditions `hν : P.NuAdmissible Wt E.Cγ` (`ν ≤ ν_k`), `hk22 : 22 ≤ 2k + 2` and
`hgain : Q.gain ≤ 6` of Propositions 9.5–9.6 (`fixedPoint_invariant`). Since integration round 4
the solvability hypothesis bounds all time derivatives, for inputs obeying the same bounds
(`MacroStability.InputBounds`, see `exists_fixedPoint_bs`). -/
theorem nonlinear_stability (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (H : MacroStability B Q Wt P) (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
    (hk22 : 22 ≤ 2 * P.k + 2) (hgain : Q.gain ≤ 6) (δ₁ : ℝ) (hδ₁ : 0 < δ₁)
    (hsolve : ∀ δ, 0 < δ → δ < δ₁ → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1in Fmin, H.InitialSmall B' δ W1in Fmin → IsMacroRegular (etaBar B.r) W1in →
      IsRadialMacro W1in →
      IsPhaseRegular (etaBar B.r) Fmin → B'.projMicro 0 Fmin = Fmin → IsRotInvariant Fmin →
      ∃ Cb : ℕ → ℕ → ℝ → ℝ, (∀ n j T, 0 ≤ Cb n j T) ∧
      ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      H.InputBounds Cb W1hat →
      ∃ W1 Fm, H.IsSystem B' δ W1hat W1 Fm ∧ W1 0 = W1in ∧ Fm 0 = Fmin ∧
        H.SolutionBounds B' Cb W1 Fm) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ δ₀ ≤ δ₁ ∧ ∀ δ, 0 < δ → δ < δ₀ → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ W1in Fmin, H.InitialSmall B' δ W1in Fmin → IsMacroRegular (etaBar B.r) W1in →
      IsRadialMacro W1in →
      IsPhaseRegular (etaBar B.r) Fmin → B'.projMicro 0 Fmin = Fmin → IsRotInvariant Fmin →
      ∃ W1 Fm, H.IsSystem B' δ W1 W1 Fm ∧ W1 0 = W1in ∧ Fm 0 = Fmin ∧
        ∀ s, 0 ≤ s →
          H.X (2 * P.k + 2) P.etaLow (W1 s) + B'.YkNorm Wt s P.ν (2 * P.k + 2) P.etaLow (Fm s) ≤
            C * (B'.eps Q δ s) ^ (1 / 2 - ell) ∧
          H.X (2 * P.k) P.etaLow (W1 s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ) ∧
          H.X (2 * P.k + 6) P.etaLow (H.A2 W1 s) ≤ C * (B'.eps Q δ s) ^ (2 / 3 - ell) ∧
          H.X (2 * P.k + 2) (etaBar B.r) (W1 s + H.A2 W1 s) +
            B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s) ≤ C * δ ^ ell := by
  obtain ⟨δa, hδa, hδa1, hfix⟩ :=
    exists_fixedPoint_bs hQ E H hEta hν hk22 hgain δ₁ hδ₁ hsolve
  obtain ⟨δb, Cb, hδb, hinv⟩ := fixedPoint_invariant hQ E H hEta hν hk22 hgain
  obtain ⟨δc, Cc, hδc, hnorm⟩ := fixedPoint_normLow_bs hQ E H hEta hν hk22 hgain
  refine ⟨min δa (min δb δc), max (max Cb Cc) √2, lt_min hδa (lt_min hδb hδc),
    (min_le_left _ _).trans hδa1, ?_⟩
  intro δ hδ hδ0 hR B' W1in Fmin hsmall hreg hrad hFreg hmic hrot
  have hδa' : δ < δa := lt_of_lt_of_le hδ0 (min_le_left _ _)
  have hδb' : δ < δb := lt_of_lt_of_le hδ0 ((min_le_right _ _).trans (min_le_left _ _))
  have hδc' : δ < δc := lt_of_lt_of_le hδ0 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨W1, Fm, hsys, h0, hF0, hball⟩ :=
    hfix δ hδ hδa' hR W1in Fmin hsmall hreg hrad hFreg hmic hrot
  have hW1 : IsMacroFamily (etaBar B.r) W1 := hsys.1
  have hinit : H.InitialSmall B' δ (W1 0) (Fm 0) := by rw [h0, hF0]; exact hsmall
  refine ⟨W1, Fm, hsys, h0, hF0, fun s hs => ?_⟩
  obtain ⟨hA2b, -, -, hEB, -⟩ := hinv δ hδ hδb' hR W1 hW1 hball W1 Fm hsys hinit s hs
  have hN := hnorm δ hδ hδc' hR W1 Fm hW1 hball hsys hinit s hs
  have hε : 0 < B'.eps Q δ s := mul_pos hδ (Real.exp_pos _)
  have hCb : Cb ≤ max (max Cb Cc) √2 := (le_max_left _ _).trans (le_max_left _ _)
  have hCc : Cc ≤ max (max Cb Cc) √2 := (le_max_right _ _).trans (le_max_left _ _)
  have hC2 : √2 ≤ max (max Cb Cc) √2 := le_max_right _ _
  refine ⟨hN.trans (mul_le_mul_of_nonneg_right hCc (Real.rpow_nonneg hε.le _)), hball s hs,
    hA2b.trans (mul_le_mul_of_nonneg_right hCb (Real.rpow_nonneg hε.le _)), ?_⟩
  have hEB' : kappa * H.X (2 * P.k + 2) (etaBar B.r) (W1 s + H.A2 W1 s) ^ 2 +
      B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s) ^ 2 < δ ^ (2 * ell) := hEB
  have hk : kappa = 5 / 3 := rfl
  have hsq : √(δ ^ (2 * ell)) = δ ^ ell := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]; congr 1; ring
  have h1 : H.X (2 * P.k + 2) (etaBar B.r) (W1 s + H.A2 W1 s) +
      B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) (Fm s) ≤ √2 * δ ^ ell := by
    rw [← hsq]
    refine add_le_sqrt_two_mul_sqrt_bs ?_
    nlinarith [sq_nonneg (H.X (2 * P.k + 2) (etaBar B.r) (W1 s + H.A2 W1 s))]
  exact h1.trans (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hδ.le _))

/-- **(9.2)–(9.3) give a solution of (2.2)** (BCGJVY §9.1): if `(W₁, W₂ = A₂(W₁), F̃_m)` solve
(9.3), then `F = M + M₁^{1/2}(F̃_m + F_M(W₁ + W₂))` solves the self-similar equation (2.2b). -/
theorem selfSimilar_of_system (H : MacroStability B Q Wt P) {B' : Background} (hB : B.Sibling B')
    {ε₀ : ℝ} {W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hsys : H.IsSystem B' ε₀ W1 W1 Fm) :
    IsSelfSimilarSolution Q 0 B'.cx B'.cv ε₀ (fun s X V => B'.M s X V +
      √(B'.M1 s X V) * (Fm s X V + B'.FM s (W1 s + H.A2 W1 s) X V)) := by
  obtain ⟨hW1, hFm, hmic, hdyn, -⟩ := hsys
  have hr : etaBar B'.r = etaBar B.r := by
    show etaBar B'.P.r = etaBar B.P.r
    rw [hB.1]
  rw [hr] at hW1 hFm
  obtain ⟨hA2, -, hA2d⟩ := H.A2_solves W1 hW1
  have hWc : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => (fun τ => W1 τ + H.A2 W1 τ) p.1 p.2) :=
    hW1.1.add hA2.1
  have hFS : ∀ τ Y, IsSchwartzFn (Fm τ Y) := fun τ Y => (hFm.isPhaseRegular τ).schwartzFn Y
  have hreg : ∀ s, 0 ≤ s → ∀ X,
      IsSchwartzFn ((fun τ Y U => Fm τ Y U + B'.FM τ (W1 τ + H.A2 W1 τ) Y U) s X) := by
    intro s _ X
    obtain ⟨φ, hφ⟩ := hFS s X
    obtain ⟨ψ, hψ⟩ := B'.isSchwartzFn_FM_rm s (W1 s + H.A2 W1 s) X
    exact ⟨φ + ψ, by funext U; simp [hφ, hψ]⟩
  have hsm : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 =>
      (fun τ Y U => Fm τ Y U + B'.FM τ (W1 τ + H.A2 W1 τ) Y U) p.1 p.2.1 p.2.2) :=
    hFm.1.add (B'.contDiff_FM_rm (W := fun τ => W1 τ + H.A2 W1 τ) hWc)
  refine (B'.isPerturbationSolution_iff Q ε₀ _ hreg hsm).2 ⟨hreg, hsm, fun s hs X V => ?_⟩
  suffices hR : B'.residual Q ε₀
      (fun τ Y U => Fm τ Y U + B'.FM τ (W1 τ + H.A2 W1 τ) Y U) s X V = 0 by
    simp only [Background.residual, Background.eps] at hR; linarith
  -- the micro/macro decomposition of `F̃(τ)`, `τ ≥ 0`
  have hmicτ : ∀ τ, 0 ≤ τ → B'.projMicro τ
      (fun Y U => Fm τ Y U + B'.FM τ (W1 τ + H.A2 W1 τ) Y U) = Fm τ := fun τ hτ =>
    B'.projMicro_add_FM_bs (hFS τ) (hmic τ hτ).1 _
  have hmacτ : ∀ τ, 0 ≤ τ → B'.projMacro τ
      (fun Y U => Fm τ Y U + B'.FM τ (W1 τ + H.A2 W1 τ) Y U) = B'.FM τ (W1 τ + H.A2 W1 τ) :=
    fun τ hτ =>
    B'.projMacro_add_FM_bs (hFS τ) (hmic τ hτ).1 _
  have hnear : ∀ᶠ τ in nhds s, 0 ≤ τ := (lt_mem_nhds hs).mono fun τ h => h.le
  -- the time derivatives
  obtain ⟨hdW1, hdFm⟩ := hdyn s hs
  set v : Vel 3 × ℝ × ℝ := (H.LEs B' s (W1 s) X - H.K (W1 s) X +
      (H.LEs B' s (H.A2 W1 s) X - H.LE (H.A2 W1 s) X) + B'.microForcing s (Fm s) X -
        B'.errorMacro s X) + (H.LE (H.A2 W1 s) X + H.K (W1 s) X) with hv
  have hdW : HasDerivAt (fun τ => (fun τ => W1 τ + H.A2 W1 τ) τ X) v s :=
    (hdW1 X).add (hA2d s hs X)
  -- Step 1: the micro part of the residual is macroscopic
  obtain ⟨c, hc⟩ := B'.projMicro_residual_bs Q (ε₀ := ε₀) (W := fun τ => W1 τ + H.A2 W1 τ)
    hFm hWc hs X
  have hPm : ∀ U, B'.projMicro s (B'.residual Q ε₀
      (fun τ Y U => Fm τ Y U + B'.FM τ (W1 τ + H.A2 W1 τ) Y U) s) X U =
        ∑ i, c i * B'.basis i s X U := by
    intro U
    have hd : deriv (fun τ => B'.projMicro τ
        (fun Y U => Fm τ Y U + B'.FM τ (W1 τ + H.A2 W1 τ) Y U) X U) s =
        deriv (fun τ => Fm τ X U) s :=
      Filter.EventuallyEq.deriv_eq (hnear.mono fun τ hτ => by
        show B'.projMicro τ _ X U = Fm τ X U
        rw [hmicτ τ hτ])
    have h := hc U
    rw [hd, (hdFm X U).deriv, hmicτ s hs.le, hmacτ s hs.le] at h
    rw [h]
    ring
  obtain ⟨d, hd⟩ := B'.exists_eq_sum_of_projMicro_bs hPm
  -- Step 2: compare with the family `G(τ) = F̃_m(τ) + F_M(W(s))` (frozen macro field)
  have hGc : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 =>
      Fm p.1 p.2.1 p.2.2 + B'.FM p.1 (W1 s + H.A2 W1 s) p.2.1 p.2.2) :=
    hFm.1.add (B'.contDiff_FM_rm (W := fun _ => W1 s + H.A2 W1 s)
      (hWc.comp (contDiff_const.prodMk contDiff_snd)))
  have hRG : ∀ U, B'.residual Q ε₀
      (fun τ Y U => Fm τ Y U + B'.FM τ (W1 τ + H.A2 W1 τ) Y U) s X U =
      B'.residual Q ε₀ (fun τ Y U => Fm τ Y U + B'.FM τ (W1 s + H.A2 W1 s) Y U) s X U +
        ∑ i, Background.fmCoef v i * B'.basis i s X U := by
    intro U
    have hGd : DifferentiableAt ℝ
        (fun τ => Fm τ X U + B'.FM τ (W1 s + H.A2 W1 s) X U) s := by
      have hd := (hGc.differentiable (by simp) (s, X, U)).hasFDerivAt
      have hl : HasDerivAt (fun τ : ℝ => (τ, X, U)) ((1 : ℝ), (0 : Vel 3 × Vel 3)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const _ _)
      exact (hd.comp_hasDerivAt s hl).differentiableAt
    have hF : HasDerivAt (fun τ => Fm τ X U + B'.FM τ (W1 τ + H.A2 W1 τ) X U)
        (deriv (fun τ => Fm τ X U + B'.FM τ (W1 s + H.A2 W1 s) X U) s +
          ∑ i, Background.fmCoef v i * B'.basis i s X U) s := by
      have h := hGd.hasDerivAt.add (B'.hasDerivAt_FM_sub_bs hdW U)
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
      simp only [Pi.add_apply]
      ring
    simp only [Background.residual]
    rw [hF.deriv]
    ring
  -- Step 3: the moment identity (3.11) for the frozen family
  have hFMadd : ∀ (τ : ℝ) (a b : MacroField) (Y U : Vel 3),
      B'.FM τ (a + b) Y U = B'.FM τ a Y U + B'.FM τ b Y U := by
    intro τ a b Y U; simp only [Background.FM, Pi.add_apply, Prod.fst_add, Prod.snd_add,
      PiLp.add_apply]; ring
  have hGreg : IsRegularFamily (etaBar B.r)
      (fun τ Y U => Fm τ Y U + B'.FM τ (W1 s + H.A2 W1 s) Y U) := by
    have h := B'.isRegularFamily_add_FM_bs (B'.isRegularFamily_add_FM_bs hFm (hW1.2.1 s).1)
      (hA2.2.1 s).1
    convert h using 3 with τ Y
    funext U
    rw [hFMadd]; ring
  have hmi := H.macro_identity B' hB ε₀ _ hGreg s hs X
  have hFEG : ∀ τ, 0 ≤ τ → B'.FE τ (fun Y U => Fm τ Y U + B'.FM τ (W1 s + H.A2 W1 s) Y U) =
      W1 s + H.A2 W1 s := by
    intro τ hτ
    rw [B'.FE_add_bs τ (hFS τ) (B'.isSchwartzFn_FM_rm τ _),
      B'.FE_eq_zero_of_micro_bs τ (hFS τ) (hmic τ hτ).1, Background.FE_FM, zero_add]
  have hd0 : deriv (fun τ => B'.FE τ
      (fun Y U => Fm τ Y U + B'.FM τ (W1 s + H.A2 W1 s) Y U) X) s = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (W1 s + H.A2 W1 s) X)
      (hnear.mono fun τ hτ => by simp only [hFEG τ hτ])]
    exact deriv_const _ _
  rw [hd0, hFEG s hs.le, B'.projMicro_add_FM_bs (hFS s) (hmic s hs.le).1,
    H.LEs_add_bs hB hs (hW1.2.1 s).1 (hA2.2.1 s).1] at hmi
  -- Step 4: conclude with the moments
  have hFEG' : B'.FE s (B'.residual Q ε₀
      (fun τ Y U => Fm τ Y U + B'.FM τ (W1 s + H.A2 W1 s) Y U) s) X =
      Background.feOf (d - Background.fmCoef v) := by
    refine B'.FE_eq_feOf_bs fun U => ?_
    have h1 := hRG U
    rw [hd U] at h1
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hFEF : Background.feOf d = 0 := by
    have h2 := Background.feOf_sub d (Background.fmCoef v)
    rw [← hFEG', ← hmi, Background.feOf_fmCoef_bs, hv] at h2
    rw [sub_eq_iff_eq_add.mp h2.symm, Pi.add_apply]
    abel
  rw [hd V, Background.eq_zero_of_feOf_eq_zero hFEF]
  simp

end KineticTheory.Implosion

end
