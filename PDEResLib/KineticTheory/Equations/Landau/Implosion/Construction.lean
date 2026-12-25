import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.Background
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.DerivAux
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.Norms
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.Augmented.Reformulation
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.Solution
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.SmoothAway
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.Theorem11

/-!
# Construction of the blowup solution (BCGJVY §9.3, §9.5–9.6)

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981.

## Contents

* `stdCutoff`, `stdBackground` (proved): the far-field cutoff `χ(X) = ψ((4 − |X|²)/3)` (`ψ` the
  smooth transition), `1_{B₁} ≤ χ ≤ 1_{B₂}`, and the background of BCGJVY §2.2 with `R₀ = 1`
  (the scale `R₀ = δ^{−ℓ_r}` is set by `Background.atScale`).
* `FmRaw`, `FmPos` (§9.3, (9.15)): the positive micro-perturbation, `FmPos = P_m[⟨X⟩^{−l}
  C̄_s^{−3/2} µ(V̊)^{1/4}]` at `s = 0`; `FmPos_regular`, `FmPos_micro`, `FmPos_rot`,
  `FmPos_normSq_le` ((9.18)) (proved from the derivative bound `FmPos_pdXV_le`, proved
  2026-11-16 by rescaling at `(⟨X⟩⟨V̊⟩^{−2}, C̄_0⟨V̊⟩^{−1})`; since 2026-11-18 via the symbol
  calculus `GaussSym` for the weight `bracketWt` (`φ₁ = ⟨X⟩`), see `DerivAux`);
  `projMicro_smul`, `IsPhaseRegular.const_smul`, `YkNormSq_smul`, `YkNormSq_mono_eta`,
  `XnNorm_zero` (proved).
* `initialSmall_construction` ((9.19)–(9.10); proved from `FmPos_normSq_le`),
  `isMacroRegular_zero`, `isRadialMacro_zero` (proved).
* Auxiliary (proved): `macro_pointwise_le` (`‖W(X)‖ ≲ ⟨X⟩^{−(η+3)/2}‖W‖_{X^k_η}`, even `k ≥ 4`,
  through `F_M` and `lwp_slice_L2_le`), `isMacroRegular_add_bs`, `isPhaseRegular_add`,
  `YkNormSq_add_le`, `YkNormSq_mono_k`, `eps_rpow_tendsto`, and `isPhaseRegular_FM` (`F_M(W)`
  is phase-regular; a time slice of the family version `isRegularFamily_FM_rf`). (The
  former `k = 0` helper `macro_pointwise_le_two`, `X²_η ⊂ L∞`, was deleted on 2026-11-16 when
  `constructed_W_decay` received `hk : kL ≤ Par.k`.) The pointwise Sobolev embedding in phase space
  `phase_pointwise_le` is in `LocalExistence.lean` (proved).
* `fixedPoint_solvable` (the solvability of (9.39), with the uniform higher-order bounds
  `SolutionBounds` of the strengthened framework hypothesis `hsolve`): proved from the hypothesis
  `LandauLocalWellPosed` (Theorem 10.1, assumed; strengthened 2026-11-16 by persistence of
  regularity and uniform bounds, Remark 10.3, §10.2–10.4) via `augmented_global`,
  `augmented_apriori` (data and a priori bound, (9.40) + Proposition 9.5; proved 2026-11-16 from
  `augmented_data`, `ykL_le_energyBar` (proved), the framework's `fixedPoint_invariant_on` and the
  isolated `sorry` helper `isSystemOn_of_augmented`, the reformulation §10.1 on finite
  intervals) and the isolated `sorry` helper `system_of_augmented` (the global reformulation with
  `SolutionBounds` in all space and time orders, for inputs with `InputBounds`; derivable in
  principle since integration round 4, when the uniform clause of `LWPHolds` was made uniform
  over bounded data and extended to all time derivatives).
* `MacroInitialSupport` (part B input, (9.4d)); `A2_initial_sup` (proved; the support property
  is in fact not needed), `initial_half_lower`, `constructed_pos` ((9.20)–(9.22) and
  Proposition 10.2) (proved from `gaussian_lower_bound`, `constructed_augmented` (proved from
  `isPhaseRegular_FM`) and `constructed_ykL_le` (proved)).
* `landauSolution_of_constructed` (proved from the framework's `selfSimilar_of_system`,
  `isKineticSolution_of_selfSimilar` and `constructed_pos`): the lift is a positive smooth
  Landau solution.
* `initial_data_properties`, `regularity_properties`, `hydrodynamic_limit`,
  `implosion_fields` (Steps 1–3 of the proof of Theorem 1.1) (proved from the pointwise
  helpers `constructed_Fm_decay`, `constructed_W_decay`, `constructed_bounded` (proved from
  `phase_pointwise_le`, `macro_pointwise_le`; `constructed_Fm_decay`, `constructed_bounded`,
  `constructed_smooth_away` and `solF_tendsto` take `hk : kL ≤ Par.k` since 2026-11-16, so the
  former `sorry` helpers `constructed_*_low_k` are deleted), and `constructed_smooth_away`
  (sorry)).
* **`landau_implosion_of_framework`** (proved from the above and the framework's
  `nonlinear_stability`): Theorem 1.1, with one corrected conjunct (see below).

## Deviations from the paper

1. **`F_{m,pos}` decays like `µ(V̊)^{1/4}` instead of `⟨V̊⟩^{−2}`.** The framework's class
   `IsPhaseRegular` demands all velocity moments (`⟨V⟩^m ∂g ∈ L²`), which BCGJVY's
   `⟨V̊⟩^{−2}` (9.15a) violates (it is not even in `Y_{Λ}`: `Λ ∼ ⟨V̊⟩^{γ+2}`, `γ + 2 − 4 > −3`). The
   positivity argument (9.22) only needs `M₁^{1/2}F_{m,pos}` to dominate `⟨V̊⟩²M` for large `V̊`,
   which `µ^{3/4}` does. The initial datum still has Gaussian decay `µ(V̊)^{3/4}`.
2. **No `H`, `ω` in the initial data.** BCGJVY's family (9.19a) is `F̃_m = δ₁(F_{m,pos} + P_m H)`,
   `W₁ = δ₁δ^ℓ ω`; for existence one takes `H = 0`, `ω = 0` and `δ₁ = δ^{2/3}`.
3. **Energy at infinity (possible erratum in Theorem 1.1).** Theorem 1.1 claims that the initial
   energy density `e_in(x)` decays to `0` as `|x| → ∞`. In the construction `f_in ≥ M/2` (9.20) and
   `C̄_0 = R₀^{−(r−1)}` for `|x| ≥ 2R₀` (2.14a), so `e_in(x) ≥ ½ ∫|v|² M dv ≥ (9/10) R₀^{−5(r−1)}`;
   in fact `e_in(x) → (9/5) R₀^{−5(r−1)} > 0`. (Momentum does decay: `ρ̄_s Ū → 0`.) The density is
   bounded below (`ϱ_in ≥ c₁ > 0`, also claimed) and `ρ̄_s = C̄_s³`, `Θ̄_s ∝ C̄_s²` force a positive
   temperature at infinity, so `e_in → 0` cannot hold together with `ϱ_in ≥ c₁`. The conjunct
   `Tendsto (energyDensity fin) (cocompact _) (𝓝 0)` of `Statement.lean` is therefore replaced by
   `∃ e∞ > 0, Tendsto (energyDensity fin) (cocompact _) (𝓝 e∞)`.
4. **`nonlinear_stability`'s solvability hypothesis** (fixed in the framework). The framework's
   `hsolve` originally lacked `IsPhaseRegular η̄ F̃_in`, `P_m F̃_in = F̃_in`, `IsRotInvariant F̃_in`
   and was not tied to `δ₁`, so it could be met vacuously with `δ₁ = 0`. It now requires
   `0 < δ₁` and these three conditions, and concludes `δ₀ ≤ δ₁`; it is discharged here by
   `fixedPoint_solvable`.

## Layout

`Construction/` (this file only imports the pieces): `Background` (§9.3: background, `FmPos`),
`DerivAux` (derivative bounds: the weight `bracketWt`, rescaled bounds for `F_{m,pos}`, the Leibniz
bound for `F_M(W)`), `Norms` (norms of the initial datum, `macro_pointwise_le`), `Solution`
(§9.5: the constructed solution, Steps 1–3), `Theorem11` (§9.6: long-time limit, blowup,
Theorem 1.1).
-/
