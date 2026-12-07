import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop96.DiffAux
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.Prop95Base

/-!
# The difference system (9.73) (BCGJVY §9.6)

Part of `KineticTheory/Implosion/Bootstrap.lean`. For two solutions `(W₁ᵃ, F̃ᵃ_m)`,
`(W₁ᵇ, F̃ᵇ_m)` of (9.39) (`IsSystem`) with inputs `Ŵᵃ`, `Ŵᵇ` (decaying like `e^{−(2/3)ωs}` in
`X^{2k}_{η_}`, e.g. in the ball (9.36)), the differences `W₁_Δ = W₁ᵃ − W₁ᵇ`,
`F̃_{Δ,m} = F̃ᵃ_m − F̃ᵇ_m`, `W₂_Δ = A₂(Ŵᵃ) − A₂(Ŵᵇ) = A₂(Ŵᵃ − Ŵᵇ)` (`A2_sub`) satisfy
`∂_sW₁_Δ = (L_{E,s} − K_k)W₁_Δ + (L_{E,s} − L_E)W₂_Δ − (I₁, I₂, −I₂)(F̃_{Δ,m})`,
`∂_sF̃_{Δ,m} = L_mic F̃_{Δ,m} − P_m[(V·∇_X + 2d_M + d̃_M)F_M(W₁_Δ + W₂_Δ)] + ε_s⁻¹N_Δ`,
with `N_Δ` the sum of the eight bilinear pieces of §9.6 (`Background.nonlinDiff_df`); the profile
errors cancel (Remark 9.10). The result is packaged as `MacroStability.DiffSystem`, proved by
`MacroStability.diffSystem_df`. Also: the decay of inputs in the ball (`decay_of_ball_df`) and
the bound (9.47a) for the difference, `‖W₂_Δ‖_{X^{2k+6}_{η_}} ≲ M ε_s^{2/3−ℓ}`
(`MacroStability.A2_diff_bound_df`), and the vanishing of the difference norms at `s = 0`
(`MacroStability.X_zero_df`, `MacroStability.energyLow_zero_df`).
-/

open MeasureTheory Real Set Finset Filter
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

namespace Background

/-- **The eight pieces of `N_Δ`** (BCGJVY §9.6): with `F̃ᵃ = a + A`, `F̃ᵇ = b + B_M`,
`F̃_{Δ,m} = d`, `F̃_{Δ,M} = D`,
`N(d, a) + N(d, A) + N(D, a) + N(D, A) + N(b, d) + N(b, D) + N(B_M, d) + N(B_M, D)`
(`= N(F̃ᵃ, F̃ᵃ) − N(F̃ᵇ, F̃ᵇ)`, `nonlinColl_sub_expand_df`). -/
def nonlinDiff_df (B' : Background) (Q : CollisionOperator) (s : ℝ) (a A b BM d D : PhaseFn) :
    PhaseFn := fun X V =>
  B'.nonlinColl Q s d a X V + B'.nonlinColl Q s d A X V + B'.nonlinColl Q s D a X V +
    B'.nonlinColl Q s D A X V + B'.nonlinColl Q s b d X V + B'.nonlinColl Q s b D X V +
    B'.nonlinColl Q s BM d X V + B'.nonlinColl Q s BM D X V

end Background

namespace MacroStability

/-- `L_{E,s}(w₁ − w₂) = L_{E,s}w₁ − L_{E,s}w₂` on regular fields (from `LEs_add_bs`). -/
theorem LEs_sub_df (H : MacroStability B Q Wt P) {B' : Background} (hB : B.Sibling B') {s : ℝ}
    (hs : 0 < s) {w₁ w₂ : MacroField} (h₁ : IsMacroRegular (etaBar B.r) w₁)
    (h₂ : IsMacroRegular (etaBar B.r) w₂) :
    H.LEs B' s (w₁ - w₂) = H.LEs B' s w₁ - H.LEs B' s w₂ := by
  have h := H.LEs_add_bs hB hs h₂ (isMacroRegular_sub_bs h₁ h₂)
  rw [add_sub_cancel] at h
  rw [h]; abel

/-- **The difference system (9.73)** of two solutions of (9.39) (see the module docstring):
regularity of the differences, micro-ness of `F̃_{Δ,m}`, `W₂_Δ = A₂(Ŵᵃ − Ŵᵇ)` and the two
equations, pointwise for `s > 0`. Here `W₁_Δ = fun τ => W1a τ - W1b τ`,
`F̃_{Δ,m} = fun τ Y U => Fma τ Y U - Fmb τ Y U`, `W₂_Δ(s) = A2 Wa s - A2 Wb s`. -/
structure DiffSystem (H : MacroStability B Q Wt P) (B' : Background) (ε₀ : ℝ)
    (Wa Wb W1a W1b : ℝ → MacroField) (Fma Fmb : ℝ → PhaseFn) : Prop where
  /-- The input difference is a macro family (for `A2_bound`, `A2_solves`). -/
  input : IsMacroFamily (etaBar B.r) (fun τ => Wa τ - Wb τ)
  /-- The difference of the macroscopic solution paths forms a macro family at the upper weight.
  -/
  family : IsMacroFamily (etaBar B.r) (fun τ => W1a τ - W1b τ)
  /-- The macroscopic difference satisfies the local macro-family bounds. -/
  loc : IsMacroFamilyLoc (etaBar B.r) (fun τ => W1a τ - W1b τ)
  /-- The microscopic difference is a regular phase-space family. -/
  regular : IsRegularFamily (etaBar B.r) (fun τ Y U => Fma τ Y U - Fmb τ Y U)
  /-- For every `s`, if `s` is nonnegative, then `B'.projMicro s (fun Y U => Fma s Y U - Fmb s Y
  U)` is given pointwise by `fun Y U => Fma s Y U - Fmb s Y U`. -/
  micro : ∀ s, 0 ≤ s → B'.projMicro s (fun Y U => Fma s Y U - Fmb s Y U) =
    fun Y U => Fma s Y U - Fmb s Y U
  /-- `W₂_Δ = A₂(Ŵᵃ − Ŵᵇ)` on `s ≥ 0` (`A2_sub`). -/
  A2_eq : ∀ s, 0 ≤ s → H.A2 Wa s - H.A2 Wb s = H.A2 (fun τ => Wa τ - Wb τ) s
  /-- For every `s`, `H.A2 Wa s - H.A2 Wb s` is a regular macro field at weight exponent `etaBar
  B.r` and `H.A2 Wa s - H.A2 Wb s` is a radially symmetric macroscopic field. -/
  W2_regular : ∀ s, IsMacroRegular (etaBar B.r) (H.A2 Wa s - H.A2 Wb s) ∧
    IsRadialMacro (H.A2 Wa s - H.A2 Wb s)
  /-- For every `s`, if `s` is positive, then `H.LE (H.A2 Wa s - H.A2 Wb s)` is a regular macro
  field at weight exponent `etaBar B.r`. -/
  LE_regular : ∀ s, 0 < s → IsMacroRegular (etaBar B.r) (H.LE (H.A2 Wa s - H.A2 Wb s))
  /-- The macroscopic equation of (9.73). -/
  macro_eq : ∀ s, 0 < s → ∀ X, HasDerivAt (fun τ => (W1a τ - W1b τ) X)
    (H.LEs B' s (W1a s - W1b s) X - H.K (W1a s - W1b s) X +
      (H.LEs B' s (H.A2 Wa s - H.A2 Wb s) X - H.LE (H.A2 Wa s - H.A2 Wb s) X) +
      B'.microForcing s (fun Y U => Fma s Y U - Fmb s Y U) X) s
  /-- The microscopic equation of (9.73), with `N_Δ` expanded. -/
  micro_eq : ∀ s, 0 < s → ∀ X V, HasDerivAt (fun τ => Fma τ X V - Fmb τ X V)
    (B'.Lmic Q ε₀ s (fun Y U => Fma s Y U - Fmb s Y U) X V -
      B'.macroForcing s (B'.FM s ((W1a s - W1b s) + (H.A2 Wa s - H.A2 Wb s))) X V +
      (B'.eps Q ε₀ s)⁻¹ * B'.nonlinDiff_df Q s (Fma s) (B'.FM s (W1a s + H.A2 Wa s)) (Fmb s)
        (B'.FM s (W1b s + H.A2 Wb s)) (fun Y U => Fma s Y U - Fmb s Y U)
        (B'.FM s ((W1a s - W1b s) + (H.A2 Wa s - H.A2 Wb s))) X V) s

/-- **The difference of two solutions of (9.39) solves (9.73)** (BCGJVY §9.6), for inputs
decaying like `e^{−(2/3)ωs}` in `X^{2k}_{η_}` (the hypotheses of `A2_sub`; inputs in the ball
(9.36) qualify, `decay_of_ball_df`). -/
theorem diffSystem_df (H : MacroStability B Q Wt P) {B' : Background} (hB : B.Sibling B')
    {ε₀ : ℝ} {Wa Wb W1a W1b : ℝ → MacroField} {Fma Fmb : ℝ → PhaseFn}
    (hWa : IsMacroFamily (etaBar B.r) Wa) (hWb : IsMacroFamily (etaBar B.r) Wb)
    (hda : ∃ M, ∀ s, 0 ≤ s → Real.exp (2 / 3 * omega Q.γ B.r * s) *
      XnNorm Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (Wa s) ≤ M)
    (hdb : ∃ M, ∀ s, 0 ≤ s → Real.exp (2 / 3 * omega Q.γ B.r * s) *
      XnNorm Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (Wb s) ≤ M)
    (ha : H.IsSystem B' ε₀ Wa W1a Fma) (hb : H.IsSystem B' ε₀ Wb W1b Fmb) :
    H.DiffSystem B' ε₀ Wa Wb W1a W1b Fma Fmb := by
  have hrr : B'.r = B.r := by show B'.P.r = B.P.r; rw [hB.1]
  unfold IsSystem at ha hb
  rw [hrr] at ha hb
  obtain ⟨haF, haR, haM, haE, haL⟩ := ha
  obtain ⟨hbF, hbR, hbM, hbE, hbL⟩ := hb
  have hAa := H.A2_solves Wa hWa
  have hAb := H.A2_solves Wb hWb
  have hW2r : ∀ s, IsMacroRegular (etaBar B.r) (H.A2 Wa s - H.A2 Wb s) := fun s =>
    isMacroRegular_sub_bs (hAa.1.2.1 s).1 (hAb.1.2.1 s).1
  have hregD := haR.sub_df hbR
  refine ⟨hWa.sub_df hWb, haF.sub_df hbF, haL.sub_df hbL, hregD, fun s hs => ?_,
    fun s hs => (H.A2_sub Wa Wb hWa hWb hda hdb s hs).symm,
    fun s => ⟨hW2r s, isRadialMacro_sub_df (hAa.1.2.1 s).2 (hAb.1.2.1 s).2⟩, fun s hs => ?_,
    fun s hs X => ?_, fun s hs X V => ?_⟩
  · -- micro-ness of the difference
    funext Y U
    have hfa := haR.isPhaseRegular s
    have hfb := hbR.isPhaseRegular s
    have e1 := congrFun (congrFun (haM s hs).1 Y) U
    have e2 := congrFun (congrFun (hbM s hs).1 Y) U
    simp only [Background.projMicro] at e1 e2 ⊢
    rw [Background.PairSplit.projMacro_sub B' hfa hfb]
    linarith
  · -- `L_E W₂_Δ` is regular
    rw [H.LE_sub _ _ (hAa.1.2.1 s).1 (hAb.1.2.1 s).1]
    exact isMacroRegular_sub_bs (H.LE_A2_regular_bs hWa hs) (H.LE_A2_regular_bs hWb hs)
  · -- the macroscopic equation
    have hfa := haR.isPhaseRegular s
    have hfb := hbR.isPhaseRegular s
    refine (((haE s hs).1 X).sub ((hbE s hs).1 X)).congr_deriv ?_
    rw [H.LEs_sub_df hB hs (haF.2.1 s).1 (hbF.2.1 s).1,
      H.LEs_sub_df hB hs (hAa.1.2.1 s).1 (hAb.1.2.1 s).1,
      H.LE_sub _ _ (hAa.1.2.1 s).1 (hAb.1.2.1 s).1, map_sub,
      Background.microForcing_sub_df B Wt hB hs.le hfa hfb]
    simp only [Pi.sub_apply]
    abel
  · -- the microscopic equation
    have hfa := haR.isPhaseRegular s
    have hfb := hbR.isPhaseRegular s
    have hfd := hregD.isPhaseRegular s
    set Wta := W1a s + H.A2 Wa s with hWta
    set Wtb := W1b s + H.A2 Wb s with hWtb
    have hWD : (W1a s - W1b s) + (H.A2 Wa s - H.A2 Wb s) = Wta - Wtb := by
      rw [hWta, hWtb]; abel
    have hca : ContDiff ℝ ∞ Wta := (haF.2.1 s).1.1.add (hAa.1.2.1 s).1.1
    have hcb : ContDiff ℝ ∞ Wtb := (hbF.2.1 s).1.1.add (hAb.1.2.1 s).1.1
    have hL := B'.Lmic_sub_df Q Wt hfa hfb ε₀ hs.le X V
    have hM := B'.macroForcing_FM_sub_df Wt hs.le hca hcb X V
    have hN := B'.nonlinColl_sub_expand_df Q s (a := Fma s) (A := B'.FM s Wta) (b := Fmb s)
      (BM := B'.FM s Wtb) (d := fun Y U => Fma s Y U - Fmb s Y U) (D := B'.FM s (Wta - Wtb)) X V
      (hfb.schwartzFn X) (hfd.schwartzFn X) (B'.isSchwartzFn_FM_rm s Wtb X)
      (B'.isSchwartzFn_FM_rm s (Wta - Wtb) X) (fun W => by ring)
      (fun W => by rw [B'.FM_sub_df]; ring)
    rw [hWD]
    refine (((haE s hs).2 X V).sub ((hbE s hs).2 X V)).congr_deriv ?_
    rw [hL]
    simp only [Background.nonlinDiff_df]
    linear_combination (-1 : ℝ) * hM + (B'.eps Q ε₀ s)⁻¹ * hN

/-- **Inputs in the ball (9.36) decay** like `e^{−(2/3)ωs}` in `X^{2k}_{η_}` (with `M = δ^{2/3}`):
the hypotheses of `A2_sub`, `A2_bound` and `diffSystem_df`. -/
theorem decay_of_ball_df (H : MacroStability B Q Wt P) {δ : ℝ} (hδ : 0 < δ)
    (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) {W : ℝ → MacroField}
    (hball : ∀ s, 0 ≤ s →
      H.X (2 * P.k) P.etaLow (W s) < ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)) :
    ∀ s, 0 ≤ s → Real.exp (2 / 3 * omega Q.γ B.r * s) *
      XnNorm Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W s) ≤ δ ^ (2 / 3 : ℝ) := by
  intro τ hτ
  set w := omega Q.γ B.r
  have hb := (hball τ hτ).le
  have heps : (B.atScale Q δ hR).eps Q δ τ = δ * Real.exp (-(w * τ)) := rfl
  rw [heps, Real.mul_rpow hδ.le (Real.exp_pos _).le, ← Real.exp_mul] at hb
  calc Real.exp (2 / 3 * w * τ) * XnNorm Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W τ)
      ≤ Real.exp (2 / 3 * w * τ) * (δ ^ (2 / 3 : ℝ) * Real.exp (-(w * τ) * (2 / 3))) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = δ ^ (2 / 3 : ℝ) := by
        rw [mul_left_comm, ← Real.exp_add]
        have : 2 / 3 * w * τ + -(w * τ) * (2 / 3) = 0 := by ring
        rw [this, Real.exp_zero, mul_one]

/-- **The bound (9.47a) for the difference** (BCGJVY §9.6, `E_Δ = ‖W₂_Δ‖_{X^{2k+6}_{η_}}`, from
Lemma 9.8 = `A2_bound` applied to `Ŵᵃ − Ŵᵇ`): for inputs in the ball (9.36) with
`‖Ŵᵃ(s) − Ŵᵇ(s)‖_{X^{2k}_{η_}} ≤ M ε_s^{2/3}`,
`‖A₂(Ŵᵃ)(s) − A₂(Ŵᵇ)(s)‖_{X^{2k+6}_{η_}} ≤ C M ε_s^{2/3−ℓ}`. -/
theorem A2_diff_bound_df (H : MacroStability B Q Wt P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)),
      let B' := B.atScale Q δ hR
      ∀ Wa Wb, IsMacroFamily (etaBar B.r) Wa → IsMacroFamily (etaBar B.r) Wb →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wa s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wb s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ M : ℝ, (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wa s - Wb s) ≤
        M * (B'.eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ s, 0 ≤ s → H.X (2 * P.k + 6) P.etaLow (H.A2 Wa s - H.A2 Wb s) ≤
        C * M * (B'.eps Q δ s) ^ (2 / 3 - ell) := by
  obtain ⟨C, hC⟩ := H.A2_bound
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro δ hδ hδ1 hR B' Wa Wb hWa hWb hba hbb M hM s hs
  set w := omega Q.γ B.r
  have heps : ∀ τ, B'.eps Q δ τ = δ * Real.exp (-(w * τ)) := fun τ => rfl
  have hM0 : 0 ≤ M := by
    have h0 := (Real.sqrt_nonneg _).trans (hM 0 le_rfl)
    have hε : 0 < (B'.eps Q δ 0) ^ (2 / 3 : ℝ) := by
      rw [heps]; positivity
    exact nonneg_of_mul_nonneg_left h0 hε
  have hdec : ∀ τ, 0 ≤ τ → Real.exp (2 / 3 * w * τ) *
      XnNorm Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (Wa τ - Wb τ) ≤
        M * δ ^ (2 / 3 : ℝ) := by
    intro τ hτ
    have hb := hM τ hτ
    rw [heps, Real.mul_rpow hδ.le (Real.exp_pos _).le, ← Real.exp_mul] at hb
    calc Real.exp (2 / 3 * w * τ) *
          XnNorm Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (Wa τ - Wb τ)
        ≤ Real.exp (2 / 3 * w * τ) * (M * (δ ^ (2 / 3 : ℝ) * Real.exp (-(w * τ) * (2 / 3)))) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = M * δ ^ (2 / 3 : ℝ) := by
          rw [mul_left_comm, mul_left_comm (Real.exp _), ← Real.exp_add]
          have : 2 / 3 * w * τ + -(w * τ) * (2 / 3) = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
  have hsub := H.A2_sub Wa Wb hWa hWb ⟨_, decay_of_ball_df H hδ hR hba⟩
    ⟨_, decay_of_ball_df H hδ hR hbb⟩ s hs
  have h := hC _ (hWa.sub_df hWb) _ hdec s hs
  rw [hsub] at h
  have hX6 : H.X (2 * P.k + 6) P.etaLow (H.A2 Wa s - H.A2 Wb s) =
      XnNorm Wt (2 * P.k + 6) P.etaLow (H.ϖ (2 * P.k + 6) P.etaLow) (H.A2 Wa s - H.A2 Wb s) :=
    rfl
  rw [hX6]
  have hexp : Real.exp (-(P.lamS * s)) ≤ Real.exp (-(w * s) * (2 / 3 - ell)) :=
    Real.exp_le_exp.2 (by nlinarith [P.lamS_gt])
  have hδp : δ ^ (2 / 3 : ℝ) ≤ δ ^ (2 / 3 - ell) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num [ell])
  have hy : Real.exp (-(P.lamS * s)) * δ ^ (2 / 3 : ℝ) ≤ (B'.eps Q δ s) ^ (2 / 3 - ell) := by
    rw [heps, Real.mul_rpow hδ.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm]
    exact mul_le_mul hδp hexp (Real.exp_pos _).le (Real.rpow_nonneg hδ.le _)
  calc XnNorm Wt (2 * P.k + 6) P.etaLow (H.ϖ (2 * P.k + 6) P.etaLow) (H.A2 Wa s - H.A2 Wb s)
      ≤ C * Real.exp (-(P.lamS * s)) * (M * δ ^ (2 / 3 : ℝ)) := h
    _ ≤ max C 0 * M * (Real.exp (-(P.lamS * s)) * δ ^ (2 / 3 : ℝ)) := by
        have : C * Real.exp (-(P.lamS * s)) * (M * δ ^ (2 / 3 : ℝ)) =
            C * M * (Real.exp (-(P.lamS * s)) * δ ^ (2 / 3 : ℝ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0)
          (by positivity)
    _ ≤ max C 0 * M * (B'.eps Q δ s) ^ (2 / 3 - ell) :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg (le_max_right _ _) hM0)

/-- `‖0‖_{X^{2k}_η} = 0` (the difference vanishes at `s = 0`). -/
theorem X_zero_df (H : MacroStability B Q Wt P) (η : ℝ) : H.X (2 * P.k) η 0 = 0 :=
  XnNorm_zero_df Wt P.k η _

/-- `E_{k+1,η_}(0, 0) = 0` (the difference energy vanishes at `s = 0`). -/
theorem energyLow_zero_df (H : MacroStability B Q Wt P) (B' : Background) (s : ℝ) :
    H.energyLow B' s 0 0 = 0 := by
  have e : 2 * P.k + 2 = 2 * (P.k + 1) := by ring
  simp only [energyLow, ZNormSq, YkNorm_zero_df]
  rw [e, XnInner_zero_df, XnInner_zero_df]
  ring

end MacroStability

end KineticTheory.Implosion

end
