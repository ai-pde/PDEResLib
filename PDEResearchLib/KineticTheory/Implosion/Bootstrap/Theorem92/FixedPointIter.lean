import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop96.Prop96

/-!
# The fixed-point iteration of BCGJVY Theorem 9.2

Part of the proof of `exists_fixedPoint_bs` (`Bootstrap/Theorem92/FixedPoint.lean`, which cannot be
imported here). For a scale `δ` below a threshold and data `(W₁ⁱⁿ, F̃ₘⁱⁿ)` satisfying (9.10):

* `MacroStability.AdmissibleInput`: macro family in the open ball (9.36) of `Y` with the input
  bounds `C_b` of the solvability hypothesis;
* `MacroStability.FPContext`: the facts used at a fixed `δ` (solvability, the ball of outputs
  with a margin `θ < 1` (Proposition 9.5, `prop95_on_bs` globalized), the contraction
  (Proposition 9.6, `prop96_bs`));
* `MacroStability.exists_fpContext`: the choice of `δ₀ ≤ δ₁` (`Cδ₀^ℓ < 1/2`) and of the context;
* `MacroStability.FPIter`, `MacroStability.FPContext.exists_iter`: the iteration
  `Ŵ⁰ = 0`, `Ŵⁿ⁺¹ = W₁(Ŵⁿ)` (`choose` on the solvability), with
  `‖Ŵⁿ⁺¹(s) − Ŵⁿ(s)‖_{X^{2k}_{η_}} ≤ 2⁻ⁿ ε_s^{2/3}`.
-/

open MeasureTheory Real Set Finset Filter
open scoped RealInnerProductSpace ContDiff ENNReal Laplacian

noncomputable section

namespace KineticTheory.Implosion


variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-! ### The zero field -/

/-- The iterated Laplacian of `(0 : Vel 3 → F)` at order `k` vanishes. -/
theorem lapIter_zero_fpi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    lapIter k (0 : Vel 3 → F) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Background.LapAux.lapIter_succ, ih, Background.LapAux.laplacian_eq_sum]
    funext X
    simp

/-- `‖0‖_{Xⁿ_η} = 0` at every order. -/
theorem XnNorm_zero_fpi (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) : XnNorm Wt n η ϖ 0 = 0 := by
  have h1 : (fun Y => ((0 : MacroField) Y).1) = (0 : Vel 3 → Vel 3) := rfl
  have h2 : (fun Y => ((0 : MacroField) Y).2.1) = (0 : Vel 3 → ℝ) := rfl
  have h3 : (fun Y => ((0 : MacroField) Y).2.2) = (0 : Vel 3 → ℝ) := rfl
  have hT : ∀ X, topPair n 0 0 X = 0 := by
    intro X
    unfold topPair macroPair
    rw [h1, h2, h3]
    split_ifs <;> simp [lapIter_zero_fpi]
  have hM : ∀ X, macroPair id id (0 : MacroField) 0 X = 0 := fun X => by simp [macroPair]
  rw [XnNorm, XnInner]
  simp [hT, hM]

/-- `iterDtW j (0 : ℝ → MacroField) s` vanishes. -/
theorem iterDtW_zero_fpi (j : ℕ) (s : ℝ) : iterDtW j (0 : ℝ → MacroField) s = 0 := by
  funext X
  simp only [iterDtW, Pi.zero_apply]
  rw [show (fun _ : ℝ => (0 : Vel 3 × ℝ × ℝ)) = fun _ => 0 from rfl, iteratedDeriv_const]
  split_ifs <;> rfl

/-- The zero time-dependent macro field is a macro family at every spatial weight. -/
theorem isMacroFamily_zero_fpi (η : ℝ) : IsMacroFamily η (0 : ℝ → MacroField) := by
  refine ⟨contDiff_const, fun s => ⟨isMacroRegular_zero_df η, fun R X => ?_⟩,
    fun j s _ => ?_⟩
  · simp only [Pi.zero_apply]
    exact Prod.ext (by simp) (Prod.ext rfl rfl)
  · rw [iterDtW_zero_fpi]; exact isMacroRegular_zero_df η

namespace MacroStability

variable (H : MacroStability B Q Wt P)

/-- **Admissible inputs**: macro families in the open ball (9.36) with the input bounds `C_b`. -/
def AdmissibleInput (δ : ℝ) (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) (Cb : ℕ → ℕ → ℝ → ℝ)
    (W : ℝ → MacroField) : Prop :=
  IsMacroFamily (etaBar B.r) W ∧
    (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W s) < ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)) ∧
    H.InputBounds Cb W

/-- The zero macroscopic field is an admissible input for the fixed-point iteration. -/
theorem admissibleInput_zero_fpi {δ : ℝ} (hδ : 0 < δ) (hR : 1 ≤ δ ^ (-ellR Q.γ B.r))
    {Cb : ℕ → ℕ → ℝ → ℝ} (hCb : ∀ n j T, 0 ≤ Cb n j T) : H.AdmissibleInput δ hR Cb 0 := by
  refine ⟨isMacroFamily_zero_fpi _, fun s _ => ?_, fun n j T s _ => ?_⟩
  · have h0 : H.X (2 * P.k) P.etaLow ((0 : ℝ → MacroField) s) = 0 := XnNorm_zero_fpi _ _ _ _
    rw [h0]
    exact Real.rpow_pos_of_pos (mul_pos hδ (Real.exp_pos _)) _
  · show XnNorm Wt n (etaBar B.r) _ (iterDtW j 0 s) ≤ _
    rw [iterDtW_zero_fpi, XnNorm_zero_fpi]
    exact hCb n j T

/-- **The context at a fixed scale `δ`**: solvability (with the input bounds `C_b`), the ball of
outputs with margin `θ < 1` (Proposition 9.5) and the contraction (Proposition 9.6). -/
structure FPContext (δ : ℝ) (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) (W1in : MacroField) (Fmin : PhaseFn)
    (Cb : ℕ → ℕ → ℝ → ℝ) (θ : ℝ) : Prop where
  /-- `δ` is positive. -/
  δ_pos : 0 < δ
  /-- `θ` is nonnegative. -/
  θ_nonneg : 0 ≤ θ
  /-- `θ` is strictly less than `1`. -/
  θ_lt : θ < 1
  /-- For every `n j T`, `Cb n j T` is nonnegative. -/
  Cb_nonneg : ∀ n j T, 0 ≤ Cb n j T
  /-- The initial macro and micro fields satisfy the smallness assumptions at the chosen scale. -/
  init : H.InitialSmall (B.atScale Q δ hR) δ W1in Fmin
  /-- For every `W1hat`, if `H.AdmissibleInput δ hR Cb W1hat`, then there exists `W1 Fm` such that
  `H.IsSystem (B.atScale Q δ hR) δ W1hat W1 Fm` and `W1 0` equals `W1in` and `Fm 0` equals `Fmin`
  and `H.SolutionBounds (B.atScale Q δ hR) Cb W1 Fm`. -/
  solve : ∀ W1hat, H.AdmissibleInput δ hR Cb W1hat → ∃ W1 Fm,
    H.IsSystem (B.atScale Q δ hR) δ W1hat W1 Fm ∧ W1 0 = W1in ∧ Fm 0 = Fmin ∧
      H.SolutionBounds (B.atScale Q δ hR) Cb W1 Fm
  /-- The macro solution remains in the bootstrap ball with radius proportional to the two-thirds
  power of the scale. -/
  ball : ∀ W1hat, IsMacroFamily (etaBar B.r) W1hat →
    (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1hat s) <
      ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)) →
    ∀ W1 Fm, H.IsSystem (B.atScale Q δ hR) δ W1hat W1 Fm → W1 0 = W1in → Fm 0 = Fmin →
    ∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1 s) ≤ θ * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)
  /-- The difference of the macro outputs obeys the same weighted estimate with the input constant
  reduced by a factor of two. -/
  contr : ∀ Wa Wb, IsMacroFamily (etaBar B.r) Wa → IsMacroFamily (etaBar B.r) Wb →
    (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wa s) < ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)) →
    (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wb s) < ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)) →
    ∀ W1a Fma W1b Fmb, H.IsSystem (B.atScale Q δ hR) δ Wa W1a Fma →
      H.IsSystem (B.atScale Q δ hR) δ Wb W1b Fmb →
      W1a 0 = W1in → Fma 0 = Fmin → W1b 0 = W1in → Fmb 0 = Fmin →
      ∀ M : ℝ, (∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wa s - Wb s) ≤
        M * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)) →
      ∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1a s - W1b s) ≤
        M / 2 * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)

/-- **Choice of the threshold `δ₀` and of the context** (from the hypotheses of
`exists_fixedPoint_bs`). -/
theorem exists_fpContext (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
    (hEta : E.etaLow = P.etaLow) (hν : P.NuAdmissible Wt E.Cγ)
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
      ∃ (Cb : ℕ → ℕ → ℝ → ℝ) (θ : ℝ), H.FPContext δ hR W1in Fmin Cb θ := by
  obtain ⟨δa, C, hδa, hinv⟩ := prop95_on_bs hQ E H hEta hν hk22 hgain
  obtain ⟨δb, hδb, hcon⟩ := prop96_bs hQ E H hEta hν hk22 hgain
  have hell : (0 : ℝ) < ell := by norm_num [ell]
  set C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δm : ℝ := (2 * C') ^ (-ell⁻¹)
  have hδm : 0 < δm := Real.rpow_pos_of_pos (by positivity) _
  have hδm_pow : δm ^ ell = (2 * C')⁻¹ := by
    rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hell.ne', Real.rpow_neg_one]
  refine ⟨min δ₁ (min δa (min δb δm)), lt_min hδ₁ (lt_min hδa (lt_min hδb hδm)),
    min_le_left _ _, ?_⟩
  intro δ hδ hδ0 hR B' W1in Fmin hsmall hreg hrad hFreg hmic hrot
  have hδ1 : δ < δ₁ := lt_of_lt_of_le hδ0 (min_le_left _ _)
  have hδa' : δ < δa := lt_of_lt_of_le hδ0 ((min_le_right _ _).trans (min_le_left _ _))
  have hδb' : δ < δb := lt_of_lt_of_le hδ0
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδm' : δ < δm := lt_of_lt_of_le hδ0
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Cb, hCb0, hsol⟩ := hsolve δ hδ hδ1 hR W1in Fmin hsmall hreg hrad hFreg hmic hrot
  have hpow : δ ^ ell < (2 * C')⁻¹ := by
    rw [← hδm_pow]; exact Real.rpow_lt_rpow hδ.le hδm' hell
  have hθ : C' * δ ^ ell < 1 := by
    have h1 : C' * δ ^ ell < C' * (2 * C')⁻¹ := mul_lt_mul_of_pos_left hpow hC'
    have h2 : C' * (2 * C')⁻¹ = 1 / 2 := by field_simp
    linarith
  have hδp : 0 ≤ δ ^ ell := Real.rpow_nonneg hδ.le _
  refine ⟨Cb, C' * δ ^ ell, ⟨hδ, mul_nonneg hC'.le hδp, hθ, hCb0, hsmall,
    fun W1hat hW => hsol W1hat hW.1 hW.2.1 hW.2.2, ?_, ?_⟩⟩
  · intro W1hat hW hball W1 Fm hsys h0 hF0 s hs
    have hinit : H.InitialSmall B' δ (W1 0) (Fm 0) := by rw [h0, hF0]; exact hsmall
    obtain ⟨-, hX, -⟩ := hinv δ hδ hδa' hR W1hat hW hball (s + 1) W1 Fm
      (hsys.isSystemOn H (s + 1)) hinit s ⟨hs, by linarith⟩
    refine hX.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (mul_pos hδ
      (Real.exp_pos _)).le _))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hδp
  · intro Wa Wb hWa hWb hba hbb W1a Fma W1b Fmb hsa hsb ha0 hFa0 hb0 hFb0 M hM s hs
    have hinit : H.InitialSmall B' δ (W1a 0) (Fma 0) := by rw [ha0, hFa0]; exact hsmall
    exact hcon δ hδ hδb' hR Wa Wb hWa hWb hba hbb W1a Fma W1b Fmb hsa hsb
      (by rw [ha0, hb0]) (by rw [hFa0, hFb0]) hinit M hM s hs

/-- **The iteration** `Ŵ⁰ = 0`, `Ŵⁿ⁺¹ = W₁(Ŵⁿ)`, with outputs `F̃ₘⁿ⁺¹`. -/
structure FPIter (δ : ℝ) (hR : 1 ≤ δ ^ (-ellR Q.γ B.r)) (W1in : MacroField) (Fmin : PhaseFn)
    (Cb : ℕ → ℕ → ℝ → ℝ) (θ : ℝ) where
  /-- The macroscopic path at each fixed-point iteration. -/
  W : ℕ → ℝ → MacroField
  /-- The microscopic phase-space path at each fixed-point iteration. -/
  Fm : ℕ → ℝ → PhaseFn
  /-- `W 0` vanishes. -/
  W_zero : W 0 = 0
  /-- For every `n`, `H.AdmissibleInput δ hR Cb (W n)`. -/
  adm : ∀ n, H.AdmissibleInput δ hR Cb (W n)
  /-- For every `n s`, if `s` is nonnegative, then `H.X (2 * P.k) P.etaLow (W n s)` is bounded
  above by `θ * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)`. -/
  ball : ∀ n s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W n s) ≤
    θ * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)
  /-- For every `n`, `H.IsSystem (B.atScale Q δ hR) δ (W n) (W (n + 1)) (Fm (n + 1))` and `W (n +
  1) 0` equals `W1in` and `Fm (n + 1) 0` equals `Fmin` and `H.SolutionBounds (B.atScale Q δ hR) Cb
  (W (n + 1)) (Fm (n + 1))`. -/
  sys : ∀ n, H.IsSystem (B.atScale Q δ hR) δ (W n) (W (n + 1)) (Fm (n + 1)) ∧
    W (n + 1) 0 = W1in ∧ Fm (n + 1) 0 = Fmin ∧
    H.SolutionBounds (B.atScale Q δ hR) Cb (W (n + 1)) (Fm (n + 1))
  /-- For every `n s`, if `s` is nonnegative, then `H.X (2 * P.k) P.etaLow (W (n + 1) s - W n s)`
  is bounded above by `(1 / 2) ^ n * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)`. -/
  contr : ∀ n s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W (n + 1) s - W n s) ≤
    (1 / 2) ^ n * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)

variable {H}

/-- Outputs of admissible inputs are admissible. -/
theorem FPContext.admissible_output {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR Q.γ B.r)} {W1in : MacroField}
    {Fmin : PhaseFn} {Cb : ℕ → ℕ → ℝ → ℝ} {θ : ℝ} (ctx : H.FPContext δ hR W1in Fmin Cb θ)
    {W1hat W1 : ℝ → MacroField} {Fm : ℝ → PhaseFn} (hin : H.AdmissibleInput δ hR Cb W1hat)
    (hsys : H.IsSystem (B.atScale Q δ hR) δ W1hat W1 Fm) (h0 : W1 0 = W1in) (hF0 : Fm 0 = Fmin)
    (hb : H.SolutionBounds (B.atScale Q δ hR) Cb W1 Fm) : H.AdmissibleInput δ hR Cb W1 := by
  refine ⟨hsys.1, fun s hs => ?_, hb.inputBounds H⟩
  have hε : 0 < ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (mul_pos ctx.δ_pos (Real.exp_pos _)) _
  calc H.X (2 * P.k) P.etaLow (W1 s) ≤ θ * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) :=
        ctx.ball W1hat hin.1 hin.2.1 W1 Fm hsys h0 hF0 s hs
    _ < _ := by nlinarith [ctx.θ_lt]

/-- **Existence of the iteration.** -/
theorem FPContext.exists_iter {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR Q.γ B.r)} {W1in : MacroField}
    {Fmin : PhaseFn} {Cb : ℕ → ℕ → ℝ → ℝ} {θ : ℝ} (ctx : H.FPContext δ hR W1in Fmin Cb θ) :
    Nonempty (H.FPIter δ hR W1in Fmin Cb θ) := by
  set S := {W : ℝ → MacroField // H.AdmissibleInput δ hR Cb W}
  have hstep : ∀ W : S, ∃ p : (ℝ → MacroField) × (ℝ → PhaseFn),
      H.IsSystem (B.atScale Q δ hR) δ W.1 p.1 p.2 ∧ p.1 0 = W1in ∧ p.2 0 = Fmin ∧
        H.SolutionBounds (B.atScale Q δ hR) Cb p.1 p.2 := fun W => by
    obtain ⟨W1, Fm, h⟩ := ctx.solve W.1 W.2
    exact ⟨(W1, Fm), h⟩
  choose out hout using hstep
  let next : S → S := fun W =>
    ⟨(out W).1, ctx.admissible_output W.2 (hout W).1 (hout W).2.1 (hout W).2.2.1
      (hout W).2.2.2⟩
  let seq : ℕ → S := fun n => Nat.rec ⟨0, admissibleInput_zero_fpi H ctx.δ_pos hR
    ctx.Cb_nonneg⟩ (fun _ W => next W) n
  have hseq : ∀ n, seq (n + 1) = next (seq n) := fun n => rfl
  set Wf : ℕ → ℝ → MacroField := fun n => (seq n).1
  set Ff : ℕ → ℝ → PhaseFn := fun n => Nat.casesOn n 0 fun m => (out (seq m)).2
  have hW1 : ∀ n, Wf (n + 1) = (out (seq n)).1 := fun n => by
    simp only [Wf, hseq]
    rfl
  have hsys : ∀ n, H.IsSystem (B.atScale Q δ hR) δ (Wf n) (Wf (n + 1)) (Ff (n + 1)) ∧
      Wf (n + 1) 0 = W1in ∧ Ff (n + 1) 0 = Fmin ∧
      H.SolutionBounds (B.atScale Q δ hR) Cb (Wf (n + 1)) (Ff (n + 1)) := fun n => by
    rw [hW1]; exact hout (seq n)
  have hball : ∀ n s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wf n s) ≤
      θ * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) := by
    intro n s hs
    cases n with
    | zero =>
      have h0 : H.X (2 * P.k) P.etaLow (Wf 0 s) = 0 := XnNorm_zero_fpi _ _ _ _
      rw [h0]
      exact mul_nonneg ctx.θ_nonneg (Real.rpow_nonneg (mul_pos ctx.δ_pos (Real.exp_pos _)).le _)
    | succ m =>
      obtain ⟨h1, h2, h3, -⟩ := hsys m
      exact ctx.ball _ (seq m).2.1 (seq m).2.2.1 _ _ h1 h2 h3 s hs
  have hcontr : ∀ n s, 0 ≤ s → H.X (2 * P.k) P.etaLow (Wf (n + 1) s - Wf n s) ≤
      (1 / 2) ^ n * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have e : Wf (0 + 1) s - Wf 0 s = Wf 1 s := by
        show Wf 1 s - (0 : ℝ → MacroField) s = Wf 1 s
        simp
      rw [e, pow_zero, one_mul]
      refine (hball 1 s hs).trans ?_
      have : 0 ≤ ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) :=
        Real.rpow_nonneg (mul_pos ctx.δ_pos (Real.exp_pos _)).le _
      nlinarith [ctx.θ_lt]
    | succ m ih =>
      intro s hs
      obtain ⟨ha, ha0, hFa0, -⟩ := hsys (m + 1)
      obtain ⟨hb, hb0, hFb0, -⟩ := hsys m
      have h := ctx.contr (Wf (m + 1)) (Wf m) (seq (m + 1)).2.1 (seq m).2.1
        (seq (m + 1)).2.2.1 (seq m).2.2.1 _ _ _ _ ha hb ha0 hFa0 hb0 hFb0 ((1 / 2) ^ m) ih s hs
      calc H.X (2 * P.k) P.etaLow (Wf (m + 1 + 1) s - Wf (m + 1) s)
          ≤ (1 / 2) ^ m / 2 * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) := h
        _ = _ := by rw [pow_succ]; ring
  exact ⟨⟨Wf, Ff, rfl, fun n => (seq n).2, hball, hsys, hcontr⟩⟩

end MacroStability

end KineticTheory.Implosion
