import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Theorem92.FixedPointReg

/-!
# The fixed point of BCGJVY Theorem 9.2: assembly

The limit `W∞` of the iteration (`FixedPointExt.lean`, admissible by `FixedPointReg.lean`) is an
input of the solvability hypothesis; its output `W′` agrees with `W∞` on `s ≥ 0`
(Proposition 9.6 against the iterates, Fatou, `FPIter.output_eq_Winf`), hence `A₂(W′) = A₂(W∞)`
on `s ≥ 0` (`A2_sub`, `A2_bound` with `M = 0`), and `(W′, F̃ₘ′)` solves (9.3)
(`FPIter.fixed`). `exists_fixedPoint_main` has exactly the statement of `exists_fixedPoint_bs`
(`Bootstrap/Theorem92/FixedPoint.lean`), which it proves.
-/

open MeasureTheory Real Set Finset Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

namespace MacroStability

variable {H : MacroStability B Q Wt P} {δ : ℝ} {hR : 1 ≤ δ ^ (-ellR Q.γ B.r)}
  {W1in : MacroField} {Fmin : PhaseFn} {Cb : ℕ → ℕ → ℝ → ℝ} {θ : ℝ}

/-- `P.etaLow` is bounded above by `etaBar B.r`. -/
theorem etaLow_le_etaBar_fpm : P.etaLow ≤ etaBar B.r := by
  have h1 := P.etaLow_gt
  have hr : 0 < B.r := lt_trans one_pos B.P.one_lt_r
  have h2 : 0 ≤ 4 * omega Q.γ B.r * B.r := by have := P.omega_pos; positivity
  linarith

/-- `it.W n s` is a regular macro field at weight exponent `P.etaLow`. -/
theorem FPIter.isMacroRegular_low (it : H.FPIter δ hR W1in Fmin Cb θ) (n : ℕ) (s : ℝ) :
    IsMacroRegular P.etaLow (it.W n s) :=
  isMacroRegular_mono_bs etaLow_le_etaBar_fpm ((it.adm n).1.2.1 s).1

/-- **Telescoping**: `‖Ŵⁿ⁺ᴺ(s) − Ŵⁿ(s)‖_{X^{2k}_{η_}} ≤ Σ_{i<N} 2^{−(n+i)} ε_s^{2/3}`. -/
theorem FPIter.X_sub_le (it : H.FPIter δ hR W1in Fmin Cb θ) (n N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    H.X (2 * P.k) P.etaLow (it.W (n + N) s - it.W n s) ≤
      (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + i)) *
        ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) := by
  induction N with
  | zero =>
    show XnNorm Wt (2 * P.k) P.etaLow _ (it.W (n + 0) s - it.W n s) ≤ _
    rw [add_zero, sub_self, XnNorm_zero_df]
    simp
  | succ N ih =>
    have e : it.W (n + (N + 1)) s - it.W n s =
        (it.W (n + N + 1) s - it.W (n + N) s) + (it.W (n + N) s - it.W n s) := by
      rw [← add_assoc]; abel
    rw [e, Finset.sum_range_succ, add_mul]
    refine (XnNorm_add_le_bs Wt P.k P.etaLow (H.ϖ_pos _ _).le
      (isMacroRegular_sub_bs (it.isMacroRegular_low _ s) (it.isMacroRegular_low _ s))
      (isMacroRegular_sub_bs (it.isMacroRegular_low _ s) (it.isMacroRegular_low _ s))).trans ?_
    rw [add_comm (_ * _)]
    exact add_le_add (it.contr (n + N) s hs) ih

/-- If `0 < δ` and `0 ≤ s`, then `H.X (2 * P.k) P.etaLow (it.W (n + N) s - it.W n s)` is bounded
above by `2 * (1 / 2 : ℝ) ^ n * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)`. -/
theorem FPIter.X_sub_le' (it : H.FPIter δ hR W1in Fmin Cb θ) (hδ : 0 < δ) (n N : ℕ) {s : ℝ}
    (hs : 0 ≤ s) : H.X (2 * P.k) P.etaLow (it.W (n + N) s - it.W n s) ≤
      2 * (1 / 2 : ℝ) ^ n * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) := by
  refine (it.X_sub_le n N hs).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
    (mul_pos hδ (Real.exp_pos _)).le _))
  have e : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + i) =
      (1 / 2) ^ n * ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i := by
    rw [Finset.mul_sum]; simp_rw [pow_add]
  rw [e, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)

/-- **Distance of the limit to the iterates**:
`‖W∞(s) − Ŵⁿ(s)‖_{X^{2k}_{η_}} ≤ 2·2⁻ⁿ ε_s^{2/3}` (Fatou). -/
theorem FPIter.X_Winf_sub_le (it : H.FPIter δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k)
    (hδ : 0 < δ) (jb : it.JetBounds) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    H.X (2 * P.k) P.etaLow (it.Winf jb s - it.W n s) ≤
      2 * (1 / 2 : ℝ) ^ n * ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) := by
  have hsh : DirConv (fun N => it.W (N + n) s) (it.Winf jb s) := fun k v X =>
    (it.dirConv_slice hk hδ jb hs k v X).comp (tendsto_add_atTop_nat n)
  have hc : DirConv (fun _ : ℕ => it.W n s) (it.W n s) := fun _ _ _ =>
    tendsto_const_nhds
  have hsub := hsh.sub (fun N => ((it.adm (N + n)).1.2.1 s).1.1)
    (fun _ => ((it.adm n).1.2.1 s).1.1) (it.contDiff_Winf_slice hk hδ jb s)
    ((it.adm n).1.2.1 s).1.1 hc
  refine (XnNorm_le_of_dirConv Wt (2 * P.k) P.etaLow (H.ϖ_pos _ _).le
    (WN := fun N => it.W (N + n) s - it.W n s) (W := it.Winf jb s - it.W n s)
    (fun N => isMacroRegular_sub_bs (it.isMacroRegular_low _ s) (it.isMacroRegular_low _ s))
    ((it.contDiff_Winf_slice hk hδ jb s).sub ((it.adm n).1.2.1 s).1.1) hsub
    (fun N => ?_)).2
  have h := it.X_sub_le' hδ n N hs
  rw [add_comm n N] at h
  exact h

/-- **The output of `W∞` is `W∞` on `s ≥ 0`.** -/
theorem FPIter.output_eq_Winf (it : H.FPIter δ hR W1in Fmin Cb θ)
    (ctx : H.FPContext δ hR W1in Fmin Cb θ) (hk : 3 ≤ 2 * P.k) (jb : it.JetBounds)
    {W' : ℝ → MacroField} {Fm' : ℝ → PhaseFn}
    (hsys : H.IsSystem (B.atScale Q δ hR) δ (it.Winf jb) W' Fm') (h0 : W' 0 = W1in)
    (hF0 : Fm' 0 = Fmin) {s : ℝ} (hs : 0 ≤ s) : W' s = it.Winf jb s := by
  have hδ := ctx.δ_pos
  have hadm := it.admissible_Winf ctx hk jb
  set ε := ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ)
  have hε0 : 0 ≤ ε := Real.rpow_nonneg (mul_pos hδ (Real.exp_pos _)).le _
  have hW'r : IsMacroRegular P.etaLow (W' s) :=
    isMacroRegular_mono_bs etaLow_le_etaBar_fpm (hsys.1.2.1 s).1
  have hWr : IsMacroRegular P.etaLow (it.Winf jb s) :=
    isMacroRegular_mono_bs etaLow_le_etaBar_fpm (hadm.1.2.1 s).1
  have hn : ∀ n : ℕ, H.X (2 * P.k) P.etaLow (W' s - it.Winf jb s) ≤ 2 * (1 / 2 : ℝ) ^ n * ε := by
    intro n
    have h1 := ctx.contr (it.Winf jb) (it.W n) hadm.1 (it.adm n).1 hadm.2.1 (it.adm n).2.1 W' Fm'
      (it.W (n + 1)) (it.Fm (n + 1)) hsys (it.sys n).1 h0 hF0 (it.sys n).2.1 (it.sys n).2.2.1
      (2 * (1 / 2) ^ n) (fun τ hτ => it.X_Winf_sub_le hk hδ jb n hτ) s hs
    have h2 := it.X_Winf_sub_le hk hδ jb (n + 1) hs
    have e : W' s - it.Winf jb s = (W' s - it.W (n + 1) s) - (it.Winf jb s - it.W (n + 1) s) := by
      abel
    rw [e]
    refine (XnNorm_sub_le_bs Wt P.k P.etaLow (H.ϖ_pos _ _).le
      (isMacroRegular_sub_bs hW'r (it.isMacroRegular_low _ s))
      (isMacroRegular_sub_bs hWr (it.isMacroRegular_low _ s))).trans ?_
    have h1' : H.X (2 * P.k) P.etaLow (W' s - it.W (n + 1) s) ≤ (1 / 2 : ℝ) ^ n * ε := by
      refine h1.trans (le_of_eq ?_); ring
    have h2' : H.X (2 * P.k) P.etaLow (it.Winf jb s - it.W (n + 1) s) ≤ (1 / 2 : ℝ) ^ n * ε := by
      refine h2.trans (le_of_eq ?_); rw [pow_succ]; ring
    calc _ ≤ (1 / 2 : ℝ) ^ n * ε + (1 / 2 : ℝ) ^ n * ε := add_le_add h1' h2'
      _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n * ε) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).mul_const ε
    simpa using this
  have hle : H.X (2 * P.k) P.etaLow (W' s - it.Winf jb s) ≤ 0 := ge_of_tendsto' hlim hn
  have hz : XnNorm Wt (2 * P.k) P.etaLow (H.ϖ (2 * P.k) P.etaLow) (W' s - it.Winf jb s) = 0 :=
    le_antisymm hle (Real.sqrt_nonneg _)
  exact sub_eq_zero.1 (eq_zero_of_XnNorm_eq_zero_bs Wt P.k P.etaLow (H.ϖ_pos _ _)
    (isMacroRegular_sub_bs hW'r hWr) hz)

/-- **The fixed point.** -/
theorem FPIter.fixed (it : H.FPIter δ hR W1in Fmin Cb θ) (ctx : H.FPContext δ hR W1in Fmin Cb θ)
    (hk : 3 ≤ 2 * P.k) (jb : it.JetBounds) :
    ∃ W1 Fm, H.IsSystem (B.atScale Q δ hR) δ W1 W1 Fm ∧ W1 0 = W1in ∧ Fm 0 = Fmin ∧
      ∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1 s) <
        ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) := by
  have hδ := ctx.δ_pos
  have hadm := it.admissible_Winf ctx hk jb
  obtain ⟨W', Fm', hsys, h0, hF0, -⟩ := ctx.solve _ hadm
  have heq : ∀ s, 0 ≤ s → W' s = it.Winf jb s := fun s hs =>
    it.output_eq_Winf ctx hk jb hsys h0 hF0 hs
  have hball' : ∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W' s) <
      ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) := by
    intro s hs
    have hε : 0 < ((B.atScale Q δ hR).eps Q δ s) ^ (2 / 3 : ℝ) :=
      Real.rpow_pos_of_pos (mul_pos hδ (Real.exp_pos _)) _
    have h := ctx.ball _ hadm.1 hadm.2.1 W' Fm' hsys h0 hF0 s hs
    nlinarith [ctx.θ_lt]
  -- `A₂(W′) = A₂(W∞)` on `s ≥ 0`
  have hfam : IsMacroFamily (etaBar B.r) (fun τ => W' τ - it.Winf jb τ) :=
    IsMacroFamily.sub_df hsys.1 hadm.1
  have hA2 : ∀ s, 0 ≤ s → H.A2 W' s = H.A2 (it.Winf jb) s := by
    intro s hs
    have hsub := H.A2_sub W' (it.Winf jb) hsys.1 hadm.1
      ⟨_, H.decay_of_ball_df hδ hR hball'⟩ ⟨_, H.decay_of_ball_df hδ hR hadm.2.1⟩ s hs
    obtain ⟨CA, hCA⟩ := H.A2_bound
    have hb := hCA _ hfam 0 (fun τ hτ => by
      show Real.exp _ * XnNorm Wt _ _ _ (W' τ - it.Winf jb τ) ≤ 0
      rw [heq τ hτ, sub_self, XnNorm_zero_df, mul_zero]) s hs
    rw [mul_zero] at hb
    have hreg : IsMacroRegular P.etaLow (H.A2 (fun τ => W' τ - it.Winf jb τ) s) :=
      isMacroRegular_mono_bs etaLow_le_etaBar_fpm (((H.A2_solves _ hfam).1.2.1 s).1)
    have e6 : 2 * P.k + 6 = 2 * (P.k + 3) := by ring
    rw [e6] at hb
    have hz := eq_zero_of_XnNorm_eq_zero_bs Wt (P.k + 3) P.etaLow (H.ϖ_pos _ _) hreg
      (le_antisymm hb (Real.sqrt_nonneg _))
    rw [hsub] at hz
    exact sub_eq_zero.1 hz
  refine ⟨W', Fm', ⟨hsys.1, hsys.2.1, hsys.2.2.1, fun s hs => ?_, hsys.2.2.2.2⟩, h0, hF0,
    hball'⟩
  rw [hA2 s hs.le]
  exact hsys.2.2.2.1 s hs

end MacroStability

/-- **Existence of the fixed point** (BCGJVY proof of Theorem 9.2); the statement of
`exists_fixedPoint_bs` (`Bootstrap/Theorem92/FixedPoint.lean`), proved here. -/
theorem exists_fixedPoint_main (hQ : TransportAdmissible Q B.r) (E : B.CollisionYEstimates Q Wt)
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
        ∀ s, 0 ≤ s → H.X (2 * P.k) P.etaLow (W1 s) < (B'.eps Q δ s) ^ (2 / 3 : ℝ) := by
  obtain ⟨δ₀, hδ₀, hδ₀1, hctx⟩ :=
    H.exists_fpContext hQ E hEta hν hk22 hgain δ₁ hδ₁ hsolve
  refine ⟨δ₀, hδ₀, hδ₀1, fun δ hδ hδ0 hR => ?_⟩
  intro B' W1in Fmin hsmall hreg hrad hFreg hmic hrot
  obtain ⟨Cb, θ, ctx⟩ := hctx δ hδ hδ0 hR W1in Fmin hsmall hreg hrad hFreg hmic hrot
  obtain ⟨it⟩ := ctx.exists_iter
  have hk : 3 ≤ 2 * P.k := by omega
  obtain ⟨jb⟩ := it.exists_jetBounds hk hδ
  exact it.fixed ctx hk jb

end KineticTheory.Implosion
