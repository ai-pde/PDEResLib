import PDEResLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarForcing
import PDEResLib.KineticTheory.Implosion.Bootstrap.Setup.SystemAux

/-!
# Proposition 9.5, (9.58a): generic auxiliary lemmas

Auxiliary file for `boot_low_deriv_bs` (`Prop95Low.lean`). BCGJVY = Bedrossian–Chen–Gualdani–
Ji–Vicol–Yang, arXiv 2602.05981, §9.5.1.

* `‖f‖²_{Y_η}` is monotone in `η` (`YNormSq_mono_lw`);
* the additivity of the macro forcing in the macro field,
  `⟨P_m[(V·∇_X + 2d_M + d̃_M)F_M(W₁ + W₂)], g⟩_{Y^k_η} = ⟨…F_M(W₁)…, g⟩ + ⟨…F_M(W₂)…, g⟩`
  (`YkInner_macroForcing_add_lw`): in (9.52a) the cross term of `F_M(W₁)` is cancelled by (7.1a)
  against the macroscopic forcing of the `W₁` equation, the one of `F_M(W₂)` is estimated by
  (7.1d).
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (one_le_bracket)

/-! ### Monotonicity of `‖·‖_{Y_η}` in the weight -/

/-- `‖f‖²_{Y_η} ≤ ‖f‖²_{Y_{η'}}` for `η ≤ η'` (`⟨X⟩ ≥ 1`). -/
theorem YNormSq_mono_lw {η η' : ℝ} (h : η ≤ η') (f : PhaseFn) :
    YNormSq η f ≤ YNormSq η' f := by
  unfold YNormSq
  refine lintegral_mono fun X => ?_
  gcongr
  exact one_le_bracket X

namespace Background

/-! ### Additivity of the macro forcing in the macro field -/

/-- `P_m(a + b) = P_m a + P_m b` when `a(X, ·)Φₗ` and `b(X, ·)Φₗ` are integrable. -/
theorem projMicro_add_lw (B' : Background) (s : ℝ) {a b : PhaseFn} (X : Vel 3)
    (ha : ∀ l, Integrable fun V => a X V * B'.basis l s X V)
    (hb : ∀ l, Integrable fun V => b X V * B'.basis l s X V) (V : Vel 3) :
    B'.projMicro s (fun Y U => a Y U + b Y U) X V =
      B'.projMicro s a X V + B'.projMicro s b X V := by
  have hp : ∀ l, pairV ((fun Y U => a Y U + b Y U) X) (B'.basis l s X) =
      pairV (a X) (B'.basis l s X) + pairV (b X) (B'.basis l s X) := by
    intro l
    unfold pairV
    rw [← integral_add (ha l) (hb l)]
    exact integral_congr_ae (Eventually.of_forall fun V => by simp only; ring)
  simp only [projMicro, projMacro, hp, add_mul, Finset.sum_add_distrib]
  ring

/-- The argument `(V·∇_X + 2d_M + d̃_M)F_M(W)` of the macro forcing, paired with `Φₗ`, is
integrable in `V` (the data of the proof of `CrossAux.macroForcing_pieces_bs`). -/
theorem integrable_mfArg_basis_lw (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s)
    {W : MacroField} (hW : ContDiff ℝ ∞ W) (X : Vel 3) (l : Fin 5) :
    Integrable fun V => (freeTransport (B'.FM s W) X V +
      (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) * B'.basis l s X V := by
  have hB' : B'.Sibling B' := ⟨rfl, rfl⟩
  choose m K0 hK0 hGs hm using CrossAux.gsym_Gf B' Wt
  set w : Option (Fin 3) × Fin 5 → Vel 3 → ℝ := fun t =>
    PhaseCalc.dXL t.1.toList (FMAux.wc W t.2)
  set G : Option (Fin 3) × Fin 5 → PhaseFn := fun t => CrossAux.Gf t (B', s)
  have hGL : ∀ t, Integrable fun V => G t X V * B'.basis l s X V := fun t =>
    (CrossAux.ldx_gsym_basis B' Wt (hGs t) (hK0 t) (hm t) hB' hs l).integrable X
  have iA : Integrable fun V => freeTransport (B'.FM s W) X V * B'.basis l s X V := by
    refine (integrable_finsetSum Finset.univ fun t _ => (hGL t).const_mul (w t X)).congr
      (Filter.Eventually.of_forall fun V => ?_)
    simp only [CrossAux.ft_FM_eq B' s hW X V, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by simp only [w, G]; ring
  have iD : Integrable fun V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V *
      B'.basis l s X V := by
    refine (integrable_finsetSum Finset.univ fun i _ =>
      (B'.integrable_dd_basis_ml s X i l).const_mul (FMAux.wc W i X)).congr
      (Filter.Eventually.of_forall fun V => ?_)
    simp only [B'.FM_eq_sum s W X V, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [FMAux.wc]; ring
  exact (iA.add iD).congr (Eventually.of_forall fun V => by simp only [Pi.add_apply]; ring)

/-- `V·∇_X F_M(W₁ + W₂) = V·∇_X F_M(W₁) + V·∇_X F_M(W₂)` for smooth `W₁`, `W₂`. -/
theorem freeTransport_FM_add_lw (B' : Background) (s : ℝ) {W W' : MacroField}
    (hW : ContDiff ℝ ∞ W) (hW' : ContDiff ℝ ∞ W') (X V : Vel 3) :
    freeTransport (B'.FM s (W + W')) X V =
      freeTransport (B'.FM s W) X V + freeTransport (B'.FM s W') X V := by
  have e : (fun Y => B'.FM s (W + W') Y V) = fun Y => B'.FM s W Y V + B'.FM s W' Y V :=
    funext fun Y => B'.FM_add s W W' Y V
  have d1 : DifferentiableAt ℝ (fun Y => B'.FM s W Y V) X :=
    ((FMAux.contDiff_sliceX (FMAux.sm_FM B' s hW) V).differentiable (by simp)) X
  have d2 : DifferentiableAt ℝ (fun Y => B'.FM s W' Y V) X :=
    ((FMAux.contDiff_sliceX (FMAux.sm_FM B' s hW') V).differentiable (by simp)) X
  simp only [freeTransport, e]
  rw [fderiv_fun_add d1 d2]
  rfl

/-- **The macro forcing is additive in the macro field**:
`P_m[(V·∇_X + 2d_M + d̃_M)F_M(W₁ + W₂)] = P_m[…F_M(W₁)] + P_m[…F_M(W₂)]`. -/
theorem macroForcing_FM_add_lw (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s)
    {W W' : MacroField} (hW : ContDiff ℝ ∞ W) (hW' : ContDiff ℝ ∞ W') :
    B'.macroForcing s (B'.FM s (W + W')) = fun X V =>
      B'.macroForcing s (B'.FM s W) X V + B'.macroForcing s (B'.FM s W') X V := by
  funext X V
  let arg (U : MacroField) : PhaseFn := fun Y V' =>
    freeTransport (B'.FM s U) Y V' + (2 * B'.dM s Y V' + B'.dMtilde s Y V') * B'.FM s U Y V'
  have e : arg (W + W') = fun Y U => arg W Y U + arg W' Y U := by
    funext Y U
    dsimp only [arg]
    rw [B'.freeTransport_FM_add_lw s hW hW', B'.FM_add]
    ring
  have h₁ : ∀ l, Integrable (fun U => arg W X U * B'.basis l s X U) :=
    B'.integrable_mfArg_basis_lw Wt hs hW X
  have h₂ : ∀ l, Integrable (fun U => arg W' X U * B'.basis l s X U) :=
    B'.integrable_mfArg_basis_lw Wt hs hW' X
  change B'.projMicro s (arg (W + W')) X V = B'.projMicro s (arg W) X V + B'.projMicro s (arg W') X V
  rw [e]
  exact B'.projMicro_add_lw s (a := arg W) (b := arg W') X h₁ h₂ V

/-- The macro forcing of a macro-regular field is a `YLin` summand (smooth, finite `Y_η` norms of
all `D_{a,b}`; from `CrossAux.macroForcing_pieces_bs`). -/
theorem macroForcing_ylin_lw (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s)
    {η : ℝ} {W : MacroField} (hW : IsMacroRegular η W) :
    YLin B' Wt s η (B'.macroForcing s (B'.FM s W)) := by
  obtain ⟨s1, s2, y1, y2, hmf⟩ := CrossAux.macroForcing_pieces_bs B' Wt hs hW
  rw [hmf]
  exact YLin.add ⟨s1, y1⟩ ⟨s2, y2⟩

/-- **The splitting of the micro cross term along `W = W₁ + W₂`** (BCGJVY (9.52a)):
`⟨P_m[V·∇_X F_M(W)], g⟩ + ⟨P_m[(2d_M + d̃_M)F_M(W)], g⟩ =
⟨P_m[V·∇_X F_M(W₁)], g⟩ + ⟨P_m[(2d_M + d̃_M)F_M(W₁)], g⟩ +
⟨P_m[(V·∇_X + 2d_M + d̃_M)F_M(W₂)], g⟩` (pairings in `Y^k_η`). -/
theorem YkInner_macroForcing_add_lw (B' : Background) (Wt : SpatialWeight) {s : ℝ}
    (hs : 0 ≤ s) (ν : ℝ) (k : ℕ) {η : ℝ} {W W' : MacroField} (hW : IsMacroRegular η W)
    (hW' : IsMacroRegular η W') {g : PhaseFn} (hg : IsPhaseRegular η g) :
    B'.YkInner Wt s ν k η (B'.projMicro s (freeTransport (B'.FM s (W + W')))) g +
        B'.YkInner Wt s ν k η (B'.projMicro s fun X V =>
          (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s (W + W') X V) g =
      B'.YkInner Wt s ν k η (B'.projMicro s (freeTransport (B'.FM s W))) g +
        B'.YkInner Wt s ν k η (B'.projMicro s fun X V =>
          (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) g +
        B'.YkInner Wt s ν k η (B'.macroForcing s (B'.FM s W')) g := by
  have hWW := isMacroRegular_add_bs hW hW'
  rw [← CrossAux.YkInner_macroForcing_split B' Wt hs ν k hWW hg,
    ← CrossAux.YkInner_macroForcing_split B' Wt hs ν k hW hg,
    B'.macroForcing_FM_add_lw Wt hs hW.1 hW'.1,
    YkInner_add_bs B' Wt hs ν k (B'.macroForcing_ylin_lw Wt hs hW)
      (B'.macroForcing_ylin_lw Wt hs hW') hg]

end Background

end KineticTheory.Implosion
