import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaLow.LowAux2
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarAux

/-!
# Differences of solutions: closure and linearity lemmas (BCGJVY §9.6)

Part of `KineticTheory/Implosion/Bootstrap.lean`. Foundations for Proposition 9.6
(`fixedPoint_contraction`): the difference `(W₁ᵃ − W₁ᵇ, F̃ᵃ_m − F̃ᵇ_m)` of two solutions of (9.39)
solves the linear system (9.73) (`DiffSystem.lean`). Here:

* closure of the regularity classes under differences (`IsRegularFamily.sub_df`,
  `IsMacroFamilyLoc.sub_df`, `IsMacroFamily.sub_df`, `isRadialMacro_sub_df`,
  `isPhaseRegular_sub_df`);
* linearity of the operators of (9.39): `L_mic` (`Background.Lmic_sub_df`), `(I₁, I₂, −I₂)`
  (`Background.microForcing_sub_df`), the macro forcing in the macro field
  (`Background.macroForcing_FM_sub_df`), `F_M` (`Background.FM_sub_df`);
* the bilinear expansion of `N_Δ = N(F̃ᵃ, F̃ᵃ) − N(F̃ᵇ, F̃ᵇ)` into the eight pieces of §9.6
  (`Background.nonlinColl_sub_expand_df`, via the bilinear map `qBil_df`);
* `‖0‖ = 0` (`XnInner_zero_df`, `XnNorm_zero_df`, `YkNorm_zero_df`).
-/

open MeasureTheory Real Set Finset Filter
open scoped RealInnerProductSpace ContDiff ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Implosion


/-! ### Closure of the regularity classes under differences -/

/-- Negatives of regular families are regular. -/
theorem IsRegularFamily.neg_df {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g) :
    IsRegularFamily η (fun τ Y U => -g τ Y U) := by
  refine ⟨hg.1.neg, fun T α β m j => ?_⟩
  have e : ∀ τ X V, pdXV α β (fun Y U => -g τ Y U) X V = -pdXV α β (g τ) X V :=
    fun τ X V => congrFun (congrFun (Background.CrossAux.pdXV_neg α β (g τ)) X) V
  refine lt_of_le_of_lt (le_of_eq ?_) (hg.2 T α β m j)
  refine lintegral_congr fun X => lintegral_congr fun V => ?_
  rw [show (fun τ => pdXV α β (fun Y U => -g τ Y U) X V) = fun τ => -pdXV α β (g τ) X V from
    funext fun τ => e τ X V]
  simp only [iteratedDeriv_fun_neg, neg_sq]

/-- **Differences of regular families are regular.** -/
theorem IsRegularFamily.sub_df {η : ℝ} {f g : ℝ → PhaseFn} (hf : IsRegularFamily η f)
    (hg : IsRegularFamily η g) : IsRegularFamily η (fun τ Y U => f τ Y U - g τ Y U) := by
  simpa only [sub_eq_add_neg] using hf.add_rf hg.neg_df

/-- Negatives of macro families with locally uniform bounds. -/
theorem IsMacroFamilyLoc.neg_df {η : ℝ} {W : ℝ → MacroField} (h : IsMacroFamilyLoc η W) :
    IsMacroFamilyLoc η (fun τ => -W τ) := by
  refine ⟨h.1.neg, fun T n => ?_⟩
  have hdt : ∀ τ, dtW (fun τ => -W τ) τ = -dtW W τ := fun τ => funext fun Y => by
    simp only [dtW, Pi.neg_apply]; exact deriv.fun_neg
  simpa only [hdt, iteratedFDeriv_neg_apply, norm_neg] using h.2 T n

/-- **Differences of macro families with locally uniform bounds.** -/
theorem IsMacroFamilyLoc.sub_df {η : ℝ} {W W' : ℝ → MacroField} (h : IsMacroFamilyLoc η W)
    (h' : IsMacroFamilyLoc η W') : IsMacroFamilyLoc η (fun τ => W τ - W' τ) := by
  simpa only [sub_eq_add_neg] using h.add_bs h'.neg_df

/-- Differences of radial fields are radial. -/
theorem isRadialMacro_sub_df {a b : MacroField} (ha : IsRadialMacro a) (hb : IsRadialMacro b) :
    IsRadialMacro (a - b) := by
  intro R X
  simp only [Pi.sub_apply, ha R X, hb R X, Prod.fst_sub, Prod.snd_sub, map_sub]
  rfl

/-- `∂_s^j (W − W') = ∂_s^j W − ∂_s^j W'` for smooth families. -/
theorem iterDtW_sub_df {W W' : ℝ → MacroField} (h : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => W p.1 p.2))
    (h' : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => W' p.1 p.2)) (j : ℕ) (s : ℝ) :
    iterDtW j (fun τ => W τ - W' τ) s = iterDtW j W s - iterDtW j W' s := by
  funext X
  have hc : ∀ {V : ℝ → MacroField}, ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => V p.1 p.2) →
      ContDiffAt ℝ j (fun τ => V τ X) s := fun {V} hV =>
    ((hV.comp (contDiff_id.prodMk contDiff_const)).of_le (mod_cast le_top)).contDiffAt
  simp only [iterDtW, Pi.sub_apply]
  exact iteratedDeriv_fun_sub (hc h) (hc h')

/-- **Differences of macro families are macro families.** -/
theorem IsMacroFamily.sub_df {η : ℝ} {W W' : ℝ → MacroField} (h : IsMacroFamily η W)
    (h' : IsMacroFamily η W') : IsMacroFamily η (fun τ => W τ - W' τ) := by
  refine ⟨h.1.sub h'.1, fun s => ⟨isMacroRegular_sub_bs (h.2.1 s).1 (h'.2.1 s).1,
    isRadialMacro_sub_df (h.2.1 s).2 (h'.2.1 s).2⟩, fun j s hs => ?_⟩
  rw [iterDtW_sub_df h.1 h'.1]
  exact isMacroRegular_sub_bs (h.2.2 j s hs) (h'.2.2 j s hs)

/-- Differences of phase-regular functions are phase-regular. -/
theorem isPhaseRegular_sub_df {η : ℝ} {f g : PhaseFn} (hf : IsPhaseRegular η f)
    (hg : IsPhaseRegular η g) : IsPhaseRegular η (fun X V => f X V - g X V) := by
  have h := isPhaseRegular_add hf (Background.PairSplit.isPhaseRegular_const_mul hg (-1))
  have e : (fun X V => f X V - g X V) = fun X V => f X V + -1 * g X V := by
    funext X V; ring
  rw [e]; exact h

/-! ### `Q` as a bilinear map on `𝓢(ℝ³)` -/

/-- The collision operator as a bilinear map `𝓢(ℝ³) × 𝓢(ℝ³) → (ℝ³ → ℝ)`
(`CollisionOperator.add_left`, …). -/
def qBil_df (Q : CollisionOperator) : 𝓢(Vel 3, ℝ) →ₗ[ℝ] 𝓢(Vel 3, ℝ) →ₗ[ℝ] (Vel 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun φ ψ => Q.Q φ ψ)
    (fun φ₁ φ₂ ψ => Q.add_left ⟨φ₁, rfl⟩ ⟨φ₂, rfl⟩ ⟨ψ, rfl⟩)
    (fun c φ ψ => Q.smul_left c ⟨φ, rfl⟩ ⟨ψ, rfl⟩)
    (fun φ ψ₁ ψ₂ => Q.add_right ⟨φ, rfl⟩ ⟨ψ₁, rfl⟩ ⟨ψ₂, rfl⟩)
    (fun c φ ψ => Q.smul_right c ⟨φ, rfl⟩ ⟨ψ, rfl⟩)

namespace Background

/-! ### Linearity of the operators of (9.39) -/

/-- `F_M(W − W') = F_M(W) − F_M(W')`. -/
theorem FM_sub_df (B' : Background) (s : ℝ) (W W' : MacroField) (X V : Vel 3) :
    B'.FM s (W - W') X V = B'.FM s W X V - B'.FM s W' X V := by
  rw [sub_eq_add_neg, B'.FM_add, CrossAux.FM_neg]; simp only [Pi.neg_apply]; ring

/-- `T(f − g) = Tf − Tg` for smooth `f`, `g`. -/
theorem transport_sub_df (B' : Background) {f g : PhaseFn} (hf : PhaseCalc.Sm f)
    (hg : PhaseCalc.Sm g) (X V : Vel 3) :
    B'.transport (fun Y U => f Y U - g Y U) X V = B'.transport f X V - B'.transport g X V := by
  have d1 := (FMAux.contDiff_sliceX hf V).differentiable (by simp) X
  have d2 := (FMAux.contDiff_sliceX hg V).differentiable (by simp) X
  have hV : ∀ {h : PhaseFn}, PhaseCalc.Sm h → DifferentiableAt ℝ (h X) V := fun {h} hh =>
    ((hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) V
  simp only [transport]
  rw [fderiv_fun_sub d1 d2, show (fun U => f X U - g X U) = f X - g X from rfl,
    fderiv_sub (hV hf) (hV hg)]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

/-- `L_M(f − g) = L_M f − L_M g` when the slices `f(X, ·)`, `g(X, ·)` are Schwartz. -/
theorem linColl_sub_df (B' : Background) (Q : CollisionOperator) (s : ℝ) {f g : PhaseFn}
    (hf : ∀ X, IsSchwartzFn (f X)) (hg : ∀ X, IsSchwartzFn (g X)) (X V : Vel 3) :
    B'.linColl Q s (fun Y U => f Y U - g Y U) X V =
      B'.linColl Q s f X V - B'.linColl Q s g X V := by
  obtain ⟨φ, hφ⟩ := B'.isSchwartzFn_sqrtM1_mul s X (hf X)
  obtain ⟨ψ, hψ⟩ := B'.isSchwartzFn_sqrtM1_mul s X (hg X)
  obtain ⟨μ, hμ⟩ := B'.isSchwartzFn_M s X
  have e : (fun W => √(B'.M1 s X W) * (f X W - g X W)) = ⇑(φ - ψ) := by
    funext W; simp only [sub_apply, hφ, hψ]; ring
  have k1 : Q.Q (B'.M s X) ⇑(φ - ψ) = Q.Q (B'.M s X) φ - Q.Q (B'.M s X) ψ := by
    rw [← hμ]; exact map_sub (qBil_df Q μ) φ ψ
  have k2 : Q.Q ⇑(φ - ψ) (B'.M s X) = Q.Q φ (B'.M s X) - Q.Q ψ (B'.M s X) := by
    rw [← hμ]; exact LinearMap.map_sub₂ (qBil_df Q) φ ψ μ
  simp only [linColl]
  rw [e, k1, k2, hφ, hψ]
  simp only [Pi.sub_apply]
  ring

/-- **`L_mic` is linear** on phase-regular functions (`s ≥ 0`). -/
theorem Lmic_sub_df (B' : Background) (Q : CollisionOperator) (Wt : SpatialWeight) {η : ℝ}
    {f g : PhaseFn} (hf : IsPhaseRegular η f) (hg : IsPhaseRegular η g) (ε₀ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) (X V : Vel 3) :
    B'.Lmic Q ε₀ s (fun Y U => f Y U - g Y U) X V =
      B'.Lmic Q ε₀ s f X V - B'.Lmic Q ε₀ s g X V := by
  have hP : ∀ {h : PhaseFn}, IsPhaseRegular η h → IsPhaseRegular η
      (fun Y W => freeTransport h Y W - B'.dMtilde s Y W * h Y W) := fun {h} hh =>
    isPhaseRegular_sub_df (PairSplit.isPhaseRegular_freeTransport hh)
      (PairSplit.isPhaseRegular_dMtilde_mul B' Wt hh hs)
  have e : (fun Y W => freeTransport (fun Y U => f Y U - g Y U) Y W -
      B'.dMtilde s Y W * (f Y W - g Y W)) = fun Y W =>
      (freeTransport f Y W - B'.dMtilde s Y W * f Y W) -
        (freeTransport g Y W - B'.dMtilde s Y W * g Y W) := by
    funext Y W; rw [TopIBP.ft_sub hf.1 hg.1]; ring
  simp only [Lmic]
  rw [e, PairSplit.projMacro_sub B' (hP hf) (hP hg), linColl_sub_df B' Q s hf.schwartzFn
    hg.schwartzFn, transport_sub_df B' hf.1 hg.1]
  ring

/-- The moments `μᵢ` of `V·∇_X(M₁^{1/2}g)` are linear in `g`. -/
theorem muMom_sub_df (B : Background) (Wt : SpatialWeight) {B' : Background}
    (hB : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {f g : PhaseFn} (hf : IsPhaseRegular η f)
    (hg : IsPhaseRegular η g) (i : Fin 5) (X : Vel 3) :
    CrossAux.muMom B' s (fun Y U => f Y U - g Y U) i X =
      CrossAux.muMom B' s f i X - CrossAux.muMom B' s g i X := by
  have hM := FMAux.sm_sqrtM1 B' s
  have e : ∀ V, freeTransport (fun Y W => √(B'.M1 s Y W) * (f Y W - g Y W)) X V =
      freeTransport (fun Y W => √(B'.M1 s Y W) * f Y W) X V -
        freeTransport (fun Y W => √(B'.M1 s Y W) * g Y W) X V := fun V => by
    rw [← TopIBP.ft_sub
      (show PhaseCalc.Sm (fun Y W => √(B'.M1 s Y W) * f Y W) from hM.mul hf.1)
      (show PhaseCalc.Sm (fun Y W => √(B'.M1 s Y W) * g Y W) from hM.mul hg.1)]
    congr 1; funext Y W; ring
  unfold CrossAux.muMom
  rw [← integral_sub (CrossAux.integrable_ft_P B Wt hB hs hf i X)
    (CrossAux.integrable_ft_P B Wt hB hs hg i X)]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only [e]
  ring

/-- **`(−I₁, −I₂, I₂)` is linear** on phase-regular functions (`s ≥ 0`). -/
theorem microForcing_sub_df (B : Background) (Wt : SpatialWeight) {B' : Background}
    (hB : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {f g : PhaseFn} (hf : IsPhaseRegular η f)
    (hg : IsPhaseRegular η g) :
    B'.microForcing s (fun Y U => f Y U - g Y U) =
      B'.microForcing s f - B'.microForcing s g := by
  have hd := isPhaseRegular_sub_df hf hg
  have hmu := fun i X => muMom_sub_df B Wt hB hs hf hg i X
  have h2 : ∀ X, B'.momentI2 s (fun Y U => f Y U - g Y U) X =
      B'.momentI2 s f X - B'.momentI2 s g X := fun X => by
    rw [CrossAux.momentI2_eq B Wt hB hs hd, CrossAux.momentI2_eq B Wt hB hs hf,
      CrossAux.momentI2_eq B Wt hB hs hg, hmu, hmu]
    ring
  have h1 : ∀ X, B'.momentI1 s (fun Y U => f Y U - g Y U) X =
      B'.momentI1 s f X - B'.momentI1 s g X := fun X => by
    ext j
    obtain ⟨i, hi⟩ : ∃ i : Fin 5, ∀ v : Vel 3, refPoly i v = √kappa * v j := by
      fin_cases j
      · exact ⟨1, fun v => rfl⟩
      · exact ⟨2, fun v => rfl⟩
      · exact ⟨3, fun v => rfl⟩
    rw [PiLp.sub_apply, CrossAux.momentI1_eq B Wt hB hs hd X j i hi,
      CrossAux.momentI1_eq B Wt hB hs hf X j i hi, CrossAux.momentI1_eq B Wt hB hs hg X j i hi,
      hmu]
    ring
  funext X
  simp only [microForcing, Pi.sub_apply, h1, h2, Prod.mk_sub_mk]
  congr 1
  · abel
  · congr 1; ring

/-- **The macro forcing is linear in the macro field**:
`P_m[…F_M(W)] − P_m[…F_M(W')] = P_m[…F_M(W − W')]` for smooth `W`, `W'`. -/
theorem macroForcing_FM_sub_df (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s)
    {W W' : MacroField} (hW : ContDiff ℝ ∞ W) (hW' : ContDiff ℝ ∞ W') (X V : Vel 3) :
    B'.macroForcing s (B'.FM s W) X V - B'.macroForcing s (B'.FM s W') X V =
      B'.macroForcing s (B'.FM s (W - W')) X V := by
  have h := congrFun (congrFun (B'.macroForcing_FM_add_lw Wt hs hW'
    (show ContDiff ℝ ∞ (W - W') from hW.sub hW')) X) V
  rw [add_sub_cancel] at h
  rw [h]; ring

/-! ### The bilinear expansion of `N_Δ` -/

/-- `N(f, g)` through the bilinear map `qBil_df`, given Schwartz representatives of the weighted
slices. -/
theorem nonlinColl_eq_qBil_df (B' : Background) (Q : CollisionOperator) (s : ℝ) {f g : PhaseFn}
    (X V : Vel 3) (φ ψ : 𝓢(Vel 3, ℝ)) (hφ : ∀ W, φ W = √(B'.M1 s X W) * f X W)
    (hψ : ∀ W, ψ W = √(B'.M1 s X W) * g X W) :
    B'.nonlinColl Q s f g X V = (√(B'.M1 s X V))⁻¹ * qBil_df Q φ ψ V := by
  have e1 : (fun W => √(B'.M1 s X W) * f X W) = ⇑φ := funext fun W => (hφ W).symm
  have e2 : (fun W => √(B'.M1 s X W) * g X W) = ⇑ψ := funext fun W => (hψ W).symm
  simp only [nonlinColl, e1, e2]
  rfl

/-- **The expansion of `N_Δ`** (BCGJVY §9.6, "Estimates of nonlinear terms"): with
`F̃ᵃ = a + A`, `F̃ᵇ = b + B_M`, `a = b + d`, `A = B_M + D` (`d = F̃_{Δ,m}`, `D = F̃_{Δ,M}`),
`N(F̃ᵃ, F̃ᵃ) − N(F̃ᵇ, F̃ᵇ) = N(d, a) + N(d, A) + N(D, a) + N(D, A) + N(b, d) + N(b, D) +
N(B_M, d) + N(B_M, D)`, for Schwartz slices of `b`, `d`, `B_M`, `D` at `X`. -/
theorem nonlinColl_sub_expand_df (B' : Background) (Q : CollisionOperator) (s : ℝ)
    {a A b BM d D : PhaseFn} (X V : Vel 3) (hb : IsSchwartzFn (b X)) (hd : IsSchwartzFn (d X))
    (hBM : IsSchwartzFn (BM X)) (hD : IsSchwartzFn (D X)) (ha : ∀ W, a X W = b X W + d X W)
    (hA : ∀ W, A X W = BM X W + D X W) :
    B'.nonlinColl Q s (fun Y U => a Y U + A Y U) (fun Y U => a Y U + A Y U) X V -
        B'.nonlinColl Q s (fun Y U => b Y U + BM Y U) (fun Y U => b Y U + BM Y U) X V =
      B'.nonlinColl Q s d a X V + B'.nonlinColl Q s d A X V + B'.nonlinColl Q s D a X V +
        B'.nonlinColl Q s D A X V + B'.nonlinColl Q s b d X V + B'.nonlinColl Q s b D X V +
        B'.nonlinColl Q s BM d X V + B'.nonlinColl Q s BM D X V := by
  obtain ⟨φb, hφb⟩ := B'.isSchwartzFn_sqrtM1_mul s X hb
  obtain ⟨φd, hφd⟩ := B'.isSchwartzFn_sqrtM1_mul s X hd
  obtain ⟨φB, hφB⟩ := B'.isSchwartzFn_sqrtM1_mul s X hBM
  obtain ⟨φD, hφD⟩ := B'.isSchwartzFn_sqrtM1_mul s X hD
  have pb : ∀ W, φb W = √(B'.M1 s X W) * b X W := fun W => congrFun hφb W
  have pd : ∀ W, φd W = √(B'.M1 s X W) * d X W := fun W => congrFun hφd W
  have pB : ∀ W, φB W = √(B'.M1 s X W) * BM X W := fun W => congrFun hφB W
  have pD : ∀ W, φD W = √(B'.M1 s X W) * D X W := fun W => congrFun hφD W
  have pa : ∀ W, (φb + φd) W = √(B'.M1 s X W) * a X W := fun W => by
    rw [add_apply, pb, pd, ha]; ring
  have pA : ∀ W, (φB + φD) W = √(B'.M1 s X W) * A X W := fun W => by
    rw [add_apply, pB, pD, hA]; ring
  have paA : ∀ W, (φb + φd + (φB + φD)) W = √(B'.M1 s X W) * (a X W + A X W) := fun W => by
    rw [add_apply, pa, pA]; ring
  have pbB : ∀ W, (φb + φB) W = √(B'.M1 s X W) * (b X W + BM X W) := fun W => by
    rw [add_apply, pb, pB]; ring
  rw [nonlinColl_eq_qBil_df B' Q s X V _ _ paA paA, nonlinColl_eq_qBil_df B' Q s X V _ _ pbB pbB,
    nonlinColl_eq_qBil_df B' Q s X V _ _ pd pa, nonlinColl_eq_qBil_df B' Q s X V _ _ pd pA,
    nonlinColl_eq_qBil_df B' Q s X V _ _ pD pa, nonlinColl_eq_qBil_df B' Q s X V _ _ pD pA,
    nonlinColl_eq_qBil_df B' Q s X V _ _ pb pd, nonlinColl_eq_qBil_df B' Q s X V _ _ pb pD,
    nonlinColl_eq_qBil_df B' Q s X V _ _ pB pd, nonlinColl_eq_qBil_df B' Q s X V _ _ pB pD]
  simp only [map_add, LinearMap.add_apply, Pi.add_apply]
  ring

end Background

/-! ### Norms of `0` -/

/-- `⟨0, 0⟩_{X^{2m}_η} = 0`. -/
theorem XnInner_zero_df (Wt : SpatialWeight) (m : ℕ) (η ϖ : ℝ) :
    XnInner Wt (2 * m) η ϖ 0 0 = 0 := by
  have h := XnInner_smul_bs Wt m η ϖ 0 (W := 0) contDiff_const
  rw [smul_zero] at h
  rw [h]; ring

/-- `‖0‖_{X^{2m}_η} = 0`. -/
theorem XnNorm_zero_df (Wt : SpatialWeight) (m : ℕ) (η ϖ : ℝ) :
    XnNorm Wt (2 * m) η ϖ 0 = 0 := by
  rw [XnNorm, XnInner_zero_df, Real.sqrt_zero]

/-- `‖0‖_{Y^k_η} = 0`. -/
theorem YkNorm_zero_df (B' : Background) (Wt : SpatialWeight) (s ν : ℝ) (k : ℕ) (η : ℝ) :
    B'.YkNorm Wt s ν k η 0 = 0 := by
  simp [Background.YkNorm, Background.YkNormSq, B'.Dab_zero_fn_ml, YNormSq]

end KineticTheory.Implosion

end
