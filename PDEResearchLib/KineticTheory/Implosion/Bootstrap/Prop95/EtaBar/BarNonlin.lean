import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarForcing
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.LinBasis
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.FMBounds

/-!
# Proposition 9.5, (9.66): splitting the micro pairing along the micro equation

Part of `KineticTheory/Implosion/Bootstrap.lean`, used for `boot_bar_deriv_bs`
(`Prop95Bar.lean`). BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981, §9.5.

Along the micro equation of (9.39),
`∂_sF̃_m − L_mic F̃_m = −P_m[(V·∇_X + 2d_M + d̃_M)F̃_M] + ε_s⁻¹N(F̃, F̃) − P_m[M₁^{−1/2}E_M]`
with `F̃ = F̃_m + F̃_M`; the pairing `⟨·, F̃_m⟩_{Y^k_η}` of the right side splits into the
pairings of `P_m[V·∇_X F̃_M]`, `P_m[(2d_M + d̃_M)F̃_M]`, the four bilinear pieces
`N(F̃_m, F̃_m)`, `N(F̃_m, F̃_M)`, `N(F̃_M, F̃_m)`, `N(F̃_M, F̃_M)` and the error forcing
(`bar_micro_split_bs`). The linearity of the pairing needs each piece to be smooth with finite
`Y_η` norms of all `D_{a,b}` (`Background.YLin`); for the forcing terms this is
`BarForcing.lean`, for the nonlinear pieces it is the joint smoothness of `N` in `(X, V)` and its
weighted bounds, and the expansion of `N(F̃, F̃)` uses the bilinearity of `Q` on Schwartz slices:
these are the hypotheses `hN`, `hexp` of `bar_micro_split_bs`.
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


open Background in
/-- **The splitting of the micro pairing** along the micro equation of (9.39), at one time `s`
(`g = F̃_m(s)`, `F̃_M = F_M(W)`): given the regularity of the four nonlinear pieces (`hN`) and the
expansion of `N(F̃, F̃)` (`hexp`),
`⟨∂_sF̃_m − L_mic F̃_m, F̃_m⟩ = −⟨P_m[V·∇_X F̃_M], F̃_m⟩ − ⟨P_m[(2d_M + d̃_M)F̃_M], F̃_m⟩ +
ε_s⁻¹Σ⟨N(·,·), F̃_m⟩ − ⟨P_m[M₁^{−1/2}E_M], F̃_m⟩` (all in `Y^k_η`, `η ≤ η̄`). -/
theorem bar_micro_split_bs {B : Background} (Q : CollisionOperator) (Wt : SpatialWeight)
    {B' : Background} (hB : B.Sibling B') {ε₀ s : ℝ} (hs : 0 ≤ s) (ν : ℝ) (k : ℕ) {η : ℝ}
    (hη : η ≤ etaBar B.r) {Fm : ℝ → PhaseFn} (hg : IsPhaseRegular η (Fm s)) {W : MacroField}
    (hW : IsMacroRegular η W)
    (hder : ∀ X V, HasDerivAt (fun τ => Fm τ X V)
      (B'.Lmic Q ε₀ s (Fm s) X V - B'.macroForcing s (B'.FM s W) X V +
        (B'.eps Q ε₀ s)⁻¹ * B'.nonlinColl Q s (fun Y U => Fm s Y U + B'.FM s W Y U)
          (fun Y U => Fm s Y U + B'.FM s W Y U) X V - B'.errorForcing s X V) s)
    (hN : YLin B' Wt s η (B'.nonlinColl Q s (Fm s) (Fm s)) ∧
      YLin B' Wt s η (B'.nonlinColl Q s (Fm s) (B'.FM s W)) ∧
      YLin B' Wt s η (B'.nonlinColl Q s (B'.FM s W) (Fm s)) ∧
      YLin B' Wt s η (B'.nonlinColl Q s (B'.FM s W) (B'.FM s W)))
    (hexp : ∀ X V, B'.nonlinColl Q s (fun Y U => Fm s Y U + B'.FM s W Y U)
        (fun Y U => Fm s Y U + B'.FM s W Y U) X V =
      B'.nonlinColl Q s (Fm s) (Fm s) X V + (B'.nonlinColl Q s (Fm s) (B'.FM s W) X V +
        (B'.nonlinColl Q s (B'.FM s W) (Fm s) X V +
          B'.nonlinColl Q s (B'.FM s W) (B'.FM s W) X V))) :
    B'.YkInner Wt s ν k η
        (fun X V => deriv (fun τ => Fm τ X V) s - B'.Lmic Q ε₀ s (Fm s) X V) (Fm s) =
      -B'.YkInner Wt s ν k η (B'.projMicro s (freeTransport (B'.FM s W))) (Fm s) -
        B'.YkInner Wt s ν k η (B'.projMicro s fun X V =>
          (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) (Fm s) +
        (B'.eps Q ε₀ s)⁻¹ * (B'.YkInner Wt s ν k η (B'.nonlinColl Q s (Fm s) (Fm s)) (Fm s) +
          B'.YkInner Wt s ν k η (B'.nonlinColl Q s (Fm s) (B'.FM s W)) (Fm s) +
          B'.YkInner Wt s ν k η (B'.nonlinColl Q s (B'.FM s W) (Fm s)) (Fm s) +
          B'.YkInner Wt s ν k η (B'.nonlinColl Q s (B'.FM s W) (B'.FM s W)) (Fm s)) -
        B'.YkInner Wt s ν k η (B'.errorForcing s) (Fm s) := by
  obtain ⟨s1, s2, y1, y2, hmf⟩ := CrossAux.macroForcing_pieces_bs B' Wt hs hW
  set f₁ := B'.projMicro s (freeTransport (B'.FM s W))
  set f₂ := B'.projMicro s fun X V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V
  set N₁ := B'.nonlinColl Q s (Fm s) (Fm s)
  set N₂ := B'.nonlinColl Q s (Fm s) (B'.FM s W)
  set N₃ := B'.nonlinColl Q s (B'.FM s W) (Fm s)
  set N₄ := B'.nonlinColl Q s (B'.FM s W) (B'.FM s W)
  set e := B'.errorForcing s
  set c := (B'.eps Q ε₀ s)⁻¹
  obtain ⟨h1, h2, h3, h4⟩ := hN
  have hf₁ : YLin B' Wt s η f₁ := ⟨s1, y1⟩
  have hf₂ : YLin B' Wt s η f₂ := ⟨s2, y2⟩
  have he : YLin B' Wt s η e :=
    ⟨B'.sm_errorForcing_ml s, fun a b => B.yfin_errorForcing_bs Wt hη a b B' hB s hs⟩
  -- the first argument
  set NS : PhaseFn := fun X V => N₁ X V + (N₂ X V + (N₃ X V + N₄ X V))
  have hNS : YLin B' Wt s η NS := h1.add (h2.add (h3.add h4))
  set A : PhaseFn := fun X V => (-1) * f₁ X V
  set Bf : PhaseFn := fun X V => (-1) * f₂ X V
  set C : PhaseFn := fun X V => c * NS X V
  set D : PhaseFn := fun X V => (-1) * e X V
  have hA : YLin B' Wt s η A := hf₁.const_mul _
  have hBf : YLin B' Wt s η Bf := hf₂.const_mul _
  have hC : YLin B' Wt s η C := hNS.const_mul _
  have hD : YLin B' Wt s η D := he.const_mul _
  have hfun : (fun X V => deriv (fun τ => Fm τ X V) s - B'.Lmic Q ε₀ s (Fm s) X V) =
      fun X V => A X V + (Bf X V + (C X V + D X V)) := by
    funext X V
    rw [(hder X V).deriv, hexp X V, hmf]
    simp only [A, Bf, C, D, NS]
    ring
  rw [hfun, YkInner_add_bs B' Wt hs ν k hA (hBf.add (hC.add hD)) hg,
    YkInner_add_bs B' Wt hs ν k hBf (hC.add hD) hg, YkInner_add_bs B' Wt hs ν k hC hD hg,
    YkInner_const_mul_bs B' Wt s ν k η hf₁.1, YkInner_const_mul_bs B' Wt s ν k η hf₂.1,
    YkInner_const_mul_bs B' Wt s ν k η hNS.1, YkInner_const_mul_bs B' Wt s ν k η he.1,
    YkInner_add_bs B' Wt hs ν k h1 (h2.add (h3.add h4)) hg,
    YkInner_add_bs B' Wt hs ν k h2 (h3.add h4) hg, YkInner_add_bs B' Wt hs ν k h3 h4 hg]
  ring

/-! ### The nonlinear pieces -/

/-- `P_M F_M(W) = F_M(W)`. -/
theorem Background.projMacro_FM_bs (B' : Background) (s : ℝ) (W : MacroField) :
    B'.projMacro s (B'.FM s W) = B'.FM s W := by
  funext X V
  unfold Background.projMacro
  simp only [B'.pairV_FM]
  rw [B'.FM_eq_sum]

/-- **Bilinear expansion of `N(f + g, f + g)`** when the slices `M₁^{1/2}f(X, ·)`,
`M₁^{1/2}g(X, ·)` are Schwartz (`CollisionOperator.add_left`, `add_right`). -/
theorem Background.nonlinColl_add_add_bs (B' : Background) (Q : CollisionOperator) (s : ℝ)
    {f g : PhaseFn} (hf : ∀ X, IsSchwartzFn (fun V => √(B'.M1 s X V) * f X V))
    (hg : ∀ X, IsSchwartzFn (fun V => √(B'.M1 s X V) * g X V)) (X V : Vel 3) :
    B'.nonlinColl Q s (fun Y U => f Y U + g Y U) (fun Y U => f Y U + g Y U) X V =
      B'.nonlinColl Q s f f X V + (B'.nonlinColl Q s f g X V +
        (B'.nonlinColl Q s g f X V + B'.nonlinColl Q s g g X V)) := by
  set u : Vel 3 → ℝ := fun W => √(B'.M1 s X W) * f X W
  set v : Vel 3 → ℝ := fun W => √(B'.M1 s X W) * g X W
  have hu := hf X
  have hv := hg X
  have e : (fun W => √(B'.M1 s X W) * (f X W + g X W)) = u + v := by
    funext W; simp only [u, v, Pi.add_apply]; ring
  unfold Background.nonlinColl
  rw [e, Q.add_left hu hv (IsSchwartzFn.add_lb hu hv), Q.add_right hu hu hv,
    Q.add_right hv hu hv]
  simp only [Pi.add_apply]
  ring

/-- **The slices of a phase-regular function are Schwartz after the Gaussian weight**:
`M₁^{1/2}g(X, ·) ∈ 𝓢` for `g ∈ IsPhaseRegular η`, `s ≥ 0` (from C20's
`IsPhaseRegular.isSchwartzFamily`, `isSchwartzFamily_sqrtM1_mul`). Used for the bilinear expansion
of `N(F̃_m + F̃_M, F̃_m + F̃_M)` (`nonlinColl_add_add_bs`). -/
theorem Background.isSchwartzFn_sqrtM1_mul_of_phaseRegular_bs (B' : Background)
    (Wt : SpatialWeight) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) {s : ℝ} (hs : 0 ≤ s)
    (X : Vel 3) : IsSchwartzFn (fun V => √(B'.M1 s X V) * g X V) :=
  (B'.isSchwartzFamily_sqrtM1_mul Wt hs hg.isSchwartzFamily).isSchwartzFn X

/-- **Finite `Y_η` norms of the weighted derivatives of `N(f, g)`** for phase-regular `f`, `g`
(here `F̃_m(s)` and `F_M(W)`), at the weight `η̄`. `N(f, g) = M₁^{−1/2}Q(M₁^{1/2}f, M₁^{1/2}g)`
carries the growing factor `M₁^{−1/2}`, so this needs the interface field
`CollisionOperator.gamma_continuous` (added 2026-11-17); proved from C24's
`YNormSq_Dab_nonlinColl_lt_top` (`Calculus/CollisionWeighted.lean`, weight condition
`η̄ ≤ 2η̄ + 3`, i.e. `η̄ ≥ −3`). -/
theorem Background.yfin_nonlinColl_bs {B : Background} (Q : CollisionOperator)
    (Wt : SpatialWeight) {B' : Background} (hB : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    {f g : PhaseFn} (hf : IsPhaseRegular (etaBar B.r) f) (hg : IsPhaseRegular (etaBar B.r) g)
    (a b : MI) : YNormSq (etaBar B.r) (B'.Dab Wt s a b (B'.nonlinColl Q s f g)) < ⊤ := by
  exact B'.YNormSq_Dab_nonlinColl_lt_top Wt Q hs hf hg
    (by have h := B.P.one_lt_r; unfold etaBar Background.r at *; linarith) a b

/-- **Regularity of the nonlinear pieces**: for phase-regular `f`, `g`, `N(f, g)` is smooth in
`(X, V)` (C20's `contDiff_nonlinColl_of_regular`) with finite `Y_{η̄}` norms of all `D_{a,b}N(f, g)`
(`yfin_nonlinColl_bs`). -/
theorem Background.nonlinColl_ylin_bs {B : Background} (Q : CollisionOperator)
    (Wt : SpatialWeight) {B' : Background} (hB : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    {f g : PhaseFn} (hf : IsPhaseRegular (etaBar B.r) f) (hg : IsPhaseRegular (etaBar B.r) g) :
    Background.YLin B' Wt s (etaBar B.r) (B'.nonlinColl Q s f g) :=
  ⟨B'.contDiff_nonlinColl_of_regular Wt Q hs hf hg, fun a b =>
    Background.yfin_nonlinColl_bs Q Wt hB hs hf hg a b⟩

end KineticTheory.Implosion
