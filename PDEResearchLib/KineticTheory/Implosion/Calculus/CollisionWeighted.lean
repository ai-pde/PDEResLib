import PDEResearchLib.KineticTheory.Implosion.Calculus.CollisionWeightedFrame
import PDEResearchLib.KineticTheory.Implosion.Calculus.ScalingTransfer

/-!
# Finite weighted norms of the collision terms `L_M g`, `N(f, g)`

Kinetic implosion framework (BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981,
(2.22a)–(2.22b)), for an abstract `Q : CollisionOperator`, at a fixed time `s ≥ 0`:

* `Background.isPhaseRegular_linColl`: `g ∈ IsPhaseRegular η ⟹ L_M g ∈ IsPhaseRegular η`;
* `Background.isPhaseRegular_nonlinColl`: `f ∈ IsPhaseRegular η₁`, `g ∈ IsPhaseRegular η₂`,
  `η ≤ η₁ + η₂ + 3` ⟹ `N(f, g) ∈ IsPhaseRegular η`;
* `Background.YNormSq_Dab_linColl_lt_top`, `Background.YNormSq_Dab_nonlinColl_lt_top`: the
  `Y_η` norms of all `D_{α,β} L_M g`, `D_{α,β} N(f, g)` are finite.

These are the hypotheses needed to split the pairings `⟨L_M g, g⟩_{Y^k}` (`Lmic_pairing_split`,
(6.7a)) and `⟨N(f, g), h⟩_{Y^k}` ((9.58a), (9.66)–(9.68)).

## Proof

In the local frame `V = Ū + C̄_s w` (translation and dilation fields of `Q`,
`rescV_nonlinColl`, `scaledLin_eq`),
`N(f, g)(X, V) = Γ̂(C̄_s^{γ+3/2} f̊, g̊)(X, V̊)` and
`L_M g(X, V) = Γ̂(µ^{1/2}, C̄_s^{γ+3} g̊)(X, V̊) + Γ̂(C̄_s^{γ+3} g̊, µ^{1/2})(X, V̊)`,
with `Γ̂(A, B)(X, w) = Γ(A(X, ·), B(X, ·))(w)` (`CollisionWeightedGamma.lean`, from
`CollisionOperator.gamma_continuous`), `f̊(X, w) = f(X, Ū + C̄_s w)`. The frame changes preserve
phase regularity at fixed `s` (`CollisionWeightedFrame.lean`); one factor of `Γ̂` is estimated in
`sup` (`supReg_of_regular`, gaining `⟨X⟩³`, `CollisionWeightedSobolev.lean`), the other in
`L²(⟨X⟩^{η} dX)`.

The condition `η ≤ η₁ + η₂ + 3` is sharp in general for `η₁ = η₂ = η`: it fails for `η < −3`
(take `|f(X, ·)|² ≍ ⟨X⟩^{−η−3−ε}`).
-/

open MeasureTheory Set Finset
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_le_one_add bracket_pos bracket_pow_nonneg)

namespace CollWt

open PhaseCalc

/-! ### Sums and the constant factor `µ^{1/2}` -/

/-- A Schwartz function, constant in `X`, is in `SupReg 0`. -/
theorem supReg_const {φ : Vel 3 → ℝ} (hφ : IsSchwartzFn φ) :
    SupReg 0 (fun (_ : Vel 3) w => φ w) := by
  obtain ⟨ψ, rfl⟩ := hφ
  have hψ : ContDiff ℝ ∞ ψ := ψ.smooth ⊤
  have hS : Sm (fun (_ : Vel 3) w => ψ w) := by
    show ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ψ q.2)
    exact hψ.comp contDiff_snd
  refine ⟨hS, fun α β m => ?_⟩
  set n := α.abs + β.abs
  obtain ⟨C₀, hC₀0, hC₀⟩ := ψ.decay 0 n
  obtain ⟨C₁, hC₁0, hC₁⟩ := ψ.decay m n
  refine ⟨(2 ^ m * (C₀ + C₁)) * C₀, fun X w => ?_⟩
  have hJX := bracket_pos X
  -- the rescaled function does not depend on `q₁`
  have hD : |bracket X ^ α.abs * pdXV α β (fun (_ : Vel 3) w => ψ w) X w| ≤
      ‖iteratedFDeriv ℝ n ψ w‖ := by
    have h1 := abs_le_sDs hS α β (bracket X) 1 X w
    rw [one_pow, mul_one] at h1
    refine h1.trans ?_
    unfold sDs
    have e : jt (resc X w (bracket X) 1 fun (_ : Vel 3) w => ψ w) =
        (fun v => ψ (w + v)) ∘ ContinuousLinearMap.snd ℝ (Vel 3) (Vel 3) := by
      funext q; simp [jt, resc]
    have hcd : ContDiff ℝ ∞ (fun v => ψ (w + v)) := hψ.comp (contDiff_const.add contDiff_id)
    rw [e, (ContinuousLinearMap.snd ℝ (Vel 3) (Vel 3)).iteratedFDeriv_comp_right hcd 0
      (i := n) (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_zero]
    rw [iteratedFDeriv_comp_add_left, add_zero]
    refine mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_)
    exact ContinuousLinearMap.norm_snd_le ℝ _ _
  have hN0 := norm_nonneg (iteratedFDeriv ℝ n ψ w)
  have h0 := hC₀ w
  rw [pow_zero, one_mul] at h0
  have h1 := hC₁ w
  have hJ : bracket w ^ m ≤ 2 ^ m * (1 + ‖w‖ ^ m) := by
    calc bracket w ^ m ≤ (1 + ‖w‖) ^ m :=
          pow_le_pow_left₀ (bracket_pos w).le (bracket_le_one_add w) m
      _ ≤ 2 ^ m * (1 ^ m + ‖w‖ ^ m) := add_pow_le_two_pow zero_le_one (norm_nonneg w) m
      _ = _ := by rw [one_pow]
  have hJN : bracket w ^ m * ‖iteratedFDeriv ℝ n ψ w‖ ≤ 2 ^ m * (C₀ + C₁) := by
    calc bracket w ^ m * ‖iteratedFDeriv ℝ n ψ w‖ ≤ 2 ^ m * (1 + ‖w‖ ^ m) *
          ‖iteratedFDeriv ℝ n ψ w‖ := mul_le_mul_of_nonneg_right hJ hN0
      _ = 2 ^ m * (‖iteratedFDeriv ℝ n ψ w‖ + ‖w‖ ^ m * ‖iteratedFDeriv ℝ n ψ w‖) := by ring
      _ ≤ 2 ^ m * (C₀ + C₁) := by gcongr
  have hsq : (bracket X ^ α.abs * pdXV α β (fun (_ : Vel 3) w => ψ w) X w) ^ 2 ≤
      ‖iteratedFDeriv ℝ n ψ w‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hw : bracket X ^ ((0 : ℝ) + 2 * (α.abs : ℝ)) = (bracket X ^ α.abs) ^ 2 := by
    rw [zero_add, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hJX.le]; ring_nf
  rw [hw]
  calc (bracket X ^ α.abs) ^ 2 * bracket w ^ m * pdXV α β (fun (_ : Vel 3) w => ψ w) X w ^ 2
      = bracket w ^ m * (bracket X ^ α.abs * pdXV α β (fun (_ : Vel 3) w => ψ w) X w) ^ 2 := by ring
    _ ≤ bracket w ^ m * ‖iteratedFDeriv ℝ n ψ w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (bracket_pow_nonneg _ _)
    _ = (bracket w ^ m * ‖iteratedFDeriv ℝ n ψ w‖) * ‖iteratedFDeriv ℝ n ψ w‖ := by ring
    _ ≤ (2 ^ m * (C₀ + C₁)) * C₀ := mul_le_mul hJN h0 hN0 (by positivity)

/-! ### `Γ` and scalar factors -/

/-- If `a` is a Schwartz function and `b` is a Schwartz function, then `Q.refGamma (fun w => c * a
w) b v` equals `c * Q.refGamma a b v`. -/
theorem refGamma_const_mul_left (Q : CollisionOperator) {a b : Vel 3 → ℝ} (ha : IsSchwartzFn a)
    (hb : IsSchwartzFn b) (c : ℝ) (v : Vel 3) :
    Q.refGamma (fun w => c * a w) b v = c * Q.refGamma a b v := by
  have hA := isSchwartzFn_sqrt_mu_mul ha
  have hB := isSchwartzFn_sqrt_mu_mul hb
  have e : (fun w => √(mu w) * (c * a w)) = c • fun w => √(mu w) * a w := by
    funext w; simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [CollisionOperator.refGamma]
  rw [e, Q.smul_left c hA hB]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- If `a` is a Schwartz function and `b` is a Schwartz function, then `Q.refGamma a (fun w => c *
b w) v` equals `c * Q.refGamma a b v`. -/
theorem refGamma_const_mul_right (Q : CollisionOperator) {a b : Vel 3 → ℝ} (ha : IsSchwartzFn a)
    (hb : IsSchwartzFn b) (c : ℝ) (v : Vel 3) :
    Q.refGamma a (fun w => c * b w) v = c * Q.refGamma a b v := by
  have hA := isSchwartzFn_sqrt_mu_mul ha
  have hB := isSchwartzFn_sqrt_mu_mul hb
  have e : (fun w => √(mu w) * (c * b w)) = c • fun w => √(mu w) * b w := by
    funext w; simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [CollisionOperator.refGamma]
  rw [e, Q.smul_right c hA hB]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- `Q.refLin h v` equals `Q.refGamma (fun w => √(mu w)) h v + Q.refGamma h (fun w => √(mu w)) v`.
-/
theorem refLin_eq (Q : CollisionOperator) (h : Vel 3 → ℝ) (v : Vel 3) :
    Q.refLin h v = Q.refGamma (fun w => √(mu w)) h v + Q.refGamma h (fun w => √(mu w)) v := by
  have e : (fun w => √(mu w) * √(mu w)) = mu := by
    funext w; exact Real.mul_self_sqrt (maxwellian_pos one_pos (by norm_num) w).le
  simp only [CollisionOperator.refLin, CollisionOperator.refGamma, e]
  ring

end CollWt

namespace Background

open CollWt

variable (B : Background) (Wt : SpatialWeight) (Q : CollisionOperator)

/-- `N(f, g)` in the local frame: `N(f, g)(X, V) = Γ̂(C̄_s^{γ+3/2} f̊, g̊)(X, V̊)`. -/
theorem nonlinColl_eq_gHat (s : ℝ) {f g : PhaseFn} (hf : ∀ X, IsSchwartzFn (f X))
    (hg : ∀ X, IsSchwartzFn (g X)) (X V : Vel 3) :
    B.nonlinColl Q s f g X V = gHat Q
      (fun X w => B.Cs s X ^ (Q.γ + 3 - 3 / 2) * f X (B.Ubar X + B.Cs s X • w))
      (fun X w => B.Cs s X ^ (0 : ℝ) * g X (B.Ubar X + B.Cs s X • w)) X (B.Vring s X V) := by
  have hC := B.Cs_pos s X
  have h := congrFun (B.rescV_nonlinColl Q s X (hf X) (hg X)) (B.Vring s X V)
  have hV : B.Ubar X + B.Cs s X • B.Vring s X V = V :=
    VelScaling.add_smul_toRef hC.ne' V
  simp only [rescV_apply, hV] at h
  rw [h]
  have ha : IsSchwartzFn (fun w => f X (B.Ubar X + B.Cs s X • w)) := B.isSchwartzFn_rescV s X (hf X)
  have hb : IsSchwartzFn (fun w => g X (B.Ubar X + B.Cs s X • w)) := B.isSchwartzFn_rescV s X (hg X)
  have e3 := refGamma_const_mul_left Q ha hb (B.Cs s X ^ (Q.γ + 3 - 3 / 2)) (B.Vring s X V)
  simp only [gHat, Real.rpow_zero, one_mul]
  rw [e3, ← rpow_mul_sqrt_inv_pow_three hC]
  rfl

/-- `L_M g` in the local frame: `L_M g(X, V) = Γ̂(µ^{1/2}, C̄_s^{γ+3} g̊)(X, V̊) +
Γ̂(C̄_s^{γ+3} g̊, µ^{1/2})(X, V̊)`. -/
theorem linColl_eq_gHat (s : ℝ) {g : PhaseFn} (hg : ∀ X, IsSchwartzFn (g X)) (X V : Vel 3) :
    B.linColl Q s g X V =
      gHat Q (fun _ w => √(mu w)) (fun X w => B.Cs s X ^ (Q.γ + 3) * g X (B.Ubar X + B.Cs s X • w))
        X (B.Vring s X V) +
      gHat Q (fun X w => B.Cs s X ^ (Q.γ + 3) * g X (B.Ubar X + B.Cs s X • w))
        (fun _ w => √(mu w)) X (B.Vring s X V) := by
  rw [B.scaledLin_eq Q s hg X V, refLin_eq]
  have hgX : IsSchwartzFn (fun W => g X (B.Ubar X + B.Cs s X • W)) :=
    B.isSchwartzFn_rescV s X (hg X)
  simp only [gHat]
  rw [refGamma_const_mul_right Q isSchwartzFn_sqrtMu hgX, refGamma_const_mul_left Q hgX
    isSchwartzFn_sqrtMu]
  ring

include Wt in
/-- **`L_M g` is phase-regular** (BCGJVY (2.22a)), at every time `s ≥ 0`. -/
theorem isPhaseRegular_linColl {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) : IsPhaseRegular η (B.linColl Q s g) := by
  have hG := isPhaseRegular_toFrame B Wt hs (Q.γ + 3) hg
  have h1 : IsPhaseRegular η (gHat Q (fun _ w => √(mu w))
      (fun X w => B.Cs s X ^ (Q.γ + 3) * g X (B.Ubar X + B.Cs s X • w))) :=
    isPhaseRegular_gHat Q (supReg_const isSchwartzFn_sqrtMu) hG (by linarith)
  have h2 : IsPhaseRegular η (gHat Q
      (fun X w => B.Cs s X ^ (Q.γ + 3) * g X (B.Ubar X + B.Cs s X • w))
      (fun _ w => √(mu w))) :=
    isPhaseRegular_gHat' Q hG (supReg_const isSchwartzFn_sqrtMu) (by linarith)
  have h := isPhaseRegular_add (isPhaseRegular_ofFrame B Wt hs h1)
    (isPhaseRegular_ofFrame B Wt hs h2)
  have e : B.linColl Q s g = fun X V => gHat Q (fun _ w => √(mu w))
      (fun X w => B.Cs s X ^ (Q.γ + 3) * g X (B.Ubar X + B.Cs s X • w)) X (B.Vring s X V) +
      gHat Q (fun X w => B.Cs s X ^ (Q.γ + 3) * g X (B.Ubar X + B.Cs s X • w))
        (fun _ w => √(mu w)) X (B.Vring s X V) := by
    funext X V; exact B.linColl_eq_gHat Q s hg.schwartzFn X V
  rw [e]; exact h

include Wt in
/-- **`N(f, g)` is phase-regular** (BCGJVY (2.22b)), at every time `s ≥ 0`, for
`f ∈ IsPhaseRegular η₁`, `g ∈ IsPhaseRegular η₂`, `η ≤ η₁ + η₂ + 3`. -/
theorem isPhaseRegular_nonlinColl {s : ℝ} (hs : 0 ≤ s) {η₁ η₂ η : ℝ} {f g : PhaseFn}
    (hf : IsPhaseRegular η₁ f) (hg : IsPhaseRegular η₂ g) (hη : η ≤ η₁ + η₂ + 3) :
    IsPhaseRegular η (B.nonlinColl Q s f g) := by
  have hF := isPhaseRegular_toFrame B Wt hs (Q.γ + 3 - 3 / 2) hf
  have hG := supReg_of_regular (isPhaseRegular_toFrame B Wt hs 0 hg)
  have h1 := isPhaseRegular_gHat' Q hF hG (η := η) (by linarith)
  have h := isPhaseRegular_ofFrame B Wt hs h1
  have e : B.nonlinColl Q s f g = fun X V => gHat Q
      (fun X w => B.Cs s X ^ (Q.γ + 3 - 3 / 2) * f X (B.Ubar X + B.Cs s X • w))
      (fun X w => B.Cs s X ^ (0 : ℝ) * g X (B.Ubar X + B.Cs s X • w)) X (B.Vring s X V) := by
    funext X V; exact B.nonlinColl_eq_gHat Q s hf.schwartzFn hg.schwartzFn X V
  rw [e]; exact h

/-- Phase-regular functions have finite `Y_η` norms of all weighted derivatives (at `s ≥ 0`). -/
theorem YNormSq_Dab_lt_top_of_regular {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {H : PhaseFn}
    (hH : IsPhaseRegular η H) (α β : MI) : YNormSq η (B.Dab Wt s α β H) < ⊤ := by
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := Background.SpAux.phi_bounds Wt
  obtain ⟨c, Kc, hc, hCs⟩ := Cs_two_sided B hs
  set K : ℝ := max 1 Cφ ^ (2 * α.abs) * max 1 Kc ^ (2 * β.abs)
  have hK : 0 ≤ K := by positivity
  have hpt : ∀ (X : Vel 3) V, ENNReal.ofReal (bracket X ^ η) *
      ENNReal.ofReal (B.Dab Wt s α β H X V ^ 2) ≤
      ENNReal.ofReal K * ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ 0 *
        pdXV α β H X V ^ 2) := by
    intro X V
    have hJX := bracket_pos X
    have hφX := hφ X
    have hφ0 : 0 < Wt.φ X := lt_of_lt_of_le (mul_pos hcφ hJX) hφX.1
    have hC0 := B.Cs_pos s X
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hJX.le _), ← ENNReal.ofReal_mul hK]
    refine ENNReal.ofReal_le_ofReal ?_
    have e0 : Wt.φ X ^ α.abs ≤ max 1 Cφ ^ α.abs * bracket X ^ α.abs := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hφ0.le (hφX.2.1.trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) hJX.le)) _
    have e1 : (Wt.φ X ^ α.abs) ^ 2 ≤ max 1 Cφ ^ (2 * α.abs) * (bracket X ^ α.abs) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) e0 2
      calc (Wt.φ X ^ α.abs) ^ 2 ≤ (max 1 Cφ ^ α.abs * bracket X ^ α.abs) ^ 2 := this
        _ = max 1 Cφ ^ (2 * α.abs) * (bracket X ^ α.abs) ^ 2 := by ring
    have e2 : (B.Cs s X ^ β.abs) ^ 2 ≤ max 1 Kc ^ (2 * β.abs) := by
      have := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hC0.le
        ((hCs X).2.trans (le_max_right 1 Kc)) β.abs) 2
      calc (B.Cs s X ^ β.abs) ^ 2 ≤ (max 1 Kc ^ β.abs) ^ 2 := this
        _ = max 1 Kc ^ (2 * β.abs) := by ring
    have hw : bracket X ^ (η + 2 * (α.abs : ℝ)) = bracket X ^ η * (bracket X ^ α.abs) ^ 2 := by
      rw [Real.rpow_add hJX, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hJX.le]
      ring_nf
    rw [hw, pow_zero, mul_one]
    simp only [Dab]
    have hp := sq_nonneg (pdXV α β H X V)
    have hj := Real.rpow_nonneg hJX.le η
    calc bracket X ^ η * (Wt.φ X ^ α.abs * B.Cs s X ^ β.abs * pdXV α β H X V) ^ 2
        = bracket X ^ η * ((Wt.φ X ^ α.abs) ^ 2 * (B.Cs s X ^ β.abs) ^ 2 * pdXV α β H X V ^ 2) := by
          ring
      _ ≤ bracket X ^ η * ((max 1 Cφ ^ (2 * α.abs) * (bracket X ^ α.abs) ^ 2) *
            max 1 Kc ^ (2 * β.abs) * pdXV α β H X V ^ 2) := by gcongr
      _ = _ := by simp only [K]; ring
  unfold YNormSq
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (B.Dab Wt s α β H X V ^ 2)
      = ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ η) *
          ENNReal.ofReal (B.Dab Wt s α β H X V ^ 2) :=
        lintegral_congr fun X => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ X, ∫⁻ V, ENNReal.ofReal K * ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) *
          bracket V ^ 0 * pdXV α β H X V ^ 2) :=
        lintegral_mono fun X => lintegral_mono fun V => hpt X V
    _ = ENNReal.ofReal K * ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) *
          bracket V ^ 0 * pdXV α β H X V ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun X => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hH.2 α β 0)

/-- **Finite `Y_η` norms of `D_{α,β} L_M g`** (`s ≥ 0`, `g ∈ IsPhaseRegular η`). -/
theorem YNormSq_Dab_linColl_lt_top {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn}
    (hg : IsPhaseRegular η g) (α β : MI) : YNormSq η (B.Dab Wt s α β (B.linColl Q s g)) < ⊤ :=
  B.YNormSq_Dab_lt_top_of_regular Wt hs (B.isPhaseRegular_linColl Wt Q hs hg) α β

/-- **Finite `Y_η` norms of `D_{α,β} N(f, g)`** (`s ≥ 0`, `f ∈ IsPhaseRegular η₁`,
`g ∈ IsPhaseRegular η₂`, `η ≤ η₁ + η₂ + 3`). -/
theorem YNormSq_Dab_nonlinColl_lt_top {s : ℝ} (hs : 0 ≤ s) {η₁ η₂ η : ℝ} {f g : PhaseFn}
    (hf : IsPhaseRegular η₁ f) (hg : IsPhaseRegular η₂ g) (hη : η ≤ η₁ + η₂ + 3) (α β : MI) :
    YNormSq η (B.Dab Wt s α β (B.nonlinColl Q s f g)) < ⊤ :=
  B.YNormSq_Dab_lt_top_of_regular Wt hs (B.isPhaseRegular_nonlinColl Wt Q hs hf hg hη) α β

end Background

end KineticTheory.Implosion
