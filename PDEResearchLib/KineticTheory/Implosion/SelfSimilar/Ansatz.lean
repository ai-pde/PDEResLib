import PDEResearchLib.KineticTheory.Implosion.CollisionInterface
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Self-similar ansatz and background (BCGJVY §2.1–2.2)

Part of `KineticTheory/Implosion/SelfSimilar.lean` (see there for the overview). The kinetic
equation and its self-similar form (`IsKineticSolution`, `IsSelfSimilarSolution`, `ssLift`,
`collision_rescale`, `isKineticSolution_of_selfSimilar`), the exponents (`omega`, `etaBar`,
`critical_scaling`), and the background profile (`Background`, `Rs`, `Cs`, `rhoS`, `thetaS`,
`Ubar`, `Vring`, `M1`, `M`).
-/

open PDEResLib (bracket)
open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion

/-! ### The kinetic equation and its self-similar form -/

/-- `f` is a smooth classical solution of `∂ₜf + v·∇ₓf = ε₀⁻¹ Q(f, f)` on `[0, T)` (BCGJVY (1.1)
for an abstract `Q`; for Landau it is `Landau.IsLandauSolution` without positivity). -/
def IsKineticSolution (Q : CollisionOperator) (ε₀ T : ℝ) (f : ℝ → Vel 3 → Vel 3 → ℝ) : Prop :=
  (∀ t ∈ Ico 0 T, ∀ x, IsSchwartzFn (f t x)) ∧
  (∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => f t p.1 p.2)) ∧
  ∀ t ∈ Ioo 0 T, ∀ x v, ∃ ft : ℝ, HasDerivAt (fun τ => f τ x v) ft t ∧
    ft + fderiv ℝ (fun y => f t y v) x v = ε₀⁻¹ * Q.Q (f t x) (f t x) v

/-- The self-similar Knudsen number `ε_s = ε₀ e^{s(c_f + (γ+3)c_v + 1)}` (2.2c). -/
def ssKnudsen (γ cf cv ε₀ s : ℝ) : ℝ := ε₀ * Real.exp (s * (cf + (γ + 3) * cv + 1))

/-- `F` solves the self-similar equation (2.2b) on `[0, ∞)`:
`∂_s F + (c_x X·∇_X + V·∇_X + c_v V·∇_V) F = c_f F + ε_s⁻¹ Q(F, F)`. -/
def IsSelfSimilarSolution (Q : CollisionOperator) (cf cx cv ε₀ : ℝ)
    (F : ℝ → Vel 3 → Vel 3 → ℝ) : Prop :=
  (∀ s, 0 ≤ s → ∀ X, IsSchwartzFn (F s X)) ∧
  ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => F p.1 p.2.1 p.2.2) ∧
  ∀ s, 0 < s → ∀ X V, deriv (fun τ => F τ X V) s +
      fderiv ℝ (fun Y => F s Y V) X (cx • X + V) + fderiv ℝ (F s X) V (cv • V) =
    cf * F s X V + (ssKnudsen Q.γ cf cv ε₀ s)⁻¹ * Q.Q (F s X) (F s X) V

/-- The self-similar lift (2.1):
`f(t, x, v) = (1 − t)^{c_f} F(−log(1 − t), (1 − t)^{−c_x} x, (1 − t)^{−c_v} v)`. -/
def ssLift (cf cx cv : ℝ) (F : ℝ → Vel 3 → Vel 3 → ℝ) (t : ℝ) (x v : Vel 3) : ℝ :=
  (1 - t) ^ cf * F (-Real.log (1 - t)) ((1 - t) ^ (-cx) • x) ((1 - t) ^ (-cv) • v)

/-- The collision part of the self-similar change of variables: for `l > 0`,
`Q(c G(l·), c G(l·))(v) = c² l^{−(γ+3)} Q(G, G)(l v)`. With `c = (1 − t)^{c_f}`,
`l = (1 − t)^{−c_v}` this is `Q(f, f) = (1 − t)^{2c_f + (γ+3)c_v} Q(F, F)` (§2.1). -/
theorem collision_rescale (Q : CollisionOperator) {G : Vel 3 → ℝ} (hG : IsSchwartzFn G)
    {l : ℝ} (hl : 0 < l) (hGl : IsSchwartzFn fun w => G (l • w)) (c : ℝ) (v : Vel 3) :
    Q.Q (fun w => c * G (l • w)) (fun w => c * G (l • w)) v =
      c ^ 2 * l ^ (-(Q.γ + 3)) * Q.Q G G (l • v) := by
  have he : (fun w => c * G (l • w)) = c • fun w => G (l • w) := by
    funext w; simp [smul_eq_mul]
  have hcs : IsSchwartzFn (c • fun w => G (l • w)) := by
    obtain ⟨φ, hφ⟩ := hGl
    exact ⟨c • φ, by funext w; rw [smul_apply, hφ]; rfl⟩
  rw [he, Q.smul_left c hGl hcs, Q.smul_right c hGl hGl]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Q.dilation hG hG l hl v]
  ring

/-- Schwartz functions are stable under dilations. -/
theorem isSchwartzFn_comp_smul {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) {l : ℝ} (hl : l ≠ 0) :
    IsSchwartzFn (fun w => f (l • w)) := by
  obtain ⟨φ, rfl⟩ := hf
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearEquiv.smulOfNeZero ℝ (Vel 3) l hl).toContinuousLinearEquiv φ, ?_⟩
  funext w; simp

/-- Schwartz functions are stable under scalar multiples. -/
theorem isSchwartzFn_const_mul {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) (c : ℝ) :
    IsSchwartzFn (fun w => c * f w) := by
  obtain ⟨φ, rfl⟩ := hf
  exact ⟨c • φ, by funext w; simp⟩

/-- The partial derivatives of a smooth `F(s, X, V)` in terms of its total derivative. -/
theorem partials_of_contDiff {F : ℝ → Vel 3 → Vel 3 → ℝ}
    (hC : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => F p.1 p.2.1 p.2.2)) (s : ℝ) (X V : Vel 3) :
    let L := fderiv ℝ (fun p : ℝ × Vel 3 × Vel 3 => F p.1 p.2.1 p.2.2) (s, X, V)
    HasDerivAt (fun τ => F τ X V) (L (1, 0, 0)) s ∧
    (∀ w, fderiv ℝ (fun Y => F s Y V) X w = L (0, w, 0)) ∧
    (∀ w, fderiv ℝ (F s X) V w = L (0, 0, w)) := by
  intro L
  set Fu : ℝ × Vel 3 × Vel 3 → ℝ := fun p => F p.1 p.2.1 p.2.2
  have hD : HasFDerivAt Fu L (s, X, V) :=
    ((hC.differentiable (by simp)) (s, X, V)).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have := hD.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (X, V)))
    have h0 : ((1 : ℝ), (0 : Vel 3 × Vel 3)) = (1, 0, 0) := rfl
    rw [h0] at this
    exact this
  · intro w
    have hin : HasFDerivAt (fun Y : Vel 3 => (s, Y, V))
        ((0 : Vel 3 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ (Vel 3)).prod 0)) X :=
      (hasFDerivAt_const s X).prodMk ((hasFDerivAt_id X).prodMk (hasFDerivAt_const V X))
    have h2 := (hD.comp X hin).fderiv
    have : (fun Y => F s Y V) = Fu ∘ (fun Y => (s, Y, V)) := rfl
    rw [this, h2]
    simp
  · intro w
    have hin : HasFDerivAt (fun W : Vel 3 => (s, X, W))
        ((0 : Vel 3 →L[ℝ] ℝ).prod ((0 : Vel 3 →L[ℝ] Vel 3).prod (ContinuousLinearMap.id ℝ _))) V :=
      (hasFDerivAt_const s V).prodMk ((hasFDerivAt_const X V).prodMk (hasFDerivAt_id V))
    have h2 := (hD.comp V hin).fderiv
    have : F s X = Fu ∘ (fun W => (s, X, W)) := rfl
    rw [this, h2]
    simp

/-- **The self-similar reduction** (BCGJVY §2.1): if `c_x = c_v + 1` and `F` solves (2.2b), then
its lift (2.1) solves the kinetic equation (1.1) on `[0, 1)`. -/
theorem isKineticSolution_of_selfSimilar (Q : CollisionOperator) {cf cx cv ε₀ : ℝ}
    (hx : cx = cv + 1) {F : ℝ → Vel 3 → Vel 3 → ℝ}
    (hF : IsSelfSimilarSolution Q cf cx cv ε₀ F) :
    IsKineticSolution Q ε₀ 1 (ssLift cf cx cv F) := by
  obtain ⟨hS, hC, hE⟩ := hF
  have hlog : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ -Real.log (1 - t) := fun t ht =>
    neg_nonneg.mpr (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1]))
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x
    have h1 : 0 < 1 - t := by linarith [ht.2]
    exact isSchwartzFn_const_mul (isSchwartzFn_comp_smul (hS _ (hlog t ht) _)
      (Real.rpow_pos_of_pos h1 _).ne') _
  · intro t _
    unfold ssLift
    have hin : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 =>
        (-Real.log (1 - t), (1 - t) ^ (-cx) • p.1, (1 - t) ^ (-cv) • p.2)) :=
      contDiff_const.prodMk ((contDiff_fst.const_smul _).prodMk (contDiff_snd.const_smul _))
    exact contDiff_const.mul (hC.comp hin)
  · intro t ht x v
    have ha : 0 < 1 - t := by linarith [ht.2]
    set a := 1 - t with ha_def
    set s := -Real.log a with hs_def
    have hs0 : 0 < s := by
      rw [hs_def, neg_pos]; exact Real.log_neg ha (by linarith [ht.1])
    set X := a ^ (-cx) • x with hX_def
    set V := a ^ (-cv) • v with hV_def
    obtain ⟨hds, hdX, hdV⟩ := partials_of_contDiff hC s X V
    set L := fderiv ℝ (fun p : ℝ × Vel 3 × Vel 3 => F p.1 p.2.1 p.2.2) (s, X, V) with hL
    set Fu : ℝ × Vel 3 × Vel 3 → ℝ := fun p => F p.1 p.2.1 p.2.2
    have hD : HasFDerivAt Fu L (s, X, V) :=
      ((hC.differentiable (by simp)) (s, X, V)).hasFDerivAt
    -- the path and its derivative
    have hlin : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hsd : HasDerivAt (fun τ => -Real.log (1 - τ)) (1 / a) t := by
      have h := (hlin.log ha.ne').neg
      rw [show (1 / a) = -(-1 / (1 - t)) by rw [ha_def]; ring]
      exact h
    have hXd : HasDerivAt (fun τ => (1 - τ) ^ (-cx) • x) ((-1 * -cx * a ^ (-cx - 1)) • x) t :=
      (hlin.rpow_const (Or.inl ha.ne')).smul_const x
    have hVd : HasDerivAt (fun τ => (1 - τ) ^ (-cv) • v) ((-1 * -cv * a ^ (-cv - 1)) • v) t :=
      (hlin.rpow_const (Or.inl ha.ne')).smul_const v
    have hγ := hsd.prodMk (hXd.prodMk hVd)
    have hFγ := hD.comp_hasDerivAt t hγ
    have hpow : HasDerivAt (fun τ : ℝ => (1 - τ) ^ cf) (-1 * cf * a ^ (cf - 1)) t :=
      hlin.rpow_const (Or.inl ha.ne')
    have hf := hpow.mul hFγ
    refine ⟨_, hf, ?_⟩
    -- the spatial derivative
    have hsm : HasFDerivAt (fun y : Vel 3 => a ^ (-cx) • y)
        (a ^ (-cx) • ContinuousLinearMap.id ℝ (Vel 3)) x :=
      (a ^ (-cx) • ContinuousLinearMap.id ℝ (Vel 3)).hasFDerivAt
    have hin : HasFDerivAt (fun y : Vel 3 => (s, a ^ (-cx) • y, V))
        ((0 : Vel 3 →L[ℝ] ℝ).prod ((a ^ (-cx) • ContinuousLinearMap.id ℝ (Vel 3)).prod 0)) x :=
      (hasFDerivAt_const _ _).prodMk (hsm.prodMk (hasFDerivAt_const _ _))
    have hcomp := (hD.comp x hin).const_mul (a ^ cf)
    have hfx : (fun y => ssLift cf cx cv F t y v) =
        fun y => a ^ cf * (Fu ∘ fun y => (s, a ^ (-cx) • y, V)) y := rfl
    rw [hfx, hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    -- the collision term
    have hG := hS s hs0.le X
    have hl : 0 < a ^ (-cv) := Real.rpow_pos_of_pos ha _
    have hQ := collision_rescale Q hG hl (isSchwartzFn_comp_smul hG hl.ne') (a ^ cf) v
    have hfl : ssLift cf cx cv F t x = fun w => a ^ cf * F s X (a ^ (-cv) • w) := rfl
    rw [hfl, hQ]
    -- the self-similar equation at (s, X, V)
    have hEq := hE s hs0 X V
    rw [hds.deriv, hdX, hdV] at hEq
    have hsplit : L (1 / a, (-1 * -cx * a ^ (-cx - 1)) • x, (-1 * -cv * a ^ (-cv - 1)) • v) +
        L (0, a ^ (-cx) • v, 0) =
        a⁻¹ * (L (1, 0, 0) + L (0, cx • X + V, 0) + L (0, 0, cv • V)) := by
      rw [← map_add, ← map_add, ← map_add, ← smul_eq_mul a⁻¹, ← map_smul]
      congr 1
      have h1 : a ^ (-cx - 1) = a ^ (-cx) * a⁻¹ := by
        rw [Real.rpow_sub_one ha.ne', div_eq_mul_inv]
      have h2 : a ^ (-cv - 1) = a ^ (-cv) * a⁻¹ := by
        rw [Real.rpow_sub_one ha.ne', div_eq_mul_inv]
      have h3 : a ^ (-cx) = a ^ (-cv) * a⁻¹ := by
        rw [hx, show -(cv + 1) = -cv - 1 by ring, h2]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_snd, Prod.smul_fst, hX_def, hV_def]
        rw [h1, h3]
        module
      · simp only [Prod.snd_add, Prod.smul_snd, hV_def]
        rw [h2]
        module
    have hK : (ssKnudsen Q.γ cf cv ε₀ s)⁻¹ = ε₀⁻¹ * a ^ (cf + (Q.γ + 3) * cv + 1) := by
      rw [ssKnudsen, mul_inv, hs_def, Real.rpow_def_of_pos ha, ← Real.exp_neg]
      congr 2
      ring
    have hFu : (Fu ∘ fun x_1 => (-Real.log (1 - x_1), (1 - x_1) ^ (-cx) • x,
        (1 - x_1) ^ (-cv) • v)) t = F s X V := rfl
    rw [hFu]
    have hpow1 : a ^ (cf - 1) = a ^ cf * a⁻¹ := by
      rw [Real.rpow_sub_one ha.ne', div_eq_mul_inv]
    have hfin : a ^ cf * a⁻¹ * a ^ (cf + (Q.γ + 3) * cv + 1) =
        (a ^ cf) ^ 2 * (a ^ (-cv)) ^ (-(Q.γ + 3)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le, ← Real.rpow_neg_one,
        ← Real.rpow_add ha, ← Real.rpow_add ha, ← Real.rpow_add ha]
      congr 1
      push_cast
      ring
    calc -1 * cf * a ^ (cf - 1) * F s X V +
          (1 - t) ^ cf * L (1 / a, (-1 * -cx * a ^ (-cx - 1)) • x,
            (-1 * -cv * a ^ (-cv - 1)) • v) + a ^ cf * L (0, a ^ (-cx) • v, 0)
        = -1 * cf * a ^ (cf - 1) * F s X V + a ^ cf *
          (L (1 / a, (-1 * -cx * a ^ (-cx - 1)) • x, (-1 * -cv * a ^ (-cv - 1)) • v) +
            L (0, a ^ (-cx) • v, 0)) := by rw [ha_def]; ring
      _ = a ^ cf * a⁻¹ * (ssKnudsen Q.γ cf cv ε₀ s)⁻¹ * Q.Q (F s X) (F s X) V := by
          rw [hsplit, hEq, hpow1]; ring
      _ = ε₀⁻¹ * ((a ^ cf) ^ 2 * (a ^ (-cv)) ^ (-(Q.γ + 3)) * Q.Q (F s X) (F s X) V) := by
          rw [hK, ← hfin]; ring

/-! ### Exponents -/

/-- `ω(γ, r) = γ + 2 − (γ + 3)/r` (2.11a). -/
def omega (γ r : ℝ) : ℝ := γ + 2 - (γ + 3) / r

/-- With `c_f = 0`, `c_v = 1/r − 1`: `ε_s = ε₀ e^{−ωs}`. -/
theorem ssKnudsen_eq (γ r ε₀ s : ℝ) :
    ssKnudsen γ 0 (1 / r - 1) ε₀ s = ε₀ * Real.exp (-(omega γ r * s)) := by
  unfold ssKnudsen omega; congr 1; congr 1; ring

/-- Type II condition: `ω > 0 ⟺ r > (γ + 3)/(γ + 2)` (for `γ > −2`, `r > 0`). -/
theorem omega_pos_iff {γ r : ℝ} (hγ : -2 < γ) (hr : 0 < r) :
    0 < omega γ r ↔ (γ + 3) / (γ + 2) < r := by
  unfold omega
  rw [sub_pos, div_lt_iff₀ hr, div_lt_iff₀ (by linarith : (0 : ℝ) < γ + 2), mul_comm]

/-- The critical weight exponent `η̄ = −3 + 6(r − 1)` (2.31). -/
def etaBar (r : ℝ) : ℝ := -3 + 6 * (r - 1)

/-- `c̄_x η̄ = −3 c̄_x − 6 c̄_v` (used in BCGJVY Lemma 6.6). -/
theorem cx_mul_etaBar {r : ℝ} (hr : r ≠ 0) :
    1 / r * etaBar r = -3 * (1 / r) - 6 * (1 / r - 1) := by
  unfold etaBar; field_simp; ring

/-- **Critical scaling** (2.32): for `ρ_λ(X) = λ^{3c_v} ρ(λ^{−c_x} X)`,
`∫ ρ_λ² |X|^{η̄} = ∫ ρ² |X|^{η̄}`. -/
theorem critical_scaling {r : ℝ} (hr : 0 < r) (ρ : Vel 3 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ X : Vel 3, (lam ^ (3 * (1 / r - 1)) * ρ (lam ^ (-(1 / r)) • X)) ^ 2 * ‖X‖ ^ etaBar r =
      ∫ X : Vel 3, ρ X ^ 2 * ‖X‖ ^ etaBar r := by
  set R : ℝ := lam ^ (-(1 / r)) with hR
  have hRpos : 0 < R := Real.rpow_pos_of_pos hlam _
  set g : Vel 3 → ℝ := fun Y =>
    (lam ^ (3 * (1 / r - 1)) * ρ Y) ^ 2 * ‖R⁻¹ • Y‖ ^ etaBar r with hg
  have hcomp : (fun X : Vel 3 =>
      (lam ^ (3 * (1 / r - 1)) * ρ (R • X)) ^ 2 * ‖X‖ ^ etaBar r) = fun X => g (R • X) := by
    funext X
    simp only [hg, smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul]
  rw [hcomp, Measure.integral_comp_smul (μ := (volume : Measure (Vel 3))) g R,
    finrank_euclideanSpace_fin]
  have hg' : g = fun Y => ((lam ^ (3 * (1 / r - 1))) ^ 2 * (R⁻¹ ^ etaBar r)) *
      (ρ Y ^ 2 * ‖Y‖ ^ etaBar r) := by
    funext Y
    simp only [hg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos)]
    rw [Real.mul_rpow (inv_pos.mpr hRpos).le (norm_nonneg _)]
    ring
  rw [hg', integral_const_mul, smul_eq_mul, ← mul_assoc]
  convert one_mul _ using 2
  -- the exponent `3 c_x + 6 c_v + c_x η̄` vanishes
  have h1 : |(R ^ 3)⁻¹| = lam ^ (-(-(1 / r) * 3)) := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hRpos 3)), hR, ← Real.rpow_natCast,
      ← Real.rpow_mul hlam.le, ← Real.rpow_neg hlam.le]
    norm_num
  have h2 : (lam ^ (3 * (1 / r - 1))) ^ 2 = lam ^ (3 * (1 / r - 1) * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    norm_num
  have h3 : R⁻¹ ^ etaBar r = lam ^ (-(-(1 / r)) * etaBar r) := by
    rw [hR, ← Real.rpow_neg hlam.le, ← Real.rpow_mul hlam.le]
  rw [h1, h2, h3, ← Real.rpow_add hlam, ← Real.rpow_add hlam]
  convert Real.rpow_zero lam using 2
  unfold etaBar
  field_simp
  ring

/-! ### The background profile -/

/-- The background of the kinetic implosion: the imploding Euler profile, a radial far-field
cutoff `χ` with `1_{B₁} ≤ χ ≤ 1_{B₂}`, and the cutoff radius `R₀ ≥ 1` (BCGJVY (2.13)–(2.14)). -/
structure Background where
  /-- The imploding Euler profile (BCGJVY Lemma 3.1). -/
  P : ImplodingProfile
  /-- The cutoff function `χ`. -/
  χ : Vel 3 → ℝ
  /-- `χ` is smooth. -/
  contDiff_χ : ContDiff ℝ ∞ χ
  /-- For every `X Y : Vel 3`, if the norm of `X` equals the norm of `Y`, then `χ X` equals `χ Y`.
  -/
  χ_radial : ∀ X Y : Vel 3, ‖X‖ = ‖Y‖ → χ X = χ Y
  /-- For every `X`, `χ X` is nonnegative. -/
  χ_nonneg : ∀ X, 0 ≤ χ X
  /-- For every `X`, `χ X` is bounded above by `1`. -/
  χ_le_one : ∀ X, χ X ≤ 1
  /-- For every `X : Vel 3`, if the norm of `X` is bounded above by `1`, then `χ X` equals one. -/
  χ_eq_one : ∀ X : Vel 3, ‖X‖ ≤ 1 → χ X = 1
  /-- For every `X : Vel 3`, if `2` is bounded above by the norm of `X`, then `χ X` vanishes. -/
  χ_eq_zero : ∀ X : Vel 3, 2 ≤ ‖X‖ → χ X = 0
  /-- The cutoff radius at `s = 0`. -/
  R0 : ℝ
  /-- `1` is bounded above by `R0`. -/
  one_le_R0 : 1 ≤ R0

namespace Background

variable (B : Background)

/-- The same profile and cutoff with another radius `R₀`. -/
def withR0 (R0 : ℝ) (h : 1 ≤ R0) : Background := { B with R0 := R0, one_le_R0 := h }

/-- `r`, `c̄_x = 1/r`, `c̄_v = 1/r − 1` (2.12b). -/
abbrev r : ℝ := B.P.r

/-- `c̄_x = 1/r`. -/
abbrev cx : ℝ := 1 / B.r

/-- `c̄_v = 1/r − 1`. -/
abbrev cv : ℝ := 1 / B.r - 1

/-- `R_s = R₀ e^{s/r}` (2.13). -/
def Rs (s : ℝ) : ℝ := B.R0 * Real.exp (s / B.r)

/-- The modified sound speed `C̄_s = C̄ χ_{R_s} + R_s^{−r+1}(1 − χ_{R_s})` (2.14a). -/
def Cs (s : ℝ) (X : Vel 3) : ℝ :=
  soundField B.P.C X * B.χ ((B.Rs s)⁻¹ • X) + B.Rs s ^ (-B.r + 1) * (1 - B.χ ((B.Rs s)⁻¹ • X))

/-- `ρ̄_s = C̄_s³` (2.14b). -/
def rhoS (s : ℝ) (X : Vel 3) : ℝ := B.Cs s X ^ 3

/-- `Θ̄_s = C̄_s²/κ = (3/5) C̄_s²` (2.14b). -/
def thetaS (s : ℝ) (X : Vel 3) : ℝ := 3 / 5 * B.Cs s X ^ 2

/-- The profile velocity `Ū(X)`. -/
def Ubar (X : Vel 3) : Vel 3 := B.P.vel X

/-- The normalized relative velocity `V̊ = (V − Ū)/C̄_s` (2.15). -/
def Vring (s : ℝ) (X V : Vel 3) : Vel 3 := (B.Cs s X)⁻¹ • (V - B.Ubar X)

/-- `M₁ = M_{1,Ū,Θ̄_s}` (2.17a). -/
def M1 (s : ℝ) (X V : Vel 3) : ℝ := maxwellian 1 (B.Ubar X) (B.thetaS s X) V

/-- `M = M_{ρ̄_s,Ū,Θ̄_s}` (2.17a). -/
def M (s : ℝ) (X V : Vel 3) : ℝ := maxwellian (B.rhoS s X) (B.Ubar X) (B.thetaS s X) V

/-- `B.Rs s` is positive. -/
theorem Rs_pos (s : ℝ) : 0 < B.Rs s :=
  mul_pos (by linarith [B.one_le_R0]) (Real.exp_pos _)

/-- `soundField B.P.C X` is positive. -/
theorem soundField_pos (X : Vel 3) : 0 < soundField B.P.C X := by
  obtain ⟨c, K, hc, h⟩ := B.P.sound_comparable
  exact lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by unfold bracket; positivity) _)) (h X).1

/-- `C̄_s > 0`. -/
theorem Cs_pos (s : ℝ) (X : Vel 3) : 0 < B.Cs s X := by
  have h1 := B.soundField_pos X
  have h2 : 0 < B.Rs s ^ (-B.r + 1) := Real.rpow_pos_of_pos (B.Rs_pos s) _
  have h3 := B.χ_nonneg ((B.Rs s)⁻¹ • X)
  have h4 := B.χ_le_one ((B.Rs s)⁻¹ • X)
  unfold Cs
  rcases h3.lt_or_eq with h | h
  · nlinarith
  · rw [← h]; simpa using h2

/-- `M₁ = C̄_s⁻³ µ(V̊)` (2.17b). -/
theorem M1_eq_mu (s : ℝ) (X V : Vel 3) :
    B.M1 s X V = (B.Cs s X)⁻¹ ^ 3 * mu (B.Vring s X V) := by
  have hC := B.Cs_pos s X
  unfold M1 mu maxwellian Vring thetaS
  rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC), one_mul, one_mul,
    show 2 * π * (3 / 5 * B.Cs s X ^ 2) = (2 * π * (3 / 5)) * B.Cs s X ^ 2 by ring,
    Real.mul_rpow (by positivity) (by positivity)]
  have hpow : (B.Cs s X ^ 2) ^ (-((3 : ℕ) : ℝ) / 2) = (B.Cs s X)⁻¹ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg hC.le]
    norm_num
  rw [hpow]
  have hexp : -‖V - B.Ubar X‖ ^ 2 / (2 * (3 / 5 * B.Cs s X ^ 2)) =
      -((B.Cs s X)⁻¹ * ‖V - B.Ubar X‖) ^ 2 / (2 * (3 / 5)) := by
    field_simp
  rw [hexp]
  ring

/-- `M = C̄_s³ M₁ = µ(V̊)` (2.17b). -/
theorem M_eq_mu (s : ℝ) (X V : Vel 3) : B.M s X V = mu (B.Vring s X V) := by
  have hC := B.Cs_pos s X
  have h : B.M s X V = B.rhoS s X * B.M1 s X V := by
    unfold M M1 maxwellian; ring
  rw [h, M1_eq_mu, rhoS, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hC.ne', one_pow, one_mul]

end Background

end KineticTheory.Implosion

end
