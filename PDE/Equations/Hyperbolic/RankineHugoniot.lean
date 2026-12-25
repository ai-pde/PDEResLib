import PDE.Basics.Transport.CharacteristicsFirstOrder2D
import PDE.Background.CalculusMeasureTheory.LeibnizIntegralRule

/-!
# Rankine–Hugoniot Condition and the Lax Entropy Condition

For a scalar conservation law `u_t + q(u)_x = 0` (coordinates `p = (x, t)`), a piecewise-smooth
solution with a shock along `x = s(t)`, left piece `uL` and right piece `uR`, must satisfy the
**Rankine–Hugoniot condition** `s' (u_L − u_R) = q(u_L) − q(u_R)` at the shock, where
`u_L = uL(s(t), t)`, `u_R = uR(s(t), t)`.  This follows from the conservation property
`(d/dt) ∫_a^b u dx = q(u(a,t)) − q(u(b,t))` by the Leibniz rule for the two smooth pieces and the
fundamental theorem of calculus (`u_t = −q(u)_x`).

The Leibniz rule for differentiating `∫_{a(t)}^{b(t)} v(x,t) dx` is the problem's given material
and enters as the hypothesis `LeibnizRule v`.

We also record the **Lax entropy condition** for a convex flux: a shock joining `u_L` to `u_R` with
speed `σ` is entropy-admissible when `q'(u_L) > σ > q'(u_R)`.
-/

open Set intervalIntegral

namespace Hyperbolic

/-- **Leibniz rule** (given material): for the smooth integrand `v : ℝ × ℝ → ℝ`,
`(d/dt) ∫_{a(t)}^{b(t)} v(x,t) dx = v(b,t) b' − v(a,t) a' + ∫_{a(t)}^{b(t)} ∂_t v(x,t) dx`. -/
def LeibnizRule (v : ℝ × ℝ → ℝ) : Prop :=
  ∀ (a b : ℝ → ℝ) (a' b' t : ℝ), HasDerivAt a a' t → HasDerivAt b b' t →
    HasDerivAt (fun τ => ∫ x in a τ..b τ, v (x, τ))
      (v (b t, t) * b' - v (a t, t) * a' + ∫ x in a t..b t, fderiv ℝ v (x, t) (0, 1)) t

/-- Every `C¹` integrand satisfies the Leibniz rule (`LeibnizIntegralRule.hasDerivAt_intervalIntegral_moving`),
so `LeibnizRule v` need not be assumed for `C¹` functions `v`. -/
theorem leibnizRule_of_contDiff {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) : LeibnizRule v :=
  fun _ _ _ _ _ ha hb => LeibnizIntegralRule.hasDerivAt_intervalIntegral_moving hv ha hb

/-- Horizontal slice derivative of a `C¹` function on `ℝ × ℝ`. -/
theorem hasDerivAt_slice_x {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (x t : ℝ) :
    HasDerivAt (fun x => v (x, t)) (fderiv ℝ v (x, t) (1, 0)) x := by
  have h := Characteristics.hasDerivAt_comp_curve (X := fun x => x) (Y := fun _ => t) (X' := 1)
    (Y' := 0) (s := x) (hv.differentiable one_ne_zero (x, t)) (hasDerivAt_id x)
    (hasDerivAt_const x t)
  simpa using h

/-- On a smooth piece of a solution of `u_t + q(u)_x = 0` (written `u_t + q'(u) u_x = 0`),
`∫_α^β u_t dx = q(u(α,t)) − q(u(β,t))` (fundamental theorem of calculus). -/
theorem integral_deriv_t_eq {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 1 v)
    (hpde : ∀ p, fderiv ℝ v p (0, 1) + deriv q (v p) * fderiv ℝ v p (1, 0) = 0)
    (α β t : ℝ) :
    ∫ x in α..β, fderiv ℝ v (x, t) (0, 1) = q (v (α, t)) - q (v (β, t)) := by
  have hslice : ∀ x, HasDerivAt (fun x => q (v (x, t)))
      (deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0)) x := fun x =>
    ((hq.differentiable one_ne_zero) (v (x, t))).hasDerivAt.comp x (hasDerivAt_slice_x hv x t)
  have hc : Continuous fun x => deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0) := by
    have h1 : Continuous fun x : ℝ => v (x, t) :=
      hv.continuous.comp (continuous_id.prodMk continuous_const)
    have h2 : Continuous fun x : ℝ => fderiv ℝ v (x, t) :=
      (hv.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)
    exact ((hq.continuous_deriv le_rfl).comp h1).mul (h2.clm_apply continuous_const)
  have hint : ∫ x in α..β, deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0) =
      q (v (β, t)) - q (v (α, t)) :=
    integral_eq_sub_of_hasDerivAt (fun x _ => hslice x) (hc.intervalIntegrable _ _)
  have heq : ∀ x, fderiv ℝ v (x, t) (0, 1) = -(deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0)) :=
    fun x => by linarith [hpde (x, t)]
  simp_rw [heq]
  rw [integral_neg, hint]
  ring

/-- **Rankine–Hugoniot condition.**  Let `uL`, `uR` be `C¹` solutions of `u_t + q'(u) u_x = 0`
(the smooth pieces to the left and right of the shock `x = s(t)`), and suppose the total mass
`M(τ) = ∫_a^{s(τ)} uL + ∫_{s(τ)}^b uR` on an interval `a < s(t) < b` obeys the conservation
property `M'(t) = q(uL(a,t)) − q(uR(b,t))`.  Then at the shock
`s'(t) (u_L − u_R) = q(u_L) − q(u_R)` with `u_L = uL(s t, t)`, `u_R = uR(s t, t)`. -/
theorem rankine_hugoniot {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) {uL uR : ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ 1 uL) (hR : ContDiff ℝ 1 uR)
    (hpdeL : ∀ p, fderiv ℝ uL p (0, 1) + deriv q (uL p) * fderiv ℝ uL p (1, 0) = 0)
    (hpdeR : ∀ p, fderiv ℝ uR p (0, 1) + deriv q (uR p) * fderiv ℝ uR p (1, 0) = 0)
    (hLeibL : LeibnizRule uL) (hLeibR : LeibnizRule uR)
    {s : ℝ → ℝ} {s' t a b : ℝ} (hs : HasDerivAt s s' t)
    (hcons : HasDerivAt (fun τ => (∫ x in a..s τ, uL (x, τ)) + ∫ x in s τ..b, uR (x, τ))
      (q (uL (a, t)) - q (uR (b, t))) t) :
    s' * (uL (s t, t) - uR (s t, t)) = q (uL (s t, t)) - q (uR (s t, t)) := by
  have h1 := hLeibL (fun _ => a) s 0 s' t (hasDerivAt_const t a) hs
  have h2 := hLeibR s (fun _ => b) s' 0 t hs (hasDerivAt_const t b)
  have h := h1.add h2
  have hM : HasDerivAt (fun τ => (∫ x in a..s τ, uL (x, τ)) + ∫ x in s τ..b, uR (x, τ))
      ((uL (s t, t) * s' - uL (a, t) * 0 + ∫ x in a..s t, fderiv ℝ uL (x, t) (0, 1)) +
        (uR (b, t) * 0 - uR (s t, t) * s' + ∫ x in s t..b, fderiv ℝ uR (x, t) (0, 1))) t := h
  have huniq := hM.unique hcons
  rw [integral_deriv_t_eq hq hL hpdeL, integral_deriv_t_eq hq hR hpdeR] at huniq
  linarith

/-- **Lax entropy condition** for a convex flux `q`: a shock from `u_L` to `u_R` with speed `σ` is
entropy-admissible when `q'(u_L) > σ > q'(u_R)` (characteristics enter the shock from both sides). -/
def LaxEntropy (q : ℝ → ℝ) (uL uR σ : ℝ) : Prop := deriv q uR < σ ∧ σ < deriv q uL

/-- The Rankine–Hugoniot shock speed for a jump from `u_L` to `u_R` (`u_L ≠ u_R`). -/
noncomputable def shockSpeed (q : ℝ → ℝ) (uL uR : ℝ) : ℝ := (q uL - q uR) / (uL - uR)

theorem shockSpeed_spec (q : ℝ → ℝ) {uL uR : ℝ} (h : uL ≠ uR) :
    shockSpeed q uL uR * (uL - uR) = q uL - q uR := by
  unfold shockSpeed
  field_simp [sub_ne_zero.mpr h]

/-- The Rankine–Hugoniot relation `s' (u_L − u_R) = q(u_L) − q(u_R)` with `u_L ≠ u_R` determines the
shock speed: `s' = (q(u_L) − q(u_R))/(u_L − u_R) = shockSpeed q uL uR`. -/
theorem eq_shockSpeed_of_rh (q : ℝ → ℝ) {uL uR s' : ℝ} (h : uL ≠ uR)
    (hrh : s' * (uL - uR) = q uL - q uR) : s' = shockSpeed q uL uR := by
  unfold shockSpeed
  rw [eq_div_iff (sub_ne_zero.mpr h)]
  exact hrh

/-! ### Smooth pieces that solve the equation only on their own side of the shock -/

/-- The conservation-law expression `u_t + q'(u) u_x` of a `C¹` function is continuous (`q ∈ C¹`). -/
theorem continuous_conservationExpr {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) :
    Continuous fun p => fderiv ℝ v p (0, 1) + deriv q (v p) * fderiv ℝ v p (1, 0) := by
  have h1 : Continuous fun p => fderiv ℝ v p := hv.continuous_fderiv one_ne_zero
  exact (h1.clm_apply continuous_const).add
    (((hq.continuous_deriv le_rfl).comp hv.continuous).mul (h1.clm_apply continuous_const))

/-- If a `C¹` function satisfies `u_t + q'(u) u_x = 0` at all points `(x, t)` with `x < c` of a time
slice, then (by continuity) it satisfies it at the endpoint `(c, t)`. -/
theorem conservation_at_of_forall_lt {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) {c t : ℝ}
    (h : ∀ x, x < c →
      fderiv ℝ v (x, t) (0, 1) + deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0) = 0) :
    fderiv ℝ v (c, t) (0, 1) + deriv q (v (c, t)) * fderiv ℝ v (c, t) (1, 0) = 0 := by
  have hg : Continuous fun x : ℝ =>
      fderiv ℝ v (x, t) (0, 1) + deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0) :=
    (continuous_conservationExpr hq hv).comp (continuous_id.prodMk continuous_const)
  have hcl : closure (Iio c) ⊆ {x : ℝ |
      fderiv ℝ v (x, t) (0, 1) + deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0) = 0} :=
    closure_minimal (fun x hx => h x hx) (isClosed_eq hg continuous_const)
  rw [closure_Iio] at hcl
  exact hcl (mem_Iic.mpr le_rfl)

/-- If a `C¹` function satisfies `u_t + q'(u) u_x = 0` at all points `(x, t)` with `c < x` of a time
slice, then (by continuity) it satisfies it at the endpoint `(c, t)`. -/
theorem conservation_at_of_forall_gt {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) {c t : ℝ}
    (h : ∀ x, c < x →
      fderiv ℝ v (x, t) (0, 1) + deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0) = 0) :
    fderiv ℝ v (c, t) (0, 1) + deriv q (v (c, t)) * fderiv ℝ v (c, t) (1, 0) = 0 := by
  have hg : Continuous fun x : ℝ =>
      fderiv ℝ v (x, t) (0, 1) + deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0) :=
    (continuous_conservationExpr hq hv).comp (continuous_id.prodMk continuous_const)
  have hcl : closure (Ioi c) ⊆ {x : ℝ |
      fderiv ℝ v (x, t) (0, 1) + deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0) = 0} :=
    closure_minimal (fun x hx => h x hx) (isClosed_eq hg continuous_const)
  rw [closure_Ioi] at hcl
  exact hcl (mem_Ici.mpr le_rfl)

/-- `∫_α^β u_t dx = q(u(α,t)) − q(u(β,t))` on a time slice where the `C¹` function `v` satisfies
`u_t + q'(u) u_x = 0` only on the segment `[α, β] × {t}` (fundamental theorem of calculus). -/
theorem integral_deriv_t_eq_of_uIcc {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) {α β t : ℝ}
    (hpde : ∀ x ∈ uIcc α β,
      fderiv ℝ v (x, t) (0, 1) + deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0) = 0) :
    ∫ x in α..β, fderiv ℝ v (x, t) (0, 1) = q (v (α, t)) - q (v (β, t)) := by
  have hslice : ∀ x, HasDerivAt (fun x => q (v (x, t)))
      (deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0)) x := fun x =>
    ((hq.differentiable one_ne_zero) (v (x, t))).hasDerivAt.comp x (hasDerivAt_slice_x hv x t)
  have hc : Continuous fun x => deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0) := by
    have h1 : Continuous fun x : ℝ => v (x, t) :=
      hv.continuous.comp (continuous_id.prodMk continuous_const)
    have h2 : Continuous fun x : ℝ => fderiv ℝ v (x, t) :=
      (hv.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)
    exact ((hq.continuous_deriv le_rfl).comp h1).mul (h2.clm_apply continuous_const)
  have hint : ∫ x in α..β, deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0) =
      q (v (β, t)) - q (v (α, t)) :=
    integral_eq_sub_of_hasDerivAt (fun x _ => hslice x) (hc.intervalIntegrable _ _)
  have heq : ∀ x ∈ uIcc α β,
      fderiv ℝ v (x, t) (0, 1) = -(deriv q (v (x, t)) * fderiv ℝ v (x, t) (1, 0)) :=
    fun x hx => by linarith [hpde x hx]
  rw [intervalIntegral.integral_congr heq, integral_neg, hint]
  ring

/-- **Rankine–Hugoniot condition for one-sided smooth pieces.**  As `rankine_hugoniot`, but the
left piece `uL` is only required to solve `u_t + q'(u) u_x = 0` on its side `{x < s(t)}` of the
shock and the right piece `uR` on `{x > s(t)}`; the interval `[a, b]` must contain the shock
position `s(t)`.  The Leibniz rule is supplied by `leibnizRule_of_contDiff`. -/
theorem rankine_hugoniot_of_sides {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) {uL uR : ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ 1 uL) (hR : ContDiff ℝ 1 uR) {s : ℝ → ℝ}
    (hpdeL : ∀ p : ℝ × ℝ, p.1 < s p.2 →
      fderiv ℝ uL p (0, 1) + deriv q (uL p) * fderiv ℝ uL p (1, 0) = 0)
    (hpdeR : ∀ p : ℝ × ℝ, s p.2 < p.1 →
      fderiv ℝ uR p (0, 1) + deriv q (uR p) * fderiv ℝ uR p (1, 0) = 0)
    {s' t a b : ℝ} (hs : HasDerivAt s s' t) (ha : a ≤ s t) (hb : s t ≤ b)
    (hcons : HasDerivAt (fun τ => (∫ x in a..s τ, uL (x, τ)) + ∫ x in s τ..b, uR (x, τ))
      (q (uL (a, t)) - q (uR (b, t))) t) :
    s' * (uL (s t, t) - uR (s t, t)) = q (uL (s t, t)) - q (uR (s t, t)) := by
  have h1 := leibnizRule_of_contDiff hL (fun _ => a) s 0 s' t (hasDerivAt_const t a) hs
  have h2 := leibnizRule_of_contDiff hR s (fun _ => b) s' 0 t hs (hasDerivAt_const t b)
  have h := h1.add h2
  have hM : HasDerivAt (fun τ => (∫ x in a..s τ, uL (x, τ)) + ∫ x in s τ..b, uR (x, τ))
      ((uL (s t, t) * s' - uL (a, t) * 0 + ∫ x in a..s t, fderiv ℝ uL (x, t) (0, 1)) +
        (uR (b, t) * 0 - uR (s t, t) * s' + ∫ x in s t..b, fderiv ℝ uR (x, t) (0, 1))) t := h
  have huniq := hM.unique hcons
  have hpdeL' : ∀ x ∈ uIcc a (s t),
      fderiv ℝ uL (x, t) (0, 1) + deriv q (uL (x, t)) * fderiv ℝ uL (x, t) (1, 0) = 0 := by
    intro x hx
    rw [uIcc_of_le ha] at hx
    rcases lt_or_eq_of_le hx.2 with hlt | heq
    · exact hpdeL (x, t) hlt
    · subst heq
      exact conservation_at_of_forall_lt hq hL fun y hy => hpdeL (y, t) hy
  have hpdeR' : ∀ x ∈ uIcc (s t) b,
      fderiv ℝ uR (x, t) (0, 1) + deriv q (uR (x, t)) * fderiv ℝ uR (x, t) (1, 0) = 0 := by
    intro x hx
    rw [uIcc_of_le hb] at hx
    rcases lt_or_eq_of_le hx.1 with hlt | heq
    · exact hpdeR (x, t) hlt
    · subst heq
      exact conservation_at_of_forall_gt hq hR fun y hy => hpdeR (y, t) hy
  rw [integral_deriv_t_eq_of_uIcc hq hL hpdeL', integral_deriv_t_eq_of_uIcc hq hR hpdeR'] at huniq
  linarith

/-! ### The glued piecewise solution -/

/-- Splitting the integral of a function equal to `uL` on `x < c` and to `uR` on `x > c`
(`a ≤ c ≤ b`): `∫_a^b u = ∫_a^c uL + ∫_c^b uR`.  The value of `u` at `c` is irrelevant. -/
theorem intervalIntegral_split_of_piecewise {u uL uR : ℝ → ℝ} {a b c : ℝ} (hac : a ≤ c)
    (hcb : c ≤ b) (hL : IntervalIntegrable uL MeasureTheory.volume a c)
    (hR : IntervalIntegrable uR MeasureTheory.volume c b)
    (huL : ∀ x, x < c → u x = uL x) (huR : ∀ x, c < x → u x = uR x) :
    ∫ x in a..b, u x = (∫ x in a..c, uL x) + ∫ x in c..b, uR x := by
  have hL' : ∫ x in a..c, u x = ∫ x in a..c, uL x :=
    intervalIntegral.integral_congr_Ioo_of_le hac fun x hx => huL x hx.2
  have hR' : ∫ x in c..b, u x = ∫ x in c..b, uR x :=
    intervalIntegral.integral_congr_Ioo_of_le hcb fun x hx => huR x hx.1
  have hLi : IntervalIntegrable u MeasureTheory.volume a c :=
    hL.congr_uIoo fun x hx => by rw [uIoo_of_le hac] at hx; exact (huL x hx.2).symm
  have hRi : IntervalIntegrable u MeasureTheory.volume c b :=
    hR.congr_uIoo fun x hx => by rw [uIoo_of_le hcb] at hx; exact (huR x hx.1).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hLi hRi, hL', hR']

/-- **Rankine–Hugoniot condition for a glued piecewise-smooth solution.**  Let `u` coincide with
the `C¹` function `uL` on `{x < s(t)}` and with the `C¹` function `uR` on `{x > s(t)}`, where each
piece solves `u_t + q'(u) u_x = 0` on its own side, and let `s` be differentiable at `t` with
`a < s(t) < b`.  If the mass `∫_a^b u(x, τ) dx` obeys the conservation property
`(d/dτ) ∫_a^b u dx = q(u(a,t)) − q(u(b,t))` at `τ = t`, then
`s'(t) (u_L − u_R) = q(u_L) − q(u_R)` with the traces `u_L = uL(s t, t)`, `u_R = uR(s t, t)`. -/
theorem rankine_hugoniot_piecewise {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) {uL uR u : ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ 1 uL) (hR : ContDiff ℝ 1 uR) {s : ℝ → ℝ}
    (huL : ∀ p : ℝ × ℝ, p.1 < s p.2 → u p = uL p) (huR : ∀ p : ℝ × ℝ, s p.2 < p.1 → u p = uR p)
    (hpdeL : ∀ p : ℝ × ℝ, p.1 < s p.2 →
      fderiv ℝ uL p (0, 1) + deriv q (uL p) * fderiv ℝ uL p (1, 0) = 0)
    (hpdeR : ∀ p : ℝ × ℝ, s p.2 < p.1 →
      fderiv ℝ uR p (0, 1) + deriv q (uR p) * fderiv ℝ uR p (1, 0) = 0)
    {s' t a b : ℝ} (hs : HasDerivAt s s' t) (ha : a < s t) (hb : s t < b)
    (hcons : HasDerivAt (fun τ => ∫ x in a..b, u (x, τ)) (q (u (a, t)) - q (u (b, t))) t) :
    s' * (uL (s t, t) - uR (s t, t)) = q (uL (s t, t)) - q (uR (s t, t)) := by
  have hev : ∀ᶠ τ in nhds t, s τ ∈ Ioo a b := hs.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ha hb)
  have hmass : (fun τ => (∫ x in a..s τ, uL (x, τ)) + ∫ x in s τ..b, uR (x, τ)) =ᶠ[nhds t]
      fun τ => ∫ x in a..b, u (x, τ) := by
    filter_upwards [hev] with τ hτ
    symm
    exact intervalIntegral_split_of_piecewise hτ.1.le hτ.2.le
      ((hL.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((hR.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (fun x hx => huL (x, τ) hx) (fun x hx => huR (x, τ) hx)
  have hcons' := hcons.congr_of_eventuallyEq hmass
  rw [huL (a, t) ha, huR (b, t) hb] at hcons'
  exact rankine_hugoniot_of_sides hq hL hR hpdeL hpdeR hs ha.le hb.le hcons'

end Hyperbolic
