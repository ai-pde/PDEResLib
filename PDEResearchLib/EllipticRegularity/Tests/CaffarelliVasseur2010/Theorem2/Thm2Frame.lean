import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Thm2Algebra

/-!
# Theorem 2, helpers: the energy inequalities in a moving frame (exact part)

The change of variables `(t, x) = (t₀ + r s, X(s) + r y)` with a **`C²` frame** `Y` for the cutoffs:
a cutoff family `η(s, q)` for the new variables is pulled back to
`ηh(t, p) = η((t − t₀)/r, (p − (Y((t − t₀)/r), 0))/r)` (`pullCutoff`), an admissible cutoff
for the original variables. Testing `LocalEnergyDrift θ v` with `ηh` and changing variables term by
term gives the inequality `ShiftedIneq` for `Θ(s, y) = θ(t₀ + r s, X(s) + r y)` (`reframe`), the
cutoff `η(s, q − (d(s), 0))` with the shift `d = (Y − X)/r` (`shiftCutoff`), and the drift
`v(t₀ + r s, X(s) + r y) − Y'(s)/r` (`frame_shiftedIneq`). The frame `Y` is a smooth approximation
of the Lipschitz frame `X`; the limit `Y → X` is taken in `Thm2FrameLimit`.
-/

open MeasureTheory PDEResLib Set Filter Topology
open scoped ENNReal

open PDEResLib.Laplace (poissonExtension upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-! ### Definitions -/

/-- The recentred, rescaled function `Θ(s, y) = θ(t₀ + r s, X(s) + r y)`. -/
def reframe (t₀ r : ℝ) (X : ℝ → E) (θ : ℝ → E → ℝ) : ℝ → E → ℝ :=
  fun s y => θ (t₀ + r * s) (X s + r • y)

/-- The drift in the moving frame: `V(s, y) = v(t₀ + r s, X(s) + r y) − m(s)/r` (`m = X'`). -/
def reframeDrift (t₀ r : ℝ) (X m : ℝ → E) (v : ℝ → E → E) : ℝ → E → E :=
  fun s y => v (t₀ + r * s) (X s + r • y) - r⁻¹ • m s

/-- The cutoff `ηh(t, p) = η((t − t₀)/r, (p − (Y((t − t₀)/r), 0))/r)` in the original variables. -/
def pullCutoff (t₀ r : ℝ) (Y : ℝ → E) (η : ℝ → P → ℝ) : ℝ → P → ℝ :=
  fun t p => η ((t - t₀) / r) (r⁻¹ • (p - pt (Y ((t - t₀) / r)) 0))

/-- The shifted cutoff `η(s, q − (d(s), 0))`. -/
def shiftCutoff (d : ℝ → E) (η : ℝ → P → ℝ) : ℝ → P → ℝ := fun s q => η s (q - pt (d s) 0)

theorem fderiv_shiftCutoff (d : ℝ → E) (η : ℝ → P → ℝ) (s : ℝ) (q : P) :
    fderiv ℝ (shiftCutoff d η s) q = fderiv ℝ (η s) (q - pt (d s) 0) := by
  have : shiftCutoff d η s = fun q => η s (q + -pt (d s) 0) := by
    funext q; simp [shiftCutoff, sub_eq_add_neg]
  rw [this, fderiv_comp_add_right, ← sub_eq_add_neg]

/-- `(x, 0)` as a continuous linear map. -/
def pt0 : E →L[ℝ] P :=
  (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E ℝ)

theorem pt0_apply (x : E) : pt0 x = pt x 0 := rfl

theorem measurable_reframe {t₀ r : ℝ} {X : ℝ → E} (hX : Measurable X) {θ : ℝ → E → ℝ}
    (hθ : Measurable (Function.uncurry θ)) :
    Measurable (Function.uncurry (reframe t₀ r X θ)) :=
  hθ.comp ((measurable_const.add (measurable_fst.const_mul r)).prodMk
    ((hX.comp measurable_fst).add (measurable_snd.const_smul r)))

theorem measurable_reframeDrift {t₀ r : ℝ} {X m : ℝ → E} (hX : Measurable X) (hm : Measurable m)
    {v : ℝ → E → E} (hv : Measurable (Function.uncurry v)) :
    Measurable (Function.uncurry (reframeDrift t₀ r X m v)) :=
  (hv.comp ((measurable_const.add (measurable_fst.const_mul r)).prodMk
    ((hX.comp measurable_fst).add (measurable_snd.const_smul r)))).sub
    ((hm.comp measurable_fst).const_smul r⁻¹)

/-! ### The pulled-back cutoff -/

/-- The affine homeomorphism `p ↦ r⁻¹ (p − (c, 0))`, inverse of `affP c r`. -/
def affPHomeo (c : E) {r : ℝ} (hr : r ≠ 0) : P ≃ₜ P where
  toFun p := r⁻¹ • (p - pt c 0)
  invFun := affP c r
  left_inv p := affP_inv c hr p
  right_inv q := inv_affP c hr q
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_affP c r

theorem coe_affPHomeo (c : E) {r : ℝ} (hr : r ≠ 0) :
    ⇑(affPHomeo c hr) = fun p => r⁻¹ • (p - pt c 0) := rfl

/-- The pulled-back cutoff at time `t₀ + r s`. -/
theorem pullCutoff_apply (t₀ : ℝ) {r : ℝ} (hr : r ≠ 0) (Y : ℝ → E) (η : ℝ → P → ℝ) (s : ℝ) :
    pullCutoff t₀ r Y η (t₀ + r * s) = fun p => η s (r⁻¹ • (p - pt (Y s) 0)) := by
  funext p
  simp only [pullCutoff, add_sub_cancel_left, mul_div_cancel_left₀ _ hr]

/-- The pulled-back cutoff at time `t₀ + r s` is the shifted cutoff composed with the inverse of
`affP (X s) r`, where `d = r⁻¹ (Y − X)`. -/
theorem pullCutoff_eq_shift (t₀ : ℝ) {r : ℝ} (hr : r ≠ 0) (X Y : ℝ → E) (η : ℝ → P → ℝ) (s : ℝ) :
    pullCutoff t₀ r Y η (t₀ + r * s) =
      fun p => shiftCutoff (fun s => r⁻¹ • (Y s - X s)) η s (r⁻¹ • (p - pt (X s) 0)) := by
  rw [pullCutoff_apply t₀ hr]
  funext p
  simp only [shiftCutoff]
  congr 2
  rw [show pt (r⁻¹ • (Y s - X s)) 0 = r⁻¹ • pt (Y s - X s) 0 by rw [smul_pt, mul_zero],
    ← smul_sub, sub_sub, pt_add, add_sub_cancel, add_zero]

theorem contDiff_pullCutoff {t₀ r : ℝ} {Y : ℝ → E} (hY : ContDiff ℝ 2 Y)
    {η : ℝ → P → ℝ} (hη : ContDiff ℝ 2 (Function.uncurry η)) :
    ContDiff ℝ 2 (Function.uncurry (pullCutoff t₀ r Y η)) := by
  have h1 : ContDiff ℝ 2 fun t : ℝ => (t - t₀) / r := by fun_prop
  have h2 : ContDiff ℝ 2 fun tp : ℝ × P => (tp.1 - t₀) / r := h1.comp contDiff_fst
  have hpt : ContDiff ℝ 2 fun x : E => pt x 0 := by
    change ContDiff ℝ 2 (pt0 : E →L[ℝ] P)
    exact (pt0 : E →L[ℝ] P).contDiff
  have h3 : ContDiff ℝ 2 fun tp : ℝ × P => r⁻¹ • (tp.2 - pt (Y ((tp.1 - t₀) / r)) 0) :=
    (contDiff_snd.sub (hpt.comp (hY.comp h2))).const_smul r⁻¹
  exact hη.comp (h2.prodMk h3)

theorem isBoxCutoff_pullCutoff {t₀ r R R' : ℝ} (hr : 0 < r) (hR : r * R' ≤ R) {Y : ℝ → E}
    (hY : ∀ s, ∀ i, |Y s i| + r * R' ≤ R) {η : ℝ → P → ℝ}
    (hη : ∀ s, IsBoxCutoff R' (η s)) (t : ℝ) : IsBoxCutoff R (pullCutoff t₀ r Y η t) := by
  set s := (t - t₀) / r
  have he : pullCutoff t₀ r Y η t = η s ∘ affPHomeo (Y s) hr.ne' := rfl
  obtain ⟨h1, h2, h3⟩ := hη s
  refine ⟨?_, ?_, ?_⟩
  · rw [he]; exact h1.comp (by rw [coe_affPHomeo]; fun_prop)
  · rw [he]; exact h2.comp_homeomorph _
  · rw [he, tsupport, Function.support_comp_eq_preimage, ← Homeomorph.preimage_closure]
    intro p hp
    have hq : (affPHomeo (Y s) hr.ne') p ∈ box R' := h3 hp
    rw [coe_affPHomeo] at hq
    obtain ⟨hx, hz⟩ := hq
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, ofLp_pt, sub_zero, smul_eq_mul] at hx hz
    rw [mem_cube_zero_iff] at hx
    refine ⟨mem_cube_zero_iff.2 fun i => ?_, ?_⟩
    · have := hx i
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr,
        inv_mul_lt_iff₀ hr] at this
      have hYi := hY s i
      calc |(WithLp.ofLp p).1 i| = |Y s i + ((WithLp.ofLp p).1 i - Y s i)| := by ring_nf
        _ ≤ |Y s i| + |(WithLp.ofLp p).1 i - Y s i| := abs_add_le _ _
        _ < |Y s i| + r * R' := by linarith
        _ ≤ R := hYi
    · rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr] at hz
      linarith

/-! ### The terms of the inequality at a fixed time -/

/-- The pulled-back cutoff at `(c + r y, 0)` is the shifted cutoff at `(y, 0)`. -/
theorem pull_apply_pt (ζ : P → ℝ) (c : E) {r : ℝ} (hr : r ≠ 0) (y : E) :
    ζ (r⁻¹ • (pt (c + r • y) 0 - pt c 0)) = ζ (pt y 0) := by
  rw [show pt (c + r • y) 0 = affP c r (pt y 0) by rw [affP_pt, mul_zero], inv_affP c hr]

/-- The gradient term at a fixed time. -/
theorem lintegral_truncGradSq_pull (ζ F : P → ℝ) (c : E) {r : ℝ} (hr : 0 < r) (k : ℝ) :
    ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (truncGradSq (fun p => ζ (r⁻¹ • (p - pt c 0))) F k p) =
      ENNReal.ofReal (r ^ (N + 1) * r⁻¹ ^ 2) *
        ∫⁻ q in upperHalfSpace E, ENNReal.ofReal (truncGradSq ζ (fun q => F (affP c r q)) k q) := by
  rw [lintegral_H_affine hr c, ENNReal.ofReal_mul (by positivity), mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext q
  rw [truncGradSq_affP ζ F c hr.ne', ENNReal.ofReal_mul (by positivity)]

/-- The cutoff-gradient term at a fixed time. -/
theorem lintegral_cutoffGradSq_pull (ζ F : P → ℝ) (c : E) {r : ℝ} (hr : 0 < r) (k : ℝ) :
    ∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq (fun p => ζ (r⁻¹ • (p - pt c 0))) F k p)
        =
      ENNReal.ofReal (r ^ (N + 1) * r⁻¹ ^ 2) *
        ∫⁻ q in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq ζ (fun q => F (affP c r q)) k q)
            := by
  rw [lintegral_H_affine hr c, ENNReal.ofReal_mul (by positivity), mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext q
  rw [cutoffGradSq_affP ζ F c hr.ne', ENNReal.ofReal_mul (by positivity)]

/-- The boundary term at a fixed time. -/
theorem lintegral_bottom_pull (ζ : P → ℝ) (c : E) {r : ℝ} (hr : 0 < r) (g : E → ℝ) :
    ∫⁻ x, ENNReal.ofReal (ζ (r⁻¹ • (pt x 0 - pt c 0)) ^ 2 * g x) =
      ENNReal.ofReal (r ^ N) * ∫⁻ y, ENNReal.ofReal (ζ (pt y 0) ^ 2 * g (c + r • y)) := by
  rw [lintegral_E_affine hr c]
  congr 2; funext y
  rw [pull_apply_pt ζ c hr.ne']

/-- The drift term at a fixed time. -/
theorem integral_drift_pull (ζ : P → ℝ) (c : E) {r : ℝ} (hr : 0 < r) (w : E → E) (g : E → ℝ) :
    ∫ x, ζ (r⁻¹ • (pt x 0 - pt c 0)) * fderiv ℝ (fun p => ζ (r⁻¹ • (p - pt c 0))) (pt x 0)
        (pt (w x) 0) * g x =
      r ^ N * (r⁻¹ * ∫ y, ζ (pt y 0) * fderiv ℝ ζ (pt y 0) (pt (w (c + r • y)) 0) * g (c + r • y)) := by
  rw [integral_E_affine hr c]
  congr 1
  rw [← integral_const_mul]
  congr 1; funext y
  rw [pull_apply_pt ζ c hr.ne', show pt (c + r • y) 0 = affP c r (pt y 0) by rw [affP_pt, mul_zero],
    fderiv_pullP ζ c hr.ne', ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The time derivative of the pulled-back cutoff. -/
theorem deriv_pullCutoff {t₀ r : ℝ} (hr : r ≠ 0) {Y : ℝ → E} (hY : Differentiable ℝ Y)
    {η : ℝ → P → ℝ} (hη : Differentiable ℝ (Function.uncurry η)) (p : P) (t : ℝ) :
    deriv (fun t => pullCutoff t₀ r Y η t p) t =
      r⁻¹ * fderiv ℝ (Function.uncurry η) ((t - t₀) / r, r⁻¹ • (p - pt (Y ((t - t₀) / r)) 0))
        (1, -(r⁻¹ • pt (deriv Y ((t - t₀) / r)) 0)) := by
  set σ : ℝ → ℝ := fun t => (t - t₀) / r
  have hσ : HasDerivAt σ r⁻¹ t := by
    simpa [σ, div_eq_mul_inv] using ((hasDerivAt_id t).sub_const t₀).mul_const r⁻¹
  have hYσ : HasDerivAt (fun t => Y (σ t)) (r⁻¹ • deriv Y (σ t)) t :=
    (hY (σ t)).hasDerivAt.scomp t hσ
  have hpt : HasDerivAt (fun t => pt (Y (σ t)) 0) (r⁻¹ • pt (deriv Y (σ t)) 0) t := by
    have := pt0.hasFDerivAt.comp_hasDerivAt t hYσ
    simpa [Function.comp_def, pt0_apply] using this
  have hκ : HasDerivAt (fun t => r⁻¹ • (p - pt (Y (σ t)) 0))
      (r⁻¹ • (0 - r⁻¹ • pt (deriv Y (σ t)) 0)) t :=
    ((hasDerivAt_const t p).sub hpt).const_smul r⁻¹
  have hc := (hη (σ t, r⁻¹ • (p - pt (Y (σ t)) 0))).hasFDerivAt.comp_hasDerivAt t (hσ.prodMk hκ)
  rw [show (fun t => pullCutoff t₀ r Y η t p) =
    Function.uncurry η ∘ fun t => (σ t, r⁻¹ • (p - pt (Y (σ t)) 0)) from rfl, hc.deriv]
  rw [show (r⁻¹, r⁻¹ • (0 - r⁻¹ • pt (deriv Y (σ t)) 0)) =
    r⁻¹ • ((1 : ℝ), -(r⁻¹ • pt (deriv Y (σ t)) 0)) by
      simp [Prod.smul_mk]]
  rw [map_smul, smul_eq_mul]

/-- A property holding a.e. on `(a, b)` holds a.e. at `t₀ + r s` for `s ∈ (a', b')` when
`(a', b')` maps into `(a, b)`. -/
theorem ae_Ioo_affine {a b a' b' t₀ r : ℝ} (hr : 0 < r) (ha : a ≤ t₀ + r * a') (hb : t₀ + r * b' ≤ b)
    {p : ℝ → Prop} (h : ∀ᵐ t ∂(volume.restrict (Ioo a b)), p t) :
    ∀ᵐ s ∂(volume.restrict (Ioo a' b')), p (t₀ + r * s) := by
  rw [ae_restrict_iff' measurableSet_Ioo] at h ⊢
  have hq : Measure.QuasiMeasurePreserving (fun s : ℝ => t₀ + r * s) volume volume := by
    refine (measurePreserving_add_left volume t₀).quasiMeasurePreserving.comp ⟨by fun_prop, ?_⟩
    rw [Real.map_volume_mul_left hr.ne']
    exact Measure.smul_absolutelyContinuous
  refine (hq.ae h).mono fun s hs hs' => hs ⟨?_, ?_⟩
  · nlinarith [hs'.1]
  · nlinarith [hs'.2]

/-! ### The inequality in the new variables, with a shifted cutoff -/

/-- The integrand `η(s, (y, 0) − (d(s), 0)) · Dη(s, (y, 0) − (d(s), 0))(W(s, y)) · (Θ(s, y) − k)₊²`
(the "`∂ₜη` and `∇η · w`" terms are the cases `W = (1, w)`, `W = (0, w)`). -/
def drf (η : ℝ → P → ℝ) (d : ℝ → E) (Θ : ℝ → E → ℝ) (k : ℝ) (W : ℝ → E → ℝ × P) (s : ℝ)
    (y : E) : ℝ :=
  shiftCutoff d η s (pt y 0) * fderiv ℝ (Function.uncurry η) (s, pt y 0 - pt (d s) 0) (W s y) *
    max (Θ s y - k) 0 ^ 2

/-- The energy inequality for `Θ` on `(s₁, s₂]`, tested with the shifted cutoff
`η(s, q − (d(s), 0))`, with the frame velocity `g` and the untransformed drift `V₀`. -/
def ShiftedIneq (Θ : ℝ → E → ℝ) (V₀ : ℝ → E → E) (η : ℝ → P → ℝ) (d g : ℝ → E)
    (r k s₁ s₂ : ℝ) : Prop :=
  let ζ := shiftCutoff d η
  let grad := ∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
    ENNReal.ofReal (truncGradSq (ζ s) (poissonExtension (Θ s)) k q)
  let bottom := fun s => ∫⁻ y, ENNReal.ofReal (ζ s (pt y 0) ^ 2 * max (Θ s y - k) 0 ^ 2)
  let cut := ∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
    ENNReal.ofReal (cutoffGradSq (ζ s) (poissonExtension (Θ s)) k q)
  grad < ⊤ ∧ bottom s₂ < ⊤ ∧
    grad.toReal + (bottom s₂).toReal / 2 ≤ (bottom s₁).toReal / 2 + cut.toReal +
      (∫ s in Ioc s₁ s₂, ∫ y, drf η d Θ k (fun s _ => (1, -(r⁻¹ • pt (g s) 0))) s y) +
      ∫ s in Ioc s₁ s₂, ∫ y, drf η d Θ k (fun s y => (0, pt (V₀ s y) 0)) s y

/-- **The energy inequality in a `C²` moving frame.** For `Θ(s, y) = θ(t₀ + r s, X(s) + r y)`,
the inequality with the shifted cutoff, shift `d = (Y − X)/r`, frame velocity `Y'` and drift
`v(t₀ + r s, X(s) + r y)` follows from `LocalEnergyDrift θ v a b R`, if the pulled-back cutoffs
fit in `box R`. -/
theorem frame_shiftedIneq {θ : ℝ → E → ℝ} {v : ℝ → E → E} {a b R : ℝ}
    (h : LocalEnergyDrift θ v a b R) {t₀ r a' b' R' : ℝ} (hr : 0 < r)
    (ha : a ≤ t₀ + r * a') (hb : t₀ + r * b' ≤ b) (hR : r * R' ≤ R) (X : ℝ → E) {Y : ℝ → E}
    (hY : ContDiff ℝ 2 Y) (hYbox : ∀ s, ∀ i, |Y s i| + r * R' ≤ R) (k : ℝ) {η : ℝ → P → ℝ}
    (hη : ContDiff ℝ 2 (Function.uncurry η)) (hηbox : ∀ s, IsBoxCutoff R' (η s)) :
    ∀ᵐ s₁ ∂(volume.restrict (Ioo a' b')), ∀ s₂, s₁ < s₂ → s₂ ≤ b' →
      ShiftedIneq (reframe t₀ r X θ) (fun s y => v (t₀ + r * s) (X s + r • y)) η
        (fun s => r⁻¹ • (Y s - X s)) (deriv Y) r k s₁ s₂ := by
  have hη1 : Differentiable ℝ (Function.uncurry η) := hη.differentiable (by norm_num)
  have hY1 : Differentiable ℝ Y := hY.differentiable (by norm_num)
  set d : ℝ → E := fun s => r⁻¹ • (Y s - X s)
  set ζ := shiftCutoff d η
  have hpull : ∀ s, pullCutoff t₀ r Y η (t₀ + r * s) = fun p => ζ s (r⁻¹ • (p - pt (X s) 0)) :=
    pullCutoff_eq_shift t₀ hr.ne' X Y η
  have hdpt : ∀ s y, r⁻¹ • (pt (X s + r • y) 0 - pt (Y s) 0) = pt y 0 - pt (d s) 0 := fun s y => by
    simp only [d, smul_pt, pt_sub, sub_zero, mul_zero]
    congr 1
    rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; abel
  have hmain := h k (pullCutoff t₀ r Y η) (contDiff_pullCutoff hY hη)
    (isBoxCutoff_pullCutoff hr hR hYbox hηbox)
  refine (ae_Ioo_affine hr ha hb hmain).mono fun s₁ hs₁ s₂ h12 h2 => ?_
  have h12' : t₀ + r * s₁ < t₀ + r * s₂ := by nlinarith
  obtain ⟨hgrad, hbot, hineq⟩ := hs₁ (t₀ + r * s₂) h12' (by nlinarith)
  have hrN : (0 : ℝ) < r ^ N := by positivity
  have hrN' : ENNReal.ofReal (r ^ N) ≠ 0 := by simp [hrN]
  have hfac : ENNReal.ofReal r * ENNReal.ofReal (r ^ (N + 1) * r⁻¹ ^ 2) = ENNReal.ofReal (r ^ N) := by
    rw [← ENNReal.ofReal_mul hr.le]; congr 1; field_simp; ring
  -- the terms
  have egrad : (∫⁻ t in Ioc (t₀ + r * s₁) (t₀ + r * s₂), ∫⁻ p in upperHalfSpace E,
      ENNReal.ofReal (truncGradSq (pullCutoff t₀ r Y η t) (poissonExtension (θ t)) k p)) =
      ENNReal.ofReal (r ^ N) * ∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
        ENNReal.ofReal (truncGradSq (ζ s) (poissonExtension (reframe t₀ r X θ s)) k q) := by
    rw [lintegral_Ioc_affine hr, ← hfac, mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext s
    rw [hpull s, lintegral_truncGradSq_pull (ζ s) _ (X s) hr k,
      show poissonExtension (reframe t₀ r X θ s) = fun q => poissonExtension (θ (t₀
          + r * s)) (affP (X s) r q) from
        funext fun q => poissonExt_comp_affine hr _ _ q]
  have ecut : (∫⁻ t in Ioc (t₀ + r * s₁) (t₀ + r * s₂), ∫⁻ p in upperHalfSpace E,
      ENNReal.ofReal (cutoffGradSq (pullCutoff t₀ r Y η t) (poissonExtension (θ t)) k p)) =
      ENNReal.ofReal (r ^ N) * ∫⁻ s in Ioc s₁ s₂, ∫⁻ q in upperHalfSpace E,
        ENNReal.ofReal (cutoffGradSq (ζ s) (poissonExtension (reframe t₀ r X θ s)) k q) := by
    rw [lintegral_Ioc_affine hr, ← hfac, mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext s
    rw [hpull s, lintegral_cutoffGradSq_pull (ζ s) _ (X s) hr k,
      show poissonExtension (reframe t₀ r X θ s) = fun q => poissonExtension (θ (t₀
          + r * s)) (affP (X s) r q) from
        funext fun q => poissonExt_comp_affine hr _ _ q]
  have ebot : ∀ s, (∫⁻ x, ENNReal.ofReal (pullCutoff t₀ r Y η (t₀ + r * s) (pt x 0) ^ 2 *
      max (θ (t₀ + r * s) x - k) 0 ^ 2)) = ENNReal.ofReal (r ^ N) *
        ∫⁻ y, ENNReal.ofReal (ζ s (pt y 0) ^ 2 * max (reframe t₀ r X θ s y - k) 0 ^ 2) := fun s => by
    rw [hpull s]
    exact lintegral_bottom_pull (ζ s) (X s) hr (fun x => max (θ (t₀ + r * s) x - k) 0 ^ 2)
  have edt : (∫ t in Ioc (t₀ + r * s₁) (t₀ + r * s₂), ∫ x, pullCutoff t₀ r Y η t (pt x 0) *
      deriv (fun s => pullCutoff t₀ r Y η s (pt x 0)) t * max (θ t x - k) 0 ^ 2) =
      r ^ N * ∫ s in Ioc s₁ s₂, ∫ y,
        drf η d (reframe t₀ r X θ) k (fun s _ => (1, -(r⁻¹ • pt (deriv Y s) 0))) s y := by
    rw [integral_Ioc_affine hr t₀ h12.le]
    have hs : ∀ s, (∫ x, pullCutoff t₀ r Y η (t₀ + r * s) (pt x 0) *
        deriv (fun s => pullCutoff t₀ r Y η s (pt x 0)) (t₀ + r * s) *
        max (θ (t₀ + r * s) x - k) 0 ^ 2) = r ^ N * r⁻¹ * ∫ y,
          drf η d (reframe t₀ r X θ) k (fun s _ => (1, -(r⁻¹ • pt (deriv Y s) 0))) s y := fun s => by
      rw [integral_E_affine hr (X s), mul_assoc]
      congr 1
      rw [← integral_const_mul]
      congr 1; funext y
      rw [deriv_pullCutoff hr.ne' hY1 hη1, hpull s]
      simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne', hdpt]
      rw [pull_apply_pt (ζ s) (X s) hr.ne']
      simp only [drf, reframe, ζ, shiftCutoff]
      ring
    simp_rw [hs]
    rw [integral_const_mul, ← mul_assoc, show r * (r ^ N * r⁻¹) = r ^ N by field_simp]
  have edr : (∫ t in Ioc (t₀ + r * s₁) (t₀ + r * s₂), ∫ x, pullCutoff t₀ r Y η t (pt x 0) *
      fderiv ℝ (pullCutoff t₀ r Y η t) (pt x 0) (pt (v t x) 0) * max (θ t x - k) 0 ^ 2) =
      r ^ N * ∫ s in Ioc s₁ s₂, ∫ y, drf η d (reframe t₀ r X θ) k
        (fun s y => (0, pt (v (t₀ + r * s) (X s + r • y)) 0)) s y := by
    rw [integral_Ioc_affine hr t₀ h12.le]
    have hs : ∀ s, (∫ x, pullCutoff t₀ r Y η (t₀ + r * s) (pt x 0) *
        fderiv ℝ (pullCutoff t₀ r Y η (t₀ + r * s)) (pt x 0) (pt (v (t₀ + r * s) x) 0) *
        max (θ (t₀ + r * s) x - k) 0 ^ 2) = r ^ N * r⁻¹ * ∫ y, drf η d (reframe t₀ r X θ) k
          (fun s y => (0, pt (v (t₀ + r * s) (X s + r • y)) 0)) s y := fun s => by
      rw [hpull s, integral_drift_pull (ζ s) (X s) hr, mul_assoc]
      refine congrArg (fun z => r ^ N * (r⁻¹ * z)) ?_
      congr 1; funext y
      simp only [drf, reframe, ζ, fderiv_shiftCutoff, shiftCutoff]
      rw [fderiv_eq_fderiv_uncurry (hη1 _)]
    simp_rw [hs]
    rw [integral_const_mul, ← mul_assoc, show r * (r ^ N * r⁻¹) = r ^ N by field_simp]
  beta_reduce at hineq hbot
  rw [egrad, ecut, ebot, ebot, edt, edr] at hineq
  rw [egrad] at hgrad
  rw [ebot] at hbot
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hrN.le] at hineq
  refine ⟨ENNReal.lt_top_of_mul_ne_top_right hgrad.ne hrN',
    ENNReal.lt_top_of_mul_ne_top_right hbot.ne hrN', ?_⟩
  refine le_of_mul_le_mul_left (a := r ^ N) ?_ hrN
  linarith [hineq]

end CaffarelliVasseur2010
