import PDEResearchLib.KineticTheory.Boltzmann.WeakForm

/-!
# Conservation laws of the Boltzmann weak form

For the weak form in cancellation form (`weakCollision`, `Boltzmann/WeakForm`) and a kernel with
finite momentum transfer (ADVW (10)), the collision invariants `1`, `⟪e, v⟫`, `|v|²` are computed
explicitly. Let `Λ(z) = ∫ B(z, σ)(1 − ⟪ẑ, σ⟫) dσ` (`momentumTransferCrossSection`; `Λ(z) =
c_b Φ(|z|)` for `z ≠ 0`, `c_b` the cross-section of ADVW (10)). For every `v, v⋆` the inner
integrals of `weakCollision` are

* `0` for `φ = c` constant;
* `−½ Λ(v − v⋆) ⟪e, v − v⋆⟫` for `φ = ⟪e, ·⟫` (`integral_angularRemainder_inner_add`);
* `½ Λ(v − v⋆)(|v⋆|² − |v|²)` for `φ = |·|²` (`integral_angularRemainder_norm_sq_add`).

The two last are antisymmetric under `v ↔ v⋆`. Hence, exactly:

* **mass**: `⟨Q(f, g), c⟩ = 0` for every kernel and every `f, g` (`weakCollision_const`);
* **momentum, energy**: the bilinear `Q(f, g)` alone does *not* conserve them; what holds is
  `⟨Q(f, g) + Q(g, f), ψ⟩ = 0` (`weakCollision_inner_add_swap`, `weakCollision_norm_sq_add_swap`),
  in particular `⟨Q(f, f), ψ⟩ = 0` (`weakCollision_self_inner`, `weakCollision_self_norm_sq`),
  under integrability of `f(v⋆) g(v) Λ(v − v⋆) ⟪e, v − v⋆⟫`, resp.
  `f(v⋆) g(v) Λ(v − v⋆)(|v⋆|² − |v|²)` — exactly the integrand, needed to exchange the order of
  integration.

The closed formulas `weakCollision_inner`, `weakCollision_norm_sq` need no hypothesis on `f, g`.
The test functions `⟪e, ·⟫` and `|·|²` are not in `W^{2,∞}`; the inner integrals still converge
absolutely (`integrable_ite_not_le_one_smul`, `integrable_B_mul_one_sub`).
-/

open MeasureTheory Real Set Metric
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- The **momentum-transfer cross-section** `Λ(z) = ∫ B(z, σ)(1 − ⟪ẑ, σ⟫) dσ`; it is
`c_b Φ(|z|)` for `z ≠ 0` (`momentumTransferCrossSection_eq_mul_kin`), finite under ADVW (10). -/
def momentumTransferCrossSection (K : CollisionKernel d) (z : Vel d) : ℝ :=
  ∫ σ : sphere (0 : Vel d) 1, K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) ∂(sphereMeasure d)

/-- Away from zero relative velocity, the momentum-transfer cross section is a nonnegative
constant times the kinetic factor evaluated at the relative speed. -/
theorem momentumTransferCrossSection_eq_mul_kin (K : CollisionKernel d) :
    ∃ c, 0 ≤ c ∧ ∀ z : Vel d, z ≠ 0 → momentumTransferCrossSection K z = c * K.kin ‖z‖ := by
  obtain ⟨c, hc, hcz⟩ := K.exists_integral_ang_mul_one_sub_eq
  refine ⟨c, hc, fun z hz => ?_⟩
  rw [momentumTransferCrossSection, ← hcz z hz, mul_comm, ← integral_const_mul]
  simp only [CollisionKernel.B, mul_assoc]

/-- `momentumTransferCrossSection K (-z)` equals `momentumTransferCrossSection K z`. -/
theorem momentumTransferCrossSection_neg (K : CollisionKernel d) (z : Vel d) :
    momentumTransferCrossSection K (-z) = momentumTransferCrossSection K z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [neg_zero]
  obtain ⟨c, -, hcz⟩ := momentumTransferCrossSection_eq_mul_kin K
  rw [hcz z hz, hcz (-z) (neg_ne_zero.2 hz), norm_neg]

namespace HasFiniteMomentumTransfer

variable {K : CollisionKernel d} (hK : HasFiniteMomentumTransfer K)
include hK

/-- `(fun σ : sphere (0 : Vel d) 1 => K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖))` is integrable with respect to
`sphereMeasure d`. -/
theorem integrable_B_mul_one_sub (z : Vel d) :
    Integrable (fun σ : sphere (0 : Vel d) 1 => K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖))
      (sphereMeasure d) :=
  ((hK.integrable_ang_mul z).const_mul (K.kin ‖z‖)).congr
    (ae_of_all _ fun σ => by simp only [CollisionKernel.B]; ring)

/-- `σ ↦ B(z, σ) 1_{|v′−v| > 1}` is integrable: there `1 < |z|²(1 − cos θ)/2`. -/
theorem integrable_ite_not_le_one (z : Vel d) :
    Integrable (fun σ : sphere (0 : Vel d) 1 =>
      if ¬‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ else 0) (sphereMeasure d) := by
  refine (hK.integrable_B_smul z (G := fun σ : sphere (0 : Vel d) 1 =>
    if ¬‖postVelStar z 0 σ‖ ≤ 1 then (1 : ℝ) else 0)
    (Measurable.ite (measurableSet_le (f := fun σ : sphere (0 : Vel d) 1 =>
      ‖postVelStar z 0 σ‖) (by fun_prop) measurable_const).compl measurable_const
      measurable_const).aestronglyMeasurable (‖z‖ ^ 2 / 2) fun σ => ?_).congr
    (ae_of_all _ fun σ => by simp only [smul_eq_mul]; split_ifs <;> simp)
  have hσ := norm_eq_of_mem_sphere σ
  have h0 := one_sub_inner_div_norm_nonneg z hσ
  by_cases h : ‖postVelStar z 0 σ‖ ≤ 1
  · rw [if_neg (not_not.2 h), norm_zero]
    positivity
  · rw [if_pos h, norm_one]
    have h1 : 1 < ‖postVelStar z 0 σ‖ ^ 2 := one_lt_pow₀ (not_le.1 h) two_ne_zero
    rw [norm_postVelStar_zero_sq_eq z hσ] at h1
    linarith

/-- `(fun σ : sphere (0 : Vel d) 1 => (if ¬‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ else 0) •
(-postVelStar z 0 σ))` is integrable with respect to `sphereMeasure d`. -/
theorem integrable_ite_not_le_one_smul (z : Vel d) :
    Integrable (fun σ : sphere (0 : Vel d) 1 =>
      (if ¬‖postVelStar z 0 σ‖ ≤ 1 then K.B z σ else 0) • (-postVelStar z 0 σ))
      (sphereMeasure d) :=
  (hK.integrable_ite_not_le_one z).smul_bdd ‖z‖ (by fun_prop) (ae_of_all _ fun σ => by
    rw [norm_neg]; exact norm_postVelStar_zero_le z (norm_eq_of_mem_sphere σ))

/-- The two halves of `Λ`: `∫ B 1_{|v′−v| > 1} (1 − cos θ) + ∫ B 1_{|v′−v| ≤ 1} (1 − cos θ) = Λ`. -/
private theorem integral_ite_add_integral_ite (z : Vel d) :
    (∫ σ : sphere (0 : Vel d) 1, (if ¬‖postVelStar z 0 σ‖ ≤ 1 then
        K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0) ∂(sphereMeasure d)) +
      (∫ σ : sphere (0 : Vel d) 1, (if ‖postVelStar z 0 σ‖ ≤ 1 then
        K.B z σ * (1 - ⟪z, σ⟫ / ‖z‖) else 0) ∂(sphereMeasure d)) =
      momentumTransferCrossSection K z := by
  have hS : MeasurableSet {σ : sphere (0 : Vel d) 1 | ‖postVelStar z 0 σ‖ ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  have h1 := (hK.integrable_B_mul_one_sub z).indicator hS.compl
  have h2 := (hK.integrable_B_mul_one_sub z).indicator hS
  rw [← integral_add (h1.congr (ae_of_all _ fun σ => by simp [Set.indicator_apply]))
    (h2.congr (ae_of_all _ fun σ => by simp [Set.indicator_apply])),
    momentumTransferCrossSection]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only
  split_ifs <;> simp_all

/-- The inner integrals of `weakCollision` for the momentum `ψ(v) = ⟪e, v⟫`:
`∫ R dσ + Dψ(v) M(v − v⋆) = −½ Λ(v − v⋆) ⟪e, v − v⋆⟫`. -/
theorem integral_angularRemainder_inner_add (e v vs : Vel d) :
    (∫ σ, angularRemainder K (fun x => ⟪e, x⟫) v vs σ ∂(sphereMeasure d)) +
      fderiv ℝ (fun x : Vel d => ⟪e, x⟫) v (momentumTransfer K (v - vs)) =
      -(1 / 2) * (momentumTransferCrossSection K (v - vs) * ⟪e, v - vs⟫) := by
  have hD : fderiv ℝ (fun x : Vel d => ⟪e, x⟫) v = innerSL ℝ e := by
    have : (fun x : Vel d => ⟪e, x⟫) = ⇑(innerSL ℝ e) :=
      funext fun x => by simp
    rw [this, ContinuousLinearMap.fderiv]
  have hR : ∀ σ : sphere (0 : Vel d) 1, angularRemainder K (fun x => ⟪e, x⟫) v vs σ =
      ⟪e, (if ¬‖postVelStar (v - vs) 0 σ‖ ≤ 1 then K.B (v - vs) σ else 0) •
        (-postVelStar (v - vs) 0 σ)⟫ := by
    intro σ
    have hv : postVel v vs σ = v + -postVelStar (v - vs) 0 σ := by
      rw [← postVel_sub_self_eq_neg]; abel
    simp only [angularRemainder, hD, innerSL_apply_apply]
    rw [postVel_sub_self_eq_neg, norm_neg, hv, inner_add_right]
    split_ifs <;> simp [inner_smul_right]
  rw [integral_congr_ae (ae_of_all _ hR),
    integral_inner (hK.integrable_ite_not_le_one_smul (v - vs)),
    integral_ite_B_smul_neg_postVelStar_eq K (v - vs) (fun x => ¬x ≤ 1)
      (hK.integrable_ite_not_le_one (v - vs)),
    hD, innerSL_apply_apply, momentumTransfer, ← inner_add_right, ← add_smul, inner_smul_right,
    ← integral_ite_add_integral_ite hK (v - vs)]
  ring

/-- The inner integrals of `weakCollision` for the energy `ψ(v) = |v|²`:
`∫ R dσ + Dψ(v) M(v − v⋆) = ½ Λ(v − v⋆)(|v⋆|² − |v|²)`. -/
theorem integral_angularRemainder_norm_sq_add (v vs : Vel d) :
    (∫ σ, angularRemainder K (fun x => ‖x‖ ^ 2) v vs σ ∂(sphereMeasure d)) +
      fderiv ℝ (fun x : Vel d => ‖x‖ ^ 2) v (momentumTransfer K (v - vs)) =
      1 / 2 * (momentumTransferCrossSection K (v - vs) * (‖vs‖ ^ 2 - ‖v‖ ^ 2)) := by
  have hD : fderiv ℝ (fun x : Vel d => ‖x‖ ^ 2) v = 2 • innerSL ℝ v := fderiv_norm_sq_apply v
  have hR : ∀ σ : sphere (0 : Vel d) 1, angularRemainder K (fun x => ‖x‖ ^ 2) v vs σ =
      ‖v - vs‖ ^ 2 / 2 * (K.B (v - vs) σ * (1 - ⟪v - vs, σ⟫ / ‖v - vs‖)) +
        2 * ⟪v, (if ¬‖postVelStar (v - vs) 0 σ‖ ≤ 1 then K.B (v - vs) σ else 0) •
          (-postVelStar (v - vs) 0 σ)⟫ := by
    intro σ
    have hσ := norm_eq_of_mem_sphere σ
    have hv : postVel v vs σ = v + -postVelStar (v - vs) 0 σ := by
      rw [← postVel_sub_self_eq_neg]; abel
    have hw := norm_postVelStar_zero_sq_eq (v - vs) hσ
    simp only [angularRemainder, hD, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply]
    rw [postVel_sub_self_eq_neg, norm_neg, hv, norm_add_sq_real, norm_neg, hw]
    split_ifs <;> simp [inner_smul_right] <;> ring
  have hG := hK.integrable_ite_not_le_one_smul (v - vs)
  have hΛ : ∫ σ : sphere (0 : Vel d) 1, K.B (v - vs) σ * (1 - ⟪v - vs, σ⟫ / ‖v - vs‖)
      ∂(sphereMeasure d) = momentumTransferCrossSection K (v - vs) := rfl
  rw [integral_congr_ae (ae_of_all _ hR), integral_add
    ((hK.integrable_B_mul_one_sub (v - vs)).const_mul _) ((hG.const_inner v).const_mul 2),
    integral_const_mul, integral_const_mul, integral_inner hG, hΛ,
    integral_ite_B_smul_neg_postVelStar_eq K (v - vs) (fun x => ¬x ≤ 1)
      (hK.integrable_ite_not_le_one (v - vs)), hD, momentumTransfer,
    ← integral_ite_add_integral_ite hK (v - vs)]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    inner_smul_right]
  have h1 : ‖v - vs‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, vs⟫ + ‖vs‖ ^ 2 := norm_sub_sq_real v vs
  have h2 : ⟪v, v - vs⟫ = ‖v‖ ^ 2 - ⟪v, vs⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  set J₁ := ∫ σ : sphere (0 : Vel d) 1, (if ¬‖postVelStar (v - vs) 0 σ‖ ≤ 1 then
    K.B (v - vs) σ * (1 - ⟪v - vs, σ⟫ / ‖v - vs‖) else 0) ∂(sphereMeasure d)
  set J₂ := ∫ σ : sphere (0 : Vel d) 1, (if ‖postVelStar (v - vs) 0 σ‖ ≤ 1 then
    K.B (v - vs) σ * (1 - ⟪v - vs, σ⟫ / ‖v - vs‖) else 0) ∂(sphereMeasure d)
  linear_combination (J₁ + J₂) / 2 * h1 - (J₁ + J₂) * h2

/-- **The weak form tested against momentum**:
`⟨Q(f, g), ⟪e, ·⟫⟩ = −½ ∫∫ f(v⋆) g(v) Λ(v − v⋆) ⟪e, v − v⋆⟫ dv⋆ dv` (no hypothesis on `f, g`: the
identity holds for the inner integrals at every `v, v⋆`). -/
theorem weakCollision_inner (f g : Vel d → ℝ) (e : Vel d) :
    weakCollision K f g (fun x => ⟪e, x⟫) = -(1 / 2) *
      ∫ v, ∫ vs, f vs * g v * (momentumTransferCrossSection K (v - vs) * ⟪e, v - vs⟫) := by
  rw [weakCollision, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun vs => ?_)
  simp only [smul_eq_mul]
  rw [hK.integral_angularRemainder_inner_add]
  ring

/-- **The weak form tested against energy**:
`⟨Q(f, g), |·|²⟩ = ½ ∫∫ f(v⋆) g(v) Λ(v − v⋆)(|v⋆|² − |v|²) dv⋆ dv`. -/
theorem weakCollision_norm_sq (f g : Vel d → ℝ) :
    weakCollision K f g (fun x => ‖x‖ ^ 2) = 1 / 2 *
      ∫ v, ∫ vs, f vs * g v * (momentumTransferCrossSection K (v - vs) * (‖vs‖ ^ 2 - ‖v‖ ^ 2)) := by
  rw [weakCollision, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun vs => ?_)
  simp only [smul_eq_mul]
  rw [hK.integral_angularRemainder_norm_sq_add]
  ring

omit hK in
/-- Exchanging `(v, f) ↔ (v⋆, g)` in `∫∫ f(v⋆) g(v) h(v, v⋆)` for `h` antisymmetric. -/
private theorem integral_integral_swap_neg {f g : Vel d → ℝ} {h : Vel d → Vel d → ℝ}
    (hh : ∀ v vs, h vs v = -h v vs)
    (hfg : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 * h p.1 p.2)) :
    ∫ v, ∫ vs, g vs * f v * h v vs = -∫ v, ∫ vs, f vs * g v * h v vs := by
  have hsw := integral_integral_swap (f := fun v vs => f v * g vs * h vs v) hfg.swap
  rw [← hsw, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun vs => ?_)
  simp only [hh v vs]
  ring

/-- **Conservation of momentum** in symmetrized form: `⟨Q(f, g) + Q(g, f), ⟪e, ·⟫⟩ = 0` when
`f(v⋆) g(v) Λ(v − v⋆) ⟪e, v − v⋆⟫` is integrable (`Λ(z) = c_b Φ(|z|)`). The bilinear `Q(f, g)` alone
does not conserve momentum. -/
theorem weakCollision_inner_add_swap {f g : Vel d → ℝ} (e : Vel d)
    (hfg : Integrable (fun p : Vel d × Vel d =>
      f p.2 * g p.1 * (momentumTransferCrossSection K (p.1 - p.2) * ⟪e, p.1 - p.2⟫))) :
    weakCollision K f g (fun x => ⟪e, x⟫) + weakCollision K g f (fun x => ⟪e, x⟫) = 0 := by
  rw [hK.weakCollision_inner, hK.weakCollision_inner,
    integral_integral_swap_neg (h := fun v vs => momentumTransferCrossSection K (v - vs) *
      ⟪e, v - vs⟫) (fun v vs => by
        rw [← neg_sub, momentumTransferCrossSection_neg, inner_neg_right, mul_neg]) hfg]
  ring

/-- **Conservation of energy** in symmetrized form: `⟨Q(f, g) + Q(g, f), |·|²⟩ = 0` when
`f(v⋆) g(v) Λ(v − v⋆)(|v⋆|² − |v|²)` is integrable. -/
theorem weakCollision_norm_sq_add_swap {f g : Vel d → ℝ}
    (hfg : Integrable (fun p : Vel d × Vel d =>
      f p.2 * g p.1 * (momentumTransferCrossSection K (p.1 - p.2) * (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2)))) :
    weakCollision K f g (fun x => ‖x‖ ^ 2) + weakCollision K g f (fun x => ‖x‖ ^ 2) = 0 := by
  rw [hK.weakCollision_norm_sq, hK.weakCollision_norm_sq,
    integral_integral_swap_neg (h := fun v vs => momentumTransferCrossSection K (v - vs) *
      (‖vs‖ ^ 2 - ‖v‖ ^ 2)) (fun v vs => by
        rw [← neg_sub v vs, momentumTransferCrossSection_neg]; ring) hfg]
  ring

/-- **Conservation of momentum** for `Q(f, f)`. -/
theorem weakCollision_self_inner {f : Vel d → ℝ} (e : Vel d)
    (hf : Integrable (fun p : Vel d × Vel d =>
      f p.2 * f p.1 * (momentumTransferCrossSection K (p.1 - p.2) * ⟪e, p.1 - p.2⟫))) :
    weakCollision K f f (fun x => ⟪e, x⟫) = 0 := by
  linarith [hK.weakCollision_inner_add_swap e hf]

/-- **Conservation of energy** for `Q(f, f)`. -/
theorem weakCollision_self_norm_sq {f : Vel d → ℝ}
    (hf : Integrable (fun p : Vel d × Vel d =>
      f p.2 * f p.1 * (momentumTransferCrossSection K (p.1 - p.2) * (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2)))) :
    weakCollision K f f (fun x => ‖x‖ ^ 2) = 0 := by
  linarith [hK.weakCollision_norm_sq_add_swap hf]

end HasFiniteMomentumTransfer

/-- **Conservation of mass**: `⟨Q(f, g), c⟩ = 0` for constant test functions, for every kernel
and every `f, g` (the angular remainder and `Dφ` vanish identically). -/
theorem weakCollision_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : CollisionKernel d) (f g : Vel d → ℝ) (c : E) :
    weakCollision K f g (fun _ => c) = 0 := by
  simp [weakCollision, angularRemainder]

end KineticTheory.Boltzmann
