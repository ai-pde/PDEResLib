import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.SingularChange

/-!
# Three collision integrals in the angular variable `t = cos θ`

The estimates of AMSY Propositions 4.6–4.7 integrate products `b(cos θ) A(·) G(·)` against
`dv dv⋆ dσ`, with the two factors evaluated at two of the velocities `v`, `v⋆`, `v′`. This file
writes the three cases as products of an angular integral over `t = cos θ ∈ (-1, 1)` and
velocity integrals:

* `lintegral_angular_mul_pair`: factors at `(v, v⋆)` (zonal formula);
* `lintegral_angular_mul_postVel_partner`: factors at `(v, v′)` (the singular change
  `v⋆ ↦ v′` of AMSY Prop 2.3(b), `SingularChange`);
* `lintegral_angular_mul_postVel_incoming`: factors at `(v⋆, v′)` (the regular change
  `v ↦ v′` of AMSY Prop 2.3(a)).
-/

open MeasureTheory Set PDEResLib Metric
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `Vel 3`. -/
local notation "S" => sphere (0 : Vel 3) 1
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × S

/-- The base measure `dv dv⋆ dσ` of the collision integrals. -/
abbrev collisionBase : Measure Z := ((volume : Measure V).prod volume).prod (sphereMeasure 3)

/-- `cos θ = ⟪v - v⋆, σ⟫ / |v - v⋆|` at a collision point. -/
def collisionCos (x : Z) : ℝ := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖

/-- `collisionCos` is measurable. -/
theorem measurable_collisionCos : Measurable collisionCos := by
  unfold collisionCos; fun_prop

/-- `|u|^γ` at a collision point, `u = v - v⋆`. -/
def collisionSpeedPow (γ : ℝ) (x : Z) : ℝ := ‖x.1.1 - x.1.2‖ ^ γ

/-- `collisionSpeedPow γ` is measurable. -/
theorem measurable_collisionSpeedPow (γ : ℝ) : Measurable (collisionSpeedPow γ) := by
  unfold collisionSpeedPow; fun_prop

/-- The angular integral over `t = cos θ`, `2π ∫_{-1}^{1} b(t) dt`. -/
def angularIntegral (b : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Ioo (-1 : ℝ) 1, b t

/-- If `v ≠ w` and `b` is measurable, then `∫⁻ σ : S, b (⟪v - w, (σ : V)⟫ / ‖v - w‖)
∂sphereMeasure 3` equals `angularIntegral b`. -/
private theorem lintegral_sphere_comp_inner_div_norm {v w : V} (h : v ≠ w) {b : ℝ → ℝ≥0∞}
    (hb : Measurable b) :
    ∫⁻ σ : S, b (⟪v - w, (σ : V)⟫ / ‖v - w‖) ∂sphereMeasure 3 = angularIntegral b := by
  have he : ‖‖v - w‖⁻¹ • (v - w)‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr h)
  simp only [inner_div_norm_eq_inner_inv_smul]
  exact lintegral_toSphere_comp_inner_eq_lintegral_Ioo (by simp [Vel]) he hb

/-- **Zonal formula**: `∫∫∫ b(cos θ) H(v, v⋆) = (2π ∫ b) ∫∫ H`. -/
theorem lintegral_angular_mul_pair {b : ℝ → ℝ≥0∞} (hb : Measurable b) {H : V × V → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ x, b (collisionCos x) * H x.1 ∂collisionBase =
      angularIntegral b * ∫⁻ y, H y ∂((volume : Measure V).prod volume) := by
  have hm : Measurable fun x : Z => b (collisionCos x) * H x.1 :=
    (hb.comp measurable_collisionCos).mul (hH.comp measurable_fst)
  rw [lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul _ hH]
  have hset : MeasurableSet {p : V × V | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hp : ∀ᵐ p : V × V ∂((volume : Measure V).prod volume), p.1 ≠ p.2 := by
    rw [Measure.ae_prod_iff_ae_ae hset]
    exact ae_of_all _ fun v => by
      filter_upwards [(volume : Measure V).ae_ne v] with w hw
      exact Ne.symm hw
  refine lintegral_congr_ae ?_
  filter_upwards [hp] with y hy
  have hmσ : Measurable fun σ : S => b (⟪y.1 - y.2, (σ : V)⟫ / ‖y.1 - y.2‖) :=
    hb.comp (by fun_prop)
  change ∫⁻ σ : S, b (⟪y.1 - y.2, (σ : V)⟫ / ‖y.1 - y.2‖) * H y ∂sphereMeasure 3 = _
  rw [lintegral_mul_const _ hmσ, lintegral_sphere_comp_inner_div_norm hy hb]

/-- **Singular change `v⋆ ↦ v′`** (AMSY Prop 2.3(b)): for `b(1) = 0`,
`∫∫∫ |u|^γ b(cos θ) A(v) G(v′) = (2π ∫ sin^{-γ-3}(θ/2) b) ∫ A(v) ∫ |v - w|^γ G(w)`. -/
theorem lintegral_angular_mul_postVel_partner {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hb₀ : b 1 = 0) (γ : ℝ) {A G : V → ℝ≥0∞} (hA : Measurable A) (hG : Measurable G) :
    ∫⁻ x, ENNReal.ofReal (collisionSpeedPow γ x) * b (collisionCos x) * A x.1.1 *
        G (postVel x.1.1 x.1.2 x.2) ∂collisionBase =
      angularIntegral (fun t => ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-γ - 3)) * b t) *
        ∫⁻ v, A v * ∫⁻ w, ENNReal.ofReal (‖v - w‖ ^ γ) * G w := by
  have hm : Measurable fun x : Z => ENNReal.ofReal (collisionSpeedPow γ x) *
      b (collisionCos x) * A x.1.1 * G (postVel x.1.1 x.1.2 x.2) :=
    (((measurable_collisionSpeedPow γ).ennreal_ofReal.mul (hb.comp measurable_collisionCos)).mul
      (hA.comp (by fun_prop))).mul (hG.comp (by unfold postVel; fun_prop))
  have hI : Measurable fun v : V => ∫⁻ w, ENNReal.ofReal (‖v - w‖ ^ γ) * G w :=
    (((by fun_prop : Measurable fun p : V × V => ‖p.1 - p.2‖ ^ γ).ennreal_ofReal).mul
      (hG.comp measurable_snd)).lintegral_prod_right'
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm.lintegral_prod_right'.aemeasurable,
    ← lintegral_const_mul _ (f := fun v => A v * ∫⁻ w, ENNReal.ofReal (‖v - w‖ ^ γ) * G w)
      (hA.mul hI)]
  refine lintegral_congr fun v => ?_
  have h := lintegral_lintegral_power_mul_comp_postVel_partner v hb hb₀ γ hG
  have e : ∀ w, ∫⁻ σ : S, ENNReal.ofReal (collisionSpeedPow γ ((v, w), σ)) *
      b (collisionCos ((v, w), σ)) * A v * G (postVel v w σ) ∂sphereMeasure 3 =
      A v * ∫⁻ σ : S, ENNReal.ofReal (‖v - w‖ ^ γ) * b (⟪v - w, (σ : V)⟫ / ‖v - w‖) *
        G (postVel v w σ) ∂sphereMeasure 3 := by
    intro w
    have hmσ : Measurable fun σ : S => ENNReal.ofReal (‖v - w‖ ^ γ) *
        b (⟪v - w, (σ : V)⟫ / ‖v - w‖) * G (postVel v w σ) :=
      (measurable_const.mul (hb.comp (by fun_prop))).mul (hG.comp (by fun_prop))
    rw [← lintegral_const_mul (A v) hmσ]
    refine lintegral_congr fun σ => ?_
    simp only [collisionSpeedPow, collisionCos]
    ring
  have hmw : Measurable fun w : V => ∫⁻ σ : S, ENNReal.ofReal (‖v - w‖ ^ γ) *
      b (⟪v - w, (σ : V)⟫ / ‖v - w‖) * G (postVel v w σ) ∂sphereMeasure 3 := by
    have hp : Measurable fun p : V × S => ENNReal.ofReal (‖v - p.1‖ ^ γ) *
        b (⟪v - p.1, (p.2 : V)⟫ / ‖v - p.1‖) * G (postVel v p.1 p.2) :=
      ((by fun_prop : Measurable fun p : V × S => ‖v - p.1‖ ^ γ).ennreal_ofReal.mul
        (hb.comp (by fun_prop))).mul (hG.comp (by fun_prop))
    exact hp.lintegral_prod_right'
  change ∫⁻ w, ∫⁻ σ : S, ENNReal.ofReal (collisionSpeedPow γ ((v, w), σ)) *
      b (collisionCos ((v, w), σ)) * A v * G (postVel v w σ) ∂sphereMeasure 3 = _
  simp_rw [e]
  rw [lintegral_const_mul (A v) hmw, h, angularIntegral]
  ring

/-- **Regular change `v ↦ v′`** (AMSY Prop 2.3(a)): for `b(-1) = 0`,
`∫∫∫ |u|^γ b(cos θ) A(v⋆) G(v′) = (2π ∫ cos^{-γ-3}(θ/2) b) ∫ A(w) ∫ |v - w|^γ G(v)`. -/
theorem lintegral_angular_mul_postVel_incoming {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hb₀ : b (-1) = 0) (γ : ℝ) {A G : V → ℝ≥0∞} (hA : Measurable A) (hG : Measurable G) :
    ∫⁻ x, ENNReal.ofReal (collisionSpeedPow γ x) * b (collisionCos x) * A x.1.2 *
        G (postVel x.1.1 x.1.2 x.2) ∂collisionBase =
      angularIntegral (fun t => ENNReal.ofReal ((Real.sqrt ((1 + t) / 2)) ^ (-γ - 3)) * b t) *
        ∫⁻ w, A w * ∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ) * G v := by
  have hm : Measurable fun x : Z => ENNReal.ofReal (collisionSpeedPow γ x) *
      b (collisionCos x) * A x.1.2 * G (postVel x.1.1 x.1.2 x.2) :=
    (((measurable_collisionSpeedPow γ).ennreal_ofReal.mul (hb.comp measurable_collisionCos)).mul
      (hA.comp (by fun_prop))).mul (hG.comp (by unfold postVel; fun_prop))
  have hI : Measurable fun w : V => ∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ) * G v :=
    (((by fun_prop : Measurable fun p : V × V => ‖p.2 - p.1‖ ^ γ).ennreal_ofReal).mul
      (hG.comp measurable_snd)).lintegral_prod_right'
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm.lintegral_prod_right'.aemeasurable,
    lintegral_lintegral_swap hm.lintegral_prod_right'.aemeasurable,
    ← lintegral_const_mul _ (f := fun w => A w * ∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ) * G v)
      (hA.mul hI)]
  refine lintegral_congr fun w => ?_
  have h := lintegral_lintegral_power_mul_comp_postVel_incoming w hb hb₀ γ hG
  have e : ∀ v, ∫⁻ σ : S, ENNReal.ofReal (collisionSpeedPow γ ((v, w), σ)) *
      b (collisionCos ((v, w), σ)) * A w * G (postVel v w σ) ∂sphereMeasure 3 =
      A w * ∫⁻ σ : S, ENNReal.ofReal (‖v - w‖ ^ γ) * b (⟪v - w, (σ : V)⟫ / ‖v - w‖) *
        G (postVel v w σ) ∂sphereMeasure 3 := by
    intro v
    have hmσ : Measurable fun σ : S => ENNReal.ofReal (‖v - w‖ ^ γ) *
        b (⟪v - w, (σ : V)⟫ / ‖v - w‖) * G (postVel v w σ) :=
      (measurable_const.mul (hb.comp (by fun_prop))).mul (hG.comp (by fun_prop))
    rw [← lintegral_const_mul (A w) hmσ]
    refine lintegral_congr fun σ => ?_
    simp only [collisionSpeedPow, collisionCos]
    ring
  have hmv : Measurable fun v : V => ∫⁻ σ : S, ENNReal.ofReal (‖v - w‖ ^ γ) *
      b (⟪v - w, (σ : V)⟫ / ‖v - w‖) * G (postVel v w σ) ∂sphereMeasure 3 := by
    have hp : Measurable fun p : V × S => ENNReal.ofReal (‖p.1 - w‖ ^ γ) *
        b (⟪p.1 - w, (p.2 : V)⟫ / ‖p.1 - w‖) * G (postVel p.1 w p.2) :=
      ((by fun_prop : Measurable fun p : V × S => ‖p.1 - w‖ ^ γ).ennreal_ofReal.mul
        (hb.comp (by fun_prop))).mul (hG.comp (by fun_prop))
    exact hp.lintegral_prod_right'
  change ∫⁻ v, ∫⁻ σ : S, ENNReal.ofReal (collisionSpeedPow γ ((v, w), σ)) *
      b (collisionCos ((v, w), σ)) * A w * G (postVel v w σ) ∂sphereMeasure 3 = _
  simp_rw [e]
  rw [lintegral_const_mul (A w) hmv, h, angularIntegral]
  ring

end KineticTheory.Boltzmann.AMSY
