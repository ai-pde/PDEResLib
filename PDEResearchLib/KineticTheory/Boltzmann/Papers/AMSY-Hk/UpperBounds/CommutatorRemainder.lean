import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorDecomposition
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorPartnerWeight

/-! # Bounds on the non-odd terms of the AMSY weight commutator -/

open MeasureTheory PDEResLib Metric
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × S

/-- If `u` is measurable, then `(∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, u ((v, w), σ) ∂sphereMeasure 3)` is
the integral `∫⁻ w : V, ∫⁻ v : V, ∫⁻ σ : S, u ((v, w), σ) ∂sphereMeasure 3`. -/
private theorem lintegral_swap_velocity_integrals {u : Z → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, u ((v, w), σ) ∂sphereMeasure 3) =
      ∫⁻ w : V, ∫⁻ v : V, ∫⁻ σ : S, u ((v, w), σ) ∂sphereMeasure 3 :=
  lintegral_lintegral_swap (hu.lintegral_prod_right' (ν := sphereMeasure 3)).aemeasurable

/-- If `R` is measurable and `P` is measurable, then `(∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, R ((v, w), σ)
* P w ∂sphereMeasure 3)` is the integral `∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : S, R ((v, w), σ)
∂sphereMeasure 3) * P w`. -/
private theorem lintegral_partner_mul {R : Z → ℝ≥0∞} (hR : Measurable R)
    {P : V → ℝ≥0∞} (hP : Measurable P) :
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, R ((v, w), σ) * P w ∂sphereMeasure 3) =
      ∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : S, R ((v, w), σ) ∂sphereMeasure 3) * P w := by
  rw [lintegral_swap_velocity_integrals (u := fun x => R x * P x.1.2)
    (hR.mul (hP.comp (measurable_snd.comp measurable_fst)))]
  refine lintegral_congr fun w => ?_
  have hm : Measurable (fun x : V × S => R ((x.1, w), x.2)) :=
    hR.comp (by fun_prop)
  have hm' (v : V) : Measurable (fun σ : S => R ((v, w), σ)) :=
    hm.comp (show Measurable (fun σ : S => (v, σ)) from measurable_const.prodMk measurable_id)
  have hs (v : V) : (∫⁻ σ : S, R ((v, w), σ) * P w ∂sphereMeasure 3) =
      (∫⁻ σ : S, R ((v, w), σ) ∂sphereMeasure 3) * P w :=
    lintegral_mul_const (μ := sphereMeasure 3) (P w) (hm' v)
  exact (lintegral_congr hs).trans (lintegral_mul_const
    (f := fun v => ∫⁻ σ : S, R ((v, w), σ) ∂sphereMeasure 3) _ (hm.lintegral_prod_right'))

/-- The angular-power trilinear integral is controlled by weighted velocity seminorms of the three
inputs. -/
private theorem lintegral_angular_power_triple_le {K : CollisionKernel 3}
    {γ a : ℝ} (hKm : Measurable K.ang) (hfwd : IsForwardSupported K)
    (hγ : 0 ≤ γ) :
    ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
        let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
        ENNReal.ofReal (‖v - w‖ ^ γ * (K.ang t * Real.arccos t ^ a) *
          |g v| * |h (postVel v w σ)| * |f w|) ∂sphereMeasure 3) ≤
        (ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))) ^ (1 / 2 : ℝ) *
          commutatorAngularMoment K a * eLpNorm (fun v => bracket v ^ (γ / 2) * g v) 2 volume *
          eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume *
          eLpNorm (fun v => bracket v ^ γ * f v) 1 volume := by
  intro f g h hf hg hh
  have hb := lintegral_angular_power_pairing_abs_le hKm hfwd hγ (a := a) hf hg hh
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  let R (x : Z) := ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ * (K.ang (t x) * Real.arccos (t x) ^ a) *
    (|g x.1.1| * |h (postVel x.1.1 x.1.2 x.2)|))
  let P (w : V) := ENNReal.ofReal |f w|
  have ht : Measurable t := by unfold t; fun_prop
  have hg' : Measurable (fun x : Z => |g x.1.1|) :=
    continuous_abs.measurable.comp (hg.comp (by fun_prop))
  have hh' : Measurable (fun x : Z => |h (postVel x.1.1 x.1.2 x.2)|) :=
    continuous_abs.measurable.comp (hh.comp (by fun_prop))
  have hR : Measurable R := (((by fun_prop : Measurable fun x : Z => ‖x.1.1 - x.1.2‖ ^ γ).mul
    ((hKm.comp ht).mul ((Real.continuous_arccos.measurable.comp ht).pow_const a))).mul
      (hg'.mul hh')).ennreal_ofReal
  have hP : Measurable P := (continuous_abs.measurable.comp hf).ennreal_ofReal
  have he (x : Z) : ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ * (K.ang (t x) * Real.arccos (t x) ^ a) *
      |g x.1.1| * |h (postVel x.1.1 x.1.2 x.2)| * |f x.1.2|) = R x * P x.1.2 := by
    have hr₀ : 0 ≤ ‖x.1.1 - x.1.2‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
    have ha' : 0 ≤ K.ang (t x) * Real.arccos (t x) ^ a :=
      mul_nonneg (K.ang_nonneg _) (Real.rpow_nonneg (Real.arccos_nonneg _) _)
    unfold R P
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hr₀ ha') (abs_nonneg _))
      (abs_nonneg _)), mul_assoc (‖x.1.1 - x.1.2‖ ^ γ * (K.ang (t x) * Real.arccos (t x) ^ a))]
  calc
    _ = ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, R ((v, w), σ) * P w ∂sphereMeasure 3 :=
      lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => he ((v, w), σ)
    _ = ∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : S, R ((v, w), σ) ∂sphereMeasure 3) * P w :=
      lintegral_partner_mul hR hP
    _ ≤ _ := hb

/-- The angular-power triple integral is controlled by weighted $L^2$ norms of the tests and a
weighted $L^1$ norm of the background. -/
private theorem exists_lintegral_angular_power_triple_le {K : CollisionKernel 3}
    {s γ a : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hγ : 0 ≤ γ) (ha₀ : 0 < a) (ha : 2 * s < a) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
        let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
        ENNReal.ofReal (‖v - w‖ ^ γ * (K.ang t * Real.arccos t ^ a) *
          |g v| * |h (postVel v w σ)| * |f w|) ∂sphereMeasure 3) ≤
        B * eLpNorm (fun v => bracket v ^ (γ / 2) * g v) 2 volume *
          eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume *
          eLpNorm (fun v => bracket v ^ γ * f v) 1 volume := by
  have hm := commutatorAngularMoment_ne_top hK hfwd ha₀ ha
  exact ⟨(ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))) ^ (1 / 2 : ℝ) *
      commutatorAngularMoment K a,
    by finiteness, lintegral_angular_power_triple_le hK.measurable_ang hfwd hγ⟩

/-- If `u` is measurable, then `(∫⁻ x, u x ∂((volume.prod volume).prod (sphereMeasure 3)))` is the
integral `∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, u ((v, w), σ) ∂sphereMeasure 3`. -/
private theorem lintegral_velocityTriple_eq {u : Z → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ x, u x ∂((volume.prod volume).prod (sphereMeasure 3))) =
      ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, u ((v, w), σ) ∂sphereMeasure 3 := by
  rw [lintegral_prod _ hu.aemeasurable,
    lintegral_prod _ (hu.lintegral_prod_right' (ν := sphereMeasure 3)).aemeasurable]

/-- The mixed remainder and the even part of the linear term in (3.4)–(3.8)
are bounded using one regular and one singular change of variables. -/
theorem exists_lintegral_kinetic_commutator_remainder_moment_le
    {γ k : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hk : 9 / 2 ≤ k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {K : CollisionKernel 3},
      Measurable K.ang → IsForwardSupported K →
        ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
          let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
          let a := Real.cos (Real.arccos t / 2)
          let b := Real.sin (Real.arccos t / 2)
          let p := postVel v w σ
          ENNReal.ofReal (‖v - w‖ ^ γ * K.ang t *
            |bracket p ^ k - (bracket v * a) ^ k - (bracket w * b) ^ k -
              k * bracket v ^ (k - 2) * a ^ k * ⟪w, p - v⟫| *
            |g v| * |f w| * |h p|) ∂sphereMeasure 3) ≤
        A * commutatorAngularMoment K 2 *
          (eLpNorm (fun v => bracket v ^ k * g v) 2 volume * eLpNorm h 2 volume *
          eLpNorm (fun v => bracket v ^ (2 + γ) * f v) 1 volume +
          eLpNorm (fun v => bracket v ^ (1 + γ) * g v) 1 volume *
          eLpNorm (fun v => bracket v ^ k * f v) 2 volume * eLpNorm h 2 volume) := by
  obtain ⟨A, hA, hpt⟩ := exists_kinetic_mul_abs_postVel_commutator_remainder_le
    (d := 3) (k := k) (by linarith) hγ₀ hγ₁
  let J := (ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-3 : ℝ))) ^ (1 / 2 : ℝ)
  refine ⟨ENNReal.ofReal A * (J + 1), by unfold J; finiteness,
    fun {K} hKm hfwd {f g h} hf hg hh => ?_⟩
  have hreg := @lintegral_angular_power_triple_le K 0 2 hKm hfwd le_rfl
  let D := J * commutatorAngularMoment K 2
  let P := partnerAngularMoment K 0 (k - 1)
  have hP : P ≤ commutatorAngularMoment K 2 := partnerAngularMoment_le_second K (by linarith)
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  let u (v : V) := bracket v ^ k * g v
  let w₁ (w : V) := bracket w ^ (2 + γ) * f w
  let u₁ (v : V) := bracket v ^ (1 + γ) * g v
  let w₂ (w : V) := bracket w ^ k * f w
  let R (x : Z) := ENNReal.ofReal (K.ang (t x) * Real.arccos (t x) ^ (2 : ℝ) *
    |u x.1.1| * |h (p x)| * |w₁ x.1.2|)
  let T (x : Z) := ENNReal.ofReal (K.ang (t x) * Real.sin (Real.arccos (t x) / 2) ^ (k - 1) *
    |u₁ x.1.1| * |w₂ x.1.2| * |h (p x)|)
  have hu : Measurable u := (continuous_bracket_rpow _).measurable.mul hg
  have hw₁ : Measurable w₁ := (continuous_bracket_rpow _).measurable.mul hf
  have hu₁ : Measurable u₁ := (continuous_bracket_rpow _).measurable.mul hg
  have hw₂ : Measurable w₂ := (continuous_bracket_rpow _).measurable.mul hf
  have ht : Measurable t := by unfold t; fun_prop
  have hp : Measurable p := by unfold p; fun_prop
  have hpow : Measurable (fun x => K.ang (t x) * Real.arccos (t x) ^ (2 : ℝ)) :=
    (hKm.comp ht).mul ((Real.continuous_arccos.measurable.comp ht).pow_const _)
  have hmabs {X : Type} [MeasurableSpace X] {q : X → ℝ} (hq : Measurable q) :
      Measurable (fun x => |q x|) := continuous_abs.measurable.comp hq
  have hR : Measurable R := by
    exact (((hpow.mul (hmabs (hu.comp (measurable_fst.comp measurable_fst)))).mul
      (hmabs (hh.comp hp))).mul
      (hmabs (hw₁.comp (measurable_snd.comp measurable_fst)))).ennreal_ofReal
  have hT : Measurable T := by
    have hsin : Measurable (fun x => Real.sin (Real.arccos (t x) / 2) ^ (k - 1)) := by fun_prop
    exact (((((hKm.comp ht).mul hsin).mul
      (hmabs (hu₁.comp (measurable_fst.comp measurable_fst)))).mul
        (hmabs (hw₂.comp (measurable_snd.comp measurable_fst)))).mul
        (hmabs (hh.comp hp))).ennreal_ofReal
  have hreg' :
      (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, R ((v, w), σ) ∂sphereMeasure 3) ≤
        D * eLpNorm u 2 volume * eLpNorm h 2 volume * eLpNorm w₁ 1 volume := by
    simpa only [D, J, R, p, t, Real.rpow_zero, one_mul, zero_div, neg_zero, zero_sub]
      using hreg hw₁ hu hh
  have hT' :
      (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, T ((v, w), σ) ∂sphereMeasure 3) ≤
        P * eLpNorm u₁ 1 volume * eLpNorm w₂ 2 volume * eLpNorm h 2 volume := by
    have h := lintegral_commutator_partner_weight_abs_le (k := k - 1) hKm
      (γ := 0) le_rfl (by linarith) hw₂ hu₁ hh
    simp only [Real.rpow_zero, one_mul, zero_div] at h
    exact h
  calc
    _ ≤ ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
        ENNReal.ofReal A * (R ((v, w), σ) + T ((v, w), σ)) ∂sphereMeasure 3 := by
      apply lintegral_mono; intro v
      apply lintegral_mono; intro w
      apply lintegral_mono; intro σ
      dsimp only
      let z : Z := ((v, w), σ)
      let θ := Real.arccos (t z)
      let b := Real.sin (θ / 2)
      let G := |g v| * |f w| * |h (p z)|
      have hθ₀ : 0 ≤ θ := Real.arccos_nonneg _
      have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
      have hb : 0 ≤ b := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith) (by linarith [Real.pi_pos])
      have h₁ : 0 ≤ θ ^ 2 * bracket v ^ k * bracket w ^ (2 + γ) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (bracket_rpow_nonneg _ _)) (bracket_rpow_nonneg _ _)
      have h₂ : 0 ≤ b ^ (k - 1) * bracket v ^ (1 + γ) * bracket w ^ k :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hb _) (bracket_rpow_nonneg _ _))
          (bracket_rpow_nonneg _ _)
      have hG : 0 ≤ G := by positivity
      have hwr := hpt v w σ (norm_eq_of_mem_sphere σ)
      dsimp only at hwr
      have hpt' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hwr (K.ang_nonneg (t z))) hG
      let L := |bracket (p z) ^ k - (bracket v * Real.cos (θ / 2)) ^ k - (bracket w * b) ^ k -
        k * bracket v ^ (k - 2) * Real.cos (θ / 2) ^ k * ⟪w, p z - v⟫|
      change ENNReal.ofReal (‖v - w‖ ^ γ * K.ang (t z) * L * |g v| * |f w| * |h (p z)|) ≤ _
      rw [show ‖v - w‖ ^ γ * K.ang (t z) * L * |g v| * |f w| * |h (p z)| =
        ‖v - w‖ ^ γ * L * K.ang (t z) * G by unfold G; ring]
      refine (ENNReal.ofReal_le_ofReal hpt').trans_eq ?_
      rw [mul_assoc A, mul_assoc A, mul_assoc _ (K.ang (t z))]
      change ENNReal.ofReal (A * ((θ ^ 2 * bracket v ^ k * bracket w ^ (2 + γ) +
        b ^ (k - 1) * bracket v ^ (1 + γ) * bracket w ^ k) * (K.ang (t z) * G))) = _
      rw [ENNReal.ofReal_mul hA, add_mul, ENNReal.ofReal_add
        (mul_nonneg h₁ (mul_nonneg (K.ang_nonneg _) hG))
        (mul_nonneg h₂ (mul_nonneg (K.ang_nonneg _) hG))]
      have hRe : ENNReal.ofReal (θ ^ 2 * bracket v ^ k * bracket w ^ (2 + γ) *
          (K.ang (t z) * G)) = R z := by
        unfold R u w₁
        simp only [abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _), Real.rpow_two]
        congr 1
        dsimp [θ, z, p, t, G]
        ring
      have hTe : ENNReal.ofReal (b ^ (k - 1) * bracket v ^ (1 + γ) * bracket w ^ k *
          (K.ang (t z) * G)) = T z := by
        unfold T u₁ w₂
        simp only [abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)]
        congr 1
        dsimp [b, θ, z, p, t, G]
        ring
      rw [hRe, hTe]
    _ = ENNReal.ofReal A *
        ((∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, R ((v, w), σ) ∂sphereMeasure 3) +
         (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, T ((v, w), σ) ∂sphereMeasure 3)) := by
      rw [← lintegral_velocityTriple_eq (u := fun x => ENNReal.ofReal A * (R x + T x))
          (measurable_const.mul (hR.add hT)),
        ← lintegral_velocityTriple_eq hR, ← lintegral_velocityTriple_eq hT,
        lintegral_const_mul (f := fun x => R x + T x) _ (hR.add hT)]
      congr 1
      exact lintegral_add_left hR T
    _ ≤ _ := by
      have hcoeff : D + P ≤ (J + 1) * commutatorAngularMoment K 2 := by
        rw [add_mul, one_mul]
        exact add_le_add le_rfl hP
      rw [mul_assoc (ENNReal.ofReal A) (J + 1) (commutatorAngularMoment K 2)]
      refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right hcoeff (ENNReal.ofReal A)) _)
      rw [mul_assoc (ENNReal.ofReal A)]
      apply mul_le_mul_right _ (ENNReal.ofReal A)
      rw [add_mul, mul_add D, mul_add P]
      exact (add_le_add hreg' hT').trans (by
        simp only [mul_assoc, u, u₁, w₁, w₂]
        exact add_le_add (le_add_right le_rfl) (le_add_left le_rfl))

/-- The kinetic commutator remainder admits a weighted integral estimate in terms of velocity
norms. -/
theorem exists_lintegral_kinetic_commutator_remainder_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hk : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
          let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
          let a := Real.cos (Real.arccos t / 2)
          let b := Real.sin (Real.arccos t / 2)
          let p := postVel v w σ
          ENNReal.ofReal (‖v - w‖ ^ γ * K.ang t *
            |bracket p ^ k - (bracket v * a) ^ k - (bracket w * b) ^ k -
              k * bracket v ^ (k - 2) * a ^ k * ⟪w, p - v⟫| *
            |g v| * |f w| * |h p|) ∂sphereMeasure 3) ≤
        B * (eLpNorm (fun v => bracket v ^ k * g v) 2 volume * eLpNorm h 2 volume *
          eLpNorm (fun v => bracket v ^ (2 + γ) * f v) 1 volume +
          eLpNorm (fun v => bracket v ^ (1 + γ) * g v) 1 volume *
          eLpNorm (fun v => bracket v ^ k * f v) 2 volume * eLpNorm h 2 volume) := by
  obtain ⟨A, hA, he⟩ := exists_lintegral_kinetic_commutator_remainder_moment_le (k := k) hγ₀ hγ₁
    (by linarith)
  have hm := commutatorAngularMoment_ne_top hK hfwd (by norm_num : 0 < (2 : ℝ))
    (by linarith : 2 * s < 2)
  exact ⟨A * commutatorAngularMoment K 2, ENNReal.mul_ne_top hA hm,
    he hK.measurable_ang hfwd⟩

/-- The incoming cosine correction (3.7), with the full kinetic weight on
the partner moment and half of it on each square norm. -/
theorem lintegral_diagonal_commutator_moment_le {K : CollisionKernel 3}
    {γ k : ℝ} (hKm : Measurable K.ang) (hfwd : IsForwardSupported K)
    (hγ : 0 ≤ γ) (hk : 1 ≤ k) :
    ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
        let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
        ENNReal.ofReal (‖v - w‖ ^ γ * K.ang t *
          |(bracket v * Real.cos (Real.arccos t / 2)) ^ k - bracket v ^ k| *
            |g v| * |h (postVel v w σ)| * |f w|) ∂sphereMeasure 3) ≤
        ENNReal.ofReal (k / 8) * (ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))) ^ (1 / 2 : ℝ) *
          commutatorAngularMoment K 2 * eLpNorm (fun v => bracket v ^ (k + γ / 2) * g v) 2 volume *
          eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume *
          eLpNorm (fun v => bracket v ^ γ * f v) 1 volume := by
  intro f g h hf hg hh
  have hd := @lintegral_angular_power_triple_le K γ 2 hKm hfwd hγ
  let gk (v : V) := bracket v ^ k * g v
  have hgk : Measurable gk := (continuous_bracket_rpow k).measurable.mul hg
  let R (x : Z) :=
    let t := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
    ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ * (K.ang t * Real.arccos t ^ (2 : ℝ)) *
      |gk x.1.1| * |h (postVel x.1.1 x.1.2 x.2)| * |f x.1.2|)
  have hR : Measurable R := by
    let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
    have ht : Measurable t := by unfold t; fun_prop
    have hε : Measurable (fun x => K.ang (t x) * Real.arccos (t x) ^ (2 : ℝ)) :=
      (hKm.comp ht).mul ((Real.continuous_arccos.measurable.comp ht).pow_const _)
    have hG : Measurable (fun x : Z => |gk x.1.1|) :=
      continuous_abs.measurable.comp (hgk.comp (by fun_prop))
    have hH : Measurable (fun x : Z => |h (postVel x.1.1 x.1.2 x.2)|) :=
      continuous_abs.measurable.comp (hh.comp (by fun_prop))
    have hF : Measurable (fun x : Z => |f x.1.2|) :=
      continuous_abs.measurable.comp (hf.comp (by fun_prop))
    have hρ : Measurable (fun x : Z => ‖x.1.1 - x.1.2‖ ^ γ) := by fun_prop
    exact ((((hρ.mul hε).mul hG).mul hH).mul hF).ennreal_ofReal
  calc
    _ ≤ ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, ENNReal.ofReal (k / 8) * R ((v, w), σ)
        ∂sphereMeasure 3 := by
      refine lintegral_mono fun v => lintegral_mono fun w => lintegral_mono fun σ => ?_
      let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
      let θ := Real.arccos t
      have hd' := abs_bracket_cos_rpow_sub_le v hk (Real.arccos_nonneg t) (Real.arccos_le_pi t)
      dsimp only
      rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ k / 8)]
      apply ENNReal.ofReal_le_ofReal
      have hl := mul_le_mul_of_nonneg_left hd'
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg (v - w)) γ) (K.ang_nonneg t))
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl (abs_nonneg (g v))) (abs_nonneg (h (postVel v w σ))))
          (abs_nonneg (f w))).trans_eq ?_
      dsimp only [gk, Prod.fst, Prod.snd]
      simp only [abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _), Real.rpow_two]
      ring
    _ = ENNReal.ofReal (k / 8) *
        (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, R ((v, w), σ) ∂sphereMeasure 3) := by
      rw [← lintegral_velocityTriple_eq (u := fun x => ENNReal.ofReal (k / 8) * R x)
          (measurable_const.mul hR),
        ← lintegral_velocityTriple_eq hR, lintegral_const_mul _ hR]
    _ ≤ _ := by
      have hb := hd hf hgk hh
      have hweights (v : V) : bracket v ^ (γ / 2) * gk v = bracket v ^ (k + γ / 2) * g v := by
        unfold gk
        rw [add_comm k, Real.rpow_add (bracket_pos v), mul_assoc]
      simp_rw [hweights] at hb
      change (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, R ((v, w), σ) ∂sphereMeasure 3) ≤ _ at hb
      simpa only [mul_assoc] using mul_le_mul_right hb (ENNReal.ofReal (k / 8))

/-- The diagonal commutator admits a weighted integral estimate in terms of the velocity norms of
its three inputs. -/
theorem exists_lintegral_diagonal_commutator_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : 0 ≤ γ) (hk : 1 ≤ k) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
        let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
        ENNReal.ofReal (‖v - w‖ ^ γ * K.ang t *
          |(bracket v * Real.cos (Real.arccos t / 2)) ^ k - bracket v ^ k| *
            |g v| * |h (postVel v w σ)| * |f w|) ∂sphereMeasure 3) ≤
        B * eLpNorm (fun v => bracket v ^ (k + γ / 2) * g v) 2 volume *
          eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume *
          eLpNorm (fun v => bracket v ^ γ * f v) 1 volume := by
  have hm := commutatorAngularMoment_ne_top hK hfwd (by norm_num : 0 < (2 : ℝ))
    (by linarith : 2 * s < 2)
  exact ⟨ENNReal.ofReal (k / 8) * (ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))) ^ (1 / 2 : ℝ) *
    commutatorAngularMoment K 2, by finiteness,
    lintegral_diagonal_commutator_moment_le hK.measurable_ang hfwd hγ hk⟩

/-- The odd term in the mild case needs only an integrable first angular moment,
as in (3.9). The kinetic power is absorbed by the incoming polynomial weights. -/
theorem exists_lintegral_mild_odd_commutator_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1 / 2) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {a : ℝ → ℝ}, (∀ y, |a y| ≤ 1) →
      ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
          let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
          let p := postVel v w σ
          ENNReal.ofReal (‖v - w‖ ^ γ * K.ang t *
            |a t * ⟪w, p - v⟫ * h p * f w * (bracket v ^ (k - 2) * g v)|)
          ∂sphereMeasure 3) ≤
        B * eLpNorm (fun v => bracket v ^ k * g v) 2 volume * eLpNorm h 2 volume *
          eLpNorm (fun v => bracket v ^ (2 + γ) * f v) 1 volume := by
  obtain ⟨B, hB, hb⟩ := exists_lintegral_angular_power_triple_le hK hfwd
    (γ := 0) le_rfl (a := 1) zero_lt_one (by linarith)
  refine ⟨B, hB, fun {a} ha {f g h} hf hg hh => ?_⟩
  let F (w : V) := bracket w ^ (2 + γ) * f w
  let G (v : V) := bracket v ^ k * g v
  have hF : Measurable F := (continuous_bracket_rpow _).measurable.mul hf
  have hG : Measurable G := (continuous_bracket_rpow _).measurable.mul hg
  have hr := hb hF hG hh
  simp only [Real.rpow_zero, one_mul, zero_div, Real.rpow_one] at hr
  refine le_trans ?_ hr
  refine lintegral_mono fun v => lintegral_mono fun w => lintegral_mono fun σ => ?_
  let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
  let θ := Real.arccos t
  let p := postVel v w σ
  have hθ := Real.arccos_nonneg t
  have hsin : Real.sin (θ / 2) ≤ θ :=
    (Real.sin_le (by linarith)).trans (by linarith)
  have hdis : |⟪w, p - v⟫| ≤ bracket w * (‖v - w‖ * θ) := by
    have hd : ‖p - v‖ ≤ ‖v - w‖ * θ := by
      rw [norm_postVel_sub_eq_mul_sin_half v w _ (norm_eq_of_mem_sphere σ)]
      exact mul_le_mul_of_nonneg_left hsin (norm_nonneg _)
    exact (abs_real_inner_le_norm w _).trans (mul_le_mul (norm_le_bracket w) hd
      (norm_nonneg _) (bracket_pos _).le)
  have hz : ‖v - w‖ ^ γ * (|a t| * |⟪w, p - v⟫|) ≤
      bracket v ^ (γ + 1) * bracket w ^ (2 + γ) * θ := by
    calc
      _ ≤ ‖v - w‖ ^ γ * (bracket w * (‖v - w‖ * θ)) := by
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (abs_nonneg _) (ha t)).trans hdis)
          (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖v - w‖ ^ (γ + 1) * bracket w * θ := by
        rw [Real.rpow_add_of_nonneg (norm_nonneg _) hγ₀ (by norm_num), Real.rpow_one]
        ring
      _ ≤ _ := by
        have hkin := Real.rpow_le_rpow (norm_nonneg (v - w))
          (norm_sub_le_bracket_mul v w) (show 0 ≤ γ + 1 by linarith)
        rw [Real.mul_rpow (bracket_pos v).le (bracket_pos w).le] at hkin
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkin
          (bracket_pos w).le) hθ).trans_eq ?_
        have he : bracket w ^ (γ + 1) * bracket w = bracket w ^ (2 + γ) := by
          calc
            _ = bracket w ^ (γ + 1) * bracket w ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add (bracket_pos w), show γ + 1 + 1 = 2 + γ by ring]
        rw [mul_assoc (bracket v ^ (γ + 1)), he]
  have hwt : bracket v ^ (γ + 1) * bracket v ^ (k - 2) ≤ bracket v ^ k := by
    rw [← Real.rpow_add (bracket_pos v)]
    exact bracket_rpow_mono (by linarith)
  apply ENNReal.ofReal_le_ofReal
  change ‖v - w‖ ^ γ * K.ang t * |a t * ⟪w, p - v⟫ * h p * f w *
    (bracket v ^ (k - 2) * g v)| ≤ K.ang t * θ * |G v| * |h p| * |F w|
  simp only [abs_mul, G, F, abs_of_nonneg (bracket_rpow_nonneg _ _)]
  calc
    _ = ‖v - w‖ ^ γ * (|a t| * |⟪w, p - v⟫|) * bracket v ^ (k - 2) *
        (K.ang t * |h p| * |f w| * |g v|) := by ring
    _ ≤ (bracket v ^ (γ + 1) * bracket w ^ (2 + γ) * θ) * bracket v ^ (k - 2) *
        (K.ang t * |h p| * |f w| * |g v|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (bracket_rpow_nonneg _ _))
        (mul_nonneg (mul_nonneg (mul_nonneg (K.ang_nonneg _) (abs_nonneg _)) (abs_nonneg _))
          (abs_nonneg _))
    _ = (bracket v ^ (γ + 1) * bracket v ^ (k - 2)) *
        (K.ang t * θ * |g v| * |h p| * (bracket w ^ (2 + γ) * |f w|)) := by ring
    _ ≤ _ := by
      have hpos : 0 ≤ K.ang t * θ * |g v| * |h p| * (bracket w ^ (2 + γ) * |f w|) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (K.ang_nonneg t) hθ) (abs_nonneg _))
          (abs_nonneg _)) (mul_nonneg (bracket_rpow_nonneg _ _) (abs_nonneg _))
      exact (mul_le_mul_of_nonneg_right hwt hpos).trans_eq (by ring)

end KineticTheory.Boltzmann.AMSY
