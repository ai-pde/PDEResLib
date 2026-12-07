import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.KineticMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.AngularDissipation

/-! # The signed square estimate in AMSY Proposition 3.2 -/

open MeasureTheory Metric PDEResLib Set Filter
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- The unit sphere centered at the origin of `V`. -/
local notation "Ω" => sphere (0 : V) 1

/-- The gain-square part of (3.16) at fixed partner velocity.
The regular change of variables turns the exponent (2k) into (2k-3-gamma). -/
theorem lintegral_cosine_power_mul_postVel_incoming_eq
    (w : V) {b : ℝ → ℝ≥0∞} (hb : Measurable b) (hb₀ : b (-1) = 0)
    (γ k : ℝ) {F : V → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v : V, ∫⁻ σ : Ω,
        let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
        ENNReal.ofReal (‖v - w‖ ^ γ) *
          (ENNReal.ofReal (commutatorCosine (2 * k) t) * b t) *
          F (postVel v w σ) ∂sphereMeasure 3) =
      (ENNReal.ofReal (2 * Real.pi) * (∫⁻ t in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (commutatorCosine (2 * k - 3 - γ) t) * b t)) *
      ∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ) * F v := by
  let a (t : ℝ) := ENNReal.ofReal (commutatorCosine (2 * k) t) * b t
  have ha : Measurable a := (measurable_commutatorCosine _).ennreal_ofReal.mul hb
  have ha₀ : a (-1) = 0 := by simp [a, hb₀]
  rw [lintegral_lintegral_power_mul_comp_postVel_incoming w ha ha₀ γ hF]
  congr 2
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hc : Real.cos (Real.arccos t / 2) = √((1 + t) / 2) := by
    rw [Real.cos_half (by linarith [Real.arccos_nonneg t, Real.pi_pos])
      (Real.arccos_le_pi _), Real.cos_arccos ht.1.le ht.2.le]
  have hp : 0 < √((1 + t) / 2) := Real.sqrt_pos_of_pos (by linarith [ht.1])
  unfold a commutatorCosine
  rw [hc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _),
    ← Real.rpow_add hp, show -γ - 3 + 2 * k = 2 * k - 3 - γ by ring]

/-- `commutatorCosine k t ^ 2` equals `commutatorCosine (2 * k) t`. -/
private theorem commutatorCosine_sq (k t : ℝ) :
    commutatorCosine k t ^ 2 = commutatorCosine (2 * k) t := by
  have hcos : 0 ≤ Real.cos (Real.arccos t / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.arccos_nonneg t, Real.pi_pos],
      by linarith [Real.arccos_le_pi t]⟩
  unfold commutatorCosine
  rw [← Real.rpow_natCast, ← Real.rpow_mul hcos, Nat.cast_ofNat, mul_comm k]

/-- The signed square difference in (3.16), at fixed partner velocity.
The hypotheses of integrability are the ones supplied by a positive angular
cutoff. -/
theorem integral_weighted_square_difference_fixed_partner_eq
    (w : V) {b : ℝ → ℝ} (hb : Measurable b) (hb₀ : b (-1) = 0) (hbpos : ∀ t, 0 ≤ b t)
    (hbi : IntegrableOn b (Ioo (-1 : ℝ) 1)) (γ k : ℝ) (hp : 0 ≤ 2 * k - 3 - γ)
    {u : V → ℝ} (hu : Measurable u) :
    let t (x : V × Ω) := ⟪x.1 - w, (x.2 : V)⟫ / ‖x.1 - w‖
    let R (x : V × Ω) := ‖x.1 - w‖ ^ γ * b (t x)
    let G (x : V × Ω) := (commutatorCosine k (t x) * u (postVel x.1 w x.2)) ^ 2
    let I (x : V × Ω) := u x.1 ^ 2
    Integrable (fun x => R x * G x) (volume.prod (sphereMeasure 3)) →
    Integrable (fun x => R x * I x) (volume.prod (sphereMeasure 3)) →
    (∫ x, R x * (G x - I x) ∂volume.prod (sphereMeasure 3)) =
      - (2 * Real.pi * ∫ t in Ioo (-1 : ℝ) 1, b t * (1 - commutatorCosine (2 * k - 3 - γ) t)) *
        ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2 := by
  intro t R G I hG hI
  let U (v : V) := ENNReal.ofReal (u v ^ 2)
  let a (y : ℝ) := commutatorCosine (2 * k - 3 - γ) y
  have ha : Measurable a := measurable_commutatorCosine _
  have ha₀ (y : ℝ) : 0 ≤ a y := by
    unfold a commutatorCosine
    exact Real.rpow_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.arccos_nonneg y, Real.pi_pos], by linarith [Real.arccos_le_pi y]⟩) _
  have ha₁ (y : ℝ) : a y ≤ 1 :=
    (le_abs_self _).trans (abs_commutatorCosine_le_one hp y)
  have hba : IntegrableOn (fun y => a y * b y) (Ioo (-1 : ℝ) 1) :=
    hbi.mono' (ha.mul hb).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (ha₀ y) (hbpos y))]
      exact mul_le_of_le_one_left (hbpos y) (ha₁ y))
  have hU : Measurable U := (hu.pow_const (2 : ℕ)).ennreal_ofReal
  have hR₀ (x : V × Ω) : 0 ≤ R x := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hbpos _)
  have hc (d : ℝ → ℝ) (hd : Measurable d) (hd₀ : ∀ y, 0 ≤ d y) :
      (∫⁻ y in Ioo (-1 : ℝ) 1, ENNReal.ofReal (d y)).toReal =
        ∫ y in Ioo (-1 : ℝ) 1, d y :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hd₀) hd.aestronglyMeasurable).symm
  have hV : (∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ) * U v).toReal =
      ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2 := by
    simp_rw [U, ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    symm
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
      (((by fun_prop : Measurable fun v : V => ‖v - w‖ ^ γ).mul
        (hu.pow_const (2 : ℕ))).aestronglyMeasurable)
  have hgain : (∫ x, R x * G x ∂volume.prod (sphereMeasure 3)) =
      (2 * Real.pi * ∫ y in Ioo (-1 : ℝ) 1, a y * b y) *
        ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => mul_nonneg (hR₀ x) (sq_nonneg _)) hG.aestronglyMeasurable]
    rw [lintegral_prod _ hG.aemeasurable.ennreal_ofReal]
    have hl := lintegral_cosine_power_mul_postVel_incoming_eq w hb.ennreal_ofReal
      (by simp [hb₀]) γ k hU
    have he : (∫⁻ v : V, ∫⁻ σ : Ω, ENNReal.ofReal (R (v, σ) * G (v, σ)) ∂sphereMeasure 3) =
        (ENNReal.ofReal (2 * Real.pi) * (∫⁻ y in Ioo (-1 : ℝ) 1, ENNReal.ofReal (a y * b y))) *
          ∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ) * U v := by
      have h₁ (y : ℝ) :
          ENNReal.ofReal (a y) * ENNReal.ofReal (b y) = ENNReal.ofReal (a y * b y) :=
        (ENNReal.ofReal_mul (ha₀ y)).symm
      simp only [← h₁]
      refine (lintegral_congr fun v => lintegral_congr fun σ => ?_).trans hl
      dsimp only [R, G, U]
      rw [mul_pow, commutatorCosine_sq, ENNReal.ofReal_mul (hR₀ (v, σ)),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_mul (by
          rw [← commutatorCosine_sq]
          exact sq_nonneg _)]
      ac_rfl
    rw [he, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      hc (fun y => a y * b y) (ha.mul hb) (fun y => mul_nonneg (ha₀ y) (hbpos y)), hV]
  have hloss : (∫ x, R x * I x ∂volume.prod (sphereMeasure 3)) =
      (2 * Real.pi * ∫ y in Ioo (-1 : ℝ) 1, b y) *
        ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => mul_nonneg (hR₀ x) (sq_nonneg _)) hI.aestronglyMeasurable]
    rw [lintegral_prod _ hI.aemeasurable.ennreal_ofReal]
    have hl := lintegral_angular_power_mul_incoming_eq w hb.ennreal_ofReal γ hU
    have he : (∫⁻ v : V, ∫⁻ σ : Ω, ENNReal.ofReal (R (v, σ) * I (v, σ)) ∂sphereMeasure 3) =
        (ENNReal.ofReal (2 * Real.pi) * (∫⁻ y in Ioo (-1 : ℝ) 1, ENNReal.ofReal (b y))) *
          ∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ) * U v := by
      refine (lintegral_congr fun v => lintegral_congr fun σ => ?_).trans hl
      rw [ENNReal.ofReal_mul (hR₀ (v, σ))]
      unfold R I U
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [he, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      hc _ hb hbpos, hV]
  have hsplit (x : V × Ω) : R x * (G x - I x) = R x * G x - R x * I x :=
    mul_sub _ _ _
  simp only [hsplit, integral_sub hG hI, hgain, hloss]
  have heq : (∫ y in Ioo (-1 : ℝ) 1, b y * (1 - a y)) =
      (∫ y in Ioo (-1 : ℝ) 1, b y) - ∫ y in Ioo (-1 : ℝ) 1, a y * b y := by
    rw [← integral_sub hbi hba]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  change _ = -(2 * Real.pi * ∫ y in Ioo (-1 : ℝ) 1, b y * (1 - a y)) * _
  rw [heq]
  ring

/-- The full square difference in (3.16) factors into an angular moment
and the relative-speed moment. Apply this at a positive angular cutoff. -/
theorem integral_weighted_square_difference_eq {J : CollisionKernel 3} {γ k : ℝ}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (hfwd : IsForwardSupported J)
    (hkin : ∀ r ≥ 0, J.kin r = r ^ γ) (hbi : IntegrableOn J.ang (Ioo (-1 : ℝ) 1))
    (hp : 0 ≤ 2 * k - 3 - γ) {F u : V → ℝ} (hF : ∀ v, 0 ≤ F v) (hu : Measurable u) :
    let a (x : Z) := commutatorCosine k (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖)
    let G (x : Z) := (a x * u (postVel x.1.1 x.1.2 x.2)) ^ 2
    let I (x : Z) := u x.1.1 ^ 2
    Integrable (fun x => F x.1.2 * G x) J.collisionMeasure →
    Integrable (fun x => F x.1.2 * I x) J.collisionMeasure →
    (∫ x, F x.1.2 * (G x - I x) ∂J.collisionMeasure) =
      - (2 * Real.pi * ∫ t in Ioo (-1 : ℝ) 1,
        J.ang t * (1 - commutatorCosine (2 * k - 3 - γ) t)) *
        ∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2 := by
  intro a G I hG hI
  let B := 2 * Real.pi * ∫ t in Ioo (-1 : ℝ) 1, J.ang t * (1 - commutatorCosine (2 * k - 3 - γ) t)
  let H (x : Z) := F x.1.2 * (G x - I x)
  have hH : Integrable H J.collisionMeasure :=
    (hG.sub hI).congr (ae_of_all _ fun x => by simp only [H, Pi.sub_apply, mul_sub])
  change (∫ x, H x ∂J.collisionMeasure) = -B * _
  rw [integral_collisionMeasure_eq_partner_first hk hb hH, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [integrable_collisionMeasure_partner_first_ae hk hb hG,
    integrable_collisionMeasure_partner_first_ae hk hb hI] with w hGw hIw
  let b (t : ℝ) := F w * J.ang t
  have hb' : Measurable b := hb.const_mul _
  have hb₀ : J.ang (-1) = 0 := by
    rw [← Real.cos_pi]
    exact hfwd _ ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hB (q : V × Ω) : J.B (q.1 - w) q.2 * F w =
      ‖q.1 - w‖ ^ γ * b (⟪q.1 - w, (q.2 : V)⟫ / ‖q.1 - w‖) := by
    rw [CollisionKernel.B, hkin _ (norm_nonneg _)]
    unfold b
    ring
  have h₁ (q : V × Ω) : J.B (q.1 - w) q.2 * (F w * G ((q.1, w), q.2)) =
      ‖q.1 - w‖ ^ γ * b (⟪q.1 - w, (q.2 : V)⟫ / ‖q.1 - w‖) * G ((q.1, w), q.2) := by
    rw [← mul_assoc, hB]
  have h₂ (q : V × Ω) : J.B (q.1 - w) q.2 * (F w * I ((q.1, w), q.2)) =
      ‖q.1 - w‖ ^ γ * b (⟪q.1 - w, (q.2 : V)⟫ / ‖q.1 - w‖) * I ((q.1, w), q.2) := by
    rw [← mul_assoc, hB]
  have H₁ := hGw.congr (ae_of_all _ h₁)
  have H₂ := hIw.congr (ae_of_all _ h₂)
  have he := integral_weighted_square_difference_fixed_partner_eq w hb'
    (by simp [b, hb₀]) (fun t => mul_nonneg (hF w) (J.ang_nonneg t))
    (hbi.const_mul _) γ k hp hu H₁ H₂
  calc
    _ = ∫ q : V × Ω, ‖q.1 - w‖ ^ γ * b (⟪q.1 - w, (q.2 : V)⟫ / ‖q.1 - w‖) *
        (G ((q.1, w), q.2) - I ((q.1, w), q.2)) ∂volume.prod (sphereMeasure 3) := by
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      change J.B (q.1 - w) q.2 * (F w * (G ((q.1, w), q.2) - I ((q.1, w), q.2))) = _
      rw [← mul_assoc, hB]
    _ = _ := by
      rw [he]
      unfold b B
      simp only [mul_assoc (F w), integral_const_mul]
      ring

/-- The loss of angular mass in (3.17), in angular cosine coordinates. -/
def angularCosineLoss (K : CollisionKernel 3) (p : ℝ) : ℝ :=
  2 * Real.pi * ∫ t in Ioo (-1 : ℝ) 1, K.ang t * (1 - commutatorCosine p t)

/-- The angular factor in (3.16) converges to the full angular factor in (3.17).
A second angular moment suffices for domination. -/
theorem tendsto_angularCosineLoss_angularTruncation {K : CollisionKernel 3} {s p : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hs : s < 1) (hp : 1 ≤ p) :
    Tendsto (fun ε => angularCosineLoss (K.angularTruncation ε) p) (𝓝[>] 0)
      (𝓝 (angularCosineLoss K p)) := by
  let ν := (volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)
  let F (y : ℝ) := K.ang y * (1 - commutatorCosine p y)
  have hF : Measurable F :=
    hK.measurable_ang.mul (measurable_const.sub (measurable_commutatorCosine p))
  let b (y : ℝ) := ENNReal.ofReal (K.ang y * Real.arccos y ^ (2 : ℝ))
  have hb : Measurable b :=
    (hK.measurable_ang.mul (Real.continuous_arccos.measurable.pow_const _)).ennreal_ofReal
  obtain ⟨e, he⟩ := exists_norm_eq V (by norm_num : 0 ≤ (1 : ℝ))
  have hmass := lintegral_toSphere_comp_inner_eq_lintegral_Ioo (by simp [Vel]) he hb
  have hmass' : (∫⁻ y, b y ∂ν) ≠ ⊤ := by
    have hmo := hK.lintegral_sphere_arccos_rpow_le (by norm_num) he
      (by norm_num : 0 < (2 : ℝ)) (by linarith : 2 * s < 2)
    have hh : ENNReal.ofReal (2 * Real.pi) * (∫⁻ y, b y ∂ν) < ⊤ := by
      rw [← hmass]
      exact hmo.trans_lt (by finiteness)
    intro ht
    rw [ht, ENNReal.mul_top (by positivity)] at hh
    exact (lt_irrefl _ hh)
  have hn (y : ℝ) : ‖F y‖ₑ ≤ ENNReal.ofReal (p / 8) * b y := by
    have h := abs_bracket_cos_rpow_sub_le (0 : V) hp
      (Real.arccos_nonneg y) (Real.arccos_le_pi y)
    have heq : |commutatorCosine p y - 1| ≤ (p / 8) * Real.arccos y ^ 2 := by
      simpa only [commutatorCosine, bracket_zero, one_mul, Real.one_rpow, mul_one] using h
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (K.ang_nonneg _), abs_sub_comm,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ p / 8)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left heq (K.ang_nonneg _)).trans_eq
      (by
        rw [Real.rpow_two]
        ring))
  have hFi : Integrable F ν := by
    refine ⟨hF.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    refine (lintegral_mono hn).trans_lt ?_
    rw [lintegral_const_mul _ hb]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass'.lt_top
  let J (ε y : ℝ) := if ε < Real.arccos y then F y else 0
  have hJ (ε : ℝ) : AEStronglyMeasurable (J ε) ν :=
    (Measurable.ite (measurableSet_lt measurable_const Real.continuous_arccos.measurable)
      hF measurable_const).aestronglyMeasurable
  have hJbound (ε y : ℝ) : ‖J ε y‖ ≤ ‖F y‖ := by
    unfold J
    split_ifs <;> simp
  have hlim : ∀ᵐ y ∂ν, Tendsto (fun ε => J ε y) (𝓝[>] 0) (𝓝 (F y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy' : 0 < Real.arccos y := Real.arccos_pos.mpr hy.2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hy')] with ε hε
    exact (if_pos hε).symm
  have hT := tendsto_integral_filter_of_dominated_convergence (fun y => ‖F y‖)
    (Eventually.of_forall hJ) (Eventually.of_forall fun ε => ae_of_all ν (hJbound ε))
    hFi.norm hlim
  have hEq (ε : ℝ) (y : ℝ) :
      J ε y = (K.angularTruncation ε).ang y * (1 - commutatorCosine p y) := by
    by_cases h : ε < Real.arccos y
    · simp [J, F, CollisionKernel.angularTruncation, Boltzmann.angularTruncation, h]
    · simp [J, CollisionKernel.angularTruncation, Boltzmann.angularTruncation, h]
  simpa only [angularCosineLoss, hEq] using hT.const_mul (2 * Real.pi)

/-- The cosine and deviation-angle formulas for the coefficient in (3.17) agree. -/
theorem angularCosineLoss_eq_angularWeightDissipation {K : CollisionKernel 3}
    (hb : Measurable K.ang) (hfwd : IsForwardSupported K) {p : ℝ} (hp : 0 ≤ p) :
    angularCosineLoss K p = 2 * Real.pi * angularWeightDissipation K p := by
  let F (t : ℝ) := K.ang t * (1 - commutatorCosine p t)
  have hF : Measurable F := hb.mul (measurable_const.sub (measurable_commutatorCosine p))
  have hF₀ (t : ℝ) : 0 ≤ F t := mul_nonneg (K.ang_nonneg _)
    (sub_nonneg.mpr ((le_abs_self _).trans (abs_commutatorCosine_le_one hp t)))
  obtain ⟨e, he⟩ := exists_norm_eq V (by norm_num : 0 ≤ (1 : ℝ))
  let G (ω : Ω) := F ⟪e, (ω : V)⟫
  have hG : Measurable G := hF.comp (by fun_prop)
  have hcos : (∫ ω : Ω, G ω ∂(volume : Measure V).toSphere) = angularCosineLoss K p := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hF₀ _) hG.aestronglyMeasurable]
    have hl := lintegral_toSphere_comp_inner_eq_lintegral_Ioo (by simp [Vel]) he hF.ennreal_ofReal
    change (∫⁻ ω : Ω, ENNReal.ofReal (F ⟪e, (ω : V)⟫) ∂(volume : Measure V).toSphere).toReal = _
    rw [hl, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    congr 1
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF₀) hF.aestronglyMeasurable).symm
  have hpolar := PDEResLib.integral_toSphere_comp_inner (E := V) (by norm_num [Vel]) he
    hF.stronglyMeasurable
  rw [finrank_euclideanSpace_fin, intervalIntegral.integral_of_le Real.pi_pos.le] at hpolar
  norm_num only [Nat.reduceSub, pow_one, UnitSphereArea.unitSphereArea_two] at hpolar
  change (∫ ω : Ω, G ω ∂(volume : Measure V).toSphere) = _ at hpolar
  rw [← hcos, hpolar]
  congr 1
  unfold angularWeightDissipation
  let f (θ : ℝ) := Real.sin θ * F (Real.cos θ)
  have hs : Ioc (0 : ℝ) (Real.pi / 2) ⊆ Ioc 0 Real.pi :=
    fun _ h => ⟨h.1, h.2.trans (by linarith [Real.pi_pos])⟩
  change (∫ θ in Ioc (0 : ℝ) Real.pi, f θ) = _
  calc
    _ = ∫ θ in Ioc (0 : ℝ) (Real.pi / 2), f θ := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hs
        (f := f) fun θ hθ => ?_
      have hθ' : θ ∈ Ioc (Real.pi / 2) Real.pi :=
        ⟨lt_of_not_ge fun h => hθ.2 ⟨hθ.1.1, h⟩, hθ.1.2⟩
      simp [f, F, hfwd θ hθ']
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
      unfold f F commutatorCosine
      rw [Real.arccos_cos hθ.1.le (hθ.2.trans (by linarith [Real.pi_pos]))]
      ring

/-- A positive lower angular bound gives the uniform moment coefficient of (3.17). -/
theorem exists_pos_le_angularCosineLoss {K : CollisionKernel 3} {s a c : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hs : s < 1)
    (ha : 0 < a) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ A > 0, ∀ p ≥ 1, A ≤ angularCosineLoss K p := by
  obtain ⟨A, hA, hl⟩ := exists_pos_le_angularWeightDissipation hK hs ha hc hlow
  have hπ : 0 < 2 * Real.pi := by positivity
  refine ⟨2 * Real.pi * A, mul_pos hπ hA, fun p hp => ?_⟩
  rw [angularCosineLoss_eq_angularWeightDissipation hK.measurable_ang hfwd (by linarith)]
  exact mul_le_mul_of_nonneg_left (hl p hp) hπ.le

/-- Moment bounds give integrability of the cutoff quadratic collision terms against the collision
measure. -/
private theorem cutoff_cosine_square_integrable_of_moments {K : CollisionKernel 3}
    {s γ k ε : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (hk₀ : 0 ≤ k) (hε : 0 < ε) {F u : V → ℝ}
    (hF : Measurable F) (hu : Measurable u)
    (hFi : Integrable (fun v => bracket v ^ γ * |F v|))
    (hui : Integrable (fun v => bracket v ^ γ * u v ^ 2)) :
    let J := K.angularTruncation ε
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let a (x : Z) := commutatorCosine k (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖)
    Integrable (fun x => F x.1.2 * (a x * u (p x)) ^ 2) J.collisionMeasure ∧
      Integrable (fun x => F x.1.2 * u x.1.1 ^ 2) J.collisionMeasure ∧
      Integrable (fun x => |F x.1.2| * u (p x) ^ 2) J.collisionMeasure := by
  intro J p a
  have hin := integrable_incoming_sq_angularTruncation hK (by norm_num) hk hkin hγ hε
    hF hu hFi hui
  have hout := integrable_outgoing_sq_angularTruncation hK hfwd hk hkin hγ hε
    hF hu hFi hui
  have hp : Measurable p := by unfold p; fun_prop
  have ha : Measurable a := (measurable_commutatorCosine k).comp (by fun_prop)
  have ha₂ (x : Z) : a x ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_commutatorCosine_le_one hk₀ _) 2
  let W (x : Z) := F x.1.2 * (a x * u (p x)) ^ 2
  have hW : Measurable W := by unfold W; fun_prop
  have houtAbs : Integrable (fun x : Z => |F x.1.2| * u (p x) ^ 2)
      J.collisionMeasure := hout.abs.congr (ae_of_all _ fun x => by
        dsimp only
        rw [abs_mul, abs_of_nonneg (sq_nonneg (u (p x)))])
  have hWi : Integrable W J.collisionMeasure := houtAbs.mono' hW.aestronglyMeasurable
    (ae_of_all _ fun x => by
      dsimp only [W]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (a x * u (p x)))]
      exact mul_le_mul_of_nonneg_left (by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (ha₂ x)) (abs_nonneg _))
  exact ⟨hWi, hin, houtAbs⟩

set_option maxHeartbeats 650000 in
/-- The signed cutoff decomposition for measurable inputs, on the domain
where the cosine-adjusted commutator and weighted square are integrable. -/
theorem cutoff_weighted_self_eq_integral_square_sub_add_of_integrable {K : CollisionKernel 3}
    {s γ k ε : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (hk₀ : 0 ≤ k) (hε : 0 < ε) {F f : V → ℝ} (hF : Measurable F) (hf : Measurable f)
    (hFi : Integrable (fun v => bracket v ^ γ * |F v|))
    (hfi : Integrable (fun v => bracket v ^ γ * (bracket v ^ k * f v) ^ 2)) :
    let J := K.angularTruncation ε
    let u (v : V) := bracket v ^ k * f v
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let a (x : Z) := commutatorCosine k (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖)
    let I (x : Z) := F x.1.2 * f x.1.1 *
      (bracket (p x) ^ k * u (p x) - bracket x.1.1 ^ k * u x.1.1)
    let E (x : Z) := F x.1.2 * f x.1.1 * u (p x) *
      (bracket (p x) ^ k - bracket x.1.1 ^ k * a x)
    (Integrable I J.collisionMeasure ∨ Integrable E J.collisionMeasure) →
    Cutoff.weakCollision J F f (fun v => bracket v ^ k * u v) =
      (∫ x, F x.1.2 * ((a x * u (p x)) ^ 2 - u x.1.1 ^ 2) ∂J.collisionMeasure) / 2 -
        (∫ x, F x.1.2 * (a x * u (p x) - u x.1.1) ^ 2 ∂J.collisionMeasure) / 2 +
        ∫ x, E x ∂J.collisionMeasure := by
  intro J u p a I E hIE
  have hU : Measurable u := (continuous_bracket_rpow k).measurable.mul hf
  obtain ⟨hWi, hin, houtAbs⟩ :=
    cutoff_cosine_square_integrable_of_moments hK hfwd hk hkin hγ hk₀ hε hF hU hFi hfi
  have hinAbs : Integrable (fun x : Z => |F x.1.2| * u x.1.1 ^ 2)
      J.collisionMeasure := hin.abs.congr (ae_of_all _ fun x => by
        dsimp only
        rw [abs_mul, abs_of_nonneg (sq_nonneg (u x.1.1))])
  have hp : Measurable p := by unfold p; fun_prop
  have ha : Measurable a := (measurable_commutatorCosine k).comp (by fun_prop)
  have ha₁ (x : Z) : |a x| ≤ 1 := abs_commutatorCosine_le_one hk₀ _
  let W (x : Z) := F x.1.2 * (a x * u (p x)) ^ 2
  let D (x : Z) := F x.1.2 * ((a x * u (p x)) ^ 2 - u x.1.1 ^ 2)
  have hD : Integrable D J.collisionMeasure := by
    refine (hWi.sub hin).congr (ae_of_all _ fun x => ?_)
    simp only [D, Pi.sub_apply, mul_sub]
    rfl
  let T (x : Z) := F x.1.2 * u x.1.1 * (a x * u (p x))
  have hT : Measurable T := by unfold T; fun_prop
  have hTi : Integrable T J.collisionMeasure := (hinAbs.add houtAbs).mono' hT.aestronglyMeasurable
    (ae_of_all _ fun x => by
      simp only [T, norm_mul, Real.norm_eq_abs, Pi.add_apply]
      rw [← mul_add, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ |u x.1.1| * |u (p x)| := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (abs_nonneg _) (ha₁ x)) (abs_nonneg _)
        _ ≤ _ := by
          nlinarith [sq_nonneg (|u x.1.1| - |u (p x)|), sq_abs (u x.1.1), sq_abs (u (p x))])
  have ⟨hIe, hE⟩ : Integrable I J.collisionMeasure ∧ Integrable E J.collisionMeasure := by
    rcases hIE with hI | hE
    · refine ⟨hI, ((hI.add hin).sub hTi).congr (ae_of_all _ fun x => ?_)⟩
      dsimp [I, T, E, u]
      ring
    · refine ⟨((hTi.sub hin).add hE).congr (ae_of_all _ fun x => ?_), hE⟩
      dsimp [I, T, E, u]
      ring
  let L (x : Z) := F x.1.2 * (a x * u (p x) - u x.1.1) ^ 2
  have hL : Integrable L J.collisionMeasure :=
    ((hWi.add hin).sub (hTi.const_mul 2)).congr (ae_of_all _ fun x => by
      dsimp [W, T, L]
      ring)
  change Cutoff.weakCollision J F f (fun v => bracket v ^ k * u v) =
    (∫ x, D x ∂J.collisionMeasure) / 2 - (∫ x, L x ∂J.collisionMeasure) / 2 +
      ∫ x, E x ∂J.collisionMeasure
  have hcut := cutoff_weakCollision_eq_integral_of_integrable (J := J) hk
    (K.measurable_angularTruncation_ang hK.measurable_ang ε)
    (f := F) (g := f) (h := fun v => bracket v ^ k * u v) hIe
  change Cutoff.weakCollision J F f (fun v => bracket v ^ k * u v) =
    ∫ x, I x ∂J.collisionMeasure at hcut
  rw [hcut]
  simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hD.const_mul _) (hL.const_mul _)]
  change _ = (∫ x, ((fun x => (2 : ℝ)⁻¹ * D x) -
    (fun x => (2 : ℝ)⁻¹ * L x)) x ∂J.collisionMeasure) + ∫ x, E x ∂J.collisionMeasure
  rw [← integral_add ((hD.const_mul _).sub (hL.const_mul _)) hE]
  congr 1
  funext x
  dsimp [I, D, E, L, u]
  ring

/-- At positive cutoff the moment factors for measurable velocity inputs. -/
theorem cutoff_weighted_self_eq_moment_sub_add_of_integrable {K : CollisionKernel 3}
    {s γ k ε : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (hk₀ : 0 ≤ k) (hp : 0 ≤ 2 * k - 3 - γ) (hε : 0 < ε)
    {F f : V → ℝ} (hF : Measurable F) (hF₀ : ∀ w, 0 ≤ F w) (hf : Measurable f)
    (hFi : Integrable (fun v => bracket v ^ γ * |F v|))
    (hfi : Integrable (fun v => bracket v ^ γ * (bracket v ^ k * f v) ^ 2)) :
    let J := K.angularTruncation ε
    let u (v : V) := bracket v ^ k * f v
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let a (x : Z) := commutatorCosine k (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖)
    let I (x : Z) := F x.1.2 * f x.1.1 *
      (bracket (p x) ^ k * u (p x) - bracket x.1.1 ^ k * u x.1.1)
    let E (x : Z) := F x.1.2 * f x.1.1 * u (p x) *
      (bracket (p x) ^ k - bracket x.1.1 ^ k * a x)
    (Integrable I J.collisionMeasure ∨ Integrable E J.collisionMeasure) →
    Cutoff.weakCollision J F f (fun v => bracket v ^ k * u v) =
      -(angularCosineLoss J (2 * k - 3 - γ) / 2) *
        (∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2) -
        (∫ x, F x.1.2 * (a x * u (p x) - u x.1.1) ^ 2 ∂J.collisionMeasure) / 2 +
        ∫ x, E x ∂J.collisionMeasure := by
  intro J u p a I E hIE
  have hJa := K.measurable_angularTruncation_ang hK.measurable_ang ε
  have hbi : IntegrableOn J.ang (Ioo (-1 : ℝ) 1) := by
    obtain ⟨e, he⟩ := exists_norm_eq V (by norm_num : 0 ≤ (1 : ℝ))
    have hmass := lintegral_toSphere_comp_inner_eq_lintegral_Ioo (by simp [Vel]) he
      hJa.ennreal_ofReal
    have hmass' := (hK.lintegral_sphere_angularTruncation_le (by norm_num) he hε).trans_lt
      (by finiteness)
    simp only [sphereMeasure] at hmass'
    rw [hmass] at hmass'
    refine ⟨hJa.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (J.ang_nonneg _)]
    apply lt_top_iff_ne_top.mpr
    intro ht
    rw [ht, ENNReal.mul_top (by positivity)] at hmass'
    exact lt_irrefl _ hmass'
  have hu : Measurable u := (continuous_bracket_rpow k).measurable.mul hf
  obtain ⟨hWi, hin, _⟩ :=
    cutoff_cosine_square_integrable_of_moments hK hfwd hk hkin hγ hk₀ hε hF hu hFi hfi
  have he := integral_weighted_square_difference_eq (J := J) hk hJa (hfwd.angularTruncation ε)
    hkin hbi hp hF₀ hu hWi hin
  rw [cutoff_weighted_self_eq_integral_square_sub_add_of_integrable hK hfwd hk hkin hγ hk₀ hε
    hF hf hFi hfi hIE]
  dsimp only [J, u, p, a] at he ⊢
  rw [he]
  unfold angularCosineLoss
  ring

/-- The lower velocity moments of the test function in (3.19) are controlled
by its unweighted norm after multiplication by the polynomial weight. -/
theorem exists_eLpNorm_weighted_one_le_two {p k : ℝ} (hpk : 3 / 2 + p < k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {f : V → ℝ}, Measurable f →
      eLpNorm (fun v => bracket v ^ p * f v) 1 volume ≤
        A * eLpNorm (fun v => bracket v ^ k * f v) 2 volume := by
  let W (v : V) := bracket v ^ (p - k)
  have hW : AEStronglyMeasurable W volume := (continuous_bracket_rpow _).aestronglyMeasurable
  have hW₂ : MemLp W 2 volume := by
    apply (memLp_two_iff_integrable_sq hW).mpr
    have hr : (Module.finrank ℝ V : ℝ) < 2 * (k - p) := by
      simp only [Vel, finrank_euclideanSpace_fin, Nat.cast_ofNat]
      linarith
    refine (integrable_rpow_neg_one_add_norm_sq hr).congr (ae_of_all _ fun v => ?_)
    dsimp only [W]
    rw [← rpow_bracket_two_mul, ← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
    congr 1
    push_cast
    ring
  refine ⟨eLpNorm W 2 volume, hW₂.eLpNorm_ne_top, fun {f} hf => ?_⟩
  let u (v : V) := bracket v ^ k * f v
  have hu : AEStronglyMeasurable u volume :=
    ((continuous_bracket_rpow _).measurable.mul hf).aestronglyMeasurable
  have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1)
    hW hu (· * ·) 1 (ae_of_all _ fun v => by simp [nnnorm_mul])
  have he (v : V) : W v * u v = bracket v ^ p * f v := by
    dsimp only [W, u]
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v)]
    congr 2
    ring
  simpa only [he, ENNReal.coe_one, one_mul] using hh

end KineticTheory.Boltzmann.AMSY
