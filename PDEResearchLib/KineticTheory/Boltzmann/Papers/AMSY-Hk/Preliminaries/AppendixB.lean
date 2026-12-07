import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CollisionEnergyUpper
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CollisionEnergyLower
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CollisionEnergyDomain
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CollisionKineticEnergy
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianWidth
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Space

/-! # Appendix B estimates on the Schwartz velocity core -/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal SchwartzMap FourierTransform

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

variable {d : ℕ}

/-- If `q ≤ 0`, then `collisionDifferenceEnergyWith (K.regularizedPower q) F g` is bounded above
by `collisionDifferenceEnergyWith (K.regularizedPower 0) F g`. -/
private theorem collisionDifferenceEnergyWith_regularized_nonpos_le
    (K : CollisionKernel d) {q : ℝ} (hq : q ≤ 0) (F g : Vel d → ℝ) :
    collisionDifferenceEnergyWith (K.regularizedPower q) F g ≤
      collisionDifferenceEnergyWith (K.regularizedPower 0) F g := by
  apply lintegral_mono' _ le_rfl
  unfold CollisionKernel.collisionMeasure
  refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
  apply ENNReal.ofReal_le_ofReal
  unfold CollisionKernel.B CollisionKernel.regularizedPower
  apply mul_le_mul_of_nonneg_right _ (K.ang_nonneg _)
  change (1 + ‖x.1.1 - x.1.2‖ ^ 2) ^ (q / 2) ≤ (1 + ‖x.1.1 - x.1.2‖ ^ 2) ^ ((0 : ℝ) / 2)
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)

/-- Multiplication of a real Schwartz test by the polynomial bracket weight of exponent `q`. -/
private def bracketSchwartz (q : ℝ) (g : 𝓢(Vel d, ℝ)) : 𝓢(Vel d, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun v : Vel d => bracket v ^ q) g

/-- `bracketSchwartz q g v` equals `bracket v ^ q * g v`. -/
private theorem bracketSchwartz_apply (q : ℝ) (g : 𝓢(Vel d, ℝ)) (v : Vel d) :
    bracketSchwartz q g v = bracket v ^ q * g v := by
  have hw : (fun v : Vel d => bracket v ^ q).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  exact SchwartzMap.smulLeftCLM_apply_apply hw g v

/-- `fun v => g v ^ 2` is integrable. -/
private theorem integrable_sq_schwartz (g : 𝓢(Vel d, ℝ)) : Integrable (fun v => g v ^ 2) := by
  let u := SchwartzMap.smulLeftCLM ℝ (g : Vel d → ℝ) g
  have he (v : Vel d) : u v = g v ^ 2 := by
    rw [show u v = _ from SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth g v]
    exact (pow_two _).symm
  rw [← funext he]
  exact u.integrable

/-- `𝓕 (fun v => (g v : ℂ))` is integrable. -/
private theorem integrable_fourier_real_schwartz (g : 𝓢(Vel d, ℝ)) :
    Integrable (𝓕 (fun v => (g v : ℂ))) := by
  let u := g.postcompCLM Complex.ofRealCLM
  change Integrable (𝓕 (u : Vel d → ℂ)) (volume : Measure (Vel d))
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 u).integrable

/-- The Maxwellian-weighted collision difference energy is bounded by the unweighted comparison
energy of the bracket-weighted test and its squared $L^2$ norm. -/
private theorem collisionDifferenceEnergyWith_maxwellian_unweight_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs : s < 1) (hfwd : IsForwardSupported K) (hγ : 0 ≤ γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(Vel d, ℝ),
      collisionDifferenceEnergy (K.regularizedPower 0) g ≤
        D * (collisionDifferenceEnergy (K.regularizedPower 0) (bracketSchwartz (γ / 2) g)
          + ∫⁻ v, ENNReal.ofReal ((bracketSchwartz (γ / 2) g v) ^ 2)) := by
  obtain ⟨D, hD, hest⟩ := h.exists_collisionDifferenceEnergyWith_bracket_rpow_fixed_le
    (β := 0) (a := -(γ / 2)) (ρ := 1 / 2) hfwd hd hs (by norm_num)
  refine ⟨D, hD, fun g => ?_⟩
  let u := bracketSchwartz (γ / 2) g
  have hu (v : Vel d) : bracket v ^ (-(γ / 2)) * u v = g v := by
    rw [show u v = _ from bracketSchwartz_apply _ _ _, ← mul_assoc,
      ← Real.rpow_add (bracket_pos v), neg_add_cancel, Real.rpow_zero, one_mul]
  have he : (0 : ℝ) + 2 * (-(γ / 2)) = -γ := by ring
  have hh := hest u
  simp only [hu, he, collisionGaussian_half, collisionDifferenceEnergyWith_stdMaxwellian] at hh
  refine hh.trans (mul_le_mul_right (add_le_add
    ?_ (lintegral_mono fun v => ?_)) D)
  · simp only [← collisionDifferenceEnergyWith_stdMaxwellian]
    exact collisionDifferenceEnergyWith_regularized_nonpos_le K (neg_nonpos.mpr hγ) _ _
  · apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) (neg_nonpos.mpr hγ))

/-- AMSY Lemma B.2 for Schwartz velocity tests. Only the moment of order
`max 2 (2*s+γ)` of the background enters the bound. -/
theorem exists_collisionDifferenceEnergyWith_power_le
    [NeZero d] {K : CollisionKernel d} {s γ a c : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2) (ha : 0 < a) (haπ : a ≤ Real.pi / 2) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {F : Vel d → ℝ}, Measurable F → (∀ v, 0 ≤ F v) →
      Integrable (fun v => bracket v ^ max 2 (2 * s + γ) * F v) → ∀ g : 𝓢(Vel d, ℝ),
      let J := K.regularizedPower 0
      let u (v : Vel d) := bracket v ^ (γ / 2) * g v
      collisionDifferenceEnergyWith K F g ≤
        D * (∫⁻ v, ENNReal.ofReal (bracket v ^ max 2 (2 * s + γ) * F v)) *
          (collisionDifferenceEnergy J u + ∫⁻ v, ENNReal.ofReal (u v ^ 2)) := by
  let J := K.regularizedPower 0
  have hJ : HasAngularTailBound J s C := ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hJk (r : ℝ) : J.kin r = 1 := by simp [J, CollisionKernel.regularizedPower]
  obtain ⟨A, hA, hupper⟩ := exists_collisionDifferenceEnergyWith_le_maxwellian_add_sq
    hJ hd hs₀ hs hfwd hJk ha haπ hc hlow
  obtain ⟨B, hB, hunweight⟩ := collisionDifferenceEnergyWith_maxwellian_unweight_le h hd hs hfwd hγ
  let M := ENNReal.ofReal ((5 * (γ / 2)) ^ 2) *
    ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst d s))
  let P := ENNReal.ofReal (2 * 4 ^ γ)
  refine ⟨P * (A + A * (B + 1) + M), by dsimp [P, M]; finiteness, fun {F} hF hF₀ hFi g => ?_⟩
  let u := bracketSchwartz (γ / 2) g
  let b := max 2 (2 * s + γ)
  let I := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * F v)
  let E := collisionDifferenceEnergy J u + ∫⁻ v, ENNReal.ofReal (u v ^ 2)
  have hm {r : ℝ} (hr : r ≤ b) : (∫⁻ v, ENNReal.ofReal (bracket v ^ r * F v)) ≤ I :=
    lintegral_mono fun v => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (bracket_rpow_mono hr) (hF₀ v))
  have hfm {r : ℝ} (hr : r ≤ b) : Integrable (fun v => bracket v ^ r * F v) := by
    apply hFi.mono' ((continuous_bracket_rpow _).measurable.mul hF).aestronglyMeasurable
    refine ae_of_all _ fun v => ?_
    change ‖bracket v ^ r * F v‖ ≤ bracket v ^ b * F v
    rw [Real.norm_of_nonneg (mul_nonneg (bracket_rpow_nonneg _ _) (hF₀ v))]
    exact mul_le_mul_of_nonneg_right (bracket_rpow_mono hr) (hF₀ v)
  have horig : Integrable F := by
    simpa only [Real.rpow_zero, one_mul] using
      hfm (r := 0) (le_trans (by norm_num) (le_max_left _ _))
  have h₁ : collisionDifferenceEnergyWith J F u ≤ A * I * E :=
    (hupper hF horig hF₀ u.continuous u.integrable (integrable_sq_schwartz u)
      (integrable_fourier_real_schwartz u)).trans
        (mul_le_mul_left (mul_le_mul_right (hm (le_trans (by linarith) (le_max_right _ _))) _) _)
  let G (v : Vel d) := bracket v ^ γ * F v
  have hG : Measurable G := (continuous_bracket_rpow _).measurable.mul hF
  have hG₀ (v : Vel d) : 0 ≤ G v := mul_nonneg (bracket_rpow_nonneg _ _) (hF₀ v)
  have hGi : Integrable G := hfm (hγ₂.trans (le_max_left _ _))
  have hGm : (∫⁻ v, ENNReal.ofReal (bracket v ^ (2 * s) * G v)) ≤ I := by
    simp only [G, ← mul_assoc, ← Real.rpow_add (bracket_pos _)]
    exact hm (le_max_right _ _)
  have hL : (∫⁻ v, ENNReal.ofReal (g v ^ 2)) ≤ ∫⁻ v, ENNReal.ofReal (u v ^ 2) := by
    apply lintegral_mono
    intro v
    change ENNReal.ofReal (g v ^ 2) ≤ ENNReal.ofReal (u v ^ 2)
    rw [show u v = _ from bracketSchwartz_apply _ _ _, mul_pow]
    exact ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (n := 2)
        (Real.one_le_rpow (one_le_bracket v) (div_nonneg hγ (by norm_num)))))
  have hU : collisionDifferenceEnergy J g + (∫⁻ v, ENNReal.ofReal (g v ^ 2)) ≤ (B + 1) * E := by
    rw [add_mul, one_mul]
    exact add_le_add (hunweight g) (hL.trans (le_add_left le_rfl))
  have h₂ : collisionDifferenceEnergyWith J G g ≤ A * I * ((B + 1) * E) :=
    (hupper hG hGi hG₀ g.continuous g.integrable (integrable_sq_schwartz g)
      (integrable_fourier_real_schwartz g)).trans
        (mul_le_mul' (mul_le_mul_right hGm A) hU)
  have h₃ : M * (∫⁻ v, ENNReal.ofReal (bracket v ^ 2 * F v)) *
      (∫⁻ v, ENNReal.ofReal (u v ^ 2)) ≤ M * I * E := by
    apply mul_le_mul' _ (le_add_left le_rfl)
    apply mul_le_mul_right
    simpa only [Real.rpow_two] using hm (le_max_left (2 : ℝ) (2 * s + γ))
  have hsplit := collisionDifferenceEnergyWith_power_le_maxwellian_parts
    h hd hs hfwd hk hkin hγ hγ₂ hF hF₀ g.continuous.measurable
  have he : (fun v => bracket v ^ (γ / 2) * g v) = (u : Vel d → ℝ) :=
    (funext (bracketSchwartz_apply (γ / 2) g)).symm
  dsimp only at hsplit ⊢
  rw [he] at hsplit ⊢
  simp_rw [show ∀ v, bracket v ^ (γ / 2) * g v = u v from fun v => congrFun he v] at hsplit ⊢
  change collisionDifferenceEnergyWith K F g ≤ (P * (A + A * (B + 1) + M) * I) * E
  have hspl : collisionDifferenceEnergyWith K F g ≤
      P * (collisionDifferenceEnergyWith J F u + collisionDifferenceEnergyWith J G g +
        M * (∫⁻ v, ENNReal.ofReal (bracket v ^ 2 * F v)) * (∫⁻ v, ENNReal.ofReal (u v ^ 2))) :=
    hsplit
  refine hspl.trans ((mul_le_mul_right (add_le_add (add_le_add h₁ h₂) h₃) P).trans_eq ?_)
  calc
    _ = P * (A * I * E + A * (B + 1) * I * E + M * I * E) := by
      congr 2
      ac_rfl
    _ = _ := by rw [mul_assoc (P * _) I, mul_assoc P]; simp only [add_mul, mul_assoc]

/-- Convert the pointwise angular lower bound to the polar-coordinate bound. -/
theorem angular_lower_mul_sin (K : CollisionKernel 3) {s a c : ℝ}
    (ha : a ≤ Real.pi / 2) (hc : 0 ≤ c)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ)) :
    ∀ θ ∈ Ioc 0 a, (2 / Real.pi * c) * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (3 - 2) * K.ang (Real.cos θ) := by
  intro θ hθ
  have hsin := Real.mul_le_sin hθ.1.le (hθ.2.trans ha)
  simp only [Nat.reduceSub, pow_one]
  calc
    _ = (2 / Real.pi * θ) * (c * θ ^ (-2 - 2 * s)) := by
      rw [show -1 - 2 * s = 1 + (-2 - 2 * s) by ring, Real.rpow_add hθ.1, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul hsin (hang θ hθ) (mul_nonneg hc (Real.rpow_nonneg hθ.1.le _))
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos]))

/-- The perturbative form of AMSY (B.7). A nonnegative background close to
the Maxwellian in the moment of (B.6) controls the weighted Maxwell-molecule
energy. The additive error uses squared bracket weight gamma. -/
theorem exists_collisionDifferenceEnergy_maxwell_molecules_le_perturbation
    {K : CollisionKernel 3} {s γ a c C : ℝ} {B : ℝ≥0}
    (h : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r > 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s)) :
    ∃ A δ : ℝ≥0∞, A ≠ ⊤ ∧ 0 < δ ∧ ∀ {F : Vel 3 → ℝ}, Measurable F →
      (∀ v, 0 ≤ F v) →
      Integrable (fun v => bracket v ^ max 2 (2 * s + γ) * |F v - stdMaxwellian 3 v|) →
      (∫⁻ v, ENNReal.ofReal (bracket v ^ max 2 (2 * s + γ) * |F v - stdMaxwellian 3 v|)) ≤ δ →
      ∀ g : 𝓢(Vel 3, ℝ),
        collisionDifferenceEnergy (K.regularizedPower 0) (fun v => bracket v ^ (γ / 2) * g v) +
            (∫⁻ v, ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) ≤
          A * (collisionDifferenceEnergyWith K F g +
            ∫⁻ v, ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) := by
  have hd : 2 ≤ 3 := by norm_num
  have hc₀ : 0 < 2 / Real.pi * c := by positivity
  have hlow := angular_lower_mul_sin K ha.2 hc.le (fun θ hθ => (hang θ hθ).1)
  obtain ⟨A, hA, hlo⟩ := exists_collisionDifferenceEnergy_maxwell_molecules_le_power
    h hfwd hs₀ hs hγ ha hc hC hk hkin hang
  obtain ⟨D, hD, hup⟩ := exists_collisionDifferenceEnergyWith_power_le
    h hd hs₀ hs hfwd hk hkin hγ hγ₂ ha.1 ha.2 hc₀ hlow
  let T := A * D + 1
  let δ := (2 * T)⁻¹
  have hT : T ≠ ⊤ := by unfold T; finiteness
  have hT₀ : T ≠ 0 := (zero_lt_one.trans_le (le_add_self : 1 ≤ T)).ne'
  have hδ : 0 < δ := ENNReal.inv_pos.mpr (ENNReal.mul_ne_top (by norm_num) hT)
  refine ⟨2 * (A + 1), δ, by finiteness, hδ, ?_⟩
  intro F hF hF₀ hFi hFδ g
  let U := bracketSchwartz (γ / 2) g
  let J := K.regularizedPower 0
  let W := ∫⁻ v, ENNReal.ofReal (bracket v ^ γ * g v ^ 2)
  let H := collisionDifferenceEnergy J U + W
  let G (v : Vel 3) := |F v - stdMaxwellian 3 v|
  let I := ∫⁻ v, ENNReal.ofReal (bracket v ^ max 2 (2 * s + γ) * G v)
  let E := collisionDifferenceEnergyWith K F g
  have hG : Measurable G := continuous_abs.measurable.comp
    (hF.sub continuous_maxwellian.measurable)
  have hJu : (fun v => bracket v ^ (γ / 2) * g v) = (U : Vel 3 → ℝ) :=
    (funext (bracketSchwartz_apply (γ / 2) g)).symm
  have hW : (∫⁻ v, ENNReal.ofReal (U v ^ 2)) = W := by
    apply lintegral_congr
    intro v
    rw [show U v = _ from bracketSchwartz_apply (γ / 2) g v, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (bracket_pos v).le, show γ / 2 * (↑(2 : ℕ) : ℝ) = γ by norm_num]
  have hWtop : W ≠ ⊤ := by
    rw [← hW, ← ofReal_integral_eq_lintegral_ofReal (integrable_sq_schwartz U)
      (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hJ : HasAngularTailBound J s B := ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hJk (r : ℝ) : J.kin r = 1 := by simp [J, CollisionKernel.regularizedPower]
  have hH : H ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨
    collisionDifferenceEnergy_ne_top_of_kin_eq_one hJ hd hfwd hs hJk U, hWtop⟩
  have hpert : collisionDifferenceEnergyWith K G g ≤ D * I * H := by
    have hh := hup hG (fun _ => abs_nonneg _) hFi g
    dsimp only at hh
    rw [hJu] at hh
    simp_rw [show ∀ v, bracket v ^ (γ / 2) * g v = U v from fun v => congrFun hJu v] at hh
    rw [hW] at hh
    exact hh
  have hsum : collisionDifferenceEnergy K g ≤ E + collisionDifferenceEnergyWith K G g := by
    rw [← collisionDifferenceEnergyWith_stdMaxwellian]
    unfold collisionDifferenceEnergyWith E
    let V (x : (Vel 3 × Vel 3) × Metric.sphere (0 : Vel 3) 1) :=
      (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2
    have hV : Measurable V := by unfold V; fun_prop
    have hFV : Measurable (fun x => ENNReal.ofReal (F x.1.2 * V x)) :=
      ((hF.comp (measurable_snd.comp measurable_fst)).mul hV).ennreal_ofReal
    change (∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * V x) ∂K.collisionMeasure) ≤
      (∫⁻ x, ENNReal.ofReal (F x.1.2 * V x) ∂K.collisionMeasure) +
        (∫⁻ x, ENNReal.ofReal (G x.1.2 * V x) ∂K.collisionMeasure)
    rw [← lintegral_add_left hFV]
    refine lintegral_mono fun x => ?_
    change ENNReal.ofReal (stdMaxwellian 3 x.1.2 * V x) ≤
      ENNReal.ofReal (F x.1.2 * V x) + ENNReal.ofReal (G x.1.2 * V x)
    rw [← ENNReal.ofReal_add (mul_nonneg (hF₀ _) (sq_nonneg _))
      (mul_nonneg (abs_nonneg _) (sq_nonneg _)), ← add_mul]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith [neg_abs_le (F x.1.2 - stdMaxwellian 3 x.1.2)]
  have hbase : collisionDifferenceEnergy J U ≤ A * (collisionDifferenceEnergy K g + W) := by
    simpa only [hJu, J, W] using hlo g
  have hlo' : collisionDifferenceEnergy J U ≤ A * ((E + D * I * H) + W) :=
    hbase.trans (mul_le_mul_right (add_le_add (hsum.trans (add_le_add le_rfl hpert)) le_rfl) A)
  have hsmall : A * D * I ≤ (2 : ℝ≥0∞)⁻¹ := by
    have htI : 2 * (A * D * I) ≤ 1 := by
      calc
        _ ≤ (2 * T) * I := by
          rw [mul_assoc (2 : ℝ≥0∞) T I]
          exact mul_le_mul_right (mul_le_mul_left (le_self_add : A * D ≤ T) I) _
        _ ≤ (2 * T) * δ := mul_le_mul_right hFδ _
        _ = 1 := ENNReal.mul_inv_cancel (by positivity) (by finiteness)
    have hm := mul_le_mul_right htI (2 : ℝ≥0∞)⁻¹
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by finiteness), one_mul, mul_one] using hm
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by finiteness)]
  have hest : H ≤ (2 : ℝ≥0∞)⁻¹ * H + (A + 1) * (E + W) := by
    calc
      H ≤ A * (E + D * I * H + W) + W := add_le_add hlo' le_rfl
      _ = A * D * I * H + (A * (E + W) + W) := by
        rw [add_right_comm E, mul_add]
        ac_rfl
      _ ≤ _ := by
        rw [add_mul, one_mul]
        exact add_le_add (mul_le_mul_left hsmall _) (add_le_add le_rfl le_add_self)
  have hsumH : (2 : ℝ≥0∞)⁻¹ * H + (2 : ℝ≥0∞)⁻¹ * H = H := by
    rw [← add_mul, hhalf, one_mul]
  have habsorb := ENNReal.le_of_add_le_add_left (by finiteness :
    (2 : ℝ≥0∞)⁻¹ * H ≠ ⊤) (hsumH.le.trans hest)
  have hfinal := mul_le_mul_right habsorb (2 : ℝ≥0∞)
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by finiteness), one_mul] at hfinal
  simpa only [H, E, W, J, hJu, mul_assoc] using hfinal

/-- The squared fractional Sobolev norm of a Schwartz velocity test is controlled by its collision
difference energy plus its squared $L^2$ norm. -/
private theorem exists_enorm_sq_ofSchwartz_le_collisionDifferenceEnergy_add_sq
    {K : CollisionKernel d} {s a c : ℝ} {B : ℝ≥0}
    (h : HasAngularTailBound K s B) (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : ∀ r, K.kin r = 1)
    (ha : 0 < a) (haπ : a ≤ Real.pi / 2) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ g : 𝓢(Vel d, ℝ),
      ‖(BesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
          BesselPotentialSpace (Vel d) ℂ s 2)‖ₑ ^ 2 ≤
        A * (collisionDifferenceEnergy K g + ∫⁻ v, ENNReal.ofReal (g v ^ 2)) := by
  obtain ⟨D, hD, hDle⟩ :=
    h.exists_lintegral_fourier_le_collisionDifferenceEnergy_add_sq hd hs₀ hs hfwd hk ha haπ hc hlow
  let C := ENNReal.ofReal (2 ^ s)
  refine ⟨C * (1 + D), by unfold C; finiteness, fun g => ?_⟩
  let G := g.postcompCLM Complex.ofRealCLM
  let U (ξ : Vel d) := ‖(𝓕 G : 𝓢(Vel d, ℂ)) ξ‖ₑ ^ 2
  let W (ξ : Vel d) := ENNReal.ofReal (‖ξ‖ ^ (2 * s))
  let L := ∫⁻ v, ENNReal.ofReal (g v ^ 2)
  have hg₂ := integrable_sq_schwartz g
  have hG (v : Vel d) : G v = (g v : ℂ) := rfl
  have hG₂ : Integrable (fun v => ‖G v‖ ^ 2) := by
    simpa only [hG, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hg₂
  have hnorm : (∫⁻ ξ, U ξ) = L := by
    unfold U L
    rw [SchwartzMap.fourier_coe, FourierL2.lintegral_enorm_fourier_sq_eq_ofReal G.integrable hG₂]
    simp only [hG, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact ofReal_integral_eq_lintegral_ofReal hg₂ (ae_of_all _ fun _ => sq_nonneg _)
  have hF : (∫⁻ ξ, W ξ * U ξ) ≤ D * (collisionDifferenceEnergy K g + L) := by
    have he (ξ : Vel d) :
        U ξ = ENNReal.ofReal (‖𝓕 (fun v => (g v : ℂ)) ξ‖ ^ 2) := by
      unfold U
      rw [SchwartzMap.fourier_coe, funext hG, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [he]
    exact hDle g.continuous g.integrable hg₂ (integrable_fourier_real_schwartz g)
  rw [BesselPotentialSpace.enorm_sq_ofSchwartz]
  change (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * U ξ) ≤ _
  refine (lintegral_mono (g := fun ξ => C * (U ξ + W ξ * U ξ)) fun ξ => ?_).trans ?_
  · have h := add_rpow_le_two_rpow_mul zero_le_one (sq_nonneg ‖ξ‖) hs₀.le
    have he : (‖ξ‖ ^ (2 : ℕ)) ^ s = ‖ξ‖ ^ (2 * s) := by
      rw [← Real.rpow_two ‖ξ‖, ← Real.rpow_mul (norm_nonneg ξ)]
    rw [Real.one_rpow, he] at h
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one
      (Real.rpow_nonneg (norm_nonneg ξ) _), ENNReal.ofReal_one] at h'
    refine (mul_le_mul_left h' (U ξ)).trans_eq ?_
    simp only [C, W, mul_assoc, add_mul, one_mul]
  · have hU : Measurable U := (𝓕 G : 𝓢(Vel d, ℂ)).continuous.enorm.measurable.pow_const 2
    have hW : Measurable W := by unfold W; fun_prop
    have hsum : Measurable (fun ξ => U ξ + W ξ * U ξ) := hU.add (hW.mul hU)
    rw [lintegral_const_mul _ hsum, lintegral_add_left hU, hnorm,
      mul_assoc, add_mul, one_mul]
    exact mul_le_mul_right (add_le_add le_add_self hF) C

/-- AMSY (B.8) for nonnegative backgrounds near the Maxwellian. The estimate
has the velocity Sobolev order and weight of Proposition 2.4. -/
theorem exists_enorm_sq_ofSchwartz_le_collisionDifferenceEnergyWith_add
    {K : CollisionKernel 3} {s γ a c C : ℝ} {B : ℝ≥0}
    (h : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r > 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s)) :
    ∃ A δ : ℝ≥0∞, A ≠ ⊤ ∧ 0 < δ ∧ ∀ {F : Vel 3 → ℝ}, Measurable F →
      (∀ v, 0 ≤ F v) →
      Integrable (fun v => bracket v ^ max 2 (2 * s + γ) * |F v - stdMaxwellian 3 v|) →
      (∫⁻ v, ENNReal.ofReal (bracket v ^ max 2 (2 * s + γ) * |F v - stdMaxwellian 3 v|)) ≤ δ →
      ∀ g : 𝓢(Vel 3, ℝ),
        ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
            WeightedBesselPotentialSpace (Vel 3) ℂ s (γ / 2) 2)‖ₑ ^ 2 ≤
          A * (collisionDifferenceEnergyWith K F g +
            ∫⁻ v, ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) := by
  obtain ⟨A, δ, hA, hδ, hAble⟩ :=
    exists_collisionDifferenceEnergy_maxwell_molecules_le_perturbation
      h hs₀ hs hfwd hk hkin hγ hγ₂ ha hc hC hang
  let J := K.regularizedPower 0
  have hJ : HasAngularTailBound J s B := ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hJk (r : ℝ) : J.kin r = 1 := by simp [J, CollisionKernel.regularizedPower]
  have hlow := angular_lower_mul_sin K ha.2 hc.le (fun θ hθ => (hang θ hθ).1)
  obtain ⟨D, hD, hDle⟩ :=
    exists_enorm_sq_ofSchwartz_le_collisionDifferenceEnergy_add_sq
      hJ (by norm_num) hs₀ hs hfwd hJk ha.1 ha.2 (by positivity) hlow
  refine ⟨D * A, δ, by finiteness, hδ, fun hF hF₀ hFi hFδ g => ?_⟩
  let U := bracketSchwartz (γ / 2) g
  have hG : SchwartzMap.smulLeftCLM ℂ (bracketWeight (γ / 2))
      (g.postcompCLM Complex.ofRealCLM) = U.postcompCLM Complex.ofRealCLM := by
    ext v
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _)]
    change bracketWeight (γ / 2) v * (g v : ℂ) = (U v : ℂ)
    rw [bracketWeight_eq, bracketSchwartz_apply, Complex.ofReal_mul]
  have hU (v : Vel 3) : U v ^ 2 = bracket v ^ γ * g v ^ 2 := by
    rw [show U v = _ from bracketSchwartz_apply (γ / 2) g v, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (bracket_pos v).le, show γ / 2 * (↑(2 : ℕ) : ℝ) = γ by norm_num]
  have he : (fun v => bracket v ^ (γ / 2) * g v) = (U : Vel 3 → ℝ) :=
    (funext (bracketSchwartz_apply (γ / 2) g)).symm
  rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz, hG]
  have hTest := hDle U
  simp_rw [hU] at hTest
  have hEnergy := hAble hF hF₀ hFi hFδ g
  rw [he] at hEnergy
  rw [mul_assoc]
  exact hTest.trans (mul_le_mul_right hEnergy D)

/-- The weighted Sobolev estimate and scalar cancellation estimate on the same
nonnegative perturbative background, with finiteness of the difference energy. -/
theorem exists_weakCollision_add_sobolev_and_difference_le_weighted_sq
    {K : CollisionKernel 3} {s γ a c C : ℝ} {B : ℝ≥0}
    (h : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s)) :
    ∃ c₁ C₁ : ℝ, ∃ δ : ℝ≥0∞, 0 < c₁ ∧ 0 ≤ C₁ ∧ 0 < δ ∧
      ∀ {F : Vel 3 → ℝ}, Measurable F → (∀ v, 0 ≤ F v) →
      Integrable (fun v => bracket v ^ max 2 (2 * s + γ) * |F v - stdMaxwellian 3 v|) →
      (∫⁻ v, ENNReal.ofReal (bracket v ^ max 2 (2 * s + γ) * |F v - stdMaxwellian 3 v|)) ≤ δ →
      ∀ g : 𝓢(Vel 3, ℝ),
        (2 * weakCollision K F g g + c₁ *
          ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
            WeightedBesselPotentialSpace (Vel 3) ℂ s (γ / 2) 2)‖ ^ 2 ≤
          C₁ * ∫ v, bracket v ^ γ * g v ^ 2) ∧
        (2 * weakCollision K F g g + (collisionDifferenceEnergyWith K F g).toReal ≤
          C₁ * ∫ v, bracket v ^ γ * g v ^ 2) ∧
        collisionDifferenceEnergyWith K F g ≠ ⊤ := by
  have hd : 2 ≤ 3 := by norm_num
  have hγ₂ : γ ≤ 2 := hγ₁.trans (by norm_num)
  have hp (r : ℝ) (hr : 0 < r) := hkin r hr.le
  obtain ⟨A, δ', hA, hδ', hSob⟩ :=
    exists_enorm_sq_ofSchwartz_le_collisionDifferenceEnergyWith_add
      h hs₀ hs hfwd hk hp hγ hγ₂ ha hc hC hang
  obtain ⟨D, hD, hUpper⟩ := exists_collisionDifferenceEnergyWith_power_le
    h hd hs₀ hs hfwd hk hp hγ hγ₂ ha.1 ha.2 (by positivity)
      (angular_lower_mul_sin K ha.2 hc.le (fun θ hθ => (hang θ hθ).1))
  obtain ⟨M, hM, hCancel⟩ :=
    exists_enorm_twice_weakCollision_self_add_difference_le h hd hs hγ hk hkin hfwd
  let δ := min δ' 1
  have hδ : 0 < δ := lt_min hδ' zero_lt_one
  let b := max 2 (2 * s + γ)
  let μ := stdMaxwellian 3
  have hμ (v : Vel 3) : 0 ≤ μ v := (stdMaxwellian_pos v).le
  have hμint : Integrable (fun v => bracket v ^ b * μ v) := by
    let q := stdMaxwellianPowerRealSchwartz 3 1 one_pos
    have hq (v : Vel 3) : q v = μ v := by simp [q, μ]
    have he (v : Vel 3) : bracketSchwartz b q v = bracket v ^ b * μ v := by
      rw [bracketSchwartz_apply, hq]
    rw [← funext he]
    exact (bracketSchwartz b q).integrable
  let Mass := 1 + ∫⁻ v, ENNReal.ofReal (bracket v ^ b * μ v)
  have hMass : Mass ≠ ⊤ := by
    unfold Mass
    rw [← ofReal_integral_eq_lintegral_ofReal hμint
      (ae_of_all _ fun v => mul_nonneg (bracket_rpow_nonneg v _) (hμ v))]
    finiteness
  have hA' : A + 1 ≠ ⊤ := by finiteness
  have hpositive : 0 < (A + 1).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (le_add_self : 1 ≤ A + 1)).ne' hA'
  refine ⟨(A + 1).toReal⁻¹, (M * Mass).toReal + 1, δ, inv_pos.mpr hpositive,
    by positivity, hδ, ?_⟩
  intro F hF hF₀ hFi hsmall g
  let U := bracketSchwartz (γ / 2) g
  let J := K.regularizedPower 0
  let W (v : Vel 3) := bracket v ^ γ * g v ^ 2
  let R (x : (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1) :=
    F x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2
  let P : WeightedBesselPotentialSpace (Vel 3) ℂ s (γ / 2) 2 :=
    WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM)
  have hR₀ (x) : 0 ≤ R x := mul_nonneg (hF₀ _) (sq_nonneg _)
  have hpoint (v : Vel 3) : F v ≤ |F v - μ v| + μ v := by
    linarith [le_abs_self (F v - μ v)]
  have hFm {q : ℝ} (hq : q ≤ b) : Integrable (fun v => bracket v ^ q * |F v|) := by
    refine (hFi.add hμint).mono' (((continuous_bracket_rpow q).measurable.mul
      (continuous_abs.measurable.comp hF)).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
    simp only [Pi.add_apply, abs_of_nonneg (hF₀ v),
      Real.norm_of_nonneg (mul_nonneg (bracket_rpow_nonneg v _) (hF₀ v))]
    change bracket v ^ q * F v ≤ bracket v ^ b * |F v - μ v| + bracket v ^ b * μ v
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_right (bracket_rpow_mono hq) (hF₀ v)).trans
      (mul_le_mul_of_nonneg_left (hpoint v) (bracket_rpow_nonneg v _))
  have hFmom : Integrable (fun v => bracket v ^ b * F v) := by
    simpa only [abs_of_nonneg (hF₀ _)] using hFm (q := b) le_rfl
  have hγb : γ ≤ b := hγ₂.trans (le_max_left _ _)
  have hbound : (∫⁻ v, ENNReal.ofReal (bracket v ^ γ * |F v|)) ≤ Mass := by
    refine (lintegral_mono (g := fun v => ENNReal.ofReal
      (bracket v ^ b * |F v - μ v|) + ENNReal.ofReal (bracket v ^ b * μ v))
      (fun v => ?_)).trans ?_
    · dsimp only
      rw [← ENNReal.ofReal_add (mul_nonneg (bracket_rpow_nonneg v _) (abs_nonneg _))
        (mul_nonneg (bracket_rpow_nonneg v _) (hμ v)), ← mul_add, abs_of_nonneg (hF₀ v)]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right (bracket_rpow_mono hγb) (hF₀ v)).trans
          (mul_le_mul_of_nonneg_left (hpoint v) (bracket_rpow_nonneg v _)))
    · have hm : Measurable (fun v => ENNReal.ofReal (bracket v ^ b * |F v - μ v|)) :=
        ((continuous_bracket_rpow b).measurable.mul
          (continuous_abs.measurable.comp (hF.sub continuous_maxwellian.measurable))).ennreal_ofReal
      rw [lintegral_add_left hm]
      exact add_le_add (hsmall.trans (min_le_right _ _)) le_rfl
  have hUg (v : Vel 3) : U v ^ 2 = W v := by
    change U v ^ 2 = bracket v ^ γ * g v ^ 2
    rw [show U v = _ from bracketSchwartz_apply (γ / 2) g v, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (bracket_pos v).le, show γ / 2 * (↑(2 : ℕ) : ℝ) = γ by norm_num]
  have hWi : Integrable W := by simpa only [hUg] using integrable_sq_schwartz U
  have hW₀ (v : Vel 3) : 0 ≤ W v := mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _)
  have hJ : HasAngularTailBound J s B := ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hJk (r : ℝ) : J.kin r = 1 := by simp [J, CollisionKernel.regularizedPower]
  have hJt := collisionDifferenceEnergy_ne_top_of_kin_eq_one hJ hd hfwd hs hJk U
  have hE : (∫⁻ x, ENNReal.ofReal (R x) ∂K.collisionMeasure) ≠ ⊤ := by
    have hE := hUpper hF hF₀ hFmom g
    dsimp only at hE
    have he (v : Vel 3) : (bracket v ^ (γ / 2) * g v) ^ 2 = W v := by
      rw [← bracketSchwartz_apply (γ / 2) g]
      exact hUg v
    simp_rw [he] at hE
    rw [show (fun v => bracket v ^ (γ / 2) * g v) = (U : Vel 3 → ℝ) from
      (funext (bracketSchwartz_apply (γ / 2) g)).symm] at hE
    change (∫⁻ x, ENNReal.ofReal (R x) ∂K.collisionMeasure) ≤ _ at hE
    refine ne_top_of_le_ne_top ?_ hE
    rw [← ofReal_integral_eq_lintegral_ofReal hFmom (ae_of_all _ fun v =>
      mul_nonneg (bracket_rpow_nonneg v _) (hF₀ v)),
      ← ofReal_integral_eq_lintegral_ofReal hWi (ae_of_all _ hW₀)]
    finiteness
  have hR : Integrable R K.collisionMeasure := by
    refine ⟨?_, ?_⟩
    · unfold R
      exact ((hF.comp (measurable_snd.comp measurable_fst)).mul
        (((g.continuous.measurable.comp (by fun_prop)).sub
          (g.continuous.measurable.comp (measurable_fst.comp measurable_fst))).pow_const 2)
        ).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_norm]
      simpa only [Real.norm_of_nonneg (hR₀ _)] using hE.lt_top
  have hWform := ofReal_integral_eq_lintegral_ofReal hWi (ae_of_all _ hW₀)
  have hRform := ofReal_integral_eq_lintegral_ofReal hR (ae_of_all _ hR₀)
  have hSob' := hSob hF hF₀ hFi (hsmall.trans (min_le_left _ _)) g
  change ‖P‖ₑ ^ 2 ≤ A *
    ((∫⁻ x, ENNReal.ofReal (R x) ∂K.collisionMeasure) + ∫⁻ v, ENNReal.ofReal (W v)) at hSob'
  rw [← hRform, ← hWform] at hSob'
  have hRpos : 0 ≤ ∫ x, R x ∂K.collisionMeasure := integral_nonneg hR₀
  have hWpos : 0 ≤ ∫ v, W v := integral_nonneg hW₀
  have hSobReal := ENNReal.toReal_mono (by finiteness :
    (A + 1) * (ENNReal.ofReal (∫ x, R x ∂K.collisionMeasure) +
      ENNReal.ofReal (∫ v, W v)) ≠ ⊤) (hSob'.trans (mul_le_mul_left le_self_add _))
  simp only [ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hRpos, ENNReal.toReal_ofReal hWpos] at hSobReal
  have hcoercive := (inv_mul_le_iff₀ hpositive).mpr hSobReal
  let Dg := SchwartzMap.fderivCLM ℝ (Vel 3) ℝ g
  let D₂ := SchwartzMap.fderivCLM ℝ (Vel 3) (Vel 3 →L[ℝ] ℝ) Dg
  let L : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 D₂, apply_nonneg _ _⟩
  have hLip : LipschitzWith L (fderiv ℝ g) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) Dg.differentiable fun v => ?_
    change ‖D₂ v‖₊ ≤ L
    exact_mod_cast (SchwartzMap.norm_le_seminorm ℝ D₂ v)
  have hgi : Integrable (fun v => bracket v ^ b * |g v|) := by
    have hgi : Integrable (⇑(bracketSchwartz b g)) (volume : Measure (Vel 3)) :=
      (bracketSchwartz b g).integrable
    simpa only [Real.norm_eq_abs, bracketSchwartz_apply, abs_mul,
      abs_of_nonneg (bracket_rpow_nonneg _ _)] using hgi.norm
  have hmoment := integrable_remainderWeight_of_weighted_L1 h hd hs₀ hs hγ hγ₁ hk hkin
    hF g.continuous.measurable (hFm (q := b) le_rfl) hgi
  have hdiag := hCancel hF g.continuous.measurable g.differentiable
    (SchwartzMap.norm_le_seminorm ℝ g) (SchwartzMap.norm_le_seminorm ℝ Dg) hLip
      (hFm hγb) hWi hmoment hR
  have hC' := hdiag.trans (mul_le_mul_left (mul_le_mul_right hbound M) _)
  change ‖2 * weakCollision K F g g + ∫ x, R x ∂K.collisionMeasure‖ₑ ≤
    M * Mass * ∫⁻ v, ENNReal.ofReal (W v) at hC'
  rw [← hWform] at hC'
  have hCReal := ENNReal.toReal_mono
    (by finiteness : M * Mass * ENNReal.ofReal (∫ v, W v) ≠ ⊤) hC'
  simp only [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hWpos,
    Real.norm_eq_abs] at hCReal
  have hCanc : 2 * weakCollision K F g g + (∫ x, R x ∂K.collisionMeasure) ≤
      (M * Mass).toReal * ∫ v, W v :=
    (le_abs_self _).trans (by simpa only [ENNReal.toReal_mul] using hCReal)
  have hEq : (collisionDifferenceEnergyWith K F g).toReal = ∫ x, R x ∂K.collisionMeasure := by
    change (∫⁻ x, ENNReal.ofReal (R x) ∂K.collisionMeasure).toReal = _
    rw [← hRform, ENNReal.toReal_ofReal hRpos]
  refine ⟨?_, ?_, hE⟩
  · change 2 * weakCollision K F g g + (A + 1).toReal⁻¹ * ‖P‖ ^ 2 ≤
      ((M * Mass).toReal + 1) * ∫ v, W v
    rw [add_mul, one_mul]
    linarith
  · rw [hEq, add_mul, one_mul]
    linarith

/-- The perturbative case of AMSY Proposition 2.4 on Schwartz tests.
The background is nonnegative and close to the Maxwellian in the moment
of (B.6). The error term is the squared velocity norm of weight gamma over two. -/
theorem exists_weakCollision_add_sobolev_le_weighted_sq
    {K : CollisionKernel 3} {s γ a c C : ℝ} {B : ℝ≥0}
    (h : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s)) :
    ∃ c₁ C₁ : ℝ, ∃ δ : ℝ≥0∞, 0 < c₁ ∧ 0 ≤ C₁ ∧ 0 < δ ∧
      ∀ {F : Vel 3 → ℝ}, Measurable F → (∀ v, 0 ≤ F v) →
      Integrable (fun v => bracket v ^ max 2 (2 * s + γ) * |F v - stdMaxwellian 3 v|) →
      (∫⁻ v, ENNReal.ofReal (bracket v ^ max 2 (2 * s + γ) * |F v - stdMaxwellian 3 v|)) ≤ δ →
      ∀ g : 𝓢(Vel 3, ℝ),
        2 * weakCollision K F g g + c₁ *
          ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
            WeightedBesselPotentialSpace (Vel 3) ℂ s (γ / 2) 2)‖ ^ 2 ≤
          C₁ * ∫ v, bracket v ^ γ * g v ^ 2 := by
  obtain ⟨c₁, C₁, δ, hc₁, hC₁, hδ, hco⟩ :=
    exists_weakCollision_add_sobolev_and_difference_le_weighted_sq
      h hs₀ hs hfwd hk hkin hγ hγ₁ ha hc hC hang
  exact ⟨c₁, C₁, δ, hc₁, hC₁, hδ, fun hF hF₀ hFi hg g => (hco hF hF₀ hFi hg g).1⟩

end KineticTheory.Boltzmann.AMSY
