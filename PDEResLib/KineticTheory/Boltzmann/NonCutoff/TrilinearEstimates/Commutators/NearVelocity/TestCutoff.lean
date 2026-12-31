import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.SchwartzCutoffPairing
import PDEResLib.Toolkit.HarmonicAnalysis.Riesz.RieszPotentialFourierTransform
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCancellation

/-!
# Cutoff diagonal identity for the local test estimate

The gain and loss squares can be integrated separately at a positive
angular cutoff. Their difference is the cancellation pairing in AMUXY
ARMA 2011, Lemma 2.7.
-/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "Ω" => sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "ν" => Measure.prod (volume : Measure V) (sphereMeasure 3)
local notation "Y" => V × (V × Ω)
local notation "μ" => Measure.prod (volume : Measure V) ν
local notation "Z" => (V × V) × Ω
local notation "μ₀" => Measure.prod (Measure.prod (volume : Measure V) volume) (sphereMeasure 3)

/-- The collision coordinates with the partner velocity in the outer slot. -/
def collisionPartnerFirst : Z ≃ᵐ Y :=
  ((MeasurableEquiv.prodComm : V × V ≃ᵐ V × V).prodCongr (MeasurableEquiv.refl Ω)).trans
    MeasurableEquiv.prodAssoc

/-- Reordering the collision coordinates preserves the reference product measure. -/
theorem measurePreserving_collisionPartnerFirst : MeasurePreserving collisionPartnerFirst μ₀ μ :=
  (measurePreserving_prodAssoc volume volume (sphereMeasure 3)).comp
    ((Measure.measurePreserving_swap : MeasurePreserving Prod.swap
      ((volume : Measure V).prod volume) (volume.prod volume)).prod
      (MeasurePreserving.id (sphereMeasure 3)))

/-- The angular density is integrable away from grazing collisions. -/
private theorem integrable_angular_density {J : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (ht : HasAngularTailBound J s C) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun θ ↦ Real.sin θ * J.ang (Real.cos θ)) (Ioc ε (Real.pi / 2)) := by
  have hm := Real.continuous_sin.measurable.mul (ht.measurable_ang.comp
    Real.continuous_cos.measurable)
  refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  refine lt_of_le_of_lt (lintegral_mono_ae
    (g := fun θ ↦ ENNReal.ofReal (Real.sin θ * J.ang (Real.cos θ))) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (hε.trans hθ.1).le
        (by linarith [hθ.2, Real.pi_pos])) (J.ang_nonneg _))]
  · by_cases hεπ : ε ≤ Real.pi
    · refine ((lintegral_mono_set (Ioc_subset_Ioc_right
        (show Real.pi / 2 ≤ Real.pi by linarith [Real.pi_pos]))).trans_lt ?_)
      simpa only [Nat.reduceSub, pow_one] using
        (ht.lintegral_Ioc_le ε ⟨hε, hεπ⟩).trans_lt (by finiteness)
    · rw [Ioc_eq_empty (by linarith [Real.pi_pos]), Measure.restrict_empty, lintegral_zero_measure]
      exact ENNReal.zero_lt_top

/-- The truncated angular density of a forward-supported power-law kernel. -/
private theorem forward_power_angularTruncation_eq
    {J : CollisionKernel 3} (hfwd : IsForwardSupported J) (γ ε : ℝ) (v u : V) (σ : Ω) :
    angularTruncation (fun r t ↦ r ^ γ * (if t < 0 then 0 else J.ang t)) ε
        ‖v - u‖ (⟪v - u, (σ : V)⟫ / ‖v - u‖) =
      ‖v - u‖ ^ γ * (J.angularTruncation ε).ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) := by
  set t := ⟪v - u, (σ : V)⟫ / ‖v - u‖
  have he : (if t < 0 then 0 else J.ang t) = J.ang t := by
    by_cases ht : t < 0
    · have hlo : -1 ≤ t :=
        (abs_le.mp (abs_inner_div_norm_le_one (v - u) (norm_eq_of_mem_sphere σ))).1
      rw [ite_eq_left ht, hfwd.ang_eq_zero ⟨hlo, ht⟩]
    · exact ite_eq_right ht
  simp only [angularTruncation, CollisionKernel.angularTruncation, he]
  split_ifs <;> simp

/-- The gain and loss terms of a truncated kernel are integrable for a Schwartz function. -/
private theorem integrable_power_gain_loss_squares
    {J : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound J s C)
    (hfwd : IsForwardSupported J) (hγ : -3 < γ) (hγ' : γ ≤ -1)
    {ε : ℝ} (hε : 0 < ε) (p : S) (u : V) :
    let W (x : V × Ω) := ‖x.1 - u‖ ^ γ *
      (J.angularTruncation ε).ang (⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖)
    Integrable (fun x ↦ W x * p (postVel x.1 u x.2)) ν ∧
      Integrable (fun x ↦ W x * p x.1) ν := by
  intro W
  let b (t : ℝ) := if t < 0 then 0 else J.ang t
  let B (r t : ℝ) := r ^ γ * b t
  have hb : Measurable b :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      ht.measurable_ang
  have hB : Measurable (Function.uncurry B) :=
    (measurable_fst.pow_const γ).mul (hb.comp measurable_snd)
  have hBf (r t : ℝ) (h : t < 0) : B r t = 0 := by simp [B, b, h]
  have hW (x : V × Ω) :
      angularTruncation B ε ‖x.1 - u‖ (⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖) = W x :=
    forward_power_angularTruncation_eq hfwd γ ε x.1 u x.2
  simp_rw [← hW]
  rw [integrable_angularTruncation_mul_postVel_iff (by decide) hB hBf hε.le
    p.continuous.measurable, integrable_angularTruncation_mul_iff (by decide) hB hBf hε.le
    p.continuous.measurable]
  have hv : Integrable (fun v : V ↦ p v * ‖v - u‖ ^ γ) := by
    let q := p.compSubConstCLM ℝ (-u)
    have hq : Integrable (fun v ↦ ‖v‖ ^ γ • q v) := by
      have hd : (Module.finrank ℝ V : ℝ) = 3 := by simp [finrank_euclideanSpace]
      have hi := RieszPotentialFT.integrable_norm_rpow_neg_smul_schwartz (a := -γ)
        (show 0 ≤ -γ by linarith) (show -γ < (Module.finrank ℝ V : ℝ) by rw [hd]; linarith)
        (q.postcompCLM Complex.ofRealCLM)
      simpa only [neg_neg, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
        Complex.real_smul, RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.ofReal_re,
        smul_eq_mul] using hi.re
    apply (hq.comp_sub_right u).congr
    exact ae_of_all _ fun v ↦ by
      simp [q, SchwartzMap.compSubConstCLM_apply, smul_eq_mul, mul_comm]
  have hθ := integrable_angular_density ht hε
  let E := Ioc ε (Real.pi / 2)
  have hd (θ : ℝ) (hθ : θ ∈ E) : b (Real.cos θ) = J.ang (Real.cos θ) := by
    exact ite_eq_right (not_lt_of_ge (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hε, hθ.1, Real.pi_pos], hθ.2⟩))
  have hprod := hv.mul_prod hθ
  constructor
  · refine (hprod.norm.const_mul (2 : ℝ)).mono' ?_ ?_
    · exact ((p.continuous.measurable.comp measurable_fst).mul
        ((measurable_cancellationGain hB).comp
          ((measurable_fst.sub measurable_const).norm.prodMk measurable_snd))).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (s := E) measurableSet_Ioc)] with x hx
    have hc : 0 < Real.cos (x.2 / 2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hε, hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
    have hc' : Real.cos (x.2 / 2) ≤ 1 := Real.cos_le_one _
    have hlo : Real.sqrt 2 / 2 ≤ Real.cos (x.2 / 2) := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hε, hx.1])
        (by linarith [Real.pi_pos]) (by linarith [hx.2])
    have hpow : Real.cos (x.2 / 2) ^ (-(γ + 3)) ≤ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_ge (z := -(2 : ℝ)) hc hc'
        (show -(2 : ℝ) ≤ -(γ + 3) by linarith)).trans ?_
      rw [Real.rpow_neg hc.le, Real.rpow_two, inv_le_iff_one_le_mul₀ (sq_pos_of_pos hc)]
      have hh := pow_le_pow_left₀ (show 0 ≤ Real.sqrt 2 / 2 by positivity) hlo 2
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have he : cancellationGain 3 B ‖x.1 - u‖ x.2 =
        ‖x.1 - u‖ ^ γ * (Real.sin x.2 * J.ang (Real.cos x.2)) *
          Real.cos (x.2 / 2) ^ (-(γ + 3)) := by
      simp only [cancellationGain, Nat.reduceSub, pow_one, B, hd x.2 hx]
      rw [Real.div_rpow (norm_nonneg _) hc.le, Real.rpow_neg hc.le, Real.rpow_add hc, inv_pow]
      generalize Real.cos (x.2 / 2) = c at hc ⊢
      field_simp
      simp only [Real.rpow_ofNat]
      ring
    rw [he, norm_mul, norm_mul (_ * _) (Real.cos (x.2 / 2) ^ (-(γ + 3))),
      Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
    have hbase := mul_nonneg (norm_nonneg (p x.1))
      (norm_nonneg (‖x.1 - u‖ ^ γ * (Real.sin x.2 * J.ang (Real.cos x.2))))
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hpow hbase).trans_eq (by
      simp only [norm_mul]
      ring)
  · refine hprod.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (s := E) measurableSet_Ioc)] with x hx
    simp only [cancellationLoss, B, hd x.2 hx, Nat.reduceSub, pow_one]
    ring

/-- The pairing with the cancellation kernel is integrable for Schwartz functions. -/
private theorem integrable_cancellation_pairing_power
    {J : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound J s C)
    (hs : s < 1) (hγ : -3 < γ) (hγ' : γ ≤ -1) {ε : ℝ} (hε : 0 ≤ ε) (f p : S) :
    Integrable (fun x : V × V ↦ f x.2 *
      (p x.1 * cancellationKernel 3 (fun r t ↦ r ^ γ * J.ang t) ε ‖x.1 - x.2‖))
      (volume.prod volume) := by
  obtain ⟨D, hD, hbound⟩ := exists_enorm_cancellationKernel_power_le ht hs hγ.le hγ'
  have hB : Measurable (Function.uncurry (fun (r t : ℝ) ↦ r ^ γ * J.ang t)) :=
    (measurable_fst.pow_const γ).mul (ht.measurable_ang.comp measurable_snd)
  refine ((integrable_schwartz_mul_schwartz_relative_rpow f p (by
    simpa [finrank_euclideanSpace] using hγ)).norm.const_mul D.toReal).mono' ?_ ?_
  · refine ((f.continuous.measurable.comp measurable_snd).mul
      ((p.continuous.measurable.comp measurable_fst).mul ?_)).aestronglyMeasurable
    have hm : Measurable (cancellationKernel 3 (fun r t ↦ r ^ γ * J.ang t) ε) := by
      apply measurable_const.mul
      have hh : StronglyMeasurable
          (Function.uncurry (cancellationIntegrand 3 (fun r t ↦ r ^ γ * J.ang t))) :=
        (measurable_cancellationIntegrand hB).stronglyMeasurable
      have hh' : StronglyMeasurable (fun r ↦ ∫ θ in Ioc ε (Real.pi / 2),
          cancellationIntegrand 3 (fun r t ↦ r ^ γ * J.ang t) r θ) :=
        hh.integral_prod_right'
      exact hh'.measurable
    exact hm.comp (measurable_fst.sub measurable_snd).norm
  · filter_upwards with x
    have hd := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)
      (hbound ε hε ‖x.1 - x.2‖ (norm_nonneg _))
    let U := cancellationKernel 3 (fun r t ↦ r ^ γ * J.ang t) ε ‖x.1 - x.2‖
    change ‖U‖ₑ.toReal ≤ (D * ENNReal.ofReal (‖x.1 - x.2‖ ^ γ)).toReal at hd
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
      ← ofReal_norm U, ENNReal.toReal_ofReal (norm_nonneg U)] at hd
    change ‖f x.2 * (p x.1 * U)‖ ≤ D.toReal * ‖f x.2 * p x.1 * ‖x.1 - x.2‖ ^ γ‖
    simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      _ ≤ ‖f x.2‖ * (‖p x.1‖ * (D.toReal * ‖x.1 - x.2‖ ^ γ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

/-- Justify the velocity slices in the cutoff gain and loss integrals. -/
private theorem cutoffGainLoss_integrable_slices :
    ∀ {J : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0},
      HasAngularTailBound J s C →
        IsForwardSupported J →
          -3 < γ →
            γ ≤ -1 →
              ∀ {ε : ℝ},
                0 < ε →
                  ∀ (f p : 𝓢(V, ℝ)),
                    let K := J.angularTruncation ε;
                    let A := fun x ↦ K.B (x.2.1 - x.1) ↑x.2.2 * (f x.1 * p (postVel x.2.1 x.1
                      ↑x.2.2));
                    let B := fun x ↦ K.B (x.2.1 - x.1) ↑x.2.2 * (f x.1 * p x.2.1);
                    let E := fun x ↦ f x.2 * (p x.1 * cancellationKernel 3 (fun r t ↦ r ^ γ *
                      J.ang t) ε ‖x.1 - x.2‖);
                    (∀ r ≥ 0, K.kin r = r ^ γ) →
                      ∀ (u : V),
                        Integrable (fun x ↦ A (u, x)) (volume.prod (sphereMeasure 3)) ∧
                          Integrable (fun x ↦ B (u, x)) (volume.prod (sphereMeasure 3)) ∧
                            ∫ (x : V × ↑(sphere 0 1)), A (u, x) - B (u,
                              x) ∂volume.prod (sphereMeasure 3) =
                              ∫ (v : V), E (v, u) := by
  intro J s γ C ht hfwd hγ hγ' ε hε f p K A B E hK u
  obtain ⟨hg, hl⟩ := integrable_power_gain_loss_squares ht hfwd hγ hγ' hε p u
  have hpoint (x : V × Ω) : K.B (x.1 - u) x.2 =
      ‖x.1 - u‖ ^ γ * K.ang (⟪x.1 - u, (x.2 : V)⟫ / ‖x.1 - u‖) := by
    rw [CollisionKernel.B, hK _ (norm_nonneg _)]
  have he := integral_cutoff_productDifference_eq_cancellationKernel (by decide) hfwd
    ht.measurable_ang hε.le (fun r : ℝ ↦ r ^ γ) (measurable_id.pow_const _)
    u p.continuous.measurable hg hl
  dsimp only at he hg hl
  have hi_g : Integrable (fun x ↦ A (u, x)) ν :=
    (hg.const_mul (f u)).congr (ae_of_all _ fun x ↦ by dsimp [A]; rw [hpoint]; ring)
  have hi_l : Integrable (fun x ↦ B (u, x)) ν :=
    (hl.const_mul (f u)).congr (ae_of_all _ fun x ↦ by dsimp [B]; rw [hpoint]; ring)
  refine ⟨hi_g, hi_l, ?_⟩
  rw [show (∫ v, E (v, u)) = f u * ∫ v, p v *
      cancellationKernel 3 (fun r t ↦ r ^ γ * J.ang t) ε ‖v - u‖
    by simp only [E, integral_const_mul], ← he, ← integral_const_mul]
  rw [integral_prod (fun x : V × Ω ↦ A (u, x) - B (u, x)) (hi_g.sub hi_l)]
  simp_rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ integral_congr_ae (ae_of_all _ fun σ ↦ ?_))
  dsimp only [A, B]
  rw [hpoint (v, σ)]
  ring

/-- The cutoff gain square is integrable and its difference from the loss
square gives the pure-power cancellation pairing, as in ARMA 2011, Lemma 2.7. -/
theorem cutoff_gain_loss_power
    {J : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound J s C)
    (hfwd : IsForwardSupported J) (hs : s < 1) (hγ : -3 < γ) (hγ' : γ ≤ -1)
    (hkin : ∀ r ≥ 0, J.kin r = r ^ γ) (hk : Measurable J.kin)
    {ε : ℝ} (hε : 0 < ε) (f p : S) (hf : ∀ v, 0 ≤ f v) (hp : ∀ v, 0 ≤ p v) :
    let K := J.angularTruncation ε
    let G (x : Z) := f x.1.2 * p (postVel x.1.1 x.1.2 x.2)
    let L (x : Z) := f x.1.2 * p x.1.1
    Integrable G K.collisionMeasure ∧ Integrable L K.collisionMeasure ∧
      (∫ x, (G x - L x) ∂K.collisionMeasure) =
        ∫ x : V × V, f x.2 *
          (p x.1 * cancellationKernel 3 (fun r t ↦ r ^ γ * J.ang t) ε ‖x.1 - x.2‖)
          ∂(volume.prod volume) := by
  intro K G L
  let A (x : Y) := K.B (x.2.1 - x.1) x.2.2 * (f x.1 * p (postVel x.2.1 x.1 x.2.2))
  let B (x : Y) := K.B (x.2.1 - x.1) x.2.2 * (f x.1 * p x.2.1)
  let E (x : V × V) :=
    f x.2 * (p x.1 * cancellationKernel 3 (fun r t ↦ r ^ γ * J.ang t) ε ‖x.1 - x.2‖)
  have hiE : Integrable E (volume.prod volume) :=
    integrable_cancellation_pairing_power ht hs hγ hγ' hε.le f p
  have hb : Measurable K.ang := J.measurable_angularTruncation_ang ht.measurable_ang ε
  have hK : ∀ r ≥ 0, K.kin r = r ^ γ := hkin
  have hL : Integrable L K.collisionMeasure :=
    ht.integrable_incoming_schwartz_angularTruncation (by decide) (by simpa using hγ)
      hk zero_le_one (fun r hr ↦ by rw [hkin r hr, one_mul]) hε f p
  have hiB : Integrable B μ := (measurePreserving_collisionPartnerFirst.integrable_comp_emb
    collisionPartnerFirst.measurableEmbedding).1 ((integrable_collisionMeasure_iff K hk hb).1 hL)
  have hslices (u : V) :
      Integrable (fun x : V × Ω ↦ A (u, x)) ν ∧ Integrable (fun x : V × Ω ↦ B (u, x)) ν ∧
        (∫ x : V × Ω, (A (u, x) - B (u, x)) ∂ν) = ∫ v, E (v, u) := by
    exact @cutoffGainLoss_integrable_slices J s γ C ht hfwd hγ hγ' ε hε f p hK u
  have hAm : Measurable A :=
    (K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).mul (by fun_prop)
  have hA₀ (x : Y) : 0 ≤ A x := mul_nonneg (K.B_nonneg _ _) (mul_nonneg (hf _) (hp _))
  have hiA : Integrable A μ := by
    rw [integrable_prod_iff hAm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun u ↦ (hslices u).1, ?_⟩
    have h0 := (hiE.swap.integral_prod_left).add hiB.integral_prod_left
    refine h0.congr (ae_of_all _ fun u ↦ ?_)
    obtain ⟨hg, hl, he⟩ := hslices u
    rw [integral_sub hg hl] at he
    change (∫ v, E (v, u)) + (∫ x : V × Ω, B (u, x) ∂ν) =
      ∫ x : V × Ω, ‖A (u, x)‖ ∂ν
    rw [← he, sub_add_cancel]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (hA₀ (u, x))).symm)
  have hG : Integrable G K.collisionMeasure := (integrable_collisionMeasure_iff K hk hb).2
    ((measurePreserving_collisionPartnerFirst.integrable_comp_emb
      collisionPartnerFirst.measurableEmbedding).2 hiA)
  refine ⟨hG, hL, ?_⟩
  rw [integral_collisionMeasure K hk hb]
  have hAB : (fun x : Z ↦ K.B (x.1.1 - x.1.2) x.2 • (G x - L x)) =
      (fun x ↦ A x - B x) ∘ collisionPartnerFirst := by
    funext x
    rcases x with ⟨⟨v,u⟩,σ⟩
    change _ = A (u,v,σ) - B (u,v,σ)
    dsimp [A, B, G, L]
    ring
  rw [hAB]
  change (∫ x : Z, A (collisionPartnerFirst x) - B (collisionPartnerFirst x) ∂μ₀) =
    ∫ x, E x ∂(volume.prod volume)
  rw [measurePreserving_collisionPartnerFirst.integral_comp' (fun x ↦ A x - B x)]
  change (∫ x, (A - B) x ∂μ) = _
  rw [integral_prod (A - B) (hiA.sub hiB)]
  exact (integral_congr_ae (ae_of_all _ fun u ↦ (hslices u).2.2)).trans
    (integral_prod_symm E hiE).symm

end KineticTheory.Boltzmann.AMUXY.JFA
