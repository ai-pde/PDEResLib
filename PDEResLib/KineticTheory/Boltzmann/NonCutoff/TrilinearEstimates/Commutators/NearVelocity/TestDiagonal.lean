import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.MainEstimates.SoftPotentials
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.AngularLimit
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.CollisionDifferenceEnergy
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCutoff
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestEnergy

/-! # The sharp soft-potential test-increment bound on the Schwartz core -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V₃" => Vel 3
local notation "S" => 𝓢(V₃, ℝ)
local notation "Z" => (V₃ × V₃) × sphere (0 : V₃) 1
local notation "σ₃" => sphereMeasure 3
local notation "cS" => SchwartzMap.postcompCLM (E := V₃) Complex.ofRealCLM
local notation "Hnorm(" s ", " h ")" =>
  ‖(BesselPotentialSpace.ofSchwartz (cS h) : PDEResLib.BesselPotentialSpace V₃ ℂ s 2)‖ₑ

/-- The weak form of a cutoff kernel on the diagonal, as an integral over collisions. -/
private theorem cutoff_weakCollision_eq_integral {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang) (f h : S)
    (hi : Integrable (fun x : Z ↦ f x.1.2 * h x.1.1 *
      (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)) K.collisionMeasure) :
    Cutoff.weakCollision K f h (cS h) =
      (↑(∫ x : Z, f x.1.2 * h x.1.1 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)
        ∂K.collisionMeasure) : ℂ) := by
  have hi' := (integrable_collisionMeasure_iff K hk hb).1 hi
  unfold Cutoff.weakCollision
  rw [integral_collisionMeasure K hk hb, integral_prod _ hi',
    integral_prod _ hi'.integral_prod_left]
  simp only [← integral_complex_ofReal, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  refine integral_congr_ae (ae_of_all _ fun v ↦
    integral_congr_ae (ae_of_all _ fun u ↦ integral_congr_ae (ae_of_all _ fun σ ↦ ?_)))
  simp only [Complex.real_smul, smul_eq_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  congr 1
  ring

/-- For a cutoff kernel the collision energy is bounded by the weak form and the cancellation term.
-/
private theorem cutoff_energy_le_weak_and_cancellation
    {J : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound J s C)
    (hfwd : IsForwardSupported J) (hs : s < 1) (hγ : -3 < γ) (hγ' : γ ≤ -1)
    (hkin : ∀ r ≥ 0, J.kin r = r ^ γ) (hk : Measurable J.kin)
    {ε : ℝ} (hε : 0 < ε) (f h : S) (hf : ∀ v, 0 ≤ f v) :
    collisionDifferenceEnergyWith (J.angularTruncation ε) f h ≤
      2 * ‖Cutoff.weakCollision (J.angularTruncation ε) f h (cS h)‖ₑ +
        ‖∫ x : V₃ × V₃, f x.2 *
          (h x.1 ^ 2 * cancellationKernel 3 (fun r t ↦ r ^ γ * J.ang t) ε ‖x.1 - x.2‖)
          ∂(volume.prod volume)‖ₑ := by
  let K := J.angularTruncation ε
  let p := SchwartzMap.smulLeftCLM ℝ (h : V₃ → ℝ) h
  have hp (v : V₃) : p v = h v ^ 2 := by
    simp [p, SchwartzMap.smulLeftCLM_apply h.hasTemperateGrowth, smul_eq_mul, pow_two]
  obtain ⟨hg, hl, hc⟩ := cutoff_gain_loss_power ht hfwd hs hγ hγ' hkin hk hε f p hf
    (fun v ↦ by rw [hp]; exact sq_nonneg (h v))
  simp only [hp] at hg hl hc
  let P (x : Z) := h (postVel x.1.1 x.1.2 x.2)
  let Q (x : Z) := h x.1.1
  let F (x : Z) := f x.1.2
  let T (x : Z) := F x * Q x * (P x - Q x)
  let E (x : Z) := F x * (P x - Q x) ^ 2
  let B (x : Z) := F x * P x ^ 2 - F x * Q x ^ 2
  have hiB : Integrable B K.collisionMeasure := hg.sub hl
  have hi₀ : Integrable (fun x : Z ↦ F x * Q x) K.collisionMeasure :=
    ht.integrable_incoming_schwartz_angularTruncation (by decide) (by simpa using hγ)
      hk zero_le_one (fun r hr ↦ by rw [hkin r hr, one_mul]) hε f h
  have hiT : Integrable T K.collisionMeasure := by
    refine hi₀.mul_bdd (g := fun x ↦ P x - Q x)
      (c := SchwartzMap.seminorm ℝ 0 0 h + SchwartzMap.seminorm ℝ 0 0 h)
      ?_ (ae_of_all _ fun x ↦ ?_)
    · have hPm := h.continuous.measurable.comp (by
        unfold postVel
        fun_prop : Measurable fun x : Z ↦ postVel x.1.1 x.1.2 x.2)
      exact (hPm.sub (h.continuous.measurable.comp
        (measurable_fst.comp measurable_fst))).aestronglyMeasurable
    · exact (norm_sub_le _ _).trans (add_le_add
        (SchwartzMap.norm_le_seminorm ℝ h _) (SchwartzMap.norm_le_seminorm ℝ h _))
  have he (x : Z) : E x = B x - 2 * T x := by dsimp [E, B, T]; ring
  have hiE : Integrable E K.collisionMeasure :=
    (hiB.sub (hiT.const_mul 2)).congr (ae_of_all _ fun x ↦ (he x).symm)
  have hQ := cutoff_weakCollision_eq_integral (K := K) hk
    (J.measurable_angularTruncation_ang ht.measurable_ang ε) f h hiT
  change (∫⁻ x, ENNReal.ofReal (E x) ∂K.collisionMeasure) ≤ _
  have hE₀ (x : Z) : 0 ≤ E x := mul_nonneg (hf _) (sq_nonneg _)
  have hE_eq : (∫⁻ x, ENNReal.ofReal (E x) ∂K.collisionMeasure) =
      ‖∫ x, E x ∂K.collisionMeasure‖ₑ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hiE (ae_of_all _ hE₀),
      ← ofReal_norm (∫ x, E x ∂K.collisionMeasure), Real.norm_of_nonneg (integral_nonneg hE₀)]
  rw [hE_eq]
  rw [show E = (B - fun x ↦ 2 * T x) from funext he]
  change ‖∫ x, B x - 2 * T x ∂K.collisionMeasure‖ₑ ≤ _
  rw [integral_sub hiB (hiT.const_mul 2)]
  change ‖(∫ x, B x ∂K.collisionMeasure) - (∫ x, 2 * T x ∂K.collisionMeasure)‖ₑ ≤ _
  rw [integral_const_mul]
  have hBInt : (∫ x, B x ∂K.collisionMeasure) = _ := hc
  rw [hBInt, hQ, ← ofReal_norm (↑(∫ x, T x ∂K.collisionMeasure) : ℂ),
    Complex.norm_real, ofReal_norm]
  refine eNorm_sub_le.trans_eq ?_
  rw [eNorm_mul, show ‖(2 : ℝ)‖ₑ = 2 by rw [← ofReal_norm]; norm_num, add_comm]

/-- The cancellation term is bounded by a convolution with a power of the relative speed. -/
private theorem enorm_cancellation_diagonal_le
    {J : CollisionKernel 3} {ε γ : ℝ} {D : ℝ≥0∞}
    (hD : ∀ r ≥ 0, ‖cancellationKernel 3 (fun u t ↦ u ^ γ * J.ang t) ε r‖ₑ ≤
      D * ENNReal.ofReal (r ^ γ)) (f h : S) :
    ‖∫ x : V₃ × V₃, f x.2 *
          (h x.1 ^ 2 * cancellationKernel 3 (fun r t ↦ r ^ γ * J.ang t) ε ‖x.1 - x.2‖)
          ∂(volume.prod volume)‖ₑ ≤
      D * (∫⁻ v : V₃, ‖h v‖ₑ ^ 2 * ∫⁻ u : V₃, ‖v - u‖ₑ ^ γ * ‖f u‖ₑ) := by
  let G (x : V₃ × V₃) := ‖h x.1‖ₑ ^ 2 * ‖x.1 - x.2‖ₑ ^ γ * ‖f x.2‖ₑ
  have hG : Measurable G :=
    (((h.continuous.measurable.comp measurable_fst).eNorm.pow_const 2).mul
      ((measurable_fst.sub measurable_snd).eNorm.pow_const γ)).mul
      (f.continuous.measurable.comp measurable_snd).eNorm
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono (g := fun x ↦ D * G x)
    fun x ↦ ?_).trans_eq ?_)
  · have hr : ENNReal.ofReal (‖x.1 - x.2‖ ^ γ) ≤ ‖x.1 - x.2‖ₑ ^ γ := by
      rcases (norm_nonneg (x.1 - x.2)).eq_or_lt with hz | hz
      · simp only [← ofReal_norm, ← hz]
        by_cases hγ : γ = 0
        · simp [hγ]
        · rw [Real.zero_rpow hγ, ENNReal.ofReal_zero]
          exact bot_le
      · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz]
    rw [eNorm_mul, eNorm_mul, eNorm_pow]
    exact (mul_le_mul_right (mul_le_mul_right
      ((hD _ (norm_nonneg _)).trans (mul_le_mul_right hr _)) _) _).trans_eq (by
      dsimp only [G]; ac_rfl)
  · rw [lintegral_const_mul _ hG, lintegral_prod _ hG.aemeasurable]
    congr 1
    refine lintegral_congr fun v ↦ ?_
    simp only [G, mul_assoc]
    rw [lintegral_const_mul _ (by fun_prop)]

/-- The cutoff weak forms on the diagonal converge as the cutoff is removed. -/
private theorem tendsto_power_cutoff_diagonal
    {J : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound J s C)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -3 < γ)
    (hkin : ∀ r ≥ 0, J.kin r = r ^ γ) (hk : Measurable J.kin) (f h : S) :
    Tendsto (fun ε ↦ Cutoff.weakCollision (J.angularTruncation ε) f h (cS h))
      (𝓝[>] 0) (𝓝 (weakCollision J f h (cS h))) := by
  let H := cS h
  let D := SchwartzMap.fderivCLM ℝ V₃ ℂ H
  let D₂ := SchwartzMap.fderivCLM ℝ V₃ (V₃ →L[ℝ] ℂ) D
  let L : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 D₂, apply_nonneg _ _⟩
  have hL : LipschitzWith L (fderiv ℝ H) := by
    refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) D.differentiable fun v ↦ ?_
    change ‖D₂ v‖₊ ≤ L
    exact_mod_cast SchwartzMap.norm_le_seminorm ℝ D₂ v
  apply Boltzmann.tendsto_weakCollision_angularTruncation
    (ht.hasFiniteMomentumTransfer (by decide) hs) hk f.continuous.measurable.aemeasurable
    h.continuous.measurable.aemeasurable H.differentiable
    (SchwartzMap.norm_le_seminorm ℝ H) (SchwartzMap.norm_le_seminorm ℝ D) hL
  refine (ht.integrable_schwartz_remainderWeight_rpow (by decide) hs₀ hs
    (by simpa using hγ) hk hkin f h).congr (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [remainderWeight_eq_kin_mul J]
  ring

/-- The cutoff energy increases as the cutoff angle decreases. -/
private theorem cutoff_energy_mono {J : CollisionKernel 3} {a b : ℝ} (hab : a ≤ b)
    (f h : V₃ → ℝ) :
    collisionDifferenceEnergyWith (J.angularTruncation b) f h ≤
      collisionDifferenceEnergyWith (J.angularTruncation a) f h := by
  unfold collisionDifferenceEnergyWith CollisionKernel.collisionMeasure
  refine lintegral_mono' (withDensity_mono (ae_of_all _ fun x ↦ ?_)) fun _ ↦ le_rfl
  unfold CollisionKernel.B CollisionKernel.angularTruncation angularTruncation
  dsimp only
  split_ifs with hb ha ha
  · exact le_rfl
  · exact False.elim (ha (hab.trans_lt hb))
  · simp only [mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  · exact le_rfl

/-- A uniform bound for the cancellation terms gives the energy bound without cutoff. -/
private theorem remove_cutoff_of_diagonal_bound
    {J : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound J s C)
    (hfwd : IsForwardSupported J) (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -3 < γ) (hγ' : γ ≤ -1)
    (hkin : ∀ r ≥ 0, J.kin r = r ^ γ) (hk : Measurable J.kin)
    (f h : S) (hf : ∀ v, 0 ≤ f v) {A : ℝ≥0∞}
    (hA : ∀ ε > 0, ‖∫ x : V₃ × V₃, f x.2 *
        (h x.1 ^ 2 * cancellationKernel 3 (fun r t ↦ r ^ γ * J.ang t) ε ‖x.1 - x.2‖)
        ∂(volume.prod volume)‖ₑ ≤ A) :
    collisionDifferenceEnergyWith J f h ≤ 2 * ‖weakCollision J f h (cS h)‖ₑ + A := by
  let Φ (p : (V₃ × V₃) × (V₃ × V₃)) :=
    ENNReal.ofReal (f p.1.2 * (h p.2.1 - h p.1.1) ^ 2)
  have hm : Measurable Φ :=
    ((f.continuous.measurable.comp (measurable_snd.comp measurable_fst)).mul
      (((h.continuous.measurable.comp (measurable_fst.comp measurable_snd)).sub
        (h.continuous.measurable.comp (measurable_fst.comp measurable_fst))).pow_const
        2)).ennreal_ofReal
  apply lintegral_collisionPair_le_of_angularTruncation_le J hk ht.measurable_ang hm
    (fun p ↦ by simp [Φ])
  intro η hη
  have hlim := ((ENNReal.continuous_const_mul (a := 2) (by finiteness)).continuousAt.tendsto.comp
    (tendsto_power_cutoff_diagonal ht hs₀ hs hγ hkin hk f h).eNorm).add_const A
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds] with ε hε hεη
  change collisionDifferenceEnergyWith (J.angularTruncation η) f h ≤ _
  exact (cutoff_energy_mono hεη.le f h).trans
    ((cutoff_energy_le_weak_and_cancellation ht hfwd hs hγ hγ' hkin hk hε f h hf).trans
      (add_le_add le_rfl (hA ε hε)))

/-- The diagonal weak form and the cancellation bound control test increments
of the pure comparison kernel. This is the soft-power step in AMUXY ARMA (2011),
Lemma 2.7, used in JFA (2012), Proposition 3.13. -/
theorem exists_collisionDifferenceEnergyWith_le_sobolev_of_nonneg
    {J : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound J s C)
    (hfwd : IsForwardSupported J) (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ)
    (hγ' : γ < -(3 / 2 : ℝ)) (hβ₀ : -(3 / 2 : ℝ) < γ + 2 * s) (hβ : γ + 2 * s < 0)
    (hkin : ∀ r ≥ 0, J.kin r = r ^ γ) (hk : Measurable J.kin) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (f h : S), (∀ v, 0 ≤ f v) →
      collisionDifferenceEnergyWith J f h ≤
        M * (eLpNorm f 1 volume + eLpNorm f 2 volume) * Hnorm(s, h) ^ 2 := by
  obtain ⟨ρ, hρ⟩ := CZLaplacianSchwartz.exists_isProfile
  obtain ⟨χ, hχ⟩ := Besov.Cutoff.exists_radial (V := V₃) hρ
  obtain ⟨B, hB, hbound⟩ := ht.exists_enorm_weakCollision_soft_unweighted_le hfwd
    hs₀ hs hγ hβ₀ hβ hkin hs₀.le (show s + s = 2 * s by ring) (by linarith) χ hχ hρ
  obtain ⟨D, hD, hcancel⟩ := exists_enorm_cancellationKernel_power_le ht hs hγ.le
    (show γ ≤ -1 by linarith)
  obtain ⟨A, hA, htest⟩ := exists_lintegral_relative_power_test_sq_le hγ hγ'
  refine ⟨2 * B + D * A, by finiteness, fun f h hf ↦ ?_⟩
  have hcomplex (g : S) (v : V₃) : (cS g v).im = 0 := by simp [SchwartzMap.postcompCLM_apply]
  have hlp (p : ℝ≥0∞) : eLpNorm (cS f) p volume = eLpNorm f p volume :=
    eLpNorm_congr_norm_ae (cS f).continuous.aestronglyMeasurable f.continuous.aestronglyMeasurable
      (ae_of_all _ fun v ↦ by simp [SchwartzMap.postcompCLM_apply])
  have hw := hbound (cS f) (cS h) (cS h) (hcomplex f) (hcomplex h) (hcomplex h)
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re,
    hlp, ← pow_two] at hw
  let t := -γ / 2 - 3 / 4
  have hHs : Hnorm(t, h) ≤ Hnorm(s, h) :=
    BesselPotentialSpace.enorm_le_enorm_of_le (by dsimp [t]; linarith)
      (BesselPotentialSpace.ofSchwartz (cS h)) (BesselPotentialSpace.ofSchwartz (cS h))
      (by simp)
  let P := eLpNorm f 1 volume + eLpNorm f 2 volume
  let T := Hnorm(s, h) ^ 2
  have hcancel₁ (ε : ℝ) (hε : 0 < ε) : ‖∫ x : V₃ × V₃, f x.2 *
        (h x.1 ^ 2 * cancellationKernel 3 (fun r t ↦ r ^ γ * J.ang t) ε ‖x.1 - x.2‖)
        ∂(volume.prod volume)‖ₑ ≤ D * A * P * T := by
    refine (enorm_cancellation_diagonal_le (hcancel ε hε.le) f h).trans ?_
    refine (mul_le_mul_right (htest f.continuous.measurable h) _).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul_right (le_add_left le_rfl) _) (pow_le_pow_left hHs _)
  refine (remove_cutoff_of_diagonal_bound ht hfwd hs₀.le hs hγ (by linarith)
    hkin hk f h hf hcancel₁).trans ?_
  calc
    _ ≤ 2 * (B * P * T) + D * A * P * T :=
      add_le_add (mul_le_mul_right hw _) le_rfl
    _ = _ := by ring

end KineticTheory.Boltzmann.AMUXY.JFA
