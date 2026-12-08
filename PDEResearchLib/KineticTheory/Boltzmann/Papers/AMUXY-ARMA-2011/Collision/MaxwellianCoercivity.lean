import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.DifferenceEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.WeightCommutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.GaussianCancellation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.DiagonalCancellation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.AngularLimit
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.SchwartzProjection
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SobolevUpper
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Decompositions.SchwartzVelocityDecomposition

/-! # Coercivity of the Maxwellian-background collision form (Proposition 2.10) -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "P" => V × V
local notation "Z" => P × sphere (0 : V) 1
local notation "M" => stdMaxwellian 3
local notation "S" => 𝓢(V, ℝ)

private theorem cutoffWeakCollision_diagonal_eq {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (F h : V → ℝ)
    (hi : Integrable (fun x : Z => F x.1.2 * h x.1.1 *
      (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)) J.collisionMeasure) :
    Cutoff.weakCollision J F h h =
      ∫ x : Z, F x.1.2 * h x.1.1 *
        (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ∂J.collisionMeasure := by
  have hp := (integrable_collisionMeasure_iff J hk hb).mp hi
  unfold Cutoff.weakCollision
  rw [integral_collisionMeasure J hk hb, integral_prod _ hp,
    integral_prod _ hp.integral_prod_left]
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun u =>
    integral_congr_ae (ae_of_all _ fun σ => ?_)))
  simp only [smul_eq_mul]
  ring

/-- Algebraic decomposition of the diagonal weak collision at a finite cutoff.
The background may have either sign. -/
theorem cutoffWeakCollision_diagonal_split {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) {F h : V → ℝ}
    (hF : Measurable F) (hh : Measurable h) :
    let G (x : Z) := F x.1.2 * h (postVel x.1.1 x.1.2 x.2) ^ 2
    let L (x : Z) := F x.1.2 * h x.1.1 ^ 2
    Integrable G J.collisionMeasure → Integrable L J.collisionMeasure →
      2 * Cutoff.weakCollision J F h h =
        (∫ x, G x - L x ∂J.collisionMeasure) -
          ∫ x : Z, F x.1.2 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2
            ∂J.collisionMeasure := by
  intro G L hG hL
  let v' (x : Z) := postVel x.1.1 x.1.2 x.2
  let D (x : Z) := F x.1.2 * (h (v' x) - h x.1.1) ^ 2
  let T (x : Z) := F x.1.2 * h x.1.1 * (h (v' x) - h x.1.1)
  have hv' : Measurable v' := by dsimp only [v']; fun_prop
  have hdif := (hh.comp hv').sub (hh.comp measurable_fst.fst)
  have hiD : Integrable D J.collisionMeasure := by
    refine ((hG.norm.add hL.norm).const_mul 2).mono'
      ((hF.comp measurable_fst.snd).mul (hdif.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [D, G, L, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    rw [← mul_add, mul_comm (2 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (h (v' x) + h x.1.1)]) (norm_nonneg _)
  have hpoint (x : Z) : T x = (G x - L x - D x) / 2 := by
    dsimp only [T, G, L, D, v']
    ring
  have hiT : Integrable T J.collisionMeasure :=
    ((hG.sub hL).sub hiD).div_const 2 |>.congr (ae_of_all _ fun x => (hpoint x).symm)
  rw [cutoffWeakCollision_diagonal_eq hk hb F h hiT]
  change 2 * (∫ x, T x ∂J.collisionMeasure) = _
  simp_rw [hpoint]
  change 2 * (∫ x, (G x - L x - D x) / 2 ∂J.collisionMeasure) =
    (∫ x, G x - L x ∂J.collisionMeasure) - ∫ x, D x ∂J.collisionMeasure
  rw [integral_div]
  have hsub := integral_sub (hG.sub hL) hiD
  simp only [Pi.sub_apply] at hsub
  rw [hsub]
  ring

/-- The signed diagonal split for a Schwartz background with a Gaussian envelope. -/
theorem cutoffWeakCollision_schwartz_diagonal_split
    {K : CollisionKernel 3} {s γ ε ρ A : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hε : 0 < ε) (hρ : 0 < ρ) (F h : S)
    (hEnvelope : ∀ v, ‖F v‖ ≤ A * Real.exp (-(ρ * ‖v‖ ^ 2))) :
    let J := K.angularTruncation ε
    2 * Cutoff.weakCollision J F h h =
      (∫ v, h v ^ 2 * ∫ u, F u *
        cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖) -
      ∫ x : Z, F x.1.2 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2
        ∂J.collisionMeasure := by
  intro J
  obtain ⟨hG, hL⟩ := integrable_cutoff_diagonal_of_gaussian_bound hK hk hε hρ
    F.continuous.measurable h.continuous.measurable
    (weightedVelocityEnergy_ne_top_ofSchwartz γ h) hEnvelope
  have he := cutoffWeakCollision_diagonal_split (J := J) hk
    (K.measurable_angularTruncation_ang hK.measurable_angular ε)
    F.continuous.measurable h.continuous.measurable hG hL
  dsimp only at he
  simp only [← mul_sub] at he
  rw [he, cutoff_schwartz_squareDifference_eq_cancellation_convolution hK hk hkin hε hρ
    F h hEnvelope]

/-- The signed diagonal pairing for the Maxwellian-weighted background
in Proposition 2.13 splits into the kernel convolution of Lemma 2.11
and the signed test difference energy. -/
theorem cutoffWeakCollision_gaussian_diagonal_split
    {K : CollisionKernel 3} {s γ ε : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hε : 0 < ε) (f h : S) :
    let J := K.angularTruncation ε
    let F (v : V) := Real.sqrt (M v) * f v
    2 * Cutoff.weakCollision J F h h =
      (∫ v, h v ^ 2 * ∫ u, F u *
        cancellationKernel 3 (fun r t => r ^ γ * K.ang t) ε ‖v - u‖) -
      ∫ x : Z, F x.1.2 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2
        ∂J.collisionMeasure := by
  intro J F
  have hF : Measurable F := continuous_maxwellian.sqrt.measurable.mul f.continuous.measurable
  let c : ℝ := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (1 / 2 : ℝ)
  have hq (v : V) : Real.sqrt (M v) = c * Real.exp (-(1 / 4 * ‖v‖ ^ 2)) := by
    rw [Real.sqrt_eq_rpow, stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _),
      ← Real.exp_mul]
    simp only [c, Nat.cast_ofNat]
    congr 2
    ring
  let A := SchwartzMap.seminorm ℝ 0 0 f
  have hEnvelope (v : V) : ‖F v‖ ≤ (A * c) * Real.exp (-(1 / 4 * ‖v‖ ^ 2)) := by
    dsimp only [F]
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hq]
    calc
      _ ≤ (c * Real.exp (-(1 / 4 * ‖v‖ ^ 2))) * A :=
        mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f v) (by
          dsimp only [c]
          positivity)
      _ = _ := by ring
  obtain ⟨hG, hL⟩ := integrable_cutoff_diagonal_of_gaussian_bound hK hk hε
    (by norm_num : 0 < (1 / 4 : ℝ)) hF h.continuous.measurable
    (weightedVelocityEnergy_ne_top_ofSchwartz γ h) hEnvelope
  have he := cutoffWeakCollision_diagonal_split (J := J) hk
    (K.measurable_angularTruncation_ang hK.measurable_angular ε)
    hF h.continuous.measurable hG hL
  dsimp only at he
  simp only [← mul_sub] at he
  rw [he]
  congr 1
  exact cutoff_gaussian_squareDifference_eq_cancellation_convolution hK hk hkin hε f h

private theorem gaussianCutoff_collision_difference_identity
    {K : CollisionKernel 3} {s γ ε : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hε : 0 < ε) {h : V → ℝ} (hh : Measurable h)
    (hW : weightedVelocityEnergy γ h ≠ ⊤)
    (hD : collisionDifferenceEnergy K h ≠ ⊤) :
    let J := K.angularTruncation ε
    2 * Cutoff.weakCollision J M h h =
      (∫ x : Z, (M (postVel x.1.1 x.1.2 x.2) - M x.1.1) * h x.1.2 ^ 2
        ∂J.collisionMeasure) - (collisionDifferenceEnergy J h).toReal := by
  intro J
  let X (x : Z) := M x.1.2 * h x.1.1 ^ 2
  let Y (x : Z) := M (postVelStar x.1.1 x.1.2 x.2) * h x.1.1 ^ 2
  let D (x : Z) := M x.1.2 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2
  let T (x : Z) := M x.1.2 * h x.1.1 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)
  let R (x : Z) := (M (postVel x.1.1 x.1.2 x.2) - M x.1.1) * h x.1.2 ^ 2
  let e : Z ≃ᵐ Z := exchangeParticleLabels
  have hJb : Measurable J.ang := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hJk : Measurable J.kin := hk
  have he : MeasurePreserving e J.collisionMeasure J.collisionMeasure := by
    apply measurePreserving_exchangeParticleLabels_withDensity
    · exact (J.measurable_B_comp hJk hJb (by fun_prop) (by fun_prop)).ennreal_ofReal
    · rintro ⟨⟨v, u⟩, σ⟩
      change ENNReal.ofReal (J.B (u - v) (-(σ : V))) = ENNReal.ofReal (J.B (v - u) σ)
      rw [show u - v = -(v - u) by abel]
      simp only [CollisionKernel.B, norm_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hiX' : Integrable (fun x : Z => M x.1.1 * h x.1.2 ^ 2) J.collisionMeasure := by
    simpa only [AffineMap.lineMap_apply_zero] using
      hK.integrable_cutoff_gaussian_partner_sq hk hε hh hW 0 (by simp)
  have hiX : Integrable X J.collisionMeasure := by
    change Integrable ((fun x : Z => M x.1.1 * h x.1.2 ^ 2) ∘ e) J.collisionMeasure
    exact he.integrable_comp_of_integrable hiX'
  have hDm : Measurable D := by
    dsimp only [D]
    exact (continuous_maxwellian.measurable.comp measurable_fst.snd).mul
      (((hh.comp (by fun_prop : Measurable (fun x : Z => postVel x.1.1 x.1.2 x.2))).sub
        (hh.comp measurable_fst.fst)).pow_const 2)
  have hD₀ (x : Z) : 0 ≤ D x := mul_nonneg (stdMaxwellian_pos _).le (sq_nonneg _)
  have hDJ : collisionDifferenceEnergy J h ≠ ⊤ := by
    rw [← collisionDifferenceEnergyWith_stdMaxwellian] at hD ⊢
    exact ne_top_of_le_ne_top hD (lintegral_mono' (collisionMeasure_angularTruncation_le K ε)
      (fun _ => le_rfl))
  have hiD : Integrable D J.collisionMeasure := by
    refine ⟨hDm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hD₀)).2 ?_⟩
    simpa only [← collisionDifferenceEnergyWith_stdMaxwellian, collisionDifferenceEnergyWith]
      using hDJ.lt_top
  have hTm : Measurable T := by
    dsimp only [T]
    exact ((continuous_maxwellian.measurable.comp measurable_fst.snd).mul
      (hh.comp measurable_fst.fst)).mul
      ((hh.comp (by fun_prop : Measurable (fun x : Z => postVel x.1.1 x.1.2 x.2))).sub
        (hh.comp measurable_fst.fst))
  have hiT : Integrable T J.collisionMeasure := by
    refine (hiX.add hiD).mono' hTm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, T, X, D]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (stdMaxwellian_pos _).le,
      Real.norm_eq_abs, Real.norm_eq_abs, ← mul_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (stdMaxwellian_pos _).le
    nlinarith [sq_nonneg (|h x.1.1| - |h (postVel x.1.1 x.1.2 x.2) - h x.1.1|),
      sq_abs (h x.1.1), sq_abs (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)]
  have hiY' : Integrable (fun x : Z => M (postVel x.1.1 x.1.2 x.2) * h x.1.2 ^ 2)
      J.collisionMeasure := by
    simpa only [AffineMap.lineMap_apply_one] using
      hK.integrable_cutoff_gaussian_partner_sq hk hε hh hW 1 (by simp)
  have hiY : Integrable Y J.collisionMeasure := by
    have heq (x : Z) : (e x).1.2 = x.1.1 ∧
        postVel (e x).1.1 (e x).1.2 (e x).2 = postVelStar x.1.1 x.1.2 x.2 := by
      exact ⟨rfl, congrArg (fun p : P × P => p.2.1) (collisionPair_exchangeParticleLabels x)⟩
    refine (he.integrable_comp_of_integrable hiY').congr (ae_of_all _ fun x => ?_)
    change M (postVel (e x).1.1 (e x).1.2 (e x).2) * h (e x).1.2 ^ 2 = Y x
    rw [(heq x).2, (heq x).1]
  let G (p : P × P) := M p.1.2 * h p.2.1 ^ 2
  have hG : Measurable G :=
    (continuous_maxwellian.measurable.comp measurable_fst.snd).mul
      ((hh.comp measurable_snd.fst).pow_const 2)
  have hGY : (∫ x, G (collisionPair x) ∂J.collisionMeasure) = ∫ x, Y x ∂J.collisionMeasure := by
    calc
      _ = ∫ p, G p ∂J.collisionMeasure.map collisionPair :=
        (integral_map continuous_collisionPair.measurable.aemeasurable
          hG.aestronglyMeasurable).symm
      _ = ∫ p, G p ∂J.collisionMeasure.map (Prod.swap ∘ collisionPair) := by
        rw [map_collisionPair_eq J hJk hJb]
      _ = _ := integral_map (continuous_swap.comp continuous_collisionPair).measurable.aemeasurable
        hG.aestronglyMeasurable
  have hRXY : (∫ x, R x ∂J.collisionMeasure) = ∫ x, Y x - X x ∂J.collisionMeasure := by
    rw [← he.integral_comp e.measurableEmbedding R]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (M (collisionPair (e x)).2.1 - M (collisionPair (e x)).1.1) *
      h (collisionPair (e x)).1.2 ^ 2 = _
    rw [collisionPair_exchangeParticleLabels]
    dsimp only [X, Y, collisionPair, Prod.swap]
    ring
  have hDreal : (collisionDifferenceEnergy J h).toReal = ∫ x, D x ∂J.collisionMeasure := by
    rw [← collisionDifferenceEnergyWith_stdMaxwellian]
    change (∫⁻ x, ENNReal.ofReal (D x) ∂J.collisionMeasure).toReal = _
    rw [← ofReal_integral_eq_lintegral_ofReal hiD (ae_of_all _ hD₀),
      ENNReal.toReal_ofReal (integral_nonneg hD₀)]
  have hWork : (∫ x, G (collisionPair x) ∂J.collisionMeasure) =
      (∫ x, X x ∂J.collisionMeasure) + 2 * (∫ x, T x ∂J.collisionMeasure) +
        ∫ x, D x ∂J.collisionMeasure := by
    calc
      _ = ∫ x, (X x + 2 * T x) + D x ∂J.collisionMeasure := by
        apply integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only [G, D, T, X, collisionPair]
        ring
      _ = (∫ x, X x + 2 * T x ∂J.collisionMeasure) + ∫ x, D x ∂J.collisionMeasure := by
        simpa only [Pi.add_apply] using integral_add (hiX.add (hiT.const_mul 2)) hiD
      _ = _ := by
        have eX : (∫ x, X x + 2 * T x ∂J.collisionMeasure) =
            (∫ x, X x ∂J.collisionMeasure) + ∫ x, 2 * T x ∂J.collisionMeasure :=
          integral_add hiX (hiT.const_mul 2)
        rw [eX, integral_const_mul]
  have hQR := cutoffWeakCollision_diagonal_eq hJk hJb M h hiT
  rw [hQR, hDreal, hRXY, integral_sub hiY hiX]
  linarith only [hWork, hGY]


/-- Changing the kinetic factor on nonpositive arguments preserves the cutoff form. -/
theorem cutoffWeakCollision_congr_kin_of_pos {J K : CollisionKernel 3}
    (hk : ∀ r > 0, J.kin r = K.kin r) (hb : J.ang = K.ang) (F g h : V → ℝ) :
    Cutoff.weakCollision J F g h = Cutoff.weakCollision K F g h := by
  unfold Cutoff.weakCollision
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun u => ?_))
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  by_cases hv : v = u
  · subst u
    have hpost : postVel v v σ = v := by
      simp only [postVel, sub_self, norm_zero, zero_smul, add_zero, ← two_smul ℝ]
      module
    simp [hpost]
  · unfold CollisionKernel.B
    rw [hk _ (norm_pos_iff.mpr (sub_ne_zero.mpr hv)), hb]

private theorem tendsto_cutoffWeakCollision_maxwellian {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (h : S) :
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) M h h) (𝓝[>] 0)
      (𝓝 (weakCollision K M h h)) := by
  let D := SchwartzMap.fderivCLM ℝ V ℝ h
  let D₂ := SchwartzMap.fderivCLM ℝ V (V →L[ℝ] ℝ) D
  let L : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 D₂, apply_nonneg _ _⟩
  have hL : LipschitzWith L (fderiv ℝ h) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) D.differentiable fun v => ?_
    change ‖D₂ v‖₊ ≤ L
    exact_mod_cast SchwartzMap.norm_le_seminorm ℝ D₂ v
  let F := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have he : (F : V → ℝ) = M := funext fun v => by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  apply Boltzmann.tendsto_weakCollision_angularTruncation
    (hC.hasFiniteMomentumTransfer (by decide) hK.s_lt_one) hk
    continuous_maxwellian.measurable.aemeasurable h.continuous.measurable.aemeasurable
    h.differentiable (SchwartzMap.norm_le_seminorm ℝ h)
    (SchwartzMap.norm_le_seminorm ℝ D) hL
  refine (hC.integrable_schwartz_remainderWeight_rpow (by decide) hK.s_pos.le hK.s_lt_one
    (by simpa only [Nat.cast_ofNat] using hK.neg_three_lt_gamma) hk hkin F h).congr
      (ae_of_all _ fun p => ?_)
  dsimp only
  rw [he, remainderWeight_eq_kin_mul K]
  simp only [stdMaxwellian]
  ring

/-- Angular truncation recovers a finite collision difference energy with a
measurable nonnegative background. -/
theorem tendsto_collisionDifferenceEnergyWith_toReal {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) {F h : V → ℝ}
    (hF : Measurable F) (hF₀ : ∀ v, 0 ≤ F v) (hh : Measurable h)
    (hE : collisionDifferenceEnergyWith J F h ≠ ⊤) :
    Tendsto (fun ε => (collisionDifferenceEnergyWith (J.angularTruncation ε) F h).toReal)
      (𝓝[>] 0) (𝓝 (collisionDifferenceEnergyWith J F h).toReal) := by
  let D (p : P × P) := F p.1.2 * (h p.2.1 - h p.1.1) ^ 2
  have hm : Measurable D :=
    (hF.comp measurable_fst.snd).mul
      (((hh.comp measurable_snd.fst).sub (hh.comp measurable_fst.fst)).pow_const 2)
  have hn (p : P × P) : 0 ≤ D p := mul_nonneg (hF₀ _) (sq_nonneg _)
  have hEq (K : CollisionKernel 3) : collisionDifferenceEnergyWith K F h =
      ∫⁻ x : Z, ENNReal.ofReal (D (collisionPair x)) ∂K.collisionMeasure := rfl
  have hi : Integrable (fun x : Z => D (collisionPair x)) J.collisionMeasure :=
    ⟨(hm.comp continuous_collisionPair.measurable).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => hn (collisionPair x))).2
        ((hEq J) ▸ hE.lt_top)⟩
  have hr (K : CollisionKernel 3) (hK : K.collisionMeasure ≤ J.collisionMeasure) :
      (collisionDifferenceEnergyWith K F h).toReal =
        ∫ x : Z, D (collisionPair x) ∂K.collisionMeasure := by
    rw [hEq, ← ofReal_integral_eq_lintegral_ofReal (hi.mono_measure hK)
      (ae_of_all _ fun x => hn (collisionPair x)),
      ENNReal.toReal_ofReal (integral_nonneg fun x => hn (collisionPair x))]
  simp_rw [hr (J.angularTruncation _) (collisionMeasure_angularTruncation_le J _), hr J le_rfl]
  exact tendsto_integral_collisionPair_angularTruncation J hk hb
    (fun p => by simp [D]) hi

private theorem tendsto_collisionDifferenceEnergy_toReal {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) {h : V → ℝ} (hh : Measurable h)
    (hE : collisionDifferenceEnergy J h ≠ ⊤) :
    Tendsto (fun ε => (collisionDifferenceEnergy (J.angularTruncation ε) h).toReal)
      (𝓝[>] 0) (𝓝 (collisionDifferenceEnergy J h).toReal) := by
  have hE' : collisionDifferenceEnergyWith J M h ≠ ⊤ := by
    rwa [collisionDifferenceEnergyWith_stdMaxwellian]
  simpa only [collisionDifferenceEnergyWith_stdMaxwellian] using
    tendsto_collisionDifferenceEnergyWith_toReal (F := M) hk hb continuous_maxwellian.measurable
      (fun v => (stdMaxwellian_pos v).le) hh hE'

/-- Proposition 2.10 on the Schwartz core. The quadratic pairing is the limit
of the usual angular-cutoff forms, and the coefficient of the non-isotropic energy is `1/2`. -/
theorem exists_maxwellian_collision_coercivity {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : S, ∃ q : ℝ,
      Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) M h h) (𝓝[>] 0) (𝓝 q) ∧
      (1 / 2 : ℝ) * (nonIsotropicEnergy K h).toReal -
        C * (weightedVelocityEnergy (γ + 2 * s) h).toReal ≤ -q := by
  let J : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ,
             kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hk : Measurable J.kin := continuous_abs.measurable.pow_const _
  have hkin (r : ℝ) (hr : 0 ≤ r) : J.kin r = r ^ γ := by simp only [J, abs_of_nonneg hr]
  have hJ : IsPowerLawNonCutoff J s γ := {hK with kinetic_power := fun r hr => hkin r hr.le}
  have hmeasure : K.collisionMeasure = J.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos
      (fun r hr => (hK.kinetic_power r hr).trans (hkin r hr.le).symm) rfl
  obtain ⟨A, hA, hcan⟩ := hJ.exists_cutoff_diagonal_cancellation_bound hk hkin
  obtain ⟨B, hB⟩ := hJ.exists_angular_tail_bound
  obtain ⟨D, hD, hMax⟩ := hB.exists_lintegral_maxwellianDifferenceEnergy_le
    hJ.forward_supported (by decide) hJ.s_pos.le hJ.s_lt_one
    (by push_cast; linarith [hJ.neg_three_lt_gamma, hJ.s_pos]) hkin
  obtain ⟨E, hE, hcore⟩ := hJ.exists_schwartz_energy_le_weightedSobolev
  refine ⟨(A.toReal + D.toReal) / 2, by positivity, fun h => ?_⟩
  let q := weakCollision J M h h
  have ht := tendsto_cutoffWeakCollision_maxwellian hJ hk hkin h
  have heq (ε : ℝ) : Cutoff.weakCollision (K.angularTruncation ε) M h h =
      Cutoff.weakCollision (J.angularTruncation ε) M h h := by
    apply cutoffWeakCollision_congr_kin_of_pos
    · intro r hr
      exact (hK.kinetic_power r hr).trans (hkin r hr.le).symm
    · rfl
  refine ⟨q, ht.congr (fun ε => (heq ε).symm), ?_⟩
  have hh : Measurable (h : V → ℝ) := h.continuous.measurable
  have hW := weightedVelocityEnergy_ne_top_ofSchwartz γ h
  have hW' := weightedVelocityEnergy_ne_top_ofSchwartz (γ + 2 * s) h
  have hf : nonIsotropicEnergy J h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hcore h)
  have hf' : collisionDifferenceEnergy J h ≠ ⊤ := ne_top_of_le_ne_top hf
    (by rw [nonIsotropicEnergy_eq_add]; exact le_self_add)
  have hMax' : maxwellianDifferenceEnergy J h ≤ D * weightedVelocityEnergy (γ + 2 * s) h :=
    hMax h hh
  have hM := ENNReal.toReal_mono (ENNReal.mul_ne_top hD hW') hMax'
  rw [ENNReal.toReal_mul] at hM
  have hWle : weightedVelocityEnergy γ h ≤ weightedVelocityEnergy (γ + 2 * s) h :=
    lintegral_mono fun v => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bracket_rpow_mono (by linarith [hJ.s_pos])) (sq_nonneg _))
  have hWreal := ENNReal.toReal_mono hW' hWle
  have hlim := tendsto_collisionDifferenceEnergy_toReal hk hJ.measurable_angular hh hf'
  have hFinal : (1 / 2 : ℝ) * (collisionDifferenceEnergy J h).toReal + q ≤
      A.toReal * (weightedVelocityEnergy (γ + 2 * s) h).toReal / 2 := by
    apply le_of_tendsto ((hlim.const_mul (1 / 2 : ℝ)).add ht)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hp : 0 < ε := hε
    have hi := gaussianCutoff_collision_difference_identity hJ hk hp hh hW hf'
    dsimp only at hi
    have hc := ENNReal.toReal_mono (ENNReal.mul_ne_top hA hW) (hcan hp hh hW)
    rw [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hc
    have hc' := (abs_le.mp hc).2
    have hA' := mul_le_mul_of_nonneg_left hWreal (ENNReal.toReal_nonneg (a := A))
    change (1 / 2 : ℝ) * (collisionDifferenceEnergy (J.angularTruncation ε) h).toReal +
        Cutoff.weakCollision (J.angularTruncation ε) M h h ≤
      A.toReal * (weightedVelocityEnergy (γ + 2 * s) h).toReal / 2
    linarith
  have he : nonIsotropicEnergy K (h : V → ℝ) = nonIsotropicEnergy J h := by
    simp only [nonIsotropicEnergy, hmeasure]
  rw [he, nonIsotropicEnergy_eq_add, ENNReal.toReal_add hf'
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hD hW') hMax')]
  linarith

/-- Proposition 2.13 on the Schwartz core, with the same bound for every
positive angular cutoff. -/
theorem exists_enorm_cutoff_gaussian_diagonal_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε > 0, ∀ f h : S,
      ‖Cutoff.weakCollision (K.angularTruncation ε) (fun v => Real.sqrt (M v) * f v) h h‖ₑ ≤
        C * eLpNorm f 2 volume * nonIsotropicEnergy K h := by
  let J : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ,
             kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hk : Measurable J.kin := continuous_abs.measurable.pow_const _
  have hkin (r : ℝ) (hr : 0 ≤ r) : J.kin r = r ^ γ := by simp only [J, abs_of_nonneg hr]
  have hJ : IsPowerLawNonCutoff J s γ := {hK with kinetic_power := fun r hr => hkin r hr.le}
  have heq (r : ℝ) (hr : 0 < r) : K.kin r = J.kin r :=
    (hK.kinetic_power r hr).trans (hkin r hr.le).symm
  have hmeasure : K.collisionMeasure = J.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos heq rfl
  obtain ⟨A, hA, hcan⟩ := exists_enorm_gaussian_cancellation_le_nonIsotropicEnergy hJ hβ
  obtain ⟨B, hB, hdiff⟩ := exists_differenceEnergy_maxwellian_abs_le
    hJ hβ (by norm_num : 0 < (1 / 2 : ℝ)) 0
  refine ⟨A + B, ENNReal.add_ne_top.mpr ⟨hA, hB⟩, fun ε hε f h => ?_⟩
  let F (v : V) := Real.sqrt (M v) * f v
  let D (x : Z) := F x.1.2 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2
  let W := Cutoff.weakCollision (J.angularTruncation ε) F h h
  have hcut : Cutoff.weakCollision (K.angularTruncation ε) F h h = W :=
    cutoffWeakCollision_congr_kin_of_pos (J := K.angularTruncation ε)
      (K := J.angularTruncation ε) heq rfl F h h
  change ‖Cutoff.weakCollision (K.angularTruncation ε) F h h‖ₑ ≤ _
  rw [hcut, show nonIsotropicEnergy K (h : V → ℝ) = nonIsotropicEnergy J h by
    simp only [nonIsotropicEnergy, hmeasure]]
  have hP (x : Z) : ‖D x‖ₑ = ENNReal.ofReal (M x.1.2 ^ (1 / 2 : ℝ) * |f x.1.2| *
        (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2) := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    have hd : 0 ≤ (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2 := sq_nonneg _
    simp only [D, F, abs_mul, abs_of_nonneg hd,
      abs_of_nonneg (Real.rpow_nonneg (stdMaxwellian_pos x.1.2).le (1 / 2)), Real.sqrt_eq_rpow]
  have hI : ‖∫ x, D x ∂(J.angularTruncation ε).collisionMeasure‖ₑ ≤
      B * eLpNorm f 2 volume * nonIsotropicEnergy J h := by
    refine (enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono' (collisionMeasure_angularTruncation_le J ε) le_rfl).trans ?_)
    simpa only [hP, collisionDifferenceEnergyWith, Real.rpow_zero, one_mul] using hdiff f h
  have hs := cutoffWeakCollision_gaussian_diagonal_split hJ hk hkin hε f h
  change 2 * W = _ - ∫ x, D x ∂(J.angularTruncation ε).collisionMeasure at hs
  have htwo : ‖W‖ₑ ≤ ‖2 * W‖ₑ := by
    rw [enorm_mul]
    apply le_mul_of_one_le_left'
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine htwo.trans ?_
  rw [hs]
  exact enorm_sub_le.trans
    ((add_le_add (hcan ε hε.le f h) hI).trans_eq (by rw [add_mul, add_mul]))

/-- Proposition 2.13 for the non-cutoff weak pairing on Schwartz tests. -/
theorem exists_enorm_gaussian_diagonal_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f h : S,
      ‖weakCollision K (fun v => Real.sqrt (M v) * f v) h h‖ₑ ≤
        C * eLpNorm f 2 volume * nonIsotropicEnergy K h := by
  obtain ⟨C, hC, hbound⟩ := exists_enorm_cutoff_gaussian_diagonal_le hK hβ
  refine ⟨C, hC, fun f h => ?_⟩
  let m := stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)
  let F := SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) f
  have hF : (F : V → ℝ) = fun v => Real.sqrt (M v) * f v := by
    funext v
    rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, smul_eq_mul,
      stdMaxwellianPowerRealSchwartz_apply, Real.sqrt_eq_rpow]
  have ht := tendsto_raw_cutoff_pairing hK F h h
  rw [hF] at ht
  exact le_of_tendsto ht.enorm (eventually_mem_nhdsWithin.mono fun ε hε => hbound ε hε f h)

/-- Linearity of the cutoff pairing in its first Schwartz input. -/
private theorem cutoffWeakCollision_add_schwartz
    {K : CollisionKernel 3} {s γ ε : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hε : 0 < ε) (f g h : S) :
    Cutoff.weakCollision (K.angularTruncation ε) (f + g : S) h h =
      Cutoff.weakCollision (K.angularTruncation ε) f h h +
      Cutoff.weakCollision (K.angularTruncation ε) g h h := by
  let R : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ,
             kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  let J := R.angularTruncation ε
  have hkin (r : ℝ) (hr : 0 ≤ r) : R.kin r = r ^ γ := by simp only [R, abs_of_nonneg hr]
  have hR : IsPowerLawNonCutoff R s γ := {hK with kinetic_power := fun r hr => hkin r hr.le}
  have hk : Measurable R.kin := continuous_abs.measurable.pow_const _
  have he (a : S) : Cutoff.weakCollision (K.angularTruncation ε) a h h =
      Cutoff.weakCollision J a h h := by
    apply cutoffWeakCollision_congr_kin_of_pos
    · intro r hr
      exact (hK.kinetic_power r hr).trans (hkin r hr.le).symm
    · rfl
  simp only [he]
  let μ : Measure Z := (volume.prod volume).prod (sphereMeasure 3)
  obtain ⟨B, hB⟩ := hR.exists_angular_tail_bound
  have hi (a : S) : Integrable (cutoffCollisionDensity J a h (h : V → ℝ)) μ := by
    apply integrable_cutoffCollisionDensity
      (R.isGradCutoff_angularTruncation (hB.hasFiniteMomentumTransfer (by decide) hK.s_lt_one)
        hε) (R.measurable_angularTruncation_ang hK.measurable_angular ε)
      ((hk.comp measurable_norm).aemeasurable.aestronglyMeasurable)
      a.continuous.measurable.aemeasurable.aestronglyMeasurable
      h.continuous.measurable.aemeasurable.aestronglyMeasurable
      ?_ h.continuous.stronglyMeasurable (SchwartzMap.norm_le_seminorm ℝ h)
    change Integrable (fun x : P => a x.2 * h x.1 * R.kin ‖x.1 - x.2‖) (volume.prod volume)
    simpa only [hkin _ (norm_nonneg _)] using
      integrable_schwartz_mul_schwartz_relative_rpow a h
        (by simpa using hK.neg_three_lt_gamma)
  have hform (a : S) : Cutoff.weakCollision J a h h =
      ∫ x, cutoffCollisionDensity J a h (h : V → ℝ) x ∂μ := by
    rw [← integral_integral_integral_eq_integral_prod (hi a)]
    rfl
  simp only [hform]
  rw [← integral_add (hi f) (hi g)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [cutoffCollisionDensity, add_apply, smul_eq_mul]
  ring

/-- Corollary 2.15 on the Schwartz core. The loss uses the square of the
velocity norm with the paper's weight, `γ/2 + s`. -/
theorem exists_small_gaussian_perturbation_coercivity
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ f h : S, (eLpNorm f 2 volume).toReal ≤ ε₀ →
      (1 / 4 : ℝ) * (nonIsotropicEnergy K h).toReal -
        C * (weightedVelocityEnergy (γ + 2 * s) h).toReal ≤
      -weakCollision K (fun v => M v + Real.sqrt (M v) * f v) h h := by
  obtain ⟨A, hA, hpert⟩ := exists_enorm_gaussian_diagonal_le hK hβ
  obtain ⟨C, hC, hbase⟩ := exists_maxwellian_collision_coercivity hK
  refine ⟨1 / (4 * (A.toReal + 1)), C,
    div_pos one_pos (by positivity), hC, fun f h hf => ?_⟩
  let m := stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)
  let F := SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) f
  let M₁ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hF : (F : V → ℝ) = fun v => Real.sqrt (M v) * f v := by
    funext v
    rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, smul_eq_mul,
      stdMaxwellianPowerRealSchwartz_apply, Real.sqrt_eq_rpow]
  have hM : (M₁ : V → ℝ) = M := funext fun v => by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hMF : ((M₁ + F : S) : V → ℝ) = fun v => M v + Real.sqrt (M v) * f v := by
    funext v
    rw [add_apply, congrFun hM, congrFun hF]
  let W := weightedVelocityEnergy (γ + 2 * s) h
  let E := nonIsotropicEnergy K h
  obtain ⟨q₀, ht₀, hq₀⟩ := hbase h
  have hlim₀ := tendsto_raw_cutoff_pairing hK M₁ h h
  have hlim₁ := tendsto_raw_cutoff_pairing hK F h h
  have hlim := tendsto_raw_cutoff_pairing hK (M₁ + F) h h
  have h₀ : q₀ = weakCollision K M₁ h h := tendsto_nhds_unique
    ht₀ (by simpa only [hM] using hlim₀)
  have hadd : weakCollision K (M₁ + F : S) h h =
      weakCollision K M₁ h h + weakCollision K F h h := by
    apply tendsto_nhds_unique hlim
    refine (hlim₀.add hlim₁).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (cutoffWeakCollision_add_schwartz hK hε M₁ F h).symm
  obtain ⟨D, hD, hcore⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hE : E ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hcore h)
  have hN : eLpNorm f 2 volume ≠ ⊤ :=
    (f.memLp 2 (volume : Measure V)).eLpNorm_ne_top
  have hp := hpert f h
  rw [← hF] at hp
  have hp' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA hN) hE) hp
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, Real.norm_eq_abs] at hp'
  have hbnd : A.toReal * (eLpNorm f 2 volume).toReal ≤ (1 / 4 : ℝ) := by
    have hpos : 0 < 4 * (A.toReal + 1) := by positivity
    have hb := (le_div_iff₀ hpos).mp hf
    have hn := ENNReal.toReal_nonneg (a := eLpNorm f 2 volume)
    have hs := mul_nonneg hn (show (0 : ℝ) ≤ 1 by norm_num)
    linarith only [hb, hs]
  have hs := mul_le_mul_of_nonneg_right hbnd (ENNReal.toReal_nonneg (a := E))
  rw [← hMF, hadd, ← h₀]
  change (1 / 2 : ℝ) * E.toReal - C * W.toReal ≤ -q₀ at hq₀
  change (1 / 4 : ℝ) * E.toReal - C * W.toReal ≤ -(q₀ + weakCollision K F h h)
  change |weakCollision K F h h| ≤ A.toReal * (eLpNorm f 2 volume).toReal * E.toReal at hp'
  linarith only [hq₀, (abs_le.mp hp').2, hs]

end KineticTheory.Boltzmann.AMUXY.ARMA
