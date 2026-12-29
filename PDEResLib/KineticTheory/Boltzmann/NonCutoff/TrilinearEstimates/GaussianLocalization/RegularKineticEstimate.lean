import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.LocalizedKineticEstimate
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.RegularizedInputEstimate
import
PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.SchwartzCutoffPairing

/-!
# Regular-velocity contribution to the perturbative pairing

AMUXY JFA (2012), Lemma 3.9, at the order used in Theorem 1.2.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- An ordered pair of velocities. -/
local notation "P" => (V × V)

/-- Local notation for `(P × sphere (0 : V) 1)`. -/
local notation "Z" => (P × sphere (0 : V) 1)

/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- The cutoff Gaussian pairing can be written as an integral of the Gaussian factor and the
incoming-outgoing test difference. -/
private theorem cutoff_gaussian_pairing_eq (J : CollisionKernel 3)
    (hj : Measurable J.kin) (hb : Measurable J.ang) {τ : ℝ}
    (f g u : 𝓢(V, ℝ))
    (hI : Integrable (fun x : Z ↦ (M x.1.2 ^ τ * f x.1.2) * (M x.1.1 ^ τ * g x.1.1))
      J.collisionMeasure) :
    Cutoff.weakCollision J (fun v ↦ M v ^ τ * f v) (fun v ↦ M v ^ τ * g v) u =
      (1 / 2 : ℝ) * ∫ x : Z, (M x.1.1 ^ τ * M x.1.2 ^ τ) *
        (perturbationInputDifference f g (collisionPair x) *
          (u x.1.1 - u (postVel x.1.1 x.1.2 x.2))) ∂J.collisionMeasure := by
  let H (p : P) := M p.2 ^ τ * f p.2 * (M p.1 ^ τ * g p.1)
  have hM : Continuous (M : V → ℝ) := continuous_maxwellian
  have hMτ : Continuous (fun v : V ↦ M v ^ τ) :=
    hM.rpow_const fun v ↦ Or.inl (stdMaxwellian_pos v).ne'
  have hH : Measurable H := by unfold H; fun_prop
  let F (p : P × P) := H p.1
  have hF : Measurable F := hH.comp measurable_fst
  have hpost : Integrable (fun x : Z ↦ F (collisionPair x).swap) J.collisionMeasure :=
    (integrable_comp_collisionPair_iff J hj hb hF.stronglyMeasurable).mp hI
  have hU : Measurable (fun x : Z ↦ u x.1.1) :=
    u.continuous.measurable.comp (measurable_fst.comp measurable_fst)
  have hbound : ∀ x : Z, ‖u x.1.1‖ ≤ SchwartzMap.seminorm ℝ 0 0 u :=
    fun x ↦ SchwartzMap.norm_le_seminorm ℝ u x.1.1
  have hLoss := hI.mul_bdd hU.aestronglyMeasurable (ae_of_all _ hbound)
  have hGain := hpost.mul_bdd hU.aestronglyMeasurable (ae_of_all _ hbound)
  let Q (p : P) := f p.2 * g p.1
  let T (p : P) := M p.1 ^ τ * M p.2 ^ τ * u p.1
  have hQ : Measurable Q := by unfold Q; fun_prop
  have hT : Measurable T := by unfold T; fun_prop
  have he (x : Z) :
      (Q (collisionPair x).2 - Q (collisionPair x).1) * T (collisionPair x).1 =
        F (collisionPair x).swap * u x.1.1 - F (collisionPair x) * u x.1.1 := by
    have h := stdMaxwellian_rpow_mul_post x.1.1 x.1.2 x.2 (norm_eq_of_mem_sphere x.2) τ
    simp only [Q, T, F, H, collisionPair, Prod.fst_swap]
    calc
      _ = (f (postVelStar x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) *
          (M x.1.1 ^ τ * M x.1.2 ^ τ) * u x.1.1 -
            M x.1.2 ^ τ * f x.1.2 * (M x.1.1 ^ τ * g x.1.1) * u x.1.1 := by ring
      _ = _ := by rw [← h]; ring
  have hQT : Integrable (fun x : Z ↦
      (Q (collisionPair x).2 - Q (collisionPair x).1) * T (collisionPair x).1)
      J.collisionMeasure := (hGain.sub hLoss).congr (ae_of_all _ fun x ↦ (he x).symm)
  rw [← integral_perturbationInputDifference_mul_maxwellian_eq_cutoff_weakCollision
      J hj hb τ f.continuous.measurable g.continuous.measurable u.continuous.measurable
      hLoss hGain]
  have he₁ (x : Z) : perturbationInputDifference f g (collisionPair x) *
      (M x.1.2 ^ τ * M x.1.1 ^ τ * u x.1.1) =
      (Q (collisionPair x).2 - Q (collisionPair x).1) * T (collisionPair x).1 := by
    unfold perturbationInputDifference Q T collisionPair
    ring
  simp_rw [he₁]
  rw [integral_collisionPair_sub_mul_eq_half J hj hb hQ hT hQT]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have h := stdMaxwellian_rpow_mul_post x.1.1 x.1.2 x.2 (norm_eq_of_mem_sphere x.2) τ
  simp only [Q, T, perturbationInputDifference, collisionPair]
  rw [h]
  ring

/-- Assume `0 < s`, `-3 < γ`, `φ` is measurable, `∀ r, 0 ≤ φ r`, `0 ≤ A`, and `∀ r ≥ 0, φ r ≤ A *
r ^ γ`. Then `(fun p : P ↦ F p.2 * G p.1 * (φ ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 *
s))))` is integrable. -/
private theorem integrable_schwartz_kinetic_moment_of_le
    {γ s : ℝ} (hs : 0 < s) (hγ : -3 < γ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ r, 0 ≤ φ r)
    {A : ℝ} (hA : 0 ≤ A) (hφA : ∀ r ≥ 0, φ r ≤ A * r ^ γ) (F G : 𝓢(V, ℝ)) :
    Integrable (fun p : P ↦ F p.2 * G p.1 *
      (φ ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s)))) := by
  have hI₁ := integrable_schwartz_mul_schwartz_relative_rpow F G
    (γ := γ + 1) (by
      simpa [Vel, finrank_euclideanSpace] using (show -(3 : ℝ) < γ + 1 by linarith))
  have hI₂ := integrable_schwartz_mul_schwartz_relative_rpow F G
    (γ := γ + 2 * s) (by
      simpa [Vel, finrank_euclideanSpace] using (show -(3 : ℝ) < γ + 2 * s by linarith))
  change Integrable _ (volume.prod volume)
  refine ((hI₁.norm.add hI₂.norm).const_mul A).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  let r := ‖p.1 - p.2‖
  have hr : 0 ≤ r := norm_nonneg _
  have hφp := mul_le_mul_of_nonneg_right (hφA r hr)
    (add_nonneg hr (Real.rpow_nonneg hr (2 * s)))
  have hφp' : φ r * (r + r ^ (2 * s)) ≤ A * (r ^ (γ + 1) + r ^ (γ + 2 * s)) := by
    by_cases hz : r = 0
    · rw [hz, Real.zero_rpow (by linarith : 2 * s ≠ 0), add_zero, mul_zero]
      positivity
    · calc
        _ ≤ _ := hφp
        _ = A * (r ^ (γ + 1) + r ^ (γ + 2 * s)) := by
          have hr' := lt_of_le_of_ne hr (Ne.symm hz)
          rw [mul_assoc, mul_add, Real.rpow_add hr', Real.rpow_add hr']
          simp
  have hφp₀ : 0 ≤ φ r * (r + r ^ (2 * s)) :=
    mul_nonneg (hφ₀ _) (add_nonneg hr (Real.rpow_nonneg hr _))
  change ‖F p.2 * G p.1 * (φ r * (r + r ^ (2 * s)))‖ ≤
    A * (‖F p.2 * G p.1 * r ^ (γ + 1)‖ + ‖F p.2 * G p.1 * r ^ (γ + 2 * s)‖)
  simp only [norm_mul, Real.norm_of_nonneg hφp₀,
    Real.norm_of_nonneg (Real.rpow_nonneg hr (_ + _))]
  calc
    _ ≤ ‖F p.2‖ * ‖G p.1‖ * (A * (r ^ (γ + 1) + r ^ (γ + 2 * s))) :=
      mul_le_mul_of_nonneg_left hφp' (by positivity)
    _ = _ := by ring

/-- The cutoff pairing with a bounded kinetic factor is bounded by the regularized kernel. -/
private theorem enorm_cutoff_gaussian_pairing_regularized_le
    {K : CollisionKernel 3} {γ τ ε : ℝ} {φ : ℝ → ℝ}
    (hb : Measurable K.ang) (hφ : Measurable φ) (hφ₀ : ∀ r, 0 ≤ φ r)
    {B : ℝ} (hφB : ∀ r ≥ 0, φ r ≤ B * bracket r ^ γ)
    (f g u : 𝓢(V, ℝ))
    (hI : let J : CollisionKernel 3 := ⟨φ, K.ang, hφ₀, K.ang_nonneg⟩
      let J := J.angularTruncation ε
      Integrable (fun x : Z ↦ (M x.1.2 ^ τ * f x.1.2) * (M x.1.1 ^ τ * g x.1.1))
      J.collisionMeasure) :
    ‖Cutoff.signedWeakCollision (K.angularTruncation ε) φ
      (fun v ↦ M v ^ τ * f v) (fun v ↦ M v ^ τ * g v)
      (u.postcompCLM Complex.ofRealCLM)‖ₑ ≤
        ENNReal.ofReal B * (∫⁻ x : Z, ENNReal.ofReal (M x.1.1 ^ τ * M x.1.2 ^ τ) *
          ‖perturbationInputDifference f g (collisionPair x) *
            (u (postVel x.1.1 x.1.2 x.2) - u x.1.1)‖ₑ
          ∂(K.regularizedPower γ).collisionMeasure) := by
  let U := u.postcompCLM Complex.ofRealCLM
  let J : CollisionKernel 3 := ⟨φ, K.ang, hφ₀, K.ang_nonneg⟩
  let R := K.regularizedPower γ
  let J' := J.angularTruncation ε
  let R' := R.angularTruncation ε
  have hbang : Measurable J'.ang := J.measurable_angularTruncation_ang hb ε
  have hR : Measurable R'.kin := by
    change Measurable (fun r : ℝ ↦ (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  have he := cutoff_gaussian_pairing_eq J' hφ hbang f g u hI
  have he' : Cutoff.signedWeakCollision (K.angularTruncation ε) φ
        (fun v ↦ M v ^ τ * f v) (fun v ↦ M v ^ τ * g v) U =
      ((Cutoff.weakCollision J' (fun v ↦ M v ^ τ * f v) (fun v ↦ M v ^ τ * g v)
        (u : V → ℝ) : ℝ) : ℂ) := by
    rw [Cutoff.weakCollision_eq_signedWeakCollision]
    unfold Cutoff.signedWeakCollision
    dsimp only [U, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
    simp only [← Complex.ofReal_sub, Complex.real_smul, ← Complex.ofReal_mul,
      integral_complex_ofReal]
    rfl
  rw [he', ← ofReal_norm, Complex.norm_real, ofReal_norm, he, eNorm_mul]
  refine (mul_le_of_le_one_left' (show ‖(1 / 2 : ℝ)‖ₑ ≤ 1 by
    rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num)]; norm_num)).trans ?_
  let k (r : ℝ) := φ r / bracket r ^ γ
  have hk₀ (r : ℝ) : 0 ≤ k r := div_nonneg (hφ₀ r) (bracket_rpow_nonneg _ _)
  have hkB (r : ℝ) (hr : 0 ≤ r) : k r ≤ B :=
    (div_le_iff₀ (bracket_rpow_pos _ _)).mpr (hφB r hr)
  have hJR (r : ℝ) (_ : 0 ≤ r) : J'.kin r = R'.kin r * k r := by
    change φ r = (1 + r ^ 2) ^ (γ / 2) * k r
    unfold k
    rw [show (1 + r ^ 2) ^ (γ / 2) = bracket r ^ γ by
        rw [bracket_rpow_eq, Real.norm_eq_abs, sq_abs],
      mul_div_cancel₀ _ (bracket_rpow_pos r γ).ne']
  have hmeas : R'.collisionMeasure ≤ R.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    apply withDensity_mono
    filter_upwards with x
    apply ENNReal.ofReal_le_ofReal
    unfold CollisionKernel.B
    apply mul_le_mul_of_nonneg_left _ (R.kin_nonneg _)
    dsimp [R', CollisionKernel.angularTruncation, Boltzmann.angularTruncation]
    split_ifs
    · exact le_rfl
    · exact R.ang_nonneg _
  rw [integral_collisionMeasure_eq_of_kinetic_mul hφ hR hbang rfl hJR]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  let T (x : Z) := ENNReal.ofReal (M x.1.1 ^ τ * M x.1.2 ^ τ) *
    ‖perturbationInputDifference f g (collisionPair x) *
      (u (postVel x.1.1 x.1.2 x.2) - u x.1.1)‖ₑ
  have hT : Measurable T := by
    let V' (p : P × P) := ENNReal.ofReal (M p.1.1 ^ τ * M p.1.2 ^ τ) *
      ‖perturbationInputDifference f g p * (u p.2.1 - u p.1.1)‖ₑ
    have hV : Measurable V' := by
      simp only [V', perturbationInputDifference, stdMaxwellian_def]
      fun_prop
    change Measurable (V' ∘ collisionPair)
    exact hV.comp (continuous_collisionPair (d := 3)).measurable
  refine (lintegral_mono (g := fun x ↦ ENNReal.ofReal B * T x) fun x ↦ ?_).trans ?_
  · dsimp only
    rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg (hk₀ _)]
    unfold T
    have hgauss : 0 ≤ M x.1.1 ^ τ * M x.1.2 ^ τ :=
      mul_nonneg (Real.rpow_nonneg (stdMaxwellian_pos _).le _)
        (Real.rpow_nonneg (stdMaxwellian_pos _).le _)
    rw [eNorm_mul, ← ofReal_norm, Real.norm_of_nonneg hgauss]
    rw [show (u x.1.1 - u (postVel x.1.1 x.1.2 x.2)) =
      -(u (postVel x.1.1 x.1.2 x.2) - u x.1.1) by ring, mul_neg, eNorm_neg]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hkB _ (norm_nonneg _))) _
  · rw [lintegral_const_mul _ hT]
    exact mul_le_mul_right (lintegral_mono' hmeas le_rfl) _

/-- The part of the Gaussian-localized collision pairing whose kinetic
factor is bounded by the regularized power. Domination by the original
power ensures convergence of the cutoff weak pairing. -/
theorem exists_enorm_signedWeakCollision_regular_maxwellianPower_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ r, 0 ≤ φ r) {A B : ℝ} (hA : 0 ≤ A)
    (hφA : ∀ r ≥ 0, φ r ≤ A * r ^ γ) (hφB : ∀ r ≥ 0, φ r ≤ B * bracket r ^ γ) :
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g u : 𝓢(V, ℝ),
      ‖signedWeakCollision K φ (fun v ↦ M v ^ τ * f v) (fun v ↦ M v ^ τ * g v)
        (u.postcompCLM Complex.ofRealCLM)‖ₑ ≤
        D * (L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
          min (L 0 f * L β g) (L β f * L 0 g)) ^ (1 / 2 : ℝ) *
          (nonIsotropicEnergy K u) ^ (1 / 2 : ℝ) := by
  intro L β
  obtain ⟨C, hC, _⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  obtain ⟨D, hD, hpair⟩ :=
    exists_lintegral_regularizedPower_maxwellian_mul_perturbationInputDifference_le
      K hs hs' hγ hb₀ hfwd hb hmass hkm hk hasymp hτ
  refine ⟨ENNReal.ofReal B * D, by finiteness, fun f g u ↦ ?_⟩
  let J : CollisionKernel 3 := ⟨φ, K.ang, hφ₀, K.ang_nonneg⟩
  let H : HasAngularTailBound J s C := ⟨hb, hC.lintegral_Ioc_le⟩
  let m := (stdMaxwellianPowerSchwartz 3 τ hτ).postcompCLM Complex.reCLM
  let F := SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) f
  let G := SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) g
  have hF (v : V) : F v = M v ^ τ * f v := by
    unfold F
    rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth]
    simp [m, smul_eq_mul]
  have hG (v : V) : G v = M v ^ τ * g v := by
    unfold G
    rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth]
    simp [m, smul_eq_mul]
  let U := u.postcompCLM Complex.ofRealCLM
  have hmoment := integrable_schwartz_kinetic_moment_of_le hs hγ hφ hφ₀ hA hφA F G
  have hlim := hC.tendsto_signedWeakCollision_angularTruncation_schwartz_test
    (by decide) hs' hφ F.continuous.measurable.aemeasurable G.continuous.measurable.aemeasurable
    U hmoment
  rw [funext hF, funext hG] at hlim
  apply le_of_tendsto hlim.eNorm
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  have hI := H.integrable_incoming_schwartz_angularTruncation (by decide) (by simpa using hγ)
    hφ hA hφA hε' F G
  simp_rw [hF, hG] at hI
  refine (enorm_cutoff_gaussian_pairing_regularized_le (γ := γ) hb hφ hφ₀ hφB f g u hI).trans ?_
  refine (mul_le_mul_right (hpair f g u) _).trans_eq ?_
  rw [← mul_assoc (ENNReal.ofReal B), ← mul_assoc (ENNReal.ofReal B)]

/-- The weak collision form is additive in the kinetic factor. -/
private theorem signedWeakCollision_split_kinetic
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (hC : HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ : -3 < γ) {φ₀ φ₁ : ℝ → ℝ}
    (hm₀ : Measurable φ₀) (hm₁ : Measurable φ₁)
    (hnon₀ : ∀ r, 0 ≤ φ₀ r) (hnon₁ : ∀ r, 0 ≤ φ₁ r)
    (hd₀ : ∀ r ≥ 0, φ₀ r ≤ 1 * r ^ γ) (hd₁ : ∀ r ≥ 0, φ₁ r ≤ 1 * r ^ γ)
    (hsplit : ∀ r ≥ 0, K.kin r = φ₀ r + φ₁ r) (F G : 𝓢(V, ℝ)) (T : 𝓢(V, ℂ)) :
    signedWeakCollision K K.kin F G T =
      signedWeakCollision K φ₀ F G T + signedWeakCollision K φ₁ F G T := by
  have hfg (P' : ℝ → ℝ) (hP' : Measurable P') (hn : ∀ r, 0 ≤ P' r)
      (hd : ∀ r ≥ 0, P' r ≤ 1 * r ^ γ) :=
    hC.integrable_signed_remainderWeight_of_moment (by decide) hs' hP'
      F.continuous.measurable.aemeasurable G.continuous.measurable.aemeasurable
      (integrable_schwartz_kinetic_moment_of_le hs hγ hP' hn zero_le_one hd F G)
  let P' (i : Fin 2) : ℝ → ℝ := if i = 0 then φ₀ else φ₁
  have hsum := signedWeakCollision_finsetSum_schwartz (hC.hasFiniteMomentumTransfer (by decide) hs')
    Finset.univ P' (fun i _ ↦ by fin_cases i <;> simp [P', hm₀, hm₁])
    F.continuous.measurable.aemeasurable G.continuous.measurable.aemeasurable T
    (fun i _ ↦ by fin_cases i
                  · exact hfg φ₀ hm₀ hnon₀ hd₀
                  · exact hfg φ₁ hm₁ hnon₁ hd₁)
  have hone : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, P', ite_true, ite_eq_right hone] at hsum
  have hfirst : signedWeakCollision K K.kin F G T = signedWeakCollision K (φ₀ + φ₁) F G T := by
    unfold signedWeakCollision
    refine integral_congr_ae (ae_of_all _ fun v ↦ integral_congr_ae (ae_of_all _ fun vs ↦ ?_))
    dsimp only
    rw [Pi.add_apply, hsplit _ (norm_nonneg _)]
  rw [hfirst, hsum]

/-- A smooth cutoff splits the kinetic factor into a part near zero and a part bounded by the
bracket. -/
private theorem exists_radial_annular_kinetic_cutoff (γ : ℝ) :
    ∃ (ρ : ℝ → ℝ) (χ : Besov.Cutoff V),
      AnnularCutoff.IsProfile ρ ∧ (∀ v, χ v = ρ (2 - ‖v‖)) ∧
      let φ₀ (r : ℝ) := |r| ^ γ * ρ (2 - r)
      let φ₁ (r : ℝ) := |r| ^ γ * (1 - ρ (2 - r))
      Measurable ρ ∧ Measurable φ₀ ∧ Measurable φ₁ ∧
        (∀ r, 0 ≤ φ₀ r) ∧ (∀ r, 0 ≤ φ₁ r) ∧
        (∀ r ≥ 0, φ₀ r ≤ 1 * r ^ γ) ∧ (∀ r ≥ 0, φ₁ r ≤ 1 * r ^ γ) ∧
        (∀ r ≥ 0, φ₁ r ≤ 2 ^ (|γ| / 2) * bracket r ^ γ) := by
  let ρ (r : ℝ) := Real.smoothTransition (2 * r - 1)
  have hρ : AnnularCutoff.IsProfile ρ := by
    refine ⟨?_, fun r hr ↦ Real.smoothTransition.one_of_one_le (by linarith),
      fun r hr ↦ Real.smoothTransition.zero_of_nonpos (by linarith)⟩
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  obtain ⟨χ, hχ⟩ : ∃ χ : Besov.Cutoff V, ∀ v, χ v = ρ (2 - ‖v‖) :=
    Besov.Cutoff.exists_eq_radial_profile hρ
  let φ₀ (r : ℝ) := |r| ^ γ * ρ (2 - r)
  let φ₁ (r : ℝ) := |r| ^ γ * (1 - ρ (2 - r))
  let B : ℝ := 2 ^ (|γ| / 2)
  have hm₀ : Measurable φ₀ := by unfold φ₀ ρ; fun_prop
  have hm₁ : Measurable φ₁ := by unfold φ₁ ρ; fun_prop
  have hnon₀ (r : ℝ) : 0 ≤ φ₀ r := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.smoothTransition.nonneg _)
  have hnon₁ (r : ℝ) : 0 ≤ φ₁ r := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  have hd₀ (r : ℝ) (hr : 0 ≤ r) : φ₀ r ≤ 1 * r ^ γ := by
    unfold φ₀
    rw [abs_of_nonneg hr, one_mul]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hr _) (Real.smoothTransition.le_one _)
  have hd₁ (r : ℝ) (hr : 0 ≤ r) : φ₁ r ≤ 1 * r ^ γ := by
    unfold φ₁
    rw [abs_of_nonneg hr, one_mul]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hr _)
      (sub_le_self _ (Real.smoothTransition.nonneg _))
  have hdB (r : ℝ) (hr : 0 ≤ r) : φ₁ r ≤ B * bracket r ^ γ := by
    by_cases hr' : r ≤ 1
    · unfold φ₁
      rw [hρ.eq_one _ (by linarith), sub_self, mul_zero]
      exact mul_nonneg (by unfold B; positivity) (bracket_rpow_nonneg _ _)
    · refine ((hd₁ r hr).trans_eq (one_mul _)).trans ?_
      simpa only [B, bracket_rpow_eq, Real.norm_eq_abs, sq_abs] using
        (kineticPower_regularized_comparable_of_one_le γ (le_of_not_ge hr')).2
  refine ⟨ρ, χ, hρ, hχ, ?_, hm₀, hm₁, hnon₀, hnon₁, hd₀, hd₁, hdB⟩
  unfold ρ
  fun_prop

/-- Localizing a real test by a Maxwellian power commutes with complexification. -/
private theorem maxwellianPower_test_complexification {c : ℝ} (hc : 0 < c) (u : 𝓢(V, ℝ)) :
    let m := (stdMaxwellianPowerSchwartz 3 c hc).postcompCLM Complex.reCLM
    (SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) u).postcompCLM Complex.ofRealCLM =
      SchwartzMap.smulLeftCLM ℂ (stdMaxwellianPowerSchwartz 3 c hc : V → ℂ)
        (u.postcompCLM Complex.ofRealCLM) := by
  intro m
  ext v
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (stdMaxwellianPowerSchwartz 3 c hc).hasTemperateGrowth]
  simp [m, smul_eq_mul, stdMaxwellianPowerSchwartz_apply]

/-- The Gaussian-localized Q term of AMUXY JFA (2012), Proposition 3.8,
with equal Gaussian powers on the inputs and a Schwartz test. -/
theorem exists_enorm_signedWeakCollision_maxwellianPower_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c) :
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g u : 𝓢(V, ℝ),
      ‖signedWeakCollision K K.kin (fun v ↦ M v ^ τ * f v) (fun v ↦ M v ^ τ * g v)
        (SchwartzMap.smulLeftCLM ℂ (stdMaxwellianPowerSchwartz 3 c hc : V → ℂ)
          (u.postcompCLM Complex.ofRealCLM))‖ₑ ≤
        D * (L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
          min (L 0 f * L β g) (L β f * L 0 g)) ^ (1 / 2 : ℝ) *
          (nonIsotropicEnergy K u) ^ (1 / 2 : ℝ) := by
  intro L β
  obtain ⟨ρ, χ, hρ, hχ, _, hm₀, hm₁, hnon₀, hnon₁, hd₀, hd₁, hdB⟩ :=
    exists_radial_annular_kinetic_cutoff γ
  have hinv (A : V ≃ₗᵢ[ℝ] V) (v : V) : χ (A v) = χ v := by rw [hχ, hχ, A.norm_map]
  let φ₀ (r : ℝ) := |r| ^ γ * ρ (2 - r)
  let φ₁ (r : ℝ) := |r| ^ γ * (1 - ρ (2 - r))
  obtain ⟨D₀, hD₀, φ, hφ, hφrep, hlow⟩ :=
    exists_enorm_signedWeakCollision_localized_maxwellianPower_le
      K hs hs' hγ hβ hb₀ hfwd hb hmass (fun r hr ↦ hk r hr.le) hasymp hτ hτ hc χ hinv hρ
  obtain ⟨D₁, hD₁, hhigh⟩ := exists_enorm_signedWeakCollision_regular_maxwellianPower_le
    K hs hs' hγ hb₀ hfwd hb hmass hkm hk hasymp hτ hm₁ hnon₁ zero_le_one hd₁ hdB
  obtain ⟨C, hC, a, ha, haπ, c₀, hc₀, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  let m (r : ℝ) (hr : 0 < r) := (stdMaxwellianPowerSchwartz 3 r hr).postcompCLM Complex.reCLM
  have hm (r : ℝ) (hr : 0 < r) (f : 𝓢(V, ℝ)) (v : V) :
      SchwartzMap.smulLeftCLM ℝ (m r hr : V → ℝ) f v = M v ^ r * f v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (m r hr).hasTemperateGrowth]
    simp [m, smul_eq_mul]
  obtain ⟨E, hE, hEbound⟩ :=
    hC.exists_nonIsotropicEnergy_mul_schwartz_le (by decide) hs.le hs'
      (by linarith : -(3 : ℝ) < γ + 2 * s) hkm hk ha haπ hc₀ hlo (m c hc)
  have hEr : E ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE).ne
  refine ⟨D₀ + D₁ * E ^ (1 / 2 : ℝ), by finiteness, fun f g u ↦ ?_⟩
  let F := SchwartzMap.smulLeftCLM ℝ (m τ hτ : V → ℝ) f
  let G := SchwartzMap.smulLeftCLM ℝ (m τ hτ : V → ℝ) g
  let U := SchwartzMap.smulLeftCLM ℝ (m c hc : V → ℝ) u
  let T := U.postcompCLM Complex.ofRealCLM
  have hT := maxwellianPower_test_complexification hc u
  change T = _ at hT
  have hsplit (r : ℝ) (hr : 0 ≤ r) : K.kin r = φ₀ r + φ₁ r := by
    rw [hk r hr]
    simp only [φ₀, φ₁, abs_of_nonneg hr]
    ring
  have hsum := signedWeakCollision_split_kinetic hC hs hs' hγ
    hm₀ hm₁ hnon₀ hnon₁ hd₀ hd₁ hsplit F G T
  have hsum' : signedWeakCollision K K.kin F G T =
      signedWeakCollision K φ F G T + signedWeakCollision K φ₁ F G T := by
    have hsecond : signedWeakCollision K φ₀ F G T = signedWeakCollision K φ F G T := by
      unfold signedWeakCollision
      refine integral_congr_ae (ae_of_all _ fun v ↦ integral_congr_ae (ae_of_all _ fun vs ↦ ?_))
      dsimp only
      rw [hφrep, Besov.Cutoff.block_zero]
      simp [Besov.Cutoff.low, hχ, φ₀, abs_of_nonneg (norm_nonneg _)]
    rwa [hsecond] at hsum
  let S := L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
    min (L 0 f * L β g) (L β f * L 0 g)
  have hL : eLpNorm (fun v ↦ bracket v ^ (s + γ / 2) * f v) 2 volume =
      (L β f) ^ (1 / 2 : ℝ) := by
    have hm : AEStronglyMeasurable (fun v ↦ bracket v ^ (s + γ / 2) * f v) volume :=
      ((PDEResLib.contDiff_bracket_rpow (s + γ / 2)).continuous.mul
        f.continuous).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
    norm_num
    congr 1
    apply lintegral_congr
    intro v
    rw [← eNorm_mul, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
    congr 2
    dsimp [β]
    ring_nf
  have hlow' : ‖signedWeakCollision K φ F G T‖ₑ ≤
      D₀ * S ^ (1 / 2 : ℝ) * (nonIsotropicEnergy K u) ^ (1 / 2 : ℝ) := by
    rw [funext (hm τ hτ f), funext (hm τ hτ g), hT]
    refine (hlow f g u).trans ?_
    rw [hL, ← mul_assoc, mul_assoc D₀, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    gcongr
    exact le_add_right (le_add_right le_rfl)
  have hhigh' : ‖signedWeakCollision K φ₁ F G T‖ₑ ≤
      D₁ * E ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) * (nonIsotropicEnergy K u) ^ (1 / 2 : ℝ) := by
    rw [funext (hm τ hτ f), funext (hm τ hτ g)]
    refine (hhigh f g U).trans ?_
    have h := hEbound u u.continuous.measurable
    change nonIsotropicEnergy K (fun v ↦ m c hc v * u v) ≤ _ at h
    have he : (U : V → ℝ) = fun v ↦ m c hc v * u v := by
      funext v
      exact SchwartzMap.smulLeftCLM_apply_apply (m c hc).hasTemperateGrowth u v
    have hr := ENNReal.rpow_le_rpow (he.symm ▸ h) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hr
    refine (mul_le_mul_right hr (D₁ * S ^ (1 / 2 : ℝ))).trans_eq ?_
    ac_rfl
  rw [← funext (hm τ hτ f), ← funext (hm τ hτ g), ← hT, hsum']
  refine (eNorm_add_le _ _).trans ((add_le_add hlow' hhigh').trans_eq ?_)
  change _ = (D₀ + D₁ * E ^ (1 / 2 : ℝ)) * S ^ (1 / 2 : ℝ) *
    (nonIsotropicEnergy K u) ^ (1 / 2 : ℝ)
  rw [add_mul, add_mul]

/-- The symmetric term with equal Maxwellian powers on the inputs
converges to the signed weak collision pairing against the real test. -/
theorem HasAngularTailBound.tendsto_integral_gaussian_collision_angularTruncation
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : -3 < γ)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    {τ : ℝ} (hτ : 0 < τ) (f g u : 𝓢(V, ℝ)) :
    let T (p : P) := M p.1 ^ τ * M p.2 ^ τ * u p.1
    Tendsto (fun ε ↦ (((1 / 2 : ℝ) *
      ∫ x : Z, perturbationInputDifference f g (collisionPair x) *
        (T (collisionPair x).1 - T (collisionPair x).2)
          ∂(K.angularTruncation ε).collisionMeasure : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (signedWeakCollision K K.kin (fun v ↦ M v ^ τ * f v)
        (fun v ↦ M v ^ τ * g v) (u.postcompCLM Complex.ofRealCLM))) := by
  intro T
  let m := (stdMaxwellianPowerSchwartz 3 τ hτ).postcompCLM Complex.reCLM
  let F := SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) f
  let G := SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) g
  have hm (v : V) (q : 𝓢(V, ℝ)) :
      SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) q v = M v ^ τ * q v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth]
    simp [m, smul_eq_mul]
  have hF : (F : V → ℝ) = fun v ↦ M v ^ τ * f v := funext fun v ↦ hm v f
  have hG : (G : V → ℝ) = fun v ↦ M v ^ τ * g v := funext fun v ↦ hm v g
  let U := u.postcompCLM Complex.ofRealCLM
  have hkd (r : ℝ) (hr : 0 ≤ r) : K.kin r ≤ 1 * r ^ γ := by rw [one_mul, hk _ hr]
  have hmoment := integrable_schwartz_kinetic_moment_of_le hs hγ hkm K.kin_nonneg
    zero_le_one hkd F G
  have hlim := h.tendsto_signedWeakCollision_angularTruncation_schwartz_test (by decide)
    hs' hkm F.continuous.measurable.aemeasurable G.continuous.measurable.aemeasurable U hmoment
  rw [hF, hG] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let J := K.angularTruncation ε
  have hI := h.integrable_incoming_schwartz_angularTruncation (by decide)
    (by simpa using hγ) hkm zero_le_one hkd hε F G
  simp_rw [hF, hG] at hI
  have he := cutoff_gaussian_pairing_eq J hkm
    (K.measurable_angularTruncation_ang h.measurable_ang ε) f g u hI
  have hreal : Cutoff.signedWeakCollision J K.kin (fun v ↦ M v ^ τ * f v)
        (fun v ↦ M v ^ τ * g v) U =
      ((Cutoff.weakCollision J (fun v ↦ M v ^ τ * f v) (fun v ↦ M v ^ τ * g v)
        (u : V → ℝ) : ℝ) : ℂ) := by
    rw [Cutoff.weakCollision_eq_signedWeakCollision]
    unfold Cutoff.signedWeakCollision
    dsimp only [U, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
    simp only [← Complex.ofReal_sub, Complex.real_smul, ← Complex.ofReal_mul,
      integral_complex_ofReal]
    rfl
  rw [hreal, he]
  congr 1
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  dsimp only [T, collisionPair]
  have hcon := stdMaxwellian_rpow_mul_post x.1.1 x.1.2 x.2 (norm_eq_of_mem_sphere x.2) τ
  rw [hcon]
  ring

end KineticTheory.Boltzmann.NonCutoff
