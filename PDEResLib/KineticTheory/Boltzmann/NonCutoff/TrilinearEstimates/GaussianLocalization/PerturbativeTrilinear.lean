import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.QuarticGaussianPairing
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.RegularKineticEstimate
import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability

/-!
# The perturbative trilinear pairing

The Gaussian decomposition and the angular-cutoff limit in AMUXY JFA (2012), §3.3.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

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

/-- The six coefficients $1,4,10,20,35,56$ in the quartic Gaussian expansion. -/
private def quarticCoefficient : Fin 6 → ℝ := ![1, 4, 10, 20, 35, 56]
/-- The four signed coefficients $84,-216,189,-56$ of the Gaussian remainder. -/
private def remainderCoefficient : Fin 4 → ℝ := ![84, -216, 189, -56]

/-- The partner Maxwellian exponent $(6-i)/20$ in the quartic term. -/
private def quarticStarPower (i : Fin 6) : ℝ := (6 - (i : ℕ) : ℝ) / 20
/-- The test Maxwellian exponent $i/20$ in the quartic term. -/
private def quarticTestPower (i : Fin 6) : ℝ := (i : ℕ) / 20
/-- The input Maxwellian exponent $(4-i)/20$ in the remainder term. -/
private def remainderInputPower (i : Fin 4) : ℝ := (4 - (i : ℕ) : ℝ) / 20
/-- The test Maxwellian exponent $(2+2i)/20$ in the remainder term. -/
private def remainderTestPower (i : Fin 4) : ℝ := (2 + 2 * (i : ℕ) : ℝ) / 20

/-- The quartic Gaussian difference factor of the collision integrand. -/
private def quarticGaussian (i : Fin 6) (p : P) : ℝ :=
  (M p.1 ^ (1 / 20 : ℝ) - M p.2 ^ (1 / 20 : ℝ)) ^ 4 *
    M p.2 ^ quarticStarPower i * M p.1 ^ quarticTestPower i

/-- The product of input and test Maxwellian powers in the indexed remainder term. -/
private def remainderGaussian (i : Fin 4) (p : P) : ℝ :=
  M p.1 ^ remainderInputPower i * M p.2 ^ remainderInputPower i *
    M p.1 ^ remainderTestPower i

/-- `(M v ^ (1 / 20 : ℝ)) ^ n` equals `M v ^ ((n : ℝ) / 20)`. -/
private theorem maxwellian_rpow_nat (v : V) (n : ℕ) :
    (M v ^ (1 / 20 : ℝ)) ^ n = M v ^ ((n : ℝ) / 20) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos _).le]
  congr 1
  ring

/-- `quarticGaussian i p` equals `(M p.1 ^ (1 / 20 : ℝ) - M p.2 ^ (1 / 20 : ℝ)) ^ 4 * (M p.2 ^ (1
/ 20 : ℝ)) ^ (6 - (i : ℕ)) * (M p.1 ^ (1 / 20 : ℝ)) ^ (i : ℕ)`. -/
private theorem quarticGaussian_eq_monomial (i : Fin 6) (p : P) :
    quarticGaussian i p = (M p.1 ^ (1 / 20 : ℝ) - M p.2 ^ (1 / 20 : ℝ)) ^ 4 *
      (M p.2 ^ (1 / 20 : ℝ)) ^ (6 - (i : ℕ)) * (M p.1 ^ (1 / 20 : ℝ)) ^ (i : ℕ) := by
  rw [maxwellian_rpow_nat, maxwellian_rpow_nat]
  unfold quarticGaussian quarticStarPower quarticTestPower
  rw [Nat.cast_sub (Nat.le_of_lt i.isLt)]
  norm_num

/-- `remainderGaussian i p` equals `(M p.2 ^ (1 / 20 : ℝ) * M p.1 ^ (1 / 20 : ℝ)) ^ (4 - (i : ℕ))
* (M p.1 ^ (1 / 20 : ℝ)) ^ (2 + 2 * (i : ℕ))`. -/
private theorem remainderGaussian_eq_monomial (i : Fin 4) (p : P) :
    remainderGaussian i p = (M p.2 ^ (1 / 20 : ℝ) * M p.1 ^ (1 / 20 : ℝ)) ^ (4 - (i : ℕ)) *
      (M p.1 ^ (1 / 20 : ℝ)) ^ (2 + 2 * (i : ℕ)) := by
  rw [mul_pow, maxwellian_rpow_nat, maxwellian_rpow_nat, maxwellian_rpow_nat]
  unfold remainderGaussian remainderInputPower remainderTestPower
  rw [Nat.cast_sub (Nat.le_of_lt i.isLt), Nat.cast_add, Nat.cast_mul]
  norm_num
  ring_nf
  simp

/-- The square root of `M p.2` equals `(∑ i, quarticCoefficient i * quarticGaussian i p) + ∑ i,
remainderCoefficient i * remainderGaussian i p`. -/
private theorem sqrt_maxwellian_eq_sum_gaussians (p : P) :
    Real.sqrt (M p.2) =
      (∑ i, quarticCoefficient i * quarticGaussian i p) +
        ∑ i, remainderCoefficient i * remainderGaussian i p := by
  rw [sqrt_stdMaxwellian_eq_quartic_difference_add p.1 p.2]
  simp [quarticGaussian_eq_monomial, remainderGaussian_eq_monomial, quarticCoefficient,
    remainderCoefficient, Fin.sum_univ_succ]
  ring

/-- `quarticGaussian i` is measurable. -/
private theorem measurable_quarticGaussian (i : Fin 6) : Measurable (quarticGaussian i) := by
  unfold quarticGaussian
  simp only [stdMaxwellian_def]
  fun_prop

/-- `remainderGaussian i` is measurable. -/
private theorem measurable_remainderGaussian (i : Fin 4) : Measurable (remainderGaussian i) := by
  unfold remainderGaussian
  simp only [stdMaxwellian_def]
  fun_prop

/-- If `0 ≤ c`, then there exists `U : 𝓢(V, ℝ)` such that for every `v : V`, `U v` equals `M v ^ c
* u v`. -/
private theorem gaussianPower_mul_schwartz (c : ℝ) (hc : 0 ≤ c) (u : 𝓢(V, ℝ)) :
    ∃ U : 𝓢(V, ℝ), ∀ v : V, U v = M v ^ c * u v := by
  rcases hc.eq_or_lt with rfl | hc
  · exact ⟨u, by simp⟩
  · let m := (stdMaxwellianPowerSchwartz 3 c hc).postcompCLM Complex.reCLM
    refine ⟨SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) u, fun v => ?_⟩
    rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth]
    simp [m, smul_eq_mul]

/-- The Maxwellian powers in the quartic Gaussian factors act boundedly on the nonisotropic energy
under the kernel hypotheses. -/
private theorem exists_quarticGaussian_test_energy_le
    (K : CollisionKernel 3) {s γ b₀ c : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hγ : -3 < γ) (hc : 0 ≤ c)
    (hb₀ : 0 < b₀) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ u : V → ℝ, Measurable u →
      nonIsotropicEnergy K (fun v => M v ^ c * u v) ≤ D * nonIsotropicEnergy K u := by
  rcases hc.eq_or_lt with rfl | hc
  · exact ⟨1, by simp, by simp⟩
  obtain ⟨C, hC, a, ha, haπ, b, hb', hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  exact hC.exists_nonIsotropicEnergy_mul_stdMaxwellian_rpow_le_of_lower
    (by decide) hs.le hs' (by linarith : -(3 : ℝ) < γ + 2 * s) hkm hk hc ha haπ hb' hlo

/-- The product of the perturbation input difference and the incoming-outgoing test difference is
integrable under the stated collision energy bounds. -/
private theorem integrable_perturbationInputDifference_mul_collisionPairSub
    (J : CollisionKernel 3) (hj : Measurable J.kin) (hb : Measurable J.ang)
    (f g : 𝓢(V, ℝ)) (hi : Integrable (fun x : Z => f x.1.2 * g x.1.1) J.collisionMeasure)
    {T : P → ℝ} (hT : Measurable T) {A : ℝ} (hA : ∀ p : P, ‖T p‖ ≤ A) :
    Integrable (fun x : Z => perturbationInputDifference f g (collisionPair x) *
      (T (collisionPair x).1 - T (collisionPair x).2)) J.collisionMeasure := by
  let W (p : P × P) := f p.1.2 * g p.1.1
  have hW : Measurable W := by unfold W; fun_prop
  have hi' : Integrable (fun x : Z => W (collisionPair x).swap) J.collisionMeasure :=
    (integrable_comp_collisionPair_iff J hj hb hW.stronglyMeasurable).mp hi
  have hd : Measurable (fun p : P × P => T p.1 - T p.2) :=
    (hT.comp measurable_fst).sub (hT.comp measurable_snd)
  have hd' := hd.comp (continuous_collisionPair (d := 3)).measurable
  exact (hi'.sub hi).mul_bdd hd'.aestronglyMeasurable
    (ae_of_all _ fun x => (norm_sub_le _ _).trans (add_le_add (hA _) (hA _)))

/-- There exists `C : ℝ` such that for every `p : P`, the norm of `quarticGaussian i p` is bounded
above by `C`. -/
private theorem exists_bound_quarticGaussian (i : Fin 6) :
    ∃ C : ℝ, ∀ p : P, ‖quarticGaussian i p‖ ≤ C := by
  have hb : 0 < quarticStarPower i := by
    dsimp [quarticStarPower]
    have hi : (i : ℕ) < 6 := i.isLt
    exact div_pos (sub_pos.mpr (by exact_mod_cast hi)) (by norm_num)
  have hc : 0 ≤ quarticTestPower i := by unfold quarticTestPower; positivity
  obtain ⟨A, hA, hdiff⟩ := exists_abs_stdMaxwellian_rpow_sub_le_min (d := 3)
    (show (0 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨B, hB, hBv⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le 3 0 hb
  let C : ℝ := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ quarticTestPower i
  refine ⟨A ^ 4 * B * C, fun p => ?_⟩
  have hB' : M p.2 ^ quarticStarPower i ≤ B := by simpa using hBv 0 p.2
  have hC' : M p.1 ^ quarticTestPower i ≤ C := by
    apply Real.rpow_le_rpow (stdMaxwellian_pos _).le _ hc
    rw [stdMaxwellian_def]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖p.1‖]))
  have hD := (hdiff p.2 p.1).trans
    (mul_le_of_le_one_right hA (min_le_right _ _))
  unfold quarticGaussian
  rw [Real.norm_of_nonneg (by
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg
      (stdMaxwellian_pos _).le _)) (Real.rpow_nonneg (stdMaxwellian_pos _).le _))]
  have hD' : (M p.1 ^ (1 / 20 : ℝ) - M p.2 ^ (1 / 20 : ℝ)) ^ 4 ≤ A ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hD 4
    simpa only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs] using h
  have hM₀ (v : V) (r : ℝ) : 0 ≤ M v ^ r := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  exact mul_le_mul (mul_le_mul hD' hB' (hM₀ _ _) (by positivity)) hC' (hM₀ _ _)
    (by positivity)

/-- There exists `C : ℝ` such that for every `p : P`, the norm of `remainderGaussian i p` is
bounded above by `C`. -/
private theorem exists_bound_remainderGaussian (i : Fin 4) :
    ∃ C : ℝ, ∀ p : P, ‖remainderGaussian i p‖ ≤ C := by
  have hb : 0 < remainderInputPower i := by
    dsimp [remainderInputPower]
    have hi : (i : ℕ) < 4 := i.isLt
    exact div_pos (sub_pos.mpr (by exact_mod_cast hi)) (by norm_num)
  have hc : 0 < remainderTestPower i := by unfold remainderTestPower; positivity
  obtain ⟨A, hA, hAv⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le 3 0 hb
  obtain ⟨B, hB, hBv⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le 3 0 hc
  have hA' (v : V) : M v ^ remainderInputPower i ≤ A := by simpa using hAv 0 v
  have hB' (v : V) : M v ^ remainderTestPower i ≤ B := by simpa using hBv 0 v
  refine ⟨A * A * B, fun p => ?_⟩
  have hM₀ (v : V) (r : ℝ) : 0 ≤ M v ^ r := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  unfold remainderGaussian
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hM₀ _ _) (hM₀ _ _)) (hM₀ _ _))]
  exact mul_le_mul (mul_le_mul (hA' _) (hA' _) (hM₀ _ _) hA) (hB' _) (hM₀ _ _)
    (mul_nonneg hA hA)

/-- The symmetric cutoff perturbation pairing splits into a finite sum of quartic Gaussian terms
and a finite remainder. -/
private theorem cutoff_symmetricPerturbationPairing_eq_sum
    (J : CollisionKernel 3) (hj : Measurable J.kin) (hb : Measurable J.ang)
    (f g u : 𝓢(V, ℝ)) (hI : Integrable (fun x : Z => f x.1.2 * g x.1.1) J.collisionMeasure) :
    let Δ (x : Z) := perturbationInputDifference f g (collisionPair x)
    let T (a : P → ℝ) (p : P) := a p * u p.1
    let pair (a : P → ℝ) : ℝ := (1 / 2 : ℝ) * ∫ x : Z, Δ x *
      (T a (collisionPair x).1 - T a (collisionPair x).2) ∂J.collisionMeasure
    symmetricPerturbationPairing J f g u =
      (∑ i, quarticCoefficient i * pair (quarticGaussian i)) +
        ∑ i, remainderCoefficient i * pair (remainderGaussian i) := by
  intro Δ T pair
  let integrand (a : P → ℝ) (x : Z) := Δ x *
    (T a (collisionPair x).1 - T a (collisionPair x).2)
  have h (a : P → ℝ) (ha : Measurable a) (C : ℝ) (hC : ∀ p : P, ‖a p‖ ≤ C) :
      Integrable (integrand a) J.collisionMeasure := by
    have hT : Measurable (T a) := ha.mul (u.continuous.measurable.comp measurable_fst)
    have hu (p : P) : ‖u p.1‖ ≤ SchwartzMap.seminorm ℝ 0 0 u :=
      SchwartzMap.norm_le_seminorm ℝ u _
    exact integrable_perturbationInputDifference_mul_collisionPairSub J hj hb f g hI hT
      (fun p => by
        unfold T
        rw [norm_mul]
        exact mul_le_mul (hC _) (hu _) (norm_nonneg _) ((norm_nonneg (a p)).trans (hC _)))
  have hq (i : Fin 6) : Integrable (integrand (quarticGaussian i)) J.collisionMeasure := by
    obtain ⟨C, hC⟩ := exists_bound_quarticGaussian i
    exact h _ (measurable_quarticGaussian i) C hC
  have hr (i : Fin 4) : Integrable (integrand (remainderGaussian i)) J.collisionMeasure := by
    obtain ⟨C, hC⟩ := exists_bound_remainderGaussian i
    exact h _ (measurable_remainderGaussian i) C hC
  have hpoint (x : Z) :
      Δ x * (perturbationTest u (collisionPair x).1 - perturbationTest u (collisionPair x).2) =
        (∑ i, quarticCoefficient i * integrand (quarticGaussian i) x) +
          ∑ i, remainderCoefficient i * integrand (remainderGaussian i) x := by
    unfold perturbationTest
    dsimp only
    rw [sqrt_maxwellian_eq_sum_gaussians (collisionPair x).1,
      sqrt_maxwellian_eq_sum_gaussians (collisionPair x).2]
    simp only [T, integrand, add_mul, mul_sub, mul_add, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_sub_distrib]
    simp only [mul_assoc, mul_comm]
    ring
  change (1 / 2 : ℝ) * (∫ x : Z, Δ x *
    (perturbationTest u (collisionPair x).1 - perturbationTest u (collisionPair x).2)
      ∂J.collisionMeasure) = _
  simp_rw [hpoint]
  rw [integral_add (integrable_finsetSum _ fun i _ => (hq i).const_mul _)
      (integrable_finsetSum _ fun i _ => (hr i).const_mul _),
    integral_finsetSum _ (fun i _ => (hq i).const_mul _),
    integral_finsetSum _ (fun i _ => (hr i).const_mul _), mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [pair, integrand, integral_const_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

private theorem tendsto_remainderGaussian_pairing
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (hC : HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ : -3 < γ) (hkm : Measurable K.kin)
    (hk : ∀ r ≥ 0, K.kin r = r ^ γ) (i : Fin 4)
    (hr : 0 < remainderInputPower i) (ht : 0 < remainderTestPower i) (f g u : 𝓢(V, ℝ)) :
    let T (a : P → ℝ) (p : P) := a p * u p.1
    let F (a : P → ℝ) (p : P × P) := perturbationInputDifference f g p * (T a p.1 - T a p.2)
    let pair (J : CollisionKernel 3) (a : P → ℝ) : ℝ :=
      (1 / 2 : ℝ) * ∫ x : Z, F a (collisionPair x) ∂J.collisionMeasure
    let Q := signedWeakCollision K K.kin (fun v => M v ^ remainderInputPower i * f v)
      (fun v => M v ^ remainderInputPower i * g v)
      (SchwartzMap.smulLeftCLM ℂ (stdMaxwellianPowerSchwartz 3 _ ht : V → ℂ)
        (u.postcompCLM Complex.ofRealCLM))
    Tendsto (fun ε => (pair (K.angularTruncation ε) (remainderGaussian i) : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 Q) := by
  intro T F pair Q
  obtain ⟨U, hU⟩ := gaussianPower_mul_schwartz _ ht.le u
  have hT (p : P) : M p.1 ^ remainderInputPower i * M p.2 ^ remainderInputPower i *
      U p.1 = T (remainderGaussian i) p := by
    unfold T remainderGaussian
    rw [hU]
    ring
  have hU' : U.postcompCLM Complex.ofRealCLM =
      SchwartzMap.smulLeftCLM ℂ (stdMaxwellianPowerSchwartz 3 _ ht : V → ℂ)
        (u.postcompCLM Complex.ofRealCLM) := by
    ext v
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (stdMaxwellianPowerSchwartz 3 _ ht).hasTemperateGrowth]
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, hU,
      Complex.ofReal_mul, stdMaxwellianPowerSchwartz_apply, smul_eq_mul]
  have hl := hC.tendsto_integral_gaussian_collision_angularTruncation hs hs' hγ hkm hk hr
    f g U
  simp_rw [hT, hU'] at hl
  exact hl

private theorem exists_quarticGaussian_integrand_bound
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let β := γ + 2 * s
    let S (f g : V → ℝ) := L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
      min (L 0 f * L β g) (L β f * L 0 g)
    ∃ C : Fin 6 → ℝ≥0∞, (∀ i, C i ≠ ⊤) ∧ ∀ (i : Fin 6) (f g u : 𝓢(V, ℝ)),
      S f g ≠ ⊤ → nonIsotropicEnergy K u ≠ ⊤ →
      let T (p : P) := quarticGaussian i p * u p.1
      let F (p : P × P) := perturbationInputDifference f g p * (T p.1 - T p.2)
      Integrable (fun x : Z => F (collisionPair x)) K.collisionMeasure ∧
        (∫⁻ x : Z, ‖F (collisionPair x)‖ₑ ∂K.collisionMeasure) ≤
          C i * (S f g) ^ (1 / 2 : ℝ) * (nonIsotropicEnergy K u) ^ (1 / 2 : ℝ) := by
  classical
  intro L β S
  have hq (i : Fin 6) : 0 < quarticStarPower i / 2 := by
    dsimp [quarticStarPower]
    have hi : (i : ℕ) < 6 := i.isLt
    exact div_pos (div_pos (sub_pos.mpr (by exact_mod_cast hi)) (by norm_num)) (by norm_num)
  have hp (i : Fin 6) : 0 ≤ quarticTestPower i := by unfold quarticTestPower; positivity
  choose D₀ hD₀ H₀ using fun i =>
    exists_lintegral_enorm_quartic_collision_le K hs hs' hγ hb₀ hfwd hb hmass hkm hk hasymp
      (show (0 : ℝ) < 1 / 20 by norm_num) (hq i)
  choose E hE HE using fun i =>
    exists_quarticGaussian_test_energy_le K hs hs' hγ (hp i) hb₀ hb hmass hkm hk hasymp
  let C (i : Fin 6) := D₀ i * E i ^ (1 / 2 : ℝ)
  have hC (i : Fin 6) : C i ≠ ⊤ := ENNReal.mul_ne_top (hD₀ i)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hE i))
  refine ⟨C, hC, fun i f g u hfg hu => ?_⟩
  let Δ (p : P × P) := perturbationInputDifference f g p
  let T (a : P → ℝ) (p : P) := a p * u p.1
  let F (a : P → ℝ) (p : P × P) := Δ p * (T a p.1 - T a p.2)
  let Sq := S f g ^ (1 / 2 : ℝ)
  let Uq := (nonIsotropicEnergy K u) ^ (1 / 2 : ℝ)
  have hSq : Sq ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfg).ne
  have hUq : Uq ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hu).ne
  have hbnd :
      (∫⁻ x : Z, ‖F (quarticGaussian i) (collisionPair x)‖ₑ ∂K.collisionMeasure) ≤
        D₀ i * E i ^ (1 / 2 : ℝ) * Sq * Uq := by
    obtain ⟨U, hU⟩ := gaussianPower_mul_schwartz _ (hp i) u
    have hEq (p : P) :
        (M p.1 ^ (1 / 20 : ℝ) - M p.2 ^ (1 / 20 : ℝ)) ^ 4 *
          M p.2 ^ (quarticStarPower i / 2) * (M p.2 ^ (quarticStarPower i / 2) * U p.1) =
          T (quarticGaussian i) p := by
      unfold T quarticGaussian
      rw [hU]
      have hsq : M p.2 ^ (quarticStarPower i / 2) * M p.2 ^ (quarticStarPower i / 2) =
          M p.2 ^ quarticStarPower i := by
        rw [← Real.rpow_add (stdMaxwellian_pos _), add_halves]
      rw [← hsq]
      ring
    have hbnd := H₀ i f g U
    dsimp only at hbnd
    simp_rw [hEq] at hbnd
    refine hbnd.trans ?_
    have h := HE i u u.continuous.measurable
    rw [← funext hU] at h
    have h' := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h'
    refine (mul_le_mul_right h' (D₀ i * Sq)).trans_eq ?_
    dsimp only [Uq]
    ac_rfl
  have hInt : Integrable (fun x : Z => F (quarticGaussian i) (collisionPair x))
      K.collisionMeasure := by
    have hΔ : Measurable Δ := by unfold Δ perturbationInputDifference; fun_prop
    have hT : Measurable (T (quarticGaussian i)) :=
      (measurable_quarticGaussian i).mul (u.continuous.measurable.comp measurable_fst)
    have hF : Measurable (fun p : P × P => F (quarticGaussian i) p) :=
      hΔ.mul ((hT.comp measurable_fst).sub (hT.comp measurable_snd))
    refine ⟨(hF.comp continuous_collisionPair.measurable).aestronglyMeasurable, ?_⟩
    apply hasFiniteIntegral_iff_enorm.mpr
    have hE' : E i ^ (1 / 2 : ℝ) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hE i)).ne
    exact hbnd.trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (hD₀ i) hE') hSq) hUq))
  exact ⟨hInt, hbnd⟩

private theorem enorm_half_integral_coefficient_le (c : ℝ) {μ : Measure Z} {q : Z → ℝ}
    {A X Y : ℝ≥0∞} (h : (∫⁻ x, ‖q x‖ₑ ∂μ) ≤ A * X * Y) :
    ‖(c : ℂ) * ((((1 / 2 : ℝ) * ∫ x, q x ∂μ) : ℝ) : ℂ)‖ₑ ≤
      ENNReal.ofReal |c| * A * X * Y := by
  have hhalf : ‖(1 / 2 : ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
    norm_num
  rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ofReal_norm,
    Complex.norm_real, ofReal_norm, enorm_mul]
  have hb := (mul_le_of_le_one_left' hhalf).trans ((enorm_integral_le_lintegral_enorm _).trans h)
  exact (mul_le_mul_right hb _).trans_eq (by ac_rfl)

/-- AMUXY JFA (2012), Theorem 1.2, on the real Schwartz core with finite
energy. The perturbative pairing is the limit of its angular truncations.
The three input terms are grouped in squared form before the square root. -/
theorem exists_tendsto_symmetricPerturbationPairing_and_enorm_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let β := γ + 2 * s
    let S (f g : V → ℝ) := L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
      min (L 0 f * L β g) (L β f * L 0 g)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (f g u : 𝓢(V, ℝ)),
      S f g ≠ ⊤ → nonIsotropicEnergy K u ≠ ⊤ → ∃ p : ℝ,
        Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) f g u)
          (𝓝[>] (0 : ℝ)) (𝓝 p) ∧
        ‖p‖ₑ ≤ D * (S f g) ^ (1 / 2 : ℝ) * (nonIsotropicEnergy K u) ^ (1 / 2 : ℝ) := by
  classical
  intro L β S
  obtain ⟨C₀, hC₀, hQuartic⟩ :=
    exists_quarticGaussian_integrand_bound K hs hs' hγ hb₀ hfwd hb hmass hkm hk hasymp
  have hr (i : Fin 4) : 0 < remainderInputPower i := by
    dsimp [remainderInputPower]
    have hi : (i : ℕ) < 4 := i.isLt
    exact div_pos (sub_pos.mpr (by exact_mod_cast hi)) (by norm_num)
  have ht (i : Fin 4) : 0 < remainderTestPower i := by unfold remainderTestPower; positivity
  choose D₁ hD₁ H₁ using fun i =>
    exists_enorm_signedWeakCollision_maxwellianPower_le K hs hs' hγ hβ hb₀ hfwd hb hmass
      hkm hk hasymp (hr i) (ht i)
  let A (i : Fin 6) := ENNReal.ofReal |quarticCoefficient i| * C₀ i
  let B (i : Fin 4) := ENNReal.ofReal |remainderCoefficient i| * D₁ i
  have hA (i : Fin 6) : A i ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hC₀ i)
  have hB (i : Fin 4) : B i ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hD₁ i)
  have hSumA : (∑ i, A i) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => hA i
  have hSumB : (∑ i, B i) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => hB i
  refine ⟨(∑ i, A i) + ∑ i, B i, ENNReal.add_ne_top.mpr ⟨hSumA, hSumB⟩,
    fun f g u hfg hu => ?_⟩
  let Δ (p : P × P) := perturbationInputDifference f g p
  let T (a : P → ℝ) (p : P) := a p * u p.1
  let F (a : P → ℝ) (p : P × P) := Δ p * (T a p.1 - T a p.2)
  let pair (J : CollisionKernel 3) (a : P → ℝ) : ℝ :=
    (1 / 2 : ℝ) * ∫ x : Z, F a (collisionPair x) ∂J.collisionMeasure
  let Sq := S f g ^ (1 / 2 : ℝ)
  let Uq := (nonIsotropicEnergy K u) ^ (1 / 2 : ℝ)
  have hbnd (i : Fin 6) :
      (∫⁻ x : Z, ‖F (quarticGaussian i) (collisionPair x)‖ₑ ∂K.collisionMeasure) ≤
        C₀ i * Sq * Uq := (hQuartic i f g u hfg hu).2
  have hInt (i : Fin 6) := (hQuartic i f g u hfg hu).1
  let Q (i : Fin 4) := signedWeakCollision K K.kin (fun v => M v ^ remainderInputPower i * f v)
    (fun v => M v ^ remainderInputPower i * g v)
    (SchwartzMap.smulLeftCLM ℂ (stdMaxwellianPowerSchwartz 3 _ (ht i) : V → ℂ)
      (u.postcompCLM Complex.ofRealCLM))
  obtain ⟨C, hC, _⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  have hQ (i : Fin 4) : Tendsto
      (fun ε => (pair (K.angularTruncation ε) (remainderGaussian i) : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (Q i)) :=
    tendsto_remainderGaussian_pairing hC hs hs' hγ hkm hk i (hr i) (ht i) f g u
  have hP (i : Fin 6) : Tendsto
      (fun ε => (pair (K.angularTruncation ε) (quarticGaussian i) : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (pair K (quarticGaussian i) : ℂ)) := by
    have hi := hInt i
    change Integrable (fun x : Z => F (quarticGaussian i) (collisionPair x))
      K.collisionMeasure at hi
    have hl := tendsto_integral_collisionPair_angularTruncation K hkm hb
      (D := F (quarticGaussian i)) (fun p => by simp [F]) hi
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hl.const_mul _)
  let p : ℂ := (∑ i, (quarticCoefficient i : ℂ) * (pair K (quarticGaussian i) : ℂ)) +
    ∑ i, (remainderCoefficient i : ℂ) * Q i
  have hl : Tendsto (fun ε => (symmetricPerturbationPairing (K.angularTruncation ε) f g u : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hleft := tendsto_finsetSum Finset.univ fun i _ =>
      (hP i).const_mul (quarticCoefficient i : ℂ)
    have hright := tendsto_finsetSum Finset.univ fun i _ =>
      (hQ i).const_mul (remainderCoefficient i : ℂ)
    refine (hleft.add hright).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨C, hC, _⟩ :=
      exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
    have hd (r : ℝ) (hr : 0 ≤ r) : K.kin r ≤ 1 * r ^ γ := by rw [one_mul, hk r hr]
    have hi := hC.integrable_incoming_schwartz_angularTruncation (by decide)
      (by simpa using hγ) hkm zero_le_one hd hε f g
    rw [cutoff_symmetricPerturbationPairing_eq_sum (K.angularTruncation ε) hkm
      (K.measurable_angularTruncation_ang hb ε) f g u hi]
    change _ = (((∑ i, quarticCoefficient i * pair (K.angularTruncation ε) (quarticGaussian i)) +
      ∑ i, remainderCoefficient i * pair (K.angularTruncation ε) (remainderGaussian i) : ℝ) : ℂ)
    push_cast
    rfl
  refine ⟨p.re, ?_, ?_⟩
  · exact (Complex.continuous_re.continuousAt.tendsto.comp hl).congr fun _ => Complex.ofReal_re _
  have hRe : ‖p.re‖ₑ ≤ ‖p‖ₑ := by
    simp only [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
  refine hRe.trans ((enorm_add_le _ _).trans ?_)
  have h₀ (i : Fin 6) : ‖(quarticCoefficient i : ℂ) * (pair K (quarticGaussian i) : ℂ)‖ₑ ≤
      A i * Sq * Uq :=
    enorm_half_integral_coefficient_le (quarticCoefficient i) (hbnd i)
  have h₁ (i : Fin 4) : ‖(remainderCoefficient i : ℂ) * Q i‖ₑ ≤ B i * Sq * Uq := by
    rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_right (H₁ i f g u) _).trans_eq (by unfold B Sq Uq; rw [← mul_assoc,
      ← mul_assoc])
  refine (add_le_add ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h₀ i))
    ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h₁ i))).trans_eq ?_
  simp only [← Finset.sum_mul, ← add_mul, Sq, Uq]

/-- The $L^2$ seminorm of `fun v => bracket v ^ a * f v` for `volume` equals `(∫⁻ v : V,
ENNReal.ofReal (bracket v ^ (2 * a) * f v ^ 2)) ^ (1 / 2 : ℝ)`. -/
theorem eLpNorm_two_bracket_mul_eq (a : ℝ) (f : V → ℝ) :
    eLpNormWithoutMeasurability (fun v => bracket v ^ a * f v) 2 volume =
      (∫⁻ v : V, ENNReal.ofReal (bracket v ^ (2 * a) * f v ^ 2)) ^ (1 / 2 : ℝ) := by
  rw [eLpNormWithoutMeasurability_eq_lintegral (by norm_num) (by norm_num)]
  norm_num
  congr 1
  apply lintegral_congr
  intro v
  rw [← enorm_mul, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
  congr 2
  norm_num
  ring

/-- The weighted-square identity for an a.e. strongly measurable velocity profile. -/
theorem eLpNorm_two_bracket_mul_eq_of_aestronglyMeasurable (a : ℝ) {f : V → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun v => bracket v ^ a * f v) 2 volume =
      (∫⁻ v : V, ENNReal.ofReal (bracket v ^ (2 * a) * f v ^ 2)) ^ (1 / 2 : ℝ) := by
  have hm : AEStronglyMeasurable (fun v => bracket v ^ a * f v) volume :=
    (contDiff_bracket_rpow (E := V) a).continuous.aestronglyMeasurable.mul hf
  rw [← eLpNormWithoutMeasurability_eq hm, eLpNorm_two_bracket_mul_eq]

/-- Theorem 1.2 of AMUXY JFA (2012) on the finite-energy real Schwartz
core, with the three input terms in the same norm form as in the paper. -/
theorem exists_tendsto_symmetricPerturbationPairing_and_enorm_le_weighted
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkm : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let β := γ + 2 * s
    let S (f g : V → ℝ) := L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
      min (L 0 f * L β g) (L β f * L 0 g)
    let N (f : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume
    let J (f : V → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (f g u : 𝓢(V, ℝ)),
      S f g ≠ ⊤ → nonIsotropicEnergy K u ≠ ⊤ → ∃ p : ℝ,
        Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) f g u)
          (𝓝[>] (0 : ℝ)) (𝓝 p) ∧
        ‖p‖ₑ ≤ D * (N f * J g + N g * J f +
          min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume)) * J u := by
  intro L β S N J
  obtain ⟨D, hD, h⟩ := exists_tendsto_symmetricPerturbationPairing_and_enorm_le K
    hs hs' hγ hβ hb₀ hfwd hb hmass hkm hk hasymp
  let A : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 / 2 : ℝ)
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)
  have hA₁ : 1 ≤ A := ENNReal.one_le_rpow (by norm_num) (by norm_num)
  refine ⟨D * (A * A), by finiteness, fun f g u hfg hu => ?_⟩
  obtain ⟨p, hp, hbound⟩ := h f g u hfg hu
  refine ⟨p, hp, hbound.trans ?_⟩
  let x := L β f * nonIsotropicEnergy K g
  let y := L β g * nonIsotropicEnergy K f
  let z := min (L 0 f * L β g) (L β f * L 0 g)
  have hadd (a b : ℝ≥0∞) : (a + b) ^ (1 / 2 : ℝ) ≤ A * (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) :=
    ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ (by norm_num)
  have h₀ : S f g ^ (1 / 2 : ℝ) ≤
      (A * A) * (x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ) + z ^ (1 / 2 : ℝ)) := by
    change (x + y + z) ^ (1 / 2 : ℝ) ≤ _
    refine (hadd (x + y) z).trans ?_
    rw [mul_assoc A]
    apply mul_le_mul_right _ A
    rw [mul_add]
    exact add_le_add (hadd x y) (le_mul_of_one_le_left' hA₁)
  have hN (f : 𝓢(V, ℝ)) : L β f ^ (1 / 2 : ℝ) = N f := by
    unfold N L
    rw [eLpNorm_two_bracket_mul_eq_of_aestronglyMeasurable _ f.continuous.aestronglyMeasurable,
      show 2 * (s + γ / 2) = β by dsimp [β]; ring]
  have hL (f : 𝓢(V, ℝ)) : L 0 f ^ (1 / 2 : ℝ) = eLpNorm f 2 volume := by
    simpa only [mul_zero, Real.rpow_zero, one_mul, L] using
      (eLpNorm_two_bracket_mul_eq_of_aestronglyMeasurable 0 f.continuous.aestronglyMeasurable).symm
  have hz : z ^ (1 / 2 : ℝ) =
      (min ((L 0 f * L β g) ^ (1 / 2 : ℝ)) ((L β f * L 0 g) ^ (1 / 2 : ℝ))) := by
    dsimp only [z]
    rcases le_total (L 0 f * L β g) (L β f * L 0 g) with h | h
    · rw [min_eq_left h, min_eq_left (ENNReal.rpow_le_rpow h (by norm_num))]
    · rw [min_eq_right h, min_eq_right (ENNReal.rpow_le_rpow h (by norm_num))]
  dsimp only [x, y] at h₀
  rw [hz, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h₀
  simp only [hN, hL] at h₀
  refine (mul_le_mul_left (mul_le_mul_right h₀ D) _).trans_eq ?_
  rw [← mul_assoc D]

/-- The finite-energy Schwartz estimate in the paper's norms. The kinetic
power is specified at positive relative speeds, since the diagonal has
zero collision measure. -/
theorem exists_tendsto_symmetricPerturbationPairing_weighted_of_kineticPower
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    let L (b : ℝ) (f : V → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    let β := γ + 2 * s
    let S (f g : V → ℝ) := L β f * nonIsotropicEnergy K g + L β g * nonIsotropicEnergy K f +
      min (L 0 f * L β g) (L β f * L 0 g)
    let N (f : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume
    let J (f : V → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (f g u : 𝓢(V, ℝ)),
      S f g ≠ ⊤ → nonIsotropicEnergy K u ≠ ⊤ → ∃ p : ℝ,
        Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) f g u)
          (𝓝[>] (0 : ℝ)) (𝓝 p) ∧
        ‖p‖ₑ ≤ D * (N f * J g + N g * J f +
          min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume)) * J u := by
  let R : CollisionKernel 3 :=
    ⟨fun r => |r| ^ γ, K.ang, fun r => Real.rpow_nonneg (abs_nonneg r) _, K.ang_nonneg⟩
  have hr (r : ℝ) (hr : 0 ≤ r) : R.kin r = r ^ γ := by simp [R, abs_of_nonneg hr]
  have hkm : Measurable R.kin := continuous_abs.measurable.pow_const _
  have hkin (r : ℝ) (hr' : 0 < r) : K.kin r = R.kin r := (hk r hr').trans (hr r hr'.le).symm
  have hmeas : K.collisionMeasure = R.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos hkin rfl
  have hcut (ε : ℝ) : (K.angularTruncation ε).collisionMeasure =
      (R.angularTruncation ε).collisionMeasure := collisionMeasure_congr_kin_of_pos hkin rfl
  have hE (f : V → ℝ) : nonIsotropicEnergy K f = nonIsotropicEnergy R f := by
    unfold nonIsotropicEnergy
    rw [hmeas]
  have hp (ε : ℝ) (f g h : V → ℝ) :
      symmetricPerturbationPairing (K.angularTruncation ε) f g h =
        symmetricPerturbationPairing (R.angularTruncation ε) f g h := by
    unfold symmetricPerturbationPairing
    rw [hcut]
  simpa only [hE, hp] using
    exists_tendsto_symmetricPerturbationPairing_and_enorm_le_weighted R
      hs hs' hγ hβ hb₀ hfwd hb hmass hkm hr hasymp

/-- The product of perturbation tests is integrable against the angularly truncated collision
measure. -/
private theorem integrable_angularTruncation_perturbationProduct
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hγ : -3 < γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {ε : ℝ} (hε : 0 < ε) (f g u : 𝓢(V, ℝ)) :
    Integrable (fun x : Z => perturbationInputDifference f g (collisionPair x) *
      (perturbationTest u (collisionPair x).1 - perturbationTest u (collisionPair x).2))
      (K.angularTruncation ε).collisionMeasure := by
  have hd (r : ℝ) (hr : 0 ≤ r) : K.kin r ≤ 1 * r ^ γ := by rw [one_mul, hkin _ hr]
  have hi := h.integrable_incoming_schwartz_angularTruncation (by decide)
    (by simpa using hγ) hk zero_le_one hd hε f g
  have hM : Continuous (M : V → ℝ) := continuous_maxwellian
  have ht : Measurable (perturbationTest u : P → ℝ) :=
    ((Real.continuous_sqrt.comp hM).measurable.comp measurable_snd).mul
      (u.continuous.measurable.comp measurable_fst)
  let c : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hc : 0 ≤ c := by unfold c; positivity
  refine integrable_perturbationInputDifference_mul_collisionPairSub (K.angularTruncation ε) hk
    (K.measurable_angularTruncation_ang h.measurable_ang ε) f g hi ht
    (A := Real.sqrt c * SchwartzMap.seminorm ℝ 0 0 u) (fun p => ?_)
  have hm : M p.2 ≤ c := by
    rw [stdMaxwellian_def]
    exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖p.2‖]))
  unfold perturbationTest
  dsimp only
  rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (Real.sqrt_le_sqrt hm) (SchwartzMap.norm_le_seminorm ℝ u _)
    (norm_nonneg _) (Real.sqrt_nonneg _)

/-- The difference between two finite-energy Schwartz limits can be
written as the sum obtained by replacing one input at a time. -/
theorem angularPerturbationPairing_sub_eq_sum
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hγ : -3 < γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {f g u f' g' u' : 𝓢(V, ℝ)} {p p' a b c : ℝ}
    (hp : Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) f g u)
      (𝓝[>] (0 : ℝ)) (𝓝 p))
    (hp' : Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) f' g' u')
      (𝓝[>] (0 : ℝ)) (𝓝 p'))
    (ha : Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) (f - f') g u)
      (𝓝[>] (0 : ℝ)) (𝓝 a))
    (hb : Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) f' (g - g') u)
      (𝓝[>] (0 : ℝ)) (𝓝 b))
    (hc : Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) f' g' (u - u'))
      (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    p - p' = a + b + c := by
  refine tendsto_nhds_unique (hp.sub hp') (((ha.add hb).add hc).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let J := K.angularTruncation ε
  let D (f g u : V → ℝ) (x : Z) := perturbationInputDifference f g (collisionPair x) *
    (perturbationTest u (collisionPair x).1 - perturbationTest u (collisionPair x).2)
  have hi₁ : Integrable (D f g u) J.collisionMeasure :=
    integrable_angularTruncation_perturbationProduct h hγ hk hkin hε f g u
  have hi₂ : Integrable (D f' g' u') J.collisionMeasure :=
    integrable_angularTruncation_perturbationProduct h hγ hk hkin hε f' g' u'
  have hi₃ : Integrable (D (f - f') g u) J.collisionMeasure :=
    integrable_angularTruncation_perturbationProduct h hγ hk hkin hε (f - f') g u
  have hi₄ : Integrable (D f' (g - g') u) J.collisionMeasure :=
    integrable_angularTruncation_perturbationProduct h hγ hk hkin hε f' (g - g') u
  have hi₅ : Integrable (D f' g' (u - u')) J.collisionMeasure :=
    integrable_angularTruncation_perturbationProduct h hγ hk hkin hε f' g' (u - u')
  change (1 / 2 : ℝ) * (∫ x, D (f - f') g u x ∂J.collisionMeasure) +
      (1 / 2 : ℝ) * (∫ x, D f' (g - g') u x ∂J.collisionMeasure) +
      (1 / 2 : ℝ) * (∫ x, D f' g' (u - u') x ∂J.collisionMeasure) =
    (1 / 2 : ℝ) * (∫ x, D f g u x ∂J.collisionMeasure) -
      (1 / 2 : ℝ) * (∫ x, D f' g' u' x ∂J.collisionMeasure)
  rw [← mul_add, ← mul_add, ← mul_sub, ← integral_sub hi₁ hi₂, ← integral_add hi₃ hi₄]
  have he := integral_add (hi₃.add hi₄) hi₅
  simp only [Pi.add_apply] at he
  rw [← he]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [D, perturbationInputDifference, perturbationTest, Pi.sub_apply]
  ring

end KineticTheory.Boltzmann.NonCutoff
