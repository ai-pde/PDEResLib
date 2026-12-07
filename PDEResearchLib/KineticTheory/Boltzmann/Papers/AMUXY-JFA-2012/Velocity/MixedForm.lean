import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.AngularLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.DampedCancellation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.MixedCancellation

/-! # Gaussian control of the mixed linearized quadratic form -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : V => Real.sqrt (stdMaxwellian 3 v)
/-- Local notation for `fun (g : V → ℝ) v => Real.exp (-(1 / 160 * ‖v‖ ^ 2)) * g v`. -/
local notation "damp" => fun (g : V → ℝ) v => Real.exp (-(1 / 160 * ‖v‖ ^ 2)) * g v

/-- The Gaussian weighted norm in AMUXY's Lemma 2.15. -/
def mixedGaussianNorm (g : V → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun v => stdMaxwellian 3 v ^ (1 / 103 : ℝ) * g v) 2 volume

/-- `mixedGaussianNorm g ^ 2` equals `weightedVelocityEnergy 0 (fun v => stdMaxwellian 3 v ^ (1 /
103 : ℝ) * g v)`. -/
private theorem mixedGaussianNorm_sq (g : V → ℝ) :
    mixedGaussianNorm g ^ 2 =
      weightedVelocityEnergy 0 (fun v => stdMaxwellian 3 v ^ (1 / 103 : ℝ) * g v) := by
  rw [weightedVelocityEnergy_eq_eLpNorm_sq]
  simp only [zero_div, Real.rpow_zero, one_mul, mixedGaussianNorm]

/-- If `a ≤ b`, then `weightedVelocityEnergy a g` is bounded above by `weightedVelocityEnergy b
g`. -/
private theorem weightedVelocityEnergy_mono (g : V → ℝ) {a b : ℝ} (h : a ≤ b) :
    weightedVelocityEnergy a g ≤ weightedVelocityEnergy b g :=
  lintegral_mono fun _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (bracket_rpow_mono h) (sq_nonneg _))

/-- If `weightedVelocityEnergy γ g ≠ ⊤`, then `mixedGaussianNorm g` is finite. -/
private theorem mixedGaussianNorm_ne_top {γ : ℝ} {g : V → ℝ}
    (h : weightedVelocityEnergy γ g ≠ ⊤) : mixedGaussianNorm g ≠ ⊤ := by
  let f := stdMaxwellianPowerRealSchwartz 3 (1 / 103) (by norm_num)
  let Φ := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ (-γ / 2)) f
  let C := SchwartzMap.seminorm ℝ 0 0 Φ
  have hΦ (v : V) : Φ v = bracket v ^ (-γ / 2) * stdMaxwellian 3 v ^ (1 / 103 : ℝ) := by
    dsimp only [Φ]
    have hw : (fun v : V => bracket v ^ (-γ / 2)).HasTemperateGrowth := by
      simp_rw [bracket_rpow_eq]
      fun_prop
    rw [SchwartzMap.smulLeftCLM_apply_apply hw]
    simp only [f, stdMaxwellianPowerRealSchwartz_apply, smul_eq_mul]
  have hw (v : V) : (stdMaxwellian 3 v ^ (1 / 103 : ℝ) * g v) ^ 2 ≤
      C ^ 2 * (bracket v ^ γ * g v ^ 2) := by
    have he : Φ v * bracket v ^ (γ / 2) * g v =
        stdMaxwellian 3 v ^ (1 / 103 : ℝ) * g v := by
      rw [hΦ]
      calc
        _ = (bracket v ^ (-γ / 2) * bracket v ^ (γ / 2)) *
            stdMaxwellian 3 v ^ (1 / 103 : ℝ) * g v := by ring
        _ = _ := by rw [← Real.rpow_add (bracket_pos v),
          show -γ / 2 + γ / 2 = 0 by ring, Real.rpow_zero, one_mul]
    have hbsq : (bracket v ^ (γ / 2)) ^ (2 : ℕ) = bracket v ^ γ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
      congr 1
      push_cast
      ring
    rw [← he, mul_pow, mul_pow, hbsq, mul_assoc]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq).2 (by
      rw [abs_of_nonneg (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) Φ)]
      exact SchwartzMap.norm_le_seminorm (𝕜 := ℝ) Φ v))
      (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _))
  have hh : mixedGaussianNorm g ^ 2 ≤ ENNReal.ofReal (C ^ 2) * weightedVelocityEnergy γ g := by
    rw [mixedGaussianNorm_sq, weightedVelocityEnergy, weightedVelocityEnergy,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    rw [Real.rpow_zero, one_mul, ← ENNReal.ofReal_mul (sq_nonneg C)]
    exact ENNReal.ofReal_le_ofReal (hw v)
  intro he
  simp only [he, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at hh
  exact (by finiteness : ENNReal.ofReal (C ^ 2) * weightedVelocityEnergy γ g ≠ ⊤)
    (top_le_iff.mp hh)

/-- If `K.kin` is measurable and `K.ang` is measurable, then `exchangeParticleLabels` pushes
`K.collisionMeasure` forward to `K.collisionMeasure`. -/
private theorem measurePreserving_exchange_labels (K : CollisionKernel 3)
    (hk : Measurable K.kin) (hb : Measurable K.ang) :
    MeasurePreserving exchangeParticleLabels K.collisionMeasure K.collisionMeasure := by
  apply measurePreserving_exchangeParticleLabels_withDensity
  · exact (K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  · rintro ⟨⟨v, w⟩, σ⟩
    change ENNReal.ofReal (K.B (w - v) (-(σ : V))) = ENNReal.ofReal (K.B (v - w) σ)
    rw [show w - v = -(v - w) by abel]
    simp only [CollisionKernel.B, norm_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Assume `K.kin` is measurable, `K.ang` is measurable, and `(fun x : Z => particleTestDifference
g (collisionPair x))` belongs to $L^2$ with respect to `K.collisionMeasure`. Then `(fun x : Z =>
particleTestDifference g ((collisionPair x).1.swap, (collisionPair x).2.swap))` belongs to $L^2$
with respect to `K.collisionMeasure`. -/
private theorem memLp_swapped_particleTestDifference {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang) {g : V → ℝ}
    (h : MemLp (fun x : Z => particleTestDifference g (collisionPair x)) 2 K.collisionMeasure) :
    MemLp (fun x : Z => particleTestDifference g
      ((collisionPair x).1.swap, (collisionPair x).2.swap)) 2 K.collisionMeasure := by
  have hs := h.comp_measurePreserving (measurePreserving_exchange_labels K hk hb)
  have he : (fun x : Z => particleTestDifference g (collisionPair x)) ∘ exchangeParticleLabels =
      fun x : Z => particleTestDifference g ((collisionPair x).1.swap, (collisionPair x).2.swap) :=
    funext fun x => congrArg (particleTestDifference g) (collisionPair_exchangeParticleLabels x)
  exact he ▸ hs

/-- The mixed product of perturbation differences is integrable against the collision measure. -/
private theorem integrable_mixed_difference {K : CollisionKernel 3} (hk : Measurable K.kin)
    (hb : Measurable K.ang) {g h : V → ℝ}
    (hg : MemLp (fun x : Z => particleTestDifference g (collisionPair x)) 2 K.collisionMeasure)
    (hh : MemLp (fun x : Z => particleTestDifference h (collisionPair x)) 2 K.collisionMeasure) :
    Integrable (fun x : Z => perturbationInputDifference g q (collisionPair x) *
      (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2))
      K.collisionMeasure := by
  refine ((memLp_swapped_particleTestDifference hk hb hg).integrable_mul hh.neg).congr
    (Eventually.of_forall fun x => ?_)
  simp only [particleTestDifference, perturbationInputDifference, perturbationTest,
    Prod.snd_swap, Prod.fst_swap, Pi.neg_apply, Pi.mul_apply, neg_sub]
  ring

/-- The diagonal estimate in Lemma 2.15, after taking the angular limit in
the symmetric form. -/
private theorem JFAKernel.exists_mixed_pairing_quadratic_le_normalized
    {K : CollisionKernel 3} {s γ : ℝ} (hK : JFAKernel K s γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g → weightedVelocityEnergy γ g ≠ ⊤ →
      MemLp (fun x : Z => particleTestDifference g (collisionPair x)) 2 K.collisionMeasure →
      ‖symmetricPerturbationPairing K g q g‖ₑ ≤ C * mixedGaussianNorm g ^ 2 := by
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  obtain ⟨E, hE, hev⟩ := exists_damped_even_gaussian_bound hK hk hkin
  obtain ⟨L, hL, hcancel⟩ := hK.exists_damped_mixedCancellation_le
  obtain ⟨B, hB, hB'⟩ := exists_damped_weightedVelocityEnergy_le (γ + 2 * s)
  obtain ⟨D, hD, hD'⟩ := exists_damped_weightedVelocityEnergy_le γ
  refine ⟨E * B + L * D, by finiteness, fun {g} hg hW hgP => ?_⟩
  have hN : mixedGaussianNorm g ≠ ⊤ := mixedGaussianNorm_ne_top hW
  have hBg := hB' g
  have hDg := hD' g
  rw [← mixedGaussianNorm_sq] at hBg hDg
  rw [← ofReal_norm, Real.norm_eq_abs]
  apply le_of_tendsto ((ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp
    (tendsto_symmetricPerturbationPairing_angularTruncation K hk hK.measurable_angular
      (integrable_mixed_difference hk hK.measurable_angular hgP hgP)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  let J := K.angularTruncation ε
  let R (x : Z) := evenMixedGaussianRemainder (collisionPair x) *
    (g (postVel x.1.1 x.1.2 x.2) * g x.1.2)
  have hR : Measurable R := by
    unfold R evenMixedGaussianRemainder
    simp only [stdMaxwellian_def]
    fun_prop
  have hRcut : (∫⁻ x, ‖R x‖ₑ ∂J.collisionMeasure) ≤
      E * B * mixedGaussianNorm g ^ 2 := by
    simp only [R, ← ofReal_norm, Real.norm_eq_abs]
    simp_rw [abs_mul (evenMixedGaussianRemainder _)]
    rw [mul_assoc]
    exact ((lintegral_mono' (collisionMeasure_angularTruncation_le K ε) le_rfl).trans
      (hev hg)).trans (mul_le_mul_right hBg E)
  have hRI : Integrable R J.collisionMeasure :=
    ⟨hR.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr
      (hRcut.trans_lt (by finiteness))⟩
  have hd : 2 ≤ (3 : ℕ) := by decide
  have hγ : -(3 : ℕ) < γ := by simpa only [Nat.cast_ofNat] using hK.neg_three_lt_gamma
  obtain ⟨hLi, hGi, _⟩ := hA.integrable_mixed_gain_loss_angularTruncation
    hd hγ hk hkin hε' hg hW
  have hmass : (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ ^ (3 - 2 : ℕ) * K.ang (Real.cos θ))) ≠ ⊤ := by
    simpa only [show (3 - 2 : ℕ) = 1 by decide, pow_one] using hK.angular_mass_finite ε hε'
  have hPi := integrable_referenceMixedGain_angularTruncation hd hγ hk
    (fun r hr => hkin r hr.le) hK.measurable_angular hK.forward_supported hε' hmass hg hW
  have hsplit := symmetricPerturbationPairing_mixed_eq_even_add_cancellation hd hK.forward_supported
    hK.measurable_angular hε'.le (φ := fun r => r ^ γ) (by fun_prop) hk hkin hg hLi hGi hPi hRI
  change ENNReal.ofReal |symmetricPerturbationPairing J g q g| ≤ _
  rw [← Real.norm_eq_abs, ofReal_norm, hsplit, add_mul]
  exact (enorm_add_le _ _).trans (add_le_add
    ((enorm_integral_le_lintegral_enorm _).trans hRcut)
    ((hcancel ε hε'.le hg).trans (by rw [mul_assoc]; exact mul_le_mul_right hDg L)))

/-- `mixedGaussianNorm (a • g)` equals `‖a‖ₑ * mixedGaussianNorm g`. -/
private theorem mixedGaussianNorm_smul (a : ℝ) (g : V → ℝ) :
    mixedGaussianNorm (a • g) = ‖a‖ₑ * mixedGaussianNorm g := by
  unfold mixedGaussianNorm
  rw [show (fun v : V => stdMaxwellian 3 v ^ (1 / 103 : ℝ) * (a • g) v) =
    a • (fun v : V => stdMaxwellian 3 v ^ (1 / 103 : ℝ) * g v) by
      funext v
      simp only [Pi.smul_apply, smul_eq_mul]
      ring, eLpNorm_const_smul]

/-- If `g` is measurable and `h` is measurable, then `mixedGaussianNorm (g + h)` is bounded above
by `mixedGaussianNorm g + mixedGaussianNorm h`. -/
private theorem mixedGaussianNorm_add_le {g h : V → ℝ} (hg : Measurable g) (hh : Measurable h) :
    mixedGaussianNorm (g + h) ≤ mixedGaussianNorm g + mixedGaussianNorm h := by
  unfold mixedGaussianNorm
  simp only [Pi.add_apply, mul_add]
  have hw : Measurable (fun v : V => stdMaxwellian 3 v ^ (1 / 103 : ℝ)) :=
    continuous_maxwellian.measurable.pow_const _
  exact eLpNorm_add_le (hw.mul hg).aestronglyMeasurable
    (hw.mul hh).aestronglyMeasurable (by norm_num)

/-- Assume `(fun x : Z => particleTestDifference g (collisionPair x))` belongs to $L^2$ with
respect to `K.collisionMeasure`. Then `(fun x : Z => particleTestDifference (a • g) (collisionPair
x))` belongs to $L^2$ with respect to `K.collisionMeasure`. -/
private theorem memLp_particle_smul {K : CollisionKernel 3} {g : V → ℝ}
    (hg : MemLp (fun x : Z => particleTestDifference g (collisionPair x)) 2 K.collisionMeasure)
    (a : ℝ) :
    MemLp (fun x : Z => particleTestDifference (a • g) (collisionPair x)) 2 K.collisionMeasure := by
  refine MemLp.ae_eq (Eventually.of_forall fun x : Z => ?_) (hg.const_smul a)
  simp only [particleTestDifference, perturbationTest, Pi.smul_apply, smul_eq_mul]
  ring

/-- The particle test difference of the sum of two finite-energy inputs is square integrable
against the collision measure. -/
private theorem memLp_particle_add {K : CollisionKernel 3} {g h : V → ℝ}
    (hg : MemLp (fun x : Z => particleTestDifference g (collisionPair x)) 2 K.collisionMeasure)
    (hh : MemLp (fun x : Z => particleTestDifference h (collisionPair x)) 2 K.collisionMeasure) :
    MemLp (fun x : Z => particleTestDifference (g + h) (collisionPair x)) 2 K.collisionMeasure := by
  refine MemLp.ae_eq (Eventually.of_forall fun x : Z => ?_) (hg.add hh)
  simp only [particleTestDifference, perturbationTest, Pi.add_apply]
  ring

/-- If the map `fun v => bracket v ^ (γ / 2) * g v` belongs to $L^2$ with respect to `volume`,
then `weightedVelocityEnergy γ g` is finite. -/
private theorem finite_weight_of_memLp {γ : ℝ} {g : V → ℝ}
    (h : MemLp (fun v => bracket v ^ (γ / 2) * g v) 2 volume) :
    weightedVelocityEnergy γ g ≠ ⊤ := by
  rw [weightedVelocityEnergy_eq_eLpNorm_sq]
  have hh := h.eLpNorm_ne_top
  finiteness

/-- If the map `fun v => bracket v ^ (γ / 2) * g v` belongs to $L^2$ with respect to `volume`,
then the map `fun v => bracket v ^ (γ / 2) * (a • g) v` belongs to $L^2$ with respect to `volume`.
-/
private theorem weighted_memLp_smul {γ : ℝ} {g : V → ℝ}
    (h : MemLp (fun v => bracket v ^ (γ / 2) * g v) 2 volume) (a : ℝ) :
    MemLp (fun v => bracket v ^ (γ / 2) * (a • g) v) 2 volume := by
  refine MemLp.ae_eq (Eventually.of_forall fun v : V => ?_) (h.const_smul a)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Assume the map `fun v => bracket v ^ (γ / 2) * g v` belongs to $L^2$ with respect to `volume`
and the map `fun v => bracket v ^ (γ / 2) * h v` belongs to $L^2$ with respect to `volume`. Then
the map `fun v => bracket v ^ (γ / 2) * (g + h) v` belongs to $L^2$ with respect to `volume`. -/
private theorem weighted_memLp_add {γ : ℝ} {g h : V → ℝ}
    (hg : MemLp (fun v => bracket v ^ (γ / 2) * g v) 2 volume)
    (hh : MemLp (fun v => bracket v ^ (γ / 2) * h v) 2 volume) :
    MemLp (fun v => bracket v ^ (γ / 2) * (g + h) v) 2 volume := by
  exact MemLp.ae_eq (Eventually.of_forall fun v => by simp only [Pi.add_apply, mul_add]) (hg.add hh)

/-- `symmetricPerturbationPairing K (a • g) q (b • h)` equals `(a * b) *
symmetricPerturbationPairing K g q h`. -/
private theorem mixed_pairing_smul (K : CollisionKernel 3) (a b : ℝ) (g h : V → ℝ) :
    symmetricPerturbationPairing K (a • g) q (b • h) =
      (a * b) * symmetricPerturbationPairing K g q h := by
  unfold symmetricPerturbationPairing
  have he (x : Z) : perturbationInputDifference (a • g) q (collisionPair x) *
      (perturbationTest (b • h) (collisionPair x).1 -
        perturbationTest (b • h) (collisionPair x).2) =
      (a * b) * (perturbationInputDifference g q (collisionPair x) *
        (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2)) := by
    simp only [perturbationInputDifference, perturbationTest, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [he, integral_const_mul]
  ring

/-- **Polarization identity** for the symmetric perturbation pairing, recovering the mixed pairing
from diagonal pairings of the sum and difference. -/
private theorem mixed_pairing_polarization {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang) {g h : V → ℝ}
    (hg : MemLp (fun x : Z => particleTestDifference g (collisionPair x)) 2 K.collisionMeasure)
    (hh : MemLp (fun x : Z => particleTestDifference h (collisionPair x)) 2 K.collisionMeasure) :
    4 * symmetricPerturbationPairing K g q h =
      symmetricPerturbationPairing K (g + h) q (g + h) -
        symmetricPerturbationPairing K (g + (-1 : ℝ) • h) q (g + (-1 : ℝ) • h) := by
  let T (f j : V → ℝ) (x : Z) :=
    perturbationInputDifference f q (collisionPair x) *
      (perturbationTest j (collisionPair x).1 - perturbationTest j (collisionPair x).2)
  have hi₁ : Integrable (T g h) K.collisionMeasure := integrable_mixed_difference hk hb hg hh
  have hi₂ : Integrable (T h g) K.collisionMeasure := integrable_mixed_difference hk hb hh hg
  have hiPlus : Integrable (T (g + h) (g + h)) K.collisionMeasure :=
    integrable_mixed_difference hk hb (memLp_particle_add hg hh) (memLp_particle_add hg hh)
  have hG := memLp_particle_add hg (memLp_particle_smul hh (-1))
  have hiMinus : Integrable (T (g + (-1 : ℝ) • h) (g + (-1 : ℝ) • h)) K.collisionMeasure :=
    integrable_mixed_difference hk hb hG hG
  have he (x : Z) : T (g + h) (g + h) x - T (g + (-1 : ℝ) • h) (g + (-1 : ℝ) • h) x =
      2 * (T g h x + T h g x) := by
    simp only [T, perturbationInputDifference, perturbationTest, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hs : (∫ x, T h g x ∂K.collisionMeasure) = ∫ x, T g h x ∂K.collisionMeasure := by
    rw [← (measurePreserving_exchange_labels K hk hb).integral_comp' (T g h)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [T, collisionPair_exchangeParticleLabels,
      perturbationInputDifference, perturbationTest, Prod.fst_swap, Prod.snd_swap]
    ring
  unfold symmetricPerturbationPairing
  change 4 * ((1 / 2 : ℝ) * ∫ x, T g h x ∂K.collisionMeasure) =
    (1 / 2 : ℝ) * (∫ x, T (g + h) (g + h) x ∂K.collisionMeasure) -
      (1 / 2 : ℝ) * ∫ x, T (g + (-1 : ℝ) • h) (g + (-1 : ℝ) • h) x ∂K.collisionMeasure
  rw [← mul_sub, ← integral_sub hiPlus hiMinus]
  simp_rw [he, integral_const_mul]
  rw [integral_add hi₁ hi₂, hs]
  ring

/-- A uniform diagonal bound on normalized tests gives the mixed pairing bound with constant `2 *
C`. -/
private theorem mixed_pairing_le_of_normalized {K : CollisionKernel 3} {γ : ℝ}
    {C : ℝ≥0∞} (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hquad : ∀ {g : V → ℝ}, Measurable g → weightedVelocityEnergy γ g ≠ ⊤ →
      MemLp (fun x : Z => particleTestDifference g (collisionPair x)) 2 K.collisionMeasure →
      ‖symmetricPerturbationPairing K g q g‖ₑ ≤ C * mixedGaussianNorm g ^ 2)
    {g h : V → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hgW : MemLp (fun v => bracket v ^ (γ / 2) * g v) 2 volume)
    (hhW : MemLp (fun v => bracket v ^ (γ / 2) * h v) 2 volume)
    (hgP : MemLp (fun x : Z => particleTestDifference g (collisionPair x)) 2 K.collisionMeasure)
    (hhP : MemLp (fun x : Z => particleTestDifference h (collisionPair x)) 2 K.collisionMeasure)
    (hgN : mixedGaussianNorm g ≤ 1) (hhN : mixedGaussianNorm h ≤ 1) :
    ‖symmetricPerturbationPairing K g q h‖ₑ ≤ 2 * C := by
  have hhm : Measurable ((-1 : ℝ) • h) := measurable_const.smul hh
  have hplus := hquad (hg.add hh) (finite_weight_of_memLp (weighted_memLp_add hgW hhW))
    (memLp_particle_add hgP hhP)
  have hminus := hquad (hg.add hhm)
    (finite_weight_of_memLp (weighted_memLp_add hgW (weighted_memLp_smul hhW (-1))))
    (memLp_particle_add hgP (memLp_particle_smul hhP (-1)))
  have hNm : mixedGaussianNorm ((-1 : ℝ) • h) ≤ 1 := by
    simpa only [mixedGaussianNorm_smul, enorm_neg, enorm_one, one_mul] using hhN
  have hb₁ := (mixedGaussianNorm_add_le hg hh).trans (add_le_add hgN hhN)
  have hb₂ := (mixedGaussianNorm_add_le hg hhm).trans (add_le_add hgN hNm)
  apply (ENNReal.mul_le_mul_iff_left (c := 4) (by norm_num) (by norm_num)).mp
  have hfour : ‖(4 : ℝ)‖ₑ = (4 : ℝ≥0∞) := by
    rw [Real.enorm_eq_ofReal (by norm_num)]
    norm_num
  calc
    _ = ‖(4 : ℝ) * symmetricPerturbationPairing K g q h‖ₑ := by
      rw [enorm_mul, hfour, mul_comm]
    _ = ‖symmetricPerturbationPairing K (g + h) q (g + h) -
        symmetricPerturbationPairing K (g + (-1 : ℝ) • h) q (g + (-1 : ℝ) • h)‖ₑ :=
      congrArg enorm (mixed_pairing_polarization hk hb hgP hhP)
    _ ≤ _ := ?_
  refine enorm_sub_le.trans (add_le_add
    (hplus.trans (mul_le_mul_right (pow_le_pow_left' hb₁ 2) C))
    (hminus.trans (mul_le_mul_right (pow_le_pow_left' hb₂ 2) C)) |>.trans ?_)
  norm_num
  ring_nf
  exact le_rfl

/-- Lemma 2.15 on the finite collision energy domain, with the paper's
Gaussian weight in both entries. The sign of the linearized term is
irrelevant for the absolute-value estimate. -/
theorem JFAKernel.exists_mixed_pairing_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : JFAKernel K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g h : V → ℝ}, Measurable g → Measurable h →
      nonIsotropicEnergy K g ≠ ⊤ → nonIsotropicEnergy K h ≠ ⊤ →
      ‖symmetricPerturbationPairing K g q h‖ₑ ≤ C * mixedGaussianNorm g * mixedGaussianNorm h := by
  obtain ⟨J, hJ, hk, hkin, he⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨C, hC, hquad⟩ := hJ.exists_mixed_pairing_quadratic_le_normalized hk hkin
  obtain ⟨D, hD, hW⟩ := hJ.exists_weightedVelocityEnergy_le
  refine ⟨2 * C, by finiteness, fun {g h} hg hh hgE hhE => ?_⟩
  have hDom {u : V → ℝ} (hu : Measurable u) (huE : nonIsotropicEnergy K u ≠ ⊤) :
      MemLp (fun v => bracket v ^ (γ / 2) * u v) 2 volume ∧
        MemLp (fun x : Z => particleTestDifference u (collisionPair x)) 2 J.collisionMeasure := by
    have hEj : nonIsotropicEnergy J u ≠ ⊤ := by
      simpa only [nonIsotropicEnergy, he] using huE
    have hWγ := (weightedVelocityEnergy_mono u (by linarith [hJ.s_pos] : γ ≤ γ + 2 * s)).trans
      (hW hu)
    have hfinite := ne_top_of_le_ne_top (ENNReal.mul_ne_top hD hEj) hWγ
    rw [weightedVelocityEnergy_eq_eLpNorm_sq] at hfinite
    have hp := particleDirichletForm_le_nonIsotropicEnergy J hk hJ.measurable_angular hu
    refine ⟨⟨((continuous_bracket_rpow _).measurable.mul hu).aestronglyMeasurable, ?_⟩,
      memLp_particleTestDifference J hu (ne_top_of_le_ne_top hEj hp)⟩
    exact lt_top_iff_ne_top.mpr fun ht => hfinite (by simp [ht])
  obtain ⟨hgW, hgP⟩ := hDom hg hgE
  obtain ⟨hhW, hhP⟩ := hDom hh hhE
  have hgN := mixedGaussianNorm_ne_top (finite_weight_of_memLp hgW)
  have hhN := mixedGaussianNorm_ne_top (finite_weight_of_memLp hhW)
  let a (ε : ℝ) := (mixedGaussianNorm g).toReal + ε
  let b (ε : ℝ) := (mixedGaussianNorm h).toReal + ε
  suffices ‖symmetricPerturbationPairing J g q h‖ₑ ≤
      2 * C * mixedGaussianNorm g * mixedGaussianNorm h by
    simpa only [symmetricPerturbationPairing, he] using this
  have hlim : Tendsto (fun ε => 2 * C * ENNReal.ofReal (a ε) * ENNReal.ofReal (b ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * C * mixedGaussianNorm g * mixedGaussianNorm h)) := by
    have hta (t : ℝ≥0∞) (ht : t ≠ ⊤) :
        Tendsto (fun ε : ℝ => ENNReal.ofReal (t.toReal + ε)) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      have h := (continuous_const.add continuous_id : Continuous (fun ε : ℝ => t.toReal + ε))
        |>.continuousAt (x := (0 : ℝ)) |>.tendsto
      simpa only [Pi.add_apply, add_zero, ENNReal.ofReal_toReal ht] using
        ENNReal.tendsto_ofReal (h.mono_left nhdsWithin_le_nhds)
    have ht₁ := hta _ hgN
    have ht₂ := hta _ hhN
    exact ENNReal.Tendsto.mul
      (ENNReal.Tendsto.const_mul (a := 2 * C) ht₁ (Or.inr (by finiteness)))
      (Or.inr hhN) ht₂ (Or.inr (by finiteness))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  have ha : 0 < a ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε'
  have hb : 0 < b ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε'
  let G := (a ε)⁻¹ • g
  let H := (b ε)⁻¹ • h
  have hnorm {u : V → ℝ} {t : ℝ} (ht : 0 < t) (hu : mixedGaussianNorm u ≤ ENNReal.ofReal t) :
      mixedGaussianNorm (t⁻¹ • u) ≤ 1 := by
    rw [mixedGaussianNorm_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr ht.le)]
    refine (mul_le_mul_right hu _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one]
  have hGN : mixedGaussianNorm G ≤ 1 := hnorm ha (by
    rw [← ENNReal.ofReal_toReal hgN]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε'.le))
  have hHN : mixedGaussianNorm H ≤ 1 := hnorm hb (by
    rw [← ENNReal.ofReal_toReal hhN]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε'.le))
  have hsmall := mixed_pairing_le_of_normalized hk hJ.measurable_angular hquad
    (measurable_const.smul hg) (measurable_const.smul hh)
    (weighted_memLp_smul hgW _) (weighted_memLp_smul hhW _)
    (memLp_particle_smul hgP _) (memLp_particle_smul hhP _) hGN hHN
  have heq : symmetricPerturbationPairing J g q h =
      (a ε * b ε) * symmetricPerturbationPairing J G q H := by
    rw [show g = a ε • G by simp [G, smul_smul, ha.ne'],
      show h = b ε • H by simp [H, smul_smul, hb.ne'],
      mixed_pairing_smul]
  rw [heq, enorm_mul, enorm_mul, Real.enorm_eq_ofReal ha.le, Real.enorm_eq_ofReal hb.le]
  exact (mul_le_mul_right hsmall _).trans_eq (by ac_rfl)

/-- The symmetric mixed pairing as a bilinear map on the real Schwartz core. -/
def mixedPairingSchwartz (K : CollisionKernel 3) (hk : Measurable K.kin)
    (hb : Measurable K.ang)
    (hE : ∀ g : SchwartzMap V ℝ, nonIsotropicEnergy K g ≠ ⊤) :
    SchwartzMap V ℝ →ₗ[ℝ] SchwartzMap V ℝ →ₗ[ℝ] ℝ := by
  let B (g h : SchwartzMap V ℝ) := symmetricPerturbationPairing K g q h
  let T (g h : SchwartzMap V ℝ) (x : Z) :=
    perturbationInputDifference g q (collisionPair x) *
      (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2)
  have hP (g : SchwartzMap V ℝ) :
      MemLp (fun x : Z => particleTestDifference g (collisionPair x)) 2 K.collisionMeasure :=
    memLp_particleTestDifference K g.continuous.measurable
      (ne_top_of_le_ne_top (hE g) (particleDirichletForm_le_nonIsotropicEnergy
        K hk hb g.continuous.measurable))
  have hI (g h : SchwartzMap V ℝ) : Integrable (T g h) K.collisionMeasure :=
    integrable_mixed_difference hk hb (hP g) (hP h)
  refine LinearMap.mk₂ ℝ B (fun g f h => ?_) (fun a g h => ?_)
    (fun g f h => ?_) (fun a g h => ?_)
  · have he (x : Z) : T (g + f) h x = T g h x + T f h x := by
      simp only [T, perturbationInputDifference, perturbationTest, add_apply]
      ring
    change (1 / 2 : ℝ) * ∫ x, T (g + f) h x ∂K.collisionMeasure = _
    simp_rw [he, integral_add (hI g h) (hI f h)]
    exact mul_add _ _ _
  · have he (x : Z) : T (a • g) h x = a * T g h x := by
      simp only [T, perturbationInputDifference, smul_apply, smul_eq_mul]
      ring
    change (1 / 2 : ℝ) * ∫ x, T (a • g) h x ∂K.collisionMeasure = _
    simp_rw [he, integral_const_mul]
    change (1 / 2 : ℝ) * (a * ∫ x, T g h x ∂K.collisionMeasure) =
      a * ((1 / 2 : ℝ) * ∫ x, T g h x ∂K.collisionMeasure)
    ring
  · have he (x : Z) : T g (f + h) x = T g f x + T g h x := by
      simp only [T, perturbationTest, add_apply]
      ring
    change (1 / 2 : ℝ) * ∫ x, T g (f + h) x ∂K.collisionMeasure = _
    simp_rw [he, integral_add (hI g f) (hI g h)]
    exact mul_add _ _ _
  · have he (x : Z) : T g (a • h) x = a * T g h x := by
      simp only [T, perturbationTest, smul_apply, smul_eq_mul]
      ring
    change (1 / 2 : ℝ) * ∫ x, T g (a • h) x ∂K.collisionMeasure = _
    simp_rw [he, integral_const_mul]
    change (1 / 2 : ℝ) * (a * ∫ x, T g h x ∂K.collisionMeasure) =
      a * ((1 / 2 : ℝ) * ∫ x, T g h x ∂K.collisionMeasure)
    ring

end KineticTheory.Boltzmann.AMUXY.JFA
