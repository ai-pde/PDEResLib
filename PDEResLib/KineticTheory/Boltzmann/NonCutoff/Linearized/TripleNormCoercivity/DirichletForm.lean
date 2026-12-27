import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Perturbation

/-!
# The linearized form and the upper bound

The two terms in the linearized collision difference are interchanged by
exchanging the particle labels. The symmetric perturbation pairing
identifies the Dirichlet form with the quadratic pairing of the two
linearized collision terms.
-/

open MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- An ordered pair of velocities. -/
local notation "P" => Vel d × Vel d
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel d => Real.sqrt (stdMaxwellian d v)

/-- The change of the first Maxwellian-weighted particle test. -/
def particleTestDifference (g : Vel d → ℝ) (p : P × P) : ℝ :=
  perturbationTest g p.2 - perturbationTest g p.1

/-- The single-particle squared difference in AMUXY JFA (2012), Section 2.2.
The factor of one half uses the same normalization as their first
linearized quadratic form. -/
def particleDirichletForm (K : CollisionKernel d) (g : Vel d → ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∫⁻ x : Z,
    ENNReal.ofReal (particleTestDifference g (collisionPair x) ^ 2) ∂K.collisionMeasure

/-- If `g` is measurable, then `particleTestDifference g` is measurable. -/
theorem measurable_particleTestDifference {g : Vel d → ℝ} (hg : Measurable g) :
    Measurable (particleTestDifference g) := by
  unfold particleTestDifference
  exact ((measurable_perturbationTest hg).comp measurable_snd).sub
    ((measurable_perturbationTest hg).comp measurable_fst)

/-- `linearizedDifference g x` equals `particleTestDifference g (collisionPair x) +
particleTestDifference g ((collisionPair x).1.swap, (collisionPair x).2.swap)`. -/
theorem linearizedDifference_eq_add_particleTestDifference
    (g : Vel d → ℝ) (x : Z) :
    linearizedDifference g x = particleTestDifference g (collisionPair x) +
      particleTestDifference g ((collisionPair x).1.swap, (collisionPair x).2.swap) := by
  unfold linearizedDifference particleTestDifference
  ring

/-- The upper half of AMUXY JFA (2012), Proposition 2.16. -/
theorem particleDirichletForm_le_nonIsotropicEnergy (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang) {g : Vel d → ℝ} (hg : Measurable g) :
    particleDirichletForm K g ≤ nonIsotropicEnergy K g := by
  have he (x : Z) : particleTestDifference g (collisionPair x) ^ 2 =
      (perturbationTest g (collisionPair x).1 - perturbationTest g (collisionPair x).2) ^ 2 := by
    unfold particleTestDifference
    ring
  unfold particleDirichletForm
  simp_rw [he]
  have hhalf : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel] <;> norm_num
  calc
    _ ≤ (1 / 2 : ℝ≥0∞) * (2 * nonIsotropicEnergy K g) :=
      mul_le_mul_right (lintegral_perturbationTest_sub_sq_le K hk hb hg) _
    _ = _ := by rw [← mul_assoc, hhalf, one_mul]

/-- The first inequality in AMUXY JFA (2012), equation (2.13). Its proof
only uses label symmetry and holds also for infinite form energies. -/
theorem linearizedDirichletForm_le_two_mul_particleDirichletForm (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang) {g : Vel d → ℝ} (hg : Measurable g) :
    linearizedDirichletForm K g ≤ 2 * particleDirichletForm K g := by
  let F (p : P × P) := ENNReal.ofReal (particleTestDifference g p ^ 2)
  have hF : Measurable F := ((measurable_particleTestDifference hg).pow_const _).ennreal_ofReal
  let U (x : Z) := F (collisionPair x)
  let V (x : Z) := F ((collisionPair x).1.swap, (collisionPair x).2.swap)
  have hU : Measurable U := hF.comp continuous_collisionPair.measurable
  have hUV : (∫⁻ x, U x ∂K.collisionMeasure) = ∫⁻ x, V x ∂K.collisionMeasure :=
    lintegral_collisionPair_swap_labels K hk hb hF
  have h (x : Z) : ENNReal.ofReal (linearizedDifference g x ^ 2) ≤ 2 * (U x + V x) := by
    rw [linearizedDifference_eq_add_particleTestDifference]
    simp only [U, V, F]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    have hsq := sq_nonneg (particleTestDifference g (collisionPair x) -
      particleTestDifference g ((collisionPair x).1.swap, (collisionPair x).2.swap))
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  unfold linearizedDirichletForm particleDirichletForm
  refine (mul_le_mul_right (lintegral_mono h) _).trans_eq ?_
  rw [lintegral_const_mul' 2 (fun x => U x + V x) (by norm_num),
    lintegral_add_left hU, ← hUV, ← two_mul]
  have hhalf : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel] <;> norm_num
  have hquarter : (1 / 4 : ℝ≥0∞) * (2 * 2) = 1 := by
    rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num, one_div, ENNReal.inv_mul_cancel] <;> norm_num
  rw [← mul_assoc 2, ← mul_assoc (1 / 4 : ℝ≥0∞), hquarter, ← mul_assoc 2,
    mul_comm 2 (1 / 2 : ℝ≥0∞), hhalf]

/-- The upper bound in AMUXY JFA (2012), Proposition 2.1. -/
theorem linearizedDirichletForm_le_two_mul_nonIsotropicEnergy (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang) {g : Vel d → ℝ} (hg : Measurable g) :
    linearizedDirichletForm K g ≤ 2 * nonIsotropicEnergy K g :=
  (linearizedDirichletForm_le_two_mul_particleDirichletForm K hk hb hg).trans
    (mul_le_mul_right (particleDirichletForm_le_nonIsotropicEnergy K hk hb hg) _)

/-- The upper bound in AMUXY JFA (2012), Proposition 2.1, for a kernel whose kinetic factor
is the power `r ^ γ` at positive relative speeds only. -/
theorem linearizedDirichletForm_le_two_mul_nonIsotropicEnergy_of_kin_rpow
    {K : CollisionKernel 3} {γ : ℝ} (hk : ∀ r > 0, K.kin r = r ^ γ) (hb : Measurable K.ang)
    {g : Vel 3 → ℝ} (hg : Measurable g) :
    linearizedDirichletForm K g ≤ 2 * nonIsotropicEnergy K g := by
  let J : CollisionKernel 3 := ⟨fun r => |r| ^ γ, K.ang,
    fun r => Real.rpow_nonneg (abs_nonneg r) _, K.ang_nonneg⟩
  have he := NonCutoff.collisionMeasure_congr_kin_of_pos (J := J)
    (fun r hr => (hk r hr).trans (by simp [J, abs_of_nonneg hr.le])) rfl
  have hkJ : Measurable J.kin := by unfold J; fun_prop
  simpa only [linearizedDirichletForm, nonIsotropicEnergy, ← he] using
    linearizedDirichletForm_le_two_mul_nonIsotropicEnergy J hkJ hb hg

/-- If `K.kin` is measurable and `K.ang` is measurable, then `exchangeParticleLabels` pushes
`K.collisionMeasure` forward to `K.collisionMeasure`. -/
private theorem measurePreserving_exchange_labels (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang) :
    MeasurePreserving exchangeParticleLabels K.collisionMeasure K.collisionMeasure := by
  apply measurePreserving_exchangeParticleLabels_withDensity
  · exact (K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  · rintro ⟨⟨v, w⟩, σ⟩
    change ENNReal.ofReal (K.B (w - v) (-(σ : Vel d))) = ENNReal.ofReal (K.B (v - w) σ)
    rw [show w - v = -(v - w) by abel]
    simp only [CollisionKernel.B, norm_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- The two one-particle collision differences are square-integrable once
the one-particle Dirichlet form is finite. -/
theorem memLp_particleTestDifference (K : CollisionKernel d)
    {g : Vel d → ℝ} (hg : Measurable g) (hF : particleDirichletForm K g ≠ ⊤) :
    MemLp (fun x : Z => particleTestDifference g (collisionPair x)) 2 K.collisionMeasure := by
  have hm := (measurable_particleTestDifference hg).comp
    (continuous_collisionPair (d := d)).measurable
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by simp) (by simp) hm.aestronglyMeasurable).2
  simp only [ENNReal.toReal_ofNat]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
  simp only [ENNReal.rpow_natCast]
  have he (r : ℝ) : ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
    rw [← enorm_pow, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  simp_rw [he]
  apply lt_top_iff_ne_top.mpr
  intro h
  apply hF
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by norm_num⟩
  have h' : (∫⁻ x : Z, ENNReal.ofReal ((particleTestDifference g (collisionPair x)) ^ 2)
        ∂K.collisionMeasure) = ∞ := h
  simp only [particleDirichletForm, h', ENNReal.mul_top hhalf]

/-- On the finite energy domain the linearized Dirichlet form equals the
quadratic pairing of the two weak Maxwellian perturbation terms. -/
theorem linearizedDirichletForm_toReal_eq_neg_symmetricPerturbationPairings
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    {g : Vel d → ℝ} (hg : Measurable g) (hF : particleDirichletForm K g ≠ ⊤) :
    (linearizedDirichletForm K g).toReal =
      -(symmetricPerturbationPairing K q g g + symmetricPerturbationPairing K g q g) := by
  let A (x : Z) := particleTestDifference g (collisionPair x)
  let B (x : Z) := particleTestDifference g ((collisionPair x).1.swap, (collisionPair x).2.swap)
  let e : Z ≃ᵐ Z := exchangeParticleLabels
  have he := measurePreserving_exchange_labels K hk hb
  have hA : MemLp A 2 K.collisionMeasure := memLp_particleTestDifference K hg hF
  have hAB : A ∘ e = B := by
    funext x
    exact congrArg (particleTestDifference g) (collisionPair_exchangeParticleLabels x)
  have hBA : B ∘ e = A := by
    funext x
    dsimp only [B, A, Function.comp_apply]
    rw [show e x = exchangeParticleLabels x from rfl, collisionPair_exchangeParticleLabels]
    simp
  have hB : MemLp B 2 K.collisionMeasure := hAB ▸ hA.comp_measurePreserving he
  have hsum : ∀ x : Z, linearizedDifference g x = A x + B x :=
    linearizedDifference_eq_add_particleTestDifference g
  have hI : Integrable (fun x : Z => (A x + B x) * A x) K.collisionMeasure :=
    (hA.add hB).integrable_mul hA
  have hJ : Integrable (fun x : Z => (A x + B x) * B x) K.collisionMeasure :=
    (hA.add hB).integrable_mul hB
  have hswap : (∫ x, (A x + B x) * B x ∂K.collisionMeasure) =
      ∫ x, (A x + B x) * A x ∂K.collisionMeasure := by
    rw [← he.integral_comp' (fun x => (A x + B x) * A x)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only [Function.comp_apply]
    have h₁ : A (e x) = B x := congrFun hAB x
    have h₂ : B (e x) = A x := congrFun hBA x
    rw [h₁, h₂, add_comm (A x)]
  have hsq (x : Z) : (A x + B x) ^ 2 = (A x + B x) * A x + (A x + B x) * B x := by ring
  have hp (x : Z) : perturbationInputDifference q g (collisionPair x) = A x := rfl
  have hp' (x : Z) : perturbationInputDifference g q (collisionPair x) = B x := by
    simp only [perturbationInputDifference, B, particleTestDifference, perturbationTest,
      Prod.fst_swap, Prod.snd_swap]
    ring
  have htest (x : Z) :
      perturbationTest g (collisionPair x).1 - perturbationTest g (collisionPair x).2 = -A x := by
    simp [A, particleTestDifference]
  unfold linearizedDirichletForm symmetricPerturbationPairing
  simp_rw [hsum, hp, hp', htest]
  have hm : AEStronglyMeasurable (fun x : Z => (A x + B x) ^ 2) K.collisionMeasure :=
    ((hA.add hB).aestronglyMeasurable.pow 2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hm]
  simp_rw [hsq]
  rw [integral_add hI hJ, hswap]
  have hfirst (x : Z) : A x * -A x = -(A x * A x) := by ring
  have hsecond (x : Z) : B x * -A x = -(B x * A x) := by ring
  simp_rw [hfirst, hsecond, integral_neg]
  have hadd (x : Z) : (A x + B x) * A x = A x * A x + B x * A x := by ring
  simp_rw [hadd]
  have hsplit : (∫ x, A x * A x + B x * A x ∂K.collisionMeasure) =
      (∫ x, A x * A x ∂K.collisionMeasure) + ∫ x, B x * A x ∂K.collisionMeasure :=
    integral_add (hA.integrable_mul hA) (hB.integrable_mul hA)
  rw [hsplit]
  ring

end KineticTheory.Boltzmann
