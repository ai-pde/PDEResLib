import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.DirichletForm

/-! # Pre/post symmetrization of the mixed linearized pairing -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- An ordered pair of velocities. -/
local notation "P" => Vel d × Vel d
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel d => Real.sqrt (stdMaxwellian d v)

/-- The mixed incoming loss factor of the linearized quadratic pairing. -/
def mixedLinearizedLoss (g : Vel d → ℝ) (p : P × P) : ℝ :=
  perturbationTest g p.1 * perturbationTest g p.1.swap

/-- The mixed gain factor with the perturbation at the first outgoing
velocity and at the second incoming velocity. -/
def mixedLinearizedGain (g : Vel d → ℝ) (p : P × P) : ℝ :=
  perturbationTest g p.2 * perturbationTest g p.1.swap

/-- If `g` is measurable, then `mixedLinearizedLoss g` is measurable. -/
private theorem measurable_mixedLinearizedLoss {g : Vel d → ℝ} (hg : Measurable g) :
    Measurable (mixedLinearizedLoss g) := by
  unfold mixedLinearizedLoss
  exact ((measurable_perturbationTest hg).comp measurable_fst).mul
    ((measurable_perturbationTest hg).comp
      (continuous_swap.measurable.comp measurable_fst))

/-- If `g` is measurable, then `mixedLinearizedGain g` is measurable. -/
private theorem measurable_mixedLinearizedGain {g : Vel d → ℝ} (hg : Measurable g) :
    Measurable (mixedLinearizedGain g) := by
  unfold mixedLinearizedGain
  exact ((measurable_perturbationTest hg).comp measurable_snd).mul
    ((measurable_perturbationTest hg).comp
      (continuous_swap.measurable.comp measurable_fst))

/-- Exchanging incoming and outgoing velocity pairs preserves integrability and the value of the
collision integral. -/
private theorem integrable_and_integral_eq_prepost (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang) {F : P × P → ℝ}
    (hF : Measurable F) (hI : Integrable (fun x : Z => F (collisionPair x)) K.collisionMeasure) :
    Integrable (fun x : Z => F (collisionPair x).swap) K.collisionMeasure ∧
      (∫ x : Z, F (collisionPair x).swap ∂K.collisionMeasure) =
        ∫ x : Z, F (collisionPair x) ∂K.collisionMeasure := by
  have hP := (continuous_collisionPair (d := d)).measurable
  have hS := continuous_swap.measurable.comp hP
  constructor
  · change Integrable (F ∘ (Prod.swap ∘ collisionPair)) _
    rw [← integrable_map_measure hF.aestronglyMeasurable hS.aemeasurable,
      ← map_collisionPair_eq K hk hb]
    exact (integrable_map_measure hF.aestronglyMeasurable hP.aemeasurable).2 hI
  · change (∫ x, F ((Prod.swap ∘ collisionPair) x) ∂K.collisionMeasure) = _
    rw [← integral_map hS.aemeasurable hF.aestronglyMeasurable,
      ← map_collisionPair_eq K hk hb, integral_map hP.aemeasurable hF.aestronglyMeasurable]

/-- Pre/post symmetry writes the mixed quadratic term as a mixed
gain minus an incoming loss. This identity is applied to angular truncations
before taking the grazing limit. -/
theorem symmetricPerturbationPairing_mixed_eq_gain_sub_loss (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang) {g : Vel d → ℝ} (hg : Measurable g)
    (hL : Integrable (fun x : Z => mixedLinearizedLoss g (collisionPair x)) K.collisionMeasure)
    (hG : Integrable (fun x : Z => mixedLinearizedGain g (collisionPair x)) K.collisionMeasure) :
    symmetricPerturbationPairing K g q g =
      (∫ x : Z, mixedLinearizedGain g (collisionPair x) ∂K.collisionMeasure) -
        ∫ x : Z, mixedLinearizedLoss g (collisionPair x) ∂K.collisionMeasure := by
  obtain ⟨hL', hEqL⟩ := integrable_and_integral_eq_prepost K hk hb
    (measurable_mixedLinearizedLoss hg) hL
  obtain ⟨hG', hEqG⟩ := integrable_and_integral_eq_prepost K hk hb
    (measurable_mixedLinearizedGain hg) hG
  have he (p : P × P) :
      perturbationInputDifference g q p * (perturbationTest g p.1 - perturbationTest g p.2) =
        (mixedLinearizedGain g p + mixedLinearizedGain g p.swap) -
          (mixedLinearizedLoss g p + mixedLinearizedLoss g p.swap) := by
    simp only [mixedLinearizedGain, mixedLinearizedLoss, perturbationInputDifference,
      perturbationTest, Prod.fst_swap, Prod.snd_swap]
    ring
  let L := fun x : Z => mixedLinearizedLoss g (collisionPair x)
  let L' := fun x : Z => mixedLinearizedLoss g (collisionPair x).swap
  let G := fun x : Z => mixedLinearizedGain g (collisionPair x)
  let G' := fun x : Z => mixedLinearizedGain g (collisionPair x).swap
  unfold symmetricPerturbationPairing
  simp_rw [he]
  change (1 / 2 : ℝ) * (∫ x, (G + G') x - (L + L') x ∂K.collisionMeasure) = _
  have hGi : Integrable G K.collisionMeasure := hG
  have hGi' : Integrable G' K.collisionMeasure := hG'
  have hLi : Integrable L K.collisionMeasure := hL
  have hLi' : Integrable L' K.collisionMeasure := hL'
  rw [integral_sub (hGi.add hGi') (hLi.add hLi')]
  simp only [Pi.add_apply, integral_add hGi hGi', integral_add hLi hLi']
  change (1 / 2 : ℝ) *
    (((∫ x, G x ∂K.collisionMeasure) + ∫ x, G' x ∂K.collisionMeasure) -
      ((∫ x, L x ∂K.collisionMeasure) + ∫ x, L' x ∂K.collisionMeasure)) = _
  have hEL : (∫ x, L' x ∂K.collisionMeasure) = ∫ x, L x ∂K.collisionMeasure := hEqL
  have hEG : (∫ x, G' x ∂K.collisionMeasure) = ∫ x, G x ∂K.collisionMeasure := hEqG
  rw [hEL, hEG]
  change _ = (∫ x, G x ∂K.collisionMeasure) - ∫ x, L x ∂K.collisionMeasure
  ring

/-- The first quadratic term of the linearized collision operator is the
single-particle Dirichlet form on its finite domain. -/
theorem particleDirichletForm_toReal_eq_neg_symmetricPerturbationPairing
    (K : CollisionKernel d) {g : Vel d → ℝ} (hg : Measurable g)
    (hF : particleDirichletForm K g ≠ ⊤) :
    (particleDirichletForm K g).toReal = -symmetricPerturbationPairing K q g g := by
  have hA := memLp_particleTestDifference K hg hF
  have he (p : P × P) :
      perturbationInputDifference q g p *
        (perturbationTest g p.1 - perturbationTest g p.2) =
      -(particleTestDifference g p ^ 2) := by
    simp only [perturbationInputDifference, particleTestDifference, perturbationTest]
    ring
  unfold symmetricPerturbationPairing particleDirichletForm
  simp_rw [he, integral_neg]
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hA.aestronglyMeasurable.pow 2)]
  ring

/-- A bound on the signed mixed pairing controls the single-particle
energy by the full dissipation plus that error. -/
theorem particleDirichletForm_le_linearizedDirichletForm_add_of_mixed_le
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    {g : Vel d → ℝ} (hg : Measurable g) (hF : particleDirichletForm K g ≠ ⊤)
    {E : ℝ≥0∞} (hE : ENNReal.ofReal (symmetricPerturbationPairing K g q g) ≤ E) :
    particleDirichletForm K g ≤ linearizedDirichletForm K g + E := by
  have hpair := linearizedDirichletForm_toReal_eq_neg_symmetricPerturbationPairings K hk hb hg hF
  have hsingle := particleDirichletForm_toReal_eq_neg_symmetricPerturbationPairing K hg hF
  have hD : linearizedDirichletForm K g ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num) hF)
    (linearizedDirichletForm_le_two_mul_particleDirichletForm K hk hb hg)
  have he : (particleDirichletForm K g).toReal =
      (linearizedDirichletForm K g).toReal + symmetricPerturbationPairing K g q g := by
    linarith
  calc
    particleDirichletForm K g =
      ENNReal.ofReal ((linearizedDirichletForm K g).toReal +
        symmetricPerturbationPairing K g q g) := by rw [← he, ENNReal.ofReal_toReal hF]
    _ ≤ linearizedDirichletForm K g + E := by
      refine ENNReal.ofReal_add_le.trans ?_
      rw [ENNReal.ofReal_toReal hD]
      exact add_le_add_right hE _

end KineticTheory.Boltzmann
