import PDEResLib.KineticTheory.Boltzmann.Operator.LinearizedDirichletForm
import PDEResLib.KineticTheory.Boltzmann.Operator.WeakForm
import PDEResLib.Toolkit.MeasureTheory.Lp.LpInterpolation

/-!
# The symmetric pairing for Maxwellian perturbations

The two quadratic terms of the non-isotropic norm and the Cauchy–Schwarz
step of AMUXY JFA (2012), equation (3.2).
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- The standard Maxwellian in dimension `d`. -/
local notation "μ" => stdMaxwellian d

/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel d ↦ Real.sqrt (stdMaxwellian d v)

/-- An ordered pair of velocities. -/
local notation "P" => (Vel d × Vel d)

/-- Local notation for `(P × sphere (0 : Vel d) 1)`. -/
local notation "Z" => (P × sphere (0 : Vel d) 1)

/-- The square of the non-isotropic norm of AMUXY JFA (2012), p. 919. -/
def nonIsotropicEnergy (K : CollisionKernel d) (h : Vel d → ℝ) : ℝ≥0∞ :=
  (∫⁻ x : Z, ENNReal.ofReal
    (μ x.1.2 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2) ∂K.collisionMeasure) +
  (∫⁻ x : Z, ENNReal.ofReal
    (h x.1.2 ^ 2 * (q (postVel x.1.1 x.1.2 x.2) - q x.1.1) ^ 2) ∂K.collisionMeasure)

/-- Collision difference of the product of the first and second inputs. -/
def perturbationInputDifference (f g : Vel d → ℝ) (p : P × P) : ℝ :=
  f p.2.2 * g p.2.1 - f p.1.2 * g p.1.1

/-- The symmetric collision integral for the Maxwellian perturbation. -/
def symmetricPerturbationPairing (K : CollisionKernel d) (f g h : Vel d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : Z, perturbationInputDifference f g (collisionPair x) *
    (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2)
      ∂K.collisionMeasure

/-- Simultaneously exchanging the particle labels and reversing the sphere
direction preserves the collision measure. -/
theorem lintegral_collisionPair_swap_labels (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    {F : P × P → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : Z, F (collisionPair x) ∂K.collisionMeasure) =
      ∫⁻ x : Z, F ((collisionPair x).1.swap, (collisionPair x).2.swap) ∂K.collisionMeasure := by
  let A := LinearIsometryEquiv.neg ℝ (E := Vel d)
  let S := PDEResLib.sphereMeasurableEquiv A
  let T (x : Z) : Z := (x.1.swap, S x.2)
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure d)
  have hT : MeasurePreserving T ν ν :=
    Measure.measurePreserving_swap.prod (PDEResLib.measurePreserving_sphereMeasurableEquiv A
      A.measurePreserving)
  let b (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  have hb₀ : Measurable b := ENNReal.measurable_ofReal.comp
    (K.measurable_B_comp hk hb
      ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))
      (measurable_subtypeVal.comp measurable_snd))
  have hbd (x : Z) : b (T x) = b x := by
    change ENNReal.ofReal (K.B (x.1.2 - x.1.1) (-(x.2 : Vel d))) =
      ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
    rw [show x.1.2 - x.1.1 = -(x.1.1 - x.1.2) by abel]
    simp only [CollisionKernel.B, norm_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hp (x : Z) :
      collisionPair (T x) = ((collisionPair x).1.swap, (collisionPair x).2.swap) := by
    change ((x.1.2, x.1.1), (postVel x.1.2 x.1.1 (-(x.2 : Vel d)),
      postVelStar x.1.2 x.1.1 (-(x.2 : Vel d)))) =
        ((x.1.2, x.1.1), (postVelStar x.1.1 x.1.2 x.2, postVel x.1.1 x.1.2 x.2))
    have hn : ‖x.1.2 + -x.1.1‖ = ‖x.1.1 + -x.1.2‖ := norm_sub_rev _ _
    simp only [postVel, postVelStar, add_comm x.1.2 x.1.1, sub_eq_add_neg, hn, smul_neg, neg_neg]
  change (∫⁻ x, F (collisionPair x) ∂ν.withDensity b) =
    ∫⁻ x, F ((collisionPair x).1.swap, (collisionPair x).2.swap) ∂ν.withDensity b
  have hleft : Measurable (fun x : Z ↦ F (collisionPair x)) :=
    hF.comp continuous_collisionPair.measurable
  have hright : Measurable fun x : Z ↦ F ((collisionPair x).1.swap, (collisionPair x).2.swap) := by
    have he : (fun x : Z ↦ F ((collisionPair x).1.swap, (collisionPair x).2.swap)) =
        (fun x : Z ↦ F (collisionPair x)) ∘ T := funext fun x ↦ congrArg F (hp x).symm
    rw [he]
    exact hleft.comp hT.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hb₀ hleft,
    lintegral_withDensity_eq_lintegral_mul _ hb₀ hright]
  have hm : Measurable fun x : Z ↦ b x * F (collisionPair x) :=
    hb₀.mul (hF.comp continuous_collisionPair.measurable)
  refine (hT.lintegral_comp hm).symm.trans ?_
  exact lintegral_congr fun x ↦ by simp only [hbd, hp, Pi.mul_apply]

/-- The two unweighted quadratic terms controlling the product difference
in AMUXY JFA (2012), equation (3.2). -/
theorem lintegral_perturbationInputDifference_sq_le (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    {f g : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x : Z, ENNReal.ofReal (perturbationInputDifference f g (collisionPair x) ^ 2)
        ∂K.collisionMeasure) ≤
      2 * ((∫⁻ x : Z, ENNReal.ofReal
        (f x.1.2 ^ 2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) ∂K.collisionMeasure) +
        (∫⁻ x : Z, ENNReal.ofReal
          (g x.1.2 ^ 2 * (f (postVel x.1.1 x.1.2 x.2) - f x.1.1) ^ 2) ∂K.collisionMeasure)) := by
  let a (p : P × P) := f p.2.2 * (g p.2.1 - g p.1.1)
  let b (p : P × P) := g p.1.1 * (f p.2.2 - f p.1.2)
  let A (p : P × P) := ENNReal.ofReal (a p ^ 2)
  let B (p : P × P) := ENNReal.ofReal (b p ^ 2)
  have hA : Measurable A := by unfold A a; fun_prop
  have hB : Measurable B := by unfold B b; fun_prop
  have he (p : P × P) :
      ENNReal.ofReal (perturbationInputDifference f g p ^ 2) ≤ 2 * (A p + B p) := by
    have hs : perturbationInputDifference f g p = a p + b p := by
      unfold perturbationInputDifference a b
      ring
    rw [hs]
    unfold A B
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (a p - b p)]
  have hp := (continuous_collisionPair (d := d)).measurable
  have hmA : Measurable (fun x : Z ↦ A (collisionPair x)) := hA.comp hp
  have hmB : Measurable (fun x : Z ↦ B (collisionPair x)) := hB.comp hp
  refine (lintegral_mono fun x ↦ he (collisionPair x)).trans_eq ?_
  have hm : Measurable fun x : Z ↦ A (collisionPair x) + B (collisionPair x) := hmA.add hmB
  rw [lintegral_const_mul _ hm, lintegral_add_left hmA,
    lintegral_collisionPair_swap_labels K hk hb hB, ← lintegral_map hA hp,
    map_collisionPair_eq K hk hb, lintegral_map hA (continuous_swap.comp
      continuous_collisionPair).measurable]
  congr 1
  congr 1
  · apply lintegral_congr
    intro x
    unfold A a
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, mul_pow, collisionPair]
    congr 1
    ring
  · apply lintegral_congr
    intro x
    unfold B b
    simp only [Prod.fst_swap, Prod.snd_swap, mul_pow, collisionPair]

/-- The squared difference of two products is bounded by the squared differences of the factors. -/
private theorem sq_sub_mul_le (a a' b b' : ℝ) :
    (a * b - a' * b') ^ 2 ≤ 2 * (b' ^ 2 * (a' - a) ^ 2 + a ^ 2 * (b' - b) ^ 2) := by
  have h := sq_nonneg (b' * (a - a') - a * (b - b'))
  nlinarith only [h]

/-- The squared difference of the weighted test is bounded by twice the
non-isotropic energy. This step needs no angular size bound. -/
theorem lintegral_perturbationTest_sub_sq_le (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang) {h : Vel d → ℝ} (hh : Measurable h) :
    (∫⁻ x : Z, ENNReal.ofReal
      ((perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2) ^ 2)
      ∂K.collisionMeasure) ≤ 2 * nonIsotropicEnergy K h := by
  let A (p : P × P) := μ p.2.2 * (h p.2.1 - h p.1.1) ^ 2
  let B (p : P × P) := h p.1.1 ^ 2 * (q p.2.2 - q p.1.2) ^ 2
  have hμ : Continuous μ := continuous_maxwellian
  have hq : Continuous q := Real.continuous_sqrt.comp hμ
  have hA : Measurable A := by unfold A; fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  have hkA := ENNReal.measurable_ofReal.comp hA
  have hkB := ENNReal.measurable_ofReal.comp hB
  have hsA : (∫⁻ x : Z, ENNReal.ofReal (A (collisionPair x)) ∂K.collisionMeasure) =
      ∫⁻ x : Z, ENNReal.ofReal (A (collisionPair x).swap) ∂K.collisionMeasure := by
    change (∫⁻ x : Z, (ENNReal.ofReal ∘ A) (collisionPair x) ∂K.collisionMeasure) =
      ∫⁻ x : Z, (ENNReal.ofReal ∘ A) ((Prod.swap ∘ collisionPair) x) ∂K.collisionMeasure
    rw [← lintegral_map hkA continuous_collisionPair.measurable, map_collisionPair_eq K hk hb,
      lintegral_map hkA (continuous_swap.comp continuous_collisionPair).measurable]
  have hsB : (∫⁻ x : Z, ENNReal.ofReal (B (collisionPair x)) ∂K.collisionMeasure) =
      ∫⁻ x : Z, ENNReal.ofReal (B ((collisionPair x).1.swap, (collisionPair x).2.swap))
        ∂K.collisionMeasure :=
    lintegral_collisionPair_swap_labels K hk hb hkB
  have he (p : P × P) :
      ENNReal.ofReal ((perturbationTest h p.1 - perturbationTest h p.2) ^ 2) ≤
        2 * (ENNReal.ofReal (A p) + ENNReal.ofReal (B p)) := by
    have hA₀ : 0 ≤ A p := mul_nonneg (stdMaxwellian_pos _).le (sq_nonneg _)
    have hB₀ : 0 ≤ B p := by unfold B; positivity
    rw [← ENNReal.ofReal_add hA₀ hB₀, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    have hs := sq_sub_mul_le (h p.1.1) (h p.2.1) (q p.1.2) (q p.2.2)
    have hqs : (q p.2.2) ^ 2 = μ p.2.2 := Real.sq_sqrt (stdMaxwellian_pos _).le
    rw [hqs] at hs
    rw [mul_comm (h p.1.1), mul_comm (h p.2.1)] at hs
    simpa only [A, B, perturbationTest] using hs
  refine (lintegral_mono fun x ↦ he (collisionPair x)).trans_eq ?_
  have hmA : Measurable fun x : Z ↦ ENNReal.ofReal (A (collisionPair x)) :=
    hkA.comp continuous_collisionPair.measurable
  have hmB : Measurable fun x : Z ↦ ENNReal.ofReal (B (collisionPair x)) :=
    hkB.comp continuous_collisionPair.measurable
  have hm : Measurable fun x : Z ↦
      ENNReal.ofReal (A (collisionPair x)) + ENNReal.ofReal (B (collisionPair x)) := hmA.add hmB
  rw [lintegral_const_mul _ hm, lintegral_add_left hmA, hsA, hsB]
  refine congrArg (fun x : ℝ≥0∞ ↦ 2 * x) ?_
  unfold nonIsotropicEnergy
  refine congrArg (fun x : ℝ≥0∞ ↦
    x + ∫⁻ y : Z, ENNReal.ofReal (B ((collisionPair y).1.swap, (collisionPair y).2.swap))
      ∂K.collisionMeasure) ?_
  exact lintegral_congr fun x ↦ congrArg ENNReal.ofReal (by
    unfold A collisionPair
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring)

/-- Pre/post exchange symmetrizes the integrable gain-minus-loss pairing. -/
theorem symmetricPerturbationPairing_eq_integral (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    {f g h : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hI : Integrable (fun x : Z ↦ perturbationInputDifference f g (collisionPair x) *
      perturbationTest h (collisionPair x).1) K.collisionMeasure) :
    symmetricPerturbationPairing K f g h =
      ∫ x : Z, perturbationInputDifference f g (collisionPair x) *
        perturbationTest h (collisionPair x).1 ∂K.collisionMeasure := by
  let A (p : P × P) := perturbationInputDifference f g p * perturbationTest h p.1
  have hμ : Continuous μ := continuous_maxwellian
  have hq : Continuous q := Real.continuous_sqrt.comp hμ
  have hA : Measurable A := by unfold A perturbationInputDifference perturbationTest; fun_prop
  have hi : Integrable (fun x : Z ↦ A (collisionPair x).swap) K.collisionMeasure :=
    (integrable_comp_collisionPair_iff K hk hb hA.stronglyMeasurable).mp hI
  have hs := integral_comp_collisionPair_eq K hk hb hA.stronglyMeasurable
  have he (p : P × P) : perturbationInputDifference f g p *
      (perturbationTest h p.1 - perturbationTest h p.2) = A p + A p.swap := by
    unfold A perturbationInputDifference
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  unfold symmetricPerturbationPairing
  simp only [he]
  rw [integral_add (show Integrable (fun x : Z ↦ A (collisionPair x)) K.collisionMeasure
    from hI) hi, ← hs]
  change 1 / 2 * (_ + _) = ∫ x : Z, A (collisionPair x) ∂K.collisionMeasure
  ring

/-- The symmetric pairing agrees with the Maxwellian conjugation of the
cutoff weak operator when the gain and loss integrals converge absolutely. -/
theorem symmetricPerturbationPairing_eq_cutoff_weakCollision (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    {f g h : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hloss : Integrable (fun x : Z ↦
      f (collisionPair x).1.2 * g (collisionPair x).1.1 * perturbationTest h (collisionPair x).1)
      K.collisionMeasure)
    (hgain : Integrable (fun x : Z ↦
      f (collisionPair x).2.2 * g (collisionPair x).2.1 * perturbationTest h (collisionPair x).1)
      K.collisionMeasure) :
    symmetricPerturbationPairing K f g h =
      Cutoff.weakCollision K (fun v ↦ q v * f v) (fun v ↦ q v * g v) (fun v ↦ h v / q v) := by
  let A (p : P × P) := f p.2.2 * g p.2.1 * perturbationTest h p.1
  let L (p : P × P) := f p.1.2 * g p.1.1 * perturbationTest h p.1
  have hμ : Continuous μ := continuous_maxwellian
  have hq : Continuous q := Real.continuous_sqrt.comp hμ
  have hA : Measurable A := by unfold A perturbationTest; fun_prop
  have hgain' : Integrable (fun x : Z ↦ A (collisionPair x).swap) K.collisionMeasure :=
    (integrable_comp_collisionPair_iff K hk hb hA.stronglyMeasurable).mp hgain
  have hI : Integrable (fun x : Z ↦
      perturbationInputDifference f g (collisionPair x) * perturbationTest h (collisionPair x).1)
      K.collisionMeasure := by
    refine (hgain.sub hloss).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply, perturbationInputDifference, sub_mul]
  have he (x : Z) :
      A (collisionPair x).swap - L (collisionPair x) =
        (q x.1.2 * f x.1.2) * (q x.1.1 * g x.1.1) *
          (h (postVel x.1.1 x.1.2 x.2) / q (postVel x.1.1 x.1.2 x.2) - h x.1.1 / q x.1.1) := by
    have hp (v : Vel d) : 0 < q v := Real.sqrt_pos.2 (stdMaxwellian_pos v)
    have hg' := sqrt_stdMaxwellian_mul_post x.1.1 x.1.2 x.2 (norm_eq_of_mem_sphere x.2)
    let v' := postVel x.1.1 x.1.2 x.2
    let u' := postVelStar x.1.1 x.1.2 x.2
    change q v' * q u' = q x.1.1 * q x.1.2 at hg'
    change f x.1.2 * g x.1.1 * (q u' * h v') -
      f x.1.2 * g x.1.1 * (q x.1.2 * h x.1.1) =
        (q x.1.2 * f x.1.2) * (q x.1.1 * g x.1.1) * (h v' / q v' - h x.1.1 / q x.1.1)
    rw [mul_sub]
    congr 1
    · calc
        _ = f x.1.2 * g x.1.1 * ((q v' * q u') * (h v' / q v')) := by
          field_simp [(hp v').ne']
        _ = _ := by rw [hg']; ring
    · field_simp [(hp x.1.1).ne']
  rw [symmetricPerturbationPairing_eq_integral K hk hb hf hg hh hI]
  calc
    _ = (∫ x : Z, A (collisionPair x) ∂K.collisionMeasure) -
        (∫ x : Z, L (collisionPair x) ∂K.collisionMeasure) := by
      rw [← integral_sub hgain hloss]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by simp only [perturbationInputDifference, sub_mul]
    _ = ∫ x : Z, A (collisionPair x).swap - L (collisionPair x) ∂K.collisionMeasure := by
      rw [integral_comp_collisionPair_eq K hk hb hA.stronglyMeasurable,
        integral_sub hgain' hloss]
    _ = _ := by
      rw [integral_collisionMeasure K hk hb]
      have hi : Integrable (fun x : Z ↦ K.B (x.1.1 - x.1.2) x.2 •
          (A (collisionPair x).swap - L (collisionPair x)))
          ((volume.prod volume).prod (sphereMeasure d)) :=
        (integrable_collisionMeasure_iff K hk hb).mp (hgain'.sub hloss)
      rw [← integral_integral_integral_eq_integral_prod hi]
      unfold Cutoff.weakCollision
      refine integral_congr_ae (ae_of_all _ fun v ↦ integral_congr_ae (ae_of_all _ fun vs ↦
        integral_congr_ae (ae_of_all _ fun σ ↦ ?_)))
      dsimp only
      rw [he]
      simp only [smul_eq_mul]
      ring

/-- Absolute integrability bound for the product of the collision differences
in the symmetric Maxwellian-perturbation pairing. -/
theorem lintegral_enorm_perturbationDifferences_le (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    {f g h : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ x : Z, ‖perturbationInputDifference f g (collisionPair x) *
      (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2)‖ₑ
      ∂K.collisionMeasure) ≤
      (∫⁻ x : Z, ENNReal.ofReal (perturbationInputDifference f g (collisionPair x) ^ 2)
        ∂K.collisionMeasure) ^ (1 / 2 : ℝ) *
      (2 * nonIsotropicEnergy K h) ^ (1 / 2 : ℝ) := by
  let F (x : Z) := perturbationInputDifference f g (collisionPair x)
  let G (x : Z) := perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2
  have hμ : Continuous μ := continuous_maxwellian
  have hq : Continuous q := Real.continuous_sqrt.comp hμ
  have hp := (continuous_collisionPair (d := d)).measurable
  have hF : Measurable F := by unfold F perturbationInputDifference; fun_prop
  have hG : Measurable G := by unfold G perturbationTest; fun_prop
  have hFn : AEMeasurable (fun x ↦ ‖F x‖ₑ) K.collisionMeasure :=
    (measurable_eNorm.comp hF).aemeasurable
  have hGn : AEMeasurable (fun x ↦ ‖G x‖ₑ) K.collisionMeasure :=
    (measurable_eNorm.comp hG).aemeasurable
  have he (t : ℝ) : ‖t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (t ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
  have hc := Inequalities.lintegral_mul_mul_le
    (w := fun _ : Z ↦ 1) aemeasurable_const hFn hGn
  simp only [one_mul, he] at hc
  change (∫⁻ x, ‖F x * G x‖ₑ ∂K.collisionMeasure) ≤ _
  simp only [eNorm_mul]
  refine hc.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
  exact lintegral_perturbationTest_sub_sq_le K hk hb hh

/-- Cauchy–Schwarz reduces the symmetric pairing to the input-product
difference and the non-isotropic energy of its test. -/
theorem enorm_symmetricPerturbationPairing_le (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    {f g h : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    ‖symmetricPerturbationPairing K f g h‖ₑ ≤
      (1 / 2 : ℝ≥0∞) *
      (∫⁻ x : Z, ENNReal.ofReal (perturbationInputDifference f g (collisionPair x) ^ 2)
        ∂K.collisionMeasure) ^ (1 / 2 : ℝ) *
      (2 * nonIsotropicEnergy K h) ^ (1 / 2 : ℝ) := by
  have hhalf : ‖(1 / 2 : ℝ)‖ₑ = (1 / 2 : ℝ≥0∞) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  unfold symmetricPerturbationPairing
  rw [eNorm_mul, hhalf, mul_assoc]
  exact mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_enorm_perturbationDifferences_le K hk hb hf hg hh)) _

/-- Finite input-product difference energy and finite test energy imply
absolute integrability of the symmetric pairing. -/
theorem integrable_perturbationDifferences_of_energy (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    {f g h : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfg : (∫⁻ x : Z, ENNReal.ofReal (perturbationInputDifference f g (collisionPair x) ^ 2)
      ∂K.collisionMeasure) ≠ ⊤)
    (henergy : nonIsotropicEnergy K h ≠ ⊤) :
    Integrable (fun x : Z ↦ perturbationInputDifference f g (collisionPair x) *
      (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2))
      K.collisionMeasure := by
  have hμ : Continuous μ := continuous_maxwellian
  have hq : Continuous q := Real.continuous_sqrt.comp hμ
  have hp := (continuous_collisionPair (d := d)).measurable
  refine ⟨Measurable.aestronglyMeasurable ?_, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  · unfold perturbationInputDifference perturbationTest
    fun_prop
  · refine (lintegral_enorm_perturbationDifferences_le K hk hb hf hg hh).trans_lt ?_
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfg)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top (by norm_num) henergy)))

/-- Angular truncations converge against an integrable function on
collision pairs that vanishes when the incoming and outgoing pairs coincide. -/
theorem tendsto_integral_collisionPair_angularTruncation (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang) {D : P × P → ℝ}
    (hD : ∀ p : P, D (p, p) = 0)
    (hI : Integrable (fun x : Z ↦ D (collisionPair x)) K.collisionMeasure) :
    Tendsto (fun ε ↦ ∫ x : Z, D (collisionPair x) ∂(K.angularTruncation ε).collisionMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : Z, D (collisionPair x) ∂K.collisionMeasure)) := by
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure d)
  let F (x : Z) := K.B (x.1.1 - x.1.2) x.2 • D (collisionPair x)
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖
  let J (ε : ℝ) (x : Z) := if ε < Real.arccos (t x) then F x else 0
  have hF : Integrable F ν := (integrable_collisionMeasure_iff K hk hb).mp hI
  have ht : Measurable t := by unfold t; fun_prop
  have hJ (ε : ℝ) : AEStronglyMeasurable (J ε) ν := by
    have hs : MeasurableSet {x | ε < Real.arccos (t x)} :=
      measurableSet_lt measurable_const (Real.continuous_arccos.measurable.comp ht)
    exact hF.aestronglyMeasurable.indicator hs
  have hbound (ε : ℝ) (x : Z) : ‖J ε x‖ ≤ ‖F x‖ := by
    unfold J
    split_ifs <;> simp
  have hpoint (x : Z) : Tendsto (fun ε ↦ J ε x) (𝓝[>] 0) (𝓝 (F x)) := by
    have hx := norm_eq_of_mem_sphere x.2
    rcases (abs_le.mp (PDEResLib.abs_inner_div_norm_le_one (x.1.1 - x.1.2) hx)).2.lt_or_eq
      with hlt | heq
    · have ha : 0 < Real.arccos (t x) := Real.arccos_pos.mpr hlt
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds ha)] with ε hε
      exact (ite_eq_left hε).symm
    · have hp0 : ‖postVelStar (x.1.1 - x.1.2) 0 x.2‖ ^ 2 = 0 := by
        rw [norm_postVelStar_zero_sq_eq _ hx, heq]
        ring
      have hp : postVel x.1.1 x.1.2 x.2 = x.1.1 := by
        have h0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hp0)
        have he := postVel_sub_self_eq_neg x.1.1 x.1.2 (x.2 : Vel d)
        rwa [h0, neg_zero, sub_eq_zero] at he
      have hps : postVelStar x.1.1 x.1.2 x.2 = x.1.2 := by
        have he := postVel_add_postVelStar x.1.1 x.1.2 (x.2 : Vel d)
        rw [hp] at he
        exact add_left_cancel he
      have hz : F x = 0 := by
        unfold F
        rw [show collisionPair x = (x.1, x.1) by simp [collisionPair, hp, hps], hD, smul_zero]
      simp [J, hz]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖F x‖) (Eventually.of_forall hJ)
    (Eventually.of_forall fun ε ↦ ae_of_all ν (hbound ε))
    hF.norm (ae_of_all ν hpoint)
  have hfull : (∫ x : Z, D (collisionPair x) ∂K.collisionMeasure) = ∫ x, F x ∂ν :=
    integral_collisionMeasure K hk hb _
  have hcut (ε : ℝ) : (∫ x : Z, D (collisionPair x)
      ∂(K.angularTruncation ε).collisionMeasure) = ∫ x, J ε x ∂ν := by
    rw [integral_collisionMeasure (K.angularTruncation ε) hk
      (K.measurable_angularTruncation_ang hb ε)]
    apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    change (K.angularTruncation ε).B (x.1.1 - x.1.2) x.2 • D (collisionPair x) = J ε x
    rw [CollisionKernel.angularTruncation_B]
    unfold J F t Boltzmann.angularTruncation
    split_ifs <;> simp [CollisionKernel.B]
  simp_rw [hcut, hfull]
  exact hlim

/-- Angular truncation converges to the symmetric pairing whenever the
product of the two collision differences is integrable. -/
theorem tendsto_symmetricPerturbationPairing_angularTruncation (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang) {f g h : Vel d → ℝ}
    (hI : Integrable (fun x : Z ↦ perturbationInputDifference f g (collisionPair x) *
      (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2))
      K.collisionMeasure) :
    Tendsto (fun ε ↦ symmetricPerturbationPairing (K.angularTruncation ε) f g h)
      (𝓝[>] (0 : ℝ)) (𝓝 (symmetricPerturbationPairing K f g h)) := by
  let D (p : P × P) := perturbationInputDifference f g p *
    (perturbationTest h p.1 - perturbationTest h p.2)
  have hD (p : P) : D (p, p) = 0 := by simp [D]
  exact (tendsto_integral_collisionPair_angularTruncation K hk hb hD hI).const_mul _

namespace NonCutoff

/-- The collision measure is insensitive to the kinetic factor on the velocity diagonal. -/
theorem collisionMeasure_congr_kin_of_pos {K J : CollisionKernel 3}
    (hkin : ∀ r > 0, K.kin r = J.kin r) (hang : K.ang = J.ang) :
    K.collisionMeasure = J.collisionMeasure := by
  have hset : MeasurableSet {p : Vel 3 × Vel 3 | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hp : ∀ᵐ p : Vel 3 × Vel 3 ∂(volume.prod volume), p.1 ≠ p.2 := by
    rw [Measure.ae_prod_iff_ae_ae hset]
    exact ae_of_all _ fun v ↦ by
      filter_upwards [(volume : Measure (Vel 3)).ae_ne v] with w hw
      exact Ne.symm hw
  unfold CollisionKernel.collisionMeasure
  apply withDensity_congr_ae
  filter_upwards [Measure.ae_prod_iff_ae_ae (hset.preimage measurable_fst) |>.mpr
    (hp.mono fun p hp ↦ ae_of_all (sphereMeasure 3) fun _ ↦ hp)] with x hx
  unfold CollisionKernel.B
  rw [hkin _ (norm_pos_iff.mpr (sub_ne_zero.mpr hx)), hang]

end NonCutoff

end KineticTheory.Boltzmann

-- Generate the equation lemma in its defining module for independent importers.
attribute [local simp] KineticTheory.Boltzmann.nonIsotropicEnergy.eq_1
