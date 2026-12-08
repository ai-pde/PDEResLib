import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.CollisionMeasure
import PDEResearchLib.KineticTheory.Foundations.Hydrodynamics
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-! # The quadratic form of the linearized Boltzmann collision operator

The Maxwellian-weighted collision difference, the Dirichlet form of the linearized operator for
an arbitrary collision kernel, and its symmetrization and loss/gain splitting for any collision
measure with pre/post and particle-label symmetry. See Mouhot–Strain (2007), §1.2 and §4.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel d => Real.sqrt (stdMaxwellian d v)
/-- An ordered pair of velocities. -/
local notation "P" => Vel d × Vel d
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- Local notation for `(Vel d × Vel d) × (Vel d × Vel d)`. -/
local notation "Pairs" => (Vel d × Vel d) × (Vel d × Vel d)

/-! ### The Maxwellian-weighted test -/

section MaxwellianTest

/-- The standard Maxwellian in dimension `d`. -/
local notation "μ" => stdMaxwellian d

/-- The Maxwellian-weighted test evaluated on a colliding velocity pair. -/
def perturbationTest (h : Vel d → ℝ) (p : P) : ℝ :=
  q p.2 * h p.1

/-- The square root of the standard Maxwellian satisfies detailed balance. -/
theorem sqrt_stdMaxwellian_mul_post (v vs σ : Vel d) (hσ : ‖σ‖ = 1) :
    q (postVel v vs σ) * q (postVelStar v vs σ) = q v * q vs := by
  have hμ : μ (postVel v vs σ) * μ (postVelStar v vs σ) = μ v * μ vs := by
    let c := (2 * Real.pi) ^ (-(d : ℝ) / 2)
    have he : -(‖postVel v vs σ‖ ^ 2) / 2 + -(‖postVelStar v vs σ‖ ^ 2) / 2 =
        -(‖v‖ ^ 2) / 2 + -(‖vs‖ ^ 2) / 2 := by
      linarith [norm_sq_postVel_add (v := v) (vs := vs) hσ]
    simp only [stdMaxwellian_def]
    change (c * Real.exp _) * (c * Real.exp _) = (c * Real.exp _) * (c * Real.exp _)
    calc
      _ = c ^ 2 * Real.exp (-(‖postVel v vs σ‖ ^ 2) / 2 + -(‖postVelStar v vs σ‖ ^ 2) / 2) := by
        rw [Real.exp_add]
        ring
      _ = _ := by rw [he, Real.exp_add]; ring
  rw [← Real.sqrt_mul (stdMaxwellian_pos _).le,
    ← Real.sqrt_mul (stdMaxwellian_pos _).le, hμ]

end MaxwellianTest

/-- If `g` is measurable, then `perturbationTest g` is measurable. -/
theorem measurable_perturbationTest {g : Vel d → ℝ} (hg : Measurable g) :
    Measurable (perturbationTest g) := by
  have hq : Continuous (fun v : Vel d => Real.sqrt (stdMaxwellian d v)) :=
    (continuous_maxwellian (ρ := 1) (u := 0) (θ := 1)).sqrt
  exact (hq.measurable.comp measurable_snd).mul (hg.comp measurable_fst)

/-! ### The linearized Dirichlet form -/

/-- The change in the symmetric Maxwellian-weighted perturbation of a colliding pair. -/
def linearizedDifference (g : Vel d → ℝ) (x : Z) : ℝ :=
  let p := collisionPair x
  perturbationTest g p.2 + perturbationTest g p.2.swap -
    (perturbationTest g p.1 + perturbationTest g p.1.swap)

/-- The Dirichlet form in the normalization by the square root of the standard Maxwellian.
See Mouhot–Strain (2007), §1.2. The lower integral allows infinite form energy. -/
def linearizedDirichletForm (K : CollisionKernel d) (g : Vel d → ℝ) : ℝ≥0∞ :=
  (1 / 4 : ℝ≥0∞) * ∫⁻ x : Z, ENNReal.ofReal (linearizedDifference g x ^ 2) ∂K.collisionMeasure

/-- `linearizedDifference (fun w => g w - h w) x` equals `linearizedDifference g x -
linearizedDifference h x`. -/
private theorem linearizedDifference_sub (g h : Vel d → ℝ) (x : Z) :
    linearizedDifference (fun w => g w - h w) x =
      linearizedDifference g x - linearizedDifference h x := by
  simp only [linearizedDifference, perturbationTest, mul_sub]
  ring

/-- If `ψ` is a collision invariant, then `linearizedDifference (fun w => q w * ψ w) x` vanishes.
-/
private theorem linearizedDifference_mul_invariant_eq_zero {ψ : Vel d → ℝ}
    (hψ : IsCollisionInvariant ψ) (x : Z) :
    linearizedDifference (fun w => q w * ψ w) x = 0 := by
  let v := x.1.1
  let vs := x.1.2
  let σ : Vel d := x.2
  let w := postVel v vs σ
  let ws := postVelStar v vs σ
  have hσ : ‖σ‖ = 1 := norm_eq_of_mem_sphere x.2
  have hBalance : q w * q ws = q v * q vs := sqrt_stdMaxwellian_mul_post v vs σ hσ
  have hSum : ψ w + ψ ws = ψ v + ψ vs := by
    obtain ⟨a, b, c, h⟩ := hψ
    simp only [h]
    calc
      _ = 2 * a + ⟪b, w + ws⟫ + c * (‖w‖ ^ 2 + ‖ws‖ ^ 2) := by
        rw [inner_add_right]
        ring
      _ = 2 * a + ⟪b, v + vs⟫ + c * (‖v‖ ^ 2 + ‖vs‖ ^ 2) := by
        rw [show w + ws = v + vs from postVel_add_postVelStar v vs σ,
          show ‖w‖ ^ 2 + ‖ws‖ ^ 2 = ‖v‖ ^ 2 + ‖vs‖ ^ 2 from norm_sq_postVel_add hσ]
      _ = _ := by rw [inner_add_right]; ring
  change q ws * (q w * ψ w) + q w * (q ws * ψ ws) -
    (q vs * (q v * ψ v) + q v * (q vs * ψ vs)) = 0
  calc
    _ = (q w * q ws) * (ψ w + ψ ws) - (q v * q vs) * (ψ v + ψ vs) := by ring
    _ = 0 := by rw [hBalance, hSum, sub_self]

/-- The macroscopic projection contributes zero to the linearized collision difference. -/
theorem linearizedDifference_macroProj_eq_zero (g : Vel d → ℝ) (x : Z) :
    linearizedDifference (macroProj 0 1 g) x = 0 := by
  let ψ := projPoly 1 (0 : Vel d) 1 (fun w => q w * g w)
  have hProj : macroProj 0 1 g = fun w => q w * ψ w := by
    funext w
    have h := sqrt_mul_macroProj (u := (0 : Vel d)) one_pos g w
    rw [projM_eq one_pos one_pos] at h
    change q w * macroProj 0 1 g w = stdMaxwellian d w * ψ w at h
    have hq : 0 < q w := Real.sqrt_pos.2 (maxwellian_pos one_pos one_pos w)
    have hqSq : q w * q w = stdMaxwellian d w :=
      Real.mul_self_sqrt (maxwellian_pos (u := (0 : Vel d)) one_pos one_pos w).le
    apply mul_left_cancel₀ hq.ne'
    simpa only [← mul_assoc, hqSq] using h
  rw [hProj]
  exact linearizedDifference_mul_invariant_eq_zero (isCollisionInvariant_projPoly _) x

/-- Subtracting the macroscopic projection leaves the linearized Dirichlet form unchanged. -/
theorem linearizedDirichletForm_sub_macroProj (K : CollisionKernel d) (g : Vel d → ℝ) :
    linearizedDirichletForm K (fun w => g w - macroProj 0 1 g w) =
      linearizedDirichletForm K g := by
  unfold linearizedDirichletForm
  simp_rw [linearizedDifference_sub, linearizedDifference_macroProj_eq_zero, sub_zero]

/-! ### Symmetrization and the loss/gain splitting -/

/-- The sum of the two Maxwellian-weighted tests on a velocity pair. -/
def linearizedPairTest (g : Vel d → ℝ) (p : Vel d × Vel d) : ℝ :=
  perturbationTest g p + perturbationTest g p.swap

/-- Pre/post symmetrization identifies the real collision energy with its incoming
pairing for any collision measure with pre/post exchange symmetry. -/
theorem linearizedEnergy_toReal_eq_of_map_swap {μ : Measure Z}
    (hMap : μ.map collisionPair = μ.map (Prod.swap ∘ collisionPair))
    {g : Vel d → ℝ} (hg : Measurable g)
    (hi : Integrable (fun x : Z =>
      -linearizedDifference g x * linearizedPairTest g (collisionPair x).1) μ) :
    ((1 / 4 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (linearizedDifference g x ^ 2) ∂μ).toReal =
      (1 / 2 : ℝ) * ∫ x, -linearizedDifference g x * linearizedPairTest g (collisionPair x).1
        ∂μ := by
  let F (p : Pairs) :=
    (linearizedPairTest g p.1 - linearizedPairTest g p.2) * linearizedPairTest g p.1
  have hw : Measurable (linearizedPairTest g) := by
    have hq : Continuous (fun w : Vel d => Real.sqrt (stdMaxwellian d w)) :=
      (continuous_maxwellian (ρ := 1) (u := 0) (θ := 1)).sqrt
    unfold linearizedPairTest perturbationTest
    exact ((hq.measurable.comp measurable_snd).mul (hg.comp measurable_fst)).add
      ((hq.measurable.comp measurable_fst).mul (hg.comp measurable_snd))
  have hF : Measurable F := ((hw.comp measurable_fst).sub (hw.comp measurable_snd)).mul
    (hw.comp measurable_fst)
  have hI : Integrable (F ∘ collisionPair) μ := by
    refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [F, Function.comp_apply, linearizedDifference, linearizedPairTest]
    ring
  have hMeas := continuous_collisionPair (d := d) |>.measurable
  have hSwap := continuous_swap.measurable.comp hMeas
  have hJ : Integrable (F ∘ (Prod.swap ∘ collisionPair)) μ := by
    rw [← integrable_map_measure hF.aestronglyMeasurable hSwap.aemeasurable, ← hMap]
    exact (integrable_map_measure hF.aestronglyMeasurable hMeas.aemeasurable).2 hI
  have hEq : (∫ x, F (collisionPair x) ∂μ) = ∫ x, F ((collisionPair x).swap) ∂μ := by
    rw [← integral_map hMeas.aemeasurable hF.aestronglyMeasurable, hMap,
      integral_map hSwap.aemeasurable hF.aestronglyMeasurable]
    rfl
  have hsq (x : Z) : linearizedDifference g x ^ 2 =
      F (collisionPair x) + F ((collisionPair x).swap) := by
    simp only [F, linearizedDifference, linearizedPairTest, Prod.fst_swap, Prod.snd_swap]
    ring
  have hS : Integrable (fun x => linearizedDifference g x ^ 2) μ := by
    refine (hI.add hJ).congr (Filter.Eventually.of_forall fun x => ?_)
    exact (hsq x).symm
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
      sq_nonneg (linearizedDifference g x)) hS.aestronglyMeasurable]
  change (1 / 4 : ℝ) * (∫ x, linearizedDifference g x ^ 2 ∂μ) = _
  simp_rw [hsq]
  change (1 / 4 : ℝ) * (∫ x, (F ∘ collisionPair) x +
    (F ∘ (Prod.swap ∘ collisionPair)) x ∂μ) = _
  rw [integral_add hI hJ]
  change (1 / 4 : ℝ) * ((∫ x, F (collisionPair x) ∂μ) +
    ∫ x, F ((collisionPair x).swap) ∂μ) = _
  rw [← hEq]
  have hpair (x : Z) : -linearizedDifference g x * linearizedPairTest g (collisionPair x).1 =
      F (collisionPair x) := by
    simp only [F, linearizedDifference, linearizedPairTest]
    ring
  simp_rw [hpair]
  ring

set_option maxHeartbeats 1000000 in
/-- The incoming diagonal of a collision density factors as an angular average
integrated against the Maxwellian partner. -/
theorem lintegral_collision_incoming_sq_withDensity {D : Z → ℝ≥0∞}
    (hD : Measurable D) {g : Vel d → ℝ} (hg : Measurable g) :
    (∫⁻ x : Z, ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2)
      ∂((volume.prod volume).prod (sphereMeasure d)).withDensity D) =
    ∫⁻ v : Vel d, (∫⁻ vs : Vel d, (∫⁻ σ : sphere (0 : Vel d) 1,
      D ((v, vs), σ) ∂sphereMeasure d) * ENNReal.ofReal (stdMaxwellian d vs)) *
      ENNReal.ofReal (g v ^ 2) := by
  let F (x : Z) := ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2)
  have hF : Measurable F := ((measurable_perturbationTest hg).comp
    (measurable_fst.comp continuous_collisionPair.measurable)).pow_const _ |>.ennreal_ofReal
  change (∫⁻ x, F x ∂((volume.prod volume).prod (sphereMeasure d)).withDensity D) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hF, lintegral_prod _
    (hD.mul hF).aemeasurable, lintegral_prod _ (hD.mul hF).lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro v
  have hμ : Measurable (fun vs : Vel d => ENNReal.ofReal (stdMaxwellian d vs)) :=
    continuous_maxwellian.measurable.ennreal_ofReal
  have hK : Measurable (fun p : Vel d × sphere (0 : Vel d) 1 =>
      D ((v, p.1), p.2)) := hD.comp (by fun_prop)
  have hin : Measurable (fun vs : Vel d =>
      (∫⁻ σ : sphere (0 : Vel d) 1, D ((v, vs), σ)
        ∂sphereMeasure d) * ENNReal.ofReal (stdMaxwellian d vs)) :=
    (hK.lintegral_prod_right' (ν := sphereMeasure d)).mul hμ
  have hOuter := lintegral_mul_const (μ := (volume : Measure (Vel d)))
    (ENNReal.ofReal (g v ^ 2)) hin
  rw [← hOuter]
  apply lintegral_congr
  intro vs
  let c := ENNReal.ofReal (stdMaxwellian d vs) * ENNReal.ofReal (g v ^ 2)
  let W (σ : sphere (0 : Vel d) 1) := D ((v, vs), σ)
  have hW : Measurable W := by
    exact hD.comp (show Measurable (fun σ : sphere (0 : Vel d) 1 => ((v, vs), σ)) from
      measurable_const.prodMk measurable_id)
  change (∫⁻ σ, W σ * ENNReal.ofReal ((Real.sqrt (stdMaxwellian d vs) * g v) ^ 2)
    ∂sphereMeasure d) = ((∫⁻ σ, W σ ∂sphereMeasure d) *
      ENNReal.ofReal (stdMaxwellian d vs)) * ENNReal.ofReal (g v ^ 2)
  have h : ENNReal.ofReal ((Real.sqrt (stdMaxwellian d vs) * g v) ^ 2) = c := by
    rw [mul_pow, Real.sq_sqrt (stdMaxwellian_pos vs).le, ENNReal.ofReal_mul
      (stdMaxwellian_pos vs).le]
  rw [h, lintegral_mul_const c hW]
  exact (mul_assoc _ _ _).symm

set_option maxHeartbeats 1000000 in
/-- For a collision measure with pre/post and particle-label symmetry, the energy
splits into the incoming diagonal, the cross-loss pairing and two gain pairings. -/
theorem linearizedEnergy_split_of_symmetries {μ : Measure Z}
    (hswapMap : μ.map collisionPair = μ.map (Prod.swap ∘ collisionPair))
    (hswap : MeasurePreserving (exchangeParticleLabels (d := d)) μ μ)
    {g : Vel d → ℝ} (hg : Measurable g)
    (haI : Integrable (fun x => perturbationTest g (collisionPair x).1 ^ 2) μ) :
    ((1 / 4 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (linearizedDifference g x ^ 2) ∂μ).toReal =
      (∫ x, perturbationTest g (collisionPair x).1 ^ 2 ∂μ) +
      (∫ x, perturbationTest g (collisionPair x).1 *
        perturbationTest g (collisionPair x).1.swap ∂μ) -
      (∫ x, perturbationTest g (collisionPair x).1 *
        perturbationTest g (collisionPair x).2 ∂μ) -
      (∫ x, perturbationTest g (collisionPair x).1 *
        perturbationTest g (collisionPair x).2.swap ∂μ) := by
  let a (x : Z) := perturbationTest g (collisionPair x).1
  let b (x : Z) := perturbationTest g (collisionPair x).1.swap
  let c (x : Z) := perturbationTest g (collisionPair x).2
  let e (x : Z) := perturbationTest g (collisionPair x).2.swap
  have htest := measurable_perturbationTest hg
  have hp := continuous_collisionPair (d := d) |>.measurable
  have ha : Measurable a := htest.comp (measurable_fst.comp hp)
  have ha₂ := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).2 haI
  have hbE : a ∘ exchangeParticleLabels = b := by
    funext x
    change perturbationTest g (collisionPair (exchangeParticleLabels x)).1 = _
    rw [collisionPair_exchangeParticleLabels]
  have hb₂ : MemLp b 2 μ := hbE ▸ ha₂.comp_measurePreserving hswap
  have hOut (T : P × P → ℝ) (hT : Measurable T) (h : MemLp (T ∘ collisionPair) 2 μ) :
      MemLp (T ∘ Prod.swap ∘ collisionPair) 2 μ := by
    rw [← memLp_map_measure_iff hT.aestronglyMeasurable
      (continuous_swap.measurable.comp hp).aemeasurable, ← hswapMap]
    exact (memLp_map_measure_iff hT.aestronglyMeasurable hp.aemeasurable).2 h
  have hc₂ : MemLp c 2 μ := hOut (fun p => perturbationTest g p.1)
    (htest.comp measurable_fst) ha₂
  have he₂ : MemLp e 2 μ := hOut (fun p => perturbationTest g p.1.swap)
    (htest.comp (measurable_swap.comp measurable_fst)) hb₂
  let I (x : Z) := (a x + b x - c x - e x) * a x
  have hI : Integrable I μ :=
    (((ha₂.add hb₂).sub hc₂).sub he₂).integrable_mul ha₂
  have hJ (x : Z) : I (exchangeParticleLabels x) =
      (a x + b x - c x - e x) * b x := by
    simp only [I, a, b, c, e, collisionPair_exchangeParticleLabels, Prod.swap_swap]
    ring
  have hin (x : Z) : -linearizedDifference g x * linearizedPairTest g (collisionPair x).1 =
      I x + I (exchangeParticleLabels x) := by
    rw [hJ]
    simp only [I, a, b, c, e, linearizedDifference, linearizedPairTest]
    ring
  have hjI : Integrable (fun x => I (exchangeParticleLabels x)) μ :=
    (hswap.integrable_comp_emb exchangeParticleLabels.measurableEmbedding).2 hI
  have hE : (∫ x, I (exchangeParticleLabels x) ∂μ) = ∫ x, I x ∂μ :=
    hswap.integral_comp exchangeParticleLabels.measurableEmbedding I
  rw [linearizedEnergy_toReal_eq_of_map_swap hswapMap hg (by
    simp_rw [hin]; exact hI.add hjI)]
  simp_rw [hin]
  rw [integral_add hI hjI, hE]
  have hsplit : (∫ x, I x ∂μ) =
      (∫ x, a x ^ 2 ∂μ) + (∫ x, a x * b x ∂μ) -
      (∫ x, a x * c x ∂μ) - (∫ x, a x * e x ∂μ) := by
    have hEq (x : Z) : I x = a x ^ 2 + a x * b x - a x * c x - a x * e x := by
      dsimp only [I]
      ring
    simp_rw [hEq]
    have hB : Integrable (fun x => a x * b x) μ := ha₂.integrable_mul hb₂
    have hC : Integrable (fun x => a x * c x) μ := ha₂.integrable_mul hc₂
    have hD : Integrable (fun x => a x * e x) μ := ha₂.integrable_mul he₂
    have hAB : Integrable (fun x => a x ^ 2 + a x * b x) μ := haI.add hB
    have hABC : Integrable (fun x => a x ^ 2 + a x * b x - a x * c x) μ := hAB.sub hC
    rw [integral_sub hABC hD, integral_sub hAB hC, integral_add haI hB]

  rw [hsplit]
  change _ = _ + (∫ x, a x * b x ∂μ) - (∫ x, a x * c x ∂μ) - (∫ x, a x * e x ∂μ)
  ring

/-! ### Velocity weights -/

/-- The squared weighted velocity norm, with the weight exponent on the
squared input. -/
def weightedVelocityEnergy {d : ℕ} (p : ℝ) (g : Vel d → ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (bracket v ^ p * g v ^ 2)

/-- Remove half the velocity weight from an unweighted input to the model form. -/
def removeVelocityWeight (p : ℝ) (u : Vel d → ℝ) (v : Vel d) : ℝ :=
  bracket v ^ (-(p / 2)) * u v

/-- If `u` is measurable, then `removeVelocityWeight p u` is measurable. -/
theorem measurable_removeVelocityWeight (p : ℝ) {u : Vel d → ℝ} (hu : Measurable u) :
    Measurable (removeVelocityWeight p u) :=
  (continuous_bracket_rpow _).measurable.mul hu

/-- `ENNReal.ofReal (bracket v ^ p) * ENNReal.ofReal (removeVelocityWeight p u v ^ 2)` equals the
nonnegative extended-real value of `u v ^ 2`. -/
theorem ofReal_sq_removeVelocityWeight (p : ℝ) (u : Vel d → ℝ) (v : Vel d) :
    ENNReal.ofReal (bracket v ^ p) * ENNReal.ofReal (removeVelocityWeight p u v ^ 2) =
      ENNReal.ofReal (u v ^ 2) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (bracket_pos v).le _)]
  congr 1
  unfold removeVelocityWeight
  rw [mul_pow, ← Real.rpow_two (bracket v ^ (-(p / 2))),
    ← Real.rpow_mul (bracket_pos v).le, ← mul_assoc, ← Real.rpow_add (bracket_pos v),
    show p + -(p / 2) * 2 = 0 by ring, Real.rpow_zero, one_mul]

end KineticTheory.Boltzmann
