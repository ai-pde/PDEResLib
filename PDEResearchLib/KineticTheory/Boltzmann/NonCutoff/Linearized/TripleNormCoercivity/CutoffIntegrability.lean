import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.MixedGaussianEstimate
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.MixedPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.KineticRegularization

/-! # Cutoff integrability of the mixed collision factors -/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel d => Real.sqrt (stdMaxwellian d v)

/-- The truncated angular factor has finite mass on the sphere, uniformly in the
relative velocity. -/
private theorem HasAngularTailBound.exists_lintegral_sphere_angularTruncation_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C) (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ≥0∞, T ≠ ⊤ ∧ ∀ z : Vel d,
      (∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal ((K.angularTruncation ε).ang
        (⟪z, (σ : Vel d)⟫ / ‖z‖)) ∂sphereMeasure d) ≤ T := by
  let J := K.angularTruncation ε
  refine ⟨C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) * ε ^ (-2 * s)) +
    ENNReal.ofReal (J.ang 0) * sphereMeasure d univ, by finiteness, fun z => ?_⟩
  by_cases hz : z = 0
  · simp only [hz, inner_zero_left, norm_zero, zero_div, lintegral_const]
    exact le_add_left le_rfl
  · have he : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    refine le_trans ?_ (le_add_right le_rfl)
    simpa only [real_inner_smul_left, div_eq_inv_mul] using
      h.lintegral_sphere_angularTruncation_le hd he hε

/-- The squared perturbation test is integrable against the angularly truncated collision measure
under the weighted integrability hypotheses. -/
private theorem integrable_test_sq_angularTruncation
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hγ : -(d : ℝ) < γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) {ε : ℝ} (hε : 0 < ε) {g : Vel d → ℝ}
    (hg : Measurable g) (hW : weightedVelocityEnergy γ g ≠ ⊤) :
    Integrable (fun x : Z => perturbationTest g (collisionPair x).1 ^ 2)
      (K.angularTruncation ε).collisionMeasure := by
  let J := K.angularTruncation ε
  have hJ : Measurable J.ang := K.measurable_angularTruncation_ang h.measurable_ang ε
  obtain ⟨T, hT, hAM⟩ := h.exists_lintegral_sphere_angularTruncation_le hd hε
  obtain ⟨B, hB, hconv⟩ := exists_lintegral_norm_sub_rpow_mul_stdMaxwellian_le (d := d) γ hγ
  have hP := (continuous_collisionPair (d := d)).measurable
  have hF : Measurable (fun x : Z => perturbationTest g (collisionPair x).1 ^ 2) :=
    ((measurable_perturbationTest hg).comp (measurable_fst.comp hP)).pow_const _
  refine ⟨hF.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hM (v : Vel d) : 0 ≤ stdMaxwellian d v := (stdMaxwellian_pos v).le
  have hMm : Measurable (stdMaxwellian d) := continuous_maxwellian.measurable
  let D (x : Z) := ENNReal.ofReal (J.ang (⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖))
  let U (p : Vel d × Vel d) :=
    ENNReal.ofReal (‖p.1 - p.2‖ ^ γ * (stdMaxwellian d p.2 * g p.1 ^ 2))
  have hD : Measurable D := (hJ.comp (by fun_prop)).ennreal_ofReal
  have hU : Measurable U := by unfold U; fun_prop
  let Bd (x : Z) := ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)
  have hBd : Measurable Bd := (J.measurable_B_comp hk hJ (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hpt (x : Z) : Bd x * ‖perturbationTest g (collisionPair x).1 ^ 2‖ₑ = U x.1 * D x := by
    have hsq : perturbationTest g (collisionPair x).1 ^ 2 =
        stdMaxwellian d x.1.2 * g x.1.1 ^ 2 := by
      simp only [perturbationTest, collisionPair, mul_pow, Real.sq_sqrt (hM _)]
    rw [hsq, ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (hM _) (sq_nonneg _))]
    dsimp only [Bd, U, D, CollisionKernel.B]
    rw [show J.kin ‖x.1.1 - x.1.2‖ = ‖x.1.1 - x.1.2‖ ^ γ from hkin _ (norm_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    ring
  change (∫⁻ x, ‖perturbationTest g (collisionPair x).1 ^ 2‖ₑ
    ∂((volume.prod volume).prod (sphereMeasure d)).withDensity Bd) < ⊤
  rw [lintegral_withDensity_eq_lintegral_mul _ hBd hF.enorm]
  simp only [Pi.mul_apply, hpt]
  rw [lintegral_prod (fun x : Z => U x.1 * D x) ((hU.comp measurable_fst).mul hD).aemeasurable]
  have he (p : Vel d × Vel d) : (∫⁻ σ, U p * D (p, σ) ∂sphereMeasure d) =
      U p * ∫⁻ σ, D (p, σ) ∂sphereMeasure d :=
    lintegral_const_mul _ (hD.comp (measurable_const.prodMk measurable_id))
  simp_rw [he]
  have hAM' (p : Vel d × Vel d) : (∫⁻ σ, D (p, σ) ∂sphereMeasure d) ≤ T := hAM (p.1 - p.2)
  refine (lintegral_mono fun p => mul_le_mul_right (hAM' p) (U p)).trans_lt ?_
  rw [lintegral_mul_const _ hU, lintegral_prod _ hU.aemeasurable]
  refine ENNReal.mul_lt_top (lt_of_le_of_lt (b := B * weightedVelocityEnergy γ g) ?_
    (ENNReal.mul_lt_top hB.lt_top hW.lt_top)) hT.lt_top
  unfold weightedVelocityEnergy
  rw [← lintegral_const_mul' _ _ hB]
  refine lintegral_mono fun v => ?_
  have hsplit (w : Vel d) : U (v, w) =
      ENNReal.ofReal (‖w - v‖ ^ γ * stdMaxwellian d w) * ENNReal.ofReal (g v ^ 2) := by
    dsimp only [U]
    rw [norm_sub_rev v w, ← ENNReal.ofReal_mul (mul_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _) (hM _))]
    ring_nf
  simp_rw [hsplit]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left (hconv v) _).trans_eq ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]

/-- Assume `f` is measurable, `g` is measurable, `fun x => f x ^ 2` is integrable with respect to
`μ`, and `fun x => g x ^ 2` is integrable with respect to `μ`. Then `fun x => f x * g x` is
integrable with respect to `μ`. -/
private theorem integrable_mixed_of_integrable_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hF : Integrable (fun x => f x ^ 2) μ) (hG : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := by
  refine (hF.add hG).mono' (hf.mul hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  dsimp
  rw [abs_mul]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x),
    mul_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))]

/-- The unsymmetrized gain and loss, and the square of the one-particle
test, are integrable at positive angular cutoff for every measurable input
of finite velocity moment of order `γ`. -/
theorem HasAngularTailBound.integrable_mixed_gain_loss_angularTruncation
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hγ : -(d : ℝ) < γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) {ε : ℝ} (hε : 0 < ε) {g : Vel d → ℝ}
    (hg : Measurable g) (hW : weightedVelocityEnergy γ g ≠ ⊤) :
    let J := K.angularTruncation ε
    Integrable (fun x : Z => mixedLinearizedLoss g (collisionPair x)) J.collisionMeasure ∧
      Integrable (fun x : Z => mixedLinearizedGain g (collisionPair x)) J.collisionMeasure ∧
        particleDirichletForm J g ≠ ⊤ := by
  intro J
  let F (p : (Vel d × Vel d) × (Vel d × Vel d)) := perturbationTest g p.1
  have hF : Measurable F :=
    (measurable_perturbationTest hg).comp measurable_fst
  have hJ : Measurable J.ang := K.measurable_angularTruncation_ang h.measurable_ang ε
  have hP := (continuous_collisionPair (d := d)).measurable
  have hA := integrable_test_sq_angularTruncation h hd hγ hk hkin hε hg hW
  let G (p : (Vel d × Vel d) × (Vel d × Vel d)) := F p ^ 2
  have hG : Measurable G := hF.pow_const _
  have hB : Integrable (fun x : Z => F (collisionPair x).swap ^ 2) J.collisionMeasure :=
    (integrable_comp_collisionPair_iff J hk hJ hG.stronglyMeasurable).mp hA
  have hC : Integrable (fun x : Z => perturbationTest g (collisionPair x).1.swap ^ 2)
      J.collisionMeasure := by
    let T (p : (Vel d × Vel d) × (Vel d × Vel d)) := G (p.1.swap, p.2.swap)
    have hT : Measurable T := hG.comp (by fun_prop)
    change Integrable (fun x : Z => T (collisionPair x)) _
    refine ⟨(hT.comp hP).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    let E (p : (Vel d × Vel d) × (Vel d × Vel d)) := ‖G p‖ₑ
    have hE : Measurable E := hG.enorm
    change (∫⁻ x : Z, E ((collisionPair x).1.swap, (collisionPair x).2.swap)
      ∂J.collisionMeasure) < ⊤
    have heq := lintegral_collisionPair_swap_labels J hk hJ hE
    exact heq ▸ (hasFiniteIntegral_iff_enorm.mp hA.hasFiniteIntegral :
      (∫⁻ x : Z, E (collisionPair x) ∂J.collisionMeasure) < ⊤)
  have hFs : Measurable (fun x : Z => perturbationTest g (collisionPair x).1.swap) :=
    (measurable_perturbationTest hg).comp
      (continuous_swap.measurable.comp (measurable_fst.comp hP))
  have hFA : Measurable (fun x : Z => F (collisionPair x)) := hF.comp hP
  have hFB : Measurable (fun x : Z => F (collisionPair x).swap) :=
    hF.comp (continuous_swap.measurable.comp hP)
  have hL : Integrable (fun x : Z => F (collisionPair x) *
      perturbationTest g (collisionPair x).1.swap) J.collisionMeasure :=
    integrable_mixed_of_integrable_sq hFA hFs hA hC
  have hGG : Integrable (fun x : Z => F (collisionPair x).swap *
      perturbationTest g (collisionPair x).1.swap) J.collisionMeasure :=
    integrable_mixed_of_integrable_sq hFB hFs hB hC
  have hFin : particleDirichletForm J g ≠ ⊤ := by
    have hI : Integrable (fun x : Z => particleTestDifference g (collisionPair x) ^ 2)
        J.collisionMeasure := by
      refine ((hA.add hB).const_mul (2 : ℝ)).mono'
        (((measurable_particleTestDifference hg).comp hP).pow_const _
          |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
      change ‖(F (collisionPair x).swap - F (collisionPair x)) ^ 2‖ ≤
        2 * (F (collisionPair x) ^ 2 + F (collisionPair x).swap ^ 2)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (F (collisionPair x) + F (collisionPair x).swap)]
    have hfin := hasFiniteIntegral_iff_enorm.mp hI.hasFiniteIntegral
    simp only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] at hfin
    exact ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) hfin.ne
  exact ⟨hL, hGG, hFin⟩

/-- The reference mixed gain with the two Gaussian factors at the
perturbation velocities is integrable at any positive angular cutoff, for
every measurable input of finite velocity moment of order `γ`. -/
theorem integrable_referenceMixedGain_angularTruncation
    [NeZero d] (hd : 2 ≤ d) {K : CollisionKernel d} {γ ε : ℝ}
    (hγ : -(d : ℝ) < γ) (hk : Measurable K.kin)
    (hkin : ∀ r > 0, K.kin r = r ^ γ) (hb : Measurable K.ang)
    (hf : IsForwardSupported K) (hε : 0 < ε)
    (hmass : (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))) ≠ ⊤) {g : Vel d → ℝ}
    (hg : Measurable g) (hW : weightedVelocityEnergy γ g ≠ ⊤) :
    Integrable (fun x : Z => (q (postVel x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) *
      (q x.1.2 * g x.1.2)) (K.angularTruncation ε).collisionMeasure := by
  let J := K.angularTruncation ε
  have hJb : Measurable J.ang := K.measurable_angularTruncation_ang hb ε
  obtain ⟨A, hA⟩ := exists_hasAngularTailBound_zero_angularTruncation K hb hmass
  have hz : J.ang 1 = 0 := by
    simp [J, CollisionKernel.angularTruncation, angularTruncation, hε.not_gt]
  have hkinJ (r : ℝ) (hr : 0 < r) : J.kin r = r ^ γ * bracket r ^ (0 : ℝ) := by
    change K.kin r = _
    simpa only [Real.rpow_zero, mul_one] using hkin r hr
  obtain ⟨C, hC, hbound⟩ := exists_lintegral_finiteAngularMass_gaussian_le
    hd hA (hf.angularTruncation ε) hz (ρ := 1 / 2) hγ (by norm_num) hkinJ
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let U (v : Vel d) := Real.exp (-(1 / 2 * ‖v‖ ^ 2))
  have hμ (v : Vel d) : stdMaxwellian d v = c * U v := by
    rw [stdMaxwellian_def]
    congr 2
    ring
  have hM (v : Vel d) : 0 ≤ stdMaxwellian d v := (stdMaxwellian_pos v).le
  have hMm : Measurable (stdMaxwellian d) := continuous_maxwellian.measurable
  let H (p : (Vel d × Vel d) × (Vel d × Vel d)) :=
    ENNReal.ofReal (stdMaxwellian d p.2.1 * g p.1.2 ^ 2)
  have hH : Measurable H := by unfold H; fun_prop
  have hP := (continuous_collisionPair (d := d)).measurable
  have hI : (∫⁻ x : Z, H (collisionPair x) ∂J.collisionMeasure) ≠ ⊤ := by
    let D (x : Z) := ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)
    have hD : Measurable D :=
      (J.measurable_B_comp hk hJb (by fun_prop) (by fun_prop)).ennreal_ofReal
    let F (x : Z) := H (collisionPair x)
    have hF : Measurable F := hH.comp hP
    change (∫⁻ x, F x ∂((volume.prod volume).prod (sphereMeasure d)).withDensity D) ≠ ⊤
    rw [lintegral_withDensity_eq_lintegral_mul _ hD hF]
    simp only [Pi.mul_apply]
    have hDF : Measurable (fun x => D x * F x) := hD.mul hF
    rw [lintegral_prod _ hDF.aemeasurable, lintegral_prod_symm' _ hDF.lintegral_prod_right']
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal c * C * weightedVelocityEnergy γ g)
      (by finiteness) ?_
    unfold weightedVelocityEnergy
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun w => ?_
    let V (x : Vel d × sphere (0 : Vel d) 1) :=
      ENNReal.ofReal (J.B (x.1 - w) x.2 * U (postVel x.1 w x.2))
    have hV : Measurable V := ((J.measurable_B_comp hk hJb
      (measurable_fst.sub_const w) (measurable_subtype_coe.comp measurable_snd)).mul
        (by unfold U; fun_prop)).ennreal_ofReal
    have hsplit (v : Vel d) (σ : sphere (0 : Vel d) 1) :
        D ((v, w), σ) * F ((v, w), σ) =
          V (v, σ) * (ENNReal.ofReal c * ENNReal.ofReal (g w ^ 2)) := by
      simp only [D, F, H, V, collisionPair, hμ, ← ENNReal.ofReal_mul (J.B_nonneg _ _),
        ← ENNReal.ofReal_mul hc]
      rw [← ENNReal.ofReal_mul (mul_nonneg (J.B_nonneg _ _) (Real.exp_nonneg _))]
      congr 1
      ring
    have hVu : Measurable (Function.uncurry fun v σ => V (v, σ)) := hV
    simp_rw [hsplit, lintegral_mul_const _ hVu.of_uncurry_left]
    have hVo : Measurable (fun v : Vel d => ∫⁻ σ, V (v, σ) ∂sphereMeasure d) :=
      hVu.lintegral_prod_right'
    rw [lintegral_mul_const _ hVo, ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
    have hb := hbound w 1 ⟨zero_le_one, le_rfl⟩
    simp only [AffineMap.lineMap_apply_one, add_zero] at hb
    calc
      _ ≤ C * ENNReal.ofReal (bracket w ^ γ) *
          (ENNReal.ofReal c * ENNReal.ofReal (g w ^ 2)) := mul_le_mul_left hb _
      _ = _ := by ring
  have hpoint (x : Z) : ‖(q (postVel x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) *
      (q x.1.2 * g x.1.2)‖ₑ ≤
        H (collisionPair x) + H ((collisionPair x).2.swap, (collisionPair x).1.swap) := by
    let a := q (postVel x.1.1 x.1.2 x.2) * g x.1.2
    let b := q x.1.2 * g (postVel x.1.1 x.1.2 x.2)
    have hab : (q (postVel x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) *
        (q x.1.2 * g x.1.2) = a * b := by ring
    have ha : a ^ 2 = stdMaxwellian d (postVel x.1.1 x.1.2 x.2) * g x.1.2 ^ 2 := by
      simp only [a, mul_pow, Real.sq_sqrt (hM _)]
    have hb : b ^ 2 = stdMaxwellian d x.1.2 * g (postVel x.1.1 x.1.2 x.2) ^ 2 := by
      simp only [b, mul_pow, Real.sq_sqrt (hM _)]
    rw [hab, ← ofReal_norm, Real.norm_eq_abs]
    simp only [H, collisionPair, Prod.fst_swap, Prod.snd_swap, ← ha, ← hb]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_mul]
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hm : Measurable (fun v : Vel d => q v * g v) :=
    (Real.continuous_sqrt.comp continuous_maxwellian).measurable.mul hg
  have hv₁ : Measurable (fun x : Z => postVel x.1.1 x.1.2 x.2) := by
    unfold postVel
    fun_prop
  refine ⟨((hm.comp hv₁).mul (hm.comp (measurable_snd.comp measurable_fst))).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ((lintegral_mono hpoint).trans_lt ?_)⟩
  rw [lintegral_add_left (show Measurable (fun x : Z => H (collisionPair x)) from hH.comp hP),
    lintegral_collisionPair_reverse_eq J hk hJb hH]
  exact ENNReal.add_lt_top.mpr ⟨hI.lt_top, hI.lt_top⟩

end KineticTheory.Boltzmann.NonCutoff
