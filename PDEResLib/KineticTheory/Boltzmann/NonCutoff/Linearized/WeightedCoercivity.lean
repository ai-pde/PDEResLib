import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.CompactError
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.CollisionDifferenceMap
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.NullSpace
import PDEResLib.Toolkit.FunctionalAnalysis.Compactness.Coercivity

/-! # Zero-loss weighted coercivity for non-cutoff Boltzmann -/

open MeasureTheory Set Metric PDEResLib Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- An ordered pair of velocities. -/
local notation "P" => Vel d × Vel d
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure (Vel d))`. -/
local notation "H" => Lp ℝ 2 (volume : Measure (Vel d))

/-- If `g` is measurable and `h` is measurable, then `linearizedDifference g` agrees with
`linearizedDifference h` almost everywhere with respect to `K.collisionMeasure`. -/
private theorem ae_linearizedDifference_congr (K : CollisionKernel d)
    {g h : Vel d → ℝ} (hg : Measurable g) (hh : Measurable h) (he : g =ᵐ[volume] h) :
    linearizedDifference g =ᵐ[K.collisionMeasure] linearizedDifference h := by
  let ν : Measure P := volume.prod volume
  let μ := ν.prod (sphereMeasure d)
  let I : CollisionKernel d :=
    { kin := fun _ => 1
      ang := fun _ => 1
      kin_nonneg := fun _ => zero_le_one
      ang_nonneg := fun _ => zero_le_one }
  have hI : I.collisionMeasure = μ := by
    unfold CollisionKernel.collisionMeasure
    simp [I, μ, ν, CollisionKernel.B]
  have hs := map_collisionPair_eq I measurable_const measurable_const
  rw [hI] at hs
  have hPair : ∀ᵐ p : P ∂ν, g p.1 = h p.1 ∧ g p.2 = h p.2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae he,
      (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae he] with p h₁ h₂
    exact ⟨h₁, h₂⟩
  have hPre : ∀ᵐ x : Z ∂μ, g x.1.1 = h x.1.1 ∧ g x.1.2 = h x.1.2 :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := sphereMeasure d)).ae hPair
  have hp : Measurable (collisionPair (d := d)) := continuous_collisionPair.measurable
  have hSet : MeasurableSet {p : P × P | g p.1.1 = h p.1.1 ∧ g p.1.2 = h p.1.2} :=
    (measurableSet_eq_fun (hg.comp measurable_fst.fst) (hh.comp measurable_fst.fst)).inter
      (measurableSet_eq_fun (hg.comp measurable_fst.snd) (hh.comp measurable_fst.snd))
  have hFrom : ∀ᵐ p : P × P ∂μ.map collisionPair,
      g p.1.1 = h p.1.1 ∧ g p.1.2 = h p.1.2 :=
    (ae_map_iff hp.aemeasurable hSet).2 hPre
  rw [hs] at hFrom
  have hPost := ae_of_ae_map (measurable_swap.comp hp).aemeasurable hFrom
  have hν : K.collisionMeasure ≪ μ := withDensity_absolutelyContinuous _ _
  filter_upwards [hν hPre, hν hPost] with x hx hy
  change g (collisionPair x).2.1 = h (collisionPair x).2.1 ∧
    g (collisionPair x).2.2 = h (collisionPair x).2.2 at hy
  have hv : g (collisionPair x).1.1 = h (collisionPair x).1.1 := hx.1
  have hvs : g (collisionPair x).1.2 = h (collisionPair x).1.2 := hx.2
  simp only [linearizedDifference, perturbationTest, Prod.fst_swap, Prod.snd_swap,
    hy.1, hy.2, hv, hvs]

/-- If `g` is measurable and `h` is measurable, then `linearizedDirichletForm K g` equals
`linearizedDirichletForm K h`. -/
private theorem linearizedDirichletForm_congr_ae (K : CollisionKernel d)
    {g h : Vel d → ℝ} (hg : Measurable g) (hh : Measurable h) (he : g =ᵐ[volume] h) :
    linearizedDirichletForm K g = linearizedDirichletForm K h := by
  unfold linearizedDirichletForm
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_linearizedDifference_congr K hg hh he] with x hx
  rw [hx]

/-- `linearizedDirichletForm K (fun v => r * g v)` equals `ENNReal.ofReal (r ^ 2) *
linearizedDirichletForm K g`. -/
private theorem linearizedDirichletForm_mul (K : CollisionKernel d) (r : ℝ) (g : Vel d → ℝ) :
    linearizedDirichletForm K (fun v => r * g v) =
      ENNReal.ofReal (r ^ 2) * linearizedDirichletForm K g := by
  have he (x : Z) : linearizedDifference (fun v => r * g v) x =
      r * linearizedDifference g x := by
    simp only [linearizedDifference, perturbationTest]
    ring
  unfold linearizedDirichletForm
  simp_rw [he, mul_pow, ENNReal.ofReal_mul (sq_nonneg r)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ac_rfl

/-- If `ψ` is a collision invariant, then `ψ` is continuous and grows at most polynomially in
velocity. -/
private theorem polyGrowth_collisionInvariant {ψ : Vel d → ℝ} (hψ : IsCollisionInvariant ψ) :
    PolyGrowth ψ := by
  obtain ⟨a, b, c, hc⟩ := hψ
  rw [funext hc]
  exact ((PolyGrowth.const a).add ((PolyGrowth.const b).inner PolyGrowth.id)).add
    ((PolyGrowth.const c).mul (PolyGrowth.id.norm.pow 2))

/-- `(fun v : Vel d => bracket v ^ p)` is continuous and grows at most polynomially in velocity.
-/
private theorem polyGrowth_bracket_power (p : ℝ) :
    PolyGrowth (fun v : Vel d => bracket v ^ p) := by
  refine ⟨continuous_bracket_rpow p, 1, 2 * ⌈|p|⌉₊, fun v => ?_⟩
  rw [Real.norm_of_nonneg (bracket_rpow_nonneg _ _), one_mul]
  exact (bracket_rpow_le_pow v p).trans
    (pow_le_pow_left₀ (bracket_pos _).le (bracket_le_one_add _) _)

/-- The collision invariant `ψ` weighted by the square root of the Maxwellian and the inverse
bracket weight. -/
private def invariantTest (p : ℝ) (ψ : Vel d → ℝ) (v : Vel d) : ℝ :=
  bracket v ^ (-(p / 2)) * (Real.sqrt (stdMaxwellian d v) * ψ v)

/-- If `ψ` is a collision invariant, then `invariantTest p ψ` belongs to $L^2$ with respect to
`volume`. -/
private theorem memLp_invariantTest (p : ℝ) {ψ : Vel d → ℝ} (hψ : IsCollisionInvariant ψ) :
    MemLp (invariantTest p ψ) 2 volume := by
  have hp := polyGrowth_collisionInvariant hψ
  have ht : Continuous (invariantTest p ψ) :=
    (continuous_bracket_rpow _).mul (continuous_maxwellian.sqrt.mul hp.1)
  apply (memLp_two_iff_integrable_sq ht.measurable.aestronglyMeasurable).2
  have h := (((polyGrowth_bracket_power (d := d) (-(p / 2))).pow 2).mul
      (hp.pow 2)).integrable_maxwellian_mul (ρ := 1) (u := 0) (θ := 1) one_pos
  refine h.congr (Eventually.of_forall fun v => ?_)
  dsimp only []
  rw [show maxwellian 1 (0 : Vel d) 1 v = stdMaxwellian d v from rfl]
  unfold invariantTest
  rw [mul_pow, mul_pow, Real.sq_sqrt (stdMaxwellian_pos v).le]
  ring

/-- The square-integrable classes represented almost everywhere by weighted collision invariants.
-/
private def microscopicTests (p : ℝ) : Set H :=
  {y | ∃ ψ : Vel d → ℝ, IsCollisionInvariant ψ ∧ y =ᵐ[volume] invariantTest p ψ}

/-- `⟪u, y⟫_ℝ` is the integral `∫ v, removeVelocityWeight p u v * (Real.sqrt (stdMaxwellian d v) *
ψ v)`. -/
private theorem inner_invariantTest_eq (p : ℝ) (u y : H) {ψ : Vel d → ℝ}
    (hy : y =ᵐ[volume] invariantTest p ψ) :
    ⟪u, y⟫_ℝ = ∫ v, removeVelocityWeight p u v * (Real.sqrt (stdMaxwellian d v) * ψ v) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hy] with v hv
  simp only [RCLike.inner_apply, conj_trivial, hv, invariantTest, removeVelocityWeight]
  ring

/-- Assume `2 ≤ d`, `0 < θ₀`, `∀ y ∈ microscopicTests p, ⟪u, y⟫_ℝ = 0`, and
`smallDisplacementDirichletForm q θ₀ (removeVelocityWeight p u) = 0`. Then `u` vanishes. -/
private theorem eq_zero_of_model_null_of_orthogonal (hd : 2 ≤ d) (q p : ℝ)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (u : H)
    (hu : ∀ y ∈ microscopicTests p, ⟪u, y⟫_ℝ = 0)
    (hzero : smallDisplacementDirichletForm q θ₀ (removeVelocityWeight p u) = 0) : u = 0 := by
  obtain ⟨ψ, hψ, hU⟩ := exists_isCollisionInvariant_of_removeVelocityWeight_zero
    hd q p hθ₀ (Lp.stronglyMeasurable u).measurable (Lp.memLp u) hzero
  let y := (memLp_invariantTest p hψ).toLp (invariantTest p ψ)
  have hy : y =ᵐ[volume] invariantTest p ψ := (memLp_invariantTest p hψ).coeFn_toLp
  have hpair := hu y ⟨ψ, hψ, hy⟩
  rw [inner_invariantTest_eq p u y hy] at hpair
  have hg : removeVelocityWeight p u =ᵐ[volume] fun v => Real.sqrt (stdMaxwellian d v) * ψ v := by
    filter_upwards [hU] with v hv
    unfold removeVelocityWeight
    rw [hv, ← mul_assoc, ← Real.rpow_add (bracket_pos v), neg_add_cancel,
      Real.rpow_zero, one_mul]
  have he : (∫ v, stdMaxwellian d v * ψ v ^ 2) = 0 := by
    rw [← hpair]
    apply integral_congr_ae
    filter_upwards [hg] with v hv
    rw [hv, ← pow_two, mul_pow, Real.sq_sqrt (stdMaxwellian_pos v).le]
  have hInt : Integrable (fun v => stdMaxwellian d v * ψ v ^ 2) :=
    ((polyGrowth_collisionInvariant hψ).pow 2).integrable_maxwellian_mul
      (ρ := 1) (u := 0) (θ := 1) one_pos
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun v => mul_nonneg (stdMaxwellian_pos v).le (sq_nonneg _)) hInt).1 he
  apply Lp.eq_zero_iff_ae_eq_zero.2
  filter_upwards [hU, hz] with v hv hzero
  have hψv : ψ v = 0 := by
    have h := (mul_eq_zero.mp (show stdMaxwellian d v * ψ v ^ 2 = 0 from hzero)).resolve_left
      (stdMaxwellian_pos v).ne'
    exact (mul_eq_zero.mp (by simpa only [pow_two] using h)).elim id id
  simp [hv, hψv]

/-- Mouhot–Strain, Proposition 4.1, on the microscopic subspace in the conjugated velocity
space. The physical Dirichlet form controls the squared norm with the weight
`⟨v⟩^(γ + α)`, where α is the angular order `2s`. -/
theorem exists_weighted_coercivity_of_joint_kernel_lower_bound (hd : 2 ≤ d) {K : CollisionKernel d}
    {γ α θ₀ c : ℝ} (hγ : -(d : ℝ) < γ) (hα : 0 ≤ α) (hθ₀ : 0 < θ₀) (hc : 0 < c)
    (hK : ∀ z σ : Vel d, 0 < ‖z‖ → ‖σ‖ = 1 → deviationAngle z σ ∈ Ioc 0 θ₀ →
      c * ‖z‖ ^ γ * Real.sin (deviationAngle z σ / 2) ^ (-((d : ℝ) - 1 + α)) ≤ K.B z σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : H,
      (∀ ψ : Vel d → ℝ, IsCollisionInvariant ψ →
        (∫ v, removeVelocityWeight (γ + α) u v * (Real.sqrt (stdMaxwellian d v) * ψ v)) = 0) →
      ENNReal.ofReal (δ * ‖u‖ ^ 2) ≤
        linearizedDirichletForm K (removeVelocityWeight (γ + α) u) := by
  let p := γ + α
  let q := γ + α + (d : ℝ) - 1
  let μ := smallDisplacementMeasure (d := d) q θ₀
  let E (u : H) := linearizedDirichletForm K (removeVelocityWeight p u)
  let dom : Set H := {u | E u ≠ ⊤}
  obtain ⟨δ, B, hδ, hB, T, hT, hcompact⟩ :=
    exists_compact_error_linearizedDirichletForm hd hγ hα hθ₀ hc hK
  let Q (u : H) := B * (E u).toReal
  obtain ⟨D, hD⟩ := exists_smallDisplacement_collisionDifferenceCLM hd γ α hγ hα hθ₀
  have hDnorm (u : H) : ‖D u‖ ^ 2 =
      (∫⁻ x : Z, ENNReal.ofReal
        (linearizedDifference (removeVelocityWeight p u) x ^ 2) ∂μ).toReal := by
    rw [L2NormSq.norm_sq_eq_integral]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (D u x))
      ((Lp.stronglyMeasurable (D u)).measurable.pow_const 2).aestronglyMeasurable]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hD u] with x hx
    rw [hx]
  have hscale (r : ℝ) (hr : 0 < r) (u : H) (hu : u ∈ dom) :
      r • u ∈ dom ∧ Q (r • u) = r ^ 2 * Q u := by
    have he : removeVelocityWeight p (r • u : H) =ᵐ[volume]
        fun v => r * removeVelocityWeight p u v := by
      filter_upwards [Lp.coeFn_smul r u] with v hv
      have he' : (r • u : H) v = r * u v := hv
      simp only [removeVelocityWeight, he']
      ring
    have hm (u : H) : Measurable (removeVelocityWeight p u) :=
      measurable_removeVelocityWeight p (Lp.stronglyMeasurable u).measurable
    have hform := linearizedDirichletForm_congr_ae K (hm (r • u))
      (measurable_const.mul (hm u)) he
    change E (r • u) = linearizedDirichletForm K (fun v => r * removeVelocityWeight p u v)
      at hform
    rw [linearizedDirichletForm_mul] at hform
    change E (r • u) = ENNReal.ofReal (r ^ 2) * E u at hform
    refine ⟨?_, ?_⟩
    · change E (r • u) ≠ ⊤
      rw [hform]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu
    · unfold Q
      rw [hform, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]
      ring
  have hdom (u : H) (hu : u ∈ dom) : ‖D u‖ ^ 2 ≤ (4 / (c * B)) * Q u := by
    let Es := smallDisplacementDirichletForm q θ₀ (removeVelocityWeight p u)
    have he : ENNReal.ofReal c * Es ≤ E u :=
      smallDisplacementDirichletForm_le hα (by omega) hK _
    have hreal := ENNReal.toReal_mono hu he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at hreal
    have hnorm' : Es.toReal = (1 / 4 : ℝ) * ‖D u‖ ^ 2 := by
      unfold Es smallDisplacementDirichletForm
      rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
        ← hDnorm]
    rw [hnorm'] at hreal
    unfold Q
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc hB)]
    nlinarith [mul_le_mul_of_nonneg_right hreal hB.le]
  have hker (u : H) (hu : ∀ y ∈ microscopicTests p, ⟪u, y⟫_ℝ = 0) (hzero : D u = 0) :
      u = 0 := by
    apply eq_zero_of_model_null_of_orthogonal hd q p hθ₀ u hu
    have he := hD u
    rw [hzero] at he
    have he0 : ∀ᵐ x ∂μ, linearizedDifference (removeVelocityWeight p u) x = 0 := by
      filter_upwards [he, (Lp.eq_zero_iff_ae_eq_zero (f := (0 : Lp ℝ 2 μ))).1 rfl]
        with x hx hz
      exact hx.symm.trans hz
    unfold smallDisplacementDirichletForm
    rw [lintegral_eq_zero_of_ae_eq_zero (he0.mono fun x hx => by simp [hx]), mul_zero]
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology H := MeasureTheory.Lp.SecondCountableTopology
  obtain ⟨η, hη, hgap⟩ := exists_mul_norm_sq_le_of_compact_error_of_homogeneous
    D hT (microscopicTests p) dom Q hδ
    (fun _ _ => mul_nonneg hB.le ENNReal.toReal_nonneg) hscale hdom hcompact hker
  refine ⟨η / B, div_pos hη hB, fun u hu => ?_⟩
  by_cases hfin : E u = ⊤
  · change ENNReal.ofReal (η / B * ‖u‖ ^ 2) ≤ E u
    rw [hfin]
    exact le_top
  · have ho : ∀ y ∈ microscopicTests p, ⟪u, y⟫_ℝ = 0 := by
      rintro y ⟨ψ, hψ, hy⟩
      rw [inner_invariantTest_eq p u y hy]
      exact hu ψ hψ
    have h := hgap u ho hfin
    change ENNReal.ofReal (η / B * ‖u‖ ^ 2) ≤ E u
    rw [← ENNReal.ofReal_toReal hfin]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div, div_le_iff₀ hB, mul_comm (E u).toReal]
    exact h

/-- If `0 < d` and `ψ` is a collision invariant, then `macroProj 0 1 (fun v => Real.sqrt
(stdMaxwellian d v) * ψ v)` is given pointwise by `fun v => Real.sqrt (stdMaxwellian d v) * ψ v`.
-/
private theorem macroProj_invariantTest_zero_weight {ψ : Vel d → ℝ}
    (hd : 0 < d) (hψ : IsCollisionInvariant ψ) :
    macroProj 0 1 (fun v => Real.sqrt (stdMaxwellian d v) * ψ v) =
      fun v => Real.sqrt (stdMaxwellian d v) * ψ v := by
  funext v
  have hs := sqrt_mul_macroProj (u := (0 : Vel d)) one_pos
    (fun v => Real.sqrt (stdMaxwellian d v) * ψ v) v
  have he : (fun w : Vel d =>
      Real.sqrt (maxwellian 1 (0 : Vel d) 1 w) * (Real.sqrt (stdMaxwellian d w) * ψ w)) =
      fun w => maxwellian 1 (0 : Vel d) 1 w * ψ w := by
    funext w
    change Real.sqrt (stdMaxwellian d w) * (Real.sqrt (stdMaxwellian d w) * ψ w) =
      stdMaxwellian d w * ψ w
    rw [← mul_assoc, Real.mul_self_sqrt (stdMaxwellian_pos w).le]
  rw [he, projM_maxwellian_mul one_pos one_pos hd hψ] at hs
  apply mul_left_cancel₀ (Real.sqrt_pos.2 (stdMaxwellian_pos v)).ne'
  rw [← mul_assoc, Real.mul_self_sqrt (stdMaxwellian_pos v).le]
  exact hs

/-- Assume `0 < d`, `g` belongs to $L^2$ with respect to `volume`, and `ψ` is a collision
invariant. Then `(∫ v, (g v - macroProj 0 1 g v) * (Real.sqrt (stdMaxwellian d v) * ψ v))`
vanishes. -/
private theorem integral_sub_macroProj_mul_invariant (hd : 0 < d)
    {g ψ : Vel d → ℝ} (hg : MemLp g 2 volume) (hψ : IsCollisionInvariant ψ) :
    (∫ v, (g v - macroProj 0 1 g v) * (Real.sqrt (stdMaxwellian d v) * ψ v)) = 0 := by
  let h (v : Vel d) := g v - macroProj 0 1 g v
  let f (v : Vel d) := Real.sqrt (stdMaxwellian d v) * ψ v
  have hf : MemLp f 2 volume := by
    have he : invariantTest 0 ψ = f := by
      funext v
      norm_num [invariantTest, f]
    exact he ▸ memLp_invariantTest 0 hψ
  have hh (i : HydroIdx d) : Integrable (fun v => h v * macroBasis 0 1 i v) := by
    have hp : Integrable (fun v => macroProj 0 1 g v * macroBasis 0 1 i v) := by
      simp_rw [macroProj, Finset.sum_mul, mul_assoc]
      exact integrable_finsetSum _ fun j _ => (integrable_macroBasis_mul_macroBasis
        (u := (0 : Vel d)) one_pos j i).const_mul _
    have he : (fun v => h v * macroBasis 0 1 i v) =
        (fun v => g v * macroBasis 0 1 i v) -
          (fun v => macroProj 0 1 g v * macroBasis 0 1 i v) := by
      funext v
      simp only [h, Pi.sub_apply, sub_mul]
    rw [he]
    exact (hg.integrable_mul (memLp_macroBasis (u := (0 : Vel d)) one_pos i)).sub hp
  have hP : macroProj 0 1 h = 0 := by
    funext v
    unfold macroProj
    have he (i : HydroIdx d) : (∫ w, h w * macroBasis 0 1 i w) = 0 :=
      integral_sub_macroProj_mul_macroBasis one_pos hd i
        (hg.integrable_mul (memLp_macroBasis one_pos i))
    simp only [he, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
  change (∫ v, h v * f v) = 0
  calc
    _ = ∫ v, h v * macroProj 0 1 f v := by rw [macroProj_invariantTest_zero_weight hd hψ]
    _ = ∫ v, macroProj 0 1 h v * f v :=
      (integral_macroProj_mul_eq hh (fun i => hf.integrable_mul (memLp_macroBasis one_pos i))).symm
    _ = 0 := by simp [hP]

/-- The projected form of the zero-loss estimate, for inputs whose microscopic
part belongs to the weighted L² space. -/
theorem exists_weighted_coercivity_sub_macroProj (hd : 2 ≤ d) {K : CollisionKernel d}
    {γ α θ₀ c : ℝ} (hγ : -(d : ℝ) < γ) (hα : 0 ≤ α) (hθ₀ : 0 < θ₀) (hc : 0 < c)
    (hK : ∀ z σ : Vel d, 0 < ‖z‖ → ‖σ‖ = 1 → deviationAngle z σ ∈ Ioc 0 θ₀ →
      c * ‖z‖ ^ γ * Real.sin (deviationAngle z σ / 2) ^ (-((d : ℝ) - 1 + α)) ≤ K.B z σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {g : Vel d → ℝ}, Measurable g → MemLp g 2 volume →
      MemLp (fun v => bracket v ^ ((γ + α) / 2) * (g v - macroProj 0 1 g v)) 2 volume →
      ENNReal.ofReal δ * (∫⁻ v, ENNReal.ofReal
        (bracket v ^ (γ + α) * (g v - macroProj 0 1 g v) ^ 2)) ≤ linearizedDirichletForm K g := by
  obtain ⟨δ, hδ, hgap⟩ := exists_weighted_coercivity_of_joint_kernel_lower_bound hd hγ hα hθ₀ hc hK
  refine ⟨δ, hδ, fun {g} hg hg₂ hgW => ?_⟩
  let p := γ + α
  let f (v : Vel d) := g v - macroProj 0 1 g v
  let w (v : Vel d) := bracket v ^ (p / 2) * f v
  let u := hgW.toLp w
  have hu : u =ᵐ[volume] w := hgW.coeFn_toLp
  have hf : Measurable f := hg.sub (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (continuous_macroBasis i).measurable)
  have he : removeVelocityWeight p u =ᵐ[volume] f := by
    filter_upwards [hu] with v hv
    unfold removeVelocityWeight
    rw [hv]
    unfold w
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), neg_add_cancel, Real.rpow_zero, one_mul]
  have hm (ψ : Vel d → ℝ) (hs : IsCollisionInvariant ψ) :
      (∫ v, removeVelocityWeight p u v * (Real.sqrt (stdMaxwellian d v) * ψ v)) = 0 := by
    have hi := integral_congr_ae (he.mul (ae_eq_rfl : (fun v => Real.sqrt (stdMaxwellian d v) *
      ψ v) =ᵐ[volume] _))
    exact hi.trans (integral_sub_macroProj_mul_invariant (by omega) hg₂ hs)
  have hE := hgap u hm
  rw [linearizedDirichletForm_congr_ae K
    (measurable_removeVelocityWeight p (Lp.stronglyMeasurable u).measurable) hf he,
    linearizedDirichletForm_sub_macroProj] at hE
  have hsq : (∫⁻ v, ENNReal.ofReal (bracket v ^ p * f v ^ 2)) =
      ∫⁻ v, ‖u v‖ₑ ^ (2 : ℕ) := by
    apply lintegral_congr_ae
    filter_upwards [hu] with v hv
    have hpow : (bracket v ^ (p / 2)) ^ (2 : ℕ) = bracket v ^ p := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (bracket_pos v).le,
        show p / 2 * 2 = p by ring]
    rw [← enorm_pow, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), hv]
    simp only [w, mul_pow, hpow]
  change ENNReal.ofReal δ * (∫⁻ v, ENNReal.ofReal (bracket v ^ p * f v ^ 2)) ≤ _
  rw [hsq, ← eLpNorm_two_sq, eLpNormWithoutMeasurability_eq (Lp.aestronglyMeasurable u),
    ← ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u)),
    ENNReal.toReal_pow, ← ENNReal.ofReal_mul hδ.le]
  exact hE

/-- In the soft range γ + α ≤ 0, the weighted-domain premise in the projected
estimate follows from ordinary L² membership. -/
theorem exists_weighted_coercivity_sub_macroProj_of_nonpos (hd : 2 ≤ d) {K : CollisionKernel d}
    {γ α θ₀ c : ℝ} (hγ : -(d : ℝ) < γ) (hα : 0 ≤ α) (hp : γ + α ≤ 0)
    (hθ₀ : 0 < θ₀) (hc : 0 < c)
    (hK : ∀ z σ : Vel d, 0 < ‖z‖ → ‖σ‖ = 1 → deviationAngle z σ ∈ Ioc 0 θ₀ →
      c * ‖z‖ ^ γ * Real.sin (deviationAngle z σ / 2) ^ (-((d : ℝ) - 1 + α)) ≤ K.B z σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {g : Vel d → ℝ}, Measurable g → MemLp g 2 volume →
      ENNReal.ofReal δ * (∫⁻ v, ENNReal.ofReal
        (bracket v ^ (γ + α) * (g v - macroProj 0 1 g v) ^ 2)) ≤ linearizedDirichletForm K g := by
  obtain ⟨δ, hδ, hgap⟩ := exists_weighted_coercivity_sub_macroProj hd hγ hα hθ₀ hc hK
  refine ⟨δ, hδ, fun {g} hg hg₂ => hgap hg hg₂ ?_⟩
  let f (v : Vel d) := g v - macroProj 0 1 g v
  have hP : MemLp (macroProj 0 1 g) 2 volume := by
    unfold macroProj
    exact memLp_finsetSum _ fun i _ => (memLp_macroBasis (u := (0 : Vel d)) one_pos i).const_mul _
  have hf : MemLp f 2 volume := hg₂.sub hP
  let W (v : Vel d) := bracket v ^ ((γ + α) / 2)
  have hW : Measurable W := (continuous_bracket_rpow _).measurable
  refine hf.of_le (hW.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun v => ?_
  rw [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) (by linarith))

end KineticTheory.Boltzmann
