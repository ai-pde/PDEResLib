import PDEResLib.KineticTheory.Boltzmann.CollisionGeometry.Involution
import PDEResLib.KineticTheory.Boltzmann.CollisionGeometry.CarlemanRepresentation
import PDEResLib.KineticTheory.Foundations.MaxwellianMoments

/-!
# Radial comparisons for the collision-difference energy

The first term of the non-isotropic energy in AMUXY JFA (2012).
These comparisons isolate the small relative velocities in Proposition 2.10.
-/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Local notation for `((Vel d × Vel d) × sphere (0 : Vel d) 1)`. -/
local notation "Z" => ((Vel d × Vel d) × sphere (0 : Vel d) 1)
/-- Local notation for `‖(x : Z).1.1 - x.1.2‖`. -/
local notation "rel(" x ")" => ‖(x : Z).1.1 - x.1.2‖

/-- The first component of the squared non-isotropic norm, localized to a set of collisions. -/
def collisionDifferenceEnergyOn (K : CollisionKernel d) (g : Vel d → ℝ)
    (S : Set Z) : ℝ≥0∞ :=
  ∫⁻ x in S, ENNReal.ofReal
    (stdMaxwellian d x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
      ∂K.collisionMeasure

/-- The first component of the squared non-isotropic norm. -/
def collisionDifferenceEnergy (K : CollisionKernel d) (g : Vel d → ℝ) : ℝ≥0∞ :=
  collisionDifferenceEnergyOn K g univ

/-- Collision-difference energy with a background on the second velocity. -/
def collisionDifferenceEnergyWith (K : CollisionKernel d) (m g : Vel d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Z, ENNReal.ofReal (m x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
    ∂K.collisionMeasure

/-- A Gaussian with variable exponent and the standard Maxwellian prefactor. -/
def collisionGaussian (d : ℕ) (ρ : ℝ) (v : Vel d) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(ρ * ‖v‖ ^ 2))

/-- `collisionGaussian d (1 / 2)` equals `stdMaxwellian d`. -/
theorem collisionGaussian_half (d : ℕ) :
    collisionGaussian d (1 / 2) = stdMaxwellian d := by
  funext v
  rw [collisionGaussian, stdMaxwellian_def]
  congr 2
  ring

/-- `collisionDifferenceEnergyWith K (stdMaxwellian d) g` equals `collisionDifferenceEnergy K g`.
-/
theorem collisionDifferenceEnergyWith_stdMaxwellian (K : CollisionKernel d) (g : Vel d → ℝ) :
    collisionDifferenceEnergyWith K (stdMaxwellian d) g = collisionDifferenceEnergy K g := by
  unfold collisionDifferenceEnergyWith collisionDifferenceEnergy collisionDifferenceEnergyOn
  rw [Measure.restrict_univ]

/-- The kernel with radial factor `⟨r⟩ ^ γ` and the same angular factor. -/
def CollisionKernel.regularizedPower (K : CollisionKernel d) (γ : ℝ) : CollisionKernel d where
  kin r := (1 + r ^ 2) ^ (γ / 2)
  ang := K.ang
  kin_nonneg r := Real.rpow_nonneg (by positivity) _
  ang_nonneg := K.ang_nonneg

/-- Relative velocities below and above unit speed account for all of the first energy. -/
theorem collisionDifferenceEnergy_eq_add (K : CollisionKernel d) (g : Vel d → ℝ) :
    collisionDifferenceEnergy K g =
      collisionDifferenceEnergyOn K g {x | rel(x) < 1} +
      collisionDifferenceEnergyOn K g {x | 1 ≤ rel(x)} := by
  have hS : MeasurableSet {x : Z | rel(x) < 1} := measurableSet_lt (by fun_prop) measurable_const
  unfold collisionDifferenceEnergy collisionDifferenceEnergyOn
  rw [Measure.restrict_univ, ← lintegral_add_compl _ hS]
  have hc : {x : Z | rel(x) < 1}ᶜ = {x | 1 ≤ rel(x)} := by
    ext x
    simp only [mem_compl_iff, mem_setOf_eq, not_lt]
  rw [hc]

/-- Pointwise radial domination on a set of positive relative speeds suffices to
compare the corresponding localized energies. Coincident velocities contribute zero. -/
theorem collisionDifferenceEnergyOn_le_mul_of_kin_le
    {K L : CollisionKernel d} {g : Vel d → ℝ} {S : Set Z} (hS : MeasurableSet S)
    (hK : Measurable fun x : Z => K.kin (rel(x)))
    (hL : Measurable fun x : Z => L.kin (rel(x))) (hb : Measurable L.ang)
    (hang : K.ang = L.ang) (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hkin : ∀ x ∈ S, 0 < rel(x) → K.kin (rel(x)) ≤ C * L.kin (rel(x))) :
    collisionDifferenceEnergyOn K g S ≤
      ENNReal.ofReal C * collisionDifferenceEnergyOn L g S := by
  let P : Measure Z := ((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)
  let F : Z → ℝ≥0∞ := fun x => ENNReal.ofReal
    (stdMaxwellian d x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
  have hF : Measurable F := by
    dsimp [F]
    simp only [stdMaxwellian_def]
    fun_prop
  let W (J : CollisionKernel d) (x : Z) :=
    ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)
  have hW (J : CollisionKernel d) (hj : Measurable fun x : Z => J.kin (rel(x)))
      (ha : Measurable J.ang) : Measurable (W J) :=
    (hj.mul (ha.comp (by fun_prop))).ennreal_ofReal
  have hKW := hW K hK (hang ▸ hb)
  have hLW := hW L hL hb
  change (∫⁻ x in S, F x ∂P.withDensity (W K)) ≤
    ENNReal.ofReal C * (∫⁻ x in S, F x ∂P.withDensity (W L))
  rw [restrict_withDensity hS, restrict_withDensity hS,
    lintegral_withDensity_eq_lintegral_mul _ hKW hF,
    lintegral_withDensity_eq_lintegral_mul _ hLW hF,
    ← lintegral_const_mul _ (hLW.mul hF)]
  apply setLIntegral_mono' hS
  intro x hx
  change W K x * F x ≤ ENNReal.ofReal C * (W L x * F x)
  by_cases hr : 0 < rel(x)
  · have hB : K.B (x.1.1 - x.1.2) x.2 ≤ C * L.B (x.1.1 - x.1.2) x.2 := by
      unfold CollisionKernel.B
      rw [hang, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hkin x hx hr) (L.ang_nonneg _)
    rw [← mul_assoc]
    apply mul_le_mul_left
    dsimp only [W]
    rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal hB
  · have hv : x.1.1 = x.1.2 := sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (le_of_not_gt hr) (norm_nonneg _)))
    have hp : postVel x.1.1 x.1.2 x.2 = x.1.1 := by
      rw [hv]
      simp [postVel, ← two_smul ℝ, smul_smul]
    simp [F, hp]


/-- If `0 ≤ r`, then `(r ^ 2) ^ (γ / 2)` equals `r ^ γ`. -/
private theorem sq_rpow_half (γ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (r ^ 2) ^ (γ / 2) = r ^ γ := by
  rw [← Real.rpow_natCast_mul hr]
  congr 1
  ring

/-- If `∀ r ≥ 0, K.kin r = r ^ γ`, then `fun x : Z => K.kin (rel(x))` is measurable. -/
private theorem measurable_kineticPower_on_collisions {K : CollisionKernel d} {γ : ℝ}
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) : Measurable fun x : Z => K.kin (rel(x)) := by
  simp_rw [hkin _ (norm_nonneg _)]
  fun_prop

/-- `fun x : Z => (K.regularizedPower γ).kin (rel(x))` is measurable. -/
private theorem measurable_regularizedPower_on_collisions (K : CollisionKernel d) (γ : ℝ) :
    Measurable fun x : Z => (K.regularizedPower γ).kin (rel(x)) := by
  change Measurable fun x : Z => (1 + rel(x) ^ 2) ^ (γ / 2)
  fun_prop

/-- The radial kinetic power and its regularization are comparable at
relative speeds at least one. -/
theorem kineticPower_regularized_comparable_of_one_le (γ : ℝ) {r : ℝ} (hr : 1 ≤ r) :
      (1 + r ^ 2) ^ (γ / 2) ≤ (2 : ℝ) ^ (|γ| / 2) * r ^ γ ∧
      r ^ γ ≤ (2 : ℝ) ^ (|γ| / 2) * (1 + r ^ 2) ^ (γ / 2) := by
  have hC : 1 ≤ (2 : ℝ) ^ (|γ| / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hpos : 0 < r ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hr)
  have hlo : r ^ 2 ≤ 1 + r ^ 2 := by linarith
  have hhi : 1 + r ^ 2 ≤ 2 * r ^ 2 := by nlinarith
  rw [← sq_rpow_half γ (zero_le_one.trans hr)]
  rcases le_total 0 γ with hγ | hγ
  · have hγ' : 0 ≤ γ / 2 := by positivity
    refine ⟨?_, ?_⟩
    · simpa only [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hpos.le, abs_of_nonneg hγ] using
        Real.rpow_le_rpow (by positivity) hhi hγ'
    · exact (Real.rpow_le_rpow hpos.le hlo hγ').trans
        (le_mul_of_one_le_left (by positivity) hC)
  · have hγ' : γ / 2 ≤ 0 := by linarith
    refine ⟨(Real.rpow_le_rpow_of_nonpos hpos hlo hγ').trans
      (le_mul_of_one_le_left (by positivity) hC), ?_⟩
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hhi hγ'
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hpos.le] at h
    calc
      _ = (2 : ℝ) ^ (|γ| / 2) * ((2 : ℝ) ^ (γ / 2) * (r ^ 2) ^ (γ / 2)) := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num), abs_of_nonpos hγ,
          show -γ / 2 + γ / 2 = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- At unit relative speed and above the two radial factors are comparable,
with a constant independent of the relative speed. -/
theorem collisionDifferenceEnergyOn_regularizedPower_comparable
    {K : CollisionKernel d} {g : Vel d → ℝ} {γ : ℝ}
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hb : Measurable K.ang) (hg : Measurable g) :
    let S : Set Z := {x | 1 ≤ rel(x)}
    let C := ENNReal.ofReal ((2 : ℝ) ^ (|γ| / 2))
    collisionDifferenceEnergyOn (K.regularizedPower γ) g S ≤
      C * collisionDifferenceEnergyOn K g S ∧
    collisionDifferenceEnergyOn K g S ≤
      C * collisionDifferenceEnergyOn (K.regularizedPower γ) g S := by
  let S : Set Z := {x | 1 ≤ rel(x)}
  have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hk := measurable_kineticPower_on_collisions hkin
  have hreg := measurable_regularizedPower_on_collisions K γ
  refine ⟨collisionDifferenceEnergyOn_le_mul_of_kin_le hS hreg hk hb rfl hg (by positivity)
    ?_, collisionDifferenceEnergyOn_le_mul_of_kin_le hS hk hreg hb rfl hg (by positivity) ?_⟩
  · intro x hx hr
    rw [hkin _ hr.le]
    exact (kineticPower_regularized_comparable_of_one_le γ hx).1
  · intro x hx hr
    rw [hkin _ hr.le]
    exact (kineticPower_regularized_comparable_of_one_le γ hx).2

/-- A nonpositive kinetic power dominates its regularization in the
first non-isotropic energy. -/
theorem collisionDifferenceEnergy_regularizedPower_le_of_nonpos
    {K : CollisionKernel d} {g : Vel d → ℝ} {γ : ℝ} (hγ : γ ≤ 0)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hb : Measurable K.ang) (hg : Measurable g) :
    collisionDifferenceEnergy (K.regularizedPower γ) g ≤ collisionDifferenceEnergy K g := by
  have hk := measurable_kineticPower_on_collisions hkin
  have hreg := measurable_regularizedPower_on_collisions K γ
  have h := collisionDifferenceEnergyOn_le_mul_of_kin_le
    (K := K.regularizedPower γ) (L := K) (S := univ)
    MeasurableSet.univ hreg hk hb rfl hg (C := 1) zero_le_one
  rw [ENNReal.ofReal_one, one_mul] at h
  refine h (fun x _ hr => ?_)
  rw [hkin _ hr.le, one_mul, ← sq_rpow_half γ hr.le]
  exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr) (by linarith) (by linarith)

/-- A nonnegative kinetic power is bounded by its regularization in the
first non-isotropic energy. -/
theorem collisionDifferenceEnergy_le_regularizedPower_of_nonneg
    {K : CollisionKernel d} {g : Vel d → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hb : Measurable K.ang) (hg : Measurable g) :
    collisionDifferenceEnergy K g ≤ collisionDifferenceEnergy (K.regularizedPower γ) g := by
  have hk := measurable_kineticPower_on_collisions hkin
  have hreg := measurable_regularizedPower_on_collisions K γ
  have h := collisionDifferenceEnergyOn_le_mul_of_kin_le
    (K := K) (L := K.regularizedPower γ) (S := univ)
    MeasurableSet.univ hk hreg hb rfl hg (C := 1) zero_le_one
  rw [ENNReal.ofReal_one, one_mul] at h
  refine h (fun x _ hr => ?_)
  rw [hkin _ hr.le, one_mul, ← sq_rpow_half γ hr.le]
  exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)

private theorem collisionDifferenceEnergy_eq_lintegral_nested {K : CollisionKernel d}
    (hk : Measurable K.kin) (hb : Measurable K.ang) {g : Vel d → ℝ} (hg : Measurable g) :
    collisionDifferenceEnergy K g =
      ∫⁻ v : Vel d, ∫⁻ vs : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.B (v - vs) σ) *
          ENNReal.ofReal (stdMaxwellian d vs * (g (postVel v vs σ) - g v) ^ 2)
        ∂sphereMeasure d := by
  let W (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  let F (v : Vel d) (p : Vel d × Vel d × Vel d) := ENNReal.ofReal
    (stdMaxwellian d p.1 * (g p.2.1 - g v) ^ 2)
  let G (x : Z) := F x.1.1 (x.1.2, postVel x.1.1 x.1.2 x.2, postVelStar x.1.1 x.1.2 x.2)
  have hrel : Measurable (fun x : Z => x.1.1 - x.1.2) :=
    measurable_fst.fst.sub measurable_fst.snd
  have hW : Measurable W :=
    (K.measurable_B_comp hk hb hrel (measurable_subtype_coe.comp measurable_snd)).ennreal_ofReal
  have hm : Measurable (stdMaxwellian d) :=
    (continuous_maxwellian (d := d) (ρ := 1) (u := 0) (θ := 1)).measurable
  have hpost : Measurable (fun x : Z => postVel x.1.1 x.1.2 x.2) := by
    unfold postVel
    fun_prop
  have hG : Measurable G :=
    ((hm.comp measurable_fst.snd).mul (((hg.comp hpost).sub (hg.comp measurable_fst.fst)).pow_const
      2)).ennreal_ofReal
  let ν := sphereMeasure d
  let μ : Measure (Vel d) := volume
  have hmul : Measurable (W * G) := hW.mul hG
  unfold collisionDifferenceEnergy collisionDifferenceEnergyOn
  rw [Measure.restrict_univ]
  change (∫⁻ x : Z, G x ∂((μ.prod μ).prod ν).withDensity W) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hG,
    lintegral_prod (W * G) (μ := μ.prod μ) (ν := ν) hmul.aemeasurable,
    lintegral_prod (fun q : Vel d × Vel d => ∫⁻ σ, (W * G) (q, σ) ∂ν)
      (μ := μ) (ν := μ) hmul.lintegral_prod_right'.aemeasurable]
  rfl

/-- The exact polar Carleman formula for the first component of the
non-isotropic energy in AMUXY JFA (2012), Proposition 2.10. -/
theorem collisionDifferenceEnergy_eq_lintegral_orthogonal (hd : 2 ≤ d)
    {K : CollisionKernel d} (hk : Measurable K.kin) (hb : Measurable K.ang)
    {g : Vel d → ℝ} (hg : Measurable g) :
    collisionDifferenceEnergy K g =
      ∫⁻ v : Vel d, ∫⁻ e : sphere (0 : Vel d) 1,
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : (ℝ ∙ (e : Vel d))ᗮ,
          ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * (t / ‖t • (e : Vel d) + ↑y‖) ^ (d - 2)) *
            (ENNReal.ofReal (K.kin ‖t • (e : Vel d) + ↑y‖ *
              K.ang ((‖(y : Vel d)‖ ^ 2 - ‖t • (e : Vel d)‖ ^ 2) /
                ‖t • (e : Vel d) + ↑y‖ ^ 2)) *
              ENNReal.ofReal (stdMaxwellian d (v + t • (e : Vel d) + ↑y) *
                (g (v + t • (e : Vel d)) - g v) ^ 2))) ∂sphereMeasure d := by
  refine (collisionDifferenceEnergy_eq_lintegral_nested (K := K) (g := g) hk hb hg).trans ?_
  let F (v : Vel d) (p : Vel d × Vel d × Vel d) :=
    ENNReal.ofReal (stdMaxwellian d p.1 * (g p.2.1 - g v) ^ 2)
  have hm : Measurable (stdMaxwellian d) :=
    (continuous_maxwellian (d := d) (ρ := 1) (u := 0) (θ := 1)).measurable
  have hF (v : Vel d) : Measurable (F v) :=
    ((hm.comp measurable_fst).mul (((hg.comp measurable_snd.fst).sub measurable_const).pow_const
      2)).ennreal_ofReal
  apply lintegral_congr
  intro v
  refine Eq.trans ?_ ((lintegral_kernel_mul_eq_lintegral_orthogonal hd K hk hb v (hF v)).trans ?_)
  · exact lintegral_congr fun vs => lintegral_congr fun σ => by rfl
  · exact lintegral_congr fun e => lintegral_congr fun t => lintegral_congr fun y => by rfl

/-- Pre/post exchange places the background in the Carleman formula at
`v+y`. This is the form used in AMUXY JFA (2012), Proposition 2.10. -/
theorem collisionDifferenceEnergyWith_eq_lintegral_orthogonal_post (hd : 2 ≤ d)
    {K : CollisionKernel d} (hk : Measurable K.kin) (hb : Measurable K.ang)
    {m g : Vel d → ℝ} (hm : Measurable m) (hg : Measurable g) :
    collisionDifferenceEnergyWith K m g =
      ∫⁻ v : Vel d, ∫⁻ e : sphere (0 : Vel d) 1,
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : (ℝ ∙ (e : Vel d))ᗮ,
          ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * (t / ‖t • (e : Vel d) + ↑y‖) ^ (d - 2)) *
            (ENNReal.ofReal (K.kin ‖t • (e : Vel d) + ↑y‖ *
              K.ang ((‖(y : Vel d)‖ ^ 2 - ‖t • (e : Vel d)‖ ^ 2) /
                ‖t • (e : Vel d) + ↑y‖ ^ 2)) *
              ENNReal.ofReal (m (v + ↑y) *
                (g (v + t • (e : Vel d)) - g v) ^ 2))) ∂sphereMeasure d := by
  let W (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  let H (v vs vp _ : Vel d) := ENNReal.ofReal (m vs * (g vp - g v) ^ 2)
  have hH : Measurable (fun x : (Vel d × Vel d) × (Vel d × Vel d) =>
      H x.1.1 x.1.2 x.2.1 x.2.2) := by
    simp only [H]
    fun_prop
  let G (x : Z) := H x.1.1 x.1.2 (postVel x.1.1 x.1.2 x.2) (postVelStar x.1.1 x.1.2 x.2)
  have hW : Measurable W :=
    (K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hG : Measurable G := by
    simp only [G, H]
    fun_prop
  unfold collisionDifferenceEnergyWith
  change (∫⁻ x : Z, G x ∂((volume.prod volume).prod (sphereMeasure d)).withDensity W) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hG, lintegral_prod _ (hW.mul hG).aemeasurable,
    lintegral_prod _ (hW.mul hG).lintegral_prod_right'.aemeasurable]
  change (∫⁻ v, ∫⁻ vs, ∫⁻ σ, ENNReal.ofReal (K.B (v - vs) σ) *
      H v vs (postVel v vs σ) (postVelStar v vs σ) ∂sphereMeasure d) = _
  rw [lintegral_kernel_mul_exchange K hk hb (H := H) hH]
  apply lintegral_congr
  intro v
  let F (v : Vel d) (p : Vel d × Vel d × Vel d) :=
    ENNReal.ofReal (m p.2.2 * (g v - g p.2.1) ^ 2)
  have hF : Measurable (F v) := by
    simp only [F]
    fun_prop
  refine (lintegral_kernel_mul_eq_lintegral_orthogonal hd K hk hb v (F := F v) hF).trans ?_
  apply lintegral_congr
  intro e
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t _
  apply lintegral_congr
  intro y
  have he : (g v - g (v + t • (e : Vel d))) ^ 2 =
      (g (v + t • (e : Vel d)) - g v) ^ 2 := by ring
  simp only [F, he]

/-- Pre/post exchange places the Maxwellian in the Carleman formula at
`v+y`. This is the form used in AMUXY JFA (2012), Proposition 2.10. -/
theorem collisionDifferenceEnergy_eq_lintegral_orthogonal_postMaxwellian (hd : 2 ≤ d)
    {K : CollisionKernel d} (hk : Measurable K.kin) (hb : Measurable K.ang)
    {g : Vel d → ℝ} (hg : Measurable g) :
    collisionDifferenceEnergy K g =
      ∫⁻ v : Vel d, ∫⁻ e : sphere (0 : Vel d) 1,
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : (ℝ ∙ (e : Vel d))ᗮ,
          ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * (t / ‖t • (e : Vel d) + ↑y‖) ^ (d - 2)) *
            (ENNReal.ofReal (K.kin ‖t • (e : Vel d) + ↑y‖ *
              K.ang ((‖(y : Vel d)‖ ^ 2 - ‖t • (e : Vel d)‖ ^ 2) /
                ‖t • (e : Vel d) + ↑y‖ ^ 2)) *
              ENNReal.ofReal (stdMaxwellian d (v + ↑y) *
                (g (v + t • (e : Vel d)) - g v) ^ 2))) ∂sphereMeasure d := by
  rw [← collisionDifferenceEnergyWith_stdMaxwellian]
  have hm : Measurable (stdMaxwellian d) := by
    rw [← collisionGaussian_half]
    unfold collisionGaussian
    fun_prop
  exact collisionDifferenceEnergyWith_eq_lintegral_orthogonal_post hd hk hb hm hg

end KineticTheory.Boltzmann
