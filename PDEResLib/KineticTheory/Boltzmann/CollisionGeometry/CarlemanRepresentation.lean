import PDEResLib.KineticTheory.Boltzmann.CollisionGeometry.Geometry
import PDEResLib.KineticTheory.Boltzmann.CollisionGeometry.SphereSlicing

/-!
# Collision coordinates for the Carleman representation

At fixed incoming velocity `v`, the two coordinates are the collision increment
`h = v' - v` and the transverse displacement `y = v⋆ - v'`. Energy and momentum
conservation give `y ∈ hᗮ`. Forward collisions then correspond to `‖h‖ ≤ ‖y‖`.
The measure formula is stated in polar coordinates for the increment. It is
valid in dimension at least two and for every measurable nonnegative test,
including tests with a non-cutoff kernel.
-/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- The transverse displacement belongs to the plane perpendicular to the collision increment. -/
theorem sub_postVel_mem_orthogonal_span_sub_self {v vs σ : Vel d} (hσ : ‖σ‖ = 1) :
    vs - postVel v vs σ ∈ (ℝ ∙ (postVel v vs σ - v))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ← neg_sub (postVel v vs σ) vs,
    postVel_sub, postVel_sub_self_eq_neg, inner_neg_left, inner_neg_right,
    inner_postVel_zero_postVelStar_zero _ hσ, neg_zero, neg_zero]

/-- The incoming relative velocity in the orthogonal collision coordinates. -/
theorem relativeVelocity_eq_neg_add_collisionDisplacements (v vs σ : Vel d) :
    v - vs = -((postVel v vs σ - v) + (vs - postVel v vs σ)) := by
  abel

/-- The outgoing relative velocity in the orthogonal collision coordinates. -/
theorem outgoingRelativeVelocity_eq_sub_collisionDisplacements (v vs σ : Vel d) :
    ‖v - vs‖ • σ = (postVel v vs σ - v) - (vs - postVel v vs σ) := by
  simp only [postVel]
  module

/-- Squared speed and angular numerator in the orthogonal collision coordinates. -/
theorem collisionDisplacements_sq {v vs σ : Vel d} (hσ : ‖σ‖ = 1) :
    let h := postVel v vs σ - v
    let y := vs - postVel v vs σ
    ‖v - vs‖ ^ 2 = ‖h‖ ^ 2 + ‖y‖ ^ 2 ∧
      ‖v - vs‖ * ⟪v - vs, σ⟫ = ‖y‖ ^ 2 - ‖h‖ ^ 2 := by
  dsimp only
  rw [norm_postVel_sub_self_sq _ _ hσ, norm_sub_rev vs (postVel v vs σ),
    postVel_sub, norm_postVel_zero_sq _ hσ]
  constructor <;> ring

/-- The forward hemisphere is characterized by the relative sizes of the two displacements. -/
theorem inner_nonneg_iff_norm_collisionIncrement_le {v vs σ : Vel d} (hσ : ‖σ‖ = 1) :
    0 ≤ ⟪v - vs, σ⟫ ↔ ‖postVel v vs σ - v‖ ≤ ‖vs - postVel v vs σ‖ := by
  have hn := (collisionDisplacements_sq (v := v) (vs := vs) hσ).2
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have he : ‖postVel v vs σ - v‖ ^ 2 ≤ ‖vs - postVel v vs σ‖ ^ 2 ↔
      0 ≤ ‖v - vs‖ * ⟪v - vs, σ⟫ := by rw [hn, sub_nonneg]
  rw [he]
  by_cases h : v - vs = 0
  · simp [h]
  · exact (mul_nonneg_iff_of_pos_left (norm_pos_iff.mpr h)).symm

/-- An orthogonal pair with nonzero increment recovers a unit scattering direction. -/
theorem norm_inv_smul_sub_eq_one_of_mem_orthogonal {h y : Vel d} (hh : h ≠ 0)
    (hy : y ∈ (ℝ ∙ h)ᗮ) : ‖‖h + y‖⁻¹ • (h - y)‖ = 1 := by
  have hi := (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy)
  have hnorm : ‖h - y‖ = ‖h + y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_add_sq_real, hi]
    ring
  have hn : ‖h + y‖ ≠ 0 := by
    intro hzero
    have he := congrArg (fun r : ℝ ↦ r ^ 2) hzero
    rw [norm_add_sq_real, hi] at he
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hh), sq_nonneg ‖y‖]
  rw [norm_smul, norm_inv, norm_norm, hnorm, inv_mul_cancel₀ hn]

/-- Reconstruction of the post-collisional velocities from the orthogonal coordinates. -/
theorem postVel_eq_of_orthogonal_displacements (v h y : Vel d)
    (hr : ‖h + y‖ ≠ 0) :
    let σ := ‖h + y‖⁻¹ • (h - y)
    postVel v (v + h + y) σ = v + h ∧
      postVelStar v (v + h + y) σ = v + y := by
  dsimp only
  have hu : v - (v + h + y) = -(h + y) := by abel
  have hm : (‖h + y‖ / 2) * ‖h + y‖⁻¹ = 1 / 2 := by field_simp
  simp only [postVel, postVelStar, hu, norm_neg, smul_smul, hm]
  constructor <;> module

/-- The Carleman representation in polar coordinates for the collision increment.
For each direction `e` of the increment, its length `t` is positive and the
transverse displacement is integrated against Euclidean volume on `eᗮ`.
The polar Jacobian is `2^(d-1) * (t / ‖t e + y‖)^(d-2)`. The test can include
any measurable collision kernel, and no angular cut-off or integrability is needed. -/
theorem lintegral_collisionDisplacements_eq_lintegral_orthogonal (hd : 2 ≤ d)
    {F : Vel d × Vel d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
      F (-postVelStar u 0 σ, -postVel u 0 σ) ∂sphereMeasure d) =
      ∫⁻ e : sphere (0 : Vel d) 1, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : (ℝ ∙ (e : Vel d))ᗮ,
        ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * (t / ‖t • (e : Vel d) + ↑y‖) ^ (d - 2)) *
          F (t • (e : Vel d), ↑y)) ∂sphereMeasure d := by
  let S := sphere (0 : Vel d) 1
  let p (u e : Vel d) := -⟪u, e⟫
  let G (u e : Vel d) := ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * (p u e / ‖u‖) ^ (d - 2)) *
    F (p u e • e, -u - p u e • e)
  have hG : Measurable fun x : Vel d × Vel d ↦ G x.1 x.2 := by
    unfold G p
    exact (by fun_prop : Measurable fun x : Vel d × Vel d ↦
      ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * (-⟪x.1, x.2⟫ / ‖x.1‖) ^ (d - 2))).mul
        (hF.comp (by fun_prop))
  let A (u e : Vel d) := if 0 < p u e then G u e else 0
  have hpM : Measurable fun x : Vel d × Vel d ↦ p x.1 x.2 := by
    unfold p
    fun_prop
  have hA : Measurable fun x : Vel d × Vel d ↦ A x.1 x.2 := by
    have hset : MeasurableSet {x : Vel d × Vel d | 0 < p x.1 x.2} :=
      measurableSet_lt measurable_const hpM
    exact hG.ite hset measurable_const
  have hd' : 2 ≤ Module.finrank ℝ (Vel d) := by rw [finrank_euclideanSpace_fin]; exact hd
  let : Nontrivial (Vel d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h₁ : (∫⁻ u : Vel d, ∫⁻ σ : S,
      F (-postVelStar u 0 σ, -postVel u 0 σ) ∂sphereMeasure d) =
      ∫⁻ u : Vel d, ∫⁻ e : S, A u e ∂sphereMeasure d := by
    apply lintegral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Vel d))] with u hu
    have hu₀ : u ≠ 0 := hu
    have hr := norm_pos_iff.mpr hu₀
    let k := ‖u‖⁻¹ • u
    have hk : ‖k‖ = 1 := by simp [k, norm_smul, hr.ne']
    have huk : ‖u‖ • k = u := by simp [k, smul_smul, hr.ne']
    let H (σ : Vel d) := F (-postVelStar u 0 σ, -postVel u 0 σ)
    have hH : Measurable H := hF.comp (by fun_prop)
    have hj := PDEResLib.lintegral_toSphere_eq_reflect hd' hk hH
    simp only [finrank_euclideanSpace_fin] at hj
    change (∫⁻ σ : S, H σ ∂(volume : Measure (Vel d)).toSphere) = _
    rw [hj]
    have hM : MeasurableSet {e : S | ⟪k, (e : Vel d)⟫ < 0} :=
      measurableSet_lt (by fun_prop) measurable_const
    rw [← lintegral_indicator hM]
    apply lintegral_congr
    intro e
    have heq : -⟪k, (e : Vel d)⟫ = p u e / ‖u‖ := by
      dsimp only [k, p]
      rw [real_inner_smul_left, div_eq_mul_inv]
      ring
    have hsign : e ∈ {e : S | ⟪k, (e : Vel d)⟫ < 0} ↔ 0 < p u e := by
      change ⟪k, (e : Vel d)⟫ < 0 ↔ _
      rw [← neg_pos, heq, div_pos_iff_of_pos_right hr]
    by_cases he : 0 < p u e
    · rw [indicator_of_mem (hsign.mpr he), show A u e = G u e from ite_eq_left he]
      dsimp only [G]
      rw [heq]
      have h₀ : ‖u‖ • (k - (2 * ⟪k, (e : Vel d)⟫) • (e : Vel d)) =
          u + (2 * p u e) • (e : Vel d) := by
        have hm : -(‖u‖ * (2 * ⟪k, (e : Vel d)⟫)) = 2 * p u e := by
          rw [show ⟪k, (e : Vel d)⟫ = -(p u e / ‖u‖) by linarith [heq]]
          field_simp
        rw [smul_sub, huk, smul_smul, sub_eq_add_neg, ← neg_smul, hm]
      have hinc : -((1 / 2 : ℝ) • (u - (u + (2 * p u e) • (e : Vel d)))) =
          p u e • (e : Vel d) := by module
      have htrans : -((1 / 2 : ℝ) • (u + (u + (2 * p u e) • (e : Vel d)))) =
          -u - p u e • (e : Vel d) := by module
      simp only [H, postVel_zero, postVelStar_zero, h₀, hinc, htrans]
    · rw [indicator_of_notMem (fun h ↦ he (hsign.mp h)), show A u e = 0 from ite_eq_right he]
  rw [h₁, lintegral_lintegral_swap ?_]
  · apply lintegral_congr
    intro e
    have he := norm_eq_of_mem_sphere e
    have hpair : Measurable (fun u : Vel d ↦ (u, (e : Vel d))) :=
      measurable_id.prodMk measurable_const
    have hMe : Measurable fun u : Vel d ↦ A u e := by
      have h := hA.comp hpair
      simpa only [Function.comp_def] using h
    rw [← lintegral_neg_eq_self (fun u : Vel d ↦ A u e)]
    have hMe' : Measurable fun u : Vel d ↦ A (-u) e := hMe.comp measurable_neg
    rw [PDEResLib.lintegral_eq_lintegral_unitAxis he hMe']
    let Y := (ℝ ∙ (e : Vel d))ᗮ
    have hp (t : ℝ) (y : Y) : p (-(t • (e : Vel d) + ↑y)) e = t := by
      have ho : ⟪(y : Vel d), (e : Vel d)⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
      simp [p, inner_neg_left, inner_add_left, real_inner_smul_left,
        he, ho]
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (s := Ioi (0 : ℝ)) ht]
      apply lintegral_congr
      intro y
      unfold A G
      rw [hp, ite_eq_left ht, norm_neg, neg_neg, add_sub_cancel_left]
    · rw [indicator_of_notMem (s := Ioi (0 : ℝ)) ht]
      have hz (y : Y) : A (-(t • (e : Vel d) + ↑y)) e = 0 := by
        unfold A
        rw [hp, ite_eq_right ht]
      simp only [hz, lintegral_zero]
  · exact (hA.comp
      (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))).aemeasurable

/-- The velocities of a collision written as translates of the post-collisional velocities of `u`
and `0`. -/
private theorem incoming_collision_shift (v u : Vel d) (σ : sphere (0 : Vel d) 1) :
    ((v - u, postVel v (v - u) σ, postVelStar v (v - u) σ) : Vel d × Vel d × Vel d) =
      (v + -postVelStar u 0 σ + -postVel u 0 σ, v + -postVelStar u 0 σ, v + -postVel u 0 σ) := by
  have h : v - (v - u) = u := by abel
  have h₁ := postVel_sub_self_eq_neg v (v - u) σ
  have h₂ := sub_postVelStar v (v - u) σ
  rw [h] at h₁ h₂
  have hvp : postVel v (v - u) σ = v + -postVelStar u 0 σ := by
    rw [← h₁]
    abel
  have hvsp : postVelStar v (v - u) σ = v + -postVel u 0 σ := by
    rw [← h₂]
    abel
  have hsum : v - u = v + -postVelStar u 0 σ + -postVel u 0 σ := by
    have hs : postVel u 0 σ + postVelStar u 0 σ = u := by
      simpa only [add_zero] using postVel_add_postVelStar u 0 σ
    calc
      v - u = v - (postVel u 0 σ + postVelStar u 0 σ) := congrArg (v - ·) hs.symm
      _ = _ := by abel
  exact Prod.ext hsum (Prod.ext hvp hvsp)

/-- Fixed-incoming-velocity form of the Carleman representation, for
arbitrary measurable nonnegative tests on the incoming partner and both
outgoing velocities. -/
theorem lintegral_collision_eq_lintegral_orthogonal (hd : 2 ≤ d) (v : Vel d)
    {F : Vel d × Vel d × Vel d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ vs : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
      F (vs, postVel v vs σ, postVelStar v vs σ) ∂sphereMeasure d) =
      ∫⁻ e : sphere (0 : Vel d) 1, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : (ℝ ∙ (e : Vel d))ᗮ,
        ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * (t / ‖t • (e : Vel d) + ↑y‖) ^ (d - 2)) *
          F (v + t • (e : Vel d) + ↑y, v + t • (e : Vel d), v + ↑y))
            ∂sphereMeasure d := by
  let G (p : Vel d × Vel d) := F (v + p.1 + p.2, v + p.1, v + p.2)
  have hp : Measurable (fun p : Vel d × Vel d ↦ (v + p.1 + p.2, v + p.1, v + p.2)) := by
    fun_prop
  have hG : Measurable G := by
    have h := hF.comp hp
    simpa only [Function.comp_def, G] using h
  have hshift : (∫⁻ vs : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
      F (vs, postVel v vs σ, postVelStar v vs σ) ∂sphereMeasure d) =
      ∫⁻ u : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
        G (-postVelStar u 0 σ, -postVel u 0 σ) ∂sphereMeasure d := by
    rw [← lintegral_sub_left_eq_self (fun vs : Vel d ↦ ∫⁻ σ : sphere (0 : Vel d) 1,
      F (vs, postVel v vs σ, postVelStar v vs σ) ∂sphereMeasure d) v]
    exact lintegral_congr fun u ↦ lintegral_congr fun σ ↦
      congrArg F (incoming_collision_shift v u σ)
  rw [hshift]
  exact lintegral_collisionDisplacements_eq_lintegral_orthogonal hd hG

/-- The Carleman representation with a measurable collision kernel. The
kinetic argument is `‖t e + y‖`, and the angular argument is the difference
of the squared transverse and longitudinal lengths divided by the squared
relative speed. -/
theorem lintegral_kernel_mul_eq_lintegral_orthogonal (hd : 2 ≤ d)
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang) (v : Vel d)
    {F : Vel d × Vel d × Vel d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ vs : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ) *
      F (vs, postVel v vs σ, postVelStar v vs σ) ∂sphereMeasure d) =
      ∫⁻ e : sphere (0 : Vel d) 1, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : (ℝ ∙ (e : Vel d))ᗮ,
        ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * (t / ‖t • (e : Vel d) + ↑y‖) ^ (d - 2)) *
          (ENNReal.ofReal (K.kin ‖t • (e : Vel d) + ↑y‖ *
            K.ang ((‖(y : Vel d)‖ ^ 2 - ‖t • (e : Vel d)‖ ^ 2) /
              ‖t • (e : Vel d) + ↑y‖ ^ 2)) *
            F (v + t • (e : Vel d) + ↑y, v + t • (e : Vel d), v + ↑y))) ∂sphereMeasure d := by
  let G (p : Vel d × Vel d × Vel d) := ENNReal.ofReal (K.kin ‖v - p.1‖ *
    K.ang ((‖p.1 - p.2.1‖ ^ 2 - ‖p.2.1 - v‖ ^ 2) / ‖v - p.1‖ ^ 2)) * F p
  have hG : Measurable G := by
    unfold G
    exact ((hk.comp (by fun_prop)).mul (hb.comp (by fun_prop))).ennreal_ofReal.mul hF
  refine Eq.trans ?_ ((lintegral_collision_eq_lintegral_orthogonal hd v hG).trans ?_)
  · apply lintegral_congr
    intro vs
    apply lintegral_congr
    intro σ
    have hj := (collisionDisplacements_sq (v := v) (vs := vs) (norm_eq_of_mem_sphere σ)).2
    simp only [G, CollisionKernel.B]
    rw [← hj]
    congr 3
    by_cases h : ‖v - vs‖ = 0
    · simp [h]
    · field_simp
  · apply lintegral_congr
    intro e
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t _
    apply lintegral_congr
    intro y
    have hv : v - (v + t • (e : Vel d) + ↑y) = -(t • (e : Vel d) + ↑y) := by abel
    simp only [G, add_sub_cancel_left, hv, norm_neg]

end KineticTheory.Boltzmann
