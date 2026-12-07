import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.DirichletForm

/-! # Angular limits of collision energies -/

open MeasureTheory Filter Metric PDEResLib
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}
/-- An ordered pair of velocities. -/
local notation "P" => Vel d × Vel d
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-- The angular cutoff drops a measurable subset of the original collision
measure. -/
theorem collisionMeasure_angularTruncation_le (K : CollisionKernel d) (ε : ℝ) :
    (K.angularTruncation ε).collisionMeasure ≤ K.collisionMeasure := by
  unfold CollisionKernel.collisionMeasure
  refine withDensity_mono (Eventually.of_forall fun x => ?_)
  dsimp only [CollisionKernel.B, CollisionKernel.angularTruncation, angularTruncation]
  split_ifs
  · exact le_rfl
  · simp

/-- Collision-pair energies that vanish at zero scattering pass to the
non-cutoff limit by Fatou's lemma. -/
theorem lintegral_collisionPair_le_of_angularTruncation_le
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    {F : P × P → ℝ≥0∞} (hF : Measurable F) (hzero : ∀ p : P, F (p, p) = 0)
    {M : ℝ≥0∞}
    (hM : ∀ ε > (0 : ℝ),
      (∫⁻ x : Z, F (collisionPair x) ∂(K.angularTruncation ε).collisionMeasure) ≤ M) :
    (∫⁻ x : Z, F (collisionPair x) ∂K.collisionMeasure) ≤ M := by
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure d)
  let ε (n : ℕ) := ((n : ℝ) + 1)⁻¹
  let A (J : CollisionKernel d) (x : Z) :=
    ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) * F (collisionPair x)
  let U (n : ℕ) := A (K.angularTruncation (ε n))
  have hA (J : CollisionKernel d) (hj : Measurable J.kin) (ha : Measurable J.ang) :
      Measurable (A J) :=
    (J.measurable_B_comp hj ha (by fun_prop) (by fun_prop)).ennreal_ofReal.mul
      (hF.comp continuous_collisionPair.measurable)
  have hform (J : CollisionKernel d) (hj : Measurable J.kin) (ha : Measurable J.ang) :
      (∫⁻ x : Z, F (collisionPair x) ∂J.collisionMeasure) = ∫⁻ x, A J x ∂ν := by
    apply lintegral_withDensity_eq_lintegral_mul _
    · exact (J.measurable_B_comp hj ha (by fun_prop) (by fun_prop)).ennreal_ofReal
    · exact hF.comp continuous_collisionPair.measurable
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have heq (x : Z) : (fun n => U n x) =ᶠ[atTop] fun _ : ℕ => A K x := by
    let z := x.1.1 - x.1.2
    let t := ⟪z, (x.2 : Vel d)⟫ / ‖z‖
    by_cases hpos : 0 < Real.arccos t
    · filter_upwards [hε.eventually (eventually_lt_nhds hpos)] with n hn
      change ε n < Real.arccos
        (⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖) at hn
      simp only [U, A, CollisionKernel.B, CollisionKernel.angularTruncation, angularTruncation,
        if_pos hn]
    · have ht : t = 1 := (abs_le.mp (abs_inner_div_norm_le_one z
        (norm_eq_of_mem_sphere x.2))).2.antisymm
        (Real.arccos_eq_zero.mp ((Real.arccos_nonneg _).antisymm' (le_of_not_gt hpos)))
      have hsq : ‖postVelStar z 0 x.2‖ ^ 2 = 0 := by
        rw [norm_postVelStar_zero_sq_eq _ (norm_eq_of_mem_sphere x.2)]
        change ‖z‖ ^ 2 * (1 - t) / 2 = 0
        rw [ht, sub_self, mul_zero, zero_div]
      have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hv : postVel x.1.1 x.1.2 x.2 = x.1.1 := by
        have he := postVel_sub_self_eq_neg x.1.1 x.1.2 (x.2 : Vel d)
        rwa [show x.1.1 - x.1.2 = z from rfl, hz, neg_zero, sub_eq_zero] at he
      have hw : postVelStar x.1.1 x.1.2 x.2 = x.1.2 := by
        have he := postVel_add_postVelStar x.1.1 x.1.2 (x.2 : Vel d)
        rw [hv] at he
        exact add_left_cancel he
      exact Eventually.of_forall fun n => by simp [U, A, collisionPair, hv, hw, hzero]
  have hlim (x : Z) : liminf (fun n => U n x) atTop = A K x :=
    (tendsto_const_nhds.congr' (heq x).symm).liminf_eq
  rw [hform K hk hb]
  calc
    _ = ∫⁻ x, liminf (fun n => U n x) atTop ∂ν := lintegral_congr fun x => (hlim x).symm
    _ ≤ liminf (fun n => ∫⁻ x, U n x ∂ν) atTop :=
      lintegral_liminf_le (fun n => hA _ hk (K.measurable_angularTruncation_ang hb _))
    _ ≤ M := by
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
      rw [← hform (K.angularTruncation (ε n)) hk (K.measurable_angularTruncation_ang hb _)]
      exact hM _ (by dsimp [ε]; positivity)

/-- Remove a uniform positive angular cutoff from a bound for the
single-particle Dirichlet form. -/
theorem particleDirichletForm_le_of_angularTruncation_le
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    {g : Vel d → ℝ} (hg : Measurable g) {M : ℝ≥0∞}
    (hM : ∀ ε > (0 : ℝ), particleDirichletForm (K.angularTruncation ε) g ≤ M) :
    particleDirichletForm K g ≤ M := by
  unfold particleDirichletForm at hM ⊢
  have htwo : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [ENNReal.mul_div_cancel (by norm_num) (by finiteness)]
  have hh := lintegral_collisionPair_le_of_angularTruncation_le K hk hb
    ((measurable_particleTestDifference hg).pow_const 2).ennreal_ofReal
    (fun p => by simp [particleTestDifference]) (M := 2 * M) (fun ε hε => by
      have h := mul_le_mul_right (hM ε hε) 2
      simpa only [← mul_assoc, htwo, one_mul] using h)
  have h := mul_le_mul_right hh ((1 : ℝ≥0∞) / 2)
  simpa only [← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞) 2, htwo, one_mul] using h

end KineticTheory.Boltzmann
