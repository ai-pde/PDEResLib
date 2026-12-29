import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.CollisionEvaluation

/-! # AMUXY JFA 2012 velocity dissipation graph -/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)

/-- The velocity collision vector is a slice of the Phase 1 collision vector. -/
def velocityCollisionVector (f : V → ℝ) (z : Z) : WithLp 2 (ℝ × ℝ) :=
  phaseCollisionVector (f ∘ Prod.snd) (0, z)

/-- If `f` is measurable, then `velocityCollisionVector f` is measurable. -/
theorem measurable_velocityCollisionVector {f : V → ℝ} (h : Measurable f) :
    Measurable (velocityCollisionVector f) :=
  (measurable_phaseCollisionVector (h.comp measurable_snd)).comp
    (measurable_const.prodMk measurable_id)

/-- `velocityCollisionVector f` agrees with `velocityCollisionVector g` almost everywhere with
respect to `K.collisionMeasure`. -/
theorem velocityCollisionVector_congr_ae (K : CollisionKernel 3) {f g : V → ℝ}
    (h : f =ᵐ[volume] g) : velocityCollisionVector f =ᵐ[K.collisionMeasure]
      velocityCollisionVector g := by
  filter_upwards [ae_collision_velocities K h] with z hz
  simp only [velocityCollisionVector, phaseCollisionVector, Function.comp_apply,
    hz.1, hz.2.1, hz.2.2]

/-- `velocityCollisionVector (r • f) z` equals `r • velocityCollisionVector f z`. -/
private theorem velocityCollisionVector_smul (r : ℝ) (f : V → ℝ) (z : Z) :
    velocityCollisionVector (r • f) z = r • velocityCollisionVector f z := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp [velocityCollisionVector, phaseCollisionVector, smul_eq_mul] <;> ring

/-- If `f` is measurable, then `nonIsotropicEnergy K f` equals `eLpNorm (velocityCollisionVector
f) 2 K.collisionMeasure ^ 2`. -/
theorem nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq (K : CollisionKernel 3)
    {f : V → ℝ} (hf : Measurable f) :
    nonIsotropicEnergy K f = eLpNorm (velocityCollisionVector f) 2 K.collisionMeasure ^ 2 := by
  rw [eLpNorm_two_sq (measurable_velocityCollisionVector hf).aestronglyMeasurable]
  exact sliceEnergy_eq_lintegral_collisionVector K (hf.comp measurable_snd) 0

/-- The ambient Hilbert product for the velocity slice of the dissipation
space, with ordinary (L^2_v) as its pivot. -/
abbrev VelocityDissipationProduct (K : CollisionKernel 3) :=
  WithLp 2 (L × Lp (WithLp 2 (ℝ × ℝ)) 2 K.collisionMeasure)

/-- The velocity dissipation domain of the evolution, with the collision
vector as the second coordinate of its graph. -/
def velocityDissipationGraph (K : CollisionKernel 3) :
    Submodule ℝ (VelocityDissipationProduct K) where
  carrier := {p | ⇑p.snd =ᵐ[K.collisionMeasure] velocityCollisionVector p.fst}
  zero_mem' := by
    change ⇑(0 : Lp (WithLp 2 (ℝ × ℝ)) 2 K.collisionMeasure) =ᵐ[K.collisionMeasure]
      velocityCollisionVector (0 : L)
    filter_upwards [Lp.coeFn_zero (WithLp 2 (ℝ × ℝ)) 2 K.collisionMeasure,
      velocityCollisionVector_congr_ae K (Lp.coeFn_zero ℝ 2 (volume : Measure V))] with z hz hw
    rw [hz, hw]
    simp [velocityCollisionVector, phaseCollisionVector]
    rfl
  add_mem' := by
    intro x y hx hy
    change ⇑(x.snd + y.snd) =ᵐ[K.collisionMeasure] velocityCollisionVector (x.fst + y.fst : L)
    have h := velocityCollisionVector_congr_ae K (Lp.coeFn_add x.fst y.fst)
    filter_upwards [Lp.coeFn_add x.snd y.snd, hx, hy, h] with z hz hu hv hw
    rw [hz, Pi.add_apply, hu, hv, hw]
    exact (phaseCollisionVector_add (⇑x.fst ∘ Prod.snd) (⇑y.fst ∘ Prod.snd) (0, z)).symm
  smul_mem' := by
    intro r x hx
    change ⇑(r • x.snd) =ᵐ[K.collisionMeasure] velocityCollisionVector (r • x.fst : L)
    have h := velocityCollisionVector_congr_ae K (Lp.coeFn_smul r x.fst)
    filter_upwards [Lp.coeFn_smul r x.snd, hx, h] with z hz hu hw
    rw [hz, Pi.smul_apply, hu, hw, velocityCollisionVector_smul]

/-- The real velocity dissipation space used for the evolution pairing. -/
abbrev VelocityDissipationSpace (K : CollisionKernel 3) : Type := ↥(velocityDissipationGraph K)

namespace VelocityDissipationSpace

variable {K : CollisionKernel 3}

/-- A sequence converging in both Hilbert coordinates still represents
the collision increments of its limiting velocity field. -/
theorem isClosed_graph (K : CollisionKernel 3) :
    IsClosed (velocityDissipationGraph K : Set (VelocityDissipationProduct K)) := by
  refine IsSeqClosed.isClosed fun u p hu hp ↦ ?_
  have hp₁ := ((WithLp.continuous_fst 2 _ _).tendsto p).comp hp
  obtain ⟨m, hm, hm'⟩ := (tendstoInMeasure_of_tendsto_Lp hp₁).exists_seq_tendsto_ae
  have hp₂ := (((WithLp.continuous_snd 2 _ _).tendsto p).comp hp).comp hm.tendsto_atTop
  obtain ⟨n, hn, hn'⟩ := (tendstoInMeasure_of_tendsto_Lp hp₂).exists_seq_tendsto_ae
  have he : ∀ᵐ z ∂K.collisionMeasure, ∀ k,
      (u (m (n k))).snd z = velocityCollisionVector (u (m (n k))).fst z :=
    ae_all_iff.2 fun k ↦ hu (m (n k))
  filter_upwards [he, hn', ae_collision_velocities K hm'] with z hz h₂ h₁
  let q (v : V) := Real.sqrt (stdMaxwellian 3 v)
  let vPost := postVel z.1.1 z.1.2 z.2
  have hV := h₁.1.comp hn.tendsto_atTop
  have hStar := h₁.2.1.comp hn.tendsto_atTop
  have hPost := h₁.2.2.comp hn.tendsto_atTop
  have hlim : Tendsto (fun k ↦ velocityCollisionVector (u (m (n k))).fst z) atTop
      (𝓝 (velocityCollisionVector p.fst z)) :=
    ((WithLp.prod_continuous_toLp 2 ℝ ℝ).tendsto _).comp
      (((hPost.sub hV).const_mul (q z.1.2)).prodMk_nhds
        (hStar.mul_const (q vPost - q z.1.1)))
  exact tendsto_nhds_unique h₂ (hlim.congr fun k ↦ (hz k).symm)

/-- The velocity dissipation space is complete. -/
instance instCompleteSpace (K : CollisionKernel 3) : CompleteSpace (VelocityDissipationSpace K) :=
  (isClosed_graph K).isComplete.completeSpace_coe

/-- The ordinary (L^2) coordinate of a velocity dissipation vector. -/
def toL2 (u : VelocityDissipationSpace K) : L := u.val.fst

/-- `(u.toL2 : V → ℝ)` is measurable. -/
theorem measurable_toL2 (u : VelocityDissipationSpace K) : Measurable (u.toL2 : V → ℝ) :=
  (Lp.stronglyMeasurable u.toL2).measurable

/-- `nonIsotropicEnergy K (u.toL2 : V → ℝ) ^ (1 / 2 : ℝ)` equals the extended norm of `u.1.snd`.
-/
theorem collisionRoot_eq (u : VelocityDissipationSpace K) :
    nonIsotropicEnergy K (u.toL2 : V → ℝ) ^ (1 / 2 : ℝ) = ‖u.val.snd‖ₑ := by
  rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K u.measurable_toL2,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  rw [Lp.eNorm_def, eLpNorm_congr_ae u.property]
  rfl

/-- `nonIsotropicEnergy K (u.toL2 : V → ℝ)` is finite. -/
theorem finite_dissipation (u : VelocityDissipationSpace K) :
    nonIsotropicEnergy K (u.toL2 : V → ℝ) ≠ ⊤ := by
  intro h
  have hu := u.collisionRoot_eq
  rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at hu
  exact eNorm_ne_top hu.symm

end VelocityDissipationSpace

end KineticTheory.Boltzmann.AMUXY.JFA
