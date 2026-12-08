import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.VelocityGraphNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.TestLinearity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.PlainCollisionGraph
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The linear map taking the spatial graph to its velocity sections

This file packages the passage from a phase graph element to its field of velocity sections as a
linear isometry `plainGraphSections` from the plain phase collision graph into
`L²(ℝ³_x; L²_v ∩ D_v)`. The velocity forms of Theorem 1.2 and Lemma 2.15 are then integrated in
position by composing with it.

## Main results

* `plainGraphSections`: the linear isometry.
* `plainGraphSections_ae`: it agrees almost everywhere with the velocity sections.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "P" => PlainCollisionGraph
local notation "X" => fun K => Lp (VelocityDissipationSpace K) 2 (volume : Measure V)

/-- The representative of a plain graph element is square integrable. -/
private theorem plain_field_memLp {K : CollisionKernel 3} (u : P K) :
    MemLp u.toEnergy.representative 2 volume := by
  rw [← plainCollisionGraph_component_eq u plainZeroIndex]
  exact Lp.memLp _

/-- The representative of a plain graph element has finite integrated collision energy. -/
private theorem plain_field_energy_finite {K : CollisionKernel 3} (u : P K) :
    sliceDissipation K u.toEnergy.representative ≠ ⊤ := by
  rw [sliceDissipation_plainRepresentative]
  finiteness

/-- The field of velocity sections of a plain graph element is square integrable. -/
private theorem plain_section_memLp {K : CollisionKernel 3} (u : P K) :
    MemLp (velocitySlice K u.toEnergy.representative) 2 volume :=
  memLp_velocitySlice_of_energy (measurable_plainRepresentative u) (plain_field_memLp u)
    (plain_field_energy_finite u)

/-- The field of velocity sections as an element of `L²(ℝ³_x; L²_v ∩ D_v)`. -/
private def plainSection {K : CollisionKernel 3} (u : P K) : X K :=
  (plain_section_memLp u).toLp _

/-- The `L²` element `plainSection u` agrees almost everywhere with the velocity sections. -/
private theorem plainSection_ae {K : CollisionKernel 3} (u : P K) :
    ⇑(plainSection u) =ᵐ[volume] velocitySlice K u.toEnergy.representative :=
  (plain_section_memLp u).coeFn_toLp

/-- `plainSection` respects differences. -/
private theorem plainSection_sub {K : CollisionKernel 3} (u v : P K) :
    plainSection (u - v) = plainSection u - plainSection v := by
  have he : (u - v).toEnergy.representative =ᵐ[volume]
      u.toEnergy.representative - v.toEnergy.representative := by
    simp only [← plainCollisionGraph_component_eq _ plainZeroIndex]
    exact Lp.coeFn_sub _ _
  have hd := ae_velocitySlice_sub (measurable_plainRepresentative u)
    (measurable_plainRepresentative v) (plain_field_memLp u) (plain_field_memLp v)
    (plain_field_energy_finite u) (plain_field_energy_finite v)
  have hS := ae_velocitySlice_congr_ae (measurable_plainRepresentative (u - v))
    ((measurable_plainRepresentative u).sub (measurable_plainRepresentative v))
    (plain_field_memLp _) (plain_field_energy_finite _) he
  apply Lp.ext
  filter_upwards [plainSection_ae (u - v), plainSection_ae u, plainSection_ae v,
    hS, hd, Lp.coeFn_sub (plainSection u) (plainSection v)] with x hx hu hv hs hd' hsub
  rw [hx, hs, hd', hsub]
  change _ = plainSection u x - plainSection v x
  rw [hu, hv]

/-- `plainSection` preserves the norm. -/
private theorem norm_plainSection {K : CollisionKernel 3} (u : P K) : ‖plainSection u‖ = ‖u‖ := by
  have h := eLpNorm_velocitySlice_sq (measurable_plainRepresentative u)
    (plain_field_memLp u) (plain_field_energy_finite u)
  rw [← eLpNorm_congr_ae (plainSection_ae u), ← Lp.enorm_def,
    sliceDissipation_plainRepresentative, ← plainCollisionGraph_component_eq u plainZeroIndex,
    ← Lp.enorm_def] at h
  have hsum (a : PhaseDerivativeIndex (derivativeOrders 0 0) → ℝ) :
      ∑ i, a i = a plainZeroIndex := by
    refine Finset.sum_eq_single plainZeroIndex (fun i _ hi => False.elim (hi ?_)) (by simp)
    exact Subtype.ext (eq_zero_of_mem_zeroDerivativeOrders i.property)
  have hreal := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_pow, toReal_enorm,
    ENNReal.toReal_add (ENNReal.pow_ne_top enorm_ne_top) (ENNReal.pow_ne_top enorm_ne_top)] at hreal
  have hnorm : ‖u‖ ^ 2 = ‖u.toEnergy.components plainZeroIndex‖ ^ 2 +
      ‖u.coordinates.snd plainZeroIndex‖ ^ 2 := by
    change ‖u.coordinates‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖u.toEnergy‖ ^ 2 + ‖u.coordinates.snd‖ ^ 2 = _
    rw [u.toEnergy.norm_sq, PiLp.norm_sq_eq_of_L2, hsum, hsum]
  have hSq : ‖plainSection u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← toReal_enorm (plainSection u)]
    exact hreal.trans hnorm.symm
  exact (pow_left_inj₀ (norm_nonneg (plainSection u)) (norm_nonneg u) (by decide : 2 ≠ 0)).mp hSq

/-- A norm-preserving map between real normed spaces that respects differences is a real linear
isometry (it is additive, hence `ℚ`-linear, and continuous). -/
private def realLinearIsometryOfSub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hsub : ∀ u v, f (u - v) = f u - f v)
    (hnorm : ∀ u, ‖f u‖ = ‖u‖) : E →ₗᵢ[ℝ] F := by
  let L : E →+ F := {
    toFun := f
    map_zero' := norm_eq_zero.mp ((hnorm 0).trans norm_zero)
    map_add' := fun u v => by
      have h := hsub (u + v) v
      rw [add_sub_cancel_right] at h
      exact eq_add_of_sub_eq h.symm }
  have hI : Isometry L := Isometry.of_dist_eq (fun u v => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hnorm (u - v))
  exact ⟨(L.toRealLinearMap hI.continuous).toLinearMap, hnorm⟩

/-- The ordinary phase graph is isometrically represented by the square-
integrable field of its velocity graph sections. -/
def plainGraphSections (K : CollisionKernel 3) : P K →ₗᵢ[ℝ] X K :=
  realLinearIsometryOfSub (plainSection (K := K)) plainSection_sub norm_plainSection

/-- The isometry `plainGraphSections` agrees almost everywhere with the velocity sections. -/
theorem plainGraphSections_ae {K : CollisionKernel 3} (u : P K) :
    ⇑(plainGraphSections K u) =ᵐ[volume] velocitySlice K u.toEnergy.representative := by
  change ⇑(plainSection u) =ᵐ[volume] _
  exact plainSection_ae u

end KineticTheory.Boltzmann.AMUXY.JFA
