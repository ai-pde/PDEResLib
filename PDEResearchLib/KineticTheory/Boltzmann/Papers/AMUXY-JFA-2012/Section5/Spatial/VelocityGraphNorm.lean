import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.SpatialCollisionPairing
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# The integrated norm of a velocity graph field

A phase field `g` with finite `L²` norm and finite integrated collision energy has, at almost every
position `x`, a velocity section `g(x, ·)` in the velocity graph `L²_v ∩ D_v`. This file shows that
the squared norm of the field of sections in `L²(ℝ³_x; L²_v ∩ D_v)` is `‖g‖²_{L²} + ‖g‖²_{X⁰}`.

## Main results

* `eLpNorm_velocitySlice_sq`: the norm identity.
* `memLp_velocitySlice_of_energy`: the field of sections is square integrable.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3

/-- The velocity graph sections record the ordinary L² norm and the
collision energy without changing either of their spatial integrals. -/
theorem eLpNorm_velocitySlice_sq {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hfD : sliceDissipation K f ≠ ⊤) :
    eLpNorm (velocitySlice K f) 2 volume ^ 2 =
      eLpNorm f 2 volume ^ 2 + sliceDissipation K f := by
  have hL := ae_velocitySliceL2_sq hf hf₂ hfD
  have hD := ae_velocitySliceDissipation_sq hf hf₂ hfD
  have h (x : V) : ‖velocitySlice K f x‖ₑ ^ 2 =
      velocitySliceL2 K f x ^ 2 + velocitySliceDissipation K f x ^ 2 := by
    simp only [velocitySliceL2, velocitySliceDissipation, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact congrArg ENNReal.ofReal (WithLp.prod_norm_sq_eq_of_L2 (velocitySlice K f x).val)
  rw [eLpNorm_two_sq, eLpNorm_two_sq]
  calc
    _ = ∫⁻ x : V, (∫⁻ v : V, ‖f (x, v)‖ₑ ^ 2) +
        nonIsotropicEnergy K (fun v => f (x, v)) := by
      apply lintegral_congr_ae
      filter_upwards [hL, hD] with x hx hx'
      rw [h, hx, hx']
    _ = _ := by
      have hM := hf.enorm.pow_const (2 : ℕ)
      rw [lintegral_add_left hM.lintegral_prod_right', ← lintegral_prod _ hM.aemeasurable]
      rfl

/-- Square-integrable ordinary and collision coordinates give a
square-integrable field of velocity graph sections. -/
theorem memLp_velocitySlice_of_energy {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hfD : sliceDissipation K f ≠ ⊤) :
    MemLp (velocitySlice K f) 2 volume := by
  refine ⟨aestronglyMeasurable_phaseVelocitySlice hf hf₂ hfD, lt_top_iff_ne_top.mpr ?_⟩
  intro he
  have h := eLpNorm_velocitySlice_sq hf hf₂ hfD
  rw [he, ENNReal.top_pow two_ne_zero] at h
  exact (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hf₂.eLpNorm_ne_top, hfD⟩) h.symm

end KineticTheory.Boltzmann.AMUXY.JFA
