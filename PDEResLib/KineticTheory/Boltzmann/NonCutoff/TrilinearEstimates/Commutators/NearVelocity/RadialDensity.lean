import PDEResLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.SegmentIntegralBounds
import PDEResLib.Toolkit.Calculus.Differentiation.SegmentFTCConvex
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.WeightCommutator

/-! # The angular second moment at a local collision segment point -/

open AffineMap Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1

/-- A local radial weight of order greater than `-3/2` pairs with any `L²`
partner uniformly in the position of its center. -/
private theorem lintegral_local_rpow_mul_le {p : ℝ}
    {F : V → ℝ} (hF : Measurable F) (w : V) :
    (∫⁻ u in closedBall w 1, ‖w - u‖ₑ ^ p * ‖F u‖ₑ) ≤
      (∫⁻ z in ball (0 : V) 2, ‖z‖ₑ ^ (2 * p)) ^ (1 / 2 : ℝ) * eLpNorm F 2 volume := by
  let μ := (volume : Measure V).restrict (ball w 2)
  let q (u : V) := ‖w - u‖ₑ ^ p
  have hq : Measurable q := ((measurable_const.sub measurable_id).enorm.pow_const _)
  have hsub : closedBall w 1 ⊆ ball w 2 := fun u hu =>
    mem_ball.mpr ((mem_closedBall.mp hu).trans_lt (by norm_num))
  refine (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans ?_
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := q) (g := fun u => ‖F u‖ₑ) hq.aemeasurable hF.enorm.aemeasurable
  refine hc.trans ?_
  have hq₂ : (∫⁻ u, q u ^ (2 : ℝ) ∂μ) = ∫⁻ z in ball (0 : V) 2, ‖z‖ₑ ^ (2 * p) := by
    unfold μ
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    rw [← lintegral_add_right_eq_self _ w]
    apply lintegral_congr
    intro u
    have he : u + w ∈ ball w 2 ↔ u ∈ ball (0 : V) 2 := by
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
    by_cases hu : u ∈ ball (0 : V) 2
    · rw [indicator_of_mem hu, indicator_of_mem (he.mpr hu)]
      dsimp only [q]
      rw [show w - (u + w) = -u by abel, enorm_neg, ← ENNReal.rpow_mul, mul_comm p]
    · rw [indicator_of_notMem hu, indicator_of_notMem (fun hu' => hu (he.mp hu'))]
  rw [hq₂]
  apply mul_le_mul_right
  have hroot : (∫⁻ u, ‖F u‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm F 2 μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF.aestronglyMeasurable]
    norm_num
  rw [hroot]
  exact eLpNorm_mono_measure F Measure.restrict_le_self

/-- The local radial weight with both endpoints left as variables. -/
def localRadial (p : ℝ) (w u : V) : ℝ≥0∞ :=
  if dist w u ≤ 1 then ‖w - u‖ₑ ^ p else 0

/-- Measurability of the supported radial weight. -/
theorem measurable_localRadial (p : ℝ) : Measurable (Function.uncurry (localRadial p)) :=
  Measurable.ite (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
    ((measurable_fst.sub measurable_snd).enorm.pow_const _) measurable_const

/-- With the first endpoint fixed, the local radial weight is measurable in the second. -/
theorem measurable_localRadial_left (p : ℝ) (w : V) : Measurable (localRadial p w) :=
  Measurable.ite (measurableSet_le (measurable_const.dist measurable_id) measurable_const)
    ((measurable_const.sub measurable_id).enorm.pow_const _) measurable_const

/-- This symmetric supported factor realizes the corresponding restricted integral. -/
theorem lintegral_localRadial_mul_eq (p : ℝ) (u : V) (r : V → ℝ≥0∞) :
    (∫⁻ w, localRadial p w u * r w) = ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ p * r w := by
  rw [← lintegral_indicator measurableSet_closedBall]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ closedBall u 1
  · rw [indicator_of_mem hw, localRadial, if_pos (mem_closedBall.mp hw)]
  · rw [indicator_of_notMem hw, localRadial, if_neg (fun h => hw (mem_closedBall.mpr h)), zero_mul]

/-- Interchanging the two endpoints leaves the local radial weight unchanged. -/
theorem localRadial_comm (p : ℝ) (u w : V) : localRadial p u w = localRadial p w u := by
  simp only [localRadial, dist_comm u w, ← ofReal_norm, norm_sub_rev u w]

/-- Move the compactly supported radial factor onto the `L²` partner by Tonelli. -/
theorem lintegral_localRadial_mul_partner_le (p : ℝ) {F : V → ℝ}
    (hF : Measurable F) {r : V → ℝ≥0∞} (hr : Measurable r) :
    let D := (∫⁻ z in ball (0 : V) 2, ‖z‖ₑ ^ (2 * p)) ^ (1 / 2 : ℝ)
    (∫⁻ u : V, ‖F u‖ₑ * ∫⁻ w in closedBall u 1, ‖w - u‖ₑ ^ p * r w) ≤
      (D * eLpNorm F 2 volume) * ∫⁻ w, r w := by
  classical
  intro D
  let q := localRadial p
  have hq := measurable_localRadial p
  calc
    _ = ∫⁻ u, ‖F u‖ₑ * ∫⁻ w, q w u * r w := lintegral_congr fun u => by
      rw [lintegral_localRadial_mul_eq]
    _ = ∫⁻ u, ∫⁻ w, q w u * ‖F u‖ₑ * r w := by
      apply lintegral_congr
      intro u
      exact (lintegral_const_mul' _ _ enorm_ne_top).symm.trans
        (lintegral_congr fun w => by ac_rfl)
    _ = ∫⁻ w, (∫⁻ u, q w u * ‖F u‖ₑ) * r w := by
      have hm : Measurable (fun x : V × V => q x.2 x.1 * ‖F x.1‖ₑ * r x.2) :=
        (((hq.comp measurable_swap).mul (hF.enorm.comp measurable_fst)).mul
          (hr.comp measurable_snd))
      exact (lintegral_lintegral_swap hm.aemeasurable).trans (lintegral_congr fun w =>
        lintegral_mul_const _ ((measurable_localRadial_left p w).mul hF.enorm))
    _ ≤ ∫⁻ w, (D * eLpNorm F 2 volume) * r w := by
      apply lintegral_mono
      intro w
      apply mul_le_mul_left
      have he : (∫⁻ u, q w u * ‖F u‖ₑ) = ∫⁻ u, q u w * ‖F u‖ₑ :=
        lintegral_congr fun u => congrArg (· * ‖F u‖ₑ) (localRadial_comm p w u)
      have hrw := lintegral_localRadial_mul_eq p w (fun u => ‖F u‖ₑ)
      have hr' : (∫⁻ u in closedBall w 1, ‖u - w‖ₑ ^ p * ‖F u‖ₑ) =
          ∫⁻ u in closedBall w 1, ‖w - u‖ₑ ^ p * ‖F u‖ₑ :=
        lintegral_congr fun u => by simp only [← ofReal_norm, norm_sub_rev u w]
      exact he.trans_le (hrw.trans_le (hr'.trans_le (lintegral_local_rpow_mul_le (p := p) hF w)))
    _ = _ := by
      rw [lintegral_const_mul _ hr]

/-- The local collision measure density in partner-first coordinates. -/
def localDensity (K : CollisionKernel 3) (γ : ℝ) (x : V × V × S) : ℝ≥0∞ :=
  if ‖x.2.1 - x.1‖ ∈ Ioc 0 1 then
    ENNReal.ofReal (K.ang (⟪x.2.1 - x.1, (x.2.2 : V)⟫ / ‖x.2.1 - x.1‖) * ‖x.2.1 - x.1‖ ^ γ)
  else 0

/-- The local kinetic-angular density is measurable. -/
theorem measurable_localDensity {K : CollisionKernel 3} (hb : Measurable K.ang) (γ : ℝ) :
    Measurable (localDensity K γ) := by
  have hz : Measurable (fun x : V × V × S => x.2.1 - x.1) := by fun_prop
  exact Measurable.ite (hz.norm measurableSet_Ioc)
    (((hb.comp ((hz.inner (by fun_prop)).div hz.norm)).mul (hz.norm.pow_const _)).ennreal_ofReal)
    measurable_const

end KineticTheory.Boltzmann.AMUXY.JFA
