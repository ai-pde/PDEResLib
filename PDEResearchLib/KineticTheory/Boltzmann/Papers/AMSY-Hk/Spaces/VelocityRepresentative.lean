import PDEResearchLib.Toolkit.MeasureTheory.L2ProductConvergence
import PDEResearchLib.Toolkit.MeasureTheory.LpComplexification
import PDEResearchLib.KineticTheory.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Real

/-! # The velocity representative of weighted order-zero distributions -/

open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Local notation for `fun w => WeightedBesselPotentialSpace (Vel 3) ℂ 0 w 2`. -/
local notation "H₀" => fun w => WeightedBesselPotentialSpace (Vel 3) ℂ 0 w 2

/-- Undo the velocity weight on the order-zero (L²) representative. -/
def velocityRepresentative {w : ℝ} (u : H₀ w) (v : Vel 3) : ℂ :=
  bracketWeight (-w) v *
    BesselPotentialSpace.besselLp u.toBessel v

/-- Restoring the weight gives the (L²) function used in the weighted norm. -/
theorem bracketWeight_mul_velocityRepresentative {w : ℝ} (u : H₀ w) (v : Vel 3) :
    bracketWeight w v * velocityRepresentative u v =
      BesselPotentialSpace.besselLp u.toBessel v := by
  have h := congrFun (bracketWeight_mul_bracketWeight (E := Vel 3) w (-w)) v
  simp only [Pi.mul_apply, add_neg_cancel, bracketWeight_zero] at h
  rw [velocityRepresentative, ← mul_assoc, h, one_mul]

/-- The map `fun v => bracketWeight w v * velocityRepresentative u v` belongs to $L^2$ with
respect to `volume`. -/
theorem memLp_bracketWeight_velocityRepresentative {w : ℝ} (u : H₀ w) :
    MemLp (fun v => bracketWeight w v *
      velocityRepresentative u v) 2 volume := by
  simp_rw [bracketWeight_mul_velocityRepresentative]
  exact Lp.memLp _

/-- Pairing the weighted distribution with a Schwartz test is integration of the
velocity representative. -/
theorem toDistribution_apply_eq_integral_velocityRepresentative {w : ℝ} (u : H₀ w)
    (φ : 𝓢(Vel 3, ℂ)) :
    u.toDistribution φ = ∫ v, φ v * velocityRepresentative u v := by
  have hu : u.toDistribution =
      TemperedDistribution.smulLeftCLM ℂ (bracketWeight (-w))
        (BesselPotentialSpace.besselLp u.toBessel : 𝓢'(Vel 3, ℂ)) := by
    rw [← BesselPotentialSpace.toDistribution_eq_besselLp_of_zero,
      ← WeightedBesselPotentialSpace.toDistribution_ofBessel,
      WeightedBesselPotentialSpace.ofBessel_toBessel]
  rw [hu, TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_bracketWeight _)]
  simp only [velocityRepresentative, smul_eq_mul]
  ring

/-- The order-zero representative respects addition almost everywhere. -/
theorem velocityRepresentative_add {w : ℝ} (u v : H₀ w) :
    velocityRepresentative (u + v) =ᵐ[volume] fun x =>
      velocityRepresentative u x + velocityRepresentative v x := by
  let L := (WeightedBesselPotentialSpace.toBesselₗᵢ (Vel 3) ℂ 0 w 2).trans
    (BesselPotentialSpace.besselLpₗᵢ (Vel 3) ℂ 0 2)
  have h : BesselPotentialSpace.besselLp (u + v).toBessel = L u + L v := L.map_add u v
  filter_upwards [Lp.coeFn_add (L u) (L v)] with x hx
  unfold velocityRepresentative
  rw [h, hx, Pi.add_apply, mul_add]
  rfl

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)

/-- Restoring the velocity weight and taking real parts is a contraction
from the order-zero weighted space to ordinary real L². -/
def weightedVelocityReal (w : ℝ) : H₀ w →L[ℝ] L :=
  LpComplexification.reLp.comp (((WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ 0 w 2).trans
    (BesselPotentialSpace.besselLpₗᵢ V ℂ 0 2)).toLinearIsometry.toContinuousLinearMap
      |>.restrictScalars ℝ)

/-- The norm of `weightedVelocityReal w` is bounded above by `1`. -/
theorem norm_weightedVelocityReal_le (w : ℝ) : ‖weightedVelocityReal w‖ ≤ 1 := by
  refine (weightedVelocityReal w).opNorm_le_bound zero_le_one (fun u => ?_)
  rw [one_mul]
  let I := (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ 0 w 2).trans
    (BesselPotentialSpace.besselLpₗᵢ V ℂ 0 2)
  change ‖LpComplexification.reLp (I u)‖ ≤ ‖u‖
  exact (LpComplexification.norm_reLp_le (I u)).trans_eq (I.norm_map u)

/-- `(weightedVelocityReal w u : V → ℝ)` agrees with the map `fun v => bracket v ^ w *
(velocityRepresentative u v).re` almost everywhere with respect to `volume`. -/
theorem ae_weightedVelocityReal (w : ℝ) (u : H₀ w) :
    (weightedVelocityReal w u : V → ℝ) =ᵐ[volume]
      fun v => bracket v ^ w * (velocityRepresentative u v).re := by
  filter_upwards [LpComplexification.coeFn_reLp (BesselPotentialSpace.besselLp u.toBessel)]
    with v hv
  rw [show weightedVelocityReal w u v = _ from hv]
  rw [← bracketWeight_mul_velocityRepresentative u v, bracketWeight_eq, Complex.re_ofReal_mul]

/-- The velocity L² profile used in (3.14), expressed as a norm on the
weighted velocity representation. -/
theorem norm_weightedVelocityReal_eq (w : ℝ) (u : H₀ w) :
    ‖weightedVelocityReal w u‖ =
      (eLpNorm (fun v => bracket v ^ w * (velocityRepresentative u v).re) 2 volume).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (ae_weightedVelocityReal w u)]

/-- The order-zero Bessel $L^2$ representative of real data induces a real tempered distribution.
-/
private theorem isReal_besselLp_zero {w : ℝ} (u : H₀ w) (hu : u.toDistribution.IsReal) :
    ((BesselPotentialSpace.besselLp u.toBessel : Lp ℂ 2 (volume : Measure V)) :
      𝓢'(V, ℂ)).IsReal := by
  rw [← BesselPotentialSpace.toDistribution_eq_besselLp_of_zero,
    WeightedBesselPotentialSpace.toDistribution_toBessel]
  intro φ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply]
  rw [← hu (SchwartzMap.smulLeftCLM ℂ (bracketWeight w) φ)]
  congr 1
  ext v
  simp only [SchwartzMap.conjCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight w),
    bracketWeight_eq, smul_eq_mul, map_mul, Complex.conj_ofReal]

/-- The velocity representative of a real weighted distribution is
real almost everywhere. -/
theorem ae_velocityRepresentative_im_eq_zero {w : ℝ} (u : H₀ w)
    (hu : u.toDistribution.IsReal) : ∀ᵐ v ∂volume, (velocityRepresentative u v).im = 0 := by
  let F := BesselPotentialSpace.besselLp u.toBessel
  have hr : ∀ᵐ v : V ∂volume, (F v).im = 0 :=
    (TemperedDistribution.isReal_lp_iff F).1 (isReal_besselLp_zero u hu)
  filter_upwards [hr] with v hv
  rw [velocityRepresentative, bracketWeight_eq, Complex.im_ofReal_mul]
  change _ * (F v).im = _
  rw [hv, mul_zero]

/-- If `0 ≤ s`, then `(WeightedBesselPotentialSpace.inclusion ℂ hs u).toBessel` equals
`BesselPotentialSpace.inclusion ℂ hs u.toBessel`. -/
private theorem inclusion_toBessel {s w : ℝ} (hs : 0 ≤ s)
    (u : WeightedBesselPotentialSpace V ℂ s w 2) :
    (WeightedBesselPotentialSpace.inclusion ℂ hs u).toBessel =
      BesselPotentialSpace.inclusion ℂ hs u.toBessel := by
  apply BesselPotentialSpace.toDistribution_injective
  rw [WeightedBesselPotentialSpace.toDistribution_toBessel,
    WeightedBesselPotentialSpace.toDistribution_inclusion,
    BesselPotentialSpace.toDistribution_inclusion,
    WeightedBesselPotentialSpace.toDistribution_toBessel]

/-- The order-zero velocity representative realizes a real weighted
Sobolev input in the weighted (L^2) coordinate. -/
theorem ae_toL2_toBessel_eq_weighted_velocityRepresentative {s w : ℝ} (hs : 0 ≤ s)
    (u : WeightedBesselPotentialSpace V ℂ s w 2) (hu : u.toDistribution.IsReal) :
    let z := WeightedBesselPotentialSpace.inclusion ℂ hs u
    (BesselPotentialSpace.toL2 ℂ hs u.toBessel : V → ℂ) =ᵐ[volume]
      (fun v => (bracket v ^ w * (velocityRepresentative z v).re : ℝ)) := by
  intro z
  have hz : z.toDistribution.IsReal := by
    rwa [show z.toDistribution = u.toDistribution from
      WeightedBesselPotentialSpace.toDistribution_inclusion hs u]
  rw [BesselPotentialSpace.toL2_apply, ← inclusion_toBessel hs u]
  filter_upwards [ae_velocityRepresentative_im_eq_zero z hz] with v hv
  rw [← bracketWeight_mul_velocityRepresentative z v, bracketWeight_eq, Complex.ofReal_mul]
  congr 1
  exact Complex.ext rfl hv

/-- On the real subspace, restoring the weight preserves the norm. -/
theorem norm_weightedVelocityReal_of_isReal {w : ℝ} (u : H₀ w)
    (hu : u.toDistribution.IsReal) : ‖weightedVelocityReal w u‖ = ‖u‖ := by
  let F := BesselPotentialSpace.besselLp u.toBessel
  have hr : ∀ᵐ v : V ∂volume, (F v).im = 0 :=
    (TemperedDistribution.isReal_lp_iff F).1 (isReal_besselLp_zero u hu)
  have he : LpComplexification.ofRealLp (weightedVelocityReal w u) = F := by
    apply Lp.ext
    filter_upwards [LpComplexification.coeFn_ofRealLp (weightedVelocityReal w u),
      LpComplexification.coeFn_reLp F, hr] with v ha hb hc
    change LpComplexification.ofRealLp (weightedVelocityReal w u) v = F v
    rw [ha]
    change ((LpComplexification.reLp F v : ℝ) : ℂ) = _
    rw [hb]
    exact Complex.ext rfl hc.symm
  rw [← LpComplexification.norm_ofRealLp, he]
  exact ((WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ 0 w 2).trans
    (BesselPotentialSpace.besselLpₗᵢ V ℂ 0 2)).norm_map u

/-- The velocity profile is square-integrable in the outer variable,
with the weighted phase-space norm as an upper bound. -/
theorem memLp_velocity_profile {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {w : ℝ} (u : Lp (H₀ w) 2 ν) :
    let p (x : X) := (eLpNorm (fun v => bracket v ^ w * (velocityRepresentative (u x) v).re)
      2 volume).toReal
    MemLp p 2 ν ∧ (eLpNorm p 2 ν).toReal ≤ ‖u‖ := by
  intro p
  let J := weightedVelocityReal w
  let U := J.compLpL 2 ν u
  have h : (fun x => ‖U x‖) =ᵐ[ν] p := by
    filter_upwards [J.coeFn_compLpL u] with x hx
    rw [hx]
    exact norm_weightedVelocityReal_eq w (u x)
  refine ⟨(Lp.memLp U).norm.ae_eq h, ?_⟩
  rw [← eLpNorm_congr_ae h, eLpNorm_norm, ← Lp.norm_def]
  exact (J.norm_compLp_le u).trans
    ((mul_le_mul_of_nonneg_right (norm_weightedVelocityReal_le w) (norm_nonneg u)).trans_eq
      (one_mul _))

/-- For a real phase field the squared velocity profile integrates to the
square of the weighted phase norm. -/
theorem integral_sq_velocity_profile_of_isReal {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {w : ℝ} (u : Lp (H₀ w) 2 ν)
    (hu : ∀ᵐ x ∂ν, (u x).toDistribution.IsReal) :
    let p (x : X) := (eLpNorm (fun v => bracket v ^ w * (velocityRepresentative (u x) v).re)
      2 volume).toReal
    (∫ x, p x ^ 2 ∂ν) = ‖u‖ ^ 2 := by
  intro p
  have h : (fun x => ‖u x‖) =ᵐ[ν] p := hu.mono fun x hx =>
    (norm_weightedVelocityReal_of_isReal (u x) hx).symm.trans
      (norm_weightedVelocityReal_eq w (u x))
  rw [Lp.norm_def, ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two (Lp.memLp u)]
  exact integral_congr_ae (h.mono fun x hx => congrArg (· ^ (2 : ℕ)) hx.symm)

/-- Equal order-zero distributions have the same velocity representative,
even when they are realized with different velocity weights. -/
theorem velocityRepresentative_congr {a b : ℝ} (u : H₀ a) (v : H₀ b)
    (h : u.toDistribution = v.toDistribution) :
    velocityRepresentative u =ᵐ[volume] velocityRepresentative v := by
  have he : TemperedDistribution.smulLeftCLM ℂ (bracketWeight (b - a))
      (BesselPotentialSpace.besselLp u.toBessel : 𝓢'(V, ℂ)) =
      (BesselPotentialSpace.besselLp v.toBessel : 𝓢'(V, ℂ)) := by
    rw [← BesselPotentialSpace.toDistribution_eq_besselLp_of_zero,
      ← BesselPotentialSpace.toDistribution_eq_besselLp_of_zero,
      WeightedBesselPotentialSpace.toDistribution_toBessel,
      WeightedBesselPotentialSpace.toDistribution_toBessel,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        (hasTemperateGrowth_bracketWeight _) (hasTemperateGrowth_bracketWeight _),
      bracketWeight_mul_bracketWeight, show a + (b - a) = b by ring, h]
  have hv := ae_eq_smul_of_smulLeftCLM_toTemperedDistribution_eq
    (hasTemperateGrowth_bracketWeight (b - a)) he
  filter_upwards [hv] with z hz
  unfold velocityRepresentative
  rw [hz, smul_eq_mul, ← mul_assoc]
  have hm := congrFun (bracketWeight_mul_bracketWeight (E := V) (-b) (b - a)) z
  change bracketWeight (-b) z * bracketWeight (b - a) z = _ at hm
  rw [hm, show -b + (b - a) = -a by ring]

/-- `velocityRepresentative u` is measurable. -/
theorem measurable_velocityRepresentative {w : ℝ} (u : H₀ w) :
    Measurable (velocityRepresentative u) := by
  unfold velocityRepresentative
  simp_rw [bracketWeight_eq]
  exact (Complex.continuous_ofReal.measurable.comp (continuous_bracket_rpow _).measurable).mul
    (Lp.stronglyMeasurable (BesselPotentialSpace.besselLp u.toBessel)).measurable

end KineticTheory.Boltzmann.AMSY
