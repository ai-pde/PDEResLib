import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm
import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.CollisionMeasure
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakLimitClosedConvex
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2NormSqIntegral
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.SeparatedTestResiduals

/-! # The negative-part test for the frozen linear equation -/

open MeasureTheory Metric PDEResLib Filter WeakConv
open scoped Topology ENNReal InnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-- The squared negative part has derivative equal to the signed negative
part, with the quadratic remainder needed for its L² energy test. -/
theorem signedNegativePart_sq_remainder_le (a b : ℝ) :
    |(min (a + b) 0) ^ 2 / 2 - (min a 0) ^ 2 / 2 - min a 0 * b| ≤ b ^ 2 / 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total (a + b) 0 with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, show
      (a + b) ^ 2 / 2 - a ^ 2 / 2 - a * b = b ^ 2 / 2 by ring,
      abs_of_nonneg (by positivity)]
  · rw [min_eq_left ha, min_eq_right hb]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a - b)], by nlinarith [sq_nonneg (a + b)]⟩
  · rw [min_eq_right ha, min_eq_left hb]
    have hsq : (-(a + b)) ^ 2 ≤ (-b) ^ 2 :=
      (sq_le_sq₀ (neg_nonneg.mpr hb) (show 0 ≤ -b by linarith)).2 (by linarith)
    simp only [neg_sq] at hsq
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a + b), sq_nonneg b], by nlinarith only [hsq]⟩
  · rw [min_eq_right ha, min_eq_right hb]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero, zero_mul, abs_zero]
    positivity

section L2Energy

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- The absolute value of `min u 0` is bounded above by the absolute value of `u`. -/
private theorem abs_min_zero_le (u : ℝ) : |min u 0| ≤ |u| := by
  rcases le_total u 0 with hu | hu
  · rw [min_eq_left hu]
  · simp [min_eq_right hu]

/-- The map `fun x => min (u x) 0` belongs to $L^2$ with respect to `ν`. -/
private theorem memLp_signedNegativePart (u : Lp ℝ 2 ν) :
    MemLp (fun x => min (u x) 0) 2 ν :=
  (Lp.memLp u).of_le
    ((continuous_id.min continuous_const).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using abs_min_zero_le (u x))

/-- The signed negative part as an element of the real L² space. -/
def signedNegativePartL2 (u : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  (memLp_signedNegativePart u).toLp _

/-- `(signedNegativePartL2 u : X → ℝ)` agrees with the map `fun x => min (u x) 0` almost
everywhere with respect to `ν`. -/
theorem coeFn_signedNegativePartL2 (u : Lp ℝ 2 ν) :
    (signedNegativePartL2 u : X → ℝ) =ᵐ[ν] fun x => min (u x) 0 :=
  (memLp_signedNegativePart u).coeFn_toLp

/-- The signed negative-part map is nonexpansive in the real pivot. -/
theorem lipschitzWith_signedNegativePartL2 : LipschitzWith 1
    (signedNegativePartL2 (ν := ν)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp (u - v)).eLpNorm_ne_top
  apply eLpNorm_mono_ae
  filter_upwards [Lp.coeFn_sub (signedNegativePartL2 u) (signedNegativePartL2 v),
    Lp.coeFn_sub u v, (memLp_signedNegativePart u).coeFn_toLp,
    (memLp_signedNegativePart v).coeFn_toLp] with x h₁ h₂ hu hv
  change signedNegativePartL2 u x = min (u x) 0 at hu
  change signedNegativePartL2 v x = min (v x) 0 at hv
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, hu, hv]
  simpa only [id_eq, NNReal.coe_one, one_mul] using
    (LipschitzWith.id.min_const (0 : ℝ)).norm_sub_le (u x) (v x)

/-- The negative-part energy used in the test for (7.15). It can be applied
to the weighted field since multiplication by a positive weight commutes
with the signed negative part. -/
def negativePartEnergy (u : Lp ℝ 2 ν) : ℝ := (∫ x, (min (u x) 0) ^ 2 ∂ν) / 2

/-- `negativePartEnergy u` equals `‖signedNegativePartL2 u‖ ^ 2 / 2`. -/
theorem negativePartEnergy_eq_norm_sq (u : Lp ℝ 2 ν) :
    negativePartEnergy u = ‖signedNegativePartL2 u‖ ^ 2 / 2 := by
  rw [negativePartEnergy, Lp.norm_def,
    ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two (Lp.memLp (signedNegativePartL2 u))]
  congr 1
  apply integral_congr_ae
  filter_upwards [coeFn_signedNegativePartL2 u] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

/-- `fun x => (min (u x) 0) ^ 2` is integrable with respect to `ν`. -/
private theorem integrable_signedNegativePart_sq (u : Lp ℝ 2 ν) :
    Integrable (fun x => (min (u x) 0) ^ 2) ν := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq (memLp_signedNegativePart u).1).1 (memLp_signedNegativePart u)

/-- The absolute value of `negativePartEnergy (u + h) - negativePartEnergy u -
⟪signedNegativePartL2 u, h⟫_ℝ` is bounded above by `‖h‖ ^ 2 / 2`. -/
private theorem negativePartEnergy_remainder_le (u h : Lp ℝ 2 ν) :
    |negativePartEnergy (u + h) - negativePartEnergy u - ⟪signedNegativePartL2 u, h⟫_ℝ|
      ≤ ‖h‖ ^ 2 / 2 := by
  have hM : Integrable (fun x => min (u x) 0 * h x) ν :=
    (memLp_signedNegativePart u).integrable_mul (Lp.memLp h)
  have hi : ⟪signedNegativePartL2 u, h⟫_ℝ = ∫ x, min (u x) 0 * h x ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_signedNegativePart u).coeFn_toLp] with x hx
    simp [signedNegativePartL2, hx, mul_comm]
  let R (x : X) := (min ((u + h) x) 0) ^ 2 / 2 - (min (u x) 0) ^ 2 / 2 - min (u x) 0 * h x
  have hR : Integrable R ν :=
    (((integrable_signedNegativePart_sq (u + h)).div_const 2).sub
      ((integrable_signedNegativePart_sq u).div_const 2)).sub hM
  have hE : negativePartEnergy (u + h) - negativePartEnergy u - ⟪signedNegativePartL2 u, h⟫_ℝ =
      ∫ x, R x ∂ν := by
    rw [hi]
    unfold negativePartEnergy R
    let f (x : X) := (min ((u + h) x) 0) ^ 2 / 2
    let g (x : X) := (min (u x) 0) ^ 2 / 2
    let q (x : X) := min (u x) 0 * h x
    have hf : Integrable f ν := (integrable_signedNegativePart_sq (u + h)).div_const 2
    have hg : Integrable g ν := (integrable_signedNegativePart_sq u).div_const 2
    have e₁ : (∫ x, (f - g - q) x ∂ν) = (∫ x, (f - g) x ∂ν) - ∫ x, q x ∂ν :=
      integral_sub (hf.sub hg) hM
    have e₂ : (∫ x, (f - g) x ∂ν) = (∫ x, f x ∂ν) - ∫ x, g x ∂ν := integral_sub hf hg
    change _ = ∫ x, (f - g - q) x ∂ν
    rw [e₁, e₂, show (∫ x, f x ∂ν) = _ from integral_div _ _,
      show (∫ x, g x ∂ν) = _ from integral_div _ _]
  have hH : Integrable (fun x => (h x) ^ 2) ν := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq (Lp.memLp h).1).1 (Lp.memLp h)
  have hP : ∀ᵐ x ∂ν, |R x| ≤ (h x) ^ 2 / 2 := by
    filter_upwards [Lp.coeFn_add u h] with x hx
    simpa only [R, hx, Pi.add_apply] using signedNegativePart_sq_remainder_le (u x) (h x)
  rw [hE]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hR.abs
    (hH.div_const 2) hP).trans_eq ?_)
  rw [integral_div]
  congr 1
  simpa only [Real.norm_eq_abs, sq_abs, ← Lp.norm_def] using
    L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two (Lp.memLp h)

/-- Differentiation of the L² negative-part energy for smooth time
approximations in the sign test. -/
theorem hasFDerivAt_negativePartEnergy (u : Lp ℝ 2 ν) :
    HasFDerivAt negativePartEnergy ((innerSL ℝ) (signedNegativePartL2 u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound (1 / 2 : ℝ) ?_).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id (by norm_num : 1 < (2 : ℕ)))
  filter_upwards with h
  have hb := negativePartEnergy_remainder_le u h
  simpa only [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖),
    div_eq_inv_mul, one_div, mul_one] using hb

/-- `negativePartEnergy u` is nonnegative. -/
theorem negativePartEnergy_nonneg (u : Lp ℝ 2 ν) : 0 ≤ negativePartEnergy u :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)

/-- `negativePartEnergy u` vanishes if and only if for almost every `x` with respect to `ν`, `u x`
is nonnegative. -/
theorem negativePartEnergy_eq_zero_iff (u : Lp ℝ 2 ν) :
    negativePartEnergy u = 0 ↔ ∀ᵐ x ∂ν, 0 ≤ u x := by
  unfold negativePartEnergy
  rw [div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false]
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (integrable_signedNegativePart_sq u)]
  constructor
  · intro h
    filter_upwards [h] with x hx
    have hm : min (u x) 0 = 0 := sq_eq_zero_iff.mp hx
    exact hm ▸ min_le_left (u x) 0
  · intro h
    filter_upwards [h] with x hx
    simp [min_eq_right hx]

/-- `signedNegativePartL2 (0 : Lp ℝ 2 ν)` vanishes. -/
@[simp]
theorem signedNegativePartL2_zero : signedNegativePartL2 (0 : Lp ℝ 2 ν) = 0 := by
  apply Lp.ext
  filter_upwards [(memLp_signedNegativePart (0 : Lp ℝ 2 ν)).coeFn_toLp, Lp.coeFn_zero ℝ 2 ν]
    with x hx hz
  change signedNegativePartL2 (0 : Lp ℝ 2 ν) x = min ((0 : Lp ℝ 2 ν) x) 0 at hx
  rw [hx, hz, Pi.zero_apply, min_self]

/-- `negativePartEnergy u` is bounded above by `‖u‖ ^ 2 / 2`. -/
theorem negativePartEnergy_le_norm_sq (u : Lp ℝ 2 ν) :
    negativePartEnergy u ≤ ‖u‖ ^ 2 / 2 := by
  have h₀ : negativePartEnergy (0 : Lp ℝ 2 ν) = 0 := by
    apply (negativePartEnergy_eq_zero_iff _).mpr
    filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
    rw [hx, Pi.zero_apply]
  simpa only [zero_add, h₀, sub_zero, signedNegativePartL2_zero, inner_zero_left,
    abs_of_nonneg (negativePartEnergy_nonneg u)] using
    negativePartEnergy_remainder_le (0 : Lp ℝ 2 ν) u

section Fibers

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- The map `fun y => signedNegativePartL2 (u y)` belongs to $L^2$ with respect to `μ`. -/
private theorem memLp_fiberNegativePart (u : Lp (Lp ℝ 2 ν) 2 μ) :
    MemLp (fun y => signedNegativePartL2 (u y)) 2 μ :=
  (Lp.memLp u).of_le
    (lipschitzWith_signedNegativePartL2.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun y => by
      simpa only [signedNegativePartL2_zero, sub_zero, NNReal.coe_one, one_mul] using
        lipschitzWith_signedNegativePartL2.norm_sub_le (u y) 0)

/-- The signed negative part in the spatially integrated velocity pivot. -/
def fiberNegativePartL2 (u : Lp (Lp ℝ 2 ν) 2 μ) : Lp (Lp ℝ 2 ν) 2 μ :=
  (memLp_fiberNegativePart u).toLp _

/-- `(fiberNegativePartL2 u : Y → Lp ℝ 2 ν)` agrees with the map `fun y => signedNegativePartL2 (u
y)` almost everywhere with respect to `μ`. -/
theorem coeFn_fiberNegativePartL2 (u : Lp (Lp ℝ 2 ν) 2 μ) :
    (fiberNegativePartL2 u : Y → Lp ℝ 2 ν) =ᵐ[μ] fun y => signedNegativePartL2 (u y) :=
  (memLp_fiberNegativePart u).coeFn_toLp

/-- `fiberNegativePartL2 (ν := ν) (μ := μ)` is Lipschitz with constant `1`. -/
theorem lipschitzWith_fiberNegativePartL2 :
    LipschitzWith 1 (fiberNegativePartL2 (ν := ν) (μ := μ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp (u - v)).eLpNorm_ne_top
  apply eLpNorm_mono_ae
  filter_upwards [Lp.coeFn_sub (fiberNegativePartL2 u) (fiberNegativePartL2 v), Lp.coeFn_sub u v,
    (memLp_fiberNegativePart u).coeFn_toLp, (memLp_fiberNegativePart v).coeFn_toLp]
    with x h₁ h₂ hu hv
  change fiberNegativePartL2 u x = signedNegativePartL2 (u x) at hu
  change fiberNegativePartL2 v x = signedNegativePartL2 (v x) at hv
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, hu, hv]
  simpa only [NNReal.coe_one, one_mul] using
    lipschitzWith_signedNegativePartL2.norm_sub_le (u x) (v x)

/-- Half of the squared norm of the negative part, integrating the real
velocity energy over the torus. -/
def fiberNegativePartEnergy (u : Lp (Lp ℝ 2 ν) 2 μ) : ℝ :=
  ∫ y, negativePartEnergy (u y) ∂μ

/-- `fun x => negativePartEnergy (u x)` is integrable with respect to `μ`. -/
theorem integrable_negativePartEnergy (u : Lp (Lp ℝ 2 ν) 2 μ) :
    Integrable (fun x => negativePartEnergy (u x)) μ := by
  have hsq : Integrable (fun x => ‖u x‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      (Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)
  have h := hsq.div_const 2
  have hc : Continuous (negativePartEnergy (ν := ν)) :=
    continuous_iff_continuousAt.mpr fun z => (hasFDerivAt_negativePartEnergy z).continuousAt
  refine h.mono' (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (negativePartEnergy_nonneg _)]
  exact negativePartEnergy_le_norm_sq _

/-- `fiberNegativePartEnergy u` is nonnegative. -/
theorem fiberNegativePartEnergy_nonneg (u : Lp (Lp ℝ 2 ν) 2 μ) :
    0 ≤ fiberNegativePartEnergy u :=
  integral_nonneg fun _ => negativePartEnergy_nonneg _

/-- `fiberNegativePartEnergy u` vanishes if and only if for almost every `y` with respect to `μ`,
for almost every `x` with respect to `ν`, `u y x` is nonnegative. -/
theorem fiberNegativePartEnergy_eq_zero_iff (u : Lp (Lp ℝ 2 ν) 2 μ) :
    fiberNegativePartEnergy u = 0 ↔ ∀ᵐ y ∂μ, ∀ᵐ x ∂ν, 0 ≤ u y x := by
  rw [fiberNegativePartEnergy, integral_eq_zero_iff_of_nonneg
    (fun _ => negativePartEnergy_nonneg _) (integrable_negativePartEnergy u)]
  exact ⟨fun h => h.mono fun _ hx => (negativePartEnergy_eq_zero_iff _).mp hx,
    fun h => h.mono fun _ hx => (negativePartEnergy_eq_zero_iff _).mpr hx⟩

/-- The absolute value of `fiberNegativePartEnergy (u + h) - fiberNegativePartEnergy u -
⟪fiberNegativePartL2 u, h⟫_ℝ` is bounded above by `‖h‖ ^ 2 / 2`. -/
private theorem fiberNegativePartEnergy_remainder_le (u h : Lp (Lp ℝ 2 ν) 2 μ) :
    |fiberNegativePartEnergy (u + h) - fiberNegativePartEnergy u -
      ⟪fiberNegativePartL2 u, h⟫_ℝ| ≤ ‖h‖ ^ 2 / 2 := by
  let r (y : Y) := negativePartEnergy ((u + h) y) - negativePartEnergy (u y) -
    ⟪signedNegativePartL2 (u y), h y⟫_ℝ
  have hi := L2.integrable_inner (𝕜 := ℝ) (fiberNegativePartL2 u) h
  have hie : (fun x => ⟪fiberNegativePartL2 u x, h x⟫_ℝ) =ᵐ[μ]
      fun x => ⟪signedNegativePartL2 (u x), h x⟫_ℝ :=
    (memLp_fiberNegativePart u).coeFn_toLp.mono fun x hx =>
      congrArg (fun p : Lp ℝ 2 ν => ⟪p, h x⟫_ℝ) hx
  have hr : Integrable r μ := ((integrable_negativePartEnergy (u + h)).sub
    (integrable_negativePartEnergy u)).sub (hi.congr hie)
  have h₁ : fiberNegativePartEnergy (u + h) - fiberNegativePartEnergy u -
      ⟪fiberNegativePartL2 u, h⟫_ℝ = ∫ y, r y ∂μ := by
    have hsub : (∫ y, r y ∂μ) =
        (∫ y, negativePartEnergy ((u + h) y) - negativePartEnergy (u y) ∂μ) -
          (∫ y, ⟪signedNegativePartL2 (u y), h y⟫_ℝ ∂μ) :=
      integral_sub ((integrable_negativePartEnergy (u + h)).sub (integrable_negativePartEnergy u))
        (hi.congr hie)
    rw [fiberNegativePartEnergy, fiberNegativePartEnergy, L2.inner_def,
      integral_congr_ae hie, hsub, integral_sub (integrable_negativePartEnergy (u + h))
        (integrable_negativePartEnergy u)]
  rw [h₁]
  have hhsq : Integrable (fun x => ‖h x‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      (Lp.memLp h).integrable_norm_rpow (by norm_num) (by norm_num)
  have hpt : ∀ᵐ y ∂μ, |r y| ≤ ‖h y‖ ^ 2 / 2 := by
    filter_upwards [Lp.coeFn_add u h] with y hy
    simpa only [r, hy, Pi.add_apply] using negativePartEnergy_remainder_le (u y) (h y)
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hr.abs
    (hhsq.div_const 2) hpt).trans_eq ?_)
  rw [integral_div]
  congr 1
  exact (L2NormSq.norm_sq_eq_integral h).symm

/-- The gradient in the spatially integrated velocity pivot is the
fiberwise signed negative part. -/
theorem hasFDerivAt_fiberNegativePartEnergy (u : Lp (Lp ℝ 2 ν) 2 μ) :
    HasFDerivAt fiberNegativePartEnergy ((innerSL ℝ) (fiberNegativePartL2 u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound (1 / 2 : ℝ) ?_).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id (by norm_num : 1 < (2 : ℕ)))
  filter_upwards with h
  simpa only [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖),
    div_eq_inv_mul, one_div, mul_one] using fiberNegativePartEnergy_remainder_le u h

end Fibers

end L2Energy

end KineticTheory.Boltzmann.AMSY
