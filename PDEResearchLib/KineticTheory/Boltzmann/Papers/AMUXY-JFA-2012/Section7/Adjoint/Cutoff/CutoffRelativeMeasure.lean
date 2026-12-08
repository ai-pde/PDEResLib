import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.CutoffVelocityLeibniz
import PDEResearchLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-! # Relative coordinates for a bounded part of the cutoff collision integral

In relative coordinates `y = (v - v_*, σ)` the collision kernel with angular cutoff `ε > 0` is
`|y|^γ b_ε(cos θ)`. Since `γ > -3` it is locally integrable in `y`, and the angular part is bounded
after the cutoff. So the kernel is integrable on every bounded set of relative speeds. This is the
finiteness needed to view the cutoff collision output as an integral of shifted smooth products
(`CutoffOutput.lean`, `CutoffPairing.lean`).

## Main result

* `IsPowerLawNonCutoff.integrableOn_cutoff_relativeKernel`.
-/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "Y" => V × sphere (0 : V) 1
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "ν" => Measure.prod (volume : Measure V) (sphereMeasure 3)

/-- At positive angular cutoff, the kernel `B_ε(y, σ)` is integrable over any bounded range
`|y| < R` of relative speeds, because the kinetic exponent exceeds `-3`. The kinetic factor `|y|^γ`
is integrable on balls of `ℝ³` because `γ > -3` (radial integration). The truncated angular factor
is bounded and the sphere has finite measure. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.integrableOn_cutoff_relativeKernel
    {K : CollisionKernel 3} {s γ ε : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hε : 0 < ε) (R : ℝ) :
    IntegrableOn (fun y : Y => (K.angularTruncation ε).B y.1 y.2)
      (Prod.fst ⁻¹' ball 0 R) ν := by
  let J := K.angularTruncation ε
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  let C := (A : ℝ≥0∞) * ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1) * ε ^ (-2 * s)) +
    ENNReal.ofReal (J.ang 0) * sphereMeasure 3 univ
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top _ _).ne⟩
  have hb := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hB : Measurable (fun y : Y => J.B y.1 y.2) :=
    J.measurable_B_comp hk hb measurable_fst (measurable_subtype_coe.comp measurable_snd)
  have hA' (z : V) : (∫⁻ σ, ENNReal.ofReal (J.ang (⟪z, (σ : sphere (0 : V) 1)⟫ / ‖z‖))
      ∂sphereMeasure 3) ≤ C := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [inner_zero_left, norm_zero, zero_div, lintegral_const, C]
      exact le_add_self
    · have he : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      have ht := hA.lintegral_sphere_angularTruncation_le (by decide) he hε
      refine (?_ : _ ≤ (A : ℝ≥0∞) * ENNReal.ofReal
        (UnitSphereArea.unitSphereArea (3 - 1) * ε ^ (-2 * s))).trans le_self_add
      simpa only [J, real_inner_smul_left, div_eq_inv_mul] using ht
  refine ⟨hB.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  rw [show Prod.fst ⁻¹' ball (0 : V) R = ball (0 : V) R ×ˢ (univ : Set (sphere (0 : V) 1))
    by ext y; simp, ← Measure.restrict_prod_eq_prod_univ,
    lintegral_prod _ hB.enorm.aemeasurable]
  have hBound (z : V) (hz : z ≠ 0) : (∫⁻ σ : sphere (0 : V) 1, ‖J.B z σ‖ₑ ∂sphereMeasure 3) ≤
      C * ‖z‖ₑ ^ γ := by
    have hσ : Measurable (fun σ : sphere (0 : V) 1 =>
        ENNReal.ofReal (J.ang (⟪z, (σ : V)⟫ / ‖z‖))) := by
      exact (hb.comp ((measurable_const.inner measurable_subtype_coe).div_const _)).ennreal_ofReal
    have he (σ : sphere (0 : V) 1) : ‖J.B z σ‖ₑ =
        ENNReal.ofReal (‖z‖ ^ γ) * ENNReal.ofReal (J.ang (⟪z, (σ : V)⟫ / ‖z‖)) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (J.B_nonneg _ _), CollisionKernel.B,
        ENNReal.ofReal_mul (J.kin_nonneg _)]
      exact congrArg (fun b => ENNReal.ofReal b * _) (hkin ‖z‖ (norm_nonneg z))
    simp_rw [he]
    rw [lintegral_const_mul _ hσ, ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hz),
      ofReal_norm, mul_comm]
    exact mul_le_mul' (hA' z) le_rfl
  refine (lintegral_mono_ae
    ((ae_restrict_of_ae (Measure.ae_ne volume (0 : V))).mono hBound)).trans_lt ?_
  rw [lintegral_const_mul' _ _ hC]
  exact ENNReal.mul_lt_top hC.lt_top (lintegral_ball_norm_rpow_lt_top (volume : Measure V)
    (by simpa [Vel, finrank_euclideanSpace] using hK.neg_three_lt_gamma))

end KineticTheory.Boltzmann.AMUXY.JFA
