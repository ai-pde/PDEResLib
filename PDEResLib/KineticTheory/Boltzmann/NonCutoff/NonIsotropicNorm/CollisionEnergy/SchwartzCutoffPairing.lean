import PDEResLib.KineticTheory.Boltzmann.CollisionGeometry.Involution
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.SchwartzRelativePower

/-!
# Integrability of cutoff collision pairings on Schwartz inputs
-/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-- An ordered pair of velocities. -/
local notation "P" => (Vel d × Vel d)
/-- Local notation for `(P × sphere (0 : Vel d) 1)`. -/
local notation "Z" => (P × sphere (0 : Vel d) 1)

/-- An angular truncation and an integrable relative power suffice for the
incoming Schwartz product to be integrable against the collision measure. -/
theorem HasAngularTailBound.integrable_incoming_schwartz_angularTruncation
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d)
    (hγ : -(d : ℝ) < γ) (hk : Measurable K.kin)
    {A : ℝ} (hA : 0 ≤ A) (hkin : ∀ r ≥ 0, K.kin r ≤ A * r ^ γ)
    {ε : ℝ} (hε : 0 < ε) (f g : 𝓢(Vel d, ℝ)) :
    Integrable (fun x : Z => f x.1.2 * g x.1.1) (K.angularTruncation ε).collisionMeasure := by
  let J := K.angularTruncation ε
  let U (p : P) := ‖p.1 - p.2‖ ^ γ
  let D (x : Z) := ENNReal.ofReal (J.ang
    (⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖))
  let F (p : P) := ENNReal.ofReal A * ‖f p.2 * g p.1 * U p‖ₑ
  let T := (C : ℝ≥0∞) * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) * ε ^ (-2 * s)) +
    ENNReal.ofReal (J.ang 0) * sphereMeasure d Set.univ
  have hT : T ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top _ _).ne⟩
  have hJ : Measurable J.ang := K.measurable_angularTruncation_ang h.measurable_ang ε
  have hD : Measurable D := (hJ.comp (by fun_prop)).ennreal_ofReal
  have hF : Measurable F := by unfold F U; fun_prop
  have hInt : Integrable (fun p : P => f p.2 * g p.1 * U p) (volume.prod volume) := by
    apply integrable_schwartz_mul_schwartz_relative_rpow f g
    simpa [Vel, finrank_euclideanSpace] using hγ
  have hAM (p : P) : (∫⁻ σ : sphere (0 : Vel d) 1, D (p, σ) ∂sphereMeasure d) ≤ T := by
    let z := p.1 - p.2
    by_cases hz : z = 0
    · simp only [D, show p.1 - p.2 = 0 from hz, inner_zero_left, norm_zero, zero_div,
        lintegral_const]
      exact le_add_left le_rfl
    · have he : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      have h := h.lintegral_sphere_angularTruncation_le hd he hε
      refine le_trans ?_ (le_add_right le_rfl)
      simpa only [D, real_inner_smul_left, div_eq_inv_mul, z] using h
  rw [integrable_collisionMeasure_iff J hk hJ]
  refine ⟨by
    have hB := J.measurable_B_comp hk hJ
      (show Measurable (fun x : Z => x.1.1 - x.1.2) by fun_prop)
      (show Measurable (fun x : Z => (x.2 : Vel d)) by fun_prop)
    have hfg : Measurable (fun x : Z => f x.1.2 * g x.1.1) :=
      (f.continuous.measurable.comp measurable_fst.snd).mul
        (g.continuous.measurable.comp measurable_fst.fst)
    exact (hB.smul hfg).aestronglyMeasurable, ?_⟩
  apply hasFiniteIntegral_iff_enorm.mpr
  have hpt (x : Z) : ‖J.B (x.1.1 - x.1.2) x.2 • (f x.1.2 * g x.1.1)‖ₑ ≤
      F x.1 * D x := by
    have hu : ‖U x.1‖ₑ = ENNReal.ofReal (U x.1) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [enorm_smul, ← ofReal_norm, Real.norm_of_nonneg (J.B_nonneg _ _)]
    dsimp only [CollisionKernel.B, D, F]
    rw [ENNReal.ofReal_mul (J.kin_nonneg _)]
    have hh : ENNReal.ofReal (J.kin ‖x.1.1 - x.1.2‖) ≤
        ENNReal.ofReal A * ENNReal.ofReal (U x.1) := by
      rw [← ENNReal.ofReal_mul hA]
      exact ENNReal.ofReal_le_ofReal (hkin _ (norm_nonneg _))
    rw [enorm_mul (f x.1.2 * g x.1.1), hu]
    exact (mul_le_mul_left (mul_le_mul_left hh _) _).trans_eq (by ac_rfl)
  refine (lintegral_mono hpt).trans_lt ?_
  have hFD : Measurable (fun x : Z => F x.1 * D x) :=
    (hF.comp measurable_fst).mul hD
  rw [lintegral_prod _ hFD.aemeasurable]
  have he (p : P) : (∫⁻ σ : sphere (0 : Vel d) 1, F p * D (p, σ) ∂sphereMeasure d) =
      F p * ∫⁻ σ : sphere (0 : Vel d) 1, D (p, σ) ∂sphereMeasure d :=
    lintegral_const_mul _ (hD.comp (measurable_const.prodMk measurable_id))
  simp_rw [he]
  refine (lintegral_mono fun p => mul_le_mul_right (hAM p) _).trans_lt ?_
  rw [lintegral_mul_const _ hF]
  have hFm : Measurable (fun p : P => ‖f p.2 * g p.1 * U p‖ₑ) := by unfold U; fun_prop
  unfold F
  rw [lintegral_const_mul _ hFm]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hasFiniteIntegral_iff_enorm.mp hInt.hasFiniteIntegral)) hT.lt_top

end KineticTheory.Boltzmann.NonCutoff
