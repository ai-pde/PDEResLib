import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.MixedExtension
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SliceEnergy
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.JointLp

/-!
# Spatial bound for the mixed linearized form

Proposition 4.4 of the paper (p. 977) states
`|(∂^α_x L₂ f, h)_{L²(ℝ⁶)}| ≤ C ‖f‖_{H^{|α|}_x L²_v} ‖μ^{1/103} h‖_{L²(ℝ⁶)}`. It follows from Lemma
2.15 by integrating the velocity bound in position. This file defines the integrated form and proves
the bound for `α = 0`; spatial derivatives are handled by applying it to `∂^α_x f`, since `L₂` acts
only in velocity.

## Main results

* `mixedGaussianPhaseField`: multiplication by the Gaussian of Lemma 2.15.
* `IsPowerLawNonCutoff.mixedCollisionForm`: the continuous velocity form of Lemma 2.15.
* `IsPowerLawNonCutoff.spatialL2Pairing`: its spatial integral, the pairing `(L₂ f, h)`.
* `IsPowerLawNonCutoff.exists_spatialL2Pairing_le`: Proposition 4.4.
-/

open Filter MeasureTheory PDEResLib TimeDependent
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "X" => Lp ℝ 2 (volume : Measure V)

/-- Multiplication by the Gaussian in Lemma 2.15 and Proposition 4.4. -/
def mixedGaussianPhaseField (f : Phase → ℝ) (z : Phase) : ℝ :=
  stdMaxwellian 3 z.2 ^ (1 / 103 : ℝ) * f z

/-- At every velocity the Gaussian weight of Proposition 4.4 is at most one. -/
private theorem mixedGaussianWeight_le_one (v : V) :
    stdMaxwellian 3 v ^ (1 / 103 : ℝ) ≤ 1 := by
  apply Real.rpow_le_one (stdMaxwellian_pos v).le _ (by norm_num)
  rw [stdMaxwellian_def]
  apply mul_le_one₀
  · have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact Real.rpow_le_one_of_one_le_of_nonpos hπ (by norm_num)
  · exact Real.exp_nonneg _
  · exact Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg ‖v‖])

/-- Gaussian multiplication is contractive in ordinary phase-space (L²). -/
theorem eLpNorm_mixedGaussianPhaseField_le (f : Phase → ℝ) :
    eLpNorm (mixedGaussianPhaseField f) 2 volume ≤ eLpNorm f 2 volume := by
  apply eLpNorm_mono_ae
  exact Eventually.of_forall fun z => by
    rw [mixedGaussianPhaseField, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg
      (stdMaxwellian_pos _).le _)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (mixedGaussianWeight_le_one z.2) (norm_nonneg (f z))

/-- Ordinary phase-space (L²) implies square-integrability with the mixed Gaussian weight. -/
theorem memLp_mixedGaussianPhaseField {f : Phase → ℝ} (hf : MemLp f 2 volume) :
    MemLp (mixedGaussianPhaseField f) 2 volume := by
  have hq : Continuous (fun z : Phase => stdMaxwellian 3 z.2 ^ (1 / 103 : ℝ)) :=
    (continuous_maxwellian.rpow_const (fun v => Or.inl (stdMaxwellian_pos v).ne')).comp
      continuous_snd
  exact ⟨hq.measurable.aestronglyMeasurable.mul hf.1,
    (eLpNorm_mixedGaussianPhaseField_le f).trans_lt hf.2⟩

/-- The fixed-velocity continuous mixed form from Lemma 2.15. The constant
and its action are given by `exists_continuous_mixed_pairing`. -/
def _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.mixedCollisionForm
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    X →L[ℝ] X →L[ℝ] ℝ :=
  hK.exists_continuous_mixed_pairing.choose_spec.2.choose

/-- Integration in space of the negative mixed form gives the second linearized term. -/
def _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.spatialL2Pairing
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (f h : Phase → ℝ) : ℝ :=
  -∫ x : V, hK.mixedCollisionForm (sectionLp 2 volume (mixedGaussianPhaseField f) x)
    (sectionLp 2 volume (mixedGaussianPhaseField h) x)

/-- Proposition 4.4 (p. 977) for `α = 0`:
`|(L₂ f, h)_{L²(ℝ⁶)}| ≤ C ‖f‖_{L²(ℝ⁶)} ‖μ^{1/103} h‖_{L²(ℝ⁶)}`, where the Gaussian factor is that of
Lemma 2.15. Apply it to `∂^α_x f` to estimate a differentiated term, since `L₂` acts only in
velocity. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_spatialL2Pairing_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f h : Phase → ℝ}, MemLp f 2 volume →
      MemLp (mixedGaussianPhaseField h) 2 volume →
      ‖hK.spatialL2Pairing f h‖ₑ ≤
        C * eLpNorm f 2 volume * eLpNorm (mixedGaussianPhaseField h) 2 volume := by
  let C := hK.exists_continuous_mixed_pairing.choose
  have hC : 0 ≤ C := hK.exists_continuous_mixed_pairing.choose_spec.1
  have hbound := hK.exists_continuous_mixed_pairing.choose_spec.2.choose_spec.1
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun {f h} hf hh => ?_⟩
  let F := sectionLp 2 volume (mixedGaussianPhaseField f)
  let H := sectionLp 2 volume (mixedGaussianPhaseField h)
  have hF : MemLp F 2 volume := memLp_sectionLp (by norm_num) (memLp_mixedGaussianPhaseField hf)
  have hH : MemLp H 2 volume := memLp_sectionLp (by norm_num) hh
  rw [IsPowerLawNonCutoff.spatialL2Pairing, enorm_neg]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hpoint (x : V) : ‖hK.mixedCollisionForm (F x) (H x)‖ₑ ≤
      ENNReal.ofReal C * (‖F x‖ₑ * ‖H x‖ₑ) := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hC, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (hbound (F x) (H x))
  calc
    _ ≤ ∫⁻ x : V, ENNReal.ofReal C * (‖F x‖ₑ * ‖H x‖ₑ) := lintegral_mono hpoint
    _ = ENNReal.ofReal C * eLpNorm (fun x => ‖F x‖ * ‖H x‖) 1 volume := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_enorm]
      congr 1
      exact lintegral_congr fun x => by rw [enorm_mul, enorm_norm, enorm_norm]
    _ ≤ _ := by
      have hprod := eLpNorm_smul_le_mul_eLpNorm (μ := (volume : Measure V)) (p := 2) (q := 2)
        (r := 1) (f := fun x => ‖H x‖) (φ := fun x => ‖F x‖) hH.1.norm hF.1.norm
      simp only [smul_eq_mul, eLpNorm_norm] at hprod
      rw [mul_assoc]
      refine mul_le_mul_right (hprod.trans ?_) _
      rw [show eLpNorm F 2 volume = eLpNorm (mixedGaussianPhaseField f) 2 volume from
        eLpNorm_sectionLp (by norm_num) (memLp_mixedGaussianPhaseField hf),
        show eLpNorm H 2 volume = eLpNorm (mixedGaussianPhaseField h) 2 volume from
          eLpNorm_sectionLp (by norm_num) hh]
      exact mul_le_mul_left (eLpNorm_mixedGaussianPhaseField_le f) _

end KineticTheory.Boltzmann.AMUXY.JFA
