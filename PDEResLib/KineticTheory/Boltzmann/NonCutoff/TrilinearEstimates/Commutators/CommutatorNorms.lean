import PDEResLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.ContinuousForm
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.VelocitySpace
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedL2
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorEstimate
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.WeightCommutator
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SobolevUpper

/-! # Real norm bounds for the weighted collision commutator -/

open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)
local notation "W" => gaussianLocalized (1 / 60) (by norm_num)

private theorem AMUXY.JFA.eLpNorm_schwartz_weightedMeasure (p : ℝ) (f : S) :
    eLpNorm f 2 ((ContinuousWeight.bracketRpow V (2 * p)).measure volume) =
      eLpNorm (fun v => bracket v ^ p * f v) 2 volume := by
  rw [ContinuousWeight.measure_of_top]
  let w := ContinuousWeight.bracketRpow V (2 * p)
  have h := eLpNorm_sqrt_smul (μ := (volume : Measure V))
    w.continuous_of_top.measurable.aemeasurable (ae_of_all _ fun v => (w.pos_of_top v).le)
    (f : V → ℝ)
  have hmul : AEStronglyMeasurable (fun v => √(w v) • f v) (volume : Measure V) :=
    w.continuous_of_top.measurable.sqrt.aestronglyMeasurable.smul f.continuous.aestronglyMeasurable
  rw [eLpNormWithoutMeasurability_eq hmul,
    eLpNormWithoutMeasurability_eq f.continuous.aestronglyMeasurable] at h
  have hw (v : V) : Real.sqrt (w v) = bracket v ^ p := by
    rw [show w v = bracket v ^ (2 * p) from rfl, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (bracket_pos v).le, show 2 * p * (1 / 2) = p by ring]
  simpa only [hw, smul_eq_mul] using h.symm

private theorem AMUXY.JFA.SchwartzMap.memWeightedVelocityL2 (p : ℝ) (f : S) :
    MemLp f 2 ((ContinuousWeight.bracketRpow V (2 * p)).measure volume) := by
  rw [memLp_iff]
  rw [eLpNorm_schwartz_weightedMeasure, ← eLpNorm_congr_ae (coeFn_weightedSchwartzToLp p 2 f)]
  exact (Lp.memLp _).eLpNorm_lt_top

/-- The usual inclusion of a Schwartz input into the Phase 1 weighted velocity space. -/
def AMUXY.JFA.WeightedVelocityL2.ofSchwartz (p : ℝ) (f : S) : WeightedVelocityL2 p :=
  (SchwartzMap.memWeightedVelocityL2 p f).toLp f

/-- The weight in the squared integral is twice the weight in the Hilbert norm. -/
theorem AMUXY.JFA.WeightedVelocityL2.enorm_ofSchwartz (b : ℝ) (f : S) :
    ‖WeightedVelocityL2.ofSchwartz (b / 2) f‖ₑ = weightedVelocityEnergy b f ^ (1 / 2 : ℝ) := by
  rw [WeightedVelocityL2.ofSchwartz, Lp.enorm_def,
    eLpNorm_congr_ae (MemLp.coeFn_toLp (SchwartzMap.memWeightedVelocityL2 (b / 2) f)),
    eLpNorm_schwartz_weightedMeasure,
    eLpNorm_two_bracket_mul_eq_of_aestronglyMeasurable _ f.continuous.aestronglyMeasurable]
  rw [weightedVelocityEnergy, show 2 * (b / 2) = b by ring]

private theorem NonCutoff.IsPowerLawNonCutoff.memLp_schwartz_collisionVector
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (h : S) :
    MemLp (velocityCollisionVector h) 2 K.collisionMeasure := by
  obtain ⟨A, hA, hbound⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  rw [memLp_iff]
  have he := ne_top_of_le_ne_top (by finiteness) (hbound h)
  rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K h.continuous.measurable] at he
  exact lt_top_iff_ne_top.mpr (fun hh => he (by rw [hh]; simp))

/-- A Schwartz test in the Phase 1 velocity dissipation graph. -/
def NonCutoff.IsPowerLawNonCutoff.schwartzToVelocityDissipation
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (h : S) : VelocityDissipationSpace K :=
  ⟨WithLp.toLp 2 (h.toLp 2 volume,
      (hK.memLp_schwartz_collisionVector h).toLp (velocityCollisionVector h)),
    (MemLp.coeFn_toLp (hK.memLp_schwartz_collisionVector h)).trans
      (velocityCollisionVector_congr_ae K (h.coeFn_toLp 2)).symm⟩

/-- The collision coordinate has the original dissipation seminorm on Schwartz tests. -/
theorem NonCutoff.IsPowerLawNonCutoff.enorm_schwartzToVelocityDissipation_snd
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (h : S) :
    ‖(hK.schwartzToVelocityDissipation h).1.snd‖ₑ = nonIsotropicEnergy K h ^ (1 / 2 : ℝ) := by
  rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K h.continuous.measurable,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  exact (Lp.enorm_def _).trans
    (eLpNorm_congr_ae (MemLp.coeFn_toLp (hK.memLp_schwartz_collisionVector h)))

/-- Pass a finite extended norm bound for the commutator to real norms. -/
theorem AMUXY.JFA.commutatorRealBound_of_enorm_le {D H A B C X Y : ℝ≥0∞} {q : ℝ}
    (hD : D ≠ ⊤) (hH : H ≠ ⊤) (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hC : C ≠ ⊤)
    (hX : X ≠ ⊤) (hY : Y ≠ ⊤) (hq : ‖q‖ₑ ≤ D * (A + min B C + min X Y) * H) :
    ‖q‖ ≤ D.toReal * (A.toReal + min B.toReal C.toReal + min X.toReal Y.toReal) * H.toReal := by
  have hBC := ne_top_of_le_ne_top hB (min_le_left B C)
  have hXY := ne_top_of_le_ne_top hX (min_le_left X Y)
  have h₁ := ENNReal.add_ne_top.mpr ⟨hA, hBC⟩
  have h₂ := ENNReal.add_ne_top.mpr ⟨h₁, hXY⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hD h₂) hH) hq
  simpa only [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_add h₁ hXY,
    ENNReal.toReal_add hA hBC, ENNReal.toReal_min hB hC, ENNReal.toReal_min hX hY] using h

/-- Products of extended norms in normed groups are finite. -/
theorem AMUXY.JFA.product_enorm_ne_top {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (e : E) (f : F) : ‖e‖ₑ * ‖f‖ₑ ≠ ⊤ :=
  ENNReal.mul_ne_top enorm_ne_top enorm_ne_top

/-- Proposition 3.13 in the real Phase 1 velocity norms on the smooth core. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_norm_collisionWeightCommutator_le_sharp
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : S) := ‖WeightedVelocityL2.ofSchwartz (b / 2) f‖
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g h : S,
      ‖collisionWeightCommutator K ℓ f g h‖ ≤ C *
        (L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g)) *
          ‖(hK.schwartzToVelocityDissipation h).1.snd‖ := by
  intro β a L
  obtain ⟨C, hC, hc⟩ := hK.exists_enorm_collisionWeightCommutator_le_sharp hβ ℓ hℓ
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun f g h => ?_⟩
  have hh := hc f g h
  dsimp only at hh
  simp_rw [← WeightedVelocityL2.enorm_ofSchwartz,
    ← hK.enorm_schwartzToVelocityDissipation_snd] at hh
  let Lₑ (b : ℝ) (f : S) := WeightedVelocityL2.ofSchwartz (b / 2) f
  let hₑ := (hK.schwartzToVelocityDissipation h).1.snd
  have hreal := commutatorRealBound_of_enorm_le hC (enorm_ne_top (x := hₑ))
    (product_enorm_ne_top (Lₑ β f) (Lₑ (a + β) g))
    (product_enorm_ne_top (Lₑ 0 f) (Lₑ (a + β) g))
    (product_enorm_ne_top (Lₑ β f) (Lₑ a g)) ENNReal.zero_ne_top ENNReal.zero_ne_top
    (by simpa only [min_self, add_zero, Lₑ, hₑ] using hh)
  simpa only [ENNReal.toReal_mul, toReal_enorm, Lₑ, hₑ, ENNReal.toReal_zero, min_self, add_zero,
    L] using hreal

/-- The global-range weight commutator is bounded by weighted velocity norms
and the test dissipation on the Schwartz core. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_norm_collisionWeightCommutator_le_global
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : S) := ‖WeightedVelocityL2.ofSchwartz (b / 2) f‖
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g h : S,
      ‖collisionWeightCommutator K ℓ f g h‖ ≤ C *
        ((L β f + L 0 f) * L (a + β) g) *
          ‖(hK.schwartzToVelocityDissipation h).1.snd‖ := by
  intro β a L
  obtain ⟨C, hC, hbound⟩ := hK.exists_norm_collisionWeightCommutator_le_sharp hβ ℓ hℓ
  refine ⟨C, hC, fun f g h => (hbound f g h).trans ?_⟩
  rw [add_mul (L β f) (L 0 f) (L (a + β) g)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left _ _)) hC) (norm_nonneg _)

end KineticTheory.Boltzmann
