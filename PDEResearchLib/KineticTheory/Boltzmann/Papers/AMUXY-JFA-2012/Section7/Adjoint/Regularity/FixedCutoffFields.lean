import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.CutoffSmoothInputs
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.CutoffPhaseLimits

/-! # The smooth fixed fields used to identify the lifted collision forms

To identify the trilinear form `Γ` and the linearized forms `L₁`, `L₂` on the Riesz lift, each form
is evaluated with smooth fixed inputs: two compact perturbations for `Γ`, or one compact
perturbation and the Maxwellian `√μ` for `L₁`, `L₂`. For such inputs and any Leibniz derivatives
`a`, `b`, the phase pairing with a weighted test `⟨v⟩^r h` is absolutely integrable. It is bounded
by `C ‖h‖`, uniformly over all kernels whose collision measure is below that of `K`, in particular
every angular cutoff and relative-speed restriction.

## Main definitions and results

* `FixedCutoffField`: a compact perturbation or the Maxwellian.
* `IsPowerLawNonCutoff.exists_fixedCutoffField_weightedTest`: the integrability and the uniform
  bound.

## Implementation notes

The Maxwellian field is not compactly supported, so at least one of the two inputs must be compact
(`hc`). This keeps the product of the inputs compactly supported in position, as required by the
uniform cutoff estimate.
-/

open Filter Function MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => smoothCollisionCore
local notation "SV" => 𝓢(V, ℝ)
local notation "A" => PhaseMultiIndex 3 3
local notation "D" => smoothPhaseDerivatives
local notation "G" => backgroundGaussian
local notation "ν" => (volume : Measure V)

/-! ### The fixed fields -/

/-- A fixed smooth input of the core comparison. It is either a compact perturbation or the fixed
Maxwellian input `√μ` of the two linearized terms. -/
inductive AMUXY.JFA.FixedCutoffField where
  /-- A compact smooth perturbation. -/
  | compact (f : S)
  /-- The spatially constant field `z ↦ μ^{1/2}(v)`. -/
  | maxwellian

/-- Evaluate a compact cutoff input, or the spatially constant Maxwellian field `z ↦ μ^{1/2}(v)`. -/
def AMUXY.JFA.FixedCutoffField.field : FixedCutoffField → Phase → ℝ
  | .compact f => f
  | .maxwellian => fun z => maxwellianDerivative [] z.2

/-- A fixed cutoff field is smooth. -/
theorem AMUXY.JFA.FixedCutoffField.smooth (f : FixedCutoffField) : ContDiff ℝ ∞ f.field := by
  cases f with
  | compact f => exact f.property.1
  | maxwellian => exact (maxwellianDerivative []).smooth'.comp contDiff_snd

/-- A fixed cutoff field has Schwartz velocity slices for all mixed derivatives. -/
theorem AMUXY.JFA.FixedCutoffField.schwartzSlices (f : FixedCutoffField) :
    HasSchwartzCollisionSlices f.field := by
  cases f with
  | compact f => exact hasSchwartzCollisionSlices_of_core f
  | maxwellian => exact hasSchwartzCollisionSlices_maxwellian

/-- Every mixed derivative of a fixed field factors as `G_{1/16}(v) F(z)` with `F` smooth and either
compact or a fixed Schwartz velocity profile. -/
private theorem AMUXY.JFA.FixedCutoffField.exists_factor (f : FixedCutoffField) (a : A) :
    ∃ F : Phase → ℝ, ContDiff ℝ ∞ F ∧
      (HasCompactSupport F ∨ ∃ q : SV, F = fun z => q z.2) ∧
      D f.field a = (fun z => G (1 / 16) z.2 * F z) := by
  cases f with
  | compact f =>
    obtain ⟨F, hF⟩ := exists_cutoffFactor_of_core f a
    exact ⟨F, F.property.1, Or.inl F.property.2, hF⟩
  | maxwellian =>
    obtain ⟨F, hF⟩ := exists_cutoffFactor_of_maxwellian a
    exact ⟨fun z => F z.2, F.smooth'.comp contDiff_snd, Or.inr ⟨F, rfl⟩, hF⟩

/-- If `g = G_{1/16}(v) F` has compact support, so does `F`, since the Gaussian never vanishes. -/
private theorem AMUXY.JFA.hasCompactSupport_gaussianFactor
    {g F : Phase → ℝ} (hg : HasCompactSupport g)
    (hF : g = fun z => G (1 / 16) z.2 * F z) : HasCompactSupport F := by
  apply hg.of_isClosed_subset (isClosed_tsupport F) (closure_mono ?_)
  intro z hz
  change g z ≠ 0
  rw [hF]
  exact mul_ne_zero (Real.exp_ne_zero _) hz

/-! ### The uniform bound -/

/-- Fixed differentiated inputs, at least one of them compact, give an absolutely integrable phase
pairing with the weighted test `⟨v⟩^r h`. Each truncated pairing, for any kernel `J` with a smaller
collision measure, satisfies the same bound `C · phaseComponentNorm K h`. The proof writes the two
derivatives as `G_{1/16}(v) F` (`FixedCutoffField.exists_factor`). It applies
`exists_lintegral_phaseBackgroundIntegrand_le_weightedTest` with the slice bounds of
`exists_cutoffSliceBounds_of_fixedProfile`, and uses that a smaller collision measure gives a
smaller absolute integral. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_fixedCutoffField_weightedTest
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (f g : FixedCutoffField)
    (hc : HasCompactSupport f.field ∨ HasCompactSupport g.field) (a b : A)
    (E : List V) (r : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : S,
      Integrable (phaseBackgroundIntegrand (maxwellianDerivative E) (D f.field a) (D g.field b)
        (phaseBracketMul r h)) ((ν).prod K.collisionMeasure) ∧
      ∀ J : CollisionKernel 3, J.collisionMeasure ≤ K.collisionMeasure →
        ‖phaseBackgroundPairing J (maxwellianDerivative E) (D f.field a) (D g.field b)
          (phaseBracketMul r h)‖ₑ ≤ C * phaseComponentNorm K h := by
  obtain ⟨F, hF, hFc, hFe⟩ := f.exists_factor a
  obtain ⟨Q, hQ, hQc, hQe⟩ := g.exists_factor b
  obtain ⟨A₀, L, _, hA₀, _, hA, hL, _⟩ := hK.exists_cutoffSliceBounds_of_fixedProfile hsoft hF hFc
  obtain ⟨_, _, B, _, hB, _, _, hBg⟩ := hK.exists_cutoffSliceBounds_of_fixedProfile hsoft hQ hQc
  have hX : ∃ X : Set V, IsCompact X ∧
      ∀ x ∉ X, (∀ v, F (x, v) = 0) ∨ (∀ v, Q (x, v) = 0) := by
    rcases hc with hc | hc
    · obtain ⟨R, _, hR⟩ := exists_phase_support_radius
        (hasCompactSupport_gaussianFactor (hasCompactSupport_smoothPhaseDerivatives hc a) hFe)
      refine ⟨closedBall 0 R, isCompact_closedBall _ _, fun x hx => Or.inl fun v => ?_⟩
      by_contra h
      exact hx (mem_closedBall_zero_iff.mpr (hR (x, v) h).1)
    · obtain ⟨R, _, hR⟩ := exists_phase_support_radius
        (hasCompactSupport_gaussianFactor (hasCompactSupport_smoothPhaseDerivatives hc b) hQe)
      refine ⟨closedBall 0 R, isCompact_closedBall _ _, fun x hx => Or.inr fun v => ?_⟩
      by_contra h
      exact hx (mem_closedBall_zero_iff.mpr (hR (x, v) h).1)
  obtain ⟨X, hX, hx⟩ := hX
  obtain ⟨C, hC, h⟩ := hK.exists_lintegral_phaseBackgroundIntegrand_le_weightedTest hsoft
    (by norm_num : (0 : ℝ) < 1 / 16) E r hF.continuous.measurable hQ.continuous.measurable
    hA₀ hA hL hB hBg hX hx
  refine ⟨ENNReal.ofReal (1 / 2) * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun u => ?_⟩
  let U := phaseBackgroundIntegrand (maxwellianDerivative E) (D f.field a) (D g.field b)
    (phaseBracketMul r u)
  have hU : Measurable U := by
    have h₀ := (contDiff_smoothPhaseDerivatives f.smooth a).continuous.measurable
    have h₁ := (contDiff_smoothPhaseDerivatives g.smooth b).continuous.measurable
    have h₂ := (contDiff_phaseBracketMul r u.property.1).continuous.measurable
    have h₃ := (maxwellianDerivative E).continuous.measurable
    unfold U phaseBackgroundIntegrand backgroundCollisionIntegrand
      perturbationInputDifference backgroundTestDifference
    fun_prop
  have hBound := h u
  rw [← hFe, ← hQe] at hBound
  have hD := (hK.exists_smoothSliceEnergy_le (u.property.1.of_le (by simp)) u.property.2).1
  have hNorm := (phaseComponentNorm_ne_top u.property.1.continuous.measurable).2
    ⟨u.property.1.continuous.memLp_of_hasCompactSupport u.property.2, hD⟩
  have hInt : Integrable U ((ν).prod K.collisionMeasure) :=
    ⟨hU.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2
      (hBound.trans_lt (ENNReal.mul_ne_top hC hNorm).lt_top)⟩
  refine ⟨hInt, fun J hJ => ?_⟩
  have hSub := Measure.prod_mono (μ := ν) le_rfl hJ
  rw [phaseBackgroundPairing_eq_integral_of_integrable (hInt.mono_measure hSub),
    enorm_mul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num), mul_assoc]
  exact mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm U).trans
    ((lintegral_mono' hSub le_rfl).trans hBound))

end KineticTheory.Boltzmann
