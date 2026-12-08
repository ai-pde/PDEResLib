import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Weights.CutoffGaussianTransfer
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.ComponentNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.CoreCollisionLinearity

/-! # The weighted cutoff tests are uniformly bounded

The test `⟨v⟩^r h` carries a polynomial weight that the uniform cutoff bound of
`Adjoint/Cutoff/UniformCutoff.lean` cannot absorb by itself. When both inputs carry a common
Gaussian `G_a(v)`, `CutoffGaussianTransfer.lean` moves part of it onto the test. Then `G_a ⟨v⟩^r h`
costs only the collision component norm of `h`.

## Main results

* `schwartz_lipschitzWith`: a Schwartz function is Lipschitz with its first seminorm.
* `IsPowerLawNonCutoff.exists_lintegral_phaseBackgroundIntegrand_le_weightedTest`: the absolute
  phase integral with inputs `G_a f`, `G_a g` and test `⟨v⟩^r h` is at most
  `C · phaseComponentNorm K h`. It holds for the full kernel, hence for every restriction of its
  collision measure.

## Implementation notes

The weight on the test is not small, but it is harmless: `G_a ⟨v⟩^r` is bounded together with its
gradient. A bounded Lipschitz velocity multiplier is bounded in the collision component norm.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "G" => backgroundGaussian

/-- A velocity Schwartz function is Lipschitz with its first uniform seminorm. -/
theorem AMUXY.JFA.schwartz_lipschitzWith
    (u : S) : LipschitzWith (SchwartzMap.seminorm ℝ 0 1 u).toNNReal u
  := by
  refine lipschitzWith_of_nnnorm_fderiv_le u.differentiable fun v => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (apply_nonneg _ _),
    ← norm_iteratedFDeriv_one]
  exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ u 1 v

/-- For two fixed inputs with Gaussian velocity decay, an extra bracket on the test can be absorbed
into the transferred Gaussian. The resulting absolute bound holds for every restriction of the
collision measure. The transfer identity rewrites the integrand with background `G_a ∂^E μ^{1/2}`
and test `G_a ⟨v⟩^r h`. The background satisfies the hypotheses of
`exists_lintegral_phaseBackgroundIntegrand_le_slice` (`exists_cutoffGaussianBackground_bounds`), and
`G_a ⟨v⟩^r` is a bounded Lipschitz multiplier in the collision component norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_phaseBackgroundIntegrand_le_weightedTest
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {a : ℝ} (ha : 0 < a) (E : List V) (r : ℝ)
    {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ≥0∞} {A : ℝ} {L : ℝ≥0} (hA : 0 ≤ A)
    (hAf : ∀ z, |f z| ≤ A) (hLf : ∀ x : V, LipschitzWith L (fun v => f (x, v)))
    (hB : B ≠ ⊤) (hBg : ∀ x : V, nonIsotropicEnergy K (fun v => g (x, v)) ≤ B)
    {X : Set V} (hX : IsCompact X)
    (hZero : ∀ x ∉ X, (∀ v, f (x, v) = 0) ∨ (∀ v, g (x, v) = 0)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (h : smoothCollisionCore),
      (∫⁻ q : V × Z, ‖phaseBackgroundIntegrand (maxwellianDerivative E)
        (fun z => G a z.2 * f z) (fun z => G a z.2 * g z)
        (phaseBracketMul r h) q‖ₑ ∂((volume : Measure V).prod K.collisionMeasure)) ≤
        C * phaseComponentNorm K h := by
  obtain ⟨m, M, hM, hm, hm₀, hm₁⟩ := exists_cutoffGaussianBackground_bounds ha E
  obtain ⟨C, hC, h⟩ := hK.exists_lintegral_phaseBackgroundIntegrand_le_slice m hM hm₀ hm₁
    hf hg hA hAf hLf hB hBg hX hZero
  let q := weightedSchwartzCLM r (cutoffGaussianSchwartz a ha)
  obtain ⟨D, hD, hMul⟩ := hK.exists_componentNorm_mul_le hsoft
    (q.continuous.measurable.comp measurable_snd)
    (A := (SchwartzMap.seminorm ℝ 0 0 q).toNNReal)
    (fun z => by
      rw [Real.coe_toNNReal _ (apply_nonneg _ _), ← Real.norm_eq_abs]
      exact SchwartzMap.norm_le_seminorm ℝ q z.2)
    (fun _ => schwartz_lipschitzWith q)
  refine ⟨C * D, ENNReal.mul_ne_top hC hD, fun u => ?_⟩
  let H := (fun z : Phase => q z.2) * (u : Phase → ℝ)
  have hH : ContDiff ℝ ∞ H := (q.smooth'.comp contDiff_snd).mul u.property.1
  have hHc : HasCompactSupport H := u.property.2.mul_left
  have hH' : H = (fun z : Phase => G a z.2 * phaseBracketMul r u z) := by
    funext z
    simp only [H, q, Pi.mul_apply, weightedSchwartzCLM_apply, cutoffGaussianSchwartz_apply,
      phaseBracketMul]
    ring
  obtain ⟨_, Q, hQ, hHQ⟩ := hK.exists_smoothSliceEnergy_le (hH.of_le (by simp)) hHc
  simp_rw [phaseBackgroundIntegrand_gaussian_transfer]
  rw [show (fun v => G a v * maxwellianDerivative E v) = (m : V → ℝ) from (funext hm).symm, ← hH']
  refine (h hH.continuous.measurable (fun x => ne_top_of_le_ne_top hQ (hHQ x))).trans ?_
  change C * sliceDissipation K H ^ (1 / 2 : ℝ) ≤ _
  have hE : sliceDissipation K H ^ (1 / 2 : ℝ) ≤ phaseComponentNorm K H := by
    rw [phaseComponentNorm, sliceDissipation_eq_eLpNorm_sq K hH.continuous.measurable,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    exact le_add_self
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (hE.trans (hMul u.property.1.continuous.measurable))

end KineticTheory.Boltzmann
