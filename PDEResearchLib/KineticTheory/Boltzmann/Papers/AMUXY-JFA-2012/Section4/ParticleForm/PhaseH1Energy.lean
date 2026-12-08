import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.VelocityH1Energy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.PhaseCollisionLeibniz
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.WeightedPhaseTermBounds

/-! # First velocity derivatives in the phase collision energy

The phase collision energy (the square of the `X⁰` norm of [AMUXY12], Section 4)

  `sliceDissipation K f = ∫_{ℝ³_x} |||f(x, ·)|||² dx`

is bounded on smooth compactly supported phase functions by an `H¹` norm in velocity. This
integrates the velocity estimates of `VelocityH1Energy` over `x`: the upper bound of
Proposition 2.2, `|||g|||² ≲ ‖⟨v⟩^{s+γ/2} g‖²_{H^s}`, and `H^s ⊂ H¹` for `s < 1`.

## Main results

* `IsPowerLawNonCutoff.exists_sliceDissipation_le_phaseH1`: in the soft range `γ + 2s ≤ 0`,
  `∫ |||f(x, ·)|||² dx ≤ C (‖f‖²_{L²} + ∑_j ‖∂_{v_j} f‖²_{L²})`.
* `IsPowerLawNonCutoff.exists_sliceDissipation_le_weightedPhaseH1`: for all admissible `s, γ`,
  the same bound with `g = ⟨v⟩^{s+γ/2} f` on the right.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal SchwartzMap LineDeriv

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Integrate a velocity-by-velocity bound with the phase (H^1_v) norm on its right: if
`|||f(x, ·)|||² ≤ C (‖g(x, ·)‖²_{L²} + ∑_j ‖∂_{v_j} g(x, ·)‖²_{L²})` for every `x`, then the
same holds after integration in `x`. -/
private theorem AMUXY.JFA.sliceDissipation_le_of_velocity_bound {K : CollisionKernel 3} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) {f g : Phase → ℝ} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ x : V, nonIsotropicEnergy K (fun v => f (x, v)) ≤
      C * (velocityL2Profile g x ^ 2 +
        ∑ j : Fin 3, velocityL2Profile (phaseDirectionalDerivative (0, b j) g) x ^ 2)) :
    sliceDissipation K f ≤ C * (eLpNorm g 2 volume ^ 2 +
      ∑ j : Fin 3, eLpNorm (phaseDirectionalDerivative (0, b j) g) 2 volume ^ 2) := by
  let G (j : Fin 3) := phaseDirectionalDerivative (0, b j) g
  let N := velocityL2Profile
  have hfm := hg.continuous.measurable
  have hgm (j : Fin 3) : Measurable (G j) := (contDiff_phaseDirectionalDerivative hg
    _).continuous.measurable
  unfold sliceDissipation
  refine (lintegral_mono hb).trans_eq ?_
  rw [lintegral_const_mul' _ _ hC, lintegral_add_left ((measurable_velocityL2Profile
    hfm).pow_const _)]
  congr 1
  have hNorm (F : Phase → ℝ) (hF : Measurable F) :
      (∫⁻ x, N F x ^ (2 : ℕ) ∂(volume : Measure V)) = eLpNorm F 2 volume ^ (2 : ℕ) := by
    rw [← eLpNorm_ennreal_two_sq, eLpNorm_velocityL2Profile hF]
  rw [hNorm g hfm, lintegral_finsetSum]
  · exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => hNorm (G j) (hgm j))
  · exact fun j _ => (measurable_velocityL2Profile (hgm j)).pow_const _

/-- Integrating the soft-potential velocity H¹ estimate gives
the phase bound with the same constant:
`∫ |||f(x, ·)|||² dx ≤ C (‖f‖²_{L²} + ∑_j ‖∂_{v_j} f‖²_{L²})` when `γ + 2s ≤ 0`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_sliceDissipation_le_phaseH1
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      sliceDissipation K f ≤ C * (eLpNorm f 2 volume ^ 2 +
        ∑ j : Fin 3, eLpNorm (phaseDirectionalDerivative (0, b j) f) 2 volume ^ 2) := by
  obtain ⟨C, hC, h⟩ := hK.exists_energy_le_velocityH1 hsoft
  refine ⟨C, hC, fun {f} hf hfc => sliceDissipation_le_of_velocity_bound hC hf fun x => ?_⟩
  have he := h (smoothVelocitySlice f hf hfc x)
  simp_rw [lineDeriv_smoothVelocitySlice hf hfc] at he
  exact he

/-- The weighted collision estimate keeps the soft-potential power in the
phase velocity (H^1_v) norm: with `g = ⟨v⟩^{s+γ/2} f`,
`∫ |||f(x, ·)|||² dx ≤ C (‖g‖²_{L²} + ∑_j ‖∂_{v_j} g‖²_{L²})`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_sliceDissipation_le_weightedPhaseH1
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      let g := phaseBracketMul (s + γ / 2) f
      sliceDissipation K f ≤ C * (eLpNorm g 2 volume ^ 2 +
        ∑ j : Fin 3, eLpNorm (phaseDirectionalDerivative (0, b j) g) 2 volume ^ 2) := by
  obtain ⟨C, hC, h⟩ := hK.exists_energy_le_weightedVelocityH1
  refine ⟨C, hC, fun {f} hf hfc => ?_⟩
  let p := s + γ / 2
  let g := phaseBracketMul p f
  let hg := contDiff_phaseBracketMul p hf
  let hgc := hasCompactSupport_phaseBracketMul p hfc
  refine sliceDissipation_le_of_velocity_bound hC hg fun x => ?_
  have hw : (fun v : V => bracket v ^ p).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  have he : SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ p)
      (smoothVelocitySlice f hf hfc x) =
      smoothVelocitySlice g hg hgc x := by
    ext v
    rw [SchwartzMap.smulLeftCLM_apply_apply hw]
    rfl
  have hBound := h (smoothVelocitySlice f hf hfc x)
  dsimp only at hBound
  change nonIsotropicEnergy K (fun v => f (x, v)) ≤ _ at hBound
  rw [he] at hBound
  have hD (j : Fin 3) :
      eLpNorm (⇑(∂_{b j} (smoothVelocitySlice g hg hgc x) : 𝓢(V, ℝ))) 2 volume =
      velocityL2Profile (phaseDirectionalDerivative (0, b j) g) x := by
    rw [lineDeriv_smoothVelocitySlice hg hgc]
    rfl
  change nonIsotropicEnergy K (fun v => f (x, v)) ≤
    C * (velocityL2Profile g x ^ 2 +
      ∑ j : Fin 3,
        eLpNorm (⇑(∂_{b j} (smoothVelocitySlice g hg hgc x) : 𝓢(V, ℝ))) 2 volume ^ 2) at hBound
  simpa only [hD] using hBound

end KineticTheory.Boltzmann
