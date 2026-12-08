import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedVelocity.GaussianDerivativeTransfer
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.VelocityIntegerSobolev
import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection

/-! # Bounded Gaussian multipliers in the weighted collision estimates

The local commutator alternatives of Corollary 3.15 in [AMUXY12], as used in Proposition 4.6,
carry the Gaussian damping `μ^{a}` on the inputs, for instance `‖μ^{1/40} W^{ℓ-|β|} ∂ g‖_{H^s}`.
This file removes these Gaussian factors in favour of ordinary norms: multiplication by `μ^a`
absorbs any polynomial weight `⟨v⟩^p` in the Bessel potential norms `H^r`, and the `H¹` norm of
`μ^a g` is bounded by the `L²` norms of `g` and its first coordinate derivatives.

## Main results

* `exists_enorm_gaussianLocalized_weightedSchwartz_le`: `‖μ^a ⟨v⟩^p g‖_{H^r} ≤ C ‖g‖_{H^r}`.
* `exists_eLpNorm_gaussianLocalized_gradient_le`:
  `‖∇(μ^a g)‖_{L²} + ‖μ^a g‖_{L²} ≤ C (‖g‖_{L²} + ∑_j ‖∂_j g‖_{L²})`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap LineDeriv

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "B[" r ", " u "]" =>
  (BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM (u : S)) :
    BesselPotentialSpace V ℂ r 2)
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "N₂" => fun (g : S) => eLpNorm (g : V → ℝ) 2 volume

/-- The Gaussian factor absorbs polynomial velocity weights in Bessel norms:
`‖μ^a ⟨v⟩^p g‖_{H^r} ≤ C ‖g‖_{H^r}` for Schwartz `g`, with `C` depending on `p, r, a`. -/
theorem exists_enorm_gaussianLocalized_weightedSchwartz_le (p r a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S,
      ‖B[r, gaussianLocalized a ha (weightedSchwartzCLM p g)]‖ₑ ≤ C * ‖B[r, g]‖ₑ := by
  let φ := weightedSchwartzCLM p (stdMaxwellianPowerRealSchwartz 3 a ha)
  obtain ⟨C, hC, h⟩ := exists_enorm_bessel_mulSchwartz_le r φ
  refine ⟨C, hC, fun g => ?_⟩
  have he : gaussianLocalized a ha (weightedSchwartzCLM p g) =
      SchwartzMap.smulLeftCLM ℝ (φ : V → ℝ) g := by
    ext v
    rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth]
    simp only [φ, gaussianLocalized_apply, weightedSchwartzCLM_apply,
      stdMaxwellianPowerRealSchwartz_apply, smul_eq_mul]
    ring
  rw [he]
  exact h g

/-- The `L²` norm of the gradient is bounded by the sum of the `L²` norms of the three coordinate
derivatives. -/
private theorem eLpNorm_velocityGradient_le (g : S) :
    eLpNorm (fderiv ℝ g) 2 volume ≤ ∑ i : Fin 3, N₂ (∂_{b i} g) := by
  let F (i : Fin 3) (v : V) := ‖(∂_{b i} g : S) v‖
  have hF (i : Fin 3) : AEStronglyMeasurable (F i) volume :=
    ((SchwartzMap.continuous _).norm).aestronglyMeasurable
  have h := eLpNorm_sum_le (μ := (volume : Measure V)) (p := 2) (f := F)
    (s := Finset.univ) (fun i _ => hF i) (by norm_num)
  refine (eLpNorm_mono (g := ∑ i, F i) (fun v => ?_)).trans ?_
  · rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact norm_fderiv_velocity_le g v
  · exact h.trans_eq (Finset.sum_congr rfl fun i _ => eLpNorm_norm _)

/-- Only one velocity derivative is needed on the second field in the
high-first-order branch of the weight commutator:
`‖∇(μ^a g)‖_{L²} + ‖μ^a g‖_{L²} ≤ C (‖g‖_{L²} + ∑_j ‖∂_j g‖_{L²})`. -/
theorem exists_eLpNorm_gaussianLocalized_gradient_le (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S,
      eLpNorm (fderiv ℝ (gaussianLocalized a ha g)) 2 volume +
        N₂ (gaussianLocalized a ha g) ≤ C * (N₂ g + ∑ j : Fin 3, N₂ (∂_{b j} g)) := by
  let φ := stdMaxwellianPowerRealSchwartz 3 a ha
  let P := SchwartzMap.seminorm ℝ 0 0 φ
  let Q := SchwartzMap.seminorm ℝ 0 1 φ
  have hP : 0 ≤ P := apply_nonneg _ _
  have hQ : 0 ≤ Q := apply_nonneg _ _
  refine ⟨ENNReal.ofReal P + ENNReal.ofReal Q, by finiteness, fun g => ?_⟩
  let U := gaussianLocalized a ha g
  have he : (U : V → ℝ) = fun v => φ v * g v := funext (fun v => by
    rw [gaussianLocalized_apply, stdMaxwellianPowerRealSchwartz_apply])
  have hφ (v : V) : ‖φ v‖ ≤ P := SchwartzMap.norm_le_seminorm ℝ φ v
  have hDφ (v : V) : ‖fderiv ℝ φ v‖ ≤ Q := by
    simpa only [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ 1 v
  have hU : N₂ U ≤ ENNReal.ofReal P * N₂ g := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
    exact Filter.Eventually.of_forall fun v => by
      rw [congrFun he v, norm_mul]
      exact mul_le_mul_of_nonneg_right (hφ v) (norm_nonneg _)
  let X (v : V) := φ v • fderiv ℝ g v
  let Y (v : V) := g v • fderiv ℝ φ v
  have hx : Continuous X := φ.continuous.smul (g.smooth'.continuous_fderiv (by simp))
  have hy : Continuous Y := g.continuous.smul (φ.smooth'.continuous_fderiv (by simp))
  have hX : eLpNorm X 2 volume ≤ ENNReal.ofReal P * ∑ j : Fin 3, N₂ (∂_{b j} g) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fderiv ℝ g) (c := P) ?_ 2).trans ?_
    · exact Filter.Eventually.of_forall fun v => by
        rw [show X v = φ v • fderiv ℝ g v from rfl, norm_smul]
        exact mul_le_mul_of_nonneg_right (hφ v) (norm_nonneg _)
    · exact mul_le_mul' le_rfl (eLpNorm_velocityGradient_le g)
  have hY : eLpNorm Y 2 volume ≤ ENNReal.ofReal Q * N₂ g := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
    exact Filter.Eventually.of_forall fun v => by
      rw [show Y v = g v • fderiv ℝ φ v from rfl, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hDφ v) (norm_nonneg _)
  have hDerivative : fderiv ℝ U = X + Y := by
    funext v
    rw [he, fderiv_fun_mul φ.differentiable.differentiableAt g.differentiable.differentiableAt]
    rfl
  rw [hDerivative]
  refine (add_le_add ((eLpNorm_add_le hx.aestronglyMeasurable hy.aestronglyMeasurable
    (by norm_num)).trans (add_le_add hX hY)) hU).trans ?_
  simp only [add_mul, mul_add]
  calc
    _ = ENNReal.ofReal P * N₂ g + ENNReal.ofReal P * (∑ j : Fin 3, N₂ (∂_{b j} g)) +
        ENNReal.ofReal Q * N₂ g := by ac_rfl
    _ ≤ _ + ENNReal.ofReal Q * (∑ j : Fin 3, N₂ (∂_{b j} g)) := le_self_add
    _ = _ := by ac_rfl

end KineticTheory.Boltzmann.AMUXY.JFA
