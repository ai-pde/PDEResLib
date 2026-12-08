import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.DampedHighOrderPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.GaussianFactors
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.WeightCommutator
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Multiplication

/-! # Gaussian-weighted velocity derivatives in Proposition 4.5

Proposition 4.5 of [AMUXY12] measures the source field in `‖μ^{1/104} f‖_{H^{|α|+|β|}}`. In the
velocity estimate the derivatives `∂_β f` appear multiplied by a slightly stronger Gaussian. This
file transfers them: conjugating `∂_e` by the Gaussian multiplier `μ^b` gives
`μ^b ∂_e g = ∂_e(μ^b g) + b ⟨v, e⟩ μ^b g`, and the polynomial coefficients produced by iterating
this are absorbed by a Schwartz multiplier `μ^{a-b}`. The estimates are in the velocity Bessel
potential spaces `H^s(ℝ³)`.

## Main results

* `hasFDerivAt_maxwellianPower`: `D(μ^b)(x) = -b μ(x)^b ⟨x, ·⟩`.
* `enorm_bessel_lineDeriv_le`: `‖∂_e u‖_{H^s} ≤ 2π |e| ‖u‖_{H^{s+1}}`.
* `exists_enorm_bessel_mulSchwartz_le`: Schwartz multipliers are bounded on `H^s`.
* `exists_gaussianLocalized_lineDeriv_le`: for `0 < b < a`,
  `‖μ^a ∂_{e₁} ⋯ ∂_{e_k} g‖_{H^s} ≤ C ‖μ^b g‖_{H^{s+k}}`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ContDiff ENNReal SchwartzMap FourierTransform LineDeriv RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "M" => stdMaxwellian 3
local notation "B[" s ", " g "]" =>
  (BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM (g : S)) :
    BesselPotentialSpace V ℂ s 2)

/-- Pointwise multiplication of Schwartz functions. -/
private abbrev mulSchwartz (φ g : S) : S := SchwartzMap.smulLeftCLM ℝ (φ : V → ℝ) g

/-- Pointwise formula for `mulSchwartz`. -/
private theorem mulSchwartz_apply (φ g : S) (v : V) : mulSchwartz φ g v = φ v * g v :=
  SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth g v

/-- One directional derivative conjugated by the Gaussian multiplier:
`f ↦ ∂_e f + b ⟨v, e⟩ f`, so that `μ^b ∂_e g = conjugateDirection b e (μ^b g)`. -/
private def conjugateDirection (b : ℝ) (e : V) (f : S) : S :=
  (∂_{e} f) + SchwartzMap.smulLeftCLM ℝ (fun v : V => b * ⟪v, e⟫) f

/-- The derivative of a real power of the standard Maxwellian:
`D(μ^b)(x) = -b μ(x)^b ⟨x, ·⟩`. -/
theorem hasFDerivAt_maxwellianPower (b : ℝ) (x : V) :
    HasFDerivAt (fun v : V => M v ^ b) ((-(b * M x ^ b)) • innerSL ℝ x) x := by
  let c := (((2 : ℝ) * Real.pi) ^ (-(3 : ℝ) / 2)) ^ b
  have h := (hasFDerivAt_backgroundGaussian (b / 2) x).const_mul c
  have he : (fun v : V => c * backgroundGaussian (b / 2) v) = fun v => M v ^ b := by
    funext v
    simpa only [c, backgroundGaussian, neg_div, neg_mul] using (maxwellian_power_gaussian v b).symm
  rw [he] at h
  refine h.congr_fderiv ?_
  ext e
  rw [← congrFun he x]
  simp only [smul_apply, smul_eq_mul]
  change c * (backgroundGaussian (b / 2) x * (-(b / 2) * (2 * ⟪x, e⟫))) =
    -(b * (c * backgroundGaussian (b / 2) x)) * ⟪x, e⟫
  ring

/-- The Gaussian localization of `∂_e g` is the conjugated derivative of the localization. -/
private theorem gaussianLocalized_lineDeriv (b : ℝ) (hb : 0 < b) (e : V) (g : S) :
    gaussianLocalized b hb (∂_{e} g) = conjugateDirection b e (gaussianLocalized b hb g) := by
  ext v
  have hg := (g.differentiable.differentiableAt (x := v)).hasFDerivAt
  have h := ((hasFDerivAt_maxwellianPower b v).mul hg).fderiv
  change fderiv ℝ (fun w : V => M w ^ b * g w) v = _ at h
  have hA : (gaussianLocalized b hb g : V → ℝ) = fun v => M v ^ b * g v :=
    funext (gaussianLocalized_apply b hb g)
  have hp : (fun v : V => b * ⟪v, e⟫).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const b).mul (Function.hasTemperateGrowth_inner_left e)
  simp only [conjugateDirection, add_apply, SchwartzMap.smulLeftCLM_apply_apply hp, smul_eq_mul,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, gaussianLocalized_apply]
  rw [hA, h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change _ = M v ^ b * fderiv ℝ g v e + g v * (-(b * M v ^ b) * ⟪v, e⟫) +
    b * ⟪v, e⟫ * (M v ^ b * g v)
  ring

/-- Moving a Schwartz multiplier `φ` past a conjugated derivative: the result is a derivative of
`φ u` plus `u` times the new multiplier `b ⟨v, e⟩ φ - ∂_e φ`. -/
private theorem mulSchwartz_conjugateDirection (b : ℝ) (e : V) (φ u : S) :
    mulSchwartz φ (conjugateDirection b e u) =
      (∂_{e} (mulSchwartz φ u)) +
        mulSchwartz (SchwartzMap.smulLeftCLM ℝ (fun v : V => b * ⟪v, e⟫) φ - ∂_{e} φ) u := by
  ext v
  have hp : (fun v : V => b * ⟪v, e⟫).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const b).mul (Function.hasTemperateGrowth_inner_left e)
  have hprod : (mulSchwartz φ u : V → ℝ) = fun v => φ v * u v := funext (mulSchwartz_apply φ u)
  simp only [mulSchwartz_apply, conjugateDirection, add_apply, sub_apply,
    SchwartzMap.smulLeftCLM_apply_apply hp, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [hprod, fderiv_fun_mul φ.differentiable.differentiableAt u.differentiable.differentiableAt]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- A directional derivative costs one ordinary Bessel-Sobolev order:
`‖∂_e u‖_{H^s} ≤ 2π |e| ‖u‖_{H^{s+1}}`, by the Fourier multiplier `2πi ⟨ξ, e⟩`. -/
theorem enorm_bessel_lineDeriv_le (s : ℝ) (e : V) (u : S) :
    ‖B[s, ∂_{e} u]‖ₑ ≤ ENNReal.ofReal (2 * Real.pi * ‖e‖) * ‖B[s + 1, u]‖ₑ := by
  let U := B[s + 1, u]
  let D := BesselPotentialSpace.lineDerivCLM ℂ e U
  have hD := BesselPotentialSpace.norm_lineDerivCLM_le e U
  have hs : s + 1 - 1 = s := by ring
  have cast_norm {r t : ℝ} (h : r = t) (u : BesselPotentialSpace V ℂ r 2) :
      ‖u‖ = ‖(h ▸ u : BesselPotentialSpace V ℂ t 2)‖ := by subst t; rfl
  have cast_distribution {r t : ℝ} (h : r = t) (u : BesselPotentialSpace V ℂ r 2) :
      (h ▸ u : BesselPotentialSpace V ℂ t 2).toDistribution = u.toDistribution := by subst t; rfl
  have he : ‖D‖ = ‖B[s, ∂_{e} u]‖ := by
    rw [cast_norm hs D]
    congr 1
    apply BesselPotentialSpace.ext
    rw [cast_distribution, BesselPotentialSpace.toDistribution_lineDerivCLM,
      BesselPotentialSpace.toDistribution_ofSchwartz,
      BesselPotentialSpace.toDistribution_ofSchwartz,
      TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]
    congr 1
    ext x
    rw [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have he' := (Complex.ofRealCLM.hasFDerivAt.comp x
      u.differentiable.differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun L : V →L[ℝ] ℂ => L e) he'
  have h := ENNReal.ofReal_le_ofReal (he ▸ hD)
  rwa [ENNReal.ofReal_mul (by positivity), ofReal_norm, ofReal_norm] at h

/-- Real Schwartz multipliers are bounded in velocity Bessel-Sobolev norms:
`‖φ g‖_{H^s} ≤ C ‖g‖_{H^s}` with `C` depending on `s` and `φ`. -/
theorem exists_enorm_bessel_mulSchwartz_le (s : ℝ) (φ : S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S, ‖B[s, mulSchwartz φ g]‖ₑ ≤ C * ‖B[s, g]‖ₑ := by
  let Φ := φ.postcompCLM Complex.ofRealCLM
  let C := 2 ^ (|s| / 2) * ∫ ζ : V, (1 + ‖ζ‖ ^ 2) ^ (|s| / 2) * ‖𝓕 (Φ : V → ℂ) ζ‖
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun g => ?_⟩
  have h := BesselPotentialSpace.norm_ofSchwartz_smulLeftCLM_le (s := s) Φ
    (g.postcompCLM Complex.ofRealCLM)
  have he : SchwartzMap.smulLeftCLM ℂ (Φ : V → ℂ) (g.postcompCLM Complex.ofRealCLM) =
      (mulSchwartz φ g).postcompCLM Complex.ofRealCLM := by
    ext v
    rw [SchwartzMap.smulLeftCLM_apply_apply Φ.hasTemperateGrowth]
    simp only [Φ, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      mulSchwartz_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [he] at h
  change _ ≤ C * _ at h
  have h' := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_mul hC, ofReal_norm, ofReal_norm] at h'

/-- A Schwartz multiplier absorbs the polynomial coefficients of any
iterated Gaussian-conjugated velocity derivative: `‖φ · (∏ conjugated ∂_{e_i}) g‖_{H^s}` is at
most `C ‖g‖_{H^{s+k}}` for a word of length `k`. -/
private theorem exists_enorm_damped_conjugateDeriv_le (E : List V) (b s : ℝ) (φ : S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S,
      ‖B[s, mulSchwartz φ (E.foldr (conjugateDirection b) g)]‖ₑ ≤
        C * ‖B[s + E.length, g]‖ₑ := by
  induction E generalizing s φ with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, add_zero]
    exact exists_enorm_bessel_mulSchwartz_le s φ
  | cons e E ih =>
    let ψ := SchwartzMap.smulLeftCLM ℝ (fun v : V => b * ⟪v, e⟫) φ - ∂_{e} φ
    obtain ⟨A, hA, h₁⟩ := ih (s + 1) φ
    obtain ⟨C, hC, h₂⟩ := ih s ψ
    let L := ENNReal.ofReal (2 * Real.pi * ‖e‖)
    refine ⟨L * A + C, by unfold L; finiteness, fun g => ?_⟩
    let u := E.foldr (conjugateDirection b) g
    change ‖B[s, mulSchwartz φ (conjugateDirection b e u)]‖ₑ ≤ _
    rw [mulSchwartz_conjugateDirection]
    have he : B[s, (∂_{e} (mulSchwartz φ u)) + mulSchwartz ψ u] =
        B[s, ∂_{e} (mulSchwartz φ u)] + B[s, mulSchwartz ψ u] := by
      apply BesselPotentialSpace.ext
      simp only [BesselPotentialSpace.toDistribution_ofSchwartz,
        BesselPotentialSpace.toDistribution_add, map_add]
    change ‖B[s, (∂_{e} (mulSchwartz φ u)) + mulSchwartz ψ u]‖ₑ ≤ _
    rw [he, List.length_cons, Nat.cast_succ, ← add_assoc]
    have hE : s + (E.length : ℝ) ≤ s + (E.length : ℝ) + 1 := by linarith
    have he' : s + 1 + (E.length : ℝ) = s + (E.length : ℝ) + 1 := by ring
    have h₁' := h₁ g
    rw [he'] at h₁'
    rw [add_mul]
    exact (enorm_add_le _ _).trans (add_le_add
      ((enorm_bessel_lineDeriv_le s e (mulSchwartz φ u)).trans
        ((mul_le_mul' le_rfl h₁').trans_eq (mul_assoc _ _ _).symm))
      ((h₂ g).trans (mul_le_mul' le_rfl (enorm_velocityBessel_schwartz_le hE g))))

/-- Iterating `gaussianLocalized_lineDeriv`: `μ^b ∂^E g` is the iterated conjugated derivative of
`μ^b g`. -/
private theorem gaussianLocalized_foldr_lineDeriv (E : List V) (b : ℝ) (hb : 0 < b) (g : S) :
    gaussianLocalized b hb (E.foldr (fun e u => ∂_{e} u) g) =
      E.foldr (conjugateDirection b) (gaussianLocalized b hb g) := by
  induction E with
  | nil => rfl
  | cons e E ih => simp only [List.foldr_cons, gaussianLocalized_lineDeriv, ih]

/-- The loss of a small Gaussian exponent controls the unweighted
derivatives of a Gaussian-weighted input: for `0 < b < a` and a word `E` of length `k`,
`‖μ^a ∂^E g‖_{H^s} ≤ C ‖μ^b g‖_{H^{s+k}}`. -/
theorem exists_gaussianLocalized_lineDeriv_le {a b : ℝ} (hb : 0 < b) (hab : b < a)
    (E : List V) (s : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S,
      ‖B[s, gaussianLocalized a (hb.trans hab) (E.foldr (fun e u => ∂_{e} u) g)]‖ₑ ≤
        C * ‖B[s + E.length, gaussianLocalized b hb g]‖ₑ := by
  let φ := stdMaxwellianPowerRealSchwartz 3 (a - b) (sub_pos.mpr hab)
  obtain ⟨C, hC, h⟩ := exists_enorm_damped_conjugateDeriv_le E b s φ
  refine ⟨C, hC, fun g => ?_⟩
  have hφ (u : S) : gaussianLocalized a (hb.trans hab) u =
      mulSchwartz φ (gaussianLocalized b hb u) := by
    ext v
    simp only [gaussianLocalized_apply, mulSchwartz_apply, φ, stdMaxwellianPowerRealSchwartz_apply,
      ← mul_assoc, ← Real.rpow_add (stdMaxwellian_pos v), sub_add_cancel]
  rw [hφ, gaussianLocalized_foldr_lineDeriv]
  exact h (gaussianLocalized b hb g)

end KineticTheory.Boltzmann.AMUXY.JFA
