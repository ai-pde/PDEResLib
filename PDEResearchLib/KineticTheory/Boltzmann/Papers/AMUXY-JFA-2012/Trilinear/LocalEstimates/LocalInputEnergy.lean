import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.LocalizedSchwartz
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalSegmentMoment
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.LocalHardy
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Slab
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Multiplication

/-! # Local relative velocities in AMUXY Proposition 3.3

Proposition 3.3 of [AMUXY12] bounds `(Γ(f, g), h)` for all `γ > -3`. The proof splits the kinetic
factor `|v - v_*|^γ` into the part with `|v - v_*| ≥ 1`, treated as in Proposition 3.1, and the
singular local part with `|v - v_*| ≤ 1`. For the local part the input square
`∫ μ_*^{1/2} (f'_* g' - f_* g)² dμ_K` is split into a term with the increment of `f`, controlled by
`|||μ^{1/40} f|||² ‖μ^{1/40} g‖²_{L^∞}`, and a term with the increment of `g`, controlled through
the
segment bound and a translated Hardy inequality by `‖μ^{1/40} f‖²_{L²} ‖μ^{1/40} g‖²_{H^α}` with
`α = max(-γ/2, 1)`.

## Main results

* `IsPowerLawNonCutoff.exists_gaussianWeightedInputEnergy_local_le`: the local input square.
* `AMUXY.JFA.exists_gaussianWeightedTestEnergy_one_le`: the test side, bounded by `|||h|||²`.
* `IsPowerLawNonCutoff.exists_gaussianWeightedInputEnergy_le_local`: the full input square.
* `IsPowerLawNonCutoff.exists_collisionForm_le_local`: Proposition 3.3,
  `|(Γ(f, g), h)| ≲ (‖f‖_{L²_{s+γ/2}} |||g||| + ‖g‖_{L²_{s+γ/2}} |||f||| + min(…)`
  `+ |||μ^{1/40} f||| ‖μ^{1/40} g‖_{L^∞}`
  `+ ‖μ^{1/40} f‖_{L²} ‖μ^{1/60} g‖_{H^{max(-γ/2,1)}}) |||h|||`,
  with the minimum `min(‖f‖_{L²} ‖g‖_{L²_{s+γ/2}}, ‖f‖_{L²_{s+γ/2}} ‖g‖_{L²})`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal FourierTransform NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Local notation for `V × V`. -/
local notation "P" => V × V
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1
/-- Local notation for `P × S`. -/
local notation "Z" => P × S
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- Restrict the relative speed to the interval `(0, 1]`. -/
private def AMUXY.JFA.localKernel (K : CollisionKernel 3) : CollisionKernel 3 :=
  { K with
    kin := fun r => if r ∈ Ioc 0 1 then K.kin r else 0
    kin_nonneg := fun r => by
      split_ifs
      · exact K.kin_nonneg r
      · exact le_rfl }

/-- Restriction of the kinetic factor decreases the collision measure. -/
private theorem AMUXY.JFA.localKernel_collisionMeasure_le (K : CollisionKernel 3) :
    (localKernel K).collisionMeasure ≤ K.collisionMeasure := by
  unfold CollisionKernel.collisionMeasure
  apply withDensity_mono
  apply ae_of_all
  intro x
  apply ENNReal.ofReal_le_ofReal
  unfold CollisionKernel.B
  apply mul_le_mul_of_nonneg_right _ (K.ang_nonneg _)
  dsimp only [localKernel]
  split_ifs
  · exact le_rfl
  · exact K.kin_nonneg _

/-- Under the local collision measure the relative speed lies in `(0, 1]` almost everywhere. -/
private theorem AMUXY.JFA.ae_localKernel (K : CollisionKernel 3) :
    ∀ᵐ x : Z ∂(localKernel K).collisionMeasure, ‖x.1.1 - x.1.2‖ ∈ Ioc 0 1 := by
  have hm : MeasurableSet {x : Z | ‖x.1.1 - x.1.2‖ ∈ Ioc (0 : ℝ) 1} :=
    measurableSet_Ioc.preimage (by fun_prop)
  rw [ae_iff]
  change (localKernel K).collisionMeasure {x : Z | ‖x.1.1 - x.1.2‖ ∈ Ioc 0 1}ᶜ = 0
  rw [CollisionKernel.collisionMeasure, withDensity_apply _ hm.compl,
    ← lintegral_indicator hm.compl]
  rw [← lintegral_zero (μ := ((volume : Measure V).prod (volume : Measure V)).prod
    (sphereMeasure 3))]
  apply lintegral_congr
  intro x
  by_cases h : ‖x.1.1 - x.1.2‖ ∈ Ioc (0 : ℝ) 1
  · have h' : x ∉ {x : Z | ‖x.1.1 - x.1.2‖ ∈ Ioc (0 : ℝ) 1}ᶜ := not_not_intro h
    rw [indicator_of_notMem h']
  · have h' : x ∈ {x : Z | ‖x.1.1 - x.1.2‖ ∈ Ioc (0 : ℝ) 1}ᶜ := h
    rw [indicator_of_mem h']
    simp only [localKernel, CollisionKernel.B, if_neg h, zero_mul, ENNReal.ofReal_zero]

/-- After pulling out both equal Gaussian weights, a Gaussian remains at local relative speed. -/
private theorem AMUXY.JFA.localGaussianFactor_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v u : V, ‖v - u‖ ≤ 1 →
      Real.sqrt (M u) / (M v ^ (1 / 40 : ℝ) * M u ^ (1 / 40 : ℝ)) ^ 2 ≤
        A * M v ^ (1 / 10 : ℝ) := by
  let c : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hpow (a : ℝ) (v : V) : M v ^ a = c ^ a * Real.exp (-(a / 2 * ‖v‖ ^ 2)) := by
    rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
    congr 2
    ring
  let A : ℝ := c ^ (3 / 10 : ℝ) * Real.exp (9 / 40)
  refine ⟨A, by dsimp only [A]; positivity, fun v u hvu => ?_⟩
  have hnorm : ‖v‖ ≤ ‖u‖ + 1 := by
    have h := norm_add_le (v - u) u
    rw [sub_add_cancel] at h
    linarith
  have hsq : ‖v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg v) hnorm 2, sq_nonneg (‖u‖ - 1)]
  have hExp : -(9 / 40 * ‖u‖ ^ 2) + 1 / 40 * ‖v‖ ^ 2 ≤
      9 / 40 - 1 / 20 * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg ‖v‖]
  rw [Real.sqrt_eq_rpow, hpow, hpow, hpow, hpow]
  unfold A
  have he : (c ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 / 2 * ‖u‖ ^ 2))) /
      ((c ^ (1 / 40 : ℝ) * Real.exp (-(1 / 40 / 2 * ‖v‖ ^ 2))) *
        (c ^ (1 / 40 : ℝ) * Real.exp (-(1 / 40 / 2 * ‖u‖ ^ 2)))) ^ 2 =
      c ^ (2 / 5 : ℝ) * Real.exp (-(9 / 40 * ‖u‖ ^ 2) + 1 / 40 * ‖v‖ ^ 2) := by
    simp only [mul_pow, ← Real.exp_nat_mul]
    rw [show (c ^ (1 / 40 : ℝ)) ^ 2 = c ^ (1 / 20 : ℝ) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
      norm_num]
    rw [show (c ^ (1 / 20 : ℝ) * _) * (c ^ (1 / 20 : ℝ) * _) =
      (c ^ (1 / 20 : ℝ) * c ^ (1 / 20 : ℝ)) *
        (Real.exp ((2 : ℕ) * -(1 / 40 / 2 * ‖v‖ ^ 2)) *
          Real.exp ((2 : ℕ) * -(1 / 40 / 2 * ‖u‖ ^ 2))) by ac_rfl,
      mul_div_mul_comm, ← Real.rpow_add hc, ← Real.exp_add, ← Real.exp_sub, ← Real.rpow_sub hc]
    congr 2 <;> ring
  rw [he, mul_mul_mul_comm, ← Real.rpow_add hc, ← Real.exp_add,
    show (3 / 10 : ℝ) + 1 / 10 = 2 / 5 by norm_num]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.rpow_nonneg hc.le _)

/-- Apply the segment bound and the translated Hardy inequality to the local increment. -/
private theorem AMUXY.JFA.lintegral_local_increment_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) :
    let α := max (-γ / 2) 1
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f g : 𝓢(V, ℝ),
      (∫⁻ x : Z, ENNReal.ofReal
        ((g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2 * f x.1.2 ^ 2)
        ∂(localKernel K).collisionMeasure) ≤
      A * ‖(BesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
        BesselPotentialSpace V ℂ α 2)‖ₑ ^ 2 * weightedVelocityEnergy 0 f := by
  intro α
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  let σ := max (-(γ + 2) / 2) 0
  have hσ : 0 ≤ σ := le_max_right _ _
  have hσ' : σ < 1 := max_lt (by linarith [hK.neg_three_lt_gamma]) (by norm_num)
  have he : -(2 * σ) = min (γ + 2) 0 := by
    dsimp only [σ]
    by_cases hp : 0 ≤ γ + 2
    · rw [min_eq_right hp, max_eq_right (by linarith)]
      ring
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      ring
  have ha : σ + 1 = α := by
    dsimp only [σ, α]
    by_cases hp : 0 ≤ γ + 2
    · rw [max_eq_right (by linarith : -(γ + 2) / 2 ≤ 0), max_eq_right (by linarith)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ -(γ + 2) / 2), max_eq_left (by linarith)]
      ring
  obtain ⟨D, hD, hGr⟩ := exists_lintegral_relative_rpow_fderiv_le_bessel hσ hσ'
  let A := 2 ^ (3 : ℕ) * ((C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)) * D
  refine ⟨A, by dsimp only [A]; finiteness, fun f g => ?_⟩
  let J := localKernel K
  have hJ : Measurable J.kin :=
    Measurable.ite measurableSet_Ioc hk measurable_const
  let u (x : Z) := (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2
  have hu : Measurable u := by unfold u; fun_prop
  have hs (w : V) : (∫⁻ v : V, ∫⁻ τ : S, ENNReal.ofReal (J.B (v - w) τ * u ((v, w), τ))
      ∂sphereMeasure 3) ≤
      A * ‖(BesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
        BesselPotentialSpace V ℂ α 2)‖ₑ ^ 2 * ENNReal.ofReal (bracket w ^ (0 : ℝ)) := by
    have hρ (v : V) (τ : S) : ENNReal.ofReal (J.B (v - w) τ * u ((v, w), τ)) =
        if ‖v - w‖ ∈ Ioc (0 : ℝ) 1 then
          ENNReal.ofReal (K.ang (⟪v - w, (τ : V)⟫ / ‖v - w‖) * ‖v - w‖ ^ γ) *
            ‖g (postVel v w τ) - g v‖ₑ ^ (2 : ℕ) else 0 := by
      dsimp only [J, localKernel, CollisionKernel.B, u]
      split_ifs with hr
      · rw [hK.kinetic_power _ hr.1, mul_comm (‖v - w‖ ^ γ), ENNReal.ofReal_mul
          (mul_nonneg (K.ang_nonneg _) (Real.rpow_nonneg hr.1.le _))]
        congr 1
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      · simp only [zero_mul, ENNReal.ofReal_zero]
    simp only [hρ, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    refine (lintegral_localCollisionDifference_sq_le hC hK.forward_supported hK.s_lt_one
      γ w (g.smooth 1)).trans ?_
    have heB := congrArg (fun t : ℝ => ‖(BesselPotentialSpace.ofSchwartz
      (g.postcompCLM Complex.ofRealCLM) : BesselPotentialSpace V ℂ t 2)‖ₑ) ha
    have h := hGr g w
    rw [he, heB] at h
    exact (mul_le_mul_right h _).trans_eq (by unfold A; ac_rfl)
  exact lintegral_mul_partner_sq_le_of_slice_le J hJ hK.measurable_angular hu
    (fun _ => sq_nonneg _) hs f.continuous.measurable

/-- Pointwise bound for the local input square after the Gaussian factors have been pulled out:
the product difference splits into an `f`-increment term and a `g`-increment term, each with the
remaining Gaussian weights. -/
private theorem AMUXY.JFA.localGaussian_inputPointwise {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAh : ∀ v u : V, ‖v - u‖ ≤ 1 →
      Real.sqrt (M u) / (M v ^ (1 / 40 : ℝ) * M u ^ (1 / 40 : ℝ)) ^ 2 ≤
        A * M v ^ (1 / 10 : ℝ))
    (hB' : ∀ v : V, M v ^ (1 / 10 : ℝ) ≤ B)
    (f g : 𝓢(V, ℝ)) (x : Z) (hr : ‖x.1.1 - x.1.2‖ ≤ 1) :
    let F := gaussianLocalized (1 / 40) (by norm_num) f
    let G := gaussianLocalized (1 / 40) (by norm_num) g
    let Sup := eLpNorm (G : V → ℝ) ⊤ volume
    let X (p : P × P) := ENNReal.ofReal (M p.1.1 ^ (1 / 10 : ℝ) * (F p.2.2 - F p.1.2) ^ 2)
    let Y (p : P × P) := ENNReal.ofReal ((G p.2.1 - G p.1.1) ^ 2 * F p.2.2 ^ 2)
    ENNReal.ofReal (Real.sqrt (M x.1.2) * perturbationInputDifference f g (collisionPair x) ^ 2) ≤
      2 * ENNReal.ofReal A *
        (Sup ^ 2 * X (collisionPair x) + ENNReal.ofReal B * Y (collisionPair x)) := by
  intro F G Sup X Y
  let a := ENNReal.ofReal A
  let b := ENNReal.ofReal B
  have hF (v : V) : F v = M v ^ (1 / 40 : ℝ) * f v := gaussianLocalized_apply _ _ _ _
  have hG (v : V) : G v = M v ^ (1 / 40 : ℝ) * g v := gaussianLocalized_apply _ _ _ _
  have hGsup (v : V) : ‖G v‖ₑ ≤ Sup := by
    change _ ≤ eLpNorm (G : V → ℝ) ⊤ volume
    rw [eLpNorm_exponent_top]
    exact enorm_le_eLpNormEssSup_of_continuous G.continuous v
  let v := x.1.1
  let u := x.1.2
  let v' := postVel v u x.2
  let u' := postVelStar v u x.2
  let m := M v ^ (1 / 40 : ℝ) * M u ^ (1 / 40 : ℝ)
  let W := Real.sqrt (M u) / m ^ 2
  have hm : 0 < m := mul_pos
    (Real.rpow_pos_of_pos (stdMaxwellian_pos v) _) (Real.rpow_pos_of_pos (stdMaxwellian_pos u) _)
  have hm' : M v' ^ (1 / 40 : ℝ) * M u' ^ (1 / 40 : ℝ) = m :=
    stdMaxwellian_rpow_mul_post v u x.2 (norm_eq_of_mem_sphere x.2) _
  have hEq : F u' * G v' - F u * G v = m * perturbationInputDifference f g (collisionPair x) := by
    rw [hF u', hF u, hG v', hG v]
    dsimp only [perturbationInputDifference, collisionPair]
    change _ = m * (f u' * g v' - f u * g v)
    calc
      _ = (M v' ^ (1 / 40 : ℝ) * M u' ^ (1 / 40 : ℝ)) * (f u' * g v') -
          m * (f u * g v) := by unfold m; ring
      _ = _ := by rw [hm']; ring
  have hRestore : Real.sqrt (M u) * perturbationInputDifference f g (collisionPair x) ^ 2 =
      W * (F u' * G v' - F u * G v) ^ 2 := by
    change _ = (Real.sqrt (M u) / m ^ 2) * (F u' * G v' - F u * G v) ^ 2
    rw [hEq, mul_pow m (perturbationInputDifference f g (collisionPair x)) 2,
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')]
  have hW₀ : 0 ≤ W := by dsimp only [W]; positivity
  have hW := hAh v u hr
  have hWB := hW.trans (mul_le_mul_of_nonneg_left (hB' v) hA)
  let T := (F u' - F u) * G v
  let Q := F u' * (G v' - G v)
  have hsplit : F u' * G v' - F u * G v = T + Q := by unfold T Q; ring
  have hs : W * (T + Q) ^ 2 ≤ 2 *
      (A * (M v ^ (1 / 10 : ℝ) * (F u' - F u) ^ 2 * G v ^ 2) +
        A * B * ((G v' - G v) ^ 2 * F u' ^ 2)) := by
    calc
      _ ≤ W * (2 * (T ^ 2 + Q ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (T - Q)]) hW₀
      _ = 2 * (W * T ^ 2 + W * Q ^ 2) := by ring
      _ ≤ 2 * ((A * M v ^ (1 / 10 : ℝ)) * T ^ 2 + A * B * Q ^ 2) := by
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right hW (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hWB (sq_nonneg _))) (by norm_num)
      _ = _ := by unfold T Q; ring
  rw [hRestore, hsplit]
  refine (ENNReal.ofReal_le_ofReal hs).trans ?_
  have hM₀ : 0 ≤ M v ^ (1 / 10 : ℝ) := Real.rpow_nonneg (stdMaxwellian_pos v).le _
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hA,
    ENNReal.ofReal_mul (mul_nonneg hA hB), ENNReal.ofReal_mul hA,
    ENNReal.ofReal_mul (mul_nonneg hM₀ (sq_nonneg _))]
  have he : ENNReal.ofReal (G v ^ 2) ≤ Sup ^ 2 := by
    rw [← sq_abs (G v), ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
    exact pow_le_pow_left' (hGsup v) 2
  change 2 * (a * (X (collisionPair x) * ENNReal.ofReal (G v ^ 2)) +
    (a * b) * Y (collisionPair x)) ≤ _
  rw [mul_assoc 2, mul_add a, mul_assoc a b, mul_comm (X (collisionPair x))]
  exact mul_le_mul_right (add_le_add_left
    (mul_le_mul_right (mul_le_mul_left he _) _) _) _

/-- The local input square split into the first-input energy term and the
endpoint Sobolev term. Detailed balance puts the same equal Gaussian
powers in both terms of the product difference. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_gaussianWeightedInputEnergy_local_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) :
    let α := max (-γ / 2) 1
    let U := gaussianLocalized (1 / 40) (by norm_num)
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f g : 𝓢(V, ℝ),
      gaussianWeightedInputEnergy (localKernel K) 1 f g ≤ A *
        (nonIsotropicEnergy K (U f) * eLpNorm (U g : V → ℝ) ⊤ volume ^ 2 +
          weightedVelocityEnergy 0 (U f) *
            ‖(BesselPotentialSpace.ofSchwartz ((U g).postcompCLM Complex.ofRealCLM) :
              BesselPotentialSpace V ℂ α 2)‖ₑ ^ 2) := by
  intro α U
  -- Constants: the Gaussian left at local relative speed, a bound for `μ^{1/10}`, the comparison
  -- of the `μ^{1/10}`-weighted increment energy with `|||·|||²`, and the local increment bound.
  obtain ⟨A, hA, hAh⟩ := localGaussianFactor_le
  obtain ⟨B, hB, hBh⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le 3 0
    (a := 1 / 10) (by norm_num)
  have hB' (v : V) : M v ^ (1 / 10 : ℝ) ≤ B := by simpa using hBh 0 v
  obtain ⟨C, hC, hCw⟩ := hK.exists_collisionDifferenceEnergyWith_maxwellianPower_le
    (ρ := 1 / 10) (by norm_num)
  obtain ⟨D, hD, hDw⟩ := lintegral_local_increment_le hK hk
  obtain ⟨E, hE, hEw⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  let J := localKernel K
  have hJm : Measurable J.kin := Measurable.ite measurableSet_Ioc hk measurable_const
  let a := ENNReal.ofReal A
  let b := ENNReal.ofReal B
  let L := 2 * a * (C + b * D)
  refine ⟨L, by dsimp only [L, a, b]; finiteness, fun f g => ?_⟩
  let F := U f
  let G := U g
  let Sup := eLpNorm (G : V → ℝ) ⊤ volume
  let H := ‖(BesselPotentialSpace.ofSchwartz (G.postcompCLM Complex.ofRealCLM) :
    BesselPotentialSpace V ℂ α 2)‖ₑ
  have hFfin : nonIsotropicEnergy K F ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hEw F)
  let X (p : P × P) := ENNReal.ofReal (M p.1.1 ^ (1 / 10 : ℝ) * (F p.2.2 - F p.1.2) ^ 2)
  let Y (p : P × P) := ENNReal.ofReal ((G p.2.1 - G p.1.1) ^ 2 * F p.2.2 ^ 2)
  have hX : Measurable X := by simp only [X, stdMaxwellian_def]; fun_prop
  have hY : Measurable Y := by unfold Y; fun_prop
  -- The first-input term: exchange the particle labels, then compare with `|||F|||²`.
  have hXX : (∫⁻ x : Z, X (collisionPair x) ∂J.collisionMeasure) ≤ C * nonIsotropicEnergy K F := by
    refine (lintegral_mono' (localKernel_collisionMeasure_le K) (fun _ => le_rfl)).trans ?_
    rw [lintegral_collisionPair_swap_labels K hk hK.measurable_angular hX]
    exact hCw F.continuous.measurable hFfin
  -- The second-input term: after reversal it is the local increment bound with `‖G‖_{H^α}`.
  have hYY : (∫⁻ x : Z, Y (collisionPair x) ∂J.collisionMeasure) ≤
      D * H ^ 2 * weightedVelocityEnergy 0 F := by
    rw [← lintegral_map hY continuous_collisionPair.measurable,
      map_collisionPair_eq J hJm hK.measurable_angular,
      lintegral_map hY (continuous_swap.comp continuous_collisionPair).measurable]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (hDw F G)
    simp only [Y, Function.comp_apply, collisionPair, Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub (G (postVel x.1.1 x.1.2 x.2)) (G x.1.1), neg_sq]
  -- Split the input square pointwise on the local region and integrate the two terms.
  unfold gaussianWeightedInputEnergy
  simp only [Pi.one_apply, one_mul]
  refine (lintegral_mono_ae (g := fun x => 2 * a *
      (Sup ^ 2 * X (collisionPair x) + b * Y (collisionPair x))) ?_).trans ?_
  · filter_upwards [ae_localKernel K] with x hr
    exact localGaussian_inputPointwise hA hB hAh hB' f g x hr.2
  · have hm₁ : Measurable (fun x : Z => Sup ^ 2 * X (collisionPair x)) :=
      (hX.comp continuous_collisionPair.measurable).const_mul _
    have hm₂ : Measurable (fun x : Z => b * Y (collisionPair x)) :=
      (hY.comp continuous_collisionPair.measurable).const_mul _
    have hm : Measurable (fun x : Z => Sup ^ 2 * X (collisionPair x) + b * Y (collisionPair x)) :=
      hm₁.add hm₂
    have hXm : Measurable (fun x : Z => X (collisionPair x)) :=
      hX.comp continuous_collisionPair.measurable
    have hYm : Measurable (fun x : Z => Y (collisionPair x)) :=
      hY.comp continuous_collisionPair.measurable
    rw [lintegral_const_mul _ hm, lintegral_add_left hm₁,
      lintegral_const_mul _ hXm, lintegral_const_mul _ hYm]
    have hx := mul_le_mul_right hXX (Sup ^ 2)
    have hy := mul_le_mul_right hYY b
    refine (mul_le_mul_right (add_le_add hx hy) _).trans ?_
    let S₁ := nonIsotropicEnergy K F * Sup ^ 2
    let S₂ := weightedVelocityEnergy 0 F * H ^ 2
    have hEq : Sup ^ 2 * (C * nonIsotropicEnergy K F) +
        b * (D * H ^ 2 * weightedVelocityEnergy 0 F) = C * S₁ + (b * D) * S₂ := by
      unfold S₁ S₂
      ac_rfl
    rw [hEq]
    change _ ≤ (2 * a) * (C + b * D) * (S₁ + S₂)
    rw [mul_assoc (2 * a), mul_add (C + b * D)]
    exact mul_le_mul_right (add_le_add
      (mul_le_mul_left le_self_add S₁) (mul_le_mul_left le_add_self S₂)) _

/-- Dominate the collision measure by the local piece and a multiple of the regularized measure. -/
private theorem AMUXY.JFA.collisionMeasure_le_local_add_regularized
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) :
    K.collisionMeasure ≤ (localKernel K).collisionMeasure +
      ENNReal.ofReal ((2 : ℝ) ^ |γ|) • (K.regularizedPower γ).collisionMeasure := by
  let μ := ((volume : Measure V).prod (volume : Measure V)).prod (sphereMeasure 3)
  let R := K.regularizedPower γ
  let J := localKernel K
  let Q := ENNReal.ofReal ((2 : ℝ) ^ |γ|)
  let d (L : CollisionKernel 3) (x : Z) := ENNReal.ofReal (L.B (x.1.1 - x.1.2) x.2)
  have hD (L : CollisionKernel 3) (hLm : Measurable L.kin) (hLa : Measurable L.ang) :
      Measurable (d L) := (L.measurable_B_comp hLm hLa (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hR : Measurable R.kin := by
    change Measurable (fun r : ℝ => (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  have hJ : Measurable J.kin := Measurable.ite measurableSet_Ioc hk measurable_const
  change μ.withDensity (d K) ≤ μ.withDensity (d J) + Q • μ.withDensity (d R)
  rw [← withDensity_smul _ (hD R hR hK.measurable_angular),
    ← withDensity_add_left (hD J hJ hK.measurable_angular)]
  apply withDensity_mono
  have hset : MeasurableSet {x : P | x.1 ≠ x.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hp : ∀ᵐ x : P ∂((volume : Measure V).prod (volume : Measure V)), x.1 ≠ x.2 := by
    rw [Measure.ae_prod_iff_ae_ae hset]
    exact ae_of_all _ fun v => ((volume : Measure V).ae_ne v).mono fun _ h => h.symm
  filter_upwards [Measure.ae_prod_iff_ae_ae (hset.preimage measurable_fst) |>.mpr
    (hp.mono fun _ hp => ae_of_all (sphereMeasure 3) fun _ => hp)] with x hx
  let z := x.1.1 - x.1.2
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  change d K x ≤ d J x + Q * d R x
  by_cases h : r ≤ 1
  · have he : d K x = d J x := by
      dsimp only [d, J, localKernel, CollisionKernel.B]
      rw [if_pos (show ‖x.1.1 - x.1.2‖ ∈ Ioc (0 : ℝ) 1 from ⟨hr, h⟩)]
    exact he.le.trans le_self_add
  · have hRkin : R.kin r = bracket r ^ γ := by
      simp only [R, CollisionKernel.regularizedPower, bracket_rpow_eq, Real.norm_eq_abs, sq_abs]
    have hKin : r ^ γ ≤ (2 : ℝ) ^ |γ| * bracket r ^ γ := by
      by_cases hg : 0 ≤ γ
      · have hbr : r ≤ bracket r := by
          simpa only [Real.norm_eq_abs, abs_of_pos hr] using norm_le_bracket r
        exact (Real.rpow_le_rpow hr.le hbr hg).trans (le_mul_of_one_le_left
          (bracket_rpow_nonneg _ _) (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
      · have hbr : bracket r ≤ 2 * r := by
          simpa only [Real.norm_eq_abs, abs_of_pos hr] using
            bracket_le_two_mul_norm (show 1 ≤ ‖r‖ by
              simpa only [Real.norm_eq_abs, abs_of_pos hr] using (le_of_not_ge h))
        have hh := Real.rpow_le_rpow_of_nonpos (bracket_pos r) hbr (le_of_not_ge hg)
        rw [Real.mul_rpow (by norm_num) hr.le] at hh
        have hC : (2 : ℝ) ^ |γ| * 2 ^ γ = 1 := by
          rw [← Real.rpow_add (by norm_num), abs_of_nonpos (le_of_not_ge hg), neg_add_cancel,
            Real.rpow_zero]
        have hh' := mul_le_mul_of_nonneg_left hh
          (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) |γ|)
        rwa [← mul_assoc, hC, one_mul] at hh'
    refine le_trans ?_ (le_add_self)
    dsimp only [d, Pi.smul_apply, smul_eq_mul, CollisionKernel.B]
    change ENNReal.ofReal (K.kin r * _) ≤ Q * ENNReal.ofReal (R.kin r * _)
    dsimp only [Q]
    rw [hK.kinetic_power _ hr, hRkin, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hKin (K.ang_nonneg _))

/-- Trade the narrower Gaussian for the wider one using bounded Sobolev multiplication. -/
private theorem AMUXY.JFA.gaussianLocalized_enorm_bessel_le (α : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : 𝓢(V, ℝ),
      ‖(BesselPotentialSpace.ofSchwartz ((gaussianLocalized (1 / 40) (by norm_num) g).postcompCLM
        Complex.ofRealCLM) : BesselPotentialSpace V ℂ α 2)‖ₑ ≤ C *
      ‖(BesselPotentialSpace.ofSchwartz ((gaussianLocalized (1 / 60) (by norm_num) g).postcompCLM
        Complex.ofRealCLM) : BesselPotentialSpace V ℂ α 2)‖ₑ := by
  let φ := stdMaxwellianPowerSchwartz 3 (1 / 120) (by norm_num)
  let C : ℝ := 2 ^ (|α| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (|α| / 2) * ‖𝓕 (φ : V → ℂ) ζ‖
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun g => ?_⟩
  let F := (gaussianLocalized (1 / 60) (by norm_num) g).postcompCLM Complex.ofRealCLM
  have he : (gaussianLocalized (1 / 40) (by norm_num) g).postcompCLM Complex.ofRealCLM =
      SchwartzMap.smulLeftCLM ℂ (φ : V → ℂ) F := by
    ext v
    simp only [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth,
      F, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, gaussianLocalized_apply,
      φ, stdMaxwellianPowerSchwartz_apply, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    rw [← mul_assoc, ← Real.rpow_add (stdMaxwellian_pos v),
      show (1 / 120 : ℝ) + 1 / 60 = 1 / 40 by norm_num]
  rw [he]
  have h := ENNReal.ofReal_le_ofReal (BesselPotentialSpace.norm_ofSchwartz_smulLeftCLM_le
    (s := α) φ F)
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (C * _) at h
  simpa only [ENNReal.ofReal_mul hC, ofReal_norm] using h

/-- Control the unredistributed Gaussian test energy by the non-isotropic energy. -/
theorem AMUXY.JFA.exists_gaussianWeightedTestEnergy_one_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {h : V → ℝ}, Measurable h → nonIsotropicEnergy K h ≠ ⊤ →
      gaussianWeightedTestEnergy K 1 h ≤ A * nonIsotropicEnergy K h := by
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  obtain ⟨A, hA, hA'⟩ := hK.exists_collisionDifferenceEnergyWith_maxwellianPower_le
    (ρ := 1 / 2) (by norm_num)
  obtain ⟨B, hB, hB'⟩ := hC.exists_lintegral_maxwellianPowerDifferenceEnergy_le
    hK.forward_supported (by decide) hK.s_pos.le hK.s_lt_one
    (by push_cast; linarith [hK.s_pos, hK.neg_three_lt_gamma]) hkin
    (a := 1 / 4) (by norm_num)
  obtain ⟨D, hD, hD'⟩ := hK.exists_weightedVelocityEnergy_le
  refine ⟨2 * A + 3 * B * D, by finiteness, fun {h} hh hhE => ?_⟩
  refine (gaussianWeightedTestEnergy_one_le K hk hK.measurable_angular hh).trans ?_
  have hpow (v : V) : Real.sqrt (Real.sqrt (M v)) = M v ^ (1 / 4 : ℝ) := by
    simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul (stdMaxwellian_pos v).le]
    congr 1
    norm_num
  simp_rw [hpow]
  simp only [Real.sqrt_eq_rpow, add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_right (hA' hh hhE) _)
    (mul_le_mul_right ((hB' h hh).trans (mul_le_mul_right (hD' hh) B)) _)

/-- The redistributed input square for Proposition 3.3. This estimate
is the Schwartz-core input for the local continuity argument. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_gaussianWeightedInputEnergy_le_local
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    let α := max (-γ / 2) 1
    let β := γ + 2 * s
    let U := gaussianLocalized (1 / 40) (by norm_num)
    let W := gaussianLocalized (1 / 60) (by norm_num)
    let E := nonIsotropicEnergy K
    let L := weightedVelocityEnergy
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f g : 𝓢(V, ℝ),
      gaussianWeightedInputEnergy K 1 f g ≤ A *
        (L β f * E g + L β g * E f + min (L 0 f * L β g) (L β f * L 0 g) +
          E (U f) * eLpNorm (U g : V → ℝ) ⊤ volume ^ 2 +
          L 0 (U f) * ‖(BesselPotentialSpace.ofSchwartz ((W g).postcompCLM Complex.ofRealCLM) :
            BesselPotentialSpace V ℂ α 2)‖ₑ ^ 2) := by
  intro α β U W E L₀
  -- The local piece is bounded by `exists_gaussianWeightedInputEnergy_local_le`, the rest by the
  -- input estimate for the regularized kinetic power `⟨v - v_*⟩^γ`.
  obtain ⟨b, hb, hasymp⟩ := hK.grazing_asymptotic
  obtain ⟨A, hA, hI⟩ := hK.exists_gaussianWeightedInputEnergy_local_le hk
  obtain ⟨B, hB, hReg⟩ := exists_gaussianWeightedInputEnergy_regularizedPower_le
    K hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hb hK.forward_supported hK.measurable_angular
    hK.angular_mass_finite hk hkin hasymp
  obtain ⟨D, hD, hW⟩ := gaussianLocalized_enorm_bessel_le α
  let Q := ENNReal.ofReal ((2 : ℝ) ^ |γ|)
  let L := A + A * D ^ 2 + Q * B
  refine ⟨L, by dsimp only [L, Q]; finiteness, fun f g => ?_⟩
  let Wβ (f : V → ℝ) := weightedVelocityEnergy β f
  let W₀ (f : V → ℝ) := weightedVelocityEnergy 0 f
  let Sup := eLpNorm (U g : V → ℝ) ⊤ volume
  let H := ‖(BesselPotentialSpace.ofSchwartz ((W g).postcompCLM Complex.ofRealCLM) :
    BesselPotentialSpace V ℂ α 2)‖ₑ
  let X := Wβ f * E g + Wβ g * E f + min (W₀ f * Wβ g) (Wβ f * W₀ g)
  let Y := E (U f) * Sup ^ 2
  let Z' := W₀ (U f) * H ^ 2
  change gaussianWeightedInputEnergy K 1 f g ≤ L * (X + Y + Z')
  have h := lintegral_mono' (collisionMeasure_le_local_add_regularized hK hk)
    (fun (x : Z) => le_rfl (a := ENNReal.ofReal (Real.sqrt (M x.1.2) *
      perturbationInputDifference f g (collisionPair x) ^ 2)))
  -- The collision measure is at most the local measure plus `2^{|γ|}` times the regularized one.
  have hsplit : gaussianWeightedInputEnergy K 1 f g ≤
      gaussianWeightedInputEnergy (localKernel K) 1 f g +
        Q * gaussianWeightedInputEnergy (K.regularizedPower γ) 1 f g := by
    unfold gaussianWeightedInputEnergy
    simp only [Pi.one_apply, one_mul]
    rw [← smul_eq_mul (a := Q), ← lintegral_smul_measure, ← lintegral_add_measure]
    exact h
  have hloc := hI f g
  have hnorm := pow_le_pow_left' (hW g) 2
  rw [mul_pow] at hnorm
  have hloc' : gaussianWeightedInputEnergy (localKernel K) 1 f g ≤ A * (Y + D ^ 2 * Z') := by
    refine hloc.trans (mul_le_mul_right (add_le_add_right ?_ Y) A)
    exact (mul_le_mul_right hnorm (W₀ (U f))).trans_eq (by unfold Z'; ac_rfl)
  refine hsplit.trans ((add_le_add hloc' (mul_le_mul_right (hReg f g) Q)).trans ?_)
  change A * (Y + D ^ 2 * Z') + Q * (B * X) ≤ _
  have hLX : Q * B ≤ L := le_add_self
  have hLY : A ≤ L := le_self_add.trans le_self_add
  have hLZ : A * D ^ 2 ≤ L := le_add_self.trans le_self_add
  calc
    _ = (Q * B) * X + A * Y + (A * D ^ 2) * Z' := by
      rw [mul_add]
      ac_rfl
    _ ≤ L * X + L * Y + L * Z' := add_le_add
      (add_le_add (mul_le_mul_left hLX _) (mul_le_mul_left hLY _)) (mul_le_mul_left hLZ _)
    _ = _ := by rw [mul_add L (X + Y) Z', mul_add L X Y]

/-- Proposition 3.3, including the singular local term with the endpoint
Sobolev order `max(-γ/2,1)`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_collisionForm_le_local
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    let α := max (-γ / 2) 1
    let N (f : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume
    let J (f : V → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
    let U := gaussianLocalized (1 / 40) (by norm_num)
    let W := gaussianLocalized (1 / 60) (by norm_num)
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : 𝓢(V, ℝ),
      ‖collisionForm K f g h‖ₑ ≤
        C * (N f * J g + N g * J f +
          min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume) +
          J (U f) * eLpNorm (U g : V → ℝ) ⊤ volume +
          eLpNorm (U f : V → ℝ) 2 volume *
            ‖(BesselPotentialSpace.ofSchwartz ((W g).postcompCLM Complex.ofRealCLM) :
              BesselPotentialSpace V ℂ α 2)‖ₑ) * J h := by
  intro α N E U W
  -- Work with a kernel whose kinetic factor is measurable and equal to `r^γ`; it has the same
  -- collision measure.
  obtain ⟨R, hR, hk, hkin, he⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨L, hLt, hInputCore⟩ := hR.exists_gaussianWeightedInputEnergy_le_local hk hkin
  obtain ⟨T, hT, hTest⟩ := exists_gaussianWeightedTestEnergy_one_le hR hk hkin
  obtain ⟨J₀, hJ₀, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  let p : ℝ := 1 / 2
  have hp : 0 ≤ p := by norm_num [p]
  let C := ENNReal.ofReal (1 / 2) * (2 * L) ^ p * T ^ p
  have hCt : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp (by finiteness))) (ENNReal.rpow_ne_top_of_nonneg hp hT)
  refine ⟨C, hCt, fun f g h => ?_⟩
  let β := γ + 2 * s
  let E₂ (f : V → ℝ) := nonIsotropicEnergy R f
  let Wβ (f : V → ℝ) := weightedVelocityEnergy β f
  let W₀ (f : V → ℝ) := weightedVelocityEnergy 0 f
  let Sup := eLpNorm (U g : V → ℝ) ⊤ volume
  let H := ‖(BesselPotentialSpace.ofSchwartz ((W g).postcompCLM Complex.ofRealCLM) :
    BesselPotentialSpace V ℂ α 2)‖ₑ
  let X := Wβ f * E₂ g + Wβ g * E₂ f + min (W₀ f * Wβ g) (Wβ f * W₀ g)
  let Y := E₂ (U f) * Sup ^ 2
  let Z' := W₀ (U f) * H ^ 2
  have hE (g : V → ℝ) : E₂ g = nonIsotropicEnergy K g := by
    simp only [E₂, nonIsotropicEnergy, he]
  have hEh : nonIsotropicEnergy K h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch h)
  have hhE : E₂ h ≠ ⊤ := by rwa [hE]
  have hInput : gaussianWeightedInputEnergy R 1 f g ≤ L * (X + Y + Z') := hInputCore f g
  -- Cauchy–Schwarz: input square times test square, then take square roots term by term.
  rw [hK.collisionForm_eq_symmetricPairing, symmetricPerturbationPairing, he,
    ← symmetricPerturbationPairing]
  refine (enorm_symmetricPerturbationPairing_le_gaussianWeighted R hk hR.measurable_angular
    (w := 1) measurable_const (fun _ _ => zero_lt_one)
    f.continuous.measurable g.continuous.measurable h.continuous.measurable).trans ?_
  have hA₁ := ENNReal.rpow_le_rpow (mul_le_mul_right hInput 2) hp
  have hA₂ := ENNReal.rpow_le_rpow (hTest h.continuous.measurable hhE) hp
  refine (mul_le_mul_right (mul_le_mul' hA₁ hA₂) _).trans ?_
  have hS₁ := ENNReal.rpow_add_le_add_rpow (X + Y) Z' hp (by norm_num [p])
  have hS₂ := ENNReal.rpow_add_le_add_rpow X Y hp (by norm_num [p])
  have hS₃ := ENNReal.rpow_add_le_add_rpow (Wβ f * E₂ g + Wβ g * E₂ f)
    (min (W₀ f * Wβ g) (Wβ f * W₀ g)) hp (by norm_num [p])
  have hS₄ := ENNReal.rpow_add_le_add_rpow (Wβ f * E₂ g) (Wβ g * E₂ f) hp (by norm_num [p])
  have hM {x y : ℝ≥0∞} : (min x y) ^ p = min (x ^ p) (y ^ p) :=
    Monotone.map_min (fun _ _ h => ENNReal.rpow_le_rpow h hp)
  have hN (f : V → ℝ) : (Wβ f) ^ p = N f := by
    simpa only [Wβ, N, weightedVelocityEnergy, β, p,
      show 2 * (s + γ / 2) = γ + 2 * s by ring]
      using (eLpNorm_two_bracket_mul_eq (s + γ / 2) f).symm
  have hW₀ (f : V → ℝ) : (W₀ f) ^ p = eLpNorm f 2 volume := by
    simpa only [Real.rpow_zero, one_mul, W₀, weightedVelocityEnergy, mul_zero, p]
      using (eLpNorm_two_bracket_mul_eq 0 f).symm
  have hPow (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ p = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [p]
  have hfR (f : V → ℝ) : (E₂ f) ^ p = E f := by simp only [hE, E, p]
  have hSum : (X + Y + Z') ^ p ≤
      (Wβ f * E₂ g) ^ p + (Wβ g * E₂ f) ^ p +
        (min (W₀ f * Wβ g) (Wβ f * W₀ g)) ^ p + Y ^ p + Z' ^ p :=
    hS₁.trans (add_le_add_left
      (hS₂.trans (add_le_add_left (hS₃.trans (add_le_add_left hS₄ _)) _)) _)
  simp only [Y, Z', ENNReal.mul_rpow_of_nonneg _ _ hp, hN, hfR, hM, hW₀, hPow] at hSum
  have heq (x : ℝ≥0∞) : 2 * (L * x) = (2 * L) * x := (mul_assoc _ _ _).symm
  rw [heq, ENNReal.mul_rpow_of_nonneg (2 * L) _ hp,
    ENNReal.mul_rpow_of_nonneg T (E₂ h) hp, hfR]
  calc
    _ = C * (X + Y + Z') ^ p * E h := by unfold C; ac_rfl
    _ ≤ _ := mul_le_mul_left (mul_le_mul_right hSum C) (E h)

end KineticTheory.Boltzmann
