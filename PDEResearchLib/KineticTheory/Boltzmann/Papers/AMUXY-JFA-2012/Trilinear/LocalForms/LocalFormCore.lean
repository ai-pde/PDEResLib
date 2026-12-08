import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalEstimates.LocalInputEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalBounds
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Embeddings.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.OrderEquivalence

/-! # The velocity topology for the local collision estimate

In the soft range, two available velocity derivatives on the second input
control the localized norms from Proposition 3.3. This is the topology used
for the local branch of the mixed phase-space estimates.

The estimates are stated for the input square `gaussianWeightedInputEnergy K 1 f g`, the integral
of `μ_*^{1/2} (f'_* g' - f_* g)²` against the collision measure, which is the input side of the
Cauchy–Schwarz splitting in Proposition 3.3 of [AMUXY12]. With `L r g = ∫ ⟨v⟩^r g²` and
`‖·‖_{H^t}` the velocity Bessel potential norms:

## Main results

* `IsPowerLawNonCutoff.exists_schwartz_energy_le_besselTwo`: `|||g|||² ≤ A ‖g‖²_{H²}` for
  `γ + 2s ≤ 0`.
* `IsPowerLawNonCutoff.exists_localInputEnergy_le_graph_besselTwo`:
  `E(f, g) ≤ C (‖f‖²_{L²} + |||f|||²) ‖g‖²_{H²}`.
* `IsPowerLawNonCutoff.exists_localInputEnergy_le_damped_besselTwo`:
  `E(f, g) ≤ C (‖f‖²_{L²} |||g|||² + |||f|||² Q(g))` with
  `Q(g) = ‖g‖²_{L²} + ‖μ^{1/40} g‖²_{H²} + ‖μ^{1/60} g‖²_{H²}`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal FourierTransform SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)
local notation "W" => gaussianLocalized (1 / 60) (by norm_num)
local notation "L" => weightedVelocityEnergy
local notation "B" "[" r "," g "]" =>
  (BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM (g : S)) :
    BesselPotentialSpace V ℂ r 2)

/-- Monotonicity of the velocity Sobolev norm on the real Schwartz core: `‖g‖_{H^r} ≤ ‖g‖_{H^t}` for
`r ≤ t`. -/
theorem AMUXY.JFA.enorm_velocityBessel_schwartz_le {r t : ℝ} (hrt : r ≤ t) (g : S) :
    ‖B[r, g]‖ₑ ≤ ‖B[t, g]‖ₑ :=
  BesselPotentialSpace.enorm_le_enorm_of_le hrt _ _ (by
    simp only [BesselPotentialSpace.toDistribution_ofSchwartz])

/-- A nonpositive weight lowers the weighted energy: `L r g ≤ L 0 g` for `r ≤ 0`. -/
private theorem AMUXY.JFA.weightedVelocityEnergy_nonpos_le (g : V → ℝ) {r : ℝ} (hr : r ≤ 0) :
    L r g ≤ L 0 g := by
  unfold weightedVelocityEnergy
  refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) hr)
    (sq_nonneg _)

/-- The ordinary square norm is controlled by the two-derivative norm: `‖g‖²_{L²} ≤ ‖g‖²_{H²}`. -/
theorem AMUXY.JFA.weightedVelocityEnergy_zero_schwartz_le (g : S) :
    L 0 g ≤ ‖B[2, g]‖ₑ ^ 2 := by
  rw [weightedVelocityEnergy_eq_eLpNorm_sq]
  have hzero : ‖B[0, g]‖ₑ = eLpNorm (g : V → ℝ) 2 volume := by
    rw [BesselPotentialSpace.enorm_ofSchwartz_zero]
    apply eLpNorm_congr_enorm_ae
    exact Filter.Eventually.of_forall fun v => by
      rw [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, ← ofReal_norm,
        Complex.norm_real, ofReal_norm]
  simp only [zero_div, Real.rpow_zero, one_mul, ← hzero]
  exact pow_le_pow_left' (enorm_velocityBessel_schwartz_le (by norm_num : (0 : ℝ) ≤ 2) g) _

/-- In the soft range the collision energy is bounded on the unweighted
two-derivative velocity Sobolev core. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_schwartz_energy_le_besselTwo
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ g : S, nonIsotropicEnergy K g ≤ A * ‖B[2, g]‖ₑ ^ 2 := by
  let p := s + γ / 2
  have hp : p ≤ 0 := by dsimp [p]; linarith
  obtain ⟨A, hA, hCore⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  obtain ⟨C, hC, hW⟩ :=
    WeightedBesselPotentialSpace.exists_norm_le_of_weight_le (E := V) (F := ℂ) s hp
  refine ⟨A * (ENNReal.ofReal C) ^ 2, by finiteness, fun g => ?_⟩
  let G := g.postcompCLM Complex.ofRealCLM
  let T (p : ℝ) : WeightedBesselPotentialSpace V ℂ s p 2 :=
    WeightedBesselPotentialSpace.ofSchwartz G
  have h := hW (T 0) (T p) (by simp [T, WeightedBesselPotentialSpace.toDistribution_ofSchwartz])
  change ‖T p‖ ≤ C * ‖T 0‖ at h
  have hh := ENNReal.ofReal_le_ofReal h
  simp only [ENNReal.ofReal_mul hC, ofReal_norm] at hh
  have hT : ‖T 0‖ₑ = ‖B[s, g]‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg ENNReal.ofReal (WeightedBesselPotentialSpace.norm_ofSchwartz_of_eq_zero rfl G)
  rw [hT] at hh
  have h₂ := hh.trans (mul_le_mul_right
    (enorm_velocityBessel_schwartz_le (hK.s_lt_one.le.trans (by norm_num : (1 : ℝ) ≤ 2)) g) _)
  exact (hCore g).trans ((mul_le_mul_right (pow_le_pow_left' h₂ 2) A).trans_eq
    (by rw [mul_pow, mul_assoc]))

/-- Gaussian localization is bounded from `H²` to `H^t`, `t ≤ 2`. -/
private theorem AMUXY.JFA.exists_enorm_gaussianLocalized_besselTwo_le {t : ℝ} (ht : t ≤ 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S, ‖B[t, gaussianLocalized a ha g]‖ₑ ≤ C * ‖B[2, g]‖ₑ := by
  let φ := stdMaxwellianPowerSchwartz 3 a ha
  let C : ℝ := 2 ^ (|t| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (|t| / 2) * ‖𝓕 (φ : V → ℂ) ζ‖
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun g => ?_⟩
  have h := ENNReal.ofReal_le_ofReal (BesselPotentialSpace.norm_ofSchwartz_smulLeftCLM_le
    (s := t) φ (g.postcompCLM Complex.ofRealCLM))
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (C * _) at h
  rw [ENNReal.ofReal_mul hC, ofReal_norm, ofReal_norm] at h
  have he := gaussianLocalized_postcomp_ofReal a ha g
  change _ = SchwartzMap.smulLeftCLM ℂ (φ : V → ℂ) (g.postcompCLM Complex.ofRealCLM) at he
  rw [he]
  exact h.trans (mul_le_mul_right (enorm_velocityBessel_schwartz_le ht g) _)

/-- `‖μ^{1/40} g‖_{L^∞} ≤ C ‖g‖_{H²}`, by the Sobolev embedding in velocity. -/
private theorem AMUXY.JFA.exists_enorm_gaussianLocalized_sup_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S, eLpNorm (U g : V → ℝ) ⊤ volume ≤ C * ‖B[2, g]‖ₑ := by
  let A := sobolevEmbeddingConst V 2
  have hdim : (Module.finrank ℝ V : ℝ) < 2 * (2 : ℝ) := by
    norm_num [Vel, finrank_euclideanSpace]
  have hA : A ≠ ⊤ := (sobolevEmbeddingConst_lt_top hdim).ne
  obtain ⟨C, hC, hc⟩ := exists_enorm_gaussianLocalized_besselTwo_le le_rfl
    (1 / 40) (by norm_num)
  refine ⟨A * C, ENNReal.mul_ne_top hA hC, fun g => ?_⟩
  rw [eLpNorm_exponent_top]
  refine (eLpNormEssSup_le_of_ae_enorm_bound ?_).trans
    ((mul_le_mul_right (hc g) A).trans_eq (mul_assoc _ _ _).symm)
  exact Filter.Eventually.of_forall fun v => by
    have hv := BesselPotentialSpace.enorm_apply_le_enorm_ofSchwartz (s := 2)
      ((U g).postcompCLM Complex.ofRealCLM) v
    rw [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, ← ofReal_norm,
      Complex.norm_real, ofReal_norm] at hv
    exact hv

/-- Gaussian localization does not increase the `L²` norm up to a constant. -/
private theorem AMUXY.JFA.exists_weightedVelocityEnergy_gaussianLocalized_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : S, L 0 (U f) ≤ C * L 0 f := by
  let φ := stdMaxwellianPowerRealSchwartz 3 (1 / 40) (by norm_num)
  let C := eLpNorm φ ⊤ volume
  have hC : C ≠ ⊤ := (φ.memLp ⊤ volume).eLpNorm_ne_top
  refine ⟨C ^ 2, by finiteness, fun f => ?_⟩
  simp only [weightedVelocityEnergy_eq_eLpNorm_sq, zero_div, Real.rpow_zero, one_mul]
  have hU : (U f : V → ℝ) = (φ : V → ℝ) • (f : V → ℝ) := funext fun v => by
    change U f v = φ v * f v
    rw [gaussianLocalized_apply, stdMaxwellianPowerRealSchwartz_apply]
  rw [hU, ← mul_pow]
  exact pow_le_pow_left'
    (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 f.continuous.aestronglyMeasurable (φ : V → ℝ)) _

/-- Gaussian localization is bounded for the non-isotropic norm:
`|||μ^{1/40} f|||² ≤ C |||f|||²`. -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_energy_gaussianLocalized_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : S, nonIsotropicEnergy K (U f) ≤ C * nonIsotropicEnergy K f := by
  obtain ⟨b, hb, ha⟩ := hK.grazing_asymptotic
  obtain ⟨A, hA, θ, hθ, hθπ, c, hc, hlo⟩ := exists_hasAngularTailBound_and_local_lower_of_tendsto
    K hK.s_pos hb hK.measurable_angular hK.angular_mass_finite ha
  obtain ⟨C, hC, hmul⟩ := hA.exists_nonIsotropicEnergy_mul_stdMaxwellian_rpow_le_of_lower
    (by decide) hK.s_pos.le hK.s_lt_one (by push_cast; linarith [hK.neg_three_lt_gamma, hK.s_pos])
    hk hkin (a := 1 / 40) (by norm_num) hθ hθπ hc hlo
  refine ⟨C, hC, fun f => ?_⟩
  have he : (U f : V → ℝ) = fun v => stdMaxwellian 3 v ^ (1 / 40 : ℝ) * f v :=
    funext (gaussianLocalized_apply _ _ f)
  rw [he]
  exact hmul f f.continuous.measurable

/-- Proposition 3.3's input square on the topology needed for soft-potential
evolution. There are no extra velocity derivatives on the first input:
`E(f, g) ≤ C (‖f‖²_{L²} + |||f|||²) ‖g‖²_{H²}`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_localInputEnergy_le_graph_besselTwo
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g : S, gaussianWeightedInputEnergy K 1 f g ≤
      C * (L 0 f + nonIsotropicEnergy K f) * ‖B[2, g]‖ₑ ^ 2 := by
  let β := γ + 2 * s
  let α := max (-γ / 2) 1
  have hα : α ≤ 2 := max_le (by linarith [hK.neg_three_lt_gamma]) (by norm_num)
  obtain ⟨A, hA, h₀⟩ := hK.exists_gaussianWeightedInputEnergy_le_local hk hkin
  obtain ⟨B₀, hB₀, hB₁⟩ := hK.exists_schwartz_energy_le_besselTwo hβ
  obtain ⟨D, hD, hD₁⟩ := hK.exists_energy_gaussianLocalized_le hk hkin
  obtain ⟨F, hF, hF₁⟩ := exists_enorm_gaussianLocalized_sup_le
  obtain ⟨G, hG, hG₁⟩ := exists_weightedVelocityEnergy_gaussianLocalized_le
  obtain ⟨H, hH, hH₁⟩ := exists_enorm_gaussianLocalized_besselTwo_le hα
    (1 / 60) (by norm_num)
  let C := A * (B₀ + 1 + 1 + D * F ^ 2 + G * H ^ 2)
  refine ⟨C, by unfold C; finiteness, fun f g => ?_⟩
  let X := L 0 f + nonIsotropicEnergy K f
  let Y := ‖B[2, g]‖ₑ ^ 2
  have hf₀ : L 0 f ≤ X := le_self_add
  have hf₂ : nonIsotropicEnergy K f ≤ X := le_add_self
  have hg₀ : L β g ≤ Y := (weightedVelocityEnergy_nonpos_le _ hβ).trans
    (weightedVelocityEnergy_zero_schwartz_le g)
  have h₁ : L β f * nonIsotropicEnergy K g ≤ B₀ * (X * Y) := by
    exact (mul_le_mul' ((weightedVelocityEnergy_nonpos_le _ hβ).trans hf₀) (hB₁ g)).trans_eq
      (by ac_rfl)
  have h₂ : L β g * nonIsotropicEnergy K f ≤ 1 * (X * Y) := by
    simpa only [one_mul, mul_comm X Y] using mul_le_mul' hg₀ hf₂
  have h₃ : min (L 0 f * L β g) (L β f * L 0 g) ≤ 1 * (X * Y) :=
    (min_le_left _ _).trans (by simpa only [one_mul] using mul_le_mul' hf₀ hg₀)
  have h₄ : nonIsotropicEnergy K (U f) * eLpNorm (U g : V → ℝ) ⊤ volume ^ 2 ≤
      D * F ^ 2 * (X * Y) := by
    exact (mul_le_mul' ((hD₁ f).trans (mul_le_mul_right hf₂ D))
      (pow_le_pow_left' (hF₁ g) 2)).trans_eq (by rw [mul_pow]; unfold Y; ac_rfl)
  have h₅ : L 0 (U f) * ‖B[α, W g]‖ₑ ^ 2 ≤ G * H ^ 2 * (X * Y) := by
    exact (mul_le_mul' ((hG₁ f).trans (mul_le_mul_right hf₀ G))
      (pow_le_pow_left' (hH₁ g) 2)).trans_eq (by rw [mul_pow]; unfold Y; ac_rfl)
  refine (h₀ f g).trans ((mul_le_mul_right
    (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅) A).trans_eq ?_)
  calc
    _ = A * ((B₀ + 1 + 1 + D * F ^ 2 + G * H ^ 2) * (X * Y)) := by simp only [add_mul]
    _ = C * X * Y := by unfold C; ac_rfl

/-- `L 0 g = ‖g‖²_{H⁰}`. -/
private theorem AMUXY.JFA.weightedVelocityEnergy_zero_eq_besselZero (g : S) :
    L 0 g = ‖B[0, g]‖ₑ ^ 2 := by
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, BesselPotentialSpace.enorm_ofSchwartz_zero]
  congr 1
  apply eLpNorm_congr_enorm_ae
  exact Filter.Eventually.of_forall fun v => by
    simp only [zero_div, Real.rpow_zero, one_mul]
    rw [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      ← ofReal_norm (↑(g v) : ℂ), Complex.norm_real]
    exact (ofReal_norm _).symm

/-- The local input estimate keeps the two mixed products separate.
The second term needs only Gaussian-localized velocity derivatives
in addition to the full ordinary L² norm of the second input. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_localInputEnergy_le_damped_besselTwo
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g : S,
      gaussianWeightedInputEnergy K 1 f g ≤ C *
        (L 0 f * nonIsotropicEnergy K g + nonIsotropicEnergy K f *
          (L 0 g + ‖B[2, U g]‖ₑ ^ 2 + ‖B[2, W g]‖ₑ ^ 2)) := by
  let β := γ + 2 * s
  let α := max (-γ / 2) 1
  have hα : α ≤ 2 := max_le (by linarith [hK.neg_three_lt_gamma]) (by norm_num)
  obtain ⟨A, hA, h₀⟩ := hK.exists_gaussianWeightedInputEnergy_le_local hk hkin
  obtain ⟨B₀, hB₀, hB₁⟩ := hK.exists_weightedVelocityEnergy_le
  obtain ⟨D, hD, hD₁⟩ := hK.exists_energy_gaussianLocalized_le hk hkin
  obtain ⟨G, hG, hG₁⟩ := hK.exists_gaussianLocalized_sobolev_le_of_pos (1 / 40) (by norm_num)
  let F := sobolevEmbeddingConst V 2
  have hdim : (Module.finrank ℝ V : ℝ) < 2 * (2 : ℝ) := by
    norm_num [Vel, finrank_euclideanSpace]
  have hF : F ≠ ⊤ := (sobolevEmbeddingConst_lt_top hdim).ne
  let C := A * (1 + 1 + B₀ + D * F ^ 2 + G ^ 2)
  refine ⟨C, by unfold C; finiteness, fun f g => ?_⟩
  let X := L 0 f * nonIsotropicEnergy K g
  let Y := nonIsotropicEnergy K f * (L 0 g + ‖B[2, U g]‖ₑ ^ 2 + ‖B[2, W g]‖ₑ ^ 2)
  have hSup : eLpNorm (U g : V → ℝ) ⊤ volume ≤ F * ‖B[2, U g]‖ₑ := by
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    exact Filter.Eventually.of_forall fun v => by
      have hv := BesselPotentialSpace.enorm_apply_le_enorm_ofSchwartz (s := 2)
        ((U g).postcompCLM Complex.ofRealCLM) v
      rwa [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, ← ofReal_norm,
        Complex.norm_real, ofReal_norm] at hv
  have h₁ : L β f * nonIsotropicEnergy K g ≤ 1 * (X + Y) := by
    rw [one_mul]
    exact (mul_le_mul' (weightedVelocityEnergy_nonpos_le f hβ) le_rfl).trans le_self_add
  have h₂ : L β g * nonIsotropicEnergy K f ≤ 1 * (X + Y) := by
    rw [one_mul, mul_comm]
    refine le_add_self.trans' (mul_le_mul' le_rfl ?_)
    exact (weightedVelocityEnergy_nonpos_le _ hβ).trans (le_self_add.trans le_self_add)
  have h₃ : min (L 0 f * L β g) (L β f * L 0 g) ≤ B₀ * (X + Y) :=
    (min_le_left _ _).trans ((mul_le_mul' le_rfl (hB₁ g.continuous.measurable)).trans
      (by rw [show L 0 f * (B₀ * nonIsotropicEnergy K g) = B₀ * X by unfold X; ac_rfl]
          exact mul_le_mul' le_rfl le_self_add))
  have h₄ : nonIsotropicEnergy K (U f) * eLpNorm (U g : V → ℝ) ⊤ volume ^ 2 ≤
      D * F ^ 2 * (X + Y) := by
    have hb := mul_le_mul' (hD₁ f) (pow_le_pow_left' hSup 2)
    rw [mul_pow] at hb
    refine hb.trans ?_
    calc
      _ = (D * F ^ 2) * (nonIsotropicEnergy K f * ‖B[2, U g]‖ₑ ^ 2) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl
        ((mul_le_mul' le_rfl (le_add_self.trans le_self_add)).trans le_add_self)
  have h₅ : L 0 (U f) * ‖B[α, W g]‖ₑ ^ 2 ≤ G ^ 2 * (X + Y) := by
    rw [weightedVelocityEnergy_zero_eq_besselZero]
    have hb := (enorm_velocityBessel_schwartz_le hK.s_pos.le (U f)).trans (hG₁ f)
    have hh := mul_le_mul' (pow_le_pow_left' hb 2)
      (pow_le_pow_left' (enorm_velocityBessel_schwartz_le hα (W g)) 2)
    have hr : (nonIsotropicEnergy K f ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = nonIsotropicEnergy K f := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [mul_pow, hr] at hh
    exact hh.trans ((mul_assoc _ _ _).le.trans
      (mul_le_mul' le_rfl ((mul_le_mul' le_rfl le_add_self).trans le_add_self)))
  refine (h₀ f g).trans ((mul_le_mul_right
    (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅) A).trans_eq ?_)
  change _ = C * (X + Y)
  simp only [C, add_mul, mul_assoc]

end KineticTheory.Boltzmann
