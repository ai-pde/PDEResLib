import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalForms.LocalFormDensity

/-!
# The physical local collision pairing on velocity graph inputs

This file defines the integrand of the symmetric perturbative collision pairing and shows that, in
the soft range `γ + 2s ≤ 0`, it is absolutely integrable with the bound of Proposition 3.3 when the
first and third inputs lie in the velocity graph `L²_v ∩ D_v` and the second in the two-derivative
velocity Sobolev space used in case (3) of Proposition 4.6.

## Main results

* `localSymmetricIntegrand`, `localSymmetricIntegrand_sub`: the integrand and its linearity.
* `IsPowerLawNonCutoff.exists_localSymmetricIntegrand_le`: the absolute bound.
* `IsPowerLawNonCutoff.integrable_localSymmetricIntegrand`: Bochner integrability.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "E" "(" K "," f ")" => nonIsotropicEnergy K f
local notation "J" "(" K "," f ")" => E(K,f) ^ (1 / 2 : ℝ)
local notation "L" "(" f ")" => eLpNorm (f : V → ℝ) 2 volume

/-- The integrand of the symmetric perturbative collision pairing. -/
def localSymmetricIntegrand (f g h : V → ℝ) (z : Z) : ℝ :=
  perturbationInputDifference f g (collisionPair z) *
    (perturbationTest h (collisionPair z).1 - perturbationTest h (collisionPair z).2)

/-- The local symmetric integrand is measurable on the collision space. -/
private theorem measurable_localSymmetricIntegrand {f g h : V → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : Measurable (localSymmetricIntegrand f g h) := by
  have hm : Continuous (stdMaxwellian 3 : V → ℝ) := continuous_maxwellian
  have hM := Real.continuous_sqrt.comp hm
  unfold localSymmetricIntegrand perturbationInputDifference perturbationTest
  fun_prop

/-- The weighted velocity energy with exponent zero is the squared `L²` norm. -/
private theorem weightedVelocityEnergy_zero (f : V → ℝ) :
    weightedVelocityEnergy 0 f = L(f) ^ 2 := by
  simp only [weightedVelocityEnergy_eq_eLpNorm_sq, zero_div, Real.rpow_zero, one_mul]

/-- The local soft-potential pairing is absolutely integrable and bounded
when the second input lies in the velocity Sobolev space used in case (3)
of Proposition 4.6. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_localSymmetricIntegrand_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      MemLp f 2 volume → E(K,f) ≠ ⊤ → E(K,h) ≠ ⊤ →
      ∀ u : VelocitySobolevTwo, RepresentsVelocitySobolevTwo u g →
      (∫⁻ z, ‖localSymmetricIntegrand f g h z‖ₑ ∂K.collisionMeasure) ≤
        C * (L(f) + J(K,f)) * ‖u‖ₑ * J(K,h) := by
  obtain ⟨Q, hQ, hk, hkin, he⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨A, hA, hi⟩ := hQ.exists_localInputEnergy_le_graph_sobolevTwo hβ hk hkin
  obtain ⟨B, hB, ht⟩ := exists_gaussianWeightedTestEnergy_one_le hQ hk hkin
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  let C := (2 * A) ^ q * B ^ q
  refine ⟨C, by unfold C; finiteness, fun {f g h} hf hg hh hf₂ hfE hhE u hu => ?_⟩
  have hE (f : V → ℝ) : E(Q, f) = E(K,f) := by simp only [nonIsotropicEnergy, he]
  rw [he, ← hE f, ← hE h]
  have hfH : E(Q, f) ≠ ⊤ := by rwa [hE]
  have hhH : E(Q, h) ≠ ⊤ := by rwa [hE]
  have hI := lintegral_enorm_perturbationDifferences_le_gaussianWeighted Q hk
    hQ.measurable_angular (w := 1) measurable_const (fun _ _ => zero_lt_one) hf hg hh
  have hI' := ENNReal.rpow_le_rpow (mul_le_mul_right (hi hf hg hf₂ hfH u hu) 2) hq
  have hT' := ENNReal.rpow_le_rpow (ht hh hhH) hq
  refine hI.trans ((mul_le_mul' hI' hT').trans ?_)
  have hsq (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ q = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [q]
  rw [← mul_assoc 2, ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ENNReal.mul_rpow_of_nonneg B _ hq, hsq, weightedVelocityEnergy_zero]
  have h₁ := ENNReal.rpow_add_le_add_rpow (L(f) ^ 2) (E(Q, f)) hq (by norm_num [q])
  rw [hsq] at h₁
  calc
    _ = C * ((L(f) ^ 2 + E(Q, f)) ^ q) * ‖u‖ₑ * J(Q, h) := by
      unfold C q
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ac_rfl
    _ ≤ _ := mul_le_mul_left (mul_le_mul_left (mul_le_mul_right h₁ C) _) _

/-- Finite velocity graph and Sobolev norms give a Bochner integrable
symmetric collision integrand. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.integrable_localSymmetricIntegrand
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0)
    {f g h : V → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₂ : MemLp f 2 volume) (hfE : E(K,f) ≠ ⊤) (hhE : E(K,h) ≠ ⊤)
    {u : VelocitySobolevTwo} (hu : RepresentsVelocitySobolevTwo u g) :
    Integrable (localSymmetricIntegrand f g h) K.collisionMeasure := by
  obtain ⟨C, hC, hc⟩ := hK.exists_localSymmetricIntegrand_le hβ
  have hfL := hf₂.eLpNorm_ne_top
  exact ⟨(measurable_localSymmetricIntegrand hf hg hh).aestronglyMeasurable,
    lt_of_le_of_lt (hc hf hg hh hf₂ hfE hhE u hu) (by finiteness)⟩

/-- The difference of two integrands splits by the three input slots. -/
theorem localSymmetricIntegrand_sub (f g h F G H : V → ℝ) :
    localSymmetricIntegrand F G H - localSymmetricIntegrand f g h =
      localSymmetricIntegrand (F - f) G H + localSymmetricIntegrand f (G - g) H +
        localSymmetricIntegrand f g (H - h) := by
  funext z
  simp only [Pi.sub_apply, Pi.add_apply, localSymmetricIntegrand,
    perturbationInputDifference, perturbationTest]
  ring

end KineticTheory.Boltzmann.AMUXY.JFA
