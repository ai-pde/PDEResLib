import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorCutoff

/-! # Identifying the cutoff commutator with the tested non-cutoff pairing -/

open MeasureTheory Filter Metric PDEResLib
open scoped ENNReal
open scoped NNReal SchwartzMap Topology RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ

/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" => eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume

/-- The integral expression in (3.2), which is absolutely integrable in the mild regime
under the norms in Proposition 3.1. -/
def weightCommutatorIntegrand (k : ℝ) (f g h : V → ℝ) (x : Z) : ℝ :=
  let p := postVel x.1.1 x.1.2 x.2
  f x.1.2 * g x.1.1 * h p * (bracket p ^ k - bracket x.1.1 ^ k)

/-- Proposition 3.1 for measurable velocity inputs when (s<1/2).
The first moment of the angular kernel controls the displacement directly. -/
theorem exists_lintegral_mild_weight_commutator_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1 / 2) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hweight : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ x, ‖weightCommutatorIntegrand k f g h x‖ₑ ∂K.collisionMeasure) ≤
        partnerAngularMoment K γ k * N[γ,1,g] * N[k + γ / 2,2,f] * N[γ / 2,2,h] +
        A * (N[1 + γ,1,g] * N[k,2,f] * N[0,2,h] +
          N[4 + γ,1,f] * N[k,2,g] * N[0,2,h] +
          N[γ,1,f] * N[k + γ / 2,2,g] * N[γ / 2,2,h]) := by
  have hk₀ : 0 ≤ k := by linarith
  obtain ⟨R, hR, hr⟩ := exists_lintegral_regular_commutator_le hK hfwd hk hkin hs₀
    (by linarith : s < 1) hγ₀ hγ₁ hweight
  obtain ⟨E, hE, he⟩ := exists_lintegral_mild_odd_commutator_le hK hfwd hs hγ₀.le hγ₁ (k := k)
  refine ⟨R + ENNReal.ofReal k * E, by finiteness, fun {f g h} hf hg hh => ?_⟩
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  let a := commutatorCosine k
  let O (x : Z) := a (t x) * ⟪x.1.2, p x - x.1.1⟫ * h (p x) * f x.1.2 *
    (bracket x.1.1 ^ (k - 2) * g x.1.1)
  let F := regularCommutatorIntegrand k f g h
  have ht : Measurable t := by unfold t; fun_prop
  have hp : Measurable p := by unfold p; fun_prop
  have ha : Measurable a := measurable_commutatorCosine k
  have hbr : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
  have hδ : Measurable fun x : Z => ⟪x.1.2, p x - x.1.1⟫ := by fun_prop
  have hOm : Measurable O := by unfold O; fun_prop
  have hFm : Measurable F := measurable_regularCommutatorIntegrand k hf hg hh
  have hO : (∫⁻ x, ‖O x‖ₑ ∂K.collisionMeasure) ≤
      E * N[4 + γ,1,f] * N[k,2,g] * N[0,2,h] := by
    rw [lintegral_enorm_collisionMeasure_eq hk hK.measurable_ang hkin hOm]
    refine (he (abs_commutatorCosine_le_one hk₀) hf hg hh).trans ?_
    have hF := weightedNorm_mono (show 2 + γ ≤ 4 + γ by linarith) 1 f
    simp only [Real.rpow_zero, one_mul]
    calc
      _ = E * (N[2 + γ,1,f] * (N[k,2,g] * eLpNorm h 2 volume)) := by ac_rfl
      _ ≤ E * (N[4 + γ,1,f] * (N[k,2,g] * eLpNorm h 2 volume)) :=
        mul_le_mul_right (mul_le_mul_left hF _) E
      _ = _ := by ac_rfl
  have hex (x : Z) : weightCommutatorIntegrand k f g h x = F x + k * O x := by
    simp only [weightCommutatorIntegrand, F, regularCommutatorIntegrand, O, a, p, t,
      commutatorCosine]
    ring
  have hpt (x : Z) : ‖weightCommutatorIntegrand k f g h x‖ₑ ≤
      ‖F x‖ₑ + ENNReal.ofReal k * ‖O x‖ₑ := by
    rw [hex]
    have he' : ‖k * O x‖ₑ = ENNReal.ofReal k * ‖O x‖ₑ := by
      rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hk₀]
    rw [← he']
    exact enorm_add_le _ _
  calc
    _ ≤ ∫⁻ x, ‖F x‖ₑ + ENNReal.ofReal k * ‖O x‖ₑ ∂K.collisionMeasure :=
      lintegral_mono hpt
    _ = (∫⁻ x, ‖F x‖ₑ ∂K.collisionMeasure) +
        ENNReal.ofReal k * (∫⁻ x, ‖O x‖ₑ ∂K.collisionMeasure) := by
      rw [lintegral_add_left hFm.enorm, lintegral_const_mul _ hOm.enorm]
    _ ≤ _ := by
      refine (add_le_add (hr hf hg hh) (mul_le_mul_right hO _)).trans ?_
      rw [add_mul, ← add_assoc]
      simp only [mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_right
        (mul_le_mul_right (le_add_right (le_add_left le_rfl)) E) (ENNReal.ofReal k))

end KineticTheory.Boltzmann.AMSY
