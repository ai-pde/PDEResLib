import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.WeightedLinearizedBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.LinearizedLeibniz

/-!
# The differentiated lower bound of Proposition 4.8

Proposition 4.8 of the paper (p. 983) has a second part: for `β ≠ 0`, `(W^ℓ ∂_β L₁ g, W^ℓ ∂_β g) ≥
(η₀/2) |||W^ℓ ∂_β g|||² − C ‖W^ℓ ∂_β g‖²_{L²_{γ/2}} − C (∑_{|β₁|<|β|} |||W^ℓ ∂_{β₁} g|||) |||W^ℓ ∂_β
g|||`.

The proof follows the paper (p. 984): the Leibniz rule
`∂_β L₁ g = L₁ ∂_β g + ∑ T(∂_{β₂}μ, ∂_{β₁} g, ∂_{β₃}μ)` splits the form into the leading term,
handled by the undifferentiated estimate (4.9), and lower-order terms in which at least one
derivative falls on a Maxwellian. Each lower-order term is bounded by the product of the two
non-isotropic norms.

## Main results

* `linearizedRemainderNorm`: the sum `∑ |||W^ℓ ∂_{β₁} g|||` over the lower-order Leibniz terms.
* `IsPowerLawNonCutoff.exists_differentiatedParticleForm_coercive`: the differentiated coercivity
  estimate on the velocity Schwartz core.
-/

open PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA

open NonCutoff AMUXY.JFA.LinearizedDerivativeTerm

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "D(" K ", " f ")" => ENNReal.toReal (nonIsotropicEnergy K f ^ (1 / 2 : ℝ))
local notation "W" => weightedSchwartzCLM

/-- The remainder sum counts terms with Leibniz multiplicity. Every field
component in the sum uses strictly fewer velocity derivatives. -/
def AMUXY.JFA.linearizedRemainderNorm (K : CollisionKernel 3) (ℓ : ℝ) (E : List V) (g : S) : ℝ :=
  ((lower E).map fun t => D(K, W ℓ (velocityDerivatives t.field g))).sum

/-- Every finite list of Leibniz terms of `∂_β L₁` is bounded, after pairing with the weighted test
`W^ℓ h`, by `C · ∑ |||W^ℓ ∂_{β₁} g||| · |||h|||`. This is the estimate of the term `II` on p. 984.
-/
private theorem AMUXY.JFA.exists_norm_linearizedTermSum_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (terms : List LinearizedDerivativeTerm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g h : S,
      ‖(terms.map (pairing K [] [] g (W ℓ h))).sum‖ ≤
        C * (terms.map (fun t => D(K, W ℓ (velocityDerivatives t.field g)))).sum * D(K, h) := by
  obtain ⟨A, _, hA⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hfinite (g : S) : nonIsotropicEnergy K g ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top (by finiteness) (hA g))
  induction terms with
  | nil => exact ⟨0, le_rfl, fun g h => by simp⟩
  | cons t terms ih =>
    obtain ⟨C, hC, hC'⟩ := ih
    obtain ⟨B, hB, hB'⟩ := hK.exists_enorm_weightedLinearizedPairing_le ℓ hℓ
      t.incoming.reverse t.outgoing.reverse
    refine ⟨B.toReal + C, by positivity, fun g h => ?_⟩
    let G := velocityDerivatives t.field g
    have hTerm : ‖pairing K [] [] g (W ℓ h) t‖ ≤ B.toReal * D(K, W ℓ G) * D(K, h) := by
      have hb := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB (hfinite (W ℓ G))) (hfinite h)) (hB' G h)
      simpa only [pairing, List.append_nil, toReal_enorm, ENNReal.toReal_mul] using hb
    let X := D(K, W ℓ G)
    let Y := (terms.map (fun t => D(K, W ℓ (velocityDerivatives t.field g)))).sum
    have hY : 0 ≤ Y := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      exact ENNReal.toReal_nonneg
    have hX : 0 ≤ X := ENNReal.toReal_nonneg
    simp only [List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans ((add_le_add hTerm (hC' g h)).trans ?_)
    change B.toReal * X * D(K, h) + C * Y * D(K, h) ≤
      (B.toReal + C) * (X + Y) * D(K, h)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    have hB₀ : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    nlinarith only [mul_nonneg hB₀ hY, mul_nonneg hC hX]

/-- The second part of Proposition 4.8 (p. 983) on the velocity Schwartz core: for `u = ∂_β g`,
`(1/10) |||W^ℓ u|||² − C₀ ‖W^ℓ u‖²_{L²_{γ/2}} − C₁ (∑_{|β₁|<|β|} |||W^ℓ ∂_{β₁} g|||) |||W^ℓ u|||` is
at most `(W^ℓ ∂_β L₁ g, W^ℓ ∂_β g)`. The lower-order weight `L²_{γ/2}` is the one of (4.9), and the
constant `1/10` plays the role of `η₀/2`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_differentiatedParticleForm_coercive
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (E : List V) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ g : S,
      let u := velocityDerivatives E g
      (1 / 10 : ℝ) * (nonIsotropicEnergy K (W ℓ u)).toReal -
          C₀ * (weightedVelocityEnergy (γ + 2 * ℓ) u).toReal -
          C₁ * linearizedRemainderNorm K ℓ E g * D(K, W ℓ u) ≤
        -velocityLeibnizPairing K E [] (maxwellianDerivative []) g (W (2 * ℓ) u) := by
  obtain ⟨C₀, hC₀, hMain⟩ := hK.exists_weightedParticleForm_coercive ℓ
  obtain ⟨C₁, hC₁, hErr⟩ := exists_norm_linearizedTermSum_le hK ℓ hℓ (lower E)
  obtain ⟨A, _, hA⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  refine ⟨C₀, C₁, hC₀, hC₁, fun g => ?_⟩
  intro u
  have hW (v : V) : (W ℓ u) v = bracket v ^ ℓ * u v := weightedSchwartzCLM_apply ℓ u v
  have hWE : (W ((2 : ℝ) * ℓ)) u = W ℓ (W ℓ u) := by
    ext v
    simp only [weightedSchwartzCLM_apply, mul_comm (2 : ℝ) ℓ,
      Real.rpow_mul (bracket_pos v).le, Real.rpow_two, pow_two, mul_assoc]
  have hD : nonIsotropicEnergy K (fun v => bracket v ^ ℓ * u v) ≠ ⊤ := by
    simpa only [← hW] using ne_top_of_le_ne_top (by finiteness) (hA (W ℓ u))
  have h := hMain u.continuous.measurable hD (weightedVelocityEnergy_ne_top_ofSchwartz _ u)
  simp only [← hW] at h
  rw [hK.weightedParticleForm_eq_collisionForm,
    ← hK.backgroundCollisionPairing_nil_eq_collisionForm] at h
  change _ ≤ -backgroundCollisionPairing K (maxwellianDerivative [])
    (maxwellianDerivative []) u (W (2 * ℓ) u) at h
  rw [velocityLeibnizPairing_eq_leading_add]
  have herr := hErr g (W ℓ u)
  rw [← hWE, Real.norm_eq_abs] at herr
  have hupper := (le_abs_self _).trans herr
  change _ ≤ -(backgroundCollisionPairing K (maxwellianDerivative [])
    (maxwellianDerivative []) u (W (2 * ℓ) u) +
      (List.map (pairing K [] [] g (W (2 * ℓ) u)) (lower E)).sum)
  unfold linearizedRemainderNorm
  linarith only [h, hupper]

end KineticTheory.Boltzmann
