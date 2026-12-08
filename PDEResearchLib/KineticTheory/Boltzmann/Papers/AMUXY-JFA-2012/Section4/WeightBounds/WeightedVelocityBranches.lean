import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.WeightedLinearizedBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.VelocityIntegerSobolev

/-! # The velocity factors of the three cases of Proposition 4.6

The proof of Proposition 4.6 in [AMUXY12] treats separately the cases `|α₁ + β₁| ≤ 2`, the
intermediate orders and the high orders of the first input. This file specializes the velocity
estimates to the forms needed there, in the soft range `γ + 2s ≤ 0`. For the commutator term `A₁`
it uses Corollary 3.15 (`exists_enorm_backgroundWeightCommutator_le`) and absorbs all weighted
`L²` norms of `g` into `|||⟨v⟩^ℓ g|||`; for the term `A₂` with the weight on the second input it
uses the bounded Lipschitz input estimate.

## Main results

* `IsPowerLawNonCutoff.exists_weightedVelocity_commutator_branches`: the two allocations
  `|A₁| ≤ C (‖f‖_{L²} + ‖μ^{1/40} f‖_{L^∞}) |||⟨v⟩^ℓ g||| |||h|||` and
  `|A₁| ≤ C (‖f‖_{L²} |||⟨v⟩^ℓ g||| + |||f||| ‖μ^{1/40} g‖_{H¹}) |||h|||`.
* `IsPowerLawNonCutoff.exists_weightedVelocity_lipschitz_branch`:
  `|A₂| ≤ C (‖f‖_{H²} + ∑_j ‖∂_j f‖_{H²}) |||⟨v⟩^ℓ g||| |||h|||`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap LineDeriv

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "B[" r ", " f "]" =>
  (BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM (f : S)) :
    BesselPotentialSpace V ℂ r 2)
local notation "J(" K ", " f ")" => nonIsotropicEnergy K f ^ (1 / 2 : ℝ)
local notation "L(" p ", " f ")" => weightedVelocityEnergy p f ^ (1 / 2 : ℝ)
local notation "W" => weightedSchwartzCLM
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)
local notation "N₂" => fun (f : S) => eLpNorm (f : V → ℝ) 2 volume

/-- A nonpositive weight does not increase the `L²` norm: `‖f‖_{L²_{p/2}} ≤ ‖f‖_{L²}` for `p ≤ 0`.
-/
private theorem AMUXY.JFA.weightedRoot_le_L2 (f : S) {p : ℝ} (hp : p ≤ 0) :
    L(p, f) ≤ N₂ f := by
  have h : weightedVelocityEnergy p f ≤ weightedVelocityEnergy 0 f :=
    lintegral_mono fun v => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (bracket_rpow_mono hp) (sq_nonneg _))
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, zero_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp only [Real.rpow_zero, one_mul]
  norm_num

/-- In the soft range the weighted `L²` part of the commutator bound is at most
`2 A^{1/2} ‖f‖_{L²} |||⟨v⟩^ℓ g|||`, where `A` is the constant of
`‖·‖²_{L²_{(γ+2s)/2}} ≤ A |||·|||²`. -/
private theorem AMUXY.JFA.commutatorFar_le_of_soft {K : CollisionKernel 3} {s γ ℓ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hs : SoftPotential s γ) {A : ℝ≥0∞}
    (hA : ∀ {g : V → ℝ}, Measurable g →
      weightedVelocityEnergy (γ + 2 * s) g ≤ A * nonIsotropicEnergy K g)
    (f g : S) :
    let β := γ + 2 * s
    let p := 2 * (ℓ - s) + β
    L(β, f) * L(p, g) + min (L(0, f) * L(p, g)) (L(β, f) * L(2 * (ℓ - s), g)) ≤
      (2 * A ^ (1 / 2 : ℝ)) * N₂ f * J(K, W ℓ g) := by
  intro β p
  have hf := weightedRoot_le_L2 f (p := β) hs
  have hf₀ := weightedRoot_le_L2 f (p := 0) le_rfl
  have hg : L(p, g) ≤ A ^ (1 / 2 : ℝ) * J(K, W ℓ g) :=
    le_weightedDissipation hA (by dsimp [p, β]; linarith [hK.s_pos]) g
  refine (add_le_add (mul_le_mul' hf hg) ((min_le_left _ _).trans (mul_le_mul' hf₀ hg))).trans_eq ?_
  rw [← two_mul]
  ac_rfl

/-- The two useful spatial allocations of the A1 velocity bound: one keeps all of `g` in the
weighted dissipation, the other moves a Gaussian-localized `H¹` norm onto `g`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedVelocity_commutator_branches
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      let Q := ‖backgroundWeightCommutator K ℓ (maxwellianDerivative E) f g h‖ₑ
      Q ≤ C * (N₂ f + eLpNorm (U f : V → ℝ) ⊤ volume) * J(K, W ℓ g) * J(K, h) ∧
      Q ≤ C * (N₂ f * J(K, W ℓ g) + J(K, f) *
        (eLpNorm (fderiv ℝ (U g)) 2 volume + N₂ (U g))) * J(K, h) := by
  obtain ⟨A, hA, hA'⟩ := hK.exists_enorm_backgroundWeightCommutator_le ℓ hℓ E
  obtain ⟨B₀, hB₀, hB'⟩ := hK.exists_weightedVelocityEnergy_le
  obtain ⟨D, hD, hD'⟩ := hK.exists_gaussianLocalized_sobolev_le_weighted ℓ
  obtain ⟨P, hP, hP'⟩ := hK.exists_L2_gaussianLocalized_le
  let B₁ := 2 * B₀ ^ (1 / 2 : ℝ)
  have hB₁ : B₁ ≠ ⊤ := ENNReal.mul_ne_top (by simp)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB₀)
  let B := B₁ + D + P
  refine ⟨A * B, by unfold B; finiteness, fun f g h => ?_⟩
  intro Q
  have hfar := commutatorFar_le_of_soft hK hsoft hB' f g (ℓ := ℓ)
  have hfar' := hfar.trans (mul_le_mul' (mul_le_mul' (show B₁ ≤ B from
      le_self_add.trans le_self_add) le_rfl) le_rfl)
  constructor
  · refine (hA' f g h).trans ?_
    rw [show A * B * (N₂ f + eLpNorm (U f : V → ℝ) ⊤ volume) * J(K, W ℓ g) =
      A * (B * N₂ f * J(K, W ℓ g) + B * eLpNorm (U f : V → ℝ) ⊤ volume * J(K, W ℓ g)) by
      simp only [add_mul, mul_add, mul_assoc]]
    refine mul_le_mul' (mul_le_mul' (le_rfl : A ≤ A) ?_) le_rfl
    exact add_le_add hfar' ((min_le_right _ _).trans
      ((mul_le_mul' le_rfl ((hD' g).trans
        (mul_le_mul' (show D ≤ B from le_add_self.trans le_self_add) le_rfl))).trans_eq
          (by ac_rfl)))
  · refine (hA' f g h).trans ?_
    rw [show A * B * (N₂ f * J(K, W ℓ g) + J(K, f) *
      (eLpNorm (fderiv ℝ (U g)) 2 volume + N₂ (U g))) =
      A * (B * N₂ f * J(K, W ℓ g) + B * J(K, f) *
        (eLpNorm (fderiv ℝ (U g)) 2 volume + N₂ (U g))) by
      simp only [mul_add, mul_assoc]]
    refine mul_le_mul' (mul_le_mul' (le_rfl : A ≤ A) ?_) le_rfl
    exact add_le_add hfar' ((min_le_left _ _).trans
      ((mul_le_mul' ((hP' f).trans (mul_le_mul' (show P ≤ B from le_add_self) le_rfl))
        le_rfl).trans_eq (by simp only [add_comm])))

/-- The low- and intermediate-order A2 velocity bound: the first input enters through the
`H²` norms of `f` and its first derivatives, which bound its sup norm and Lipschitz constant. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedVelocity_lipschitz_branch
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      ‖backgroundCollisionPairing K (maxwellianDerivative E) f (W ℓ g) h‖ₑ ≤
        C * (‖B[2, f]‖ₑ + ∑ j : Fin 3,
          ‖B[2, ∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} f]‖ₑ) *
          J(K, W ℓ g) * J(K, h) := by
  obtain ⟨A, hA, hA'⟩ := exists_velocityBesselTwo_lipschitz
  obtain ⟨C, hC, hC'⟩ := hK.exists_backgroundPairing_le_lipschitz E
  obtain ⟨D, _, hD⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  refine ⟨C * A, by finiteness, fun f g h => ?_⟩
  obtain ⟨M, hM, L, hf, hL, hF⟩ := hA' f
  have hg := ne_top_of_le_ne_top (by finiteness) (hD (W ℓ g))
  have hh := ne_top_of_le_ne_top (by finiteness) (hD h)
  refine (hC' hM hf hL (W ℓ g).continuous.measurable h.continuous.measurable hg hh).trans ?_
  simpa only [mul_assoc] using
    mul_le_mul' (mul_le_mul' (mul_le_mul' (le_rfl : C ≤ C) hF) (le_rfl : J(K, W ℓ g) ≤ J(K, W ℓ g)))
      (le_rfl : J(K, h) ≤ J(K, h))

end KineticTheory.Boltzmann
