import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.EnergyTranslation

/-! # Forms given by bounded coefficients on weighted derivative components

Bilinear forms on the weighted energy graph `H(I, ⟨v⟩^p)` of the shape
`F(u, v) = ∑_{a,b} ∫ B_{ab}(z) u_a(z) v_b(z)`, where `u_a` is the stored component
`⟨v⟩^{p(a)} ∂^a u` and the coefficients `B_{ab}` are bounded. The energy inner product is the case
`B = identity`. A coefficient matrix within `D` of the identity gives a form within
`(#I)² D ‖u‖ ‖v‖` of the inner product, hence a coercive form for small `D`. This is how the
conjugated energy of `Adjoint/Weights/ConjugatedEnergy.lean` is shown to be coercive.

## Main definitions and results

* `phaseComponentCLM`: projection onto one stored component.
* `weightedComponentPairing`, `weightedComponentForm`: the forms and their bounds.
* `phaseInner_eq_sum_integral`, `abs_weightedComponentForm_sub_inner_le`: comparison with the inner
  product.

## Implementation notes

The forms are built from the bounded multiplication operators `C0Semigroup.mulL2` on `L²(ℝ⁶)`
composed with the component projections. So they are continuous bilinear maps by construction, with
explicit norm bounds.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "L" => PhaseL2 3 3

variable {I : PhaseDerivativeSet 3 3} {p : A → ℝ}

local notation "X" => PhaseSobolevSpace I (w ∘ p)
local notation "J" => PhaseDerivativeIndex I

/-! ### Component projections and coefficient pairings -/

/-- Projection from the energy to one weighted derivative `⟨v⟩^{p(a)} ∂^a u`, as an element of `L²`.
-/
def phaseComponentCLM (a : J) : X →L[ℝ] L :=
  (PiLp.proj _ _ a).comp PhaseSobolevSpace.componentsIsometry.toContinuousLinearMap

/-- Multiplication by a function bounded by `C` gives `|⟨m u, v⟩| ≤ C ‖u‖ ‖v‖`. -/
private theorem abs_inner_mulL2_le (m : Phase → ℝ) (hm : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ z, ‖m z‖ ≤ C) (u v : L) :
    |⟪C0Semigroup.mulL2 m hm.aestronglyMeasurable C hBound u, v⟫| ≤ C * ‖u‖ * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (C0Semigroup.norm_mulL2_le m hm.aestronglyMeasurable hBound hC)
        (norm_nonneg _))) (norm_nonneg _))

/-- A bounded coefficient pairing `∫ m u_a v_b` between two weighted derivative coordinates. -/
def weightedComponentPairing (a b : J) (m : Phase → ℝ) (hm : Measurable m)
    (C : ℝ) (hBound : ∀ z, ‖m z‖ ≤ C) : X →L[ℝ] X →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ X L ℝ).flip (phaseComponentCLM b)).comp
    ((innerSL ℝ).comp ((C0Semigroup.mulL2 m hm.aestronglyMeasurable C hBound).comp
      (phaseComponentCLM a)))

/-- `weightedComponentPairing a b m u v = ∫ m u_a v_b`. -/
theorem weightedComponentPairing_apply (a b : J) (m : Phase → ℝ) (hm : Measurable m)
    (C : ℝ) (hBound : ∀ z, ‖m z‖ ≤ C) (u v : X) :
    weightedComponentPairing a b m hm C hBound u v =
      ∫ z, m z * u.components a z * v.components b z := by
  change ⟪C0Semigroup.mulL2 m hm.aestronglyMeasurable C hBound (u.components a), v.components b⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [C0Semigroup.coeFn_mulL2 m hm.aestronglyMeasurable C hBound (u.components a)]
    with z hz
  rw [Real.inner_apply, hz]

/-- `|∫ m u_a v_b| ≤ C ‖u‖ ‖v‖` when `|m| ≤ C`. -/
theorem abs_weightedComponentPairing_le (a b : J) (m : Phase → ℝ) (hm : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ z, ‖m z‖ ≤ C) (u v : X) :
    |weightedComponentPairing a b m hm C hBound u v| ≤ C * ‖u‖ * ‖v‖ := by
  change |⟪C0Semigroup.mulL2 m hm.aestronglyMeasurable C hBound (u.components a),
    v.components b⟫| ≤ _
  exact (abs_inner_mulL2_le m hm hC hBound _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ a) hC) (PiLp.norm_apply_le _ b)
      (norm_nonneg _) (by positivity))

/-! ### Coefficient matrices -/

/-- A finite matrix of coefficient functions `B_{ab}` defines the bounded weighted energy form
`∑_{a,b} ∫ B_{ab} u_a v_b`. -/
def weightedComponentForm (B : J → J → Phase → ℝ) (hB : ∀ a b, Measurable (B a b))
    (C : ℝ) (hBound : ∀ a b z, ‖B a b z‖ ≤ C) : X →L[ℝ] X →L[ℝ] ℝ :=
  ∑ a, ∑ b, weightedComponentPairing a b (B a b) (hB a b) C (hBound a b)

/-- Unfolding `weightedComponentForm` as a double sum of integrals. -/
theorem weightedComponentForm_apply (B : J → J → Phase → ℝ) (hB : ∀ a b, Measurable (B a b))
    (C : ℝ) (hBound : ∀ a b z, ‖B a b z‖ ≤ C) (u v : X) :
    weightedComponentForm B hB C hBound u v =
      ∑ a, ∑ b, ∫ z, B a b z * u.components a z * v.components b z := by
  simp only [weightedComponentForm, sum_apply, weightedComponentPairing_apply]

/-- The form norm is bounded by the number of matrix entries times their uniform bound. -/
theorem abs_weightedComponentForm_le (B : J → J → Phase → ℝ) (hB : ∀ a b, Measurable (B a b))
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ a b z, ‖B a b z‖ ≤ C) (u v : X) :
    |weightedComponentForm B hB C hBound u v| ≤ (Fintype.card J : ℝ) ^ 2 * C * ‖u‖ * ‖v‖ := by
  simp only [weightedComponentForm, sum_apply]
  calc
    _ ≤ ∑ a : J, ∑ b : J, |weightedComponentPairing a b (B a b) (hB a b) C (hBound a b) u v| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _ : J, ∑ _ : J, C * ‖u‖ * ‖v‖ := Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun b _ => abs_weightedComponentPairing_le a b _ _ hC _ u v
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Integrability of each entry `m u_a v_b` of the coefficient form. -/
theorem integrable_weightedComponentPairing (a b : J) {m : Phase → ℝ} (hm : Measurable m)
    {C : ℝ} (hBound : ∀ z, ‖m z‖ ≤ C) (u v : X) :
    Integrable (fun z => m z * u.components a z * v.components b z) := by
  let M := C0Semigroup.mulL2 m hm.aestronglyMeasurable C hBound (u.components a)
  refine (L2.integrable_inner M (v.components b)).congr ?_
  filter_upwards [C0Semigroup.coeFn_mulL2 m hm.aestronglyMeasurable C hBound (u.components a)]
    with z hz
  rw [Real.inner_apply, hz]

/-! ### Comparison with the energy inner product -/

/-- The identity matrix in the component form gives the phase energy inner product
`⟨u, v⟩ = ∑_a ∫ u_a v_a`. -/
theorem phaseInner_eq_sum_integral (u v : X) :
    ⟪u, v⟫ = ∑ a : J, ∫ z, u.components a z * v.components a z := by
  change ⟪u.components, v.components⟫ = _
  simp only [PiLp.inner_apply, L2.inner_def, Real.inner_apply]

/-- A coefficient matrix within `D` of the identity gives a form within `(#I)² D ‖u‖ ‖v‖` of the
energy inner product. Subtracting `phaseInner_eq_sum_integral`, each entry contributes at most
`D ‖u‖ ‖v‖`. -/
theorem abs_weightedComponentForm_sub_inner_le (B : J → J → Phase → ℝ)
    (hB : ∀ a b, Measurable (B a b)) {C : ℝ} (hBound : ∀ a b z, ‖B a b z‖ ≤ C)
    {D : ℝ} (hD : 0 ≤ D)
    (hDiff : ∀ a b z, ‖B a b z - (if a = b then 1 else 0)‖ ≤ D) (u v : X) :
    |weightedComponentForm B hB C hBound u v - ⟪u, v⟫| ≤
      (Fintype.card J : ℝ) ^ 2 * D * ‖u‖ * ‖v‖ := by
  classical
  let δ (a b : J) : ℝ := if a = b then 1 else 0
  let E (a b : J) (z : Phase) := B a b z - δ a b
  have hE (a b : J) : Measurable (E a b) := (hB a b).sub measurable_const
  have hδ (a b : J) (z : Phase) : ‖(fun _ : Phase => δ a b) z‖ ≤ 1 := by
    by_cases h : a = b <;> simp [δ, h]
  have he : weightedComponentForm B hB C hBound u v - ⟪u, v⟫ =
      weightedComponentForm E hE D hDiff u v := by
    rw [weightedComponentForm_apply, phaseInner_eq_sum_integral, weightedComponentForm_apply]
    have h (a : J) : (∫ z, u.components a z * v.components a z) =
        ∑ b : J, ∫ z, δ a b * u.components a z * v.components b z := by
      rw [Finset.sum_eq_single a]
      · simp [δ]
      · intro b _ hb
        simp [δ, Ne.symm hb]
      · simp
    simp only [h, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← integral_sub (integrable_weightedComponentPairing a b (hB a b) (hBound a b) u v)
      (integrable_weightedComponentPairing a b measurable_const (hδ a b) u v)]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp only [E]; ring
  rw [he]
  exact abs_weightedComponentForm_le E hE hD hDiff u v

end KineticTheory.Boltzmann.AMUXY.JFA
