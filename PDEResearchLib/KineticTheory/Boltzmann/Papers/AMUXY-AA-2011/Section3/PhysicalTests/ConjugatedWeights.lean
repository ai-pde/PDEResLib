import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.ComponentScaling
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Weights.ConjugatedEnergy
/-! # Conjugating an energy with positive derivative coefficients -/
open Filter MeasureTheory Metric PDEResLib
open scoped RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
/-- The coefficients of the conjugated fixed-weight form with multiplier
`⟨εv⟩^r` and the derivative energy coefficients `c²`. -/
def fixedConjugatedMatrix {I : PhaseDerivativeSet 3 3} (p : A → ℝ) (c : A → ℝ) (ε r : ℝ)
    (a b : Ix I) (z : Phase) : ℝ :=
  ∑ k : Ix I, c k.val ^ 2 *
    (scaledProductMatrix p ε (-r) k.val a.val z * scaledProductMatrix p ε r k.val b.val z)
private theorem norm_product_sub_product_le (x y x' y' : ℝ) :
    ‖x * y - x' * y'‖ ≤ ‖x‖ * ‖y - y'‖ + ‖x - x'‖ * ‖y'‖ := by
  rw [show x * y - x' * y' = x * (y - y') + (x - x') * y' by ring]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_mul])
/-- The coefficient matrix has a uniform Lipschitz bound and tends to
the diagonal of the original scaled energy at rate `ε`. -/
theorem exists_fixedConjugatedMatrix_bounds (I : PhaseDerivativeSet 3 3)
    {p : A → ℝ} (hp : Antitone p) (c : A → ℝ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
      (∀ a b : Ix I, ∀ z,
        ‖fixedConjugatedMatrix p c ε r a b z - (if a = b then c a.val ^ 2 else 0)‖ ≤ C * ε) ∧
      (∀ a b : Ix I, ∀ z y,
        ‖fixedConjugatedMatrix p c ε r a b z - fixedConjugatedMatrix p c ε r a b y‖ ≤
          C * ‖z - y‖) := by
  classical
  let J := Ix I
  let σ (i : Bool) := if i then r else -r
  choose B hB hBound using fun (i : Bool) (a b : J) =>
    exists_scaledProductMatrix_bounds hp (σ i) a.val b.val
  let M := ∑ i, ∑ a, ∑ b, B i a b
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hB i a b
  have hBM (i : Bool) (a b : J) : B i a b ≤ M :=
    (Finset.single_le_sum (fun b _ => hB i a b) (Finset.mem_univ b)).trans
      ((Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hB i a b)
        (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => hB i a b) (Finset.mem_univ i)))
  let C := (∑ k : J, c k.val ^ 2) * (2 * (1 + M) * M)
  refine ⟨C, mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity), fun {ε} hε hε' => ?_⟩
  let Q (i : Bool) (a b : J) := scaledProductMatrix p ε (σ i) a.val b.val
  let δ (a b : J) : ℝ := if a = b then 1 else 0
  have hδ (a b : J) : ‖δ a b‖ ≤ 1 := by by_cases hab : a = b <;> simp [δ, hab]
  have hQ₀ (i : Bool) (a b : J) (z : Phase) : ‖Q i a b z - δ a b‖ ≤ M * ε := by
    have h := (hBound i a b hε hε').1 z
    exact (by simpa only [Q, δ, Subtype.coe_inj] using h : ‖Q i a b z - δ a b‖ ≤ B i a b * ε).trans
      (mul_le_mul_of_nonneg_right (hBM i a b) hε)
  have hQ₁ (i : Bool) (a b : J) (z y : Phase) : ‖Q i a b z - Q i a b y‖ ≤ M * ‖z - y‖ :=
    ((hBound i a b hε hε').2 z y).trans (mul_le_mul_of_nonneg_right (hBM i a b) (norm_nonneg _))
  have hQ (i : Bool) (a b : J) (z : Phase) : ‖Q i a b z‖ ≤ 1 + M := by
    rw [← sub_add_cancel (Q i a b z) (δ a b)]
    exact (norm_add_le _ _).trans ((add_le_add
      ((hQ₀ i a b z).trans (mul_le_of_le_one_right hM hε')) (hδ a b)).trans_eq (add_comm _ _))
  have hDiag (a b : J) : (∑ k : J, c k.val ^ 2 * (δ k a * δ k b)) =
      (if a = b then c a.val ^ 2 else 0) := by
    rw [Finset.sum_eq_single a]
    · by_cases h : a = b <;> simp [δ, h]
    · intro k _ hk
      simp [δ, hk]
    · simp
  constructor
  · intro a b z
    rw [← hDiag, fixedConjugatedMatrix, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    unfold C
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (norm_product_sub_product_le (Q false k a z) (Q true k b z) _ _).trans ?_
    refine (add_le_add
      (mul_le_mul (hQ false k a z) (hQ₀ true k b z) (norm_nonneg _) (by positivity))
      (mul_le_mul (hQ₀ false k a z) (hδ k b) (norm_nonneg _) (by positivity))).trans ?_
    nlinarith only [mul_nonneg (sq_nonneg M) hε]
  · intro a b z y
    rw [fixedConjugatedMatrix, fixedConjugatedMatrix, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    unfold C
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (norm_product_sub_product_le (Q false k a z) (Q true k b z) _ _).trans ?_
    exact (add_le_add
      (mul_le_mul (hQ false k a z) (hQ₁ true k b z y) (norm_nonneg _) (by positivity))
      (mul_le_mul (hQ₁ false k a z y) (hQ true k b y) (norm_nonneg _) (by positivity))).trans_eq
      (by ring)
section
variable {I : PhaseDerivativeSet 3 3} {p : A → ℝ}
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "X" => PhaseSobolevSpace I (w ∘ p)
local notation "J" => Ix I
local notation "S" => smoothCollisionCore
private theorem scaled_inner_eq_integral_diag (c : A → ℝ) (hc : ∀ a, 0 < c a) (u v : X) :
    ⟪scaleEnergy c hc u, scaleEnergy c hc v⟫ =
      ∑ a : J, c a.val ^ 2 * ∫ z, u.components a z * v.components a z := by
  change ⟪(scaleEnergy c hc u).components, (scaleEnergy c hc v).components⟫ = _
  simp only [PiLp.inner_apply, scaleEnergy_component]
  exact Finset.sum_congr rfl fun a _ => by
    rw [real_inner_smul_left, real_inner_smul_right, L2.inner_def]
    simp only [Real.inner_apply]
    ring
private theorem fixedConjugated_form_eq (c : A → ℝ) (hc : ∀ a, 0 < c a) (ε r : ℝ)
    (hp : Antitone p) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (M : J → J → Phase → ℝ) (hMe : M = fixedConjugatedMatrix (I := I) p c ε r)
    (hm : ∀ a b, Measurable (M a b)) {C : ℝ} (hM : ∀ a b z, ‖M a b z‖ ≤ C)
    (hQ : ∀ (a b : J) (σ : ℝ), σ ∈ ({-r, r} : Set ℝ) → ∀ z,
      ‖scaledProductMatrix p ε σ a.val b.val z‖ ≤ C) (f g : S) :
    weightedComponentForm M hm C hM (smoothEnergyLinear I p f) (smoothEnergyLinear I p g) =
      ⟪scaleEnergy c hc (smoothEnergyLinear I p (scaledWeightCore ε (-r) f)),
        scaleEnergy c hc (smoothEnergyLinear I p (scaledWeightCore ε r g))⟫ := by
  let u := smoothEnergyLinear I p f
  let v := smoothEnergyLinear I p g
  let U := smoothEnergyLinear I p (scaledWeightCore ε (-r) f)
  let V := smoothEnergyLinear I p (scaledWeightCore ε r g)
  let Q (σ : ℝ) (a b : J) := scaledProductMatrix p ε σ a.val b.val
  let B (k a b : J) (z : Phase) := Q (-r) k a z * Q r k b z
  have hQM (σ : ℝ) (a b : J) : Measurable (Q σ a b) := by
    obtain ⟨J₀, hJ₀, hLip⟩ := exists_scaledProductMatrix_bounds hp σ a.val b.val
    exact (LipschitzWith.of_dist_le_mul (K := J₀.toNNReal) (f := Q σ a b) fun z y => by
      simpa only [Q, dist_eq_norm, Real.coe_toNNReal _ hJ₀] using
        (hLip hε hε').2 z y).continuous.measurable
  have hB (k a b : J) : Measurable (B k a b) :=
    (hQM (-r) k a).mul (hQM r k b)
  have hB₀ (k a b : J) (z : Phase) : ‖B k a b z‖ ≤ C * C := by
    rw [show B k a b z = Q (-r) k a z * Q r k b z from rfl, norm_mul]
    exact mul_le_mul (hQ k a (-r) (by simp) z) (hQ k b r (by simp) z) (norm_nonneg _)
      ((norm_nonneg _).trans (hQ k a (-r) (by simp) z))
  have hInt (k a b : J) : Integrable (fun z => B k a b z * u.components a z *
      v.components b z) := integrable_weightedComponentPairing a b (hB k a b) (hB₀ k a b) u v
  have he (a b : J) :
      (∫ z, M a b z * u.components a z * v.components b z) =
        ∑ k, c k.val ^ 2 * ∫ z, B k a b z * u.components a z * v.components b z := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => (hInt k a b).const_mul _]
    congr 1
    funext z
    simp only [hMe, fixedConjugatedMatrix, Finset.sum_mul, B, Q]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hComp (k : J) : (∫ z, U.components k z * V.components k z) =
      ∑ a : J, ∑ b : J, ∫ z, B k a b z * u.components a z * v.components b z := by
    simp_rw [← integral_finsetSum _ fun b _ => hInt k _ b]
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hInt k a b]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (smoothEnergyLinear_spec I p f).2,
      ae_all_iff.mpr (smoothEnergyLinear_spec I p g).2,
      (smoothEnergyLinear_spec I p (scaledWeightCore ε (-r) f)).2 k,
      (smoothEnergyLinear_spec I p (scaledWeightCore ε r g)).2 k] with z hf hg hU hV
    simp only [hU, hV, hf, hg, B, Q, u, v, U, V, phaseBracketMul]
    have hprod : (∑ a : J, ∑ b : J,
        (scaledProductMatrix p ε (-r) k.val a.val z *
          scaledProductMatrix p ε r k.val b.val z) *
        (bracket z.2 ^ p a.val * smoothPhaseDerivatives f a.val z) *
        (bracket z.2 ^ p b.val * smoothPhaseDerivatives g b.val z)) =
        (∑ a : J, scaledProductMatrix p ε (-r) k.val a.val z *
          (bracket z.2 ^ p a.val * smoothPhaseDerivatives f a.val z)) *
        (∑ b : J, scaledProductMatrix p ε r k.val b.val z *
          (bracket z.2 ^ p b.val * smoothPhaseDerivatives g b.val z)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hprod, scaledProductMatrix_sum_eq p ε (-r) f.property.1,
      scaledProductMatrix_sum_eq p ε r g.property.1, neg_neg]
    change _ = scaledPhaseWeight ε r z * (bracket z.2 ^ p k.val *
      smoothPhaseDerivatives (scaledWeightCore ε (-r) f) k.val z) *
      (scaledPhaseWeight ε (-r) z * (bracket z.2 ^ p k.val *
        smoothPhaseDerivatives (scaledWeightCore ε r g) k.val z))
    linear_combination
      -(bracket z.2 ^ p k.val * smoothPhaseDerivatives (scaledWeightCore ε (-r) f) k.val z *
        (bracket z.2 ^ p k.val * smoothPhaseDerivatives (scaledWeightCore ε r g) k.val z)) *
        scaledPhaseWeight_mul_neg ε r z
  rw [weightedComponentForm_apply, scaled_inner_eq_integral_diag c hc]
  change (∑ a : J, ∑ b : J, ∫ z, M a b z * u.components a z * v.components b z) =
    ∑ k : J, c k.val ^ 2 * ∫ z, U.components k z * V.components k z
  simp only [he, hComp, Finset.mul_sum]
  calc
    _ = ∑ a : J, ∑ k : J, ∑ b : J, c k.val ^ 2 *
        ∫ z, B k a b z * u.components a z * v.components b z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm
private theorem abs_form_sub_scaled_inner_le (c : A → ℝ) (hc : ∀ a, 0 < c a)
    (M : J → J → Phase → ℝ) (hm : ∀ a b, Measurable (M a b))
    {C δ : ℝ} (hM : ∀ a b z, ‖M a b z‖ ≤ C) (hδ : 0 ≤ δ)
    (hErr : ∀ a b z, ‖M a b z - (if a = b then c a.val ^ 2 else 0)‖ ≤ δ)
    (u v : X) :
    |weightedComponentForm M hm C hM u v - ⟪scaleEnergy c hc u, scaleEnergy c hc v⟫| ≤
      (Fintype.card J : ℝ) ^ 2 * δ * ‖u‖ * ‖v‖ := by
  classical
  let m (a b : J) : ℝ := if a = b then c a.val ^ 2 else 0
  let Q (a b : J) (z : Phase) := M a b z - m a b
  have hQ (a b : J) : Measurable (Q a b) := (hm a b).sub measurable_const
  have hEq : weightedComponentForm M hm C hM u v - ⟪scaleEnergy c hc u, scaleEnergy c hc v⟫ =
      weightedComponentForm Q hQ δ hErr u v := by
    rw [weightedComponentForm_apply, scaled_inner_eq_integral_diag, weightedComponentForm_apply]
    have h (a : J) : (c a.val ^ 2 * ∫ z, u.components a z * v.components a z) =
        ∑ b : J, ∫ z, m a b * u.components a z * v.components b z := by
      rw [Finset.sum_eq_single a]
      · simp only [m, if_true, mul_assoc, ← integral_const_mul]
      · intro b _ hab
        simp [m, Ne.symm hab]
      · simp
    simp_rw [h, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have hBound (_ : Phase) : ‖m a b‖ ≤ ‖m a b‖ := le_rfl
    rw [← integral_sub
      (integrable_weightedComponentPairing a b (hm a b) (hM a b) u v)
      (integrable_weightedComponentPairing a b measurable_const hBound u v)]
    congr 1
    funext z
    dsimp only [Q]
    ring
  rw [hEq]
  exact abs_weightedComponentForm_le Q hQ hδ hErr u v
/-- The conjugated form is coercive for small `ε` and has a first-order
translation defect. The weight gain `r` is arbitrary and fixed. -/
theorem exists_fixedConjugatedEnergy (hp : Antitone p) (c : A → ℝ) (hc : ∀ a, 0 < c a) (r : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ B : X →L[ℝ] X →L[ℝ] ℝ,
      (∀ u : X, κ * ‖u‖ ^ 2 ≤ B u u) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : X) (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2)
          (hneg : ‖(-d).2‖ ≤ 1 / 2),
        |B (phaseEnergyTranslate d hd u) v - B u (phaseEnergyTranslate (-d) hneg v)| ≤
          C * ‖d‖ * ‖u‖ * ‖v‖) ∧
      ∀ f g : S, B (smoothEnergyLinear I p f) (smoothEnergyLinear I p g) =
        ⟪scaleEnergy c hc (smoothEnergyLinear I p (scaledWeightCore ε (-r) f)),
          scaleEnergy c hc (smoothEnergyLinear I p (scaledWeightCore ε r g))⟫ := by
  classical
  obtain ⟨C, hC, hBounds⟩ := exists_fixedConjugatedMatrix_bounds I hp c r
  let E := scaleEnergyEquiv («I» := I) («w» := w ∘ p) c hc
  let σ := (‖E.symm.toContinuousLinearMap‖ ^ 2 + 1)⁻¹
  have hσ : 0 < σ := inv_pos.mpr (by positivity)
  have hσ₁ : σ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (sq_nonneg _))
  let n : ℝ := Fintype.card J
  let η := n ^ 2 * C + 1
  have hη : 0 < η := by positivity
  let ε := σ / (2 * η)
  have hε : 0 < ε := div_pos hσ (by positivity)
  have hε' : ε ≤ 1 := (div_le_iff₀ (by positivity)).2 (by
    dsimp only [η]
    nlinarith only [hσ₁, mul_nonneg (sq_nonneg n) hC])
  have hSmall : n ^ 2 * (C * ε) ≤ σ / 2 := by
    unfold ε
    rw [← mul_assoc, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2 * η)).2
    dsimp only [η]
    nlinarith only [hσ.le]
  let M (a b : J) := fixedConjugatedMatrix p c ε r a b
  obtain ⟨hDiff, hLip⟩ := hBounds hε.le hε'
  have hm (a b : J) : Measurable (M a b) :=
    (LipschitzWith.of_dist_le_mul (K := C.toNNReal) (f := M a b) fun z y => by
      simpa only [dist_eq_norm, Real.coe_toNNReal _ hC] using hLip a b z y).continuous.measurable
  choose C₁ hC₁ hQ₁ using fun a b : J => exists_scaledProductMatrix_bounds hp (-r) a.val b.val
  choose C₂ hC₂ hQ₂ using fun a b : J => exists_scaledProductMatrix_bounds hp r a.val b.val
  let R := C + 1 + ∑ a : J, c a.val ^ 2 + ∑ a : J, ∑ b : J, (C₁ a b + C₂ a b)
  have hDiagSum : (0 : ℝ) ≤ ∑ a : J, c a.val ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (c a.val)
  have hQsum : (0 : ℝ) ≤ ∑ a : J, ∑ b : J, (C₁ a b + C₂ a b) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => add_nonneg (hC₁ a b) (hC₂ a b)
  have hR : 0 ≤ R := by
    unfold R
    exact add_nonneg (add_nonneg (by positivity) hDiagSum) hQsum
  have hM (a b : J) (z : Phase) : ‖M a b z‖ ≤ R := by
    let q : ℝ := if a = b then c a.val ^ 2 else 0
    have hq : ‖q‖ ≤ ∑ j : J, c j.val ^ 2 := by
      by_cases hab : a = b
      · subst b
        simp only [q, if_true, Real.norm_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (f := fun j : J => c j.val ^ 2)
          (fun j _ => sq_nonneg (c j.val)) (Finset.mem_univ a)
      · simpa only [q, if_neg hab, norm_zero] using
          (Finset.sum_nonneg fun j : J => fun _ => sq_nonneg (c j.val))
    rw [← sub_add_cancel (M a b z) q]
    refine (norm_add_le _ _).trans ((add_le_add
      ((hDiff a b z).trans (mul_le_of_le_one_right hC hε')) hq).trans ?_)
    unfold R
    linarith only [hQsum]
  have hQ (a b : J) (s : ℝ) (hs : s ∈ ({-r, r} : Set ℝ)) (z : Phase) :
      ‖scaledProductMatrix p ε s a.val b.val z‖ ≤ R := by
    have h (B : ℝ) (hB : 0 ≤ B) (hB' : B ≤
        ∑ a : J, ∑ b : J, (C₁ a b + C₂ a b))
        (he : ‖scaledProductMatrix p ε s a.val b.val z -
          (if a.val = b.val then 1 else 0)‖ ≤ B * ε) :
        ‖scaledProductMatrix p ε s a.val b.val z‖ ≤ R := by
      let q : ℝ := if a.val = b.val then 1 else 0
      have hq : ‖q‖ ≤ 1 := by by_cases hab : a.val = b.val <;> simp [q, hab]
      rw [← sub_add_cancel (scaledProductMatrix p ε s a.val b.val z) q]
      refine (norm_add_le _ _).trans ((add_le_add
        (he.trans (mul_le_of_le_one_right hB hε')) hq).trans ?_)
      unfold R
      linarith only [hB', hC, hDiagSum]
    have hs' : s = -r ∨ s = r := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hs
    have hSum : C₁ a b + C₂ a b ≤ ∑ a : J, ∑ b : J, (C₁ a b + C₂ a b) :=
      (Finset.single_le_sum (fun j _ => add_nonneg (hC₁ a j) (hC₂ a j))
        (Finset.mem_univ b)).trans (Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg fun j _ => add_nonneg (hC₁ i j) (hC₂ i j))
            (Finset.mem_univ a))
    rcases hs' with rfl | rfl
    · exact h _ (hC₁ a b) ((le_add_of_nonneg_right (hC₂ a b)).trans hSum)
        ((hQ₁ a b hε.le hε').1 z)
    · exact h _ (hC₂ a b) (le_add_of_nonneg_left (hC₁ a b) |>.trans hSum)
        ((hQ₂ a b hε.le hε').1 z)
  let B := weightedComponentForm (p := p) M hm R hM
  refine ⟨ε, hε, hε', σ / 2, by positivity, B, ?_,
    exists_weightedComponentForm_translation_bound M hm hR hC hM hLip, ?_⟩
  · intro u
    have he : σ * ‖u‖ ^ 2 ≤ ‖E u‖ ^ 2 := by
      apply (inv_mul_le_iff₀ (by positivity : 0 < ‖E.symm.toContinuousLinearMap‖ ^ 2 + 1)).2
      have hu := E.symm.toContinuousLinearMap.le_opNorm (E u)
      change ‖E.symm (E u)‖ ≤ _ at hu
      rw [E.symm_apply_apply] at hu
      have hs := pow_le_pow_left₀ (norm_nonneg _) hu 2
      rw [mul_pow] at hs
      exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
    have h := abs_form_sub_scaled_inner_le c hc M hm hM (mul_nonneg hC hε.le) hDiff u u
    change |B u u - ⟪E u, E u⟫| ≤ _ at h
    rw [real_inner_self_eq_norm_sq, mul_assoc (n ^ 2 * (C * ε)), ← pow_two] at h
    have hb := neg_le_of_abs_le (h.trans (mul_le_mul_of_nonneg_right hSmall (sq_nonneg _)))
    linarith only [he, hb]
  · exact fixedConjugated_form_eq c hc ε r hp hε.le hε' M rfl hm hM hQ
end
end KineticTheory.Boltzmann.AMUXY.AA
