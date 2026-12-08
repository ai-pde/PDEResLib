import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.VelocityProfileAllocation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.PhaseLeibnizTerms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Weights.ScaledMultipliers
/-! # Fixed-weight derivative allocation in Proposition 3.2 -/
open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
local notation "V" => Vel 3
local notation "Idx" => PhaseMultiIndex 3 3
local notation "I" => PhaseDerivativeIndex
local notation "orders" => derivativeOrders
local notation "D" => smoothPhaseDerivatives
local notation "size" => fun (a : Idx) => ∑ i, a i
/-- A bound on total derivative order also bounds velocity order. -/
theorem phaseIndex_mem_of_size {n : ℕ} {a : Idx} (ha : size a ≤ n) :
    a ∈ (orders n n).indices := by
  refine ⟨ha, le_trans ?_ ha⟩
  change velocityOrder a ≤ ∑ i, a i
  rw [Fintype.sum_sum_type]
  exact Nat.le_add_left _ _
/-- The total order of a sum of derivative indices is the sum of the orders. -/
theorem phaseIndex_size_add (a b : Idx) : size (a + b) = size a + size b := by
  simp only [Pi.add_apply, Finset.sum_add_distrib]
/-- Composing two smooth derivatives adds their indices. -/
theorem smoothPhaseDerivatives_comp {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (a c : Idx) :
    D (D f a) c = D f (a + c) := by
  obtain ⟨w, rfl⟩ := exists_phaseWordIndex_eq c
  induction w with
  | nil => simp [phaseWordIndex, smoothPhaseDerivatives_zero]
  | cons i w ih =>
    simp only [phaseWordIndex]
    rw [add_comm (Pi.single i 1), ← phaseDirectionalDerivative_coordinate_eq
      (contDiff_smoothPhaseDerivatives hf a), ih]
    rw [← add_assoc, ← phaseDirectionalDerivative_coordinate_eq hf]
/-- A derivative of the bracket multiplier divided by the bracket multiplier
itself is bounded. -/
private theorem exists_bracketDerivative_le (p : ℝ) (a : Idx) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : Phase,
      ‖D (fun z : Phase => bracket z.2 ^ p) a z‖ ≤ A * bracket z.2 ^ p := by
  obtain ⟨A, hA, hBound⟩ := exists_scaledRelativeDerivative_bounds p a
  refine ⟨A, hA, fun z => ?_⟩
  have h := (hBound (ε := 1) zero_le_one le_rfl).1 z
  have he (q : ℝ) : scaledPhaseWeight 1 q = fun z : Phase => bracket z.2 ^ q := by
    funext z
    simp [scaledPhaseWeight, bracket_rpow_eq]
  rw [scaledRelativeDerivative, he, he, norm_mul,
    Real.norm_of_nonneg (bracket_rpow_nonneg _ _), one_pow, mul_one] at h
  have hw := mul_le_mul_of_nonneg_left h (bracket_rpow_nonneg z.2 p)
  rw [← mul_assoc, ← Real.rpow_add (bracket_pos _), add_neg_cancel, Real.rpow_zero,
    one_mul, mul_comm] at hw
  exact hw
/-- All derivatives through order (r) of a weighted component can be
paid for by the same weighted norm of its raw derivatives through that order. -/
theorem exists_weightedShiftDerivatives_le (p : ℝ) (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f →
      ∀ {M : ℝ≥0∞}, (∀ a : I (orders r r), eLpNorm (phaseBracketMul p (D f a.val)) 2 volume ≤ M) →
      ∀ a : I (orders r r), eLpNorm (D (phaseBracketMul p f) a.val) 2 volume ≤ C * M := by
  classical
  let E := I (orders r r)
  let W (z : Phase) := bracket z.2 ^ p
  have hW : ContDiff ℝ ∞ W := (contDiff_bracket_rpow p).comp contDiff_snd
  choose A hA hBound using fun (a b : E) => exists_bracketDerivative_le p (a.val - b.val)
  let c (a b : E) := phaseProductCoefficient (fun _ _ => 1) a.val b.val (0 : Phase)
  let B (a b : E) : ℝ≥0∞ :=
    ENNReal.ofReal (c a b * A a b)
  let C := ∑ a : E, ∑ b : E, B a b
  have hc (a b : E) : 0 ≤ c a b := by
    unfold c phaseProductCoefficient
    split_ifs <;> positivity
  refine ⟨C, ENNReal.sum_ne_top.2 fun _ _ =>
    ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top, fun {f} hf {M} hM a => ?_⟩
  let F (b : E) (z : Phase) := (c a b * D W (a.val - b.val) z) * D f b.val z
  have hEq : D (phaseBracketMul p f) a.val = ∑ b, F b := by
    funext z
    rw [Finset.sum_apply, show phaseBracketMul p f = W * f from rfl,
      smoothPhaseDerivatives_mul_eq_sum_coefficient hW hf a z]
    apply Finset.sum_congr rfl
    intro b _
    unfold F c phaseProductCoefficient
    split_ifs <;> simp only [mul_one, zero_mul]
  have hF (b : E) : Measurable (F b) := by
    exact (measurable_const.mul (contDiff_smoothPhaseDerivatives hW _).continuous.measurable).mul
      (contDiff_smoothPhaseDerivatives hf _).continuous.measurable
  have hB (b : E) : eLpNorm (F b) 2 volume ≤ B a b * M := by
    have hm := (contDiff_phaseBracketMul p (contDiff_smoothPhaseDerivatives hf b.val)).continuous
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
      hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)).trans (mul_le_mul' le_rfl (hM b))
    dsimp only [F, phaseBracketMul, B]
    rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (hc a b), Real.norm_of_nonneg (bracket_rpow_nonneg _ _),
      ← ENNReal.ofReal_mul (mul_nonneg (hc a b) (hA a b))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ c a b * (A a b * bracket z.2 ^ p) * ‖D f b.val z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBound a b z) (hc a b))
          (norm_nonneg _)
      _ = _ := by ring
  rw [hEq]
  refine (eLpNorm_sum_le (μ := (volume : Measure Phase)) (p := 2)
    (fun b _ => (hF b).aestronglyMeasurable) (by norm_num)).trans ?_
  calc
    _ ≤ ∑ b, B a b * M := Finset.sum_le_sum fun b _ => hB b
    _ = (∑ b, B a b) * M := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul' (Finset.single_le_sum (f := fun a => ∑ b, B a b)
      (fun _ _ => bot_le) (Finset.mem_univ a)) le_rfl
/-- The spatial slice bound uses two further spatial derivatives of each
velocity component. The claim applies to every component of order at most (r). -/
theorem exists_weightedSpatialProfiles_le (p : ℝ) (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ {M : ℝ≥0∞}, (∀ a : I (orders (r + 2) (r + 2)),
        eLpNorm (phaseBracketMul p (D f a.val)) 2 volume ≤ M) →
      ∀ a : I (orders r r), ∀ x : V,
        velocityL2Profile (D (phaseBracketMul p f) a.val) x ≤ C * M := by
  obtain ⟨B, hB, hBnd⟩ := exists_spatialSlice_sq_le (ι := Unit) (volume : Measure V)
  obtain ⟨J, hJ, hJnd⟩ := exists_weightedShiftDerivatives_le p (r + 2)
  let L : ℝ≥0∞ := ∑ j : Fin 3, (Fintype.card (Fin j → Fin 3) : ℕ)
  let C := (B * L) ^ (1 / 2 : ℝ) * J
  have hL : L ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.natCast_ne_top _
  refine ⟨C, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hB hL)) hJ,
    fun {f} hf hfc {M} hM a x => ?_⟩
  let g := phaseBracketMul p f
  have hg := contDiff_phaseBracketMul p hf
  have hgc := hasCompactSupport_phaseBracketMul p hfc
  let F := D g a.val
  have hF := contDiff_smoothPhaseDerivatives hg a.val
  have hFc := hasCompactSupport_smoothPhaseDerivatives hgc a.val
  have h := hBnd (fun y _ => y) (fun _ _ => 1)
    (fun _ => measurable_id) (fun _ => measurable_const) hF hFc x
  simp only [Fintype.sum_unique, one_mul, Prod.mk.eta] at h
  have hNorm (j : Fin 3) (t : Fin j → Fin 3) :
      eLpNorm (D F (spatialTupleIndex t)) 2 volume ≤ J * M := by
    have ht : size (a.val + spatialTupleIndex t) ≤ r + 2 := by
      rw [phaseIndex_size_add]
      exact Nat.add_le_add a.property.1 (spatialTupleIndex_mem_orders t (by omega)).1
    dsimp only [F]
    rw [smoothPhaseDerivatives_comp hg]
    exact hJnd hf hM ⟨_, phaseIndex_mem_of_size ht⟩
  have hSum : (∑ j : Fin 3, ∑ t : Fin j → Fin 3,
      eLpNorm (D F (spatialTupleIndex t)) 2 volume ^ 2) ≤ L * (J * M) ^ 2 := by
    calc
      _ ≤ ∑ j : Fin 3, ∑ _t : Fin j → Fin 3, (J * M) ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun t _ => pow_le_pow_left' (hNorm j t) 2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, L, Finset.sum_mul]
  have hInt : (∫⁻ v : V, ‖F (x, v)‖ₑ ^ (2 : ℕ)) ≤ (B * L) * (J * M) ^ 2 :=
    h.trans ((mul_le_mul' le_rfl hSum).trans_eq (mul_assoc B L _).symm)
  have hRoot := ENNReal.rpow_le_rpow hInt (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast (x := J * M),
    ← ENNReal.rpow_mul, show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ← mul_assoc] at hRoot
  rw [← eLpNorm_two_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hRoot
  exact hRoot
end KineticTheory.Boltzmann.AMUXY.AA
