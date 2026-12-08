import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Weights.ScaledMultipliers
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.WeightMultipliers

/-! # The coefficient matrix for conjugating the phase energy

By the Leibniz rule, the stored components of `⟨εv⟩^σ f` in the weighted energy are
`⟨εv⟩^σ ∑_b Q^σ_{ab} (⟨v⟩^{p(b)} ∂^b f)`. The coefficient is
`Q^σ_{ab} = ⟨v⟩^{p(a) - p(b)} · (Leibniz coefficient) · ⟨εv⟩^{-σ} ∂^{a-b} ⟨εv⟩^σ`. Since `p` is
antitone and `b ≤ a`, the bracket ratio is bounded. The relative derivatives are `O(ε)`, so `Q^σ` is
the identity up to `O(ε)` and is Lipschitz.

## Main definitions and results

* `scaledProductMatrix`: the coefficients `Q^σ_{ab}`.
* `exists_scaledProductMatrix_bounds`, `scaledProductMatrix_sum_eq`.
* `conjugatedPhaseMatrix`: `∑_k Q^{-1}_{ka} Q^{1}_{kb}`, the matrix of the conjugated energy form
  `(u, w) ↦ ⟨⟨εv⟩^{-1} u, ⟨εv⟩ w⟩_H`.
* `exists_conjugatedPhaseMatrix_bounds`: it is the identity up to `O(ε)` and Lipschitz.

## Proof outline

In `Q^σ_{ab}` the bracket ratio `⟨v⟩^{p(a) - p(b)}` is at most one, since `b ≤ a` and `p` is
antitone. The relative derivative `⟨εv⟩^{-σ} ∂^{a-b} ⟨εv⟩^σ` is `O(ε^{|a-b|})` with Lipschitz
constant of the same order (`exists_scaledRelativeDerivative_bounds`). So the off-diagonal entries
are `O(ε)` and every entry is Lipschitz. The conjugated matrix is a finite sum of products of two
such matrices.
-/

open Metric PDEResLib
open scoped ContDiff NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3

/-! ### The product-rule matrix of a slowly varying weight -/

/-- Weighted product-rule coefficients for `∂^a(⟨εv⟩^σ f)`, after factoring out the undifferentiated
multiplier `⟨εv⟩^σ` and expressing everything in the stored components `⟨v⟩^{p(b)} ∂^b f`. -/
def scaledProductMatrix (p : A → ℝ) (ε σ : ℝ) (a b : A) (z : Phase) : ℝ :=
  bracket z.2 ^ (p a - p b) * phaseProductCoefficient (scaledRelativeDerivative ε σ) a b z

/-- The diagonal coefficients equal one. -/
@[simp] theorem scaledProductMatrix_diag (p : A → ℝ) (ε σ : ℝ) (a : A) (z : Phase) :
    scaledProductMatrix p ε σ a a z = 1 := by
  simp [scaledProductMatrix]

/-- `|xy - x'y'| ≤ |x| |y - y'| + |x - x'| |y'|`. -/
private theorem norm_mul_sub_mul_le {x x' y y' : ℝ} :
    ‖x * y - x' * y'‖ ≤ ‖x‖ * ‖y - y'‖ + ‖x - x'‖ * ‖y'‖ := by
  rw [show x * y - x' * y' = x * (y - y') + (x - x') * y' by ring]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_mul])

/-- The off-diagonal entries are bounded by `C ε`, the diagonal entries equal one, and the full
matrix is Lipschitz. The constant does not depend on `ε ∈ [0, 1]`. -/
theorem exists_scaledProductMatrix_bounds {p : A → ℝ} (hp : Antitone p) (σ : ℝ) (a b : A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
      (∀ z, ‖scaledProductMatrix p ε σ a b z - (if a = b then 1 else 0)‖ ≤ C * ε) ∧
      (∀ z y, ‖scaledProductMatrix p ε σ a b z - scaledProductMatrix p ε σ a b y‖ ≤ C * ‖z - y‖)
        := by
  classical
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨0, le_rfl, fun {_} _ _ => ⟨fun z => by simp, fun z y => by simp⟩⟩
  by_cases h : b ≤ a
  · obtain ⟨r, hr⟩ := exists_phaseProductCoefficient_eq a b h
    obtain ⟨C, hC, hC'⟩ := exists_scaledRelativeDerivative_bounds σ (a - b)
    let k := ∑ i, (a - b) i
    have hk : 0 < k := by
      by_contra! hh
      have h₀ : k = 0 := by omega
      apply hab
      funext i
      have h₁ : (a - b) i ≤ k :=
        Finset.single_le_sum (fun i _ => Nat.zero_le ((a - b) i)) (Finset.mem_univ i)
      have h₂ : b i ≤ a i := h i
      change a i - b i ≤ k at h₁
      omega
    let w (z : Phase) := bracket z.2 ^ (p a - p b)
    have hp' : p a - p b ≤ 0 := sub_nonpos.mpr (hp h)
    have hw (z : Phase) : ‖w z‖ ≤ 1 := by
      rw [show w z = bracket z.2 ^ (p a - p b) from rfl, Real.norm_of_nonneg (bracket_rpow_nonneg
        _ _)]
      simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := z.2) hp'
    let L := ‖p a - p b‖₊
    have hL := lipschitzWith_bracket_rpow_nonpos hp'
    have hwL (z y : Phase) : ‖w z - w y‖ ≤ (L : ℝ) * ‖z - y‖ := by
      refine ((hL.dist_le_mul z.2 y.2).trans ?_)
      simp only [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (norm_snd_le (z - y)) L.coe_nonneg
    refine ⟨‖r‖ * C * (1 + L), by positivity, fun {ε} hε hε' => ?_⟩
    obtain ⟨hR, hRlip⟩ := hC' hε hε'
    let R := scaledRelativeDerivative ε σ (a - b)
    have he (z : Phase) : scaledProductMatrix p ε σ a b z = r * (w z * R z) := by
      rw [scaledProductMatrix, hr]
      change w z * (r * R z) = _
      ring
    have hpow₁ : ε ^ k ≤ ε := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [hj, pow_succ]
      exact mul_le_of_le_one_left hε (pow_le_one₀ hε hε')
    have hpow : ε ^ k ≤ 1 := pow_le_one₀ hε hε'
    refine ⟨fun z => ?_, fun z y => ?_⟩
    · rw [he, if_neg hab, sub_zero, norm_mul, norm_mul]
      have hl := (hR z).trans (mul_le_mul_of_nonneg_left hpow₁ hC)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (hw z) hl (norm_nonneg _) zero_le_one)
        (norm_nonneg _)).trans ?_
      rw [one_mul]
      calc
        _ = ‖r‖ * C * ε := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) hC) (le_add_of_nonneg_right
            L.coe_nonneg)) hε
    · rw [he, he, ← mul_sub, norm_mul]
      rw [show ‖r‖ * C * (1 + (L : ℝ)) * ‖z - y‖ = ‖r‖ * (C * (1 + (L : ℝ)) * ‖z - y‖) by ring]
      refine mul_le_mul_of_nonneg_left ((norm_mul_sub_mul_le (x := w z) (x' := w y)
        (y := R z) (y' := R y)).trans ?_) (norm_nonneg _)
      have hR' (z : Phase) : ‖R z‖ ≤ C :=
        (hR z).trans (mul_le_of_le_one_right hC hpow)
      have hRlip' : ‖R z - R y‖ ≤ C * ‖z - y‖ := (hRlip z y).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hpow) (norm_nonneg _))
      refine (add_le_add (mul_le_mul (hw z) hRlip' (norm_nonneg _) zero_le_one)
        (mul_le_mul (hwL z y) (hR' y) (norm_nonneg _) (by positivity))).trans_eq ?_
      ring
  · have he (ε : ℝ) (z : Phase) : scaledProductMatrix p ε σ a b z = 0 := by
      rw [scaledProductMatrix, phaseProductCoefficient_eq_zero _ h, mul_zero]
    exact ⟨0, le_rfl, fun {ε} _ _ => ⟨fun z => by simp [he, hab], fun z y => by simp [he]⟩⟩

/-- Undo the relative factor in the product-rule coefficients to recover the weighted classical
derivative of the product: `∑_b Q^σ_{ab} ⟨v⟩^{p(b)} ∂^b f = ⟨εv⟩^{-σ} ⟨v⟩^{p(a)} ∂^a(⟨εv⟩^σ f)`. -/
theorem scaledProductMatrix_sum_eq {I : PhaseDerivativeSet 3 3} (p : A → ℝ) (ε σ : ℝ)
    {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (a : PhaseDerivativeIndex I) (z : Phase) :
    (∑ b : PhaseDerivativeIndex I,
      scaledProductMatrix p ε σ a.val b.val z *
        (bracket z.2 ^ p b.val * smoothPhaseDerivatives f b.val z)) =
      scaledPhaseWeight ε (-σ) z * (bracket z.2 ^ p a.val *
        smoothPhaseDerivatives (scaledPhaseWeight ε σ * f) a.val z) := by
  rw [smoothPhaseDerivatives_mul_eq_sum_coefficient (contDiff_scaledPhaseWeight ε σ) hf,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hR : scaledRelativeDerivative ε σ = fun c y => scaledPhaseWeight ε (-σ) y *
      smoothPhaseDerivatives (scaledPhaseWeight ε σ) c y := rfl
  simp only [scaledProductMatrix, hR, phaseProductCoefficient_mul]
  have h : bracket z.2 ^ (p a.val - p b.val) * bracket z.2 ^ p b.val = bracket z.2 ^ p a.val := by
    rw [← Real.rpow_add (bracket_pos _), sub_add_cancel]
  linear_combination (scaledPhaseWeight ε (-σ) z *
    phaseProductCoefficient (smoothPhaseDerivatives (scaledPhaseWeight ε σ)) a.val b.val z *
    smoothPhaseDerivatives f b.val z) * h

/-! ### The matrix of the conjugated energy -/

/-- The two conjugate product matrices combine into the bilinear energy matrix
`∑_k Q^{-1}_{ka} Q^{1}_{kb}`. -/
def conjugatedPhaseMatrix {I : PhaseDerivativeSet 3 3} (p : A → ℝ) (ε : ℝ)
    (a b : PhaseDerivativeIndex I) (z : Phase) : ℝ :=
  ∑ k : PhaseDerivativeIndex I,
    scaledProductMatrix p ε (-1) k.val a.val z * scaledProductMatrix p ε 1 k.val b.val z

/-- The coefficient matrix of the conjugated form approaches the identity at first order in `ε` and
is globally Lipschitz in the phase variables. The constant does not depend on `ε ∈ [0, 1]`. -/
theorem exists_conjugatedPhaseMatrix_bounds (I : PhaseDerivativeSet 3 3) {p : A → ℝ}
    (hp : Antitone p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
      (∀ a b : PhaseDerivativeIndex I, ∀ z,
        ‖conjugatedPhaseMatrix p ε a b z - (if a = b then 1 else 0)‖ ≤ C * ε) ∧
      (∀ a b : PhaseDerivativeIndex I, ∀ z y,
        ‖conjugatedPhaseMatrix p ε a b z - conjugatedPhaseMatrix p ε a b y‖ ≤ C * ‖z - y‖) := by
  classical
  let J := PhaseDerivativeIndex I
  let σ (i : Bool) : ℝ := if i then 1 else -1
  choose C hC hBound using fun (i : Bool) (a b : J) =>
    exists_scaledProductMatrix_bounds hp (σ i) a.val b.val
  let B := ∑ i, ∑ a, ∑ b, C i a b
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC i a b
  have hCB (i : Bool) (a b : J) : C i a b ≤ B :=
    (Finset.single_le_sum (fun b _ => hC i a b) (Finset.mem_univ b)).trans
      ((Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hC i a b)
        (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => hC i a b) (Finset.mem_univ i)))
  let n : ℝ := Fintype.card J
  refine ⟨n * (2 * (1 + B) * B), by positivity, fun {ε} hε hε' => ?_⟩
  let Q (i : Bool) (a b : J) := scaledProductMatrix p ε (σ i) a.val b.val
  let δ (a b : J) : ℝ := if a = b then 1 else 0
  have hδ (a b : J) : ‖δ a b‖ ≤ 1 := by by_cases hab : a = b <;> simp [δ, hab]
  have hQ₀ (i : Bool) (a b : J) (z : Phase) : ‖Q i a b z - δ a b‖ ≤ B * ε := by
    have h := (hBound i a b hε hε').1 z
    exact (by simpa only [Q, δ, Subtype.coe_inj] using h : ‖Q i a b z - δ a b‖ ≤ C i a b * ε).trans
      (mul_le_mul_of_nonneg_right (hCB i a b) hε)
  have hQ₁ (i : Bool) (a b : J) (z y : Phase) : ‖Q i a b z - Q i a b y‖ ≤ B * ‖z - y‖ :=
    ((hBound i a b hε hε').2 z y).trans (mul_le_mul_of_nonneg_right (hCB i a b) (norm_nonneg _))
  have hQ (i : Bool) (a b : J) (z : Phase) : ‖Q i a b z‖ ≤ 1 + B := by
    rw [← sub_add_cancel (Q i a b z) (δ a b)]
    exact (norm_add_le _ _).trans ((add_le_add
      ((hQ₀ i a b z).trans (mul_le_of_le_one_right hB hε')) (hδ a b)).trans_eq (add_comm _ _))
  have he (a b : J) : (∑ k : J, δ k a * δ k b) = δ a b := by
    rw [Finset.sum_eq_single a]
    · simp [δ]
    · intro k _ hk
      simp [δ, hk]
    · simp
  constructor
  · intro a b z
    change ‖(∑ k : J, Q false k a z * Q true k b z) - δ a b‖ ≤ _
    rw [← he a b, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ : J, (2 * (1 + B) * B) * ε)
      (Finset.sum_le_sum fun k _ => ?_) (le_of_eq ?_))
    · refine norm_mul_sub_mul_le.trans ?_
      calc
        _ ≤ (1 + B) * (B * ε) + (B * ε) * 1 := add_le_add
          (mul_le_mul (hQ false k a z) (hQ₀ true k b z) (norm_nonneg _) (by positivity))
          (mul_le_mul (hQ₀ false k a z) (hδ k b) (norm_nonneg _) (mul_nonneg hB hε))
        _ ≤ (2 * (1 + B) * B) * ε := by nlinarith only [mul_nonneg (sq_nonneg B) hε]
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
      ring
  · intro a b z y
    change ‖(∑ k : J, Q false k a z * Q true k b z) - (∑ k : J, Q false k a y * Q true k b y)‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ : J, (2 * (1 + B) * B) * ‖z - y‖)
      (Finset.sum_le_sum fun k _ => ?_) (le_of_eq ?_))
    · refine norm_mul_sub_mul_le.trans ?_
      exact (add_le_add
        (mul_le_mul (hQ false k a z) (hQ₁ true k b z y) (norm_nonneg _) (by positivity))
        (mul_le_mul (hQ₁ false k a z y) (hQ true k b y) (norm_nonneg _) (by positivity))).trans_eq
        (by ring)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
      ring

end KineticTheory.Boltzmann.AMUXY.JFA
