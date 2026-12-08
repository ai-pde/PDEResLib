import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.SpatialSobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Basic
import PDEResearchLib.Toolkit.Calculus.MultiIndex.MultiIndexLeibniz
import PDEResearchLib.Toolkit.Calculus.MultiIndex.MultiIndexEnumeration
import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpInterpolation

/-!
# Spatial Sobolev bounds for the macroscopic quadratic term

This file provides the Sobolev inequalities on `ℝ³_x` used in the proof of Lemma 6.1 (p. 991), on
smooth compactly supported functions and in terms of finite sums of partial-derivative norms:
`H^{3/2+ε} ⊂ L^∞` in the form "a derivative is bounded when two more orders are controlled", and
`‖f‖_{L⁶} ≲ ‖∇f‖_{L²}`. Both are thin corollaries of the Toolkit's Sobolev embeddings.

## Main results

* `spatialDerivativeSum`, `spatialOrders`, `spatialPositiveOrders`: the derivative sums.
* `exists_eLpNorm_top_le_spatialDerivativeSum`: the `L^∞` bound.
* `exists_eLpNorm_six_le_firstSpatialDerivatives`: the `L⁶` bound.
-/

open Filter MeasureTheory PDEResLib Set TopologicalSpace MultiIndex
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Three-coordinate derivative multi-indices. -/
local notation "A" => Fin 3 → ℕ

/-- Sum of derivative L² norms on a finite family. The full family gives
the H norm, and the positive orders give the corresponding gradient norm,
up to constants depending on the maximal order. -/
def spatialDerivativeSum (S : Finset A) (D : A → V → ℝ) : ℝ≥0∞ :=
  ∑ a ∈ S, eLpNorm (D a) 2 volume

/-- All spatial orders from zero to the given order. -/
abbrev spatialOrders (N : ℕ) : Finset A := MultiIndex.ofOrderLE 3 N

/-- The derivative orders occurring in the H^{N−1} norm of the gradient. -/
def spatialPositiveOrders (N : ℕ) : Finset A := (spatialOrders N).erase 0

/-- Membership in the positive-order index set: nonzero and of order at most `N`. -/
private theorem mem_spatialPositiveOrders {a : A} {N : ℕ} :
    a ∈ spatialPositiveOrders N ↔ a ≠ 0 ∧ order a ≤ N := by
  simp [spatialPositiveOrders, mem_ofOrderLE]

/-- One derivative norm is bounded by the derivative sum over any family containing it. -/
private theorem derivativeSum_le_of_mem {S : Finset A} {D : A → V → ℝ} {a : A}
    (ha : a ∈ S) : eLpNorm (D a) 2 volume ≤ spatialDerivativeSum S D :=
  Finset.single_le_sum (f := fun b => eLpNorm (D b) 2 volume) (fun _ _ => bot_le) ha

/-- A derivative has the spatial L∞ bound when two additional orders are
controlled. The finite family can exclude order zero. -/
theorem exists_eLpNorm_top_le_spatialDerivativeSum :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ (S : Finset A) (b : A), (∀ a, order a ≤ 2 → b + a ∈ S) →
        eLpNorm (multiDeriv b g) ⊤ volume ≤
          C * spatialDerivativeSum S (fun a => multiDeriv a g) := by
  obtain ⟨C, hC, hBound⟩ := exists_pointwise_sq_le_spatialPartials
  let d : ℝ≥0∞ := ∑ j : Fin 3, (Fintype.card (Fin j → Fin 3) : ℝ≥0∞)
  have hd : d ≠ ⊤ := by simp [d, ENNReal.sum_ne_top]
  refine ⟨(C * d) ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top hC hd), ?_⟩
  intro g hg hgc S b hS
  let D (j : ℕ) (t : Fin j → Fin 3) := multiDeriv (b + multiIndexOf t) g
  have h₀ (t : Fin 0 → Fin 3) : D 0 t = multiDeriv b g := by
    have ht : multiIndexOf t = 0 := by funext i; simp [multiIndexOf]
    simp [D, ht]
  have hDiff (j : ℕ) (i : Fin 3) (t : Fin j → Fin 3) :
      HasWeakLineDeriv volume ⊤ (D j t) (EuclideanSpace.single i 1) (D (j + 1) (Fin.cons i t)) := by
    have hd := contDiff_multiDeriv hg (b + multiIndexOf t)
    have hw := hasWeakLineDeriv_of_contDiffOn (μ := (volume : Measure V)) (Ω := (⊤ : Opens V))
      ((hd.of_le (m := 1) (by simp)).contDiffOn) (EuclideanSpace.single i 1)
    refine hw.congr_ae EventuallyEq.rfl (EventuallyEq.of_eq (funext fun x => ?_))
    rw [show D (j + 1) (Fin.cons i t) = multiDeriv ((b + multiIndexOf t) + Pi.single i 1) g
      from by simp [D, multiIndexOf_cons, add_assoc, add_comm, add_left_comm],
      multiDeriv_add_single hg]
    rfl
  have hLp (j : ℕ) (t : Fin j → Fin 3) : MemLp (D j t) 2 volume :=
    (contDiff_multiDeriv hg _).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_multiDeriv hgc _)
  let E := spatialDerivativeSum S (fun a => multiDeriv a g)
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  refine ae_of_all _ fun x => ?_
  have h₁ := hBound D (multiDeriv b g) (contDiff_multiDeriv hg _).continuous h₀
    (fun j _ => hDiff j) (fun j _ => hLp j) x
  have ht (j : Fin 3) (t : Fin j → Fin 3) :
      eLpNorm (D j t) 2 volume ^ 2 ≤ E ^ 2 := by
    have hmem : b + multiIndexOf t ∈ S :=
      hS _ (by simpa only [order, sum_multiIndexOf] using Nat.le_of_lt_succ j.isLt)
    have hle : eLpNorm (D j t) 2 volume ≤ E :=
      derivativeSum_le_of_mem (D := fun a : A => multiDeriv a g) hmem
    exact pow_le_pow_left' hle 2
  have hsum (j : Fin 3) :
      ∑ t : Fin j → Fin 3, eLpNorm (D j t) 2 volume ^ 2 ≤
        (Fintype.card (Fin j → Fin 3) : ℝ≥0∞) * E ^ 2 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin j → Fin 3))) fun i _ => ht j i
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  have h₂ : ∑ j : Fin 3, ∑ t : Fin j → Fin 3, eLpNorm (D j t) 2 volume ^ 2 ≤ d * E ^ 2 := by
    simp only [d, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hsum j
  have h := ENNReal.rpow_le_rpow (h₁.trans (mul_le_mul_right h₂ C))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, mul_assoc] using h

/-- The L⁶ Sobolev bound by first derivatives on the compact smooth core. -/
theorem exists_eLpNorm_six_le_firstSpatialDerivatives :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g →
      eLpNorm g 6 volume ≤ C * spatialDerivativeSum (spatialPositiveOrders 1)
        (fun a => multiDeriv a g) := by
  let C := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure V) (2 : ℝ≥0)
  refine ⟨C, ?_, ?_⟩
  · unfold C eLpNormLESNormFDerivOfEqInnerConst
    finiteness
  intro g hg hgc
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (μ := (volume : Measure V))
    (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0)) (hg.of_le (m := 1) (by simp)) hgc
    (by norm_num) (by norm_num [Vel]) (by norm_num [Vel])
  refine h.trans (mul_le_mul_right ?_ _)
  let G (i : Fin 3) (x : V) := multiDeriv (Pi.single i 1) g x
  have he (i : Fin 3) : G i = fun x => fderiv ℝ g x (EuclideanSpace.single i 1) := by
    rw [show G i = multiDeriv (0 + Pi.single i 1) g by simp [G],
      multiDeriv_add_single hg, multiDeriv_zero]
    rfl
  have ht : eLpNorm (fderiv ℝ g) 2 volume ≤ eLpNorm (∑ i : Fin 3, fun x => ‖G i x‖) 2 volume := by
    apply eLpNorm_mono
    intro x
    rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    simpa only [he] using (fderiv ℝ g x).norm_le_sum_norm_single
  refine ht.trans ((eLpNorm_sum_le (fun i _ => ?_) (by norm_num)).trans ?_)
  · exact ((contDiff_multiDeriv hg _).continuous.norm.measurable).aestronglyMeasurable
  · simp only [spatialDerivativeSum, eLpNorm_norm]
    let e (i : Fin 3) : A := Pi.single i 1
    have he : Function.Injective e := by
      intro i j h
      by_contra! hne
      have h' := congrFun h i
      simp [e, Pi.single_apply, hne.symm] at h'
    have hmem : (Finset.univ.image e) ⊆ spatialPositiveOrders 1 := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rw [mem_spatialPositiveOrders]
      constructor
      · intro h
        have h' := congrFun h i
        simp [e] at h'
      · simp [e, order, Finset.sum_pi_single']
    rw [← Finset.sum_image (f := fun a => eLpNorm (multiDeriv a g) 2 volume)
      (fun _ _ _ _ h => he h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hmem fun _ _ _ => bot_le

end KineticTheory.Boltzmann.AMUXY.JFA
