import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.WeakDerivatives
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Modulation

/-! # The weight used in the uniqueness estimate (Lemma 4.8, (4.11)) -/

open PDEResLib
open scoped ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

/-- The Hilbert product used for estimates of the mixed spatial and velocity derivatives. -/
abbrev HilbertPhase := WithLp 2 (PhaseSpace 3 3)

/-- The weight `ϕ(x,v) = (1 + |v|² + |x|²)^(α/2)` of Lemma 4.8. -/
def spatialWeight (α : ℝ) (z : HilbertPhase) : ℝ := bracket z ^ α

/-- The paper's full weight `W_{ϕ,ℓ}` of Lemma 4.8. -/
def spatialVelocityWeight (α ℓ : ℝ) (z : HilbertPhase) : ℝ :=
  bracket z.snd ^ ℓ * spatialWeight (-α) z

theorem spatialWeight_apply (α : ℝ) (x v : Vel 3) :
    spatialWeight α (WithLp.toLp 2 (x, v)) = (1 + ‖v‖ ^ 2 + ‖x‖ ^ 2) ^ (α / 2) := by
  rw [spatialWeight, bracket_rpow_eq, WithLp.prod_norm_sq_eq_of_L2]
  change (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ (α / 2) = _
  congr 1
  ring

private theorem norm_iteratedFDeriv_inner_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ k (fun y : E => innerSL ℝ y) y‖ ≤ bracket y ^ (1 - (k : ℝ)) := by
  rcases k with _ | k
  · simpa using norm_iteratedFDeriv_innerSL_le 0 y
  · rw [← norm_iteratedFDeriv_fderiv]
    have h : fderiv ℝ (fun y : E => innerSL ℝ y) = fun _ => innerSL ℝ := by
      funext y
      exact (innerSL ℝ).fderiv
    rw [h]
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]
      simpa using (norm_innerSL_le (𝕜 := ℝ) (E := E))
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      exact (bracket_rpow_pos y _).le

set_option maxHeartbeats 800000 in
/-- The order of a bracket power decreases by one for each derivative. This sharpens the
bound without order loss in `exists_norm_iteratedFDeriv_bracket_rpow_le`. -/
private theorem exists_norm_iteratedFDeriv_bracket_order {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ k, ∀ y : E,
      ‖iteratedFDeriv ℝ i (fun y => bracket y ^ p) y‖ ≤ C * bracket y ^ (p - (i : ℝ)) := by
  induction k generalizing p with
  | zero =>
    refine ⟨1, zero_le_one, fun i hi y => ?_⟩
    rw [Nat.le_zero.1 hi, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
      abs_of_pos (bracket_rpow_pos y p)]
    simp
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih p
    obtain ⟨D, hD, h'⟩ := ih (p - 2)
    refine ⟨max C (|p| * 2 ^ k * D), hC.trans (le_max_left _ _), fun i hi y => ?_⟩
    rcases Nat.lt_or_ge i (k + 1) with hik | hik
    · exact (h i (Nat.lt_succ_iff.1 hik) y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (bracket_rpow_pos y _).le)
    obtain rfl : i = k + 1 := le_antisymm hi hik
    have hG : ContDiffAt ℝ k (fun y : E => bracket y ^ (p - 2) • innerSL ℝ y) y :=
      ((contDiff_bracket_rpow (E := E) (p - 2)).smul (innerSL ℝ (E := E)).contDiff).contDiffAt.of_le
        (by exact_mod_cast le_top)
    rw [← norm_iteratedFDeriv_fderiv, fderiv_bracket_rpow_eq,
      iteratedFDeriv_const_smul_apply' hG, norm_smul, Real.norm_eq_abs]
    have hb := norm_iteratedFDeriv_smul_le (contDiff_bracket_rpow (E := E) (p - 2))
      ((innerSL ℝ (E := E)).contDiff) y (n := k) (by exact_mod_cast le_top)
    have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y => bracket y ^ (p - 2)) y‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun y : E => innerSL ℝ y) y‖ ≤
          2 ^ k * (D * bracket y ^ (p - ((k + 1 : ℕ) : ℝ))) := by
      calc
        _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            (D * bracket y ^ (p - 2 - (i : ℝ))) *
              bracket y ^ (1 - ((k - i : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h₁ := h' i hi' y
          have h₂ := norm_iteratedFDeriv_inner_le (k - i) y
          have h₃ : 0 ≤ D * bracket y ^ (p - 2 - (i : ℝ)) :=
            mul_nonneg hD (bracket_rpow_pos y _).le
          gcongr
        _ = _ := by
          calc
            _ = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
                (D * bracket y ^ (p - ((k + 1 : ℕ) : ℝ))) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [mul_assoc, mul_assoc, ← Real.rpow_add (bracket_pos y)]
              congr 3
              rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), Nat.cast_succ]
              ring
            _ = _ := by
              rw [← Finset.sum_mul]
              congr 1
              exact_mod_cast Nat.sum_range_choose k
    exact (mul_le_mul_of_nonneg_left (hb.trans hsum) (abs_nonneg _)).trans_eq
      (by ring : |p| * (2 ^ k * (D * bracket y ^ (p - ((k + 1 : ℕ) : ℝ)))) =
        (|p| * 2 ^ k * D) * bracket y ^ (p - ((k + 1 : ℕ) : ℝ))) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (bracket_rpow_pos y _).le)

/-- Lemma 4.8, (4.11), as an operator norm bound. Evaluating on unit coordinate directions gives
all mixed spatial and velocity derivatives of total order `k`. -/
theorem exists_norm_iteratedFDeriv_spatialVelocityWeight_le (α ℓ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : HilbertPhase,
      ‖iteratedFDeriv ℝ k (spatialVelocityWeight α ℓ) z‖ ≤
        C * bracket z.snd ^ (-(k : ℝ)) * spatialVelocityWeight α ℓ z := by
  let v : HilbertPhase →L[ℝ] Vel 3 := WithLp.sndL 2 ℝ (Vel 3) (Vel 3)
  have hv : ‖v‖ ≤ 1 := v.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]
    change ‖z.snd‖ ≤ ‖z‖
    exact WithLp.norm_snd_le (Vel 3) z
  let f : HilbertPhase → ℝ := (fun w : Vel 3 => bracket w ^ ℓ) ∘ v
  let g : HilbertPhase → ℝ := spatialWeight (-α)
  have hf : ContDiff ℝ ∞ f := (contDiff_bracket_rpow ℓ).comp v.contDiff
  have hg : ContDiff ℝ ∞ g := contDiff_bracket_rpow (-α)
  obtain ⟨A, hA, ha⟩ := exists_norm_iteratedFDeriv_bracket_order (E := Vel 3) k ℓ
  obtain ⟨B, hB, hb⟩ := exists_norm_iteratedFDeriv_bracket_order (E := HilbertPhase) k (-α)
  refine ⟨2 ^ k * A * B, by positivity, fun z => ?_⟩
  have hvel (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDeriv ℝ i f z‖ ≤ A * bracket z.snd ^ (ℓ - (i : ℝ)) := by
    change ‖iteratedFDeriv ℝ i ((fun w : Vel 3 => bracket w ^ ℓ) ∘ v) z‖ ≤ _
    rw [v.iteratedFDeriv_comp_right (contDiff_bracket_rpow ℓ) z (by exact_mod_cast le_top)]
    exact ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _)
        (by simpa using pow_le_one₀ (norm_nonneg _) hv))).trans (ha i hi (v z))
  have hphase (j : ℕ) (hj : j ≤ k) :
      ‖iteratedFDeriv ℝ j g z‖ ≤ B * (bracket z ^ (-α) * bracket z.snd ^ (-(j : ℝ))) := by
    have hbr : bracket z.snd ≤ bracket z := by
      unfold bracket
      gcongr
      exact WithLp.norm_snd_le (Vel 3) z
    have hpow := Real.rpow_le_rpow_of_nonpos (bracket_pos _) hbr (neg_nonpos.mpr (by positivity :
      (0 : ℝ) ≤ j))
    refine (hb j hj z).trans ?_
    rw [sub_eq_add_neg, Real.rpow_add (bracket_pos _)]
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hB (bracket_rpow_pos _ _).le)
  change ‖iteratedFDeriv ℝ k (f * g) z‖ ≤ _
  refine (norm_iteratedFDeriv_mul_le hf hg z (by exact_mod_cast le_top)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (A * bracket z.snd ^ (ℓ - (i : ℝ))) *
          (B * (bracket z ^ (-α) * bracket z.snd ^ (-((k - i : ℕ) : ℝ)))) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h₁ := hvel i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have h₂ := hphase (k - i) (Nat.sub_le _ _)
      have h₃ := mul_nonneg hA (bracket_rpow_pos z.snd (ℓ - (i : ℝ))).le
      gcongr
    _ = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (A * B * bracket z.snd ^ (-(k : ℝ)) * spatialVelocityWeight α ℓ z) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hr : bracket z.snd ^ (ℓ - (i : ℝ)) * bracket z.snd ^ (-((k - i : ℕ) : ℝ)) =
          bracket z.snd ^ (-(k : ℝ)) * bracket z.snd ^ ℓ := by
        rw [← Real.rpow_add (bracket_pos _), ← Real.rpow_add (bracket_pos _)]
        congr 1
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
        ring
      simp only [spatialVelocityWeight, spatialWeight]
      linear_combination (k.choose i : ℝ) * A * B * bracket z ^ (-α) * hr
    _ = _ := by
      rw [← Finset.sum_mul, show ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k by
        exact_mod_cast Nat.sum_range_choose k]
      ring

end KineticTheory.Boltzmann.AMUXY.ARMA
