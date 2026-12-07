import PDEResearchLib.KineticTheory.Implosion.Spaces.WeightedElliptic

/-!
# Lemma C.13 and Lemma A.1 (A.6)

* `YNorm_FM_comparable`: Lemma C.13 and footnote 20 (`‖F_M(W)‖_{Y^k_η} ≍ ‖W‖_{X^k_η}`), via
  `FMAux.weighted_elliptic`, `FMAux.upper`, `FMAux.lower`;
* `XnNorm_error_le`: Lemma A.1, (A.6).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal Laplacian

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow norm_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

open FluidEquations.CompressibleEuler.Implosion (soundField velField)

namespace FMAux

/-- **Weighted elliptic estimate.** For smooth `u`,
`Σ_{j ≤ 2k} ∫ ⟨X⟩^η φ₁^{2j} |∇ʲu|² ≲_{k,η} ∫ ⟨X⟩^η (φ₁^{4k} |Δᵏu|² + |u|²)` (no a priori
finiteness needed). Proof (`WEAux.we_general`): with the cutoff `χ_R = ζ(φ₁/R)` and the weights
`ψⱼ = χ_R^{2j}⟨X⟩^η φ₁^{2j}` (compactly supported, `|∇ψ_{j+1}| ≲ (ψⱼψ_{j+1})^{1/2}`), one
integration by parts gives `a_{j+1} ≤ δ a_{j+2} + C_δ aⱼ` for `aⱼ = ∫ψⱼ|∇ʲu|²` (`step_I`), two
give `∫ψ_n|∇²w|² = ∫ψ_n|Δw|² + O(…)` (`step_III`); the ladder (`ladder`) and absorption close the
estimate uniformly in `R`, and `R → ∞` by monotone convergence. -/
theorem weighted_elliptic (Wt : SpatialWeight) (k : ℕ) (η : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ u : Vel 3 → ℝ, ContDiff ℝ ∞ u →
      ∫⁻ X, ENNReal.ofReal (bracket X ^ η * En Wt (2 * k) u X) ≤ ENNReal.ofReal K *
        ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * lapIter k u X ^ 2 +
          u X ^ 2)) := by
  rcases k with _ | k
  · refine ⟨1, zero_le_one, fun u _ => ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    refine lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_
    have hJ := Real.rpow_nonneg (bracket_pos X).le η
    have e : En Wt (2 * 0) u X = u X ^ 2 := by simp [En, PhaseCalc.dXL]
    rw [e]
    simp only [mul_zero, pow_zero, one_mul, lapIter, Function.iterate_zero, id]
    nlinarith [sq_nonneg (u X), mul_nonneg hJ (sq_nonneg (u X))]
  · obtain ⟨K, hK0, hK⟩ := WEAux.we_general Wt η (2 * k + 1)
    refine ⟨K, hK0, fun u hu => ?_⟩
    have h := hK u hu
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      show 2 * (k + 1) / 2 = k + 1 by omega, show 2 * (k + 1) - 2 * (k + 1) = 0 by omega] at h
    refine h.trans (le_of_eq ?_)
    congr 2
    funext X
    simp [WEAux.G, PhaseCalc.dXL]

/-- If `0 < ν`, then `yCoeff ν k α β` is positive. -/
theorem yCoeff_pos {ν : ℝ} (hν : 0 < ν) (k : ℕ) (α β : MI) : 0 < yCoeff ν k α β := by
  unfold yCoeff
  have hf : (0 : ℝ) < α.fact := by
    unfold MI.fact; exact_mod_cast Finset.prod_pos fun i _ => Nat.factorial_pos _
  exact mul_pos (zpow_pos hν _) (div_pos (by exact_mod_cast Nat.factorial_pos _) hf)

/-- **Upper bound of Lemma C.13**: `‖F_M(W)‖²_{Y^{2k}_η} ≲ ‖W‖²_{X^{2k}_η}` (as lower integrals). -/
theorem upper (B : Background) (Wt : SpatialWeight) (ν : ℝ) (k : ℕ) (η ϖ : ℝ) (hϖ : 0 < ϖ) :
    ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      B'.YkNormSq Wt s ν (2 * k) η (B'.FM s W) ≤ ENNReal.ofReal Cu *
        ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X +
          ϖ * macroPair id id W W X)) := by
  obtain ⟨Ku, hKu0, hKu⟩ := FM_Dab_L2_le B Wt (2 * k)
  obtain ⟨KE, hKE0, hKE⟩ := weighted_elliptic Wt k η
  set Y := ∑ p ∈ miPairs (2 * k), |yCoeff ν (2 * k) p.1 p.2| with hY
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set cϖ := 5 / 3 * max 1 ϖ⁻¹ with hcϖ
  have hcϖ0 : 0 ≤ cϖ := by positivity
  refine ⟨Y * (Ku * (KE * cϖ)), by positivity, fun B' hB' s hs W hW => ?_⟩
  have hcW := hW.1
  set I : Vel 3 → ℝ := fun X => bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X +
    ϖ * macroPair id id W W X) with hI
  set G := ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
    ENNReal.ofReal (Ku * ∑ i, En Wt (2 * k) (wc W i) X) with hG
  -- Step 1: the velocity integrals
  have h1 : B'.YkNormSq Wt s ν (2 * k) η (B'.FM s W) ≤ ENNReal.ofReal Y * G := by
    unfold YkNormSq
    rw [hY, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    gcongr
    · exact le_abs_self _
    · unfold YNormSq
      exact lintegral_mono fun X => by gcongr; exact hKu B' hB' s hs W hcW X p hp
  -- Step 2: the elliptic estimate
  have hEn : ∀ i, Measurable fun X => ENNReal.ofReal (bracket X ^ η * En Wt (2 * k) (wc W i) X) :=
    fun i => ENNReal.measurable_ofReal.comp ((contDiff_bracket_rpow η).continuous.mul
      (continuous_En Wt _ (contDiff_wc hcW i))).measurable
  have h2 : G = ENNReal.ofReal Ku * ∑ i, ∫⁻ X, ENNReal.ofReal (bracket X ^ η *
      En Wt (2 * k) (wc W i) X) := by
    rw [hG, ← lintegral_finsetSum _ fun i _ => hEn i, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine lintegral_congr fun X => ?_
    have hJ := Real.rpow_nonneg (bracket_pos X).le η
    rw [← ENNReal.ofReal_mul hJ,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hJ (En_nonneg _ _ _ _),
      ← ENNReal.ofReal_mul hKu0]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hR : ∀ i, Measurable fun X => ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) *
      lapIter k (wc W i) X ^ 2 + wc W i X ^ 2)) := fun i =>
    ENNReal.measurable_ofReal.comp ((contDiff_bracket_rpow η).continuous.mul
      (((Wt.contDiff.continuous.pow _).mul ((contDiff_lapIter_wc hcW k i).continuous.pow 2)).add
        ((contDiff_wc hcW i).continuous.pow 2))).measurable
  have h3 : ∑ i, ∫⁻ X, ENNReal.ofReal (bracket X ^ η * En Wt (2 * k) (wc W i) X) ≤
      ENNReal.ofReal KE * ∫⁻ X, ENNReal.ofReal (cϖ * I X) := by
    calc ∑ i, ∫⁻ X, ENNReal.ofReal (bracket X ^ η * En Wt (2 * k) (wc W i) X)
        ≤ ∑ i, ENNReal.ofReal KE * ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) *
          lapIter k (wc W i) X ^ 2 + wc W i X ^ 2)) :=
          Finset.sum_le_sum fun i _ => hKE _ (contDiff_wc hcW i)
      _ = ENNReal.ofReal KE * ∫⁻ X, ∑ i, ENNReal.ofReal (bracket X ^ η *
          (Wt.φ X ^ (2 * (2 * k)) * lapIter k (wc W i) X ^ 2 + wc W i X ^ 2)) := by
          rw [← Finset.mul_sum, lintegral_finsetSum _ fun i _ => hR i]
      _ ≤ _ := by
          gcongr with X
          have hJ := Real.rpow_nonneg (bracket_pos X).le η
          have hφ0 : 0 ≤ Wt.φ X ^ (2 * (2 * k)) := by
            obtain ⟨c, C, hc, h⟩ := Wt.comparable
            exact pow_nonneg (le_trans (by have := bracket_pos X; positivity) (h X).1) _
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hI]
          simp only
          rw [topPair_eq hcW, macroPair_eq]
          set A := ∑ i, lapIter k (wc W i) X ^ 2
          set Bs := ∑ i, wc W i X ^ 2
          have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hB0 : 0 ≤ Bs := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have e : ∑ i, bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * lapIter k (wc W i) X ^ 2 +
              wc W i X ^ 2) = bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * A + Bs) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [e]
          have hm1 : (1 : ℝ) ≤ max 1 ϖ⁻¹ := le_max_left _ _
          have hm2 : ϖ⁻¹ ≤ max 1 ϖ⁻¹ := le_max_right _ _
          have hBs : Bs ≤ max 1 ϖ⁻¹ * (ϖ * Bs) := by
            calc Bs = ϖ⁻¹ * (ϖ * Bs) := by field_simp
              _ ≤ _ := by gcongr
          rw [hcϖ]
          have hφA : 0 ≤ Wt.φ X ^ (2 * (2 * k)) * A := mul_nonneg hφ0 hA0
          nlinarith [mul_le_mul_of_nonneg_left hm1 hφA, mul_nonneg hJ hφA,
            mul_le_mul_of_nonneg_left hBs hJ,
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1 hφA) hJ]
  -- conclusion
  have hI0 : ∫⁻ X, ENNReal.ofReal (cϖ * I X) = ENNReal.ofReal cϖ * ∫⁻ X, ENNReal.ofReal (I X) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun X => ?_
    rw [ENNReal.ofReal_mul hcϖ0]
  calc _ ≤ ENNReal.ofReal Y * G := h1
    _ ≤ ENNReal.ofReal Y * (ENNReal.ofReal Ku * (ENNReal.ofReal KE *
        (ENNReal.ofReal cϖ * ∫⁻ X, ENNReal.ofReal (I X)))) := by
        rw [h2, ← hI0]; gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul hY0, ENNReal.ofReal_mul hKu0, ENNReal.ofReal_mul hKE0]
        ring

end FMAux

namespace FMAux

/-- `‖∇ᵐu(X)‖² ≤ 3ᵐ Σ_r |∂^r u(X)|²` (coordinate derivatives). -/
theorem norm_iteratedFDeriv_sq_le {u : Vel 3 → ℝ} (hu : ContDiff ℝ ∞ u) (m : ℕ) (X : Vel 3) :
    ‖iteratedFDeriv ℝ m u X‖ ^ 2 ≤
      3 ^ m * ∑ r : Fin m → Fin 3, PhaseCalc.dXL (List.ofFn r) u X ^ 2 := by
  have h1 := PhaseCalc.norm_le_sum_basis (iteratedFDeriv ℝ m u X)
  simp_rw [← dXL_ofFn hu] at h1
  have h2 := sq_sum_le (Finset.univ : Finset (Fin m → Fin 3))
    fun r => |PhaseCalc.dXL (List.ofFn r) u X|
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, sq_abs] at h2
  push_cast at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- **Lower bound of Lemma C.13**: `‖W‖²_{X^{2k}_η} ≲ ‖F_M(W)‖²_{Y^{2k}_η}` (as lower integrals). -/
theorem lower (B : Background) (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν) (k : ℕ) (η ϖ : ℝ)
    (hϖ : 0 < ϖ) :
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X +
          ϖ * macroPair id id W W X)) ≤
        ENNReal.ofReal Cl * B'.YkNormSq Wt s ν (2 * k) η (B'.FM s W) := by
  obtain ⟨KT, hKT0, hKT⟩ := TL B Wt (2 * k)
  set cL := 3 / 5 * (81 ^ k * 9 ^ k + ϖ) * KT with hcL
  have hcL0 : 0 ≤ cL := by positivity
  set Yi := ∑ q ∈ miPairs (2 * k), (yCoeff ν (2 * k) q.1 q.2)⁻¹ with hYi
  have hYi0 : 0 ≤ Yi := Finset.sum_nonneg fun q _ => (inv_pos.2 (yCoeff_pos hν _ _ _)).le
  refine ⟨cL * Yi, by positivity, fun B' hB' s hs W hW => ?_⟩
  have hcW := hW.1
  set F := B'.FM s W with hF
  set S : Vel 3 → ℝ≥0∞ := fun X => ∑ p ∈ miPairs (2 * k),
    ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 F X V ^ 2) with hS
  -- pointwise
  have hpt : ∀ X : Vel 3, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 *
      k) W W X +
      ϖ * macroPair id id W W X)) ≤ ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal cL * S X) := by
    intro X
    have hJ := Real.rpow_nonneg (bracket_pos X).le η
    have hφ0 : 0 ≤ Wt.φ X := by
      obtain ⟨c, C, hc, h⟩ := Wt.comparable
      exact le_trans (by have := bracket_pos X; positivity) (h X).1
    rw [topPair_eq hcW, macroPair_eq]
    set Q : (Fin (2 * k) → Fin 3) → ℝ := fun r => ∑ i,
      (Wt.φ X ^ (2 * k) * PhaseCalc.dXL (List.ofFn r) (wc W i) X) ^ 2 with hQ
    have hQ0 : ∀ r, 0 ≤ Q r := fun r => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hBs0 : 0 ≤ ∑ i, wc W i X ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA : Wt.φ X ^ (2 * (2 * k)) * ∑ i, lapIter k (wc W i) X ^ 2 ≤
        81 ^ k * ∑ r, Q r := by
      have hi : ∀ i, lapIter k (wc W i) X ^ 2 ≤
          9 ^ k * (9 ^ k * ∑ r : Fin (2 * k) → Fin 3,
            PhaseCalc.dXL (List.ofFn r) (wc W i) X ^ 2) := by
        intro i
        have h1 := LapAux.norm_lapIter_le (contDiff_wc hcW i) k X
        have h2 := norm_iteratedFDeriv_sq_le (contDiff_wc hcW i) (2 * k) X
        rw [pow_mul, show ((3 : ℝ) ^ 2) = 9 by norm_num] at h2
        have h3 : lapIter k (wc W i) X ^ 2 ≤
            (3 ^ k * ‖iteratedFDeriv ℝ (2 * k) (wc W i) X‖) ^ 2 := by
          rw [← sq_abs, ← Real.norm_eq_abs]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, show ((3 : ℝ) ^ 2) = 9 by norm_num] at h3
        exact h3.trans (by gcongr)
      calc Wt.φ X ^ (2 * (2 * k)) * ∑ i, lapIter k (wc W i) X ^ 2
          ≤ Wt.φ X ^ (2 * (2 * k)) * ∑ i, 9 ^ k * (9 ^ k * ∑ r : Fin (2 * k) → Fin 3,
            PhaseCalc.dXL (List.ofFn r) (wc W i) X ^ 2) := by gcongr with i; exact hi i
        _ = 81 ^ k * ∑ r, Q r := by
            rw [hQ, Finset.sum_comm]
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
            rw [show (81 : ℝ) ^ k = 9 ^ k * 9 ^ k by rw [← mul_pow]; norm_num,
              show 2 * (2 * k) = 2 * k + 2 * k by ring, pow_add]
            ring
    have hQb : ∀ r, ENNReal.ofReal (Q r) ≤ ENNReal.ofReal KT * S X := by
      intro r
      have h := hKT B' hB' s hs W hcW X (List.ofFn r) (by simp)
      simpa only [List.length_ofFn] using h
    have hBb : ENNReal.ofReal (∑ i, wc W i X ^ 2) ≤ ENNReal.ofReal KT * S X := by
      have h := hKT B' hB' s hs W hcW X [] (by simp)
      simpa [PhaseCalc.dXL] using h
    calc ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * (3 / 5 *
          ∑ i, lapIter k (wc W i) X ^ 2) + ϖ * (3 / 5 * ∑ i, wc W i X ^ 2)))
        ≤ ENNReal.ofReal (bracket X ^ η * (3 / 5 * (81 ^ k * ∑ r, Q r + ϖ * ∑ i, wc W i X ^ 2))) :=
            by
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
          nlinarith [hA]
      _ = ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal (3 / 5) * (ENNReal.ofReal (81 ^ k) *
          ∑ r, ENNReal.ofReal (Q r) + ENNReal.ofReal ϖ *
            ENNReal.ofReal (∑ i, wc W i X ^ 2))) := by
          rw [ENNReal.ofReal_mul hJ, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul hϖ.le, ENNReal.ofReal_sum_of_nonneg fun r _ => hQ0 r]
      _ ≤ ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal (3 / 5) * (ENNReal.ofReal (81 ^ k) *
          ∑ _r : Fin (2 * k) → Fin 3, ENNReal.ofReal KT * S X + ENNReal.ofReal ϖ *
            (ENNReal.ofReal KT * S X))) := by
          gcongr with r
          exact hQb r
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, hcL]
          have h9 : ((3 ^ (2 * k) : ℕ) : ℝ≥0∞) = ENNReal.ofReal (9 ^ k) := by
            rw [← ENNReal.ofReal_natCast]; push_cast
            rw [pow_mul]; norm_num
          rw [h9, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_add (by positivity) hϖ.le, ENNReal.ofReal_mul (by positivity)]
          ring
  -- integrate
  have hmeas : ∀ p ∈ miPairs (2 * k), Measurable fun X => ENNReal.ofReal (bracket X ^ η) *
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 F X V ^ 2) := by
    intro p _
    refine (ENNReal.measurable_ofReal.comp (contDiff_bracket_rpow η).continuous.measurable).mul
      (Measurable.lintegral_prod_right' (f := fun q : Vel 3 × Vel 3 =>
        ENNReal.ofReal (B'.Dab Wt s p.1 p.2 F q.1 q.2 ^ 2)) ?_)
    exact ENNReal.measurable_ofReal.comp
      ((SpAux.continuous_Dab B' Wt s p.1 p.2 (sm_FM B' s hcW)).pow 2).measurable
  have hY : ∀ p ∈ miPairs (2 * k), YNormSq η (B'.Dab Wt s p.1 p.2 F) ≤
      ENNReal.ofReal (yCoeff ν (2 * k) p.1 p.2)⁻¹ * B'.YkNormSq Wt s ν (2 * k) η F := by
    intro p hp
    have hy := yCoeff_pos hν (2 * k) p.1 p.2
    calc YNormSq η (B'.Dab Wt s p.1 p.2 F) = ENNReal.ofReal (yCoeff ν (2 * k) p.1 p.2)⁻¹ *
          (ENNReal.ofReal (yCoeff ν (2 * k) p.1 p.2) * YNormSq η (B'.Dab Wt s p.1 p.2 F)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hy).le, inv_mul_cancel₀ hy.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum (f := fun q : MI × MI => ENNReal.ofReal (yCoeff ν (2 * k)
            q.1 q.2) * YNormSq η (B'.Dab Wt s q.1 q.2 F)) (fun _ _ => bot_le) hp
  calc _ ≤ ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal cL * S X) := lintegral_mono hpt
    _ = ENNReal.ofReal cL * ∑ p ∈ miPairs (2 * k), YNormSq η (B'.Dab Wt s p.1 p.2 F) := by
        have e : ∀ X : Vel 3, ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal cL * S X) =
            ENNReal.ofReal cL * ∑ p ∈ miPairs (2 * k), ENNReal.ofReal (bracket X ^ η) *
              ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 F X V ^ 2) := by
          intro X; rw [hS, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        simp_rw [e]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ hmeas]
        rfl
    _ ≤ ENNReal.ofReal cL * ∑ p ∈ miPairs (2 * k), ENNReal.ofReal (yCoeff ν (2 * k) p.1 p.2)⁻¹ *
          B'.YkNormSq Wt s ν (2 * k) η F := by gcongr with p hp; exact hY p hp
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun q _ =>
          (inv_pos.2 (yCoeff_pos hν _ _ _)).le, ← mul_assoc, ← ENNReal.ofReal_mul hcL0]

end FMAux

/-- **Lemma C.13** (footnote 20): `‖F_M(W)‖_{Y^{2k}_η} ≍_{k,η} ‖W‖_{X^{2k}_η}` for smooth
compactly supported `W`, uniformly in `s ≥ 0`, `R₀`. -/
theorem YNorm_FM_comparable (ν : ℝ) (hν : 0 < ν) (k : ℕ) (hk : 1 ≤ k) (η ϖ : ℝ) (hϖ : 0 < ϖ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      c * XnNorm Wt (2 * k) η ϖ W ≤ B'.YkNorm Wt s ν (2 * k) η (B'.FM s W) ∧
        B'.YkNorm Wt s ν (2 * k) η (B'.FM s W) ≤ C * XnNorm Wt (2 * k) η ϖ W := by
  have _hk := hk -- (the estimate holds for every `k`)
  obtain ⟨Cu, hCu0, hCu⟩ := FMAux.upper B Wt ν k η ϖ hϖ
  obtain ⟨Cl, hCl0, hCl⟩ := FMAux.lower B Wt hν k η ϖ hϖ
  set Cl' := max Cl 1 with hCl'
  have hCl'0 : 0 < Cl' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / √Cl', √Cu, by positivity, fun B' hB' s hs W hW => ?_⟩
  obtain ⟨hnn, hint⟩ := FMAux.integrand_facts Wt k η ϖ hϖ.le hW
  set Xi := XnInner Wt (2 * k) η ϖ W W with hXi
  have hXi0 : 0 ≤ Xi := integral_nonneg hnn
  have hXl : ENNReal.ofReal Xi = ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) *
      topPair (2 * k) W W X + ϖ * macroPair id id W W X)) :=
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
  set Y := B'.YkNormSq Wt s ν (2 * k) η (B'.FM s W) with hY
  have hYu : Y ≤ ENNReal.ofReal (Cu * Xi) := by
    rw [ENNReal.ofReal_mul hCu0, hXl]; exact hCu B' hB' s hs W hW
  have hYt : Y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hYu
  have hY1 : Y.toReal ≤ Cu * Xi := ENNReal.toReal_le_of_le_ofReal (by positivity) hYu
  have hY2 : Xi ≤ Cl' * Y.toReal := by
    have h := hCl B' hB' s hs W hW
    rw [← hY] at h
    rw [← hXl, ← ENNReal.ofReal_toReal hYt, ← ENNReal.ofReal_mul hCl0,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact h.trans (by gcongr; exact le_max_left _ _)
  have hXn : XnNorm Wt (2 * k) η ϖ W = √Xi := rfl
  have hYn : B'.YkNorm Wt s ν (2 * k) η (B'.FM s W) = √Y.toReal := rfl
  rw [hXn, hYn]
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), ← Real.sqrt_mul' _ hCl'0.le,
      mul_comm]
    exact Real.sqrt_le_sqrt hY2
  · rw [← Real.sqrt_mul hCu0]
    exact Real.sqrt_le_sqrt hY1

/-- **Lemma A.1, (A.6)**: `‖C̄_s³ E‖_{X^{2k}_η} ≲_{k,η} R_s^{−r}` for `η ≤ η̄` and
`E = (E_U, E_P, 0)` (the forcing of (3.11)), uniformly in `s ≥ 0`, `R₀`. The hypothesis
`r < 3/2` makes `⟨X⟩^{η−2r}` integrable at infinity (`η − 2r ≤ 4r − 9 < −3`). -/
theorem XnNorm_error_le (k : ℕ) {η : ℝ} (hη : η ≤ etaBar B.r) (ϖ : ℝ) (hr32 : B.r < 3 / 2) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      XnNorm Wt (2 * k) η ϖ (fun X => (B'.Cs s X ^ 3 • B'.errorU s X,
        B'.Cs s X ^ 3 * B'.errorP s X, 0)) ≤ C * B'.Rs s ^ (-B.r) := by
  have hr1 := B.P.one_lt_r
  set p := η - 2 * B.r with hp
  have hp3 : p < -3 := by unfold etaBar at hη; linarith
  obtain ⟨I, hI⟩ := LapAux.tail_integral hp3
  have hI0 : 0 ≤ I := by
    have h := (hI 1 le_rfl).2
    rw [Real.one_rpow, one_mul] at h
    rw [← h]
    exact integral_nonneg fun X => Set.indicator_nonneg (fun Y hY => Real.rpow_nonneg
      (norm_nonneg _) _) X
  obtain ⟨K0, hK00, hK0⟩ := SpAux.Cs3_error_deriv_le B (2 * k)
  obtain ⟨K1, hK10, hK1⟩ := SpAux.Cs3_error_deriv_le B 0
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφ⟩ := SpAux.phi_bounds Wt
  set Cp := max Cφ 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  set Kt := 2 * (Cp ^ (4 * k) * 9 ^ k * K0 ^ 2 + |ϖ| * K1 ^ 2) with hKt
  have hKt0 : 0 ≤ Kt := by positivity
  refine ⟨√(Kt * I), fun B' hB' s hs => ?_⟩
  set R := B'.Rs s with hR
  have hR1 : 1 ≤ R := SpAux.one_le_Rs B' hs
  have hR0 : 0 < R := by linarith
  set W : MacroField := fun X => (B'.Cs s X ^ 3 • B'.errorU s X,
    B'.Cs s X ^ 3 * B'.errorP s X, 0) with hW
  set U : Vel 3 → Vel 3 := fun Y => B'.Cs s Y ^ 3 • B'.errorU s Y with hU
  set P : Vel 3 → ℝ := fun Y => B'.Cs s Y ^ 3 * B'.errorP s Y with hP
  have hPe : B'.errorP s = fun Y => (3 : ℝ) • B'.errorC s Y :=
    funext fun Y => by rw [(B'.errorRho_eq s Y).2, smul_eq_mul]
  have hUc : ContDiff ℝ ∞ U :=
    ((SpAux.contDiff_Cs B' s).pow 3).smul (SpAux.contDiff_errorU B' s)
  have hPc : ContDiff ℝ ∞ P := by
    have : ContDiff ℝ ∞ (B'.errorP s) := by
      rw [hPe]; exact (SpAux.contDiff_errorC B' s).const_smul _
    exact ((SpAux.contDiff_Cs B' s).pow 3).mul this
  -- the pointwise bound
  have hpt : ∀ X : Vel 3, ‖bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X +
      ϖ * macroPair id id W W X)‖ ≤ Kt * R ^ (6 - 6 * B.r) *
        Set.indicator {X : Vel 3 | R ≤ ‖X‖} (fun X => ‖X‖ ^ p) X := by
    intro X
    have hJ := bracket_pos X
    set J := bracket X with hJdef
    set ind := Set.indicator {Y : Vel 3 | R ≤ ‖Y‖} (1 : Vel 3 → ℝ) X with hind
    set Q := R ^ (3 - 3 * B.r) * J ^ (-B.r) * ind with hQ
    have hind0 : 0 ≤ ind := Set.indicator_nonneg (fun _ _ => zero_le_one) X
    have hQ0 : 0 ≤ Q := by positivity
    -- the top-order terms
    have hT : topPair (2 * k) W W X = ‖lapIter k U X‖ ^ 2 + lapIter k P X ^ 2 := by
      simp only [topPair, if_pos (even_two_mul k), Nat.mul_div_cancel_left k two_pos, macroPair,
        hW, LapAux.lapIter_zero, real_inner_self_eq_norm_sq]
      ring
    have hM : macroPair id id W W X = ‖U X‖ ^ 2 + P X ^ 2 := by
      simp only [macroPair, hW, id, real_inner_self_eq_norm_sq]
      ring
    have hLU : ‖lapIter k U X‖ ≤ 3 ^ k * (K0 * Q * J⁻¹ ^ (2 * k)) :=
      (LapAux.norm_lapIter_le hUc k X).trans (by gcongr; exact (hK0 B' hB' s hs X).1)
    have hLP : ‖lapIter k P X‖ ≤ 3 ^ k * (K0 * Q * J⁻¹ ^ (2 * k)) :=
      (LapAux.norm_lapIter_le hPc k X).trans (by gcongr; exact (hK0 B' hB' s hs X).2)
    have hU0 : ‖U X‖ ≤ K1 * Q := by
      have h := (hK1 B' hB' s hs X).1
      rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h
    have hP0 : ‖P X‖ ≤ K1 * Q := by
      have h := (hK1 B' hB' s hs X).2
      rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h
    have hφX : Wt.φ X ^ (2 * (2 * k)) ≤ Cp ^ (4 * k) * J ^ (4 * k) := by
      rw [← mul_pow, show 2 * (2 * k) = 4 * k by ring]
      have h0 : 0 ≤ Wt.φ X := le_trans (by positivity) (hφ X).1
      exact pow_le_pow_left₀ h0 ((hφ X).2.1.trans (by gcongr; exact le_max_left _ _)) _
    have hφ0 : 0 ≤ Wt.φ X ^ (2 * (2 * k)) := by
      have h0 : 0 ≤ Wt.φ X := le_trans (by positivity) (hφ X).1
      positivity
    -- the top-order part
    have hJJ : J ^ (4 * k) * (J⁻¹ ^ (2 * k)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * k * 2 = 4 * k by ring, ← mul_pow, mul_inv_cancel₀ hJ.ne',
        one_pow]
    have hA1 : Wt.φ X ^ (2 * (2 * k)) * (‖lapIter k U X‖ ^ 2 + lapIter k P X ^ 2) ≤
        Cp ^ (4 * k) * 9 ^ k * K0 ^ 2 * (2 * Q ^ 2) := by
      have hP2 : lapIter k P X ^ 2 = ‖lapIter k P X‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [hP2]
      have hb : ‖lapIter k U X‖ ^ 2 + ‖lapIter k P X‖ ^ 2 ≤
          2 * (3 ^ k * (K0 * Q * J⁻¹ ^ (2 * k))) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hLU 2
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hLP 2
        linarith
      calc _ ≤ (Cp ^ (4 * k) * J ^ (4 * k)) * (2 * (3 ^ k * (K0 * Q * J⁻¹ ^ (2 * k))) ^ 2) :=
            mul_le_mul hφX hb (by positivity) (by positivity)
        _ = Cp ^ (4 * k) * (3 ^ k) ^ 2 * K0 ^ 2 * (2 * Q ^ 2) *
            (J ^ (4 * k) * (J⁻¹ ^ (2 * k)) ^ 2) := by ring
        _ = _ := by rw [hJJ, ← pow_mul, show (3 : ℝ) ^ (k * 2) = 9 ^ k by
              rw [pow_mul']; norm_num]; ring
    have hA2 : |ϖ * (‖U X‖ ^ 2 + P X ^ 2)| ≤ |ϖ| * K1 ^ 2 * (2 * Q ^ 2) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ ‖U X‖ ^ 2 + P X ^ 2 by positivity)]
      have hP2 : P X ^ 2 = ‖P X‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [hP2]
      have := pow_le_pow_left₀ (norm_nonneg _) hU0 2
      have := pow_le_pow_left₀ (norm_nonneg _) hP0 2
      have h0 : 0 ≤ |ϖ| := abs_nonneg _
      nlinarith
    have hmain : ‖Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X + ϖ * macroPair id id W W X‖ ≤
        Kt * Q ^ 2 := by
      rw [hT, hM, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg hφ0 (by positivity))]
      calc _ ≤ Cp ^ (4 * k) * 9 ^ k * K0 ^ 2 * (2 * Q ^ 2) + |ϖ| * K1 ^ 2 * (2 * Q ^ 2) :=
            add_le_add hA1 hA2
        _ = Kt * Q ^ 2 := by rw [hKt]; ring
    -- the weight
    have hw : J ^ η * Q ^ 2 ≤ R ^ (6 - 6 * B.r) *
        Set.indicator {X : Vel 3 | R ≤ ‖X‖} (fun X => ‖X‖ ^ p) X := by
      by_cases hX : R ≤ ‖X‖
      · have hi : ind = 1 := by simp [hind, hX]
        rw [Set.indicator_of_mem (show X ∈ {X : Vel 3 | R ≤ ‖X‖} from hX), hQ, hi, mul_one]
        have hn : 0 < ‖X‖ := by linarith
        have e1 : (R ^ (3 - 3 * B.r) * J ^ (-B.r)) ^ 2 =
            R ^ (6 - 6 * B.r) * J ^ (-2 * B.r) := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (J ^ (-B.r)),
            ← Real.rpow_mul hR0.le, ← Real.rpow_mul hJ.le]
          congr 2 <;> push_cast <;> ring
        rw [e1]
        have e2 : J ^ η * (R ^ (6 - 6 * B.r) * J ^ (-2 * B.r)) = R ^ (6 - 6 * B.r) * J ^ p := by
          rw [hp, show η - 2 * B.r = η + -2 * B.r by ring, Real.rpow_add hJ]; ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn (norm_le_bracket X)
          (by linarith : p ≤ 0)) (Real.rpow_nonneg hR0.le _)
      · have hi : ind = 0 := by simp [hind, hX]
        rw [hQ, hi, Set.indicator_of_notMem (show X ∉ {X : Vel 3 | R ≤ ‖X‖} from hX)]
        simp
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hJ.le _)]
    calc J ^ η * ‖_‖ ≤ J ^ η * (Kt * Q ^ 2) :=
          mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg hJ.le _)
      _ = Kt * (J ^ η * Q ^ 2) := by ring
      _ ≤ Kt * (R ^ (6 - 6 * B.r) *
          Set.indicator {X : Vel 3 | R ≤ ‖X‖} (fun X => ‖X‖ ^ p) X) := by gcongr
      _ = _ := by ring
  -- integrate
  obtain ⟨hint, hval⟩ := hI R hR1
  have hexp : R ^ (6 - 6 * B.r) * R ^ (p + 3) ≤ (R ^ (-B.r)) ^ 2 := by
    rw [← Real.rpow_add hR0, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
    unfold etaBar at hη
    push_cast
    rw [hp]
    linarith
  have hInner : XnInner Wt (2 * k) η ϖ W W ≤ Kt * I * (R ^ (-B.r)) ^ 2 := by
    unfold XnInner
    calc _ ≤ ‖∫ X, bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X +
          ϖ * macroPair id id W W X)‖ := Real.le_norm_self _
      _ ≤ ∫ X, ‖bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X +
          ϖ * macroPair id id W W X)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ X, Kt * R ^ (6 - 6 * B.r) *
          Set.indicator {X : Vel 3 | R ≤ ‖X‖} (fun X => ‖X‖ ^ p) X :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun X => norm_nonneg _)
            (hint.const_mul _) (Filter.Eventually.of_forall hpt)
      _ = Kt * I * (R ^ (6 - 6 * B.r) * R ^ (p + 3)) := by
          rw [integral_const_mul, hval]; ring
      _ ≤ Kt * I * (R ^ (-B.r)) ^ 2 := by gcongr
  unfold XnNorm
  calc √(XnInner Wt (2 * k) η ϖ W W) ≤ √(Kt * I * (R ^ (-B.r)) ^ 2) := Real.sqrt_le_sqrt hInner
    _ = √(Kt * I) * R ^ (-B.r) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg hR0.le _)]

end Background

end KineticTheory.Implosion
