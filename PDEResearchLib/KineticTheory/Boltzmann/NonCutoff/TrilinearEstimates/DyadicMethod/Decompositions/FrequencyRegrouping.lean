import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Decompositions.FrequencyDecomposition

/-!
# Regrouping the four finite frequency sectors

The estimates use different fixed indices in each sector. These identities
retain the same rectangular truncation when the summation order is changed.
-/

open MeasureTheory Metric
open scoped ENNReal FourierTransform

noncomputable section

namespace KineticTheory.Boltzmann

/-- The first sector sums the test blocks at each pair of incoming indices. -/
theorem sum_frequencyInteraction_zero {E : Type*} [AddCommMonoid E]
    (S : Finset ℕ) (F : ℕ → ℕ → ℕ → E) :
    (∑ x ∈ (S.product (S.product S)).filter (fun x =>
      frequencyInteraction x.1 x.2.1 x.2.2 = 0), F x.1 x.2.1 x.2.2) =
      ∑ p ∈ S, ∑ l ∈ S.filter (fun l => l + 5 ≤ p), ∑ m ∈ S, F p l m := by
  have h (p l m : ℕ) : frequencyInteraction p l m = 0 ↔ l + 5 ≤ p := by
    unfold frequencyInteraction
    split_ifs <;> simp_all
  simp only [h, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro l _
  split_ifs <;> simp

/-- The second sector groups the lower partner frequencies at each
high second-input index before summing the test blocks. -/
theorem sum_frequencyInteraction_one {E : Type*} [AddCommMonoid E]
    (S : Finset ℕ) (F : ℕ → ℕ → ℕ → E) :
    (∑ x ∈ (S.product (S.product S)).filter (fun x =>
      frequencyInteraction x.1 x.2.1 x.2.2 = 1), F x.1 x.2.1 x.2.2) =
      ∑ l ∈ S, ∑ p ∈ S.filter (fun p => p + 5 ≤ l), ∑ m ∈ S, F p l m := by
  have h (p l m : ℕ) : frequencyInteraction p l m = 1 ↔ p + 5 ≤ l := by
    unfold frequencyInteraction
    split_ifs
    all_goals simp_all
    omega
  simp only [h, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp

/-- The third sector groups the comparable second-input and test blocks. -/
theorem sum_frequencyInteraction_two {E : Type*} [AddCommMonoid E]
    (S : Finset ℕ) (F : ℕ → ℕ → ℕ → E) :
    (∑ x ∈ (S.product (S.product S)).filter (fun x =>
      frequencyInteraction x.1 x.2.1 x.2.2 = 2), F x.1 x.2.1 x.2.2) =
      ∑ p ∈ S, ∑ l ∈ S.filter (fun l => l < p + 5 ∧ p < l + 5),
        ∑ m ∈ S.filter (fun m => p ≤ m + 10), F p l m := by
  have h (p l m : ℕ) : frequencyInteraction p l m = 2 ↔
      (l < p + 5 ∧ p < l + 5) ∧ p ≤ m + 10 := by
    unfold frequencyInteraction
    split_ifs <;> simp_all
  simp only [h, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l < p + 5 ∧ p < l + 5 <;> simp [hl]

/-- The fourth sector groups the second-input blocks at fixed first-input
and low test frequencies. -/
theorem sum_frequencyInteraction_three {E : Type*} [AddCommMonoid E]
    (S : Finset ℕ) (F : ℕ → ℕ → ℕ → E) :
    (∑ x ∈ (S.product (S.product S)).filter (fun x =>
      frequencyInteraction x.1 x.2.1 x.2.2 = 3), F x.1 x.2.1 x.2.2) =
      ∑ p ∈ S, ∑ m ∈ S.filter (fun m => m + 10 < p),
        ∑ l ∈ S.filter (fun l => l < p + 5 ∧ p < l + 5), F p l m := by
  have h (p l m : ℕ) : frequencyInteraction p l m = 3 ↔
      (l < p + 5 ∧ p < l + 5) ∧ m + 10 < p := by
    unfold frequencyInteraction
    split_ifs <;> simp_all
  simp only [h, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m + 10 < p <;> simp [hm]

/-- Assume `K` is forward supported, `AnnularCutoff.IsProfile ρ`, and `fourierCollisionDensity K F
G H T` is integrable with respect to `volume.prod ((sphereMeasure d).prod volume)`. Then
`localizedFourierCollisionDensity χ K ρ F G H T p l m` is integrable with respect to `volume.prod
((sphereMeasure d).prod volume)`. -/
private theorem integrable_localized_fourier_density {d : ℕ}
    (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d) (hforward : NonCutoff.IsForwardSupported K)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) (F G H T : Vel d → ℂ)
    (hi : Integrable (fourierCollisionDensity K F G H T)
      (volume.prod ((sphereMeasure d).prod volume))) (p l m : ℕ) :
    Integrable (localizedFourierCollisionDensity χ K ρ F G H T p l m)
      (volume.prod ((sphereMeasure d).prod volume)) := by
  have h₁ : Measurable (fun (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) => x.2.2) :=
    measurable_snd.snd
  have h₂ : Measurable (fun (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) => x.1 - x.2.2) :=
    measurable_fst.sub h₁
  have h := χ.integrable_block_smul h₁
    (χ.integrable_block_smul h₂ (χ.integrable_block_smul measurable_fst hi m) l) p
  refine h.congr (ae_of_all _ fun x => ?_)
  simpa only [smul_smul, mul_assoc] using
    (localizedFourierCollisionDensity_eq χ K hforward hρ F G H T p l m x).symm

/-- The four groups in a finite frequency truncation of (2.3), expressed with
the same projections that occur in the individual block estimates. -/
theorem fourierInteractionPartialSum_eq_grouped {d : ℕ}
    (χ : Besov.Cutoff (Vel d)) (heven : ∀ x, χ (-x) = χ x)
    (K : CollisionKernel d) (hforward : NonCutoff.IsForwardSupported K)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) (F G H T : Vel d → ℂ)
    (hi : Integrable (fourierCollisionDensity K F G H T)
      (volume.prod ((sphereMeasure d).prod volume))) (N : ℕ) :
    let M := Finset.range (N + 1)
    let μ := (volume : Measure (Vel d)).prod ((sphereMeasure d).prod volume)
    let S (p : ℕ) := M.filter (fun l => l < p + 5 ∧ p < l + 5)
    let U (p : ℕ) := M.filter (fun m => p ≤ m + 10 ∧ m ≤ p + 10)
    fourierInteractionPartialSum χ K ρ F G H T N =
      (∑ p ∈ M, ∑ l ∈ M.filter (fun l => l + 5 ≤ p), ∫ x,
        fourierCollisionDensity K (separatedKineticSymbol ρ p F)
          (fun η => (χ.block p η : ℂ) * G η) (fun τ => (χ.block l τ : ℂ) * H τ)
          (fun ξ => ((χ.low N ξ * separatedOutputCutoff χ p ξ : ℝ) : ℂ) * T ξ) x ∂μ) +
      (∑ l ∈ M.filter (fun l => 5 ≤ l), ∫ x, fourierCollisionDensity K F
        (fun η => (χ.low (l - 5) η : ℂ) * G η) (fun τ => (χ.block l τ : ℂ) * H τ)
        (fun ξ => ((χ.low N ξ * separatedOutputCutoff χ l ξ : ℝ) : ℂ) * T ξ) x ∂μ) +
      (∑ p ∈ M, ∫ x, fourierCollisionDensity K F
        (fun η => (χ.block p η : ℂ) * G η)
        (fun τ => ((∑ l ∈ S p, χ.block l τ : ℝ) : ℂ) * H τ)
        (fun ξ => ((∑ m ∈ U p, χ.block m ξ : ℝ) : ℂ) * T ξ) x ∂μ) +
      (∑ p ∈ M, ∑ m ∈ M.filter (fun m => m + 10 < p), ∫ x,
        fourierCollisionDensity K (separatedKineticSymbol ρ p F)
          (fun η => (χ.block p η : ℂ) * G η)
          (fun τ => ((χ.low N τ * separatedOutputCutoff χ p τ : ℝ) : ℂ) * H τ)
          (fun ξ => (χ.block m ξ : ℂ) * T ξ) x ∂μ) := by
  intro M μ S U
  let D p l m := localizedFourierCollisionDensity χ K ρ F G H T p l m
  let I p l m := ∫ x, D p l m x ∂μ
  have hD (p l m : ℕ) : Integrable (D p l m) μ :=
    integrable_localized_fourier_density χ K hforward hρ F G H T hi p l m
  change (∑ i : Fin 4, ∑ x ∈ (M.product (M.product M)).filter (fun x =>
    frequencyInteraction x.1 x.2.1 x.2.2 = i), I x.1 x.2.1 x.2.2) = _
  rw [Fin.sum_univ_four, sum_frequencyInteraction_zero M I, sum_frequencyInteraction_one M I,
    sum_frequencyInteraction_two M I, sum_frequencyInteraction_three M I]
  congr 1
  · congr 1
    · congr 1
      · apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro l hl
        have hgap := (Finset.mem_filter.mp hl).2
        unfold I
        rw [← integral_finsetSum _ (fun m _ => hD p l m)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [D]
        rw [sum_localizedFourierCollisionDensity_separated_eq_low_test χ K ρ F G H T N
          (Or.inl hgap), if_pos hgap, max_eq_left (by omega : l ≤ p),
          fourierCollisionDensity_mul_real_symbols, mul_assoc]
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro l hl
        by_cases hl₅ : 5 ≤ l
        · rw [if_pos hl₅]
          have hidx : M.filter (fun p => p + 5 ≤ l) = Finset.range (l - 5 + 1) := by
            ext j
            have hlN : l < N + 1 := Finset.mem_range.mp hl
            dsimp only [M]
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          rw [hidx]
          unfold I
          have hsum (p : ℕ) := (integral_finsetSum M (fun m _ => hD p l m)).symm
          simp_rw [hsum]
          rw [← integral_finsetSum _ (fun p _ => integrable_finsetSum M fun m _ => hD p l m)]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [D]
          rw [sum_sum_localizedFourierCollisionDensity_W2_eq_low χ K ρ F G H T
            (show l - 5 + 5 ≤ l by omega) N, fourierCollisionDensity_mul_real_symbols]
          simp only [fourierCollisionDensity, Complex.real_smul, Complex.ofReal_mul]
          ring
        · have hz : M.filter (fun p => p + 5 ≤ l) = ∅ := by
            apply Finset.filter_false_of_mem
            intro p _
            omega
          rw [hz, Finset.sum_empty, if_neg hl₅]
    · apply Finset.sum_congr rfl
      intro p _
      have hfilter (l : ℕ) (hl : l ∈ S p) :
          (∑ m ∈ M.filter (fun m => p ≤ m + 10), I p l m) = ∑ m ∈ U p, I p l m := by
        symm
        refine Finset.sum_subset (fun m hm => ?_) fun m hm hn => ?_
        · exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.1⟩
        · have hm₁ := (Finset.mem_filter.mp hm).2
          have hm₂ : ¬m ≤ p + 10 := fun hu => hn (Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hm).1, hm₁, hu⟩)
          obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hl).2
          simp [I, D, localizedFourierCollisionDensity, not_le.mpr h₁, not_le.mpr h₂, hm₁, hm₂]
      rw [show M.filter (fun l => l < p + 5 ∧ p < l + 5) = S p from rfl]
      simp only [Finset.sum_congr rfl hfilter]
      unfold I
      have hsum (l : ℕ) := (integral_finsetSum (U p) (fun m _ => hD p l m)).symm
      simp_rw [hsum]
      rw [← integral_finsetSum _ (fun l _ => integrable_finsetSum (U p) fun m _ => hD p l m)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [D]
      rw [sum_sum_localizedFourierCollisionDensity_W3_eq_windows χ K ρ F G H T p (S p) (U p)
        (fun l hl => (Finset.mem_filter.mp hl).2)
        (fun m hm => ⟨(Finset.mem_filter.mp hm).2.2, (Finset.mem_filter.mp hm).2.1⟩),
        fourierCollisionDensity_mul_real_symbols]
      simp only [fourierCollisionDensity, Complex.real_smul, Complex.ofReal_mul, map_mul,
        Complex.conj_ofReal]
      ring
  · apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro m hm
    unfold I
    rw [← integral_finsetSum _ (fun l _ => hD p l m)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [D]
    rw [sum_localizedFourierCollisionDensity_W4_eq_low_wide χ heven K ρ F G H T
      (Finset.mem_filter.mp hm).2 N, fourierCollisionDensity_mul_real_symbols]
    congr 1
    ring

/-- A finite triangular sum is dominated by the series indexed by
the lower index and the gap. The estimate is independent of the truncation. -/
theorem sum_filter_gap_le_tsum {r : ℕ} (S : Finset ℕ) (A : ℕ → ℕ → ℝ≥0∞) :
    (∑ p ∈ S, ∑ l ∈ S.filter (fun l => l + r ≤ p), A l p) ≤
      ∑' k, ∑' l, if r ≤ k then A l (l + k) else 0 := by
  let D := (S.product S).filter (fun x : ℕ × ℕ => x.2 + r ≤ x.1)
  let e (x : ℕ × ℕ) := (x.1 - x.2, x.2)
  let B (y : ℕ × ℕ) := if r ≤ y.1 then A y.2 (y.2 + y.1) else 0
  have he : Set.InjOn e (↑D : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have h₁ := congrArg Prod.fst hxy
    have h₂ := congrArg Prod.snd hxy
    dsimp only [e] at h₁ h₂
    exact Prod.ext (by omega) h₂
  have hB (x : ℕ × ℕ) (hx : x ∈ D) : B (e x) = A x.2 x.1 := by
    have h := (Finset.mem_filter.mp hx).2
    simp only [B, e, if_pos (show r ≤ x.1 - x.2 by omega),
      show x.2 + (x.1 - x.2) = x.1 by omega]
  calc
    _ = ∑ x ∈ D, A x.2 x.1 := by
      simp only [D, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
    _ = ∑ y ∈ D.image e, B y := by
      rw [Finset.sum_image he]
      exact Finset.sum_congr rfl fun x hx => (hB x hx).symm
    _ ≤ ∑' y, B y := ENNReal.sum_le_tsum _
    _ = _ := ENNReal.tsum_prod'

end KineticTheory.Boltzmann
