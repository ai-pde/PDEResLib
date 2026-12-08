import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Calculus

/-!
# Summing an integrated row estimate over spatial derivative orders

Lemma 6.3 (p. 994) is stated for one spatial multi-index `α` with `|α| ≤ N − 1`; the energy method
sums it over all such `α`. This file provides the bookkeeping: an integrated row inequality that
holds for each `α` almost everywhere in time is summed, and its right side is replaced by an
integrated upper bound for the sum of the source norms.

## Main results

* `ae_sum_integratedInteractionRow`: the summed row inequality.
* `sum_interactionComponentBounds`: summing componentwise bounds, keeping the gradient term spent by
  the density row.
-/

open Filter MeasureTheory PDEResLib Set

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- A function integrable on `(0, T)` is interval integrable on `[0, t]` for every `t ∈ (0, T)`. -/
theorem intervalIntegrable_of_integrableOn_prefix {T t : ℝ} (ht : t ∈ Ioo 0 T)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 T)) : IntervalIntegrable f volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
    (hf.mono_set (Ioo_subset_Ioo_right ht.2.le))

/-- Sum the row over spatial orders, and replace its right side by the
integrated upper bound for the sum of the source norms. -/
theorem ae_sum_integratedInteractionRow {I : Type*} [Fintype I] {T ε : ℝ}
    (P : I → ℝ → ℝ) (P₀ : I → ℝ) (G F D C : I → ℝ → ℝ) (bound : ℝ → ℝ)
    (hG : ∀ i, IntegrableOn (G i) (Ioo 0 T)) (hF : ∀ i, IntegrableOn (F i) (Ioo 0 T))
    (hD : ∀ i, IntegrableOn (D i) (Ioo 0 T)) (hC : ∀ i, IntegrableOn (C i) (Ioo 0 T))
    (hB : IntegrableOn bound (Ioo 0 T))
    (hRow : ∀ i, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      P i t - P₀ i + (1 / 2 : ℝ) * (∫ x in 0..t, G i x) ≤
        ∫ x in 0..t, (1 / 2 : ℝ) * F i x + (4 * ε)⁻¹ * D i x + ε * C i x)
    (hBound : ∀ᵐ x ∂volume.restrict (Ioo 0 T),
      (∑ i, ((1 / 2 : ℝ) * F i x + (4 * ε)⁻¹ * D i x + ε * C i x)) ≤ bound x) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∑ i, P i t) - (∑ i, P₀ i) + (1 / 2 : ℝ) * (∫ x in 0..t, ∑ i, G i x) ≤
        ∫ x in 0..t, bound x := by
  filter_upwards [ae_all_iff.mpr hRow, ae_restrict_mem (μ := (volume : Measure ℝ))
    measurableSet_Ioo]
    with t ht ht'
  let R (i : I) (x : ℝ) := (1 / 2 : ℝ) * F i x + (4 * ε)⁻¹ * D i x + ε * C i x
  have hR (i : I) : IntegrableOn (R i) (Ioo 0 T) :=
    (((hF i).const_mul _).add ((hD i).const_mul _)).add ((hC i).const_mul _)
  have hRI : IntegrableOn (fun x => ∑ i, R i x) (Ioo 0 T) :=
    integrable_finsetSum _ (fun i _ => hR i)
  have hS : (∫ x in 0..t, ∑ i, R i x) ≤ ∫ x in 0..t, bound x := by
    rw [intervalIntegral.integral_of_le ht'.1.le, intervalIntegral.integral_of_le ht'.1.le]
    have hSub : volume.restrict (Ioc 0 t) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono (Ioc_subset_Ioo_right ht'.2) le_rfl
    exact integral_mono_ae (Integrable.mono_measure hRI hSub)
      (Integrable.mono_measure hB hSub) (ae_mono hSub hBound)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => ht i)
  change (∑ i, (P i t - P₀ i + (1 / 2 : ℝ) * (∫ x in 0..t, G i x))) ≤
    ∑ i, ∫ x in 0..t, R i x at h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← intervalIntegral.integral_finsetSum (fun i _ => intervalIntegrable_of_integrableOn_prefix
      ht' (hG i)),
    ← intervalIntegral.integral_finsetSum (fun i _ => intervalIntegrable_of_integrableOn_prefix
      ht' (hR i))] at h
  exact h.trans hS


/-- Sum componentwise bounds, retaining the gradient spent by the density row. -/
theorem sum_interactionComponentBounds {I J : Type*} [Fintype I] [Fintype J]
    (F D C L : I → J → ℝ) {ε A B F₀ D₀ C₀ : ℝ}
    (hε : 0 < ε) (hF₀ : 0 ≤ F₀) (hD₀ : 0 ≤ D₀) (hC₀ : 0 ≤ C₀)
    (hF : ∀ i j, F i j ≤ A * F₀) (hD : ∀ i j, D i j ≤ 2 * L i j + B * D₀)
    (hC : ∀ i j, C i j ≤ A * C₀) {K : ℝ}
    (hA : (Fintype.card I : ℝ) * Fintype.card J * A ≤ K)
    (hB : (Fintype.card I : ℝ) * Fintype.card J * B ≤ K) (hK : 0 ≤ K) :
    (∑ i, ((1 / 2 : ℝ) * (∑ j, F i j) + (4 * ε)⁻¹ * (∑ j, D i j) +
      ε * (∑ j, C i j))) ≤
      K * F₀ + (4 * ε)⁻¹ * (2 * (∑ i, ∑ j, L i j) + K * D₀) + ε * (K * C₀) := by
  have hConst (c x : ℝ) : (∑ _ : I, ∑ _ : J, c * x) =
      ((Fintype.card I : ℝ) * Fintype.card J * c) * x := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hS (f g : I → J → ℝ) (h : ∀ i j, f i j ≤ g i j) :
      (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, g i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  have hSF := (hS F (fun _ _ => A * F₀) hF).trans
    ((hConst A F₀).le.trans (mul_le_mul_of_nonneg_right hA hF₀))
  have hSC := (hS C (fun _ _ => A * C₀) hC).trans
    ((hConst A C₀).le.trans (mul_le_mul_of_nonneg_right hA hC₀))
  have hSD := hS D (fun i j => 2 * L i j + B * D₀) hD
  have hSD' : (∑ i, ∑ j, D i j) ≤ 2 * (∑ i, ∑ j, L i j) + K * D₀ := by
    calc
      _ ≤ ∑ i, ∑ j, (2 * L i j + B * D₀) := hSD
      _ = 2 * (∑ i, ∑ j, L i j) + ((Fintype.card I : ℝ) * Fintype.card J * B) * D₀ := by
        rw [← hConst]
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hB hD₀)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hF' : (1 / 2 : ℝ) * (∑ i, ∑ j, F i j) ≤ K * F₀ := by
    calc
      _ ≤ (1 / 2 : ℝ) * (K * F₀) := mul_le_mul_of_nonneg_left hSF (by norm_num)
      _ ≤ _ := by
        have h0 : 0 ≤ K * F₀ := mul_nonneg hK hF₀
        linarith
  exact add_le_add (add_le_add hF' (mul_le_mul_of_nonneg_left hSD' (by positivity)))
    (mul_le_mul_of_nonneg_left hSC hε.le)

end KineticTheory.Boltzmann.AMUXY.JFA
