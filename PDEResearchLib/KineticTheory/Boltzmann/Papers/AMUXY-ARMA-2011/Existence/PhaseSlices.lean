import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.OrdinarySliceEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.EnergySpace

/-! # Uniform velocity slices of perturbative phase Sobolev fields -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal NNReal

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA

local notation "V" => Vel 3
local notation "orders" => derivativeOrders 2 0

theorem measurable_phaseComponentRepresentative {I : PhaseDerivativeSet 3 3}
    {weight : PhaseWeight 3 3} (u : PhaseSobolevSpace I weight) (a : PhaseMultiIndex 3 3) :
    Measurable (phaseComponentRepresentative weight u.components a) := by
  classical
  unfold phaseComponentRepresentative
  split_ifs
  · have hc : Continuous (weight a : V → ℝ) := by
      simpa only [TopologicalSpace.Opens.coe_top, continuousOn_univ] using (weight a).continuousOn
    exact ((hc.inv₀ fun v => ((weight a).pos v (by simp)).ne').measurable.comp
      measurable_snd).mul (Lp.stronglyMeasurable _).measurable
  · exact measurable_zero

/-- Two additional spatial derivatives bound the velocity L² norm of a phase component.
The velocity multiplier is bounded by the weights of the spatial derivative family. -/
theorem exists_velocitySlice_eLpNorm_le_phaseComponent :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3},
      ∀ b : PhaseMultiIndex 3 3, (∀ a ∈ (derivativeOrders 2 0).indices, b + a ∈ I.indices) →
      ∀ {w : V → ℝ}, ContDiff ℝ ∞ w →
      (∀ a ∈ (derivativeOrders 2 0).indices, ∀ v, ‖w v‖ ≤ weight (b + a) v) →
      ∀ u : PhaseSobolevSpace I weight, ∀ᵐ x : V,
        eLpNorm (fun v => w v * phaseComponentRepresentative weight u.components b (x, v))
          2 volume ≤ ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨A, hA, hSlice⟩ := exists_velocityL2_slice_le_spatialPartials
  let B := A * (Fintype.card (PhaseDerivativeIndex orders) : ℝ≥0∞)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top hA (by finiteness)
  let C := Real.sqrt B.toReal
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro I weight b hI w hw hW u
  let D₀ := phaseComponentRepresentative weight u.components
  let D (a : PhaseMultiIndex 3 3) (z : Phase) := w z.2 * D₀ (b + a) z
  have hD₀ := (mem_phaseSobolevGraph_iff weight u.components).mp u.ofGraph.property
  have hD : HasPhaseWeakDerivatives orders D := by
    intro a i ha
    have hi : ∃ j, i = Sum.inl j := by
      cases i with
      | inl j => exact ⟨j, rfl⟩
      | inr j =>
        let d : PhaseMultiIndex 3 3 := a + Pi.single (.inr j) 1
        have hj : 1 ≤ d (.inr j) := by simp [d]
        have hk := Finset.single_le_sum (f := fun l : Fin 3 => d (.inr l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        exact (Nat.not_succ_le_zero 0 ((hj.trans hk).trans ha.2)).elim
    obtain ⟨j, rfl⟩ := hi
    have h := (hD₀ (b + a) (.inl j) (by rw [add_assoc]; exact hI _ ha)).contDiff_smul
      (hw.comp contDiff_snd)
    have hz (z : Phase) :
        fderiv ℝ (w ∘ (Prod.snd : Phase → V)) z (phaseDirection (.inl j)) = 0 := by
      let π : Phase →L[ℝ] V := ContinuousLinearMap.snd ℝ V V
      change fderiv ℝ (w ∘ π) z (phaseDirection (.inl j)) = 0
      rw [fderiv_comp z (hw.differentiable (by simp) _) (π.differentiableAt), π.fderiv,
        ContinuousLinearMap.comp_apply]
      exact map_zero _
    simpa only [D, D₀, add_assoc, hz, zero_smul, zero_mul, smul_eq_mul, add_zero,
      Function.comp_apply] using h
  have hDm (a : PhaseMultiIndex 3 3) : Measurable (D a) := by
    exact (hw.continuous.measurable.comp measurable_snd).mul
      (measurable_phaseComponentRepresentative u (b + a))
  have hpoint (a : PhaseDerivativeIndex orders) (z : Phase) :
      ‖D a.val z‖ ≤ ‖u.components ⟨b + a.val, hI a.val a.property⟩ z‖ := by
    rw [← phaseWeight_mul_componentRepresentative weight u.components
      ⟨b + a.val, hI a.val a.property⟩]
    change ‖w z.2 * D₀ (b + a.val) z‖ ≤ ‖weight (b + a.val) z.2 * D₀ (b + a.val) z‖
    rw [norm_mul, norm_mul, Real.norm_of_nonneg ((weight (b + a.val)).pos z.2 (by simp)).le]
    exact mul_le_mul_of_nonneg_right (hW a.val a.property z.2) (norm_nonneg _)
  have hLp (a : PhaseDerivativeIndex orders) : MemLp (D a.val) 2 volume :=
    (Lp.memLp (u.components ⟨b + a.val, hI a.val a.property⟩)).of_le (hDm _).aestronglyMeasurable
      (ae_of_all _ (hpoint a))
  have hN (a : PhaseDerivativeIndex orders) :
      eLpNorm (D a.val) 2 volume ≤ ENNReal.ofReal ‖u‖ := by
    refine (eLpNorm_mono (hpoint a)).trans ?_
    rw [← Lp.enorm_def]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.components _)
  filter_upwards [hSlice hD hDm hLp] with x hx
  have hS : (∑ a : PhaseDerivativeIndex orders, eLpNorm (D a.val) 2 volume ^ 2) ≤
      (Fintype.card (PhaseDerivativeIndex orders) : ℝ≥0∞) * (ENNReal.ofReal ‖u‖) ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => pow_le_pow_left' (hN a) 2)
  have hEn : (eLpNorm (fun v => D 0 (x, v)) 2 volume) ^ 2 ≤
      B * (ENNReal.ofReal ‖u‖) ^ 2 := by
    have he := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure V))
      (f := fun v => D 0 (x, v)) (by norm_num : (2 : ℝ≥0) ≠ 0)
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at he
    rw [he]
    exact hx.trans ((mul_le_mul_right hS A).trans_eq (mul_assoc _ _ _).symm)
  have hC : ENNReal.ofReal C ^ 2 = B := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hB]
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).mp
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow, hC]
  simpa only [D, add_zero] using hEn

/-- Two spatial derivatives bound the essential spatial supremum of the velocity L² norm. -/
theorem exists_velocitySlice_eLpNorm_le_phaseEnergy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3},
      (derivativeOrders 2 0).indices ⊆ I.indices →
      (∀ a ∈ (derivativeOrders 2 0).indices, ∀ v, 1 ≤ weight a v) →
      ∀ u : PhaseSobolevSpace I weight, ∀ᵐ x : V,
        eLpNorm (fun v => u.representative (x, v)) 2 volume ≤ ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨C, hC, hSlice⟩ := exists_velocitySlice_eLpNorm_le_phaseComponent
  refine ⟨C, hC, ?_⟩
  intro I weight hI hW u
  simpa only [zero_add, one_mul, PhaseSobolevSpace.representative] using
    hSlice 0 (fun a ha => by simpa only [zero_add] using hI ha)
      (w := fun _ => 1) contDiff_const (fun a ha v => by simpa using hW a ha v) u

/-- An energy bound on a time-dependent representative gives the small velocity pivot
bound used for perturbative coercivity. -/
theorem exists_ae_velocitySlice_eLpNorm_le_phaseEnergy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3},
      (derivativeOrders 2 0).indices ⊆ I.indices →
      (∀ a ∈ (derivativeOrders 2 0).indices, ∀ v, 1 ≤ weight a v) →
      ∀ {T R : ℝ} {u : ℝ → PhaseSobolevSpace I weight} {g : ℝ → Phase → ℝ},
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), (u t).representative =ᵐ[volume] g t) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u t‖ ≤ R) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        eLpNorm (fun v => g t (x, v)) 2 volume ≤ ENNReal.ofReal (C * R) := by
  obtain ⟨C, hC, hSlice⟩ := exists_velocitySlice_eLpNorm_le_phaseEnergy
  refine ⟨C, hC, ?_⟩
  intro I weight hI hW T R u g hRep hR
  filter_upwards [hRep, hR] with t ht hRt
  filter_upwards [Measure.ae_ae_of_ae_prod ht, hSlice hI hW (u t)] with x htx hx
  rw [← eLpNorm_congr_ae htx]
  exact hx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRt hC))

end KineticTheory.Boltzmann.AMUXY.ARMA
