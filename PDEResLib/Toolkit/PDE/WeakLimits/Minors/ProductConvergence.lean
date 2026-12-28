import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Products of several `Lˢ` functions

The product of `m ≤ s` functions of `Lˢ` is in `L^{s/m}`, and depends continuously on them. In
particular the determinant of an `s × s` matrix with entries in `Lˢ` is in `L¹`.

## Main results

* `PDEResLib.memLp_prod_and_eLpNorm_le`: `‖Πᵢ fᵢ‖_{s/m} ≤ Πᵢ ‖fᵢ‖_s`.
* `PDEResLib.memLp_det_and_eLpNorm_le`: the determinant of an `m × m` matrix with entries in `Lˢ`,
  `m ≤ s`, is in `L^{s/m}`, with norm at most `m! Kᵐ` if the entries have norm at most `K`.
* `PDEResLib.tendsto_eLpNorm_prod`: if `fₖᵢ → fᵢ` in `Lˢ` for all `i`, then `Πᵢ fₖᵢ → Πᵢ fᵢ` in
  `L^{s/m}`.
* `PDEResLib.tendsto_integral_mul_det`: **the determinant is continuous from `Lˢ` to `L¹`**, tested
  with a bounded function.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {α ι : Type*} [MeasurableSpace α] {ν : Measure α} {s : ℕ}

/-- The exponents `s`, `s/m` and `s/(m+1)` are a Hölder triple. -/
theorem holderTriple_div (hs : s ≠ 0) (m : ℕ) :
    ENNReal.HolderTriple (s : ℝ≥0∞) ((s : ℝ≥0∞) / m) ((s : ℝ≥0∞) / (m + 1 : ℕ)) := by
  have hs0 : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs
  have hst : (s : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top s
  refine ⟨?_⟩
  rw [ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top _)) (Or.inr hs0),
    ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top _)) (Or.inr hs0), ← one_div,
    ENNReal.div_add_div_same]
  push_cast
  rw [add_comm]

/-- **The product of `m` functions of `Lˢ` is in `L^{s/m}`**, with `‖Πᵢ fᵢ‖_{s/m} ≤ Πᵢ ‖fᵢ‖_s`. -/
theorem memLp_prod_and_eLpNorm_le (hs : s ≠ 0) (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, MemLp (f i) s ν) :
    MemLp (fun x ↦ ∏ i ∈ t, f i x) ((s : ℝ≥0∞) / t.card) ν ∧
      eLpNorm (fun x ↦ ∏ i ∈ t, f i x) ((s : ℝ≥0∞) / t.card) ν ≤ ∏ i ∈ t, eLpNorm (f i) s ν := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have hs0 : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, ENNReal.div_zero hs0]
    refine ⟨memLp_top_const 1, ?_⟩
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    exact (eLpNormEssSup_le_of_ae_nnNorm_bound (C := 1) (ae_of_all _ fun x ↦ by simp)).trans
      (by simp)
  | insert a t ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h3 := hf a (Finset.mem_insert_self a t)
    have hT := holderTriple_div hs t.card
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    have e : (fun x ↦ ∏ i ∈ insert a t, f i x) = f a • fun x ↦ ∏ i ∈ t, f i x := by
      funext x
      rw [Finset.prod_insert ha]
      rfl
    rw [e]
    exact ⟨h3.smul h1, (eLpNorm_smul_le_mul_eLpNorm h3.aestronglyMeasurable
      h1.aestronglyMeasurable).trans (mul_le_mul_right h2 _)⟩

/-- **Continuity of products**: if `fₖᵢ → fᵢ` in `Lˢ` for the `m ≤ s` indices `i ∈ t`, then
`Πᵢ fₖᵢ → Πᵢ fᵢ` in `L^{s/m}`. -/
theorem tendsto_eLpNorm_prod (hs : s ≠ 0) (t : Finset ι) (hts : t.card ≤ s) {f : ι → α → ℝ}
    {F : ℕ → ι → α → ℝ} (hf : ∀ i ∈ t, MemLp (f i) s ν) (hF : ∀ k, ∀ i ∈ t, MemLp (F k i) s ν)
    (h : ∀ i ∈ t, Tendsto (fun k ↦ eLpNorm (fun x ↦ F k i x - f i x) s ν) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ (∏ i ∈ t, F k i x) - ∏ i ∈ t, f i x)
      ((s : ℝ≥0∞) / t.card) ν) atTop (𝓝 0) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hts' : t.card + 1 ≤ s := by rwa [Finset.card_insert_of_notMem ha] at hts
    have hft : ∀ i ∈ t, MemLp (f i) s ν := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hFt : ∀ k, ∀ i ∈ t, MemLp (F k i) s ν := fun k i hi ↦
      hF k i (Finset.mem_insert_of_mem hi)
    have h1 := ih ((Nat.le_succ _).trans hts') hft hFt
      fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have h2 := h a (Finset.mem_insert_self a t)
    have hfa := hf a (Finset.mem_insert_self a t)
    have hFa (k) := hF k a (Finset.mem_insert_self a t)
    have hP := (memLp_prod_and_eLpNorm_le hs t hft).1
    have hPk (k) := (memLp_prod_and_eLpNorm_le hs t (hFt k)).1
    have hT := holderTriple_div hs t.card
    rw [Finset.card_insert_of_notMem ha]
    set r := (s : ℝ≥0∞) / (t.card + 1 : ℕ) with hr
    have hr1 : 1 ≤ r := by
      rw [hr, ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _)),
        one_mul]
      exact_mod_cast hts'
    set P := fun x ↦ ∏ i ∈ t, f i x with hPdef
    set Q := fun k x ↦ ∏ i ∈ t, F k i x with hQdef
    have e (k : ℕ) : (fun x ↦ (∏ i ∈ insert a t, F k i x) - ∏ i ∈ insert a t, f i x) =
        (f a • fun x ↦ Q k x - P x) + ((fun x ↦ F k a x - f a x) • fun x ↦ Q k x - P x) +
          (fun x ↦ F k a x - f a x) • P := by
      funext x
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      change _ = f a x * ((∏ i ∈ t, F k i x) - ∏ i ∈ t, f i x) +
        (F k a x - f a x) * ((∏ i ∈ t, F k i x) - ∏ i ∈ t, f i x) +
          (F k a x - f a x) * ∏ i ∈ t, f i x
      ring
    have hd (k) : AEStronglyMeasurable (fun x ↦ Q k x - P x) ν :=
      (hPk k).aestronglyMeasurable.sub hP.aestronglyMeasurable
    have hda (k) : AEStronglyMeasurable (fun x ↦ F k a x - f a x) ν :=
      (hFa k).aestronglyMeasurable.sub hfa.aestronglyMeasurable
    have hb (k : ℕ) : eLpNorm (fun x ↦ (∏ i ∈ insert a t, F k i x) - ∏ i ∈ insert a t, f i x) r ν ≤
        eLpNorm (f a) s ν * eLpNorm (fun x ↦ Q k x - P x) (s / t.card) ν +
          eLpNorm (fun x ↦ F k a x - f a x) s ν * eLpNorm (fun x ↦ Q k x - P x) (s / t.card) ν +
            eLpNorm (fun x ↦ F k a x - f a x) s ν * eLpNorm P (s / t.card) ν := by
      rw [e k]
      refine (eLpNorm_add_le hr1).trans (add_le_add ((eLpNorm_add_le hr1).trans
        (add_le_add ?_ ?_)) ?_)
      · exact eLpNorm_smul_le_mul_eLpNorm hfa.aestronglyMeasurable (hd k)
      · exact eLpNorm_smul_le_mul_eLpNorm (hda k) (hd k)
      · exact eLpNorm_smul_le_mul_eLpNorm (hda k) hP.aestronglyMeasurable
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hb
    have h3 := ENNReal.Tendsto.const_mul (a := eLpNorm (f a) s ν) h1
      (Or.inr hfa.eLpNorm_lt_top.ne)
    have h4 := ENNReal.Tendsto.mul h2 (Or.inr ENNReal.zero_ne_top) h1 (Or.inr ENNReal.zero_ne_top)
    have h5 := ENNReal.Tendsto.mul_const (b := eLpNorm P (s / t.card) ν) h2
      (Or.inr hP.eLpNorm_lt_top.ne)
    simpa using (h3.add h4).add h5

/-- The determinant of an `m × m` matrix with entries in `Lˢ`, `m ≤ s`, is in `L^{s/m}`, with norm
at most `m! Kᵐ` if the entries have norm at most `K`. -/
theorem memLp_det_and_eLpNorm_le (hs : s ≠ 0) {m : ℕ} (hms : m ≤ s) {A : Fin m → Fin m → α → ℝ}
    (hA : ∀ i j, MemLp (A i j) s ν) {K : ℝ≥0∞} (hK : ∀ i j, eLpNorm (A i j) s ν ≤ K) :
    MemLp (fun x ↦ Matrix.det (Matrix.of fun i j ↦ A i j x)) ((s : ℝ≥0∞) / m) ν ∧
      eLpNorm (fun x ↦ Matrix.det (Matrix.of fun i j ↦ A i j x)) ((s : ℝ≥0∞) / m) ν ≤
        m.factorial * K ^ m := by
  have hr1 : 1 ≤ (s : ℝ≥0∞) / m := by
    rw [ENNReal.le_div_iff_mul_le (Or.inr (by exact_mod_cast hs))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast hms
  have h1 (σ : Equiv.Perm (Fin m)) := memLp_prod_and_eLpNorm_le hs Finset.univ
    (f := fun i ↦ A (σ i) i) fun i _ ↦ hA _ _
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have e : (fun x ↦ Matrix.det (Matrix.of fun i j ↦ A i j x)) =
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) • fun x ↦ ∏ i, A (σ i) i x := by
    funext x
    simp only [Matrix.det_apply', Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h3 (σ : Equiv.Perm (Fin m)) : ‖(Equiv.Perm.sign σ : ℝ)‖ₑ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [e]
  refine ⟨memLp_finsetSum' _ fun σ _ ↦ (h1 σ).1.const_smul _, ?_⟩
  refine (eLpNorm_sum_le hr1).trans ?_
  calc ∑ σ : Equiv.Perm (Fin m),
        eLpNorm ((Equiv.Perm.sign σ : ℝ) • fun x ↦ ∏ i, A (σ i) i x) ((s : ℝ≥0∞) / m) ν
      ≤ ∑ _σ : Equiv.Perm (Fin m), K ^ m := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [eLpNorm_const_smul, h3, one_mul]
        refine (h1 σ).2.trans ((Finset.prod_le_prod fun i _ ↦ hK _ _).trans ?_)
        simp
    _ = m.factorial * K ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **The determinant is continuous from `Lˢ` to `L¹`**: if the entries of the `s × s` matrices `Aₖ`
converge in `Lˢ` to those of `A`, then `∫ φ det Aₖ → ∫ φ det A` for bounded measurable `φ`. -/
theorem tendsto_integral_mul_det (hs : s ≠ 0) {A : Fin s → Fin s → α → ℝ}
    {B : ℕ → Fin s → Fin s → α → ℝ} (hA : ∀ i j, MemLp (A i j) s ν)
    (hB : ∀ k i j, MemLp (B k i j) s ν)
    (h : ∀ i j, Tendsto (fun k ↦ eLpNorm (fun x ↦ B k i j x - A i j x) s ν) atTop (𝓝 0))
    {φ : α → ℝ} (hφ : AEStronglyMeasurable φ ν) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    Tendsto (fun k ↦ ∫ x, φ x * Matrix.det (Matrix.of fun i j ↦ B k i j x) ∂ν) atTop
      (𝓝 (∫ x, φ x * Matrix.det (Matrix.of fun i j ↦ A i j x) ∂ν)) := by
  have hone : (s : ℝ≥0∞) / (Finset.univ : Finset (Fin s)).card = 1 := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_self (by exact_mod_cast hs) (ENNReal.natCast_ne_top s)
  have hint {D : Fin s → Fin s → α → ℝ} (hD : ∀ i j, MemLp (D i j) s ν) (σ : Equiv.Perm (Fin s)) :
      Integrable (fun x ↦ ∏ i, D (σ i) i x) ν := by
    have h1 := (memLp_prod_and_eLpNorm_le hs Finset.univ (f := fun i ↦ D (σ i) i)
      fun i _ ↦ hD _ _).1
    rw [hone] at h1
    exact memLp_one_iff_integrable.1 h1
  have hint' {D : Fin s → Fin s → α → ℝ} (hD : ∀ i j, MemLp (D i j) s ν)
      (σ : Equiv.Perm (Fin s)) :
      Integrable (fun x ↦ φ x * ((Equiv.Perm.sign σ : ℝ) * ∏ i, D (σ i) i x)) ν :=
    ((hint hD σ).const_mul _).bdd_mul hφ (ae_of_all _ hC)
  have e {D : Fin s → Fin s → α → ℝ} (hD : ∀ i j, MemLp (D i j) s ν) :
      ∫ x, φ x * Matrix.det (Matrix.of fun i j ↦ D i j x) ∂ν =
        ∑ σ : Equiv.Perm (Fin s), ∫ x, φ x * ((Equiv.Perm.sign σ : ℝ) * ∏ i, D (σ i) i x) ∂ν := by
    rw [← integral_finsetSum _ fun σ _ ↦ hint' hD σ]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
  rw [e hA]
  simp only [fun k ↦ e (hB k)]
  refine tendsto_finsetSum _ fun σ _ ↦ ?_
  have h1 := tendsto_eLpNorm_prod hs Finset.univ (by simp) (f := fun i ↦ A (σ i) i)
    (F := fun k i ↦ B k (σ i) i) (fun i _ ↦ hA _ _) (fun k i _ ↦ hB k _ _) fun i _ ↦ h _ _
  rw [hone] at h1
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun k ↦ hint' (hB k) σ) ?_
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h1 (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun k ↦ ?_
  have hm : AEStronglyMeasurable (fun x ↦ φ x * ((Equiv.Perm.sign σ : ℝ) * ∏ i, B k (σ i) i x) -
      φ x * ((Equiv.Perm.sign σ : ℝ) * ∏ i, A (σ i) i x)) ν :=
    ((hint' (hB k) σ).sub (hint' hA σ)).aestronglyMeasurable
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (ae_of_all _ fun x ↦ ?_) 1
  rw [← mul_sub, ← mul_sub, norm_mul, norm_mul]
  have h3 : ‖(Equiv.Perm.sign σ : ℝ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h3, one_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

end PDEResLib
