import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Prod
import PDEResLib.Toolkit.OptimalTransport.Basic

/-!
# `c`-cyclical monotonicity of optimal couplings

A set `Γ ⊆ X × Y` is **`c`-cyclically monotone** (`OptimalTransport.IsCCyclicallyMonotone c Γ`) if
for every cycle of points `(x_0, y_0), …, (x_n, y_n) ∈ Γ`

  `∑ᵢ c(xᵢ, yᵢ) ≤ ∑ᵢ c(xᵢ₊₁, yᵢ)`   (indices mod `n + 1`),

i.e. no cyclic permutation of the targets lowers the total cost. The main result is

* `isCCyclicallyMonotone_support` — for a continuous cost `c : X × Y → ℝ≥0` and an optimal
  coupling `π` of probability measures with finite cost, the **support of `π` is `c`-cyclically
  monotone** (Villani, *Optimal Transport: Old and New*, Theorem 5.10(ii); Gangbo–McCann).

## Proof

If a cycle of support points strictly improved the cost, continuity of `c` gives open boxes
`Rᵢ = Uᵢ × Vᵢ` around `(xᵢ, yᵢ)` with `π(Rᵢ) > 0` on which the improvement persists:
`c ≥ aᵢ` on `Rᵢ`, `c ≤ bᵢ` on `Uᵢ₊₁ × Vᵢ`, and `∑ bᵢ < ∑ aᵢ`. With the normalised restrictions
`Pᵢ = π|_{Rᵢ}/π(Rᵢ)`, their marginals `μ̂ᵢ, ν̂ᵢ`, and a small `s > 0`, the measure

  `π' = π − s ∑ᵢ Pᵢ + s ∑ᵢ μ̂ᵢ₊₁ ⊗ ν̂ᵢ`

is again a coupling with the same marginals (the cyclic shift `i ↦ i + 1` permutes the first
marginals), and its cost is smaller by at least `s (∑ aᵢ − ∑ bᵢ) > 0`
(`exists_cheaper_coupling`). This contradicts optimality.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace OptimalTransport

/-- `Γ` is **`c`-cyclically monotone**: `∑ c(xᵢ, yᵢ) ≤ ∑ c(xᵢ₊₁, yᵢ)` around every cycle of
points of `Γ` (indices in `Fin (n + 1)`, so `i + 1` wraps around). -/
def IsCCyclicallyMonotone {X Y : Type*} (c : X × Y → ℝ) (Γ : Set (X × Y)) : Prop :=
  ∀ (n : ℕ) (z : Fin (n + 1) → X × Y), (∀ i, z i ∈ Γ) →
    ∑ i, c (z i) ≤ ∑ i, c ((z (i + 1)).1, (z i).2)

theorem IsCCyclicallyMonotone.mono {X Y : Type*} {c : X × Y → ℝ} {Γ Γ' : Set (X × Y)}
    (h : IsCCyclicallyMonotone c Γ) (hΓ : Γ' ⊆ Γ) : IsCCyclicallyMonotone c Γ' :=
  fun n z hz => h n z fun i => hΓ (hz i)

/-! ### The perturbation lemma -/

section Perturbation

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Perturbation lemma.** Let `π` be a probability measure on `X × Y` with finite cost, and let
`Rᵢ = Uᵢ × Vᵢ` (`i ∈ Fin (n + 1)`) be measurable boxes of positive measure with `C ≥ aᵢ` on `Rᵢ`
and `C ≤ bᵢ` on `Uᵢ₊₁ × Vᵢ`, where `∑ bᵢ < ∑ aᵢ`. Then there is a measure with the same
marginals as `π` and strictly smaller cost. -/
theorem exists_cheaper_coupling {C : X × Y → ℝ≥0∞} {π : Measure (X × Y)} [IsProbabilityMeasure π]
    (hfin : transportCost C π ≠ ∞) {n : ℕ} {U : Fin (n + 1) → Set X} {V : Fin (n + 1) → Set Y}
    (hU : ∀ i, MeasurableSet (U i)) (hV : ∀ i, MeasurableSet (V i))
    (hpos : ∀ i, π (U i ×ˢ V i) ≠ 0) {a b : Fin (n + 1) → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hb0 : ∀ i, 0 ≤ b i) (ha : ∀ i, ∀ w ∈ U i ×ˢ V i, ENNReal.ofReal (a i) ≤ C w)
    (hb : ∀ i, ∀ w ∈ U (i + 1) ×ˢ V i, C w ≤ ENNReal.ofReal (b i))
    (hab : ∑ i, b i < ∑ i, a i) :
    ∃ π' : Measure (X × Y), π'.map Prod.fst = π.map Prod.fst ∧
      π'.map Prod.snd = π.map Prod.snd ∧ transportCost C π' < transportCost C π := by
  set R : Fin (n + 1) → Set (X × Y) := fun i => U i ×ˢ V i with hR
  have hRm : ∀ i, MeasurableSet (R i) := fun i => (hU i).prod (hV i)
  set m : Fin (n + 1) → ℝ≥0∞ := fun i => π (R i) with hm
  have hm0 : ∀ i, m i ≠ 0 := hpos
  have hmT : ∀ i, m i ≠ ∞ := fun i => measure_ne_top π _
  -- the normalised restrictions and their marginals
  set P : Fin (n + 1) → Measure (X × Y) := fun i => (m i)⁻¹ • π.restrict (R i) with hP
  have hPapp : ∀ i t, MeasurableSet t → P i t = (m i)⁻¹ * π (t ∩ R i) := fun i t ht => by
    simp only [hP, Measure.smul_apply, Measure.restrict_apply ht, smul_eq_mul]
  have hPprob : ∀ i, IsProbabilityMeasure (P i) := fun i => ⟨by
    rw [hPapp i univ MeasurableSet.univ, univ_inter]
    exact ENNReal.inv_mul_cancel (hm0 i) (hmT i)⟩
  have hPnull : ∀ i t, MeasurableSet t → Disjoint t (R i) → P i t = 0 := fun i t ht hd => by
    rw [hPapp i t ht, hd.inter_eq, measure_empty, mul_zero]
  set μh : Fin (n + 1) → Measure X := fun i => (P i).map Prod.fst with hμhdef
  set νh : Fin (n + 1) → Measure Y := fun i => (P i).map Prod.snd with hνhdef
  have hμh : ∀ i, IsProbabilityMeasure (μh i) := fun i => by
    haveI := hPprob i; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hνh : ∀ i, IsProbabilityMeasure (νh i) := fun i => by
    haveI := hPprob i; exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hμnull : ∀ i, μh i (U i)ᶜ = 0 := fun i => by
    rw [hμhdef, Measure.map_apply measurable_fst (hU i).compl]
    refine hPnull i _ (measurable_fst (hU i).compl) ?_
    rw [Set.disjoint_left]
    rintro w hw ⟨hw1, -⟩
    exact hw hw1
  have hνnull : ∀ i, νh i (V i)ᶜ = 0 := fun i => by
    rw [hνhdef, Measure.map_apply measurable_snd (hV i).compl]
    refine hPnull i _ (measurable_snd (hV i).compl) ?_
    rw [Set.disjoint_left]
    rintro w hw ⟨-, hw2⟩
    exact hw hw2
  -- the scale `s`
  set S : ℝ≥0∞ := ∑ i, (m i)⁻¹ with hSdef
  have hS0 : S ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (ENNReal.inv_pos.mpr (hmT 0)) ?_)
    exact Finset.single_le_sum (f := fun i => (m i)⁻¹) (fun _ _ => bot_le)
      (Finset.mem_univ 0)
  have hST : S ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ => ENNReal.inv_ne_top.mpr (hm0 i)
  set s : ℝ≥0∞ := S⁻¹ with hsdef
  have hs0 : s ≠ 0 := ENNReal.inv_ne_zero.mpr hST
  have hsT : s ≠ ∞ := ENNReal.inv_ne_top.mpr hS0
  -- the removed and the added mass
  set A : Measure (X × Y) := s • ∑ i, P i with hAdef
  set Q : Fin (n + 1) → Measure (X × Y) := fun i => (μh (i + 1)).prod (νh i) with hQ
  set B : Measure (X × Y) := s • ∑ i, Q i with hBdef
  have hAapp : ∀ t, A t = s * ∑ i, P i t := fun t => by
    simp only [hAdef, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  have hBapp : ∀ t, B t = s * ∑ i, Q i t := fun t => by
    simp only [hBdef, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  have hAle : A ≤ π := by
    refine Measure.le_iff.mpr fun t ht => ?_
    rw [hAapp t]
    calc s * ∑ i, P i t ≤ s * ∑ i, (m i)⁻¹ * π t := by
          gcongr with i
          rw [hPapp i t ht]
          exact mul_le_mul_right (measure_mono inter_subset_left) _
      _ = π t := by
          rw [← Finset.sum_mul, ← mul_assoc, hsdef, ← hSdef, ENNReal.inv_mul_cancel hS0 hST,
            one_mul]
  haveI : IsFiniteMeasure A := isFiniteMeasure_of_le π hAle
  have hsub : π - A + A = π := Measure.sub_add_cancel_of_le hAle
  refine ⟨π - A + B, ?_, ?_, ?_⟩
  -- the marginals
  · have hAB : ∀ t, MeasurableSet t → A (Prod.fst ⁻¹' t) = B (Prod.fst ⁻¹' t) := fun t ht => by
      rw [hAapp, hBapp]
      congr 1
      have h1 : ∀ i, P i (Prod.fst ⁻¹' t) = μh i t := fun i => by
        rw [hμhdef, Measure.map_apply measurable_fst ht]
      have h2 : ∀ i, Q i (Prod.fst ⁻¹' t) = μh (i + 1) t := fun i => by
        haveI := hμh (i + 1); haveI := hνh i
        rw [hQ, ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
      simp_rw [h1, h2]
      exact (Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => rfl).symm
    ext t ht
    rw [Measure.map_apply measurable_fst ht, Measure.map_apply measurable_fst ht,
      Measure.add_apply]
    conv_rhs => rw [← hsub, Measure.add_apply]
    rw [hAB t ht]
  · have hAB : ∀ t, MeasurableSet t → A (Prod.snd ⁻¹' t) = B (Prod.snd ⁻¹' t) := fun t ht => by
      rw [hAapp, hBapp]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      haveI := hμh (i + 1); haveI := hνh i
      rw [hQ, ← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul, hνhdef,
        Measure.map_apply measurable_snd ht, Set.univ_prod]
    ext t ht
    rw [Measure.map_apply measurable_snd ht, Measure.map_apply measurable_snd ht,
      Measure.add_apply]
    conv_rhs => rw [← hsub, Measure.add_apply]
    rw [hAB t ht]
  -- the cost
  · have hsplit : transportCost C π = transportCost C (π - A) + ∫⁻ w, C w ∂A := by
      conv_lhs => rw [transportCost, ← hsub]
      rw [lintegral_add_measure]
      rfl
    have hsplit' : transportCost C (π - A + B) = transportCost C (π - A) + ∫⁻ w, C w ∂B := by
      rw [transportCost, lintegral_add_measure]
      rfl
    have hK : transportCost C (π - A) ≠ ∞ :=
      ne_top_of_le_ne_top hfin (by rw [hsplit]; exact le_self_add)
    -- lower bound for the removed mass
    have hAcost : s * ∑ i, ENNReal.ofReal (a i) ≤ ∫⁻ w, C w ∂A := by
      rw [hAdef, lintegral_smul_measure, lintegral_finsetSum_measure]
      refine mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _
      rw [hP, lintegral_smul_measure]
      have h1 : ENNReal.ofReal (a i) * m i ≤ ∫⁻ w, C w ∂(π.restrict (R i)) := by
        calc ENNReal.ofReal (a i) * m i = ∫⁻ _w, ENNReal.ofReal (a i) ∂(π.restrict (R i)) := by
              rw [lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ∫⁻ w, C w ∂(π.restrict (R i)) :=
              lintegral_mono_ae ((ae_restrict_mem (hRm i)).mono fun w hw => ha i w hw)
      calc ENNReal.ofReal (a i) = (m i)⁻¹ * (ENNReal.ofReal (a i) * m i) := by
            rw [mul_comm (ENNReal.ofReal (a i)), ← mul_assoc,
              ENNReal.inv_mul_cancel (hm0 i) (hmT i), one_mul]
        _ ≤ (m i)⁻¹ * ∫⁻ w, C w ∂(π.restrict (R i)) := mul_le_mul_right h1 _
    -- upper bound for the added mass
    have hBcost : ∫⁻ w, C w ∂B ≤ s * ∑ i, ENNReal.ofReal (b i) := by
      rw [hBdef, lintegral_smul_measure, lintegral_finsetSum_measure]
      refine mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _
      haveI := hμh (i + 1); haveI := hνh i
      have hnull : Q i (U (i + 1) ×ˢ V i)ᶜ = 0 := by
        rw [Set.compl_prod_eq_union]
        refine measure_union_null ?_ ?_
        · rw [hQ, Measure.prod_prod, hμnull, zero_mul]
        · rw [hQ, Measure.prod_prod, hνnull, mul_zero]
      have hae : ∀ᵐ w ∂(Q i), w ∈ U (i + 1) ×ˢ V i := ae_iff.mpr hnull
      calc ∫⁻ w, C w ∂(Q i) ≤ ∫⁻ _w, ENNReal.ofReal (b i) ∂(Q i) :=
            lintegral_mono_ae (hae.mono fun w hw => hb i w hw)
        _ = ENNReal.ofReal (b i) := by
            rw [lintegral_const, hQ, measure_univ, mul_one]
    -- comparison
    have hsum : s * ∑ i, ENNReal.ofReal (b i) < s * ∑ i, ENNReal.ofReal (a i) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hb0 i,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ => ha0 i, mul_comm s, mul_comm s]
      refine ENNReal.mul_lt_mul_left hs0 hsT ?_
      exact (ENNReal.ofReal_lt_ofReal_iff
        ((Finset.sum_nonneg fun i _ => hb0 i).trans_lt hab)).mpr hab
    rw [hsplit', hsplit]
    exact ENNReal.add_lt_add_left hK (hBcost.trans_lt (hsum.trans_le hAcost))

/-! ### Weak Kantorovich duality -/

theorem ofReal_max_zero (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- **Weak Kantorovich duality**: if `φ(x) + ψ(y) ≤ c(x, y)`, then
`∫ φ dμ + ∫ ψ dν ≤ inf_π ∫ c dπ`. -/
theorem ofReal_integral_add_le_optimalCost {c : X × Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y}
    {φ : X → ℝ} {ψ : Y → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    (h : ∀ x y, ENNReal.ofReal (φ x + ψ y) ≤ c (x, y)) :
    ENNReal.ofReal (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) ≤ optimalCost c μ ν := by
  refine le_optimalCost fun π hπ => ?_
  rw [← hπ.map_fst] at hφ ⊢
  rw [← hπ.map_snd] at hψ ⊢
  have hφ' : Integrable (fun z : X × Y => φ z.1) π := hφ.comp_measurable measurable_fst
  have hψ' : Integrable (fun z : X × Y => ψ z.2) π := hψ.comp_measurable measurable_snd
  set f : X × Y → ℝ := fun z => φ z.1 + ψ z.2 with hf
  have hfi : Integrable f π := hφ'.add hψ'
  rw [integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable, ← integral_add hφ' hψ']
  calc ENNReal.ofReal (∫ z, f z ∂π) ≤ ENNReal.ofReal (∫ z, max (f z) 0 ∂π) :=
        ENNReal.ofReal_le_ofReal (integral_mono hfi hfi.pos_part fun z => le_max_left _ _)
    _ = ∫⁻ z, ENNReal.ofReal (max (f z) 0) ∂π :=
        ofReal_integral_eq_lintegral_ofReal hfi.pos_part (ae_of_all _ fun z => le_max_right _ _)
    _ ≤ transportCost c π :=
        lintegral_mono fun z => by rw [ofReal_max_zero]; exact h z.1 z.2

end Perturbation

/-! ### Optimal couplings have `c`-cyclically monotone support -/

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
  [MeasurableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]

/-- **The support of an optimal coupling is `c`-cyclically monotone**, for a continuous cost
`c : X × Y → ℝ≥0`, probability marginals, and finite optimal cost. -/
theorem isCCyclicallyMonotone_support {c : X × Y → ℝ≥0} (hc : Continuous c) {μ : Measure X}
    {ν : Measure Y} [IsProbabilityMeasure μ] {π : Measure (X × Y)}
    (hπ : IsOptimal (fun w => (c w : ℝ≥0∞)) μ ν π)
    (hfin : transportCost (fun w => (c w : ℝ≥0∞)) π ≠ ∞) :
    IsCCyclicallyMonotone (fun w => (c w : ℝ)) π.support := by
  haveI : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  intro n z hz
  by_contra hlt
  push Not at hlt
  set cc : Fin (n + 1) → ℝ := fun i => (c (z i) : ℝ) with hcc
  set cs : Fin (n + 1) → ℝ := fun i => (c ((z (i + 1)).1, (z i).2) : ℝ) with hcs
  set g : ℝ := ∑ i, cc i - ∑ i, cs i with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set δ : ℝ := g / (4 * (n + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hcr : Continuous fun w => (c w : ℝ) := NNReal.continuous_coe.comp hc
  -- boxes where `c > cc i − δ`
  have h1 : ∀ i, ∃ u v, IsOpen u ∧ IsOpen v ∧ (z i).1 ∈ u ∧ (z i).2 ∈ v ∧
      u ×ˢ v ⊆ {w | cc i - δ < (c w : ℝ)} := fun i =>
    isOpen_prod_iff.mp (isOpen_lt continuous_const hcr) _ _ (by
      show cc i - δ < (c ((z i).1, (z i).2) : ℝ)
      simp only [hcc, Prod.mk.eta]; linarith)
  -- boxes where `c < cs i + δ`
  have h2 : ∀ i, ∃ u v, IsOpen u ∧ IsOpen v ∧ (z (i + 1)).1 ∈ u ∧ (z i).2 ∈ v ∧
      u ×ˢ v ⊆ {w | (c w : ℝ) < cs i + δ} := fun i =>
    isOpen_prod_iff.mp (isOpen_lt hcr continuous_const) _ _ (by
      show (c ((z (i + 1)).1, (z i).2) : ℝ) < cs i + δ
      simp only [hcs]; linarith)
  choose U₁ V₁ hU₁ hV₁ hxU₁ hyV₁ hsub₁ using h1
  choose U₂ V₂ hU₂ hV₂ hxU₂ hyV₂ hsub₂ using h2
  set U : Fin (n + 1) → Set X := fun i => U₁ i ∩ U₂ (i - 1) with hUdef
  set V : Fin (n + 1) → Set Y := fun i => V₁ i ∩ V₂ i with hVdef
  have hxU : ∀ i, (z i).1 ∈ U i := fun i => ⟨hxU₁ i, by
    have := hxU₂ (i - 1); rwa [sub_add_cancel] at this⟩
  have hyV : ∀ i, (z i).2 ∈ V i := fun i => ⟨hyV₁ i, hyV₂ i⟩
  have hUo : ∀ i, IsOpen (U i) := fun i => (hU₁ i).inter (hU₂ _)
  have hVo : ∀ i, IsOpen (V i) := fun i => (hV₁ i).inter (hV₂ i)
  -- positivity of the boxes
  have hpos : ∀ i, π (U i ×ˢ V i) ≠ 0 := fun i => by
    have hmem := (Measure.mem_support_iff_forall (z i)).mp (hz i) (U i ×ˢ V i)
      (prod_mem_nhds ((hUo i).mem_nhds (hxU i)) ((hVo i).mem_nhds (hyV i)))
    exact hmem.ne'
  obtain ⟨π', hfst, hsnd, hlt'⟩ := exists_cheaper_coupling (C := fun w => (c w : ℝ≥0∞)) hfin
    (U := U) (V := V) (fun i => (hUo i).measurableSet) (fun i => (hVo i).measurableSet) hpos
    (a := fun i => max (cc i - δ) 0) (b := fun i => cs i + δ) (fun i => le_max_right _ _)
    (fun i => by positivity)
    (fun i w hw => by
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal (max_le ?_ (c w).2)
      exact (hsub₁ i ⟨hw.1.1, hw.2.1⟩).le)
    (fun i w hw => by
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw1 : w.1 ∈ U₂ i := by
        have := hw.1.2; rwa [add_sub_cancel_right] at this
      exact (hsub₂ i ⟨hw1, hw.2.2⟩).le)
    (by
      calc ∑ i, (cs i + δ) = ∑ i, cs i + (n + 1) * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; ring
        _ < ∑ i, (cc i - δ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            have hδg : (n + 1 : ℝ) * δ = g / 4 := by
              rw [hδ]; field_simp
            push_cast
            rw [hδg]; linarith
        _ ≤ ∑ i, max (cc i - δ) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _)
  have hcoup : IsCoupling μ ν π' :=
    ⟨hfst.trans hπ.isCoupling.map_fst, hsnd.trans hπ.isCoupling.map_snd⟩
  have := optimalCost_le (c := fun w => (c w : ℝ≥0∞)) hcoup
  rw [← hπ.cost_eq] at this
  exact absurd hlt' (not_lt.mpr this)

end OptimalTransport
