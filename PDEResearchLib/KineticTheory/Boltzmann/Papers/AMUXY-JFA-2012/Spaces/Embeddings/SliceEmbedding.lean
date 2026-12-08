import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.SpatialSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.DerivativeProduct
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Transport.TransportDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.Translation


/-! # Spatial embedding of velocity slices, AMUXY JFA (2012), Lemma 4.2

The proof of Lemma 4.2 in [AMUXY12] bounds `sup_x |F(x, y)|²` for expressions
`F(x, y) = ∑_i c_i(y) f(x, v_i(y))`, finite linear combinations of velocity evaluations such as the
collision increments `f(x, v') - f(x, v)`, by `∑_{|α| ≤ 2} ‖∂^α_x F(·, y)‖²_{L²_x}` and then
integrates in
the parameter `y`. Since `∂_x` commutes with such combinations, this file applies the spatial
Sobolev embedding before integrating in `y`.

## Main definitions

* `spatialTupleIndex t`: the phase multi-index of an ordered tuple `t` of spatial directions.

## Main results

* `spatialTupleIndex_mem_orders`: tuples of length at most two are spatial indices of order two.
* `smoothPhaseDerivatives_hasWeakDerivatives`: classical derivatives form a weak derivative family.
* `exists_spatialSlice_sq_le`: for every `x`,
  `∫ |F g (x, y)|² dν(y) ≤ C ∑_{|t| ≤ 2} ‖F (∂_t g)‖²_{L²(dx dν)}`, where `F f (x, y)` is the
  combination `∑_i c_i(y) f(x, v_i(y))`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Multi-indices with three position coordinates and three velocity coordinates. -/
local notation "A" => PhaseMultiIndex 3 3

/-- A tuple of spatial derivatives, viewed as a phase multi-index. -/
def spatialTupleIndex {j : ℕ} (t : Fin j → Fin 3) : A :=
  Sum.elim (multiIndexOf t) (fun _ => 0)

/-- Prepending a direction adds the corresponding spatial unit index. -/
private theorem spatialTupleIndex_cons {j : ℕ} (i : Fin 3) (t : Fin j → Fin 3) :
    spatialTupleIndex (Fin.cons i t) = spatialTupleIndex t + Pi.single (Sum.inl i) 1 := by
  funext l
  rcases l with l | l
  · simp [spatialTupleIndex, multiIndexOf_cons, Pi.add_apply, Pi.single_apply]
  · simp [spatialTupleIndex, Pi.add_apply]

/-- The empty tuple gives the zero index. -/
private theorem spatialTupleIndex_zero (t : Fin 0 → Fin 3) : spatialTupleIndex t = 0 := by
  funext l
  rcases l with l | l
  · simp [spatialTupleIndex]
  · rfl

/-- The ordered tuples of length at most two index derivatives in the spatial energy. -/
theorem spatialTupleIndex_mem_orders {j : ℕ} (t : Fin j → Fin 3) (hj : j ≤ 2) :
    spatialTupleIndex t ∈ (derivativeOrders 2 0).indices := by
  change (∑ i, spatialTupleIndex t i) ≤ 2 ∧ velocityOrder (spatialTupleIndex t) ≤ 0
  simp [spatialTupleIndex, Fintype.sum_sum_type, sum_multiIndexOf, velocityOrder, hj]

/-- At fixed `v`, the spatial derivative of `x ↦ ∂^a g(x, v)` in direction `e_i` is
`∂^{a + e_{x_i}} g(x, v)`, as a weak line derivative. -/
private theorem spatial_sample_weakDerivative {g : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) (a : A) (i : Fin 3) (v : V) :
    HasWeakLineDeriv volume ⊤ (fun x => smoothPhaseDerivatives g a (x, v))
      (EuclideanSpace.single i 1)
      (fun x => smoothPhaseDerivatives g (a + Pi.single (Sum.inl i) 1) (x, v)) := by
  let G := smoothPhaseDerivatives g a
  let embedding : V →L[ℝ] Phase := ContinuousLinearMap.inl ℝ V V
  have hcurve : (fun x : V => (x, v)) = fun x => embedding x + (0, v) := by
    funext x
    simp [embedding]
  have hsm : ContDiff ℝ ∞ (fun x : V => G (x, v)) :=
    (contDiff_smoothPhaseDerivatives hg a).comp (contDiff_id.prodMk contDiff_const)
  have h := hasWeakLineDeriv_of_contDiffOn (μ := (volume : Measure V)) (Ω := (⊤ : Opens V))
    ((hsm.of_le (m := 1) (by simp)).contDiffOn) (EuclideanSpace.single i 1)
  refine h.congr_ae EventuallyEq.rfl (EventuallyEq.of_eq (funext fun x => ?_))
  change fderiv ℝ (fun x : V => G (x, v)) x (EuclideanSpace.single i 1) = _
  have he : fderiv ℝ (fun x : V => (x, v)) x = embedding := by
    rw [hcurve]
    exact ((embedding.hasFDerivAt).add_const _).fderiv
  have hsm' : Differentiable ℝ (fun x : V => (x, v)) :=
    (differentiable_id.prodMk (differentiable_const v))
  have hcomp := fderiv_comp x ((contDiff_smoothPhaseDerivatives hg a).differentiable
    (by simp) (x, v)) (hsm' x)
  change fderiv ℝ (fun x : V => G (x, v)) x = _ at hcomp
  rw [hcomp, he, ContinuousLinearMap.comp_apply]
  exact fderiv_smoothPhaseDerivatives hg a (.inl i) (x, v)

/-- The classical derivatives of a smooth field form a weak phase derivative family. -/
theorem smoothPhaseDerivatives_hasWeakDerivatives {I : PhaseDerivativeSet 3 3} {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    HasPhaseWeakDerivatives I (smoothPhaseDerivatives f) := by
  intro a i _
  have hC := contDiff_smoothPhaseDerivatives hf a
  have h := hasWeakLineDeriv_of_contDiffOn (μ := (volume : Measure Phase)) (Ω := ⊤)
    ((hC.of_le (m := 1) (by simp)).contDiffOn) (phaseDirection i)
  exact h.congr_ae EventuallyEq.rfl
    (EventuallyEq.of_eq (funext fun z => fderiv_smoothPhaseDerivatives hf a i z))

/-- Identify square integrability of the velocity-valued spatial derivatives. -/
private theorem spatialSlice_component_memLp :
    ∀ {Y : Type u_1} {ι : Type u_2} [Fintype ι] (v : Y → ι → V) (c : Y → ι → ℝ) {g :
      Phase → ℝ},
      ContDiff ℝ ∞ g →
        HasCompactSupport g →
          let F := fun f z => ∑ i, c z.2 i * f (z.1, v z.2 i);
          let G (j : ℕ) (t : Fin j → Fin 3) y x :=
            F (smoothPhaseDerivatives g (spatialTupleIndex t)) (x, y);
          ∀ (y : Y) (j : ℕ) (t : Fin j → Fin 3), MemLp (G j t y) 2 volume := by
  intro Y ι _ v c g hg
    hgc F G y j t
  have hcut (i : ι) :
      HasCompactSupport (fun x : V => smoothPhaseDerivatives g (spatialTupleIndex t)
        (x, v y i)) := by
    let g' := smoothPhaseDerivatives g (spatialTupleIndex t)
    have hgc' := hasCompactSupport_smoothPhaseDerivatives hgc (spatialTupleIndex t)
    refine HasCompactSupport.of_support_subset_isCompact (hgc'.isCompact.image continuous_fst)
      ?_
    exact fun x hx => ⟨(x, v y i), subset_tsupport g' hx, rfl⟩
  change MemLp (fun x : V => ∑ i, c y i *
    smoothPhaseDerivatives g (spatialTupleIndex t) (x, v y i)) 2 volume
  apply memLp_finsetSum
  intro i _
  have ht : Continuous (fun x : V =>
      smoothPhaseDerivatives g (spatialTupleIndex t) (x, v y i)) :=
    (contDiff_smoothPhaseDerivatives hg _).continuous.comp
      (continuous_id.prodMk continuous_const)
  exact (ht.memLp_of_hasCompactSupport (hcut i)).const_mul _

/-- A finite linear combination of velocity evaluations commutes with spatial derivatives.
The spatial embedding can therefore be applied before integrating a velocity parameter. -/
theorem exists_spatialSlice_sq_le {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {ι : Type*} [Fintype ι] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (v : Y → ι → V) (c : Y → ι → ℝ),
      (∀ i, Measurable (fun y => v y i)) → (∀ i, Measurable (fun y => c y i)) →
      ∀ {g : Phase → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g →
        let F (f : Phase → ℝ) (z : V × Y) := ∑ i, c z.2 i * f (z.1, v z.2 i)
        ∀ x, (∫⁻ y, ‖F g (x, y)‖ₑ ^ 2 ∂ν) ≤
          C * ∑ j : Fin 3, ∑ t : Fin j → Fin 3,
            eLpNorm (F (smoothPhaseDerivatives g (spatialTupleIndex t))) 2
              ((volume : Measure V).prod ν) ^ 2 := by
  classical
  obtain ⟨C, hC, hBound⟩ := exists_pointwise_sq_le_spatialPartials
  refine ⟨C, hC, ?_⟩
  intro v c hv hc g hg hgc F x
  let G (j : ℕ) (t : Fin j → Fin 3) (y : Y) (x : V) :=
    F (smoothPhaseDerivatives g (spatialTupleIndex t)) (x, y)
  have hCont (y : Y) (j : ℕ) (t : Fin j → Fin 3) : Continuous (G j t y) := by
    apply continuous_finsetSum
    intro i _
    let h := smoothPhaseDerivatives g (spatialTupleIndex t)
    have hh : Continuous h := (contDiff_smoothPhaseDerivatives hg _).continuous
    have hk : Continuous (fun x : V => h (x, v y i)) := hh.comp
      (continuous_id.prodMk continuous_const)
    change Continuous (fun x : V => c y i * h (x, v y i))
    exact continuous_const.mul hk
  have hLp (y : Y) (j : ℕ) (t : Fin j → Fin 3) : MemLp (G j t y) 2 volume := by
    exact @spatialSlice_component_memLp Y ι
      _ v c g hg hgc y j
      t
  have hWeak (y : Y) (j : ℕ) (i : Fin 3) (t : Fin j → Fin 3) :
      HasWeakLineDeriv volume ⊤ (G j t y) (EuclideanSpace.single i 1)
        (G (j + 1) (Fin.cons i t) y) := by
    apply hasWeakLineDeriv_finset_sum Finset.univ
    intro l _
    have h := (spatial_sample_weakDerivative hg (spatialTupleIndex t) i (v y l)).const_smul
      (c y l)
    change HasWeakLineDeriv volume ⊤
      (fun x => c y l * smoothPhaseDerivatives g (spatialTupleIndex t) (x, v y l))
      (EuclideanSpace.single i 1) _ at h
    rw [spatialTupleIndex_cons]
    exact h
  have hzero (y : Y) (t : Fin 0 → Fin 3) : G 0 t y = fun x => F g (x, y) := by
    simp only [G, spatialTupleIndex_zero, smoothPhaseDerivatives_zero]
  have hpt (y : Y) : ‖F g (x, y)‖ₑ ^ 2 ≤
      C * ∑ j : Fin 3, ∑ t : Fin j → Fin 3, eLpNorm (G j t y) 2 volume ^ 2 := by
    apply hBound (fun j t => G j t y) (fun z => F g (z, y)) ?_ (hzero y)
      (fun j _ => hWeak y j) (fun j _ => hLp y j) x
    simpa only [hzero] using hCont y 0 (fun i => Fin.elim0 i)
  have hjoint (j : ℕ) (t : Fin j → Fin 3) : Measurable (fun z : V × Y => G j t z.2 z.1) := by
    apply Finset.measurable_sum
    intro i _
    exact ((hc i).comp measurable_snd).mul
      ((contDiff_smoothPhaseDerivatives hg _).continuous.measurable.comp
        (measurable_fst.prodMk ((hv i).comp measurable_snd)))
  have hgInt (j : ℕ) (t : Fin j → Fin 3) :
      Measurable (fun y => eLpNorm (G j t y) 2 volume ^ 2) := by
    simp_rw [eLpNorm_two_sq]
    exact (((hjoint j t).comp measurable_swap).enorm.pow_const 2).lintegral_prod_right'
  refine (lintegral_mono hpt).trans_eq ?_
  let P (y : Y) := ∑ j : Fin 3, ∑ t : Fin j → Fin 3, eLpNorm (G j t y) 2 volume ^ 2
  have hm : Measurable P := Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun t _ => hgInt j t
  change (∫⁻ y, C * P y ∂ν) = _
  rw [lintegral_const_mul _ hm]
  unfold P
  congr 1
  rw [lintegral_finsetSum (Finset.univ : Finset (Fin 3))
    (f := fun (j : Fin 3) (y : Y) => ∑ t : Fin j → Fin 3, eLpNorm (G j t y) 2 volume ^ 2)
    (fun j _ => Finset.measurable_sum _ fun t _ => hgInt j t)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_finsetSum (Finset.univ : Finset (Fin j → Fin 3))
    (f := fun t (y : Y) => eLpNorm (G j t y) 2 volume ^ 2)
    (fun t _ => hgInt j t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [eLpNorm_two_sq]
  exact (lintegral_prod_symm _ ((hjoint j t).enorm.pow_const 2).aemeasurable).symm

end KineticTheory.Boltzmann.AMUXY.JFA
