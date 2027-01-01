import PDEResLib.EllipticRegularity.Elliptic.Schauder.HessianTrace
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Operations
import PDEResLib.EllipticRegularity.Parabolic.Schauder.SpaceTime
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.ClassicalLineDeriv

/-!
# Functions of class `C^{2,1}` as weak solutions

A function `u` of class `C^{2,1}` near a closed cylinder is a weak solution on the cylinder of the
equation `∂ₜu − ∇·(A₀ ∇u) = f` with a constant matrix `A₀` and `f = ∂ₜu − tr(A₀ D²u)`. The matrix
need not be symmetric.

## Main results

* `IsC21On.contDiffOn_slice`: the time slices are of class `C²`.
* `IsC21On.isWeakSolution`: the weak formulation.
-/

open MeasureTheory TopologicalSpace Set Filter Metric Module
open scoped Topology Distributions

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

section Slices

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {u : ℝ × E → F} {U : Set (ℝ × E)}

/-- The time slices of a function of class `C^{2,1}` are of class `C²`. -/
theorem IsC21On.contDiffOn_slice (hu : IsC21On u U) (hU : IsOpen U) (t : ℝ) :
    ContDiffOn ℝ 2 (fun x ↦ u (t, x)) ((fun x ↦ (t, x)) ⁻¹' U) := by
  have hV : IsOpen ((fun x : E ↦ (t, x)) ⁻¹' U) := hU.preimage (by fun_prop)
  have hc : ContinuousOn (fun x : E ↦ (t, x)) ((fun x ↦ (t, x)) ⁻¹' U) := by fun_prop
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ fun x ↦ u (t, x)) ((fun x ↦ (t, x)) ⁻¹' U) :=
    (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hV).2
      ⟨fun x hx ↦ (hu.differentiableAt_spaceFDeriv (t, x) hx).differentiableWithinAt, by simp,
        contDiffOn_zero.2 (hu.continuousOn_spaceFDeriv_two.comp hc fun _ hx ↦ hx)⟩
  exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hV).2
    ⟨fun x hx ↦ (hu.differentiableAt_space (t, x) hx).differentiableWithinAt, by simp, h1⟩

/-- The time slices are of class `C²` at the points of the set. -/
theorem IsC21On.contDiffAt_slice (hu : IsC21On u U) (hU : IsOpen U) {z : ℝ × E} (hz : z ∈ U) :
    ContDiffAt ℝ 2 (fun x ↦ u (z.1, x)) z.2 :=
  (hu.contDiffOn_slice hU z.1).contDiffAt ((hU.preimage (by fun_prop)).mem_nhds hz)

/-- The second spatial differential is symmetric. -/
theorem IsC21On.spaceFDeriv_symm (hu : IsC21On u U) (hU : IsOpen U) {z : ℝ × E} (hz : z ∈ U)
    (a b : E) : spaceFDeriv (spaceFDeriv u) z a b = spaceFDeriv (spaceFDeriv u) z b a :=
  ((hu.contDiffAt_slice hU hz).isSymmSndFDerivAt (by simp)) a b

/-- The time derivative as a derivative along a line of the space-time. -/
theorem IsC21On.hasLineDerivAt_time (hu : IsC21On u U) {z : ℝ × E} (hz : z ∈ U) :
    HasLineDerivAt ℝ u (timeDeriv u z) z (1, 0) := by
  have h1 : HasDerivAt (fun s ↦ u (s, z.2)) (timeDeriv u z) (z.1 + 0) := by
    rw [add_zero]
    exact (hu.differentiableAt_time z hz).hasDerivAt
  have h2 := h1.comp_const_add z.1 0
  refine h2.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
  congr 1
  ext <;> simp

omit [NormedSpace ℝ E] in
/-- A spatial derivative as a derivative along a line of the space-time. -/
theorem hasLineDerivAt_space [NormedSpace ℝ E] {z : ℝ × E}
    (h : DifferentiableAt ℝ (fun x ↦ u (z.1, x)) z.2) (a : E) :
    HasLineDerivAt ℝ u (spaceFDeriv u z a) z (0, a) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ u (z.1, z.2 + t • a)) (spaceFDeriv u z a) 0 :=
    h.hasFDerivAt.hasLineDerivAt a
  refine h1.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  change u (z + t • (0, a)) = _
  congr 1
  ext <;> simp

end Slices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The flux `A ∇u` in an orthonormal basis, tested with a linear form of the space-time. -/
theorem apply_gradOf_eq_sum (A : E →L[ℝ] E) (l : ℝ × E →L[ℝ] ℝ) (p : E →L[ℝ] ℝ) :
    l (0, A (gradOf p)) = ∑ i, p (stdOrthonormalBasis ℝ E i) *
      l (0, A (stdOrthonormalBasis ℝ E i)) := by
  have h := apply_dualVector_eq_sum (l.comp ((ContinuousLinearMap.inr ℝ ℝ E).comp A)) p
  simpa [gradOf, dualVector_apply] using h

variable [MeasurableSpace E] [BorelSpace E] {u : ℝ × E → ℝ} {U : Set (ℝ × E)} {T₀ T₁ : ℝ}
  {Ω : Opens E}

/-- A function which is differentiable in space, and bounded and continuous together with its
spatial differential, belongs to `L²(H¹)` on bounded cylinders. -/
theorem memL2H1_of_bound {N N' : ℝ} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hu : ContinuousOn u (timeCylinder T₀ T₁ Ω))
    (hd : ∀ z ∈ timeCylinder T₀ T₁ Ω, DifferentiableAt ℝ (fun x ↦ u (z.1, x)) z.2)
    (hDu : ContinuousOn (spaceFDeriv u) (timeCylinder T₀ T₁ Ω))
    (h0 : ∀ z ∈ timeCylinder T₀ T₁ Ω, |u z| ≤ N)
    (h1 : ∀ z ∈ timeCylinder T₀ T₁ Ω, ‖spaceFDeriv u z‖ ≤ N') :
    MemL2H1 T₀ T₁ Ω u (spaceFDeriv u) := by
  have hm := (timeCylinder T₀ T₁ Ω).isOpen.measurableSet
  have hK : IsCompact (Icc T₀ T₁ ×ˢ closure (Ω : Set E)) := isCompact_Icc.prod hΩ.isCompact_closure
  have hQK : (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ⊆ Icc T₀ T₁ ×ˢ closure (Ω : Set E) :=
    Set.prod_mono Ioo_subset_Icc_self subset_closure
  have : IsFiniteMeasure (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E))) :=
    isFiniteMeasure_restrict.2 ((measure_mono hQK).trans_lt hK.measure_lt_top).ne
  refine ⟨MemLp.of_bound (hu.aestronglyMeasurable hm) N ((ae_restrict_iff' hm).2 (ae_of_all _ h0)),
    MemLp.of_bound (hDu.aestronglyMeasurable hm) N' ((ae_restrict_iff' hm).2 (ae_of_all _ h1)), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hmaps : MapsTo (fun x : E ↦ (t, x)) Ω (timeCylinder T₀ T₁ Ω) := fun x hx ↦ ⟨ht, hx⟩
  have h2 : ContinuousOn (fun x ↦ spaceFDeriv u (t, x)) Ω := hDu.comp (by fun_prop) hmaps
  exact ⟨h2.locallyIntegrableOn Ω.isOpen.measurableSet, fun v ↦ hasWeakLineDeriv_of_hasLineDerivAt
    (hu.comp (by fun_prop) hmaps) (h2.clm_apply continuousOn_const) fun x hx ↦
      (hd (t, x) (hmaps hx)).hasFDerivAt.hasLineDerivAt v⟩

/-- A function of class `C^{2,1}` near a closed bounded cylinder belongs to `L²(H¹)`. -/
theorem IsC21On.memL2H1 (hu : IsC21On u U) (hΩ : Bornology.IsBounded (Ω : Set E))
    (hsub : Icc T₀ T₁ ×ˢ closure (Ω : Set E) ⊆ U) : MemL2H1 T₀ T₁ Ω u (spaceFDeriv u) := by
  have hK : IsCompact (Icc T₀ T₁ ×ˢ closure (Ω : Set E)) := isCompact_Icc.prod hΩ.isCompact_closure
  have hQ : (timeCylinder T₀ T₁ Ω : Set (ℝ × E)) ⊆ Icc T₀ T₁ ×ˢ closure (Ω : Set E) :=
    Set.prod_mono Ioo_subset_Icc_self subset_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hu.continuousOn.mono hsub)
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn (hu.continuousOn_spaceFDeriv.mono hsub)
  have hu' := hu.mono (hQ.trans hsub)
  exact memL2H1_of_bound hΩ hu'.continuousOn hu'.differentiableAt_space hu'.continuousOn_spaceFDeriv
    (fun z hz ↦ hC z (hQ hz)) fun z hz ↦ hC' z (hQ hz)

/-- **The weak identity for functions of class `C^{2,1}`** on an open set `Q` of the space-time, for
a constant matrix `A₀` and the right side `∂ₜu − tr(A₀ D²u)`. No integrability up to the boundary is
needed, since the test functions have compact support in `Q`. -/
theorem IsC21On.weakForm_eq_dataForm (hu : IsC21On u U) (hU : IsOpen U) (A₀ : E →L[ℝ] E)
    {Q : Opens (ℝ × E)} (hQU : (Q : Set (ℝ × E)) ⊆ U) (φ : 𝓓(Q, ℝ)) :
    weakForm Q (fun _ ↦ A₀) 0 u (spaceFDeriv u) φ =
      dataForm Q (fun z ↦ timeDeriv u z - hessianTrace A₀ (spaceFDeriv (spaceFDeriv u) z)) 0 φ := by
  set e := stdOrthonormalBasis ℝ E with he
  have w1 : HasWeakLineDeriv volume Q u (1, 0) (timeDeriv u) :=
    hasWeakLineDeriv_of_hasLineDerivAt (hu.continuousOn.mono hQU)
      (hu.continuousOn_timeDeriv.mono hQU) fun z hz ↦ hu.hasLineDerivAt_time (hQU hz)
  have w2 : ∀ i, HasWeakLineDeriv volume Q (fun z ↦ spaceFDeriv u z (e i)) (0, A₀ (e i))
      fun z ↦ spaceFDeriv (spaceFDeriv u) z (A₀ (e i)) (e i) := fun i ↦ by
    refine hasWeakLineDeriv_of_hasLineDerivAt
      ((hu.continuousOn_spaceFDeriv.clm_apply continuousOn_const).mono hQU)
      (((hu.continuousOn_spaceFDeriv_two.clm_apply continuousOn_const).clm_apply
        continuousOn_const).mono hQU) fun z hz ↦ ?_
    have h1 := (hu.differentiableAt_spaceFDeriv z (hQU hz)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (e i) z.2)
    refine (hasLineDerivAt_space (u := fun z ↦ spaceFDeriv u z (e i)) h1.differentiableAt
      (A₀ (e i))).congr_deriv ?_
    rw [spaceFDeriv, h1.fderiv]
    simp [spaceFDeriv]
  have hT : ∀ z ∈ (Q : Set (ℝ × E)), hessianTrace A₀ (spaceFDeriv (spaceFDeriv u) z) =
      ∑ i, spaceFDeriv (spaceFDeriv u) z (A₀ (e i)) (e i) := fun z hz ↦
    Finset.sum_congr rfl fun i _ ↦ hu.spaceFDeriv_symm hU (hQU hz) _ _
  have i1 := (integrable_fderiv_testFunction_smul φ (1, 0) w1.1).restrict (s := (Q : Set (ℝ × E)))
  have i2 := (TestFunction.integrable_smul φ w1.2.1).restrict (s := (Q : Set (ℝ × E)))
  have i3 := fun i ↦ (integrable_fderiv_testFunction_smul φ (0, A₀ (e i)) (w2 i).1).restrict
    (s := (Q : Set (ℝ × E)))
  have i4 := fun i ↦ (TestFunction.integrable_smul φ (w2 i).2.1).restrict
    (s := (Q : Set (ℝ × E)))
  have e1 : weakForm Q (fun _ ↦ A₀) 0 u (spaceFDeriv u) φ =
      ∫ z in Q, (∑ i, fderiv ℝ φ z (0, A₀ (e i)) • spaceFDeriv u z (e i) -
        fderiv ℝ φ z (1, 0) • u z) := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [apply_gradOf_eq_sum A₀ (fderiv ℝ φ z), Pi.zero_apply, map_zero, smul_eq_mul]
    rw [zero_mul, add_zero, Finset.sum_congr rfl fun i _ ↦
      mul_comm (spaceFDeriv u z (e i)) (fderiv ℝ φ z (0, A₀ (e i)))]
    ring
  have e2 : dataForm Q (fun z ↦ timeDeriv u z - hessianTrace A₀ (spaceFDeriv (spaceFDeriv u) z)) 0
      φ = ∫ z in Q, (φ z • timeDeriv u z -
        ∑ i, φ z • spaceFDeriv (spaceFDeriv u) z (A₀ (e i)) (e i)) := by
    refine setIntegral_congr_fun Q.isOpen.measurableSet fun z hz ↦ ?_
    have h1 : ((0 : ℝ), (0 : ℝ × E → E) z) = 0 := rfl
    simp only [h1, map_zero, add_zero, hT z hz, smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [e1, e2, integral_sub (integrable_finsetSum _ fun i _ ↦ i3 i) i1,
    integral_sub i2 (integrable_finsetSum _ fun i _ ↦ i4 i), integral_finsetSum _ fun i _ ↦ i3 i,
    integral_finsetSum _ fun i _ ↦ i4 i, w1.2.2 φ, Finset.sum_congr rfl fun i _ ↦ (w2 i).2.2 φ,
    Finset.sum_neg_distrib]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The function `∂ₜu − tr(A₀ D²u)` is continuous. -/
theorem IsC21On.continuousOn_timeDeriv_sub_hessianTrace {U : Set (ℝ × E)} {u : ℝ × E → ℝ}
    (hu : IsC21On u U) (A₀ : E →L[ℝ] E) :
    ContinuousOn (fun z ↦ timeDeriv u z - hessianTrace A₀ (spaceFDeriv (spaceFDeriv u) z)) U :=
  hu.continuousOn_timeDeriv.sub (continuousOn_finsetSum _ fun _ _ ↦
    (hu.continuousOn_spaceFDeriv_two.clm_apply continuousOn_const).clm_apply continuousOn_const)

/-- **Functions of class `C^{2,1}` are weak solutions** of the equation with a constant matrix `A₀`
and the right side `∂ₜu − tr(A₀ D²u)`. -/
theorem IsC21On.isWeakSolution (hu : IsC21On u U) (hU : IsOpen U) (A₀ : E →L[ℝ] E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hsub : Icc T₀ T₁ ×ˢ closure (Ω : Set E) ⊆ U) :
    IsWeakSolution T₀ T₁ Ω (fun _ ↦ A₀) 0
      (fun z ↦ timeDeriv u z - hessianTrace A₀ (spaceFDeriv (spaceFDeriv u) z)) 0 u
        (spaceFDeriv u) :=
  ⟨hu.memL2H1 hΩ hsub, hu.weakForm_eq_dataForm hU A₀
    ((Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hsub)⟩

end EllipticRegularity.Parabolic
