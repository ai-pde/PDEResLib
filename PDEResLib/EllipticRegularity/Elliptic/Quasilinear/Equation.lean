import PDEResLib.EllipticRegularity.Elliptic.Quasilinear.Flux
import PDEResLib.EllipticRegularity.Elliptic.Schauder.WeakDivergence
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear

/-!
# Quasilinear equations in divergence form

Weak solutions `u ∈ H¹(Ω)` of `−∇·a(∇u) = f` for a uniformly elliptic flux `a`. The solution itself
and its difference quotients solve linear equations in divergence form. The coefficients are
averages of `Da` along segments between values of `∇u`; they are bounded, measurable and uniformly
elliptic, with constants which do not depend on the solution or on the step of the difference
quotient.

## Main definitions

* `IsQuasilinearSolution Ω a f u`: weak solutions of `−∇·a(∇u) = f` in `Ω`.

## Main results

* `isWeakSolution_of_isWeakNegDiv_weakGrad`: solutions of linear equations in terms of the weak
  divergence of the flux.
* `IsQuasilinearSolution.isWeakSolution`: the linear equation for the solution.
* `IsQuasilinearSolution.isWeakSolution_diffQuot`: the linear equation for the difference quotients.

## References

* O. A. Ladyzhenskaya, N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*, Academic
  Press, 1968.
-/

open MeasureTheory TopologicalSpace Set
open scoped ENNReal Distributions Topology ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω T : Opens E} {a F P Q : E → E} {A : E → E →L[ℝ] E}
  {f g u : E → ℝ} {lam Lam t : ℝ} {v : E}

/-- **Weak solutions** `u ∈ H¹(Ω)` of the quasilinear equation `−∇·a(∇u) = f` in `Ω`. -/
def IsQuasilinearSolution (Ω : Opens E) (a : E → E) (f u : E → ℝ) : Prop :=
  MemWkp volume Ω 2 1 u ∧ IsWeakNegDiv Ω (fun x ↦ a (weakGrad Ω u x)) f

/-! ### The weak divergence of measurable fields -/

/-- The field `P` in `−∇·P = g` matters only almost everywhere on `Ω`. -/
theorem IsWeakNegDiv.congr_ae (h : IsWeakNegDiv Ω P g)
    (hPQ : P =ᵐ[volume.restrict (Ω : Set E)] Q) : IsWeakNegDiv Ω Q g := fun φ ↦ by
  refine Eq.trans (integral_congr_ae ?_) (h φ)
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hPQ] with x hx
  by_cases hxφ : x ∈ tsupport φ
  · rw [hx (φ.tsupport_subset hxφ)]
  · simp [fderiv_eq_zero_of_notMem_tsupport hxφ]

/-- A constant can be subtracted from the field in `−∇·P = g`. -/
theorem IsWeakNegDiv.sub_const (h : IsWeakNegDiv Ω P g) (hP : LocallyIntegrableOn P Ω) (c : E) :
    IsWeakNegDiv Ω (fun x ↦ P x - c) g := fun φ ↦ by
  have h1 := integrable_fderiv_apply_of_integrableOn_tsupport (φ.contDiff.of_le (by simp))
    φ.hasCompactSupport (hP.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport)
  have h2 := integrable_fderiv_testFunction_apply (Ω := Ω) (P := fun _ ↦ c) continuousOn_const φ
  have h3 := isWeakNegDiv_of_contDiffOn (Ω := Ω) (P := fun _ ↦ c) contDiffOn_const φ
  have h4 : ∀ x, vectorDiv (fun _ : E ↦ c) x = 0 := fun x ↦ by simp [vectorDiv]
  simp only [h4, neg_zero, zero_mul, integral_zero] at h3
  simp only [map_sub]
  rw [integral_sub h1 h2, h3, sub_zero]
  exact h φ

/-- **Weak solutions of linear equations** in terms of the weak divergence of the flux, without
regularity of the solution or the coefficients. -/
theorem isWeakSolution_of_isWeakNegDiv_weakGrad (hu : MemWkp volume Ω 2 1 u)
    (hA : LocallyIntegrableOn (fun x ↦ A x (weakGrad Ω u x)) Ω) (hF : LocallyIntegrableOn F Ω)
    (hf : LocallyIntegrableOn f Ω)
    (h : IsWeakNegDiv Ω (fun x ↦ A x (weakGrad Ω u x) - F x) f) :
    IsWeakSolution Ω A 0 f F u := by
  refine ⟨hu, fun φ ↦ ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  have hφc := φ.hasCompactSupport
  have h0 : ∀ x ∉ (Ω : Set E), φ x = 0 ∧ fderiv ℝ φ x = 0 := fun x hx ↦
    have h3 : x ∉ tsupport φ := fun h ↦ hx (φ.tsupport_subset h)
    ⟨image_eq_zero_of_notMem_tsupport h3, fderiv_eq_zero_of_notMem_tsupport h3⟩
  have i1 := integrable_fderiv_apply_of_integrableOn_tsupport hφ1 hφc
    (hA.integrableOn_compact_subset φ.tsupport_subset hφc)
  have i2 := integrable_fderiv_apply_of_integrableOn_tsupport hφ1 hφc
    (hF.integrableOn_compact_subset φ.tsupport_subset hφc)
  have i3 := integrable_mul_of_integrableOn_tsupport hφ1.continuous hφc
    (hf.integrableOn_compact_subset φ.tsupport_subset hφc)
  have h1 := h φ
  simp only [map_sub] at h1
  rw [integral_sub i1 i2] at h1
  rw [weakForm, dataForm, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [h0 x hx], setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0 x hx],
    integral_add i3 i2]
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
  linarith

/-! ### The solution -/

/-- The weak gradient of a function in `H¹(Ω)` is in `L²(Ω)`. -/
theorem memLp_weakGrad (hu : MemWkp volume Ω 2 1 u) :
    MemLp (weakGrad Ω u) 2 (volume.restrict (Ω : Set E)) :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp_memLp'
    (hu.memLp_weakFDeriv le_rfl)

/-- A function in `Lᵖ` of an open set, `p ≥ 1`, is locally integrable there. -/
theorem locallyIntegrableOn_of_memLp {G : Type*} [NormedAddCommGroup G] {k : E → G} {p : ℝ≥0∞}
    (hk : MemLp k p (volume.restrict (Ω : Set E))) (hp : 1 ≤ p) : LocallyIntegrableOn k Ω :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hk.locallyIntegrable hp)

/-- The flux of a function in `H¹(Ω)` is locally integrable. -/
theorem IsEllipticFlux.locallyIntegrableOn (ha : IsEllipticFlux lam Lam a)
    (hu : MemWkp volume Ω 2 1 u) : LocallyIntegrableOn (fun x ↦ a (weakGrad Ω u x)) Ω := by
  have h1 := memLp_weakGrad hu
  have h2 : LocallyIntegrable (fun x ↦ ‖a 0‖ + Lam * ‖weakGrad Ω u x‖)
      (volume.restrict (Ω : Set E)) :=
    (locallyIntegrable_const _).add ((h1.norm.const_mul Lam).locallyIntegrable one_le_two)
  exact locallyIntegrableOn_of_locallyIntegrable_restrict (h2.mono
    (ha.contDiff.continuous.comp_aestronglyMeasurable h1.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ (ha.norm_le _).trans (le_abs_self _)))

/-- Solutions restrict to smaller open sets. -/
theorem IsQuasilinearSolution.mono (h : IsQuasilinearSolution Ω a f u) (hT : T ≤ Ω) :
    IsQuasilinearSolution T a f u := by
  refine ⟨h.1.mono_set hT, (h.2.mono hT).congr_ae ?_⟩
  filter_upwards [weakFDeriv_ae_eq_of_le h.1 hT] with x hx
  simp only [weakGrad, hx]

/-- Being a solution does not depend on the values on a null set. -/
theorem IsQuasilinearSolution.congr_ae {w : E → ℝ} (h : IsQuasilinearSolution Ω a f u)
    (huw : u =ᵐ[volume.restrict (Ω : Set E)] w) : IsQuasilinearSolution Ω a f w := by
  refine ⟨h.1.congr_ae huw, h.2.congr_ae ?_⟩
  have h1 := ((h.1.hasWeakFDeriv_weakFDeriv le_rfl).congr_ae huw .rfl).weakFDeriv_ae_eq
  filter_upwards [h1] with x hx
  simp only [weakGrad, hx]

/-- Averages of the differential of the flux between measurable fields are elliptic coefficients. -/
theorem IsEllipticFlux.isEllipticCoeff (ha : IsEllipticFlux lam Lam a)
    (hP : AEStronglyMeasurable P (volume.restrict (Ω : Set E)))
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ω : Set E))) :
    IsEllipticCoeff Ω lam Lam fun x ↦ averagedFDeriv a (P x) (Q x) where
  lam_pos := ha.lam_pos
  aestronglyMeasurable := by
    have h1 := ha.continuous_averagedFDeriv.comp_aestronglyMeasurable (hP.prodMk hQ)
    exact h1
  lower := ae_of_all _ fun x ξ ↦ ha.lower_averagedFDeriv _ _ ξ
  upper := ae_of_all _ fun x ↦ ha.norm_averagedFDeriv_le _ _

/-- **The linear equation for the solution**: `−∇·(A ∇u) = f` with the average `A(x)` of `Da` over
the segment from `0` to `∇u(x)`. -/
theorem IsQuasilinearSolution.isWeakSolution (h : IsQuasilinearSolution Ω a f u)
    (ha : IsEllipticFlux lam Lam a) (hf : LocallyIntegrableOn f Ω) :
    IsWeakSolution Ω (fun x ↦ averagedFDeriv a 0 (weakGrad Ω u x)) 0 f 0 u := by
  have h1 := ha.locallyIntegrableOn h.1
  have h2 : ∀ x, averagedFDeriv a 0 (weakGrad Ω u x) (weakGrad Ω u x) =
      a (weakGrad Ω u x) - a 0 := fun x ↦ by
    simpa using ha.averagedFDeriv_apply_sub 0 (weakGrad Ω u x)
  have h0 : LocallyIntegrableOn (0 : E → E) Ω := (locallyIntegrable_zero).locallyIntegrableOn _
  refine isWeakSolution_of_isWeakNegDiv_weakGrad h.1 ?_ h0 hf ?_
  · simp only [h2]
    exact h1.sub ((locallyIntegrable_const _).locallyIntegrableOn _)
  · simp only [h2, Pi.zero_apply, sub_zero]
    exact h.2.sub_const h1 _

/-! ### The difference quotients -/

/-- Difference quotients of functions in `H¹(Ω)` are in `H¹` on every open set `T` with `T ⊆ Ω` and
`T + t v ⊆ Ω`, and their weak differential is the difference quotient of the weak differential. -/
theorem memWkp_diffQuot (hu : MemWkp volume Ω 2 1 u) (hT0 : T ≤ Ω)
    (hT1 : ∀ x ∈ T, x + t • v ∈ Ω) :
    MemWkp volume T 2 1 (diffQuot t v u) ∧
      weakFDeriv volume T (diffQuot t v u) =ᵐ[volume.restrict (T : Set E)]
        diffQuot t v (weakFDeriv volume Ω u) := by
  have hTc : T ≤ Opens.comap ⟨(· + t • v), continuous_add_const (t • v)⟩ Ω := hT1
  have hD := hu.hasWeakFDeriv_weakFDeriv le_rfl
  have hD1 : HasWeakFDeriv volume T (diffQuot t v u) (diffQuot t v (weakFDeriv volume Ω u)) :=
    (((hD.comp_add_right (t • v)).mono hTc).sub (hD.mono hT0)).const_smul t⁻¹
  have h1 : MemLp (diffQuot t v u) 2 (volume.restrict (T : Set E)) :=
    (((hu.comp_add_right (t • v)).mono_set hTc).memLp.sub (hu.mono_set hT0).memLp).const_smul t⁻¹
  have h2 : MemLp (fun x ↦ weakFDeriv volume Ω u (x + t • v)) 2 (volume.restrict (T : Set E)) := by
    have h3 := (hu.memLp_weakFDeriv le_rfl).comp_measurePreserving
      ((measurePreserving_add_right volume (t • v)).restrict_preimage Ω.isOpen.measurableSet)
    exact h3.mono_measure (Measure.restrict_mono hTc le_rfl)
  have h4 : MemLp (diffQuot t v (weakFDeriv volume Ω u)) 2 (volume.restrict (T : Set E)) :=
    (h2.sub ((hu.memLp_weakFDeriv le_rfl).mono_measure
      (Measure.restrict_mono hT0 le_rfl))).const_smul t⁻¹
  exact ⟨memWkp_one_iff.2 ⟨h1, _, hD1, h4⟩, hD1.weakFDeriv_ae_eq⟩

/-- **The linear equation for the difference quotients**: `w = diffQuot t v u` solves
`−∇·(A ∇w) = −∇·F`, where `A(x)` is the average of `Da` over the segment from `∇u(x)` to
`∇u(x + t v)` and `F` is minus the average of `f` over the segment from `x` to `x + t v`, times
`v`. -/
theorem IsQuasilinearSolution.isWeakSolution_diffQuot (h : IsQuasilinearSolution Ω a f u)
    (ha : IsEllipticFlux lam Lam a) (hf : LocallyIntegrableOn f Ω) (ht : t ≠ 0)
    (hT : ∀ x ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • v ∈ Ω)
    (hfT : LocallyIntegrableOn (segmentAverage (t • v) f) T) :
    IsWeakSolution T (fun x ↦ averagedFDeriv a (weakGrad Ω u x) (weakGrad Ω u (x + t • v))) 0 0
      (fun x ↦ -(segmentAverage (t • v) f x • v)) (diffQuot t v u) := by
  have hT0 : T ≤ Ω := fun x hx ↦ by simpa using hT x hx 0 (by simp)
  have hT1 : ∀ x ∈ T, x + t • v ∈ Ω := fun x hx ↦ by simpa using hT x hx 1 (by simp)
  obtain ⟨hw, hDw⟩ := memWkp_diffQuot (v := v) (t := t) h.1 hT0 hT1
  have hg : weakGrad T (diffQuot t v u) =ᵐ[volume.restrict (T : Set E)]
      diffQuot t v (weakGrad Ω u) := by
    filter_upwards [hDw] with x hx
    simp only [weakGrad, hx, diffQuot, map_smul, map_sub]
  have hflux : (fun x ↦ averagedFDeriv a (weakGrad Ω u x) (weakGrad Ω u (x + t • v))
      (weakGrad T (diffQuot t v u) x)) =ᵐ[volume.restrict (T : Set E)]
        diffQuot t v fun x ↦ a (weakGrad Ω u x) := by
    filter_upwards [hg] with x hx
    rw [hx, diffQuot, map_smul, ha.averagedFDeriv_apply_sub, diffQuot]
  have hm := memLp_weakGrad h.1
  have hm1 : AEStronglyMeasurable (fun x ↦ weakGrad Ω u (x + t • v))
      (volume.restrict (T : Set E)) :=
    (hm.aestronglyMeasurable.comp_measurePreserving
      ((measurePreserving_add_right volume (t • v)).restrict_preimage
        Ω.isOpen.measurableSet)).mono_measure (Measure.restrict_mono (fun x hx ↦ hT1 x hx) le_rfl)
  have hA := ha.isEllipticCoeff (hm.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono hT0 le_rfl)) hm1
  have hAw : LocallyIntegrableOn (fun x ↦ averagedFDeriv a (weakGrad Ω u x)
      (weakGrad Ω u (x + t • v)) (weakGrad T (diffQuot t v u) x)) T := by
    have h1 := ((memLp_weakGrad hw).norm.const_mul Lam).locallyIntegrable one_le_two
    refine locallyIntegrableOn_of_locallyIntegrable_restrict (h1.mono
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂ hA.aestronglyMeasurable
        (memLp_weakGrad hw).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_))
    exact (ContinuousLinearMap.le_of_opNorm_le _ (ha.norm_averagedFDeriv_le _ _) _).trans
      (le_abs_self _)
  have hF : LocallyIntegrableOn (fun x ↦ -(segmentAverage (t • v) f x • v)) T :=
    ((ContinuousLinearMap.toSpanSingleton ℝ v).locallyIntegrableOn_comp hfT).neg
  refine isWeakSolution_of_isWeakNegDiv_weakGrad hw hAw hF
    ((locallyIntegrable_zero).locallyIntegrableOn _) ?_
  refine (h.2.diffQuot_of_locallyIntegrableOn (ha.locallyIntegrableOn h.1) hf ht hT).congr_ae ?_
  filter_upwards [hflux] with x hx
  rw [hx, sub_neg_eq_add]

end EllipticRegularity
