import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.CauchyProblem.TestPath
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.TimeShift
import PDEResLib.Galerkin.Parabolic.Pointwise
import PDEResLib.Galerkin.BasisExistence
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Separable
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.SpectralBasis.SolutionOperator

/-!
# Existence for the Cauchy–Dirichlet problem

For `f ∈ L²(Ω)` the equation `∂ₜu − ∇·(A ∇u) + b·∇u = 0` on `(T₀, T₁) × Ω`, with bounded measurable
coefficients, has a weak solution with initial value `f` and zero boundary values. The open set `Ω`
is arbitrary; for `Ω = ℝᵈ` this is the Cauchy problem.

## Main definitions

* `HasInitialValue T₀ T₁ Ω u f`: `u(t) → f` in `L²(Ω)` as `t → T₀`, outside a null set of times.

## Main results

* `exists_path_of_source`, `exists_isWeakSolution_of_path_of_source`: paths in `L²((0, T); H¹₀(Ω))`
  that solve the abstract equation with a source, and the weak solutions given by them.
* `exists_isWeakSolution_continuousOn`: **existence for the Cauchy–Dirichlet problem**; the solution
  is a continuous path in `L²(Ω)`.
* `hasInitialValue_of_continuousOn`, `exists_isWeakSolution_hasInitialValue`: the initial value as a
  limit.

## Implementation notes

The abstract Galerkin method on the Gelfand triple `H¹₀(Ω) ⊂ L²(Ω)` gives a solution with values in
`H¹₀(Ω)`. It is tested with the paths `t ↦ φ(t, ·)` of space-time test functions, by the
integration by parts formula of Lions and Magenes.

## References

* L. C. Evans, *Partial Differential Equations*, American Mathematical Society, 2010, Section 7.1.
* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter III.
-/

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal Topology Distributions

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {T₀ T₁ T lam Lam B : ℝ}
  {A : ℝ × E → E →L[ℝ] E} {b : ℝ × E → E}

/-- **Initial values in `L²(Ω)`**: `u(t) → f` in `L²(Ω)` as `t ↓ T₀`, outside a null set of
times. -/
def HasInitialValue (T₀ T₁ : ℝ) (Ω : Opens E) (u : ℝ × E → ℝ) (f : E → ℝ) : Prop :=
  Tendsto (fun t ↦ eLpNorm (fun x ↦ u (t, x) - f x) 2 (volume.restrict (Ω : Set E)))
    (𝓝 T₀ ⊓ ae (volume.restrict (Ioo T₀ T₁))) (𝓝 0)

/-- A path in `L²((0, T); H¹₀(Ω))` as a function on the cylinder. -/
private theorem exists_memL2H1_of_path {u : ℝ → H1Zero volume Ω ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    ∃ (U : ℝ × E → ℝ) (DU : ℝ × E → E →L[ℝ] ℝ), MemL2H1 0 T Ω U DU ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (fun x ↦ U (t, x)) =ᵐ[volume.restrict (Ω : Set E)] (u t : WkpSpace volume Ω 2 1 ℝ) ∧
        (fun x ↦ DU (t, x)) =ᵐ[volume.restrict (Ω : Set E)]
          weakFDeriv volume Ω (u t : WkpSpace volume Ω 2 1 ℝ) := by
  set ν := volume.restrict (Ω : Set E)
  have h1 : MemLp (fun t ↦ HkZero.toLpCLM ℝ volume Ω 1 ℝ (u t)) 2 (volume.restrict (Ioo 0 T)) :=
    (HkZero.toLpCLM ℝ volume Ω 1 ℝ).comp_memLp' hu
  have h2 : MemLp (fun t ↦ diffCLM Ω (u t)) 2 (volume.restrict (Ioo 0 T)) :=
    (diffCLM Ω).comp_memLp' hu
  have h3 := TimeDependent.lpUncurry_apply_ae ℝ (ν := ν) ENNReal.ofNat_ne_top (h1.toLp _)
  have h4 := TimeDependent.lpUncurry_apply_ae ℝ (ν := ν) ENNReal.ofNat_ne_top (h2.toLp _)
  set U := TimeDependent.lpUncurry ℝ (p := 2) ENNReal.ofNat_ne_top (h1.toLp _)
  set DU := TimeDependent.lpUncurry ℝ (p := 2) ENNReal.ofNat_ne_top (h2.toLp _)
  have key : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x ↦ U (t, x)) =ᵐ[ν] (u t : WkpSpace volume Ω 2 1 ℝ) ∧
      (fun x ↦ DU (t, x)) =ᵐ[ν] weakFDeriv volume Ω (u t : WkpSpace volume Ω 2 1 ℝ) := by
    filter_upwards [h3, h4, h1.coeFn_toLp, h2.coeFn_toLp] with t k1 k2 k3 k4
    rw [k3] at k1
    rw [k4] at k2
    exact ⟨k1, k2.trans (coeFn_diffCLM _)⟩
  refine ⟨U, DU, ⟨?_, ?_, key.mono fun t ht ↦ ?_⟩, key⟩
  · rw [restrict_timeCylinder]
    exact Lp.memLp U
  · rw [restrict_timeCylinder]
    exact Lp.memLp DU
  · exact ((memWkpZero_coe (u t)).memWkp.hasWeakFDeriv_weakFDeriv le_rfl).congr_ae
      ht.1.symm ht.2.symm

/-- **The weak formulation for a path in `H¹₀(Ω)`** that solves the evolution equation with the
source `g`. -/
theorem integral_source_sub_eq_zero_of_path (hT : 0 < T)
    (hA : IsEllipticCoeff (timeCylinder 0 T Ω) lam Lam B A b)
    {a : ℝ → H1Zero volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ →L[ℝ] ℝ}
    (ha : ∀ t (u v : H1Zero volume Ω ℝ), a t u v =
      ∫ x in Ω, (weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x
          (A (t, x) (gradOf (weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x))) +
        (v : WkpSpace volume Ω 2 1 ℝ) x *
          weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x (b (t, x))))
    {u : ℝ → H1Zero volume Ω ℝ} {u' g : ℝ → StrongDual ℝ (H1Zero volume Ω ℝ)}
    (hu : (h1Triple Ω).MemW 0 T 2 2 u u')
    (heq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v, u' t v + a t (u t) v = g t v)
    {U : ℝ × E → ℝ} {DU : ℝ × E → E →L[ℝ] ℝ} (hU : MemL2H1 0 T Ω U DU)
    (hUu : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x ↦ U (t, x)) =ᵐ[volume.restrict (Ω : Set E)] (u t : WkpSpace volume Ω 2 1 ℝ) ∧
      (fun x ↦ DU (t, x)) =ᵐ[volume.restrict (Ω : Set E)]
        weakFDeriv volume Ω (u t : WkpSpace volume Ω 2 1 ℝ)) (φ : 𝓓(timeCylinder 0 T Ω, ℝ)) :
    ∫ t in Ioo 0 T, (g t (testPath φ t) - ∫ x in Ω, (-(U (t, x) * fderiv ℝ φ (t, x) (1, 0)) +
      fderiv ℝ φ (t, x) (0, A (t, x) (gradOf (DU (t, x)))) +
        DU (t, x) (b (t, x)) * φ (t, x))) = 0 := by
  set ν := volume.restrict (Ω : Set E) with hν
  have hφ := memW_testPath φ 0 T
  -- the test path vanishes at the ends
  have hend (t : ℝ) (ht : t ∉ Ioo 0 T) : (h1Triple Ω).ι (testPath φ t) = 0 := by
    refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    refine (coeFn_testPath φ t).trans (.of_forall fun x ↦ ?_)
    exact image_eq_zero_of_notMem_tsupport fun h ↦ ht (φ.tsupport_subset h).1
  have hrep := (h1Triple Ω).eqOn_continuousRep hT.ne (u := testPath φ)
    ((h1Triple Ω).ι.continuous.comp (continuous_testPath φ)).continuousOn (.refl _ _)
  have hparts := hu.inner_continuousRep_eq hT hφ (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
  rw [hrep (left_mem_Icc.2 hT.le), hrep (right_mem_Icc.2 hT.le), Function.comp_apply,
    Function.comp_apply, hend 0 (by simp), hend T (by simp), inner_zero_right, inner_zero_right,
    zero_add, intervalIntegral.integral_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc] at hparts
  refine Eq.trans (integral_congr_ae ?_) hparts.symm
  filter_upwards [heq, hUu, ae_memLp_slice hU.memLp, ae_memLp_slice (hU.memLp_flux hA),
    ae_memLp_slice (hU.memLp_drift hA)] with t h1 h2 h3 h4 h5
  have k1 : MemLp (fun x ↦ fderiv ℝ φ (t, x) (1, 0)) 2 ν := by
    refine (Lp.memLp (timeDerivPath φ t)).ae_eq (coeFn_timeDerivPath φ t)
  have k2 : MemLp (fun x ↦ spatialPart (fderiv ℝ φ (t, x))) 2 ν :=
    (Lp.memLp (diffCLM Ω (testPath φ t))).ae_eq
      ((coeFn_diffCLM _).trans (weakFDeriv_testPath φ t))
  have k3 : MemLp (fun x ↦ φ (t, x)) 2 ν :=
    (memWkpZero_coe (testPath φ t)).memLp.ae_eq (coeFn_testPath φ t)
  have e1 : a t (u t) (testPath φ t) = ∫ x, (fderiv ℝ φ (t, x) (0, A (t, x) (gradOf (DU (t, x)))) +
      DU (t, x) (b (t, x)) * φ (t, x)) ∂ν := by
    rw [ha]
    refine integral_congr_ae ?_
    filter_upwards [h2.2, coeFn_testPath φ t, weakFDeriv_testPath φ t] with x j1 j2 j3
    rw [← j1, j2, j3, mul_comm (φ (t, x))]
    rfl
  have e2 : (h1Triple Ω).j (timeDerivPath φ t) (u t) =
      ∫ x, U (t, x) * fderiv ℝ φ (t, x) (1, 0) ∂ν := by
    rw [GelfandTriple.j_apply, real_inner_comm]
    exact inner_eq_integral_mul_of_ae_eq h2.1.symm (coeFn_timeDerivPath φ t)
  rw [eq_sub_of_add_eq (h1 (testPath φ t)), e1, e2, sub_add, ← integral_sub]
  · congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  · exact (memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1
      k2 h4)).add (h5.integrable_mul k3)
  · exact h3.integrable_mul k1

/-- The solution of the evolution equation on the Gelfand triple `H¹₀(Ω) ⊂ L²(Ω)`, with a
source. -/
theorem exists_path_of_source [Nontrivial E] (hΩ : (Ω : Set E).Nonempty) (hT : 0 < T)
    {a : ℝ → H1Zero volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ →L[ℝ] ℝ} {M θ γ : ℝ}
    (ha : AbstractGalerkin.ParabolicForm (h1Triple Ω) a M θ γ)
    {g : ℝ → StrongDual ℝ (H1Zero volume Ω ℝ)} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∃ (u : ℝ → H1Zero volume Ω ℝ) (u' : ℝ → StrongDual ℝ (H1Zero volume Ω ℝ))
      (uc : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))), (h1Triple Ω).MemW 0 T 2 2 u u' ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v, u' t v + a t (u t) v = g t v) ∧
      ContinuousOn uc (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), uc t = (h1Triple Ω).ι (u t)) ∧ uc 0 = u₀ := by
  have : SecondCountableTopology (H1Zero volume Ω ℝ) := HkZero.instSecondCountableTopology
  obtain ⟨Bas⟩ := AbstractGalerkin.exists_basis (h1Triple Ω) ((h1Triple Ω).not_finiteDimensional
    (not_finiteDimensional_Lp_restrict Ω.isOpen hΩ))
  rw [restrict_Ioo_eq_restrict_Ioc] at hg
  obtain ⟨⟨u, hu, ⟨u', hu', hd, heq⟩, uc, hc, hae, h0⟩, -⟩ :=
    AbstractGalerkin.exists_unique_pointwiseSolution (h1Triple Ω) Bas ha hT hg u₀
  simp only [← restrict_Ioo_eq_restrict_Ioc] at hu hu' hae heq
  refine ⟨u, u', uc, ⟨hu, hu', hd⟩, ?_, hc, hae, h0⟩
  have hdense := denseRange_denseSeq (H1Zero volume Ω ℝ)
  filter_upwards [ae_all_iff.2 fun n ↦ heq (denseSeq _ n)] with t ht
  exact congrFun (hdense.equalizer (u' t + a t (u t)).continuous (g t).continuous (funext ht))

/-- The solution of the evolution equation on the Gelfand triple `H¹₀(Ω) ⊂ L²(Ω)`. -/
theorem exists_path [Nontrivial E] (hΩ : (Ω : Set E).Nonempty) (hT : 0 < T)
    {a : ℝ → H1Zero volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ →L[ℝ] ℝ} {M θ γ : ℝ}
    (ha : AbstractGalerkin.ParabolicForm (h1Triple Ω) a M θ γ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∃ (u : ℝ → H1Zero volume Ω ℝ) (u' : ℝ → StrongDual ℝ (H1Zero volume Ω ℝ))
      (uc : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))), (h1Triple Ω).MemW 0 T 2 2 u u' ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v, u' t v + a t (u t) v = 0) ∧
      ContinuousOn uc (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), uc t = (h1Triple Ω).ι (u t)) ∧ uc 0 = u₀ :=
  exists_path_of_source hΩ hT ha (g := fun _ ↦ 0)
    (.of_bound aestronglyMeasurable_const 0 (.of_forall fun _ ↦ norm_zero.le)) u₀

/-- A path in `H¹₀(Ω)` that solves the evolution equation with the source
`v ↦ ∫ (f v + ⟪F, ∇v⟫)`, as a weak solution on the cylinder. -/
theorem exists_isWeakSolution_of_path_of_source (hT : 0 < T)
    (hA : IsEllipticCoeff (timeCylinder 0 T Ω) lam Lam B A b) {f : ℝ × E → ℝ} {F : ℝ × E → E}
    (hf : MemLp f 2 (volume.restrict (timeCylinder 0 T Ω)))
    (hF : MemLp F 2 (volume.restrict (timeCylinder 0 T Ω)))
    {a : ℝ → H1Zero volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ →L[ℝ] ℝ}
    (ha : ∀ t (u v : H1Zero volume Ω ℝ), a t u v =
      ∫ x in Ω, (weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x
          (A (t, x) (gradOf (weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x))) +
        (v : WkpSpace volume Ω 2 1 ℝ) x *
          weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x (b (t, x))))
    {u : ℝ → H1Zero volume Ω ℝ} {u' g : ℝ → StrongDual ℝ (H1Zero volume Ω ℝ)}
    (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : H1Zero volume Ω ℝ, g t v =
      ∫ x in Ω, (f (t, x) * (v : WkpSpace volume Ω 2 1 ℝ) x +
        weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x (F (t, x))))
    (hu : (h1Triple Ω).MemW 0 T 2 2 u u')
    (heq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v, u' t v + a t (u t) v = g t v)
    {uc : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), uc t = (h1Triple Ω).ι (u t)) :
    ∃ (U : ℝ × E → ℝ) (DU : ℝ × E → E →L[ℝ] ℝ), IsWeakSolution 0 T Ω A b f F U DU ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemWkpZero volume Ω 2 1 fun x ↦ U (t, x)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        uc t =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ U (t, x) := by
  obtain ⟨U, DU, hU, hUu⟩ := exists_memL2H1_of_path hu.memLp
  refine ⟨U, DU, ⟨hU, fun φ ↦ ?_⟩, hUu.mono fun t ht ↦ ?_, ?_⟩
  · have h1 := integral_source_sub_eq_zero_of_path hT hA ha hu heq hU hUu φ
    have hi := hU.integrable_weakForm hA φ
    have hj := integrable_dataForm hf hF φ
    rw [restrict_timeCylinder] at hi hj
    rw [weakForm, dataForm, restrict_timeCylinder, integral_prod _ hi, integral_prod _ hj]
    have h2 : ∀ᵐ t ∂volume.restrict (Ioo 0 T), g t (testPath φ t) =
        ∫ x in Ω, (f (t, x) * φ (t, x) + fderiv ℝ φ (t, x) (0, F (t, x))) := by
      filter_upwards [hg] with t ht
      rw [ht]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testPath φ t, weakFDeriv_testPath φ t] with x j1 j2
      rw [j1, j2]
      rfl
    rw [integral_sub (hj.integral_prod_left.congr (h2.mono fun t ht ↦ ht.symm))
      hi.integral_prod_left, integral_congr_ae h2, sub_eq_zero] at h1
    exact h1.symm
  · exact (memWkpZero_coe (u t)).congr_ae ht.1.symm
  · filter_upwards [hae, hUu] with t k1 k2
    rw [k1]
    exact k2.1.symm

/-- A path in `H¹₀(Ω)` that solves the evolution equation, as a weak solution on the cylinder. -/
theorem exists_isWeakSolution_of_path (hT : 0 < T)
    (hA : IsEllipticCoeff (timeCylinder 0 T Ω) lam Lam B A b)
    {a : ℝ → H1Zero volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ →L[ℝ] ℝ}
    (ha : ∀ t (u v : H1Zero volume Ω ℝ), a t u v =
      ∫ x in Ω, (weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x
          (A (t, x) (gradOf (weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x))) +
        (v : WkpSpace volume Ω 2 1 ℝ) x *
          weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x (b (t, x))))
    {u : ℝ → H1Zero volume Ω ℝ} {u' : ℝ → StrongDual ℝ (H1Zero volume Ω ℝ)}
    (hu : (h1Triple Ω).MemW 0 T 2 2 u u')
    (heq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v, u' t v + a t (u t) v = 0)
    {uc : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), uc t = (h1Triple Ω).ι (u t)) :
    ∃ (U : ℝ × E → ℝ) (DU : ℝ × E → E →L[ℝ] ℝ), IsWeakSolution 0 T Ω A b 0 0 U DU ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemWkpZero volume Ω 2 1 fun x ↦ U (t, x)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        uc t =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ U (t, x) :=
  exists_isWeakSolution_of_path_of_source hT hA (g := fun _ ↦ 0) .zero .zero ha
    (.of_forall fun t v ↦ by simp) hu heq hae

/-- **Translation in time** of a solution on `(0, T₁ − T₀)` with its path in `L²(Ω)`. -/
theorem isWeakSolution_translate_path {f : ℝ × E → ℝ} {F : ℝ × E → E} {U : ℝ × E → ℝ}
    {DU : ℝ × E → E →L[ℝ] ℝ}
    (hU : IsWeakSolution 0 (T₁ - T₀) Ω (fun z ↦ A (timeShift T₀ z)) (fun z ↦ b (timeShift T₀ z))
      (fun z ↦ f (timeShift T₀ z)) (fun z ↦ F (timeShift T₀ z)) U DU)
    (hU0 : ∀ᵐ t ∂volume.restrict (Ioo 0 (T₁ - T₀)), MemWkpZero volume Ω 2 1 fun x ↦ U (t, x))
    {uc : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))} (hc : ContinuousOn uc (Icc 0 (T₁ - T₀)))
    (hcU : ∀ᵐ t ∂volume.restrict (Ioo 0 (T₁ - T₀)),
      uc t =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ U (t, x)) :
    IsWeakSolution T₀ T₁ Ω A b f F (fun z ↦ U (timeShift (-T₀) z))
      (fun z ↦ DU (timeShift (-T₀) z)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁),
      MemWkpZero volume Ω 2 1 fun x ↦ U (timeShift (-T₀) (t, x))) ∧
    ContinuousOn (fun t ↦ uc (t + -T₀)) (Icc T₀ T₁) ∧
    ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁),
      uc (t + -T₀) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ U (timeShift (-T₀) (t, x)) := by
  have hsol := hU.timeShift (-T₀)
  simp only [timeShift_timeShift_neg, zero_add, sub_neg_eq_add, sub_add_cancel] at hsol
  have hq := (measurePreserving_add_right (volume : Measure ℝ) (-T₀)).restrict_preimage
    (measurableSet_Ioo (a := 0) (b := T₁ - T₀))
  simp only [preimage_add_const_Ioo, zero_add, sub_neg_eq_add, sub_add_cancel] at hq
  exact ⟨hsol, hq.quasiMeasurePreserving.ae hU0,
    hc.comp (by fun_prop) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    hq.quasiMeasurePreserving.ae hcU⟩

/-- Weak solutions do not see changes of the coefficients on a null set. -/
theorem IsWeakSolution.congr_coeff {A' : ℝ × E → E →L[ℝ] E} {b' : ℝ × E → E} {u : ℝ × E → ℝ}
    {Du : ℝ × E → E →L[ℝ] ℝ} {f : ℝ × E → ℝ} {F : ℝ × E → E}
    (h : IsWeakSolution T₀ T₁ Ω A' b' f F u Du)
    (hA : A =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] A')
    (hb : b =ᵐ[volume.restrict (timeCylinder T₀ T₁ Ω)] b') :
    IsWeakSolution T₀ T₁ Ω A b f F u Du := by
  refine ⟨h.1, fun φ ↦ Eq.trans (integral_congr_ae ?_) (h.2 φ)⟩
  filter_upwards [hA, hb] with z j1 j2
  rw [j1, j2]

/-- **Existence for the Cauchy–Dirichlet problem with data**, when the functionals
`v ↦ ∫ (f(T₀ + t) v + ⟪F(T₀ + t), ∇v⟫)` are given as a square integrable path `g` in the dual space:
the solution is a continuous path in `L²(Ω)`. -/
theorem exists_isWeakSolution_continuousOn_of_source [Nontrivial E] (hΩ : (Ω : Set E).Nonempty)
    (hT : T₀ < T₁) (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b) {f : ℝ × E → ℝ}
    {F : ℝ × E → E}
    (hf : MemLp (fun z ↦ f (timeShift T₀ z)) 2 (volume.restrict (timeCylinder 0 (T₁ - T₀) Ω)))
    (hF : MemLp (fun z ↦ F (timeShift T₀ z)) 2 (volume.restrict (timeCylinder 0 (T₁ - T₀) Ω)))
    {g : ℝ → StrongDual ℝ (H1Zero volume Ω ℝ)}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 (T₁ - T₀))))
    (hgf : ∀ᵐ t ∂volume.restrict (Ioo 0 (T₁ - T₀)), ∀ v : H1Zero volume Ω ℝ, g t v =
      ∫ x in Ω, (f (timeShift T₀ (t, x)) * (v : WkpSpace volume Ω 2 1 ℝ) x +
        weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x (F (timeShift T₀ (t, x)))))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ∃ (u : ℝ × E → ℝ) (Du : ℝ × E → E →L[ℝ] ℝ), IsWeakSolution T₀ T₁ Ω A b f F u Du ∧
      (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemWkpZero volume Ω 2 1 fun x ↦ u (t, x)) ∧
      ∃ uc : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)), ContinuousOn uc (Icc T₀ T₁) ∧
        uc T₀ = u₀ ∧ ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁),
          uc t =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ u (t, x) := by
  -- translation to the time interval `(0, T₁ − T₀)`
  obtain ⟨A', b', h1, h2, h3, h4, h5, h6, h7⟩ := hA.exists_stronglyMeasurable
  have hmS : Measurable (timeShift T₀ : ℝ × E → ℝ × E) :=
    (measurable_fst.add_const T₀).prodMk measurable_snd
  have hT' : 0 < T₁ - T₀ := sub_pos.2 hT
  obtain ⟨a, M, θ, γ, ha, hform⟩ := exists_parabolicForm hA.lam_pos (h1.comp_measurable hmS)
    (h2.comp_measurable hmS) (fun z ↦ h3 _) (fun z ↦ h4 _) (fun z ↦ h5 _) Ω
  obtain ⟨u, u', uc, hu, heq, hc, hae, h0⟩ := exists_path_of_source hΩ hT' ha hg u₀
  obtain ⟨U, DU, hU, hU0, hcU⟩ := exists_isWeakSolution_of_path_of_source hT'
    (IsEllipticCoeff.of_forall hA.lam_pos (h1.comp_measurable hmS) (h2.comp_measurable hmS)
      (fun z ↦ h3 _) (fun z ↦ h4 _) fun z ↦ h5 _) hf hF hform hgf hu heq hae
  obtain ⟨k1, k2, k3, k4⟩ := isWeakSolution_translate_path hU hU0 hc hcU
  exact ⟨_, _, k1.congr_coeff h6 h7, k2, _, k3, by simpa using h0, k4⟩

/-- **Existence for the Cauchy–Dirichlet problem**: let `A`, `b` be bounded measurable elliptic
coefficients on `(T₀, T₁) × Ω`. For every `f ∈ L²(Ω)` there is a weak solution `u` of
`∂ₜu − ∇·(A ∇u) + b·∇u = 0` with `u(t) ∈ H¹₀(Ω)` for almost every `t`, which is a continuous path in
`L²(Ω)` on `[T₀, T₁]` with `u(T₀) = f`. -/
theorem exists_isWeakSolution_continuousOn [Nontrivial E] (hΩ : (Ω : Set E).Nonempty)
    (hT : T₀ < T₁) (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b) {f : E → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set E))) :
    ∃ (u : ℝ × E → ℝ) (Du : ℝ × E → E →L[ℝ] ℝ), IsWeakSolution T₀ T₁ Ω A b 0 0 u Du ∧
      (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemWkpZero volume Ω 2 1 fun x ↦ u (t, x)) ∧
      ∃ uc : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)), ContinuousOn uc (Icc T₀ T₁) ∧
        uc T₀ = hf.toLp f ∧ ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁),
          uc t =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ u (t, x) := by
  exact exists_isWeakSolution_continuousOn_of_source hΩ hT hA (f := 0) (F := 0) (g := fun _ ↦ 0)
    .zero' .zero' (.of_bound aestronglyMeasurable_const 0 (.of_forall fun _ ↦ norm_zero.le))
    (.of_forall fun t v ↦ by simp) _

/-- A function on the cylinder which is a continuous path in `L²(Ω)` has the value of the path as
its initial value at every time. -/
theorem hasInitialValue_of_continuousOn {u : ℝ × E → ℝ}
    {uc : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))} (hc : ContinuousOn uc (Icc T₀ T₁))
    (hae : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁),
      uc t =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ u (t, x)) {s : ℝ} (hs : s ∈ Ico T₀ T₁)
    {f : E → ℝ} (hf : uc s =ᵐ[volume.restrict (Ω : Set E)] f) : HasInitialValue s T₁ Ω u f := by
  have h1 : Tendsto (fun t ↦ edist (uc t) (uc s)) (𝓝[Icc T₀ T₁] s) (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 (hc s ⟨hs.1, hs.2.le⟩)
  have hle : 𝓝 s ⊓ ae (volume.restrict (Ioo s T₁)) ≤ 𝓝[Icc T₀ T₁] s :=
    inf_le_inf le_rfl (le_principal_iff.2 (mem_of_superset (ae_restrict_mem measurableSet_Ioo)
      fun t ht ↦ ⟨hs.1.trans ht.1.le, ht.2.le⟩))
  refine (h1.mono_left hle).congr' ?_
  refine (inf_le_right : 𝓝 s ⊓ ae (volume.restrict (Ioo s T₁)) ≤ _) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hs.1) hae] with t k1
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae (k1.sub hf)

/-- **Existence for the Cauchy–Dirichlet problem**, with the initial value as a limit in
`L²(Ω)`. -/
theorem exists_isWeakSolution_hasInitialValue [Nontrivial E] (hΩ : (Ω : Set E).Nonempty)
    (hT : T₀ < T₁) (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b) {f : E → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set E))) :
    ∃ (u : ℝ × E → ℝ) (Du : ℝ × E → E →L[ℝ] ℝ), IsWeakSolution T₀ T₁ Ω A b 0 0 u Du ∧
      (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemWkpZero volume Ω 2 1 fun x ↦ u (t, x)) ∧
      HasInitialValue T₀ T₁ Ω u f := by
  obtain ⟨u, Du, hu, hu0, uc, hc, hc0, hae⟩ := exists_isWeakSolution_continuousOn hΩ hT hA hf
  exact ⟨u, Du, hu, hu0, hasInitialValue_of_continuousOn hc hae (left_mem_Ico.2 hT)
    (hc0 ▸ hf.coeFn_toLp)⟩

end EllipticRegularity.Parabolic
