import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.EnergySource

/-!
# The second-order operator `tr(A D²u)`

The operator in non-divergence form is `tr(A D²u) = ∑ a_ij ∂_i ∂_j u`. For a constant matrix `A` it
is also the operator `∇·(A ∇u)` in divergence form, so that the theory of weak solutions applies.

## Main definitions

* `hessianTrace A B`: the number `tr(A B) = ∑_i B(e_i, A e_i)` for a bilinear form `B`.

## Main results

* `hessianTrace_eq_sum`: the trace in any orthonormal basis.
* `abs_hessianTrace_le`: `|tr(A B)| ≤ n ‖A‖ ‖B‖`.
* `isWeakSolution_of_contDiffOn`: a `C²` function is a weak solution of
  `−∇·(A₀ ∇u) = −tr(A₀ D²u)`.
* `IsWeakSolution.sub_of_const`: the difference of two weak solutions.
-/

open MeasureTheory TopologicalSpace Set Module
open scoped ENNReal Distributions

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace `tr(A B) = ∑_i B(e_i, A e_i)` of a matrix `A` and a bilinear form `B`. For the second
differential `B = D²u` this is the operator `∑ a_ij ∂_i ∂_j u`. -/
def hessianTrace (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  ∑ i, B (stdOrthonormalBasis ℝ E i) (A (stdOrthonormalBasis ℝ E i))

/-- The trace in any orthonormal basis. -/
theorem hessianTrace_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) : hessianTrace A B = ∑ i, B (b i) (A (b i)) := by
  set e := stdOrthonormalBasis ℝ E
  have h1 : ∀ i, B (e i) (A (e i)) = ∑ j, ∑ k, inner ℝ (b j) (e i) * inner ℝ (b k) (e i) *
      B (b j) (A (b k)) := fun i ↦ by
    conv_lhs => rw [← b.sum_repr' (e i)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hessianTrace, Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  classical
  have h2 : ∀ k, ∑ i, inner ℝ (b j) (e i) * inner ℝ (b k) (e i) * B (b j) (A (b k)) =
      (if j = k then 1 else 0) * B (b j) (A (b k)) := fun k ↦ by
    rw [← Finset.sum_mul]
    congr 1
    calc ∑ i, inner ℝ (b j) (e i) * inner ℝ (b k) (e i) =
          ∑ i, inner ℝ (b j) (e i) * inner ℝ (e i) (b k) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b k)]
      _ = inner ℝ (b j) (b k) := e.sum_inner_mul_inner _ _
      _ = _ := b.inner_eq_ite j k
  rw [Finset.sum_congr rfl fun k _ ↦ h2 k]
  simp

/-- The trace is additive in the bilinear form. -/
theorem hessianTrace_add (A : E →L[ℝ] E) (B B' : E →L[ℝ] E →L[ℝ] ℝ) :
    hessianTrace A (B + B') = hessianTrace A B + hessianTrace A B' := by
  simp only [hessianTrace, add_apply, Finset.sum_add_distrib]

/-- The trace of a difference of bilinear forms. -/
theorem hessianTrace_sub (A : E →L[ℝ] E) (B B' : E →L[ℝ] E →L[ℝ] ℝ) :
    hessianTrace A (B - B') = hessianTrace A B - hessianTrace A B' := by
  simp only [hessianTrace, sub_apply, Finset.sum_sub_distrib]

/-- The trace is homogeneous in the bilinear form. -/
theorem hessianTrace_smul (A : E →L[ℝ] E) (a : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    hessianTrace A (a • B) = a * hessianTrace A B := by
  simp only [hessianTrace, smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The trace is additive in the matrix. -/
theorem hessianTrace_sub_left (A A' : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    hessianTrace (A - A') B = hessianTrace A B - hessianTrace A' B := by
  simp only [hessianTrace, sub_apply, map_sub, Finset.sum_sub_distrib]

/-- The bound `|tr(A B)| ≤ n ‖A‖ ‖B‖`, where `n` is the dimension. -/
theorem abs_hessianTrace_le (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    |hessianTrace A B| ≤ finrank ℝ E * (‖A‖ * ‖B‖) := by
  set e := stdOrthonormalBasis ℝ E
  calc |hessianTrace A B| ≤ ∑ i, |B (e i) (A (e i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (finrank ℝ E), ‖A‖ * ‖B‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := B.le_opNorm₂ (e i) (A (e i))
        have h2 := A.le_opNorm (e i)
        rw [e.norm_eq_one, mul_one] at h1 h2
        calc |B (e i) (A (e i))| ≤ ‖B‖ * ‖A (e i)‖ := h1
          _ ≤ ‖B‖ * ‖A‖ := by gcongr
          _ = _ := mul_comm _ _
    _ = _ := by simp

/-- The trace of an elliptic matrix with the scalar product. -/
theorem le_hessianTrace_innerSL {lam : ℝ} {A : E →L[ℝ] E}
    (hA : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) :
    finrank ℝ E * lam ≤ hessianTrace A (innerSL ℝ) := by
  set e := stdOrthonormalBasis ℝ E
  calc finrank ℝ E * lam = ∑ _i : Fin (finrank ℝ E), lam := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
        have h1 := hA (e i)
        rw [e.norm_eq_one, one_pow, mul_one, real_inner_comm] at h1
        exact h1

/-- The trace in the basis which diagonalizes the symmetric part of `A`. -/
theorem hessianTrace_eq_sum_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {A : E →L[ℝ] E} {m : ι → ℝ}
    (hb : ∀ i j, inner ℝ (A (b j)) (b i) + inner ℝ (A (b i)) (b j) = if i = j then 2 * m i else 0)
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v w, B v w = B w v) :
    hessianTrace A B = ∑ i, m i * B (b i) (b i) := by
  have h1 : ∀ i, B (b i) (A (b i)) = ∑ j, inner ℝ (A (b i)) (b j) * B (b i) (b j) := fun i ↦ by
    conv_lhs => rw [← b.sum_repr' (A (b i))]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
  have h2 : hessianTrace A B = ∑ i, ∑ j, inner ℝ (A (b i)) (b j) * B (b i) (b j) := by
    rw [hessianTrace_eq_sum b]
    exact Finset.sum_congr rfl fun i _ ↦ h1 i
  have h3 : hessianTrace A B = ∑ i, ∑ j, inner ℝ (A (b j)) (b i) * B (b i) (b j) := by
    rw [h2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hB]
  have h4 : 2 * hessianTrace A B = 2 * ∑ i, m i * B (b i) (b i) := by
    calc 2 * hessianTrace A B = ∑ i, ∑ j,
          (inner ℝ (A (b j)) (b i) + inner ℝ (A (b i)) (b j)) * B (b i) (b j) := by
          simp only [add_mul, Finset.sum_add_distrib]
          rw [← h2, ← h3, two_mul]
      _ = _ := by
          simp only [hb, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.mul_sum, mul_assoc]
  linarith

/-- The vector which represents a linear form, as a continuous linear map. -/
def dualVector (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (E →L[ℝ] ℝ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := (InnerProductSpace.toDual ℝ E).symm
      map_add' := map_add _
      map_smul' := fun a l ↦ by simp }

/-- The value of `dualVector`. -/
theorem dualVector_apply (l : E →L[ℝ] ℝ) :
    dualVector E l = (InnerProductSpace.toDual ℝ E).symm l := rfl

/-- The divergence of `A ∇u` for a constant matrix, in terms of the symmetric form `B = D²u`. -/
theorem sum_inner_dualVector_eq_hessianTrace (A : E →L[ℝ] E) {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ v w, B v w = B w v) :
    ∑ i, inner ℝ (stdOrthonormalBasis ℝ E i) (A (dualVector E (B (stdOrthonormalBasis ℝ E i)))) =
      hessianTrace A B := by
  set e := stdOrthonormalBasis ℝ E with he
  have h1 : ∀ i, inner ℝ (e i) (A (dualVector E (B (e i)))) =
      ∑ j, inner ℝ (e i) (A (e j)) * B (e i) (e j) := fun i ↦ by
    rw [dualVector_apply]
    conv_lhs => rw [← e.sum_repr' ((InnerProductSpace.toDual ℝ E).symm (B (e i)))]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, mul_comm]
  have h2 : ∀ j, B (e j) (A (e j)) = ∑ i, inner ℝ (e i) (A (e j)) * B (e i) (e j) := fun j ↦ by
    conv_lhs => rw [← e.sum_repr' (A (e j))]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hB (e j)]
  rw [hessianTrace, Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm]
  exact (Finset.sum_congr rfl fun j _ ↦ h2 j).symm

variable [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- **From the non-divergence form to the divergence form.** For a constant matrix `A₀`, a function
`u ∈ C²(Ω) ∩ H¹(Ω)` is a weak solution of `−∇·(A₀ ∇u) = −tr(A₀ D²u)`. -/
theorem isWeakSolution_of_contDiffOn {u : E → ℝ} (A₀ : E →L[ℝ] E) (hu : ContDiffOn ℝ 2 u Ω)
    (hm : MemWkp volume Ω 2 1 u) :
    IsWeakSolution Ω (fun _ ↦ A₀) 0 (fun x ↦ -hessianTrace A₀ (fderiv ℝ (fderiv ℝ u) x)) 0 u := by
  refine ⟨hm, fun φ ↦ ?_⟩
  set e := stdOrthonormalBasis ℝ E with he
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen Ω.isOpen (by norm_num)
  -- the components of the flux
  set T : Fin (finrank ℝ E) → (E →L[ℝ] ℝ) →L[ℝ] ℝ := fun i ↦
    (innerSL ℝ (e i)).comp (A₀.comp (dualVector E)) with hT
  have hTa : ∀ i l, T i l = inner ℝ (e i) (A₀ ((InnerProductSpace.toDual ℝ E).symm l)) :=
    fun _ _ ↦ rfl
  have hg : ∀ i, ContDiffOn ℝ 1 (fun x ↦ T i (fderiv ℝ u x)) Ω := fun i ↦
    (T i).contDiff.comp_contDiffOn hu1
  have hDg : ∀ i, ∀ x ∈ Ω, fderiv ℝ (fun x ↦ T i (fderiv ℝ u x)) x (e i) =
      T i (fderiv ℝ (fderiv ℝ u) x (e i)) := fun i x hx ↦ by
    have h1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    exact congrArg (fun L ↦ L (e i)) ((T i).hasFDerivAt.comp x h1.hasFDerivAt).fderiv
  have hibp : ∀ i, ∫ x in Ω, fderiv ℝ φ x (e i) * T i (fderiv ℝ u x) =
      -∫ x in Ω, φ x * fderiv ℝ (fun x ↦ T i (fderiv ℝ u x)) x (e i) := fun i ↦
    ((hasWeakFDeriv_of_contDiffOn (μ := volume) (hg i)).2 (e i)).2.2 φ
  have hsum : ∀ x ∈ Ω, ∑ i, T i (fderiv ℝ (fderiv ℝ u) x (e i)) =
      hessianTrace A₀ (fderiv ℝ (fderiv ℝ u) x) := fun x hx ↦ by
    exact sum_inner_dualVector_eq_hessianTrace A₀ fun v w ↦
      ((hu.contDiffAt (Ω.isOpen.mem_nhds hx)).isSymmSndFDerivAt (by simp)) v w
  have i1 : ∀ i, Integrable (fun x ↦ fderiv ℝ φ x (e i) * T i (fderiv ℝ u x))
      (volume.restrict (Ω : Set E)) := fun i ↦
    (integrable_fderiv_testFunction_smul (μ := volume) φ (e i)
      ((hg i).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)).restrict
  have i2 : ∀ i, Integrable (fun x ↦ φ x * fderiv ℝ (fun x ↦ T i (fderiv ℝ u x)) x (e i))
      (volume.restrict (Ω : Set E)) := fun i ↦
    (TestFunction.integrable_smul (μ := volume) φ
      ((hasWeakFDeriv_of_contDiffOn (μ := volume) (hg i)).2 (e i)).2.1).restrict
  have h1 : weakForm Ω (fun _ ↦ A₀) 0 u φ =
      ∑ i, ∫ x in Ω, fderiv ℝ φ x (e i) * T i (fderiv ℝ u x) := by
    rw [← integral_finsetSum _ fun i _ ↦ i1 i, weakForm]
    refine integral_congr_ae ?_
    filter_upwards [(hasWeakFDeriv_of_contDiffOn (μ := volume)
      (hu.of_le one_le_two)).weakFDeriv_ae_eq] with x hx
    simp only [weakGrad, hx, Pi.zero_apply, map_zero, zero_mul, add_zero]
    conv_lhs => rw [← e.sum_repr' (A₀ ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x)))]
    simp only [map_sum, map_smul, smul_eq_mul, hTa]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1, Finset.sum_congr rfl fun i _ ↦ hibp i, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun i _ ↦ i2 i, ← integral_neg, dataForm]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
  simp only [Pi.zero_apply, map_zero, add_zero]
  rw [← Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hDg i x hx, hsum x hx]
  ring

/-- **The difference of two weak solutions** of equations with the same constant matrix. -/
theorem IsWeakSolution.sub_of_const {A₀ : E →L[ℝ] E} {f g u v : E → ℝ}
    (hu : IsWeakSolution Ω (fun _ ↦ A₀) 0 f 0 u) (hv : IsWeakSolution Ω (fun _ ↦ A₀) 0 g 0 v)
    (hf : LocallyIntegrableOn f Ω) (hg : LocallyIntegrableOn g Ω) :
    IsWeakSolution Ω (fun _ ↦ A₀) 0 (f - g) 0 (u - v) := by
  refine ⟨hu.1.sub hv.1, fun φ ↦ ?_⟩
  have hDφ : MemLp (fderiv ℝ φ) 2 (volume.restrict (Ω : Set E)) :=
    ((φ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv ℝ)).restrict _
  have hflux {w : E → ℝ} (hw : MemWkp volume Ω 2 1 w) :
      Integrable (fun x ↦ fderiv ℝ φ x (A₀ (weakGrad Ω w x)))
        (volume.restrict (Ω : Set E)) := by
    have h1 : MemLp (weakFDeriv volume Ω w) 2 (volume.restrict (Ω : Set E)) :=
      hw.memLp_weakFDeriv le_rfl
    have h2 : MemLp (fun x ↦ A₀ (weakGrad Ω w x)) 2 (volume.restrict (Ω : Set E)) :=
      (A₀.comp (dualVector E)).comp_memLp' h1
    exact memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hDφ h2)
  have hint {k : E → ℝ} (hk : LocallyIntegrableOn k Ω) :
      Integrable (fun x ↦ k x * φ x) (volume.restrict (Ω : Set E)) :=
    ((TestFunction.integrable_smul (μ := volume) φ hk).restrict (s := (Ω : Set E))).congr
      (ae_of_all _ fun x ↦ mul_comm (φ x) (k x))
  have h1 := hu.2 φ
  have h2 := hv.2 φ
  simp only [weakForm, dataForm, Pi.zero_apply, map_zero, zero_mul, add_zero] at h1 h2 ⊢
  have h3 : ∫ x in Ω, (f - g) x * φ x = (∫ x in Ω, f x * φ x) - ∫ x in Ω, g x * φ x := by
    rw [← integral_sub (hint hf) (hint hg)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ sub_mul (f x) (g x) (φ x))
  rw [h3, ← h1, ← h2, ← integral_sub (hflux hu.1) (hflux hv.1)]
  refine integral_congr_ae ?_
  filter_upwards [((hu.1.hasWeakFDeriv_weakFDeriv le_rfl).sub
    (hv.1.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq] with x hx
  have hx' : weakFDeriv volume Ω (u - v) x = weakFDeriv volume Ω u x - weakFDeriv volume Ω v x := hx
  simp only [weakGrad, hx', map_sub]

end EllipticRegularity
