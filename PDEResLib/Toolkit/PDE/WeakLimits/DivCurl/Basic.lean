import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Dual.Characterization

/-!
# Divergence and curl of `L²` vector fields in `H⁻¹`

Let `E` be a finite-dimensional real inner-product space and `Ω ⊆ E` open. The divergence and the
curl of a field `w ∈ L²(Ω; E)` are distributions in `H⁻¹(Ω)`. This file defines them as continuous
linear maps `L²(Ω; E) → H⁻¹(Ω)`, from the distributional derivative `PDEResLib.H1Neg.lineDeriv`.

## Main definitions

* `PDEResLib.lpInner c`: the component `w ↦ ⟪c, w⟫` of a field of `L²`.
* `PDEResLib.H1Neg.divergence μ Ω`: the divergence `div w = Σᵢ ∂ᵢ wᵢ`.
* `PDEResLib.H1Neg.curl μ Ω a c`: the component `∂_a ⟪c, u⟫ - ∂_c ⟪a, u⟫` of the curl, for
  `a, c : E`. For `a = eᵢ`, `c = eⱼ` it is `∂ᵢ uⱼ - ∂ⱼ uᵢ`. No dimension is singled out.

## Main results

* `PDEResLib.H1Neg.divergence_apply`: `⟨div w, v⟩ = -∫_Ω Dv(x) (w x)` for `v ∈ H¹₀(Ω)`; in
  particular the divergence does not depend on the basis used in the definition.
* `PDEResLib.H1Neg.curl_apply`: `⟨curl_{a,c} u, v⟩ = -∫_Ω Dv(x) (⟪c, u⟫ a - ⟪a, u⟫ c)`.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Components of a field -/

section Component

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

variable (ν) in
/-- The component `w ↦ ⟪c, w⟫` of a field `w ∈ L²`, as a continuous linear map. -/
def lpInner (c : E) : Lp E 2 ν →L[ℝ] Lp ℝ 2 ν :=
  (innerSL ℝ c).compLpL 2 ν

/-- `lpInner c w` is a.e. `x ↦ ⟪c, w x⟫`. -/
theorem coeFn_lpInner (c : E) (w : Lp E 2 ν) : lpInner ν c w =ᵐ[ν] fun x ↦ ⟪c, w x⟫ :=
  (innerSL ℝ c).coeFn_compLp w

/-- The `L²` inner product of fields is the sum of those of the components in an orthonormal
basis. -/
theorem inner_eq_sum_lpInner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u w : Lp E 2 ν) : ⟪u, w⟫ = ∑ i, ⟪lpInner ν (b i) u, lpInner ν (b i) w⟫ := by
  simp_rw [L2.inner_def]
  let U (i : ι) : Lp ℝ 2 ν := lpInner ν (b i) u
  let W (i : ι) : Lp ℝ 2 ν := lpInner ν (b i) w
  change (∫ x, ⟪u x, w x⟫ ∂ν) = ∑ i, ∫ x, ⟪U i x, W i x⟫ ∂ν
  rw [← integral_finsetSum Finset.univ (f := fun i x ↦ ⟪U i x, W i x⟫)
    fun i _ ↦ L2.integrable_inner (U i) (W i)]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i ↦ coeFn_lpInner (b i) u,
    ae_all_iff.2 fun i ↦ coeFn_lpInner (b i) w] with x hu hw
  simp only [U, W, hu, hw, RCLike.inner_apply, conj_trivial]
  rw [← b.sum_inner_mul_inner (u x) (w x)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) (u x), mul_comm]

end Component

namespace H1Neg

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}

variable (μ Ω) in
/-- The **divergence** `div w = Σᵢ ∂ᵢ wᵢ ∈ H⁻¹(Ω)` of a field `w ∈ L²(Ω; E)`. By
`PDEResLib.H1Neg.divergence_apply` it does not depend on the basis. -/
def divergence : Lp E 2 (μ.restrict Ω) →L[ℝ] H1Neg μ Ω ℝ :=
  ∑ i, (lineDeriv μ Ω ℝ (stdOrthonormalBasis ℝ E i)).comp
    (lpInner (μ.restrict Ω) (stdOrthonormalBasis ℝ E i))

variable (μ Ω) in
/-- The **component of the curl** `∂_a ⟪c, u⟫ - ∂_c ⟪a, u⟫ ∈ H⁻¹(Ω)` of a field `u ∈ L²(Ω; E)`,
for `a, c : E`. -/
def curl (a c : E) : Lp E 2 (μ.restrict Ω) →L[ℝ] H1Neg μ Ω ℝ :=
  (lineDeriv μ Ω ℝ a).comp (lpInner (μ.restrict Ω) c) -
    (lineDeriv μ Ω ℝ c).comp (lpInner (μ.restrict Ω) a)

/-- The curl as a difference of distributional derivatives of the components. -/
theorem curl_eq_sub (a c : E) (u : Lp E 2 (μ.restrict Ω)) :
    curl μ Ω a c u = lineDeriv μ Ω ℝ a (lpInner (μ.restrict Ω) c u) -
      lineDeriv μ Ω ℝ c (lpInner (μ.restrict Ω) a u) :=
  rfl

/-- The distributional derivative of a component:
`⟨∂_a ⟪c, w⟫, v⟩ = -∫_Ω ⟪c, w x⟫ Dv(x) a`. -/
theorem lineDeriv_lpInner_apply (a c : E) (w : Lp E 2 (μ.restrict Ω)) (v : H1Zero μ Ω ℝ) :
    lineDeriv μ Ω ℝ a (lpInner (μ.restrict Ω) c w) v =
      -∫ x in Ω, ⟪c, w x⟫ * weakFDeriv μ Ω (v : WkpSpace μ Ω 2 1 ℝ) x a ∂μ := by
  rw [lineDeriv_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpInner c w] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- `x ↦ ⟪c, w x⟫ Dv(x) a` is integrable for `w ∈ L²(Ω; E)` and `v ∈ H¹₀(Ω)`. -/
theorem integrable_inner_mul_weakFDeriv (a c : E) (w : Lp E 2 (μ.restrict Ω))
    (v : H1Zero μ Ω ℝ) : Integrable (fun x ↦ ⟪c, w x⟫ *
      weakFDeriv μ Ω (v : WkpSpace μ Ω 2 1 ℝ) x a) (μ.restrict Ω) :=
  ((innerSL ℝ c).comp_memLp' (Lp.memLp w)).integrable_mul
    ((ContinuousLinearMap.apply ℝ ℝ a).comp_memLp'
      ((v : WkpSpace μ Ω 2 1 ℝ).memWkp.memLp_weakFDeriv le_rfl))

/-- `Σᵢ ⟨∂ᵢ wᵢ, v⟩ = -∫_Ω Dv(x) (w x)` in an orthonormal basis. -/
private theorem sum_lineDeriv_lpInner_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (w : Lp E 2 (μ.restrict Ω)) (v : H1Zero μ Ω ℝ) :
    (∑ i, lineDeriv μ Ω ℝ (b i) (lpInner (μ.restrict Ω) (b i) w)) v =
      -∫ x in Ω, weakFDeriv μ Ω (v : WkpSpace μ Ω 2 1 ℝ) x (w x) ∂μ := by
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [lineDeriv_lpInner_apply]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _
    fun i _ ↦ integrable_inner_mul_weakFDeriv _ _ w v]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  conv_rhs => rw [← b.sum_repr (w x)]
  simp only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply]

/-- **The divergence, basis-free**: `⟨div w, v⟩ = -∫_Ω Dv(x) (w x)` for `v ∈ H¹₀(Ω)`. -/
theorem divergence_apply (w : Lp E 2 (μ.restrict Ω)) (v : H1Zero μ Ω ℝ) :
    divergence μ Ω w v =
      -∫ x in Ω, weakFDeriv μ Ω (v : WkpSpace μ Ω 2 1 ℝ) x (w x) ∂μ := by
  rw [divergence, FunLike.coe_sum, Finset.sum_apply]
  exact sum_lineDeriv_lpInner_apply (stdOrthonormalBasis ℝ E) w v

/-- The divergence as the sum of the distributional derivatives of the components in any
orthonormal basis. -/
theorem divergence_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (w : Lp E 2 (μ.restrict Ω)) :
    divergence μ Ω w = ∑ i, lineDeriv μ Ω ℝ (b i) (lpInner (μ.restrict Ω) (b i) w) := by
  ext v
  rw [divergence_apply, sum_lineDeriv_lpInner_apply]

/-- **The curl, integral form**:
`⟨∂_a ⟪c, u⟫ - ∂_c ⟪a, u⟫, v⟩ = -∫_Ω Dv(x) (⟪c, u x⟫ a - ⟪a, u x⟫ c)` for `v ∈ H¹₀(Ω)`. -/
theorem curl_apply (a c : E) (u : Lp E 2 (μ.restrict Ω)) (v : H1Zero μ Ω ℝ) :
    curl μ Ω a c u v = -∫ x in Ω, weakFDeriv μ Ω (v : WkpSpace μ Ω 2 1 ℝ) x
      (⟪c, u x⟫ • a - ⟪a, u x⟫ • c) ∂μ := by
  rw [curl_eq_sub, sub_apply, lineDeriv_lpInner_apply, lineDeriv_lpInner_apply,
    neg_sub_neg, ← neg_sub, ← integral_sub (integrable_inner_mul_weakFDeriv _ _ u v)
      (integrable_inner_mul_weakFDeriv _ _ u v)]
  simp only [map_sub, map_smul, smul_eq_mul]

end H1Neg

end PDEResLib
