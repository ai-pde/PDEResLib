import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The boundary-flattening map `Φ(x) = (x' − x⁰', x_d − γ(x'))`

For the boundary regularity theory of elliptic equations one straightens a `C²` boundary portion
`{x_d = γ(x')}` by the map
`Φ(x', x_d) = (x' − (x⁰)', x_d − γ(x'))`, with inverse `Ψ(y', y_d) = (y' + (x⁰)', y_d + γ(y' +
(x⁰)'))` (Evans §6.3.2; source of Problem 1362). We model `ℝᵈ = Fin (n + 1) → ℝ` with `x' = Fin.init
x` and `x_d = x (Fin.last n)`.

* `Flattening.flatten x0 γ`, `Flattening.flattenInv x0 γ` — the maps `Φ`, `Ψ`; they are mutually
  inverse (`flattenInv_flatten`, `flatten_flattenInv`), bijective, and `C^k` whenever `γ` is
  (`contDiff_flatten`, `contDiff_flattenInv`).
* `Flattening.shearCLM ℓ` — the linear map `h ↦ (h', h_d − ℓ(h'))`; `DΦ(x) = shearCLM (Dγ(x'))`
  (`hasFDerivAt_flatten`). Its matrix (rows `∂Φ^k/∂x_i`) is `Flattening.shearMatrix ℓ`, the
  block-triangular matrix `[[I, 0], [−∇γ, 1]]` of the source's (4).
* **`|det DΦ| = 1`**: `det_shearCLM`, `det_shearMatrix`, `abs_det_fderiv_flatten`
  (block-triangular determinant).
* **`Φ` preserves Lebesgue measure**: `measurePreserving_flatten` (change of variables with
  `|det DΦ| = 1`) and the transformed-integral formula `integral_comp_flatten`.
* **Uniform ellipticity is preserved** under `A ↦ M A Mᵀ` (the source's (R), (11)–(12)):
  `dotProduct_conj_mulVec_ge` — if `ζ·Aζ ≥ θ|ζ|²` and `|Mᵀξ|² ≥ c|ξ|²` then
  `ξ·(M A Mᵀ)ξ ≥ θ c |ξ|²`; for the concrete Jacobian `|DΦᵀξ|² ≥ |ξ|²/(2|∇γ|² + 2)`
  (`dotProduct_vecMul_shearMatrix_ge`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Flattening

variable {n : ℕ}

/-- `ℝᵈ` with `d = n + 1`, the last coordinate playing the role of `x_d`. -/
abbrev E (n : ℕ) := Fin (n + 1) → ℝ

/-- The flattening map `Φ(x) = (x' − (x⁰)', x_d − γ(x'))`. -/
noncomputable def flatten (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (x : E n) : E n :=
  fun i ↦ if i = Fin.last n then x (Fin.last n) - γ (Fin.init x) else x i - x0 i

/-- The inverse map `Ψ(y) = (y' + (x⁰)', y_d + γ(y' + (x⁰)'))`. -/
noncomputable def flattenInv (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (y : E n) : E n :=
  fun i ↦ if i = Fin.last n then y (Fin.last n) +
    γ (fun j ↦ y (Fin.castSucc j) + x0 (Fin.castSucc j))
    else y i + x0 i

/-- The last coordinate of the flattened point is the height above the graph. -/
theorem flatten_last (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (x : E n) :
    flatten x0 γ x (Fin.last n) = x (Fin.last n) - γ (Fin.init x) := by
  simp [flatten]

/-- The other coordinates of the flattened point are translated by those of `x₀`. -/
theorem flatten_castSucc (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (x : E n) (j : Fin n) :
    flatten x0 γ x (Fin.castSucc j) = x (Fin.castSucc j) - x0 (Fin.castSucc j) := by
  simp [flatten, (Fin.castSucc_lt_last j).ne]

/-- The horizontal part of the flattened point is translated by that of `x₀`. -/
theorem init_flatten (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (x : E n) :
    Fin.init (flatten x0 γ x) = Fin.init x - Fin.init x0 := by
  funext j
  simp [Fin.init, flatten_castSucc]

/-- The inverse flattening map is a left inverse. -/
theorem flattenInv_flatten (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (x : E n) :
    flattenInv x0 γ (flatten x0 γ x) = x := by
  funext i
  by_cases hi : i = Fin.last n
  · subst hi
    simp only [flattenInv, ite_true, flatten_last]
    have : (fun j ↦ flatten x0 γ x (Fin.castSucc j) + x0 (Fin.castSucc j)) = Fin.init x := by
      funext j
      rw [flatten_castSucc]
      simp [Fin.init]
    rw [this]
    ring
  · simp only [flattenInv, flatten, hi, ite_false]
    ring

/-- The inverse flattening map is a right inverse. -/
theorem flatten_flattenInv (x0 : E n) (γ : (Fin n → ℝ) → ℝ) (y : E n) :
    flatten x0 γ (flattenInv x0 γ y) = y := by
  funext i
  by_cases hi : i = Fin.last n
  · subst hi
    simp only [flatten, ite_true]
    have h1 : flattenInv x0 γ y (Fin.last n) =
        y (Fin.last n) + γ (fun j ↦ y (Fin.castSucc j) + x0 (Fin.castSucc j)) := by
      simp [flattenInv]
    have h2 : Fin.init (flattenInv x0 γ y) = fun j ↦ y (Fin.castSucc j) + x0 (Fin.castSucc j) := by
      funext j
      simp [Fin.init, flattenInv, (Fin.castSucc_lt_last j).ne]
    rw [h1, h2]
    ring
  · simp only [flatten, flattenInv, hi, ite_false]
    ring

/-- The flattening map is bijective. -/
theorem flatten_bijective (x0 : E n) (γ : (Fin n → ℝ) → ℝ) : Function.Bijective (flatten x0 γ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨flattenInv x0 γ, flattenInv_flatten x0 γ, flatten_flattenInv x0 γ⟩

/-- The flattening map is injective. -/
theorem flatten_injective (x0 : E n) (γ : (Fin n → ℝ) → ℝ) : Function.Injective (flatten x0 γ) :=
  (flatten_bijective x0 γ).1

/-- The flattening map is surjective. -/
theorem flatten_surjective (x0 : E n) (γ : (Fin n → ℝ) → ℝ) :
    Function.Surjective (flatten x0 γ) :=
  (flatten_bijective x0 γ).2

/-! ### Regularity -/

/-- The linear projection `x ↦ x'` onto the first `n` coordinates. -/
noncomputable def initCLM (n : ℕ) : E n →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Fin.castSucc j)

/-- The map `initCLM` drops the last coordinate. -/
theorem initCLM_apply (x : E n) : initCLM n x = Fin.init x := rfl

/-- The flattening map is as smooth as the graph. -/
theorem contDiff_flatten {k : WithTop ℕ∞} (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ k γ) :
    ContDiff ℝ k (flatten x0 γ) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = Fin.last n
  · have : (fun x : E n ↦ flatten x0 γ x i) = fun x ↦ x (Fin.last n) - γ (initCLM n x) := by
      funext x
      simp [flatten, hi, initCLM_apply]
    rw [this]
    exact (contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.last n)).sub (hγ.comp (initCLM n).contDiff)
  · have : (fun x : E n ↦ flatten x0 γ x i) = fun x ↦ x i - x0 i := by
      funext x
      simp [flatten, hi]
    rw [this]
    exact (contDiff_apply ℝ (fun _ ↦ ℝ) i).sub contDiff_const

/-- The inverse flattening map is as smooth as the graph. -/
theorem contDiff_flattenInv {k : WithTop ℕ∞} (x0 : E n) {γ : (Fin n → ℝ) → ℝ}
    (hγ : ContDiff ℝ k γ) : ContDiff ℝ k (flattenInv x0 γ) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = Fin.last n
  · have : (fun y : E n ↦ flattenInv x0 γ y i) =
        fun y ↦ y (Fin.last n) + γ (initCLM n y + Fin.init x0) := by
      funext y
      simp only [flattenInv, hi, ite_true]
      congr 2
    rw [this]
    exact (contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.last n)).add
      (hγ.comp ((initCLM n).contDiff.add contDiff_const))
  · have : (fun y : E n ↦ flattenInv x0 γ y i) = fun y ↦ y i + x0 i := by
      funext y
      simp [flattenInv, hi]
    rw [this]
    exact (contDiff_apply ℝ (fun _ ↦ ℝ) i).add contDiff_const

/-- The flattening map of a continuous graph is continuous. -/
theorem continuous_flatten (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : Continuous γ) :
    Continuous (flatten x0 γ) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = Fin.last n
  · have : (fun x : E n ↦ flatten x0 γ x i) = fun x ↦ x (Fin.last n) - γ (Fin.init x) := by
      funext x
      simp [flatten, hi]
    rw [this]
    exact (continuous_apply _).sub (hγ.comp (initCLM n).continuous)
  · have : (fun x : E n ↦ flatten x0 γ x i) = fun x ↦ x i - x0 i := by
      funext x
      simp [flatten, hi]
    rw [this]
    exact (continuous_apply _).sub continuous_const

/-- The flattening map of a continuous graph is measurable. -/
theorem measurable_flatten (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : Continuous γ) :
    Measurable (flatten x0 γ) :=
  (continuous_flatten x0 hγ).measurable

/-- The inverse flattening map of a continuous graph is continuous. -/
theorem continuous_flattenInv (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : Continuous γ) :
    Continuous (flattenInv x0 γ) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = Fin.last n
  · have : (fun y : E n ↦ flattenInv x0 γ y i) =
        fun y ↦ y (Fin.last n) + γ (initCLM n y + Fin.init x0) := by
      funext y
      simp only [flattenInv, hi, ite_true]
      congr 2
    rw [this]
    exact (continuous_apply _).add (hγ.comp ((initCLM n).continuous.add continuous_const))
  · have : (fun y : E n ↦ flattenInv x0 γ y i) = fun y ↦ y i + x0 i := by
      funext y
      simp [flattenInv, hi]
    rw [this]
    exact (continuous_apply _).add continuous_const

/-- `Φ` as a measurable equivalence of `ℝᵈ` (inverse `Ψ`). -/
noncomputable def flattenEquiv (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : Continuous γ) :
    E n ≃ᵐ E n where
  toFun := flatten x0 γ
  invFun := flattenInv x0 γ
  left_inv := flattenInv_flatten x0 γ
  right_inv := flatten_flattenInv x0 γ
  measurable_toFun := (continuous_flatten x0 hγ).measurable
  measurable_invFun := (continuous_flattenInv x0 hγ).measurable

/-- The flattening equivalence has the values of the flattening map. -/
theorem flattenEquiv_apply (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : Continuous γ) (x : E n) :
    flattenEquiv x0 hγ x = flatten x0 γ x := rfl

/-! ### The derivative and its determinant -/

/-- The shear `h ↦ (h', h_d − ℓ(h'))`, the derivative of `Φ` when `ℓ = Dγ(x')`. -/
noncomputable def shearCLM (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) : E n →L[ℝ] E n :=
  ContinuousLinearMap.pi fun i ↦
    if i = Fin.last n then ContinuousLinearMap.proj (Fin.last n) - ℓ.comp (initCLM n)
    else ContinuousLinearMap.proj i

/-- Formula for the linear shear `h ↦ h - ℓ(h') e_n`. -/
theorem shearCLM_apply (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (h : E n) (i : Fin (n + 1)) :
    shearCLM ℓ h i = if i = Fin.last n then h (Fin.last n) - ℓ (Fin.init h) else h i := by
  simp only [shearCLM, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- `DΦ(x) = shearCLM (Dγ(x'))`. -/
theorem hasFDerivAt_flatten (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : Differentiable ℝ γ) (x : E n) :
    HasFDerivAt (flatten x0 γ) (shearCLM (fderiv ℝ γ (Fin.init x))) x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hproj : (ContinuousLinearMap.proj i).comp (shearCLM (fderiv ℝ γ (Fin.init x))) =
      if i = Fin.last n then ContinuousLinearMap.proj (Fin.last n) -
        (fderiv ℝ γ (Fin.init x)).comp (initCLM n) else ContinuousLinearMap.proj i := by
    simp only [shearCLM]
    rw [ContinuousLinearMap.proj_pi]
  rw [hproj]
  by_cases hi : i = Fin.last n
  · subst hi
    simp only [ite_true]
    have h1 : (fun x : E n ↦ flatten x0 γ x (Fin.last n)) =
        fun x ↦ x (Fin.last n) - γ (initCLM n x) := by
      funext x
      rw [flatten_last, initCLM_apply]
    rw [h1]
    have hγ' : HasFDerivAt γ (fderiv ℝ γ (Fin.init x)) (initCLM n x) :=
      (hγ _).hasFDerivAt
    exact (hasFDerivAt_apply (Fin.last n) x).sub (hγ'.comp x (initCLM n).hasFDerivAt)
  · simp only [hi, ite_false]
    have h1 : (fun x : E n ↦ flatten x0 γ x i) = fun x ↦ x i - x0 i := by
      funext x
      simp [flatten, hi]
    rw [h1]
    exact (hasFDerivAt_apply i x).sub_const _

/-- The Jacobian matrix of `Φ` (rows `∂Φ^k/∂x_i`): identity block, last row `(−∇γ, 1)`. -/
noncomputable def shearMatrix (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  LinearMap.toMatrix' (shearCLM ℓ : E n →ₗ[ℝ] E n)

/-- The Jacobian matrix is lower triangular with unit diagonal (the source's (4)). -/
theorem det_shearMatrix (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) : (shearMatrix ℓ).det = 1 := by
  have hlt : (shearMatrix ℓ).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    have hi : i ≠ Fin.last n := (hij'.trans_le (Fin.le_last j)).ne
    have hij'' : i ≠ j := hij'.ne
    simp only [shearMatrix, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, shearCLM_apply,
      hi, ite_false]
    simp [hij'']
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp only [shearMatrix, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, shearCLM_apply]
  by_cases hi : i = Fin.last n
  · subst hi
    have h0 : Fin.init (Pi.single (Fin.last n) (1 : ℝ) : E n) = 0 := by
      funext j
      simp [Fin.init, (Fin.castSucc_lt_last j).ne]
    simp [h0]
  · simp [hi]

/-- A shear has determinant `1`. -/
theorem det_shearCLM (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) : (shearCLM ℓ).det = 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  exact det_shearMatrix ℓ

/-- **`|det DΦ| = 1`.** -/
theorem abs_det_fderiv_flatten (x0 : E n) {γ : (Fin n → ℝ) → ℝ}
    (hγ : Differentiable ℝ γ) (x : E n) :
    |(fderiv ℝ (flatten x0 γ) x).det| = 1 := by
  rw [(hasFDerivAt_flatten x0 hγ x).fderiv, det_shearCLM, abs_one]

/-! ### `Φ` preserves Lebesgue measure -/

/-- **Change of variables with `|det DΦ| = 1`**: `∫⁻ y, g y = ∫⁻ x, g (Φ x)`. -/
theorem lintegral_comp_flatten (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : Differentiable ℝ γ)
    (g : E n → ENNReal) : ∫⁻ x, g (flatten x0 γ x) = ∫⁻ y, g y := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) MeasurableSet.univ
    (fun x _ ↦ (hasFDerivAt_flatten x0 hγ x).hasFDerivWithinAt)
    (flatten_injective x0 γ).injOn g
  rw [image_univ_of_surjective (flatten_surjective x0 γ), Measure.restrict_univ] at h
  rw [h]
  refine lintegral_congr fun x ↦ ?_
  rw [det_shearCLM, abs_one, ENNReal.ofReal_one, one_mul]

/-- **`Φ` preserves Lebesgue measure** (the source's "in particular"). -/
theorem measurePreserving_flatten (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ 1 γ) :
    MeasurePreserving (flatten x0 γ) volume volume := by
  refine ⟨measurable_flatten x0 hγ.continuous, ?_⟩
  ext s hs
  have hc := lintegral_comp_flatten x0 (hγ.differentiable one_ne_zero)
    (s.indicator (1 : E n → ENNReal))
  rw [Measure.map_apply (measurable_flatten x0 hγ.continuous) hs,
    ← lintegral_indicator_one (measurable_flatten x0 hγ.continuous hs),
    ← lintegral_indicator_one hs,
    ← hc]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : flatten x0 γ x ∈ s
  · simp [hx]
  · simp [hx]

/-- **Change of variables for Bochner integrals**: `∫ g(Φ(x)) dx = ∫ g(y) dy`. -/
theorem integral_comp_flatten (x0 : E n) {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ 1 γ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E n → F) :
    ∫ x, g (flatten x0 γ x) = ∫ y, g y := by
  have h : MeasurePreserving (flattenEquiv x0 hγ.continuous) volume volume :=
    measurePreserving_flatten x0 hγ
  exact h.integral_comp' g

/-! ### Uniform ellipticity is preserved by `A ↦ M A Mᵀ` -/

open Matrix in
/-- **Ellipticity transfer** (the source's (11)–(12)): if `ζ·Aζ ≥ θ|ζ|²` for all `ζ` and
`|Mᵀξ|² ≥ m²|ξ|²` for all `ξ`, then `A' = M A Mᵀ` (i.e. `a'^{kℓ} = Σᵢⱼ M_{ki} a^{ij} M_{ℓj}`)
satisfies `ξ·A'ξ ≥ θ m² |ξ|²`. Here `|ζ|² = ζ ⬝ᵥ ζ`. -/
theorem dotProduct_conj_mulVec_ge {ι : Type*} [Fintype ι] (A M : Matrix ι ι ℝ) {θ c : ℝ}
    (hθ : 0 ≤ θ)
    (hA : ∀ ζ : ι → ℝ, θ * (ζ ⬝ᵥ ζ) ≤ ζ ⬝ᵥ A *ᵥ ζ)
    (hM : ∀ ξ : ι → ℝ, c * (ξ ⬝ᵥ ξ) ≤ (Mᵀ *ᵥ ξ) ⬝ᵥ (Mᵀ *ᵥ ξ)) (ξ : ι → ℝ) :
    θ * c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (M * A * Mᵀ) *ᵥ ξ := by
  have h1 : ξ ⬝ᵥ (M * A * Mᵀ) *ᵥ ξ = (Mᵀ *ᵥ ξ) ⬝ᵥ A *ᵥ (Mᵀ *ᵥ ξ) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  rw [h1]
  calc θ * c * (ξ ⬝ᵥ ξ) = θ * (c * (ξ ⬝ᵥ ξ)) := by ring
    _ ≤ θ * ((Mᵀ *ᵥ ξ) ⬝ᵥ (Mᵀ *ᵥ ξ)) := mul_le_mul_of_nonneg_left (hM ξ) hθ
    _ ≤ (Mᵀ *ᵥ ξ) ⬝ᵥ A *ᵥ (Mᵀ *ᵥ ξ) := hA _

/-! ### The lower bound `|DΦᵀ ξ|² ≥ m² |ξ|²` for the shear matrix -/

/-- The standard basis vector `e_j` of `ℝᵈ`. -/
noncomputable def e (j : Fin (n + 1)) : E n := Pi.single j 1

/-- The coordinates of the standard basis vectors. -/
theorem e_apply (j k : Fin (n + 1)) : e j k = if k = j then (1 : ℝ) else 0 := by
  simp [e, Pi.single_apply]

open Matrix in
/-- The entries of the Jacobian matrix: `M k j = (Φ-shear of e_j)_k`. -/
theorem shearMatrix_apply' (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (k j : Fin (n + 1)) :
    shearMatrix ℓ k j = if k =
    Fin.last n then e j (Fin.last n) - ℓ (Fin.init (e j)) else e j k := by
  simp only [shearMatrix, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, shearCLM_apply]
  rfl

/-- The horizontal part of a horizontal basis vector. -/
theorem init_e_castSucc (j : Fin n) : Fin.init (e (Fin.castSucc j) : E n) = Pi.single j 1 := by
  funext k
  simp [Fin.init, e_apply, Pi.single_apply, Fin.castSucc_inj]

/-- The horizontal part of the last basis vector is zero. -/
theorem init_e_last : Fin.init (e (Fin.last n) : E n) = 0 := by
  funext k
  simp [Fin.init, e_apply, (Fin.castSucc_lt_last k).ne]

open Matrix in
/-- `DΦᵀ ξ = ξ ᵥ* M = (ξ' − ξ_d ∇γ, ξ_d)`. -/
theorem vecMul_shearMatrix (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (ξ : E n) :
    ξ ᵥ* shearMatrix ℓ =
      Fin.snoc (fun j ↦ ξ (Fin.castSucc j) - ξ (Fin.last n) * ℓ (Pi.single j 1))
      (ξ (Fin.last n)) := by
  funext j
  simp only [vecMul, dotProduct, Fin.sum_univ_castSucc, shearMatrix_apply']
  have hne : ∀ k : Fin n, (Fin.castSucc k = Fin.last n) = False := fun k ↦ by
    simp [(Fin.castSucc_lt_last k).ne]
  simp only [hne, ite_false, ite_true]
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · rw [Fin.snoc_last, init_e_last, map_zero, sub_zero, e_apply, ite_eq_left rfl, mul_one]
    have : ∀ k : Fin n, ξ (Fin.castSucc k) * e (Fin.last n) (Fin.castSucc k) = 0 := by
      intro k
      rw [e_apply, ite_eq_right (Fin.castSucc_lt_last k).ne, mul_zero]
    simp [this]
  · rw [Fin.snoc_castSucc, init_e_castSucc]
    have h1 : e (Fin.castSucc j') (Fin.last n) = 0 := by
      rw [e_apply, ite_eq_right (Fin.castSucc_lt_last j').ne']
    have h2 : ∀ k : Fin n, ξ (Fin.castSucc k) * e (Fin.castSucc j') (Fin.castSucc k)
        = if k = j' then ξ (Fin.castSucc j') else 0 := by
      intro k
      rw [e_apply]
      by_cases hk : k = j'
      · subst hk; simp
      · simp [Fin.castSucc_inj, hk]
    simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_sub, mul_neg]
    ring

open Matrix in
/-- `|DΦᵀ ξ|² ≥ |ξ|² / (2 |∇γ|² + 2)`, where `|∇γ|² = Σⱼ (∂ⱼγ)²`. -/
theorem dotProduct_vecMul_shearMatrix_ge (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (ξ : E n) :
    (1 / (2 * (∑ j : Fin n, ℓ (Pi.single j 1) ^ 2) + 2)) * (ξ ⬝ᵥ ξ) ≤
      (ξ ᵥ* shearMatrix ℓ) ⬝ᵥ (ξ ᵥ* shearMatrix ℓ) := by
  set L2 : ℝ := ∑ j : Fin n, ℓ (Pi.single j 1) ^ 2 with hL2
  have hL2nn : 0 ≤ L2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  set b : ℝ := ξ (Fin.last n) with hb
  rw [vecMul_shearMatrix]
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  -- pointwise: `ξⱼ² ≤ 2 (ξⱼ − b ℓⱼ)² + 2 b² ℓⱼ²`
  have hpt : ∀ j : Fin n, ξ (Fin.castSucc j) * ξ (Fin.castSucc j) ≤
      2 * ((ξ (Fin.castSucc j) - b * ℓ (Pi.single j 1)) *
        (ξ (Fin.castSucc j) - b * ℓ (Pi.single j 1))) + 2 * b ^ 2 * ℓ (Pi.single j 1) ^ 2 := by
    intro j
    nlinarith [sq_nonneg (ξ (Fin.castSucc j) - 2 * b * ℓ (Pi.single j 1))]
  have hsum : ∑ j : Fin n, ξ (Fin.castSucc j) * ξ (Fin.castSucc j) ≤
      2 * ∑ j : Fin n, (ξ (Fin.castSucc j) - b * ℓ (Pi.single j 1)) *
        (ξ (Fin.castSucc j) - b * ℓ (Pi.single j 1)) + 2 * b ^ 2 * L2 := by
    calc ∑ j : Fin n, ξ (Fin.castSucc j) * ξ (Fin.castSucc j)
        ≤ ∑ j : Fin n, (2 * ((ξ (Fin.castSucc j) - b * ℓ (Pi.single j 1)) *
            (ξ (Fin.castSucc j) - b * ℓ (Pi.single j 1))) + 2 * b ^ 2 * ℓ (Pi.single j 1) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hpt j
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  set S : ℝ := ∑ j : Fin n, (ξ (Fin.castSucc j) - b * ℓ (Pi.single j 1)) *
    (ξ (Fin.castSucc j) - b * ℓ (Pi.single j 1)) with hS
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hpos : 0 < 2 * L2 + 2 := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
  nlinarith [hsum, hSnn, sq_nonneg b, hL2nn]

end Flattening
