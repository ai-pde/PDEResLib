import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import PDE.Background.CalculusMeasureTheory.DivergenceTheorem.GeneralizedDivergence

/-!
# Coordinates on `EN m`: the bridge `ℝⁿ = EN m ≃ (Fin (m+1) → ℝ)`

The divergence-theorem framework (`GeneralizedDivergence`) models `ℝⁿ`, `n = m + 1`, as the
ℓ²-product `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`, while the Sobolev-space library
(`WkpU`, `HkU`, …) lives on the coordinate model `Fin d → ℝ`. This module provides the linear
coordinate chart identifying the two:

* `toPi m : EN m ≃L[ℝ] RN m` (`RN m = Fin (dN m : ℕ) → ℝ = Fin (m+1) → ℝ`, spelled through the
  positive natural `dN m = m + 1` so that the `WkpU`/`HkU` instances apply verbatim),
  `x = (x', xₙ) ↦ (x'₁, …, x'ₘ, xₙ)` (`Fin.snoc`), with the
  component formulas `toPi_apply_castSucc`, `toPi_apply_last` and the inverse `toPi_symm_apply`;
* `measurePreserving_toPi`, `measurePreserving_toPi_symm`: the chart carries Lebesgue measure to
  Lebesgue measure (it is the composition of the three measure-preserving identifications
  `WithLp.ofLp`, `PiLp.ofLp × id`, and `Fin.snoc`), hence `setIntegral_image_toPi`:
  `∫_{toPi '' s} F ∘ toPi⁻¹ = ∫_s F`;
* `enBasis m i = toPi⁻¹ (eᵢ)`: the standard orthonormal basis of `EN m` in these coordinates;
  `inner_enBasis : ⟪x, enBasis i⟫ = (toPi x) i`, `inner_eq_sum_toPi : ⟪x, y⟫ = Σᵢ (toPi x)ᵢ (toPi y)ᵢ`
  (so the chart is an isometry for the Euclidean structure of `EN m`, even though `Fin (m+1) → ℝ`
  carries the sup norm);
* calculus transport: `fderiv_comp_toPi_symm` identifies the coordinate partial derivatives of
  `u ∘ toPi⁻¹` with the directional derivatives of `u` along `enBasis`, and
  `inner_gradient_eq_sum`, `norm_gradient_sq_eq_sum` express `⟪∇u, ∇v⟫` and `‖∇u‖²` as sums of
  products of these partials; `contDiffOn_comp_toPi_symm`, `isOpen_image_toPi`,
  `isBounded_image_toPi` transport regularity and the domain.
-/

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

/-- The dimension `n = m + 1` as a positive natural number: the `d` of the Sobolev spaces
`WkpU d k p U hU`. -/
abbrev dN (m : ℕ) : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩

/-- The coordinate model `ℝⁿ = Fin n → ℝ` of the Sobolev layer, written with `n = (dN m : ℕ)` so
that the `WkpU`/`HkU` instances (which are stated for `Fin (d : ℕ+) → ℝ`) apply verbatim; it is
definitionally `Fin (m + 1) → ℝ`. -/
abbrev RN (m : ℕ) : Type := Fin ((dN m : ℕ+) : ℕ) → ℝ

theorem RN_eq (m : ℕ) : RN m = (Fin (m + 1) → ℝ) := rfl

/-! ### The coordinate chart -/

/-- The coordinate map `(x', xₙ) ↦ (x'₁, …, x'ₘ, xₙ)`, on the `Fin (m + 1)` spelling of `ℝⁿ`. -/
def toPiFun (x : EN m) : Fin (m + 1) → ℝ := Fin.snoc (fun j ↦ horiz x j) (vert x)

/-- The inverse coordinate map `y ↦ ((y₁, …, yₘ), yₙ)`. -/
def ofPiFun (y : Fin (m + 1) → ℝ) : EN m :=
  WithLp.toLp 2 (WithLp.toLp 2 (Fin.init y), y (Fin.last m))

theorem toPiFun_add (x y : EN m) : toPiFun (x + y) = toPiFun x + toPiFun y := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [toPiFun, Fin.snoc_last, vert]
  · simp [toPiFun, Fin.snoc_castSucc, horiz]

theorem toPiFun_smul (c : ℝ) (x : EN m) : toPiFun (c • x) = c • toPiFun x := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [toPiFun, Fin.snoc_last, vert]
  · simp [toPiFun, Fin.snoc_castSucc, horiz]

theorem ofPiFun_toPiFun (x : EN m) : ofPiFun (toPiFun x) = x := by
  simp only [ofPiFun, toPiFun, Fin.init_snoc, Fin.snoc_last]
  rw [← toLp_horiz_vert x]
  rfl

theorem toPiFun_ofPiFun (y : Fin (m + 1) → ℝ) : toPiFun (ofPiFun y) = y := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [toPiFun, ofPiFun, Fin.snoc_last, vert]
  · simp [toPiFun, ofPiFun, Fin.snoc_castSucc, horiz, Fin.init]

/-- The coordinate chart `EN m ≃ₗ RN m`, `(x', xₙ) ↦ (x'₁, …, x'ₘ, xₙ)`. -/
def toPiLinear (m : ℕ) : EN m ≃ₗ[ℝ] RN m where
  toFun x := toPiFun x
  invFun y := ofPiFun y
  map_add' x y := toPiFun_add x y
  map_smul' c x := toPiFun_smul c x
  left_inv x := ofPiFun_toPiFun x
  right_inv y := toPiFun_ofPiFun y

/-- The coordinate chart `EN m ≃L[ℝ] (Fin (m+1) → ℝ)` as a continuous linear equivalence. -/
def toPi (m : ℕ) : EN m ≃L[ℝ] RN m :=
  (toPiLinear m).toContinuousLinearEquiv

theorem toPi_apply (x : EN m) : toPi m x = toPiFun x := rfl

theorem toPi_apply_castSucc (x : EN m) (j : Fin m) :
    toPi m x (Fin.castSucc j) = horiz x j := by
  rw [toPi_apply, toPiFun, Fin.snoc_castSucc]

theorem toPi_apply_last (x : EN m) : toPi m x (Fin.last m) = vert x := by
  rw [toPi_apply, toPiFun, Fin.snoc_last]

theorem toPi_symm_apply (y : RN m) : (toPi m).symm y = ofPiFun y := rfl

theorem horiz_toPi_symm (y : RN m) (j : Fin m) :
    horiz ((toPi m).symm y) j = y (Fin.castSucc j) := rfl

theorem vert_toPi_symm (y : RN m) : vert ((toPi m).symm y) = y (Fin.last m) := rfl

/-- The chart as a measurable equivalence. -/
def toPiMeasurable (m : ℕ) : EN m ≃ᵐ RN m :=
  (toPi m).toHomeomorph.toMeasurableEquiv

@[simp] theorem toPiMeasurable_apply (x : EN m) : toPiMeasurable m x = toPi m x := rfl

@[simp] theorem toPiMeasurable_symm_apply (y : RN m) :
    (toPiMeasurable m).symm y = (toPi m).symm y := rfl

theorem measurableEmbedding_toPi : MeasurableEmbedding (toPi m) :=
  (toPiMeasurable m).measurableEmbedding

/-! ### Measure preservation -/

/-- The chart is the composition of `WithLp.ofLp`, `PiLp.ofLp × id` and `Fin.snoc` (the inverse
of `Fin.insertNth (Fin.last m)` after swapping the factors). -/
theorem toPi_eq_comp :
    ⇑(toPi m) =
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm ∘ Prod.swap)
        ∘ (Prod.map (WithLp.ofLp : EM m → Fin m → ℝ) (id : ℝ → ℝ))
        ∘ (WithLp.ofLp : EN m → EM m × ℝ) := by
  funext x
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Prod.swap, Prod.map, Fin.insertNth_last']
  rfl

/-- **The chart preserves Lebesgue measure.** -/
theorem measurePreserving_toPi : MeasurePreserving (toPi m) volume volume := by
  rw [toPi_eq_comp]
  have h1 : MeasurePreserving (WithLp.ofLp : EN m → EM m × ℝ) volume volume :=
    WithLp.volume_preserving_ofLp (EM m) ℝ
  have h2 : MeasurePreserving (Prod.map (WithLp.ofLp : EM m → Fin m → ℝ) (id : ℝ → ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (PiLp.volume_preserving_ofLp (Fin m)).prod (MeasurePreserving.id _)
  have h3 : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm ∘ Prod.swap)
      volume volume := by
    refine MeasurePreserving.comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm) ?_
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  exact h3.comp (h2.comp h1)

theorem measurePreserving_toPiMeasurable : MeasurePreserving (toPiMeasurable m) volume volume :=
  measurePreserving_toPi

theorem measurePreserving_toPi_symm : MeasurePreserving (toPi m).symm volume volume :=
  (measurePreserving_toPiMeasurable (m := m)).symm _

/-- Transport of set integrals along the chart: `∫_{toPi '' s} F ∘ toPi⁻¹ = ∫_s F`. -/
theorem setIntegral_image_toPi (F : EN m → ℝ) (s : Set (EN m)) :
    ∫ y in toPi m '' s, F ((toPi m).symm y) = ∫ x in s, F x := by
  rw [measurePreserving_toPi.setIntegral_image_emb measurableEmbedding_toPi
    (fun y ↦ F ((toPi m).symm y)) s]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- Transport of set integrals along the chart, in the form `∫_{toPi '' s} G = ∫_s G ∘ toPi`. -/
theorem setIntegral_image_toPi' (G : RN m → ℝ) (s : Set (EN m)) :
    ∫ y in toPi m '' s, G y = ∫ x in s, G (toPi m x) :=
  measurePreserving_toPi.setIntegral_image_emb measurableEmbedding_toPi G s

theorem isOpen_image_toPi {s : Set (EN m)} (hs : IsOpen s) : IsOpen (toPi m '' s) :=
  (toPi m).toHomeomorph.isOpenMap _ hs

theorem isBounded_image_toPi {s : Set (EN m)} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (toPi m '' s) :=
  ((toPi m : EN m →L[ℝ] RN m).lipschitzWith).isBounded_image hs

theorem image_toPi_eq_preimage (s : Set (EN m)) : toPi m '' s = (toPi m).symm ⁻¹' s :=
  (toPi m).toEquiv.image_eq_preimage_symm s

theorem mem_image_toPi_iff {s : Set (EN m)} {y : RN m} :
    y ∈ toPi m '' s ↔ (toPi m).symm y ∈ s := by
  rw [image_toPi_eq_preimage]; rfl

theorem closure_image_toPi (s : Set (EN m)) : closure (toPi m '' s) = toPi m '' closure s :=
  ((toPi m).toHomeomorph.image_closure s).symm

/-! ### The orthonormal basis in chart coordinates -/

/-- The standard orthonormal basis of `EN m` seen through the chart: `enBasis m i = toPi⁻¹ eᵢ`. -/
def enBasis (m : ℕ) (i : Fin (dN m : ℕ)) : EN m := (toPi m).symm (Pi.single i 1)

@[simp] theorem toPi_enBasis (i : Fin (dN m : ℕ)) : toPi m (enBasis m i) = Pi.single i 1 :=
  (toPi m).apply_symm_apply _

/-- `⟪x, y⟫ = Σᵢ (toPi x)ᵢ (toPi y)ᵢ`: the chart is a Euclidean isometry. -/
theorem inner_eq_sum_toPi (x y : EN m) : ⟪x, y⟫ = ∑ i, toPi m x i * toPi m y i := by
  show ⟪x, y⟫ = ∑ i : Fin (m + 1), toPi m x i * toPi m y i
  rw [inner_eq, Fin.sum_univ_castSucc]
  simp only [toPi_apply_castSucc, toPi_apply_last]
  congr 1
  simp [PiLp.inner_apply, mul_comm]

/-- The chart coordinates are the inner products with the basis vectors. -/
theorem inner_enBasis (x : EN m) (i : Fin (dN m : ℕ)) : ⟪x, enBasis m i⟫ = toPi m x i := by
  rw [inner_eq_sum_toPi, toPi_enBasis, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem orthonormal_enBasis : Orthonormal ℝ (enBasis m) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_enBasis, toPi_enBasis, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem norm_sq_eq_sum_toPi (x : EN m) : ‖x‖ ^ 2 = ∑ i, toPi m x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_toPi]
  simp [sq]

/-! ### Calculus transport -/

/-- The coordinate partial derivatives of `u ∘ toPi⁻¹` are the directional derivatives of `u`
along the basis `enBasis`. (Unconditional: both sides are `0` when `u` is not differentiable.) -/
theorem fderiv_comp_toPi_symm (u : EN m → ℝ) (x : EN m) (i : Fin (dN m : ℕ)) :
    fderiv ℝ (u ∘ (toPi m).symm) (toPi m x) (Pi.single i 1) = fderiv ℝ u x (enBasis m i) := by
  rw [(toPi m).symm.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- `⟪∇u, ∇v⟫ = Σᵢ ∂ᵢu ∂ᵢv` with `∂ᵢ = D(·)(enBasis i)`. -/
theorem inner_gradient_eq_sum (u v : EN m → ℝ) (x : EN m) :
    ⟪gradient u x, gradient v x⟫
      = ∑ i, fderiv ℝ u x (enBasis m i) * fderiv ℝ v x (enBasis m i) := by
  rw [inner_eq_sum_toPi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_enBasis, ← inner_enBasis, inner_gradient_apply, inner_gradient_apply]

/-- `‖∇u‖² = Σᵢ (∂ᵢu)²`. -/
theorem norm_gradient_sq_eq_sum (u : EN m → ℝ) (x : EN m) :
    ‖gradient u x‖ ^ 2 = ∑ i, fderiv ℝ u x (enBasis m i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_gradient_eq_sum]
  simp [sq]

/-- `⟪∇u, ∇v⟫` in terms of the coordinate partials of the transported functions. -/
theorem inner_gradient_eq_sum_fderiv_comp (u v : EN m → ℝ) (x : EN m) :
    ⟪gradient u x, gradient v x⟫
      = ∑ i, fderiv ℝ (u ∘ (toPi m).symm) (toPi m x) (Pi.single i 1)
          * fderiv ℝ (v ∘ (toPi m).symm) (toPi m x) (Pi.single i 1) := by
  rw [inner_gradient_eq_sum]
  simp only [fderiv_comp_toPi_symm]

theorem contDiff_comp_toPi_symm {n : WithTop ℕ∞} {u : EN m → ℝ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (u ∘ (toPi m).symm) :=
  hu.comp (toPi m).symm.contDiff

theorem contDiffOn_comp_toPi_symm {n : WithTop ℕ∞} {u : EN m → ℝ} {O : Set (EN m)}
    (hu : ContDiffOn ℝ n u O) : ContDiffOn ℝ n (u ∘ (toPi m).symm) (toPi m '' O) := by
  rw [image_toPi_eq_preimage]
  exact ((toPi m).symm.contDiffOn_comp_iff).mpr hu

theorem continuous_comp_toPi_symm {u : EN m → ℝ} (hu : Continuous u) :
    Continuous (u ∘ (toPi m).symm) :=
  hu.comp (toPi m).symm.continuous

end GeneralizedDivergenceStandalone

end
