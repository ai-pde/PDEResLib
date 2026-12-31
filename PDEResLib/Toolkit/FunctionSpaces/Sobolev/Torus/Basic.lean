import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Sobolev spaces `Hˢ(𝕋ᵈ)` on the torus, via Fourier coefficients

The torus is Mathlib's `UnitAddTorus d = d → ℝ/ℤ` (`d` a finite index type), with the normalized
Haar measure (total mass `1`), and the Fourier modes are Mathlib's `UnitAddTorus.mFourier k`,
`x ↦ e^{2πi k·x}` for `k ∈ ℤᵈ`. For every real `s`, `Hˢ(𝕋ᵈ)` is the space of coefficient sequences
`û : ℤᵈ → ℂ` with

  `‖u‖²_{Hˢ} = Σₖ ⟨k⟩^{2s} |û(k)|² < ∞`,  `⟨k⟩ = (1 + |k|²)^{1/2}`.

## Main definitions

* `PDEResLib.TorusSobolev d s`: the space `Hˢ(𝕋ᵈ)`, a one-field structure (as Mathlib's `WithLp`)
  wrapping the `ℓ²(ℤᵈ)` sequence `k ↦ ⟨k⟩ˢ û(k)` (`TorusSobolev.weightedSeq`). It is a complex
  Hilbert space (`instInnerProductSpace`, `instCompleteSpace`). Different `s` give different
  types; passing between them always goes through an explicit operator (`TorusSobolev.inclusion`,
  `TorusSobolev.bessel`, `TorusSobolev.partialDeriv`, … in `Core/Torus/Multiplier.lean`, and
  `TorusSobolev.ofEq` for equal exponents).
* `TorusSobolev.weightedSeqₗᵢ : Hˢ(𝕋ᵈ) ≃ₗᵢ[ℂ] ℓ²(ℤᵈ)`: the defining linear isometry.
* `TorusSobolev.normSq k = |k|²` and `TorusSobolev.bracket k = ⟨k⟩` on the lattice `ℤᵈ`.
* `TorusSobolev.coeff u k = û(k)` (also as a continuous linear functional, `coeffCLM k`).
* `TorusSobolev.ofCoeff c hc`: the element with coefficients `c`, given `Σ ⟨k⟩^{2s} |c k|² < ∞`.
* `TorusSobolev.fourierMode k`: the Fourier mode `e_k`.
* The scoped instances (`open scoped PDEResLib.TorusSobolev`) putting the normalized Haar measure
  on `UnitAddCircle`, as in Mathlib's `Mathlib/Analysis/Fourier/AddCircleMulti.lean`.

## Main statements

* `TorusSobolev.ext`: an element is determined by its coefficients;
* `TorusSobolev.norm_sq_eq`, `hasSum_norm_sq`, `inner_eq`, `hasSum_inner`: the norm and the inner
  product in coefficients;
* `TorusSobolev.norm_coeff_le`: `|û(k)| ≤ ⟨k⟩^{-s} ‖u‖_{Hˢ}`;
* `TorusSobolev.instSeparableSpace`: `Hˢ(𝕋ᵈ)` is separable.

## Conventions

* **Frequencies and brackets.** The frequency of the mode `e^{2πi k·x}` is `k ∈ ℤᵈ` itself, and the
  weight is `⟨k⟩ˢ = (1 + |k|²)^{s/2}`. This is exactly the convention of Core's whole-space
  `PDEResLib.BesselPotentialSpace` (Mathlib's `MemSobolev`): there the Fourier transform is
  `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx` and the Bessel potential has symbol `(1 + ‖ξ‖²)^{s/2}`, so
  that `ξ` and `k` are both "frequencies per unit length" and `J^s = (1 - Δ/4π²)^{s/2}` in both
  settings (`TorusSobolev.bessel` has symbol `⟨k⟩ʳ`). A periodic function restricted to frequencies
  `ξ = k ∈ ℤᵈ` therefore carries the same weight on both sides.
* **Other normalizations.** The common alternative weight `(1 + 4π²|k|²)^{s/2} = ⟨2πk⟩ˢ` (the
  symbol of `(1 - Δ)^{s/2}`) gives an equivalent norm: `1 + |k|² ≤ 1 + 4π²|k|² ≤ 4π² (1 + |k|²)`,
  so the two weights differ by a factor between `1` and `(2π)^{|s|}`.
* **Measure.** `L²(𝕋ᵈ)` is taken for the normalized Haar measure, so that `{e_k}` is an orthonormal
  basis (`UnitAddTorus.mFourierBasis`) and `H⁰ = L²` isometrically (`Core/Torus/L2.lean`). The
  measure instance on `UnitAddCircle` is scoped, as in Mathlib: open it with
  `open scoped PDEResLib.TorusSobolev`.

## Implementation notes

The algebraic structure is transported along `TorusSobolev.equiv` and the norm is induced by the
injective linear map `weightedSeqₗ` (`NormedAddCommGroup.induced`), exactly as for Core's
`BesselPotentialSpace`; completeness and the Hilbert structure are those of `ℓ²`. In particular
`‖u‖ = ‖u.weightedSeq‖` and `⟪u, v⟫ = ⟪u.weightedSeq, v.weightedSeq⟫` hold by definition
(`norm_def`, `inner_def`).
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace PDEResLib

/-- The **Sobolev space** `Hˢ(𝕋ᵈ)` on the torus `UnitAddTorus d`, of real order `s`: a one-field
structure (as Mathlib's `WithLp`) wrapping the `ℓ²(ℤᵈ)` sequence `k ↦ ⟨k⟩ˢ û(k)` of an element
`u` with Fourier coefficients `û`. The exponent `s` is part of the type, so that `Hˢ` and `Hᵗ` are
different types for different `s` and `t`. -/
structure TorusSobolev (d : Type*) (s : ℝ) where
  /-- The element of `Hˢ(𝕋ᵈ)` whose weighted coefficient sequence `k ↦ ⟨k⟩ˢ û(k)` is the given
  `ℓ²` sequence. -/
  ofWeightedSeq ::
  /-- The weighted coefficient sequence `k ↦ ⟨k⟩ˢ û(k) ∈ ℓ²(ℤᵈ)` of an element of `Hˢ(𝕋ᵈ)`. -/
  weightedSeq : lp (fun _ : d → ℤ ↦ ℂ) 2

namespace TorusSobolev

/-! ### The normalized Haar measure on the torus -/

/-- The normalized Haar measure on `ℝ/ℤ` (total mass `1`), as in Mathlib's `AddCircleMulti`, so
that `L²(UnitAddTorus d)` is the space on which `UnitAddTorus.mFourierBasis` is a Hilbert basis.
Scoped: open it with `open scoped PDEResLib.TorusSobolev`. -/
scoped instance (priority := high) measureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- The measure on `ℝ/ℤ` is a probability measure (as in Mathlib's `AddCircleMulti`). -/
scoped instance isProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The torus `𝕋ᵈ` has total mass `1`. -/
scoped instance isProbabilityMeasureUnitAddTorus {d : Type*} [Fintype d] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : d ↦ (volume : Measure UnitAddCircle)))

/-! ### The space and its Hilbert structure -/

section Space

variable {d : Type*} {s : ℝ}

variable (d s) in
/-- `weightedSeq` and `ofWeightedSeq` as an equivalence `Hˢ(𝕋ᵈ) ≃ ℓ²(ℤᵈ)`. -/
@[simps]
protected def equiv : TorusSobolev d s ≃ lp (fun _ : d → ℤ ↦ ℂ) 2 where
  toFun := weightedSeq
  invFun := ofWeightedSeq
  left_inv _ := rfl
  right_inv _ := rfl

/-- The additive group structure, transported from `ℓ²` along `TorusSobolev.equiv`. -/
instance instAddCommGroup : AddCommGroup (TorusSobolev d s) :=
  (TorusSobolev.equiv d s).addCommGroup

/-- The complex vector space structure, transported from `ℓ²` along `TorusSobolev.equiv`. -/
instance instModule : Module ℂ (TorusSobolev d s) :=
  fast_instance% ({ TorusSobolev.equiv d s with map_add' := fun _ _ ↦ rfl } : _ ≃+ _).module ℂ

/-- An element of `Hˢ(𝕋ᵈ)` is determined by its weighted coefficient sequence. -/
theorem weightedSeq_injective :
    Function.Injective (weightedSeq : TorusSobolev d s → lp (fun _ : d → ℤ ↦ ℂ) 2) :=
  (TorusSobolev.equiv d s).injective

/-- `weightedSeq` is a left inverse of `ofWeightedSeq`. -/
@[simp] theorem weightedSeq_ofWeightedSeq (a : lp (fun _ : d → ℤ ↦ ℂ) 2) :
    (ofWeightedSeq a : TorusSobolev d s).weightedSeq = a := rfl

/-- `ofWeightedSeq` is a left inverse of `weightedSeq`. -/
@[simp] theorem ofWeightedSeq_weightedSeq (u : TorusSobolev d s) :
    ofWeightedSeq u.weightedSeq = u := rfl

/-- `weightedSeq` maps `0` to `0`. -/
@[simp] theorem weightedSeq_zero : (0 : TorusSobolev d s).weightedSeq = 0 := rfl

/-- `weightedSeq` is additive. -/
@[simp] theorem weightedSeq_add (u v : TorusSobolev d s) :
    (u + v).weightedSeq = u.weightedSeq + v.weightedSeq := rfl

/-- `weightedSeq` commutes with negation. -/
@[simp] theorem weightedSeq_neg (u : TorusSobolev d s) : (-u).weightedSeq = -u.weightedSeq := rfl

/-- `weightedSeq` commutes with subtraction. -/
@[simp] theorem weightedSeq_sub (u v : TorusSobolev d s) :
    (u - v).weightedSeq = u.weightedSeq - v.weightedSeq := rfl

/-- `weightedSeq` is `ℂ`-linear. -/
@[simp] theorem weightedSeq_smul (c : ℂ) (u : TorusSobolev d s) :
    (c • u).weightedSeq = c • u.weightedSeq := rfl

variable (d s) in
/-- `weightedSeq` as a linear map. -/
@[simps]
def weightedSeqₗ : TorusSobolev d s →ₗ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2 where
  toFun := weightedSeq
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The **norm** of `Hˢ(𝕋ᵈ)`: `‖u‖ = ‖k ↦ ⟨k⟩ˢ û(k)‖_{ℓ²}`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (TorusSobolev d s) :=
  NormedAddCommGroup.induced _ _ (weightedSeqₗ d s) weightedSeq_injective

/-- `Hˢ(𝕋ᵈ)` is a normed space over `ℂ` (the norm induced from `ℓ²`). -/
instance instNormedSpace : NormedSpace ℂ (TorusSobolev d s) :=
  NormedSpace.induced ℂ _ _ (weightedSeqₗ d s)

/-- The norm of `Hˢ(𝕋ᵈ)` is the `ℓ²` norm of the weighted coefficient sequence. -/
theorem norm_def (u : TorusSobolev d s) : ‖u‖ = ‖u.weightedSeq‖ := rfl

/-- `Hˢ(𝕋ᵈ)` is a complex inner product space, with `⟪u, v⟫ = ⟪⟨k⟩ˢ û, ⟨k⟩ˢ v̂⟫_{ℓ²}`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (TorusSobolev d s) where
  inner u v := inner ℂ u.weightedSeq v.weightedSeq
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := ℂ) u.weightedSeq
  conj_inner_symm u v := inner_conj_symm (𝕜 := ℂ) u.weightedSeq v.weightedSeq
  add_left u v w := by simp only [weightedSeq_add, inner_add_left]
  smul_left u v c := by simp only [weightedSeq_smul, inner_smul_left]

/-- The inner product of `Hˢ(𝕋ᵈ)` is the `ℓ²` inner product of the weighted sequences. -/
theorem inner_def (u v : TorusSobolev d s) :
    ⟪u, v⟫_ℂ = ⟪u.weightedSeq, v.weightedSeq⟫_ℂ := rfl

variable (d s) in
/-- **`Hˢ(𝕋ᵈ) ≃ ℓ²(ℤᵈ)`**: `u ↦ (⟨k⟩ˢ û(k))ₖ` is a linear isometric equivalence. -/
def weightedSeqₗᵢ : TorusSobolev d s ≃ₗᵢ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2 where
  toLinearEquiv :=
    { weightedSeqₗ d s with
      invFun := ofWeightedSeq
      left_inv _ := rfl
      right_inv _ := rfl }
  norm_map' _ := rfl

/-- `weightedSeqₗᵢ` is `weightedSeq`. -/
@[simp] theorem weightedSeqₗᵢ_apply (u : TorusSobolev d s) :
    weightedSeqₗᵢ d s u = u.weightedSeq := rfl

/-- The inverse of `weightedSeqₗᵢ` is `ofWeightedSeq`. -/
@[simp] theorem weightedSeqₗᵢ_symm_apply (a : lp (fun _ : d → ℤ ↦ ℂ) 2) :
    (weightedSeqₗᵢ d s).symm a = ofWeightedSeq a := rfl

/-- **Completeness**: `Hˢ(𝕋ᵈ)` is a Hilbert space. -/
instance instCompleteSpace : CompleteSpace (TorusSobolev d s) :=
  (completeSpace_congr (e := (weightedSeqₗᵢ d s).toLinearEquiv.toEquiv)
    (weightedSeqₗᵢ d s).isometry.isUniformEmbedding).2 inferInstance

end Space

/-! ### The lattice `ℤᵈ` and the bracket `⟨k⟩` -/

section Lattice

variable {d : Type*} [Fintype d]

/-- `|k|² = Σᵢ kᵢ²` for `k ∈ ℤᵈ`. -/
def normSq (k : d → ℤ) : ℝ := ∑ i, (k i : ℝ) ^ 2

/-- The Japanese bracket `⟨k⟩ = (1 + |k|²)^{1/2}` on `ℤᵈ`. -/
def bracket (k : d → ℤ) : ℝ := Real.sqrt (1 + normSq k)

/-- `|k|² ≥ 0`. -/
theorem normSq_nonneg (k : d → ℤ) : 0 ≤ normSq k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `|0|² = 0`. -/
@[simp] theorem normSq_zero : normSq (0 : d → ℤ) = 0 := by simp [normSq]

/-- `|−k|² = |k|²`. -/
@[simp] theorem normSq_neg (k : d → ℤ) : normSq (-k) = normSq k := by simp [normSq]

/-- `kᵢ² ≤ |k|²`. -/
theorem sq_le_normSq (k : d → ℤ) (i : d) : (k i : ℝ) ^ 2 ≤ normSq k :=
  Finset.single_le_sum (f := fun j ↦ (k j : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- `⟨k⟩² = 1 + |k|²`. -/
theorem bracket_sq (k : d → ℤ) : bracket k ^ 2 = 1 + normSq k :=
  Real.sq_sqrt (by linarith [normSq_nonneg k])

/-- `⟨0⟩ = 1`. -/
@[simp] theorem bracket_zero : bracket (0 : d → ℤ) = 1 := by simp [bracket]

/-- `⟨−k⟩ = ⟨k⟩`. -/
@[simp] theorem bracket_neg (k : d → ℤ) : bracket (-k) = bracket k := by simp [bracket]

/-- `1 ≤ ⟨k⟩`. -/
theorem one_le_bracket (k : d → ℤ) : 1 ≤ bracket k := by
  rw [bracket, Real.one_le_sqrt]
  linarith [normSq_nonneg k]

/-- `0 < ⟨k⟩`. -/
theorem bracket_pos (k : d → ℤ) : 0 < bracket k :=
  lt_of_lt_of_le one_pos (one_le_bracket k)

/-- `|kᵢ| ≤ ⟨k⟩`. -/
theorem abs_le_bracket (k : d → ℤ) (i : d) : |(k i : ℝ)| ≤ bracket k := by
  rw [bracket, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_le_normSq k i])

/-- `0 < ⟨k⟩ˢ`. -/
theorem rpow_bracket_pos (k : d → ℤ) (s : ℝ) : 0 < bracket k ^ s :=
  Real.rpow_pos_of_pos (bracket_pos k) s

/-- `⟨k⟩ᵗ ≤ ⟨k⟩ˢ` for `t ≤ s` (as `⟨k⟩ ≥ 1`). -/
theorem rpow_bracket_le_rpow (k : d → ℤ) {s t : ℝ} (h : t ≤ s) : bracket k ^ t ≤ bracket k ^ s :=
  Real.rpow_le_rpow_of_exponent_le (one_le_bracket k) h

/-- `⟨k⟩ˢ ≤ 1` for `s ≤ 0`. -/
theorem rpow_bracket_le_one (k : d → ℤ) {s : ℝ} (h : s ≤ 0) : bracket k ^ s ≤ 1 := by
  simpa using rpow_bracket_le_rpow k h

/-- `⟨k⟩ˢ ⟨k⟩^{-s} = 1`. -/
theorem rpow_bracket_mul_rpow_neg (k : d → ℤ) (s : ℝ) :
    bracket k ^ s * bracket k ^ (-s) = 1 := by
  rw [Real.rpow_neg (bracket_pos k).le, mul_inv_cancel₀ (rpow_bracket_pos k s).ne']

/-- `⟨k⟩^{-s} ⟨k⟩ˢ = 1`. -/
theorem rpow_bracket_neg_mul_rpow (k : d → ℤ) (s : ℝ) :
    bracket k ^ (-s) * bracket k ^ s = 1 := by
  rw [mul_comm, rpow_bracket_mul_rpow_neg]

/-- `(⟨k⟩ˢ)² = ⟨k⟩^{2s}`. -/
theorem rpow_bracket_sq (k : d → ℤ) (s : ℝ) : (bracket k ^ s) ^ 2 = bracket k ^ (2 * s) := by
  rw [mul_comm, Real.rpow_mul (bracket_pos k).le, Real.rpow_two]

end Lattice

/-! ### Fourier coefficients -/

variable {d : Type*} [Fintype d] {s t : ℝ}

/-- The Fourier coefficient `û(k) = ⟨k⟩^{-s} (⟨k⟩ˢ û(k))` of `u ∈ Hˢ(𝕋ᵈ)`. -/
def coeff (u : TorusSobolev d s) (k : d → ℤ) : ℂ := ((bracket k ^ (-s) : ℝ) : ℂ) * u.weightedSeq k

/-- `(weightedSeq u)(k) = ⟨k⟩ˢ û(k)`. -/
theorem weightedSeq_apply (u : TorusSobolev d s) (k : d → ℤ) :
    u.weightedSeq k = ((bracket k ^ s : ℝ) : ℂ) * coeff u k := by
  rw [coeff, ← mul_assoc, ← Complex.ofReal_mul, rpow_bracket_mul_rpow_neg, Complex.ofReal_one,
    one_mul]

/-- The norm of `coeff u k` equals `bracket k ^ (-s) * ‖u.weightedSeq k‖`. -/
private theorem norm_coeff_eq (u : TorusSobolev d s) (k : d → ℤ) :
    ‖coeff u k‖ = bracket k ^ (-s) * ‖u.weightedSeq k‖ := by
  rw [coeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_bracket_pos k _).le]

/-- `|û(k)| ≤ ⟨k⟩^{-s} ‖u‖_{Hˢ}`. -/
theorem norm_coeff_le (u : TorusSobolev d s) (k : d → ℤ) :
    ‖coeff u k‖ ≤ bracket k ^ (-s) * ‖u‖ := by
  rw [norm_coeff_eq]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm two_ne_zero u.weightedSeq k)
    (rpow_bracket_pos k _).le

/-- `‖⟨k⟩ˢ c‖² = ⟨k⟩^{2s} ‖c‖²` (with a real exponent `2`). -/
private theorem norm_weight_rpow_two (k : d → ℤ) (c : ℂ) :
    ‖((bracket k ^ s : ℝ) : ℂ) * c‖ ^ (2 : ℝ) = bracket k ^ (2 * s) * ‖c‖ ^ 2 := by
  rw [Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_bracket_pos k _).le,
    mul_pow, rpow_bracket_sq]

/-- The coefficient `û(k)` as a continuous linear functional on `Hˢ(𝕋ᵈ)`, of norm `≤ ⟨k⟩^{-s}`. -/
def coeffCLM (k : d → ℤ) : TorusSobolev d s →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ coeff u k
      map_add' := fun u v ↦ by
        simp only [coeff, weightedSeq_add, FunLike.coe_add, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        simp only [coeff, weightedSeq_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
    (bracket k ^ (-s)) fun u ↦ norm_coeff_le u k

/-- `coeffCLM k u = û(k)`. -/
@[simp] theorem coeffCLM_apply (k : d → ℤ) (u : TorusSobolev d s) : coeffCLM k u = coeff u k :=
  rfl

/-- The coefficients of `0` vanish. -/
@[simp] theorem coeff_zero (k : d → ℤ) : coeff (0 : TorusSobolev d s) k = 0 :=
  map_zero (coeffCLM (s := s) k)

/-- The coefficients are additive. -/
@[simp] theorem coeff_add (u v : TorusSobolev d s) (k : d → ℤ) :
    coeff (u + v) k = coeff u k + coeff v k :=
  map_add (coeffCLM (s := s) k) u v

/-- The coefficients commute with negation. -/
@[simp] theorem coeff_neg (u : TorusSobolev d s) (k : d → ℤ) : coeff (-u) k = -coeff u k :=
  map_neg (coeffCLM (s := s) k) u

/-- The coefficients commute with subtraction. -/
@[simp] theorem coeff_sub (u v : TorusSobolev d s) (k : d → ℤ) :
    coeff (u - v) k = coeff u k - coeff v k :=
  map_sub (coeffCLM (s := s) k) u v

/-- The coefficients are `ℂ`-linear. -/
@[simp] theorem coeff_smul (c : ℂ) (u : TorusSobolev d s) (k : d → ℤ) :
    coeff (c • u) k = c * coeff u k :=
  map_smul (coeffCLM (s := s) k) c u

/-- An element of `Hˢ(𝕋ᵈ)` is determined by its Fourier coefficients. -/
@[ext] theorem ext {u v : TorusSobolev d s} (h : ∀ k, coeff u k = coeff v k) : u = v := by
  refine weightedSeq_injective (lp.ext (funext fun k ↦ ?_))
  rw [weightedSeq_apply, weightedSeq_apply, h k]

/-- `u ↦ û` is injective. -/
theorem coeff_injective : Function.Injective (coeff : TorusSobolev d s → (d → ℤ) → ℂ) :=
  fun _ _ h ↦ ext fun k ↦ congrFun h k

/-- `‖u‖²_{Hˢ} = Σₖ ⟨k⟩^{2s} |û(k)|²`, as a `HasSum`. -/
theorem hasSum_norm_sq (u : TorusSobolev d s) :
    HasSum (fun k ↦ bracket k ^ (2 * s) * ‖coeff u k‖ ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) u.weightedSeq
  simp only [ENNReal.toReal_ofNat, weightedSeq_apply, norm_weight_rpow_two] at h
  rw [← Real.rpow_two]
  exact h

/-- `‖u‖²_{Hˢ} = Σₖ ⟨k⟩^{2s} |û(k)|²`. -/
theorem norm_sq_eq (u : TorusSobolev d s) :
    ‖u‖ ^ 2 = ∑' k, bracket k ^ (2 * s) * ‖coeff u k‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

/-- `Σₖ ⟨k⟩^{2s} |û(k)|² < ∞` for `u ∈ Hˢ`. -/
theorem summable_norm_sq (u : TorusSobolev d s) :
    Summable fun k ↦ bracket k ^ (2 * s) * ‖coeff u k‖ ^ 2 :=
  (hasSum_norm_sq u).summable

/-- `⟪u, v⟫_{Hˢ} = Σₖ ⟨k⟩^{2s} conj(û(k)) v̂(k)`, as a `HasSum`. -/
theorem hasSum_inner (u v : TorusSobolev d s) :
    HasSum (fun k ↦ ((bracket k ^ (2 * s) : ℝ) : ℂ) * (conj (coeff u k) * coeff v k))
      ⟪u, v⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) u.weightedSeq v.weightedSeq
  have hf : (fun k ↦ ⟪u.weightedSeq k, v.weightedSeq k⟫_ℂ) =
      fun k ↦ ((bracket k ^ (2 * s) : ℝ) : ℂ) * (conj (coeff u k) * coeff v k) := by
    funext k
    rw [weightedSeq_apply, weightedSeq_apply, RCLike.inner_apply (𝕜 := ℂ), map_mul,
      Complex.conj_ofReal, ← rpow_bracket_sq]
    push_cast
    ring
  rw [hf] at h
  exact h

/-- `⟪u, v⟫_{Hˢ} = Σₖ ⟨k⟩^{2s} conj(û(k)) v̂(k)`. -/
theorem inner_eq (u v : TorusSobolev d s) :
    ⟪u, v⟫_ℂ = ∑' k, ((bracket k ^ (2 * s) : ℝ) : ℂ) * (conj (coeff u k) * coeff v k) :=
  (hasSum_inner u v).tsum_eq.symm

/-! ### Elements from coefficients; Fourier modes -/

/-- The element of `Hˢ(𝕋ᵈ)` with Fourier coefficients `c`, given `Σ ⟨k⟩^{2s} |c k|² < ∞`. -/
def ofCoeff (c : (d → ℤ) → ℂ) (hc : Summable fun k ↦ bracket k ^ (2 * s) * ‖c k‖ ^ 2) :
    TorusSobolev d s :=
  ofWeightedSeq ⟨fun k ↦ ((bracket k ^ s : ℝ) : ℂ) * c k, by
    refine (memℓp_gen_iff (p := 2) (by norm_num)).2 ?_
    simpa only [ENNReal.toReal_ofNat, norm_weight_rpow_two] using hc⟩

/-- The coefficients of `ofCoeff c hc` are `c`. -/
@[simp] theorem coeff_ofCoeff (c : (d → ℤ) → ℂ)
    (hc : Summable fun k ↦ bracket k ^ (2 * s) * ‖c k‖ ^ 2) (k : d → ℤ) :
    coeff (ofCoeff c hc) k = c k := by
  change ((bracket k ^ (-s) : ℝ) : ℂ) * (((bracket k ^ s : ℝ) : ℂ) * c k) = c k
  rw [← mul_assoc, ← Complex.ofReal_mul, rpow_bracket_neg_mul_rpow, Complex.ofReal_one, one_mul]

/-- Every `u ∈ Hˢ` is `ofCoeff` of its own coefficients. -/
@[simp] theorem ofCoeff_coeff (u : TorusSobolev d s) : ofCoeff (coeff u) (summable_norm_sq u) = u :=
  ext fun k ↦ coeff_ofCoeff _ _ k

/-- `‖ofCoeff c hc‖² = Σₖ ⟨k⟩^{2s} |c k|²`. -/
theorem norm_ofCoeff_sq (c : (d → ℤ) → ℂ)
    (hc : Summable fun k ↦ bracket k ^ (2 * s) * ‖c k‖ ^ 2) :
    ‖ofCoeff c hc‖ ^ 2 = ∑' k, bracket k ^ (2 * s) * ‖c k‖ ^ 2 := by
  simp only [norm_sq_eq, coeff_ofCoeff]

/-- The Fourier mode `e_k ∈ Hˢ(𝕋ᵈ)`, with `ê_k = δ_k` (the function `x ↦ e^{2πi k·x}`, see
`TorusSobolev.toL2_fourierMode`). -/
def fourierMode (k : d → ℤ) : TorusSobolev d s :=
  ofCoeff (Pi.single k 1 : (d → ℤ) → ℂ) (by
    refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
    rw [Finset.mem_singleton] at hj
    simp [hj])

/-- The coefficients of `e_k` are `δ_k`. -/
@[simp] theorem coeff_fourierMode (k j : d → ℤ) :
    coeff (fourierMode (s := s) k) j = (Pi.single k 1 : (d → ℤ) → ℂ) j :=
  coeff_ofCoeff _ _ j

/-- `‖e_k‖_{Hˢ} = ⟨k⟩ˢ`. -/
theorem norm_fourierMode (k : d → ℤ) : ‖(fourierMode k : TorusSobolev d s)‖ = bracket k ^ s := by
  have h := hasSum_norm_sq (fourierMode (s := s) k)
  have h' : HasSum (fun j ↦ bracket j ^ (2 * s) * ‖coeff (fourierMode (s := s) k) j‖ ^ 2)
      (bracket k ^ (2 * s)) := by
    convert hasSum_ite_eq k (bracket k ^ (2 * s)) using 1
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  have heq := h.unique h'
  rw [← rpow_bracket_sq] at heq
  exact (pow_left_inj₀ (norm_nonneg _) (rpow_bracket_pos k s).le two_ne_zero).1 heq

/-! ### Equal exponents -/

omit [Fintype d] in
/-- The identification `Hˢ(𝕋ᵈ) ≃ₗᵢ Hᵗ(𝕋ᵈ)` for equal exponents `s = t` (for instance `s - 1 - 1`
and `s - 2`), which keeps the Fourier coefficients. -/
def ofEq (_h : s = t) : TorusSobolev d s ≃ₗᵢ[ℂ] TorusSobolev d t :=
  (weightedSeqₗᵢ d s).trans (weightedSeqₗᵢ d t).symm

/-- `ofEq` keeps the Fourier coefficients. -/
@[simp] theorem coeff_ofEq (h : s = t) (u : TorusSobolev d s) (k : d → ℤ) :
    coeff (ofEq h u) k = coeff u k := by
  subst h; rfl

omit [Fintype d] in
/-- The inverse of `ofEq h` is `ofEq h.symm`. -/
@[simp] theorem ofEq_symm (h : s = t) :
    (ofEq h).symm = (ofEq h.symm : TorusSobolev d t ≃ₗᵢ[ℂ] TorusSobolev d s) := rfl

omit [Fintype d] in
/-- `ofEq rfl` is the identity. -/
@[simp] theorem ofEq_rfl : (ofEq rfl : TorusSobolev d s ≃ₗᵢ[ℂ] TorusSobolev d s) =
    LinearIsometryEquiv.refl ℂ _ := rfl

section Separable

variable {d : Type*} [Fintype d]

/-! ### Separability of `Hˢ(𝕋ᵈ)` -/

omit [Fintype d] in
/-- The sequence space over the integer lattice at the specified exponent is separable. -/
private theorem separableSpace_lp [Finite d] :
    TopologicalSpace.SeparableSpace (lp (fun _ : d → ℤ ↦ ℂ) 2) := by
  have := Fintype.ofFinite d
  have hS : TopologicalSpace.IsSeparable
      (⋃ k : d → ℤ, Set.range (lp.single (E := fun _ : d → ℤ ↦ ℂ) 2 k)) :=
    TopologicalSpace.IsSeparable.iUnion fun k ↦ TopologicalSpace.isSeparable_range
      (lp.isometry_single (E := fun _ : d → ℤ ↦ ℂ) (p := 2) k).continuous
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine (hS.span (R := ℂ)).closure.mono fun u _ ↦ ?_
  refine mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) u)
    (Filter.Eventually.of_forall fun F ↦ ?_)
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span (Set.mem_iUnion.2 ⟨k, ⟨u k, rfl⟩⟩)

omit [Fintype d] in
/-- `Hˢ(𝕋ᵈ)` is separable (it is isometric to `ℓ²(ℤᵈ)`). -/
instance instSeparableSpace [Finite d] {s : ℝ} :
    TopologicalSpace.SeparableSpace (TorusSobolev d s) := by
  have := Fintype.ofFinite d
  have := separableSpace_lp (d := d)
  exact (weightedSeqₗᵢ d s).symm.surjective.denseRange.separableSpace
    (weightedSeqₗᵢ d s).symm.continuous

end Separable

end TorusSobolev

end PDEResLib
