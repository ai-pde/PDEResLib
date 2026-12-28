import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.MeyersSerrin
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.OuterMeasure.Induced
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The measure of a linear functional on test functions

Let `Ω` be an open subset of a finite-dimensional space `E`, `H` a normed space and `L` a linear
functional on the test functions `𝓓(Ω; H)`. The *mass* of `L` on an open set `V` is

  `sup { L Φ : Φ ∈ 𝓓(Ω; H), supp Φ ⊆ V, |Φ| ≤ 1 } ∈ [0, ∞]`.

It is the restriction to open sets of a Borel measure on `E`, concentrated on `Ω`. No continuity of
`L` is assumed. For `L Φ = -∫ ⟪u, div Φ⟫` this is the total variation measure `|Du|`.

## Main definitions

* `PDEResLib.functionalMass L V`: the mass of `L` on `V`.
* `PDEResLib.functionalMeasure L`: the Borel measure on `E` with these values on open subsets of
  `Ω`.

## Main results

* `PDEResLib.exists_finset_partition`: a finite smooth partition of unity on a compact set,
  subordinate to an open cover.
* `PDEResLib.functionalMass_iUnion_le`: countable subadditivity.
* `PDEResLib.functionalMeasure_apply_of_isOpen`: the measure of an open set is the mass of
  `L` on it.
* `PDEResLib.abs_apply_le_mul_functionalMeasure`: `|L Φ| ≤ C |L|(V)` if `|Φ| ≤ C` and
  `supp Φ ⊆ V`.
* `PDEResLib.abs_apply_le_two_mul_integral`: `|L Φ| ≤ 2 ∫ |Φ| d|L|` if `|L|` is finite. (The
  constant is `1`, see `PDEResLib.abs_apply_le_integral_functionalMeasure` in
  `RadonMeasures/Representation.lean`.)

## Proof

An open set `S` is measurable for the induced outer measure because, for open `T` and a test
function `Φ` supported in `T ∩ S` with `L Φ` close to the mass of `T ∩ S`, the set `T \ supp Φ` is
open and contains `T \ S`.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology
open scoped ENNReal Manifold

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Ω : Opens E}

/-! ### Multiplication of test functions by smooth functions -/

/-- The product of a smooth function and a test function, as a test function. -/
def smoothMulTest (ζ : E → ℝ) (hζ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ) (Φ : 𝓓(Ω, H)) :
    𝓓(Ω, H) :=
  ⟨fun x ↦ ζ x • Φ x, hζ.smul Φ.contDiff, Φ.hasCompactSupport.smul_left,
    (closure_mono (Function.support_smul_subset_right ζ Φ)).trans Φ.tsupport_subset⟩

/-- The value of `smoothMulTest ζ Φ` at `x`. -/
@[simp]
theorem smoothMulTest_apply (ζ : E → ℝ) (hζ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ)
    (Φ : 𝓓(Ω, H)) (x : E) : smoothMulTest ζ hζ Φ x = ζ x • Φ x := rfl

/-- The support of `ζ Φ` is contained in that of `ζ`. -/
theorem tsupport_smoothMulTest_subset (ζ : E → ℝ)
    (hζ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ) (Φ : 𝓓(Ω, H)) :
    tsupport (smoothMulTest ζ hζ Φ) ⊆ tsupport ζ :=
  closure_mono (Function.support_smul_subset_left ζ Φ)

/-- **A finite smooth partition of unity** on a compact set `K`, subordinate to an open cover. -/
theorem exists_finset_partition [FiniteDimensional ℝ E] {ι : Type*} {K : Set E} (hK : IsCompact K)
    {U : ι → Set E} (hU : ∀ i, IsOpen (U i)) (hKU : K ⊆ ⋃ i, U i) :
    ∃ (t : Finset ι) (ζ : ι → E → ℝ), (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ζ i)) ∧
      (∀ i ∈ t, tsupport (ζ i) ⊆ U i) ∧ (∀ i x, 0 ≤ ζ i x) ∧ (∀ i x, ζ i x ≤ 1) ∧
      ∀ x ∈ K, ∑ i ∈ t, ζ i x = 1 := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hKU
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK.isClosed
    (fun i : t ↦ U i) (fun i ↦ hU i) (by simpa [iUnion_subtype] using ht)
  refine ⟨t, fun i ↦ if h : i ∈ t then f ⟨i, h⟩ else 0, fun i ↦ ?_, fun i hi ↦ ?_, fun i x ↦ ?_,
    fun i x ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact (f ⟨i, h⟩).contMDiff.contDiff
    · exact contDiff_const
  · simpa only [hi, dite_true] using hf ⟨i, hi⟩
  · dsimp only
    split_ifs with h
    · exact f.nonneg _ _
    · exact le_rfl
  · dsimp only
    split_ifs with h
    · exact f.le_one _ _
    · exact zero_le_one
  · have h1 := f.sum_eq_one hx
    rw [finsum_eq_sum_of_fintype] at h1
    rw [← h1, ← Finset.sum_coe_sort t]
    exact Finset.sum_congr rfl fun i _ ↦ by simp

/-! ### The mass on open sets -/

/-- The **mass** of a linear functional `L` on `𝓓(Ω; H)` on a set `V`: the supremum of `L Φ` over
the test functions `Φ` with support in `V` and `|Φ| ≤ 1`. -/
def functionalMass (L : 𝓓(Ω, H) →ₗ[ℝ] ℝ) (V : Set E) : ℝ≥0∞ :=
  ⨆ (Φ : 𝓓(Ω, H)) (_ : tsupport Φ ⊆ V) (_ : ∀ x, ‖Φ x‖ ≤ 1), ENNReal.ofReal (L Φ)

variable {L : 𝓓(Ω, H) →ₗ[ℝ] ℝ} {V W : Set E}

/-- An admissible test function bounds the mass from below. -/
theorem ofReal_apply_le_functionalMass {Φ : 𝓓(Ω, H)} (hV : tsupport Φ ⊆ V)
    (hΦ : ∀ x, ‖Φ x‖ ≤ 1) : ENNReal.ofReal (L Φ) ≤ functionalMass L V :=
  le_iSup_of_le Φ (le_iSup₂_of_le hV hΦ le_rfl)

/-- The mass is at most `C` iff every admissible value is. -/
theorem functionalMass_le_iff {C : ℝ≥0∞} : functionalMass L V ≤ C ↔
    ∀ Φ : 𝓓(Ω, H), tsupport Φ ⊆ V → (∀ x, ‖Φ x‖ ≤ 1) → ENNReal.ofReal (L Φ) ≤ C := by
  simp only [functionalMass, iSup_le_iff]

/-- The mass is monotone in the set. -/
theorem functionalMass_mono (h : V ⊆ W) : functionalMass L V ≤ functionalMass L W :=
  functionalMass_le_iff.2 fun _ hV hΦ ↦ ofReal_apply_le_functionalMass (hV.trans h) hΦ

/-- The mass on the empty set is `0`. -/
@[simp]
theorem functionalMass_empty : functionalMass L ∅ = 0 := by
  refine le_antisymm (functionalMass_le_iff.2 fun Φ hV _ ↦ ?_) (zero_le)
  have : Φ = 0 := TestFunction.ext fun x ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hV h
  simp [this]

/-- Only the part of `V` in `Ω` matters. -/
theorem functionalMass_inter : functionalMass L (V ∩ Ω) = functionalMass L V :=
  (functionalMass_mono inter_subset_left).antisymm <| functionalMass_le_iff.2 fun Φ hV hΦ ↦
    ofReal_apply_le_functionalMass (subset_inter hV Φ.tsupport_subset) hΦ

/-- `|L Φ| ≤ C |L|(V)` if `|Φ| ≤ C` and `supp Φ ⊆ V`. -/
theorem ofReal_abs_apply_le_mul_functionalMass {Φ : 𝓓(Ω, H)} (hV : tsupport Φ ⊆ V) {C : ℝ}
    (hC : 0 ≤ C) (hΦ : ∀ x, ‖Φ x‖ ≤ C) :
    ENNReal.ofReal |L Φ| ≤ ENNReal.ofReal C * functionalMass L V := by
  rcases hC.eq_or_lt with rfl | hC
  · have : Φ = 0 := TestFunction.ext fun x ↦ norm_le_zero_iff.1 (hΦ x)
    simp [this]
  -- it suffices to bound `L Ψ` for `Ψ = ± Φ`
  have key (Ψ : 𝓓(Ω, H)) (hV : tsupport Ψ ⊆ V) (hΨ : ∀ x, ‖Ψ x‖ ≤ C) :
      ENNReal.ofReal (L Ψ) ≤ ENNReal.ofReal C * functionalMass L V := by
    have h1 : tsupport (C⁻¹ • Ψ : 𝓓(Ω, H)) ⊆ V :=
      (closure_mono (Function.support_const_smul_subset C⁻¹ Ψ)).trans hV
    have h2 := ofReal_apply_le_functionalMass (L := L) h1 fun x ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hC.le,
        inv_mul_le_iff₀ hC, mul_one]
      exact hΨ x
    calc ENNReal.ofReal (L Ψ) = ENNReal.ofReal C * ENNReal.ofReal (L (C⁻¹ • Ψ)) := by
          rw [← ENNReal.ofReal_mul hC.le, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hC.ne']
      _ ≤ _ := by gcongr
  rcases abs_choice (L Φ) with h | h
  · rw [h]
    exact key Φ hV hΦ
  · rw [h, ← map_neg]
    refine key (-Φ) ?_ fun x ↦ by simpa using hΦ x
    rwa [FunLike.coe_neg, tsupport, Function.support_neg]

/-- Decomposition of `L Φ` along a finite partition of unity on the support of `Φ`. -/
theorem apply_eq_sum_smoothMulTest {ι : Type*} (L : 𝓓(Ω, H) →ₗ[ℝ] ℝ) (Φ : 𝓓(Ω, H)) (t : Finset ι)
    {ζ : ι → E → ℝ} (hζ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ζ i))
    (h1 : ∀ x ∈ tsupport Φ, ∑ i ∈ t, ζ i x = 1) :
    L Φ = ∑ i ∈ t, L (smoothMulTest (ζ i) (hζ i) Φ) := by
  rw [← map_sum]
  congr 1
  refine TestFunction.ext fun x ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [smoothMulTest_apply, ← Finset.sum_smul]
  by_cases hx : x ∈ tsupport Φ
  · rw [h1 x hx, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]

/-- **Countable subadditivity** of the mass on open sets. -/
theorem functionalMass_iUnion_le [FiniteDimensional ℝ E] {U : ℕ → Set E} (hU : ∀ i, IsOpen (U i)) :
    functionalMass L (⋃ i, U i) ≤ ∑' i, functionalMass L (U i) := by
  refine functionalMass_le_iff.2 fun Φ hV hΦ ↦ ?_
  obtain ⟨t, ζ, hζ, hζU, h0, h1, hsum⟩ := exists_finset_partition Φ.hasCompactSupport hU hV
  rw [apply_eq_sum_smoothMulTest L Φ t hζ hsum]
  calc ENNReal.ofReal (∑ i ∈ t, L (smoothMulTest (ζ i) (hζ i) Φ))
      ≤ ∑ i ∈ t, ENNReal.ofReal (L (smoothMulTest (ζ i) (hζ i) Φ)) :=
        Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ ↦ ENNReal.ofReal_add_le) _ _
    _ ≤ ∑ i ∈ t, functionalMass L (U i) := by
        refine Finset.sum_le_sum fun i hi ↦ ofReal_apply_le_functionalMass
          ((tsupport_smoothMulTest_subset _ _ _).trans (hζU i hi)) fun x ↦ ?_
        rw [smoothMulTest_apply, norm_smul, Real.norm_of_nonneg (h0 i x)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (h1 i x)).trans (hΦ x)
    _ ≤ ∑' i, functionalMass L (U i) := sum_le_tsum _

/-- If `Φ` is admissible for the mass and supported in `V`, then the mass of `V \ supp Φ` and
`L Φ` add up to at most the mass of `V`. -/
theorem ofReal_apply_add_functionalMass_diff_le {Φ : 𝓓(Ω, H)} (hV : tsupport Φ ⊆ V)
    (hΦ : ∀ x, ‖Φ x‖ ≤ 1) :
    ENNReal.ofReal (L Φ) + functionalMass L (V \ tsupport Φ) ≤ functionalMass L V := by
  rcases le_total (L Φ) 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0, zero_add]
    exact functionalMass_mono sdiff_subset
  rcases eq_or_ne (functionalMass L V) ∞ with hi | hi
  · simp [hi]
  have hΦi : ENNReal.ofReal (L Φ) ≤ functionalMass L V := ofReal_apply_le_functionalMass hV hΦ
  suffices h : functionalMass L (V \ tsupport Φ) ≤ functionalMass L V - ENNReal.ofReal (L Φ) by
    calc _ ≤ ENNReal.ofReal (L Φ) + (functionalMass L V - ENNReal.ofReal (L Φ)) := by gcongr
      _ = _ := add_tsub_cancel_of_le hΦi
  refine functionalMass_le_iff.2 fun Ψ hΨV hΨ ↦ ?_
  refine ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ?_
  rcases le_total (L Ψ) 0 with h1 | h1
  · rwa [ENNReal.ofReal_of_nonpos h1, add_zero]
  rw [← ENNReal.ofReal_add h0 h1, ← map_add]
  refine ofReal_apply_le_functionalMass ?_ fun x ↦ ?_
  · refine (closure_mono (Function.support_add Φ Ψ)).trans ?_
    rw [closure_union]
    exact union_subset hV (hΨV.trans sdiff_subset)
  · rw [FunLike.coe_add, Pi.add_apply]
    by_cases hx : x ∈ tsupport Φ
    · rw [image_eq_zero_of_notMem_tsupport (f := Ψ) fun h ↦ (hΨV h).2 hx, add_zero]
      exact hΦ x
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_add]
      exact hΨ x

/-! ### The measure -/

/-- The outer measure induced by the mass on open sets. -/
private def functionalOuterMeasure (L : 𝓓(Ω, H) →ₗ[ℝ] ℝ) : OuterMeasure E :=
  inducedOuterMeasure (P := IsOpen) (fun V _ ↦ functionalMass L V) isOpen_empty
    functionalMass_empty

variable [FiniteDimensional ℝ E]

/-- The outer measure of an open set is its mass. -/
private theorem functionalOuterMeasure_apply (hV : IsOpen V) :
    functionalOuterMeasure L V = functionalMass L V :=
  inducedOuterMeasure_eq' (fun _ h ↦ isOpen_iUnion h) (fun _ h ↦ functionalMass_iUnion_le h)
    (fun _ _ _ _ h ↦ functionalMass_mono h) hV

variable [MeasurableSpace E] [BorelSpace E]

/-- Borel sets are measurable for the outer measure. -/
private theorem borel_le_caratheodory_functionalOuterMeasure (L : 𝓓(Ω, H) →ₗ[ℝ] ℝ) :
    ‹MeasurableSpace E› ≤ (functionalOuterMeasure L).caratheodory := by
  rw [BorelSpace.measurable_eq (α := E)]
  refine MeasurableSpace.generateFrom_le fun S hS ↦ ?_
  refine (inducedOuterMeasure_caratheodory (P := IsOpen) (fun _ h ↦ isOpen_iUnion h)
    (fun _ h ↦ functionalMass_iUnion_le h) (fun _ _ _ _ h ↦ functionalMass_mono h) S).2
      fun T hT ↦ ?_
  change functionalOuterMeasure L (T ∩ S) + functionalOuterMeasure L (T \ S) ≤
    functionalOuterMeasure L T
  rw [functionalOuterMeasure_apply (hT.inter hS), functionalOuterMeasure_apply hT]
  have hle : functionalOuterMeasure L (T \ S) ≤ functionalMass L T :=
    ((functionalOuterMeasure L).mono sdiff_subset).trans_eq (functionalOuterMeasure_apply hT)
  rcases eq_or_ne (functionalMass L T) ∞ with hi | hi
  · simp [hi]
  have hfin : functionalOuterMeasure L (T \ S) ≠ ∞ := ne_top_of_le_ne_top hi hle
  suffices h : functionalMass L (T ∩ S) ≤
      functionalMass L T - functionalOuterMeasure L (T \ S) by
    calc _ ≤ functionalMass L T - functionalOuterMeasure L (T \ S) +
          functionalOuterMeasure L (T \ S) := by gcongr
      _ = _ := tsub_add_cancel_of_le hle
  refine functionalMass_le_iff.2 fun Φ hV hΦ ↦ ENNReal.le_sub_of_add_le_right hfin ?_
  refine le_trans ?_ (ofReal_apply_add_functionalMass_diff_le (hV.trans inter_subset_left) hΦ)
  gcongr
  rw [← functionalOuterMeasure_apply (hT.sdiff (isClosed_tsupport Φ))]
  exact (functionalOuterMeasure L).mono (sdiff_subset_sdiff_right (hV.trans inter_subset_right))

/-- The **measure `|L|` of a linear functional** on `𝓓(Ω; H)`: the Borel measure on `E`,
concentrated on `Ω`, whose value on open sets is the mass of `L`. -/
def functionalMeasure (L : 𝓓(Ω, H) →ₗ[ℝ] ℝ) : Measure E :=
  ((functionalOuterMeasure L).toMeasure
    (borel_le_caratheodory_functionalOuterMeasure L)).restrict Ω

/-- **The measure of an open set** is the mass of `L` on it. -/
theorem functionalMeasure_apply_of_isOpen (hV : IsOpen V) :
    functionalMeasure L V = functionalMass L V := by
  rw [functionalMeasure, Measure.restrict_apply hV.measurableSet,
    toMeasure_apply _ _ (hV.inter Ω.isOpen).measurableSet,
    functionalOuterMeasure_apply (hV.inter Ω.isOpen), functionalMass_inter]

/-- The measure of a linear functional on `𝓓(Ω; H)` is concentrated on `Ω`. -/
theorem functionalMeasure_compl (L : 𝓓(Ω, H) →ₗ[ℝ] ℝ) :
    functionalMeasure L (Ω : Set E)ᶜ = 0 := by
  rw [functionalMeasure, Measure.restrict_apply Ω.isOpen.measurableSet.compl, compl_inter_self,
    measure_empty]

/-- Restriction to `Ω` does not change the measure of a linear functional. -/
@[simp]
theorem functionalMeasure_restrict (L : 𝓓(Ω, H) →ₗ[ℝ] ℝ) :
    (functionalMeasure L).restrict Ω = functionalMeasure L := by
  rw [functionalMeasure, Measure.restrict_restrict Ω.isOpen.measurableSet, inter_self]

/-- The total mass is the mass on `Ω`. -/
theorem functionalMeasure_univ (L : 𝓓(Ω, H) →ₗ[ℝ] ℝ) :
    functionalMeasure L univ = functionalMass L Ω := by
  rw [functionalMeasure_apply_of_isOpen isOpen_univ, ← functionalMass_inter, univ_inter]

/-- `|L Φ| ≤ C |L|(V)` if `|Φ| ≤ C`, `supp Φ ⊆ V` and `V` is open. -/
theorem ofReal_abs_apply_le_mul_functionalMeasure {Φ : 𝓓(Ω, H)} (hVo : IsOpen V)
    (hV : tsupport Φ ⊆ V) {C : ℝ} (hC : 0 ≤ C) (hΦ : ∀ x, ‖Φ x‖ ≤ C) :
    ENNReal.ofReal |L Φ| ≤ ENNReal.ofReal C * functionalMeasure L V := by
  rw [functionalMeasure_apply_of_isOpen hVo]
  exact ofReal_abs_apply_le_mul_functionalMass hV hC hΦ

/-- `|L Φ| ≤ 2 ∫ |Φ| d|L|`, if `|L|` is finite. The optimal constant `1` is obtained in
`RadonMeasures/Representation.lean`. -/
theorem abs_apply_le_two_mul_integral [IsFiniteMeasure (functionalMeasure L)] (Φ : 𝓓(Ω, H)) :
    |L Φ| ≤ 2 * ∫ x, ‖Φ x‖ ∂functionalMeasure L := by
  set ν := functionalMeasure L
  have hΦi : Integrable (fun x ↦ ‖Φ x‖) ν :=
    (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).norm
  obtain ⟨M, hM⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
  -- the estimate up to an error
  have key (ε : ℝ) (hε : 0 < ε) : |L Φ| ≤ 2 * ∫ x, ‖Φ x‖ ∂ν + ε * (4 * ν.real univ) := by
    let U : ℕ → Set E := fun k ↦ {x | |‖Φ x‖ / ε - k| < 1}
    have hU (k : ℕ) : IsOpen (U k) :=
      isOpen_lt (by have := Φ.continuous; fun_prop) continuous_const
    have hcov : tsupport Φ ⊆ ⋃ k, U k := fun x _ ↦ by
      refine mem_iUnion.2 ⟨⌊‖Φ x‖ / ε⌋₊, ?_⟩
      have h1 := Nat.floor_le (by positivity : 0 ≤ ‖Φ x‖ / ε)
      have h2 := Nat.lt_floor_add_one (‖Φ x‖ / ε)
      change |‖Φ x‖ / ε - (⌊‖Φ x‖ / ε⌋₊ : ℝ)| < 1
      rw [abs_lt]
      constructor <;> linarith
    obtain ⟨t, ζ, hζ, hζU, h0, h1, hsum⟩ := exists_finset_partition Φ.hasCompactSupport hU hcov
    have hmul (x : E) : ∑ k ∈ t, (U k).indicator (fun _ ↦ (1 : ℝ)) x ≤ 2 := by
      classical
      have hsub : t.filter (fun k ↦ x ∈ U k) ⊆ {⌊‖Φ x‖ / ε⌋₊, ⌊‖Φ x‖ / ε⌋₊ + 1} := by
        intro k hk
        have hk' : |‖Φ x‖ / ε - k| < 1 := (Finset.mem_filter.1 hk).2
        rw [abs_lt] at hk'
        have h1 := Nat.floor_le (by positivity : 0 ≤ ‖Φ x‖ / ε)
        have h2 := Nat.lt_floor_add_one (‖Φ x‖ / ε)
        have h3 : (k : ℝ) < (⌊‖Φ x‖ / ε⌋₊ + 2 : ℕ) := by push_cast; linarith
        have h4 : (⌊‖Φ x‖ / ε⌋₊ : ℝ) < (k + 1 : ℕ) := by push_cast; linarith
        have h5 := Nat.cast_lt.1 h3
        have h6 := Nat.cast_lt.1 h4
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      simp only [indicator_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
    have hterm (k) (hk : k ∈ t) : |L (smoothMulTest (ζ k) (hζ k) Φ)| ≤
        ∫ x, (U k).indicator (fun x ↦ ‖Φ x‖ + 2 * ε) x ∂ν := by
      have hle : ∀ x, ‖smoothMulTest (ζ k) (hζ k) Φ x‖ ≤ (k + 1) * ε := fun x ↦ by
        rw [smoothMulTest_apply, norm_smul, Real.norm_of_nonneg (h0 k x)]
        by_cases hx : x ∈ tsupport (ζ k)
        · have hx' : |‖Φ x‖ / ε - k| < 1 := hζU k hk hx
          rw [abs_lt] at hx'
          have : ‖Φ x‖ ≤ (k + 1) * ε := by
            rw [← div_le_iff₀ hε]; linarith
          exact (mul_le_of_le_one_left (norm_nonneg _) (h1 k x)).trans this
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
          positivity
      have h2 := ofReal_abs_apply_le_mul_functionalMeasure (L := L) (hU k)
        ((tsupport_smoothMulTest_subset _ _ _).trans (hζU k hk)) (by positivity) hle
      have h3 : |L (smoothMulTest (ζ k) (hζ k) Φ)| ≤ (k + 1) * ε * ν.real (U k) := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top ν _)) h2
        rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)] at this
      refine h3.trans ?_
      rw [integral_indicator (hU k).measurableSet, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν _))
        (hΦi.add (integrable_const _)).integrableOn (hU k).measurableSet fun x hx ↦ ?_
      have hx' : |‖Φ x‖ / ε - k| < 1 := hx
      rw [abs_lt] at hx'
      have : (k - 1 : ℝ) * ε ≤ ‖Φ x‖ := by
        rw [← le_div_iff₀ hε]; linarith
      linarith
    have hint (k) : Integrable ((U k).indicator fun x ↦ ‖Φ x‖ + 2 * ε) ν :=
      (hΦi.add (integrable_const _)).indicator (hU k).measurableSet
    calc |L Φ| ≤ ∑ k ∈ t, |L (smoothMulTest (ζ k) (hζ k) Φ)| := by
          rw [apply_eq_sum_smoothMulTest L Φ t hζ hsum]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ t, ∫ x, (U k).indicator (fun x ↦ ‖Φ x‖ + 2 * ε) x ∂ν := Finset.sum_le_sum hterm
      _ = ∫ x, ∑ k ∈ t, (U k).indicator (fun x ↦ ‖Φ x‖ + 2 * ε) x ∂ν :=
          (integral_finsetSum _ fun k _ ↦ hint k).symm
      _ ≤ ∫ x, 2 * (‖Φ x‖ + 2 * ε) ∂ν := by
          refine integral_mono (integrable_finsetSum _ fun k _ ↦ hint k)
            ((hΦi.add (integrable_const _)).const_mul 2) fun x ↦ ?_
          have e : ∑ k ∈ t, (U k).indicator (fun x ↦ ‖Φ x‖ + 2 * ε) x =
              (∑ k ∈ t, (U k).indicator (fun _ ↦ (1 : ℝ)) x) * (‖Φ x‖ + 2 * ε) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hx : x ∈ U k <;> simp [hx]
          dsimp only
          rw [e]
          exact mul_le_mul_of_nonneg_right (hmul x) (by positivity)
      _ = _ := by
          rw [integral_const_mul, integral_add hΦi (integrable_const _), integral_const,
            smul_eq_mul]
          ring
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hN : 0 ≤ ν.real univ := measureReal_nonneg
  refine (key (δ / (4 * ν.real univ + 1)) (by positivity)).trans ?_
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end PDEResLib
