import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Homogeneous Sobolev seminorms `‖D^k f‖_{Lᵖ(Ω)}`

For a finite-dimensional real inner-product space `E`, a measure `μ` on `E`, `Ω : Opens E`, a real
Banach space `F`, `1 ≤ p ≤ ∞` and `k : ℕ`, the **homogeneous Sobolev seminorm** of `f : E → F` is
the `Lᵖ(Ω)` norm of its weak `k`-th differential alone,

`|f|_{Ẇ^{k,p}(Ω)} = ‖D^k f‖_{Lᵖ(Ω)}`,

with `D^k f(x)` measured pointwise in the Frobenius norm (`FrobeniusMultilinear E F k`, the same
pointwise norm as in the bundled spaces `WkpSpace`). The homogeneous Sobolev space `Ẇ^{k,p}(Ω)` is
`{f | |f|_{Ẇ^{k,p}(Ω)} < ∞}`.

## Main definitions

* `PDEResLib.homogeneousWkpENorm μ Ω p k f : ℝ≥0∞`: the homogeneous seminorm
  `‖D^k f‖_{Lᵖ(Ω)}` if `f` has weak differentials up to order `k` on `Ω`
  (`∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D`), and `∞` otherwise.

## Main results

* `PDEResLib.HasWeakFTaylorSeriesUpTo.homogeneousWkpENorm_eq`: the seminorm is
  `‖D k‖_{Lᵖ(Ω)}` for any family `D` of weak differentials of `f` up to order `k`;
  `PDEResLib.homogeneousWkpENorm_zero_order`: for `k = 0` it is `eLpNormWithoutMeasurability f p (μ.restrict Ω)`.
* Membership: `PDEResLib.homogeneousWkpENorm_lt_top_iff` (`k ≥ 1`) and
  `PDEResLib.homogeneousWkpENorm_lt_top_iff_of_aestronglyMeasurable`: `|f|_{Ẇ^{k,p}} < ∞` iff `f`
  has weak differentials up to order `k` and the top one is in `Lᵖ(Ω)`;
  `PDEResLib.MemWkp.homogeneousWkpENorm_lt_top` (`W^{k,p} ⊆ Ẇ^{j,p}` for `j ≤ k`) and
  `PDEResLib.memWkp_iff_forall_homogeneousWkpENorm_lt_top`
  (`W^{k,p}(Ω) = ⋂_{j ≤ k} Ẇ^{j,p}(Ω)` among a.e. strongly measurable functions).
* Seminorm properties, without hypotheses on `f, g`: `homogeneousWkpENorm_zero`,
  `homogeneousWkpENorm_const_smul`, `homogeneousWkpENorm_neg`, `homogeneousWkpENorm_congr_ae`,
  `homogeneousWkpENorm_mono_set`, and the triangle inequality `homogeneousWkpENorm_add_le`
  (`k ≥ 1`, `1 ≤ p`; `homogeneousWkpENorm_add_le_of_aestronglyMeasurable` for all `k`);
  `HasWeakFTaylorSeriesUpTo.homogeneousWkpENorm_continuousLinearMap_comp_le`
  (`|A ∘ f|_{Ẇ^{k,p}} ≤ ‖A‖ |f|_{Ẇ^{k,p}}`).
* Vanishing: `homogeneousWkpENorm_eq_zero_iff`; for an additive Haar measure,
  `homogeneousWkpENorm_eq_zero_of_contDiffOn` (`C^k` functions with `D^k f = 0` on `Ω`),
  `homogeneousWkpENorm_const` (constants, `k ≥ 1`) and `homogeneousWkpENorm_polynomial`
  (polynomials `Σ_{j < k} A_j (x, …, x)` of degree `< k`).
* Comparison with the Sobolev norm: `WkpSpace.homogeneousWkpENorm_le_enorm`
  (`|u|_{Ẇ^{j,p}} ≤ ‖u‖_{W^{k,p}}` for `j ≤ k`) and `WkpSpace.enorm_rpow_eq_sum` (for `p < ∞`,
  `‖u‖_{W^{k,p}}ᵖ = Σ_{j ≤ k} |u|_{Ẇ^{j,p}}ᵖ`).

## Implementation notes

* Here the extended Lᵖ seminorm is given by its integral formula on arbitrary functions,
  denoted by `eLpNormWithoutMeasurability`.
* **Seminorm only.** The homogeneous Sobolev space is treated through its seminorm, in the style
  of the extended seminorm condition `eLpNormWithoutMeasurability f p μ < ∞`: there is no predicate, no bundled normed type, no quotient by
  polynomials and no completeness claim. `Ẇ^{k,p}(Ω)` modulo polynomials of degree `< k` is
  complete only in favourable situations (e.g. `Ω = ℝⁿ` and `k < n/p` requires a further
  realization of the quotient as a function space), and the natural statements of PDE (a priori
  estimates, scaling, interpolation) only involve the seminorm.
* **Junk-free.** The seminorm is `∞` when `f` has no weak differentials up to order `k` on `Ω`
  (and not the value at the junk choice `weakIteratedFDeriv = 0`), so that
  `homogeneousWkpENorm μ Ω p k f < ∞` is the correct membership condition and the seminorm
  identities (`homogeneousWkpENorm_const_smul`, `homogeneousWkpENorm_add_le`, ...) need no
  hypotheses. Weak differentials up to order `k` include the local integrability on `Ω` of
  `f` and of the lower differentials (for `k ≥ 1`), but no integrability at infinity.
* For `k = 0` every function has weak differentials up to order `0`, and the seminorm is
  `eLpNormWithoutMeasurability f p (μ.restrict Ω)` for every `f` (no measurability or local integrability is
  required); since `eLpNormWithoutMeasurability` of a function which is not a.e. strongly measurable is not
  subadditive, the triangle inequality for `k = 0` assumes measurability.
* The pointwise norm of `D^k f` is the Frobenius norm of `FrobeniusMultilinear E F k`, as in
  `WkpSpace`; this requires an inner product on `E` (not on `F`).
-/

open MeasureTheory TopologicalSpace Filter
open scoped ContDiff ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {μ : Measure E} {Ω Ω' : Opens E} {p : ℝ≥0∞} {k j : ℕ} {f g : E → F}
  {D D₁ D₂ : (j : ℕ) → E → E [×j]→L[ℝ] F}

/-! ### The definition -/

open scoped Classical in
variable (μ Ω p k) in
/-- The **homogeneous Sobolev seminorm** `|f|_{Ẇ^{k,p}(Ω)} = ‖D^k f‖_{Lᵖ(Ω)}`: the `Lᵖ(Ω)` norm of
the weak `k`-th differential of `f`, measured pointwise in the Frobenius norm of
`FrobeniusMultilinear E F k`, if `f` has weak differentials up to order `k` on `Ω`; `∞`
otherwise. The homogeneous Sobolev space `Ẇ^{k,p}(Ω)` is `{f | homogeneousWkpENorm μ Ω p k f < ∞}`
(`homogeneousWkpENorm_lt_top_iff`). -/
def homogeneousWkpENorm (f : E → F) : ℝ≥0∞ :=
  if ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D then
    eLpNormWithoutMeasurability (fun x => FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω k f x)) p
      (μ.restrict Ω)
  else ⊤

omit [BorelSpace E] in
/-- If `∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D`, then `homogeneousWkpENorm μ Ω p k f` equals the
$L^{p}$ seminorm of `fun x => FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω k f x)` for
`μ.restrict Ω`. -/
theorem homogeneousWkpENorm_of_exists (h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    homogeneousWkpENorm μ Ω p k f = eLpNormWithoutMeasurability
      (fun x => FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω k f x)) p
        (μ.restrict Ω) := by
  rw [homogeneousWkpENorm, if_pos h]

omit [BorelSpace E] in
/-- Without weak differentials up to order `k`, the homogeneous seminorm is `∞`. -/
theorem homogeneousWkpENorm_of_not (h : ¬∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    homogeneousWkpENorm μ Ω p k f = ⊤ := by
  rw [homogeneousWkpENorm, if_neg h]

/-- **The homogeneous seminorm through any family of weak differentials**:
`|f|_{Ẇ^{k,p}(Ω)} = ‖D k‖_{Lᵖ(Ω)}` (Frobenius norm pointwise). -/
theorem HasWeakFTaylorSeriesUpTo.homogeneousWkpENorm_eq (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    homogeneousWkpENorm μ Ω p k f =
      eLpNormWithoutMeasurability (fun x => FrobeniusMultilinear.toFrobenius (D k x)) p (μ.restrict Ω) := by
  rw [homogeneousWkpENorm_of_exists ⟨D, h⟩]
  exact eLpNormWithoutMeasurability_congr_eNorm_ae
    ((h.weakIteratedFDeriv_ae_eq le_rfl).mono fun x hx => by rw [hx])

/-- **Order `0`**: `|f|_{Ẇ^{0,p}(Ω)} = ‖f‖_{Lᵖ(Ω)}`, for every `f` (no measurability or local
integrability is needed: every function has weak differentials up to order `0`). -/
@[simp]
theorem homogeneousWkpENorm_zero_order :
    homogeneousWkpENorm μ Ω p 0 f = eLpNormWithoutMeasurability f p (μ.restrict Ω) := by
  rw [(hasWeakFTaylorSeriesUpTo_zero_order (μ := μ) (Ω := Ω) f).homogeneousWkpENorm_eq,
    (hasWeakFTaylorSeriesUpTo_zero_order (μ := μ) (Ω := Ω) f).zero_eq]
  exact eLpNormWithoutMeasurability_congr_eNorm_ae (Eventually.of_forall fun x => by
    simp only [← ofReal_norm, FrobeniusMultilinear.norm_toFrobenius_continuousMultilinearCurryFin0_symm])

/-! ### Membership -/

omit [BorelSpace E] [CompleteSpace F] in
/-- The `Lᵖ(Ω)` norm of `toFrobenius ∘ A` is finite iff that of `A` is, for a.e. strongly
measurable `A`. -/
private theorem memLp_iff_eLpNorm_toFrobenius_lt_top {A : E → E [×j]→L[ℝ] F}
    (hA : AEStronglyMeasurable A (μ.restrict Ω)) :
    MemLp A p (μ.restrict Ω) ↔
      eLpNormWithoutMeasurability (fun x => FrobeniusMultilinear.toFrobenius (A x)) p (μ.restrict Ω) < ⊤ := by
  let L : (E [×j]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F j :=
    (FrobeniusMultilinear.continuousLinearEquiv E F j).symm
  have hm : AEStronglyMeasurable (fun x => FrobeniusMultilinear.toFrobenius (A x))
      (μ.restrict Ω) := L.continuous.comp_aestronglyMeasurable hA
  rw [eLpNormWithoutMeasurability_eq hm]
  exact ⟨fun h => (L.comp_memLp' h).eLpNorm_lt_top,
    fun h => (eLpNorm_mono hA fun x => FrobeniusMultilinear.norm_le_norm_toFrobenius (A x)).trans_lt h⟩

/-- **`W^{k,p}(Ω) ⊆ Ẇ^{j,p}(Ω)`** for `j ≤ k`. -/
theorem MemWkp.homogeneousWkpENorm_lt_top (h : MemWkp μ Ω p k f) (hj : j ≤ k) :
    homogeneousWkpENorm μ Ω p j f < ⊤ := by
  obtain ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  rw [(hD.of_le hj).homogeneousWkpENorm_eq]
  exact (memLp_iff_eLpNorm_toFrobenius_lt_top (hp j hj).aestronglyMeasurable).1 (hp j hj)

/-! ### Seminorm properties -/

/-- `|0|_{Ẇ^{k,p}} = 0`. -/
@[simp]
theorem homogeneousWkpENorm_zero : homogeneousWkpENorm μ Ω p k (0 : E → F) = 0 := by
  rw [HasWeakFTaylorSeriesUpTo.zero.homogeneousWkpENorm_eq]
  change eLpNormWithoutMeasurability (0 : E → FrobeniusMultilinear E F k) p (μ.restrict Ω) = 0
  rw [eLpNormWithoutMeasurability_eq aestronglyMeasurable_zero, eLpNorm_zero]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The existence of weak differentials is preserved by multiplication by a nonzero scalar. -/
theorem exists_hasWeakFTaylorSeriesUpTo_const_smul_iff {c : ℝ} (hc : c ≠ 0) :
    (∃ D, HasWeakFTaylorSeriesUpTo μ Ω k (c • f) D) ↔
      ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D := by
  refine ⟨fun ⟨D, hD⟩ => ⟨c⁻¹ • D, ?_⟩, fun ⟨D, hD⟩ => ⟨_, hD.const_smul c⟩⟩
  simpa [smul_smul, inv_mul_cancel₀ hc] using hD.const_smul c⁻¹

/-- **Homogeneity**: `|c f|_{Ẇ^{k,p}} = |c| |f|_{Ẇ^{k,p}}`, for every `f`. -/
theorem homogeneousWkpENorm_const_smul (c : ℝ) (f : E → F) :
    homogeneousWkpENorm μ Ω p k (c • f) = ‖c‖ₑ * homogeneousWkpENorm μ Ω p k f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D
  · obtain ⟨D, hD⟩ := h
    rw [(hD.const_smul c).homogeneousWkpENorm_eq, hD.homogeneousWkpENorm_eq,
      ← eLpNormWithoutMeasurability_const_smul]
    rfl
  · rw [homogeneousWkpENorm_of_not h, homogeneousWkpENorm_of_not
      ((exists_hasWeakFTaylorSeriesUpTo_const_smul_iff hc).not.2 h),
      ENNReal.mul_top (enorm_ne_zero.2 hc)]

/-- `|-f|_{Ẇ^{k,p}} = |f|_{Ẇ^{k,p}}`. -/
@[simp]
theorem homogeneousWkpENorm_neg (f : E → F) :
    homogeneousWkpENorm μ Ω p k (-f) = homogeneousWkpENorm μ Ω p k f := by
  rw [show -f = (-1 : ℝ) • f by simp, homogeneousWkpENorm_const_smul]
  simp

/-- The triangle inequality, given the measurability of the top differentials. -/
private theorem homogeneousWkpENorm_add_le_aux (hp : 1 ≤ p)
    (h₁ : HasWeakFTaylorSeriesUpTo μ Ω k f D₁) (h₂ : HasWeakFTaylorSeriesUpTo μ Ω k g D₂)
    (hm₁ : AEStronglyMeasurable (D₁ k) (μ.restrict Ω))
    (hm₂ : AEStronglyMeasurable (D₂ k) (μ.restrict Ω)) :
    homogeneousWkpENorm μ Ω p k (f + g) ≤
      homogeneousWkpENorm μ Ω p k f + homogeneousWkpENorm μ Ω p k g := by
  have hc := (FrobeniusMultilinear.continuous_toFrobenius (E₂ := E) (F₂ := F) (j := k))
  rw [(h₁.add h₂).homogeneousWkpENorm_eq, h₁.homogeneousWkpENorm_eq, h₂.homogeneousWkpENorm_eq]
  have hD₁ := hc.comp_aestronglyMeasurable hm₁
  have hD₂ := hc.comp_aestronglyMeasurable hm₂
  simp only [Pi.add_apply, FrobeniusMultilinear.toFrobenius_add]
  change eLpNormWithoutMeasurability
    ((fun x => FrobeniusMultilinear.toFrobenius (D₁ k x)) +
      (fun x => FrobeniusMultilinear.toFrobenius (D₂ k x))) p (μ.restrict Ω) ≤ _
  rw [eLpNormWithoutMeasurability_eq (hD₁.add hD₂), eLpNormWithoutMeasurability_eq hD₁,
    eLpNormWithoutMeasurability_eq hD₂]
  exact eLpNorm_add_le hp

/-- **Triangle inequality**, `k ≥ 1`, `1 ≤ p`: `|f + g|_{Ẇ^{k,p}} ≤ |f|_{Ẇ^{k,p}} + |g|_{Ẇ^{k,p}}`,
for all `f, g`. -/
theorem homogeneousWkpENorm_add_le (hk : 0 < k) (hp : 1 ≤ p) (f g : E → F) :
    homogeneousWkpENorm μ Ω p k (f + g) ≤
      homogeneousWkpENorm μ Ω p k f + homogeneousWkpENorm μ Ω p k g := by
  by_cases hf : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D
  · by_cases hg : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k g D
    · obtain ⟨D₁, h₁⟩ := hf
      obtain ⟨D₂, h₂⟩ := hg
      exact homogeneousWkpENorm_add_le_aux hp h₁ h₂ (h₁.aestronglyMeasurable_top hk)
        (h₂.aestronglyMeasurable_top hk)
    · rw [homogeneousWkpENorm_of_not hg, add_top]
      exact le_top
  · rw [homogeneousWkpENorm_of_not hf, top_add]
    exact le_top

/-! ### Vanishing -/

section Smooth

variable [μ.IsAddHaarMeasure]

/-- **Smooth functions**: for `f ∈ C^k(Ω)`, `|f|_{Ẇ^{k,p}(Ω)} = ‖D^k f‖_{Lᵖ(Ω)}` with the classical
differential. -/
theorem homogeneousWkpENorm_of_contDiffOn (hf : ContDiffOn ℝ k f Ω) :
    homogeneousWkpENorm μ Ω p k f = eLpNormWithoutMeasurability
      (fun x => FrobeniusMultilinear.toFrobenius (iteratedFDeriv ℝ k f x)) p (μ.restrict Ω) :=
  (hasWeakFTaylorSeriesUpTo_iteratedFDeriv hf).homogeneousWkpENorm_eq

/-- The homogeneous seminorm vanishes on `C^k(Ω)` functions with `D^k f = 0` on `Ω`. -/
theorem homogeneousWkpENorm_eq_zero_of_contDiffOn (hf : ContDiffOn ℝ k f Ω)
    (h0 : ∀ x ∈ Ω, iteratedFDeriv ℝ k f x = 0) : homogeneousWkpENorm μ Ω p k f = 0 := by
  rw [homogeneousWkpENorm_of_contDiffOn hf]
  have heq : (fun x => FrobeniusMultilinear.toFrobenius (iteratedFDeriv ℝ k f x))
      =ᵐ[μ.restrict Ω] (0 : E → FrobeniusMultilinear E F k) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simp [h0 x hx]
  rw [eLpNormWithoutMeasurability_congr_eNorm_ae (heq.fun_comp eNorm),
    eLpNormWithoutMeasurability_eq aestronglyMeasurable_zero, eLpNorm_zero]

/-- **Constants** have vanishing homogeneous seminorm of every order `k ≥ 1`. -/
@[simp]
theorem homogeneousWkpENorm_const (hk : 0 < k) (c : F) :
    homogeneousWkpENorm μ Ω p k (fun _ : E => c) = 0 :=
  homogeneousWkpENorm_eq_zero_of_contDiffOn contDiffOn_const fun _ _ => by
    rw [iteratedFDeriv_const_of_ne hk.ne']; rfl

end Smooth

/-! ### Comparison with the Sobolev norm -/

namespace WkpSpace

variable [Fact (1 ≤ p)]

end WkpSpace

end PDEResLib
