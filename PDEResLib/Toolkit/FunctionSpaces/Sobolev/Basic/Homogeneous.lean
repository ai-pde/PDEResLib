import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space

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
  `PDEResLib.homogeneousWkpENorm_zero_order`: for `k = 0` it is `eLpNorm f p (μ.restrict Ω)`.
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
* Comparison with the Sobolev norm: `WkpSpace.eLpNorm_weakIteratedFDeriv_le_enorm`,
  `WkpSpace.eLpNorm_add_eLpNorm_weakFDeriv_le_enorm`, `WkpSpace.homogeneousWkpENorm_le_enorm`
  (`|u|_{Ẇ^{j,p}} ≤ ‖u‖_{W^{k,p}}` for `j ≤ k`) and `WkpSpace.enorm_rpow_eq_sum` (for `p < ∞`,
  `‖u‖_{W^{k,p}}ᵖ = Σ_{j ≤ k} |u|_{Ẇ^{j,p}}ᵖ`).

## Implementation notes

* Here the extended Lᵖ seminorm is given by its integral formula on arbitrary functions,
  denoted by `eLpNorm`.
* **Seminorm only.** The homogeneous Sobolev space is treated through its seminorm, in the style
  of the extended seminorm condition `eLpNorm f p μ < ∞`: there is no predicate, no bundled normed
  type, no quotient by polynomials and no completeness claim. `Ẇ^{k,p}(Ω)` modulo polynomials of
  degree `< k` is complete only in favourable situations (e.g. `Ω = ℝⁿ` and `k < n/p` requires a
  further realization of the quotient as a function space), and the natural statements of PDE (a
  priori estimates, scaling, interpolation) only involve the seminorm.
* **Junk-free.** The seminorm is `∞` when `f` has no weak differentials up to order `k` on `Ω`
  (and not the value at the junk choice `weakIteratedFDeriv = 0`), so that
  `homogeneousWkpENorm μ Ω p k f < ∞` is the correct membership condition and the seminorm
  identities (`homogeneousWkpENorm_const_smul`, `homogeneousWkpENorm_add_le`, ...) need no
  hypotheses. Weak differentials up to order `k` include the local integrability on `Ω` of
  `f` and of the lower differentials (for `k ≥ 1`), but no integrability at infinity.
* For `k = 0` every function has weak differentials up to order `0`, and the seminorm is
  `eLpNorm f p (μ.restrict Ω)` for every `f` (no measurability or local integrability is
  required); since `eLpNorm` of a function which is not a.e. strongly measurable is not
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
    eLpNorm (fun x ↦ FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω k f x)) p
      (μ.restrict Ω)
  else ⊤

omit [BorelSpace E] in
/-- If `∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D`, then `homogeneousWkpENorm μ Ω p k f` equals the
$L^{p}$ seminorm of `fun x ↦ FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω k f x)` for
`μ.restrict Ω`. -/
theorem homogeneousWkpENorm_of_exists (h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    homogeneousWkpENorm μ Ω p k f = eLpNorm
      (fun x ↦ FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω k f x)) p
        (μ.restrict Ω) := by
  rw [homogeneousWkpENorm, ite_eq_left h]

omit [BorelSpace E] in
/-- Without weak differentials up to order `k`, the homogeneous seminorm is `∞`. -/
theorem homogeneousWkpENorm_of_not (h : ¬∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    homogeneousWkpENorm μ Ω p k f = ⊤ := by
  rw [homogeneousWkpENorm, ite_eq_right h]

omit [BorelSpace E] in
/-- A function with finite homogeneous seminorm has weak differentials up to order `k`. -/
theorem exists_hasWeakFTaylorSeriesUpTo_of_homogeneousWkpENorm_ne_top
    (h : homogeneousWkpENorm μ Ω p k f ≠ ⊤) : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D := by
  by_contra h'
  exact h (homogeneousWkpENorm_of_not h')

/-- **The homogeneous seminorm through any family of weak differentials**:
`|f|_{Ẇ^{k,p}(Ω)} = ‖D k‖_{Lᵖ(Ω)}` (Frobenius norm pointwise). -/
theorem HasWeakFTaylorSeriesUpTo.homogeneousWkpENorm_eq (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    homogeneousWkpENorm μ Ω p k f =
      eLpNorm (fun x ↦ FrobeniusMultilinear.toFrobenius (D k x)) p (μ.restrict Ω) := by
  rw [homogeneousWkpENorm_of_exists ⟨D, h⟩]
  exact eLpNorm_congr_ae ((h.weakIteratedFDeriv_ae_eq le_rfl).mono fun x hx ↦ by simp only [hx])

/-- **Order `0`**: `|f|_{Ẇ^{0,p}(Ω)} = ‖f‖_{Lᵖ(Ω)}`, for every `f` (no measurability or local
integrability is needed: every function has weak differentials up to order `0`). -/
@[simp]
theorem homogeneousWkpENorm_zero_order :
    homogeneousWkpENorm μ Ω p 0 f = eLpNorm f p (μ.restrict Ω) := by
  rw [(hasWeakFTaylorSeriesUpTo_zero_order (μ := μ) (Ω := Ω) f).homogeneousWkpENorm_eq,
    (hasWeakFTaylorSeriesUpTo_zero_order (μ := μ) (Ω := Ω) f).zero_eq]
  refine eLpNorm_congr_norm_ae_of_iff
    (FrobeniusMultilinear.aestronglyMeasurable_toFrobenius_iff.trans
      (continuousMultilinearCurryFin0 ℝ E
        F).symm.toHomeomorph.isEmbedding.aestronglyMeasurable_comp_iff)
    (Eventually.of_forall fun x ↦ ?_)
  rw [FrobeniusMultilinear.norm_toFrobenius_continuousMultilinearCurryFin0_symm]

/-! ### Membership -/

omit [BorelSpace E] [CompleteSpace F] in
/-- The `Lᵖ(Ω)` norm of `toFrobenius ∘ A` is finite iff that of `A` is, for a.e. strongly
measurable `A` and `p ≠ 0`. -/
private theorem memLp_iff_eLpNorm_toFrobenius_lt_top {A : E → E [×j]→L[ℝ] F}
    (hp0 : p ≠ 0) (hA : AEStronglyMeasurable A (μ.restrict Ω)) :
    MemLp A p (μ.restrict Ω) ↔
      eLpNorm (fun x ↦ FrobeniusMultilinear.toFrobenius (A x)) p (μ.restrict Ω) < ⊤ := by
  let L : (E [×j]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F j :=
    (FrobeniusMultilinear.continuousLinearEquiv E F j).symm
  have hm : AEStronglyMeasurable (fun x ↦ FrobeniusMultilinear.toFrobenius (A x))
      (μ.restrict Ω) := L.continuous.comp_aestronglyMeasurable hA
  exact ⟨fun h ↦ (L.comp_memLp' h).eLpNorm_lt_top,
    fun h ↦ (memLp_iff_eLpNorm_of_ne_zero hp0).2 <|
      (eLpNorm_mono hA fun x ↦ FrobeniusMultilinear.norm_le_norm_toFrobenius (A x)).trans_lt h⟩

/-- **The homogeneous Sobolev space `Ẇ^{k,p}(Ω)`, `k ≥ 1`, `p ≠ 0`**: `|f|_{Ẇ^{k,p}(Ω)} < ∞` iff `f`
has weak differentials up to order `k` on `Ω` with the top one in `Lᵖ(Ω)`. -/
theorem homogeneousWkpENorm_lt_top_iff (hp0 : p ≠ 0) (hk : 0 < k) :
    homogeneousWkpENorm μ Ω p k f < ⊤ ↔
      ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D ∧ MemLp (D k) p (μ.restrict Ω) := by
  refine ⟨fun h ↦ ?_, fun ⟨D, hD, hp⟩ ↦ ?_⟩
  · obtain ⟨D, hD⟩ := exists_hasWeakFTaylorSeriesUpTo_of_homogeneousWkpENorm_ne_top h.ne
    rw [hD.homogeneousWkpENorm_eq] at h
    exact ⟨D, hD, (memLp_iff_eLpNorm_toFrobenius_lt_top hp0 (hD.aestronglyMeasurable_top hk)).2 h⟩
  · rw [hD.homogeneousWkpENorm_eq]
    exact (memLp_iff_eLpNorm_toFrobenius_lt_top hp0 hp.aestronglyMeasurable).1 hp

/-- **The homogeneous Sobolev space `Ẇ^{k,p}(Ω)`, all `k`**: for `p ≠ 0`, `|f|_{Ẇ^{k,p}(Ω)} < ∞` iff
`f` has weak differentials up to order `k` on `Ω` with the top one in `Lᵖ(Ω)`. -/
theorem homogeneousWkpENorm_lt_top_iff_of_aestronglyMeasurable (hp0 : p ≠ 0) :
    homogeneousWkpENorm μ Ω p k f < ⊤ ↔
      ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D ∧ MemLp (D k) p (μ.restrict Ω) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [homogeneousWkpENorm_zero_order, ← memLp_iff_eLpNorm_of_ne_zero hp0, ← memWkp_zero_iff,
      memWkp_iff]
    exact exists_congr fun D ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ h 0 le_rfl, fun h i hi ↦ (Nat.le_zero.1 hi) ▸ h⟩
  · exact homogeneousWkpENorm_lt_top_iff hp0 hk

/-- **`W^{k,p}(Ω) ⊆ Ẇ^{j,p}(Ω)`** for `j ≤ k`. -/
theorem MemWkp.homogeneousWkpENorm_lt_top (h : MemWkp μ Ω p k f) (hj : j ≤ k) :
    homogeneousWkpENorm μ Ω p j f < ⊤ := by
  obtain ⟨D, hD, hp⟩ := h.exists_hasWeakFTaylorSeriesUpTo
  rw [(hD.of_le hj).homogeneousWkpENorm_eq]
  exact ((FrobeniusMultilinear.continuousLinearEquiv E F j).symm.toContinuousLinearMap.comp_memLp'
    (hp j hj)).eLpNorm_lt_top

/-- **`W^{k,p}(Ω) = ⋂_{j ≤ k} Ẇ^{j,p}(Ω)`**: `f ∈ W^{k,p}(Ω)` iff `f` is a.e. strongly measurable
on `Ω` and `|f|_{Ẇ^{j,p}(Ω)} < ∞` for all `j ≤ k` (`p ≠ 0`). -/
theorem memWkp_iff_forall_homogeneousWkpENorm_lt_top (hp0 : p ≠ 0) :
    MemWkp μ Ω p k f ↔ AEStronglyMeasurable f (μ.restrict Ω) ∧
      ∀ j ≤ k, homogeneousWkpENorm μ Ω p j f < ⊤ := by
  refine ⟨fun h ↦ ⟨h.aestronglyMeasurable, fun j hj ↦ h.homogeneousWkpENorm_lt_top hj⟩,
    fun ⟨hf, h⟩ ↦ ?_⟩
  obtain ⟨D, hD, -⟩ :=
    (homogeneousWkpENorm_lt_top_iff_of_aestronglyMeasurable hp0).1 (h k le_rfl)
  refine memWkp_iff.2 ⟨D, hD, fun j hj ↦ ?_⟩
  obtain ⟨D', hD', hp⟩ := (homogeneousWkpENorm_lt_top_iff_of_aestronglyMeasurable hp0).1 (h j hj)
  exact hp.ae_eq (hD'.ae_eq (hD.of_le hj) le_rfl)

/-! ### Seminorm properties -/

/-- `|0|_{Ẇ^{k,p}} = 0`. -/
@[simp]
theorem homogeneousWkpENorm_zero : homogeneousWkpENorm μ Ω p k (0 : E → F) = 0 := by
  rw [HasWeakFTaylorSeriesUpTo.zero.homogeneousWkpENorm_eq]
  change eLpNorm (0 : E → FrobeniusMultilinear E F k) p (μ.restrict Ω) = 0
  rw [eLpNorm_zero]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The existence of weak differentials is preserved by multiplication by a nonzero scalar. -/
theorem exists_hasWeakFTaylorSeriesUpTo_const_smul_iff {c : ℝ} (hc : c ≠ 0) :
    (∃ D, HasWeakFTaylorSeriesUpTo μ Ω k (c • f) D) ↔
      ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D := by
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨c⁻¹ • D, ?_⟩, fun ⟨D, hD⟩ ↦ ⟨_, hD.const_smul c⟩⟩
  simpa [smul_smul, inv_mul_cancel₀ hc] using hD.const_smul c⁻¹

/-- **Homogeneity**: `|c f|_{Ẇ^{k,p}} = |c| |f|_{Ẇ^{k,p}}`, for every `f`. -/
theorem homogeneousWkpENorm_const_smul (c : ℝ) (f : E → F) :
    homogeneousWkpENorm μ Ω p k (c • f) = ‖c‖ₑ * homogeneousWkpENorm μ Ω p k f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D
  · obtain ⟨D, hD⟩ := h
    rw [(hD.const_smul c).homogeneousWkpENorm_eq, hD.homogeneousWkpENorm_eq,
      ← eLpNorm_const_smul]
    rfl
  · rw [homogeneousWkpENorm_of_not h, homogeneousWkpENorm_of_not
      ((exists_hasWeakFTaylorSeriesUpTo_const_smul_iff hc).not.2 h),
      ENNReal.mul_top (eNorm_ne_zero.2 hc)]

/-- `|-f|_{Ẇ^{k,p}} = |f|_{Ẇ^{k,p}}`. -/
@[simp]
theorem homogeneousWkpENorm_neg (f : E → F) :
    homogeneousWkpENorm μ Ω p k (-f) = homogeneousWkpENorm μ Ω p k f := by
  rw [show -f = (-1 : ℝ) • f by simp, homogeneousWkpENorm_const_smul]
  simp

/-- The homogeneous seminorm only depends on the a.e. class of `f` on `Ω`. -/
theorem homogeneousWkpENorm_congr_ae (hfg : f =ᵐ[μ.restrict Ω] g) :
    homogeneousWkpENorm μ Ω p k f = homogeneousWkpENorm μ Ω p k g := by
  by_cases h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D
  · obtain ⟨D, hD⟩ := h
    rw [homogeneousWkpENorm_of_exists ⟨D, hD⟩, homogeneousWkpENorm_of_exists ⟨_, hD.congr_ae hfg⟩]
    exact eLpNorm_congr_ae ((weakIteratedFDeriv_congr_ae (j := k) hfg).mono fun x hx ↦ by
      simp only [hx])
  · have hg : ¬∃ D, HasWeakFTaylorSeriesUpTo μ Ω k g D := fun ⟨_, hD⟩ ↦
      h ⟨_, hD.congr_ae hfg.symm⟩
    rw [homogeneousWkpENorm_of_not h, homogeneousWkpENorm_of_not hg]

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
  change eLpNorm
    ((fun x ↦ FrobeniusMultilinear.toFrobenius (D₁ k x)) +
      (fun x ↦ FrobeniusMultilinear.toFrobenius (D₂ k x))) p (μ.restrict Ω) ≤ _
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

/-- **Triangle inequality**, all `k`, `1 ≤ p`. No measurability is needed. -/
theorem homogeneousWkpENorm_add_le_of_aestronglyMeasurable (hp : 1 ≤ p) :
    homogeneousWkpENorm μ Ω p k (f + g) ≤
      homogeneousWkpENorm μ Ω p k f + homogeneousWkpENorm μ Ω p k g := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [homogeneousWkpENorm_zero_order]
    exact eLpNorm_add_le hp
  · exact homogeneousWkpENorm_add_le hk hp f g

/-- `|f - g|_{Ẇ^{k,p}} ≤ |f|_{Ẇ^{k,p}} + |g|_{Ẇ^{k,p}}` (`k ≥ 1`, `1 ≤ p`). -/
theorem homogeneousWkpENorm_sub_le (hk : 0 < k) (hp : 1 ≤ p) (f g : E → F) :
    homogeneousWkpENorm μ Ω p k (f - g) ≤
      homogeneousWkpENorm μ Ω p k f + homogeneousWkpENorm μ Ω p k g := by
  rw [sub_eq_add_neg, ← homogeneousWkpENorm_neg (μ := μ) (Ω := Ω) (p := p) (k := k) g]
  exact homogeneousWkpENorm_add_le hk hp f (-g)

/-- **Restriction**: `|f|_{Ẇ^{k,p}(Ω')} ≤ |f|_{Ẇ^{k,p}(Ω)}` for `Ω' ⊆ Ω`. -/
theorem homogeneousWkpENorm_mono_set (hΩ : Ω' ≤ Ω) (f : E → F) :
    homogeneousWkpENorm μ Ω' p k f ≤ homogeneousWkpENorm μ Ω p k f := by
  by_cases h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D
  · obtain ⟨D, hD⟩ := h
    rw [(hD.mono_set hΩ).homogeneousWkpENorm_eq, hD.homogeneousWkpENorm_eq]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hΩ le_rfl)
  · rw [homogeneousWkpENorm_of_not h]
    exact le_top

/-- Postcomposition with a continuous linear map `A` of the values:
`|A ∘ f|_{Ẇ^{k,p}} ≤ ‖A‖ |f|_{Ẇ^{k,p}}`, for every `f` with weak differentials up to order `k`
(otherwise the right side is `∞` unless `A = 0`). -/
theorem HasWeakFTaylorSeriesUpTo.homogeneousWkpENorm_continuousLinearMap_comp_le (A : F →L[ℝ] G)
    (h : HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    homogeneousWkpENorm μ Ω p k (fun x ↦ A (f x)) ≤ ‖A‖ₑ * homogeneousWkpENorm μ Ω p k f := by
  rw [(h.continuousLinearMap_comp A).homogeneousWkpENorm_eq, h.homogeneousWkpENorm_eq]
  by_cases hDm : AEStronglyMeasurable (D k) (μ.restrict Ω)
  swap
  · -- the right side is `∞`, unless `A = 0`
    rcases eq_or_ne A 0 with rfl | hA
    · have h0 : (fun x ↦ FrobeniusMultilinear.toFrobenius
          ((0 : F →L[ℝ] G).compContinuousMultilinearMap (D k x))) =
          (0 : E → FrobeniusMultilinear E G k) := by
        funext x
        ext v
        simp
      rw [h0, eLpNorm_zero]
      exact zero_le
    · rw [eLpNorm_of_not_aestronglyMeasurable
        (FrobeniusMultilinear.aestronglyMeasurable_toFrobenius_iff.not.2 hDm),
        ENNReal.mul_top (by
          rw [← ofReal_norm]; exact (ENNReal.ofReal_pos.2 (norm_pos_iff.2 hA)).ne')]
      exact le_top
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'
    (FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) F G
      A).continuous.comp_aestronglyMeasurable hDm)) (c := ‖A‖₊)
    (Eventually.of_forall fun x ↦ ?_) p
  have hx : ‖FrobeniusMultilinear.toFrobenius (A.compContinuousMultilinearMap (D k x))‖ ≤
      ‖A‖ * ‖FrobeniusMultilinear.toFrobenius (D k x)‖ := by
    rw [FrobeniusMultilinear.norm_eq_sqrt_sum_std, FrobeniusMultilinear.norm_eq_sqrt_sum_std,
      ← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
  have := ENNReal.ofReal_le_ofReal hx
  rwa [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm] at this

/-! ### Vanishing -/

/-- For `f` in `Ẇ^{k,p}(Ω)` (`p ≠ 0`), `|f|_{Ẇ^{k,p}(Ω)} = 0` iff `D^k f = 0` a.e. on `Ω`. -/
theorem homogeneousWkpENorm_eq_zero_iff (hp : p ≠ 0) (hk : 0 < k)
    (h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω k f D) :
    homogeneousWkpENorm μ Ω p k f = 0 ↔ weakIteratedFDeriv μ Ω k f =ᵐ[μ.restrict Ω] 0 := by
  obtain ⟨D, hD⟩ := h
  have hm : AEStronglyMeasurable (fun x ↦ FrobeniusMultilinear.toFrobenius
      (weakIteratedFDeriv μ Ω k f x)) (μ.restrict Ω) :=
    FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
      ((hD.aestronglyMeasurable_top hk).congr (hD.weakIteratedFDeriv_ae_eq le_rfl).symm)
  rw [homogeneousWkpENorm_of_exists ⟨D, hD⟩, eLpNorm_eq_zero_iff hp]
  exact ⟨fun h ↦ h.mono fun x hx ↦ congrArg FrobeniusMultilinear.ofFrobenius hx,
    fun h ↦ h.mono fun x hx ↦ by simp [hx]⟩

section Smooth

variable [μ.IsAddHaarMeasure]

/-- **Smooth functions**: for `f ∈ C^k(Ω)`, `|f|_{Ẇ^{k,p}(Ω)} = ‖D^k f‖_{Lᵖ(Ω)}` with the classical
differential. -/
theorem homogeneousWkpENorm_of_contDiffOn (hf : ContDiffOn ℝ k f Ω) :
    homogeneousWkpENorm μ Ω p k f = eLpNorm
      (fun x ↦ FrobeniusMultilinear.toFrobenius (iteratedFDeriv ℝ k f x)) p (μ.restrict Ω) :=
  (hasWeakFTaylorSeriesUpTo_iteratedFDeriv hf).homogeneousWkpENorm_eq

/-- The homogeneous seminorm vanishes on `C^k(Ω)` functions with `D^k f = 0` on `Ω`. -/
theorem homogeneousWkpENorm_eq_zero_of_contDiffOn (hf : ContDiffOn ℝ k f Ω)
    (h0 : ∀ x ∈ Ω, iteratedFDeriv ℝ k f x = 0) : homogeneousWkpENorm μ Ω p k f = 0 := by
  rw [homogeneousWkpENorm_of_contDiffOn hf]
  have heq : (fun x ↦ FrobeniusMultilinear.toFrobenius (iteratedFDeriv ℝ k f x))
      =ᵐ[μ.restrict Ω] (0 : E → FrobeniusMultilinear E F k) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simp [h0 x hx]
  rw [eLpNorm_congr_ae heq, eLpNorm_zero]

/-- **Constants** have vanishing homogeneous seminorm of every order `k ≥ 1`. -/
@[simp]
theorem homogeneousWkpENorm_const (hk : k ≠ 0) (c : F) :
    homogeneousWkpENorm μ Ω p k (fun _ : E ↦ c) = 0 :=
  homogeneousWkpENorm_eq_zero_of_contDiffOn contDiffOn_const fun _ _ ↦ by
    rw [iteratedFDeriv_const_of_ne hk]; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
omit [InnerProductSpace ℝ E] in
/-- The `k`-th differential of the homogeneous polynomial `x ↦ A (x, …, x)` of degree `j < k`
vanishes. -/
private theorem iteratedFDeriv_comp_diagonal_eq_zero [NormedSpace ℝ E]
    {j : ℕ} (A : E [×j]→L[ℝ] F) {k : ℕ}
    (hjk : j < k) : iteratedFDeriv ℝ k (fun x ↦ A fun _ ↦ x) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = j + 1 + i := ⟨k - (j + 1), by omega⟩
  induction i with
  | zero =>
    have hconst : iteratedFDeriv ℝ j (fun x ↦ A fun _ ↦ x) = fun _ ↦
        iteratedFDeriv ℝ j (fun x ↦ A fun _ ↦ x) 0 := by
      funext x
      ext v
      rw [ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal,
        ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
    funext x
    rw [Nat.add_zero, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hconst,
      fderiv_const_apply]
    ext
    rfl
  | succ i ih =>
    funext x
    rw [← Nat.add_assoc, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih (by omega)]
    rw [show (0 : E → E [×(j + 1 + i)]→L[ℝ] F) = fun _ ↦ 0 from rfl, fderiv_const_apply]
    ext
    rfl

/-- **Polynomials of degree `< k`** have vanishing homogeneous seminorm of order `k`:
`|Σ_{j < k} A_j (x, …, x)|_{Ẇ^{k,p}} = 0` for continuous `j`-multilinear maps `A_j`. -/
theorem homogeneousWkpENorm_polynomial (A : (j : ℕ) → E [×j]→L[ℝ] F) :
    homogeneousWkpENorm μ Ω p k (fun x ↦ ∑ j ∈ Finset.range k, A j fun _ ↦ x) = 0 := by
  have hc : ∀ j, ContDiff ℝ ∞ (fun x : E ↦ A j fun _ ↦ x) := fun j ↦
    (A j).contDiff.comp (contDiff_pi.2 fun _ ↦ contDiff_id)
  refine homogeneousWkpENorm_eq_zero_of_contDiffOn
    (ContDiff.contDiffOn (ContDiff.sum fun j _ ↦ (hc j).of_le (by exact_mod_cast le_top)))
    fun x _ ↦ ?_
  rw [iteratedFDeriv_fun_sum_apply fun j _ ↦
    ((hc j).of_le (by exact_mod_cast le_top)).contDiffAt]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [iteratedFDeriv_comp_diagonal_eq_zero (A j) (Finset.mem_range.1 hj)]; rfl

end Smooth

/-! ### Comparison with the Sobolev norm -/

namespace WkpSpace

variable [Fact (1 ≤ p)]

/-- The homogeneous seminorm of order `j ≤ k` of `u ∈ W^{k,p}(Ω)` is the norm of `D^j u` in
`Lᵖ(Ω; FrobeniusMultilinear E F j)`. -/
theorem homogeneousWkpENorm_eq_enorm_derivLp (u : WkpSpace μ Ω p k F) (hj : j ≤ k) :
    homogeneousWkpENorm μ Ω p j u = ‖derivLp j hj u‖ₑ := by
  rw [enorm_derivLp, homogeneousWkpENorm_of_exists ⟨_, u.memWkp.hasWeakFTaylorSeriesUpTo.of_le hj⟩]

/-- **Comparison with the Sobolev norm**: `|u|_{Ẇ^{j,p}(Ω)} ≤ ‖u‖_{W^{k,p}(Ω)}` for `j ≤ k`. -/
theorem homogeneousWkpENorm_le_enorm (u : WkpSpace μ Ω p k F) (hj : j ≤ k) :
    homogeneousWkpENorm μ Ω p j u ≤ ‖u‖ₑ := by
  rw [homogeneousWkpENorm_eq_enorm_derivLp u hj, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_derivLp_le j hj u)

/-- `‖D^i u‖_{Lᵖ(Ω)} ≤ ‖u‖_{W^{k,p}(Ω)}` for `i ≤ k` (operator norms pointwise). -/
theorem eLpNorm_weakIteratedFDeriv_le_enorm (u : WkpSpace μ Ω p k F) {i : ℕ} (hi : i ≤ k) :
    eLpNorm (weakIteratedFDeriv μ Ω i u) p (μ.restrict Ω) ≤ ‖u‖ₑ := by
  refine le_trans ?_ (homogeneousWkpENorm_le_enorm u hi)
  rw [homogeneousWkpENorm_of_exists ⟨_, u.memWkp.hasWeakFTaylorSeriesUpTo.of_le hi⟩]
  exact eLpNorm_mono (u.memWkp.memLp_weakIteratedFDeriv hi).aestronglyMeasurable fun x ↦
    FrobeniusMultilinear.norm_le_norm_toFrobenius _

/-- `‖Du‖_{Lᵖ(Ω)} ≤ ‖u‖_{W^{k,p}(Ω)}` for `k ≥ 1` (operator norm pointwise). -/
theorem eLpNorm_weakFDeriv_le_enorm (u : WkpSpace μ Ω p k F) (hk : 1 ≤ k) :
    eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) ≤ ‖u‖ₑ := by
  rw [eLpNorm_weakFDeriv]
  exact eLpNorm_weakIteratedFDeriv_le_enorm u hk

/-- `‖u‖_{Lᵖ(Ω)} + ‖Du‖_{Lᵖ(Ω)} ≤ 2 ‖u‖_{W^{k,p}(Ω)}` for `k ≥ 1`: estimates by the left-hand side
are estimates by the norm of the bundled space. -/
theorem eLpNorm_add_eLpNorm_weakFDeriv_le_enorm (u : WkpSpace μ Ω p k F) (hk : 1 ≤ k) :
    eLpNorm u p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) ≤ 2 * ‖u‖ₑ := by
  have h := homogeneousWkpENorm_le_enorm u (Nat.zero_le k)
  rw [homogeneousWkpENorm_zero_order] at h
  rw [two_mul]
  exact add_le_add h (eLpNorm_weakFDeriv_le_enorm u hk)

/-- **The Sobolev norm as a sum of homogeneous seminorms**: for `p < ∞`,
`‖u‖_{W^{k,p}(Ω)}ᵖ = Σ_{j ≤ k} |u|_{Ẇ^{j,p}(Ω)}ᵖ`. -/
theorem enorm_rpow_eq_sum (hp : p ≠ ⊤) (u : WkpSpace μ Ω p k F) :
    ‖u‖ₑ ^ p.toReal = ∑ j : Fin (k + 1), homogeneousWkpENorm μ Ω p j u ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  simp_rw [homogeneousWkpENorm_eq_enorm_derivLp u (Nat.lt_succ_iff.1 (Fin.is_lt _)),
    ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity, norm_eq_sum hp,
    ← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ by positivity), one_div_mul_cancel hp0.ne',
    Real.rpow_one]

end WkpSpace

end PDEResLib
