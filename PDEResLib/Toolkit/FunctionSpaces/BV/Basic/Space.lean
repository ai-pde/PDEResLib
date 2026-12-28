import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Variation

/-!
# The Banach space `BV(Ω; F)`

`PDEResLib.BVSpace μ Ω F` is the space of (a.e. classes of) functions `u ∈ L¹(Ω; F)` with finite
total variation, with the norm

  `‖u‖ = ‖u‖_{L¹(Ω)} + |Du|(Ω)`.

## Main results

* `PDEResLib.BVSpace.norm_def`: the formula for the norm.
* `PDEResLib.BVSpace.instCompleteSpace`: **`BV(Ω; F)` is a Banach space** for complete `F`. The
  proof uses completeness of `L¹(Ω; F)` and lower semicontinuity of the variation.
* `PDEResLib.BVSpace.toLpL`: the inclusion `BV(Ω; F) → L¹(Ω; F)` is continuous, of norm at most `1`.
* `PDEResLib.MemBV.toBVSpace`: the element of `BV(Ω; F)` given by a function of bounded variation.
-/

open MeasureTheory TopologicalSpace Filter Topology
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {u : E → F}

omit [OpensMeasurableSpace E] in
/-- An element of `L¹(Ω)` is of bounded variation iff its variation is finite. -/
theorem memBV_coeFn_iff (f : Lp F 1 (μ.restrict Ω)) : MemBV μ Ω f ↔ variation μ Ω f < ∞ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨Lp.memLp f, h⟩⟩

variable (μ Ω F) in
/-- The elements of `L¹(Ω; F)` of bounded variation, as a subspace of `L¹(Ω; F)`. -/
def bvSubmodule : Submodule ℝ (Lp F 1 (μ.restrict Ω)) where
  carrier := {f | MemBV μ Ω f}
  zero_mem' := MemBV.zero.congr_ae (Lp.coeFn_zero _ _ _).symm
  add_mem' hf hg := (MemBV.add hf hg).congr_ae (Lp.coeFn_add _ _).symm
  smul_mem' c _ hf := (MemBV.const_smul hf c).congr_ae (Lp.coeFn_smul _ _).symm

variable (μ Ω F) in
/-- The space **`BV(Ω; F)`** of functions of bounded variation, with the norm
`‖u‖_{L¹(Ω)} + |Du|(Ω)`. -/
def BVSpace : Type _ := bvSubmodule μ Ω F

namespace BVSpace

/-- `BV(Ω; F)` is an additive group, as a subspace of `L¹(Ω; F)`. -/
instance instAddCommGroup : AddCommGroup (BVSpace μ Ω F) :=
  inferInstanceAs (AddCommGroup (bvSubmodule μ Ω F))

/-- `BV(Ω; F)` is a real vector space, as a subspace of `L¹(Ω; F)`. -/
instance instModule : Module ℝ (BVSpace μ Ω F) :=
  inferInstanceAs (Module ℝ (bvSubmodule μ Ω F))

variable (μ Ω F) in
/-- The inclusion of `BV(Ω; F)` in `L¹(Ω; F)`, as a linear map. -/
def toLpₗ : BVSpace μ Ω F →ₗ[ℝ] Lp F 1 (μ.restrict Ω) := (bvSubmodule μ Ω F).subtype

/-- An element of `BV(Ω; F)` is determined by its class in `L¹(Ω; F)`. -/
theorem toLpₗ_injective : Function.Injective (toLpₗ μ Ω F) := Subtype.val_injective

/-- An element of `BV(Ω; F)` as a function. -/
instance instCoeFun : CoeFun (BVSpace μ Ω F) fun _ ↦ E → F := ⟨fun f ↦ toLpₗ μ Ω F f⟩

/-- An element of `BV(Ω; F)` is of bounded variation. -/
theorem memBV (f : BVSpace μ Ω F) : MemBV μ Ω f := f.property

/-- The element of `BV(Ω; F)` given by an element of `L¹(Ω; F)` of bounded variation. -/
def mk (f : Lp F 1 (μ.restrict Ω)) (hf : MemBV μ Ω f) : BVSpace μ Ω F := ⟨f, hf⟩

/-- The class in `L¹(Ω; F)` of `mk f hf` is `f`. -/
@[simp]
theorem toLpₗ_mk (f : Lp F 1 (μ.restrict Ω)) (hf : MemBV μ Ω f) : toLpₗ μ Ω F (mk f hf) = f := rfl

/-- The variation of a sum of classes. -/
private theorem variation_toLpₗ_add_le (f g : BVSpace μ Ω F) :
    variation μ Ω (toLpₗ μ Ω F (f + g)) ≤ variation μ Ω f + variation μ Ω g := by
  rw [map_add, variation_congr_ae (Lp.coeFn_add _ _)]
  exact variation_add_le f.memBV.locallyIntegrableOn g.memBV.locallyIntegrableOn

/-- The variation of a multiple of a class. -/
private theorem variation_toLpₗ_smul (c : ℝ) (f : BVSpace μ Ω F) :
    variation μ Ω (toLpₗ μ Ω F (c • f)) = ‖c‖ₑ * variation μ Ω f := by
  rw [map_smul, variation_congr_ae (Lp.coeFn_smul _ _), variation_const_smul]

/-- The norm `‖f‖_{L¹(Ω)} + |Df|(Ω)` of `BV(Ω; F)`. -/
instance instNorm : Norm (BVSpace μ Ω F) :=
  ⟨fun f ↦ ‖toLpₗ μ Ω F f‖ + (variation μ Ω f).toReal⟩

/-- The norm of `BV(Ω; F)`: `‖u‖ = ‖u‖_{L¹(Ω)} + |Du|(Ω)`. -/
theorem norm_def (f : BVSpace μ Ω F) :
    ‖f‖ = ‖toLpₗ μ Ω F f‖ + (variation μ Ω f).toReal := rfl

/-- The norm axioms of `BV(Ω; F)`. -/
private theorem core : NormedSpace.Core ℝ (BVSpace μ Ω F) where
  norm_nonneg f := by rw [norm_def]; positivity
  norm_smul c f := by
    rw [norm_def, norm_def, variation_toLpₗ_smul, map_smul, norm_smul, ENNReal.toReal_mul,
      toReal_eNorm, mul_add]
  norm_triangle f g := by
    have h : (variation μ Ω (toLpₗ μ Ω F (f + g))).toReal ≤
        (variation μ Ω f).toReal + (variation μ Ω g).toReal := by
      rw [← ENNReal.toReal_add f.memBV.2.ne g.memBV.2.ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨f.memBV.2, g.memBV.2⟩).ne
        (variation_toLpₗ_add_le f g)
    have h' := norm_add_le (toLpₗ μ Ω F f) (toLpₗ μ Ω F g)
    rw [← map_add] at h'
    simp only [norm_def]
    linarith
  norm_eq_zero_iff f := by
    refine ⟨fun h ↦ toLpₗ_injective ?_, fun h ↦ ?_⟩
    · rw [norm_def] at h
      rw [map_zero, ← norm_eq_zero]
      exact ((add_eq_zero_iff_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg).1 h).1
    · rw [h, norm_def, map_zero, norm_zero, variation_congr_ae (Lp.coeFn_zero _ _ _),
        variation_zero, ENNReal.toReal_zero, add_zero]

/-- `BV(Ω; F)` is a normed group. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BVSpace μ Ω F) :=
  NormedAddCommGroup.ofCore core

/-- `BV(Ω; F)` is a normed space. -/
instance instNormedSpace : NormedSpace ℝ (BVSpace μ Ω F) := NormedSpace.ofCore core

/-- The `L¹` norm is bounded by the norm of `BV`. -/
theorem norm_toLpₗ_le (f : BVSpace μ Ω F) : ‖toLpₗ μ Ω F f‖ ≤ ‖f‖ := by
  rw [norm_def]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- The variation is bounded by the norm of `BV`. -/
theorem variation_le_ofReal_norm (f : BVSpace μ Ω F) : variation μ Ω f ≤ ENNReal.ofReal ‖f‖ := by
  refine (ENNReal.ofReal_toReal f.memBV.2.ne).symm.trans_le (ENNReal.ofReal_le_ofReal ?_)
  rw [norm_def]
  exact le_add_of_nonneg_left (norm_nonneg _)

variable (μ Ω F) in
/-- The continuous inclusion `BV(Ω; F) → L¹(Ω; F)`. -/
def toLpL : BVSpace μ Ω F →L[ℝ] Lp F 1 (μ.restrict Ω) :=
  (toLpₗ μ Ω F).mkContinuous 1 fun f ↦ by simpa using norm_toLpₗ_le f

/-- The inclusion `toLpL` agrees with `toLpₗ`. -/
@[simp]
theorem toLpL_apply (f : BVSpace μ Ω F) : toLpL μ Ω F f = toLpₗ μ Ω F f := rfl

/-- The inclusion `BV(Ω; F) → L¹(Ω; F)` has norm at most `1`. -/
theorem norm_toLpL_le : ‖toLpL μ Ω F‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- If `f ∈ BV` and `g ∈ L¹` is a limit in `L¹` of `w m ∈ BV` with `‖f - w m‖ ≤ ε` eventually, then
`|D(f - g)|(Ω) ≤ ε`. -/
private theorem variation_sub_le_of_tendsto {f : BVSpace μ Ω F} {g : Lp F 1 (μ.restrict Ω)}
    {w : ℕ → BVSpace μ Ω F} (hw : Tendsto (fun m ↦ toLpₗ μ Ω F (w m)) atTop (𝓝 g)) {ε : ℝ}
    (hε : ∀ᶠ m in atTop, ‖f - w m‖ ≤ ε) :
    variation μ Ω (toLpₗ μ Ω F f - g : Lp F 1 (μ.restrict Ω)) ≤ ENNReal.ofReal ε := by
  have h1 : Tendsto (fun m ↦ toLpₗ μ Ω F (f - w m)) atTop (𝓝 (toLpₗ μ Ω F f - g)) := by
    simpa only [map_sub] using hw.const_sub (toLpₗ μ Ω F f)
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h1
  exact (MemBV.of_tendsto ENNReal.ofReal_ne_top (fun m ↦ (f - w m).memBV)
    (hε.mono fun m hm ↦ (variation_le_ofReal_norm _).trans (ENNReal.ofReal_le_ofReal hm))
    (Lp.memLp _) h2).2

/-- **`BV(Ω; F)` is a Banach space.** -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (BVSpace μ Ω F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun w hw ↦ ?_
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    ((toLpL μ Ω F).uniformContinuous.comp_cauchySeq hw)
  replace hg : Tendsto (fun m ↦ toLpₗ μ Ω F (w m)) atTop (𝓝 g) := hg
  have key : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      variation μ Ω (toLpₗ μ Ω F (w n) - g : Lp F 1 (μ.restrict Ω)) ≤ ENNReal.ofReal ε :=
    fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hw ε hε
      refine ⟨N, fun n hn ↦ variation_sub_le_of_tendsto hg ?_⟩
      filter_upwards [eventually_ge_atTop N] with m hm
      rw [← dist_eq_norm]
      exact (hN n hn m hm).le
  have hgBV : MemBV μ Ω g := by
    obtain ⟨N, hN⟩ := key 1 one_pos
    have h1 : MemBV μ Ω (toLpₗ μ Ω F (w N) - g : Lp F 1 (μ.restrict Ω)) :=
      (memBV_coeFn_iff _).2 ((hN N le_rfl).trans_lt ENNReal.ofReal_lt_top)
    have h2 := (bvSubmodule μ Ω F).sub_mem (w N).property h1
    have e : (toLpₗ μ Ω F (w N)) - (toLpₗ μ Ω F (w N) - g) = g := sub_sub_cancel _ _
    exact e ▸ h2
  refine ⟨mk g hgBV, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have e : ∀ n, toLpₗ μ Ω F (w n - mk g hgBV) = toLpₗ μ Ω F (w n) - g := fun n ↦ by
    rw [map_sub, toLpₗ_mk]
  simp only [norm_def, e]
  rw [← add_zero (0 : ℝ)]
  refine (tendsto_iff_norm_sub_tendsto_zero.1 hg).add ?_
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := key (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hN n hn)).trans_lt (half_lt_self hε)

end BVSpace

/-- The element of `BV(Ω; F)` given by a function of bounded variation. -/
def MemBV.toBVSpace (h : MemBV μ Ω u) : BVSpace μ Ω F :=
  BVSpace.mk (h.1.toLp u) (h.congr_ae h.1.coeFn_toLp.symm)

/-- `MemBV.toBVSpace` represents `u`. -/
theorem MemBV.coeFn_toBVSpace (h : MemBV μ Ω u) : h.toBVSpace =ᵐ[μ.restrict Ω] u :=
  h.1.coeFn_toLp

/-- The norm of `h.toBVSpace` is `‖u‖_{L¹(Ω)} + |Du|(Ω)`. -/
theorem MemBV.norm_toBVSpace (h : MemBV μ Ω u) :
    ‖h.toBVSpace‖ = (eLpNorm u 1 (μ.restrict Ω)).toReal + (variation μ Ω u).toReal := by
  rw [BVSpace.norm_def, variation_congr_ae h.coeFn_toBVSpace]
  exact congrArg (· + _) (Lp.norm_toLp u h.1)

end PDEResLib
