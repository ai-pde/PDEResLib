import PDEResLib.EllipticRegularity.Elliptic.Boundary.ReflectedEquation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Lipschitz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.LipschitzLocal

/-!
# Zero boundary values on a hyperplane

Let `V` be open and convex, `H` a half-space, and let `u` be of class `C¹` in `V ∩ H` with a bounded
differential. Then `u` tends to zero at the points of `V ∩ ∂H` if and only if its extension by zero
is in `H¹(V)`.

## Main results

* `memWkp_two_of_norm_sub_le`: Lipschitz functions on sets of finite measure are in `H¹`.
* `memWkp_indicator_of_tendsto_zero`: functions which tend to zero have an extension in `H¹`.
* `hasWeakFDeriv_reflectGlue_of_tendsto_zero`: the weak differential of the odd extension.
* `tendsto_zero_of_memWkp_indicator`: the converse.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : Opens E} {ℓ : E →L[ℝ] ℝ} {c K S : ℝ} {u : E → ℝ}

/-- Bounded Lipschitz functions on an open set of finite measure are in `H¹`. -/
theorem memWkp_two_of_norm_sub_le (hV : volume (V : Set E) ≠ ⊤) {f : E → ℝ}
    (hS : ∀ x ∈ V, |f x| ≤ S) (hK : ∀ x ∈ V, ∀ y ∈ V, |f x - f y| ≤ K * ‖x - y‖) :
    MemWkp volume V 2 1 f := by
  have hfin : IsFiniteMeasure (volume.restrict (V : Set E)) := isFiniteMeasure_restrict.2 hV
  have hL : LipschitzOnWith K.toNNReal f V := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact (hK x hx y hy).trans (by gcongr; exact Real.le_coe_toNNReal K)
  have hm := V.isOpen.measurableSet
  exact memWkp_one_iff.2 ⟨.of_bound (hL.continuousOn.aestronglyMeasurable hm) S
      (ae_restrict_of_forall_mem hm hS), _, hasWeakFDeriv_fderiv_of_lipschitzOnWith hL,
    .of_bound (measurable_fderiv ℝ f).aestronglyMeasurable _ (ae_restrict_of_forall_mem hm
      fun x hx ↦ norm_fderiv_le_of_lipschitzOn ℝ (V.isOpen.mem_nhds hx) hL)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The points of the hyperplane `{ℓ = c}` belong to the closure of `{c < ℓ}`. -/
theorem mem_closure_halfSpace (hℓ : ℓ ≠ 0) {y : E} (hy : ℓ y = c) :
    y ∈ closure (halfSpace ℓ c : Set E) := by
  change y ∈ closure (ℓ ⁻¹' Ioi c)
  rw [← (ℓ.isOpenMap_of_ne_zero hℓ).preimage_closure_eq_closure_preimage ℓ.continuous, closure_Ioi]
  exact hy.ge

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The Lipschitz bound of the extension by zero** of a function which tends to zero at the points
of a hyperplane. -/
theorem abs_indicator_sub_le (hV : Convex ℝ (V : Set E))
    (hd : ∀ x ∈ (V : Set E) ∩ halfSpace ℓ c, DifferentiableAt ℝ u x)
    (hK : ∀ x ∈ (V : Set E) ∩ halfSpace ℓ c, ‖fderiv ℝ u x‖ ≤ K) (hK0 : 0 ≤ K)
    (h0 : ∀ y ∈ V, ℓ y = c → Tendsto u (𝓝[halfSpace ℓ c] y) (𝓝 0)) {x y : E} (hx : x ∈ V)
    (hy : y ∈ V) : |(halfSpace ℓ c : Set E).indicator u x - (halfSpace ℓ c : Set E).indicator u y| ≤
      K * ‖x - y‖ := by
  have hconv : Convex ℝ ((V : Set E) ∩ halfSpace ℓ c) :=
    hV.inter (convex_halfSpace_gt ℓ.isLinear c)
  have hlip : ∀ {x y : E}, x ∈ V → y ∈ V → c < ℓ x → c < ℓ y → |u x - u y| ≤ K * ‖x - y‖ :=
    fun hx hy hxc hyc ↦ hconv.norm_image_sub_le_of_norm_fderiv_le hd hK ⟨hy, hyc⟩ ⟨hx, hxc⟩
  -- one point outside of the half-space: compare with the point of the segment in the hyperplane
  have hout : ∀ {x y : E}, x ∈ V → y ∈ V → c < ℓ x → ℓ y ≤ c → |u x| ≤ K * ‖x - y‖ := by
    intro x y hx hy hxc hyc
    have hxy : 0 < ℓ x - ℓ y := by linarith
    set s := (ℓ x - c) / (ℓ x - ℓ y) with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hxy.le
    have hs1 : s ≤ 1 := (div_le_one hxy).2 (by linarith)
    set p := x + s • (y - x) with hp
    have hpV : p ∈ V := hV.add_smul_sub_mem hx hy ⟨hs0, hs1⟩
    have hpc : ℓ p = c := by
      simp only [hp, map_add, map_smul, map_sub, smul_eq_mul, hs]
      field_simp
      ring
    have hne : (𝓝[halfSpace ℓ c] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (mem_closure_halfSpace (fun h ↦ by simp [h] at hxy) hpc)
    have h1 : |u x - 0| ≤ K * ‖x - p‖ := by
      refine le_of_tendsto_of_tendsto ((h0 p hpV hpc).const_sub (u x)).abs
        ((by fun_prop : Continuous fun q ↦ K * ‖x - q‖).continuousWithinAt) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds hpV)]
        with q hq hqV using hlip hx hqV hxc hq
    rw [sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [show x - p = s • (x - y) by rw [hp]; module, norm_smul, Real.norm_of_nonneg hs0]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  by_cases hxc : x ∈ (halfSpace ℓ c : Set E) <;> by_cases hyc : y ∈ (halfSpace ℓ c : Set E)
  · rw [indicator_of_mem hxc, indicator_of_mem hyc]
    exact hlip hx hy hxc hyc
  · rw [indicator_of_mem hxc, indicator_of_notMem hyc, sub_zero]
    exact hout hx hy hxc (not_lt.1 hyc)
  · rw [indicator_of_notMem hxc, indicator_of_mem hyc, zero_sub, abs_neg, norm_sub_rev]
    exact hout hy hx hyc (not_lt.1 hxc)
  · rw [indicator_of_notMem hxc, indicator_of_notMem hyc, sub_zero, abs_zero]
    positivity

/-- **The extension by zero.** If `u` and its differential are bounded in `V ∩ H`, for a convex set
`V`, and `u` tends to zero at the points of `V ∩ ∂H`, then the extension by zero is in `H¹(V)`. -/
theorem memWkp_indicator_of_tendsto_zero (hV : Convex ℝ (V : Set E))
    (hVfin : volume (V : Set E) ≠ ⊤)
    (hd : ∀ x ∈ (V : Set E) ∩ halfSpace ℓ c, DifferentiableAt ℝ u x)
    (hS : ∀ x ∈ (V : Set E) ∩ halfSpace ℓ c, |u x| ≤ S)
    (hK : ∀ x ∈ (V : Set E) ∩ halfSpace ℓ c, ‖fderiv ℝ u x‖ ≤ K)
    (h0 : ∀ y ∈ V, ℓ y = c → Tendsto u (𝓝[halfSpace ℓ c] y) (𝓝 0)) :
    MemWkp volume V 2 1 ((halfSpace ℓ c : Set E).indicator u) := by
  refine memWkp_two_of_norm_sub_le (S := max S 0) (K := max K 0) hVfin (fun x hx ↦ ?_)
    fun x hx y hy ↦ abs_indicator_sub_le hV hd (fun x hx ↦ (hK x hx).trans (le_max_left _ _))
      (le_max_right _ _) h0 hx hy
  by_cases hxc : x ∈ (halfSpace ℓ c : Set E)
  · rw [indicator_of_mem hxc]
    exact (hS x ⟨hx, hxc⟩).trans (le_max_left _ _)
  · rw [indicator_of_notMem hxc, abs_zero]
    exact le_max_right _ _

/-- **The odd extension of functions with zero boundary values.** Let `V` be convex and `u` of class
`C¹` in `V ∩ H`, bounded together with its differential. If `u` tends to zero at the points of
`V ∩ ∂H`, then the gluing of `u` and `−u` has the gluing of `Du` and `−Du ∘ T` as weak differential
on every set whose part outside of `H` is reflected into `V`. -/
theorem hasWeakFDeriv_reflectGlue_of_tendsto_zero {v : E} (hv : ℓ v = 1) {V' : Opens E}
    (hV : Convex ℝ (V : Set E)) (hVfin : volume (V : Set E) ≠ ⊤)
    (hV' : ∀ x ∈ V', ℓ x ≤ c → hyperplaneReflection ℓ hv c x ∈ V) (hVV : V' ≤ V)
    (hu : ContDiffOn ℝ 1 u (V ⊓ halfSpace ℓ c : Opens E))
    (hS : ∀ x ∈ (V : Set E) ∩ halfSpace ℓ c, |u x| ≤ S)
    (hK : ∀ x ∈ (V : Set E) ∩ halfSpace ℓ c, ‖fderiv ℝ u x‖ ≤ K)
    (h0 : ∀ y ∈ V, ℓ y = c → Tendsto u (𝓝[halfSpace ℓ c] y) (𝓝 0)) :
    HasWeakFDeriv volume V' (reflectGlue ℓ hv c u fun x ↦ -u x)
      (reflectGlue ℓ hv c (fderiv ℝ u) fun x ↦ -(fderiv ℝ u x).comp (reflectionLinear ℓ v)) := by
  have hW := (V ⊓ halfSpace ℓ c).isOpen
  have hWm := hW.measurableSet
  have hWfin : volume ((V ⊓ halfSpace ℓ c : Opens E) : Set E) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left hVfin
  have hw := hasWeakFDeriv_indicator_halfSpace hv (memWkp_indicator_of_tendsto_zero hV hVfin
    (fun x hx ↦ (hu.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero) hS hK h0)
  refine hasWeakFDeriv_reflectGlue hv hV' hVV
    (.of_bound hWfin.lt_top (hu.continuousOn.aestronglyMeasurable hWm) S
      (ae_restrict_of_forall_mem hWm hS))
    (.of_bound hWfin.lt_top ((hu.continuousOn_fderiv_of_isOpen hW le_rfl).aestronglyMeasurable hWm)
      K (ae_restrict_of_forall_mem hWm hK))
    (hw.congr_ae .rfl ?_)
  have hm : MeasurableSet (halfSpace ℓ c : Set E) := (halfSpace ℓ c).isOpen.measurableSet
  refine (ae_eq_restrict_iff_indicator_ae_eq hm).1 ?_
  rw [Measure.restrict_restrict hm, inter_comm]
  exact (hasWeakFDeriv_of_contDiffOn hu).weakFDeriv_ae_eq

/-- The bound of the extension by zero. -/
theorem ae_norm_indicator_le {G : Type*} [NormedAddCommGroup G] {g : E → G} {M : ℝ} {W : Opens E}
    (h : ∀ᵐ x ∂volume.restrict ((V : Set E) ∩ W), ‖g x‖ ≤ M) :
    ∀ᵐ x ∂volume.restrict (V : Set E), ‖(W : Set E).indicator g x‖ ≤ max M 0 := by
  rw [ae_restrict_iff' (V.isOpen.measurableSet.inter W.isOpen.measurableSet)] at h
  rw [ae_restrict_iff' V.isOpen.measurableSet]
  filter_upwards [h] with x hx hxV
  by_cases hxW : x ∈ (W : Set E)
  · rw [indicator_of_mem hxW]
    exact (hx ⟨hxV, hxW⟩).trans (le_max_left _ _)
  · rw [indicator_of_notMem hxW, norm_zero]
    exact le_max_right _ _

/-- **Zero boundary values of functions with an extension in `H¹`.** If `u` is continuous in
`V ∩ H`, `u` and its weak differential are bounded, and the extension of `u` by zero is in `H¹(V)`,
then `u` tends to zero at the points of `V ∩ ∂H`. -/
theorem tendsto_zero_of_memWkp_indicator (hℓ : ℓ ≠ 0)
    (hu : ContinuousOn u ((V : Set E) ∩ halfSpace ℓ c))
    (hS : ∀ᵐ x ∂volume.restrict ((V : Set E) ∩ halfSpace ℓ c), |u x| ≤ S)
    (hK : ∀ᵐ x ∂volume.restrict ((V : Set E) ∩ halfSpace ℓ c),
      ‖weakFDeriv volume (V ⊓ halfSpace ℓ c) u x‖ ≤ K)
    (h0 : MemWkp volume V 2 1 ((halfSpace ℓ c : Set E).indicator u)) {y : E} (hy : y ∈ V)
    (hyc : ℓ y = c) : Tendsto u (𝓝[halfSpace ℓ c] y) (𝓝 0) := by
  set H : Set E := ((halfSpace ℓ c : Opens E) : Set E)
  obtain ⟨v, hv⟩ := LinearMap.surjective_iff_ne_zero.2
    (fun h ↦ hℓ (ContinuousLinearMap.coe_injective h) : (ℓ : E →ₗ[ℝ] ℝ) ≠ 0) 1
  have hD := hasWeakFDeriv_indicator_halfSpace hv h0
  have hW : MemWkp volume V ⊤ 1 (H.indicator u) := memWkp_one_iff.2
    ⟨memLp_top_of_bound h0.memLp.aestronglyMeasurable _ (ae_norm_indicator_le (M := S) hS), _, hD,
      memLp_top_of_bound hD.locallyIntegrableOn_deriv.aestronglyMeasurable _
        (ae_norm_indicator_le (M := K) hK)⟩
  obtain ⟨g, hgc, hgu, -⟩ := hW.exists_segment_lipschitz_ae_eq
  -- the representative vanishes outside of the half-space and agrees with `u` inside
  have heq : ∀ {W : Set E} {f : E → ℝ}, IsOpen W → ContinuousOn f ((V : Set E) ∩ W) →
      EqOn (H.indicator u) f W → EqOn g f ((V : Set E) ∩ W) := fun {W f} hWo hf h ↦ by
    have hopen := V.isOpen.inter hWo
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hopen (hgc.mono inter_subset_left) hf
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hgu,
      ae_restrict_mem hopen.measurableSet] with x hx hxW
    rw [hx, h hxW.2]
  have hin := heq (halfSpace ℓ c).isOpen hu fun x hx ↦ indicator_of_mem hx u
  have hout := heq (f := 0) (halfSpace (-ℓ) (-c)).isOpen continuousOn_const
    fun x (hx : -c < -ℓ x) ↦ indicator_of_notMem (fun h : c < ℓ x ↦ by linarith) u
  have hV := V.isOpen.mem_nhds hy
  have hgy : ContinuousAt g y := hgc.continuousAt hV
  have hg0 : g y = 0 := by
    have hne := mem_closure_iff_nhdsWithin_neBot.1
      (mem_closure_halfSpace (neg_ne_zero.2 hℓ) (congrArg Neg.neg hyc))
    refine tendsto_nhds_unique (hgy.tendsto.mono_left (nhdsWithin_le_nhds
      (s := halfSpace (-ℓ) (-c)))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hV] with x hx hxV
      using (hout ⟨hxV, hx⟩).symm
  rw [← hg0]
  refine (hgy.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hV]
    with x hx hxV using hin ⟨hxV, hx⟩

end EllipticRegularity
