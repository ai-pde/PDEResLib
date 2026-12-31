import PDEResLib.EllipticRegularity.Elliptic.Boundary.ReflectedEquation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.Converse
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.LipschitzLocal

/-!
# Zero boundary values on a hyperplane

Let `V` be open and convex, `H` a half-space, and let `u` be of class `C¹` in `V ∩ H` with a bounded
differential. Then `u` tends to zero at the points of `V ∩ ∂H` if and only if its extension by zero
is in `H¹(V)`.

## Main results

* `memWkp_two_of_norm_sub_le`: Lipschitz functions on sets of finite measure are in `H¹`.
* `memWkp_indicator_of_tendsto_zero`: functions which tend to zero have an extension in `H¹`.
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
  have hc : ContinuousOn f V := by
    refine LipschitzOnWith.continuousOn (K := K.toNNReal) (LipschitzOnWith.of_dist_le_mul
      fun x hx y hy ↦ ?_)
    rw [Real.dist_eq, dist_eq_norm]
    exact (hK x hx y hy).trans (by gcongr; exact Real.le_coe_toNNReal K)
  have hf : MemLp f 2 (volume.restrict (V : Set E)) :=
    MemLp.of_bound (hc.aestronglyMeasurable V.isOpen.measurableSet) S
      ((ae_restrict_iff' V.isOpen.measurableSet).2 (ae_of_all _ hS))
  set C : ℝ≥0∞ := ENNReal.ofReal K * volume (V : Set E) ^ (2 : ℝ≥0∞).toReal⁻¹ with hC
  have hCt : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by simp) hV)
  refine (memWkp_one_of_frequently_eLpNorm_sub_le ENNReal.one_lt_two hf (C := C.toNNReal) fun v ↦
    Eventually.frequently (.of_forall fun t ↦ ?_)).1
  set T := {x | x ∈ V ∧ x + t • v ∈ V} with hT
  have hTm : MeasurableSet T := V.isOpen.measurableSet.inter
    (V.isOpen.measurableSet.preimage (measurable_add_const _))
  have hTV : T ⊆ V := fun x hx ↦ hx.1
  have hmeas : AEStronglyMeasurable (fun x ↦ f (x + t • v) - f x) (volume.restrict T) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hTm
    exact (hc.comp (by fun_prop) fun x (hx : x ∈ T) ↦ hx.2).sub (hc.mono hTV)
  refine (eLpNorm_le_of_ae_bound (C := K * ‖t • v‖) hmeas
    ((ae_restrict_iff' hTm).2 (ae_of_all _ fun x hx ↦ ?_))).trans ?_
  · have h1 := hK _ hx.2 x hx.1
    rwa [add_sub_cancel_left] at h1
  · rw [ENNReal.coe_toNNReal hCt, hC, Measure.restrict_apply_univ, mul_comm K,
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    calc volume T ^ (2 : ℝ≥0∞).toReal⁻¹ * (‖t • v‖ₑ * ENNReal.ofReal K) ≤
          volume (V : Set E) ^ (2 : ℝ≥0∞).toReal⁻¹ * (‖t • v‖ₑ * ENNReal.ofReal K) := by gcongr
      _ = _ := by ring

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
  -- one point outside of the half-space
  have hout : ∀ {x y : E}, x ∈ V → y ∈ V → c < ℓ x → ℓ y ≤ c → |u x| ≤ K * ‖x - y‖ := by
    intro x y hx hy hxc hyc
    set s := (ℓ x - c) / (ℓ x - ℓ y) with hs
    have hxy : 0 < ℓ x - ℓ y := by linarith
    have hs0 : 0 < s := div_pos (by linarith) hxy
    have hs1 : s ≤ 1 := (div_le_one hxy).2 (by linarith)
    set γ : ℝ → E := fun t ↦ x + t • (y - x) with hγ
    have hγc : Continuous γ := by fun_prop
    have hγℓ : ∀ t, ℓ (γ t) = ℓ x - t * (ℓ x - ℓ y) := fun t ↦ by
      simp only [hγ, map_add, map_smul, map_sub, smul_eq_mul]
      ring
    have hγV : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V := fun t ht ↦ hV.add_smul_sub_mem hx hy ht
    have hγs : ℓ (γ s) = c := by
      rw [hγℓ, hs, div_mul_cancel₀ _ hxy.ne']
      ring
    have hγH : ∀ t < s, γ t ∈ (halfSpace ℓ c : Set E) := fun t ht ↦ by
      change c < ℓ (γ t)
      rw [← hγs, hγℓ, hγℓ]
      have := mul_lt_mul_of_pos_right ht hxy
      linarith
    have h1 : Tendsto (fun t ↦ u (γ t)) (𝓝[<] s) (𝓝 0) := by
      refine (h0 (γ s) (hγV s ⟨hs0.le, hs1⟩) hγs).comp ?_
      exact tendsto_nhdsWithin_iff.2 ⟨(hγc.tendsto s).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono hγH⟩
    have h2 : ∀ᶠ t in 𝓝[<] s, |u x - u (γ t)| ≤ K * ‖x - y‖ := by
      filter_upwards [Ioo_mem_nhdsLT hs0] with t ht
      have ht1 : t ≤ 1 := ht.2.le.trans hs1
      have h3 := hconv.norm_image_sub_le_of_norm_fderiv_le hd hK
        ⟨hγV t ⟨ht.1.le, ht1⟩, hγH t ht.2⟩ ⟨hx, hxc⟩
      rw [Real.norm_eq_abs] at h3
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ hK0)
      have h4 : x - γ t = t • (x - y) := by
        simp only [hγ]
        module
      rw [h4, norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have h3 := le_of_tendsto ((h1.const_sub (u x)).abs) h2
    rwa [sub_zero] at h3
  by_cases hxc : c < ℓ x <;> by_cases hyc : c < ℓ y
  · rw [indicator_of_mem (show x ∈ (halfSpace ℓ c : Set E) from hxc),
      indicator_of_mem (show y ∈ (halfSpace ℓ c : Set E) from hyc)]
    exact hconv.norm_image_sub_le_of_norm_fderiv_le hd hK ⟨hy, hyc⟩ ⟨hx, hxc⟩
  · rw [indicator_of_mem (show x ∈ (halfSpace ℓ c : Set E) from hxc),
      indicator_of_notMem (show y ∉ (halfSpace ℓ c : Set E) from hyc), sub_zero]
    exact hout hx hy hxc (not_lt.1 hyc)
  · rw [indicator_of_notMem (show x ∉ (halfSpace ℓ c : Set E) from hxc),
      indicator_of_mem (show y ∈ (halfSpace ℓ c : Set E) from hyc), zero_sub, abs_neg,
      norm_sub_rev]
    exact hout hy hx hyc (not_lt.1 hxc)
  · rw [indicator_of_notMem (show x ∉ (halfSpace ℓ c : Set E) from hxc),
      indicator_of_notMem (show y ∉ (halfSpace ℓ c : Set E) from hyc), sub_zero, abs_zero]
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
  set H : Set E := ((halfSpace ℓ c : Opens E) : Set E) with hH
  obtain ⟨v, hv⟩ : ∃ v, ℓ v = 1 := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hℓ
    exact ⟨(ℓ x)⁻¹ • x, by rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hx⟩
  have hD := hasWeakFDeriv_indicator_halfSpace hv h0
  have hW : MemWkp volume V ⊤ 1 (H.indicator u) := memWkp_one_iff.2
    ⟨memLp_top_of_bound h0.memLp.aestronglyMeasurable _ (ae_norm_indicator_le (M := S) hS), _, hD,
      memLp_top_of_bound hD.locallyIntegrableOn_deriv.aestronglyMeasurable _
        (ae_norm_indicator_le (M := K) hK)⟩
  obtain ⟨g, hgc, hgu, -⟩ := hW.exists_segment_lipschitz_ae_eq
  -- the representative vanishes outside of the half-space and agrees with `u` inside
  have hout : EqOn g 0 ((V : Set E) ∩ {x | ℓ x < c}) := by
    have hopen : IsOpen ((V : Set E) ∩ {x | ℓ x < c}) :=
      V.isOpen.inter (isOpen_lt (by fun_prop) (by fun_prop))
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hopen (hgc.mono inter_subset_left)
      continuousOn_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hgu,
      ae_restrict_mem hopen.measurableSet] with x hx hxc
    rw [hx, indicator_of_notMem fun h : c < ℓ x ↦ lt_asymm h hxc.2]
    rfl
  have hin : EqOn g u ((V : Set E) ∩ H) := by
    have hopen : IsOpen ((V : Set E) ∩ H) := V.isOpen.inter (halfSpace ℓ c).isOpen
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hopen (hgc.mono inter_subset_left) hu
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hgu,
      ae_restrict_mem hopen.measurableSet] with x hx hxc
    rw [hx, indicator_of_mem hxc.2]
  have hgy : ContinuousAt g y := hgc.continuousAt (V.isOpen.mem_nhds hy)
  have hg0 : g y = 0 := by
    have h1 : Tendsto (fun t : ℝ ↦ y - t • v) (𝓝[>] 0) (𝓝 y) := by
      have h2 : Continuous fun t : ℝ ↦ y - t • v := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hgy.tendsto.comp h1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h1.eventually (V.isOpen.mem_nhds hy), self_mem_nhdsWithin] with t ht ht0
    refine (hout ⟨ht, ?_⟩).symm
    change ℓ (y - t • v) < c
    rw [map_sub, map_smul, hv, hyc, smul_eq_mul, mul_one]
    exact sub_lt_self c ht0
  rw [← hg0]
  refine (hgy.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds hy)]
    with x hx hxV using hin ⟨hxV, hx⟩

end EllipticRegularity
