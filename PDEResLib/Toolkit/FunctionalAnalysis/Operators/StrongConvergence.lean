import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Strong convergence of uniformly bounded families of operators

For a family `F i` of continuous linear maps between normed spaces with `‖F i‖ ≤ C`, strong
(pointwise) convergence is as good as it can be: it extends from a dense set to the whole space,
and it is uniform on compact sets. Both facts come from the equicontinuity of a norm-bounded
family (`NormedSpace.equicontinuous_tfae`).

## Main results

* `ContinuousLinearMap.tendsto_apply_of_dense`: strong convergence on a dense set implies strong
  convergence everywhere; `ContinuousLinearMap.cauchySeq_apply_of_dense` is the version for
  Cauchy sequences;
* `ContinuousLinearMap.tendstoUniformlyOn_apply_of_isCompact`: strong convergence is uniform on
  compact sets;
* `ContinuousLinearMap.tendstoUniformlyOn_apply_of_dense`: a parametric version of the first
  result, where `G i a → G' a` strongly and uniformly in the parameter `a ∈ s`;
* `ContinuousLinearMap.tendsto_apply_apply_of_norm_le`, `tendsto_pow_apply_of_norm_le`: strong
  convergence is compatible with composition and powers;
* `ContinuousLinearMap.exists_coe_eq_of_tendsto`, `opNorm_le_of_tendsto`: a strong limit of a
  uniformly bounded family is a bounded linear map, with the same bound.

All statements hold along an arbitrary filter.
-/

open Filter Topology Set

namespace ContinuousLinearMap

variable {ι 𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {l : Filter ι}

/-- A family of continuous linear maps with uniformly bounded norms is equicontinuous. -/
theorem equicontinuous_of_norm_le {T : ι → E →L[𝕜] F} {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C) :
    Equicontinuous fun i ↦ ⇑(T i) :=
  ((NormedSpace.equicontinuous_tfae T).out 6 2).1 (⟨C, hT⟩ : ∃ C, ∀ i, ‖T i‖ ≤ C)

/-- Strong convergence of a uniformly bounded family on a dense set extends to every point. -/
theorem tendsto_apply_of_dense {T : ι → E →L[𝕜] F} {T' : E →L[𝕜] F} {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) {D : Set E} (hD : Dense D)
    (h : ∀ y ∈ D, Tendsto (fun i ↦ T i y) l (𝓝 (T' y))) (y : E) :
    Tendsto (fun i ↦ T i y) l (𝓝 (T' y)) := by
  have hcl := (equicontinuous_of_norm_le hT).isClosed_setOfPred_tendsto (l := l) T'.continuous
  exact hcl.closure_subset_iff.2 h (hD y)

/-- A pointwise Cauchy, uniformly bounded sequence on a dense set is pointwise Cauchy. -/
theorem cauchySeq_apply_of_dense {T : ℕ → E →L[𝕜] F} {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C)
    {s : Set E} (hs : Dense s) (h : ∀ z ∈ s, CauchySeq fun n ↦ T n z) (y : E) :
    CauchySeq fun n ↦ T n y := by
  refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hCδ⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) C
  obtain ⟨w, hw, hyw⟩ := hs.exists_dist_lt y hδ
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (h w hw) (ε / 3) (by positivity)
  have hb (n : ℕ) : dist (T n y) (T n w) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact ((T n).le_of_opNorm_le_of_le (hT n) (dist_eq_norm y w ▸ hyw.le)).trans_lt hCδ
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  linarith [dist_triangle4 (T m y) (T m w) (T n w) (T n y), hb m, hb n, hN m hm n hn,
    dist_comm (T n y) (T n w)]

/-- Strong convergence of a uniformly bounded family is uniform on compact sets. -/
theorem tendstoUniformlyOn_apply_of_isCompact {T : ι → E →L[𝕜] F} {T' : E → F} {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) (h : ∀ y, Tendsto (fun i ↦ T i y) l (𝓝 (T' y))) {K : Set E}
    (hK : IsCompact K) : TendstoUniformlyOn (fun i y ↦ T i y) T' l K := by
  have hiff := EquicontinuousOn.tendsto_uniformOnFun_iff_pi' (𝔖 := {K})
    (by simpa using hK) (fun _ _ ↦ (equicontinuous_of_norm_le hT).equicontinuousOn _) l T'
  exact (UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 (hiff.2 (tendsto_pi_nhds.2 fun y ↦ h y))) K
    rfl

/-- **Parametric density argument.** Let `G i a` and `G' a` be bounded by `C` for `a ∈ s`. If
`G i a y → G' a y` uniformly in `a ∈ s` for every `y` in a dense set, then for every `y`. -/
theorem tendstoUniformlyOn_apply_of_dense {α : Type*} {s : Set α} {G : ι → α → E →L[𝕜] F}
    {G' : α → E →L[𝕜] F} {C : ℝ} (hG : ∀ i, ∀ a ∈ s, ‖G i a‖ ≤ C)
    (hG' : ∀ a ∈ s, ‖G' a‖ ≤ C) {D : Set E} (hD : Dense D)
    (h : ∀ y ∈ D, TendstoUniformlyOn (fun i a ↦ G i a y) (fun a ↦ G' a y) l s) (y : E) :
    TendstoUniformlyOn (fun i a ↦ G i a y) (fun a ↦ G' a y) l s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ0, hCδ⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) |C|
  obtain ⟨z, hzD, hyz⟩ := hD.exists_dist_lt y hδ0
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h z hzD) (ε / 3) (by positivity)]
    with i hi a ha
  have hb : ∀ L : E →L[𝕜] F, ‖L‖ ≤ C → dist (L y) (L z) < ε / 3 := fun L hL ↦ by
    rw [dist_eq_norm, ← map_sub]
    exact (L.le_of_opNorm_le_of_le (hL.trans (le_abs_self C))
      (dist_eq_norm y z ▸ hyz.le)).trans_lt hCδ
  linarith [dist_triangle4 (G' a y) (G' a z) (G i a z) (G i a y), hb _ (hG' a ha), hi a ha,
    hb _ (hG i a ha), dist_comm (G i a y) (G i a z)]

/-- If `T i → T'` strongly with `‖T i‖ ≤ C` and `u i → u₀`, then `T i (u i) → T' u₀`. -/
theorem tendsto_apply_apply_of_norm_le {T : ι → E →L[𝕜] F} {T' : E → F} {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) {u : ι → E} {u₀ : E} (hu : Tendsto u l (𝓝 u₀))
    (h : Tendsto (fun i ↦ T i u₀) l (𝓝 (T' u₀))) :
    Tendsto (fun i ↦ T i (u i)) l (𝓝 (T' u₀)) := by
  have h1 : Tendsto (fun i ↦ T i (u i - u₀)) l (𝓝 0) :=
    squeeze_zero_norm (fun i ↦ (T i).le_of_opNorm_le (hT i) _)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul C)
  simpa using h1.add h

/-- Strong convergence of a uniformly bounded family passes to powers. -/
theorem tendsto_pow_apply_of_norm_le {T : ι → E →L[𝕜] E} {T' : E →L[𝕜] E} {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) (h : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (T' x))) (n : ℕ) (x : E) :
    Tendsto (fun i ↦ (T i ^ n) x) l (𝓝 ((T' ^ n) x)) := by
  induction n generalizing x with
  | zero => simpa using tendsto_const_nhds
  | succ n ih =>
    simpa [pow_succ', mul_apply_eq_comp] using tendsto_apply_apply_of_norm_le hT (ih x) (h _)

/-- The strong limit of a uniformly bounded family of continuous linear maps is a continuous
linear map. -/
theorem exists_coe_eq_of_tendsto [l.NeBot] {T : ι → E →L[𝕜] F} {f : E → F} {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) (h : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (f x))) :
    ∃ L : E →L[𝕜] F, ⇑L = f :=
  ⟨(linearMapOfTendsto f (fun i ↦ (T i : E →ₗ[𝕜] F)) (tendsto_pi_nhds.2 h)).mkContinuous C
    fun x ↦ le_of_tendsto (h x).norm (Eventually.of_forall fun i ↦
      (T i).le_of_opNorm_le (hT i) x), rfl⟩

/-- A strong limit of a family bounded by `C ≥ 0` is bounded by `C`. -/
theorem opNorm_le_of_tendsto [l.NeBot] {T : ι → E →L[𝕜] F} {L : E →L[𝕜] F} {C : ℝ}
    (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) (h : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (L x))) :
    ‖L‖ ≤ C :=
  L.opNorm_le_bound hC fun x ↦ le_of_tendsto (h x).norm (Eventually.of_forall fun i ↦
    (T i).le_of_opNorm_le (hT i) x)

end ContinuousLinearMap
