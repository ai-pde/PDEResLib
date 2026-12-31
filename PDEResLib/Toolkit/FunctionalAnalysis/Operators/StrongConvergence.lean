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
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hC : 0 ≤ C := (norm_nonneg _).trans (hT 0)
  have hδ : 0 < ε / (4 * (C + 1)) := by positivity
  obtain ⟨w, hw, hyw⟩ := hs.exists_dist_lt y hδ
  rw [dist_eq_norm] at hyw
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (h w hw) (ε / 2) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hi := hN m hm n hn
  rw [dist_eq_norm] at hi ⊢
  have e1 : ‖T m (y - w)‖ ≤ C * ‖y - w‖ := (T m).le_of_opNorm_le (hT m) _
  have e2 : ‖T n (w - y)‖ ≤ C * ‖w - y‖ := (T n).le_of_opNorm_le (hT n) _
  rw [norm_sub_rev] at e2
  have hC1 : C * ‖y - w‖ ≤ (C + 1) * ‖y - w‖ := by nlinarith [norm_nonneg (y - w)]
  have hC2 : (C + 1) * ‖y - w‖ < ε / 4 := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < 4 * (C + 1))] at hyw
    linarith
  calc ‖T m y - T n y‖ = ‖T m (y - w) + (T m w - T n w) + T n (w - y)‖ := by
        congr 1; simp only [map_sub]; abel
    _ ≤ ‖T m (y - w)‖ + ‖T m w - T n w‖ + ‖T n (w - y)‖ := norm_add₃_le
    _ < ε := by linarith

/-- Strong convergence of a uniformly bounded family is uniform on compact sets. -/
theorem tendstoUniformlyOn_apply_of_isCompact {T : ι → E →L[𝕜] F} {T' : E → F} {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) (h : ∀ y, Tendsto (fun i ↦ T i y) l (𝓝 (T' y))) {K : Set E}
    (hK : IsCompact K) : TendstoUniformlyOn (fun i y ↦ T i y) T' l K := by
  have hiff := EquicontinuousOn.tendsto_uniformOnFun_iff_pi' (𝔖 := {K})
    (by simpa using hK) (fun _ _ ↦ (equicontinuous_of_norm_le hT).equicontinuousOn _) l T'
  have hpi : Tendsto ((⋃₀ {K}).domRestrict ∘ fun i ↦ ⇑(T i)) l (𝓝 ((⋃₀ {K}).domRestrict T')) :=
    tendsto_pi_nhds.2 fun y ↦ h y
  exact (UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 (hiff.2 hpi)) K rfl

/-- **Parametric density argument.** Let `G i a` and `G' a` be bounded by `C` for `a ∈ s`. If
`G i a y → G' a y` uniformly in `a ∈ s` for every `y` in a dense set, then for every `y`. -/
theorem tendstoUniformlyOn_apply_of_dense {α : Type*} {s : Set α} {G : ι → α → E →L[𝕜] F}
    {G' : α → E →L[𝕜] F} {C : ℝ} (hG : ∀ i, ∀ a ∈ s, ‖G i a‖ ≤ C)
    (hG' : ∀ a ∈ s, ‖G' a‖ ≤ C) {D : Set E} (hD : Dense D)
    (h : ∀ y ∈ D, TendstoUniformlyOn (fun i a ↦ G i a y) (fun a ↦ G' a y) l s) (y : E) :
    TendstoUniformlyOn (fun i a ↦ G i a y) (fun a ↦ G' a y) l s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set δ := ε / (3 * (|C| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hCδ : |C| * δ < ε / 3 := by
    have he : |C| * δ = ε / 3 * (|C| / (|C| + 1)) := by rw [hδ]; field_simp
    rw [he]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 (lt_add_one _))
  obtain ⟨z, hzD, hyz⟩ := hD.exists_dist_lt y hδ0
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h z hzD) (ε / 3) (by positivity)]
    with i hi a ha
  have hb : ∀ L : E →L[𝕜] F, ‖L‖ ≤ C → dist (L y) (L z) < ε / 3 := fun L hL ↦ by
    rw [dist_eq_norm, ← map_sub]
    refine (L.le_opNorm _).trans_lt (lt_of_le_of_lt ?_ hCδ)
    rw [← dist_eq_norm]
    exact mul_le_mul (hL.trans (le_abs_self C)) hyz.le dist_nonneg (abs_nonneg C)
  calc dist (G' a y) (G i a y)
      ≤ dist (G' a y) (G' a z) + dist (G' a z) (G i a z) + dist (G i a z) (G i a y) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact hb _ (hG' a ha)
        · exact hi a ha
        · rw [dist_comm]; exact hb _ (hG i a ha)
    _ = ε := by ring

/-- If `T i → T'` strongly with `‖T i‖ ≤ C` and `u i → u₀`, then `T i (u i) → T' u₀`. -/
theorem tendsto_apply_apply_of_norm_le {T : ι → E →L[𝕜] F} {T' : E → F} {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) {u : ι → E} {u₀ : E} (hu : Tendsto u l (𝓝 u₀))
    (h : Tendsto (fun i ↦ T i u₀) l (𝓝 (T' u₀))) :
    Tendsto (fun i ↦ T i (u i)) l (𝓝 (T' u₀)) := by
  have h1 : Tendsto (fun i ↦ T i (u i - u₀)) l (𝓝 0) :=
    squeeze_zero_norm (fun i ↦ (T i).le_of_opNorm_le (hT i) _)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul C)
  have h2 := h1.add h
  rw [zero_add] at h2
  exact h2.congr fun i ↦ by rw [map_sub, sub_add_cancel]

/-- Strong convergence of a uniformly bounded family passes to powers. -/
theorem tendsto_pow_apply_of_norm_le {T : ι → E →L[𝕜] E} {T' : E →L[𝕜] E} {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) (h : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (T' x))) (n : ℕ) (x : E) :
    Tendsto (fun i ↦ (T i ^ n) x) l (𝓝 ((T' ^ n) x)) := by
  induction n generalizing x with
  | zero => simpa using tendsto_const_nhds
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    exact tendsto_apply_apply_of_norm_le hT (ih x) (h _)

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
