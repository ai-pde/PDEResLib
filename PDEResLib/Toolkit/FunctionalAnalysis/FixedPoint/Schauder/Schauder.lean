import PDEResLib.Toolkit.FunctionalAnalysis.FixedPoint.Brouwer.Convex

/-!
# Schauder's fixed point theorem

Source: Evans §9.2.2 (`pde_latex/PDE/Methods/FixedPoint/SchauderFixedPoint.tex`).

* `exists_fixedPoint_of_isCompact_of_convex`: a continuous self-map of a nonempty compact convex
  subset of a real normed space has a fixed point.
* `exists_fixedPoint_of_isClosed_of_image_subset_isCompact`: the same conclusion holds when the
  convex set `K` is closed rather than compact, provided `A '' K` lies in a compact set. This is
  the form used to prove Schaefer's theorem.

## Proof

For `ε > 0`, choose points `u_i ∈ A '' K` whose `ε`-balls cover `A '' K`, and put
`μ_i(v) = max (ε - ‖v - u_i‖) 0`. Evans' Schauder projection is
`P_ε v = ∑ μ_i(v) u_i / ∑ μ_i(v)`.

Brouwer's theorem on the convex hull of the `u_i`, a compact subset of the finite-dimensional space
that they span, gives a fixed point `x` of `P_ε ∘ A`. Hence `‖A x - x‖ = ‖A x - P_ε (A x)‖ ≤ ε`.
Finally, compactness of `A '' K` and continuity of `A` produce a genuine fixed point.
-/

open Set Metric Filter Topology

noncomputable section

namespace FixedPoint.Schauder

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Approximate fixed points.** If `A` maps the nonempty convex set `K` continuously into
itself, and `A '' K` is totally bounded, then `A` has `ε`-approximate fixed points in `K`. -/
theorem exists_approx_fixedPoint {K : Set X} (hconv : Convex ℝ K) (hne : K.Nonempty) {A : X → X}
    (hA : ContinuousOn A K) (hmaps : MapsTo A K K) (htb : TotallyBounded (A '' K)) {ε : ℝ}
    (hε : 0 < ε) : ∃ x ∈ K, ‖A x - x‖ ≤ ε := by
  classical
  obtain ⟨t, htK, htfin, hcover⟩ := finite_approx_of_totallyBounded htb ε hε
  have : Fintype t := htfin.fintype
  -- the Schauder projection `v ↦ ∑ w_i(v) i`, with the weights `w_i = μ_i / ∑ μ_j`
  let μ : X → t → ℝ := fun v i ↦ max (ε - ‖v - i‖) 0
  let w : X → t → ℝ := fun v i ↦ μ v i / ∑ j, μ v j
  have hμ0 : ∀ v i, 0 ≤ μ v i := fun v i ↦ le_max_right _ _
  have hw0 : ∀ v i, 0 ≤ w v i := fun v i ↦
    div_nonneg (hμ0 v i) (Finset.sum_nonneg fun j _ ↦ hμ0 v j)
  have hSpos : ∀ x ∈ K, 0 < ∑ i, μ (A x) i := fun x hx ↦ by
    obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem A hx))
    exact Finset.sum_pos' (fun i _ ↦ hμ0 _ i) ⟨⟨y, hy⟩, Finset.mem_univ _,
      lt_max_of_lt_left (sub_pos.2 (mem_ball_iff_norm.1 hvy))⟩
  have hw1 : ∀ x ∈ K, ∑ i, w (A x) i = 1 := fun x hx ↦ by
    rw [← Finset.sum_div, div_self (hSpos x hx).ne']
  -- Brouwer on the convex hull of the centres, in the subspace `V` that they span
  let V := Submodule.span ℝ t
  let u : t → V := fun i ↦ ⟨i, Submodule.subset_span i.2⟩
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ htfin
  have hK : MapsTo V.subtype (convexHull ℝ (range u)) K :=
    convexHull_min (t := V.subtype ⁻¹' K)
      (range_subset_iff.2 fun i ↦ hmaps.image_subset (htK i.2)) (hconv.linear_preimage V.subtype)
  have hAc : ContinuousOn (fun x : V ↦ A x) (convexHull ℝ (range u)) :=
    hA.comp continuous_subtypeVal.continuousOn hK
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y, hy, -⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem A hx₀))
  obtain ⟨x, hx, hfix⟩ :=
    FixedPoint.Brouwer.exists_fixedPoint_of_isCompact_of_convex_of_finiteDimensional
      ((finite_range u).isCompact_convexHull ℝ) (convex_convexHull ℝ _)
      ⟨u ⟨y, hy⟩, subset_convexHull ℝ _ (mem_range_self _)⟩ (f := fun x ↦ ∑ i, w (A x) i • u i)
      (continuousOn_finsetSum _ fun i _ ↦
        (((by fun_prop : Continuous fun v ↦ μ v i).comp_continuousOn hAc).div
          ((by fun_prop : Continuous fun v ↦ ∑ j, μ v j).comp_continuousOn hAc)
          fun x hx ↦ (hSpos x (hK hx)).ne').smul continuousOn_const)
      (fun x hx ↦ (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw0 _ i) (hw1 x (hK hx))
        fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i))
  -- only centres `i` with `‖A x - i‖ < ε` have a positive weight
  refine ⟨x, hK hx, ?_⟩
  have hdiff : A x - x = ∑ i, w (A x) i • (A x - (i : X)) := by
    have : (x : X) = ∑ i, w (A x) i • (i : X) := by
      simpa [u] using (congrArg (V.subtype ·) hfix).symm
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1 x (hK hx), one_smul, ← this]
  calc ‖A x - x‖ ≤ ∑ i, w (A x) i * ε := hdiff ▸ norm_sum_le_of_le _ fun i _ ↦ ?_
    _ = ε := by rw [← Finset.sum_mul, hw1 x (hK hx), one_mul]
  rw [norm_smul, Real.norm_of_nonneg (hw0 _ i)]
  rcases le_total ‖A x - i‖ ε with h | h
  · exact mul_le_mul_of_nonneg_left h (hw0 _ i)
  · simp [w, μ, h]

/-- **Schauder's fixed point theorem, compact-image form.** Let `K` be a nonempty closed convex
subset of a real normed space, and `A` a continuous map of `K` into itself whose image `A '' K`
lies in a compact set `C`. Then `A` has a fixed point in `K`. -/
theorem exists_fixedPoint_of_isClosed_of_image_subset_isCompact {K : Set X} (hconv : Convex ℝ K)
    (hclosed : IsClosed K)
    (hne : K.Nonempty) {A : X → X} (hA : ContinuousOn A K) (hmaps : MapsTo A K K) {C : Set X}
    (hC : IsCompact C) (hAC : A '' K ⊆ C) : ∃ x ∈ K, A x = x := by
  have htb : TotallyBounded (A '' K) := hC.totallyBounded.subset hAC
  -- approximate fixed points along `ε = 1 / (k + 1)`
  have happrox : ∀ k : ℕ, ∃ x ∈ K, ‖A x - x‖ ≤ 1 / ((k : ℝ) + 1) := fun k ↦
    exists_approx_fixedPoint hconv hne hA hmaps htb (by positivity)
  choose x hxK hxA using happrox
  obtain ⟨y, -, φ, hφ, hlim⟩ := hC.tendsto_subseq fun k ↦ hAC (mem_image_of_mem A (hxK k))
  -- `x (φ k)` converges to `y` as well
  have hsmall : Tendsto (fun k ↦ A (x (φ k)) - x (φ k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ hxA (φ k)) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have hxlim : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 y) := by
    have := hlim.sub hsmall
    simpa using this
  have hyK : y ∈ K := hclosed.mem_of_tendsto hxlim (Eventually.of_forall fun k ↦ hxK (φ k))
  refine ⟨y, hyK, ?_⟩
  have hAlim : Tendsto (fun k ↦ A (x (φ k))) atTop (𝓝 (A y)) :=
    (hA y hyK).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hxlim, Eventually.of_forall fun k ↦ hxK (φ k)⟩)
  exact tendsto_nhds_unique hAlim hlim

/-- **Schauder's fixed point theorem** (Evans §9.2.2). A continuous self-map of a nonempty
compact convex subset of a real normed space has a fixed point. -/
theorem exists_fixedPoint_of_isCompact_of_convex {K : Set X} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hne : K.Nonempty) {A : X → X} (hA : ContinuousOn A K)
    (hmaps : MapsTo A K K) : ∃ x ∈ K, A x = x :=
  exists_fixedPoint_of_isClosed_of_image_subset_isCompact hconv hK.isClosed hne hA hmaps hK
    (image_subset_iff.mpr hmaps)

end FixedPoint.Schauder
