import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Sequences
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

Evans applies Brouwer on the convex hull `K_ε` of the `u_i`. Here we apply it instead to the map
`w ↦ (μ_i(A (∑ w_j u_j)) / ∑ μ_j)_i` on the standard simplex of weights. This is a nonempty
compact convex subset of `ℝ^N`, so
`FixedPoint.Brouwer.exists_fixedPoint_of_isCompact_of_convex_of_finiteDimensional` applies directly.
A fixed point `w` gives `x = ∑ w_i u_i ∈ K` with `P_ε (A x) = x`, hence `‖A x - x‖ ≤ ε`.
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
  set T : Finset X := htfin.toFinset with hTdef
  have hTK : ∀ i : T, (i : X) ∈ K := fun i ↦ by
    have : (i : X) ∈ t := (Set.Finite.mem_toFinset htfin).mp i.2
    obtain ⟨y, hy, hyi⟩ := htK this
    exact hyi ▸ hmaps hy
  -- the weights `μ_i` and their sum
  set μ : X → T → ℝ := fun v i ↦ max (ε - ‖v - i‖) 0 with hμdef
  set S : X → ℝ := fun v ↦ ∑ i, μ v i with hSdef
  have hμ0 : ∀ v i, 0 ≤ μ v i := fun v i ↦ le_max_right _ _
  have hμc : ∀ i, Continuous fun v ↦ μ v i := fun i ↦ by
    simp only [hμdef]
    fun_prop
  have hSc : Continuous S := continuous_finsetSum _ fun i _ ↦ hμc i
  have hSpos : ∀ v ∈ A '' K, 0 < S v := by
    intro v hv
    obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.mp (hcover hv)
    have hyT : y ∈ T := (Set.Finite.mem_toFinset htfin).mpr hy
    refine Finset.sum_pos' (fun i _ ↦ hμ0 v i) ⟨⟨y, hyT⟩, Finset.mem_univ _, ?_⟩
    simp only [hμdef]
    rw [mem_ball, dist_eq_norm] at hvy
    exact lt_max_of_lt_left (by linarith)
  -- the map on the simplex of weights
  set L : (T → ℝ) → X := fun w ↦ ∑ i, w i • (i : X) with hLdef
  have hLc : Continuous L := continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).smul continuous_const
  -- the standard simplex of weights, as a subset of `ℝ^T`
  set Δ : Set (T → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} with hΔdef
  have hΔconv : Convex ℝ Δ := by
    intro v hv w hw a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hv.1 i)) (mul_nonneg hb (hw.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hv.2, hw.2, mul_one, hab]
  have hΔcomp : IsCompact Δ := by
    refine (isCompact_Icc (a := (0 : T → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have hnonneg : IsClosed {w : T → ℝ | ∀ i, 0 ≤ w i} := by
        rw [ofPred_forall]
        exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
      exact hnonneg.inter
        (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
    · exact fun w hw ↦ ⟨hw.1, fun i ↦
        (Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩
  have hLK : ∀ w ∈ Δ, L w ∈ K := fun w hw ↦
    hconv.sum_mem (fun i _ ↦ hw.1 i) hw.2 fun i _ ↦ hTK i
  set h : (T → ℝ) → (T → ℝ) := fun w i ↦ μ (A (L w)) i / S (A (L w)) with hhdef
  have hhmaps : MapsTo h Δ Δ := by
    intro w hw
    have hpos := hSpos _ (mem_image_of_mem A (hLK w hw))
    refine ⟨fun i ↦ div_nonneg (hμ0 _ i) hpos.le, ?_⟩
    simp only [hhdef, ← Finset.sum_div]
    exact div_self hpos.ne'
  have hhc : ContinuousOn h Δ := by
    intro w hw
    have hpos := hSpos _ (mem_image_of_mem A (hLK w hw))
    have hAL : ContinuousWithinAt (fun w ↦ A (L w)) Δ w :=
      (hA (L w) (hLK w hw)).comp hLc.continuousWithinAt (fun w hw ↦ hLK w hw)
    refine continuousWithinAt_pi.mpr fun i ↦ ?_
    exact ((hμc i).continuousAt.comp_continuousWithinAt hAL).div
      (hSc.continuousAt.comp_continuousWithinAt hAL) hpos.ne'
  -- the index set is nonempty, since it covers `A '' K ≠ ∅`
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i₀, hi₀, -⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem A hx₀))
  have hi₀T : i₀ ∈ T := (Set.Finite.mem_toFinset htfin).mpr hi₀
  obtain ⟨w, hw, hfix⟩ :=
    FixedPoint.Brouwer.exists_fixedPoint_of_isCompact_of_convex_of_finiteDimensional
      hΔcomp hΔconv
      ⟨Pi.single ⟨i₀, hi₀T⟩ 1, (Pi.single_nonneg.mpr zero_le_one : (0 : T → ℝ) ≤ _), by simp⟩ hhc hhmaps
  -- the fixed point `x = L w`
  · refine ⟨L w, hLK w hw, ?_⟩
    set v := A (L w) with hvdef
    have hpos := hSpos v (mem_image_of_mem A (hLK w hw))
    have hwi : ∀ i, w i = μ v i / S v := fun i ↦ (congrFun hfix i).symm
    have hsum1 : ∑ i, w i = 1 := hw.2
    have hdiff : v - L w = ∑ i, w i • (v - (i : X)) := by
      simp only [hLdef, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
    rw [hdiff]
    calc ‖∑ i, w i • (v - (i : X))‖ ≤ ∑ i, ‖w i • (v - (i : X))‖ := norm_sum_le _ _
      _ ≤ ∑ i, w i * ε := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hw.1 i)]
          rcases (hw.1 i).lt_or_eq with hpos' | hzero
          · refine mul_le_mul_of_nonneg_left ?_ (hw.1 i)
            have : 0 < μ v i := by
              rw [hwi i] at hpos'
              exact (div_pos_iff_of_pos_right hpos).mp hpos'
            have : 0 < ε - ‖v - (i : X)‖ := by
              by_contra hle
              push Not at hle
              simp only [hμdef, max_eq_right hle] at this
              exact lt_irrefl _ this
            linarith
          · rw [← hzero]
            simp
      _ = ε := by rw [← Finset.sum_mul, hsum1, one_mul]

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
