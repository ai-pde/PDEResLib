import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Dual.Characterization
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Zero
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertBoundedSeqWeakSubseq
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Compactness of the inclusion `L²(Ω; F) ↪ H^{-k}(Ω; F)`

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ`,
`Ω ⊆ E` a bounded open set, `F` a finite-dimensional real inner-product space and `k ≥ 1`. The
inclusion `J : L²(Ω; F) → H^{-k}(Ω; F)`, `⟨Jf, v⟩ = ∫_Ω ⟪f, v⟫` (`PDEResLib.HkNeg.ofLp`), is the
transpose of the Rellich–Kondrachov inclusion `H^k₀(Ω; F) → L²(Ω; F)`, hence a compact operator.
Consequently it maps weakly convergent sequences of `L²(Ω; F)` to norm convergent sequences of
`H^{-k}(Ω; F)`, and every bounded sequence of `L²(Ω; F)` has a subsequence converging weakly in
`L²` whose image converges in `H^{-k}`. No regularity of `∂Ω` is needed.

## Main results

Functional analysis:

* `PDEResLib.IsCompactOperator.strongDual_comp`: **the transpose of a compact operator is
  compact**: for a compact `T : X →L[ℝ] Y` between real normed spaces, `ℓ ↦ ℓ ∘ T` is a compact
  operator `Y* → X*` (one direction of Schauder's theorem).
* `PDEResLib.IsCompactOperator.tendsto_of_tendsto_inner`: a compact operator on a real Hilbert
  space maps weakly convergent sequences to norm convergent sequences.

Sobolev spaces:

* `HkNeg.ofLp_eq_of_forall_integral`: a bounded linear map `L² → H^{-k}` with
  `⟨Jf, v⟩ = ∫_Ω ⟪f, v⟫` is `HkNeg.ofLp` (with `HkNeg.ofLp_apply_eq_integral`, in
  `Sobolev/Basic/Dual/Characterization.lean`).
* `HkZero.isCompactOperator_toLpCLM_of_one_le`: Rellich–Kondrachov `H^k₀ ↪ L²` for every
  `k ≥ 1`; `HkZero.totallyBounded_image_closedBall`: the `L²` image of a ball of `H^k₀` is totally
  bounded (has a finite `ε`-net for every `ε > 0`).
* `HkNeg.isCompactOperator_ofLp`: **`L²(Ω; F) ↪ H^{-k}(Ω; F)` is compact**.
* `HkNeg.tendsto_ofLp_of_tendsto_inner`, `HkNeg.tendsto_norm_ofLp_of_tendsto_inner`: weak
  convergence in `L²` implies norm convergence in `H^{-k}` (no boundedness hypothesis: weakly
  convergent sequences are bounded).
* `HkNeg.exists_subseq_tendsto_ofLp`: a bounded sequence `(fₙ)` of `L²(Ω; F)` has a subsequence
  converging weakly in `L²` to some `g` with `J f_{m j} → J g` in `H^{-k}`.

## Implementation notes

* `IsCompactOperator.strongDual_comp` is proved by an `ε`-net argument: if `y₁, …, y_N` is a
  `δ`-net of `T(B_X)`, the map `ℓ ↦ (ℓ yᵢ)ᵢ ∈ ℝᴺ` sends the unit ball of `Y*` into a compact set,
  and two functionals with `|ℓ yᵢ - ℓ' yᵢ| < δ` for all `i` satisfy `‖ℓ ∘ T - ℓ' ∘ T‖ ≤ 3δ`.
* `J = (ℓ ↦ ℓ ∘ T) ∘ (f ↦ ⟪f, ·⟫)` for the compact inclusion `T : H^k₀ → L²`
  (`HkZero.isCompactOperator_toLpCLM`, `Sobolev/Compactness/Zero.lean`).
* Finite-dimensionality of `F` is needed for the Rellich–Kondrachov theorem.
-/

open MeasureTheory TopologicalSpace Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### Compact operators: transposes and weak convergence -/

section Transpose

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- **The transpose of a compact operator is compact**: for a compact operator `T : X → Y`
between real normed spaces, `ℓ ↦ ℓ ∘ T` is a compact operator `Y* → X*`. -/
theorem IsCompactOperator.strongDual_comp {T : X →L[ℝ] Y} (hT : IsCompactOperator T) :
    IsCompactOperator fun ℓ : StrongDual ℝ Y => ℓ.comp T := by
  let L : StrongDual ℝ Y →ₗ[ℝ] StrongDual ℝ X :=
    { toFun := fun ℓ => ℓ.comp T
      map_add' := fun ℓ ℓ' => ContinuousLinearMap.add_comp ℓ ℓ' T
      map_smul' := fun c ℓ => ContinuousLinearMap.smul_comp c ℓ T }
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall L one_pos).2 ?_
  refine (TotallyBounded.closure ?_).isCompact_of_isClosed isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set δ := ε / 4 with hδ_def
  have hδ : 0 < δ := by positivity
  -- a finite `δ`-net `t` of `T(B_X)`
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (f := T.toLinearMap) 1
  obtain ⟨t, -, ht, hKt⟩ := finite_approx_of_totallyBounded hK.totallyBounded δ hδ
  haveI : Fintype t := ht.fintype
  -- the unit ball of `Y*`, evaluated on the net, is relatively compact in `ℝ^t`
  let P : StrongDual ℝ Y → (t → ℝ) := fun ℓ y => ℓ y
  have hS : TotallyBounded (P '' closedBall 0 1) := by
    refine (isCompact_closedBall (0 : t → ℝ) (∑ y : t, ‖(y : Y)‖)).totallyBounded.subset ?_
    rintro _ ⟨ℓ, hℓ, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro y
    calc ‖ℓ y‖ ≤ ‖ℓ‖ * ‖(y : Y)‖ := ℓ.le_opNorm y
      _ ≤ 1 * ‖(y : Y)‖ := by
          gcongr
          exact mem_closedBall_zero_iff.1 hℓ
      _ = ‖(y : Y)‖ := one_mul _
      _ ≤ ∑ y : t, ‖(y : Y)‖ :=
          Finset.single_le_sum (f := fun y : t => ‖(y : Y)‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_univ y)
  obtain ⟨s, hsS, hs, hSs⟩ := finite_approx_of_totallyBounded hS δ hδ
  have hsS' : ∀ z ∈ s, ∃ ℓ : StrongDual ℝ Y, ℓ ∈ closedBall (0 : StrongDual ℝ Y) 1 ∧ P ℓ = z :=
    fun z hz => hsS hz
  choose! g hg using hsS'
  refine ⟨(fun z => L (g z)) '' s, hs.image _, ?_⟩
  rintro _ ⟨ℓ, hℓ, rfl⟩
  obtain ⟨z, hz, hPz⟩ := Set.mem_iUnion₂.1 (hSs ⟨ℓ, hℓ, rfl⟩)
  obtain ⟨hgz, hPg⟩ := hg z hz
  refine Set.mem_iUnion₂.2 ⟨L (g z), ⟨z, hz, rfl⟩, ?_⟩
  -- `ℓ` and `g z` are `δ`-close on the net
  have hcoord : ∀ y : t, |ℓ y - g z y| < δ := fun y => by
    rw [mem_ball, dist_eq_norm, ← hPg] at hPz
    have := (norm_le_pi_norm (P ℓ - P (g z)) y).trans_lt hPz
    simpa [P, Real.norm_eq_abs] using this
  have hℓg : ‖ℓ - g z‖ ≤ 2 := (norm_sub_le _ _).trans (by
    linarith [mem_closedBall_zero_iff.1 hℓ, mem_closedBall_zero_iff.1 hgz])
  rw [mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    fun x hx => ?_ : ‖L ℓ - L (g z)‖ ≤ 3 * δ) (by rw [hδ_def]; linarith)
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1
    (hKt (hTK ⟨x, mem_closedBall_zero_iff.2 hx.le, rfl⟩))
  rw [mem_ball, dist_eq_norm] at hxy
  have h1 : (L ℓ - L (g z)) x = (ℓ - g z) (T x - y) + (ℓ - g z) y := by
    rw [← map_add, sub_add_cancel]
    rfl
  rw [h1]
  calc ‖(ℓ - g z) (T x - y) + (ℓ - g z) y‖
      ≤ ‖(ℓ - g z) (T x - y)‖ + ‖(ℓ - g z) y‖ := norm_add_le _ _
    _ ≤ ‖ℓ - g z‖ * ‖T x - y‖ + δ := by
        refine add_le_add ((ℓ - g z).le_opNorm _) ?_
        rw [Real.norm_eq_abs]
        exact (hcoord ⟨y, hy⟩).le
    _ ≤ 2 * δ + δ := by
        gcongr
        exact hxy.le
    _ = 3 * δ := by ring

/-- **Compact operators map weakly convergent sequences to norm convergent sequences**: if `T` is
a compact operator on a real Hilbert space `H` and `⟪xₙ, w⟫ → ⟪a, w⟫` for every `w ∈ H`, then
`T xₙ → T a`. (No boundedness of `(xₙ)` is assumed: it follows from the uniform boundedness
principle.) -/
theorem IsCompactOperator.tendsto_of_tendsto_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [CompleteSpace Y] {T : H →L[ℝ] Y}
    (hT : IsCompactOperator T) {x : ℕ → H} {a : H}
    (hx : ∀ w : H, Tendsto (fun n => ⟪x n, w⟫) atTop (𝓝 ⟪a, w⟫)) :
    Tendsto (fun n => T (x n)) atTop (𝓝 (T a)) := by
  -- a weakly convergent sequence is bounded
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖innerSL ℝ (x n)‖ ≤ C := by
    refine banach_steinhaus fun w => ?_
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ (hx w))
    exact ⟨C, fun n => by simpa [innerSL_apply_apply] using hC _ (Set.mem_range_self n)⟩
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (f := T.toLinearMap) C
  refine tendsto_of_totallyBounded_of_forall_dual hK.totallyBounded
    (fun n => hTK ⟨x n, mem_closedBall_zero_iff.2 ((innerSL_apply_norm ℝ (x n)).symm.trans_le
      (hC n)), rfl⟩) fun ℓ => ?_
  have h : ∀ y : H, ⟪y, (InnerProductSpace.toDual ℝ H).symm (ℓ.comp T)⟫ = ℓ (T y) := fun y => by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl
  have h' := hx ((InnerProductSpace.toDual ℝ H).symm (ℓ.comp T))
  simp only [h] at h'
  exact h'

end Transpose

/-! ### Rellich–Kondrachov on `H^k₀`, `k ≥ 1` -/

section Rellich

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {k : ℕ}

/-- **Rellich–Kondrachov on `H^k₀`**: for `Ω` bounded open, `k ≥ 1` and `F` a finite-dimensional
inner-product space, the inclusion `H^k₀(Ω; F) → L²(Ω; F)` is a compact operator. -/
theorem HkZero.isCompactOperator_toLpCLM_of_one_le (hΩ : Bornology.IsBounded (Ω : Set E))
    (hk : 1 ≤ k) : IsCompactOperator (HkZero.toLpCLM ℝ μ Ω k F) := by
  let I : HkZero μ Ω k F →L[ℝ] HkZero μ Ω 1 F :=
    ((WkpSpace.inclusion ℝ μ Ω 2 F hk).comp (WkpZero μ Ω 2 k F).subtypeL).codRestrict _
      fun v => by
        rw [mem_WkpZero_iff]
        exact (mem_WkpZero_iff.1 v.2).of_le hk
  have h : ⇑(HkZero.toLpCLM ℝ μ Ω k F) = HkZero.toLpCLM ℝ μ Ω 1 F ∘ I := by
    funext v
    exact (WkpSpace.toLp_inclusion (𝕜 := ℝ) hk (v : WkpSpace μ Ω 2 k F)).symm
  rw [h]
  exact (HkZero.isCompactOperator_toLpCLM hΩ).comp_clm I

/-- **Rellich–Kondrachov, `ε`-net form**: for `Ω` bounded open and `k ≥ 1`, the image in
`L²(Ω; F)` of a closed ball of `H^k₀(Ω; F)` is totally bounded: it has a finite `L²` `ε`-net for
every `ε > 0`. -/
theorem HkZero.totallyBounded_image_closedBall (hΩ : Bornology.IsBounded (Ω : Set E))
    (hk : 1 ≤ k) (R : ℝ) :
    TotallyBounded (HkZero.toLpCLM ℝ μ Ω k F '' closedBall 0 R) := by
  obtain ⟨K, hK, hsub⟩ :=
    (HkZero.isCompactOperator_toLpCLM_of_one_le hΩ hk).image_closedBall_subset_compact
      (f := (HkZero.toLpCLM ℝ μ Ω k F).toLinearMap) R
  exact hK.totallyBounded.subset hsub

end Rellich

/-! ### The inclusion `L² ↪ H^{-k}` -/

namespace HkNeg

section Integral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {k : ℕ}

/-- **The pairing determines the inclusion**: a continuous linear map `J : L² → H^{-k}` with
`⟨Jf, v⟩ = ∫_Ω ⟪f, v⟫` for all `f ∈ L²(Ω; F)` and `v ∈ H^k₀(Ω; F)` is `HkNeg.ofLp`. -/
theorem ofLp_eq_of_forall_integral (J : Lp F 2 (μ.restrict Ω) →L[ℝ] HkNeg μ Ω k F)
    (hJ : ∀ (f : Lp F 2 (μ.restrict Ω)) (v : HkZero μ Ω k F),
      J f v = ∫ x in Ω, ⟪f x, (v : WkpSpace μ Ω 2 k F) x⟫ ∂μ) :
    J = ofLp μ Ω k F :=
  ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun v => by
    rw [hJ, ofLp_apply_eq_integral]

end Integral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {k : ℕ}

/-- **Compactness of `L²(Ω; F) ↪ H^{-k}(Ω; F)`**: for `Ω` bounded open, `k ≥ 1` and `F` a
finite-dimensional inner-product space, the inclusion `HkNeg.ofLp` is a compact operator. -/
theorem isCompactOperator_ofLp (hΩ : Bornology.IsBounded (Ω : Set E)) (hk : 1 ≤ k) :
    IsCompactOperator (ofLp μ Ω k F) := by
  have hc := (IsCompactOperator.strongDual_comp
    (HkZero.isCompactOperator_toLpCLM_of_one_le (μ := μ) (F := F) hΩ hk)).comp_clm
      (innerSL ℝ (E := Lp F 2 (μ.restrict Ω)))
  have h : (fun ℓ : StrongDual ℝ (Lp F 2 (μ.restrict Ω)) => ℓ.comp (HkZero.toLpCLM ℝ μ Ω k F)) ∘
      ⇑(innerSL ℝ (E := Lp F 2 (μ.restrict Ω))) = ⇑(ofLp μ Ω k F) := by
    funext f
    ext v
    rfl
  rwa [h] at hc

/-- **Weak convergence in `L²` gives norm convergence in `H^{-k}`**: for `Ω` bounded open and
`k ≥ 1`, if `⟪fₙ, w⟫ → ⟪g, w⟫` for every `w ∈ L²(Ω; F)`, then `J fₙ → J g` in `H^{-k}(Ω; F)`. -/
theorem tendsto_ofLp_of_tendsto_inner (hΩ : Bornology.IsBounded (Ω : Set E)) (hk : 1 ≤ k)
    {f : ℕ → Lp F 2 (μ.restrict Ω)} {g : Lp F 2 (μ.restrict Ω)}
    (hweak : ∀ w : Lp F 2 (μ.restrict Ω), Tendsto (fun n => ⟪f n, w⟫) atTop (𝓝 ⟪g, w⟫)) :
    Tendsto (fun n => ofLp μ Ω k F (f n)) atTop (𝓝 (ofLp μ Ω k F g)) :=
  IsCompactOperator.tendsto_of_tendsto_inner (T := ofLp μ Ω k F) (isCompactOperator_ofLp hΩ hk)
    hweak

/-- **Weakly null sequences of `L²` are null in `H^{-k}`**: for `Ω` bounded open and `k ≥ 1`, if
`⟪hₙ, w⟫ → 0` for every `w ∈ L²(Ω; F)`, then
`‖J hₙ‖_{H^{-k}} = sup_{‖v‖_{H^k₀} ≤ 1} |∫_Ω ⟪hₙ, v⟫| → 0`. -/
theorem tendsto_norm_ofLp_of_tendsto_inner (hΩ : Bornology.IsBounded (Ω : Set E)) (hk : 1 ≤ k)
    {h : ℕ → Lp F 2 (μ.restrict Ω)}
    (hweak : ∀ w : Lp F 2 (μ.restrict Ω), Tendsto (fun n => ⟪h n, w⟫) atTop (𝓝 0)) :
    Tendsto (fun n => ‖ofLp μ Ω k F (h n)‖) atTop (𝓝 0) := by
  have h0 := tendsto_ofLp_of_tendsto_inner (k := k) hΩ hk (f := h) (g := 0)
    fun w => by simpa only [inner_zero_left] using hweak w
  simpa only [map_zero, norm_zero] using h0.norm

/-- **Sequential compactness of `L² ↪ H^{-k}` via weak limits**: for `Ω` bounded open and `k ≥ 1`,
every bounded sequence `(fₙ)` of `L²(Ω; F)` has a subsequence `f_{m j}` converging weakly in
`L²(Ω; F)` to some `g`, with `J f_{m j} → J g` in `H^{-k}(Ω; F)`. -/
theorem exists_subseq_tendsto_ofLp (hΩ : Bornology.IsBounded (Ω : Set E)) (hk : 1 ≤ k)
    (f : ℕ → Lp F 2 (μ.restrict Ω)) {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M) :
    ∃ (m : ℕ → ℕ) (g : Lp F 2 (μ.restrict Ω)), StrictMono m ∧
      (∀ w : Lp F 2 (μ.restrict Ω), Tendsto (fun j => ⟪f (m j), w⟫) atTop (𝓝 ⟪g, w⟫)) ∧
      Tendsto (fun j => ofLp μ Ω k F (f (m j))) atTop (𝓝 (ofLp μ Ω k F g)) := by
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨m, g, hm, hweak⟩ := bounded_seq_weak_subseq hM
  exact ⟨m, g, hm, hweak, tendsto_ofLp_of_tendsto_inner hΩ hk hweak⟩

end HkNeg

end PDEResLib
