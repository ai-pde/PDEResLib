import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PDEResLib.Toolkit.Calculus.Gluing.JointGluing

/-!
# Smooth series with locally summable derivative bounds

Mathlib's `contDiff_tsum` needs bounds `‖Dᵏ fᵢ(x)‖ ≤ uₖ(i)` with `Σᵢ uₖ(i) < ∞` that hold at
*every* point `x`. Here the bounds are only required on a ball around each point
(`LocSummableDerivs`): the series is cut off by a bump function `χ = 1` near the point (Leibniz
rule, `norm_iteratedFDeriv_smul_le`), and `contDiff_tsum` applies to `Σᵢ χ fᵢ`, which agrees with
`Σᵢ fᵢ` near the point. Main statements (domain finite-dimensional, so that bumps have compact
support):

* `LocSummableDerivs.of_eventually_le`: for sequences, bounds for almost all terms suffice;
* `contDiff_tsum_of_loc`: `Σᵢ fᵢ` is `C^∞`;
* `iteratedFDeriv_tsum_of_loc`: `Dᵏ Σᵢ fᵢ = Σᵢ Dᵏ fᵢ` (and `summable_iteratedFDeriv_of_loc`);
* `norm_iteratedFDeriv_tsum_le_of_loc`: `‖Dᵏ Σᵢ fᵢ(x)‖ ≤ Σᵢ uᵢ` on a set where `‖Dᵏ fᵢ‖ ≤ uᵢ`;
* `iteratedDeriv_slice_tsum_of_loc`: on `ℝ × E`, time derivatives along slices are termwise,
  `∂ₛʲ Σᵢ fᵢ(s, X) = Σᵢ ∂ₛʲ fᵢ(s, X)` (with `Toolkit/Calculus/JointGluing.lean`).

Used for the fixed point of BCGJVY Theorem 9.2 (`KineticTheory/Implosion/Bootstrap`), where the
limit of the iteration is the series of its smoothly extended increments, with derivative bounds
only on compact sets (the weights `⟨X⟩^{η̄}`, `η̄ < 0`, give no global sup bounds).
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Toolkit.Calculus

variable {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Locally summable derivative bounds**: around every point there is a ball on which, for
each order `k`, `‖Dᵏ fᵢ‖ ≤ uₖ(i)` with `Σᵢ uₖ(i) < ∞`. -/
def LocSummableDerivs (f : α → E → F) : Prop :=
  ∀ x₀ : E, ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, ∃ u : α → ℝ, Summable u ∧
    ∀ i, ∀ x ∈ ball x₀ r, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ u i

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- Global bounds give locally summable ones. -/
theorem LocSummableDerivs.of_global {f : α → E → F} (h : ∀ k : ℕ, ∃ u : α → ℝ, Summable u ∧
    ∀ i x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ u i) : LocSummableDerivs f := fun _ ↦
  ⟨1, one_pos, fun k ↦ by
    obtain ⟨u, hu, hb⟩ := h k
    exact ⟨u, hu, fun i x _ ↦ hb i x⟩⟩

omit [CompleteSpace F] in
/-- For a sequence of smooth functions it suffices to have summable derivative bounds on the unit
balls for all but finitely many terms (depending on the centre and the order). -/
theorem LocSummableDerivs.of_eventually_le {f : ℕ → E → F} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (h : ∀ x₀ k, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ j in atTop, ∀ x ∈ ball x₀ 1, ‖iteratedFDeriv ℝ k (f j) x‖ ≤ u j) :
    LocSummableDerivs f := fun x₀ ↦ ⟨1, one_pos, fun k ↦ by
  classical
  obtain ⟨u, hu, hb⟩ := h x₀ k
  choose B hB using fun j ↦ (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn
    ((hf j).continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  refine ⟨fun j ↦ if ∀ x ∈ ball x₀ 1, ‖iteratedFDeriv ℝ k (f j) x‖ ≤ u j then u j else B j,
    (summable_congr_atTop (hb.mono fun j hj ↦ ite_eq_left hj)).2 hu, fun j x hx ↦ ?_⟩
  dsimp only
  split_ifs with hj
  exacts [hj x hx, hB j x (ball_subset_closedBall hx)]⟩

omit [CompleteSpace F] in
/-- The cutoff series: with a bump `χ` (`χ = 1` near `x₀`, supported in `ball x₀ r`), the terms
`χ fᵢ` have summable derivative bounds on the whole space. -/
theorem exists_cutoff_lss {f : α → E → F} (hf : ∀ i, ContDiff ℝ ∞ (f i)) {x₀ : E} {r : ℝ}
    (hr : 0 < r) (hu : ∀ k : ℕ, ∃ u : α → ℝ, Summable u ∧
      ∀ i, ∀ x ∈ ball x₀ r, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ u i) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ x in 𝓝 x₀, χ x = 1) ∧
      ∀ k : ℕ, ∃ v : α → ℝ, Summable v ∧ ∀ i x,
        ‖iteratedFDeriv ℝ k (fun y ↦ χ y • f i y) x‖ ≤ v i := by
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hbc : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  refine ⟨b, hbc, ?_, ?_⟩
  · filter_upwards [closedBall_mem_nhds x₀ (show (0 : ℝ) < r / 4 by positivity)] with x hx
    exact b.one_of_mem_closedBall hx
  intro k
  choose U hUs hUb using hu
  have hM : ∀ j : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ j (b : E → ℝ) x‖ ≤ M := fun j ↦
    (hbc.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (b.hasCompactSupport.iteratedFDeriv j)
  choose M hMb using hM
  have hU0 : ∀ m i, 0 ≤ U m i := fun m i ↦
    (norm_nonneg _).trans (hUb m i x₀ (mem_ball_self hr))
  have hM0 : ∀ j, 0 ≤ M j := fun j ↦ (norm_nonneg _).trans (hMb j x₀)
  refine ⟨fun i ↦ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * M j * U (k - j) i,
    summable_sum fun j _ ↦ (hUs (k - j)).mul_left _, fun i x ↦ ?_⟩
  refine (norm_iteratedFDeriv_smul_le hbc (hf i) x (by exact_mod_cast le_top)).trans
    (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hx : x ∈ ball x₀ r
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (hMb j x) (by positivity))
      (hUb (k - j) i x hx) (norm_nonneg _) (mul_nonneg (by positivity) (hM0 j))
  · have hz : iteratedFDeriv ℝ j (b : E → ℝ) x = 0 := by
      by_contra hne
      have hs := support_iteratedFDeriv_subset (𝕜 := ℝ) j (Function.mem_support.2 hne)
      rw [b.tsupport_eq, mem_closedBall] at hs
      have hr2 : b.rOut < r := show r / 2 < r by linarith
      exact hx (mem_ball.2 (by linarith))
    rw [hz, norm_zero, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) (hM0 j)) (hU0 _ i)

variable {f : α → E → F}

/-- **Smoothness of a series with locally summable derivative bounds.** -/
theorem contDiff_tsum_of_loc (hf : ∀ i, ContDiff ℝ ∞ (f i)) (h : LocSummableDerivs f) :
    ContDiff ℝ ∞ fun x ↦ ∑' i, f i x := by
  refine contDiff_iff_contDiffAt.2 fun x₀ ↦ ?_
  obtain ⟨r, hr, hu⟩ := h x₀
  obtain ⟨χ, hχ, hχ1, hv⟩ := exists_cutoff_lss hf hr hu
  choose V hVs hVb using hv
  have hg : ContDiff ℝ ∞ fun x ↦ ∑' i, χ x • f i x :=
    contDiff_tsum (fun i ↦ hχ.smul (hf i)) (fun k _ ↦ hVs k) fun k i x _ ↦ hVb k i x
  refine hg.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hχ1] with x hx
  simp [hx]

omit [FiniteDimensional ℝ E] in
/-- The derivatives of the terms are summable at every point. -/
theorem summable_iteratedFDeriv_of_loc (h : LocSummableDerivs f) (k : ℕ) (x : E) :
    Summable fun i ↦ iteratedFDeriv ℝ k (f i) x := by
  obtain ⟨r, hr, hu⟩ := h x
  obtain ⟨u, hus, hub⟩ := hu k
  exact Summable.of_norm_bounded hus fun i ↦ hub i x (mem_ball_self hr)

omit [FiniteDimensional ℝ E] in
/-- The terms are summable at every point. -/
theorem summable_of_loc (h : LocSummableDerivs f) (x : E) : Summable fun i ↦ f i x := by
  obtain ⟨r, hr, hu⟩ := h x
  obtain ⟨u, hus, hub⟩ := hu 0
  refine Summable.of_norm_bounded hus fun i ↦ ?_
  have := hub i x (mem_ball_self hr)
  rwa [norm_iteratedFDeriv_zero] at this

/-- **Termwise differentiation**: `Dᵏ Σᵢ fᵢ = Σᵢ Dᵏ fᵢ`. -/
theorem iteratedFDeriv_tsum_of_loc (hf : ∀ i, ContDiff ℝ ∞ (f i)) (h : LocSummableDerivs f)
    (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (fun y ↦ ∑' i, f i y) x = ∑' i, iteratedFDeriv ℝ k (f i) x := by
  obtain ⟨r, hr, hu⟩ := h x
  obtain ⟨χ, hχ, hχ1, hv⟩ := exists_cutoff_lss hf hr hu
  choose V hVs hVb using hv
  have e1 : iteratedFDeriv ℝ k (fun y ↦ ∑' i, f i y) x =
      iteratedFDeriv ℝ k (fun y ↦ ∑' i, χ y • f i y) x := by
    refine (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) ?_ k).eq_of_nhds
    filter_upwards [hχ1] with y hy
    simp [hy]
  have e2 : ∀ i, iteratedFDeriv ℝ k (fun y ↦ χ y • f i y) x = iteratedFDeriv ℝ k (f i) x := by
    intro i
    refine (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) ?_ k).eq_of_nhds
    filter_upwards [hχ1] with y hy
    simp [hy]
  rw [e1, iteratedFDeriv_tsum_apply (f := fun i y ↦ χ y • f i y)
    (fun i ↦ hχ.smul (hf i)) (fun k _ ↦ hVs k)
    (fun k i x _ ↦ hVb k i x) (by exact_mod_cast le_top) x]
  simp_rw [e2]

/-- **Bound of the derivatives of the series** on a ball where the terms have summable bounds. -/
theorem norm_iteratedFDeriv_tsum_le_of_loc (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (h : LocSummableDerivs f) {k : ℕ} {S : Set E} {u : α → ℝ} (hus : Summable u)
    (hub : ∀ i, ∀ x ∈ S, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ u i) {x : E} (hx : x ∈ S) :
    ‖iteratedFDeriv ℝ k (fun y ↦ ∑' i, f i y) x‖ ≤ ∑' i, u i := by
  rw [iteratedFDeriv_tsum_of_loc hf h k x]
  exact tsum_of_norm_bounded hus.hasSum fun i ↦ hub i x hx

/-- **Termwise time derivatives along slices** of a series on `ℝ × E`. -/
theorem iteratedDeriv_slice_tsum_of_loc {f : α → ℝ × E → F} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (h : LocSummableDerivs f) (j : ℕ) (s : ℝ) (X : E) :
    iteratedDeriv j (fun t ↦ ∑' i, f i (t, X)) s =
      ∑' i, iteratedDeriv j (fun t ↦ f i (t, X)) s := by
  rw [iteratedDeriv_slice_eq (f := fun p ↦ ∑' i, f i p) (contDiff_tsum_of_loc hf h),
    iteratedFDeriv_tsum_of_loc hf h]
  have hm := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × E) F
    (fun _ ↦ sDir E)).map_tsum (summable_iteratedFDeriv_of_loc h j (s, X))
  simp only [ContinuousMultilinearMap.apply_apply] at hm
  rw [hm]
  simp_rw [iteratedDeriv_slice_eq (hf _)]

end Toolkit.Calculus
