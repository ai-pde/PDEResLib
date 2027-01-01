import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Estimates
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MaximumPrinciple.Weak
import PDEResLib.Toolkit.FunctionalAnalysis.Compactness.ArzelaAscoliLocallyUniform

/-!
# Sequences of harmonic functions

Let `E` be a finite-dimensional real inner product space of dimension `n` and `Δ` Mathlib's
Laplacian. Throughout, "`u` is harmonic on the open set `Ω`" means `ContDiffOn ℝ 2 u Ω` together
with `∀ x ∈ Ω, Δ u x = 0`.

## Main results

* `PDEResLib.Laplace.harmonic_of_tendstoLocallyUniformlyOn`,
  `PDEResLib.Laplace.harmonic_of_tendstoUniformlyOn`: **(locally) uniform limits of harmonic
  functions are smooth and harmonic** (the mean value property passes to the limit).
* `PDEResLib.Laplace.tendstoUniformlyOn_gradient`: then `∇uₖ → ∇v` uniformly on compact sets.
* `PDEResLib.Laplace.exists_forall_apply_le_mul_apply_of_isCompact`: the **Harnack inequality on
  compact subsets** of a connected open set, `sup_K u ≤ C_K u(x₀)` (Harnack chain argument);
  `PDEResLib.Laplace.tendstoLocallyUniformlyOn_iSup_and_harmonic_of_monotone`: **Harnack's
  convergence theorem** for monotone sequences.
* `PDEResLib.Laplace.norm_sub_le_of_bounded`, `PDEResLib.Laplace.exists_lipschitz_bound`:
  locally bounded harmonic families are locally equi-Lipschitz;
  `PDEResLib.Laplace.exists_subseq_tendstoLocallyUniformlyOn`,
  `PDEResLib.Laplace.exists_subseq_tendstoUniformlyOn_of_bounded`: **compactness of locally
  bounded harmonic sequences** (Arzelà–Ascoli).
* `PDEResLib.Laplace.uniformCauchySeqOn_closure_of_boundary`,
  `PDEResLib.Laplace.exists_limit_of_boundary_tendstoUniformlyOn`: **stability of the Dirichlet
  problem** under uniform convergence of the boundary data (maximum principle).

## Implementation notes

The limit theorems use the converse of the mean value property
(`PDEResLib.Laplace.harmonic_of_ball_mean_value`); equicontinuity comes from the interior gradient
estimate (`PDEResLib.Laplace.norm_gradient_le_sup`) and Harnack chains from
`PDEResLib.Laplace.apply_le_two_pow_mul_apply_center`. All results hold in every dimension.
-/

open MeasureTheory Set Filter Metric Module Topology InnerProductSpace
open scoped ContDiff Laplacian

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The difference of two harmonic functions is harmonic. -/
theorem harmonic_sub {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hharm : ∀ x ∈ Ω, Δ u x = 0) (hv : ContDiffOn ℝ 2 v Ω) (hvharm : ∀ x ∈ Ω, Δ v x = 0) :
    ContDiffOn ℝ 2 (fun y ↦ u y - v y) Ω ∧ ∀ x ∈ Ω, Δ (fun y ↦ u y - v y) x = 0 := by
  refine ⟨hu.sub hv, fun x hx ↦ ?_⟩
  rw [show (fun y ↦ u y - v y) = u - v from rfl,
    (hu.contDiffAt (hΩ.mem_nhds hx)).laplacian_sub (hv.contDiffAt (hΩ.mem_nhds hx)),
    hharm x hx, hvharm x hx, sub_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Partial sums of harmonic functions are harmonic. -/
theorem harmonic_sum_range {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0) (N : ℕ) :
    ContDiffOn ℝ 2 (fun y ↦ ∑ k ∈ Finset.range N, u k y) Ω ∧
      ∀ x ∈ Ω, Δ (fun y ↦ ∑ k ∈ Finset.range N, u k y) x = 0 := by
  refine ⟨ContDiffOn.sum fun k _ ↦ hu k, fun x hx ↦ ?_⟩
  rw [show (fun y ↦ ∑ k ∈ Finset.range N, u k y) = ∑ k ∈ Finset.range N, u k from
    funext fun y ↦ (Finset.sum_apply y _ u).symm,
    laplacian_finset_sum _ _ fun k _ ↦ (hu k).contDiffAt (hΩ.mem_nhds hx)]
  exact Finset.sum_eq_zero fun k _ ↦ hharm k x hx

omit [MeasurableSpace E] [BorelSpace E] in
/-- `∇(u − v) = ∇u − ∇v` at a point of differentiability. -/
theorem gradient_sub {u v : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    gradient (fun y ↦ u y - v y) x = gradient u x - gradient v x := by
  simp only [gradient, fderiv_fun_sub hu hv, map_sub]

/-! ### Uniform limits -/

/-- **Integrals pass to uniform limits**: if `uₖ → v` uniformly on `closedBall x r` (all functions
continuous there), then `∫_{B(x,r)} uₖ → ∫_{B(x,r)} v`. -/
theorem tendsto_setIntegral_of_tendstoUniformlyOn {u : ℕ → E → ℝ} {v : E → ℝ} {x : E} {r : ℝ}
    (hr : 0 < r) (hu : ∀ k, ContinuousOn (u k) (closedBall x r))
    (hv : ContinuousOn v (closedBall x r))
    (hlim : TendstoUniformlyOn u v atTop (closedBall x r)) :
    Tendsto (fun k ↦ ∫ y in ball x r, u k y) atTop (𝓝 (∫ y in ball x r, v y)) := by
  set V := (volume : Measure E).real (ball x r)
  have hV : 0 < V := measureReal_ball_pos x hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hlim (ε / (2 * V)) (by positivity))
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (integrableOn_ball_of_continuousOn (hu k))
    (integrableOn_ball_of_continuousOn hv)]
  have hb : ∀ y ∈ ball x r, ‖u k y - v y‖ ≤ ε / (2 * V) := fun y hy ↦ by
    rw [Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
    exact (hN k hk y (ball_subset_closedBall hy)).le
  have h1 := norm_setIntegral_le_of_norm_le_const (measure_ball_lt_top (μ := volume)) hb
  rw [Real.norm_eq_abs] at h1
  calc |∫ y in ball x r, (u k y - v y)| ≤ ε / (2 * V) * V := h1
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **Locally uniform limits of harmonic functions are harmonic** (and smooth): the ball mean
value property passes to the limit and the limit is continuous. -/
theorem harmonic_of_tendstoLocallyUniformlyOn {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → ℝ}
    {v : E → ℝ} (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0)
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω) :
    ContDiffOn ℝ ∞ v Ω ∧ ∀ x ∈ Ω, Δ v x = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hv : v = fun _ ↦ v 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
    rw [hv, laplacian_const]
    exact ⟨contDiffOn_const, fun _ _ ↦ rfl⟩
  have hcont : ContinuousOn v Ω :=
    hlim.continuousOn (Eventually.of_forall fun k ↦ (hu k).continuousOn).frequently
  refine harmonic_of_ball_mean_value hΩ hcont fun x hx r hr hB ↦ ?_
  have hunif : TendstoUniformlyOn u v atTop (closedBall x r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hlim _ hB (isCompact_closedBall x r)
  have h1 : Tendsto (fun k ↦ u k x) atTop (𝓝 (v x)) :=
    hunif.tendsto_at (mem_closedBall_self hr.le)
  have h2 : Tendsto (fun k ↦ u k x) atTop (𝓝 (⨍ y in ball x r, v y)) := by
    simp only [setAverage_eq, smul_eq_mul]
    refine ((tendsto_setIntegral_of_tendstoUniformlyOn hr (fun k ↦ (hu k).continuousOn.mono hB)
      (hcont.mono hB) hunif).const_mul _).congr fun k ↦ ?_
    rw [mean_value_ball hΩ (ball_subset_closedBall.trans hB) (hu k) (hharm k)
      ((hu k).continuousOn.mono hB) hr, setAverage_eq, smul_eq_mul]
  exact tendsto_nhds_unique h1 h2

/-- **Uniform limits of harmonic functions are harmonic** (and smooth). -/
theorem harmonic_of_tendstoUniformlyOn {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → ℝ} {v : E → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0)
    (hlim : TendstoUniformlyOn u v atTop Ω) : ContDiffOn ℝ ∞ v Ω ∧ ∀ x ∈ Ω, Δ v x = 0 :=
  harmonic_of_tendstoLocallyUniformlyOn hΩ hu hharm hlim.tendstoLocallyUniformlyOn

/-- **Uniform limits on a subset are harmonic in its interior**: if the harmonic functions `uₖ` on
`Ω` converge uniformly on a set `V ⊆ Ω` to `v`, then `v` is continuous on `V` and (smooth and)
harmonic on `interior V`. -/
theorem harmonic_interior_of_tendstoUniformlyOn {Ω : Set E} {u : ℕ → E → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0) {V : Set E}
    (hVΩ : V ⊆ Ω) {v : E → ℝ} (hlim : TendstoUniformlyOn u v atTop V) :
    ContinuousOn v V ∧ ContDiffOn ℝ ∞ v (interior V) ∧ ∀ x ∈ interior V, Δ v x = 0 := by
  have hint : interior V ⊆ Ω := interior_subset.trans hVΩ
  exact ⟨hlim.continuousOn (Eventually.of_forall fun k ↦ (hu k).continuousOn.mono hVΩ).frequently,
    harmonic_of_tendstoUniformlyOn isOpen_interior (fun k ↦ (hu k).mono hint)
      (fun k x hx ↦ hharm k x (hint hx)) (hlim.mono interior_subset)⟩

/-- **Locally uniform convergence of gradients**: if the harmonic functions `uₖ` converge locally
uniformly on `Ω` to the harmonic function `v`, then `∇uₖ → ∇v` uniformly on every compact
`K ⊆ Ω` (interior gradient estimate for `uₖ − v` on balls of a fixed radius `δ` around `K`). -/
theorem tendstoUniformlyOn_gradient {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → ℝ} {v : E → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0)
    (hv : ContDiffOn ℝ 2 v Ω) (hvharm : ∀ x ∈ Ω, Δ v x = 0)
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    TendstoUniformlyOn (fun k x ↦ gradient (u k) x) (fun x ↦ gradient v x) atTop K := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hunif : TendstoUniformlyOn u v atTop (cthickening δ K) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hlim _ hδΩ hK.cthickening
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn1 : n + 1 ≠ 0 := by positivity
  have hε' : 0 < ε * δ / (2 * (n + 1)) := by positivity
  filter_upwards [hunif _ hε'] with k hk
  intro x hx
  have hxK' : closedBall x δ ⊆ cthickening δ K := closedBall_subset_cthickening hx δ
  have hB : closedBall x δ ⊆ Ω := hxK'.trans hδΩ
  have hxΩ : x ∈ Ω := hB (mem_closedBall_self hδ.le)
  obtain ⟨hw, hwharm⟩ := harmonic_sub hΩ (hu k) (hharm k) hv hvharm
  have hM : ∀ y ∈ closedBall x δ, |u k y - v y| ≤ ε * δ / (2 * (n + 1)) := fun y hy ↦ by
    have := hk y (hxK' hy)
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  have hgrad := norm_gradient_le_sup hΩ hδ hB hw hwharm hM
  rw [gradient_sub (((hu k).contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by norm_num))
    ((hv.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by norm_num))] at hgrad
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  calc ‖gradient (u k) x - gradient v x‖ ≤ (n / δ) * (ε * δ / (2 * (n + 1))) := hgrad
    _ ≤ ((n + 1) / δ) * (ε * δ / (2 * (n + 1))) := by gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-! ### Harnack inequality on compact subsets -/

/-- **Harnack inequality on compact subsets** (Harnack chain argument): if `Ω` is a connected open
set, `x₀ ∈ Ω` and `K ⊆ Ω` is compact, there is a constant `C ≥ 0` such that every nonnegative
harmonic function `u` on `Ω` satisfies `u(x) ≤ C u(x₀)` for all `x ∈ K`. -/
theorem exists_forall_apply_le_mul_apply_of_isCompact {Ω : Set E} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → ℝ, ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, Δ u x = 0) →
      (∀ x ∈ Ω, 0 ≤ u x) → ∀ x ∈ K, u x ≤ C * u x₀ := by
  -- Harnack's inequality on a small ball around each point
  have hball : ∀ x ∈ Ω, ∃ ρ > 0, ∀ u : E → ℝ, ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, Δ u x = 0) →
      (∀ x ∈ Ω, 0 ≤ u x) → ∀ y ∈ ball x ρ, ∀ z ∈ ball x ρ, u y ≤ 2 ^ finrank ℝ E * u z := by
    intro x hx
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
    refine ⟨R / 8, by positivity, fun u hu hharm hu0 y hy z hz ↦ ?_⟩
    rw [mem_ball] at hy hz
    exact apply_le_two_pow_mul_apply_center hΩ (by positivity : 0 < R / 2)
      ((closedBall_subset_ball' (by linarith)).trans hRΩ) hu hharm hu0
      (mem_ball.2 (by linarith [dist_triangle_right y z x]))
  choose! ρ hρ hH using hball
  -- the relation "`u(x) ≤ C u(y)` with `C` independent of `u`" is transitive and holds locally
  have hP : ∀ x ∈ Ω, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → ℝ, ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, Δ u x = 0) →
      (∀ x ∈ Ω, 0 ≤ u x) → u x ≤ C * u x₀ := fun x hx ↦ by
    refine hconn.induction₂' (fun x y ↦ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → ℝ, ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, Δ u x = 0) → (∀ x ∈ Ω, 0 ≤ u x) → u x ≤ C * u y) (fun z hz ↦ ?_) ?_ hx hx₀
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (hρ z hz))] with y hy
      have hz' : z ∈ ball z (ρ z) := mem_ball_self (hρ z hz)
      exact ⟨⟨_, by positivity, fun u hu hharm hu0 ↦ hH z hz u hu hharm hu0 z hz' y hy⟩,
        ⟨_, by positivity, fun u hu hharm hu0 ↦ hH z hz u hu hharm hu0 y hy z hz'⟩⟩
    · rintro x y z - - - ⟨C, hC, h⟩ ⟨C', hC', h'⟩
      refine ⟨C * C', by positivity, fun u hu hharm hu0 ↦ (h u hu hharm hu0).trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h' u hu hharm hu0) hC
  choose! C hC hP using hP
  -- finite subcover of `K`
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun y ↦ ball y (ρ y))
    fun y hy ↦ ball_mem_nhds y (hρ y (hKΩ hy))
  have hC' : ∀ y ∈ t, 0 ≤ 2 ^ finrank ℝ E * C y := fun y hy ↦
    mul_nonneg (by positivity) (hC y (hKΩ (htK y hy)))
  refine ⟨∑ y ∈ t, 2 ^ finrank ℝ E * C y, Finset.sum_nonneg hC', fun u hu hharm hu0 x hx ↦ ?_⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  have hy := hKΩ (htK y hyt)
  calc u x ≤ 2 ^ finrank ℝ E * u y := hH y hy u hu hharm hu0 x hxy y (mem_ball_self (hρ y hy))
    _ ≤ 2 ^ finrank ℝ E * (C y * u x₀) := by gcongr; exact hP y hy u hu hharm hu0
    _ = 2 ^ finrank ℝ E * C y * u x₀ := by ring
    _ ≤ (∑ y ∈ t, 2 ^ finrank ℝ E * C y) * u x₀ :=
      mul_le_mul_of_nonneg_right (Finset.single_le_sum hC' hyt) (hu0 x₀ hx₀)

/-! ### Harnack's convergence theorem -/

/-- **Harnack's convergence theorem**: a monotone increasing sequence `uₖ` of harmonic functions
on a connected open set `Ω` whose values at one point `y ∈ Ω` are bounded is bounded at every
point, converges locally uniformly on `Ω` to `v(x) = sup_k uₖ(x)`, and `v` is (smooth and)
harmonic on `Ω`. -/
theorem tendstoLocallyUniformlyOn_iSup_and_harmonic_of_monotone {Ω : Set E} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω)
    {u : ℕ → E → ℝ} (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0)
    (hmono : ∀ k, ∀ x ∈ Ω, u k x ≤ u (k + 1) x) {y : E} (hy : y ∈ Ω)
    (hbdd : BddAbove (range fun k ↦ u k y)) :
    (∀ x ∈ Ω, BddAbove (range fun k ↦ u k x)) ∧
      TendstoLocallyUniformlyOn u (fun x ↦ ⨆ k, u k x) atTop Ω ∧
      ContDiffOn ℝ ∞ (fun x ↦ ⨆ k, u k x) Ω ∧ ∀ x ∈ Ω, Δ (fun x ↦ ⨆ k, u k x) x = 0 := by
  have hmono' : ∀ x ∈ Ω, Monotone fun k ↦ u k x := fun x hx ↦
    monotone_nat_of_le_succ fun k ↦ hmono k x hx
  have hlimy := tendsto_atTop_ciSup (hmono' y hy) hbdd
  -- Harnack's inequality for the nonnegative harmonic functions `u k − u n`, `n ≤ k`
  have hdiff : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ C : ℝ, 0 ≤ C ∧
      ∀ k n : ℕ, n ≤ k → ∀ x ∈ K, u k x - u n x ≤ C * ((⨆ k, u k y) - u n y) := by
    intro K hK hKΩ
    obtain ⟨C, hC, hHarnack⟩ := exists_forall_apply_le_mul_apply_of_isCompact hΩ hconn hy hK hKΩ
    refine ⟨C, hC, fun k n hnk x hx ↦ ?_⟩
    obtain ⟨hw, hwharm⟩ := harmonic_sub hΩ (hu k) (hharm k) (hu n) (hharm n)
    refine (hHarnack _ hw hwharm (fun z hz ↦ sub_nonneg.mpr (hmono' z hz hnk)) x hx).trans ?_
    gcongr
    exact le_ciSup hbdd k
  have hbddx : ∀ x ∈ Ω, BddAbove (range fun k ↦ u k x) := fun x hx ↦ by
    obtain ⟨C, -, hCx⟩ := hdiff {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    exact ⟨_, forall_mem_range.2 fun k ↦ sub_le_iff_le_add.1 (hCx k 0 (Nat.zero_le k) x rfl)⟩
  have hloc : TendstoLocallyUniformlyOn u (fun x ↦ ⨆ k, u k x) atTop Ω := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mpr fun K hKΩ hK ↦ ?_
    obtain ⟨C, -, hCK⟩ := hdiff K hK hKΩ
    have h0 : Tendsto (fun n ↦ C * ((⨆ k, u k y) - u n y)) atTop (𝓝 0) := by
      simpa using (hlimy.const_sub (⨆ k, u k y)).const_mul C
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [h0.eventually_lt_const hε] with n hn x hx
    have hx' := hbddx x (hKΩ hx)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_ciSup hx' n))]
    refine (le_of_tendsto ((tendsto_atTop_ciSup (hmono' x (hKΩ hx)) hx').sub_const (u n x))
      ?_).trans_lt hn
    filter_upwards [eventually_ge_atTop n] with k hk using hCK k n hk x hx
  exact ⟨hbddx, hloc, harmonic_of_tendstoLocallyUniformlyOn hΩ hu hharm hloc⟩

/-! ### Equicontinuity and compactness (Arzelà–Ascoli) -/

/-- **Local Lipschitz bound from the interior gradient estimate**: if `u` is harmonic on `Ω` and
`|u| ≤ M` on `closedBall x R ⊆ Ω`, then `‖u(z) − u(z')‖ ≤ (n/(R/2)) M ‖z − z'‖` for
`z, z' ∈ ball x (R/2)`. -/
theorem norm_sub_le_of_bounded {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hharm : ∀ x ∈ Ω, Δ u x = 0) {x : E} {R : ℝ} (hR : 0 < R) (hB : closedBall x R ⊆ Ω) {M : ℝ}
    (hM : ∀ y ∈ closedBall x R, |u y| ≤ M) {z z' : E} (hz : z ∈ ball x (R / 2))
    (hz' : z' ∈ ball x (R / 2)) :
    ‖u z - u z'‖ ≤ (finrank ℝ E / (R / 2) * M) * ‖z - z'‖ := by
  have hR2 : 0 < R / 2 := by positivity
  have hsub : ∀ w ∈ ball x (R / 2), closedBall w (R / 2) ⊆ closedBall x R := fun w hw ↦
    closedBall_subset_closedBall' (by linarith [mem_ball.mp hw])
  refine (convex_ball x (R / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := u)
    (fun w hw ↦ ?_) (fun w hw ↦ ?_) hz' hz
  · exact (hu.contDiffAt (hΩ.mem_nhds (hB (hsub w hw (mem_closedBall_self hR2.le))))
      ).differentiableAt (by norm_num)
  · rw [← norm_gradient_eq_norm_fderiv]
    exact norm_gradient_le_sup hΩ hR2 ((hsub w hw).trans hB) hu hharm fun y hy ↦
      hM y (hsub w hw hy)

/-- **Locally bounded harmonic families are locally equi-Lipschitz**: around each `x ∈ Ω` there
are `ρ > 0` and `L ≥ 0` with `|uₖ(z) − uₖ(x)| ≤ L dist(z, x)` for all `k` and `dist(z, x) < ρ`. -/
theorem exists_lipschitz_bound {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0)
    (hbdd : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ M : ℝ, ∀ k, ∀ x ∈ K, |u k x| ≤ M) {x : E}
    (hx : x ∈ Ω) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ k, ∀ z : E, dist z x < ρ → |u k z - u k x| ≤ L * dist z x := by
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hB : closedBall x (R / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hRΩ
  obtain ⟨M, hM⟩ := hbdd _ (isCompact_closedBall x (R / 2)) hB
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 x (mem_closedBall_self (by positivity)))
  refine ⟨R / 2 / 2, by positivity, finrank ℝ E / (R / 2 / 2) * M, by positivity,
    fun k z hz ↦ ?_⟩
  have h := norm_sub_le_of_bounded hΩ (hu k) (hharm k) (by positivity : 0 < R / 2) hB (hM k)
    (mem_ball.mpr hz) (mem_ball_self (by positivity))
  rwa [Real.norm_eq_abs, ← dist_eq_norm] at h

/-- **Compactness of locally bounded harmonic sequences** (Arzelà–Ascoli): if the harmonic
functions `uₖ` on the open set `Ω` are uniformly bounded on every compact subset of `Ω`, then some
subsequence `u_{φ(j)}` converges locally uniformly on `Ω` to a function `v` which is (smooth and)
harmonic on `Ω`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0)
    (hbdd : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ M : ℝ, ∀ k, ∀ x ∈ K, |u k x| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E → ℝ,
      TendstoLocallyUniformlyOn (fun j ↦ u (φ j)) v atTop Ω ∧
        ContDiffOn ℝ ∞ v Ω ∧ ∀ x ∈ Ω, Δ v x = 0 := by
  obtain ⟨φ, hφ, v, hloc, -⟩ :=
    ArzelaAscoliSeq.exists_subseq_tendstoLocallyUniformlyOn_of_locally_lipschitz hΩ
      (fun k ↦ (hu k).continuousOn)
      (fun x hx ↦ by
        obtain ⟨M, hM⟩ := hbdd {x} isCompact_singleton (singleton_subset_iff.mpr hx)
        exact ⟨M, fun k ↦ hM k x (mem_singleton x)⟩)
      (fun x hx ↦ exists_lipschitz_bound hΩ hu hharm hbdd hx)
  obtain ⟨hs, hv⟩ := harmonic_of_tendstoLocallyUniformlyOn hΩ (fun j ↦ hu (φ j))
    (fun j ↦ hharm (φ j)) hloc
  exact ⟨φ, hφ, v, hloc, hs, hv⟩

/-- **Compactness of uniformly bounded harmonic sequences** (compact exhaustion form): if
`|uₖ| ≤ M` on `Ω` for all `k`, there is one subsequence `u_{φ(j)}` converging uniformly on
**every** compact `V ⊆ Ω` to a function `v ∈ C^∞(Ω)` with `Δv = 0` in `Ω`. -/
theorem exists_subseq_tendstoUniformlyOn_of_bounded {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0) {M : ℝ}
    (hbdd : ∀ k, ∀ x ∈ Ω, |u k x| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E → ℝ,
      (∀ V : Set E, IsCompact V → V ⊆ Ω → TendstoUniformlyOn (fun j ↦ u (φ j)) v atTop V) ∧
        ContDiffOn ℝ ∞ v Ω ∧ ∀ x ∈ Ω, Δ v x = 0 := by
  obtain ⟨φ, hφ, v, hloc, hs, hv⟩ := exists_subseq_tendstoLocallyUniformlyOn hΩ hu hharm
    fun K _ hKΩ ↦ ⟨M, fun k x hx ↦ hbdd k x (hKΩ hx)⟩
  exact ⟨φ, hφ, v, fun V hV hVΩ ↦
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hloc V hVΩ hV, hs, hv⟩

/-! ### Stability of the Dirichlet problem -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Uniform Cauchy control passes from the boundary to the closure**: if the harmonic functions
`uₖ ∈ C²(Ω) ∩ C(Ω̄)` on the bounded open set `Ω` form a uniformly Cauchy sequence on
`∂Ω = closure Ω \ Ω`, they form a uniformly Cauchy sequence on `closure Ω`
(`‖u_j − u_k‖_{C(Ω̄)} ≤ ‖u_j − u_k‖_{C(∂Ω)}` by the maximum principle). -/
theorem uniformCauchySeqOn_closure_of_boundary [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : ℕ → E → ℝ} (h_cont : ∀ k, ContinuousOn (u k) (closure Ω))
    (h_smooth : ∀ k, ∀ x ∈ Ω, ContDiffAt ℝ 2 (u k) x) (h_harm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0)
    (h_bdry : UniformCauchySeqOn u atTop (closure Ω \ Ω)) :
    UniformCauchySeqOn u atTop (closure Ω) := by
  rw [Metric.uniformCauchySeqOn_iff] at h_bdry ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h_bdry (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj k hk x hx ↦ ?_⟩
  rcases Ω.eq_empty_or_nonempty with hΩe | hΩ_ne
  · exact absurd hx (by simp [hΩe])
  have h_harm' : ∀ y ∈ Ω, Δ (fun y ↦ u j y - u k y) y = 0 := fun y hy ↦ by
    rw [show (fun y ↦ u j y - u k y) = u j - u k from rfl,
      (h_smooth j y hy).laplacian_sub (h_smooth k y hy), h_harm j y hy, h_harm k y hy, sub_zero]
  have key : |u j x - u k x| ≤ ε / 2 := abs_le_boundary_of_laplacian_eq_zero
    (u := fun y ↦ u j y - u k y) hΩ_open hΩ_bdd hΩ_ne ((h_cont j).sub (h_cont k))
    (fun y hy ↦ (h_smooth j y hy).sub (h_smooth k y hy)) h_harm'
    (fun y hy ↦ by
      show |u j y - u k y| ≤ ε / 2
      rw [← Real.dist_eq]
      exact (hN j hj k hk y hy).le) hx
  rw [Real.dist_eq]
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- Harmonic functions on the bounded open set `Ω` whose boundary values `g_k` converge
uniformly on `∂Ω = frontier Ω` form a uniformly Cauchy sequence on `closure Ω`. -/
theorem uniformCauchySeqOn_closure_of_tendstoUniformlyOn_boundary [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {g : ℕ → E → ℝ} {gLim : E → ℝ}
    (hg : TendstoUniformlyOn g gLim atTop (frontier Ω)) {u : ℕ → E → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω))
    (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0) (hbc : ∀ k, ∀ x ∈ frontier Ω, u k x = g k x) :
    UniformCauchySeqOn u atTop (closure Ω) := by
  refine uniformCauchySeqOn_closure_of_boundary hΩ hΩ_bdd hu_cont
    (fun k x hx ↦ (hu k).contDiffAt (hΩ.mem_nhds hx)) hharm ?_
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hg.uniformCauchySeqOn ε hε
  refine ⟨N, fun j hj k hk x hx ↦ ?_⟩
  have hx' : x ∈ frontier Ω := hΩ.frontier_eq ▸ hx
  rw [hbc j x hx', hbc k x hx']
  exact hN j hj k hk x hx'

/-- **Stability of the Dirichlet problem** (`Ω` bounded open): if `uₖ ∈ C²(Ω) ∩ C(Ω̄)` solve
`Δuₖ = 0` in `Ω`, `uₖ = gₖ` on `∂Ω`, and `gₖ → g` uniformly on `∂Ω`, then `uₖ` converges
uniformly on `closure Ω` to a function `v ∈ C^∞(Ω) ∩ C(Ω̄)` with `Δv = 0` in `Ω` and `v = g` on
`∂Ω` (the maximum principle makes `(uₖ)` uniformly Cauchy on `closure Ω`). -/
theorem exists_limit_of_boundary_tendstoUniformlyOn [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {g : ℕ → E → ℝ} {gLim : E → ℝ}
    (hg : TendstoUniformlyOn g gLim atTop (frontier Ω)) {u : ℕ → E → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω))
    (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0) (hbc : ∀ k, ∀ x ∈ frontier Ω, u k x = g k x) :
    ∃ v : E → ℝ, TendstoUniformlyOn u v atTop (closure Ω) ∧ ContDiffOn ℝ ∞ v Ω ∧
      ContinuousOn v (closure Ω) ∧ (∀ x ∈ Ω, Δ v x = 0) ∧ ∀ x ∈ frontier Ω, v x = gLim x := by
  have hUC := uniformCauchySeqOn_closure_of_tendstoUniformlyOn_boundary hΩ hΩ_bdd hg hu hu_cont
    hharm hbc
  -- the pointwise limit
  set v : E → ℝ := fun x ↦ limUnder atTop fun k ↦ u k x
  have hpt : ∀ x ∈ closure Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x)) := fun x hx ↦
    (hUC.cauchySeq hx).tendsto_limUnder
  have hlim : TendstoUniformlyOn u v atTop (closure Ω) := hUC.tendstoUniformlyOn_of_tendsto hpt
  obtain ⟨hvC, hvlap⟩ := harmonic_of_tendstoUniformlyOn hΩ hu hharm (hlim.mono subset_closure)
  refine ⟨v, hlim, hvC, hlim.continuousOn (Eventually.of_forall hu_cont).frequently, hvlap,
    fun x hx ↦ tendsto_nhds_unique (hpt x (frontier_subset_closure hx)) ?_⟩
  exact (hg.tendsto_at hx).congr fun k ↦ (hbc k x hx).symm

end PDEResLib.Laplace
