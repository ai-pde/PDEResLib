import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Estimates
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MaximumPrinciple.Weak
import PDEResearchLib.Toolkit.FunctionalAnalysis.Compactness.ArzelaAscoliLocallyUniform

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
    ContDiffOn ℝ 2 (fun y => u y - v y) Ω ∧ ∀ x ∈ Ω, Δ (fun y => u y - v y) x = 0 := by
  refine ⟨hu.sub hv, fun x hx => ?_⟩
  rw [show (fun y => u y - v y) = u - v from rfl,
    (hu.contDiffAt (hΩ.mem_nhds hx)).laplacian_sub (hv.contDiffAt (hΩ.mem_nhds hx)),
    hharm x hx, hvharm x hx, sub_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Partial sums of harmonic functions are harmonic. -/
theorem harmonic_sum_range {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0) (N : ℕ) :
    ContDiffOn ℝ 2 (fun y => ∑ k ∈ Finset.range N, u k y) Ω ∧
      ∀ x ∈ Ω, Δ (fun y => ∑ k ∈ Finset.range N, u k y) x = 0 := by
  refine ⟨ContDiffOn.sum fun k _ => hu k, fun x hx => ?_⟩
  rw [show (fun y => ∑ k ∈ Finset.range N, u k y) = ∑ k ∈ Finset.range N, u k from
    funext fun y => (Finset.sum_apply y _ u).symm,
    laplacian_finset_sum _ _ fun k _ => (hu k).contDiffAt (hΩ.mem_nhds hx)]
  exact Finset.sum_eq_zero fun k _ => hharm k x hx

omit [MeasurableSpace E] [BorelSpace E] in
/-- `∇(u − v) = ∇u − ∇v` at a point of differentiability. -/
theorem gradient_sub {u v : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    gradient (fun y => u y - v y) x = gradient u x - gradient v x := by
  simp only [gradient, fderiv_fun_sub hu hv, map_sub]

/-! ### Uniform limits -/

/-- **Integrals pass to uniform limits**: if `uₖ → v` uniformly on `closedBall x r` (all functions
continuous there), then `∫_{B(x,r)} uₖ → ∫_{B(x,r)} v`. -/
theorem tendsto_setIntegral_of_tendstoUniformlyOn {u : ℕ → E → ℝ} {v : E → ℝ} {x : E} {r : ℝ}
    (hr : 0 < r) (hu : ∀ k, ContinuousOn (u k) (closedBall x r))
    (hv : ContinuousOn v (closedBall x r))
    (hlim : TendstoUniformlyOn u v atTop (closedBall x r)) :
    Tendsto (fun k => ∫ y in ball x r, u k y) atTop (𝓝 (∫ y in ball x r, v y)) := by
  set V := (volume : Measure E).real (ball x r)
  have hV : 0 < V := measureReal_ball_pos x hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hlim (ε / (2 * V)) (by positivity))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, ← integral_sub (integrableOn_ball_of_continuousOn (hu k))
    (integrableOn_ball_of_continuousOn hv)]
  have hb : ∀ y ∈ ball x r, ‖u k y - v y‖ ≤ ε / (2 * V) := fun y hy => by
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
  · have hv : v = fun _ => v 0 := funext fun x => by rw [Subsingleton.elim x 0]
    rw [hv, laplacian_const]
    exact ⟨contDiffOn_const, fun _ _ => rfl⟩
  have hcont : ContinuousOn v Ω :=
    hlim.continuousOn (Eventually.of_forall fun k => (hu k).continuousOn).frequently
  refine harmonic_of_ball_mean_value hΩ hcont fun x hx r hr hB => ?_
  have hunif : TendstoUniformlyOn u v atTop (closedBall x r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hlim _ hB (isCompact_closedBall x r)
  have h1 : Tendsto (fun k => u k x) atTop (𝓝 (v x)) :=
    hunif.tendsto_at (mem_closedBall_self hr.le)
  have h2 : Tendsto (fun k => u k x) atTop (𝓝 (⨍ y in ball x r, v y)) := by
    simp only [setAverage_eq, smul_eq_mul]
    refine ((tendsto_setIntegral_of_tendstoUniformlyOn hr (fun k => (hu k).continuousOn.mono hB)
      (hcont.mono hB) hunif).const_mul _).congr fun k => ?_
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
  exact ⟨hlim.continuousOn (Eventually.of_forall fun k => (hu k).continuousOn.mono hVΩ).frequently,
    harmonic_of_tendstoUniformlyOn isOpen_interior (fun k => (hu k).mono hint)
      (fun k x hx => hharm k x (hint hx)) (hlim.mono interior_subset)⟩

/-- **Locally uniform convergence of gradients**: if the harmonic functions `uₖ` converge locally
uniformly on `Ω` to the harmonic function `v`, then `∇uₖ → ∇v` uniformly on every compact
`K ⊆ Ω` (interior gradient estimate for `uₖ − v` on balls of a fixed radius `δ` around `K`). -/
theorem tendstoUniformlyOn_gradient {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → ℝ} {v : E → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0)
    (hv : ContDiffOn ℝ 2 v Ω) (hvharm : ∀ x ∈ Ω, Δ v x = 0)
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    TendstoUniformlyOn (fun k x => gradient (u k) x) (fun x => gradient v x) atTop K := by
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
  have hM : ∀ y ∈ closedBall x δ, |u k y - v y| ≤ ε * δ / (2 * (n + 1)) := fun y hy => by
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
  -- `P y C`: `u(y) ≤ C u(x₀)` for every nonnegative harmonic `u`
  set P : E → ℝ → Prop := fun y C => ∀ u : E → ℝ, ContDiffOn ℝ 2 u Ω →
    (∀ x ∈ Ω, Δ u x = 0) → (∀ x ∈ Ω, 0 ≤ u x) → u y ≤ C * u x₀ with hP_def
  -- `U`: points with a uniform Harnack constant on a neighbourhood
  set U : Set E := {y | ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ ball y ρ ⊆ Ω ∧
    ∀ z ∈ ball y ρ, P z C} with hU_def
  have hUopen : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro y ⟨ρ, hρ, C, hC, hρΩ, hP⟩
    refine ⟨ρ, hρ, fun z hz => ?_⟩
    have hd : dist z y < ρ := mem_ball.mp hz
    refine ⟨ρ - dist z y, by linarith, C, hC, ?_, fun w hw => hP w ?_⟩
    · exact (ball_subset_ball' (by linarith)).trans hρΩ
    · exact ball_subset_ball' (by linarith) hw
  have hx₀U : x₀ ∈ U := by
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    refine ⟨R / 4, by positivity, 2 ^ finrank ℝ E, by positivity,
      (ball_subset_ball (by linarith)).trans hRΩ, fun z hz u hu hharm hu0 => ?_⟩
    exact apply_le_two_pow_mul_apply_center hΩ (by positivity : 0 < R / 2)
      ((closedBall_subset_ball (by linarith)).trans hRΩ) hu hharm hu0
      (by rw [mem_ball] at hz ⊢; linarith)
  have hclos : closure U ∩ Ω ⊆ U := by
    rintro y ⟨hyU, hyΩ⟩
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ y hyΩ
    obtain ⟨z, hzU, hzy⟩ := Metric.mem_closure_iff.mp hyU (R / 8) (by positivity)
    obtain ⟨ρ, hρ, C, hC, hρΩ, hP⟩ := hzU
    refine ⟨R / 8, by positivity, 2 ^ finrank ℝ E * C, by positivity,
      (ball_subset_ball (by linarith)).trans hRΩ, fun w hw u hu hharm hu0 => ?_⟩
    have hzB : closedBall z (R / 2) ⊆ Ω := by
      refine (closedBall_subset_ball' ?_).trans hRΩ
      rw [dist_comm]
      linarith
    have hw' : w ∈ ball z (R / 2 / 2) := by
      rw [mem_ball] at hw ⊢
      calc dist w z ≤ dist w y + dist y z := dist_triangle _ _ _
        _ < R / 2 / 2 := by linarith
    have h1 : u w ≤ 2 ^ finrank ℝ E * u z :=
      apply_le_two_pow_mul_apply_center hΩ (by positivity : 0 < R / 2) hzB hu hharm hu0 hw'
    have h2 : u z ≤ C * u x₀ := hP z (mem_ball_self hρ) u hu hharm hu0
    calc u w ≤ 2 ^ finrank ℝ E * u z := h1
      _ ≤ 2 ^ finrank ℝ E * (C * u x₀) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ finrank ℝ E * C * u x₀ := by ring
  have hΩU : Ω ⊆ U := hconn.subset_of_closure_inter_subset hUopen ⟨x₀, hx₀, hx₀U⟩ hclos
  -- finite subcover of `K`
  choose! ρ hρ C hC hρΩ hP using fun y (hy : y ∈ K) => hΩU (hKΩ hy)
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun y => ball y (ρ y))
    fun y hy => ball_mem_nhds y (hρ y hy)
  refine ⟨∑ y ∈ t, C y, Finset.sum_nonneg fun y hy => hC y (htK y hy),
    fun u hu hharm hu0 x hx => ?_⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  calc u x ≤ C y * u x₀ := hP y (htK y hyt) x hxy u hu hharm hu0
    _ ≤ (∑ y ∈ t, C y) * u x₀ :=
      mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i hi => hC i (htK i hi)) hyt)
        (hu0 x₀ hx₀)

/-! ### Harnack's convergence theorem -/

/-- **Harnack's convergence theorem**: a monotone increasing sequence `uₖ` of harmonic functions
on a connected open set `Ω` whose values at one point `y ∈ Ω` are bounded is bounded at every
point, converges locally uniformly on `Ω` to `v(x) = sup_k uₖ(x)`, and `v` is (smooth and)
harmonic on `Ω`. -/
theorem tendstoLocallyUniformlyOn_iSup_and_harmonic_of_monotone {Ω : Set E} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω)
    {u : ℕ → E → ℝ} (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0)
    (hmono : ∀ k, ∀ x ∈ Ω, u k x ≤ u (k + 1) x) {y : E} (hy : y ∈ Ω)
    (hbdd : BddAbove (range fun k => u k y)) :
    (∀ x ∈ Ω, BddAbove (range fun k => u k x)) ∧
      TendstoLocallyUniformlyOn u (fun x => ⨆ k, u k x) atTop Ω ∧
      ContDiffOn ℝ ∞ (fun x => ⨆ k, u k x) Ω ∧ ∀ x ∈ Ω, Δ (fun x => ⨆ k, u k x) x = 0 := by
  have hmono' : ∀ x ∈ Ω, Monotone fun k => u k x := fun x hx =>
    monotone_nat_of_le_succ fun k => hmono k x hx
  -- differences `u k − u n`, `n ≤ k`, are nonnegative harmonic functions: Harnack on compacts
  have hdiff : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ C : ℝ, 0 ≤ C ∧
      ∀ k n : ℕ, n ≤ k → ∀ x ∈ K, u k x - u n x ≤ C * (u k y - u n y) := by
    intro K hK hKΩ
    obtain ⟨C, hC, hHarnack⟩ := exists_forall_apply_le_mul_apply_of_isCompact hΩ hconn hy hK hKΩ
    refine ⟨C, hC, fun k n hnk x hx => ?_⟩
    obtain ⟨hw, hwharm⟩ := harmonic_sub hΩ (hu k) (hharm k) (hu n) (hharm n)
    exact hHarnack (fun z => u k z - u n z) hw hwharm
      (fun z hz => sub_nonneg.mpr (hmono' z hz hnk)) x hx
  obtain ⟨M, hM⟩ := hbdd
  have hMy : ∀ k, u k y ≤ M := fun k => hM (mem_range_self k)
  -- pointwise bounds
  have hbddx : ∀ x ∈ Ω, BddAbove (range fun k => u k x) := by
    intro x hx
    obtain ⟨C, hC, hCx⟩ := hdiff {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    refine ⟨u 0 x + C * (M - u 0 y), ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 := hCx k 0 (Nat.zero_le k) x (mem_singleton x)
    have h2 : C * (u k y - u 0 y) ≤ C * (M - u 0 y) :=
      mul_le_mul_of_nonneg_left (by linarith [hMy k]) hC
    show u k x ≤ u 0 x + C * (M - u 0 y)
    linarith
  -- pointwise convergence to the supremum
  have hptw : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (⨆ k, u k x)) := fun x hx =>
    tendsto_atTop_ciSup (hmono' x hx) (hbddx x hx)
  have hcauchy_y : CauchySeq fun k => u k y := (hptw y hy).cauchySeq
  -- uniform convergence on compact subsets (uniform Cauchy criterion)
  have hunif : ∀ K : Set E, K ⊆ Ω → IsCompact K →
      TendstoUniformlyOn u (fun x => ⨆ k, u k x) atTop K := by
    intro K hKΩ hK
    obtain ⟨C, hC, hCK⟩ := hdiff K hK hKΩ
    refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ fun x hx => hptw x (hKΩ hx)
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_y _ (by positivity : 0 < ε / (C + 1))
    have key : ∀ k n : ℕ, N ≤ k → N ≤ n → n ≤ k → ∀ x ∈ K, dist (u k x) (u n x) < ε := by
      intro k n hk hn hnk x hx
      have h0 : 0 ≤ u k x - u n x := sub_nonneg.mpr (hmono' x (hKΩ hx) hnk)
      have h2 : u k y - u n y ≤ dist (u k y) (u n y) := by
        rw [Real.dist_eq]
        exact le_abs_self _
      have h4 : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      rw [Real.dist_eq, abs_of_nonneg h0]
      calc u k x - u n x ≤ C * (u k y - u n y) := hCK k n hnk x hx
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (h2.trans (hN k hk n hn).le) hC
        _ = ε * (C / (C + 1)) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left h4 hε
        _ = ε := mul_one ε
    refine ⟨N, fun k hk n hn x hx => ?_⟩
    rcases le_total n k with hnk | hkn
    · exact key k n hk hn hnk x hx
    · rw [dist_comm]
      exact key n k hn hk hkn x hx
  have hloc : TendstoLocallyUniformlyOn u (fun x => ⨆ k, u k x) atTop Ω :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mpr hunif
  obtain ⟨hsmooth, hvharm⟩ := harmonic_of_tendstoLocallyUniformlyOn hΩ hu hharm hloc
  exact ⟨hbddx, hloc, hsmooth, hvharm⟩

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
  have hsub : ∀ w ∈ ball x (R / 2), closedBall w (R / 2) ⊆ closedBall x R := fun w hw =>
    closedBall_subset_closedBall' (by linarith [mem_ball.mp hw])
  refine (convex_ball x (R / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := u)
    (fun w hw => ?_) (fun w hw => ?_) hz' hz
  · exact (hu.contDiffAt (hΩ.mem_nhds (hB (hsub w hw (mem_closedBall_self hR2.le))))
      ).differentiableAt (by norm_num)
  · rw [← norm_gradient_eq_norm_fderiv]
    exact norm_gradient_le_sup hΩ hR2 ((hsub w hw).trans hB) hu hharm fun y hy =>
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
    fun k z hz => ?_⟩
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
      TendstoLocallyUniformlyOn (fun j => u (φ j)) v atTop Ω ∧
        ContDiffOn ℝ ∞ v Ω ∧ ∀ x ∈ Ω, Δ v x = 0 := by
  obtain ⟨φ, hφ, v, hloc, -⟩ :=
    ArzelaAscoliSeq.exists_subseq_tendstoLocallyUniformlyOn_of_locally_lipschitz hΩ
      (fun k => (hu k).continuousOn)
      (fun x hx => by
        obtain ⟨M, hM⟩ := hbdd {x} isCompact_singleton (singleton_subset_iff.mpr hx)
        exact ⟨M, fun k => hM k x (mem_singleton x)⟩)
      (fun x hx => exists_lipschitz_bound hΩ hu hharm hbdd hx)
  obtain ⟨hs, hv⟩ := harmonic_of_tendstoLocallyUniformlyOn hΩ (fun j => hu (φ j))
    (fun j => hharm (φ j)) hloc
  exact ⟨φ, hφ, v, hloc, hs, hv⟩

/-- **Compactness of uniformly bounded harmonic sequences** (compact exhaustion form): if
`|uₖ| ≤ M` on `Ω` for all `k`, there is one subsequence `u_{φ(j)}` converging uniformly on
**every** compact `V ⊆ Ω` to a function `v ∈ C^∞(Ω)` with `Δv = 0` in `Ω`. -/
theorem exists_subseq_tendstoUniformlyOn_of_bounded {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hharm : ∀ k, ∀ x ∈ Ω, Δ (u k) x = 0) {M : ℝ}
    (hbdd : ∀ k, ∀ x ∈ Ω, |u k x| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E → ℝ,
      (∀ V : Set E, IsCompact V → V ⊆ Ω → TendstoUniformlyOn (fun j => u (φ j)) v atTop V) ∧
        ContDiffOn ℝ ∞ v Ω ∧ ∀ x ∈ Ω, Δ v x = 0 := by
  obtain ⟨φ, hφ, v, hloc, hs, hv⟩ := exists_subseq_tendstoLocallyUniformlyOn hΩ hu hharm
    fun K _ hKΩ => ⟨M, fun k x hx => hbdd k x (hKΩ hx)⟩
  exact ⟨φ, hφ, v, fun V hV hVΩ =>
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
  refine ⟨N, fun j hj k hk x hx => ?_⟩
  rcases Ω.eq_empty_or_nonempty with hΩe | hΩ_ne
  · exact absurd hx (by simp [hΩe])
  have h_harm' : ∀ y ∈ Ω, Δ (fun y => u j y - u k y) y = 0 := fun y hy => by
    rw [show (fun y => u j y - u k y) = u j - u k from rfl,
      (h_smooth j y hy).laplacian_sub (h_smooth k y hy), h_harm j y hy, h_harm k y hy, sub_zero]
  have key : |u j x - u k x| ≤ ε / 2 := abs_le_boundary_of_laplacian_eq_zero
    (u := fun y => u j y - u k y) hΩ_open hΩ_bdd hΩ_ne ((h_cont j).sub (h_cont k))
    (fun y hy => (h_smooth j y hy).sub (h_smooth k y hy)) h_harm'
    (fun y hy => by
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
    (fun k x hx => (hu k).contDiffAt (hΩ.mem_nhds hx)) hharm ?_
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hg.uniformCauchySeqOn ε hε
  refine ⟨N, fun j hj k hk x hx => ?_⟩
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
  set v : E → ℝ := fun x => limUnder atTop fun k => u k x
  have hpt : ∀ x ∈ closure Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)) := fun x hx =>
    (hUC.cauchySeq hx).tendsto_limUnder
  have hlim : TendstoUniformlyOn u v atTop (closure Ω) := hUC.tendstoUniformlyOn_of_tendsto hpt
  obtain ⟨hvC, hvlap⟩ := harmonic_of_tendstoUniformlyOn hΩ hu hharm (hlim.mono subset_closure)
  refine ⟨v, hlim, hvC, hlim.continuousOn (Eventually.of_forall hu_cont).frequently, hvlap,
    fun x hx => tendsto_nhds_unique (hpt x (frontier_subset_closure hx)) ?_⟩
  exact (hg.tendsto_at hx).congr fun k => (hbc k x hx).symm

end PDEResLib.Laplace
