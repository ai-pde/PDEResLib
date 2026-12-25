import PDE.Basics.Laplace.MeanValueSmoothnessND
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Sequences of harmonic functions in every dimension

On the divergence-theorem model space `EN m = WithLp 2 (EM m × ℝ)` of `ℝ^{m+1}` (`0 < m`), with
`laplacian = div ∘ gradient` the Laplacian of `GeneralizedDivergenceStandalone`, this module collects
the classical convergence theorems for sequences of harmonic functions, all consequences of the
mean value property (`MeanValueND.mean_value_ball`), its converse for continuous functions
(`MeanValueSmoothND.harmonic_of_ball_mean_value`), the interior gradient estimate
(`HarmonicND.norm_gradient_le_sup`) and the Harnack inequality on half balls
(`HarmonicND.harnack_half_ball_of_harmonic`).

Throughout, "`u` is harmonic on the open set `Ω`" means `ContDiffOn ℝ 2 u Ω` together with
`∀ x ∈ Ω, laplacian u x = 0`.

Main results (`Ω` open, `u : ℕ → EN m → ℝ` harmonic on `Ω`):

* `HarmonicSeqND.laplacian_sub`, `HarmonicSeqND.laplacian_add`,
  `HarmonicSeqND.laplacian_sum_range` — linearity of the Laplacian;
* `HarmonicSeqND.tendsto_setIntegral_of_tendstoUniformlyOn` — integrals over a ball pass to
  uniform limits;
* `HarmonicSeqND.harmonic_of_tendstoLocallyUniformlyOn` — **locally uniform limits of harmonic
  functions are (smooth and) harmonic** (the mean value property passes to the limit);
* `HarmonicSeqND.tendstoUniformlyOn_gradient` — if `uₙ → v` locally uniformly on `Ω` with all
  functions harmonic, then `∇uₙ → ∇v` uniformly on every compact subset of `Ω` (interior
  gradient estimate applied to `uₙ − v`);
* `HarmonicSeqND.harnack_compact` — **Harnack inequality on compact subsets** of a connected
  open set: `sup_K u ≤ C_K u(x₀)` for every nonnegative harmonic `u` (Harnack chain argument);
* `HarmonicSeqND.harnack_convergence` — **Harnack's convergence theorem**: a monotone increasing
  sequence of harmonic functions on a connected open set which is bounded at one point converges
  locally uniformly to a harmonic function;
* `HarmonicSeqND.exists_lipschitz_bound` — locally bounded harmonic families are locally
  equi-Lipschitz;
* `HarmonicSeqND.exists_subseq_tendstoLocallyUniformlyOn` — **compactness of locally bounded
  harmonic sequences** (Arzelà–Ascoli): a locally uniformly bounded sequence of harmonic
  functions has a subsequence converging locally uniformly on `Ω` to a harmonic function.
-/

namespace GeneralizedDivergenceStandalone

namespace HarmonicSeqND

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

variable {m : ℕ}

/-! ### Linearity of the Laplacian -/

/-- `Δ(u − v) = Δu − Δv` for `u, v` `C²` at `x`. -/
theorem laplacian_sub {u v : EN m → ℝ} {x : EN m} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) :
    laplacian (fun y => u y - v y) x = laplacian u x - laplacian v x := by
  rw [Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib,
    Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib,
    Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib]
  exact hu.laplacian_sub hv

/-- `Δ(u + v) = Δu + Δv` for `u, v` `C²` at `x`. -/
theorem laplacian_add {u v : EN m → ℝ} {x : EN m} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) :
    laplacian (fun y => u y + v y) x = laplacian u x + laplacian v x := by
  rw [Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib,
    Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib,
    Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib]
  exact hu.laplacian_add hv

/-- Linearity of the Laplacian over partial sums `∑_{n < N} uₙ`. -/
theorem laplacian_sum_range {u : ℕ → EN m → ℝ} {x : EN m} (hu : ∀ n, ContDiffAt ℝ 2 (u n) x)
    (N : ℕ) :
    laplacian (fun y => ∑ n ∈ Finset.range N, u n y) x = ∑ n ∈ Finset.range N, laplacian (u n) x := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib]
    simp
  | succ N ih =>
    have hsum : ContDiffAt ℝ 2 (fun y => ∑ n ∈ Finset.range N, u n y) x :=
      ContDiffAt.sum fun n _ => hu n
    simp only [Finset.sum_range_succ]
    rw [← ih, ← laplacian_add hsum (hu N)]

/-- The difference of two harmonic functions is harmonic. -/
theorem harmonic_sub {Ω : Set (EN m)} (hΩ : IsOpen Ω) {u v : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hharm : ∀ x ∈ Ω, laplacian u x = 0)
    (hv : ContDiffOn ℝ 2 v Ω) (hvharm : ∀ x ∈ Ω, laplacian v x = 0) :
    ContDiffOn ℝ 2 (fun y => u y - v y) Ω ∧
      ∀ x ∈ Ω, laplacian (fun y => u y - v y) x = 0 := by
  refine ⟨hu.sub hv, fun x hx => ?_⟩
  rw [laplacian_sub (hu.contDiffAt (hΩ.mem_nhds hx)) (hv.contDiffAt (hΩ.mem_nhds hx)),
    hharm x hx, hvharm x hx, sub_zero]

/-- Partial sums of harmonic functions are harmonic. -/
theorem harmonic_sum_range {Ω : Set (EN m)} (hΩ : IsOpen Ω) {u : ℕ → EN m → ℝ}
    (hu : ∀ n, ContDiffOn ℝ 2 (u n) Ω) (hharm : ∀ n, ∀ x ∈ Ω, laplacian (u n) x = 0) (N : ℕ) :
    ContDiffOn ℝ 2 (fun y => ∑ n ∈ Finset.range N, u n y) Ω ∧
      ∀ x ∈ Ω, laplacian (fun y => ∑ n ∈ Finset.range N, u n y) x = 0 := by
  refine ⟨ContDiffOn.sum fun n _ => hu n, fun x hx => ?_⟩
  rw [laplacian_sum_range (fun n => (hu n).contDiffAt (hΩ.mem_nhds hx))]
  exact Finset.sum_eq_zero fun n _ => hharm n x hx

/-- `∇(u − v) = ∇u − ∇v` at a point of differentiability. -/
theorem gradient_sub {u v : EN m → ℝ} {x : EN m} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    gradient (fun y => u y - v y) x = gradient u x - gradient v x := by
  have h : fderiv ℝ (fun y => u y - v y) x = fderiv ℝ u x - fderiv ℝ v x := fderiv_fun_sub hu hv
  simp only [gradient, h, map_sub]

/-! ### Uniform limits -/

/-- **Integrals pass to uniform limits**: if `uₙ → v` uniformly on `closedBall x r` (all functions
continuous there), then `∫_{B(x,r)} uₙ → ∫_{B(x,r)} v`. -/
theorem tendsto_setIntegral_of_tendstoUniformlyOn {u : ℕ → EN m → ℝ} {v : EN m → ℝ} {x : EN m}
    {r : ℝ} (hr : 0 < r) (hu : ∀ n, ContinuousOn (u n) (Metric.closedBall x r))
    (hv : ContinuousOn v (Metric.closedBall x r))
    (hlim : TendstoUniformlyOn u v atTop (Metric.closedBall x r)) :
    Tendsto (fun n => ∫ y in Metric.ball x r, u n y) atTop
      (𝓝 (∫ y in Metric.ball x r, v y)) := by
  set V := (volume (Metric.ball x r)).toReal with hV_def
  have hV : 0 < V := HarmonicND.volume_ball_pos x hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / (2 * V) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hlim _ hε')
  refine ⟨N, fun n hn => ?_⟩
  have hint_u : IntegrableOn (u n) (Metric.ball x r) volume :=
    HarmonicND.integrableOn_ball_of_continuousOn (hu n)
  have hint_v : IntegrableOn v (Metric.ball x r) volume :=
    HarmonicND.integrableOn_ball_of_continuousOn hv
  rw [Real.dist_eq, ← integral_sub hint_u hint_v]
  have hb : ∀ y ∈ Metric.ball x r, ‖u n y - v y‖ ≤ ε / (2 * V) := by
    intro y hy
    rw [Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
    exact (hN n hn y (Metric.ball_subset_closedBall hy)).le
  have h1 := norm_setIntegral_le_of_norm_le_const (measure_ball_lt_top (μ := volume)) hb
  rw [Real.norm_eq_abs, measureReal_def] at h1
  calc |∫ y in Metric.ball x r, (u n y - v y)| ≤ ε / (2 * V) * V := h1
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **Locally uniform limits of harmonic functions are harmonic** (and smooth): the ball mean
value property passes to the limit and the limit is continuous. -/
theorem harmonic_of_tendstoLocallyUniformlyOn (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    {u : ℕ → EN m → ℝ} {v : EN m → ℝ} (hu : ∀ n, ContDiffOn ℝ 2 (u n) Ω)
    (hharm : ∀ n, ∀ x ∈ Ω, laplacian (u n) x = 0)
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω) :
    ContDiffOn ℝ ∞ v Ω ∧ ∀ x ∈ Ω, laplacian v x = 0 := by
  have hcont : ContinuousOn v Ω :=
    hlim.continuousOn (Eventually.of_forall fun n => (hu n).continuousOn).frequently
  refine MeanValueSmoothND.harmonic_of_ball_mean_value hm hΩ hcont fun x hx r hr hB => ?_
  have hunif : TendstoUniformlyOn u v atTop (Metric.closedBall x r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hlim _ hB (isCompact_closedBall x r)
  have h1 : Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
    hunif.tendsto_at (Metric.mem_closedBall_self hr.le)
  have h2 : Tendsto (fun n => u n x) atTop
      (𝓝 ((1 / (volume (Metric.ball x r)).toReal) * ∫ y in Metric.ball x r, v y)) := by
    have h3 := (tendsto_setIntegral_of_tendstoUniformlyOn hr
      (fun n => (hu n).continuousOn.mono hB) (hcont.mono hB) hunif).const_mul
      (1 / (volume (Metric.ball x r)).toReal)
    refine h3.congr fun n => ?_
    exact (MeanValueND.mean_value_ball hm hΩ hB (hu n) (hharm n) hr le_rfl).symm
  exact tendsto_nhds_unique h1 h2

/-- **Uniform limits of harmonic functions are harmonic.** -/
theorem harmonic_of_tendstoUniformlyOn (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    {u : ℕ → EN m → ℝ} {v : EN m → ℝ} (hu : ∀ n, ContDiffOn ℝ 2 (u n) Ω)
    (hharm : ∀ n, ∀ x ∈ Ω, laplacian (u n) x = 0) (hlim : TendstoUniformlyOn u v atTop Ω) :
    ContDiffOn ℝ ∞ v Ω ∧ ∀ x ∈ Ω, laplacian v x = 0 :=
  harmonic_of_tendstoLocallyUniformlyOn hm hΩ hu hharm hlim.tendstoLocallyUniformlyOn

/-- **Locally uniform convergence of gradients**: if the harmonic functions `uₙ` converge locally
uniformly on `Ω` to the harmonic function `v`, then `∇uₙ → ∇v` uniformly on every compact
`K ⊆ Ω` (interior gradient estimate for `uₙ − v` on balls of a fixed radius `δ` around `K`). -/
theorem tendstoUniformlyOn_gradient (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    {u : ℕ → EN m → ℝ} {v : EN m → ℝ} (hu : ∀ n, ContDiffOn ℝ 2 (u n) Ω)
    (hharm : ∀ n, ∀ x ∈ Ω, laplacian (u n) x = 0) (hv : ContDiffOn ℝ 2 v Ω)
    (hvharm : ∀ x ∈ Ω, laplacian v x = 0) (hlim : TendstoLocallyUniformlyOn u v atTop Ω)
    {K : Set (EN m)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    TendstoUniformlyOn (fun n x => gradient (u n) x) (fun x => gradient v x) atTop K := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hK' : IsCompact (Metric.cthickening δ K) := hK.cthickening
  have hunif : TendstoUniformlyOn u v atTop (Metric.cthickening δ K) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hlim _ hδΩ hK'
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hε' : 0 < ε * δ / (2 * ((m : ℝ) + 1)) := by positivity
  filter_upwards [hunif _ hε'] with n hn
  intro x hx
  have hxK' : Metric.closedBall x δ ⊆ Metric.cthickening δ K :=
    Metric.closedBall_subset_cthickening hx δ
  have hB : Metric.closedBall x δ ⊆ Ω := hxK'.trans hδΩ
  have hxΩ : x ∈ Ω := hB (Metric.mem_closedBall_self hδ.le)
  obtain ⟨hw, hwharm⟩ := harmonic_sub hΩ (hu n) (hharm n) hv hvharm
  have hM : ∀ y ∈ Metric.closedBall x δ, |u n y - v y| ≤ ε * δ / (2 * ((m : ℝ) + 1)) := by
    intro y hy
    have := hn y (hxK' hy)
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  have hgrad := HarmonicND.norm_gradient_le_sup hm hΩ hδ hB hw hwharm hM
  rw [gradient_sub (((hu n).contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by norm_num))
    ((hv.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by norm_num))] at hgrad
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  calc ‖gradient (u n) x - gradient v x‖
      ≤ (((m : ℝ) + 1) / δ) * (ε * δ / (2 * ((m : ℝ) + 1))) := hgrad
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-! ### Harnack inequality on compact subsets -/

/-- **Harnack inequality on compact subsets** (Harnack chain argument): if `Ω` is a connected open
set, `x₀ ∈ Ω` and `K ⊆ Ω` is compact, there is a constant `C ≥ 0` such that every nonnegative
harmonic function `u` on `Ω` satisfies `u(x) ≤ C u(x₀)` for all `x ∈ K`. -/
theorem harnack_compact (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {x₀ : EN m} (hx₀ : x₀ ∈ Ω) {K : Set (EN m)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EN m → ℝ, ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, laplacian u x = 0) →
      (∀ x ∈ Ω, 0 ≤ u x) → ∀ x ∈ K, u x ≤ C * u x₀ := by
  -- `P y C`: `u(y) ≤ C u(x₀)` for every nonnegative harmonic `u`
  set P : EN m → ℝ → Prop := fun y C => ∀ u : EN m → ℝ, ContDiffOn ℝ 2 u Ω →
    (∀ x ∈ Ω, laplacian u x = 0) → (∀ x ∈ Ω, 0 ≤ u x) → u y ≤ C * u x₀ with hP_def
  -- `U`: points with a uniform Harnack constant on a neighbourhood
  set U : Set (EN m) := {y | ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ Metric.ball y ρ ⊆ Ω ∧
    ∀ z ∈ Metric.ball y ρ, P z C} with hU_def
  have hUopen : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro y ⟨ρ, hρ, C, hC, hρΩ, hP⟩
    refine ⟨ρ, hρ, fun z hz => ?_⟩
    have hd : dist z y < ρ := Metric.mem_ball.mp hz
    refine ⟨ρ - dist z y, by linarith, C, hC, ?_, fun w hw => hP w ?_⟩
    · exact (Metric.ball_subset_ball' (by linarith)).trans hρΩ
    · exact Metric.ball_subset_ball' (by linarith) hw
  have hx₀U : x₀ ∈ U := by
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    refine ⟨R / 4, by positivity, 2 ^ (m + 1), by positivity,
      (Metric.ball_subset_ball (by linarith)).trans hRΩ, fun z hz u hu hharm hu0 => ?_⟩
    have hz' : z ∈ Metric.ball x₀ (R / 2 / 2) := by
      rw [Metric.mem_ball] at hz ⊢
      linarith
    exact HarmonicND.harnack_half_ball_of_harmonic hm hΩ (by positivity : 0 < R / 2)
      ((Metric.closedBall_subset_ball (by linarith)).trans hRΩ) hu hharm hu0 hz'
  have hclos : closure U ∩ Ω ⊆ U := by
    rintro y ⟨hyU, hyΩ⟩
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ y hyΩ
    obtain ⟨z, hzU, hzy⟩ := Metric.mem_closure_iff.mp hyU (R / 8) (by positivity)
    obtain ⟨ρ, hρ, C, hC, hρΩ, hP⟩ := hzU
    refine ⟨R / 8, by positivity, 2 ^ (m + 1) * C, by positivity,
      (Metric.ball_subset_ball (by linarith)).trans hRΩ, fun w hw u hu hharm hu0 => ?_⟩
    have hzB : Metric.closedBall z (R / 2) ⊆ Ω := by
      refine (Metric.closedBall_subset_ball' ?_).trans hRΩ
      rw [dist_comm]
      linarith
    have hw' : w ∈ Metric.ball z (R / 2 / 2) := by
      rw [Metric.mem_ball] at hw ⊢
      calc dist w z ≤ dist w y + dist y z := dist_triangle _ _ _
        _ < R / 2 / 2 := by linarith
    have h1 : u w ≤ 2 ^ (m + 1) * u z :=
      HarmonicND.harnack_half_ball_of_harmonic hm hΩ (by positivity : 0 < R / 2) hzB hu hharm hu0 hw'
    have h2 : u z ≤ C * u x₀ := hP z (Metric.mem_ball_self hρ) u hu hharm hu0
    calc u w ≤ 2 ^ (m + 1) * u z := h1
      _ ≤ 2 ^ (m + 1) * (C * u x₀) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ (m + 1) * C * u x₀ := by ring
  have hΩU : Ω ⊆ U := hconn.subset_of_closure_inter_subset hUopen ⟨x₀, hx₀, hx₀U⟩ hclos
  -- finite subcover of `K`
  choose! ρ hρ C hC hρΩ hP using fun y (hy : y ∈ K) => hΩU (hKΩ hy)
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun y => Metric.ball y (ρ y))
    fun y hy => Metric.ball_mem_nhds y (hρ y hy)
  refine ⟨∑ y ∈ t, C y, Finset.sum_nonneg fun y hy => hC y (htK y hy), fun u hu hharm hu0 x hx => ?_⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  have h1 : u x ≤ C y * u x₀ := hP y (htK y hyt) x hxy u hu hharm hu0
  have h2 : C y ≤ ∑ y ∈ t, C y := Finset.single_le_sum (fun i hi => hC i (htK i hi)) hyt
  calc u x ≤ C y * u x₀ := h1
    _ ≤ (∑ y ∈ t, C y) * u x₀ := mul_le_mul_of_nonneg_right h2 (hu0 x₀ hx₀)

/-! ### Harnack's convergence theorem -/

/-- **Harnack's convergence theorem**: a monotone increasing sequence `uₙ` of harmonic functions
on a connected open set `Ω` whose values at one point `y ∈ Ω` are bounded is bounded at every
point, converges locally uniformly on `Ω` to `v(x) = sup_n uₙ(x)`, and `v` is (smooth and)
harmonic on `Ω`. -/
theorem harnack_convergence (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {u : ℕ → EN m → ℝ} (hu : ∀ n, ContDiffOn ℝ 2 (u n) Ω)
    (hharm : ∀ n, ∀ x ∈ Ω, laplacian (u n) x = 0) (hmono : ∀ n, ∀ x ∈ Ω, u n x ≤ u (n + 1) x)
    {y : EN m} (hy : y ∈ Ω) (hbdd : BddAbove (range fun n => u n y)) :
    (∀ x ∈ Ω, BddAbove (range fun n => u n x)) ∧
      TendstoLocallyUniformlyOn u (fun x => ⨆ n, u n x) atTop Ω ∧
      ContDiffOn ℝ ∞ (fun x => ⨆ n, u n x) Ω ∧ ∀ x ∈ Ω, laplacian (fun x => ⨆ n, u n x) x = 0 := by
  have hmono' : ∀ x ∈ Ω, Monotone fun n => u n x := fun x hx =>
    monotone_nat_of_le_succ fun n => hmono n x hx
  -- differences `u k − u n`, `n ≤ k`, are nonnegative harmonic functions: Harnack on compacts
  have hdiff : ∀ K : Set (EN m), IsCompact K → K ⊆ Ω → ∃ C : ℝ, 0 ≤ C ∧
      ∀ k n : ℕ, n ≤ k → ∀ x ∈ K, u k x - u n x ≤ C * (u k y - u n y) := by
    intro K hK hKΩ
    obtain ⟨C, hC, hHarnack⟩ := harnack_compact hm hΩ hconn hy hK hKΩ
    refine ⟨C, hC, fun k n hnk x hx => ?_⟩
    obtain ⟨hw, hwharm⟩ := harmonic_sub hΩ (hu k) (hharm k) (hu n) (hharm n)
    exact hHarnack (fun z => u k z - u n z) hw hwharm
      (fun z hz => sub_nonneg.mpr (hmono' z hz hnk)) x hx
  obtain ⟨M, hM⟩ := hbdd
  have hMy : ∀ k, u k y ≤ M := fun k => hM (mem_range_self k)
  -- pointwise bounds
  have hbddx : ∀ x ∈ Ω, BddAbove (range fun n => u n x) := by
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
  have hptw : ∀ x ∈ Ω, Tendsto (fun n => u n x) atTop (𝓝 (⨆ n, u n x)) := fun x hx =>
    tendsto_atTop_ciSup (hmono' x hx) (hbddx x hx)
  have hcauchy_y : CauchySeq fun n => u n y := (hptw y hy).cauchySeq
  -- uniform convergence on compact subsets (uniform Cauchy criterion)
  have hunif : ∀ K : Set (EN m), K ⊆ Ω → IsCompact K →
      TendstoUniformlyOn u (fun x => ⨆ n, u n x) atTop K := by
    intro K hKΩ hK
    obtain ⟨C, hC, hCK⟩ := hdiff K hK hKΩ
    refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ fun x hx => hptw x (hKΩ hx)
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hε' : 0 < ε / (C + 1) := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_y _ hε'
    have key : ∀ k n : ℕ, N ≤ k → N ≤ n → n ≤ k → ∀ x ∈ K, dist (u k x) (u n x) < ε := by
      intro k n hk hn hnk x hx
      have h1 := hCK k n hnk x hx
      have h0 : 0 ≤ u k x - u n x := sub_nonneg.mpr (hmono' x (hKΩ hx) hnk)
      have h2 : u k y - u n y ≤ dist (u k y) (u n y) := by
        rw [Real.dist_eq]
        exact le_abs_self _
      have h3 : dist (u k y) (u n y) < ε / (C + 1) := hN k hk n hn
      have h4 : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      rw [Real.dist_eq, abs_of_nonneg h0]
      calc u k x - u n x ≤ C * (u k y - u n y) := h1
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (h2.trans h3.le) hC
        _ = ε * (C / (C + 1)) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left h4 hε
        _ = ε := mul_one ε
    refine ⟨N, fun k hk n hn x hx => ?_⟩
    rcases le_total n k with hnk | hkn
    · exact key k n hk hn hnk x hx
    · rw [dist_comm]
      exact key n k hn hk hkn x hx
  have hloc : TendstoLocallyUniformlyOn u (fun x => ⨆ n, u n x) atTop Ω :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mpr hunif
  obtain ⟨hsmooth, hvharm⟩ := harmonic_of_tendstoLocallyUniformlyOn hm hΩ hu hharm hloc
  exact ⟨hbddx, hloc, hsmooth, hvharm⟩

/-! ### Equicontinuity and compactness (Arzelà–Ascoli) -/

/-- **Local Lipschitz bound from the interior gradient estimate**: if `u` is harmonic on `Ω` and
`|u| ≤ M` on `closedBall x R ⊆ Ω`, then `‖u(z) − u(z')‖ ≤ ((m+1)/(R/2)) M ‖z − z'‖` for
`z, z' ∈ ball x (R/2)`. -/
theorem norm_sub_le_of_bounded (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hharm : ∀ x ∈ Ω, laplacian u x = 0) {x : EN m} {R : ℝ}
    (hR : 0 < R) (hB : Metric.closedBall x R ⊆ Ω) {M : ℝ}
    (hM : ∀ y ∈ Metric.closedBall x R, |u y| ≤ M) {z z' : EN m}
    (hz : z ∈ Metric.ball x (R / 2)) (hz' : z' ∈ Metric.ball x (R / 2)) :
    ‖u z - u z'‖ ≤ (((m : ℝ) + 1) / (R / 2) * M) * ‖z - z'‖ := by
  have hR2 : 0 < R / 2 := by positivity
  have hsub : ∀ w ∈ Metric.ball x (R / 2), Metric.closedBall w (R / 2) ⊆ Ω := by
    intro w hw
    refine (Metric.closedBall_subset_closedBall' ?_).trans hB
    have := Metric.mem_ball.mp hw
    linarith
  refine (convex_ball x (R / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := u)
    (fun w hw => ?_) (fun w hw => ?_) hz' hz
  · exact ((hu.contDiffAt (hΩ.mem_nhds (hsub w hw (Metric.mem_closedBall_self hR2.le)))).differentiableAt
      (by norm_num))
  · rw [← HarmonicND.norm_gradient_eq_norm_fderiv]
    exact HarmonicND.norm_gradient_le_sup hm hΩ hR2 (hsub w hw) hu hharm fun y hy =>
      hM y ((Metric.closedBall_subset_closedBall' (by
        have := Metric.mem_ball.mp hw
        linarith)) hy)

/-- **Compactness of locally bounded harmonic sequences** (Arzelà–Ascoli): if the harmonic
functions `uₙ` on the open set `Ω` are uniformly bounded on every compact subset of `Ω`, then some
subsequence `u_{φ(k)}` converges locally uniformly on `Ω` to a function `v` which is (smooth and)
harmonic on `Ω`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    {u : ℕ → EN m → ℝ} (hu : ∀ n, ContDiffOn ℝ 2 (u n) Ω)
    (hharm : ∀ n, ∀ x ∈ Ω, laplacian (u n) x = 0)
    (hbdd : ∀ K : Set (EN m), IsCompact K → K ⊆ Ω → ∃ M : ℝ, ∀ n, ∀ x ∈ K, |u n x| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : EN m → ℝ,
      TendstoLocallyUniformlyOn (fun k => u (φ k)) v atTop Ω ∧
        ContDiffOn ℝ ∞ v Ω ∧ ∀ x ∈ Ω, laplacian v x = 0 := by
  classical
  haveI : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  -- the sequence viewed in `C(Ω, ℝ)`
  let F : ℕ → C(Ω, ℝ) := fun n =>
    ⟨fun x => u n x, continuousOn_iff_continuous_restrict.mp (hu n).continuousOn⟩
  -- local equi-Lipschitz bounds
  have hlip : ∀ x : Ω, ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ n, ∀ z : EN m, dist z x < ρ → |u n z - u n x| ≤ L * dist z x := by
    rintro ⟨x, hx⟩
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
    have hB : Metric.closedBall x (R / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball (by linarith)).trans hRΩ
    obtain ⟨M, hM⟩ := hbdd _ (isCompact_closedBall x (R / 2)) hB
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 x (Metric.mem_closedBall_self (by positivity)))
    refine ⟨R / 2 / 2, by positivity, ((m : ℝ) + 1) / (R / 2 / 2) * M, by positivity,
      fun n z hz => ?_⟩
    have h := norm_sub_le_of_bounded hm hΩ (hu n) (hharm n) (by positivity : 0 < R / 2) hB (hM n)
      (Metric.mem_ball.mpr hz) (Metric.mem_ball_self (by positivity))
    rwa [Real.norm_eq_abs, ← dist_eq_norm] at h
  -- equicontinuity of the family
  have hequi : Equicontinuous fun i : range F => ((i : C(Ω, ℝ)) : Ω → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨ρ, hρ, L, hL, hLip⟩ := hlip x
    have hδ : 0 < min ρ (ε / (L + 1)) := lt_min hρ (by positivity)
    rw [Metric.eventually_nhds_iff]
    refine ⟨min ρ (ε / (L + 1)), hδ, fun z hz => ?_⟩
    rintro ⟨f, n, rfl⟩
    have hzx : dist (z : EN m) (x : EN m) < min ρ (ε / (L + 1)) := hz
    have h1 := hLip n z (hzx.trans_le (min_le_left _ _))
    have h2 : dist (z : EN m) x < ε / (L + 1) := hzx.trans_le (min_le_right _ _)
    have h4 : L / (L + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    show dist (u n x) (u n z) < ε
    rw [Real.dist_eq, abs_sub_comm]
    calc |u n z - u n x| ≤ L * dist (z : EN m) x := h1
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left h2.le hL
      _ = ε * (L / (L + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left h4 hε
      _ = ε := mul_one ε
  -- `C(Ω, ℝ)` is closedly embedded in the space of uniform convergence on compacts
  have hclemb : IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set Ω | IsCompact K} ∘ fun f : C(Ω, ℝ) => (f : Ω → ℝ)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    show IsClosed (range (ContinuousMap.toUniformOnFunIsCompact : C(Ω, ℝ) → _))
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOf_continuous CompactlyCoherentSpace.isCoherentWith
  -- Arzelà–Ascoli: the closure of the range is compact
  have hcompact : IsCompact (closure (range F)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := fun f : C(Ω, ℝ) => (f : Ω → ℝ))
      (fun K hK => hK) hclemb (fun K _ => hequi.equicontinuousOn K) ?_
    intro K _ x _
    obtain ⟨M, hM⟩ := hbdd {(x : EN m)} isCompact_singleton (singleton_subset_iff.mpr x.2)
    refine ⟨Metric.closedBall 0 M, isCompact_closedBall 0 M, ?_⟩
    rintro f ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hM n x (mem_singleton _)
  -- extract a convergent subsequence
  obtain ⟨g, -, φ, hφ, hlim⟩ :=
    hcompact.tendsto_subseq fun n => subset_closure (mem_range_self (f := F) n)
  have hlimK := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim
  -- the limit as a function on `EN m`
  let v : EN m → ℝ := fun x => if hx : x ∈ Ω then g ⟨x, hx⟩ else 0
  have hloc : TendstoLocallyUniformlyOn (fun k => u (φ k)) v atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
    intro K hKΩ hK
    have hK' : IsCompact (((↑) : Ω → EN m) ⁻¹' K) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hKΩ]
      exact hK
    have h := hlimK _ hK'
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with k hk
    intro x hx
    have := hk ⟨x, hKΩ hx⟩ hx
    simp only [v, dif_pos (hKΩ hx)]
    exact this
  obtain ⟨hsmooth, hvharm⟩ := harmonic_of_tendstoLocallyUniformlyOn hm hΩ (fun k => hu (φ k))
    (fun k => hharm (φ k)) hloc
  exact ⟨φ, hφ, v, hloc, hsmooth, hvharm⟩

end HarmonicSeqND

end GeneralizedDivergenceStandalone
