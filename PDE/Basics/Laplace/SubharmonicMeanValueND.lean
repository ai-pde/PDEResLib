import PDE.Basics.Laplace.HarmonicEstimatesND
import PDE.Basics.Laplace.LaplacianChainRule

/-!
# Subharmonic functions in every dimension: maximum principles and Bochner-type identities

This module continues `PDE.Basics.Laplace.MeanValuePropertyND` on the divergence-theorem model
space `EN m = WithLp 2 (EM m × ℝ)` of `ℝ^{m+1}` (`0 < m`), with `laplacian = div ∘ gradient` the
Laplacian of `GeneralizedDivergenceStandalone`. A `C²` function `u` on an open set `O` is
*subharmonic* when `0 ≤ laplacian u` on `O`.

Main results:

* `SubharmonicND.subharmonic_le_ball_average_of_ball_subset` — the sub-mean-value inequality
  `u(x₀) ≤ ⨍_{B(x₀,r)} u` when only the *open* ball lies in `O` and `u` is continuous on the
  closed ball;
* `SubharmonicND.eqOn_ball_of_le_of_eq` — local rigidity: a subharmonic `u ≤ M` with `u(x₀) = M`
  is `≡ M` on every ball `B(x₀,r)` with `closedBall x₀ r ⊆ O`;
* `SubharmonicND.eq_of_le_of_eq_of_isPreconnected` — the **strong maximum principle** on a
  connected open set;
* `SubharmonicND.exists_frontier_isMaxOn`, `SubharmonicND.sSup_image_closure_eq_sSup_image_frontier`
  — the **weak maximum principle** `max_Ū u = max_{∂U} u` on a bounded open set, for
  `u ∈ C²(U) ∩ C(Ū)` (proved from the sub-mean-value inequality, not from the second-derivative test);
* `SubharmonicND.laplacian_comp`, `SubharmonicND.laplacian_comp_nonneg_of_convexOn` — the chain
  rule `Δ(φ ∘ u) = φ''(u) ‖∇u‖² + φ'(u) Δu` and *convex functions of harmonic functions are
  subharmonic*;
* `SubharmonicND.laplacian_sum`, `SubharmonicND.laplacian_sq` — linearity of `Δ` and
  `Δ(f²) = 2‖∇f‖² + 2 f Δf`;
* `SubharmonicND.laplacian_norm_sq_gradient` — the **Bochner-type identity**
  `Δ‖∇u‖² = 2 Σᵢⱼ (∂ᵢ∂ⱼu)² + 2 ⟪∇u, ∇Δu⟫` for `C³` `u`, and
  `SubharmonicND.laplacian_norm_sq_gradient_nonneg` — `‖∇u‖²` is subharmonic for harmonic `u`;
* `SubharmonicND.integral_ball_eq_smul_unitBall` — the scaling law
  `∫_{B(x₀,r)} f = r^{m+1} ∫_{B(0,1)} f(x₀ + r z) dz`, and
  `SubharmonicND.hasDerivAt_normalized_sphericalMean` — the derivative of the normalized spherical
  mean in the form `M'(r) = (r/n) ⨍_{B(0,1)} Δu(x₀ + r z) dz`, `n = m + 1`.
-/

namespace GeneralizedDivergenceStandalone

namespace SubharmonicND

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ}

/-! ### The sub-mean-value inequality for open balls -/

/-- **Sub-mean-value inequality on an open ball**: if `B(x₀,r) ⊆ O`, `u ∈ C²(O)` is subharmonic
on `O` and continuous on the closed ball, then `u(x₀) ≤ (1/|B(x₀,r)|) ∫_{B(x₀,r)} u`. -/
theorem subharmonic_le_ball_average_of_ball_subset (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    {x₀ : EN m} {r : ℝ} (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hsub : ∀ x ∈ O, 0 ≤ laplacian u x)
    (hcont : ContinuousOn u (Metric.closedBall x₀ r)) :
    u x₀ ≤ (1 / (volume (Metric.ball x₀ r)).toReal) * ∫ x in Metric.ball x₀ r, u x := by
  have hvol : 0 < (volume (Metric.ball x₀ r)).toReal := HarmonicND.volume_ball_pos x₀ hr
  have h1 : 0 ≤ ∫ x in Metric.ball x₀ r, (u x - u x₀) := by
    rw [MeanValueND.integral_ball_eq_polar hm x₀ hr (f := fun x => u x - u x₀)
      (hcont.sub continuousOn_const)]
    refine setIntegral_nonneg measurableSet_Ioo fun ρ hρ => ?_
    have hS : 0 < MeanValueND.sphereMeasure x₀ ρ := MeanValueND.sphereMeasure_pos hm x₀ hρ.1
    have hOρ : Metric.closedBall x₀ ρ ⊆ O := (Metric.closedBall_subset_ball hρ.2).trans hball
    rw [MeanValueND.integral_sphere_sub_const hm x₀ hρ.1
      (hcont.mono (Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hρ.2.le)))]
    have hle := MeanValueND.subharmonic_le_sphere_average hm hO hOρ hu hsub hρ.1 le_rfl
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hS] at hle
    linarith
  rw [MeanValueND.integral_ball_sub_const x₀ hcont] at h1
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hvol]
  linarith

/-! ### Maximum principles -/

/-- **Local rigidity**: if `u` is subharmonic on `O`, `u ≤ M` on `O` and `u(x₀) = M`, then
`u ≡ M` on every ball `B(x₀,r)` with `closedBall x₀ r ⊆ O`. -/
theorem eqOn_ball_of_le_of_eq (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O) (hsub : ∀ x ∈ O, 0 ≤ laplacian u x)
    {M : ℝ} (hle : ∀ x ∈ O, u x ≤ M) {x₀ : EN m} (hx₀ : u x₀ = M) {r : ℝ} (hr : 0 < r)
    (hO' : Metric.closedBall x₀ r ⊆ O) : ∀ x ∈ Metric.ball x₀ r, u x = M := by
  have hcont : ContinuousOn u (Metric.closedBall x₀ r) := hu.continuousOn.mono hO'
  have hvol : 0 < (volume (Metric.ball x₀ r)).toReal := HarmonicND.volume_ball_pos x₀ hr
  have hmv := MeanValueND.subharmonic_le_ball_average hm hO hO' hu hsub hr le_rfl
  have hu_int : IntegrableOn u (Metric.ball x₀ r) volume :=
    HarmonicND.integrableOn_ball_of_continuousOn hcont
  have hint : IntegrableOn (fun x => M - u x) (Metric.ball x₀ r) volume :=
    HarmonicND.integrableOn_ball_of_continuousOn (continuousOn_const.sub hcont)
  have hsplit : ∫ x in Metric.ball x₀ r, (M - u x)
      = M * (volume (Metric.ball x₀ r)).toReal - ∫ x in Metric.ball x₀ r, u x := by
    rw [integral_sub (integrableOn_const (C := M) measure_ball_lt_top.ne) hu_int,
      setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
  have hge : 0 ≤ ∫ x in Metric.ball x₀ r, (M - u x) :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x hx =>
      sub_nonneg.mpr (hle x (hO' (Metric.ball_subset_closedBall hx)))
  have hmv' : M * (volume (Metric.ball x₀ r)).toReal ≤ ∫ x in Metric.ball x₀ r, u x := by
    rw [hx₀, one_div, ← div_eq_inv_mul, le_div_iff₀ hvol] at hmv
    exact hmv
  have hzero : ∫ x in Metric.ball x₀ r, (M - u x) = 0 := by
    rw [hsplit] at hge ⊢
    linarith
  have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball x₀ r)] fun x => M - u x := by
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (ae_of_all _ fun x hx => ?_)
    exact sub_nonneg.mpr (hle x (hO' (Metric.ball_subset_closedBall hx)))
  have hae : (fun x => M - u x) =ᵐ[volume.restrict (Metric.ball x₀ r)] fun _ => (0 : ℝ) :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  have heq : EqOn (fun x => M - u x) (fun _ => (0 : ℝ)) (Metric.ball x₀ r) :=
    Measure.eqOn_of_ae_eq hae (continuousOn_const.sub (hcont.mono Metric.ball_subset_closedBall))
      continuousOn_const (by rw [Metric.isOpen_ball.interior_eq]; exact subset_closure)
  intro x hx
  have h := heq hx
  simp only at h
  linarith

/-- **Strong maximum principle for subharmonic functions**: on a connected open set `O`, a
subharmonic `u ≤ M` attaining the value `M` at a point of `O` is identically `M`. -/
theorem eq_of_le_of_eq_of_isPreconnected (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    (hconn : IsPreconnected O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hsub : ∀ x ∈ O, 0 ≤ laplacian u x) {M : ℝ} (hle : ∀ x ∈ O, u x ≤ M)
    {x₀ : EN m} (hx₀ : x₀ ∈ O) (hM : u x₀ = M) : ∀ x ∈ O, u x = M := by
  set Z : Set (EN m) := {x | x ∈ O ∧ u x = M} with hZ
  have hZopen : IsOpen Z := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxO, hxM⟩
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO x hxO
    refine ⟨ε / 2, by positivity, fun y hy => ?_⟩
    have hcb : Metric.closedBall x (ε / 2) ⊆ O :=
      (Metric.closedBall_subset_ball (by linarith)).trans hεO
    exact ⟨hεO (Metric.ball_subset_ball (by linarith) hy),
      eqOn_ball_of_le_of_eq hm hO hu hsub hle hxM (by positivity) hcb y hy⟩
  have hsub' : O ⊆ Z := by
    refine hconn.subset_of_closure_inter_subset hZopen ⟨x₀, hx₀, hx₀, hM⟩ ?_
    rintro x ⟨hxcl, hxO⟩
    refine ⟨hxO, le_antisymm (hle x hxO) ?_⟩
    have hcont : ContinuousWithinAt u Z x :=
      (hu.continuousOn x hxO).mono fun y hy => hy.1
    exact ContinuousWithinAt.closure_le (f := fun _ => M) (g := u) hxcl continuousWithinAt_const
      hcont fun y hy => hy.2.ge
  exact fun x hx => (hsub' hx).2

/-- **Weak maximum principle for subharmonic functions** (via the sub-mean-value inequality): if
`U` is a nonempty bounded open set, `u ∈ C(Ū) ∩ C²(U)` and `Δu ≥ 0` on `U`, then the maximum of
`u` over `Ū` is attained on `∂U`. -/
theorem exists_frontier_isMaxOn (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) {u : EN m → ℝ}
    (hcont : ContinuousOn u (closure U)) (hu : ContDiffOn ℝ 2 u U)
    (hsub : ∀ x ∈ U, 0 ≤ laplacian u x) :
    ∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y := by
  have hcomp : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn hUne.closure hcont
  have hleM : ∀ x ∈ closure U, u x ≤ u x₀ := fun x hx => hmax hx
  by_cases hx₀U : x₀ ∈ U
  · set Z : Set (EN m) := {x | x ∈ U ∧ u x = u x₀} with hZ
    have hleU : ∀ x ∈ U, u x ≤ u x₀ := fun x hx => hleM x (subset_closure hx)
    have hZopen : IsOpen Z := by
      rw [Metric.isOpen_iff]
      rintro x ⟨hxU, hxM⟩
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hxU
      refine ⟨ε / 2, by positivity, fun y hy => ?_⟩
      have hcb : Metric.closedBall x (ε / 2) ⊆ U :=
        (Metric.closedBall_subset_ball (by linarith)).trans hεU
      exact ⟨hεU (Metric.ball_subset_ball (by linarith) hy),
        eqOn_ball_of_le_of_eq hm hU hu hsub hleU hxM (by positivity) hcb y hy⟩
    have hZne : Z.Nonempty := ⟨x₀, hx₀U, rfl⟩
    have hZb : Bornology.IsBounded Z := hUb.subset fun x hx => hx.1
    have hZuniv : Z ≠ univ := fun h => NormedSpace.unbounded_univ ℝ (EN m) (h ▸ hZb)
    have hfr : (frontier Z).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at h
      rcases h with h | h
      · exact hZne.ne_empty h
      · exact hZuniv h
    obtain ⟨y, hy⟩ := hfr
    have hyZ : y ∉ Z := fun h => by
      have : y ∈ Z ∩ frontier Z := ⟨h, hy⟩
      rw [hZopen.inter_frontier_eq] at this
      exact this
    have hZU : Z ⊆ closure U := fun x hx => subset_closure hx.1
    have hycl : y ∈ closure U := closure_minimal hZU isClosed_closure (frontier_subset_closure hy)
    have hyM : u y = u x₀ := by
      refine le_antisymm (hleM y hycl) ?_
      exact ContinuousWithinAt.closure_le (f := fun _ => u x₀) (g := u) (frontier_subset_closure hy)
        continuousWithinAt_const ((hcont y hycl).mono hZU) fun z hz => hz.2.ge
    have hyU : y ∉ U := fun hyU => hyZ ⟨hyU, hyM⟩
    refine ⟨y, ?_, fun x hx => (hleM x hx).trans hyM.ge⟩
    rw [hU.frontier_eq]
    exact ⟨hycl, hyU⟩
  · refine ⟨x₀, ?_, hleM⟩
    rw [hU.frontier_eq]
    exact ⟨hx₀, hx₀U⟩

/-- **Weak maximum principle**, supremum form: `max_Ū u = max_{∂U} u`. -/
theorem sSup_image_closure_eq_sSup_image_frontier (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) {u : EN m → ℝ}
    (hcont : ContinuousOn u (closure U)) (hu : ContDiffOn ℝ 2 u U)
    (hsub : ∀ x ∈ U, 0 ≤ laplacian u x) :
    sSup (u '' closure U) = sSup (u '' frontier U) := by
  obtain ⟨y, hy, hmax⟩ := exists_frontier_isMaxOn hm hU hUb hUne hcont hu hsub
  have h1 : IsGreatest (u '' closure U) (u y) :=
    ⟨⟨y, frontier_subset_closure hy, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx⟩
  have h2 : IsGreatest (u '' frontier U) (u y) :=
    ⟨⟨y, hy, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax x (frontier_subset_closure hx)⟩
  rw [h1.csSup_eq, h2.csSup_eq]

/-! ### The chain rule for the Laplacian -/

/-- The divergence only depends on the germ of the field. -/
theorem div_congr_of_eventuallyEq {F G : EN m → EN m} {x : EN m} (h : F =ᶠ[𝓝 x] G) :
    div F x = div G x := by
  unfold div
  rw [h.fderiv_eq]

/-- **Gradient chain rule**: `∇(φ ∘ u)(x) = φ'(u x) • ∇u(x)`. -/
theorem gradient_comp_real {φ : ℝ → ℝ} {u : EN m → ℝ} {x : EN m}
    (hφ : DifferentiableAt ℝ φ (u x)) (hu : DifferentiableAt ℝ u x) :
    gradient (fun y => φ (u y)) x = deriv φ (u x) • gradient u x := by
  have h : HasFDerivAt (fun y => φ (u y)) (deriv φ (u x) • fderiv ℝ u x) x :=
    hφ.hasDerivAt.comp_hasFDerivAt x hu.hasFDerivAt
  unfold gradient
  rw [h.fderiv, map_smul]

/-- **Chain rule for the Laplacian**: `Δ(φ ∘ u)(x) = φ''(u x) ‖∇u(x)‖² + φ'(u x) Δu(x)` for
`φ ∈ C²(ℝ)` and `u ∈ C²(O)`, `x ∈ O` open. -/
theorem laplacian_comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {O : Set (EN m)} (hO : IsOpen O)
    {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O) {x : EN m} (hx : x ∈ O) :
    laplacian (fun y => φ (u y)) x =
      deriv (deriv φ) (u x) * ‖gradient u x‖ ^ 2 + deriv φ (u x) * laplacian u x := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ'_diff : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le (by norm_num)
  have hu_diff : DifferentiableAt ℝ u x := differentiableAt_of_contDiffOn hO hu1 hx
  have hDu : DifferentiableAt ℝ (gradient u) x :=
    differentiableAt_of_contDiffOn' hO (contDiffOn_gradient hO hu) hx
  have ha : DifferentiableAt ℝ (fun y => deriv φ (u y)) x := (hφ'_diff (u x)).comp x hu_diff
  have hge : (fun y => gradient (fun z => φ (u z)) y) =ᶠ[𝓝 x]
      (fun y => deriv φ (u y) • gradient u y) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact gradient_comp_real (hφ_diff (u y)) (differentiableAt_of_contDiffOn hO hu1 hy)
  unfold laplacian
  rw [div_congr_of_eventuallyEq hge, div_smul_eq ha hDu,
    gradient_comp_real (hφ'_diff (u x)) hu_diff, real_inner_smul_left,
    real_inner_self_eq_norm_sq]

/-- **Convex functions of harmonic functions are subharmonic**: if `φ ∈ C²(ℝ)` is convex and
`u ∈ C²(O)` is harmonic on the open set `O`, then `Δ(φ ∘ u) ≥ 0` on `O`. -/
theorem laplacian_comp_nonneg_of_convexOn {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hconv : ConvexOn ℝ univ φ) {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, laplacian u x = 0) :
    ∀ x ∈ O, 0 ≤ laplacian (fun y => φ (u y)) x := by
  intro x hx
  rw [laplacian_comp hφ hO hu hx, hharm x hx, mul_zero, add_zero]
  exact mul_nonneg (Laplace.deriv2_nonneg_of_convexOn hφ hconv _) (sq_nonneg _)

/-- `φ ∘ u ∈ C²(O)` for `φ ∈ C²(ℝ)`, `u ∈ C²(O)`. -/
theorem contDiffOn_comp_real {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {O : Set (EN m)}
    {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O) :
    ContDiffOn ℝ 2 (fun y => φ (u y)) O :=
  hφ.comp_contDiffOn hu

/-! ### Linearity of the Laplacian and the Bochner identity -/

/-- **Linearity of the Laplacian over finite sums** of functions that are `C²` at `x`. -/
theorem laplacian_sum {ι : Type*} [Fintype ι] {f : ι → EN m → ℝ} {x : EN m}
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) x) :
    laplacian (fun y => ∑ i, f i y) x = ∑ i, laplacian (f i) x := by
  simp only [HarmonicND.laplacian_eq_sum_fderiv2]
  have hev : ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℝ (f i) y := by
    rw [eventually_all]
    intro i
    exact ((hf i).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun y => ∑ i, f i y) =ᶠ[𝓝 x] fun y => ∑ i, fderiv ℝ (f i) y := by
    filter_upwards [hev] with y hy
    exact (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hy i).hasFDerivAt).fderiv
  have h2 : ∀ i, DifferentiableAt ℝ (fderiv ℝ (f i)) x := fun i =>
    ((hf i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [h1.fderiv_eq, (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h2 i).hasFDerivAt).fderiv]
  simp only [sum_apply]
  exact Finset.sum_comm

/-- `Δ(f²) = 2 ‖∇f‖² + 2 f Δf` for `f ∈ C²(O)`. -/
theorem laplacian_sq {O : Set (EN m)} (hO : IsOpen O) {f : EN m → ℝ}
    (hf : ContDiffOn ℝ 2 f O) {x : EN m} (hx : x ∈ O) :
    laplacian (fun y => f y ^ 2) x = 2 * ‖gradient f x‖ ^ 2 + 2 * f x * laplacian f x := by
  have h := laplacian_comp (φ := fun s : ℝ => s ^ 2) (contDiff_id.pow 2) hO hf hx
  have h1 : deriv (fun s : ℝ => s ^ 2) = fun s => 2 * s := by
    funext s
    simp
  have h2 : deriv (fun s : ℝ => 2 * s) = fun _ => (2 : ℝ) := by
    funext s
    simp
  rw [h1, h2] at h
  rw [h]

/-- **Bochner-type identity**: for `u ∈ C³(O)` and `x ∈ O`,
`Δ‖∇u‖²(x) = 2 Σᵢⱼ (∂ᵢ∂ⱼu(x))² + 2 ⟪∇u(x), ∇(Δu)(x)⟫`, where `∂ᵢ∂ⱼu(x) = D²u(x)[eⱼ, eᵢ]` in the
standard orthonormal basis. -/
theorem laplacian_norm_sq_gradient {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 3 u O) {x : EN m} (hx : x ∈ O) :
    laplacian (fun y => ‖gradient u y‖ ^ 2) x
      = 2 * ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (stdOrthonormalBasis ℝ (EN m) j)
          (stdOrthonormalBasis ℝ (EN m) i)) ^ 2
        + 2 * ⟪gradient u x, gradient (laplacian u) x⟫ := by
  set e := stdOrthonormalBasis ℝ (EN m) with he
  have hv : (fun y => ‖gradient u y‖ ^ 2) = fun y => ∑ i, (fderiv ℝ u y (e i)) ^ 2 := by
    funext y
    rw [← e.sum_sq_inner_right (gradient u y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, inner_gradient_apply]
  have hdi : ∀ i, ContDiffOn ℝ 2 (fun y => fderiv ℝ u y (e i)) O := fun i =>
    HarmonicND.contDiffOn_fderiv_apply hO (k := 2) hu (e i)
  have hux : ContDiffAt ℝ 3 u x := hu.contDiffAt (hO.mem_nhds hx)
  have hD : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hux.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  rw [hv, laplacian_sum (f := fun i y => (fderiv ℝ u y (e i)) ^ 2)
    (fun i => ((hdi i).contDiffAt (hO.mem_nhds hx)).pow 2)]
  have hterm : ∀ i, laplacian (fun y => (fderiv ℝ u y (e i)) ^ 2) x
      = 2 * ∑ j, (fderiv ℝ (fderiv ℝ u) x (e j) (e i)) ^ 2
        + 2 * fderiv ℝ u x (e i) * fderiv ℝ (laplacian u) x (e i) := by
    intro i
    rw [laplacian_sq hO (hdi i) hx, HarmonicND.laplacian_fderiv_apply hux (e i)]
    congr 2
    rw [← e.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm, inner_gradient_apply, Laplace.fderiv_apply_const hD]
  simp only [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [← e.sum_inner_mul_inner (gradient u x) (gradient (laplacian u) x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_gradient_apply, real_inner_comm, inner_gradient_apply]
  ring

/-- The gradient of a function vanishing on a neighbourhood of `x` vanishes at `x`. -/
theorem gradient_eq_zero_of_eventuallyEq_zero {f : EN m → ℝ} {x : EN m}
    (h : f =ᶠ[𝓝 x] fun _ => (0 : ℝ)) : gradient f x = 0 := by
  unfold gradient
  rw [h.fderiv_eq, fderiv_const_apply, map_zero]

/-- **`‖∇u‖²` is subharmonic for harmonic `u`**: if `u ∈ C³(O)` and `Δu = 0` on the open set `O`,
then `Δ‖∇u‖² = 2 Σᵢⱼ (∂ᵢ∂ⱼu)² ≥ 0` on `O`. -/
theorem laplacian_norm_sq_gradient_nonneg {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 3 u O) (hharm : ∀ x ∈ O, laplacian u x = 0) :
    ∀ x ∈ O, 0 ≤ laplacian (fun y => ‖gradient u y‖ ^ 2) x := by
  intro x hx
  rw [laplacian_norm_sq_gradient hO hu hx]
  have h0 : gradient (laplacian u) x = 0 := by
    refine gradient_eq_zero_of_eventuallyEq_zero ?_
    filter_upwards [hO.mem_nhds hx] with y hy
    exact hharm y hy
  rw [h0, inner_zero_right, mul_zero, add_zero]
  positivity

/-- `‖∇u‖² ∈ C^k(O)` for `u ∈ C^{k+2}(O)`. -/
theorem contDiffOn_norm_sq_gradient {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ} {k : ℕ}
    (hu : ContDiffOn ℝ (k + 2) u O) :
    ContDiffOn ℝ k (fun y => ‖gradient u y‖ ^ 2) O := by
  have hfd : ContDiffOn ℝ (k + 1) (fderiv ℝ u) O := hu.fderiv_of_isOpen hO le_rfl
  have hg : ContDiffOn ℝ (k + 1) (fun y => gradient u y) O :=
    ((InnerProductSpace.toDual ℝ (EN m)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      hfd :)
  exact (hg.of_le (by exact_mod_cast Nat.le_succ k)).norm_sq ℝ

/-! ### Scaling of ball integrals and the normalized spherical mean -/

/-- **Scaling law for ball integrals**: `∫_{B(x₀,r)} f = r^{m+1} ∫_{B(0,1)} f(x₀ + r z) dz`. -/
theorem integral_ball_eq_smul_unitBall (x₀ : EN m) {r : ℝ} (hr : 0 < r) (f : EN m → ℝ) :
    ∫ x in Metric.ball x₀ r, f x
      = r ^ (m + 1) * ∫ z in Metric.ball (0 : EN m) 1, f (x₀ + r • z) := by
  rw [HarmonicND.setIntegral_ball_translate]
  have h := Measure.setIntegral_comp_smul_of_pos volume (fun z => f (x₀ + z))
    (Metric.ball (0 : EN m) 1) hr
  rw [smul_unitBall hr.ne', Real.norm_of_nonneg hr.le, MeanValueND.finrank_EN, smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- **Derivative of the normalized spherical mean** (USC-type formulation): for `u ∈ C²(O)` and
`closedBall x₀ r ⊆ O`, `0 < r`,
`d/dr [ (1/|∂B(0,1)|) ∫_{∂B(0,1)} u(x₀ + r z) dS(z) ] = (r/n) (1/|B(0,1)|) ∫_{B(0,1)} Δu(x₀ + r z) dz`
with `n = m + 1`. -/
theorem hasDerivAt_normalized_sphericalMean (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O) {x₀ : EN m} {r : ℝ} (hr : 0 < r)
    (hO' : Metric.closedBall x₀ r ⊆ O) :
    HasDerivAt
      (fun ρ : ℝ => (1 / MeanValueND.sphereMeasure (0 : EN m) 1) *
        ∫ z in Metric.sphere (0 : EN m) 1, u (x₀ + ρ • z) ∂μHE[m])
      ((r / ((m : ℝ) + 1)) * ((1 / (volume (Metric.ball (0 : EN m) 1)).toReal) *
        ∫ z in Metric.ball (0 : EN m) 1, laplacian u (x₀ + r • z))) r := by
  obtain ⟨R', hrR', hO''⟩ := MeanValueND.exists_closedBall_subset hO hr.le hO'
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le (by norm_num)
  have h := MeanValueND.hasDerivAt_sphericalMean hm hO hO'' hu1 (r := r)
    (by rw [abs_of_pos hr]; exact hrR')
  rw [MeanValueND.deriv_sphericalMean_eq hm hO hO'' hu hr hrR'.le,
    integral_ball_eq_smul_unitBall x₀ hr] at h
  have hS : ((m : ℝ) + 1) * (volume (Metric.ball (0 : EN m) 1)).toReal
      = MeanValueND.sphereMeasure (0 : EN m) 1 := by
    have := MeanValueND.volume_ball_eq_sphereMeasure hm (0 : EN m) one_pos
    rwa [one_mul] at this
  have hvol : 0 < (volume (Metric.ball (0 : EN m) 1)).toReal := HarmonicND.volume_unitBall_pos
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine HasDerivAt.congr_deriv (h.const_mul (1 / MeanValueND.sphereMeasure (0 : EN m) 1)) ?_
  rw [← hS]
  field_simp
  ring

/-! ### Strict sub-mean-value inequality for strictly subharmonic functions -/

/-- **Strict spherical sub-mean-value inequality**, unnormalised form: if `0 < Δu` on `O` and
`closedBall x₀ R ⊆ O`, then for `0 < r ≤ R`, `u(x₀) σ(S(0,1)) < ψ(r) = ∫_{S(0,1)} u(x₀ + rω) dσ`
(the spherical mean is strictly increasing because `ψ'(t) = t^{-m} ∫_{B(x₀,t)} Δu > 0`). -/
theorem lt_sphericalMean_of_laplacian_pos (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    {x₀ : EN m} {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hpos : ∀ x ∈ O, 0 < laplacian u x) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) :
    u x₀ * MeanValueND.sphereMeasure (0 : EN m) 1 < MeanValueND.sphericalMean u x₀ r := by
  obtain ⟨R', hRR', hO''⟩ := MeanValueND.exists_closedBall_subset hO (hr.le.trans hrR) hO'
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le (by norm_num)
  have hcont : ContinuousOn (MeanValueND.sphericalMean u x₀) (Icc 0 r) :=
    MeanValueND.continuousOn_sphericalMean hm hO hO'' hu1 le_rfl (hrR.trans_lt hRR')
  have hderiv : ∀ t ∈ Ioo 0 r, HasDerivAt (MeanValueND.sphericalMean u x₀)
      ((fun t => (t ^ m)⁻¹ * ∫ x in Metric.ball x₀ t, laplacian u x) t) t := by
    intro t ht
    have h1 := MeanValueND.hasDerivAt_sphericalMean hm hO hO'' hu1 (r := t)
      (by rw [abs_of_pos ht.1]; linarith [ht.2])
    rwa [MeanValueND.deriv_sphericalMean_eq hm hO hO'' hu ht.1 (by linarith [ht.2])] at h1
  obtain ⟨c, hc, hc'⟩ :=
    exists_hasDerivAt_eq_slope (MeanValueND.sphericalMean u x₀) _ hr hcont hderiv
  have hcO : Metric.closedBall x₀ c ⊆ O :=
    (Metric.closedBall_subset_closedBall (by linarith [hc.2])).trans hO'
  have hpos' : 0 < (c ^ m)⁻¹ * ∫ x in Metric.ball x₀ c, laplacian u x := by
    refine mul_pos (inv_pos.mpr (pow_pos hc.1 m)) ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx =>
        (hpos x (hcO (Metric.ball_subset_closedBall hx))).le)
      (MeanValueND.integrableOn_laplacian_ball hO hc.1 hcO hu)]
    have hsupp : Metric.ball x₀ c ⊆ Function.support (laplacian u) := fun x hx =>
      (hpos x (hcO (Metric.ball_subset_closedBall hx))).ne'
    rw [inter_eq_right.mpr hsupp]
    exact Metric.measure_ball_pos volume x₀ hc.1
  rw [hc', lt_div_iff₀ (sub_pos.mpr hr), zero_mul] at hpos'
  rw [MeanValueND.sphericalMean_zero] at hpos'
  linarith

/-- **Strict sub-mean-value inequality on spheres** for strictly subharmonic functions:
`0 < Δu` on `O ⊇ closedBall x₀ R` gives `u(x₀) < (1/|∂B(x₀,r)|) ∫_{∂B(x₀,r)} u dσ` for
`0 < r ≤ R`. -/
theorem lt_sphere_average_of_laplacian_pos (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    {x₀ : EN m} {R : ℝ} (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hpos : ∀ x ∈ O, 0 < laplacian u x) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) :
    u x₀ < (1 / MeanValueND.sphereMeasure x₀ r) * ∫ x in Metric.sphere x₀ r, u x ∂μHE[m] := by
  have hS1 : 0 < MeanValueND.sphereMeasure (0 : EN m) 1 := MeanValueND.sphereMeasure_unit_pos hm
  have hlt := lt_sphericalMean_of_laplacian_pos hm hO hO' hu hpos hr hrR
  rw [MeanValueND.integral_sphere_eq_sphericalMean u x₀ hr, MeanValueND.sphereMeasure_eq x₀ hr]
  have hrm : 0 < r ^ m := pow_pos hr m
  rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ (mul_pos hrm hS1)]
  calc u x₀ * (r ^ m * MeanValueND.sphereMeasure (0 : EN m) 1)
      = r ^ m * (u x₀ * MeanValueND.sphereMeasure (0 : EN m) 1) := by ring
    _ < r ^ m * MeanValueND.sphericalMean u x₀ r := mul_lt_mul_of_pos_left hlt hrm

end SubharmonicND

end GeneralizedDivergenceStandalone
