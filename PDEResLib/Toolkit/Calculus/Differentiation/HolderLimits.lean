import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import PDEResLib.Toolkit.Calculus.Differentiation.DerivativeInterpolation

/-!
# Uniform limits of functions with equi-Hölder derivatives

If `C²` functions converge uniformly on a ball and their second derivatives have a common Hölder
bound, then the limit is `C²`, its second derivative has the same Hölder bound, and the first and
second derivatives converge uniformly on smaller balls. The convergence of the derivatives follows
from the interpolation inequalities, without a compactness argument, so that the space may have
infinite dimension. The same holds for `C¹` functions with equi-Hölder first derivatives.

## Main results

* `exists_norm_fderiv_sub_le_of_holder`: the derivatives of the difference of two functions, by the
  size of the difference.
* `contDiffOn_one_of_tendstoUniformlyOn`: the limit theorem for first derivatives.
* `contDiffOn_two_of_tendstoUniformlyOn`: the limit theorem for second derivatives.
-/

open Metric Set Filter
open scoped Topology

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The differential of the difference of two functions which are `C²` on an open set. -/
theorem fderiv_fderiv_sub_of_isOpen {U : Set E} (hU : IsOpen U) {f g : E → F}
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) {x : E} (hx : x ∈ U) :
    fderiv ℝ (f - g) x = fderiv ℝ f x - fderiv ℝ g x ∧
      fderiv ℝ (fderiv ℝ (f - g)) x = fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have hd : ∀ {k : E → F}, ContDiffOn ℝ 2 k U → ∀ y ∈ U, DifferentiableAt ℝ k y := fun hk y hy ↦
    (hk.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
  have hd2 : ∀ {k : E → F}, ContDiffOn ℝ 2 k U → DifferentiableAt ℝ (fderiv ℝ k) x := fun hk ↦
    ((hk.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have h1 : ∀ y ∈ U, fderiv ℝ (f - g) y = (fderiv ℝ f - fderiv ℝ g) y := fun y hy ↦
    fderiv_sub (hd hf y hy) (hd hg y hy)
  refine ⟨h1 x hx, ?_⟩
  rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h1).fderiv_eq]
  exact fderiv_sub (hd2 hf) (hd2 hg)

omit [NormedSpace ℝ F] in
/-- The increment of a difference is bounded by the increments. -/
theorem norm_sub_sub_sub_le_add {a b c d : F} {A B : ℝ} (h1 : ‖a - c‖ ≤ A) (h2 : ‖b - d‖ ≤ B) :
    ‖a - b - (c - d)‖ ≤ A + B := by
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- Two `C²` functions with a common Hölder bound `K` of the second derivatives, which differ by at
most `δ` on a ball, have close derivatives at the centre. -/
theorem exists_norm_fderiv_sub_le_of_holder {α K r η : ℝ} (hα : 0 < α) (hK : 0 ≤ K) (hr : 0 < r)
    (hη : 0 < η) : ∃ δ, 0 < δ ∧ ∀ (f g : E → F) (x : E) (U : Set E), IsOpen U →
      closedBall x r ⊆ U → ContDiffOn ℝ 2 f U → ContDiffOn ℝ 2 g U →
      (∀ y ∈ closedBall x r,
        ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x‖ ≤ K * ‖y - x‖ ^ α) →
      (∀ y ∈ closedBall x r,
        ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x‖ ≤ K * ‖y - x‖ ^ α) →
      (∀ y ∈ closedBall x r, ‖f y - g y‖ ≤ δ) →
      ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ η ∧
        ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x‖ ≤ η := by
  set m := min (r * η) (r ^ 2 * η) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  set ε := m / (2 * (2 * K * r ^ (2 + α) + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨C, hC, hint⟩ := exists_norm_fderiv_le_of_holder (E := E) (F := F) hα hε0
  refine ⟨m / (2 * C), by positivity, fun f g x U hU hrU hf hg hfK hgK hfg ↦ ?_⟩
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hfg2 := hf.sub hg
  have h1 := hint (f - g) x r (m / (2 * C)) (2 * K) hr (by positivity)
    (fun y hy ↦ (hfg2.contDiffAt (hU.mem_nhds (hrU hy))).differentiableAt two_ne_zero)
    (fun y hy ↦ ((hfg2.contDiffAt (hU.mem_nhds (hrU hy))).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero) hfg (fun y hy ↦ by
      rw [(fderiv_fderiv_sub_of_isOpen hU hf hg (hrU hy)).2,
        (fderiv_fderiv_sub_of_isOpen hU hf hg (hrU hx)).2]
      refine (norm_sub_sub_sub_le_add (F := E →L[ℝ] E →L[ℝ] F) (hfK y hy) (hgK y hy)).trans_eq ?_
      ring)
  have h2 : C * (m / (2 * C)) + ε * (2 * K * r ^ (2 + α)) ≤ m := by
    have h3 : C * (m / (2 * C)) = m / 2 := by field_simp
    have h4 : ε * (2 * K * r ^ (2 + α)) ≤ m / 2 := by
      have h5 : 0 ≤ 2 * K * r ^ (2 + α) := by positivity
      rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith
  rw [(fderiv_fderiv_sub_of_isOpen hU hf hg (hrU hx)).1,
    (fderiv_fderiv_sub_of_isOpen hU hf hg (hrU hx)).2] at h1
  constructor
  · exact le_of_mul_le_mul_left ((h1.1.trans h2).trans (min_le_left _ _)) hr
  · exact le_of_mul_le_mul_left ((h1.2.trans h2).trans (min_le_right _ _)) (by positivity)

/-- A sequence of functions with values in a complete space which is uniformly Cauchy on a set
converges uniformly there. -/
theorem _root_.UniformCauchySeqOn.exists_tendstoUniformlyOn {X Y : Type*} [UniformSpace Y]
    [CompleteSpace Y] {g : ℕ → X → Y} {V : Set X} (h : UniformCauchySeqOn g atTop V) :
    ∃ G' : X → Y, TendstoUniformlyOn g G' atTop V := by
  have h2 (x : X) : ∃ y, x ∈ V → Tendsto (fun n ↦ g n x) atTop (𝓝 y) := by
    by_cases hx : x ∈ V
    · exact (cauchySeq_tendsto_of_complete (h.cauchySeq hx)).imp fun _ hy _ ↦ hy
    · exact ⟨g 0 x, fun h ↦ absurd h hx⟩
  choose G' hG' using h2
  exact ⟨G', h.tendstoUniformlyOn_of_tendsto hG'⟩

/-- A sequence of functions which is uniformly Cauchy on a set converges uniformly. -/
theorem exists_tendstoUniformlyOn_of_norm_sub_le {X G : Type*} [NormedAddCommGroup G]
    [CompleteSpace G] {g : ℕ → X → G} {V : Set X}
    (h : ∀ η, 0 < η → ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ V, ‖g n x - g m x‖ ≤ η) :
    ∃ G' : X → G, TendstoUniformlyOn g G' atTop V := by
  refine (Metric.uniformCauchySeqOn_iff.2 fun η hη ↦ ?_).exists_tendstoUniformlyOn
  obtain ⟨N, hN⟩ := h (η / 2) (half_pos hη)
  refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
  rw [dist_eq_norm]
  exact (hN m hm n hn x hx).trans_lt (half_lt_self hη)

/-- The limit of a uniformly convergent sequence with a common Hölder bound has the same bound. -/
theorem norm_sub_le_of_tendstoUniformlyOn {X G : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup G] {g : ℕ → X → G} {G' : X → G} {V : Set X} {α K : ℝ}
    (hg : ∀ n, ∀ y ∈ V, ∀ z ∈ V, ‖g n y - g n z‖ ≤ K * ‖y - z‖ ^ α)
    (hlim : TendstoUniformlyOn g G' atTop V) : ∀ y ∈ V, ∀ z ∈ V, ‖G' y - G' z‖ ≤ K * ‖y - z‖ ^ α :=
  fun y hy z hz ↦ le_of_tendsto ((hlim.tendsto_at hy).sub (hlim.tendsto_at hz)).norm
    (Eventually.of_forall fun n ↦ hg n y hy z hz)

/-- Uniform convergence of the functions and of the differentials gives the differential of the
limit. -/
theorem hasFDerivAt_of_tendstoUniformlyOn_fderiv {V : Set E} (hV : IsOpen V) {g : ℕ → E → F}
    {g₀ : E → F} {G₁ : E → E →L[ℝ] F} (hg : ∀ n, ∀ x ∈ V, DifferentiableAt ℝ (g n) x)
    (hlim : TendstoUniformlyOn g g₀ atTop V)
    (hlim1 : TendstoUniformlyOn (fun n ↦ fderiv ℝ (g n)) G₁ atTop V) :
    ∀ x ∈ V, HasFDerivAt g₀ (G₁ x) x := fun _ hx ↦
  hasFDerivAt_of_tendstoUniformlyOn hV hlim1 (fun n y hy ↦ (hg n y hy).hasFDerivAt)
    (fun _ hy ↦ hlim.tendsto_at hy) hx

/-- **Uniform limits of functions with equi-Hölder differentials.** Let `g n` be `C¹` on an open set
`U`, with `|Dg_n(y) − Dg_n(z)| ≤ K |y − z|^α` on `U`, and let `g n → g` uniformly on `U`. Then on
every open set `V` with positive distance to the complement of `U` the limit is `C¹` with the same
Hölder bound, and `Dg_n → Dg` uniformly. -/
theorem contDiffOn_one_of_tendstoUniformlyOn [CompleteSpace F] {α K r : ℝ} (hα : 0 < α)
    (hK : 0 ≤ K) (hr : 0 < r) {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : ∀ x ∈ V, closedBall x r ⊆ U) {g : ℕ → E → F} {g₀ : E → F}
    (hg : ∀ n, ContDiffOn ℝ 1 (g n) U)
    (hgK : ∀ n, ∀ y ∈ U, ∀ z ∈ U, ‖fderiv ℝ (g n) y - fderiv ℝ (g n) z‖ ≤ K * ‖y - z‖ ^ α)
    (hlim : TendstoUniformlyOn g g₀ atTop U) :
    ContDiffOn ℝ 1 g₀ V ∧
      (∀ y ∈ V, ∀ z ∈ V, ‖fderiv ℝ g₀ y - fderiv ℝ g₀ z‖ ≤ K * ‖y - z‖ ^ α) ∧
      TendstoUniformlyOn (fun n ↦ fderiv ℝ (g n)) (fderiv ℝ g₀) atTop V := by
  have hsub : V ⊆ U := fun x hx ↦ hVU x hx (mem_closedBall_self hr.le)
  have hd : ∀ n, ∀ y ∈ U, DifferentiableAt ℝ (g n) y := fun n y hy ↦
    ((hg n).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hcau : ∀ η, 0 < η → ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ V,
      ‖fderiv ℝ (g n) x - fderiv ℝ (g m) x‖ ≤ η := fun η hη ↦ by
    -- the radius `s` with `2 K s^α ≤ η/2`
    obtain ⟨s, hs0, hsr, hs⟩ : ∃ s, 0 < s ∧ s ≤ r ∧ 2 * K * s ^ α ≤ η / 2 := by
      have h1 : Tendsto (fun s : ℝ ↦ 2 * K * s ^ α) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun s : ℝ ↦ s ^ α) (𝓝 0) (𝓝 0) := tendsto_id.rpow_const_nhds_zero hα
        simpa using (h2.mono_left nhdsWithin_le_nhds).const_mul (2 * K)
      obtain ⟨s, h3, h4⟩ := ((h1.eventually_lt_const (half_pos hη)).and
        (Ioo_mem_nhdsGT hr)).exists
      exact ⟨s, h4.1, h4.2.le, h3.le⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 hlim (s * η / 8) (by positivity))
    refine ⟨N, fun n hn m hm x hx ↦ ?_⟩
    have hsU : closedBall x s ⊆ U := (closedBall_subset_closedBall hsr).trans (hVU x hx)
    have hsub' : ∀ y ∈ U, fderiv ℝ (g n - g m) y = fderiv ℝ (g n) y - fderiv ℝ (g m) y :=
      fun y hy ↦ fderiv_sub (hd n y hy) (hd m y hy)
    rw [← hsub' x (hsub hx)]
    refine (norm_fderiv_le_of_norm_fderiv_sub_le hs0
      (fun y hy ↦ (hd n y (hsU hy)).sub (hd m y (hsU hy))) (S := s * η / 4) (fun y hy ↦ ?_)
      (ω := 2 * K * s ^ α) fun y hy ↦ ?_).trans ?_
    · rw [Pi.sub_apply, ← dist_eq_norm]
      linarith [dist_triangle_left (g n y) (g m y) (g₀ y), hN n hn y (hsU hy), hN m hm y (hsU hy)]
    · rw [hsub' y (hsU hy), hsub' x (hsub hx)]
      have h1 : ‖y - x‖ ^ α ≤ s ^ α := by
        gcongr
        exact mem_closedBall_iff_norm.1 hy
      refine (norm_sub_sub_sub_le_add (hgK n y (hsU hy) x (hsub hx))
        (hgK m y (hsU hy) x (hsub hx))).trans ?_
      nlinarith
    · have h1 : 2 * (s * η / 4) / s = η / 2 := by
        field_simp
        ring
      linarith
  obtain ⟨G₁, hG₁⟩ := exists_tendstoUniformlyOn_of_norm_sub_le (g := fun n ↦ fderiv ℝ (g n)) hcau
  have hd1 := hasFDerivAt_of_tendstoUniformlyOn_fderiv hV (fun n x hx ↦ hd n x (hsub hx))
    (hlim.mono hsub) hG₁
  have he1 : EqOn G₁ (fderiv ℝ g₀) V := fun x hx ↦ (hd1 x hx).fderiv.symm
  refine ⟨?_, fun y hy z hz ↦ ?_, hG₁.congr_right he1⟩
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine contDiffOn_zero.2 (ContinuousOn.congr (hG₁.continuousOn (Frequently.of_forall
      fun n ↦ ?_)) he1.symm)
    exact ((hg n).continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
  · rw [← he1 hy, ← he1 hz]
    exact norm_sub_le_of_tendstoUniformlyOn
      (fun n y hy z hz ↦ hgK n y (hsub hy) z (hsub hz)) hG₁ y hy z hz

/-- A function with a continuously differentiable differential on an open set is `C²`. -/
theorem contDiffOn_two_of_hasFDerivAt {V : Set E} (hV : IsOpen V) {g₀ : E → F}
    {G₁ : E → E →L[ℝ] F} {G₂ : E → E →L[ℝ] E →L[ℝ] F} (hd1 : ∀ x ∈ V, HasFDerivAt g₀ (G₁ x) x)
    (hd2 : ∀ x ∈ V, HasFDerivAt G₁ (G₂ x) x) (hcont : ContinuousOn G₂ V) :
    ContDiffOn ℝ 2 g₀ V ∧ EqOn G₁ (fderiv ℝ g₀) V ∧ EqOn G₂ (fderiv ℝ (fderiv ℝ g₀)) V := by
  have he1 : EqOn G₁ (fderiv ℝ g₀) V := fun x hx ↦ (hd1 x hx).fderiv.symm
  refine ⟨?_, he1, fun x hx ↦ ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr (f := G₁) ?_ fun x hx ↦ (he1 hx).symm
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun x hx ↦ (hd2 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.2 (hcont.congr fun x hx ↦ (hd2 x hx).fderiv)
  · rw [← (Filter.eventuallyEq_of_mem (hV.mem_nhds hx) he1).fderiv_eq, (hd2 x hx).fderiv]

/-- **Uniform limits of functions with equi-Hölder second derivatives.** Let `g n` be `C²` on an
open set `U`, with `|D²g_n(y) − D²g_n(z)| ≤ K |y − z|^α` on `U`, and let `g n → g` uniformly on `U`.
Then on every open set `V` with positive distance to the complement of `U` the limit is `C²` with
the same Hölder bound, and `Dg_n → Dg` and `D²g_n → D²g` uniformly. -/
theorem contDiffOn_two_of_tendstoUniformlyOn [CompleteSpace F] {α K r : ℝ} (hα : 0 < α)
    (hK : 0 ≤ K) (hr : 0 < r) {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : ∀ x ∈ V, closedBall x r ⊆ U) {g : ℕ → E → F} {g₀ : E → F}
    (hg : ∀ n, ContDiffOn ℝ 2 (g n) U)
    (hgK : ∀ n, ∀ y ∈ U, ∀ z ∈ U,
      ‖fderiv ℝ (fderiv ℝ (g n)) y - fderiv ℝ (fderiv ℝ (g n)) z‖ ≤ K * ‖y - z‖ ^ α)
    (hlim : TendstoUniformlyOn g g₀ atTop U) :
    ContDiffOn ℝ 2 g₀ V ∧
      (∀ y ∈ V, ∀ z ∈ V,
        ‖fderiv ℝ (fderiv ℝ g₀) y - fderiv ℝ (fderiv ℝ g₀) z‖ ≤ K * ‖y - z‖ ^ α) ∧
      TendstoUniformlyOn (fun n ↦ fderiv ℝ (g n)) (fderiv ℝ g₀) atTop V ∧
      TendstoUniformlyOn (fun n ↦ fderiv ℝ (fderiv ℝ (g n))) (fderiv ℝ (fderiv ℝ g₀)) atTop V := by
  have hsub : V ⊆ U := fun x hx ↦ hVU x hx (mem_closedBall_self hr.le)
  have hcau : ∀ η, 0 < η → ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ V,
      ‖fderiv ℝ (g n) x - fderiv ℝ (g m) x‖ ≤ η ∧
        ‖fderiv ℝ (fderiv ℝ (g n)) x - fderiv ℝ (fderiv ℝ (g m)) x‖ ≤ η := fun η hη ↦ by
    obtain ⟨δ, hδ, h⟩ := exists_norm_fderiv_sub_le_of_holder (E := E) (F := F) hα hK hr hη
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hlim _ (half_pos hδ))
    refine ⟨N, fun n hn m hm x hx ↦ h (g n) (g m) x U hU (hVU x hx) (hg n) (hg m)
      (fun y hy ↦ hgK n y (hVU x hx hy) x (hsub hx)) (fun y hy ↦ hgK m y (hVU x hx hy) x (hsub hx))
      fun y hy ↦ ?_⟩
    rw [← dist_eq_norm]
    linarith [dist_triangle_left (g n y) (g m y) (g₀ y), hN n hn y (hVU x hx hy),
      hN m hm y (hVU x hx hy)]
  obtain ⟨G₁, hG₁⟩ := exists_tendstoUniformlyOn_of_norm_sub_le (g := fun n ↦ fderiv ℝ (g n))
    fun η hη ↦ (hcau η hη).imp fun N hN n hn m hm x hx ↦ (hN n hn m hm x hx).1
  obtain ⟨G₂, hG₂⟩ := exists_tendstoUniformlyOn_of_norm_sub_le
    (g := fun n ↦ fderiv ℝ (fderiv ℝ (g n)))
    fun η hη ↦ (hcau η hη).imp fun N hN n hn m hm x hx ↦ (hN n hn m hm x hx).2
  have hdg : ∀ n, ∀ x ∈ V, DifferentiableAt ℝ (g n) x := fun n x hx ↦
    ((hg n).contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt two_ne_zero
  have hdg2 : ∀ n, ContDiffOn ℝ 1 (fderiv ℝ (g n)) U := fun n ↦
    (hg n).fderiv_of_isOpen hU (by norm_num)
  have hd1 := hasFDerivAt_of_tendstoUniformlyOn_fderiv hV hdg (hlim.mono hsub) hG₁
  have hd2 := hasFDerivAt_of_tendstoUniformlyOn_fderiv (F := E →L[ℝ] F) hV
    (fun n x hx ↦ ((hdg2 n).contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
    hG₁ hG₂
  have hcont : ContinuousOn G₂ V := hG₂.continuousOn (Frequently.of_forall fun n ↦
    ((hdg2 n).continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub)
  obtain ⟨h1, he1, he2⟩ := contDiffOn_two_of_hasFDerivAt hV hd1 hd2 hcont
  refine ⟨h1, fun y hy z hz ↦ ?_, hG₁.congr_right he1, hG₂.congr_right he2⟩
  rw [← he2 hy, ← he2 hz]
  exact norm_sub_le_of_tendstoUniformlyOn (G := E →L[ℝ] E →L[ℝ] F)
    (fun n y hy z hz ↦ hgK n y (hsub hy) z (hsub hz)) hG₂ y hy z hz

end PDEResLib
