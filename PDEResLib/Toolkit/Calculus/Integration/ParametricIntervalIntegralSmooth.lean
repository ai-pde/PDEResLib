import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import PDEResLib.Toolkit.Calculus.SpaceTime.JointRegularitySlices

/-!
# Smoothness of parametric integrals over a compact interval

Let `E` be a proper real normed space, `U ⊆ E` open and `F : E × ℝ → G` an integrand which is
`Cⁿ` on `U × ℝ`. The parametric integral over a fixed compact interval

  `Φ(x) = ∫_a^b F(x, y) dy`

is `Cⁿ` on `U`, and its derivatives are obtained by differentiating under the integral sign
("differentiation under a finite integral": on every compact subset of `U` the integrand and all
its `x`-derivatives are continuous, hence uniformly bounded for `y ∈ [a, b]`). Main results:

* `ParametricIntervalIntegral.continuousOn_intervalIntegral` — `Φ` is continuous on `U` when `F`
  is continuous on `U × ℝ`;
* `ParametricIntervalIntegral.hasFDerivAt_intervalIntegral` — for `F ∈ C¹(U × ℝ)`,
  `DΦ(x₀) = ∫_a^b ∂ₓF(x₀, y) dy` (with `∂ₓF(p) = DF(p) ∘ inl`);
* `ParametricIntervalIntegral.contDiffOn_intervalIntegral` — `Φ ∈ Cⁿ(U)` for `F ∈ Cⁿ(U × ℝ)`
  (`n : ℕ`), and `contDiffOn_infty_intervalIntegral` for `n = ∞`;
* `ParametricIntervalIntegral.hasDerivAt_intervalIntegral`, `deriv_intervalIntegral` — the
  one-dimensional form `(d/dx) ∫_a^b F(x, y) dy = ∫_a^b ∂ₓF(x, y) dy` for `U ⊆ ℝ`;
* `ParametricIntervalIntegral.contDiffOn_deriv_slice` — the integrand `(x, y) ↦ ∂ₓF(x, y)` is
  again jointly `Cⁿ⁻¹`, so the rule can be iterated.
-/

open MeasureTheory Metric Filter Topology Set intervalIntegral
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ParametricIntervalIntegral

universe uE uG

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

section General

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {U : Set E} {F : E × ℝ → G} {x₀ : E} {a b : ℝ}

/-- A function continuous on `U × ℝ` is bounded on `closedBall x₀ ρ × [a, b]` for every closed
ball contained in `U`. -/
theorem exists_bound_closedBall_uIcc (hF : ContinuousOn F (U ×ˢ univ)) {ρ : ℝ}
    (hρ : closedBall x₀ ρ ⊆ U) (a b : ℝ) :
    ∃ M : ℝ, ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ uIcc a b, ‖F (x, y)‖ ≤ M := by
  have hK : IsCompact (closedBall x₀ ρ ×ˢ uIcc a b) :=
    (isCompact_closedBall x₀ ρ).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hF.mono (prod_mono hρ (subset_univ _)))
  exact ⟨M, fun x hx y hy => hM (x, y) ⟨hx, hy⟩⟩

/-- A closed ball around a point of an open set, contained in that set. -/
theorem exists_closedBall_subset (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall x₀ ρ ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  exact ⟨r / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩

/-- Slices `y ↦ F (x, y)` of a function continuous on `U × ℝ` are continuous for `x ∈ U`. -/
theorem continuous_slice_snd (hF : ContinuousOn F (U ×ˢ univ)) {x : E} (hx : x ∈ U) :
    Continuous fun y => F (x, y) := by
  rw [← continuousOn_univ]
  exact hF.comp (continuousOn_const.prodMk continuousOn_id) fun y _ => ⟨hx, trivial⟩

/-- **Continuity of a parametric interval integral** at a point of `U`. -/
theorem continuousAt_intervalIntegral (hU : IsOpen U) (hF : ContinuousOn F (U ×ˢ univ))
    (hx₀ : x₀ ∈ U) (a b : ℝ) :
    ContinuousAt (fun x => ∫ y in a..b, F (x, y)) x₀ := by
  obtain ⟨ρ, hρ, hρU⟩ := exists_closedBall_subset hU hx₀
  obtain ⟨M, hM⟩ := exists_bound_closedBall_uIcc hF hρU a b
  have hball : ball x₀ ρ ∈ 𝓝 x₀ := ball_mem_nhds x₀ hρ
  refine continuousAt_of_dominated_interval (bound := fun _ => M) ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact (continuous_slice_snd hF hx).aestronglyMeasurable
  · filter_upwards [hball] with x hx
    exact Eventually.of_forall fun y hy =>
      hM x (ball_subset_closedBall hx) y (uIoc_subset_uIcc hy)
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun y _ => ?_
    have : ContinuousOn (fun x => F (x, y)) U :=
      hF.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, trivial⟩
    exact this.continuousAt (hU.mem_nhds hx₀)

/-- **Continuity of a parametric interval integral** on `U`. -/
theorem continuousOn_intervalIntegral (hU : IsOpen U) (hF : ContinuousOn F (U ×ˢ univ))
    (a b : ℝ) : ContinuousOn (fun x => ∫ y in a..b, F (x, y)) U :=
  fun _ hx => (continuousAt_intervalIntegral hU hF hx a b).continuousWithinAt

/-- The partial derivative in the parameter, `∂ₓF(p) = DF(p) ∘ inl`. -/
theorem hasFDerivAt_slice_fst (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ)) {x : E}
    (hx : x ∈ U) (y : ℝ) :
    HasFDerivAt (fun x => F (x, y))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  have hd : HasFDerivAt F (fderiv ℝ F (x, y)) (x, y) :=
    ((hF.differentiableOn one_ne_zero).differentiableAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).hasFDerivAt
  exact hd.comp x (hasFDerivAt_prodMk_left x y)

/-- The partial derivative `p ↦ DF(p) ∘ inl` of a `Cⁿ⁺¹` integrand is jointly `Cⁿ` on `U × ℝ`. -/
theorem contDiffOn_fderiv_comp_inl (hU : IsOpen U) {n : ℕ}
    (hF : ContDiffOn ℝ (n + 1) F (U ×ˢ univ)) :
    ContDiffOn ℝ n (fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ))
      (U ×ˢ univ) :=
  (hF.fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).clm_comp contDiffOn_const

/-- **Differentiation under the integral sign** over a compact interval: for `F ∈ C¹(U × ℝ)`,
`D_x ∫_a^b F(x, y) dy = ∫_a^b ∂ₓF(x₀, y) dy` at every `x₀ ∈ U`. -/
theorem hasFDerivAt_intervalIntegral (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hx₀ : x₀ ∈ U) (a b : ℝ) :
    HasFDerivAt (fun x => ∫ y in a..b, F (x, y))
      (∫ y in a..b, (fderiv ℝ F (x₀, y)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  set Φ : E × ℝ → E →L[ℝ] G := fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
    with hΦ
  have hΦc : ContinuousOn Φ (U ×ˢ univ) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).clm_comp continuousOn_const
  obtain ⟨ρ, hρ, hρU⟩ := exists_closedBall_subset hU hx₀
  obtain ⟨M, hM⟩ := exists_bound_closedBall_uIcc hΦc hρU a b
  have hball : ball x₀ ρ ∈ 𝓝 x₀ := ball_mem_nhds x₀ hρ
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y => F (x, y)) (F' := fun x y => Φ (x, y)) (bound := fun _ => M) hball
    ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact (continuous_slice_snd hF.continuousOn hx).aestronglyMeasurable
  · exact (continuous_slice_snd hF.continuousOn hx₀).intervalIntegrable a b
  · exact (continuous_slice_snd hΦc hx₀).aestronglyMeasurable
  · exact Eventually.of_forall fun y hy x hx =>
      hM x (ball_subset_closedBall hx) y (uIoc_subset_uIcc hy)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun y _ x hx =>
      hasFDerivAt_slice_fst hU hF (hρU (ball_subset_closedBall hx)) y

/-- The parametric integral of a `C¹` integrand is differentiable on `U`. -/
theorem differentiableOn_intervalIntegral (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (a b : ℝ) : DifferentiableOn ℝ (fun x => ∫ y in a..b, F (x, y)) U :=
  fun _ hx => (hasFDerivAt_intervalIntegral hU hF hx a b).differentiableAt.differentiableWithinAt

end General

section Smooth

variable {U : Set E} {a b : ℝ}

/-- Induction engine for `Cⁿ` regularity, quantified over the target space so that the induction
closes (differentiating produces an integrand with values in `E →L[ℝ] G`). -/
theorem contDiffOn_intervalIntegral_aux (hU : IsOpen U) (a b : ℝ) (n : ℕ) :
    ∀ (G : Type (max uE uG)) [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E × ℝ → G),
      ContDiffOn ℝ n F (U ×ˢ univ) → ContDiffOn ℝ n (fun x => ∫ y in a..b, F (x, y)) U := by
  induction n with
  | zero =>
    intro G _ _ F hF
    rw [Nat.cast_zero, contDiffOn_zero] at hF ⊢
    exact continuousOn_intervalIntegral hU hF a b
  | succ n ih =>
    intro G _ _ F hF
    have hF1 : ContDiffOn ℝ 1 F (U ×ˢ univ) := hF.of_le (by exact_mod_cast Nat.le_add_left 1 n : (1 : WithTop ℕ∞) ≤ (n + 1 : ℕ))
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨differentiableOn_intervalIntegral hU hF1 a b, fun h => ?_, ?_⟩
    · exact absurd h (by simp)
    · have hint := ih (E →L[ℝ] G) (fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ))
        (contDiffOn_fderiv_comp_inl hU (by exact_mod_cast hF))
      refine hint.congr fun x hx => ?_
      exact (hasFDerivAt_intervalIntegral hU hF1 hx a b).fderiv

/-- **`Cⁿ` regularity of a parametric interval integral**: if `F ∈ Cⁿ(U × ℝ)` then
`x ↦ ∫_a^b F(x, y) dy` is `Cⁿ` on `U`. -/
theorem contDiffOn_intervalIntegral {G : Type (max uE uG)} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (hU : IsOpen U) {n : ℕ} {F : E × ℝ → G}
    (hF : ContDiffOn ℝ n F (U ×ˢ univ)) (a b : ℝ) :
    ContDiffOn ℝ n (fun x => ∫ y in a..b, F (x, y)) U :=
  contDiffOn_intervalIntegral_aux hU a b n G F hF

/-- **`C^∞` regularity of a parametric interval integral**: if `F ∈ C^∞(U × ℝ)` then
`x ↦ ∫_a^b F(x, y) dy` is `C^∞` on `U`. -/
theorem contDiffOn_infty_intervalIntegral {G : Type (max uE uG)} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (hU : IsOpen U) {F : E × ℝ → G}
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun x => ∫ y in a..b, F (x, y)) U :=
  contDiffOn_infty.mpr fun n => contDiffOn_intervalIntegral hU (contDiffOn_infty.mp hF n) a b

end Smooth

section OneDimensional

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {U : Set ℝ} {F : ℝ × ℝ → G} {x₀ : ℝ} {a b : ℝ}

/-- The `x`-slice derivative of a `C¹` function on `U × ℝ` equals `DF(x, y)(1, 0)`. -/
theorem deriv_slice_fst_eq (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ)) {x : ℝ}
    (hx : x ∈ U) (y : ℝ) :
    deriv (fun x => F (x, y)) x = fderiv ℝ F (x, y) ((1 : ℝ), (0 : ℝ)) := by
  have hd : HasFDerivAt F (fderiv ℝ F (x, y)) (x, y) :=
    ((hF.differentiableOn one_ne_zero).differentiableAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).hasFDerivAt
  have hl : HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (hd.comp_hasDerivAt x hl).deriv

/-- The slice derivative `(x, y) ↦ ∂ₓF(x, y)` of a `Cⁿ⁺¹` integrand is jointly `Cⁿ` on `U × ℝ`;
this lets the differentiation rule be iterated. -/
theorem contDiffOn_deriv_slice (hU : IsOpen U) {n : ℕ} (hF : ContDiffOn ℝ (n + 1) F (U ×ˢ univ)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => deriv (fun x => F (x, p.2)) p.1) (U ×ˢ univ) := by
  have h1 : ContDiffOn ℝ 1 F (U ×ˢ univ) :=
    hF.of_le (by exact_mod_cast Nat.le_add_left 1 n : (1 : WithTop ℕ∞) ≤ (n + 1 : ℕ))
  have h : ContDiffOn ℝ n (fun p : ℝ × ℝ => fderiv ℝ F p ((1 : ℝ), (0 : ℝ))) (U ×ˢ univ) :=
    (hF.fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).clm_apply contDiffOn_const
  exact h.congr fun p hp => deriv_slice_fst_eq hU h1 hp.1 p.2

/-- **Derivative under the integral sign** (one real parameter): for `F ∈ C¹(U × ℝ)`, `U ⊆ ℝ`
open and `x₀ ∈ U`, `(d/dx) ∫_a^b F(x, y) dy = ∫_a^b ∂ₓF(x₀, y) dy` at `x₀`. -/
theorem hasDerivAt_intervalIntegral (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hx₀ : x₀ ∈ U) (a b : ℝ) :
    HasDerivAt (fun x => ∫ y in a..b, F (x, y))
      (∫ y in a..b, deriv (fun x => F (x, y)) x₀) x₀ := by
  have h := (hasFDerivAt_intervalIntegral hU hF hx₀ a b).hasDerivAt
  have hΦc : ContinuousOn (fun p : ℝ × ℝ => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))
      (U ×ˢ univ) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).clm_comp continuousOn_const
  have hint : IntervalIntegrable
      (fun y => (fderiv ℝ F (x₀, y)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) volume a b :=
    (continuous_slice_snd hΦc hx₀).intervalIntegrable a b
  rw [ContinuousLinearMap.intervalIntegral_apply hint] at h
  refine h.congr_deriv (integral_congr fun y _ => ?_)
  rw [deriv_slice_fst_eq hU hF hx₀ y]
  simp [ContinuousLinearMap.inl_apply]

/-- `(d/dx) ∫_a^b F(x, y) dy = ∫_a^b ∂ₓF(x, y) dy` on `U`. -/
theorem deriv_intervalIntegral (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hx₀ : x₀ ∈ U) (a b : ℝ) :
    deriv (fun x => ∫ y in a..b, F (x, y)) x₀ = ∫ y in a..b, deriv (fun x => F (x, y)) x₀ :=
  (hasDerivAt_intervalIntegral hU hF hx₀ a b).deriv

/-- **Second derivative under the integral sign** (one real parameter): for `F ∈ C²(U × ℝ)`,
`(d²/dx²) ∫_a^b F(x, y) dy = ∫_a^b ∂ₓ²F(x₀, y) dy` at `x₀ ∈ U`. -/
theorem deriv_deriv_intervalIntegral (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F (U ×ˢ univ))
    (hx₀ : x₀ ∈ U) (a b : ℝ) :
    deriv (fun x => deriv (fun x' => ∫ y in a..b, F (x', y)) x) x₀ =
      ∫ y in a..b, deriv (fun x => deriv (fun x' => F (x', y)) x) x₀ := by
  have hF1 : ContDiffOn ℝ 1 F (U ×ˢ univ) := hF.of_le (by norm_num)
  have hF' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => deriv (fun x => F (x, p.2)) p.1) (U ×ˢ univ) :=
    contDiffOn_deriv_slice hU (n := 1) (by exact_mod_cast hF)
  have hev : (fun x => deriv (fun x' => ∫ y in a..b, F (x', y)) x) =ᶠ[𝓝 x₀]
      fun x => ∫ y in a..b, deriv (fun x' => F (x', y)) x := by
    filter_upwards [hU.mem_nhds hx₀] with x hx
    exact deriv_intervalIntegral hU hF1 hx a b
  rw [hev.deriv_eq]
  exact deriv_intervalIntegral hU hF' hx₀ a b

end OneDimensional

section ContinuousWeight

variable {U : Set ℝ} {x₀ a b : ℝ}

/-- **Differentiation under the integral sign with a merely continuous weight.** If `F(x, s)` has
`x`-derivative `F'(x, s)` for `x ∈ U` (open) and both `F` and `F'` are jointly continuous on
`U × ℝ`, then for every `g` continuous on `[a, b]`,

  `(d/dx) ∫_a^b F(x, s) g(s) ds = ∫_a^b F'(x₀, s) g(s) ds`  at `x₀ ∈ U`

(domination by `sup |F'| · sup |g|` on a closed ball times `[a, b]`). No regularity of `g` beyond
continuity is needed, in contrast to `hasDerivAt_intervalIntegral`. -/
theorem hasDerivAt_intervalIntegral_mul_of_continuousOn (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    {F F' : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (U ×ˢ univ))
    (hF' : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (U ×ˢ univ))
    (hd : ∀ x ∈ U, ∀ s, HasDerivAt (fun x => F x s) (F' x s) x)
    {g : ℝ → ℝ} (hg : ContinuousOn g (uIcc a b)) :
    HasDerivAt (fun x => ∫ s in a..b, F x s * g s) (∫ s in a..b, F' x₀ s * g s) x₀ := by
  obtain ⟨ρ, hρ, hρU⟩ := exists_closedBall_subset hU hx₀
  obtain ⟨M, hM⟩ := exists_bound_closedBall_uIcc (F := fun p : ℝ × ℝ => F' p.1 p.2) hF' hρU a b
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg
  have hball : ball x₀ ρ ∈ 𝓝 x₀ := ball_mem_nhds x₀ hρ
  have hslice : ∀ x ∈ U, ContinuousOn (fun s => F x s * g s) (uIcc a b) := fun x hx =>
    (continuous_slice_snd (F := fun p : ℝ × ℝ => F p.1 p.2) hF hx).continuousOn.mul hg
  have hslice' : ContinuousOn (fun s => F' x₀ s * g s) (uIcc a b) :=
    (continuous_slice_snd (F := fun p : ℝ × ℝ => F' p.1 p.2) hF' hx₀).continuousOn.mul hg
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x s => F x s * g s) (F' := fun x s => F' x s * g s) (bound := fun _ => M * C)
    hball ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact ((hslice x hx).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (hslice x₀ hx₀).intervalIntegrable
  · exact (hslice'.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun s hs x hx => ?_
    have h1 : ‖F' x s‖ ≤ M := hM x (ball_subset_closedBall hx) s (uIoc_subset_uIcc hs)
    have h2 : ‖g s‖ ≤ C := hC s (uIoc_subset_uIcc hs)
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun s _ x hx =>
      (hd x (hρU (ball_subset_closedBall hx)) s).mul_const (g s)

end ContinuousWeight

end ParametricIntervalIntegral
