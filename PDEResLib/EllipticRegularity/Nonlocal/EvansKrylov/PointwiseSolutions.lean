import PDEResLib.EllipticRegularity.Nonlocal.Boundary.StableKernel
import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.ConcaveOperator
import PDEResLib.EllipticRegularity.Nonlocal.Schauder.Interpolation

/-!
# Regular viscosity solutions are pointwise solutions

Let `u` be a viscosity solution of `inf_i (∫ δ(u, x, y) k_i(y) dy + f_i(x)) = 0` whose second
differences are locally bounded by `|y|^γ` with `γ > σ`. Then the integrals converge and the
equation holds at every point. No test function need exist at a given point; but the points where a
paraboloid touches the graph of `u` are dense, at these points the equation follows by testing on
small balls, and both sides are continuous.

## Main results

* `HasLocalSecondDiffBound`: the condition on the second differences.
* `exists_abs_secondDiff_le_mul_min`: it follows from bounds for third differences.
* `isPointwiseConcaveSol_of_viscosity`: viscosity solutions are pointwise solutions.
-/

open MeasureTheory Metric Set Filter Topology
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} {σ lam Lam F A α : ℝ} {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  {u : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- **Local bounds of the second differences** by `min(|y|^γ, 1)` with `γ > σ`, locally uniformly in
`Ω`. The exponent zero is written out so that the bound has the form used for integrability. -/
def HasLocalSecondDiffBound (σ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧ ∃ γ : ℝ, σ < γ ∧ ∃ M : ℝ, ∀ x ∈ ball x₀ r, ∀ y,
    |secondDiff u x y| ≤ M * min (‖y‖ ^ γ) (‖y‖ ^ (0 : ℝ))

/-- **Bounds of the second differences by third differences**, in the global form. -/
theorem exists_abs_secondDiff_le_mul_min (hσ0 : 0 < σ) (hσ : σ < 2) (hα : 0 < α) (hα1 : α < 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ γ : ℝ, σ < γ ∧ γ ≤ 2 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ) (x : E) (A N : ℝ), 0 ≤ A → 0 ≤ N →
      (∀ y, |u y| ≤ A) → (∀ y : E, ‖y‖ < ρ → ∀ z ∈ ball x (2 * ρ),
        |Δ_[y]^[3] u z| ≤ N * ‖y‖ ^ (σ + α)) →
      ∀ y : E, |secondDiff u x y| ≤ C * (A + N) * min (‖y‖ ^ γ) (‖y‖ ^ (0 : ℝ)) := by
  obtain ⟨κ, hκ, h⟩ := exists_abs_secondDiff_le_rpow (d := d) hα hα1
  obtain ⟨γ, hγσ, hγ2, -, h⟩ := h σ hσ0 hσ
  refine ⟨γ, hγσ, hγ2, 16 * (ρ ^ 2)⁻¹ + κ, by positivity, fun u x A N hA hN huA h3 y ↦ ?_⟩
  rw [Real.rpow_zero]
  have hγ0 : 0 < γ := hσ0.trans hγσ
  rcases lt_or_ge ‖y‖ ρ with hy | hy
  · rw [min_eq_left (Real.rpow_le_one (norm_nonneg y) (by linarith) hγ0.le)]
    refine (h u x A N ρ hA hN hρ hρ1 huA h3 y hy).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h1 : κ * N * ρ ^ (α / 2) ≤ κ * N :=
      mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hρ.le hρ1 (by positivity))
    have h2 : 0 ≤ 16 * (ρ ^ 2)⁻¹ * N + κ * A := by positivity
    linarith
  · have h1 : ρ ^ 2 ≤ min (‖y‖ ^ γ) 1 := by
      have h2 : ρ ^ 2 ≤ ρ ^ γ := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hγ2
      exact le_min (h2.trans (Real.rpow_le_rpow hρ.le hy hγ0.le)) (pow_le_one₀ hρ.le hρ1)
    calc _ ≤ 4 * A := abs_secondDiff_le_four_mul huA x y
      _ ≤ 16 * A * (ρ ^ 2)⁻¹ * ρ ^ 2 := by
        rw [inv_mul_cancel_right₀ (by positivity)]
        linarith
      _ ≤ (16 * (ρ ^ 2)⁻¹ + κ) * (A + N) * ρ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ 16 * (ρ ^ 2)⁻¹ * N + κ * (A + N) := by positivity
        linarith
      _ ≤ _ := by gcongr

/-- Local bounds of the third differences imply local bounds of the second differences. -/
theorem HasLocalSecondDiffBound.of_fwdDiff_three (hσ0 : 0 < σ) (hσ : σ < 2) (hα : 0 < α)
    (hα1 : α < 1) (huA : ∀ x, |u x| ≤ A) (h : ∀ x₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧ ∃ N : ℝ, ∀ y : E, ‖y‖ < r →
      ∀ z ∈ ball x₀ r, |Δ_[y]^[3] u z| ≤ N * ‖y‖ ^ (σ + α)) : HasLocalSecondDiffBound σ Ω u := by
  intro x₀ hx₀
  obtain ⟨r, hr, N, hN⟩ := h x₀ hx₀
  have hρ : 0 < min (r / 4) 1 := by positivity
  obtain ⟨γ, hγ, -, C, -, hC⟩ :=
    exists_abs_secondDiff_le_mul_min (d := d) hσ0 hσ hα hα1 hρ (min_le_right _ _)
  have h1 := min_le_left (r / 4) 1
  refine ⟨r / 2, by positivity, γ, hγ, C * (A + |N|), fun x hx y ↦
    hC u x A |N| ((abs_nonneg _).trans (huA 0)) (abs_nonneg N) huA (fun y hy z hz ↦ ?_) y⟩
  refine (hN y (by linarith) z ?_).trans
    (mul_le_mul_of_nonneg_right (le_abs_self N) (by positivity))
  rw [mem_ball] at hx hz ⊢
  linarith [dist_triangle z x x₀]

/-- Second differences with local bounds are integrable against the kernel. -/
theorem HasLocalSecondDiffBound.integrable (hd : 0 < d) (hσ0 : 0 < σ)
    (h : HasLocalSecondDiffBound σ Ω u) (hu : Continuous u) {x : E} (hx : x ∈ Ω) :
    Integrable fun y ↦ secondDiff u x y * nlKernel d σ y := by
  obtain ⟨r, hr, γ, hγ, M, hM⟩ := h x hx
  refine ((integrable_min_rpow_mul_nlKernel hd hσ0 hγ).const_mul M).mono'
    ((aestronglyMeasurable_secondDiff hu.aestronglyMeasurable x).mul
      (measurable_nlKernel σ).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (nlKernel_nonneg σ y), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM x (mem_ball_self hr) y) (nlKernel_nonneg σ y)

/-- The difference of the integrals of the second differences of two functions against a jump
kernel. -/
theorem IsJumpKernel.abs_integral_secondDiff_sub_le {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k)
    (hσ : σ ≤ 2) (hl : 0 ≤ lam) {v w : E → ℝ} {x x' : E} (hv : AEStronglyMeasurable v volume)
    (hw : AEStronglyMeasurable w volume)
    (hvi : Integrable fun y ↦ secondDiff v x y * nlKernel d σ y)
    (hwi : Integrable fun y ↦ secondDiff w x' y * nlKernel d σ y) :
    |(∫ y, secondDiff v x y * k y) - ∫ y, secondDiff w x' y * k y| ≤
      (2 - σ) * Lam * ∫ y, |secondDiff v x y - secondDiff w x' y| * nlKernel d σ y := by
  rw [← integral_sub (hk.integrable_secondDiff_mul hσ hl hv hvi)
    (hk.integrable_secondDiff_mul hσ hl hw hwi)]
  simp only [← sub_mul]
  exact hk.abs_integral_secondDiff_mul_le hσ hl
    ((hvi.sub hwi).congr (.of_forall fun y ↦ (sub_mul _ _ _).symm))

/-- The integrals of the second differences are continuous in the position, uniformly for all jump
kernels. -/
theorem HasLocalSecondDiffBound.eventually_abs_sub_le (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (h : HasLocalSecondDiffBound σ Ω u) (hu : Continuous u) (hΩ : IsOpen Ω) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 x₀, ∀ k : E → ℝ, IsJumpKernel σ lam Lam k →
      |(∫ y, secondDiff u x y * k y) - ∫ y, secondDiff u x₀ y * k y| ≤ η := by
  obtain ⟨r, hr, γ, hγ, M, hM⟩ := h x₀ hx₀
  have h1 : Tendsto (fun x ↦ (2 - σ) * Lam * ∫ y, |secondDiff u x y - secondDiff u x₀ y| *
      nlKernel d σ y) (𝓝 x₀) (𝓝 ((2 - σ) * Lam * ∫ _ : E, (0 : ℝ))) := by
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ 2 * M * (min (‖y‖ ^ γ) (‖y‖ ^ (0 : ℝ)) * nlKernel d σ y)) (.of_forall fun x ↦ ?_) ?_
      ((integrable_min_rpow_mul_nlKernel hd hσ0 hγ).const_mul _) (.of_forall fun y ↦ ?_))
    · exact (((aestronglyMeasurable_secondDiff hu.aestronglyMeasurable x).sub
        (aestronglyMeasurable_secondDiff hu.aestronglyMeasurable x₀)).norm).mul
          (measurable_nlKernel σ).aestronglyMeasurable
    · filter_upwards [ball_mem_nhds x₀ hr] with x hx
      refine .of_forall fun y ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg (nlKernel_nonneg σ y),
        ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ y)
      linarith [abs_sub (secondDiff u x y) (secondDiff u x₀ y), hM x hx y,
        hM x₀ (mem_ball_self hr) y]
    · have h2 : Continuous fun x ↦ |secondDiff u x y - secondDiff u x₀ y| * nlKernel d σ y := by
        simp only [secondDiff]
        fun_prop
      simpa using h2.tendsto x₀
  rw [integral_zero, mul_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds hη), hΩ.mem_nhds hx₀] with x hx hxΩ k hk
  have hi := h.integrable hd hσ0 hu hxΩ
  have hi₀ := h.integrable hd hσ0 hu hx₀
  exact (hk.abs_integral_secondDiff_sub_le hσ.le hl hu.aestronglyMeasurable hu.aestronglyMeasurable
    hi hi₀).trans hx

/-- Integrals of integrable functions over small balls tend to zero. -/
theorem tendsto_setIntegral_ball_zero (hd : 0 < d) {h : E → ℝ} (hh : Integrable h) :
    Tendsto (fun s ↦ ∫ y in ball (0 : E) s, h y) (𝓝[>] 0) (𝓝 0) := by
  refine hh.tendsto_setIntegral_nhds_zero ?_
  have h1 : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (s ^ d) * volume (ball (0 : E) 1)) (𝓝[>] 0)
      (𝓝 0) := by
    have h2 : Continuous fun s : ℝ ↦ ENNReal.ofReal (s ^ d) :=
      ENNReal.continuous_ofReal.comp (continuous_pow d)
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [zero_pow hd.ne', ENNReal.ofReal_zero] at h3
    simpa using ENNReal.Tendsto.mul_const h3 (.inr measure_ball_lt_top.ne)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h2 := Measure.addHaar_ball_of_pos (volume : Measure E) 0 hs
  rw [finrank_euclideanSpace_fin] at h2
  exact h2.symm

open Classical in
/-- The second difference at `x` of a function modified in a small ball around `x`, by a function
with the same value at `x`. -/
private theorem secondDiff_piecewise_ball_sub {φ : E → ℝ} {x : E} (hφx : φ x = u x) {r s : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (y : E) :
    secondDiff ((ball x s).piecewise φ u) x y - secondDiff u x y =
      (ball (0 : E) s).indicator
        (fun y ↦ secondDiff ((ball x r).piecewise φ u) x y - secondDiff u x y) y := by
  have m1 : x + y ∈ ball x s ↔ y ∈ ball (0 : E) s := by simp [dist_eq_norm]
  have m2 : x - y ∈ ball x s ↔ y ∈ ball (0 : E) s := by simp [dist_eq_norm]
  by_cases hy : y ∈ ball (0 : E) s
  · have h1 := ball_subset_ball hsr (m1.2 hy)
    have h2 := ball_subset_ball hsr (m2.2 hy)
    simp only [indicator_of_mem hy, secondDiff, piecewise_eq_of_mem _ _ _ (m1.2 hy),
      piecewise_eq_of_mem _ _ _ (m2.2 hy), piecewise_eq_of_mem _ _ _ h1,
      piecewise_eq_of_mem _ _ _ h2, piecewise_eq_of_mem _ _ _ (mem_ball_self hs),
      piecewise_eq_of_mem _ _ _ (mem_ball_self (hs.trans_le hsr))]
  · simp only [indicator_of_notMem hy, secondDiff, piecewise_eq_of_notMem _ _ _ (mt m1.1 hy),
      piecewise_eq_of_notMem _ _ _ (mt m2.1 hy), piecewise_eq_of_mem _ _ _ (mem_ball_self hs),
      hφx, sub_self]

open Classical in
/-- **Testing on small balls**: replacing `u` by a smooth function in a small ball around a point
where both agree changes the integrals of the second differences by a small amount, uniformly for
all jump kernels. -/
theorem exists_piecewise_ball_abs_sub_le (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hu : Continuous u) (huA : ∀ x, |u x| ≤ A) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) {x : E}
    (hφx : φ x = u x) (hi : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y) {r η : ℝ}
    (hr : 0 < r) (hη : 0 < η) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∀ k : E → ℝ, IsJumpKernel σ lam Lam k →
      |(∫ y, secondDiff ((ball x s).piecewise φ u) x y * k y) -
        ∫ y, secondDiff u x y * k y| ≤ η := by
  have huw : IntegrableWeighted σ u := integrableWeighted_of_abs_le hσ0 hu.aestronglyMeasurable huA
  have hT : ∀ s, 0 < s → IsNonlocalAdmissible σ ((ball x s).piecewise φ u) x := fun s hs ↦ by
    refine isNonlocalAdmissible_piecewise hσ0 huw isOpen_ball (mem_ball_self hs) hφ.contDiffOn ?_
    obtain ⟨M, hM⟩ := (isCompact_closedBall x s).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    exact ⟨M, fun y hy ↦ hM y (ball_subset_closedBall hy)⟩
  have hTi := fun s hs ↦ (hT s hs).integrable hd hσ0 hσ
  have hhi : Integrable fun y ↦
      |secondDiff ((ball x r).piecewise φ u) x y - secondDiff u x y| * nlKernel d σ y :=
    ((hTi r hr).sub hi).abs.congr (.of_forall fun y ↦ by
      simp only [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (nlKernel_nonneg σ y)])
  have hlim := (tendsto_setIntegral_ball_zero hd hhi).const_mul ((2 - σ) * Lam)
  rw [mul_zero] at hlim
  obtain ⟨s, hsη, hs0, hsr⟩ :=
    ((hlim.eventually (ge_mem_nhds hη)).and (Ioo_mem_nhdsGT hr)).exists
  refine ⟨s, hs0, hsr.le, fun k hk ↦ ?_⟩
  refine (hk.abs_integral_secondDiff_sub_le hσ.le hl (hT s hs0).weighted.aestronglyMeasurable
    hu.aestronglyMeasurable (hTi s hs0) hi).trans (le_trans (le_of_eq ?_) hsη)
  rw [← integral_indicator measurableSet_ball]
  congr 2 with y
  rw [secondDiff_piecewise_ball_sub hφx hs0 hsr.le]
  by_cases hy : y ∈ ball (0 : E) s
  · simp only [indicator_of_mem hy]
  · simp only [indicator_of_notMem hy, abs_zero, zero_mul]

/-- **Paraboloids touch the graph of a bounded function from above at points near every point.** -/
theorem exists_paraboloid_touch (hu : Continuous u) (huA : ∀ x, |u x| ≤ A) (x₀ : E) {r : ℝ}
    (hr : 0 < r) : ∃ x₁ ∈ ball x₀ r, ∃ φ : E → ℝ, ContDiff ℝ 2 φ ∧ φ x₁ = u x₁ ∧
      ∀ y ∈ ball x₀ r, u y ≤ φ y := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  set M : ℝ := (2 * A + 1) / r ^ 2
  have hMr : M * r ^ 2 = 2 * A + 1 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨x₁, hx₁, hmax⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
    ⟨x₀, mem_closedBall_self hr.le⟩
    (by fun_prop : ContinuousOn (fun y ↦ u y - M * ‖y - x₀‖ ^ 2) (closedBall x₀ r))
  have hmax' : ∀ y ∈ closedBall x₀ r, u y - M * ‖y - x₀‖ ^ 2 ≤ u x₁ - M * ‖x₁ - x₀‖ ^ 2 :=
    fun y hy ↦ hmax hy
  refine ⟨x₁, ?_, fun y ↦ M * ‖y - x₀‖ ^ 2 + (u x₁ - M * ‖x₁ - x₀‖ ^ 2),
    (contDiff_const.mul (contDiff_norm_sub_sq x₀)).add contDiff_const, by ring,
    fun y hy ↦ by linarith [hmax' y (ball_subset_closedBall hy)]⟩
  rw [mem_ball, dist_eq_norm]
  by_contra! hge
  have h1 : ‖x₁ - x₀‖ = r := le_antisymm (by rwa [← dist_eq_norm, ← mem_closedBall]) hge
  have h2 := hmax' x₀ (mem_closedBall_self hr.le)
  rw [h1, hMr, sub_self, norm_zero] at h2
  linarith [(abs_le.1 (huA x₀)).1, (abs_le.1 (huA x₁)).2]

/-- **Regular viscosity solutions of the concave equation are pointwise solutions.** -/
theorem isPointwiseConcaveSol_of_viscosity [Nonempty ι] (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hk : ∀ i, IsJumpKernel σ lam Lam (k i)) (hΩ : IsOpen Ω)
    (hb : ∀ x ∈ Ω, BddBelow (range fun i ↦ f i x))
    (hf : ∀ i, ∀ x ∈ Ω, ∀ x' ∈ Ω, |f i x - f i x'| ≤ F * ‖x - x'‖) (hu : Continuous u)
    (huA : ∀ x, |u x| ≤ A) (hreg : HasLocalSecondDiffBound σ Ω u)
    (hsol : IsNonlocalViscSol σ (concaveNonlocal k f) (fun _ ↦ 0) Ω u) :
    IsPointwiseConcaveSol σ k f Ω u := by
  classical
  obtain ⟨hsub, hsup⟩ := isNonlocalViscSol_iff.1 hsol
  have hi : ∀ x ∈ Ω, Integrable fun y ↦ secondDiff u x y * nlKernel d σ y :=
    fun x hx ↦ hreg.integrable hd hσ0 hu hx
  -- points near `x₀` at which the values of all operators are close to those at `x₀`
  have hnear : ∀ x₀ ∈ Ω, ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ Ω ∧ ∀ x ∈ ball x₀ r, ∀ i,
      |((∫ y, secondDiff u x y * k i y) + f i x) - ((∫ y, secondDiff u x₀ y * k i y) + f i x₀)| ≤
        2 * η := fun x₀ hx₀ η hη ↦ by
    have h1 : ∀ᶠ x in 𝓝 x₀, F * ‖x - x₀‖ ≤ η := by
      have h2 : Continuous fun x : E ↦ F * ‖x - x₀‖ := by fun_prop
      exact h2.tendsto x₀ |>.eventually (ge_mem_nhds (by simpa using hη))
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1
      ((hreg.eventually_abs_sub_le (Lam := Lam) hd hσ0 hσ hl hu hΩ hx₀ hη).and
        (h1.and (hΩ.mem_nhds hx₀)))
    refine ⟨r, hr, fun x hx ↦ (h3 x hx).2.2, fun x hx i ↦ ?_⟩
    obtain ⟨h4, h5, h6⟩ := h3 x hx
    have h7 := abs_le.1 (h4 (k i) (hk i))
    have h8 := abs_le.1 ((hf i x h6 x₀ hx₀).trans h5)
    rw [abs_le]
    constructor <;> linarith
  refine ⟨hi, fun x₀ hx₀ i ↦ ?_, fun x₀ hx₀ ε hε ↦ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r, hr, hrΩ, hclose⟩ := hnear x₀ hx₀ (ε / 3) (by positivity)
    obtain ⟨x₁, hx₁, φ, hφ, hφx, hle⟩ := exists_paraboloid_touch hu huA x₀ hr
    obtain ⟨t, ht, htr⟩ := Metric.isOpen_iff.1 isOpen_ball x₁ hx₁
    obtain ⟨s, hs, hst, hsm⟩ := exists_piecewise_ball_abs_sub_le (Lam := Lam) hd hσ0 hσ hl hu huA hφ
      hφx (hi x₁ (hrΩ hx₁)) ht (by positivity : 0 < ε / 3)
    have hsr : ball x₁ s ⊆ ball x₀ r := (ball_subset_ball hst).trans htr
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₁ s).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    have hM' : ∃ M, ∀ y ∈ ball x₁ s, |φ y| ≤ M := ⟨M, fun y hy ↦ hM y (ball_subset_closedBall hy)⟩
    have hT := isNonlocalAdmissible_piecewise hσ0 hsub.1 isOpen_ball (mem_ball_self hs)
      hφ.contDiffOn hM'
    have h1 := hsub.2.2 x₁ (hrΩ hx₁) (ball x₁ s) isOpen_ball (mem_ball_self hs) (hsr.trans hrΩ) φ
      hφ.contDiffOn hM' hφx fun y hy ↦ hle y (hsr hy)
    have h2 := h1.trans (ciInf_le (bddBelow_range_concaveNonlocal hσ.le hl hk (hb x₁ (hrΩ hx₁))
      (hT.integrable hd hσ0 hσ)) i)
    linarith [(abs_le.1 (hsm (k i) (hk i))).2, (abs_le.1 (hclose x₁ hx₁ i)).2]
  · obtain ⟨r, hr, hrΩ, hclose⟩ := hnear x₀ hx₀ (ε / 8) (by positivity)
    obtain ⟨x₁, hx₁, ψ, hψ, hψx, hle⟩ := exists_paraboloid_touch hu.neg
      (fun x ↦ (abs_neg _).le.trans (huA x)) x₀ hr
    obtain ⟨φ, hφ, hφx, hle'⟩ : ∃ φ : E → ℝ, ContDiff ℝ 2 φ ∧ φ x₁ = u x₁ ∧
        ∀ y ∈ ball x₀ r, φ y ≤ u y :=
      ⟨fun y ↦ -ψ y, hψ.neg, neg_eq_iff_eq_neg.2 hψx, fun y hy ↦ neg_le.1 (hle y hy)⟩
    obtain ⟨t, ht, htr⟩ := Metric.isOpen_iff.1 isOpen_ball x₁ hx₁
    obtain ⟨s, hs, hst, hsm⟩ := exists_piecewise_ball_abs_sub_le (Lam := Lam) hd hσ0 hσ hl hu huA hφ
      hφx (hi x₁ (hrΩ hx₁)) ht (by positivity : 0 < ε / 4)
    have hsr : ball x₁ s ⊆ ball x₀ r := (ball_subset_ball hst).trans htr
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₁ s).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    have h1 := hsup.2.2 x₁ (hrΩ hx₁) (ball x₁ s) isOpen_ball (mem_ball_self hs) (hsr.trans hrΩ) φ
      hφ.contDiffOn ⟨M, fun y hy ↦ hM y (ball_subset_closedBall hy)⟩ hφx
      fun y hy ↦ hle' y (hsr hy)
    obtain ⟨i, h2⟩ := exists_lt_of_ciInf_lt (h1.trans_lt (by positivity : 0 < ε / 4))
    exact ⟨i, by linarith [(abs_le.1 (hsm (k i) (hk i))).1, (abs_le.1 (hclose x₁ hx₁ i)).1]⟩

end EllipticRegularity
