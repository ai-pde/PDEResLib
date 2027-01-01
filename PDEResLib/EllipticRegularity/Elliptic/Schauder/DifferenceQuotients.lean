import PDEResLib.EllipticRegularity.Elliptic.Schauder.SecondOrder
import PDEResLib.Toolkit.Calculus.Differentiation.HolderLimits
import PDEResLib.Toolkit.FunctionSpaces.Holder.DifferenceQuotientLimits
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBoundPatching

/-!
# Differentiation of equations in non-divergence form

If the coefficients and the data of `tr(A D²u) + b·∇u + c u = f` are in `C^{1,α}_loc`, then every
directional derivative `∂_v u` of a `C²` solution is again `C^{2,α}_loc` and solves the
differentiated equation. The difference quotients of `u` solve the equation with data bounded in
`C^α`, the interior estimate bounds their second derivatives in `C^α`, and the bound passes to the
limit. Hence `D²u` is differentiable, and the equation can be differentiated.

## Main definitions

* `IsClassicalSolution U A b c f u`: `u` is `C²` on `U` and solves the equation there.
* `derivData A b c f u v`: the data of the equation for `∂_v u`.

## Main results

* `IsClassicalSolution.diffQuot`: the equation for the difference quotients.
* `IsClassicalSolution.contDiffHolderOn_two`: `u ∈ C^{2,α}_loc` for coefficients in `C^α_loc`.
* `IsClassicalSolution.fderiv_apply_of_contDiffOn`: the differentiated equation for solutions with
  a differentiable second differential.
* `IsClassicalSolution.fderiv_apply`: regularity and equation for the directional derivatives.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 6.4.
-/

open Set Metric Module Filter
open scoped Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {U V : Set (𝔼 d)} {α : ℝ} {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d}
  {c f u : (𝔼 d) → ℝ}

/-- **Classical solutions** of `tr(A D²u) + b·∇u + c u = f` on `U`. -/
structure IsClassicalSolution (U : Set (𝔼 d)) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d)
    (c f u : (𝔼 d) → ℝ) : Prop where
  /-- The solution is twice continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 2 u U
  /-- The equation holds at every point. -/
  equation : ∀ x ∈ U, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (b x) +
    c x * u x = f x

/-- Restriction to a smaller set. -/
theorem IsClassicalSolution.mono (h : IsClassicalSolution U A b c f u) (hVU : V ⊆ U) :
    IsClassicalSolution V A b c f u :=
  ⟨h.contDiffOn.mono hVU, fun x hx ↦ h.equation x (hVU hx)⟩

/-- The Hölder bound of the trace. -/
theorem HolderBound.hessianTrace {X : Type*} [PseudoMetricSpace X] {S : Set X} {M N : ℝ}
    {A : X → (𝔼 d) →L[ℝ] 𝔼 d} {B : X → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ}
    (hA : HolderBound α M A S) (hB : HolderBound α N B S) :
    HolderBound α (2 * (d * (M * N))) (fun x ↦ hessianTrace (A x) (B x)) S := by
  have h1 : ∀ i, ‖stdOrthonormalBasis ℝ (𝔼 d) i‖ = 1 := (stdOrthonormalBasis ℝ (𝔼 d)).norm_eq_one
  refine (HolderBound.sum Finset.univ fun i _ ↦ (hB.clm_apply_const
    (stdOrthonormalBasis ℝ (𝔼 d) i)).clm_apply (hA.clm_apply_const _)).mono subset_rfl ?_
  simp only [h1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_euclideanSpace_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The trace of two functions in `C^{k,α}_loc`. -/
theorem _root_.PDEResLib.ContDiffHolderOn.hessianTrace {k : ℕ} (hU : IsOpen U) (hα : 0 < α)
    (hα1 : α ≤ 1) {B : (𝔼 d) → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} (hA : ContDiffHolderOn k α A U)
    (hB : ContDiffHolderOn k α B U) :
    ContDiffHolderOn k α (fun x ↦ hessianTrace (A x) (B x)) U := by
  refine ContDiffHolderOn.sum hU Finset.univ fun i ↦ ?_
  set e := stdOrthonormalBasis ℝ (𝔼 d) i
  exact ContDiffHolderOn.bilin hU hα hα1 k (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] ℝ))
    (hB.clm_comp (ContinuousLinearMap.apply ℝ ((𝔼 d) →L[ℝ] ℝ) e) hU)
    (hA.clm_comp (ContinuousLinearMap.apply ℝ (𝔼 d) e) hU)

/-! ### Local bounds -/

/-- Hölder bounds at the scales `1` and `R ≤ 1`. -/
theorem mul_dist_rpow_le {M R : ℝ} (hM : 0 ≤ M) (hα : 0 ≤ α) (hR : 0 < R) (hR1 : R ≤ 1)
    (x y : 𝔼 d) : M * dist x y ^ α ≤ M * (‖x - y‖ / R) ^ α := by
  rw [dist_eq_norm]
  gcongr
  exact le_div_self (norm_nonneg _) hR hR1

/-- Hölder bounds and a lower bound of the matrix give normalized Schauder coefficients. -/
theorem isSchauderCoeff_of_holderBound {lam M R : ℝ} (hα : 0 ≤ α) (hR : 0 < R) (hR1 : R ≤ 1)
    (hlow : ∀ x ∈ U, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) (hA : HolderBound α M A U)
    (hb : HolderBound α M b U) (hc : HolderBound α M c U) :
    IsSchauderCoeff U α lam M M R A b c := by
  have hM := hA.nonneg
  have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
  have h1 := mul_dist_rpow_le (d := d) hM hα hR hR1
  exact ⟨hlow, hA.norm_le,
    fun x hx ↦ (mul_le_of_le_one_left (norm_nonneg _) hR1).trans (hb.norm_le x hx),
    fun x hx ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans (hc.norm_le x hx),
    fun x hx y hy ↦ (hA.norm_sub_le x hx y hy).trans (h1 x y),
    fun x hx y hy ↦ (mul_le_of_le_one_left (norm_nonneg _) hR1).trans
      ((hb.norm_sub_le x hx y hy).trans (h1 x y)),
    fun x hx y hy ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans
      ((hc.norm_sub_le x hx y hy).trans (h1 x y))⟩

/-- If `‖k(x)‖ ≤ K` and `‖k(x) − k(y)‖ ≤ K (|x − y|/R)^α` on `S`, then the norm of `k` in
`C^α(S)` is at most `K (1 + R^{-α})`. -/
theorem holderBound_of_norm_sub_le_div_rpow {X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] {S : Set X} {k : X → F} {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R)
    (h0 : ∀ x ∈ S, ‖k x‖ ≤ K)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, ‖k x - k y‖ ≤ K * (dist x y / R) ^ α) :
    HolderBound α (K * (1 + (1 / R) ^ α)) k S := by
  have hq : 0 ≤ (1 / R) ^ α := by positivity
  refine ⟨by positivity, fun x hx ↦ (h0 x hx).trans (le_mul_of_one_le_right hK (by linarith)),
    fun x hx y hy ↦ (h1 x hx y hy).trans ?_⟩
  rw [div_eq_mul_one_div, Real.mul_rpow dist_nonneg (by positivity), mul_comm (dist x y ^ α),
    ← mul_assoc]
  gcongr
  linarith

/-- **The interior estimate for families of solutions.** On a fixed ball and for fixed coefficients,
the `C^α` norm of `D²u` on the ball of half the radius is bounded by the maximum of `|u|` and the
`C^α` norm of the data. -/
theorem exists_hessian_holderBound (hα : 0 < α) (hα1 : α < 1) {lam M R : ℝ} (hlam : 0 < lam)
    {x₀ : 𝔼 d} (hR : 0 < R) (hR1 : R ≤ 1)
    (hlow : ∀ x ∈ ball x₀ R, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hA : HolderBound α M A (ball x₀ R)) (hb : HolderBound α M b (ball x₀ R))
    (hc : HolderBound α M c (ball x₀ R)) :
    ∃ C, 0 ≤ C ∧ ∀ (f u : (𝔼 d) → ℝ) (N : ℝ), IsClassicalSolution (ball x₀ R) A b c f u →
      HolderBound α N f (ball x₀ R) → (∀ x ∈ ball x₀ R, |u x| ≤ N) →
      HolderBound α (C * N) (fderiv ℝ (fderiv ℝ u)) (ball x₀ (R / 2)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, le_rfl, fun f u N _ _ _ ↦ ?_⟩
    have h1 : ∀ x, fderiv ℝ (fderiv ℝ u) x = 0 := fun x ↦ Subsingleton.elim _ _
    refine ⟨by simp, fun x _ ↦ by simp [h1], fun x _ y _ ↦ by simp [h1]⟩
  have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
  obtain ⟨C, hC, h⟩ := exists_hessian_holder_estimate ⟨d, hd⟩ hα hα1 hlam M hA.nonneg
  refine ⟨2 * C / R ^ 2 * (1 + (1 / R) ^ α), by positivity, fun f u N hu hf huN ↦ ?_⟩
  have hN := hf.nonneg
  obtain ⟨-, h2, h3⟩ := h x₀ R N N A b c f u hR
    (isSchauderCoeff_of_holderBound hα.le hR hR1 hlow hA hb hc) hu.contDiffOn hu.equation
    (fun x hx ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans (hf.norm_le x hx))
    (fun x hx y hy ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans
      ((hf.norm_sub_le x hx y hy).trans (mul_dist_rpow_le hN hα.le hR hR1 x y))) huN
  rw [show 2 * C / R ^ 2 * (1 + (1 / R) ^ α) * N = C * (N + N) / R ^ 2 * (1 + (1 / R) ^ α) by ring]
  refine holderBound_of_norm_sub_le_div_rpow (by positivity) hR
    (fun x hx ↦ (le_div_iff₀' (by positivity)).2 (h2 x hx)) fun x hx y hy ↦ ?_
  rw [dist_eq_norm, div_mul_eq_mul_div]
  exact (le_div_iff₀' (by positivity)).2 (h3 x hx y hy)

/-! ### Difference quotients -/

/-- For all small steps `t`, the segments from the points `x` of `B_{R/2}(x₀)` to `x + t v` lie in
`B_R(x₀)`. -/
theorem eventually_segment_subset_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}
    (hR : 0 < R) (x₀ v : E) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ ball x₀ (R / 2), ∀ s ∈ Icc (0 : ℝ) 1,
      x + s • t • v ∈ ball x₀ R := by
  have h : Tendsto (fun t : ℝ ↦ ‖t • v‖) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun t : ℝ ↦ ‖t • v‖).tendsto' 0 0 (by simp)
  filter_upwards [h.eventually_lt_const (half_pos hR)] with t ht x hx s hs
  have h1 : ‖s • t • v‖ ≤ ‖t • v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  refine ball_subset_ball' ?_ (add_mem_ball_iff_norm.2 (h1.trans_lt ht) : _ ∈ ball x (R / 2))
  linarith [mem_ball.1 hx]

/-- If the difference quotients of `k` in the direction `v` have the same Hölder bound on `T` for
all small steps, then the directional derivative `∂_v k` has this bound. -/
theorem holderBound_fderiv_apply_of_diffQuot {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : E → F} {T : Set E} {v : E} {K : ℝ}
    (hd : ∀ x ∈ T, DifferentiableAt ℝ k x)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℝ), HolderBound α K (diffQuot t v k) T) :
    HolderBound α K (fun x ↦ fderiv ℝ k x v) T := by
  obtain ⟨a, ha, hK⟩ := exists_seq_forall_of_frequently h.frequently
  exact HolderBound.of_tendsto hK fun x hx ↦
    ((hd x hx).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.comp ha

/-- Difference quotients commute with the differential, near every point `x` such that `x` and
`x + t v` are in the domain. -/
theorem fderiv_diffQuot_eventuallyEq (hu : ContDiffOn ℝ 1 u U) (hU : IsOpen U) {t : ℝ} {v x : 𝔼 d}
    (hx : x ∈ U) (hxt : x + t • v ∈ U) :
    fderiv ℝ (diffQuot t v u) =ᶠ[𝓝 x] diffQuot t v (fderiv ℝ u) := by
  have hd : ∀ y ∈ U, DifferentiableAt ℝ u y := fun y hy ↦
    (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have h1 : ContinuousAt (fun y : 𝔼 d ↦ y + t • v) x := by fun_prop
  filter_upwards [hU.mem_nhds hx, h1.preimage_mem_nhds (hU.mem_nhds hxt)] with y hy hy'
    using fderiv_diffQuot (hd _ hy') (hd _ hy)

/-- **The equation for the difference quotients.** -/
theorem IsClassicalSolution.diffQuot (h : IsClassicalSolution U A b c f u) (hU : IsOpen U)
    (hVU : V ⊆ U) {t : ℝ} {v : 𝔼 d} (hV : ∀ x ∈ V, x + t • v ∈ U) :
    IsClassicalSolution V A b c (fun x ↦ diffQuot t v f x -
      (hessianTrace (diffQuot t v A x) (fderiv ℝ (fderiv ℝ u) (x + t • v)) +
        fderiv ℝ u (x + t • v) (diffQuot t v b x) + diffQuot t v c x * u (x + t • v)))
      (diffQuot t v u) := by
  refine ⟨contDiffOn_diffQuot h.contDiffOn hVU hV, fun x hx ↦ ?_⟩
  have hd2 : ∀ y ∈ U, DifferentiableAt ℝ (fderiv ℝ u) y := fun y hy ↦
    ((h.contDiffOn.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have h1 := fderiv_diffQuot_eventuallyEq (h.contDiffOn.of_le one_le_two) hU (hVU hx) (hV x hx)
  have e1 := h.equation x (hVU hx)
  have e2 := h.equation _ (hV x hx)
  rw [h1.fderiv_eq, h1.eq_of_nhds,
    fderiv_diffQuot (F := (𝔼 d) →L[ℝ] ℝ) (hd2 _ (hV x hx)) (hd2 _ (hVU hx))]
  simp only [PDEResLib.diffQuot, hessianTrace, smul_apply, sub_apply, map_smul, map_sub,
    smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at e1 e2 ⊢
  rw [← e1, ← e2]
  ring

/-- The data of the equation for the directional derivative `∂_v u`. -/
def derivData (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ) (v x : 𝔼 d) :
    ℝ :=
  fderiv ℝ f x v - (hessianTrace (fderiv ℝ A x v) (fderiv ℝ (fderiv ℝ u) x) +
    fderiv ℝ u x (fderiv ℝ b x v) + fderiv ℝ c x v * u x)

/-- The data of the difference quotients are bounded in `C^α`, uniformly in the steps whose segments
from `T` stay in `S`. -/
theorem exists_holderBound_diffQuot_data_of_segment {S T : Set (𝔼 d)} {v : 𝔼 d}
    (hdA : ∀ x ∈ S, DifferentiableAt ℝ A x) (hdb : ∀ x ∈ S, DifferentiableAt ℝ b x)
    (hdc : ∀ x ∈ S, DifferentiableAt ℝ c x) (hdf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    {M₁ M₂ M₃ M₄ M₅ M₆ M₇ : ℝ} (hA : HolderBound α M₁ (fderiv ℝ A) S)
    (hb : HolderBound α M₂ (fderiv ℝ b) S) (hc : HolderBound α M₃ (fderiv ℝ c) S)
    (hf : HolderBound α M₄ (fderiv ℝ f) S) (hu : HolderBound α M₅ u S)
    (hu1 : HolderBound α M₆ (fderiv ℝ u) S)
    (hu2 : HolderBound α M₇ (fderiv ℝ (fderiv ℝ u)) S) :
    ∃ N, ∀ t : ℝ, t ≠ 0 → (∀ x ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • v ∈ S) →
      HolderBound α N (fun x ↦ diffQuot t v f x -
        (hessianTrace (diffQuot t v A x) (fderiv ℝ (fderiv ℝ u) (x + t • v)) +
          fderiv ℝ u (x + t • v) (diffQuot t v b x) + diffQuot t v c x * u (x + t • v))) T := by
  refine ⟨M₄ * ‖v‖ + (2 * (d * (M₁ * ‖v‖ * M₇)) + 2 * (M₆ * (M₂ * ‖v‖)) +
    2 * (‖ContinuousLinearMap.mul ℝ ℝ‖ * (M₃ * ‖v‖) * M₅)), fun t ht h2 ↦ ?_⟩
  have h1 : ∀ x ∈ T, x + t • v ∈ S := fun x hx ↦ by simpa using h2 x hx 1 (by simp)
  have h3 := (hu1.comp_add (t • v) h1).clm_apply (hb.diffQuot ht hdb h2)
  exact (hf.diffQuot ht hdf h2).sub (((HolderBound.hessianTrace (hA.diffQuot ht hdA h2)
    (hu2.comp_add (t • v) h1)).add h3).add (HolderBound.bilin
    (ContinuousLinearMap.mul ℝ ℝ) (hc.diffQuot ht hdc h2) (hu.comp_add (t • v) h1)))

/-- The data of the difference quotients are bounded in `C^α`, uniformly in the step. -/
theorem exists_holderBound_diffQuot_data {S T : Set (𝔼 d)} {δ : ℝ} {v : 𝔼 d}
    (hTS : ∀ x ∈ T, ∀ w : 𝔼 d, ‖w‖ ≤ δ * ‖v‖ → x + w ∈ S)
    (hdA : ∀ x ∈ S, DifferentiableAt ℝ A x) (hdb : ∀ x ∈ S, DifferentiableAt ℝ b x)
    (hdc : ∀ x ∈ S, DifferentiableAt ℝ c x) (hdf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    {M₁ M₂ M₃ M₄ M₅ M₆ M₇ : ℝ} (hA : HolderBound α M₁ (fderiv ℝ A) S)
    (hb : HolderBound α M₂ (fderiv ℝ b) S) (hc : HolderBound α M₃ (fderiv ℝ c) S)
    (hf : HolderBound α M₄ (fderiv ℝ f) S) (hu : HolderBound α M₅ u S)
    (hu1 : HolderBound α M₆ (fderiv ℝ u) S)
    (hu2 : HolderBound α M₇ (fderiv ℝ (fderiv ℝ u)) S) :
    ∃ N, ∀ t : ℝ, t ≠ 0 → |t| ≤ δ → HolderBound α N (fun x ↦ diffQuot t v f x -
      (hessianTrace (diffQuot t v A x) (fderiv ℝ (fderiv ℝ u) (x + t • v)) +
        fderiv ℝ u (x + t • v) (diffQuot t v b x) + diffQuot t v c x * u (x + t • v))) T := by
  obtain ⟨N, hN⟩ := exists_holderBound_diffQuot_data_of_segment (T := T) (v := v) hdA hdb hdc hdf
    hA hb hc hf hu hu1 hu2
  refine ⟨N, fun t ht htδ ↦ hN t ht fun x hx s hs ↦ hTS x hx _ ?_⟩
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (by positivity) hs.2).trans (by gcongr)

/-! ### Regularity -/

/-- The lower bound of a continuous matrix is stable. -/
theorem eventually_lower_bound {x₀ : 𝔼 d} (hA : ContinuousAt A x₀) {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x₀ ξ) ξ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ ball x₀ r, ∀ ξ, lam / 2 * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ := by
  obtain ⟨r, hr, h1⟩ := exists_norm_sub_le_of_continuousAt hA (half_pos hlam)
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs x hx ξ
  have h2 : ‖A x - A x₀‖ ≤ lam / 2 := h1 x (by
    rw [← dist_eq_norm]
    exact (mem_ball.1 hx).trans hs.2)
  have h3 : |inner ℝ ((A x - A x₀) ξ) ξ| ≤ lam / 2 * ‖ξ‖ * ‖ξ‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((A x - A x₀).le_of_opNorm_le h2 ξ) (norm_nonneg _))
  rw [sub_apply, inner_sub_left] at h3
  linarith [h ξ, (abs_le.1 h3).1]

/-- Small balls are contained in an open set. -/
theorem eventually_ball_subset (hU : IsOpen U) {x₀ : 𝔼 d} (hx₀ : x₀ ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ 1 ∧ ball x₀ r ⊆ U := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr one_pos)] with s hs
  exact ⟨hs.1, (hs.2.trans_le (min_le_right _ _)).le,
    (ball_subset_ball (hs.2.trans_le (min_le_left _ _)).le).trans h⟩

/-- **Interior `C^{2,α}` regularity.** A classical solution of an equation with locally Hölder
coefficients and data is in `C^{2,α}_loc`. -/
theorem IsClassicalSolution.contDiffHolderOn_two (h : IsClassicalSolution U A b c f u)
    (hU : IsOpen U) (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ x ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hA : LocHolderOn α A U) (hb : LocHolderOn α b U) (hc : LocHolderOn α c U)
    (hf : LocHolderOn α f U) : ContDiffHolderOn 2 α u U := by
  refine ContDiffHolderOn.of_locally fun x₀ hx₀ ↦ ?_
  obtain ⟨lam, hlam, hlow⟩ := hell x₀ hx₀
  have hu : LocHolderOn α u U := (h.contDiffOn.of_le (by norm_num)).locHolderOn hU hα1.le
  obtain ⟨R, ⟨hR, hR1, hRU⟩, hlow, ⟨M₁, hA⟩, ⟨M₂, hb⟩, ⟨M₃, hc⟩, ⟨M₄, hf⟩, ⟨M₅, hu⟩⟩ :=
    ((eventually_ball_subset hU hx₀).and
      ((eventually_lower_bound (hA.continuousAt hα hx₀) hlam hlow).and
      ((hA.eventually_holderBound hα hx₀).and ((hb.eventually_holderBound hα hx₀).and
      ((hc.eventually_holderBound hα hx₀).and ((hf.eventually_holderBound hα hx₀).and
        (hu.eventually_holderBound hα hx₀))))))).exists
  set M := max M₁ (max M₂ M₃)
  obtain ⟨C, _, hC⟩ := exists_hessian_holderBound hα hα1 (half_pos hlam) hR hR1 hlow
    (hA.mono subset_rfl (le_max_left _ _ : M₁ ≤ M))
    (hb.mono subset_rfl ((le_max_left _ _).trans (le_max_right _ _) : M₂ ≤ M))
    (hc.mono subset_rfl ((le_max_right _ _).trans (le_max_right _ _) : M₃ ≤ M))
  have h1 := hC f u (max M₄ M₅) (h.mono hRU) (hf.mono subset_rfl (le_max_left _ _))
    fun x hx ↦ (hu.norm_le x hx).trans (le_max_right _ _)
  refine ⟨ball x₀ (R / 2), isOpen_ball, mem_ball_self (half_pos hR),
    (contDiffHolderOn_two_iff isOpen_ball hα).2 ⟨h.contDiffOn.mono ?_, h1.locHolderOn isOpen_ball⟩⟩
  exact (ball_subset_ball (half_le_self hR.le)).trans hRU

/-- The evaluation of operators at vectors is continuous. -/
theorem tendsto_apply_apply {ι F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter ι} {L : ι → F →L[ℝ] G} {L₀ : F →L[ℝ] G}
    {w : ι → F} {w₀ : F} (hL : Tendsto L l (𝓝 L₀)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun i ↦ L i (w i)) l (𝓝 (L₀ w₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (L₀, w₀)).comp (hL.prodMk_nhds hw)

/-- The trace is continuous. -/
theorem tendsto_hessianTrace {ι : Type*} {l : Filter ι} {A' : ι → (𝔼 d) →L[ℝ] 𝔼 d}
    {A₀ : (𝔼 d) →L[ℝ] 𝔼 d} {B' : ι → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} {B₀ : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ}
    (hA : Tendsto A' l (𝓝 A₀)) (hB : Tendsto B' l (𝓝 B₀)) :
    Tendsto (fun i ↦ hessianTrace (A' i) (B' i)) l (𝓝 (hessianTrace A₀ B₀)) :=
  tendsto_finsetSum _ fun _ _ ↦ tendsto_apply_apply
    (tendsto_apply_apply hB tendsto_const_nhds) (tendsto_apply_apply hA tendsto_const_nhds)

/-- The data of the difference quotients converge to the data of the derivative. -/
theorem tendsto_diffQuot_data {x v : 𝔼 d} {a : ℕ → ℝ} (ha0 : Tendsto a atTop (𝓝 0))
    (hA : Tendsto (fun n ↦ diffQuot (a n) v A x) atTop (𝓝 (fderiv ℝ A x v)))
    (hb : Tendsto (fun n ↦ diffQuot (a n) v b x) atTop (𝓝 (fderiv ℝ b x v)))
    (hc : Tendsto (fun n ↦ diffQuot (a n) v c x) atTop (𝓝 (fderiv ℝ c x v)))
    (hf : Tendsto (fun n ↦ diffQuot (a n) v f x) atTop (𝓝 (fderiv ℝ f x v)))
    (hu : ContinuousAt u x) (hu1 : ContinuousAt (fderiv ℝ u) x)
    (hu2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) x) :
    Tendsto (fun n ↦ diffQuot (a n) v f x -
      (hessianTrace (diffQuot (a n) v A x) (fderiv ℝ (fderiv ℝ u) (x + a n • v)) +
        fderiv ℝ u (x + a n • v) (diffQuot (a n) v b x) + diffQuot (a n) v c x * u (x + a n • v)))
      atTop (𝓝 (derivData A b c f u v x)) := by
  have h1 : Tendsto (fun n ↦ x + a n • v) atTop (𝓝 x) := by
    simpa using (ha0.smul_const v).const_add x
  have h2 : Tendsto (fun n ↦ fderiv ℝ u (x + a n • v)) atTop (𝓝 (fderiv ℝ u x)) :=
    hu1.tendsto.comp h1
  exact hf.sub (((tendsto_hessianTrace hA (hu2.tendsto.comp h1)).add
    (tendsto_apply_apply h2 hb)).add (hc.mul (hu.tendsto.comp h1)))

/-- **Differentiation of the equation**, for solutions with a differentiable second differential. If
`D²u` and the coefficients are `C¹`, then `∂_v u` is a classical solution of the differentiated
equation. -/
theorem IsClassicalSolution.fderiv_apply_of_contDiffOn (h : IsClassicalSolution U A b c f u)
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 (fderiv ℝ u) U) (hA : ContDiffOn ℝ 1 A U)
    (hb : ContDiffOn ℝ 1 b U) (hc : ContDiffOn ℝ 1 c U) (hf : ContDiffOn ℝ 1 f U) (v : 𝔼 d) :
    IsClassicalSolution U A b c (derivData A b c f u v) (fun x ↦ fderiv ℝ u x v) := by
  refine ⟨hu.clm_apply contDiffOn_const, fun x hx ↦ ?_⟩
  have hxU := hU.mem_nhds hx
  have hd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : (𝔼 d) → F},
      ContDiffOn ℝ 1 k U → HasFDerivAt k (fderiv ℝ k x) x := fun hk ↦
    ((hk.contDiffAt hxU).differentiableAt one_ne_zero).hasFDerivAt
  have d0 := hd (h.contDiffOn.of_le one_le_two)
  have d1 := hd (hu.of_le one_le_two)
  have d2 := hd (hu.fderiv_of_isOpen hU (m := 1) (by norm_num))
  -- the differentials of `∂_v u`
  have e1 : ∀ y ∈ U, fderiv ℝ (fun x ↦ fderiv ℝ u x v) y = fderiv ℝ (fderiv ℝ u) y v :=
    fun y hy ↦ by
      have h1 := (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
      refine ContinuousLinearMap.ext fun w ↦ ?_
      rw [(h1.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).fderiv]
      simpa using (h.contDiffOn.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt (by simp) w v
  have e2 : fderiv ℝ (fderiv ℝ fun x ↦ fderiv ℝ u x v) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v := by
    rw [(Filter.eventuallyEq_of_mem hxU e1).fderiv_eq,
      (d2.clm_apply (hasFDerivAt_const v x)).fderiv]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simpa using (hu.contDiffAt hxU).isSymmSndFDerivAt (by simp) w v
  -- the equation is differentiated in the direction `v`
  have h1 := ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (d2.clm_apply (hasFDerivAt_const
    (stdOrthonormalBasis ℝ (𝔼 d) i) x)).clm_apply ((hd hA).clm_apply (hasFDerivAt_const
      (stdOrthonormalBasis ℝ (𝔼 d) i) x))).add (d1.clm_apply (hd hb))).add ((hd hc).mul d0)
  have h2 := congrArg (fun L ↦ L v) ((h1.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hxU fun y hy ↦ (h.equation y hy).symm)).unique (hd hf))
  rw [e1 x hx, e2, derivData, ← h2]
  simp [hessianTrace, Finset.sum_add_distrib]
  ring

/-- The local form of the regularity of the directional derivatives. -/
theorem IsClassicalSolution.exists_fderiv_apply (h : IsClassicalSolution U A b c f u)
    (hU : IsOpen U) (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ x ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hA : ContDiffHolderOn 1 α A U) (hb : ContDiffHolderOn 1 α b U)
    (hc : ContDiffHolderOn 1 α c U) (hf : ContDiffHolderOn 1 α f U) (v : 𝔼 d) {x₀ : 𝔼 d}
    (hx₀ : x₀ ∈ U) : ∃ V, IsOpen V ∧ x₀ ∈ V ∧
      ContDiffHolderOn 2 α (fun x ↦ fderiv ℝ u x v) V ∧
      IsClassicalSolution V A b c (derivData A b c f u v) (fun x ↦ fderiv ℝ u x v) := by
  obtain ⟨lam, hlam, hlow⟩ := hell x₀ hx₀
  have hA' := (contDiffHolderOn_one_iff hU hα).1 hA
  have hb' := (contDiffHolderOn_one_iff hU hα).1 hb
  have hc' := (contDiffHolderOn_one_iff hU hα).1 hc
  have hf' := (contDiffHolderOn_one_iff hU hα).1 hf
  have hA0 := hA'.1.locHolderOn hU hα1.le
  have hb0 := hb'.1.locHolderOn hU hα1.le
  have hc0 := hc'.1.locHolderOn hU hα1.le
  have hu2 := ((contDiffHolderOn_two_iff hU hα).1
    (h.contDiffHolderOn_two hU hα hα1 hell hA0 hb0 hc0 (hf'.1.locHolderOn hU hα1.le))).2
  have hu1c : ContDiffOn ℝ 1 (fderiv ℝ u) U := h.contDiffOn.fderiv_of_isOpen hU (by norm_num)
  have hu1' : ContDiffOn ℝ 1 u U := h.contDiffOn.of_le (by norm_num)
  obtain ⟨R, ⟨hR, hR1, hRU⟩, hlow, ⟨M₁, hA0⟩, ⟨M₂, hb0⟩, ⟨M₃, hc0⟩, ⟨N₁, hA1⟩, ⟨N₂, hb1⟩, ⟨N₃, hc1⟩,
      ⟨N₄, hf1⟩, ⟨N₅, hu0⟩, ⟨N₆, hu1⟩, ⟨N₇, hu2⟩⟩ :=
    ((eventually_ball_subset hU hx₀).and
      ((eventually_lower_bound (hA0.continuousAt hα hx₀) hlam hlow).and
      ((hA0.eventually_holderBound hα hx₀).and ((hb0.eventually_holderBound hα hx₀).and
      ((hc0.eventually_holderBound hα hx₀).and ((hA'.2.eventually_holderBound hα hx₀).and
      ((hb'.2.eventually_holderBound hα hx₀).and ((hc'.2.eventually_holderBound hα hx₀).and
      ((hf'.2.eventually_holderBound hα hx₀).and
      (((hu1'.locHolderOn hU hα1.le).eventually_holderBound hα hx₀).and
      (((hu1c.locHolderOn hU hα1.le).eventually_holderBound hα hx₀).and
        (hu2.eventually_holderBound hα hx₀)))))))))))).exists
  have hdiff : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : (𝔼 d) → F},
      ContDiffOn ℝ 1 k U → ∀ x ∈ ball x₀ R, DifferentiableAt ℝ k x := fun hk x hx ↦
    (hk.contDiffAt (hU.mem_nhds (hRU hx))).differentiableAt one_ne_zero
  have hTR : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  have hVU : ball x₀ (R / 8) ⊆ U := (ball_subset_ball (by linarith)).trans hRU
  -- the uniform estimate for the difference quotients
  set M := max M₁ (max M₂ M₃)
  obtain ⟨C, hC0, hC⟩ := exists_hessian_holderBound hα hα1 (half_pos hlam) (half_pos hR)
    ((half_le_self hR.le).trans hR1) (fun x hx ↦ hlow x (hTR hx))
    (hA0.mono hTR (le_max_left _ _ : M₁ ≤ M))
    (hb0.mono hTR ((le_max_left _ _).trans (le_max_right _ _) : M₂ ≤ M))
    (hc0.mono hTR ((le_max_right _ _).trans (le_max_right _ _) : M₃ ≤ M))
  have key : ∀ v, ContDiffHolderOn 1 α (fun x ↦ fderiv ℝ (fderiv ℝ u) x v) (ball x₀ (R / 8)) := by
    intro v
    obtain ⟨N, hN⟩ := exists_holderBound_diffQuot_data_of_segment (T := ball x₀ (R / 2)) (v := v)
      (hdiff hA'.1) (hdiff hb'.1) (hdiff hc'.1) (hdiff hf'.1) hA1 hb1 hc1 hf1 hu0 hu1 hu2
    refine contDiffHolderOn_fderiv_apply_of_diffQuot (K := C * max N (N₆ * ‖v‖)) hR hα hα
      (hu1c.mono hRU) hu2 fun t ht hseg ↦ ?_
    have hend : ∀ x ∈ ball x₀ (R / 2), x + t • v ∈ ball x₀ R := fun x hx ↦ by
      simpa only [one_smul] using hseg x hx 1 (by simp)
    rw [show R / 4 = R / 2 / 2 by ring]
    refine (hC _ _ _ ((h.mono hRU).diffQuot isOpen_ball hTR hend)
      ((hN t ht hseg).mono subset_rfl (le_max_left _ _)) fun x hx ↦
        ((hu1.diffQuot ht (hdiff hu1') hseg).norm_le x hx).trans (le_max_right _ _)).congr
          fun x hx ↦ ?_
    have hx' : x ∈ ball x₀ (R / 2) := ball_subset_ball (by linarith) hx
    exact (fderiv_diffQuot_eventuallyEq hu1' hU (hRU (hTR hx')) (hRU (hend x hx'))).fderiv_eq.symm
  have hDu : ContDiffHolderOn 2 α (fderiv ℝ u) (ball x₀ (R / 8)) :=
    (contDiffHolderOn_succ_iff isOpen_ball).2 ⟨(hu1c.mono hVU).differentiableOn one_ne_zero,
      ContDiffHolderOn.of_clm_apply isOpen_ball key⟩
  exact ⟨ball x₀ (R / 8), isOpen_ball, mem_ball_self (by positivity),
    hDu.clm_comp (ContinuousLinearMap.apply ℝ ℝ v) isOpen_ball,
    (h.mono hVU).fderiv_apply_of_contDiffOn isOpen_ball hDu.1 (hA'.1.mono hVU) (hb'.1.mono hVU)
      (hc'.1.mono hVU) (hf'.1.mono hVU) v⟩

/-- **Differentiation of the equation.** For coefficients and data in `C^{1,α}_loc`, the directional
derivatives of a classical solution are in `C^{2,α}_loc`, and they are classical solutions of the
differentiated equation. -/
theorem IsClassicalSolution.fderiv_apply (h : IsClassicalSolution U A b c f u)
    (hU : IsOpen U) (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ x ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hA : ContDiffHolderOn 1 α A U) (hb : ContDiffHolderOn 1 α b U)
    (hc : ContDiffHolderOn 1 α c U) (hf : ContDiffHolderOn 1 α f U) (v : 𝔼 d) :
    ContDiffHolderOn 2 α (fun x ↦ fderiv ℝ u x v) U ∧
      IsClassicalSolution U A b c (derivData A b c f u v) (fun x ↦ fderiv ℝ u x v) := by
  have h1 := fun x hx ↦ h.exists_fderiv_apply hU hα hα1 hell hA hb hc hf v (x₀ := x) hx
  have h2 : ContDiffHolderOn 2 α (fun x ↦ fderiv ℝ u x v) U := ContDiffHolderOn.of_locally
    fun x hx ↦ (h1 x hx).imp fun V hV ↦ ⟨hV.1, hV.2.1, hV.2.2.1⟩
  refine ⟨h2, h2.1, fun x hx ↦ ?_⟩
  obtain ⟨V, _, hxV, _, hV⟩ := h1 x hx
  exact hV.equation x hxV

end EllipticRegularity
