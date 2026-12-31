import PDEResLib.EllipticRegularity.Elliptic.Schauder.SecondOrder
import PDEResLib.Toolkit.Calculus.Differentiation.HolderLimits
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBound

/-!
# Differentiation of equations in non-divergence form

If the coefficients and the data of `tr(A D²u) + b·∇u + c u = f` are in `C^{1,α}_loc`, then every
directional derivative `∂_v u` of a `C²` solution is again `C^{2,α}_loc` and solves the
differentiated equation. The difference quotients of `u` solve the equation with data bounded in
`C^α`, the interior estimate bounds their second derivatives in `C^α`, and the bound passes to the
limit.

## Main definitions

* `IsClassicalSolution U A b c f u`: `u` is `C²` on `U` and solves the equation there.
* `derivData A b c f u v`: the data of the equation for `∂_v u`.

## Main results

* `IsClassicalSolution.diffQuot`: the equation for the difference quotients.
* `IsClassicalSolution.contDiffHolderOn_two`: `u ∈ C^{2,α}_loc` for coefficients in `C^α_loc`.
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
  have hM := hA.nonneg
  have hN := hB.nonneg
  have h1 : ∀ {A₁ : (𝔼 d) →L[ℝ] 𝔼 d} {B₁ : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} {m n : ℝ}, 0 ≤ m →
      ‖A₁‖ ≤ m → ‖B₁‖ ≤ n → |EllipticRegularity.hessianTrace A₁ B₁| ≤ d * (m * n) :=
    fun hm hA₁ hB₁ ↦ (abs_hessianTrace_le _ _).trans (by rw [finrank_euclideanSpace_fin]; gcongr)
  refine ⟨by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · refine (h1 hM (hA.norm_le x hx) (hB.norm_le x hx)).trans ?_
    have : 0 ≤ d * (M * N) := by positivity
    linarith
  · have h2 : EllipticRegularity.hessianTrace (A x) (B x) -
        EllipticRegularity.hessianTrace (A y) (B y) =
        EllipticRegularity.hessianTrace (A x) (B x - B y) +
          EllipticRegularity.hessianTrace (A x - A y) (B y) := by
      rw [hessianTrace_sub_left]
      simp only [EllipticRegularity.hessianTrace, sub_apply, Finset.sum_sub_distrib]
      ring
    have h3 : 0 ≤ M * dist x y ^ α := by positivity
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add
      (h1 hM (hA.norm_le x hx) (hB.norm_sub_le x hx y hy))
      (h1 h3 (hA.norm_sub_le x hx y hy) (hB.norm_le y hy))).trans_eq ?_)
    ring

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
  have hq : 0 ≤ (1 / R) ^ α := by positivity
  refine ⟨by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h4 := h2 x hx
    rw [← le_div_iff₀' (by positivity)] at h4
    refine h4.trans ?_
    have h5 : 0 ≤ 2 * C / R ^ 2 * N * (1 / R) ^ α := by positivity
    calc C * (N + N) / R ^ 2 = 2 * C / R ^ 2 * N := by ring
      _ ≤ 2 * C / R ^ 2 * N + 2 * C / R ^ 2 * N * (1 / R) ^ α := le_add_of_nonneg_right h5
      _ = _ := by ring
  · have h4 := h3 x hx y hy
    rw [← le_div_iff₀' (by positivity)] at h4
    refine h4.trans ?_
    have h5 : (‖x - y‖ / R) ^ α = (1 / R) ^ α * dist x y ^ α := by
      rw [← Real.mul_rpow (by positivity) dist_nonneg, dist_eq_norm]
      ring_nf
    have h6 : 0 ≤ 2 * C / R ^ 2 * N * dist x y ^ α := by positivity
    calc C * (N + N) * (‖x - y‖ / R) ^ α / R ^ 2 =
          2 * C / R ^ 2 * N * dist x y ^ α * (1 / R) ^ α := by rw [h5]; ring
      _ ≤ 2 * C / R ^ 2 * N * dist x y ^ α * (1 / R) ^ α + 2 * C / R ^ 2 * N * dist x y ^ α :=
          le_add_of_nonneg_right h6
      _ = _ := by ring

/-! ### Difference quotients -/

/-- **The equation for the difference quotients.** -/
theorem IsClassicalSolution.diffQuot (h : IsClassicalSolution U A b c f u) (hU : IsOpen U)
    (hVU : V ⊆ U) {t : ℝ} {v : 𝔼 d} (hV : ∀ x ∈ V, x + t • v ∈ U) :
    IsClassicalSolution V A b c (fun x ↦ diffQuot t v f x -
      (hessianTrace (diffQuot t v A x) (fderiv ℝ (fderiv ℝ u) (x + t • v)) +
        fderiv ℝ u (x + t • v) (diffQuot t v b x) + diffQuot t v c x * u (x + t • v)))
      (diffQuot t v u) := by
  refine ⟨contDiffOn_diffQuot h.contDiffOn hVU hV, fun x hx ↦ ?_⟩
  have hd : ∀ y ∈ U, DifferentiableAt ℝ u y := fun y hy ↦
    (h.contDiffOn.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
  have hd2 : ∀ y ∈ U, DifferentiableAt ℝ (fderiv ℝ u) y := fun y hy ↦
    ((h.contDiffOn.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have h1 : fderiv ℝ (PDEResLib.diffQuot t v u) x = PDEResLib.diffQuot t v (fderiv ℝ u) x :=
    fderiv_diffQuot (hd _ (hV x hx)) (hd _ (hVU hx))
  have h2 : fderiv ℝ (fderiv ℝ (PDEResLib.diffQuot t v u)) x =
      PDEResLib.diffQuot t v (fderiv ℝ (fderiv ℝ u)) x := by
    have h3 : fderiv ℝ (PDEResLib.diffQuot t v u) =ᶠ[𝓝 x]
        PDEResLib.diffQuot t v (fderiv ℝ u) := by
      have h4 : ContinuousAt (fun y : 𝔼 d ↦ y + t • v) x := by fun_prop
      filter_upwards [hU.mem_nhds (hVU hx), h4.preimage_mem_nhds (hU.mem_nhds (hV x hx))]
        with y hy hy' using fderiv_diffQuot (hd _ hy') (hd _ hy)
    rw [h3.fderiv_eq]
    exact fderiv_diffQuot (F := (𝔼 d) →L[ℝ] ℝ) (hd2 _ (hV x hx)) (hd2 _ (hVU hx))
  have e1 := h.equation x (hVU hx)
  have e2 := h.equation _ (hV x hx)
  rw [h1, h2]
  simp only [PDEResLib.diffQuot, hessianTrace, smul_apply, sub_apply, map_smul, map_sub,
    smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at e1 e2 ⊢
  rw [← e1, ← e2]
  ring

/-- The data of the equation for the directional derivative `∂_v u`. -/
def derivData (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ) (v x : 𝔼 d) :
    ℝ :=
  fderiv ℝ f x v - (hessianTrace (fderiv ℝ A x v) (fderiv ℝ (fderiv ℝ u) x) +
    fderiv ℝ u x (fderiv ℝ b x v) + fderiv ℝ c x v * u x)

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
  refine ⟨M₄ * ‖v‖ + (2 * (d * (M₁ * ‖v‖ * M₇)) +
    2 * (‖ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] ℝ)‖ * M₆ * (M₂ * ‖v‖)) +
    2 * (‖ContinuousLinearMap.mul ℝ ℝ‖ * (M₃ * ‖v‖) * M₅)), fun t ht htδ ↦ ?_⟩
  have h1 : ∀ x ∈ T, x + t • v ∈ S := fun x hx ↦ hTS x hx _ (by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr)
  have h2 : ∀ x ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • v ∈ S := fun x hx s hs ↦ hTS x hx _ (by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * (|t| * ‖v‖) ≤ 1 * (δ * ‖v‖) := by
          gcongr
          exact hs.2
      _ = _ := one_mul _)
  exact (hf.diffQuot ht hdf h2).sub (((HolderBound.hessianTrace (hA.diffQuot ht hdA h2)
    (hu2.comp_add _ h1)).add (HolderBound.bilin (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] ℝ))
      (hu1.comp_add _ h1) (hb.diffQuot ht hdb h2))).add
    (HolderBound.bilin (ContinuousLinearMap.mul ℝ ℝ) (hc.diffQuot ht hdc h2) (hu.comp_add _ h1)))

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
  have h3 : |inner ℝ ((A x - A x₀) ξ) ξ| ≤ lam / 2 * ‖ξ‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖(A x - A x₀) ξ‖ * ‖ξ‖ ≤ ‖A x - A x₀‖ * ‖ξ‖ * ‖ξ‖ := by
          gcongr
          exact (A x - A x₀).le_opNorm ξ
      _ ≤ lam / 2 * ‖ξ‖ * ‖ξ‖ := by gcongr
      _ = _ := by ring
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
  have hf0 := hf'.1.locHolderOn hU hα1.le
  have hu2 := ((contDiffHolderOn_two_iff hU hα).1
    (h.contDiffHolderOn_two hU hα hα1 hell hA0 hb0 hc0 hf0)).2
  have hu1c : ContDiffOn ℝ 1 (fderiv ℝ u) U := h.contDiffOn.fderiv_of_isOpen hU (by norm_num)
  have hu1 : LocHolderOn α (fderiv ℝ u) U := hu1c.locHolderOn hU hα1.le
  have hu0 : LocHolderOn α u U := (h.contDiffOn.of_le (by norm_num)).locHolderOn hU hα1.le
  obtain ⟨R, ⟨hR, hR1, hRU⟩, hlow, ⟨M₁, hA0⟩, ⟨M₂, hb0⟩, ⟨M₃, hc0⟩, ⟨N₁, hA1⟩, ⟨N₂, hb1⟩, ⟨N₃, hc1⟩,
      ⟨N₄, hf1⟩, ⟨N₅, hu0⟩, ⟨N₆, hu1⟩, ⟨N₇, hu2⟩⟩ :=
    ((eventually_ball_subset hU hx₀).and
      ((eventually_lower_bound (hA0.continuousAt hα hx₀) hlam hlow).and
      ((hA0.eventually_holderBound hα hx₀).and ((hb0.eventually_holderBound hα hx₀).and
      ((hc0.eventually_holderBound hα hx₀).and ((hA'.2.eventually_holderBound hα hx₀).and
      ((hb'.2.eventually_holderBound hα hx₀).and ((hc'.2.eventually_holderBound hα hx₀).and
      ((hf'.2.eventually_holderBound hα hx₀).and ((hu0.eventually_holderBound hα hx₀).and
      ((hu1.eventually_holderBound hα hx₀).and
        (hu2.eventually_holderBound hα hx₀)))))))))))).exists
  have hdiff : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : (𝔼 d) → F},
      ContDiffOn ℝ 1 k U → ∀ x ∈ ball x₀ R, DifferentiableAt ℝ k x := fun hk x hx ↦
    (hk.contDiffAt (hU.mem_nhds (hRU hx))).differentiableAt one_ne_zero
  have hTR : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  -- the steps of the difference quotients
  set δ := R / (2 * (‖v‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδv : δ * ‖v‖ ≤ R / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg v]
  have hTS : ∀ x ∈ ball x₀ (R / 2), ∀ w : 𝔼 d, ‖w‖ ≤ δ * ‖v‖ → x + w ∈ ball x₀ R := by
    intro x hx w hw
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x + w - x₀‖ = ‖(x - x₀) + w‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖w‖ := norm_add_le _ _
      _ < R := by linarith
  set a : ℕ → ℝ := fun n ↦ δ * (1 / ((n : ℝ) + 1)) with ha
  have ha1 : ∀ n, a n ≠ 0 := fun n ↦ by positivity
  have haδ : ∀ n, |a n| ≤ δ := fun n ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hδ0.le (div_le_one_of_le₀ (by simp) (by positivity))
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have hseg : ∀ n, ∀ x ∈ ball x₀ (R / 2), ∀ t ∈ Icc (0 : ℝ) 1, x + t • a n • v ∈ ball x₀ R :=
    fun n x hx t ht ↦ hTS x hx _ (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * (|a n| * ‖v‖) ≤ 1 * (δ * ‖v‖) := by
            gcongr
            exacts [ht.2, haδ n]
        _ = _ := one_mul _)
  -- the uniform estimate
  obtain ⟨N, hN⟩ := exists_holderBound_diffQuot_data hTS (hdiff hA'.1) (hdiff hb'.1) (hdiff hc'.1)
    (hdiff hf'.1) hA1 hb1 hc1 hf1 hu0 hu1 hu2
  set M := max M₁ (max M₂ M₃)
  obtain ⟨C, hC0, hC⟩ := exists_hessian_holderBound hα hα1 (half_pos hlam) (half_pos hR)
    ((half_le_self hR.le).trans hR1) (fun x hx ↦ hlow x (hTR hx))
    (hA0.mono hTR (le_max_left _ _ : M₁ ≤ M))
    (hb0.mono hTR ((le_max_left _ _).trans (le_max_right _ _) : M₂ ≤ M))
    (hc0.mono hTR ((le_max_right _ _).trans (le_max_right _ _) : M₃ ≤ M))
  have hu1' : ContDiffOn ℝ 1 u U := h.contDiffOn.of_le (by norm_num)
  have hsol : ∀ n, IsClassicalSolution (ball x₀ (R / 2)) A b c _
      (PDEResLib.diffQuot (a n) v u) := fun n ↦
    (h.mono hRU).diffQuot isOpen_ball hTR fun x hx ↦ by simpa using hseg n x hx 1 (by simp)
  have hest : ∀ n, HolderBound α (C * max N (N₆ * ‖v‖))
      (fderiv ℝ (fderiv ℝ (PDEResLib.diffQuot (a n) v u))) (ball x₀ (R / 2 / 2)) := fun n ↦
    hC _ _ _ (hsol n) ((hN (a n) (ha1 n) (haδ n)).mono subset_rfl (le_max_left _ _)) fun x hx ↦
      ((hu1.diffQuot (ha1 n) (hdiff hu1') (hseg n)).norm_le x hx).trans (le_max_right _ _)
  -- the limit
  have hq : ball x₀ (R / 2 / 2) ⊆ ball x₀ (R / 2) := ball_subset_ball (by linarith)
  have hs : ball x₀ (R / 8) ⊆ ball x₀ (R / 2) := ball_subset_ball (by linarith)
  obtain ⟨h1, h2, h3, h4⟩ := contDiffOn_two_of_tendstoUniformlyOn hα (hest 0).nonneg
    (by positivity : 0 < R / 8) isOpen_ball isOpen_ball
    (fun x hx ↦ closedBall_subset_ball' (by linarith [mem_ball.1 hx]) :
      ∀ x ∈ ball x₀ (R / 8), closedBall x (R / 8) ⊆ ball x₀ (R / 2 / 2))
    (fun n ↦ (hsol n).contDiffOn.mono hq)
    (fun n y hy z hz ↦ by
      rw [← dist_eq_norm y z]
      exact (hest n).norm_sub_le y hy z hz)
    ((tendstoUniformlyOn_diffQuot hα (hdiff hu1') hu1 ha1 ha0 hseg).mono hq)
  have hdq : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : (𝔼 d) → F} {K : ℝ},
      ContDiffOn ℝ 1 k U → HolderBound α K (fderiv ℝ k) (ball x₀ R) → ∀ x ∈ ball x₀ (R / 2),
      Tendsto (fun n ↦ PDEResLib.diffQuot (a n) v k x) atTop (𝓝 (fderiv ℝ k x v)) :=
    fun hk hK x hx ↦
    (tendstoUniformlyOn_diffQuot hα (hdiff hk) hK ha1 ha0 hseg).tendsto_at hx
  refine ⟨ball x₀ (R / 8), isOpen_ball, mem_ball_self (by positivity),
    (contDiffHolderOn_two_iff isOpen_ball hα).2 ⟨h1, fun x hx ↦ ⟨_, (hest 0).nonneg, _,
      isOpen_ball.mem_nhds hx, fun y hy z hz ↦ by
        rw [dist_eq_norm]
        exact h2 y hy z hz⟩⟩, h1, fun x hx ↦ ?_⟩
  have hxU : U ∈ 𝓝 x := hU.mem_nhds (hRU (hTR (hs hx)))
  refine tendsto_nhds_unique ?_ (tendsto_diffQuot_data ha0 (hdq hA'.1 hA1 x (hs hx))
    (hdq hb'.1 hb1 x (hs hx)) (hdq hc'.1 hc1 x (hs hx)) (hdq hf'.1 hf1 x (hs hx))
    (h.contDiffOn.contDiffAt hxU).continuousAt (hu1c.contDiffAt hxU).continuousAt
    ((hu1c.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt hxU))
  refine Tendsto.congr (fun n ↦ (hsol n).equation x (hs hx)) ?_
  exact ((tendsto_hessianTrace tendsto_const_nhds (h4.tendsto_at hx)).add
    (tendsto_apply_apply (h3.tendsto_at hx) tendsto_const_nhds)).add
      (tendsto_const_nhds.mul (hdq hu1' hu1 x (hs hx)))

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
