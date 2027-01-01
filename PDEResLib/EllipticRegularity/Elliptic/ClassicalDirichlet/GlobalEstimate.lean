import PDEResLib.EllipticRegularity.Elliptic.Boundary.BoundaryValues
import PDEResLib.EllipticRegularity.Elliptic.Boundary.FlatHessianEstimate
import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.ChangeOfVariables

/-!
# The global Schauder estimate

Let `Ω` be a bounded open set with a boundary of class `C^{2,α}`. Solutions
`u` of `tr(A D²u) + b·∇u + c u = f` in `Ω` which vanish on the boundary are bounded in `C^{2,α}(Ω)`
by the norm of `f` in `C^α(Ω)` and the supremum of `|u|`.

## Main results

* `exists_holderTwoBound_ball`: the interior estimate with uniform constants.
* `exists_holderTwoBound_halfSpace`: the estimate at a flat boundary with uniform constants.
* `BoundaryChart.exists_holderTwoBound`: the estimate near a boundary point.
* `exists_holderTwoBound_of_isClassicalSolution`: the global estimate.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 6.
-/

open Metric Set Filter Bornology TopologicalSpace MeasureTheory
open scoped Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ} {α lam M : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- Estimates in normalized form at the scale `R ≤ 1` give bounds in `C^{2,α}`. -/
theorem holderTwoBound_of_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ}
    {S : Set E} (hα : 0 < α) (hα1 : α ≤ 1) (hS : Convex ℝ S) (hSo : IsOpen S)
    (hSD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) {R P : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hP : 0 ≤ P)
    (hu : ContDiffOn ℝ 2 u S) (h0 : ∀ x ∈ S, |u x| ≤ P) (h1 : ∀ x ∈ S, R * ‖fderiv ℝ u x‖ ≤ P)
    (h2 : ∀ x ∈ S, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P)
    (h3 : ∀ x ∈ S, ∀ y ∈ S, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
      P * (‖x - y‖ / R) ^ α) :
    HolderTwoBound α (2 * (1 + (1 / R) ^ α) / R ^ 2 * P) u S := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hR21 : R ^ 2 ≤ R := by nlinarith
  set Q := P / R ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hq : 0 ≤ Q * (1 / R) ^ α := by positivity
  have hPQ : P ≤ Q := (le_div_iff₀ hR2).2 (mul_le_of_le_one_right hP (hR21.trans hR1))
  have e : 2 * (1 + (1 / R) ^ α) / R ^ 2 * P = 2 * Q + 2 * (Q * (1 / R) ^ α) := by rw [hQ]; ring
  have hle : (1 + (1 : ℝ) ^ (1 - α)) * Q ≤ 2 * (1 + (1 / R) ^ α) / R ^ 2 * P := by
    rw [e, Real.one_rpow]
    linarith
  have hle' : Q ≤ 2 * (1 + (1 / R) ^ α) / R ^ 2 * P := by rw [e]; linarith
  have hd := fun x hx ↦ differentiableAt_and_fderiv_of_contDiffOn hu hSo (y := x) hx
  have h1' : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ Q := fun x hx ↦ (le_div_iff₀' hR2).2
    ((mul_le_mul_of_nonneg_right hR21 (norm_nonneg _)).trans (h1 x hx))
  have h2' : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Q := fun x hx ↦ (le_div_iff₀' hR2).2 (h2 x hx)
  refine ⟨(holderBound_of_norm_fderiv_le hS zero_le_one hSD hα hα1 hQ0 (fun x hx ↦ (hd x hx).1)
      (fun x hx ↦ (h0 x hx).trans hPQ) h1').mono Subset.rfl hle,
    (holderBound_of_norm_fderiv_le hS zero_le_one hSD hα hα1 hQ0 (fun x hx ↦ (hd x hx).2) h1'
      h2').mono Subset.rfl hle,
    ⟨by positivity, fun x hx ↦ (h2' x hx).trans hle', fun x hx y hy ↦ ?_⟩⟩
  calc _ ≤ P * (‖x - y‖ / R) ^ α / R ^ 2 := (le_div_iff₀' hR2).2 (h3 x hx y hy)
    _ = Q * (1 / R) ^ α * dist x y ^ α := by
        rw [div_eq_mul_one_div ‖x - y‖, Real.mul_rpow (norm_nonneg _) (by positivity),
          dist_eq_norm, hQ]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [e]; linarith) (by positivity)

/-- Points of `B_{R/2}`, `R ≤ 1`, have distance at most one. -/
theorem dist_le_one_of_mem_ball_half {X : Type*} [PseudoMetricSpace X] {x₀ x y : X} {R : ℝ}
    (hR1 : R ≤ 1) (hx : x ∈ ball x₀ (R / 2)) (hy : y ∈ ball x₀ (R / 2)) : dist x y ≤ 1 := by
  have h1 := dist_triangle_right x y x₀
  rw [mem_ball] at hx hy
  linarith

/-- **From the normalized Schauder estimates to bounds in `C^{2,α}`** on a convex open subset of
`B_{R/2}(x₀)`, `R ≤ 1`. -/
theorem holderTwoBound_of_estimates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {S : Set E} {x₀ : E} (hα : 0 < α) (hα1 : α ≤ 1) (hS : Convex ℝ S) (hSo : IsOpen S)
    {R C N : ℝ} (hSR : S ⊆ ball x₀ (R / 2)) (hR : 0 < R) (hR1 : R ≤ 1) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hu : ContDiffOn ℝ 2 u S) (h0 : ∀ x ∈ S, |u x| ≤ N)
    (h1 : ∀ x ∈ S, R * ‖fderiv ℝ u x‖ ≤ C * (N + N))
    (h2 : ∀ x ∈ S, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (N + N))
    (h3 : ∀ x ∈ S, ∀ y ∈ S, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
      C * (N + N) * (‖x - y‖ / R) ^ α) :
    HolderTwoBound α (2 * (1 + (1 / R) ^ α) / R ^ 2 * (1 + 2 * C) * N) u S := by
  have hP : C * (N + N) ≤ (1 + 2 * C) * N := by linarith
  have hP' : N ≤ (1 + 2 * C) * N := le_mul_of_one_le_left hN (by linarith)
  rw [mul_assoc]
  exact holderTwoBound_of_scaled hα hα1 hS hSo
    (fun x hx y hy ↦ dist_le_one_of_mem_ball_half hR1 (hSR hx) (hSR hy)) hR hR1 (by positivity) hu
    (fun x hx ↦ (h0 x hx).trans hP') (fun x hx ↦ (h1 x hx).trans hP)
    (fun x hx ↦ (h2 x hx).trans hP) fun x hx y hy ↦ (h3 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hP (by positivity))

/-- A bound by `P` together with the Lipschitz bound `L q` for `q ≤ 1` gives the Hölder bound
`(P + L) q ^ α`. -/
theorem le_add_mul_rpow_of_le {a P L q : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hP : 0 ≤ P) (hL : 0 ≤ L)
    (hq : 0 ≤ q) (h : a ≤ P) (h' : q ≤ 1 → a ≤ L * q) : a ≤ (P + L) * q ^ α := by
  have h0 := Real.rpow_nonneg hq α
  rcases le_total q 1 with h1 | h1
  · have h2 := Real.rpow_le_rpow_of_exponent_ge' hq h1 hα hα1
    rw [Real.rpow_one] at h2
    linarith [h' h1, mul_le_mul_of_nonneg_left h2 hL, mul_nonneg hP h0]
  · linarith [mul_le_mul_of_nonneg_left (Real.one_le_rpow h1 hα) hP, mul_nonneg hL h0]

/-- Constant functions as coefficients. -/
theorem holderBound_const_of_le {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F] {v : F}
    {r : ℝ} (hv : ‖v‖ ≤ r) (S : Set X) : HolderBound α r (fun _ ↦ v) S :=
  (holderBound_const v).mono Subset.rfl hv

/-- On a space with one point a bound of the values is a Hölder bound. -/
theorem holderBound_of_subsingleton {X F : Type*} [PseudoMetricSpace X] [Subsingleton X]
    [NormedAddCommGroup F] {f : X → F} {S : Set X} {N : ℝ} (hN : 0 ≤ N) (h : ∀ x ∈ S, ‖f x‖ ≤ N) :
    HolderBound α N f S :=
  ⟨hN, h, fun x _ y _ ↦ by rw [Subsingleton.elim x y, sub_self, norm_zero]; positivity⟩

/-- **The interior estimate in `C^{2,α}`** with constants which are uniform in the coefficients. -/
theorem exists_holderTwoBound_ball (d : ℕ) (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (M : ℝ)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ (x₀ : 𝔼 d) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d)
      (c f u : (𝔼 d) → ℝ) (N : ℝ),
      (∀ x ∈ ball x₀ R, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) →
      HolderBound α M A (ball x₀ R) → HolderBound α M b (ball x₀ R) →
      HolderBound α M c (ball x₀ R) → IsClassicalSolution (ball x₀ R) A b c f u →
      HolderBound α N f (ball x₀ R) → (∀ x ∈ ball x₀ R, |u x| ≤ N) →
      HolderTwoBound α (C * N) u (ball x₀ (R / 2)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_le_one, fun x₀ A b c f u N _ _ _ _ _ hf hu ↦ ?_⟩
    have hN := hf.nonneg
    have h1 : ∀ x, fderiv ℝ u x = 0 := fun x ↦ Subsingleton.elim _ _
    have h2 : ∀ x, fderiv ℝ (fderiv ℝ u) x = 0 := fun x ↦ Subsingleton.elim _ _
    rw [one_mul]
    exact ⟨holderBound_of_subsingleton hN fun x hx ↦ hu x (ball_subset_ball (by linarith) hx),
      holderBound_of_subsingleton hN fun x _ ↦ by rwa [h1, ContinuousLinearMap.opNorm_zero],
      holderBound_of_subsingleton hN fun x _ ↦ by rwa [h2, ContinuousLinearMap.opNorm_zero]⟩
  have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
  obtain ⟨C, hC, h⟩ := exists_hessian_holder_estimate ⟨d, hd⟩ hα hα1 hlam M (abs_nonneg M)
  refine ⟨2 * (1 + (1 / R) ^ α) / R ^ 2 * (1 + 2 * C), by positivity,
    fun x₀ A b c f u N hlow hA hb hc hu hf huN ↦ ?_⟩
  have hN := hf.nonneg
  have hM : |M| = M := abs_of_nonneg hA.nonneg
  obtain ⟨h1, h2, h3⟩ := h x₀ R N N A b c f u hR
    (hM.symm ▸ isSchauderCoeff_of_holderBound hα.le hR hR1 hlow hA hb hc) hu.contDiffOn hu.equation
    (fun x hx ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans (hf.norm_le x hx))
    (fun x hx y hy ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans
      ((hf.norm_sub_le x hx y hy).trans (mul_dist_rpow_le hN hα.le hR hR1 x y))) huN
  have hsub : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  exact holderTwoBound_of_estimates hα hα1.le (convex_ball _ _) isOpen_ball Subset.rfl hR hR1 hC.le
    hN (hu.contDiffOn.mono hsub) (fun x hx ↦ huN x (hsub hx)) h1 h2 h3

/-- **The estimate in `C^{2,α}` at a flat boundary** with constants which are uniform in the
coefficients. -/
theorem exists_holderTwoBound_halfSpace (d : ℕ) (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (M : ℝ) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ (x₀ : 𝔼 d) (ℓ : (𝔼 d) →L[ℝ] ℝ) (a : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ) (N K : ℝ), ℓ ≠ 0 →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η)) →
      HolderBound α M A (ball x₀ R ∩ halfSpace ℓ a) →
      HolderBound α M b (ball x₀ R ∩ halfSpace ℓ a) →
      HolderBound α M c (ball x₀ R ∩ halfSpace ℓ a) →
      IsClassicalSolution (ball x₀ R ∩ halfSpace ℓ a) A b c f u →
      HolderTwoBound α K u (ball x₀ R ∩ halfSpace ℓ a) →
      (∀ y ∈ ball x₀ R, ℓ y = a → Tendsto u (𝓝[halfSpace ℓ a] y) (𝓝 0)) →
      HolderBound α N f (ball x₀ R ∩ halfSpace ℓ a) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, |u x| ≤ N) →
      HolderTwoBound α (C * N) u (ball x₀ (R / 2) ∩ halfSpace ℓ a) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, le_rfl, fun x₀ ℓ a A b c f u N K hℓ ↦ (hℓ (Subsingleton.elim _ _)).elim⟩
  have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
  obtain ⟨C, hC, h⟩ := exists_hessian_holder_estimate_halfSpace ⟨d, hd⟩ hα hα1 hlam M (abs_nonneg M)
  refine ⟨2 * (1 + (1 / R) ^ α) / R ^ 2 * (1 + 2 * C), by positivity,
    fun x₀ ℓ a A b c f u N K hℓ hlow hsym hA hb hc hu hK hu0 hf huN ↦ ?_⟩
  have hN := hf.nonneg
  have hM : |M| = M := abs_of_nonneg hA.nonneg
  have hopen : IsOpen (ball x₀ R ∩ (halfSpace ℓ a : Set (𝔼 d))) :=
    isOpen_ball.inter (halfSpace ℓ a).isOpen
  have hext : MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 1
      ((halfSpace ℓ a : Set (𝔼 d)).indicator u) :=
    memWkp_indicator_of_tendsto_zero (V := ⟨ball x₀ R, isOpen_ball⟩) (convex_ball _ _)
      measure_ball_lt_top.ne
      (fun x hx ↦ (hu.contDiffOn.contDiffAt (hopen.mem_nhds hx)).differentiableAt two_ne_zero)
      huN (fun x hx ↦ hK.one.norm_le x hx) hu0
  obtain ⟨h1, h2, h3⟩ := h x₀ R N N K ℓ a A b c f u hR hℓ hN hN
    (hM.symm ▸ isSchauderCoeff_of_holderBound hα.le hR hR1 hlow hA hb hc) hsym hu.contDiffOn
    (fun x hx ↦ hK.two.norm_le x hx) hext hu.equation
    (fun x hx ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans (hf.norm_le x hx))
    (fun x hx y hy ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans
      ((hf.norm_sub_le x hx y hy).trans (mul_dist_rpow_le hN hα.le hR hR1 x y))) huN
  have hsub : ball x₀ (R / 2) ∩ (halfSpace ℓ a : Set (𝔼 d)) ⊆ ball x₀ R ∩ halfSpace ℓ a :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  exact holderTwoBound_of_estimates hα hα1.le
    ((convex_ball _ _).inter (convex_halfSpace_gt ℓ.toLinearMap.isLinear a))
    (isOpen_ball.inter (halfSpace ℓ a).isOpen) inter_subset_left hR hR1 hC.le hN
    (hu.contDiffOn.mono hsub) (fun x hx ↦ huN x (hsub hx)) h1 h2 h3

/-- Zero boundary values on the flat side of a chart. -/
theorem BoundaryChart.tendsto_comp_invFun {Ω : Set (𝔼 d)} {x₀ : 𝔼 d} (Φ : BoundaryChart α Ω x₀)
    (hΩ : IsOpen Ω) {u : (𝔼 d) → ℝ} (hu : ∀ x ∈ frontier Ω, Tendsto u (𝓝[Ω] x) (𝓝 0)) {y : 𝔼 d}
    (hy : y ∈ Φ.flatBall Φ.radius) (hyc : Φ.form y = Φ.form (Φ.toFun x₀)) :
    Tendsto (u ∘ Φ.invFun) (𝓝[Φ.halfSpace] y) (𝓝 0) := by
  refine (hu _ (Φ.invFun_mem_frontier hΩ hy hyc)).comp (tendsto_nhdsWithin_iff.2
    ⟨(Φ.contDiff_invFun.continuous.tendsto y).mono_left nhdsWithin_le_nhds, ?_⟩)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy)]
    with z hz hz1
  exact (Φ.invFun_mem_iff z hz1).2 hz

/-- The estimate near a boundary point on the flat side of a chart. -/
theorem BoundaryChart.exists_holderTwoBound_comp_invFun {Ω : Set (𝔼 d)} {x₀ : 𝔼 d}
    (Φ : BoundaryChart α Ω x₀) (hΩ : IsOpen Ω) (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ) (N K : ℝ),
      (∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) →
      (∀ x ∈ Ω, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η)) →
      HolderBound α M A Ω → HolderBound α M b Ω → HolderBound α M c Ω →
      IsClassicalSolution Ω A b c f u → HolderTwoBound α K u Ω →
      (∀ x ∈ frontier Ω, Tendsto u (𝓝[Ω] x) (𝓝 0)) →
      HolderBound α N f Ω → (∀ x ∈ Ω, |u x| ≤ N) →
      HolderTwoBound α (C * N) (u ∘ Φ.invFun) (Φ.flatBall (Φ.radius / 2) ∩ Φ.halfSpace) := by
  obtain ⟨lam', M', hlam', hco⟩ := Φ.exists_coeff_bounds hα hα1.le hlam M
  obtain ⟨C₁, hC₁, h1⟩ :=
    exists_holderTwoBound_halfSpace d hα hα1 hlam' M' Φ.radius_pos Φ.radius_le_one
  obtain ⟨M₁, L, -, hL, -, hΨ, hΨL'⟩ := Φ.exists_bounds_inter hα hα1.le
  have hmaps := Φ.mapsTo_invFun le_rfl
  obtain ⟨C₃, -, h3⟩ := exists_holderTwoBound_comp (F := ℝ) hα.le (Φ.isOpen_flat Φ.radius)
    ((Φ.isOpen_nbhd Φ.radius).inter hΩ) hmaps Φ.contDiff_invFun.contDiffOn hΨ hL hΨL'
  refine ⟨C₁ * (1 + L ^ α), by positivity,
    fun A b c f u N K hlow hsym hA hb hc hu hK hu0 hf huN ↦ ?_⟩
  have hN := hf.nonneg
  have hs : Φ.nbhd Φ.radius ∩ Ω ⊆ Ω := inter_subset_right
  obtain ⟨g1, g2, g3, g4, g5⟩ := hco A b c (fun x hx ↦ hlow x hx.2) (fun x hx ↦ hsym x hx.2)
    (hA.mono hs le_rfl) (hb.mono hs le_rfl) (hc.mono hs le_rfl)
  have hw := (hu.mono hs).comp_invFun Φ hΩ le_rfl
  have h4 := h3 u K (hu.contDiffOn.mono hs) (hK.mono hs le_rfl)
  have h5 := (hf.mono hs le_rfl).comp_of_lipschitz hα.le hmaps hL hΨL'
  have h6 : ∀ y ∈ Φ.flatBall Φ.radius ∩ Φ.halfSpace, |(u ∘ Φ.invFun) y| ≤ (1 + L ^ α) * N :=
    fun y hy ↦ (huN _ (hmaps hy).2).trans
      (le_mul_of_one_le_left hN (le_add_of_nonneg_right (by positivity)))
  rw [mul_assoc]
  exact h1 (Φ.toFun x₀) Φ.form (Φ.form (Φ.toFun x₀)) _ _ _ _ _ _ _ Φ.form_ne_zero g1 g2 g3 g4 g5 hw
    h4 (fun y hy hyc ↦ Φ.tendsto_comp_invFun hΩ hu0 hy hyc) h5 h6

/-- **The estimate in `C^{2,α}` near a boundary point.** -/
theorem BoundaryChart.exists_holderTwoBound {Ω : Set (𝔼 d)} {x₀ : 𝔼 d} (Φ : BoundaryChart α Ω x₀)
    (hΩ : IsOpen Ω) (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ) (N K : ℝ),
      (∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) →
      (∀ x ∈ Ω, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η)) →
      HolderBound α M A Ω → HolderBound α M b Ω → HolderBound α M c Ω →
      IsClassicalSolution Ω A b c f u → HolderTwoBound α K u Ω →
      (∀ x ∈ frontier Ω, Tendsto u (𝓝[Ω] x) (𝓝 0)) →
      HolderBound α N f Ω → (∀ x ∈ Ω, |u x| ≤ N) →
      HolderTwoBound α (C * N) u (Φ.nbhd (Φ.radius / 2) ∩ Ω) := by
  have hrr : Φ.radius / 2 ≤ Φ.radius := half_le_self Φ.radius_pos.le
  obtain ⟨C₁, hC₁, h1⟩ := Φ.exists_holderTwoBound_comp_invFun hΩ hα hα1 hlam M
  obtain ⟨M₁, L, -, hL, hΦ, -, hΦL, -⟩ := Φ.exists_bounds hα hα1.le (Φ.radius / 2)
  obtain ⟨C₂, hC₂, h2⟩ := exists_holderTwoBound_comp (F := ℝ) hα.le
    ((Φ.isOpen_nbhd (Φ.radius / 2)).inter hΩ) (Φ.isOpen_flat _) (Φ.mapsTo_toFun hrr)
    Φ.contDiff_toFun.contDiffOn (hΦ.mono inter_subset_left le_rfl) hL
    fun x hx y hy ↦ hΦL x hx.1 y hy.1
  refine ⟨C₂ * C₁, by positivity, fun A b c f u N K hlow hsym hA hb hc hu hK hu0 hf huN ↦ ?_⟩
  have h5 := h2 (u ∘ Φ.invFun) _ (hu.contDiffOn.comp Φ.contDiff_invFun.contDiffOn
    fun y hy ↦ (Φ.mapsTo_invFun hrr hy).2) (h1 A b c f u N K hlow hsym hA hb hc hu hK hu0 hf huN)
  rw [Φ.comp_invFun_comp_toFun] at h5
  exact h5.mono Subset.rfl (mul_assoc _ _ _).ge

/-- **The global Schauder estimate.** Let `Ω` be a bounded open set with a boundary of class
`C^{2,α}`, `α ∈ (0, 1)`, and let `u ∈ C^{2,α}(Ω)` solve `tr(A D²u) + b·∇u + c u = f` with zero
boundary values. If `A` is symmetric and elliptic and the coefficients are bounded in `C^α(Ω)` by
`M`, then the norm of `u` in `C^{2,α}(Ω)` is bounded by the norm of `f` in `C^α(Ω)` and the supremum
of `|u|`. The constant depends only on `Ω`, `α`, the ellipticity constant and `M`. -/
theorem exists_holderTwoBound_of_isClassicalSolution {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω)
    (hΩb : IsBounded Ω) (hα : 0 < α) (hα1 : α < 1) (hbd : HasHolderBoundary 2 α Ω)
    (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ) (N K : ℝ),
      (∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) →
      (∀ x ∈ Ω, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η)) →
      HolderBound α M A Ω → HolderBound α M b Ω → HolderBound α M c Ω →
      IsClassicalSolution Ω A b c f u → HolderTwoBound α K u Ω →
      (∀ x ∈ frontier Ω, Tendsto u (𝓝[Ω] x) (𝓝 0)) →
      HolderBound α N f Ω → (∀ x ∈ Ω, |u x| ≤ N) → HolderTwoBound α (C * N) u Ω := by
  have hloc : ∀ x ∈ closure Ω, ∃ V ∈ 𝓝 x, ∃ C : ℝ, ∀ (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ) (N K : ℝ),
      (∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) →
      (∀ x ∈ Ω, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η)) →
      HolderBound α M A Ω → HolderBound α M b Ω → HolderBound α M c Ω →
      IsClassicalSolution Ω A b c f u → HolderTwoBound α K u Ω →
      (∀ x ∈ frontier Ω, Tendsto u (𝓝[Ω] x) (𝓝 0)) →
      HolderBound α N f Ω → (∀ x ∈ Ω, |u x| ≤ N) → HolderTwoBound α (C * N) u (V ∩ Ω) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
      have hR : 0 < min r 1 := lt_min hr one_pos
      have hs : ball x (min r 1) ⊆ Ω := (ball_subset_ball (min_le_left _ _)).trans hrΩ
      obtain ⟨C, -, hC⟩ := exists_holderTwoBound_ball d hα hα1 hlam M hR (min_le_right r 1)
      refine ⟨ball x (min r 1 / 2), ball_mem_nhds _ (half_pos hR), C,
        fun A b c f u N K hlow _ hA hb hc hu _ _ hf huN ↦ ?_⟩
      exact (hC x A b c f u N (fun y hy ↦ hlow y (hs hy)) (hA.mono hs le_rfl) (hb.mono hs le_rfl)
        (hc.mono hs le_rfl) (hu.mono hs) (hf.mono hs le_rfl)
        fun y hy ↦ huN y (hs hy)).mono inter_subset_left le_rfl
    · have hxf : x ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨hx, hxΩ⟩
      obtain ⟨Φ⟩ := hbd.nonempty_boundaryChart hα hα1.le hΩ hxf
      obtain ⟨C, -, hC⟩ := Φ.exists_holderTwoBound hΩ hα hα1 hlam M
      exact ⟨_, Φ.nbhd_mem_nhds (half_pos Φ.radius_pos), C, hC⟩
  choose! V hV C hC using hloc
  obtain ⟨C₀, hC₀, h⟩ := exists_holderTwoBound_of_cover (E := 𝔼 d) (F := ℝ) hΩb.isCompact_closure
    subset_closure hα.le hV C
  exact ⟨C₀, hC₀, fun A b c f u N K hlow hsym hA hb hc hu hK hu0 hf huN ↦
    h u N hf.nonneg fun x hx ↦ hC x hx A b c f u N K hlow hsym hA hb hc hu hK hu0 hf huN⟩

end EllipticRegularity
