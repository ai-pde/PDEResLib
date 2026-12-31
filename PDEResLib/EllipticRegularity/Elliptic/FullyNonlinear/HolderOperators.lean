import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.QuadraticImprovement
import PDEResLib.EllipticRegularity.Elliptic.Schauder.PointwiseQuadratic

/-!
# Interior `C^{2,α}` regularity for operators depending on the point

Viscosity solutions of `G(D²u, x) = 0`, where the operators `G(·, x)` are uniformly elliptic and
concave and depend Hölder continuously on `x`, are of class `C^{2,α}` in the interior. The
dependence on `x` may grow linearly in the matrix, as for the equations `tr(A(x) D²u) = f(x)`. The
approximation by quadratic polynomials at one scale is iterated over the scales `θ^k`. This gives a
quadratic polynomial at every point with an error of the order `2 + α`, and therefore the second
derivatives.

## Main definitions

* `IsHolderOperator lam Lam α N L G Ω`: concave operators with
  `|G(M, x) − G(M, y)| ≤ (N + L ‖M‖) |x − y|^α` and `|G(0, x)| ≤ N`.

## Main results

* `exists_quadratic_step`: from the scale `r` to the scale `θ r`.
* `exists_quadratic_approx_origin`: the quadratic polynomial at a point.
* `exists_holderBound_fderiv_fderiv_of_isHolderOperator`: the interior `C^{2,α}` estimate in `B_1`.
* `exists_holderBound_fderiv_fderiv_of_isHolderOperator_ball`: the estimate in `B_r(z)`.

## References

* L. A. Caffarelli, *Interior a priori estimates for solutions of fully nonlinear equations*,
  Ann. of Math. 130 (1989), 189–213.
* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 8.
-/

open Matrix Metric Filter Topology PDEResLib Set
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Iteration over the scales -/

/-- **From the scale `r` to the scale `θ r`.** If a quadratic polynomial `P` with `G(D²P, 0) = 0`
and `‖D²P‖ ≤ A` approximates the solution in `B_r` with the error `r^{2+α}`, and the oscillation of
`G` is at most `δ' (1 + ‖M‖) |x|^α`, where `δ' (1 + A) ≤ δ`, then another polynomial approximates it
in `B_{θr}` with the error `(θr)^{2+α}`. -/
theorem exists_quadratic_step {K A α θ δ δ' r : ℝ} (hα : 0 < α) (hδ' : 0 ≤ δ')
    (hδA : δ' * (1 + A) ≤ δ) (hr : 0 < r) (hr1 : r ≤ 1)
    (himp : ∀ (G : Matrix (Fin d) (Fin d) ℝ → E → ℝ) (u : E → ℝ),
      IsConcaveOperator lam Lam G (ball 0 1) → G 0 0 = 0 → IsOperatorSolution G (ball 0 1) u →
      (∀ x ∈ ball (0 : E) 1, |u x| ≤ 1) → (∀ x ∈ ball (0 : E) 1, ∀ Q,
        |G (symmMatrix Q) x - G (symmMatrix Q) 0| ≤ δ * (1 + ‖Q‖)) →
      ∃ c l B, (∀ v w, B v w = B w v) ∧ G (symmMatrix B) 0 = 0 ∧ |c| ≤ K ∧ ‖l‖ ≤ K ∧ ‖B‖ ≤ K ∧
        ∀ x : E, ‖x‖ ≤ θ → |u x - quadPoly 0 c l B x| ≤ θ ^ (2 + α))
    (hG : IsConcaveOperator lam Lam G (ball 0 1)) (hu : IsOperatorSolution G (ball 0 1) u)
    (hosc : ∀ x ∈ ball (0 : E) 1, ∀ Q,
      |G (symmMatrix Q) x - G (symmMatrix Q) 0| ≤ δ' * (1 + ‖Q‖) * ‖x‖ ^ α) {c : ℝ}
    {l : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v w, B v w = B w v)
    (hGB : G (symmMatrix B) 0 = 0) (hBA : ‖B‖ ≤ A)
    (happ : ∀ x : E, ‖x‖ < 1 → ‖x‖ ≤ r → |u x - quadPoly 0 c l B x| ≤ r ^ (2 + α)) :
    ∃ c' l' B', (∀ v w, B' v w = B' w v) ∧ G (symmMatrix B') 0 = 0 ∧
      |c - c'| ≤ K * r ^ (2 + α) ∧ ‖l - l'‖ ≤ K * r ^ (1 + α) ∧ ‖B - B'‖ ≤ K * r ^ α ∧
      ∀ x : E, ‖x‖ ≤ θ * r → |u x - quadPoly 0 c' l' B' x| ≤ (θ * r) ^ (2 + α) := by
  set a := r ^ (2 + α) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hr _
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  have h2 : a = r ^ 2 * r ^ α := by rw [ha, Real.rpow_add hr, Real.rpow_two]
  have h1 : r ^ (1 + α) = r * r ^ α := by rw [Real.rpow_add hr, Real.rpow_one]
  have hb : a⁻¹ * r ^ 2 = (r ^ α)⁻¹ := by rw [h2]; field_simp
  have hsol := (hu.sub_quadPoly 0 c l B).comp_affine 0 (inv_pos.2 ha0) hr
  rw [hb] at hsol
  have hmem : ∀ x ∈ ball (0 : E) 1, ‖r • x‖ < r := fun x hx ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hx)
  have hsub : MapsTo (fun x : E ↦ 0 + r • x) (ball 0 1) (ball 0 1) := fun x hx ↦ by
    simp only [zero_add, mem_ball_zero_iff]
    exact (hmem x hx).trans_le hr1
  have hshift : ∀ Q : E →L[ℝ] E →L[ℝ] ℝ,
      ((r ^ α)⁻¹)⁻¹ • symmMatrix Q + symmMatrix B = symmMatrix (r ^ α • Q + B) := fun Q ↦ by
    rw [inv_inv, symmMatrix_add, symmMatrix_smul]
  obtain ⟨c₁, l₁, B₁, hB₁, hFB₁, hc, hl, hBn, h⟩ := himp _ _
    (hG.comp (isSymm_symmMatrix B) (inv_pos.2 hrα) (by fun_prop) hsub) (by simp [hGB])
    (hsol.mono hsub) (fun x hx ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.2 ha0), inv_mul_le_iff₀ ha0, mul_one]
      have h3 := hsub hx
      rw [mem_ball_zero_iff] at h3
      refine happ _ h3 ?_
      rw [zero_add]
      exact (hmem x hx).le) (fun x hx Q ↦ by
      have h3 := hosc _ (hsub hx) (r ^ α • Q + B)
      have h4 : ‖r ^ α • Q + B‖ ≤ ‖Q‖ + A := by
        refine ((r ^ α • Q).opNorm_add_le B).trans (add_le_add ((Q.opNorm_smul_le _).trans ?_) hBA)
        rw [Real.norm_of_nonneg hrα.le]
        exact mul_le_of_le_one_left (norm_nonneg Q) (Real.rpow_le_one hr.le hr1 hα.le)
      have h5 : ‖0 + r • x‖ ^ α ≤ r ^ α := by
        rw [zero_add]
        exact Real.rpow_le_rpow (norm_nonneg _) (hmem x hx).le hα.le
      have hA : 0 ≤ A := (norm_nonneg B).trans hBA
      have h6 : δ' * (1 + ‖r ^ α • Q + B‖) ≤ δ * (1 + ‖Q‖) := by
        calc δ' * (1 + ‖r ^ α • Q + B‖) ≤ δ' * ((1 + A) * (1 + ‖Q‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ hδ'
              linarith [mul_nonneg hA (norm_nonneg Q)]
          _ = δ' * (1 + A) * (1 + ‖Q‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hδA (by positivity)
      rw [smul_zero, add_zero, hshift, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hrα),
        inv_mul_le_iff₀ hrα, mul_comm (r ^ α)]
      exact h3.trans (mul_le_mul h6 h5 (by positivity)
        ((mul_nonneg hδ' (by positivity)).trans h6)))
  rw [hshift, smul_zero, add_zero] at hFB₁
  refine ⟨c + a * c₁, l + (r * r ^ α) • l₁, B + r ^ α • B₁, fun v w ↦ ?_, ?_, ?_, ?_, ?_,
    fun x hx ↦ ?_⟩
  · simp only [_root_.add_apply, _root_.smul_apply, hB v w, hB₁ v w]
  · rw [add_comm B]
    exact (mul_eq_zero.1 hFB₁).resolve_left (inv_pos.2 hrα).ne'
  · rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos ha0, mul_comm]
    gcongr
  · rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), h1, mul_comm]
    gcongr
  · have h3 : B - (B + r ^ α • B₁) = (-r ^ α) • B₁ := by
      ext v w
      simp
    rw [h3]
    refine (B₁.opNorm_smul_le _).trans ?_
    rw [norm_neg, Real.norm_of_nonneg hrα.le, mul_comm]
    gcongr
  · have h3 : ‖r⁻¹ • x‖ ≤ θ := by
      rwa [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_comm]
    have h4 := h _ h3
    have h5 : 0 + r • r⁻¹ • x = x := by rw [zero_add, smul_inv_smul₀ hr.ne']
    have h6 : quadPoly 0 (c + a * c₁) (l + (r * r ^ α) • l₁) (B + r ^ α • B₁) x =
        quadPoly 0 c l B x + a * quadPoly 0 c₁ l₁ B₁ (r⁻¹ • x) := by
      simp only [quadPoly, sub_zero, _root_.add_apply, _root_.smul_apply, map_smul, smul_eq_mul, h2]
      field_simp
      ring
    simp only [h5] at h4
    have hθ : 0 ≤ θ := (norm_nonneg _).trans h3
    rw [h6, Real.mul_rpow hθ hr.le, ← ha]
    have h7 : u x - (quadPoly 0 c l B x + a * quadPoly 0 c₁ l₁ B₁ (r⁻¹ • x)) =
        a * (a⁻¹ * (u x - quadPoly 0 c l B x) - quadPoly 0 c₁ l₁ B₁ (r⁻¹ • x)) := by
      field_simp
      ring
    rw [h7, abs_mul, abs_of_pos ha0, mul_comm]
    gcongr

/-- A power with a natural exponent and one with a real exponent commute. -/
theorem pow_rpow_comm {θ : ℝ} (hθ : 0 ≤ θ) (β : ℝ) (k : ℕ) : (θ ^ k) ^ β = (θ ^ β) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hθ, mul_comm, Real.rpow_mul hθ, Real.rpow_natCast]

/-- A sequence with increments of the size `K r^β`, `r = θ^k`, converges with the rate `r^β`. The
constant is the same for all `β ≥ α`. -/
theorem exists_tendsto_of_geometric {G : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    {α β θ K : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hθ1 : θ < 1) (hK : 0 ≤ K) (hβ : α ≤ β) {g : ℕ → G}
    (hg : ∀ k, ‖g k - g (k + 1)‖ ≤ K * (θ ^ k) ^ β) :
    ∃ g', Tendsto g atTop (𝓝 g') ∧ ∀ k, ‖g k - g'‖ ≤ K / (1 - θ ^ α) * (θ ^ k) ^ β := by
  have hθα : θ ^ α < 1 := Real.rpow_lt_one hθ.le hθ1 hα
  have h1 : θ ^ β < 1 := Real.rpow_lt_one hθ.le hθ1 (hα.trans_le hβ)
  have h2 : ∀ k, dist (g k) (g (k + 1)) ≤ K * (θ ^ β) ^ k := fun k ↦ by
    rw [dist_eq_norm, ← pow_rpow_comm hθ.le]
    exact hg k
  obtain ⟨g', hg'⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ h1 h2)
  refine ⟨g', hg', fun k ↦ ?_⟩
  have h3 := dist_le_of_le_geometric_of_tendsto _ _ h1 h2 hg' k
  rw [dist_eq_norm, ← pow_rpow_comm hθ.le] at h3
  refine h3.trans ?_
  have h4 : θ ^ β ≤ θ ^ α := Real.rpow_le_rpow_of_exponent_ge hθ hθ1.le hβ
  rw [div_mul_eq_mul_div]
  gcongr

/-- **Limits of approximating polynomials.** Let `P_k` be polynomials of degree two whose
coefficients change from `k` to `k + 1` by at most `K r^{2+α}`, `K r^{1+α}`, `K r^α` with `r = θ^k`,
and which approximate `u` in `B_r` with the error `r^{2+α}`. Then they converge to a polynomial
which approximates `u` with an error of the order `2 + α`. -/
theorem exists_quadPoly_of_geometric {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α θ K : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hθ1 : θ < 1) (hK : 0 ≤ K) {u : X → ℝ}
    {c : ℕ → ℝ} {l : ℕ → X →L[ℝ] ℝ} {B : ℕ → X →L[ℝ] X →L[ℝ] ℝ} (hB : ∀ k v w, B k v w = B k w v)
    (hc : ∀ k, |c k - c (k + 1)| ≤ K * (θ ^ k) ^ (2 + α))
    (hl : ∀ k, ‖l k - l (k + 1)‖ ≤ K * (θ ^ k) ^ (1 + α))
    (hBk : ∀ k, ‖B k - B (k + 1)‖ ≤ K * (θ ^ k) ^ α)
    (h : ∀ k x, ‖x‖ < 1 → ‖x‖ ≤ θ ^ k → |u x - quadPoly 0 (c k) (l k) (B k) x| ≤
      (θ ^ k) ^ (2 + α)) :
    ∃ c' l' B', (∀ v w, B' v w = B' w v) ∧ ‖B 0 - B'‖ ≤ K / (1 - θ ^ α) ∧
      ∀ x : X, ‖x‖ < 1 → |u x - quadPoly 0 c' l' B' x| ≤
        (1 + 3 * (K / (1 - θ ^ α))) * (θ ^ (2 + α))⁻¹ * ‖x‖ ^ (2 + α) := by
  have hθα : θ ^ α < 1 := Real.rpow_lt_one hθ.le hθ1 hα
  obtain ⟨c', -, hc'⟩ := exists_tendsto_of_geometric (g := c) (β := 2 + α) hα hθ hθ1 hK
    (by linarith) hc
  obtain ⟨l', -, hl'⟩ := exists_tendsto_of_geometric (β := 1 + α) hα hθ hθ1 hK (by linarith) hl
  obtain ⟨B', hBt, hB'⟩ := exists_tendsto_of_geometric (G := X →L[ℝ] X →L[ℝ] ℝ) (g := B) hα hθ
    hθ1 hK le_rfl hBk
  have hG : 0 ≤ K / (1 - θ ^ α) := div_nonneg hK (by linarith)
  set G := K / (1 - θ ^ α)
  have hclose : ∀ k x, ‖x‖ < 1 → ‖x‖ ≤ θ ^ k →
      |u x - quadPoly 0 c' l' B' x| ≤ (1 + 3 * G) * (θ ^ k) ^ (2 + α) := fun k x hx hxk ↦ by
    have hk : 0 < θ ^ k := pow_pos hθ k
    have h1 := h k x hx hxk
    have h2 := abs_quadPoly_le (z := (0 : X)) (c := c k - c') (l := l k - l') (B := B k - B')
      (y := x) (r := θ ^ k) (by simpa using hxk)
    rw [← quadPoly_sub, Pi.sub_apply] at h2
    have h3 : (θ ^ k) ^ (1 + α) * θ ^ k = (θ ^ k) ^ (2 + α) := by
      rw [show 2 + α = 1 + α + 1 by ring, Real.rpow_add hk (1 + α), Real.rpow_one]
    have h4 : (θ ^ k) ^ α * (θ ^ k) ^ 2 = (θ ^ k) ^ (2 + α) := by
      rw [add_comm, Real.rpow_add hk, Real.rpow_two]
    have h5 := hc' k
    rw [Real.norm_eq_abs] at h5
    have h6 : ‖l k - l'‖ * θ ^ k ≤ G * (θ ^ k) ^ (2 + α) := by
      rw [← h3, ← mul_assoc]
      gcongr
      exact hl' k
    have h7 : ‖B k - B'‖ * (θ ^ k) ^ 2 ≤ G * (θ ^ k) ^ (2 + α) := by
      rw [← h4, ← mul_assoc]
      gcongr
      exact hB' k
    have h8 : 0 ≤ G * (θ ^ k) ^ (2 + α) := by positivity
    refine (abs_sub_le _ (quadPoly 0 (c k) (l k) (B k) x) _).trans ?_
    linarith
  refine ⟨c', l', B', fun v w ↦ ?_, by simpa using hB' 0, fun x hx ↦ ?_⟩
  · have h1 : ∀ v w, Tendsto (fun k ↦ B k v w) atTop (𝓝 (B' v w)) := fun v w ↦
      ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) v).continuous.tendsto _).comp hBt)
    refine tendsto_nhds_unique (h1 v w) ?_
    simpa only [hB _ v w] using h1 w v
  · rcases eq_or_ne x 0 with rfl | hx0
    · have h1 : Tendsto (fun k : ℕ ↦ (1 + 3 * G) * (θ ^ k) ^ (2 + α)) atTop (𝓝 0) := by
        simp only [pow_rpow_comm hθ.le]
        have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one hθ.le hθ1 (by linarith : 0 < 2 + α))).const_mul (1 + 3 * G)
        rwa [mul_zero] at h2
      refine (ge_of_tendsto' h1 fun k ↦ hclose k 0 (by simp) (by simp [hθ.le])).trans ?_
      positivity
    · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.2 hx0) hx.le hθ hθ1
      refine (hclose k x hx hk2).trans ?_
      rw [mul_assoc]
      gcongr
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity),
        ← Real.mul_rpow (by positivity) hθ.le, ← pow_succ]
      gcongr

/-- **The quadratic polynomial at the origin.** For a solution in the unit ball with `|u| ≤ 1`,
where `G(0, 0) = 0` and the oscillation of `G` is at most `δ (1 + ‖M‖) |x|^α`, there is a polynomial
of degree two which approximates `u` with the error `C|x|^{2+α}`. -/
theorem exists_quadratic_approx_origin (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ ∀ α, 0 < α → α < α₀ → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ), IsConcaveOperator lam Lam G (ball 0 1) → G 0 0 = 0 →
        IsOperatorSolution G (ball 0 1) u →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, ∀ Q,
          |G (symmMatrix Q) x - G (symmMatrix Q) 0| ≤ δ * (1 + ‖Q‖) * ‖x‖ ^ α) →
        ∃ c l B, (∀ v w, B v w = B w v) ∧ ‖B‖ ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < 1 →
          |u x - quadPoly 0 c l B x| ≤ C * ‖x‖ ^ (2 + α) := by
  obtain ⟨α₀, K, hα₀, hα₀1, hK, himp⟩ := exists_quadratic_improvement d hd hl hlL
  refine ⟨α₀, hα₀, hα₀1, fun α hα hαα ↦ ?_⟩
  obtain ⟨θ, δ, hθ, hθ2, hδ, himp⟩ := himp α hα hαα
  have hθ1 : θ < 1 := by linarith
  have hθα : 0 < 1 - θ ^ α := by linarith [Real.rpow_lt_one hθ.le hθ1 hα]
  have hA : 0 ≤ K / (1 - θ ^ α) := div_nonneg hK.le hθα.le
  refine ⟨δ / (1 + K / (1 - θ ^ α)),
    K / (1 - θ ^ α) + (1 + 3 * (K / (1 - θ ^ α))) * (θ ^ (2 + α))⁻¹, by positivity, by positivity,
    fun G u hG hG0 hu hu1 hosc ↦ ?_⟩
  -- the sequence of polynomials
  let T := ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  let p : ℕ → T → Prop := fun k P ↦ (∀ v w, P.2.2 v w = P.2.2 w v) ∧ G (symmMatrix P.2.2) 0 = 0 ∧
    ‖P.2.2‖ ≤ K / (1 - θ ^ α) * (1 - (θ ^ k) ^ α) ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < 1 → ‖x‖ ≤ θ ^ k →
      |u x - quadPoly 0 P.1 P.2.1 P.2.2 x| ≤ (θ ^ k) ^ (2 + α)
  have hstep : ∀ k P, p k P → ∃ P' : T, p (k + 1) P' ∧ |P.1 - P'.1| ≤ K * (θ ^ k) ^ (2 + α) ∧
      ‖P.2.1 - P'.2.1‖ ≤ K * (θ ^ k) ^ (1 + α) ∧ ‖P.2.2 - P'.2.2‖ ≤ K * (θ ^ k) ^ α := by
    rintro k P ⟨h1, h2, h0, h3⟩
    have hkα : 0 ≤ (θ ^ k) ^ α := by positivity
    obtain ⟨c', l', B', h4, h5, h6, h7, h8, h9⟩ := exists_quadratic_step hα (by positivity)
      (div_mul_cancel₀ δ (by positivity : 1 + K / (1 - θ ^ α) ≠ 0)).le (pow_pos hθ k)
      (pow_le_one₀ hθ.le hθ1.le) himp hG hu hosc h1 h2
      (h0.trans (mul_le_of_le_one_right hA (by linarith))) h3
    refine ⟨(c', l', B'), ⟨h4, h5, ?_, fun x _ hx ↦ ?_⟩, h6, h7, h8⟩
    · have h10 : B' = P.2.2 + -(P.2.2 - B') := by
        ext v w
        simp
      have h11 : ‖B'‖ ≤ ‖P.2.2‖ + ‖P.2.2 - B'‖ := by
        conv_lhs => rw [h10]
        refine (P.2.2.opNorm_add_le _).trans_eq ?_
        rw [ContinuousLinearMap.opNorm_neg]
      refine h11.trans ((add_le_add h0 h8).trans_eq ?_)
      rw [pow_succ', Real.mul_rpow hθ.le (by positivity)]
      field_simp
      ring
    · rw [pow_succ'] at hx ⊢
      exact h9 x hx
  choose! next hnext using hstep
  let P : ℕ → T := fun k ↦ Nat.rec (0, 0, 0) (fun k P ↦ next k P) k
  have hP : ∀ k, p k (P k) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨fun v w ↦ rfl, ?_, ?_, fun x hx _ ↦ ?_⟩
      · exact (congrArg (G · 0) symmMatrix_zero).trans hG0
      · rw [pow_zero, Real.one_rpow, sub_self, mul_zero]
        exact ContinuousLinearMap.opNorm_zero.le
      · simpa [P, quadPoly] using hu1 x (mem_ball_zero_iff.2 hx)
    | succ k ih => exact (hnext k (P k) ih).1
  obtain ⟨c', l', B', hB', hBn, happ⟩ := exists_quadPoly_of_geometric hα hθ hθ1 hK.le
    (fun k ↦ (hP k).1) (fun k ↦ (hnext k (P k) (hP k)).2.1) (fun k ↦ (hnext k (P k) (hP k)).2.2.1)
    (fun k ↦ (hnext k (P k) (hP k)).2.2.2) (fun k ↦ (hP k).2.2.2)
  have h0 : (P 0).2.2 - B' = -B' := zero_sub B'
  rw [h0, ContinuousLinearMap.opNorm_neg] at hBn
  have h1 : 0 ≤ (1 + 3 * (K / (1 - θ ^ α))) * (θ ^ (2 + α))⁻¹ := by positivity
  refine ⟨c', l', B', hB', by linarith, fun x hx ↦ (happ x hx).trans ?_⟩
  gcongr
  linarith

/-! ### Operators with a Hölder continuous dependence on the point -/

/-- The operators `G(·, x)`, `x ∈ Ω`, are uniformly elliptic and concave, and their dependence on
`x` is **Hölder continuous**: `|G(M, x) − G(M, y)| ≤ (N + L ‖M‖) |x − y|^α`. The bound for `G(0, ·)`
is `N`. The matrices are those of bilinear forms, whose norm is used. -/
structure IsHolderOperator (lam Lam α N L : ℝ) (G : Matrix (Fin d) (Fin d) ℝ → E → ℝ) (Ω : Set E) :
    Prop where
  /-- The operators are uniformly elliptic with the same constants. -/
  elliptic : ∀ x ∈ Ω, IsUniformlyElliptic lam Lam fun M ↦ G M x
  /-- The operators are concave on the symmetric matrices. -/
  concave : ∀ x ∈ Ω, ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} fun M ↦ G M x
  /-- The constant `N` is nonnegative. -/
  nonneg : 0 ≤ N
  /-- The constant `L` is nonnegative. -/
  slope_nonneg : 0 ≤ L
  /-- The bound at the matrix zero. -/
  abs_le : ∀ x ∈ Ω, |G 0 x| ≤ N
  /-- The Hölder continuity in the point. -/
  abs_sub_le : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ Q,
    |G (symmMatrix Q) x - G (symmMatrix Q) y| ≤ (N + L * ‖Q‖) * ‖x - y‖ ^ α

/-- Operators with a Hölder continuous dependence on the point depend continuously on it. -/
theorem IsHolderOperator.isConcaveOperator {α N L : ℝ} (hα : 0 < α)
    (hG : IsHolderOperator lam Lam α N L G Ω) : IsConcaveOperator lam Lam G Ω where
  elliptic := hG.elliptic
  concave := hG.concave
  continuousOn := fun M hM ↦ by
    obtain ⟨Q, rfl⟩ := exists_symmMatrix_eq hM
    intro x hx
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Continuous fun y : E ↦ (N + L * ‖Q‖) * ‖y - x‖ ^ α :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
        fun _ ↦ Or.inr hα.le)
    have h2 : Tendsto (fun y : E ↦ (N + L * ‖Q‖) * ‖y - x‖ ^ α) (𝓝[Ω] x) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (h1.tendsto' _ _ (by rw [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero]))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2
    filter_upwards [self_mem_nhdsWithin] with y hy using hG.abs_sub_le y hy x hx Q

/-- A dilation with a ratio at most one preserves the class of the operators. -/
theorem IsHolderOperator.comp_affine {α N L : ℝ} (hα : 0 ≤ α)
    (hG : IsHolderOperator lam Lam α N L G Ω) (z : E) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : MapsTo (fun x ↦ z + r • x) Ω' Ω) :
    IsHolderOperator lam Lam α N L (fun M x ↦ G M (z + r • x)) Ω' where
  elliptic := fun x hx ↦ hG.elliptic _ (h hx)
  concave := fun x hx ↦ hG.concave _ (h hx)
  nonneg := hG.nonneg
  slope_nonneg := hG.slope_nonneg
  abs_le := fun x hx ↦ hG.abs_le _ (h hx)
  abs_sub_le := fun x hx y hy Q ↦ by
    have h1 := hG.nonneg
    have h2 := hG.slope_nonneg
    refine (hG.abs_sub_le _ (h hx) _ (h hy) Q).trans ?_
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) hr1

/-- **Normalization at a point.** For a solution in `B_1` and a point `z ∈ B_{1/2}` there is `t`
such that `u - t|x - z|²/2`, after a dilation by `ρ` and a division by `A`, satisfies the
assumptions of `exists_quadratic_approx_origin`. -/
theorem IsOperatorSolution.exists_normalized_at (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    {M N L A α δ ρ : ℝ} (hα : 0 < α) (hG : IsHolderOperator lam Lam α N L G (ball 0 1))
    (hu : IsOperatorSolution G (ball 0 1) u) (huM : ∀ x ∈ ball (0 : E) 1, |u x| ≤ M) (hA0 : 0 < A)
    (hAM : M + N / lam ≤ A) (hAN : N + L * (N / lam) ≤ δ * A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hLρ : L * ρ ^ α ≤ δ) {z : E} (hz : z ∈ ball (0 : E) (1 / 2)) :
    ∃ t : ℝ, |t| ≤ N / lam ∧ ∃ H : Matrix (Fin d) (Fin d) ℝ → E → ℝ,
      IsConcaveOperator lam Lam H (ball 0 1) ∧ H 0 0 = 0 ∧
      IsOperatorSolution H (ball 0 1) (fun y ↦ A⁻¹ * (u (z + ρ • y) - t * ‖ρ • y‖ ^ 2 / 2)) ∧
      (∀ y ∈ ball (0 : E) 1, |A⁻¹ * (u (z + ρ • y) - t * ‖ρ • y‖ ^ 2 / 2)| ≤ 1) ∧
      ∀ y ∈ ball (0 : E) 1, ∀ Q,
        |H (symmMatrix Q) y - H (symmMatrix Q) 0| ≤ δ * (1 + ‖Q‖) * ‖y‖ ^ α := by
  have hN := hG.nonneg
  have hL := hG.slope_nonneg
  obtain ⟨J, hJ⟩ : ∃ J : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  have hJ1 : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun a b ↦ by
    rw [hJ, one_mul]
    exact norm_inner_le_norm a b
  have hz1 : ‖z‖ < 1 / 2 := mem_ball_zero_iff.1 hz
  have hzb : z ∈ ball (0 : E) 1 := mem_ball_zero_iff.2 (by linarith)
  obtain ⟨t, ht, htb⟩ := (hG.elliptic z hzb).exists_add_smul_one_eq hd hl hlL (M := 0)
    Matrix.isSymm_zero 0
  have htN : |t| ≤ N / lam := by
    refine htb.trans ?_
    rw [zero_sub, abs_neg]
    gcongr
    exact hG.abs_le z hzb
  have hsJ : symmMatrix (t • J) = 0 + t • 1 := by
    rw [symmMatrix_smul, symmMatrix_innerSL hJ, zero_add]
  rw [← hsJ] at ht
  have hn : ∀ x : E, ‖ρ • x‖ = ρ * ‖x‖ := fun x ↦ by rw [norm_smul, Real.norm_of_nonneg hρ.le]
  have hsub : MapsTo (fun x : E ↦ z + ρ • x) (ball 0 1) (ball 0 1) := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [hn]
    have h1 : ρ * ‖x‖ ≤ ρ := mul_le_of_le_one_right hρ.le hx.le
    linarith
  have hquad : ∀ y, quadPoly z 0 0 (t • J) (z + ρ • y) = t * ‖ρ • y‖ ^ 2 / 2 := fun y ↦ by
    simp only [quadPoly, add_sub_cancel_left, _root_.zero_apply, _root_.smul_apply, smul_eq_mul, hJ,
      ← real_inner_self_eq_norm_sq]
    ring
  have hsol := ((hu.sub_quadPoly z 0 0 (t • J)).comp_affine z (inv_pos.2 hA0) hρ).mono hsub
  simp only [hquad] at hsol
  have hc0 : 0 < A⁻¹ * ρ ^ 2 := by positivity
  refine ⟨t, htN, _, (hG.isConcaveOperator hα).comp (isSymm_symmMatrix (t • J)) hc0 (by fun_prop)
    hsub, by simp only [smul_zero, zero_add, add_zero, ht, mul_zero], hsol, fun x hx ↦ ?_,
    fun x hx Q ↦ ?_⟩
  · have h1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    rw [abs_mul, abs_of_pos (inv_pos.2 hA0), inv_mul_le_iff₀ hA0, mul_one, hn]
    have h2 : |t * (ρ * ‖x‖) ^ 2 / 2| ≤ N / lam := by
      rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (ρ * ‖x‖))]
      have h3 : (ρ * ‖x‖) ^ 2 ≤ 1 :=
        pow_le_one₀ (by positivity) (by
          linarith [mul_le_of_le_one_right hρ.le h1.le])
      have h4 := mul_le_of_le_one_right (abs_nonneg t) h3
      linarith [abs_nonneg t]
    refine (abs_sub _ _).trans ?_
    linarith [huM _ (hsub hx)]
  · set c := A⁻¹ * ρ ^ 2
    have h1 : c⁻¹ • symmMatrix Q + symmMatrix (t • J) = symmMatrix (c⁻¹ • Q + t • J) := by
      rw [symmMatrix_add, symmMatrix_smul c⁻¹]
    have h2 : ‖c⁻¹ • Q + t • J‖ ≤ c⁻¹ * ‖Q‖ + N / lam := by
      refine ((c⁻¹ • Q).opNorm_add_le (t • J)).trans
        (add_le_add (Q.opNorm_smul_le _) (J.opNorm_smul_le _)) |>.trans ?_
      rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      gcongr
      exact (mul_le_of_le_one_right (abs_nonneg t) hJ1).trans htN
    have h3 := hG.abs_sub_le _ (hsub hx) z hzb (c⁻¹ • Q + t • J)
    rw [add_sub_cancel_left, hn, Real.mul_rpow hρ.le (norm_nonneg x)] at h3
    have hρα : ρ ^ α ≤ 1 := Real.rpow_le_one hρ.le (by linarith) hα.le
    have h4 : c * (N + L * (N / lam)) ≤ δ := by
      have h5 : c ≤ A⁻¹ :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ.le (by linarith))
      calc c * (N + L * (N / lam)) ≤ A⁻¹ * (δ * A) := by gcongr
        _ = δ := by field_simp
    have hδ : 0 ≤ δ := (by positivity : 0 ≤ L * ρ ^ α).trans hLρ
    have h5 : c * ((N + L * (c⁻¹ * ‖Q‖ + N / lam)) * ρ ^ α) ≤ δ * (1 + ‖Q‖) := by
      have h6 : c * ((N + L * (c⁻¹ * ‖Q‖ + N / lam)) * ρ ^ α) =
          c * (N + L * (N / lam)) * ρ ^ α + L * ρ ^ α * ‖Q‖ := by
        field_simp
        ring
      have h7 : c * (N + L * (N / lam)) * ρ ^ α ≤ δ :=
        (mul_le_of_le_one_right (by positivity) hρα).trans h4
      have h8 : L * ρ ^ α * ‖Q‖ ≤ δ * ‖Q‖ := mul_le_mul_of_nonneg_right hLρ (norm_nonneg Q)
      rw [h6, mul_add δ, mul_one]
      exact add_le_add h7 h8
    rw [smul_zero, add_zero, h1, ← mul_sub, abs_mul, abs_of_pos hc0]
    calc c * |G (symmMatrix (c⁻¹ • Q + t • J)) (z + ρ • x) - G (symmMatrix (c⁻¹ • Q + t • J)) z|
        ≤ c * ((N + L * (c⁻¹ * ‖Q‖ + N / lam)) * (ρ ^ α * ‖x‖ ^ α)) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hc0.le
          gcongr
      _ = c * ((N + L * (c⁻¹ * ‖Q‖ + N / lam)) * ρ ^ α) * ‖x‖ ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)

/-- **The quadratic polynomial at a point.** The constants depend on `L`, which bounds the growth
of the oscillation of the operator in the matrix. -/
theorem exists_quadratic_approx_of_isHolderOperator (d : ℕ) (hd : 0 < d) {lam Lam : ℝ}
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ ∀ α, 0 < α → α < α₀ → ∀ L, 0 ≤ L → ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ) (M N : ℝ),
        IsHolderOperator lam Lam α N L G (ball 0 1) → 0 < M → IsOperatorSolution G (ball 0 1) u →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ M) →
        ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ∃ c l B, (∀ v w, B v w = B w v) ∧ ‖B‖ ≤ C * (M + N) ∧
          ∀ x : EuclideanSpace ℝ (Fin d), ‖x - z‖ ≤ ρ →
            |u x - quadPoly z c l B x| ≤ C * (M + N) * ‖x - z‖ ^ (2 + α) := by
  obtain ⟨α₀, hα₀, hα₀1, horig⟩ := exists_quadratic_approx_origin d hd hl hlL
  refine ⟨α₀, hα₀, hα₀1, fun α hα hαα L hL ↦ ?_⟩
  obtain ⟨δ, C₀, hδ, hC₀, horig⟩ := horig α hα hαα
  obtain ⟨ρ, hLρ, hρ, hρ1⟩ : ∃ ρ : ℝ, L * ρ ^ α ≤ δ ∧ 0 < ρ ∧ ρ < 1 / 2 := by
    have h1 : Continuous fun ρ : ℝ ↦ L * ρ ^ α :=
      continuous_const.mul (Real.continuous_rpow_const hα.le)
    have h2 : Tendsto (fun ρ : ℝ ↦ L * ρ ^ α) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (h1.tendsto' _ _ (by rw [Real.zero_rpow hα.ne', mul_zero]))
    obtain ⟨ρ, h3, h4⟩ := ((h2.eventually (gt_mem_nhds hδ)).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact ⟨ρ, le_of_lt h3, h4⟩
  set D := C₀ * (ρ ^ 2)⁻¹ + 1 + C₀ * (ρ ^ (2 + α))⁻¹ with hD
  have hD0 : 0 < D := by positivity
  refine ⟨ρ / 2, D * (1 + 1 / lam + (1 + L / lam) / δ), by positivity, by positivity,
    fun G u M N hG hM hu huM z hz ↦ ?_⟩
  have hN := hG.nonneg
  obtain ⟨J, hJ⟩ : ∃ J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
    ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  have hJ1 : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun a b ↦ by
    rw [hJ, one_mul]
    exact norm_inner_le_norm a b
  obtain ⟨A, hA⟩ : ∃ A, A = M + N / lam + (N + L * (N / lam)) / δ := ⟨_, rfl⟩
  have hNl : 0 ≤ N / lam := by positivity
  have hNδ : 0 ≤ (N + L * (N / lam)) / δ := by positivity
  have hA0 : 0 < A := by linarith
  have hAMN : A ≤ (1 + 1 / lam + (1 + L / lam) / δ) * (M + N) := by
    have h1 : 0 ≤ (1 / lam + (1 + L / lam) / δ) * M := by positivity
    have h2 : A = M + (1 / lam + (1 + L / lam) / δ) * N := by rw [hA]; ring
    rw [h2]
    linarith
  obtain ⟨t, htN, H, hH, hH0, hsol, hv, hosc⟩ := hu.exists_normalized_at hd hl hlL hα hG huM hA0
    (by linarith) (by rw [← div_le_iff₀' hδ]; linarith) hρ hρ1.le hLρ hz
  obtain ⟨c₁, l₁, B₁, hB₁, hBn, happ⟩ := horig H _ hH hH0 hsol hv hosc
  have hfin : D * A ≤ D * (1 + 1 / lam + (1 + L / lam) / δ) * (M + N) := by
    rw [mul_assoc]
    gcongr
  refine ⟨A * c₁, (A * ρ⁻¹) • l₁, (A * (ρ ^ 2)⁻¹) • B₁ + t • J, fun v w ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · simp only [_root_.add_apply, _root_.smul_apply, hJ, hB₁ v w, real_inner_comm v w]
  · refine ((((A * (ρ ^ 2)⁻¹) • B₁).opNorm_add_le (t • J)).trans (add_le_add (B₁.opNorm_smul_le _)
      (J.opNorm_smul_le _))).trans (le_trans ?_ hfin)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    have h1 : A * (ρ ^ 2)⁻¹ * ‖B₁‖ ≤ A * (ρ ^ 2)⁻¹ * C₀ := by gcongr
    have h2 := mul_le_of_le_one_right (abs_nonneg t) hJ1
    have h3 : 0 ≤ C₀ * (ρ ^ (2 + α))⁻¹ * A := by positivity
    have h4 : D * A = A * (ρ ^ 2)⁻¹ * C₀ + A + C₀ * (ρ ^ (2 + α))⁻¹ * A := by rw [hD]; ring
    linarith
  · have hn : ‖ρ⁻¹ • (x - z)‖ = ρ⁻¹ * ‖x - z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := happ (ρ⁻¹ • (x - z)) (by
      rw [hn, inv_mul_lt_iff₀ hρ]
      linarith)
    rw [smul_inv_smul₀ hρ.ne', hn, add_sub_cancel] at h1
    have h3 : u x - quadPoly z (A * c₁) ((A * ρ⁻¹) • l₁) ((A * (ρ ^ 2)⁻¹) • B₁ + t • J) x =
        A * (A⁻¹ * (u x - t * ‖x - z‖ ^ 2 / 2) - quadPoly 0 c₁ l₁ B₁ (ρ⁻¹ • (x - z))) := by
      simp only [quadPoly, sub_zero, _root_.add_apply, _root_.smul_apply, map_smul, smul_eq_mul, hJ,
        real_inner_self_eq_norm_sq]
      field_simp
      ring
    rw [h3, abs_mul, abs_of_pos hA0]
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow hρ.le] at h1
    have h6 : 0 ≤ ‖x - z‖ ^ (2 + α) := by positivity
    refine (mul_le_mul_of_nonneg_left h1 hA0.le).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right hfin h6))
    have h7 : 0 ≤ (C₀ * (ρ ^ 2)⁻¹ + 1) * A * ‖x - z‖ ^ (2 + α) := by positivity
    have h8 : D * A * ‖x - z‖ ^ (2 + α) = (C₀ * (ρ ^ 2)⁻¹ + 1) * A * ‖x - z‖ ^ (2 + α) +
        A * (C₀ * ((ρ ^ (2 + α))⁻¹ * ‖x - z‖ ^ (2 + α))) := by rw [hD]; ring
    linarith

/-- **The interior `C^{2,α}` estimate for operators depending on the point.** Let `u` be a viscosity
solution of `G(D²u, x) = 0` in `B_1` with `|u| ≤ M`, where the operators `G(·, x)` are uniformly
elliptic and concave with `|G(0, x)| ≤ N` and `|G(M, x) − G(M, y)| ≤ (N + L ‖M‖) |x − y|^α`. If `α`
is below an exponent `α₀(d, λ, Λ)`, then `u` is of class `C²` in `B_{1/2}`, and the bound and the
`α`-Hölder constant of its second derivatives there are at most `C (M + N)`, where `C` depends only
on `d`, `λ`, `Λ`, `α` and `L`. -/
theorem exists_holderBound_fderiv_fderiv_of_isHolderOperator (d : ℕ) (hd : 0 < d) {lam Lam : ℝ}
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ ∀ α, 0 < α → α < α₀ → ∀ L, 0 ≤ L → ∃ C : ℝ, 0 < C ∧
      ∀ (G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ) (M N : ℝ),
        IsHolderOperator lam Lam α N L G (ball 0 1) → 0 < M → IsOperatorSolution G (ball 0 1) u →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ M) →
        ContDiffOn ℝ 2 u (ball 0 (1 / 2)) ∧
          HolderBound α (C * (M + N)) (fderiv ℝ (fderiv ℝ u)) (ball 0 (1 / 2)) := by
  obtain ⟨α₀, hα₀, hα₀1, h⟩ := exists_quadratic_approx_of_isHolderOperator d hd hl hlL
  refine ⟨α₀, hα₀, hα₀1, fun α hα hαα L hL ↦ ?_⟩
  obtain ⟨ρ, C, hρ, hC, h⟩ := h α hα hαα L hL
  refine ⟨(1 + 2 * ((ρ / 2) ^ α)⁻¹) * (73 * C), by positivity, fun G u M N hG hM hu huM ↦ ?_⟩
  have hN := hG.nonneg
  choose! c l B hB hBn happ using h G u M N hG hM hu huM
  obtain ⟨h1, -, h2⟩ := contDiffOn_of_quadratic_approx (A := C * (M + N)) (M := C * (M + N))
    isOpen_ball hα (by linarith) (by positivity) hρ (by positivity) hB hBn happ
  exact ⟨h1, h2.mono subset_rfl (le_of_eq (by ring))⟩

/-- **The interior `C^{2,α}` estimate in `B_r(z)`**, with a constant which depends on `r`. -/
theorem exists_holderBound_fderiv_fderiv_of_isHolderOperator_ball (d : ℕ) (hd : 0 < d)
    {lam Lam : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ ∀ α, 0 < α → α < α₀ → ∀ L, 0 ≤ L → ∀ r, 0 < r → r ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ (G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ) (M N : ℝ) (z : EuclideanSpace ℝ (Fin d)),
        IsHolderOperator lam Lam α N L G (ball z r) → 0 < M → IsOperatorSolution G (ball z r) u →
        (∀ x ∈ ball z r, |u x| ≤ M) →
        ContDiffOn ℝ 2 u (ball z (r / 2)) ∧
          HolderBound α (C * (M + N)) (fderiv ℝ (fderiv ℝ u)) (ball z (r / 2)) := by
  obtain ⟨α₀, hα₀, hα₀1, h⟩ := exists_holderBound_fderiv_fderiv_of_isHolderOperator d hd hl hlL
  refine ⟨α₀, hα₀, hα₀1, fun α hα hαα L hL r hr hr1 ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h α hα hαα L hL
  have hr2 : 1 ≤ (r ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hr.le hr1)
  have hrα : 1 ≤ (r ^ α)⁻¹ := (one_le_inv₀ (by positivity)).2 (Real.rpow_le_one hr.le hr1 hα.le)
  refine ⟨C * (r ^ 2)⁻¹ * (r ^ α)⁻¹, by positivity, fun G u M N z hG hM hu huM ↦ ?_⟩
  have hN := hG.nonneg
  have hr2' : (r ^ 2)⁻¹ * r ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin d), ‖r • x‖ = r * ‖x‖ := fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hsub : MapsTo (fun x : EuclideanSpace ℝ (Fin d) ↦ z + r • x) (ball 0 1) (ball z r) :=
    fun x hx ↦ by
      rw [mem_ball_zero_iff] at hx
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]
      exact mul_lt_of_lt_one_right hr hx
  have hsol := (hu.comp_affine z (inv_pos.2 (pow_pos hr 2)) hr).mono hsub
  simp only [hr2', inv_one, one_mul, one_smul] at hsol
  obtain ⟨h1, h2⟩ := h _ _ ((r ^ 2)⁻¹ * M) N (hG.comp_affine hα.le z hr.le hr1 hsub)
    (by positivity) hsol fun x hx ↦ by
    rw [abs_mul, abs_of_pos (by positivity)]
    gcongr
    exact huM _ (hsub hx)
  set v := fun x ↦ (r ^ 2)⁻¹ * u (z + r • x) with hv
  have hmem : ∀ x ∈ ball z (r / 2), r⁻¹ • (x - z) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
    fun x hx ↦ by
      rw [mem_ball, dist_eq_norm] at hx
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]
      linarith
  have huv : u = fun x ↦ r ^ 2 * v (r⁻¹ • (x - z)) := by
    ext x
    simp only [hv]
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel, mul_inv_cancel_left₀ (by positivity)]
  have hD : ∀ x ∈ ball z (r / 2),
      fderiv ℝ (fderiv ℝ u) x = fderiv ℝ (fderiv ℝ v) (r⁻¹ • (x - z)) := fun x hx ↦ by
    have h3 := ((h1.contDiffAt (isOpen_ball.mem_nhds (hmem x hx))).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
    have h4 := hasFDerivAt_fderiv_comp_affine (r ^ 2) r⁻¹ z x h3.hasFDerivAt
    rw [← huv] at h4
    rw [h4.fderiv, inv_pow, mul_inv_cancel₀ (by positivity), one_smul]
  have hK : C * ((r ^ 2)⁻¹ * M + N) ≤ C * (r ^ 2)⁻¹ * (M + N) := by
    have h3 : N ≤ (r ^ 2)⁻¹ * N := le_mul_of_one_le_left hN hr2
    rw [mul_assoc, mul_add _ M N]
    gcongr
  constructor
  · rw [huv]
    refine contDiffOn_const.mul (h1.comp (by fun_prop) hmem)
  · refine ⟨by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [hD x hx]
      refine (h2.norm_le _ (hmem x hx)).trans (hK.trans ?_)
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hrα) (by positivity)
    · rw [hD x hx, hD y hy]
      refine (h2.norm_sub_le _ (hmem x hx) _ (hmem y hy)).trans ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv,
        Real.norm_of_nonneg hr.le, Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.inv_rpow hr.le]
      calc C * ((r ^ 2)⁻¹ * M + N) * ((r ^ α)⁻¹ * ‖x - y‖ ^ α)
          ≤ C * (r ^ 2)⁻¹ * (M + N) * ((r ^ α)⁻¹ * ‖x - y‖ ^ α) := by gcongr
        _ = _ := by ring

end EllipticRegularity
