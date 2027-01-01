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

/-! ### Rescaling and iteration -/

/-- The change of a coefficient `v` to `v + r w` with `‖w‖ ≤ K` is at most `K r`. -/
theorem norm_sub_add_smul_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] {v w : V}
    {K r : ℝ} (hr : 0 ≤ r) (hw : ‖w‖ ≤ K) : ‖v - (v + r • w)‖ ≤ K * r := by
  rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr, mul_comm]
  gcongr

/-- **Dependent choice along an invariant.** If every element with the property `p k` has a
successor with the property `p (k + 1)` which is related to it by `q k`, then there is a sequence
of such elements with a given start. -/
theorem exists_seq_of_forall_exists_succ {T : Type*} {p : ℕ → T → Prop} {q : ℕ → T → T → Prop}
    {x₀ : T} (h0 : p 0 x₀) (h : ∀ k x, p k x → ∃ y, p (k + 1) y ∧ q k x y) :
    ∃ x : ℕ → T, x 0 = x₀ ∧ ∀ k, p k (x k) ∧ q k (x k) (x (k + 1)) := by
  have : Nonempty T := ⟨x₀⟩
  choose! next hnext using h
  let x : ℕ → T := fun k ↦ Nat.rec x₀ next k
  have hx : ∀ k, p k (x k) := fun k ↦ by
    induction k with
    | zero => exact h0
    | succ k ih => exact (hnext k _ ih).1
  exact ⟨x, rfl, fun k ↦ ⟨hx k, (hnext k _ (hx k)).2⟩⟩

/-- **The oscillation of a rescaled operator.** If the oscillation of `G(M, ·)` between two points
is at most `(N + L ‖M‖) τ s`, then that of `c G(c⁻¹ M + B, ·)` is at most `δ (1 + ‖M‖) s`, where
`δ` bounds `c (N + L ‖B‖) τ` and `L τ`. -/
theorem abs_rescaled_sub_le {X : Type*} {H : Matrix (Fin d) (Fin d) ℝ → X → ℝ} {x y : X}
    {B : E →L[ℝ] E →L[ℝ] ℝ} {c N L b τ s δ : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (hs : 0 ≤ s) (hB : ‖B‖ ≤ b) (h1 : c * (N + L * b) * τ ≤ δ) (h2 : L * τ ≤ δ)
    (h : ∀ Q, |H (symmMatrix Q) x - H (symmMatrix Q) y| ≤ (N + L * ‖Q‖) * (τ * s))
    (Q : E →L[ℝ] E →L[ℝ] ℝ) :
    |c * H (c⁻¹ • symmMatrix Q + symmMatrix B) x - c * H (c⁻¹ • symmMatrix Q + symmMatrix B) y| ≤
      δ * (1 + ‖Q‖) * s := by
  have h3 : ‖c⁻¹ • Q + B‖ ≤ c⁻¹ * ‖Q‖ + b := by
    refine ((c⁻¹ • Q).opNorm_add_le B).trans (add_le_add ((Q.opNorm_smul_le _).trans_eq ?_) hB)
    rw [Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
  have h4 := h (c⁻¹ • Q + B)
  rw [symmMatrix_add, symmMatrix_smul] at h4
  rw [← mul_sub, abs_mul, abs_of_pos hc]
  calc _ ≤ c * ((N + L * (c⁻¹ * ‖Q‖ + b)) * (τ * s)) := by
        gcongr
        exact h4.trans (by gcongr)
    _ = (c * (N + L * b) * τ + L * τ * ‖Q‖) * s := by
        field_simp
        ring
    _ ≤ (δ + δ * ‖Q‖) * s := by gcongr
    _ = _ := by ring

/-- The constant of the normalization: after a dilation by `ρ ≤ 1` and a division by `A`, a
quantity `K ≤ δ A` becomes at most `δ`. -/
theorem inv_mul_sq_mul_rpow_le {A K α δ ρ : ℝ} (hA : 0 < A) (hK : 0 ≤ K) (hKA : K ≤ δ * A)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : 0 ≤ α) : A⁻¹ * ρ ^ 2 * K * ρ ^ α ≤ δ := by
  have h1 : ρ ^ 2 * ρ ^ α ≤ 1 :=
    (mul_le_of_le_one_right (sq_nonneg ρ) (Real.rpow_le_one hρ.le hρ1 hα)).trans
      (pow_le_one₀ hρ.le hρ1)
  calc A⁻¹ * ρ ^ 2 * K * ρ ^ α = A⁻¹ * K * (ρ ^ 2 * ρ ^ α) := by ring
    _ ≤ A⁻¹ * K := mul_le_of_le_one_right (by positivity) h1
    _ ≤ δ := by rwa [inv_mul_le_iff₀ hA, mul_comm A]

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
  have hmem : ∀ x ∈ ball (0 : E) 1, ‖0 + r • x‖ < r := fun x hx ↦
    mem_ball_zero_iff.1 (mapsTo_affine_ball 0 hr hx)
  have hsub := (mapsTo_affine_ball (0 : E) hr).mono_right (ball_subset_ball hr1)
  have hδ'δ : δ' ≤ δ := (le_mul_of_one_le_right hδ'
    (by linarith [(ContinuousLinearMap.opNorm_nonneg B).trans hBA])).trans hδA
  obtain ⟨c₁, l₁, B₁, hB₁, hFB₁, hc, hl, hBn, h⟩ := himp _ _
    (hG.comp (isSymm_symmMatrix B) (inv_pos.2 hrα) (by fun_prop) hsub) (by simp [hGB])
    (hsol.mono hsub) (fun x hx ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.2 ha0), inv_mul_le_iff₀ ha0, mul_one]
      exact happ _ ((hmem x hx).trans_le hr1) (hmem x hx).le) (fun x hx Q ↦ by
      rw [smul_zero, add_zero, ← mul_one (δ * _)]
      refine abs_rescaled_sub_le (N := δ') (L := δ') (inv_pos.2 hrα) hδ' hrα.le zero_le_one hBA
        (by field_simp; linarith) ((mul_le_of_le_one_right hδ'
          (Real.rpow_le_one hr.le hr1 hα.le)).trans hδ'δ) (fun Q ↦ (hosc _ (hsub hx) Q).trans ?_) Q
      rw [mul_one, ← mul_one_add]
      gcongr
      exact (hmem x hx).le)
  rw [inv_inv, ← symmMatrix_smul, ← symmMatrix_add, smul_zero, add_zero] at hFB₁
  refine ⟨c + a * c₁, l + (r * r ^ α) • l₁, B + r ^ α • B₁, fun v w ↦ ?_, ?_,
    norm_sub_add_smul_le (V := ℝ) ha0.le hc, by
      rw [h1]
      exact norm_sub_add_smul_le (mul_pos hr hrα).le hl,
    norm_sub_add_smul_le (V := E →L[ℝ] E →L[ℝ] ℝ) hrα.le hBn, fun x hx ↦ ?_⟩
  · simp only [_root_.add_apply, _root_.smul_apply, hB v w, hB₁ v w]
  · rw [add_comm B]
    exact (mul_eq_zero.1 hFB₁).resolve_left (inv_pos.2 hrα).ne'
  · obtain ⟨y, rfl⟩ : ∃ y, r • y = x := ⟨r⁻¹ • x, smul_inv_smul₀ hr.ne' x⟩
    have h3 : ‖y‖ ≤ θ := by
      rwa [norm_smul, Real.norm_of_nonneg hr.le, mul_comm, mul_le_mul_iff_left₀ hr] at hx
    have h4 := h y h3
    have h5 : u (r • y) - quadPoly 0 (c + a * c₁) (l + (r * r ^ α) • l₁) (B + r ^ α • B₁) (r • y) =
        a * (a⁻¹ * (u (0 + r • y) - quadPoly 0 c l B (0 + r • y)) - quadPoly 0 c₁ l₁ B₁ y) := by
      rw [mul_sub, mul_inv_cancel_left₀ ha0.ne', h2, zero_add]
      simp only [quadPoly, sub_zero, _root_.add_apply, _root_.smul_apply, map_smul, smul_eq_mul]
      ring
    rw [h5, abs_mul, abs_of_pos ha0, Real.mul_rpow ((norm_nonneg _).trans h3) hr.le, mul_comm]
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

/-- The limit of symmetric bilinear forms is symmetric. -/
theorem apply_comm_of_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : ℕ → X →L[ℝ] X →L[ℝ] ℝ} {B' : X →L[ℝ] X →L[ℝ] ℝ} (hB : ∀ k v w, B k v w = B k w v)
    (h : Tendsto B atTop (𝓝 B')) (v w : X) : B' v w = B' w v := by
  have h1 : ∀ v w, Tendsto (fun k ↦ B k v w) atTop (𝓝 (B' v w)) := fun v w ↦
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) v).continuous.tendsto _).comp h)
  refine tendsto_nhds_unique (h1 v w) ?_
  simpa only [hB _ v w] using h1 w v

/-- A bound of the order `β` for a coefficient of degree `n` gives a bound of the order `β + n`. -/
theorem mul_pow_le_mul_rpow {x G r β γ : ℝ} {n : ℕ} (hr : 0 < r) (hγ : γ = β + n)
    (h : x ≤ G * r ^ β) : x * r ^ n ≤ G * r ^ γ := by
  rw [hγ, Real.rpow_add_natCast hr.ne', ← mul_assoc]
  gcongr

/-- The bound for a sequence with increments of the size `K r^α`, `r = θ^k`, in one step. -/
theorem norm_le_of_geometric_step {G : Type*} [NormedAddCommGroup G] {α θ K : ℝ} (hθ : 0 < θ)
    (hθα : 0 < 1 - θ ^ α) {k : ℕ} {g g' : G}
    (h0 : ‖g‖ ≤ K / (1 - θ ^ α) * (1 - (θ ^ k) ^ α)) (h : ‖g - g'‖ ≤ K * (θ ^ k) ^ α) :
    ‖g'‖ ≤ K / (1 - θ ^ α) * (1 - (θ ^ (k + 1)) ^ α) := by
  refine ((norm_le_norm_add_norm_sub g g').trans (add_le_add h0 h)).trans_eq ?_
  rw [pow_succ', Real.mul_rpow hθ.le (by positivity)]
  field_simp
  ring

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
    have h5 := hc' k
    rw [Real.norm_eq_abs] at h5
    have h6 := mul_pow_le_mul_rpow (n := 1) (γ := 2 + α) hk (by push_cast; ring) (hl' k)
    rw [pow_one] at h6
    have h7 := mul_pow_le_mul_rpow (n := 2) (γ := 2 + α) hk (by push_cast; ring) (hB' k)
    have h8 : 0 ≤ G * (θ ^ k) ^ (2 + α) := by positivity
    refine (abs_sub_le _ (quadPoly 0 (c k) (l k) (B k) x) _).trans ?_
    linarith
  exact ⟨c', l', B', apply_comm_of_tendsto hB hBt, by simpa using hB' 0, fun x hx ↦
    le_rpow_of_forall_pow hθ hθ1 (by linarith) (by positivity) (norm_nonneg x) hx.le
      fun k hk ↦ hclose k x hx hk⟩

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
  obtain ⟨P, hP0, hP⟩ := exists_seq_of_forall_exists_succ (T := T) (x₀ := (0, 0, 0))
    (p := fun k P ↦ (∀ v w, P.2.2 v w = P.2.2 w v) ∧ G (symmMatrix P.2.2) 0 = 0 ∧
      ‖P.2.2‖ ≤ K / (1 - θ ^ α) * (1 - (θ ^ k) ^ α) ∧ ∀ x, ‖x‖ < 1 → ‖x‖ ≤ θ ^ k →
        |u x - quadPoly 0 P.1 P.2.1 P.2.2 x| ≤ (θ ^ k) ^ (2 + α))
    (q := fun k P P' ↦ |P.1 - P'.1| ≤ K * (θ ^ k) ^ (2 + α) ∧
      ‖P.2.1 - P'.2.1‖ ≤ K * (θ ^ k) ^ (1 + α) ∧ ‖P.2.2 - P'.2.2‖ ≤ K * (θ ^ k) ^ α)
    ⟨fun v w ↦ rfl, (congrArg (G · 0) symmMatrix_zero).trans hG0, by
      rw [pow_zero, Real.one_rpow, sub_self, mul_zero]
      exact ContinuousLinearMap.opNorm_zero.le,
      fun x hx _ ↦ by simpa [quadPoly] using hu1 x (mem_ball_zero_iff.2 hx)⟩ (by
    rintro k P ⟨h1, h2, h0, h3⟩
    have hkα : 0 ≤ (θ ^ k) ^ α := by positivity
    obtain ⟨c', l', B', h4, h5, h6, h7, h8, h9⟩ := exists_quadratic_step hα (by positivity)
      (div_mul_cancel₀ δ (by positivity : 1 + K / (1 - θ ^ α) ≠ 0)).le (pow_pos hθ k)
      (pow_le_one₀ hθ.le hθ1.le) himp hG hu hosc h1 h2
      (h0.trans (mul_le_of_le_one_right hA (by linarith))) h3
    have h10 := norm_le_of_geometric_step
      (G := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) hθ hθα h0 h8
    refine ⟨(c', l', B'), ⟨h4, h5, h10, fun x _ hx ↦ ?_⟩, h6, h7, h8⟩
    rw [pow_succ'] at hx ⊢
    exact h9 x hx)
  obtain ⟨c', l', B', hB', hBn, happ⟩ := exists_quadPoly_of_geometric hα hθ hθ1 hK.le
    (fun k ↦ (hP k).1.1) (fun k ↦ (hP k).2.1) (fun k ↦ (hP k).2.2.1) (fun k ↦ (hP k).2.2.2)
    (fun k ↦ (hP k).1.2.2.2)
  rw [hP0, show ((0, 0, 0) : T).2.2 - B' = -B' from zero_sub B', ContinuousLinearMap.opNorm_neg]
    at hBn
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
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_mul_rpow_zero (N + L * ‖Q‖) hα
        ((tendsto_norm_sub_self x).mono_left nhdsWithin_le_nhds))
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
  obtain ⟨J, hJ, hJ1⟩ : ∃ J : E →L[ℝ] E →L[ℝ] ℝ, (∀ a b, J a b = ⟪a, b⟫) ∧ ‖J‖ ≤ 1 :=
    ⟨innerSL ℝ, fun _ _ ↦ rfl, norm_innerSL_le ℝ⟩
  have hzb : z ∈ ball (0 : E) 1 := ball_subset_ball (by norm_num) hz
  obtain ⟨t, ht, htb⟩ := (hG.elliptic z hzb).exists_add_smul_one_eq hd hl hlL (M := 0)
    Matrix.isSymm_zero 0
  have htN : |t| ≤ N / lam := by
    refine htb.trans ?_
    rw [zero_sub, abs_neg]
    gcongr
    exact hG.abs_le z hzb
  rw [← symmMatrix_innerSL hJ, zero_add, ← symmMatrix_smul] at ht
  have hn : ∀ x : E, ‖ρ • x‖ = ρ * ‖x‖ := fun x ↦ by rw [norm_smul, Real.norm_of_nonneg hρ.le]
  have hsub : MapsTo (fun x : E ↦ z + ρ • x) (ball 0 1) (ball 0 1) :=
    (mapsTo_affine_ball z hρ).mono_right (ball_subset_ball' (by linarith [mem_ball.1 hz]))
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
  · rw [abs_mul, abs_of_pos (inv_pos.2 hA0), inv_mul_le_iff₀ hA0, mul_one, hn]
    have h3 : (ρ * ‖x‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
      ((mul_le_of_le_one_right hρ.le (mem_ball_zero_iff.1 hx).le).trans (by linarith))
    have h2 : |t * (ρ * ‖x‖) ^ 2 / 2| ≤ N / lam := by
      rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (ρ * ‖x‖))]
      linarith [abs_nonneg t, mul_le_of_le_one_right (abs_nonneg t) h3]
    exact (abs_sub _ _).trans (by linarith [huM _ (hsub hx)])
  · rw [smul_zero, add_zero]
    refine abs_rescaled_sub_le hc0 hL (by positivity) (by positivity)
      (((J.opNorm_smul_le t).trans (mul_le_of_le_one_right (norm_nonneg t) hJ1)).trans htN)
      (inv_mul_sq_mul_rpow_le hA0 (by positivity) hAN hρ (by linarith) hα.le) hLρ (fun Q ↦ ?_) Q
    have h3 := hG.abs_sub_le _ (hsub hx) z hzb Q
    rwa [add_sub_cancel_left, hn, Real.mul_rpow hρ.le (norm_nonneg x)] at h3

/-- A bound `C₀ s^β` after a dilation by `ρ` and a division by `A` is a bound `K (ρ s)^β` for the
original quantity. -/
theorem mul_le_mul_rpow_of_rescale {A C₀ D K β ρ s x : ℝ} (hA : 0 < A) (hρ : 0 < ρ)
    (hD : C₀ * (ρ ^ β)⁻¹ ≤ D) (hK : D * A ≤ K) (hs : 0 ≤ s) (h : x ≤ C₀ * s ^ β) :
    A * x ≤ K * (ρ * s) ^ β := by
  have h1 : C₀ ≤ D * ρ ^ β := (mul_inv_le_iff₀ (by positivity)).1 hD
  rw [Real.mul_rpow hρ.le hs]
  calc A * x ≤ A * (D * ρ ^ β * s ^ β) := by
        gcongr
        exact h.trans (by gcongr)
    _ = D * A * (ρ ^ β * s ^ β) := by ring
    _ ≤ _ := by gcongr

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
  obtain ⟨ρ, hρ, hρ1, hLρ⟩ := exists_mul_rpow_le_of_pos hα L hδ one_half_pos
  obtain ⟨D, hD1, hD2⟩ : ∃ D, C₀ * (ρ ^ 2)⁻¹ + 1 ≤ D ∧ C₀ * (ρ ^ (2 + α))⁻¹ ≤ D :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD1
  refine ⟨ρ / 2, D * (1 + 1 / lam + (1 + L / lam) / δ), by positivity, by positivity,
    fun G u M N hG hM hu huM z hz ↦ ?_⟩
  have hN := hG.nonneg
  obtain ⟨J, hJ, hJ1⟩ : ∃ J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
    (∀ a b, J a b = ⟪a, b⟫) ∧ ‖J‖ ≤ 1 := ⟨innerSL ℝ, fun _ _ ↦ rfl, norm_innerSL_le ℝ⟩
  obtain ⟨A, hA⟩ : ∃ A, A = M + N / lam + (N + L * (N / lam)) / δ := ⟨_, rfl⟩
  have hNl : 0 ≤ N / lam := by positivity
  have hNδ : 0 ≤ (N + L * (N / lam)) / δ := by positivity
  have hA0 : 0 < A := by linarith
  have hfin : D * A ≤ D * (1 + 1 / lam + (1 + L / lam) / δ) * (M + N) := by
    have h1 : 0 ≤ (1 / lam + (1 + L / lam) / δ) * M + N := by positivity
    have h2 : A = M + (1 / lam + (1 + L / lam) / δ) * N := by rw [hA]; ring
    rw [mul_assoc, h2]
    gcongr
    linarith
  obtain ⟨t, htN, H, hH, hH0, hsol, hv, hosc⟩ := hu.exists_normalized_at hd hl hlL hα hG huM hA0
    (by linarith) (by rw [← div_le_iff₀' hδ]; linarith) hρ hρ1.le hLρ hz
  obtain ⟨c₁, l₁, B₁, hB₁, hBn, happ⟩ := horig H _ hH hH0 hsol hv hosc
  refine ⟨A * c₁, (A * ρ⁻¹) • l₁, (A * (ρ ^ 2)⁻¹) • B₁ + t • J, fun v w ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · simp only [_root_.add_apply, _root_.smul_apply, hJ, hB₁ v w, real_inner_comm v w]
  · refine ((((A * (ρ ^ 2)⁻¹) • B₁).opNorm_add_le (t • J)).trans (add_le_add (B₁.opNorm_smul_le _)
      (J.opNorm_smul_le _))).trans (le_trans ?_ hfin)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    calc _ ≤ A * (ρ ^ 2)⁻¹ * C₀ + A * 1 := by
          gcongr
          linarith
      _ = (C₀ * (ρ ^ 2)⁻¹ + 1) * A := by ring
      _ ≤ D * A := by gcongr
  · obtain ⟨y, rfl⟩ : ∃ y, z + ρ • y = x :=
      ⟨ρ⁻¹ • (x - z), by rw [smul_inv_smul₀ hρ.ne', add_sub_cancel]⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le] at hx ⊢
    have h1 := happ y (by nlinarith)
    have h3 : u (z + ρ • y) -
        quadPoly z (A * c₁) ((A * ρ⁻¹) • l₁) ((A * (ρ ^ 2)⁻¹) • B₁ + t • J) (z + ρ • y) =
        A * (A⁻¹ * (u (z + ρ • y) - t * ‖ρ • y‖ ^ 2 / 2) - quadPoly 0 c₁ l₁ B₁ y) := by
      simp only [quadPoly, sub_zero, add_sub_cancel_left, _root_.add_apply, _root_.smul_apply,
        map_smul, smul_eq_mul, hJ, ← real_inner_self_eq_norm_sq, real_inner_smul_left,
        real_inner_smul_right]
      field_simp
      ring
    rw [h3, abs_mul, abs_of_pos hA0]
    exact mul_le_mul_rpow_of_rescale hA0 hρ hD2 hfin (norm_nonneg y) h1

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
  refine ⟨(1 + r⁻¹ ^ α) * (C * (r ^ 2)⁻¹), by positivity, fun G u M N z hG hM hu huM ↦ ?_⟩
  have hN := hG.nonneg
  have hr2 : (r ^ 2)⁻¹ * r ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hsub := mapsTo_affine_ball z hr
  have hsol := (hu.comp_affine z (inv_pos.2 (pow_pos hr 2)) hr).mono hsub
  simp only [hr2, inv_one, one_mul, one_smul] at hsol
  obtain ⟨h1, h2⟩ := h _ _ ((r ^ 2)⁻¹ * M) N (hG.comp_affine hα.le z hr.le hr1 hsub)
    (by positivity) hsol fun x hx ↦ by
    rw [abs_mul, abs_of_pos (by positivity)]
    gcongr
    exact huM _ (hsub hx)
  set v := fun x ↦ (r ^ 2)⁻¹ * u (z + r • x) with hv
  have hmem : MapsTo (fun x ↦ r⁻¹ • (x - z)) (ball z (r / 2)) (ball 0 (1 / 2)) := fun x hx ↦ by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]
    linarith [mem_ball_iff_norm.1 hx]
  have huv : u = fun x ↦ r ^ 2 * v (r⁻¹ • (x - z)) := by
    ext x
    simp only [hv]
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel, mul_inv_cancel_left₀ (by positivity)]
  have hD : EqOn (fderiv ℝ (fderiv ℝ u)) (fun x ↦ fderiv ℝ (fderiv ℝ v) (r⁻¹ • (x - z)))
      (ball z (r / 2)) := fun x hx ↦ by
    have h3 := ((h1.contDiffAt (isOpen_ball.mem_nhds (hmem hx))).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
    have h4 := hasFDerivAt_fderiv_comp_affine (r ^ 2) r⁻¹ z x h3.hasFDerivAt
    rw [← huv] at h4
    rw [h4.fderiv, inv_pow, mul_inv_cancel₀ (by positivity), one_smul]
  refine ⟨huv ▸ contDiffOn_const.mul (h1.comp (by fun_prop) hmem),
    ((h2.comp_of_lipschitz hα.le hmem (inv_nonneg.2 hr.le) fun x _ y _ ↦ ?_).congr hD).mono
      subset_rfl ?_⟩
  · rw [dist_smul₀, dist_sub_right, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  · have h3 : N ≤ (r ^ 2)⁻¹ * N :=
      le_mul_of_one_le_left hN ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ hr.le hr1))
    rw [mul_assoc, mul_assoc C, mul_add _ M N]
    gcongr

end EllipticRegularity
