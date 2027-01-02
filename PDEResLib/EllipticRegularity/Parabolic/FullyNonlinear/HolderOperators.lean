import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.HolderOperators
import PDEResLib.EllipticRegularity.Parabolic.FullyNonlinear.PolynomialImprovement

/-!
# Interior `C^{2+α,1+α/2}` regularity for parabolic operators depending on the point
 Viscosity solutions of `G(D²u, z) − ∂ₜu = 0`, where the operators `G(·, z)` are uniformly elliptic
and concave and depend Hölder continuously on `z = (t, x)` for the parabolic distance, have Hölder
continuous derivatives `D²u` and `∂ₜu` in the interior. The approximation by polynomials of
parabolic degree two at one scale is iterated over the scales `θ^k`.

## Main definitions

* `IsParabolicHolderOperator lam Lam α N L G U`: concave operators with
  `|G(M, z) − G(M, w)| ≤ (N + L ‖M‖) d(z, w)^α` and `|G(0, z)| ≤ N`.

## Main results

* `exists_parabolic_step`: from the scale `r` to the scale `θ r`.
* `exists_parabPoly_of_geometric`: limits of approximating polynomials.
* `exists_parabolic_approx_origin`: the polynomial at a point.
* `exists_parabolicHolderBound_of_isParabolicHolderOperator`: the interior estimate.
* `exists_parabolicHolderBound_of_holder`: the case `F(D²u) − ∂ₜu = f` with a Hölder continuous `f`.

## References

* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: II*, Comm. Pure Appl.
  Math. 45 (1992), 141–178.
-/

open Matrix Metric Filter Topology PDEResLib Set

noncomputable section

namespace EllipticRegularity.Parabolic

/-- The space `ℝᵈ`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {lam Lam : ℝ} {G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ}
  {u : ℝ × (𝔼 d) → ℝ} {U : Set (ℝ × 𝔼 d)}

/-! ### Dilations -/

/-- The parabolic distance under a parabolic dilation. -/
theorem parabolicDist_parabolicMap (z₀ : ℝ × 𝔼 d) {r : ℝ} (hr : 0 ≤ r) (y z : ℝ × 𝔼 d) :
    parabolicDist (parabolicMap z₀ r y) (parabolicMap z₀ r z) = r * parabolicDist y z := by
  have h1 : z₀.1 + r ^ 2 * y.1 - (z₀.1 + r ^ 2 * z.1) = r ^ 2 * (y.1 - z.1) := by ring
  simp only [parabolicDist, parabolicMap]
  rw [h1, abs_mul, abs_of_nonneg (sq_nonneg r), Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr,
    dist_add_left, dist_smul₀, Real.norm_of_nonneg hr, mul_max_of_nonneg _ _ hr]

/-- A parabolic dilation maps the unit cylinder to the cylinder with the radius `r`. -/
theorem mapsTo_parabolicMap_cylinder (z₀ : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r) :
    MapsTo (parabolicMap z₀ r) (cylinder 0 1) (cylinder z₀ r) := fun y hy ↦ by
  have h1 := preimage_parabolicMap_Ioc_prod_ball z₀ hr (-1) 0 1 0
  simp only [mul_neg, mul_one, ← sub_eq_add_neg, mul_zero, add_zero, smul_zero] at h1
  have h2 : cylinder (0 : ℝ × 𝔼 d) 1 = Ioc (-1) 0 ×ˢ ball 0 1 := by simp [cylinder]
  rwa [h2, ← h1] at hy

/-- Every point of the closed cylinder with the radius `r ρ` is the image of a point of the closed
cylinder with the radius `ρ` under a parabolic dilation. -/
theorem exists_mem_closedCylinder_parabolicMap_eq {z₀ y : ℝ × 𝔼 d} {r ρ : ℝ} (hr : 0 < r)
    (hy : y ∈ closedCylinder z₀ (r * ρ)) :
    ∃ y' ∈ closedCylinder (0 : ℝ × 𝔼 d) ρ, parabolicMap z₀ r y' = y := by
  have h1 := preimage_parabolicMap_Icc_prod_closedBall z₀ hr (-ρ ^ 2) 0 ρ 0
  simp only [mul_neg, ← mul_pow, ← sub_eq_add_neg, mul_zero, add_zero, smul_zero] at h1
  refine ⟨_, ?_, parabolicMap_div_smul z₀ y hr.ne'⟩
  have h2 : closedCylinder (0 : ℝ × 𝔼 d) ρ = Icc (-ρ ^ 2) 0 ×ˢ closedBall 0 ρ := by
    simp [closedCylinder]
  rw [h2, ← h1, mem_preimage, parabolicMap_div_smul z₀ y hr.ne']
  exact hy

/-- The parabolic dilations with the center zero fix the origin. -/
theorem parabolicMap_zero (z₀ : ℝ × 𝔼 d) (r : ℝ) : parabolicMap z₀ r 0 = z₀ := by
  simp [parabolicMap]

/-- A parabolic dilation multiplies the distance to its center. -/
theorem parabolicDist_parabolicMap_center (z₀ : ℝ × 𝔼 d) {r : ℝ} (hr : 0 ≤ r) (y : ℝ × 𝔼 d) :
    parabolicDist (parabolicMap z₀ r y) z₀ = r * parabolicDist y 0 := by
  simpa only [parabolicMap_zero] using parabolicDist_parabolicMap z₀ hr y 0

/-- Points of the unit cylinder have a parabolic distance at most one from the origin. -/
theorem parabolicDist_le_one {y : ℝ × 𝔼 d} (hy : y ∈ cylinder (0 : ℝ × 𝔼 d) 1) :
    parabolicDist y 0 ≤ 1 :=
  parabolicDist_le_of_mem_closedCylinder zero_le_one (cylinder_subset_closedCylinder _ _ hy)

/-! ### Iteration over the scales -/

/-- **From the scale `r` to the scale `θ r`.** If a polynomial `P` with `G(D²P, 0) = ∂ₜP` and
`‖D²P‖ ≤ A` approximates the solution in the cylinder with the radius `r` with the error `r^{2+α}`,
and the oscillation of `G` is at most `δ' (1 + ‖M‖) d(z, 0)^α`, where `δ' (1 + A) ≤ δ`, then another
polynomial approximates it at the scale `θr` with the error `(θr)^{2+α}`. -/
theorem exists_parabolic_step {K A α θ δ δ' r : ℝ} (hα : 0 < α) (hδ' : 0 ≤ δ')
    (hδA : δ' * (1 + A) ≤ δ) (hr : 0 < r) (hr1 : r ≤ 1)
    (himp : ∀ (G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ) (u : ℝ × (𝔼 d) → ℝ),
      IsConcaveOperator lam Lam G (cylinder 0 1) → G 0 0 = 0 →
      IsParabolicOperatorSolution G (cylinder 0 1) u →
      (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |u z| ≤ 1) → (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, ∀ Q,
        |G (symmMatrix Q) z - G (symmMatrix Q) 0| ≤ δ * (1 + ‖Q‖)) →
      ∃ c l B a, (∀ v w, B v w = B w v) ∧ G (symmMatrix B) 0 = a ∧ |c| ≤ K ∧ ‖l‖ ≤ K ∧
        ‖B‖ ≤ K ∧ |a| ≤ K ∧ ∀ y ∈ closedCylinder (0 : ℝ × 𝔼 d) θ,
          |u y - parabPoly 0 c l B a y| ≤ θ ^ (2 + α))
    (hG : IsConcaveOperator lam Lam G (cylinder 0 1))
    (hu : IsParabolicOperatorSolution G (cylinder 0 1) u)
    (hosc : ∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, ∀ Q,
      |G (symmMatrix Q) z - G (symmMatrix Q) 0| ≤ δ' * (1 + ‖Q‖) * parabolicDist z 0 ^ α) {c a : ℝ}
    {l : (𝔼 d) →L[ℝ] ℝ} {B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} (hB : ∀ v w, B v w = B w v)
    (hGB : G (symmMatrix B) 0 = a) (hBA : ‖B‖ ≤ A)
    (happ : ∀ y ∈ cylinder (0 : ℝ × 𝔼 d) 1, y ∈ closedCylinder (0 : ℝ × 𝔼 d) r →
      |u y - parabPoly 0 c l B a y| ≤ r ^ (2 + α)) :
    ∃ c' l' B' a', (∀ v w, B' v w = B' w v) ∧ G (symmMatrix B') 0 = a' ∧
      |c - c'| ≤ K * r ^ (2 + α) ∧ ‖l - l'‖ ≤ K * r ^ (1 + α) ∧ ‖B - B'‖ ≤ K * r ^ α ∧
      |a - a'| ≤ K * r ^ α ∧ ∀ y ∈ closedCylinder (0 : ℝ × 𝔼 d) (θ * r),
        |u y - parabPoly 0 c' l' B' a' y| ≤ (θ * r) ^ (2 + α) := by
  set s := r ^ (2 + α) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hr _
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  have h2 : s = r ^ 2 * r ^ α := by rw [hs, Real.rpow_add hr, Real.rpow_two]
  have h1 : r ^ (1 + α) = r * r ^ α := by rw [Real.rpow_add hr, Real.rpow_one]
  have hb : s⁻¹ * r ^ 2 = (r ^ α)⁻¹ := by rw [h2]; field_simp
  have hsol := (hu.sub_parabPoly 0 c l B a).comp_affine 0 (inv_pos.2 hs0) hr
  rw [hb] at hsol
  have hmaps := mapsTo_parabolicMap_cylinder (0 : ℝ × 𝔼 d) hr
  have hsub := hmaps.mono_right (cylinder_subset_cylinder 0 hr.le hr1)
  have hδ'δ : δ' ≤ δ := (le_mul_of_one_le_right hδ'
    (by linarith [(ContinuousLinearMap.opNorm_nonneg B).trans hBA])).trans hδA
  obtain ⟨c₁, l₁, B₁, a₁, hB₁, hGB₁, hc, hl, hBn, han, h⟩ := himp _ _
    ((hG.sub_const a).comp (isSymm_symmMatrix B) (inv_pos.2 hrα)
      (contDiff_parabolicMap 0 r (n := 0)).continuous.continuousOn hsub)
    (by simp only [smul_zero, zero_add, parabolicMap_zero, hGB, sub_self, mul_zero])
    (hsol.mono hsub) (fun y hy ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0, mul_one]
      exact happ _ (hsub hy) (cylinder_subset_closedCylinder _ _ (hmaps hy))) (fun y hy Q ↦ by
      rw [parabolicMap_zero, ← mul_one (δ * _)]
      refine abs_rescaled_sub_le (H := fun M z ↦ G M z - a) (N := δ') (L := δ') (inv_pos.2 hrα) hδ'
        hrα.le zero_le_one hBA (by field_simp; linarith) ((mul_le_of_le_one_right hδ'
          (Real.rpow_le_one hr.le hr1 hα.le)).trans hδ'δ) (fun Q ↦ ?_) Q
      rw [sub_sub_sub_cancel_right, mul_one, ← mul_one_add]
      refine (hosc _ (hsub hy) Q).trans ?_
      have h3 := parabolicDist_nonneg (parabolicMap 0 r y) 0
      gcongr
      exact parabolicDist_le_of_mem_closedCylinder hr.le
        (cylinder_subset_closedCylinder _ _ (hmaps hy)))
  rw [inv_inv, ← symmMatrix_smul, ← symmMatrix_add, parabolicMap_zero] at hGB₁
  refine ⟨c + s * c₁, l + (r * r ^ α) • l₁, B + r ^ α • B₁, a + r ^ α * a₁, fun v w ↦ ?_, ?_,
    norm_sub_add_smul_le (V := ℝ) hs0.le hc, by
      rw [h1]
      exact norm_sub_add_smul_le (mul_pos hr hrα).le hl,
    norm_sub_add_smul_le (V := (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) hrα.le hBn,
    norm_sub_add_smul_le (V := ℝ) hrα.le han, fun y hy ↦ ?_⟩
  · simp only [_root_.add_apply, _root_.smul_apply, hB v w, hB₁ v w]
  · rw [add_comm B, ← hGB₁, mul_inv_cancel_left₀ hrα.ne']
    ring
  · rw [mul_comm θ] at hy
    obtain ⟨y, hy', rfl⟩ := exists_mem_closedCylinder_parabolicMap_eq hr hy
    have h4 := h y hy'
    have h5 : u (parabolicMap 0 r y) - parabPoly 0 (c + s * c₁) (l + (r * r ^ α) • l₁)
        (B + r ^ α • B₁) (a + r ^ α * a₁) (parabolicMap 0 r y) =
        s * (s⁻¹ * (u (parabolicMap 0 r y) - parabPoly 0 c l B a (parabolicMap 0 r y)) -
          parabPoly 0 c₁ l₁ B₁ a₁ y) := by
      rw [mul_sub, mul_inv_cancel_left₀ hs0.ne', h2]
      simp only [parabPoly, quadPoly, parabolicMap, Prod.fst_zero, Prod.snd_zero, sub_zero,
        zero_add, _root_.add_apply, _root_.smul_apply, map_smul, smul_eq_mul]
      ring
    have hθ : 0 ≤ θ := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hy'.2)
    rw [h5, abs_mul, abs_of_pos hs0, Real.mul_rpow hθ hr.le, mul_comm]
    gcongr

/-- **Limits of approximating polynomials.** Let `P_k` be polynomials of parabolic degree two whose
coefficients change from `k` to `k + 1` by at most `K r^{2+α}`, `K r^{1+α}`, `K r^α`, `K r^α` with
`r = θ^k`, and which approximate `u` in the cylinder with the radius `r` with the error `r^{2+α}`.
Then they converge to a polynomial which approximates `u` with an error of the order `2 + α`. -/
theorem exists_parabPoly_of_geometric {α θ K : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hK : 0 ≤ K) {c a : ℕ → ℝ} {l : ℕ → (𝔼 d) →L[ℝ] ℝ} {B : ℕ → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ}
    (hB : ∀ k v w, B k v w = B k w v) (hc : ∀ k, |c k - c (k + 1)| ≤ K * (θ ^ k) ^ (2 + α))
    (hl : ∀ k, ‖l k - l (k + 1)‖ ≤ K * (θ ^ k) ^ (1 + α))
    (hBk : ∀ k, ‖B k - B (k + 1)‖ ≤ K * (θ ^ k) ^ α)
    (ha : ∀ k, |a k - a (k + 1)| ≤ K * (θ ^ k) ^ α)
    (h : ∀ k, ∀ y ∈ cylinder (0 : ℝ × 𝔼 d) 1, y ∈ closedCylinder (0 : ℝ × 𝔼 d) (θ ^ k) →
      |u y - parabPoly 0 (c k) (l k) (B k) (a k) y| ≤ (θ ^ k) ^ (2 + α)) :
    ∃ c' l' B' a', (∀ v w, B' v w = B' w v) ∧ ‖B 0 - B'‖ ≤ K / (1 - θ ^ α) ∧
      |a 0 - a'| ≤ K / (1 - θ ^ α) ∧ ∀ y ∈ cylinder (0 : ℝ × 𝔼 d) 1,
        |u y - parabPoly 0 c' l' B' a' y| ≤
          (1 + 4 * (K / (1 - θ ^ α))) * (θ ^ (2 + α))⁻¹ * parabolicDist y 0 ^ (2 + α) := by
  have hθα : θ ^ α < 1 := Real.rpow_lt_one hθ.le hθ1 hα
  obtain ⟨c', -, hc'⟩ := exists_tendsto_of_geometric (g := c) (β := 2 + α) hα hθ hθ1 hK
    (by linarith) hc
  obtain ⟨l', -, hl'⟩ := exists_tendsto_of_geometric (β := 1 + α) hα hθ hθ1 hK (by linarith) hl
  obtain ⟨B', hBt, hB'⟩ := exists_tendsto_of_geometric (G := (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (g := B)
    hα hθ hθ1 hK le_rfl hBk
  obtain ⟨a', -, ha'⟩ := exists_tendsto_of_geometric (g := a) hα hθ hθ1 hK le_rfl ha
  have hG : 0 ≤ K / (1 - θ ^ α) := div_nonneg hK (by linarith)
  set A := K / (1 - θ ^ α)
  have hclose : ∀ k, ∀ y ∈ cylinder (0 : ℝ × 𝔼 d) 1, parabolicDist y 0 ≤ θ ^ k →
      |u y - parabPoly 0 c' l' B' a' y| ≤ (1 + 4 * A) * (θ ^ k) ^ (2 + α) := fun k y hy hyk ↦ by
    have hk : 0 < θ ^ k := pow_pos hθ k
    have hyt : y.1 ≤ (0 : ℝ × 𝔼 d).1 := hy.1.2
    have h1 := h k y hy (mem_closedCylinder_of_parabolicDist_le hyt hyk)
    have h2 := abs_parabPoly_le (z := (0 : ℝ × 𝔼 d)) (c := c k - c') (l := l k - l')
      (B := B k - B') (a := a k - a') (y := y) (r := θ ^ k)
      ((abs_sub_le_sq_parabolicDist y 0).trans
        (pow_le_pow_left₀ (parabolicDist_nonneg _ _) hyk 2))
      ((dist_eq_norm y.2 _).symm.trans_le ((le_max_right _ _).trans hyk))
    rw [← parabPoly_sub, Pi.sub_apply] at h2
    have h5 := hc' k
    have ha5 := ha' k
    rw [Real.norm_eq_abs] at h5 ha5
    have h6 := mul_pow_le_mul_rpow (n := 1) (γ := 2 + α) hk (by push_cast; ring) (hl' k)
    rw [pow_one] at h6
    have h7 := mul_pow_le_mul_rpow (n := 2) (γ := 2 + α) hk (by push_cast; ring) (hB' k)
    have h8 := mul_pow_le_mul_rpow (n := 2) (γ := 2 + α) hk (by push_cast; ring) ha5
    have h9 : 0 ≤ A * (θ ^ k) ^ (2 + α) := by positivity
    refine (abs_sub_le _ (parabPoly 0 (c k) (l k) (B k) (a k) y) _).trans ?_
    linarith
  exact ⟨c', l', B', a', apply_comm_of_tendsto hB hBt, by simpa using hB' 0,
    by simpa using ha' 0, fun y hy ↦ le_rpow_of_forall_pow hθ hθ1 (by linarith) (by positivity)
      (parabolicDist_nonneg y 0) (parabolicDist_le_one hy) fun k hk ↦ hclose k y hy hk⟩

/-- **The polynomial at the origin.** For a solution in the unit cylinder with `|u| ≤ 1`, where
`G(0, 0) = 0` and the oscillation of `G` is at most `δ (1 + ‖M‖) d(z, 0)^α`, there is a polynomial
of parabolic degree two which approximates `u` with the error `C d(y, 0)^{2+α}`. -/
theorem exists_parabolic_approx_origin (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ ∀ α, 0 < α → α < α₀ → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ) (u : ℝ × (𝔼 d) → ℝ),
        IsConcaveOperator lam Lam G (cylinder 0 1) → G 0 0 = 0 →
        IsParabolicOperatorSolution G (cylinder 0 1) u →
        (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |u z| ≤ 1) →
        (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, ∀ Q,
          |G (symmMatrix Q) z - G (symmMatrix Q) 0| ≤ δ * (1 + ‖Q‖) * parabolicDist z 0 ^ α) →
        ∃ c l B a, (∀ v w, B v w = B w v) ∧ ‖B‖ ≤ C ∧ |a| ≤ C ∧
          ∀ y ∈ cylinder (0 : ℝ × 𝔼 d) 1,
            |u y - parabPoly 0 c l B a y| ≤ C * parabolicDist y 0 ^ (2 + α) := by
  obtain ⟨α₀, K, hα₀, hα₀1, hK, himp⟩ := exists_parabolic_improvement (d := d) hd hl hlL
  refine ⟨α₀, hα₀, hα₀1, fun α hα hαα ↦ ?_⟩
  obtain ⟨θ, δ, hθ, hθ2, hδ, himp⟩ := himp α hα hαα
  have hθ1 : θ < 1 := by linarith
  have hθα : 0 < 1 - θ ^ α := by linarith [Real.rpow_lt_one hθ.le hθ1 hα]
  have hA : 0 ≤ K / (1 - θ ^ α) := div_nonneg hK.le hθα.le
  refine ⟨δ / (1 + K / (1 - θ ^ α)),
    K / (1 - θ ^ α) + (1 + 4 * (K / (1 - θ ^ α))) * (θ ^ (2 + α))⁻¹, by positivity, by positivity,
    fun G u hG hG0 hu hu1 hosc ↦ ?_⟩
  -- the sequence of polynomials
  let T := (ℝ × ((𝔼 d) →L[ℝ] ℝ)) × ((𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) × ℝ
  obtain ⟨P, hP0, hP⟩ := exists_seq_of_forall_exists_succ (T := T) (x₀ := ((0, 0), 0, 0))
    (p := fun k P ↦ (∀ v w, P.2.1 v w = P.2.1 w v) ∧ G (symmMatrix P.2.1) 0 = P.2.2 ∧
      ‖P.2.1‖ ≤ K / (1 - θ ^ α) * (1 - (θ ^ k) ^ α) ∧
      ∀ y ∈ cylinder (0 : ℝ × 𝔼 d) 1, y ∈ closedCylinder (0 : ℝ × 𝔼 d) (θ ^ k) →
        |u y - parabPoly 0 P.1.1 P.1.2 P.2.1 P.2.2 y| ≤ (θ ^ k) ^ (2 + α))
    (q := fun k P P' ↦ |P.1.1 - P'.1.1| ≤ K * (θ ^ k) ^ (2 + α) ∧
      ‖P.1.2 - P'.1.2‖ ≤ K * (θ ^ k) ^ (1 + α) ∧ ‖P.2.1 - P'.2.1‖ ≤ K * (θ ^ k) ^ α ∧
      |P.2.2 - P'.2.2| ≤ K * (θ ^ k) ^ α)
    ⟨fun v w ↦ rfl, (congrArg (G · 0) symmMatrix_zero).trans hG0, by
      rw [pow_zero, Real.one_rpow, sub_self, mul_zero]
      exact ContinuousLinearMap.opNorm_zero.le,
      fun y hy _ ↦ by simpa [parabPoly, quadPoly] using hu1 y hy⟩ (by
    rintro k P ⟨h1, h2, h0, h3⟩
    have hkα : 0 ≤ (θ ^ k) ^ α := by positivity
    obtain ⟨c', l', B', a', h4, h5, h6, h7, h8, h8', h9⟩ := exists_parabolic_step hα
      (by positivity) (div_mul_cancel₀ δ (by positivity : 1 + K / (1 - θ ^ α) ≠ 0)).le
      (pow_pos hθ k) (pow_le_one₀ hθ.le hθ1.le) himp hG hu hosc h1 h2
      (h0.trans (mul_le_of_le_one_right hA (by linarith))) h3
    have h10 := norm_le_of_geometric_step (G := (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) hθ hθα h0 h8
    refine ⟨((c', l'), B', a'), ⟨h4, h5, h10, fun y _ hy ↦ ?_⟩, h6, h7, h8, h8'⟩
    rw [pow_succ'] at hy ⊢
    exact h9 y hy)
  obtain ⟨c', l', B', a', hB', hBn, han, happ⟩ := exists_parabPoly_of_geometric hα hθ hθ1 hK.le
    (fun k ↦ (hP k).1.1) (fun k ↦ (hP k).2.1) (fun k ↦ (hP k).2.2.1) (fun k ↦ (hP k).2.2.2.1)
    (fun k ↦ (hP k).2.2.2.2) (fun k ↦ (hP k).1.2.2.2)
  rw [hP0, show (((0, 0), 0, 0) : T).2.1 - B' = -B' from zero_sub B',
    ContinuousLinearMap.opNorm_neg] at hBn
  rw [hP0, show (((0, 0), 0, 0) : T).2.2 - a' = -a' from zero_sub a', abs_neg] at han
  have h1 : 0 ≤ (1 + 4 * (K / (1 - θ ^ α))) * (θ ^ (2 + α))⁻¹ := by positivity
  refine ⟨c', l', B', a', hB', by linarith, by linarith, fun y hy ↦ (happ y hy).trans ?_⟩
  have h2 := parabolicDist_nonneg y 0
  gcongr
  linarith

/-! ### Operators with a Hölder continuous dependence on the point -/

/-- The operators `G(·, z)`, `z ∈ U`, are uniformly elliptic and concave, and their dependence on
`z` is **Hölder continuous for the parabolic distance**: `|G(M, z) − G(M, w)| ≤ (N + L ‖M‖) d(z,
w)^α`. The bound for `G(0, ·)` is `N`. The matrices are those of bilinear forms, whose norm is used.
-/
structure IsParabolicHolderOperator (lam Lam α N L : ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ) (U : Set (ℝ × 𝔼 d)) : Prop where
  /-- The operators are uniformly elliptic with the same constants. -/
  elliptic : ∀ z ∈ U, IsUniformlyElliptic lam Lam fun M ↦ G M z
  /-- The operators are concave on the symmetric matrices. -/
  concave : ∀ z ∈ U, ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} fun M ↦ G M z
  /-- The constant `N` is nonnegative. -/
  nonneg : 0 ≤ N
  /-- The constant `L` is nonnegative. -/
  slope_nonneg : 0 ≤ L
  /-- The bound at the matrix zero. -/
  abs_le : ∀ z ∈ U, |G 0 z| ≤ N
  /-- The Hölder continuity in the point. -/
  abs_sub_le : ∀ z ∈ U, ∀ w ∈ U, ∀ Q,
    |G (symmMatrix Q) z - G (symmMatrix Q) w| ≤ (N + L * ‖Q‖) * parabolicDist z w ^ α

/-- The parabolic distance to a point tends to zero at that point. -/
theorem tendsto_parabolicDist_self (z : ℝ × 𝔼 d) : Tendsto (parabolicDist z) (𝓝 z) (𝓝 0) :=
  (continuous_parabolicDist z).tendsto' _ _ (parabolicDist_self z)

/-- Operators with a Hölder continuous dependence on the point depend continuously on it. -/
theorem IsParabolicHolderOperator.isConcaveOperator {α N L : ℝ} (hα : 0 < α)
    (hG : IsParabolicHolderOperator lam Lam α N L G U) : IsConcaveOperator lam Lam G U where
  elliptic := hG.elliptic
  concave := hG.concave
  continuousOn := fun M hM ↦ by
    obtain ⟨Q, rfl⟩ := exists_symmMatrix_eq hM
    intro z hz
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_mul_rpow_zero (N + L * ‖Q‖) hα
        ((tendsto_parabolicDist_self z).mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [parabolicDist_comm]
    exact hG.abs_sub_le y hy z hz Q

/-- **Normalization at a point.** For a solution in `Q_1` and a point `z` such that the cylinder
with the radius `ρ` lies in `Q_1`, the function `u − G(0, z)(t − z.1)`, after a parabolic dilation
by `ρ` and a division by `A`, satisfies the assumptions of `exists_parabolic_approx_origin`. -/
theorem IsParabolicOperatorSolution.exists_normalized_at {M N L A α δ ρ : ℝ} (hα : 0 < α)
    (hG : IsParabolicHolderOperator lam Lam α N L G (cylinder 0 1))
    (hu : IsParabolicOperatorSolution G (cylinder 0 1) u)
    (huM : ∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |u z| ≤ M) (hA0 : 0 < A) (hAM : M + N ≤ A)
    (hAN : N ≤ δ * A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hLρ : L * ρ ^ α ≤ δ) {z : ℝ × 𝔼 d}
    (hzc : cylinder z ρ ⊆ cylinder 0 1) :
    ∃ H : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ,
      IsConcaveOperator lam Lam H (cylinder 0 1) ∧ H 0 0 = 0 ∧
      IsParabolicOperatorSolution H (cylinder 0 1)
        (fun y ↦ A⁻¹ * (u (parabolicMap z ρ y) - G 0 z * (ρ ^ 2 * y.1))) ∧
      (∀ y ∈ cylinder (0 : ℝ × 𝔼 d) 1,
        |A⁻¹ * (u (parabolicMap z ρ y) - G 0 z * (ρ ^ 2 * y.1))| ≤ 1) ∧
      ∀ y ∈ cylinder (0 : ℝ × 𝔼 d) 1, ∀ Q,
        |H (symmMatrix Q) y - H (symmMatrix Q) 0| ≤ δ * (1 + ‖Q‖) * parabolicDist y 0 ^ α := by
  have hN := hG.nonneg
  have hzb : z ∈ cylinder (0 : ℝ × 𝔼 d) 1 := hzc (mem_cylinder_self z hρ)
  have hsub := (mapsTo_parabolicMap_cylinder z hρ).mono_right hzc
  have hpoly : ∀ y, parabPoly z 0 0 0 (G 0 z) (parabolicMap z ρ y) = G 0 z * (ρ ^ 2 * y.1) :=
    fun y ↦ by simp [parabPoly, quadPoly, parabolicMap]
  have hsol := ((hu.sub_parabPoly z 0 0 0 (G 0 z)).comp_affine z (inv_pos.2 hA0) hρ).mono hsub
  simp only [hpoly] at hsol
  have hc0 : 0 < A⁻¹ * ρ ^ 2 := by positivity
  refine ⟨_, ((hG.isConcaveOperator hα).sub_const (G 0 z)).comp (isSymm_symmMatrix 0) hc0
    (contDiff_parabolicMap z ρ (n := 0)).continuous.continuousOn hsub, ?_, hsol, fun y hy ↦ ?_,
    fun y hy Q ↦ ?_⟩
  · rw [symmMatrix_zero, smul_zero, add_zero, parabolicMap_zero, sub_self, mul_zero]
  · rw [abs_mul, abs_of_pos (inv_pos.2 hA0), inv_mul_le_iff₀ hA0, mul_one]
    have h1 : |y.1 - 0| ≤ 1 := (abs_sub_le_sq_parabolicDist y 0).trans
      (pow_le_one₀ (parabolicDist_nonneg y 0) (parabolicDist_le_one hy))
    rw [sub_zero] at h1
    have h2 : |G 0 z * (ρ ^ 2 * y.1)| ≤ N * (1 * 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ρ)]
      gcongr
      · exact hG.abs_le z hzb
      · exact pow_le_one₀ hρ.le hρ1
    exact (abs_sub _ _).trans (by linarith [huM _ (hsub hy)])
  · have hD := parabolicDist_nonneg y 0
    rw [parabolicMap_zero]
    refine abs_rescaled_sub_le (H := fun M w ↦ G M w - G 0 z) hc0 hG.slope_nonneg (by positivity)
      (by positivity) ContinuousLinearMap.opNorm_zero.le
      (inv_mul_sq_mul_rpow_le hA0 (by simpa using hN) (by simpa using hAN) hρ hρ1 hα.le) hLρ
      (fun Q ↦ ?_) Q
    have h3 := hG.abs_sub_le _ (hsub hy) z hzb Q
    rwa [parabolicDist_parabolicMap_center z hρ.le, Real.mul_rpow hρ.le hD,
      ← sub_sub_sub_cancel_right _ _ (G 0 z)] at h3

/-- **The polynomial at a point.** The constants depend on `L`, which bounds the growth of the
oscillation of the operator in the matrix. -/
theorem exists_parabolic_approx_of_isParabolicHolderOperator (hd : 0 < d) (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ ∀ α, 0 < α → α < α₀ → ∀ L, 0 ≤ L → ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ) (u : ℝ × (𝔼 d) → ℝ) (M N : ℝ),
        IsParabolicHolderOperator lam Lam α N L G (cylinder 0 1) → 0 < M →
        IsParabolicOperatorSolution G (cylinder 0 1) u →
        (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |u z| ≤ M) →
        ∀ z ∈ Ioc (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2),
        ∃ c l B a, (∀ v w, B v w = B w v) ∧ ‖B‖ ≤ C * (M + N) ∧ |a| ≤ C * (M + N) ∧
          ∀ y ∈ closedCylinder z ρ,
            |u y - parabPoly z c l B a y| ≤ C * (M + N) * parabolicDist y z ^ (2 + α) := by
  obtain ⟨α₀, hα₀, hα₀1, horig⟩ := exists_parabolic_approx_origin (d := d) hd hl hlL
  refine ⟨α₀, hα₀, hα₀1, fun α hα hαα L hL ↦ ?_⟩
  obtain ⟨δ, C₀, hδ, hC₀, horig⟩ := horig α hα hαα
  obtain ⟨ρ, hρ, hρ1, hLρ⟩ := exists_mul_rpow_le_of_pos hα L hδ one_half_pos
  obtain ⟨D, hD1, hD2⟩ : ∃ D, C₀ * (ρ ^ 2)⁻¹ + 1 ≤ D ∧ C₀ * (ρ ^ (2 + α))⁻¹ ≤ D :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD1
  refine ⟨ρ / 2, D * (1 + 1 / δ), by positivity, by positivity, fun G u M N hG hM hu huM z hz ↦ ?_⟩
  have hN := hG.nonneg
  have hzc : cylinder z ρ ⊆ cylinder 0 1 := by
    have h1 := hz.1.1
    refine prod_mono (Ioc_subset_Ioc ?_ hz.1.2) (ball_subset_ball' ?_)
    · simp only [Prod.fst_zero, one_pow, zero_sub]
      nlinarith
    · rw [Prod.snd_zero]
      linarith [mem_ball.1 hz.2]
  obtain ⟨A, hA⟩ : ∃ A, A = M + N + N / δ := ⟨_, rfl⟩
  have hNδ : 0 ≤ N / δ := by positivity
  have hA0 : 0 < A := by linarith
  have hfin : D * A ≤ D * (1 + 1 / δ) * (M + N) := by
    have h1 : 0 ≤ 1 / δ * M := by positivity
    have h2 : A = M + N + 1 / δ * N := by rw [hA]; ring
    rw [mul_assoc, h2]
    gcongr
    linarith
  obtain ⟨H, hH, hH0, hsol, hv, hosc⟩ := hu.exists_normalized_at hα hG huM hA0 (by linarith)
    (by rw [← div_le_iff₀' hδ]; linarith) hρ (by linarith) hLρ hzc
  obtain ⟨c₁, l₁, B₁, a₁, hB₁, hBn, han, happ⟩ := horig H _ hH hH0 hsol hv hosc
  have hDA : A * (ρ ^ 2)⁻¹ * C₀ + A ≤ D * (1 + 1 / δ) * (M + N) := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hD1 hA0.le).trans hfin)
    ring
  have hc0 : 0 ≤ A * (ρ ^ 2)⁻¹ := by positivity
  refine ⟨A * c₁, (A * ρ⁻¹) • l₁, (A * (ρ ^ 2)⁻¹) • B₁, A * (ρ ^ 2)⁻¹ * a₁ + G 0 z, fun v w ↦ ?_,
    ?_, ?_, fun y hy ↦ ?_⟩
  · simp only [_root_.smul_apply, hB₁ v w]
  · refine (B₁.opNorm_smul_le _).trans ?_
    rw [Real.norm_of_nonneg hc0]
    linarith [mul_le_mul_of_nonneg_left hBn hc0]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hc0]
    linarith [mul_le_mul_of_nonneg_left han hc0, hG.abs_le z (hzc (mem_cylinder_self z hρ))]
  · rw [div_eq_mul_one_div] at hy
    obtain ⟨y, hy', rfl⟩ := exists_mem_closedCylinder_parabolicMap_eq hρ hy
    have h1 := happ y (closedCylinder_subset_cylinder 0 one_half_pos.le one_half_lt_one hy')
    have h3 : u (parabolicMap z ρ y) - parabPoly z (A * c₁) ((A * ρ⁻¹) • l₁)
        ((A * (ρ ^ 2)⁻¹) • B₁) (A * (ρ ^ 2)⁻¹ * a₁ + G 0 z) (parabolicMap z ρ y) =
        A * (A⁻¹ * (u (parabolicMap z ρ y) - G 0 z * (ρ ^ 2 * y.1)) -
          parabPoly 0 c₁ l₁ B₁ a₁ y) := by
      simp only [parabPoly, quadPoly, parabolicMap, Prod.fst_zero, Prod.snd_zero, sub_zero,
        add_sub_cancel_left, _root_.smul_apply, map_smul, smul_eq_mul]
      field_simp
      ring
    rw [h3, abs_mul, abs_of_pos hA0, parabolicDist_parabolicMap_center z hρ.le]
    exact mul_le_mul_rpow_of_rescale hA0 hρ hD2 hfin (parabolicDist_nonneg y 0) h1

/-- **The interior `C^{2+α,1+α/2}` estimate for operators depending on the point.** Let `u` be a
viscosity solution of `G(D²u, z) − ∂ₜu = 0` in the unit cylinder with `|u| ≤ M`, where the operators
`G(·, z)` are uniformly elliptic and concave with `|G(0, z)| ≤ N` and
`|G(M, z) − G(M, w)| ≤ (N + L ‖M‖) d(z, w)^α`. If `α` is below an exponent `α₀(d, λ, Λ)`, then in
`(−1/2, 0) × B_{1/2}` the derivatives `D²u` and `∂ₜu` exist, the equation holds in the classical
sense, and the bounds and the `α`-Hölder constants of the derivatives for the parabolic distance are
at most `C (M + N)`, where `C` depends only on `d`, `λ`, `Λ`, `α` and `L`. -/
theorem exists_parabolicHolderBound_of_isParabolicHolderOperator (hd : 0 < d) (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ ∀ α, 0 < α → α < α₀ → ∀ L, 0 ≤ L → ∃ C : ℝ, 0 < C ∧
      ∀ (G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ) (u : ℝ × (𝔼 d) → ℝ) (M N : ℝ),
        IsParabolicHolderOperator lam Lam α N L G (cylinder 0 1) → 0 < M →
        IsParabolicOperatorSolution G (cylinder 0 1) u →
        (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |u z| ≤ M) →
        (∀ z ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2),
          ContDiffAt ℝ 2 (fun x ↦ u (z.1, x)) z.2 ∧
          DifferentiableAt ℝ (fun t ↦ u (t, z.2)) z.1 ∧
          G (spaceHessian u z) z = timeDeriv u z) ∧
        ParabolicHolderBound α (C * (M + N)) (spaceFDeriv (spaceFDeriv u))
          (Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2)) ∧
        ParabolicHolderBound α (C * (M + N)) (timeDeriv u)
          (Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2)) := by
  obtain ⟨α₀, hα₀, hα₀1, h⟩ :=
    exists_parabolic_approx_of_isParabolicHolderOperator (d := d) hd hl hlL
  refine ⟨α₀, hα₀, hα₀1, fun α hα hαα L hL ↦ ?_⟩
  obtain ⟨ρ, C, hρ, hC, h⟩ := h α hα hαα L hL
  refine ⟨73 * C + 2 * C * ((ρ / 2) ^ α)⁻¹, by positivity, fun G u M N hG hM hu huM ↦ ?_⟩
  have hN := hG.nonneg
  choose! c l B a hB hBn han happ using h G u M N hG hM hu huM
  set S : Set (ℝ × 𝔼 d) := Ioo (-(1 / 2)) 0 ×ˢ ball 0 (1 / 2)
  have hS : S ⊆ Ioc (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2) :=
    prod_mono Ioo_subset_Ioc_self subset_rfl
  obtain ⟨h1, h2, h3⟩ := parabolicHolderBound_of_parabolic_approx (A := C * (M + N))
    (M := C * (M + N)) (isOpen_Ioo.prod isOpen_ball) hα (by linarith) (by positivity) hρ
    (by positivity) (fun z hz ↦ hB z (hS hz)) (fun z hz ↦ hBn z (hS hz))
    (fun z hz ↦ han z (hS hz)) fun z hz ↦ happ z (hS hz)
  refine ⟨fun z hz ↦ ?_, h2.mono subset_rfl (le_of_eq (by ring)),
    h3.mono subset_rfl (le_of_eq (by ring))⟩
  obtain ⟨h4, h5, h6⟩ := h1 z hz
  refine ⟨h4, h6.differentiableAt, ?_⟩
  have hz1 : z ∈ cylinder (0 : ℝ × 𝔼 d) 1 := by
    refine ⟨⟨?_, hz.1.2.le⟩, ball_subset_ball (by norm_num) hz.2⟩
    have := hz.1.1
    simp only [Prod.fst_zero, one_pow, zero_sub]
    linarith
  have hcz : c z = u z := eq_of_parabolic_approx (S := S) hα.le hρ.le
    (fun w hw ↦ happ w (hS hw)) hz
  have h7 : timeDeriv u z = a z := h6.deriv
  rw [spaceHessian, hessian_eq_symmMatrix h4, h7]
  change G (symmMatrix (spaceFDeriv (spaceFDeriv u) z)) z = a z
  rw [h5]
  refine hu.eq_of_abs_sub_parabPoly_le (hG.elliptic z hz1) hlL hz1 (l := l z) fun ε hε ↦ ?_
  have h8 := tendsto_const_mul_rpow_zero (C * (M + N)) hα (tendsto_parabolicDist_self z)
  filter_upwards [h8.eventually (gt_mem_nhds hε),
    (tendsto_parabolicDist_self z).eventually (gt_mem_nhds hρ)] with y hy1 hy2 hyt
  rw [parabolicDist_comm] at hy1 hy2
  have h9 := happ z (hS hz) y (mem_closedCylinder_of_parabolicDist_le hyt hy2.le)
  rw [hcz] at h9
  refine h9.trans ?_
  have h10 : parabolicDist y z ^ 2 ≤ (z.1 - y.1) + ‖y.2 - z.2‖ ^ 2 := by
    rw [parabolicDist, dist_eq_norm, abs_of_nonpos (by linarith), neg_sub]
    rcases max_cases √(z.1 - y.1) ‖y.2 - z.2‖ with h | h <;> rw [h.1]
    · rw [Real.sq_sqrt (by linarith)]
      linarith [sq_nonneg ‖y.2 - z.2‖]
    · linarith
  rw [add_comm (2 : ℝ), Real.rpow_add_of_nonneg (parabolicDist_nonneg y z) hα.le zero_le_two,
    Real.rpow_two, ← mul_assoc]
  exact mul_le_mul hy1.le h10 (sq_nonneg _) hε.le

/-- **The interior estimate with a Hölder continuous right-hand side**, for the equation
`F(D²u) − ∂ₜu = f` with a uniformly elliptic and concave operator `F`. -/
theorem exists_parabolicHolderBound_of_holder (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ ∀ α, 0 < α → α < α₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (f u : ℝ × (𝔼 d) → ℝ) (M N : ℝ),
        IsUniformlyElliptic lam Lam F →
        ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F → 0 < M → |F 0| ≤ N →
        IsParabolicViscositySolution F f (cylinder 0 1) u →
        ParabolicHolderBound α N f (cylinder 0 1) →
        (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |u z| ≤ M) →
        (∀ z ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2),
          ContDiffAt ℝ 2 (fun x ↦ u (z.1, x)) z.2 ∧
          DifferentiableAt ℝ (fun t ↦ u (t, z.2)) z.1 ∧
          F (spaceHessian u z) - timeDeriv u z = f z) ∧
        ParabolicHolderBound α (C * (M + N)) (spaceFDeriv (spaceFDeriv u))
          (Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2)) ∧
        ParabolicHolderBound α (C * (M + N)) (timeDeriv u)
          (Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2)) := by
  obtain ⟨α₀, hα₀, hα₀1, h⟩ :=
    exists_parabolicHolderBound_of_isParabolicHolderOperator (d := d) hd hl hlL
  refine ⟨α₀, hα₀, hα₀1, fun α hα hαα ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h α hα hαα 0 le_rfl
  refine ⟨2 * C, by positivity, fun F f u M N hF hconc hM hF0 hu hf huM ↦ ?_⟩
  have hN := hf.nonneg
  have hop : IsParabolicHolderOperator lam Lam α (2 * N) 0 (fun M z ↦ F M - f z)
      (cylinder (0 : ℝ × 𝔼 d) 1) := by
    refine ⟨fun z _ ↦ hF.sub_const _, fun z _ ↦ hconc.add_const (-f z), by positivity, le_rfl,
      fun z hz ↦ ?_, fun z hz w hw Q ↦ ?_⟩
    · have h1 := hf.norm_le z hz
      rw [Real.norm_eq_abs] at h1
      exact (abs_sub _ _).trans (by linarith)
    · have h1 : |f w - f z| ≤ N * parabolicDist w z ^ α := hf.norm_sub_le w hw z hz
      have h2 : 0 ≤ N * parabolicDist w z ^ α :=
        mul_nonneg hN (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
      rw [sub_sub_sub_cancel_left, zero_mul, add_zero, parabolicDist_comm]
      linarith
  obtain ⟨h1, h2, h3⟩ := h _ u M (2 * N) hop hM
    (isParabolicViscositySolution_iff_isParabolicOperatorSolution.1 hu) huM
  have hle : C * (M + 2 * N) ≤ 2 * C * (M + N) := by linarith [mul_pos hC hM]
  refine ⟨fun z hz ↦ ?_, h2.mono subset_rfl hle, h3.mono subset_rfl hle⟩
  obtain ⟨h4, h5, h6⟩ := h1 z hz
  exact ⟨h4, h5, by linarith⟩

end EllipticRegularity.Parabolic
