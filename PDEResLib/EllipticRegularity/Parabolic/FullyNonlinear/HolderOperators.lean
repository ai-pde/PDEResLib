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
  have h1 := hy.1.1
  have h2 := hy.1.2
  have h3 : ‖y.2‖ < 1 := mem_ball_zero_iff.1 hy.2
  simp only [Prod.fst_zero, one_pow, zero_sub] at h1 h2
  have hr2 : 0 < r ^ 2 := by positivity
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [parabolicMap]
    nlinarith
  · simp only [parabolicMap]
    nlinarith
  · simp only [parabolicMap]
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr h3

/-- The parabolic dilations with the center zero fix the origin. -/
theorem parabolicMap_zero (z₀ : ℝ × 𝔼 d) (r : ℝ) : parabolicMap z₀ r 0 = z₀ := by
  simp [parabolicMap]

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
  have hcyl : cylinder (0 : ℝ × 𝔼 d) r ⊆ cylinder 0 1 := by
    have h3 : r ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hr.le hr1 2
    exact prod_mono (Ioc_subset_Ioc_left (by linarith)) (ball_subset_ball hr1)
  have hsub : MapsTo (parabolicMap (0 : ℝ × 𝔼 d) r) (cylinder 0 1) (cylinder 0 1) :=
    fun y hy ↦ hcyl (hmaps hy)
  have hcont : Continuous (parabolicMap (0 : ℝ × 𝔼 d) r) :=
    (contDiff_parabolicMap 0 r (n := 0)).continuous
  have hshift : ∀ Q : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ,
      ((r ^ α)⁻¹)⁻¹ • symmMatrix Q + symmMatrix B = symmMatrix (r ^ α • Q + B) := fun Q ↦ by
    rw [inv_inv, symmMatrix_add, symmMatrix_smul]
  obtain ⟨c₁, l₁, B₁, a₁, hB₁, hGB₁, hc, hl, hBn, han, h⟩ := himp _ _
    ((hG.sub_const a).comp (isSymm_symmMatrix B) (inv_pos.2 hrα) hcont.continuousOn hsub)
    (by simp only [smul_zero, zero_add, parabolicMap_zero, hGB, sub_self, mul_zero])
    (hsol.mono hsub) (fun y hy ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0, mul_one]
      exact happ _ (hsub hy) (cylinder_subset_closedCylinder _ _ (hmaps hy))) (fun y hy Q ↦ by
      have h3 := hosc _ (hsub hy) (r ^ α • Q + B)
      have h4 : ‖r ^ α • Q + B‖ ≤ ‖Q‖ + A := by
        refine ((r ^ α • Q).opNorm_add_le B).trans (add_le_add ((Q.opNorm_smul_le _).trans ?_) hBA)
        rw [Real.norm_of_nonneg hrα.le]
        exact mul_le_of_le_one_left (norm_nonneg Q) (Real.rpow_le_one hr.le hr1 hα.le)
      have h5 : parabolicDist (parabolicMap 0 r y) 0 ^ α ≤ r ^ α :=
        Real.rpow_le_rpow (parabolicDist_nonneg _ _) (parabolicDist_le_of_mem_closedCylinder hr.le
          (cylinder_subset_closedCylinder _ _ (hmaps hy))) hα.le
      have hA : 0 ≤ A := (norm_nonneg B).trans hBA
      have h6 : δ' * (1 + ‖r ^ α • Q + B‖) ≤ δ * (1 + ‖Q‖) := by
        calc δ' * (1 + ‖r ^ α • Q + B‖) ≤ δ' * ((1 + A) * (1 + ‖Q‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ hδ'
              linarith [mul_nonneg hA (norm_nonneg Q)]
          _ = δ' * (1 + A) * (1 + ‖Q‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hδA (by positivity)
      rw [parabolicMap_zero, hshift, ← mul_sub, sub_sub_sub_cancel_right, abs_mul,
        abs_of_pos (inv_pos.2 hrα), inv_mul_le_iff₀ hrα, mul_comm (r ^ α)]
      exact h3.trans (mul_le_mul h6 h5 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
        ((mul_nonneg hδ' (by positivity)).trans h6)))
  rw [hshift, parabolicMap_zero] at hGB₁
  refine ⟨c + s * c₁, l + (r * r ^ α) • l₁, B + r ^ α • B₁, a + r ^ α * a₁, fun v w ↦ ?_, ?_, ?_,
    ?_, ?_, ?_, fun y hy ↦ ?_⟩
  · simp only [_root_.add_apply, _root_.smul_apply, hB v w, hB₁ v w]
  · rw [add_comm B, ← hGB₁, mul_inv_cancel_left₀ hrα.ne']
    ring
  · rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos hs0, mul_comm]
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
  · rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos hrα, mul_comm]
    gcongr
  · have hr2 : 0 < r ^ 2 := by positivity
    have hy1 := hy.1.1
    have hy2 := hy.1.2
    have hy3 : ‖y.2‖ ≤ θ * r := by simpa using hy.2
    simp only [Prod.fst_zero, zero_sub] at hy1 hy2
    have hθ : 0 ≤ θ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hy3) hr
    set y' : ℝ × 𝔼 d := ((r ^ 2)⁻¹ * y.1, r⁻¹ • y.2) with hy'
    have h3 : y' ∈ closedCylinder (0 : ℝ × 𝔼 d) θ := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [Prod.fst_zero, zero_sub, hy']
        rw [← div_eq_inv_mul, le_div_iff₀ hr2]
        linarith
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hy2
      · rw [Prod.snd_zero, mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
          inv_mul_le_iff₀ hr, mul_comm]
        exact hy3
    have h4 := h _ h3
    have h5 : parabolicMap 0 r y' = y := by
      ext1
      · simp only [parabolicMap, hy', Prod.fst_zero, zero_add]
        rw [mul_inv_cancel_left₀ hr2.ne']
      · simp only [parabolicMap, hy', Prod.snd_zero, zero_add]
        rw [smul_inv_smul₀ hr.ne']
    have h6 : parabPoly 0 (c + s * c₁) (l + (r * r ^ α) • l₁) (B + r ^ α • B₁) (a + r ^ α * a₁) y =
        parabPoly 0 c l B a y + s * parabPoly 0 c₁ l₁ B₁ a₁ y' := by
      simp only [parabPoly, quadPoly, hy', Prod.fst_zero, Prod.snd_zero, sub_zero,
        _root_.add_apply, _root_.smul_apply, map_smul, smul_eq_mul, h2]
      field_simp
      ring
    rw [h5] at h4
    rw [h6, Real.mul_rpow hθ hr.le, ← hs]
    have h7 : u y - (parabPoly 0 c l B a y + s * parabPoly 0 c₁ l₁ B₁ a₁ y') =
        s * (s⁻¹ * (u y - parabPoly 0 c l B a y) - parabPoly 0 c₁ l₁ B₁ a₁ y') := by
      field_simp
      ring
    rw [h7, abs_mul, abs_of_pos hs0, mul_comm]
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
    have h3 : (θ ^ k) ^ (1 + α) * θ ^ k = (θ ^ k) ^ (2 + α) := by
      rw [show 2 + α = 1 + α + 1 by ring, Real.rpow_add hk (1 + α), Real.rpow_one]
    have h4 : (θ ^ k) ^ α * (θ ^ k) ^ 2 = (θ ^ k) ^ (2 + α) := by
      rw [add_comm, Real.rpow_add hk, Real.rpow_two]
    have h5 := hc' k
    have ha5 := ha' k
    rw [Real.norm_eq_abs] at h5 ha5
    have h6 : ‖l k - l'‖ * θ ^ k ≤ A * (θ ^ k) ^ (2 + α) := by
      rw [← h3, ← mul_assoc]
      gcongr
      exact hl' k
    have h7 : ‖B k - B'‖ * (θ ^ k) ^ 2 ≤ A * (θ ^ k) ^ (2 + α) := by
      rw [← h4, ← mul_assoc]
      gcongr
      exact hB' k
    have h8 : |a k - a'| * (θ ^ k) ^ 2 ≤ A * (θ ^ k) ^ (2 + α) := by
      rw [← h4, ← mul_assoc]
      gcongr
    have h9 : 0 ≤ A * (θ ^ k) ^ (2 + α) := by positivity
    refine (abs_sub_le _ (parabPoly 0 (c k) (l k) (B k) (a k) y) _).trans ?_
    linarith
  refine ⟨c', l', B', a', fun v w ↦ ?_, by simpa using hB' 0, by simpa using ha' 0,
    fun y hy ↦ ?_⟩
  · have h1 : ∀ v w, Tendsto (fun k ↦ B k v w) atTop (𝓝 (B' v w)) := fun v w ↦
      ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ ((𝔼 d) →L[ℝ] ℝ) v).continuous.tendsto _).comp hBt)
    refine tendsto_nhds_unique (h1 v w) ?_
    simpa only [hB _ v w] using h1 w v
  · have hD := parabolicDist_nonneg y 0
    rcases hD.eq_or_lt with h0 | h0
    · have h1 : Tendsto (fun k : ℕ ↦ (1 + 4 * A) * (θ ^ k) ^ (2 + α)) atTop (𝓝 0) := by
        simp only [pow_rpow_comm hθ.le]
        have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one hθ.le hθ1 (by linarith : 0 < 2 + α))).const_mul (1 + 4 * A)
        rwa [mul_zero] at h2
      refine (ge_of_tendsto' h1 fun k ↦ hclose k y hy ?_).trans (by positivity)
      rw [← h0]
      positivity
    · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one h0 (parabolicDist_le_one hy) hθ hθ1
      refine (hclose k y hy hk2).trans ?_
      rw [mul_assoc]
      gcongr
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity),
        ← Real.mul_rpow (by positivity) hθ.le, ← pow_succ]
      gcongr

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
  let p : ℕ → T → Prop := fun k P ↦ (∀ v w, P.2.1 v w = P.2.1 w v) ∧
    G (symmMatrix P.2.1) 0 = P.2.2 ∧ ‖P.2.1‖ ≤ K / (1 - θ ^ α) * (1 - (θ ^ k) ^ α) ∧
    ∀ y ∈ cylinder (0 : ℝ × 𝔼 d) 1, y ∈ closedCylinder (0 : ℝ × 𝔼 d) (θ ^ k) →
      |u y - parabPoly 0 P.1.1 P.1.2 P.2.1 P.2.2 y| ≤ (θ ^ k) ^ (2 + α)
  have hstep : ∀ k P, p k P → ∃ P' : T, p (k + 1) P' ∧
      |P.1.1 - P'.1.1| ≤ K * (θ ^ k) ^ (2 + α) ∧ ‖P.1.2 - P'.1.2‖ ≤ K * (θ ^ k) ^ (1 + α) ∧
      ‖P.2.1 - P'.2.1‖ ≤ K * (θ ^ k) ^ α ∧ |P.2.2 - P'.2.2| ≤ K * (θ ^ k) ^ α := by
    rintro k P ⟨h1, h2, h0, h3⟩
    have hkα : 0 ≤ (θ ^ k) ^ α := by positivity
    obtain ⟨c', l', B', a', h4, h5, h6, h7, h8, h8', h9⟩ := exists_parabolic_step hα
      (by positivity) (div_mul_cancel₀ δ (by positivity : 1 + K / (1 - θ ^ α) ≠ 0)).le
      (pow_pos hθ k) (pow_le_one₀ hθ.le hθ1.le) himp hG hu hosc h1 h2
      (h0.trans (mul_le_of_le_one_right hA (by linarith))) h3
    refine ⟨((c', l'), B', a'), ⟨h4, h5, ?_, fun y _ hy ↦ ?_⟩, h6, h7, h8, h8'⟩
    · have h10 : B' = P.2.1 + -(P.2.1 - B') := by
        ext v w
        simp
      have h11 : ‖B'‖ ≤ ‖P.2.1‖ + ‖P.2.1 - B'‖ := by
        conv_lhs => rw [h10]
        refine (P.2.1.opNorm_add_le _).trans_eq ?_
        rw [ContinuousLinearMap.opNorm_neg]
      refine h11.trans ((add_le_add h0 h8).trans_eq ?_)
      rw [pow_succ', Real.mul_rpow hθ.le (by positivity)]
      field_simp
      ring
    · rw [pow_succ'] at hy ⊢
      exact h9 y hy
  choose! next hnext using hstep
  let P : ℕ → T := fun k ↦ Nat.rec ((0, 0), 0, 0) (fun k P ↦ next k P) k
  have hP : ∀ k, p k (P k) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨fun v w ↦ rfl, ?_, ?_, fun y hy _ ↦ ?_⟩
      · exact (congrArg (G · 0) symmMatrix_zero).trans hG0
      · rw [pow_zero, Real.one_rpow, sub_self, mul_zero]
        exact ContinuousLinearMap.opNorm_zero.le
      · simpa [P, parabPoly, quadPoly] using hu1 y hy
    | succ k ih => exact (hnext k (P k) ih).1
  obtain ⟨c', l', B', a', hB', hBn, han, happ⟩ := exists_parabPoly_of_geometric hα hθ hθ1 hK.le
    (fun k ↦ (hP k).1) (fun k ↦ (hnext k (P k) (hP k)).2.1) (fun k ↦ (hnext k (P k) (hP k)).2.2.1)
    (fun k ↦ (hnext k (P k) (hP k)).2.2.2.1) (fun k ↦ (hnext k (P k) (hP k)).2.2.2.2)
    (fun k ↦ (hP k).2.2.2)
  have h0 : (P 0).2.1 - B' = -B' := zero_sub B'
  have h0' : (P 0).2.2 - a' = -a' := zero_sub a'
  rw [h0, ContinuousLinearMap.opNorm_neg] at hBn
  rw [h0', abs_neg] at han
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

/-- Operators with a Hölder continuous dependence on the point depend continuously on it. -/
theorem IsParabolicHolderOperator.isConcaveOperator {α N L : ℝ} (hα : 0 < α)
    (hG : IsParabolicHolderOperator lam Lam α N L G U) : IsConcaveOperator lam Lam G U where
  elliptic := hG.elliptic
  concave := hG.concave
  continuousOn := fun M hM ↦ by
    obtain ⟨Q, rfl⟩ := exists_symmMatrix_eq hM
    intro z hz
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Continuous fun y : ℝ × 𝔼 d ↦ (N + L * ‖Q‖) * parabolicDist z y ^ α :=
      continuous_const.mul ((continuous_parabolicDist z).rpow_const fun _ ↦ Or.inr hα.le)
    have h2 : Tendsto (fun y ↦ (N + L * ‖Q‖) * parabolicDist z y ^ α) (𝓝[U] z) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (h1.tendsto' _ _ (by rw [parabolicDist_self, Real.zero_rpow hα.ne', mul_zero]))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2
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
  have hL := hG.slope_nonneg
  have hzb : z ∈ cylinder (0 : ℝ × 𝔼 d) 1 := hzc (mem_cylinder_self z hρ)
  have hsub : MapsTo (parabolicMap z ρ) (cylinder 0 1) (cylinder 0 1) := fun y hy ↦
    hzc (mapsTo_parabolicMap_cylinder z hρ hy)
  have hcont : Continuous (parabolicMap z ρ) := (contDiff_parabolicMap z ρ (n := 0)).continuous
  have hpoly : ∀ y, parabPoly z 0 0 0 (G 0 z) (parabolicMap z ρ y) = G 0 z * (ρ ^ 2 * y.1) :=
    fun y ↦ by simp [parabPoly, quadPoly, parabolicMap]
  have hsol := ((hu.sub_parabPoly z 0 0 0 (G 0 z)).comp_affine z (inv_pos.2 hA0) hρ).mono hsub
  simp only [hpoly] at hsol
  have hc0 : 0 < A⁻¹ * ρ ^ 2 := by positivity
  refine ⟨_, ((hG.isConcaveOperator hα).sub_const (G 0 z)).comp (isSymm_symmMatrix 0) hc0
    hcont.continuousOn hsub, ?_, hsol, fun y hy ↦ ?_, fun y hy Q ↦ ?_⟩
  · rw [symmMatrix_zero, smul_zero, add_zero, parabolicMap_zero, sub_self, mul_zero]
  · rw [abs_mul, abs_of_pos (inv_pos.2 hA0), inv_mul_le_iff₀ hA0, mul_one]
    have h1 : |ρ ^ 2 * y.1| ≤ 1 := by
      have h2 := hy.1.1
      have h3 := hy.1.2
      simp only [Prod.fst_zero, one_pow, zero_sub] at h2 h3
      rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
      exact (mul_le_of_le_one_right (sq_nonneg ρ) (abs_le.2 ⟨h2.le, by linarith⟩)).trans
        (pow_le_one₀ hρ.le hρ1)
    have h2 : |G 0 z * (ρ ^ 2 * y.1)| ≤ N := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hG.abs_le z hzb)
    refine (abs_sub _ _).trans ?_
    linarith [huM _ (hsub hy)]
  · set c := A⁻¹ * ρ ^ 2
    have h1 : c⁻¹ • symmMatrix Q + symmMatrix 0 = symmMatrix (c⁻¹ • Q) := by
      rw [symmMatrix_zero, add_zero, symmMatrix_smul]
    have h2 : ‖c⁻¹ • Q‖ ≤ c⁻¹ * ‖Q‖ := by
      refine (Q.opNorm_smul_le _).trans_eq ?_
      rw [Real.norm_of_nonneg (by positivity)]
    have hD := parabolicDist_nonneg y 0
    have h3 := hG.abs_sub_le _ (hsub hy) z hzb (c⁻¹ • Q)
    have h3' : parabolicDist (parabolicMap z ρ y) z = ρ * parabolicDist y 0 := by
      rw [← parabolicDist_parabolicMap z hρ.le, parabolicMap_zero]
    rw [h3', Real.mul_rpow hρ.le hD] at h3
    have hρα : ρ ^ α ≤ 1 := Real.rpow_le_one hρ.le hρ1 hα.le
    have h4 : c * N ≤ δ := by
      have h5 : c ≤ A⁻¹ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ.le hρ1)
      calc c * N ≤ A⁻¹ * (δ * A) := by gcongr
        _ = δ := by field_simp
    have h5 : c * ((N + L * (c⁻¹ * ‖Q‖)) * ρ ^ α) ≤ δ * (1 + ‖Q‖) := by
      have h6 : c * ((N + L * (c⁻¹ * ‖Q‖)) * ρ ^ α) = c * N * ρ ^ α + L * ρ ^ α * ‖Q‖ := by
        field_simp
      have h7 : c * N * ρ ^ α ≤ δ := (mul_le_of_le_one_right (by positivity) hρα).trans h4
      have h8 : L * ρ ^ α * ‖Q‖ ≤ δ * ‖Q‖ := mul_le_mul_of_nonneg_right hLρ (norm_nonneg Q)
      rw [h6, mul_add δ, mul_one]
      exact add_le_add h7 h8
    rw [h1, parabolicMap_zero, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos hc0]
    calc c * |G (symmMatrix (c⁻¹ • Q)) (parabolicMap z ρ y) - G (symmMatrix (c⁻¹ • Q)) z|
        ≤ c * ((N + L * (c⁻¹ * ‖Q‖)) * (ρ ^ α * parabolicDist y 0 ^ α)) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hc0.le
          gcongr
      _ = c * ((N + L * (c⁻¹ * ‖Q‖)) * ρ ^ α) * parabolicDist y 0 ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)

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
  refine ⟨ρ / 2, D * (1 + 1 / δ), by positivity, by positivity, fun G u M N hG hM hu huM z hz ↦ ?_⟩
  have hN := hG.nonneg
  have hzc : cylinder z ρ ⊆ cylinder 0 1 := fun y hy ↦ by
    have h1 := hy.1.1
    have h2 := hy.1.2
    have h3 := hz.1.1
    have h4 := hz.1.2
    have h5 := mem_ball.1 hy.2
    have h6 := mem_ball.1 hz.2
    refine ⟨⟨?_, h2.trans h4⟩, ?_⟩
    · simp only [Prod.fst_zero, one_pow, zero_sub]
      nlinarith
    · rw [mem_ball]
      exact (dist_triangle y.2 z.2 0).trans_lt (by linarith)
  obtain ⟨A, hA⟩ : ∃ A, A = M + N + N / δ := ⟨_, rfl⟩
  have hNδ : 0 ≤ N / δ := by positivity
  have hA0 : 0 < A := by linarith
  have hAMN : A ≤ (1 + 1 / δ) * (M + N) := by
    have h1 : 0 ≤ 1 / δ * M := by positivity
    have h2 : A = M + N + 1 / δ * N := by rw [hA]; ring
    rw [h2]
    linarith
  obtain ⟨H, hH, hH0, hsol, hv, hosc⟩ := hu.exists_normalized_at hα hG huM hA0 (by linarith)
    (by rw [← div_le_iff₀' hδ]; linarith) hρ (by linarith) hLρ hzc
  obtain ⟨c₁, l₁, B₁, a₁, hB₁, hBn, han, happ⟩ := horig H _ hH hH0 hsol hv hosc
  have hfin : D * A ≤ D * (1 + 1 / δ) * (M + N) := by
    rw [mul_assoc]
    gcongr
  have hzero : 0 ≤ C₀ * (ρ ^ (2 + α))⁻¹ * A := by positivity
  have hDA : D * A = A * (ρ ^ 2)⁻¹ * C₀ + A + C₀ * (ρ ^ (2 + α))⁻¹ * A := by rw [hD]; ring
  refine ⟨A * c₁, (A * ρ⁻¹) • l₁, (A * (ρ ^ 2)⁻¹) • B₁, A * (ρ ^ 2)⁻¹ * a₁ + G 0 z, fun v w ↦ ?_,
    ?_, ?_, fun y hy ↦ ?_⟩
  · simp only [_root_.smul_apply, hB₁ v w]
  · refine (B₁.opNorm_smul_le _).trans (le_trans ?_ hfin)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : A * (ρ ^ 2)⁻¹ * ‖B₁‖ ≤ A * (ρ ^ 2)⁻¹ * C₀ := by gcongr
    linarith
  · refine ((abs_add_le _ _).trans ?_).trans hfin
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A * (ρ ^ 2)⁻¹)]
    have h1 : A * (ρ ^ 2)⁻¹ * |a₁| ≤ A * (ρ ^ 2)⁻¹ * C₀ := by gcongr
    have h2 := hG.abs_le z (hzc (mem_cylinder_self z hρ))
    linarith
  · set y' : ℝ × 𝔼 d := ((ρ ^ 2)⁻¹ * (y.1 - z.1), ρ⁻¹ • (y.2 - z.2)) with hy'
    have hρ2 : 0 < ρ ^ 2 := by positivity
    have h5 : parabolicMap z ρ y' = y := by
      ext1
      · simp only [parabolicMap, hy']
        rw [mul_inv_cancel_left₀ hρ2.ne']
        ring
      · simp only [parabolicMap, hy']
        rw [smul_inv_smul₀ hρ.ne', add_sub_cancel]
    have h6 : parabolicDist y' 0 = ρ⁻¹ * parabolicDist y z := by
      have h7 := parabolicDist_parabolicMap z hρ.le y' 0
      rw [h5, parabolicMap_zero] at h7
      rw [h7, inv_mul_cancel_left₀ hρ.ne']
    have h7 := parabolicDist_le_of_mem_closedCylinder (by positivity) hy
    have h8 : y' ∈ cylinder (0 : ℝ × 𝔼 d) 1 := by
      refine closedCylinder_subset_cylinder 0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (mem_closedCylinder_of_parabolicDist_le ?_ ?_)
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hy.1.2])
      · rw [h6, inv_mul_le_iff₀ hρ]
        linarith
    have h1 := happ y' h8
    have h9 : ρ ^ 2 * y'.1 = y.1 - z.1 := mul_inv_cancel_left₀ hρ2.ne' _
    rw [h5, h6, h9] at h1
    have h3 : u y - parabPoly z (A * c₁) ((A * ρ⁻¹) • l₁) ((A * (ρ ^ 2)⁻¹) • B₁)
        (A * (ρ ^ 2)⁻¹ * a₁ + G 0 z) y =
        A * (A⁻¹ * (u y - G 0 z * (y.1 - z.1)) - parabPoly 0 c₁ l₁ B₁ a₁ y') := by
      simp only [parabPoly, quadPoly, hy', Prod.fst_zero, Prod.snd_zero, sub_zero,
        _root_.smul_apply, map_smul, smul_eq_mul]
      field_simp
      ring
    have h0 := parabolicDist_nonneg y z
    rw [h3, abs_mul, abs_of_pos hA0]
    rw [Real.mul_rpow (by positivity) h0, Real.inv_rpow hρ.le] at h1
    have h10 : 0 ≤ parabolicDist y z ^ (2 + α) := by positivity
    refine (mul_le_mul_of_nonneg_left h1 hA0.le).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right hfin h10))
    have h11 : 0 ≤ (C₀ * (ρ ^ 2)⁻¹ + 1) * A * parabolicDist y z ^ (2 + α) := by positivity
    have h12 : D * A * parabolicDist y z ^ (2 + α) =
        (C₀ * (ρ ^ 2)⁻¹ + 1) * A * parabolicDist y z ^ (2 + α) +
        A * (C₀ * ((ρ ^ (2 + α))⁻¹ * parabolicDist y z ^ (2 + α))) := by rw [hD]; ring
    linarith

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
  have h8 : Tendsto (fun y ↦ 2 * (C * (M + N)) * parabolicDist z y ^ α) (𝓝 z) (𝓝 0) := by
    have h9 : Continuous fun y ↦ 2 * (C * (M + N)) * parabolicDist z y ^ α :=
      continuous_const.mul ((continuous_parabolicDist z).rpow_const fun _ ↦ Or.inr hα.le)
    exact h9.tendsto' _ _ (by rw [parabolicDist_self, Real.zero_rpow hα.ne', mul_zero])
  filter_upwards [h8.eventually (gt_mem_nhds hε),
    ((continuous_parabolicDist z).tendsto' z 0 (parabolicDist_self z)).eventually
      (gt_mem_nhds hρ)] with y hy1 hy2 hyt
  rw [parabolicDist_comm] at hy1 hy2
  have h9 := happ z (hS hz) y (mem_closedCylinder_of_parabolicDist_le hyt hy2.le)
  rw [hcz] at h9
  have h0 := parabolicDist_nonneg y z
  refine h9.trans ?_
  have h10 : parabolicDist y z ^ 2 ≤ (z.1 - y.1) + ‖y.2 - z.2‖ ^ 2 := by
    rw [parabolicDist, dist_eq_norm]
    rcases le_total √|y.1 - z.1| ‖y.2 - z.2‖ with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h, Real.sq_sqrt (abs_nonneg _), abs_of_nonpos (by linarith)]
      linarith [sq_nonneg ‖y.2 - z.2‖]
  have h11 : C * (M + N) * parabolicDist y z ^ α ≤ ε := by
    have h12 : 0 ≤ C * (M + N) * parabolicDist y z ^ α := by positivity
    linarith
  rw [add_comm (2 : ℝ), Real.rpow_add_of_nonneg h0 hα.le zero_le_two, Real.rpow_two, ← mul_assoc]
  exact mul_le_mul h11 h10 (sq_nonneg _) hε.le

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
