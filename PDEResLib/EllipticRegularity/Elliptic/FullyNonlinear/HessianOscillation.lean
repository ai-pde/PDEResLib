import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.Concave
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.DecayIteration

/-!
# The oscillation of the second derivatives
 Let `u` be a solution of a concave equation `F(D²u) = 0` whose second differences are bounded. Then
the second derivatives `q x` exist at almost every point `x`, and the pure second derivatives
satisfy the weak Harnack inequality from below their upper bounds. Ellipticity bounds the difference
`q x − q y` by its values on a finite set of directions from one side. Together, this shows that the
oscillation of the second derivatives decays geometrically.

## Main results

* `exists_finset_directions`: a finite set of directions which controls all quadratic forms with
  `𝓜⁺ ≥ 0`.
* `IsHessianData.exists_setLAverage_le`: the weak Harnack inequality for pure second derivatives.
* `IsHessianData.exists_abs_sub_le`: the power decay of the oscillation.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 6.
-/

open Matrix Metric Filter Topology PDEResLib Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ}
  {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A bound for a symmetric quadratic form is a bound for the bilinear form. -/
theorem abs_apply_le_of_abs_apply_self_le {Q : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ a b, Q a b = Q b a)
    {M : ℝ} (hQ : ∀ a, |Q a a| ≤ M * ‖a‖ ^ 2) (a b : E) : |Q a b| ≤ M * ‖a‖ * ‖b‖ := by
  have hunit : ∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 → |Q a b| ≤ M := by
    intro a b ha hb
    have h1 := abs_le.1 (hQ (a + b))
    have h2 := abs_le.1 (hQ (a - b))
    have h3 := parallelogram_law_with_norm ℝ a b
    have h4 : Q (a + b) (a + b) - Q (a - b) (a - b) = 4 * Q a b := by
      simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply]
      rw [hs b a]
      ring
    have h5 : M * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) = 4 * M := by
      rw [h3, ha, hb]
      ring
    rw [abs_le]
    constructor <;> linarith
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have h1 := hunit (‖a‖⁻¹ • a) (‖b‖⁻¹ • b)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha0.ne'])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb0.ne'])
  rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_mul, abs_of_pos (inv_pos.2 ha0), abs_of_pos (inv_pos.2 hb0), inv_mul_le_iff₀ hb0,
    inv_mul_le_iff₀ ha0] at h1
  linarith

/-- **A finite set of directions.** There is a finite set `S` of unit vectors such that every
symmetric quadratic form with `𝓜⁺ ≥ 0` which is at most `κ` on `S` is bounded by a multiple of `κ`.
-/
theorem exists_finset_directions (d : ℕ) {lam Lam : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (C : ℝ), (∀ e ∈ S, ‖e‖ = 1) ∧ 0 < C ∧
      ∀ (Q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (κ : ℝ), 0 ≤ κ →
      (∀ a b, Q a b = Q b a) → 0 ≤ pucciPlus lam Lam (symmMatrix Q) → (∀ e ∈ S, Q e e ≤ κ) →
      ∀ a, |Q a a| ≤ C * κ * ‖a‖ ^ 2 := by
  have hL : 0 < Lam := hl.trans_le hlL
  set C₂ := 1 + Lam * d / lam with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  obtain ⟨t, hts, htf, hcov⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).finite_cover_balls
      (show 0 < 1 / (4 * C₂) by positivity)
  refine ⟨htf.toFinset, 2 * C₂, fun e he ↦ ?_, by positivity, fun Q κ hκ hs hQ hS ↦ ?_⟩
  · simpa using hts (htf.mem_toFinset.1 he)
  -- an upper bound `K` for the form gives a bound of its absolute value
  have habs : ∀ K : ℝ, 0 ≤ K → (∀ a, Q a a ≤ K * ‖a‖ ^ 2) → ∀ a, |Q a a| ≤ C₂ * K * ‖a‖ ^ 2 := by
    intro K hK h a
    have h1 := neg_le_apply_self_of_le_pucciPlus hl hlL (A := 0) hK h (by simpa using hQ) a
    have h2 : 0 ≤ K * ‖a‖ ^ 2 := by positivity
    have h3 : 0 ≤ Lam * d / lam * (K * ‖a‖ ^ 2) := by positivity
    have h4 : (Lam * d * K + 0) / lam * ‖a‖ ^ 2 = Lam * d / lam * (K * ‖a‖ ^ 2) := by ring
    rw [h4] at h1
    rw [abs_le, hC₂]
    constructor <;> linarith [h a]
  rcases (sphere (0 : EuclideanSpace ℝ (Fin d)) 1).eq_empty_or_nonempty with hemp | hne
  · intro a
    have ha : a = 0 := by
      by_contra ha
      have h1 : ‖a‖⁻¹ • a ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]
      rw [hemp] at h1
      exact h1
    simp [ha]
  obtain ⟨a₀, ha₀, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMaxOn hne
    (f := fun a ↦ Q a a) (by fun_prop)
  rw [mem_sphere_zero_iff_norm] at ha₀
  set K := max (Q a₀ a₀) 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hQK : ∀ a, Q a a ≤ K * ‖a‖ ^ 2 := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
    have h1 : Q (‖a‖⁻¹ • a) (‖a‖⁻¹ • a) ≤ Q a₀ a₀ := hmax (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha0.ne'])
    rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      inv_mul_le_iff₀ ha0, inv_mul_le_iff₀ ha0] at h1
    calc Q a a ≤ ‖a‖ * (‖a‖ * Q a₀ a₀) := h1
      _ ≤ ‖a‖ * (‖a‖ * K) := by gcongr; exact le_max_left _ _
      _ = _ := by ring
  have hbil := abs_apply_le_of_abs_apply_self_le hs (habs K hK0 hQK)
  have hK2 : K ≤ 2 * κ := by
    rcases le_or_gt (Q a₀ a₀) 0 with h0 | h0
    · rw [hK, max_eq_right h0]
      positivity
    obtain ⟨e, het, hae⟩ := mem_iUnion₂.1 (hcov (mem_sphere_zero_iff_norm.2 ha₀))
    have he1 : ‖e‖ = 1 := by simpa using hts het
    have h1 := hS e (htf.mem_toFinset.2 het)
    have h2 := (le_abs_self _).trans (hbil (a₀ - e) (a₀ + e))
    have h3 : Q (a₀ - e) (a₀ + e) = Q a₀ a₀ - Q e e := by
      simp only [map_add, map_sub, _root_.sub_apply]
      rw [hs e a₀]
      ring
    have h4 : ‖a₀ + e‖ ≤ 2 := (norm_add_le _ _).trans (by rw [ha₀, he1]; norm_num)
    have h5 : ‖a₀ - e‖ ≤ 1 / (4 * C₂) := by
      rw [mem_ball, dist_eq_norm] at hae
      exact hae.le
    have h6 : C₂ * K * ‖a₀ - e‖ * ‖a₀ + e‖ ≤ C₂ * K * (1 / (4 * C₂)) * 2 := by gcongr
    have h7 : C₂ * K * (1 / (4 * C₂)) * 2 = K / 2 := by field_simp; norm_num
    have h8 : K = Q a₀ a₀ := max_eq_left h0.le
    linarith
  intro a
  refine (habs K hK0 hQK a).trans ?_
  calc C₂ * K * ‖a‖ ^ 2 ≤ C₂ * (2 * κ) * ‖a‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- The data for the oscillation estimate: a solution `u` of `F(D²u) = 0` in `B_R(z)`, with second
differences bounded by `K|h|²`, whose second derivatives at the points of a set `T` of full measure
are given by `q`. -/
structure IsHessianData (lam Lam : ℝ) (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (u : E → ℝ)
    (q : E → E →L[ℝ] E →L[ℝ] ℝ) (T : Set E) (K : ℝ) (z : E) (R : ℝ) : Prop where
  /-- The operator is uniformly elliptic. -/
  elliptic : IsUniformlyElliptic lam Lam F
  /-- The operator is concave. -/
  concave : ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F
  /-- The function is a viscosity solution. -/
  solution : IsViscositySolution F (fun _ ↦ 0) (ball z R) u
  /-- The bound for the second differences. -/
  bound : ∀ x h, x + h ∈ ball z R → x - h ∈ ball z R → |secondDifference u h x| ≤ K * ‖h‖ ^ 2
  /-- The set `T` has full measure. -/
  ae_mem : ∀ᵐ x, x ∈ ball z R → x ∈ T
  /-- The second-order expansion at the points of `T`. -/
  taylor : ∀ x ∈ T, ∃ L, HasTaylorTwoAt u L (q x) x
  /-- The second derivatives are symmetric. -/
  symm : ∀ x ∈ T, ∀ a b, q x a b = q x b a
  /-- The equation at the points of `T`. -/
  eq_zero : ∀ x ∈ T, F (symmMatrix (q x)) = 0

namespace IsHessianData

variable {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
  {T : Set (EuclideanSpace ℝ (Fin d))} {K R : ℝ} {z : EuclideanSpace ℝ (Fin d)}

/-- The data in a smaller ball. -/
theorem mono (h : IsHessianData lam Lam F u q T K z R) {z' : E} {r : ℝ}
    (hr : ball z' r ⊆ ball z R) : IsHessianData lam Lam F u q T K z' r where
  elliptic := h.elliptic
  concave := h.concave
  solution := h.solution.mono hr
  bound := fun x k h1 h2 ↦ h.bound x k (hr h1) (hr h2)
  ae_mem := h.ae_mem.mono fun _ hx hx' ↦ hx (hr hx')
  taylor := h.taylor
  symm := h.symm
  eq_zero := h.eq_zero

/-- The points of `T` are dense in the ball. -/
theorem exists_mem (h : IsHessianData lam Lam F u q T K z R) {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) (hUR : U ⊆ ball z R) : ∃ x ∈ T, x ∈ U := by
  by_contra hcon
  push Not at hcon
  have h1 : volume U = 0 := measure_eq_zero_iff_ae_notMem.2
    (h.ae_mem.mono fun x hx hxU ↦ hcon x (hx (hUR hxU)) hxU)
  exact (hU.measure_pos volume hne).ne' h1

/-- The bound for the second derivatives. -/
theorem abs_apply_self_le (h : IsHessianData lam Lam F u q T K z R) {x : E} (hx : x ∈ T)
    (hxR : x ∈ ball z R) (a : E) : |q x a a| ≤ K * ‖a‖ ^ 2 := by
  obtain ⟨L, hL⟩ := h.taylor x hx
  refine le_of_tendsto (hL.tendsto_secondDifference a).abs ?_
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • a ∈ ball z R ∧ x - t • a ∈ ball z R :=
    ((by fun_prop : Continuous fun t : ℝ ↦ x + t • a).continuousAt.eventually_mem
      (by simpa using isOpen_ball.mem_nhds hxR)).and
    ((by fun_prop : Continuous fun t : ℝ ↦ x - t • a).continuousAt.eventually_mem
      (by simpa using isOpen_ball.mem_nhds hxR))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
  have h2 := h.bound x (t • a) ht.1 ht.2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
  rw [abs_div, abs_of_pos (by positivity : 0 < t ^ 2), div_le_iff₀ (by positivity)]
  linarith

/-- An upper bound for a pure second derivative is an upper bound for second differences. -/
theorem secondDifference_le (h : IsHessianData lam Lam F u q T K z R) {e : E} {m : ℝ}
    (hm : ∀ x ∈ T ∩ ball z R, q x e e ≤ m) {x : E} (h1 : x + e ∈ ball z R)
    (h2 : x - e ∈ ball z R) : secondDifference u e x ≤ m := by
  have h3 := le_secondDifference_of_ae_tendsto volume (w := fun y ↦ -u y) (c := -m) (M := K)
    isOpen_ball (convex_ball z R) h.solution.sub.1.neg (fun y k hy hy' ↦ by
      rw [secondDifference_neg]
      exact neg_le_neg (abs_le.1 (h.bound y k hy hy')).2) (h.ae_mem.mono fun y hy hyR ↦ by
      obtain ⟨L, hL⟩ := h.taylor y (hy hyR)
      refine ⟨-q y e e, neg_le_neg (hm y ⟨hy hyR, hyR⟩), ?_⟩
      simp only [secondDifference_neg, neg_div]
      exact (hL.tendsto_secondDifference e).neg) h1 h2
  rw [secondDifference_neg] at h3
  linarith

end IsHessianData

/-- **The weak Harnack inequality for pure second derivatives.** If `m` is an upper bound of the
second derivative in the direction `e` in `B_R(z)`, then the average of a power of the distance to
`m` over `B_{R/8}(z)` is controlled by the distance at every point. -/
theorem IsHessianData.exists_setLAverage_le (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (T : Set (EuclideanSpace ℝ (Fin d))) (K : ℝ) (z : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      IsHessianData lam Lam F u q T K z R → ∀ (e : EuclideanSpace ℝ (Fin d)) (m : ℝ), ‖e‖ = 1 →
      (∀ x ∈ T ∩ ball z R, q x e e ≤ m) →
      AEMeasurable (fun y ↦ ENNReal.ofReal ((m - q y e e) ^ p))
        (volume.restrict (ball z (R / 8))) ∧
      ∀ x ∈ T ∩ ball z (R / 8), ⨍⁻ y in ball z (R / 8), ENNReal.ofReal ((m - q y e e) ^ p) ∂volume ≤
        ENNReal.ofReal ((C * (m - q x e e)) ^ p) := by
  obtain ⟨p, C, hp, hC, hwh⟩ := exists_setLAverage_rpow_le_mul_add_of_isPucciSuper_ball hd hl hlL
  refine ⟨p, C, hp, hC, fun F u q T K z R hR h e m he hm ↦ ?_⟩
  set t : ℕ → ℝ := fun n ↦ R / 2 * (1 / ((n : ℝ) + 1)) with ht
  have ht0 : ∀ n, 0 < t n := fun n ↦ by positivity
  have htR : ∀ n, t n ≤ R / 2 := fun n ↦ by
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htlim : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (ht0 n).ne'⟩
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R / 2)
  set v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n y ↦
    m - secondDifference u (t n • e) y / t n ^ 2 with hv
  have hvlim : ∀ y ∈ T, Tendsto (fun n ↦ v n y) atTop (𝓝 (m - q y e e)) := fun y hy ↦ by
    obtain ⟨L, hL⟩ := h.taylor y hy
    exact ((hL.tendsto_secondDifference e).comp htlim).const_sub m
  have hnorm : ∀ n, ‖t n • e‖ = t n := fun n ↦ by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (ht0 n).le]
  have hin : ∀ n, ∀ y ∈ ball z (R / 2), y + t n • e ∈ ball z R ∧ y - t n • e ∈ ball z R := by
    intro n y hy
    rw [mem_ball, dist_eq_norm] at hy
    simp only [mem_ball, dist_eq_norm]
    constructor
    · rw [add_sub_right_comm]
      linarith [norm_add_le (y - z) (t n • e), hnorm n, htR n]
    · rw [sub_right_comm]
      linarith [norm_sub_le (y - z) (t n • e), hnorm n, htR n]
  have hv0 : ∀ n, ∀ y ∈ ball z (R / 2), 0 ≤ v n y := by
    intro n y hy
    have h1 := h.secondDifference_le (e := t n • e) (m := t n ^ 2 * m) (fun x hx ↦ by
      rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left (hm x hx) (by positivity)) (hin n y hy).1 (hin n y hy).2
    rw [hv, sub_nonneg, div_le_iff₀ (pow_pos (ht0 n) 2)]
    linarith
  have hvsup : ∀ n, IsPucciSuper lam Lam (fun _ ↦ 0) (ball z (R / 2)) (v n) := by
    intro n
    have h1 := (h.solution.isPucciSub_secondDifference h.elliptic h.concave hl hlL (h := t n • e)
      (r := R / 2) (by rw [hnorm]; linarith [htR n])).affine hl hlL
      (inv_nonneg.2 (pow_pos (ht0 n) 2).le) (-m)
    rw [isPucciSuper_neg_iff]
    convert h1 using 2 with y y
    · simp
    · simp only [hv]
      ring
  have hsub : ball z (R / 8) ⊆ ball z (R / 2) := ball_subset_ball (by linarith)
  have hmeas : ∀ n, AEMeasurable (fun y ↦ ENNReal.ofReal (v n y ^ p))
      (volume.restrict (ball z (R / 8))) := fun n ↦
    ((((hvsup n).1.mono hsub).aemeasurable measurableSet_ball).pow_const p).ennreal_ofReal
  have hlim : ∀ y ∈ T, Tendsto (fun n ↦ ENNReal.ofReal (v n y ^ p)) atTop
      (𝓝 (ENNReal.ofReal ((m - q y e e) ^ p))) := fun y hy ↦
    ENNReal.tendsto_ofReal ((hvlim y hy).rpow_const (Or.inr hp.le))
  have hae : ∀ᵐ y ∂volume.restrict (ball z (R / 8)), y ∈ T := by
    filter_upwards [ae_restrict_of_ae h.ae_mem, ae_restrict_mem measurableSet_ball] with y hy hy'
    exact hy (ball_subset_ball (by linarith) hy')
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hmeas (hae.mono hlim), fun x hx ↦ ?_⟩
  -- the inequality for the difference quotients
  have hn : ∀ n, ⨍⁻ y in ball z (R / 8), ENNReal.ofReal (v n y ^ p) ∂volume ≤
      ENNReal.ofReal ((C * v n x) ^ p) := by
    intro n
    have h1 := hwh (v n) _ z (R / 2) (by positivity) (hvsup n) continuousOn_const (hv0 n) x
      (by rw [show R / 2 / 4 = R / 8 by ring]; exact hx.2)
    rw [show R / 2 / 4 = R / 8 by ring, eLpNorm_fun_zero, mul_zero, add_zero,
      ← ENNReal.ofReal_mul hC.le] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le (hv0 n x (hsub hx.2))) hp.le] at h2
  have hright : Tendsto (fun n ↦ ENNReal.ofReal ((C * v n x) ^ p)) atTop
      (𝓝 (ENNReal.ofReal ((C * (m - q x e e)) ^ p))) :=
    ENNReal.tendsto_ofReal (((hvlim x hx.1).const_mul C).rpow_const (Or.inr hp.le))
  -- Fatou's lemma
  calc ⨍⁻ y in ball z (R / 8), ENNReal.ofReal ((m - q y e e) ^ p) ∂volume
      = ⨍⁻ y in ball z (R / 8), liminf (fun n ↦ ENNReal.ofReal (v n y ^ p)) atTop ∂volume :=
        laverage_congr (hae.mono fun y hy ↦ (hlim y hy).liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ⨍⁻ y in ball z (R / 8), ENNReal.ofReal (v n y ^ p) ∂volume) atTop :=
        lintegral_liminf_le' fun n ↦ (hmeas n).smul_measure _
    _ ≤ liminf (fun n ↦ ENNReal.ofReal ((C * v n x) ^ p)) atTop :=
        liminf_le_liminf (Eventually.of_forall hn)
    _ = _ := hright.liminf_eq

/-- The supremum of the pure second derivatives in the direction `e` over the points of `T` in
`B_r(z)`. -/
def hessianSup (q : E → E →L[ℝ] E →L[ℝ] ℝ) (T : Set E) (z e : E) (r : ℝ) : ℝ :=
  sSup ((fun x ↦ q x e e) '' (T ∩ ball z r))

/-- The infimum of the pure second derivatives in the direction `e` over the points of `T` in
`B_r(z)`. -/
def hessianInf (q : E → E →L[ℝ] E →L[ℝ] ℝ) (T : Set E) (z e : E) (r : ℝ) : ℝ :=
  sInf ((fun x ↦ q x e e) '' (T ∩ ball z r))

namespace IsHessianData

variable {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
  {T : Set (EuclideanSpace ℝ (Fin d))} {K R : ℝ} {z : EuclideanSpace ℝ (Fin d)}

/-- The pure second derivatives lie between their infimum and their supremum. -/
theorem mem_Icc (h : IsHessianData lam Lam F u q T K z R) {x : E} (hx : x ∈ T ∩ ball z R)
    (e : E) : q x e e ∈ Icc (hessianInf q T z e R) (hessianSup q T z e R) := by
  constructor
  · refine csInf_le ⟨-(K * ‖e‖ ^ 2), ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (abs_le.1 (h.abs_apply_self_le hy.1 hy.2 e)).1
  · refine le_csSup ⟨K * ‖e‖ ^ 2, ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (abs_le.1 (h.abs_apply_self_le hy.1 hy.2 e)).2

/-- A bound for the differences of the pure second derivatives is a bound for the oscillation. -/
theorem hessianSup_sub_hessianInf_le (h : IsHessianData lam Lam F u q T K z R) (hR : 0 < R) {e : E}
    {B : ℝ} (hB : ∀ x ∈ T ∩ ball z R, ∀ y ∈ T ∩ ball z R, q x e e - q y e e ≤ B) :
    hessianSup q T z e R - hessianInf q T z e R ≤ B := by
  obtain ⟨x₀, hx₀, hx₀'⟩ := h.exists_mem isOpen_ball (nonempty_ball.2 hR) subset_rfl
  have hne : ((fun x ↦ q x e e) '' (T ∩ ball z R)).Nonempty := ⟨_, x₀, ⟨hx₀, hx₀'⟩, rfl⟩
  rw [sub_le_iff_le_add]
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← sub_le_iff_le_add']
  refine le_csInf hne ?_
  rintro _ ⟨y, hy, rfl⟩
  have := hB x hx y hy
  dsimp only
  linarith

/-- The supremum and the infimum over a smaller ball. -/
theorem hessian_mono (h : IsHessianData lam Lam F u q T K z R) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (e : E) : hessianSup q T z e r ≤ hessianSup q T z e R ∧
      hessianInf q T z e R ≤ hessianInf q T z e r := by
  have hsub : ball z r ⊆ ball z R := ball_subset_ball hrR
  obtain ⟨x₀, hx₀, hx₀'⟩ := h.exists_mem isOpen_ball (nonempty_ball.2 hr) hsub
  have hne : ((fun x ↦ q x e e) '' (T ∩ ball z r)).Nonempty := ⟨_, x₀, ⟨hx₀, hx₀'⟩, rfl⟩
  constructor
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (h.mem_Icc ⟨hx.1, hsub hx.2⟩ e).2
  · refine le_csInf hne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (h.mem_Icc ⟨hx.1, hsub hx.2⟩ e).1

end IsHessianData

/-- **One step of the oscillation estimate.** The oscillation of the second derivatives in `B_R(z)`
is controlled by the decrease of the suprema, over a finite set of directions, from `B_R(z)` to
`B_{R/8}(z)`. -/
theorem IsHessianData.exists_abs_sub_le_sum (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (A : ℝ), (∀ e ∈ S, ‖e‖ = 1) ∧ 0 < A ∧
      ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (q : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (T : Set (EuclideanSpace ℝ (Fin d))) (K : ℝ) (z : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      IsHessianData lam Lam F u q T K z R → ∀ x ∈ T ∩ ball z R, ∀ y ∈ T ∩ ball z R, ∀ a,
        |(q x - q y) a a| ≤
          A * (∑ e ∈ S, (hessianSup q T z e R - hessianSup q T z e (R / 8))) * ‖a‖ ^ 2 := by
  obtain ⟨S, C₁, hS, hC₁, hdir⟩ := exists_finset_directions d hl hlL
  obtain ⟨p, C, hp, hC, hwh⟩ := IsHessianData.exists_setLAverage_le d hd hl hlL
  set N : ℝ := (S.card : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  set A₀ := N ^ (1 / p) * C with hA₀
  have hA₀0 : 0 < A₀ := by positivity
  refine ⟨S, 2 * (C₁ * A₀), hS, by positivity, fun F u q T K z R hR h ↦ ?_⟩
  have hsub : ball z (R / 8) ⊆ ball z R := ball_subset_ball (by linarith)
  set D : EuclideanSpace ℝ (Fin d) → ℝ := fun e ↦
    hessianSup q T z e R - hessianSup q T z e (R / 8) with hD
  have hD0 : ∀ e, 0 ≤ D e := fun e ↦
    sub_nonneg.2 (h.hessian_mono (by positivity) (by linarith) e).1
  have hDsum : 0 ≤ ∑ e ∈ S, D e := Finset.sum_nonneg fun e _ ↦ hD0 e
  -- the weak Harnack inequality, with the infimum on the right
  have havg : ∀ e ∈ S, ⨍⁻ y in ball z (R / 8),
      ENNReal.ofReal ((hessianSup q T z e R - q y e e) ^ p) ∂volume ≤
        ENNReal.ofReal ((C * D e) ^ p) := by
    intro e he
    have h1 := (hwh F u q T K z R hR h e _ (hS e he) fun x hx ↦ (h.mem_Icc hx e).2).2
    have hlim : Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((C * (D e + η)) ^ p)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal ((C * D e) ^ p))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ENNReal.tendsto_ofReal ?_)
      refine Tendsto.rpow_const ?_ (Or.inr hp.le)
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η (hη : 0 < η) ↦ ?_)
    obtain ⟨x₀, hx₀, hx₀'⟩ := h.exists_mem isOpen_ball
      (nonempty_ball.2 (by positivity : 0 < R / 8)) hsub
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
      (s := (fun x ↦ q x e e) '' (T ∩ ball z (R / 8))) ⟨_, x₀, ⟨hx₀, hx₀'⟩, rfl⟩
      (sub_lt_self (hessianSup q T z e (R / 8)) hη)
    refine (h1 x hx).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 := (h.mem_Icc ⟨hx.1, hsub hx.2⟩ e).2
    refine Real.rpow_le_rpow (mul_nonneg hC.le (by linarith)) ?_ hp.le
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    simp only [hD]
    dsimp only at hlt
    linarith
  -- a point at which all pure second derivatives are close to their suprema
  obtain ⟨y₀, hy₀, hy₀le⟩ : ∃ y₀ ∈ T ∩ ball z R, ∀ e ∈ S,
      hessianSup q T z e R - q y₀ e e ≤ A₀ * ∑ e ∈ S, D e := by
    have hμ : volume.restrict (ball z (R / 8)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact (measure_ball_pos volume z (by positivity)).ne'
    have : IsFiniteMeasure (volume.restrict (ball z (R / 8))) :=
      ⟨by simpa using measure_ball_lt_top⟩
    have hmeas : ∀ e ∈ S, AEMeasurable
        (fun y ↦ ENNReal.ofReal ((hessianSup q T z e R - q y e e) ^ p))
        (volume.restrict (ball z (R / 8))) := fun e he ↦
      (hwh F u q T K z R hR h e _ (hS e he) fun x hx ↦ (h.mem_Icc hx e).2).1
    have hnull : volume.restrict (ball z (R / 8)) {y | ¬(y ∈ T ∧ y ∈ ball z R)} = 0 := by
      rw [← ae_iff]
      filter_upwards [ae_restrict_of_ae h.ae_mem, ae_restrict_mem measurableSet_ball] with y hy hy'
      exact ⟨hy (hsub hy'), hsub hy'⟩
    obtain ⟨y₀, hy₀, hle⟩ := exists_notMem_null_le_laverage hμ
      (Finset.aemeasurable_fun_sum S hmeas) hnull
    simp only [mem_ofPred_eq, not_not] at hy₀
    refine ⟨y₀, hy₀, fun e he ↦ ?_⟩
    have h1 : ⨍⁻ y in ball z (R / 8),
        ∑ e ∈ S, ENNReal.ofReal ((hessianSup q T z e R - q y e e) ^ p) ∂volume ≤
          ENNReal.ofReal (N * (C * ∑ e ∈ S, D e) ^ p) := by
      calc _ = ∑ e ∈ S, ⨍⁻ y in ball z (R / 8),
            ENNReal.ofReal ((hessianSup q T z e R - q y e e) ^ p) ∂volume :=
            lintegral_finsetSum' S fun e he ↦ (hmeas e he).smul_measure _
        _ ≤ ∑ _e ∈ S, ENNReal.ofReal ((C * ∑ e ∈ S, D e) ^ p) := by
            refine Finset.sum_le_sum fun e he ↦ (havg e he).trans (ENNReal.ofReal_le_ofReal ?_)
            have h2 : D e ≤ ∑ e ∈ S, D e := Finset.single_le_sum (fun e _ ↦ hD0 e) he
            exact Real.rpow_le_rpow (mul_nonneg hC.le (hD0 e)) (by gcongr) hp.le
        _ = ENNReal.ofReal (S.card * (C * ∑ e ∈ S, D e) ^ p) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
            rw [hN]
            linarith
    have h2 : ENNReal.ofReal ((hessianSup q T z e R - q y₀ e e) ^ p) ≤
        ENNReal.ofReal (N * (C * ∑ e ∈ S, D e) ^ p) :=
      (Finset.single_le_sum (f := fun e ↦ ENNReal.ofReal ((hessianSup q T z e R - q y₀ e e) ^ p))
        (fun _ _ ↦ bot_le) he).trans (hle.trans h1)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    have h3 : N * (C * ∑ e ∈ S, D e) ^ p = (A₀ * ∑ e ∈ S, D e) ^ p := by
      rw [hA₀, mul_assoc, Real.mul_rpow (x := N ^ (1 / p)) (by positivity) (by positivity),
        ← Real.rpow_mul hN0.le,
        one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [h3] at h2
    exact (Real.rpow_le_rpow_iff (sub_nonneg.2 (h.mem_Icc hy₀ e).2) (by positivity) hp).1 h2
  -- ellipticity
  have hone : ∀ x ∈ T ∩ ball z R, ∀ a,
      |(q x - q y₀) a a| ≤ C₁ * (A₀ * ∑ e ∈ S, D e) * ‖a‖ ^ 2 := by
    intro x hx
    refine hdir _ _ (by positivity) (fun a b ↦ ?_) ?_ fun e he ↦ ?_
    · rw [_root_.sub_apply, _root_.sub_apply, _root_.sub_apply, _root_.sub_apply, h.symm x hx.1 a b,
        h.symm y₀ hy₀.1 a b]
    · have h1 := h.elliptic.sub_le_pucciPlus (isSymm_symmMatrix (q x)) (isSymm_symmMatrix (q y₀))
      rw [h.eq_zero x hx.1, h.eq_zero y₀ hy₀.1, sub_zero] at h1
      rwa [symmMatrix_sub]
    · rw [_root_.sub_apply, _root_.sub_apply]
      linarith [hy₀le e he, (h.mem_Icc hx e).2]
  intro x hx y hy a
  have h1 := abs_le.1 (hone x hx a)
  have h2 := abs_le.1 (hone y hy a)
  simp only [_root_.sub_apply] at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith

/-- **Power decay of the oscillation of the second derivatives.** -/
theorem IsHessianData.exists_abs_sub_le (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (T : Set (EuclideanSpace ℝ (Fin d))) (K : ℝ) (z : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      0 ≤ K → IsHessianData lam Lam F u q T K z R → ∀ r, 0 < r → r ≤ R →
      ∀ x ∈ T ∩ ball z r, ∀ y ∈ T ∩ ball z r, ∀ a,
        |(q x - q y) a a| ≤ C * K * (r / R) ^ α * ‖a‖ ^ 2 := by
  obtain ⟨S, A, hS, hA, hstep⟩ := IsHessianData.exists_abs_sub_le_sum d hd hl hlL
  set A' : ℝ := S.card * A + 1 with hA'
  have hA'0 : 0 < A' := by positivity
  obtain ⟨α, C, hα, hα1, hC, hdecay⟩ := exists_le_rpow_of_geometric_decay (θ := 1 / 8)
    (γ := 1 - 1 / A') (by norm_num) (by norm_num) (sub_lt_self _ (by positivity))
  refine ⟨α, A * C * (S.card * 2 + 1), hα, hα1, by positivity,
    fun F u q T K z R hR hK h r hr hrR ↦ ?_⟩
  set W : ℝ → ℝ := fun r ↦ ∑ e ∈ S, (hessianSup q T z e r - hessianInf q T z e r) with hW
  have hdata : ∀ {r}, r ≤ R → IsHessianData lam Lam F u q T K z r := fun hr ↦
    h.mono (ball_subset_ball hr)
  have hnn : ∀ r, 0 < r → r ≤ R → ∀ e, 0 ≤ hessianSup q T z e r - hessianInf q T z e r := by
    intro r hr hrR e
    obtain ⟨x₀, hx₀, hx₀'⟩ := (hdata hrR).exists_mem isOpen_ball (nonempty_ball.2 hr) subset_rfl
    have h1 := (hdata hrR).mem_Icc ⟨hx₀, hx₀'⟩ e
    linarith [h1.1, h1.2]
  have hWnn : ∀ r, 0 < r → r ≤ R → 0 ≤ W r := fun r hr hrR ↦
    Finset.sum_nonneg fun e _ ↦ hnn r hr hrR e
  have hWmono : ∀ r s, 0 < r → r ≤ s → s ≤ R → W r ≤ W s := fun r s hr hrs hs ↦
    Finset.sum_le_sum fun e _ ↦ by
      have h1 := (hdata hs).hessian_mono hr hrs e
      linarith [h1.1, h1.2]
  -- the decrease of the suprema is at most the decrease of the oscillation
  have hdecr : ∀ r, 0 < r → r ≤ R →
      ∑ e ∈ S, (hessianSup q T z e r - hessianSup q T z e (r / 8)) ≤ W r - W (r / 8) := by
    intro r hr hrR
    rw [hW, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have h1 := (hdata hrR).hessian_mono (r := r / 8) (by positivity) (by linarith) e
    linarith [h1.2]
  have hWstep : ∀ r, 0 < r → r ≤ R → W (1 / 8 * r) ≤ (1 - 1 / A') * W r := by
    intro r hr hrR
    rw [one_div_mul_eq_div]
    have h1 : W r ≤ S.card * A * (W r - W (r / 8)) := by
      calc W r ≤ ∑ _e ∈ S, A * (W r - W (r / 8)) := by
            refine Finset.sum_le_sum fun e he ↦
              (hdata hrR).hessianSup_sub_hessianInf_le hr fun x hx y hy ↦ ?_
            have h2 := (le_abs_self _).trans (hstep F u q T K z r hr (hdata hrR) x hx y hy e)
            rw [hS e he, one_pow, mul_one, _root_.sub_apply, _root_.sub_apply] at h2
            exact h2.trans (mul_le_mul_of_nonneg_left (hdecr r hr hrR) hA.le)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : 0 ≤ W r - W (r / 8) :=
      sub_nonneg.2 (hWmono _ _ (by positivity) (by linarith) hrR)
    have h3 : W r / A' ≤ W r - W (r / 8) := by
      rw [div_le_iff₀ hA'0, hA']
      linarith
    have h4 : (1 - 1 / A') * W r = W r - W r / A' := by ring
    linarith
  intro x hx y hy a
  have h1 := hstep F u q T K z r hr (hdata hrR) x hx y hy a
  have h2 := hdecay W R hR hWnn hWmono hWstep r hr hrR
  have h3 : W R ≤ S.card * (2 * K) := by
    calc W R ≤ ∑ _e ∈ S, 2 * K := by
          refine Finset.sum_le_sum fun e he ↦ h.hessianSup_sub_hessianInf_le hR fun x hx y hy ↦ ?_
          have h4 := abs_le.1 (h.abs_apply_self_le hx.1 hx.2 e)
          have h5 := abs_le.1 (h.abs_apply_self_le hy.1 hy.2 e)
          rw [hS e he, one_pow, mul_one] at h4 h5
          linarith [h4.2, h5.1]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : ∑ e ∈ S, (hessianSup q T z e r - hessianSup q T z e (r / 8)) ≤ W r :=
    (hdecr r hr hrR).trans (sub_le_self _ (hWnn _ (by positivity) (by linarith)))
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc _ ≤ A * (C * (r / R) ^ α * (S.card * (2 * K))) := by
        gcongr
        exact h4.trans (h2.trans (by gcongr))
    _ ≤ A * (C * (r / R) ^ α * ((S.card * 2 + 1) * K)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hA.le
        linarith
    _ = _ := by ring

end EllipticRegularity
