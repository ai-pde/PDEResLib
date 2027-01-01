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
  rcases (by positivity : 0 ≤ ‖a‖ * ‖b‖).eq_or_lt with h0 | h0
  · rcases mul_eq_zero.1 h0.symm with h | h <;> simp [norm_eq_zero.1 h]
  -- polarization for the vectors `‖b‖ a` and `‖a‖ b` of the same length
  have h1 := abs_le.1 (hQ (‖b‖ • a + ‖a‖ • b))
  have h2 := abs_le.1 (hQ (‖b‖ • a - ‖a‖ • b))
  have h3 := congrArg (M * ·) (parallelogram_law_with_norm ℝ (‖b‖ • a) (‖a‖ • b))
  simp only [map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    smul_eq_mul, hs b a] at h1 h2
  simp only [norm_smul, norm_norm] at h3
  refine le_of_mul_le_mul_left ?_ h0
  rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0, abs_le]
  constructor <;> linarith

/-- A bound for a quadratic form on a sphere gives a bound on the whole space. -/
theorem apply_self_le_of_forall_norm_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : X →L[ℝ] X →L[ℝ] ℝ} {m r : ℝ} (hr : 0 < r) (h : ∀ v, ‖v‖ = r → Q v v ≤ m * r ^ 2) (v : X) :
    Q v v ≤ m * ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 := norm_pos_iff.2 hv
  have h1 := h ((r * ‖v‖⁻¹) • v) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel_right₀ hv0.ne'])
  simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (r * ‖v‖⁻¹) ^ 2)
  calc (r * ‖v‖⁻¹) ^ 2 * Q v v ≤ m * r ^ 2 := by linarith
    _ = _ := by field_simp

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
  set ε := 1 / (4 * C₂) with hε
  obtain ⟨t, hts, htf, hcov⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).finite_cover_balls
      (show 0 < ε by positivity)
  refine ⟨htf.toFinset, 2 * C₂, fun e he ↦ ?_, by positivity, fun Q κ hκ hs hQ hS ↦ ?_⟩
  · simpa using hts (htf.mem_toFinset.1 he)
  -- the form is almost at most `κ` on the unit sphere
  set K := κ + ‖Q‖ * (ε * 2) with hK
  have hQK : ∀ a, Q a a ≤ K * ‖a‖ ^ 2 := apply_self_le_of_forall_norm_eq one_pos fun a ha ↦ by
    obtain ⟨e, het, hae⟩ := mem_iUnion₂.1 (hcov (mem_sphere_zero_iff_norm.2 ha))
    have he1 : ‖e‖ = 1 := by simpa using hts het
    have h1 := (le_abs_self _).trans ((Q.le_opNorm₂ (a - e) (a + e)).trans_eq (mul_assoc _ _ _))
    have h2 : Q (a - e) (a + e) = Q a a - Q e e := by
      simp only [map_add, map_sub, _root_.sub_apply, hs e a]
      ring
    have h3 : ‖Q‖ * (‖a - e‖ * ‖a + e‖) ≤ ‖Q‖ * (ε * 2) := by
      gcongr
      · exact (mem_ball_iff_norm.1 hae).le
      · linarith [norm_add_le a e]
    linarith [hS e (htf.mem_toFinset.2 het)]
  -- an upper bound for the form gives a bound of its absolute value
  have hK0 : 0 ≤ K := by positivity
  have habs : ∀ a, |Q a a| ≤ C₂ * K * ‖a‖ ^ 2 := fun a ↦ by
    have h1 := neg_le_apply_self_of_le_pucciPlus hl hlL (A := 0) hK0 hQK (by simpa using hQ) a
    have h2 : 0 ≤ K * ‖a‖ ^ 2 := by positivity
    have h3 : 0 ≤ Lam * d / lam * (K * ‖a‖ ^ 2) := by positivity
    rw [add_zero, mul_div_right_comm, mul_assoc] at h1
    rw [hC₂, abs_le]
    constructor <;> linarith [hQK a]
  have hQn : ‖Q‖ ≤ C₂ * K := ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
    (abs_apply_le_of_abs_apply_self_le hs habs)
  have h1 : C₂ * K = C₂ * κ + ‖Q‖ / 2 := by
    rw [hK, hε]
    field_simp
    ring
  exact fun a ↦ (habs a).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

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

/-- A lower bound for a pure second derivative is a lower bound for second differences. -/
theorem le_secondDifference (h : IsHessianData lam Lam F u q T K z R) {e : E} {m : ℝ}
    (hm : ∀ x ∈ T ∩ ball z R, m ≤ q x e e) {x : E} (h1 : x + e ∈ ball z R)
    (h2 : x - e ∈ ball z R) : m ≤ secondDifference u e x :=
  le_secondDifference_of_ae_tendsto volume isOpen_ball (convex_ball z R) h.solution.sub.1
    (fun y k hy hy' ↦ (abs_le.1 (h.bound y k hy hy')).1) (h.ae_mem.mono fun y hy hyR ↦ by
      obtain ⟨L, hL⟩ := h.taylor y (hy hyR)
      exact ⟨q y e e, hm y ⟨hy hyR, hyR⟩, hL.tendsto_secondDifference e⟩) h1 h2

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
  -- the difference quotients along a sequence of increments
  obtain ⟨t, -, ht, htlim⟩ := exists_seq_strictAnti_tendsto' (half_pos hR)
  have hnorm : ∀ n, ‖t n • e‖ = t n := fun n ↦ by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (ht n).1.le]
  set v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n y ↦
    m - secondDifference u (t n • e) y / t n ^ 2 with hv
  have hvlim : ∀ y ∈ T, Tendsto (fun n ↦ v n y) atTop (𝓝 (m - q y e e)) := fun y hy ↦ by
    obtain ⟨L, hL⟩ := h.taylor y hy
    exact ((hL.tendsto_secondDifference e).comp (tendsto_nhdsWithin_iff.2
      ⟨htlim, .of_forall fun n ↦ (ht n).1.ne'⟩)).const_sub m
  have hin : ∀ k, ‖k‖ < R / 2 → ∀ y ∈ ball z (R / 2), y + k ∈ ball z R := fun k hk y hy ↦ by
    rw [mem_ball_iff_norm] at hy ⊢
    rw [add_sub_right_comm]
    linarith [norm_add_le (y - z) k]
  have hv0 : ∀ n, ∀ y ∈ ball z (R / 2), 0 ≤ v n y := fun n y hy ↦ by
    have hn : ‖t n • e‖ < R / 2 := (hnorm n).trans_lt (ht n).2
    have h1 := h.secondDifference_le (e := t n • e) (m := m * t n ^ 2) (fun x hx ↦ by
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right (hm x hx) (sq_nonneg (t n))]) (hin _ hn y hy)
      (by simpa only [sub_eq_add_neg] using hin _ ((norm_neg _).trans_lt hn) y hy)
    exact sub_nonneg.2 ((div_le_iff₀ (pow_pos (ht n).1 2)).2 h1)
  have hvsup : ∀ n, IsPucciSuper lam Lam (fun _ ↦ 0) (ball z (R / 2)) (v n) := fun n ↦ by
    have h1 := (h.solution.isPucciSub_secondDifference h.elliptic h.concave hl hlL (h := t n • e)
      (r := R / 2) (by linarith [hnorm n, (ht n).2])).affine hl hlL
      (inv_nonneg.2 (sq_nonneg (t n))) (-m)
    rw [isPucciSuper_neg_iff]
    convert h1 using 2 with y y
    · simp
    · simp only [hv]
      ring
  have hsub : ball z (R / 8) ⊆ ball z (R / 2) := ball_subset_ball (by linarith)
  have hmeas : ∀ n, AEMeasurable (fun y ↦ ENNReal.ofReal (v n y ^ p))
      (volume.restrict (ball z (R / 8))) := fun n ↦
    ((((hvsup n).1.mono hsub).aemeasurable measurableSet_ball).pow_const p).ennreal_ofReal
  have hlim : ∀ᵐ y ∂volume.restrict (ball z (R / 8)), Tendsto
      (fun n ↦ ENNReal.ofReal (v n y ^ p)) atTop (𝓝 (ENNReal.ofReal ((m - q y e e) ^ p))) := by
    filter_upwards [ae_restrict_of_ae h.ae_mem, ae_restrict_mem measurableSet_ball] with y hy hy'
    exact ENNReal.tendsto_ofReal
      ((hvlim y (hy (ball_subset_ball (by linarith) hy'))).rpow_const (Or.inr hp.le))
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hmeas hlim, fun x hx ↦ ?_⟩
  -- the inequality for the difference quotients
  have hn : ∀ n, ⨍⁻ y in ball z (R / 8), ENNReal.ofReal (v n y ^ p) ∂volume ≤
      ENNReal.ofReal ((C * v n x) ^ p) := fun n ↦ by
    have h1 := hwh (v n) _ z (R / 2) (by positivity) (hvsup n) continuousOn_const (hv0 n) x
      (by rw [show R / 2 / 4 = R / 8 by ring]; exact hx.2)
    rwa [show R / 2 / 4 = R / 8 by ring, eLpNorm_fun_zero, mul_zero, add_zero,
      ← ENNReal.ofReal_mul hC.le, one_div, ENNReal.rpow_inv_le_iff hp,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le (hv0 n x (hsub hx.2))) hp.le] at h1
  -- Fatou's lemma
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ lintegral_le_of_tendsto
    (fun n ↦ (hmeas n).smul_measure _) (Measure.ae_smul_measure hlim _) ?_
  exact ((ENNReal.tendsto_ofReal (((hvlim x hx.1).const_mul C).rpow_const
    (Or.inr hp.le))).eventually_le_const hb).mono fun n h1 ↦ (hn n).trans h1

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
  have h1 : ∀ y ∈ T ∩ ball z R, -(K * ‖e‖ ^ 2) ≤ q y e e ∧ q y e e ≤ K * ‖e‖ ^ 2 := fun y hy ↦
    abs_le.1 (h.abs_apply_self_le hy.1 hy.2 e)
  exact ⟨csInf_le ⟨_, forall_mem_image.2 fun y hy ↦ (h1 y hy).1⟩ ⟨x, hx, rfl⟩,
    le_csSup ⟨_, forall_mem_image.2 fun y hy ↦ (h1 y hy).2⟩ ⟨x, hx, rfl⟩⟩

/-- The set of the pure second derivatives in a ball is not empty. -/
private theorem nonempty_image (h : IsHessianData lam Lam F u q T K z R) (hR : 0 < R) (e : E) :
    ((fun x ↦ q x e e) '' (T ∩ ball z R)).Nonempty := by
  obtain ⟨x, hx, hx'⟩ := h.exists_mem isOpen_ball (nonempty_ball.2 hR) subset_rfl
  exact ⟨_, x, ⟨hx, hx'⟩, rfl⟩

/-- A bound for the differences of the pure second derivatives is a bound for the oscillation. -/
theorem hessianSup_sub_hessianInf_le (h : IsHessianData lam Lam F u q T K z R) (hR : 0 < R) {e : E}
    {B : ℝ} (hB : ∀ x ∈ T ∩ ball z R, ∀ y ∈ T ∩ ball z R, q x e e - q y e e ≤ B) :
    hessianSup q T z e R - hessianInf q T z e R ≤ B := by
  have hne := h.nonempty_image hR e
  rw [sub_le_iff_le_add]
  refine csSup_le hne (forall_mem_image.2 fun x hx ↦ ?_)
  rw [← sub_le_iff_le_add']
  exact le_csInf hne (forall_mem_image.2 fun y hy ↦ by linarith [hB x hx y hy])

/-- The supremum and the infimum over a smaller ball. -/
theorem hessian_mono (h : IsHessianData lam Lam F u q T K z R) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (e : E) : hessianSup q T z e r ≤ hessianSup q T z e R ∧
      hessianInf q T z e R ≤ hessianInf q T z e r := by
  have hsub : ball z r ⊆ ball z R := ball_subset_ball hrR
  have hne := (h.mono hsub).nonempty_image hr e
  exact ⟨csSup_le hne (forall_mem_image.2 fun x hx ↦ (h.mem_Icc ⟨hx.1, hsub hx.2⟩ e).2),
    le_csInf hne (forall_mem_image.2 fun x hx ↦ (h.mem_Icc ⟨hx.1, hsub hx.2⟩ e).1)⟩

end IsHessianData

/-- **A point at which all pure second derivatives are close to their suprema.** For a finite set of
unit vectors `e` there is a point of `B_R(z)` at which the distance of every `q e e` to its supremum
is controlled by the decrease of the suprema from `B_R(z)` to `B_{R/8}(z)`. -/
private theorem IsHessianData.exists_forall_hessianSup_sub_le (hd : 0 < d) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {S : Finset E} (hS : ∀ e ∈ S, ‖e‖ = 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (u : E → ℝ) (q : E → E →L[ℝ] E →L[ℝ] ℝ)
      (T : Set E) (K : ℝ) (z : E) (R : ℝ), 0 < R → IsHessianData lam Lam F u q T K z R →
      ∃ y ∈ T ∩ ball z R, ∀ e ∈ S, hessianSup q T z e R - q y e e ≤
        A * ∑ e ∈ S, (hessianSup q T z e R - hessianSup q T z e (R / 8)) := by
  obtain ⟨p, C, hp, hC, hwh⟩ := IsHessianData.exists_setLAverage_le d hd hl hlL
  set N : ℝ := (S.card : ℝ) + 1
  have hN0 : 0 < N := by positivity
  refine ⟨N ^ p⁻¹ * C, by positivity, fun F u q T K z R hR h ↦ ?_⟩
  have hR8 : 0 < R / 8 := by positivity
  have hsub : ball z (R / 8) ⊆ ball z R := ball_subset_ball (by linarith)
  have hD0 : ∀ e ∈ S, 0 ≤ hessianSup q T z e R - hessianSup q T z e (R / 8) := fun e _ ↦
    sub_nonneg.2 (h.hessian_mono hR8 (by linarith) e).1
  set D := ∑ e ∈ S, (hessianSup q T z e R - hessianSup q T z e (R / 8))
  have hD : 0 ≤ D := Finset.sum_nonneg hD0
  have hwh := fun e (he : e ∈ S) ↦
    hwh F u q T K z R hR h e _ (hS e he) fun x hx ↦ (h.mem_Icc hx e).2
  -- the weak Harnack inequality, with the infimum on the right
  have havg : ∀ e ∈ S, ⨍⁻ y in ball z (R / 8),
      ENNReal.ofReal ((hessianSup q T z e R - q y e e) ^ p) ∂volume ≤
        ENNReal.ofReal ((C * D) ^ p) := fun e he ↦ by
    have h1 : IsClosed {s : ℝ | ⨍⁻ y in ball z (R / 8),
        ENNReal.ofReal ((hessianSup q T z e R - q y e e) ^ p) ∂volume ≤
          ENNReal.ofReal ((C * (hessianSup q T z e R - s)) ^ p)} :=
      isClosed_le continuous_const (ENNReal.continuous_ofReal.comp
        (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp.le))
    have h2 := h.mono hsub
    have h3 : hessianSup q T z e (R / 8) ∈ closure ((fun x ↦ q x e e) '' (T ∩ ball z (R / 8))) :=
      csSup_mem_closure (h2.nonempty_image hR8 e)
        ⟨_, forall_mem_image.2 fun x hx ↦ (h2.mem_Icc hx e).2⟩
    refine (h1.closure_subset_iff.2 (forall_mem_image.2 (hwh e he).2) h3).trans
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg hC.le (hD0 e he)) ?_ hp.le))
    gcongr
    exact Finset.single_le_sum hD0 he
  have hnull : volume.restrict (ball z (R / 8)) {y | ¬y ∈ T ∩ ball z R} = 0 := by
    rw [← ae_iff]
    filter_upwards [ae_restrict_of_ae h.ae_mem, ae_restrict_mem measurableSet_ball] with y hy hy'
    exact ⟨hy (hsub hy'), hsub hy'⟩
  have hμ : volume.restrict (ball z (R / 8)) ≠ 0 :=
    (Measure.restrict_eq_zero.not.2 (measure_ball_pos volume z hR8).ne')
  have : IsFiniteMeasure (volume.restrict (ball z (R / 8))) := ⟨by simpa using measure_ball_lt_top⟩
  obtain ⟨y, hy, hle⟩ := exists_notMem_null_le_laverage hμ
    (Finset.aemeasurable_fun_sum S fun e he ↦ (hwh e he).1) hnull
  have hyT : y ∈ T ∩ ball z R := not_not.1 hy
  refine ⟨y, hyT, fun e he ↦ ?_⟩
  have h1 : ENNReal.ofReal ((hessianSup q T z e R - q y e e) ^ p) ≤
      ENNReal.ofReal ((N ^ p⁻¹ * C * D) ^ p) := by
    refine ((Finset.single_le_sum (fun _ _ ↦ bot_le) he).trans hle).trans ?_
    calc _ = ∑ e ∈ S, ⨍⁻ y in ball z (R / 8),
          ENNReal.ofReal ((hessianSup q T z e R - q y e e) ^ p) ∂volume :=
          lintegral_finsetSum' S fun e he ↦ (hwh e he).1.smul_measure _
      _ ≤ S.card * ENNReal.ofReal ((C * D) ^ p) := by
          simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S _ _ havg
      _ ≤ _ := by
          rw [mul_assoc, Real.mul_rpow (x := N ^ p⁻¹) (by positivity) (by positivity),
            Real.rpow_inv_rpow hN0.le hp.ne', ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact le_add_of_nonneg_right zero_le_one
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact (Real.rpow_le_rpow_iff (sub_nonneg.2 (h.mem_Icc hyT e).2) (by positivity) hp).1 h1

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
  obtain ⟨A, hA, hpoint⟩ := IsHessianData.exists_forall_hessianSup_sub_le hd hl hlL hS
  refine ⟨S, 2 * (C₁ * A), hS, by positivity, fun F u q T K z R hR h ↦ ?_⟩
  obtain ⟨y₀, hy₀, hle⟩ := hpoint F u q T K z R hR h
  have hD : 0 ≤ ∑ e ∈ S, (hessianSup q T z e R - hessianSup q T z e (R / 8)) :=
    Finset.sum_nonneg fun e _ ↦ sub_nonneg.2 (h.hessian_mono (by positivity) (by linarith) e).1
  -- ellipticity
  have hone : ∀ x ∈ T ∩ ball z R, ∀ a, |(q x - q y₀) a a| ≤
      C₁ * (A * ∑ e ∈ S, (hessianSup q T z e R - hessianSup q T z e (R / 8))) * ‖a‖ ^ 2 := by
    refine fun x hx ↦ hdir _ _ (by positivity) (fun a b ↦ ?_) ?_ fun e he ↦ ?_
    · simp only [_root_.sub_apply, h.symm x hx.1 a b, h.symm y₀ hy₀.1 a b]
    · have h1 := h.elliptic.sub_le_pucciPlus (isSymm_symmMatrix (q x)) (isSymm_symmMatrix (q y₀))
      rwa [h.eq_zero x hx.1, h.eq_zero y₀ hy₀.1, sub_zero, ← symmMatrix_sub] at h1
    · simp only [_root_.sub_apply]
      linarith [hle e he, (h.mem_Icc hx e).2]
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
  have hWnn : ∀ r, 0 < r → r ≤ R → 0 ≤ W r := fun r hr hrR ↦ Finset.sum_nonneg fun e _ ↦ by
    obtain ⟨_, x, hx, -⟩ := (hdata hrR).nonempty_image hr e
    have h1 := (hdata hrR).mem_Icc hx e
    exact sub_nonneg.2 (h1.1.trans h1.2)
  -- the decrease of the suprema is at most the decrease of the oscillation
  have hdecr : ∀ r s, 0 < r → r ≤ s → s ≤ R →
      0 ≤ ∑ e ∈ S, (hessianSup q T z e s - hessianSup q T z e r) ∧
        ∑ e ∈ S, (hessianSup q T z e s - hessianSup q T z e r) ≤ W s - W r := fun r s hr hrs hs ↦ by
    have h1 := (hdata hs).hessian_mono hr hrs
    rw [hW, ← Finset.sum_sub_distrib]
    exact ⟨Finset.sum_nonneg fun e _ ↦ sub_nonneg.2 (h1 e).1,
      Finset.sum_le_sum fun e _ ↦ by linarith [(h1 e).2]⟩
  have hWstep : ∀ r, 0 < r → r ≤ R → W (1 / 8 * r) ≤ (1 - 1 / A') * W r := fun r hr hrR ↦ by
    rw [one_div_mul_eq_div]
    obtain ⟨h1, h2⟩ := hdecr (r / 8) r (by positivity) (by linarith) hrR
    have h3 : W r ≤ S.card * (A * (W r - W (r / 8))) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun e he ↦
        (hdata hrR).hessianSup_sub_hessianInf_le hr fun x hx y hy ↦ ?_
      have h3 := (le_abs_self _).trans (hstep F u q T K z r hr (hdata hrR) x hx y hy e)
      rw [hS e he, one_pow, mul_one, _root_.sub_apply, _root_.sub_apply] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left h2 hA.le)
    have h4 : W r / A' ≤ W r - W (r / 8) := by
      rw [div_le_iff₀ hA'0, hA']
      linarith
    linarith [one_div_mul_eq_div A' (W r)]
  have hWR : W R ≤ S.card * (2 * K) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun e he ↦
      h.hessianSup_sub_hessianInf_le hR fun x hx y hy ↦ ?_
    have h4 := abs_le.1 (h.abs_apply_self_le hx.1 hx.2 e)
    have h5 := abs_le.1 (h.abs_apply_self_le hy.1 hy.2 e)
    rw [hS e he, one_pow, mul_one] at h4 h5
    linarith [h4.2, h5.1]
  intro x hx y hy a
  have h1 := hdecay W R hR hWnn (fun r s hr hrs hs ↦ sub_nonneg.1
    ((hdecr r s hr hrs hs).1.trans (hdecr r s hr hrs hs).2)) hWstep r hr hrR
  have h2 := (hdecr (r / 8) r (by positivity) (by linarith) hrR).2.trans
    (sub_le_self _ (hWnn _ (by positivity) (by linarith)))
  refine (hstep F u q T K z r hr (hdata hrR) x hx y hy a).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc _ ≤ A * (C * (r / R) ^ α * ((S.card * 2 + 1) * K)) := by
        gcongr
        refine h2.trans (h1.trans ?_)
        gcongr
        linarith
    _ = _ := by ring

end EllipticRegularity
