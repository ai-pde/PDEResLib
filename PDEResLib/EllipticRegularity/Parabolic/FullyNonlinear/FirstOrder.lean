import PDEResLib.EllipticRegularity.Parabolic.FullyNonlinear.Increments
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.ParabolicSpace

/-!
# First derivatives of solutions of fully nonlinear parabolic equations

Let `u` be a viscosity solution of `F(D²u) − ∂ₜu = f` in the unit cylinder, where `F` is uniformly
elliptic and `f` is Lipschitz. Then `Du` and `∂ₜu` exist in `(−1/2, 0) × B_{1/2}` and are Hölder
continuous for the parabolic distance, with bounds up to the final time. No regularity of `F` and
no a priori regularity of `u` is assumed.

## Main results

* `exists_holderBound_firstDerivatives`: the bounds for `Du` and `∂ₜu`.

## References

* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: II*, Communications on
  Pure and Applied Mathematics 45 (1992), 141–178.
-/

open Metric Filter Topology PDEResLib Set
open scoped NNReal

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {lam Lam : ℝ}

/-- If the increments of two functions at two points differ by at most `B ‖h‖` for small `h`, then
the differentials at these points differ by at most `B`. -/
theorem norm_fderiv_sub_le_of_increments {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {v v' : G → H} {p p' : G →L[ℝ] H} {y y' : G} {B : ℝ}
    (hv : HasFDerivAt v p y) (hv' : HasFDerivAt v' p' y') (hB : 0 ≤ B)
    (h : ∀ᶠ h in 𝓝 (0 : G), ‖v (y + h) - v y - (v' (y' + h) - v' y')‖ ≤ B * ‖h‖) :
    ‖p - p'‖ ≤ B := by
  have h1 : HasFDerivAt (fun h ↦ v (y + h) - v' (y' + h)) (p - p') 0 := by
    refine HasFDerivAt.fun_sub ?_ ?_
    · exact (hasFDerivAt_comp_add_left y).2 (by rwa [add_zero])
    · exact (hasFDerivAt_comp_add_left y').2 (by rwa [add_zero])
  refine h1.le_of_lip' hB ?_
  filter_upwards [h] with a ha
  rw [add_zero, add_zero, sub_zero]
  convert ha using 2
  abel

/-- A bound for small distances and a bound for the function give a Hölder bound. -/
theorem parabolicHolderBound_of_local {H : Type*} [NormedAddCommGroup H] {g : ℝ × (𝔼 d) → H}
    {S : Set (ℝ × 𝔼 d)} {α B K ρ : ℝ} (hα : 0 ≤ α) (hB : 0 ≤ B) (hK : 0 ≤ K) (hρ : 0 < ρ)
    (h0 : ∀ z ∈ S, ‖g z‖ ≤ B)
    (h : ∀ z ∈ S, ∀ w ∈ S, parabolicDist z w < ρ → ‖g z - g w‖ ≤ K * parabolicDist z w ^ α) :
    ParabolicHolderBound α (B + K + 2 * B * (ρ ^ α)⁻¹) g S := by
  have h1 : 0 ≤ 2 * B * (ρ ^ α)⁻¹ := by positivity
  refine ⟨by positivity, fun z hz ↦ (h0 z hz).trans (by linarith), fun z hz w hw ↦ ?_⟩
  have h2 : 0 ≤ parabolicDist z w ^ α := Real.rpow_nonneg (parabolicDist_nonneg z w) α
  refine (le_add_mul_rpow_of_lt_imp_le hα hρ (parabolicDist_nonneg z w) hK (B := 2 * B)
    (by positivity) (by linarith [norm_sub_le (g z) (g w), h0 z hz, h0 w hw]) (h z hz w hw)).trans
    (mul_le_mul_of_nonneg_right (by linarith) h2)

/-- The case `ρ = 1/32`, `α ≤ 1`, with a constant that does not depend on `α`. -/
private theorem parabolicHolderBound_of_near {H : Type*} [NormedAddCommGroup H]
    {g : ℝ × (𝔼 d) → H} {S : Set (ℝ × 𝔼 d)} {α L C N : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (h0 : ∀ z ∈ S, ‖g z‖ ≤ L * N)
    (h : ∀ z ∈ S, ∀ w ∈ S, parabolicDist z w < 1 / 32 →
      ‖g z - g w‖ ≤ C * N * parabolicDist z w ^ α) :
    ParabolicHolderBound α ((L + C + 2 * L * 32) * N) g S := by
  refine (parabolicHolderBound_of_local hα (by positivity) (by positivity) (by norm_num) h0
    h).mono subset_rfl ?_
  have h4 : (((1 / 32 : ℝ)) ^ α)⁻¹ ≤ 32 := by
    rw [← Real.inv_rpow (by norm_num), one_div, inv_inv]
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 32) hα1
  calc L * N + C * N + 2 * (L * N) * ((1 / 32 : ℝ) ^ α)⁻¹
      ≤ L * N + C * N + 2 * (L * N) * 32 := by gcongr
    _ = _ := by ring

/-- A Lipschitz bound for increments smaller than `g` and a bound for the values give a Lipschitz
bound for all increments. -/
private theorem abs_sub_le_of_near {C g N D a b : ℝ} (hC : 0 ≤ C) (hg : 0 < g) (hD : 0 ≤ D)
    (ha : |a| ≤ N) (hb : |b| ≤ N) (h : D < g → |a - b| ≤ C * N * D) :
    |a - b| ≤ (C + 2 / g) * N * D := by
  have hN : 0 ≤ N := (abs_nonneg a).trans ha
  have h1 := le_add_mul_rpow_of_lt_imp_le (a := |a - b|) (K := C * N) (B := 2 * N) zero_le_one hg hD
    (by positivity) (by positivity) (by linarith [abs_sub a b]) (by simpa using h)
  rw [Real.rpow_one, Real.rpow_one] at h1
  exact h1.trans_eq (by ring)

/-- A bounded function with a Lipschitz bound for small increments and a bound for the mixed
differences is differentiable, and its differential is bounded by the Lipschitz constant. -/
private theorem exists_hasFDerivAt_of_near {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {v : G → ℝ} {U : Set G} {α C N g ρ : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hg : 0 < g) (hρ : 0 < ρ)
    (hU : IsOpen U) (h0 : ∀ x ∈ U, |v x| ≤ N)
    (h1 : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ < g → |v x - v y| ≤ C * N * ‖x - y‖)
    (h2 : ∀ y ∈ U, ∀ h k, ‖h‖ < ρ → ‖k‖ < ρ →
      |v (y + h + k) - v (y + h) - v (y + k) + v y| ≤ C * N * ‖h‖ * ‖k‖ ^ α) {x : G} (hx : x ∈ U) :
    ∃ p : G →L[ℝ] ℝ, HasFDerivAt v p x ∧ ‖p‖ ≤ (C + 2 / g) * N := by
  have hN : 0 ≤ N := (abs_nonneg _).trans (h0 x hx)
  have hL : LipschitzOnWith ((C + 2 / g) * N).toNNReal v U :=
    LipschitzOnWith.of_dist_le' fun a ha b hb ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact abs_sub_le_of_near hC hg (norm_nonneg _) (h0 a ha) (h0 b hb) (h1 a ha b hb)
  obtain ⟨p, hp, -⟩ := exists_hasFDerivAt_of_mixed_difference hα hρ (by positivity) hU hL h2
  exact ⟨p x, (hp x hx).1, (hp x hx).2.trans_eq (Real.coe_toNNReal _ (by positivity))⟩

/-- The cylinder in which the derivatives are estimated lies in the past box of radius `5/8`. -/
private theorem Ioo_prod_ball_subset_pastBox :
    Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2) ⊆ pastBox d (5 / 8) :=
  Set.prod_mono (fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩) (ball_subset_ball (by norm_num))

/-- On the past box of radius `5/8` the solution is bounded by `M + N`. -/
private theorem IsParabolicLipschitzData.abs_le_add {F : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {f u : ℝ × (𝔼 d) → ℝ} {M N : ℝ} (hdata : IsParabolicLipschitzData lam Lam F f u M N)
    {z : ℝ × 𝔼 d} (hz : z ∈ pastBox d (5 / 8)) : |u z| ≤ M + N :=
  (hdata.bound z (pastBox_one.le (pastBox_subset (by norm_num) hz))).trans
    (le_add_of_nonneg_right hdata.nonneg)

/-- **The first derivatives in space.** -/
theorem exists_holderBound_spaceFDeriv (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α, 0 < α → α ≤ α₀ → ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (f u : ℝ × (𝔼 d) → ℝ) (M N : ℝ), IsParabolicLipschitzData lam Lam F f u M N →
      (∀ z ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2),
        DifferentiableAt ℝ (fun y ↦ u (z.1, y)) z.2) ∧
      ParabolicHolderBound α (C * (M + N)) (spaceFDeriv u)
        (Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2)) := by
  obtain ⟨α₀, C, g, hα₀, hC, hg, hg32, hinc⟩ := exists_increment_bounds (d := d) hd hl hlL
    isBackwardShift_space
  set L : ℝ := C + 2 / g with hL
  refine ⟨min α₀ 1, L + C + 2 * L * 32, by positivity, by positivity,
    fun α hα hαα F f u M N hdata ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hinc α hα (hαα.trans (min_le_left _ _)) F f u M N hdata
  have hMN : 0 ≤ M + N := (abs_nonneg _).trans
    (hdata.abs_le_add (z := 0) ⟨by norm_num, mem_ball_self (by norm_num)⟩)
  have hadd (z : ℝ × 𝔼 d) (h : 𝔼 d) : z + ((0, h) : ℝ × 𝔼 d) = (z.1, z.2 + h) := by
    ext1 <;> simp
  simp only [hadd] at h1 h2
  -- the derivatives of the time slices
  have hder : ∀ z ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2), ∃ p : (𝔼 d) →L[ℝ] ℝ,
      HasFDerivAt (fun y ↦ u (z.1, y)) p z.2 ∧ ‖p‖ ≤ L * (M + N) := by
    intro z hz
    have hz5 (y : 𝔼 d) (hy : ‖y‖ < 5 / 8) : (z.1, y) ∈ pastBox d (5 / 8) :=
      ⟨(Ioo_prod_ball_subset_pastBox hz).1, mem_ball_zero_iff.2 hy⟩
    refine exists_hasFDerivAt_of_near (v := fun y ↦ u (z.1, y)) hα hC.le hg hg isOpen_ball
      (fun x hx ↦ hdata.abs_le_add (hz5 x ?_)) (fun x hx y hy hxy ↦ ?_)
      (fun y hy h k hh hk ↦ ?_) hz.2
    · linarith [mem_ball_zero_iff.1 hx]
    · simpa only [add_sub_cancel] using h1 (z.1, y) (pastBox_subset (by norm_num)
        (hz5 y (by linarith [mem_ball_zero_iff.1 hy]))) (x - y) hxy
    · have hy' := mem_ball_zero_iff.1 hy
      have h4 : parabolicDist (z.1, y + k) (z.1, y) = ‖k‖ := by simp [parabolicDist]
      have h3 := h2 (z.1, y + k) (hz5 _ (by linarith [norm_add_le y k])) (z.1, y)
        (hz5 _ (by linarith)) (by linarith) h hh
      rw [h4] at h3
      rw [add_right_comm y h k]
      convert h3 using 2
      ring
  refine ⟨fun z hz ↦ (hder z hz).choose_spec.1.differentiableAt,
    parabolicHolderBound_of_near hα.le (hαα.trans (min_le_right _ _)) (by positivity) hC.le hMN
      (fun z hz ↦ ?_) fun z hz w hw hzw ↦ ?_⟩
  · obtain ⟨p, hp, hpL⟩ := hder z hz
    rwa [spaceFDeriv, hp.fderiv]
  · obtain ⟨p, hp, -⟩ := hder z hz
    obtain ⟨p', hp', -⟩ := hder w hw
    rw [spaceFDeriv, spaceFDeriv, hp.fderiv, hp'.fderiv]
    have hD : 0 ≤ parabolicDist z w := parabolicDist_nonneg z w
    refine norm_fderiv_sub_le_of_increments hp hp' (by positivity) ?_
    filter_upwards [ball_mem_nhds (0 : 𝔼 d) hg] with h hh
    exact (h2 z (Ioo_prod_ball_subset_pastBox hz) w (Ioo_prod_ball_subset_pastBox hw) hzw h
      (mem_ball_zero_iff.1 hh)).trans_eq (mul_right_comm _ _ _)

/-- From increments towards the past to increments of both signs: for `h ≥ 0` the increment from
`t` to `t + h` is the increment towards the past at the time `t + h`, up to the sign. -/
private theorem abs_timeIncrement_sub_le {u : ℝ × (𝔼 d) → ℝ} {g K α : ℝ}
    (h2 : ∀ z ∈ pastBox d (5 / 8), ∀ w ∈ pastBox d (5 / 8), parabolicDist z w < 1 / 32 →
      ∀ h : ℝ, ‖h‖ < g → |u (z.1 - |h|, z.2) - u z - (u (w.1 - |h|, w.2) - u w)| ≤
        K * ‖h‖ * parabolicDist z w ^ α) {z w : ℝ × 𝔼 d} {h : ℝ} (hz : z ∈ pastBox d (5 / 8))
    (hw : w ∈ pastBox d (5 / 8)) (hzh : z.1 + h ≤ 0) (hwh : w.1 + h ≤ 0)
    (hzw : parabolicDist z w < 1 / 32) (hh : ‖h‖ < g) :
    |u (z.1 + h, z.2) - u z - (u (w.1 + h, w.2) - u w)| ≤ K * ‖h‖ * parabolicDist z w ^ α := by
  rcases le_total h 0 with h0 | h0
  · simpa only [abs_of_nonpos h0, sub_neg_eq_add] using h2 z hz w hw hzw h hh
  · have h4 : parabolicDist (z.1 + h, z.2) (w.1 + h, w.2) = parabolicDist z w := by
      simp [parabolicDist]
    have h3 := h2 (z.1 + h, z.2) ⟨⟨by linarith [hz.1.1], hzh⟩, hz.2⟩ (w.1 + h, w.2)
      ⟨⟨by linarith [hw.1.1], hwh⟩, hw.2⟩ (by rwa [h4]) h hh
    simp only [abs_of_nonneg h0, add_sub_cancel_right, h4] at h3
    rw [← abs_neg]
    convert h3 using 2
    ring

/-- The bounds for the increments in time give the derivative in time before the final time. -/
private theorem exists_hasFDerivAt_time {u : ℝ × (𝔼 d) → ℝ} {g C N α : ℝ} (hα : 0 < α)
    (hC : 0 ≤ C) (hg : 0 < g) (h0 : ∀ z ∈ pastBox d (5 / 8), |u z| ≤ N)
    (h1 : ∀ z ∈ pastBox d (5 / 8), ∀ h : ℝ, ‖h‖ < g → |u (z.1 - |h|, z.2) - u z| ≤ C * N * ‖h‖)
    (h2 : ∀ z ∈ pastBox d (5 / 8), ∀ w ∈ pastBox d (5 / 8), z.2 = w.2 → ∀ h : ℝ, z.1 + h ≤ 0 →
      w.1 + h ≤ 0 → parabolicDist z w < 1 / 32 → ‖h‖ < g →
      |u (z.1 + h, z.2) - u z - (u (w.1 + h, w.2) - u w)| ≤ C * N * ‖h‖ * parabolicDist z w ^ α)
    {z : ℝ × 𝔼 d} (hz : z ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2)) :
    ∃ p : ℝ →L[ℝ] ℝ, HasFDerivAt (fun t ↦ u (t, z.2)) p z.1 ∧ ‖p‖ ≤ (C + 2 / g) * N := by
  obtain ⟨t₀, ht₀, ht₀0⟩ := exists_between hz.1.2
  have hz5 (t : ℝ) (ht : -(5 / 8) < t) (ht0 : t ≤ 0) : (t, z.2) ∈ pastBox d (5 / 8) :=
    ⟨⟨ht, ht0⟩, (Ioo_prod_ball_subset_pastBox hz).2⟩
  obtain ⟨ρ, hρ0, hρg, hρt, hρ1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ g ∧ ρ ≤ -t₀ / 2 ∧ ρ ≤ 1 / 2048 :=
    ⟨min g (min (-t₀ / 2) (1 / 2048)), lt_min hg (lt_min (by linarith) (by norm_num)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine exists_hasFDerivAt_of_near (v := fun t ↦ u (t, z.2)) (half_pos hα) hC hg hρ0
    (isOpen_Ioo (a := -(1 / 2)) (b := t₀)) (fun t ht ↦ h0 _ (hz5 t ?_ ?_)) (fun s hs t ht hst ↦ ?_)
    (fun t ht h k hh hk ↦ ?_) ⟨hz.1.1, ht₀⟩
  · linarith [ht.1]
  · linarith [ht.2]
  · wlog hle : s ≤ t generalizing s t
    · rw [abs_sub_comm, norm_sub_rev]
      exact this t ht s hs (by rwa [norm_sub_rev]) (le_of_not_ge hle)
    have h4 := h1 (t, z.2) (hz5 t (by linarith [ht.1]) (by linarith [ht.2])) (s - t) hst
    rwa [abs_of_nonpos (by linarith : s - t ≤ 0), neg_sub, sub_sub_cancel] at h4
  · have hh' := abs_lt.1 hh
    have hk' := abs_lt.1 hk
    obtain ⟨ht1, ht2⟩ := ht
    have h4 : parabolicDist (t + k, z.2) (t, z.2) = √|k| := by
      simp [parabolicDist, Real.sqrt_nonneg]
    have h5 : √|k| < 1 / 32 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.norm_eq_abs k]
    have h3 := h2 (t + k, z.2) (hz5 _ (by linarith) (by linarith)) (t, z.2)
      (hz5 _ (by linarith) (by linarith)) rfl h (by linarith) (by linarith) (by rwa [h4])
      (by linarith)
    rw [h4, Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg k),
      show 1 / 2 * α = α / 2 by ring] at h3
    rw [add_right_comm t h k]
    convert h3 using 2
    ring

/-- **The derivative in time.** -/
theorem exists_holderBound_timeDeriv (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α, 0 < α → α ≤ α₀ → ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (f u : ℝ × (𝔼 d) → ℝ) (M N : ℝ), IsParabolicLipschitzData lam Lam F f u M N →
      (∀ z ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2),
        DifferentiableAt ℝ (fun t ↦ u (t, z.2)) z.1) ∧
      ParabolicHolderBound α (C * (M + N)) (timeDeriv u)
        (Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2)) := by
  obtain ⟨α₀, C, g, hα₀, hC, hg, hg32, hinc⟩ := exists_increment_bounds (d := d) hd hl hlL
    isBackwardShift_time
  set L : ℝ := C + 2 / g with hL
  refine ⟨min α₀ 1, L + C + 2 * L * 32, by positivity, by positivity,
    fun α hα hαα F f u M N hdata ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hinc α hα (hαα.trans (min_le_left _ _)) F f u M N hdata
  have hMN : 0 ≤ M + N := (abs_nonneg _).trans
    (hdata.abs_le_add (z := 0) ⟨by norm_num, mem_ball_self (by norm_num)⟩)
  have hadd (z : ℝ × 𝔼 d) (h : ℝ) : z + ((-|h|, 0) : ℝ × 𝔼 d) = (z.1 - |h|, z.2) := by
    ext1 <;> simp [sub_eq_add_neg]
  simp only [hadd] at h1 h2
  have hder (z : ℝ × 𝔼 d) (hz : z ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2)) :=
    exists_hasFDerivAt_time hα hC.le hg (fun z hz ↦ hdata.abs_le_add hz)
      (fun z hz ↦ h1 z (pastBox_subset (by norm_num) hz))
      (fun z hz w hw _ h hzh hwh hzw hh ↦ abs_timeIncrement_sub_le h2 hz hw hzh hwh hzw hh) hz
  refine ⟨fun z hz ↦ (hder z hz).choose_spec.1.differentiableAt,
    parabolicHolderBound_of_near hα.le (hαα.trans (min_le_right _ _)) (by positivity) hC.le hMN
      (fun z hz ↦ ?_) fun z hz w hw hzw ↦ ?_⟩
  · obtain ⟨p, hp, hpL⟩ := hder z hz
    rw [timeDeriv, hp.hasDerivAt.deriv]
    exact (p.le_opNorm 1).trans (by rwa [norm_one, mul_one])
  · obtain ⟨p, hp, -⟩ := hder z hz
    obtain ⟨p', hp', -⟩ := hder w hw
    have hD : 0 ≤ parabolicDist z w := parabolicDist_nonneg z w
    rw [timeDeriv, timeDeriv, hp.hasDerivAt.deriv, hp'.hasDerivAt.deriv]
    refine ((p - p').le_opNorm 1).trans ?_
    rw [norm_one, mul_one]
    refine norm_fderiv_sub_le_of_increments hp hp' (by positivity) ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) hg, eventually_lt_nhds (neg_pos.2 hz.1.2),
      eventually_lt_nhds (neg_pos.2 hw.1.2)] with h hh hzh hwh
    exact (abs_timeIncrement_sub_le h2 (Ioo_prod_ball_subset_pastBox hz)
      (Ioo_prod_ball_subset_pastBox hw) (by linarith) (by linarith) hzw
      (mem_ball_zero_iff.1 hh)).trans_eq (mul_right_comm _ _ _)

/-- **The interior `C^{1,α}` estimate for fully nonlinear parabolic equations.** Let `u` be a
viscosity solution of `F(D²u) − ∂ₜu = f` in the unit cylinder with `|u| ≤ M`, where `F` is uniformly
elliptic and `f` is Lipschitz with the constant `N`. Then `Du` and `∂ₜu` exist in
`(−1/2, 0) × B_{1/2}`, and their bounds and Hölder constants for the parabolic distance are at most
`C (M + N)`. The constants `α` and `C` depend only on `d`, `λ`, `Λ`. -/
theorem exists_holderBound_firstDerivatives (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (f u : ℝ × (𝔼 d) → ℝ) (M N : ℝ), IsParabolicLipschitzData lam Lam F f u M N →
      (∀ z ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2),
        DifferentiableAt ℝ (fun y ↦ u (z.1, y)) z.2 ∧
        DifferentiableAt ℝ (fun t ↦ u (t, z.2)) z.1) ∧
      ParabolicHolderBound α (C * (M + N)) (spaceFDeriv u)
        (Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2)) ∧
      ParabolicHolderBound α (C * (M + N)) (timeDeriv u)
        (Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2)) := by
  obtain ⟨α₁, C₁, hα₁, hC₁, h₁⟩ := exists_holderBound_spaceFDeriv (d := d) hd hl hlL
  obtain ⟨α₂, C₂, hα₂, hC₂, h₂⟩ := exists_holderBound_timeDeriv (d := d) hd hl hlL
  have hα : 0 < min (min α₁ α₂) (1 / 2) := by positivity
  refine ⟨min (min α₁ α₂) (1 / 2), max C₁ C₂, hα, (min_le_right _ _).trans_lt (by norm_num),
    by positivity, fun F f u M N hdata ↦ ?_⟩
  have hN := hdata.nonneg
  have hM : 0 ≤ M := (abs_nonneg _).trans (hdata.bound 0 (mem_cylinder_self 0 one_pos))
  obtain ⟨a1, a2⟩ := h₁ _ hα ((min_le_left _ _).trans (min_le_left _ _)) F f u M N hdata
  obtain ⟨b1, b2⟩ := h₂ _ hα ((min_le_left _ _).trans (min_le_right _ _)) F f u M N hdata
  exact ⟨fun z hz ↦ ⟨a1 z hz, b1 z hz⟩,
    a2.mono subset_rfl (by gcongr; exact le_max_left _ _),
    b2.mono subset_rfl (by gcongr; exact le_max_right _ _)⟩

end EllipticRegularity.Parabolic
