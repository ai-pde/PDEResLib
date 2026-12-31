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
  change ‖g z - g w‖ ≤ (B + K + 2 * B * (ρ ^ α)⁻¹) * parabolicDist z w ^ α
  have hD : 0 ≤ parabolicDist z w := parabolicDist_nonneg z w
  have hDα : 0 ≤ parabolicDist z w ^ α := by positivity
  rcases lt_or_ge (parabolicDist z w) ρ with h2 | h2
  · refine (h z hz w hw h2).trans ?_
    gcongr
    linarith
  · have h3 : 1 ≤ (ρ ^ α)⁻¹ * parabolicDist z w ^ α := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hρ.le h2 hα
    calc ‖g z - g w‖ ≤ 2 * B * 1 := by linarith [norm_sub_le (g z) (g w), h0 z hz, h0 w hw]
      _ ≤ 2 * B * ((ρ ^ α)⁻¹ * parabolicDist z w ^ α) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (add_nonneg hB hK) hDα]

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
  have hCL : C ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨min α₀ 1, L + C + 2 * L * 32, by positivity, by positivity,
    fun α hα hαα F f u M N hdata ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hinc α hα (hαα.trans (min_le_left _ _)) F f u M N hdata
  have hα1 : α ≤ 1 := hαα.trans (min_le_right _ _)
  have hN := hdata.nonneg
  have hM : 0 ≤ M := (abs_nonneg _).trans (hdata.bound 0 (mem_cylinder_self 0 one_pos))
  set Q : Set (ℝ × 𝔼 d) := Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2) with hQ
  have hQ5 : Q ⊆ pastBox d (5 / 8) := Set.prod_mono
    (fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩) (ball_subset_ball (by norm_num))
  have hQ1 : Q ⊆ cylinder 0 1 := pastBox_one ▸ hQ5.trans (pastBox_subset (by norm_num))
  have hadd : ∀ (z : ℝ × 𝔼 d) (h : 𝔼 d), z + ((0, h) : ℝ × 𝔼 d) = (z.1, z.2 + h) := fun z h ↦ by
    ext1 <;> simp
  simp only [hadd] at h1 h2
  -- the derivatives of the time slices
  have hder : ∀ z ∈ Q, ∃ p : (𝔼 d) →L[ℝ] ℝ, HasFDerivAt (fun y ↦ u (z.1, y)) p z.2 ∧
      ‖p‖ ≤ L * (M + N) := by
    intro z hz
    have hz5 : ∀ y ∈ ball (0 : 𝔼 d) (5 / 8), (z.1, y) ∈ pastBox d (5 / 8) := fun y hy ↦
      ⟨(hQ5 hz).1, hy⟩
    have hLip : LipschitzOnWith (L * (M + N)).toNNReal (fun y ↦ u (z.1, y)) (ball 0 (1 / 2)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
      rcases lt_or_ge ‖x - y‖ g with h3 | h3
      · have h4 := h1 (z.1, y) (pastBox_subset (by norm_num)
          (hz5 y (ball_subset_ball (by norm_num) hy))) (x - y) h3
        simp only [add_sub_cancel] at h4
        exact h4.trans (by gcongr)
      · have h4 := abs_le.1 (hdata.bound (z.1, x) (hQ1 ⟨hz.1, hx⟩))
        have h5 := abs_le.1 (hdata.bound (z.1, y) (hQ1 ⟨hz.1, hy⟩))
        calc |u (z.1, x) - u (z.1, y)| ≤ 2 * (M + N) * 1 :=
              abs_le.2 ⟨by linarith, by linarith⟩
          _ ≤ 2 * (M + N) * (‖x - y‖ / g) := by
              gcongr
              exact (one_le_div hg).2 h3
          _ = 2 / g * (M + N) * ‖x - y‖ := by ring
          _ ≤ L * (M + N) * ‖x - y‖ := by
              gcongr
              exact le_add_of_nonneg_left hC.le
    obtain ⟨p, hp, -⟩ := exists_hasFDerivAt_of_mixed_difference (K := C * (M + N)) hα hg
      (by positivity) isOpen_ball hLip (by
        intro y hy h k hh hk
        have hy' := mem_ball_zero_iff.1 hy
        have h4 : parabolicDist (z.1, y + k) (z.1, y) = ‖k‖ := by
          simp [parabolicDist]
        have h3 := h2 (z.1, y + k) (hz5 _ (by
          rw [mem_ball_zero_iff]
          linarith [norm_add_le y k])) (z.1, y) (hz5 _ (by
          rw [mem_ball_zero_iff]
          linarith)) (by
          rw [h4]
          linarith) h hh
        rw [h4] at h3
        rw [add_right_comm y h k]
        convert h3 using 2
        ring)
    have h3 := hp z.2 hz.2
    rw [Real.coe_toNNReal _ (by positivity)] at h3
    exact ⟨p z.2, h3⟩
  have h3 := parabolicHolderBound_of_local (g := spaceFDeriv u) (S := Q) (α := α)
    (B := L * (M + N)) (K := C * (M + N)) (ρ := 1 / 32) hα.le (by positivity) (by positivity)
    (by norm_num) (fun z hz ↦ by
      obtain ⟨p, hp, hpL⟩ := hder z hz
      rwa [spaceFDeriv, hp.fderiv]) (fun z hz w hw hzw ↦ by
      obtain ⟨p, hp, -⟩ := hder z hz
      obtain ⟨p', hp', -⟩ := hder w hw
      rw [spaceFDeriv, spaceFDeriv, hp.fderiv, hp'.fderiv]
      have hD : 0 ≤ parabolicDist z w := parabolicDist_nonneg z w
      refine norm_fderiv_sub_le_of_increments hp hp' (by positivity) ?_
      filter_upwards [ball_mem_nhds (0 : 𝔼 d) hg] with h hh
      have h4 := h2 z (hQ5 hz) w (hQ5 hw) hzw h (mem_ball_zero_iff.1 hh)
      rw [Real.norm_eq_abs]
      refine h4.trans (le_of_eq ?_)
      ring)
  refine ⟨fun z hz ↦ (hder z hz).choose_spec.1.differentiableAt, h3.mono subset_rfl ?_⟩
  have h4 : (((1 / 32 : ℝ)) ^ α)⁻¹ ≤ 32 := by
    rw [← Real.inv_rpow (by norm_num), one_div, inv_inv]
    calc (32 : ℝ) ^ α ≤ 32 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 32 := Real.rpow_one _
  calc L * (M + N) + C * (M + N) + 2 * (L * (M + N)) * ((1 / 32 : ℝ) ^ α)⁻¹
      ≤ L * (M + N) + C * (M + N) + 2 * (L * (M + N)) * 32 := by gcongr
    _ = _ := by ring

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
  have hCL : C ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨min α₀ 1, L + C + 2 * L * 32, by positivity, by positivity,
    fun α hα hαα F f u M N hdata ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hinc α hα (hαα.trans (min_le_left _ _)) F f u M N hdata
  have hα1 : α ≤ 1 := hαα.trans (min_le_right _ _)
  have hN := hdata.nonneg
  have hM : 0 ≤ M := (abs_nonneg _).trans (hdata.bound 0 (mem_cylinder_self 0 one_pos))
  set Q : Set (ℝ × 𝔼 d) := Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2) with hQ
  have hQ5 : Q ⊆ pastBox d (5 / 8) := Set.prod_mono
    (fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩) (ball_subset_ball (by norm_num))
  have hQ1 : Q ⊆ cylinder 0 1 := pastBox_one ▸ hQ5.trans (pastBox_subset (by norm_num))
  have hadd : ∀ (z : ℝ × 𝔼 d) (h : ℝ), z + ((-|h|, 0) : ℝ × 𝔼 d) = (z.1 - |h|, z.2) := fun z h ↦ by
    ext1 <;> simp [sub_eq_add_neg]
  simp only [hadd] at h1 h2
  -- increments of both signs
  have h2' : ∀ (z w : ℝ × 𝔼 d) (h : ℝ), z.2 ∈ ball (0 : 𝔼 d) (5 / 8) →
      w.2 ∈ ball (0 : 𝔼 d) (5 / 8) → z.1 ∈ Ioc (-(5 / 8)) 0 → w.1 ∈ Ioc (-(5 / 8)) 0 →
      z.1 + h ∈ Ioc (-(5 / 8)) 0 → w.1 + h ∈ Ioc (-(5 / 8)) 0 → parabolicDist z w < 1 / 32 →
      |h| < g → |u (z.1 + h, z.2) - u z - (u (w.1 + h, w.2) - u w)| ≤
        C * (M + N) * |h| * parabolicDist z w ^ α := by
    intro z w h hz hw hzt hwt hzh hwh hzw hh
    rcases le_total h 0 with h0 | h0
    · have h3 := h2 z ⟨hzt, hz⟩ w ⟨hwt, hw⟩ hzw h (by rwa [Real.norm_eq_abs])
      rwa [abs_of_nonpos h0, sub_neg_eq_add, sub_neg_eq_add, Real.norm_eq_abs,
        abs_of_nonpos h0, ← abs_of_nonpos h0] at h3
    · have h4 : parabolicDist (z.1 + h, z.2) (w.1 + h, w.2) = parabolicDist z w := by
        simp [parabolicDist]
      have h3 := h2 (z.1 + h, z.2) ⟨hzh, hz⟩ (w.1 + h, w.2) ⟨hwh, hw⟩ (by rwa [h4]) h
        (by rwa [Real.norm_eq_abs])
      simp only [abs_of_nonneg h0, add_sub_cancel_right, h4, Real.norm_eq_abs] at h3
      rw [abs_of_nonneg h0, ← abs_neg]
      convert h3 using 2
      ring
  -- the derivatives in time
  have hder : ∀ z ∈ Q, ∃ p : ℝ →L[ℝ] ℝ, HasFDerivAt (fun t ↦ u (t, z.2)) p z.1 ∧
      ‖p‖ ≤ L * (M + N) := by
    intro z hz
    have hzx : z.2 ∈ ball (0 : 𝔼 d) (5 / 8) := (hQ5 hz).2
    obtain ⟨t₀, ht₀, ht₀0⟩ := exists_between hz.1.2
    have hLip : LipschitzOnWith (L * (M + N)).toNNReal (fun t ↦ u (t, z.2))
        (Ioo (-(1 / 2)) t₀) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      wlog hst : s ≤ t generalizing s t
      · rw [dist_comm, dist_comm s t]
        exact this t ht s hs (le_of_not_ge hst)
      rw [Real.dist_eq, Real.dist_eq]
      rcases lt_or_ge |s - t| g with h3 | h3
      · have h4 := h1 (t, z.2) (pastBox_subset (by norm_num) ⟨⟨by linarith [ht.1],
          by linarith [ht.2]⟩, hzx⟩) (s - t) (by rwa [Real.norm_eq_abs])
        rw [abs_of_nonpos (by linarith : s - t ≤ 0)] at h4
        simp only [neg_sub, sub_sub_cancel] at h4
        exact h4.trans (by rw [Real.norm_eq_abs]; gcongr)
      · have h4 := abs_le.1 (hdata.bound (s, z.2) (hQ1 ⟨⟨hs.1, by linarith [hs.2]⟩, hz.2⟩))
        have h5 := abs_le.1 (hdata.bound (t, z.2) (hQ1 ⟨⟨ht.1, by linarith [ht.2]⟩, hz.2⟩))
        calc |u (s, z.2) - u (t, z.2)| ≤ 2 * (M + N) * 1 :=
              abs_le.2 ⟨by linarith, by linarith⟩
          _ ≤ 2 * (M + N) * (|s - t| / g) := by
              gcongr
              exact (one_le_div hg).2 h3
          _ = 2 / g * (M + N) * |s - t| := by ring
          _ ≤ L * (M + N) * |s - t| := by
              gcongr
              exact le_add_of_nonneg_left hC.le
    set ρ := min (min g (-t₀ / 2)) (1 / 2048) with hρ
    have hρ0 : 0 < ρ := lt_min (lt_min hg (by linarith)) (by norm_num)
    obtain ⟨p, hp, -⟩ := exists_hasFDerivAt_of_mixed_difference (K := C * (M + N)) (α := α / 2)
      (by positivity) hρ0 (by positivity) isOpen_Ioo hLip (by
        intro t ht h k hh hk
        rw [Real.norm_eq_abs] at hh hk
        have hρ1 : ρ ≤ g := (min_le_left _ _).trans (min_le_left _ _)
        have hρ2 : ρ ≤ -t₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have hρ3 : ρ ≤ 1 / 2048 := min_le_right _ _
        have hh' := abs_lt.1 hh
        have hk' := abs_lt.1 hk
        have h4 : parabolicDist (t + k, z.2) (t, z.2) = √|k| := by
          simp [parabolicDist, Real.sqrt_nonneg]
        have h5 : √|k| < 1 / 32 := by
          rw [Real.sqrt_lt' (by norm_num)]
          linarith
        have h3 := h2' (t + k, z.2) (t, z.2) h hzx hzx ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by rwa [h4]) (by linarith)
        rw [h4, Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg k),
          show 1 / 2 * α = α / 2 by ring] at h3
        rw [add_right_comm t h k, Real.norm_eq_abs, Real.norm_eq_abs]
        convert h3 using 2
        ring)
    have h3 := hp z.1 ⟨hz.1.1, ht₀⟩
    rw [Real.coe_toNNReal _ (by positivity)] at h3
    exact ⟨p z.1, h3⟩
  have h3 := parabolicHolderBound_of_local (g := timeDeriv u) (S := Q) (α := α)
    (B := L * (M + N)) (K := C * (M + N)) (ρ := 1 / 32) hα.le (by positivity) (by positivity)
    (by norm_num) (fun z hz ↦ by
      obtain ⟨p, hp, hpL⟩ := hder z hz
      rw [timeDeriv, hp.hasDerivAt.deriv]
      exact (p.le_opNorm 1).trans (by rwa [norm_one, mul_one])) (fun z hz w hw hzw ↦ by
      obtain ⟨p, hp, -⟩ := hder z hz
      obtain ⟨p', hp', -⟩ := hder w hw
      have hD : 0 ≤ parabolicDist z w := parabolicDist_nonneg z w
      have h4 : ‖p - p'‖ ≤ C * (M + N) * parabolicDist z w ^ α := by
        refine norm_fderiv_sub_le_of_increments hp hp' (by positivity) ?_
        have hr : 0 < min g (min (-z.1) (-w.1)) :=
          lt_min hg (lt_min (by linarith [hz.1.2]) (by linarith [hw.1.2]))
        filter_upwards [ball_mem_nhds (0 : ℝ) hr] with h hh
        rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff, lt_min_iff] at hh
        obtain ⟨e1, e2, e3⟩ := hh
        have e4 := (abs_lt.1 e2).2
        have e5 := (abs_lt.1 e3).2
        have e6 := (abs_lt.1 e1).1
        have h4 := h2' z w h (hQ5 hz).2 (hQ5 hw).2 (hQ5 hz).1 (hQ5 hw).1
          ⟨by linarith [hz.1.1], by linarith⟩ ⟨by linarith [hw.1.1], by linarith⟩ hzw e1
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        refine h4.trans (le_of_eq ?_)
        ring
      rw [timeDeriv, timeDeriv, hp.hasDerivAt.deriv, hp'.hasDerivAt.deriv]
      exact ((p - p').le_opNorm 1).trans (by rwa [norm_one, mul_one]))
  refine ⟨fun z hz ↦ (hder z hz).choose_spec.1.differentiableAt, h3.mono subset_rfl ?_⟩
  have h4 : (((1 / 32 : ℝ)) ^ α)⁻¹ ≤ 32 := by
    rw [← Real.inv_rpow (by norm_num), one_div, inv_inv]
    calc (32 : ℝ) ^ α ≤ 32 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 32 := Real.rpow_one _
  calc L * (M + N) + C * (M + N) + 2 * (L * (M + N)) * ((1 / 32 : ℝ) ^ α)⁻¹
      ≤ L * (M + N) + C * (M + N) + 2 * (L * (M + N)) * 32 := by gcongr
    _ = _ := by ring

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
