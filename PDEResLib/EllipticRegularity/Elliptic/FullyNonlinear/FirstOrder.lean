import PDEResLib.EllipticRegularity.Foundations.Mechanisms.DifferenceBootstrap
import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.Difference
import PDEResLib.EllipticRegularity.Elliptic.Viscosity.KrylovSafonov
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBound
import PDEResLib.Toolkit.FunctionSpaces.Holder.SecondDifferences

/-!
# Interior `C^{1,α}` regularity for fully nonlinear equations
 Let `u` be a bounded viscosity solution of `F(D²u) = f` in the unit ball, where `F` is uniformly
elliptic and `f` is Lipschitz. Then `u` is differentiable in the half ball and its derivative is
Hölder continuous, with an exponent and bounds which depend only on the dimension and the
ellipticity constants.
 The increments `u (· + h) - u` satisfy the Pucci inequalities, so the interior Hölder estimate
applies to them. Each application improves the Hölder exponent of `u` by a fixed amount, until `u`
is Lipschitz. One more application, to the quotients `(u (· + h) - u) / ‖h‖`, gives the Hölder
continuity of the derivative.

## Main definitions

* `IsViscositySolution F f Ω u`: viscosity solutions of `F(D²u) = f`.

## Main results

* `exists_holder_isPucci_ball`: the interior Hölder estimate in a ball `B_R(z)`.
* `exists_holder_increment`: the Hölder estimate for the increments of a solution.
* `exists_holderBound_fderiv_of_isViscositySolution`: the **interior `C^{1,α}` estimate**.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Section 5.3.
-/

open Matrix Metric Filter Topology PDEResLib Set MeasureTheory
open scoped NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ}
  {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} {f u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The function `u` is a **viscosity solution** of `F(D²u) = f` in `Ω`. -/
structure IsViscositySolution (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (f : E → ℝ) (Ω : Set E)
    (u : E → ℝ) : Prop where
  /-- The inequality `F(D²u) ≥ f`. -/
  sub : IsViscositySub (fun M x ↦ F M - f x) Ω u
  /-- The inequality `F(D²u) ≤ f`. -/
  super : IsViscositySuper (fun M x ↦ F M - f x) Ω u

/-- A viscosity solution is a solution in every smaller set. -/
theorem IsViscositySolution.mono (hu : IsViscositySolution F f Ω u) (h : Ω' ⊆ Ω) :
    IsViscositySolution F f Ω' u :=
  ⟨⟨hu.sub.1.mono h, fun x hx ↦ hu.sub.2 x (h hx)⟩,
    ⟨hu.super.1.mono h, fun x hx ↦ hu.super.2 x (h hx)⟩⟩

/-- Translates of viscosity subsolutions. -/
theorem IsViscositySub.comp_add_right (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u) (h : E) :
    IsViscositySub (fun M x ↦ F M - f (x + h)) ((· + h) ⁻¹' Ω) fun x ↦ u (x + h) := by
  refine ⟨hu.1.comp (by fun_prop) fun _ hx ↦ hx, fun x hx φ hφ he hle ↦ ?_⟩
  have hx' : x + h + -h = x := by abel
  have h1 := hu.2 (x + h) hx (fun y ↦ φ ((1 : ℝ) • y + -h))
    (ContDiffAt.comp (x + h) (by rwa [one_smul, hx']) (by fun_prop))
    (by rw [one_smul, hx']; exact he) (by
      have hlim : Tendsto (fun y ↦ y + -h) (𝓝 (x + h)) (𝓝 x) :=
        Continuous.tendsto' (by fun_prop) _ _ hx'
      filter_upwards [hlim.eventually hle] with y hy
      simpa only [one_smul, neg_add_cancel_right] using hy)
  dsimp only at h1 ⊢
  rwa [hessian_comp_smul_add, one_pow, one_smul, one_smul, hx'] at h1

/-- Translates of viscosity supersolutions. -/
theorem IsViscositySuper.comp_add_right (hu : IsViscositySuper (fun M x ↦ F M - f x) Ω u) (h : E) :
    IsViscositySuper (fun M x ↦ F M - f (x + h)) ((· + h) ⁻¹' Ω) fun x ↦ u (x + h) := by
  refine ⟨hu.1.comp (by fun_prop) fun _ hx ↦ hx, fun x hx φ hφ he hle ↦ ?_⟩
  have hx' : x + h + -h = x := by abel
  have h1 := hu.2 (x + h) hx (fun y ↦ φ ((1 : ℝ) • y + -h))
    (ContDiffAt.comp (x + h) (by rwa [one_smul, hx']) (by fun_prop))
    (by rw [one_smul, hx']; exact he) (by
      have hlim : Tendsto (fun y ↦ y + -h) (𝓝 (x + h)) (𝓝 x) :=
        Continuous.tendsto' (by fun_prop) _ _ hx'
      filter_upwards [hlim.eventually hle] with y hy
      simpa only [one_smul, neg_add_cancel_right] using hy)
  dsimp only at h1 ⊢
  rwa [hessian_comp_smul_add, one_pow, one_smul, one_smul, hx'] at h1

/-- **The interior Hölder estimate in `B_R(z)`** for the Pucci inequalities with a bounded
right-hand side. The exponent can be replaced by every smaller one. -/
theorem exists_holder_isPucci_ball (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α, 0 < α → α ≤ α₀ → ∀ (u f : EuclideanSpace ℝ (Fin d) → ℝ)
      (z : EuclideanSpace ℝ (Fin d)) (R M N : ℝ), 0 < R → 0 ≤ N →
      IsPucciSub lam Lam f (ball z R) u → IsPucciSuper lam Lam f (ball z R) u →
      ContinuousOn f (ball z R) → (∀ x ∈ ball z R, |u x| ≤ M) → (∀ x ∈ ball z R, |f x| ≤ N) →
      ∀ x ∈ ball z (R / 2), ∀ y ∈ ball z (R / 2),
        |u x - u y| ≤ C * (‖x - y‖ / R) ^ α * (M + R ^ 2 * N) := by
  obtain ⟨α₀, C, hα₀, hC, hmain⟩ := holder_isPucci d hd hl hlL
  set V : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ^ (d : ℝ)⁻¹ with hV
  refine ⟨α₀, C * (1 + V), hα₀, by positivity,
    fun α hα hαα u f z R M N hR hN hsub hsup hf hM hfN x hx y hy ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (mem_ball_self hR))
  have hmap : ∀ a ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, z + R • a ∈ ball z R := fun a ha ↦ by
    rw [mem_ball_zero_iff] at ha
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith
  have hback : ∀ a ∈ ball z (R / 2), R⁻¹ • (a - z) ∈
      ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := fun a ha ↦ by
    rw [mem_ball, dist_eq_norm] at ha
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR]
    linarith
  have hinv : ∀ a, z + R • R⁻¹ • (a - z) = a := fun a ↦ by
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  have hf' : ContinuousOn (fun a ↦ R ^ 2 * f (z + R • a))
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    continuousOn_const.mul (hf.comp (by fun_prop) hmap)
  have h1 := hmain _ _ (hsub.rescale hR) (hsup.rescale hR) hf' M (fun a ha ↦ hM _ (hmap a ha))
    _ (hback x hx) _ (hback y hy)
  have h2 : eLpNorm (fun a ↦ R ^ 2 * f (z + R • a)) d
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤
        ENNReal.ofReal (V * (R ^ 2 * N)) := by
    have h3 := eLpNorm_le_of_ae_bound (p := d) (C := R ^ 2 * N)
      (hf'.aestronglyMeasurable measurableSet_ball)
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all volume fun a ha ↦ by
        rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        gcongr
        exact hfN _ (hmap a ha)))
    refine h3.trans (le_of_eq ?_)
    rw [Measure.restrict_apply_univ, ENNReal.toReal_natCast,
      ENNReal.ofReal_mul (show 0 ≤ V by positivity), hV,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
        (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hdist : dist (R⁻¹ • (x - z)) (R⁻¹ • (y - z)) = ‖x - y‖ / R := by
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hR.le, inv_mul_eq_div]
  have ht1 : ‖x - y‖ / R ≤ 1 := by
    rw [div_le_one hR]
    rw [mem_ball, dist_eq_norm] at hx hy
    have := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [norm_sub_rev z y] at this
    linarith
  rw [hinv, hinv, hdist] at h1
  have h4 := h1.trans (mul_le_mul' le_rfl (add_le_add le_rfl h2))
  rw [← ENNReal.ofReal_add hM0 (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have h5 : (‖x - y‖ / R) ^ α₀ ≤ (‖x - y‖ / R) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge' (by positivity) ht1 hα.le hαα
  have hV0 : 0 ≤ V := by positivity
  have h6 : M + V * (R ^ 2 * N) ≤ (1 + V) * (M + R ^ 2 * N) := by
    have : 0 ≤ V * M := by positivity
    have : 0 ≤ R ^ 2 * N := by positivity
    linarith
  calc _ ≤ C * (‖x - y‖ / R) ^ α₀ * (M + V * (R ^ 2 * N)) := h4
    _ ≤ C * (‖x - y‖ / R) ^ α * ((1 + V) * (M + R ^ 2 * N)) := by gcongr
    _ = _ := by ring

/-- **The Hölder estimate for the increments** `u (· + h) - u` of a viscosity solution. -/
theorem exists_holder_increment (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α, 0 < α → α ≤ α₀ → ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (u f : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (y h : EuclideanSpace ℝ (Fin d)) (ρ A B : ℝ), IsUniformlyElliptic lam Lam F →
      IsViscositySolution F f Ω u → ContinuousOn f Ω → 0 < ρ → 0 ≤ B → ball y ρ ⊆ Ω →
      ball (y + h) ρ ⊆ Ω → (∀ x ∈ ball y ρ, |u (x + h) - u x| ≤ A) →
      (∀ x ∈ ball y ρ, |f (x + h) - f x| ≤ B) → ∀ k, ‖k‖ < ρ / 2 →
        |u (y + h + k) - u (y + h) - u (y + k) + u y| ≤ C * (‖k‖ / ρ) ^ α * (A + ρ ^ 2 * B) := by
  obtain ⟨α₀, C, hα₀, hC, hmain⟩ := exists_holder_isPucci_ball d hd hl hlL
  refine ⟨α₀, C, hα₀, hC, fun α hα hαα F u f Ω y h ρ A B hF hu hf hρ hB hy hyh hA hfB k hk ↦ ?_⟩
  have hsub : ball y ρ ⊆ (· + h) ⁻¹' Ω := fun x hx ↦ hyh (by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    rwa [add_sub_add_right_eq_sub])
  have hu1 := hu.mono hy
  have hfh : ContinuousOn (fun x ↦ f (x + h)) (ball y ρ) := hf.comp (by fun_prop) hsub
  have h1 : IsPucciSub lam Lam (fun x ↦ f (x + h) - f x) (ball y ρ) fun x ↦ u (x + h) - u x :=
    IsViscositySub.isPucciSub_sub hF hl.le hlL isOpen_ball hfh (hf.mono hy)
      ⟨(hu.sub.comp_add_right h).1.mono hsub, fun x hx ↦ (hu.sub.comp_add_right h).2 x (hsub hx)⟩
      hu1.super
  have h2 : IsPucciSuper lam Lam (fun x ↦ f (x + h) - f x) (ball y ρ) fun x ↦ u (x + h) - u x :=
    IsViscositySub.isPucciSuper_sub hF hl.le hlL isOpen_ball (hf.mono hy) hfh hu1.sub
      ⟨(hu.super.comp_add_right h).1.mono hsub,
        fun x hx ↦ (hu.super.comp_add_right h).2 x (hsub hx)⟩
  have h3 := hmain α hα hαα _ _ y ρ A B hρ hB h1 h2 (hfh.sub (hf.mono hy)) hA hfB (y + k)
    (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]) y (mem_ball_self (by positivity))
  rw [add_sub_cancel_left] at h3
  rwa [show y + h + k = y + k + h by abel, show u (y + k + h) - u (y + h) - u (y + k) + u y =
    u (y + k + h) - u (y + k) - (u (y + h) - u y) by ring]

/-- The data of the interior estimates: a viscosity solution of `F(D²u) = f` in the unit ball with
`|u| ≤ M`, where `F` is uniformly elliptic and `f` is Lipschitz with the constant `N`. -/
structure IsLipschitzData (lam Lam : ℝ) (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (f u : E → ℝ)
    (M N : ℝ) : Prop where
  /-- The operator is uniformly elliptic. -/
  elliptic : IsUniformlyElliptic lam Lam F
  /-- The function is a viscosity solution in the unit ball. -/
  solution : IsViscositySolution F f (ball 0 1) u
  /-- The bound of the solution. -/
  bound : ∀ x ∈ ball (0 : E) 1, |u x| ≤ M
  /-- The Lipschitz constant is nonnegative. -/
  nonneg : 0 ≤ N
  /-- The Lipschitz bound of the right-hand side. -/
  lipschitz : ∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |f x - f y| ≤ N * ‖x - y‖

/-- The right-hand side is continuous. -/
theorem IsLipschitzData.continuousOn {M N : ℝ} (h : IsLipschitzData lam Lam F f u M N) :
    ContinuousOn f (ball 0 1) := by
  have h1 : LipschitzOnWith N.toNNReal f (ball 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ h.nonneg, Real.dist_eq, dist_eq_norm]
    exact h.lipschitz x hx y hy
  exact h1.continuousOn

/-- The second differences of a solution satisfy the assumptions of the bootstrap argument. -/
theorem exists_secondDifferenceData (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (M N : ℝ), IsLipschitzData lam Lam F f u M N →
      SecondDifferenceData α α C u (· + ·) (ball (0 : EuclideanSpace ℝ (Fin d))) M N := by
  obtain ⟨α, C, hα, hC, hinc⟩ := exists_holder_increment d hd hl hlL
  refine ⟨α, C * 2 ^ α, hα, by positivity, fun F f u M N hdata ↦
    { nonneg := hdata.nonneg
      mono := fun r s _ hrs _ ↦ ball_subset_ball hrs
      shift_mem := fun r s _ _ x hx h hh ↦ by
        rw [mem_ball_zero_iff] at hx ⊢
        linarith [norm_add_le x h]
      shift_shift := fun x h ↦ by rw [two_smul, add_assoc]
      bound := hdata.bound
      second := fun r s hr hrs hs x hx h k hh hk A hA hAu ↦ ?_ }⟩
  have hN := hdata.nonneg
  have hsr : 0 < s - r := by linarith
  rw [mem_ball_zero_iff] at hx
  have hin : ∀ y ∈ ball x ((s - r) / 2), ‖y‖ < r + (s - r) / 2 := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    linarith [norm_le_norm_sub_add y x]
  have h1 := hinc α hα le_rfl F u f (ball 0 1) x h ((s - r) / 2) A (N * ‖h‖) hdata.elliptic
    hdata.solution hdata.continuousOn (by positivity) (by positivity) (fun y hy ↦ by
      rw [mem_ball_zero_iff]
      linarith [hin y hy]) (fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_sub_add y (x + h), norm_add_le x h]) (fun y hy ↦ hAu y (by
      rw [mem_ball_zero_iff]
      linarith [hin y hy])) (fun y hy ↦ by
      have h2 := hdata.lipschitz (y + h) (by
        rw [mem_ball_zero_iff]
        linarith [hin y hy, norm_add_le y h]) y (by
        rw [mem_ball_zero_iff]
        linarith [hin y hy])
      rwa [add_sub_cancel_left] at h2) k (by linarith)
  have h2 : (‖k‖ / ((s - r) / 2)) ^ α = 2 ^ α * (s - r) ^ (-α) * ‖k‖ ^ α := by
    rw [show ‖k‖ / ((s - r) / 2) = 2 * (s - r)⁻¹ * ‖k‖ by field_simp,
      Real.mul_rpow (by positivity) (norm_nonneg k), Real.mul_rpow (by norm_num) (by positivity),
      Real.inv_rpow hsr.le, ← Real.rpow_neg hsr.le]
  have h3 : ((s - r) / 2) ^ 2 * (N * ‖h‖) ≤ N * ‖h‖ :=
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  refine h1.trans ?_
  rw [h2]
  calc C * (2 ^ α * (s - r) ^ (-α) * ‖k‖ ^ α) * (A + ((s - r) / 2) ^ 2 * (N * ‖h‖))
      ≤ C * (2 ^ α * (s - r) ^ (-α) * ‖k‖ ^ α) * (A + N * ‖h‖) := by gcongr
    _ = _ := by ring

/-- **Lipschitz bound.** Viscosity solutions of `F(D²u) = f` with a Lipschitz right-hand side are
Lipschitz in a smaller ball. -/
theorem exists_abs_sub_le_of_isLipschitzData (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℝ)
      (M N : ℝ), IsLipschitzData lam Lam F f u M N →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4), ∀ h,
        x + h ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) →
        |u (x + h) - u x| ≤ C * (M + N) * ‖h‖ := by
  obtain ⟨α, C₁, hα, hC₁, hdiff⟩ := exists_secondDifferenceData d hd hl hlL
  obtain ⟨C, g, hC, hg, -, hboot⟩ := exists_abs_sub_le_of_secondDifferenceData
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) hα α hC₁
  refine ⟨C + 2 * g⁻¹, by positivity, fun F f u M N hdata x hx h hxh ↦ ?_⟩
  have h34 : ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  have hN := hdata.nonneg
  have hM : 0 ≤ M := (abs_nonneg _).trans (hdata.bound x (h34 hx))
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have h1 : 0 ≤ C * (M + N) * ‖h‖ := by positivity
  have h2 : 0 ≤ 2 * g⁻¹ * (M + N) * ‖h‖ := by positivity
  rcases lt_or_ge ‖h‖ g with hh | hh
  · have h3 := hboot u _ _ M N (hdiff F f u M N hdata) x hx h h0 hh
    linarith
  · have h3 := abs_le.1 (hdata.bound _ (h34 hx))
    have h4 := abs_le.1 (hdata.bound _ (h34 hxh))
    have h5 : 1 ≤ g⁻¹ * ‖h‖ := by rwa [← div_eq_inv_mul, one_le_div hg]
    calc |u (x + h) - u x| ≤ 2 * M := abs_le.2 ⟨by linarith, by linarith⟩
      _ ≤ 2 * (M + N) * (g⁻¹ * ‖h‖) := by nlinarith
      _ ≤ _ := by linarith

/-- **The interior `C^{1,α}` estimate for fully nonlinear equations.** Let `u` be a viscosity
solution of `F(D²u) = f` in `B_1` with `|u| ≤ M`, where `F` is uniformly elliptic and `f` is
Lipschitz with the constant `N`. Then `u` is differentiable in `B_{1/2}`, and the bound and the
Hölder constant of its derivative there are at most `C (M + N)`. The constants `α` and `C` depend
only on `d`, `λ`, `Λ`. -/
theorem exists_holderBound_fderiv_of_isViscositySolution (d : ℕ) (hd : 0 < d) {lam Lam : ℝ}
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (M N : ℝ), IsLipschitzData lam Lam F f u M N →
      DifferentiableOn ℝ u (ball 0 (1 / 2)) ∧
        HolderBound α (C * (M + N)) (fderiv ℝ u) (ball 0 (1 / 2)) := by
  obtain ⟨α₀, C₁, hα₀, hC₁, hinc⟩ := exists_holder_increment d hd hl hlL
  obtain ⟨C, hC, hlip⟩ := exists_abs_sub_le_of_isLipschitzData d hd hl hlL
  set α := min α₀ (1 / 2) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / 8 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; norm_num
  set K := C₁ * (ρ ^ α)⁻¹ * (C + 1) with hK
  have hK0 : 0 < K := by positivity
  set C₂ := C + K + 2 * C * ((ρ / 2) ^ α)⁻¹ with hC₂
  refine ⟨α, C₂, hα0, hα1, by positivity, fun F f u M N hdata ↦ ?_⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hdata.bound 0 (mem_ball_self one_pos))
  have hN := hdata.nonneg
  have h34 : ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  have hinc1 := hlip F f u M N hdata
  have hL : LipschitzOnWith (C * (M + N)).toNNReal u (ball 0 (1 / 2)) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
      have h12 : ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆ ball 0 (3 / 4) :=
        ball_subset_ball (by norm_num)
      simpa using hinc1 y (h12 hy) (x - y) (by simpa using h12 hx)
  obtain ⟨p, hp, hpp⟩ := exists_hasFDerivAt_of_mixed_difference (K := K * (M + N)) hα0
    (by positivity : 0 < ρ / 2) (by positivity) isOpen_ball hL (by
      intro y hy h k hh hk
      rw [mem_ball_zero_iff] at hy
      have hin : ∀ x ∈ ball y ρ, ‖x‖ < 5 / 8 := fun x hx ↦ by
        rw [mem_ball, dist_eq_norm] at hx
        linarith [norm_le_norm_sub_add x y]
      have h2 := hinc α hα0 (min_le_left _ _) F u f (ball 0 (3 / 4)) y h ρ (C * (M + N) * ‖h‖)
        (N * ‖h‖) hdata.elliptic (hdata.solution.mono h34) (hdata.continuousOn.mono h34)
        (by positivity) (by positivity) (fun x hx ↦ by
          rw [mem_ball_zero_iff]
          linarith [hin x hx]) (fun x hx ↦ by
          rw [mem_ball, dist_eq_norm] at hx
          rw [mem_ball_zero_iff]
          linarith [norm_le_norm_sub_add x (y + h), norm_add_le y h]) (fun x hx ↦ by
          refine hinc1 x ?_ h ?_ <;> rw [mem_ball_zero_iff]
          · linarith [hin x hx]
          · linarith [hin x hx, norm_add_le x h]) (fun x hx ↦ by
          have h3 := hdata.lipschitz (x + h) (by
            rw [mem_ball_zero_iff]
            linarith [hin x hx, norm_add_le x h]) x (by
            rw [mem_ball_zero_iff]
            linarith [hin x hx])
          rwa [add_sub_cancel_left] at h3) k hk
      refine h2.trans ?_
      have h5 : ρ ^ 2 * (N * ‖h‖) ≤ 1 * (N * ‖h‖) := by
        gcongr
        norm_num [hρ]
      calc _ ≤ C₁ * (‖k‖ / ρ) ^ α * (C * (M + N) * ‖h‖ + 1 * (N * ‖h‖)) := by gcongr
        _ ≤ C₁ * (‖k‖ / ρ) ^ α * ((C + 1) * (M + N) * ‖h‖) := by
            gcongr
            have : 0 ≤ M * ‖h‖ := by positivity
            linarith
        _ = _ := by
            rw [Real.div_rpow (norm_nonneg _) (by positivity), hK]
            ring)
  rw [Real.coe_toNNReal _ (by positivity)] at hp
  have hfd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), fderiv ℝ u y = p y :=
    fun y hy ↦ (hp y hy).1.fderiv
  have hMN : 0 ≤ M + N := by positivity
  have hCC : C ≤ C₂ := by
    have : 0 ≤ 2 * C * ((ρ / 2) ^ α)⁻¹ := by positivity
    rw [hC₂]
    linarith
  refine ⟨fun y hy ↦ (hp y hy).1.differentiableAt.differentiableWithinAt, by positivity,
    fun y hy ↦ ?_, fun y hy y' hy' ↦ ?_⟩
  · rw [hfd y hy]
    exact (hp y hy).2.trans (by gcongr)
  rw [hfd y hy, hfd y' hy', dist_eq_norm]
  rcases lt_or_ge ‖y - y'‖ (ρ / 2) with h | h
  · refine (hpp y hy y' hy' h).trans ?_
    gcongr
    have : 0 ≤ 2 * C * ((ρ / 2) ^ α)⁻¹ := by positivity
    rw [hC₂]
    linarith
  · have h1 : 1 ≤ ((ρ / 2) ^ α)⁻¹ * ‖y - y'‖ ^ α := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h hα0.le
    have h2 : 0 ≤ (C + K) * (M + N) * ‖y - y'‖ ^ α := by positivity
    calc _ ≤ 2 * (C * (M + N)) * 1 := by
          rw [mul_one, two_mul]
          exact (norm_sub_le _ _).trans (add_le_add (hp y hy).2 (hp y' hy').2)
      _ ≤ 2 * (C * (M + N)) * (((ρ / 2) ^ α)⁻¹ * ‖y - y'‖ ^ α) := by gcongr
      _ ≤ _ := by rw [hC₂]; linarith

end EllipticRegularity
