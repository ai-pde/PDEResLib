import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.HolderRightHandSide
import PDEResLib.EllipticRegularity.Parabolic.FullyNonlinear.FirstOrder

/-!
# Interior `C^{2,α}` regularity for concave fully nonlinear parabolic equations

Let `u` be a viscosity solution of `F(D²u) − ∂ₜu = f`, where `F` is uniformly elliptic and concave
and `f` is Lipschitz. By the first-order estimate the derivative `∂ₜu` exists and is Hölder
continuous. Therefore at every fixed time `u` is a viscosity solution of the elliptic equation
`F(D²u) = f + ∂ₜu` with a Hölder right-hand side, and the elliptic theory gives the second
derivatives in space, with a Hölder estimate in space. The Hölder estimate in time follows by a
comparison of second differences.

## Main results

* `IsParabolicViscositySolution.slice`: the elliptic equation at a fixed time.
* `norm_hessian_sub_le_of_time`: the second derivatives at two times.
* `exists_holderBound_spaceHessian`: the interior estimate for the second derivatives.

## References

* N. V. Krylov, *Boundedly inhomogeneous elliptic and parabolic equations*, Izv. Akad. Nauk SSSR
  Ser. Mat. 46 (1982), 487–523.
* L. Wang, *On the regularity theory of fully nonlinear parabolic equations II*, Comm. Pure Appl.
  Math. 45 (1992), 141–178.
-/

open Metric Filter Topology PDEResLib Set

noncomputable section

namespace EllipticRegularity.Parabolic

/-- The space `ℝᵈ`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ} {f u : ℝ × (𝔼 d) → ℝ}
  {U : Set (ℝ × 𝔼 d)}

/-! ### The equation at a fixed time -/

/-- **A parabolic viscosity subsolution at a fixed time.** If `∂ₜu` exists and is continuous in an
open set, then `u(t, ·)` is a subsolution of the elliptic equation with the right-hand side
`f + ∂ₜu`. -/
theorem IsParabolicViscositySub.slice (hU : IsOpen U)
    (hu : IsParabolicViscositySub (fun M y ↦ F M - f y) U u)
    (hd : ∀ z ∈ U, DifferentiableAt ℝ (fun s ↦ u (s, z.2)) z.1)
    (hc : ContinuousOn (timeDeriv u) U) (t : ℝ) :
    IsViscositySub (fun M x ↦ F M - (f (t, x) + timeDeriv u (t, x))) {x | (t, x) ∈ U}
      fun x ↦ u (t, x) := by
  refine ⟨hu.1.comp (by fun_prop) fun x hx ↦ hx, fun x₀ hx₀ φ hφ he hle ↦ ?_⟩
  dsimp only
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set a := timeDeriv u (t, x₀) with ha
  -- a neighborhood on which `∂ₜu ≥ a - ε`
  have h1 : ∀ᶠ z in 𝓝 (t, x₀), z ∈ U ∧ a - ε < timeDeriv u z :=
    (hU.eventually_mem hx₀).and ((hc.continuousAt (hU.mem_nhds hx₀)).eventually
      (lt_mem_nhds (by linarith)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hψ : ContDiffAt ℝ 2 (fun z : ℝ × 𝔼 d ↦ φ z.2 + (a - ε) * (z.1 - t)) (t, x₀) :=
    (ContDiffAt.comp (g := φ) (t, x₀) hφ contDiffAt_snd).add (by fun_prop)
  have h2 := hu.2 (t, x₀) hx₀ _ hψ (by simpa using he) (by
    have h3 : ∀ᶠ z : ℝ × 𝔼 d in 𝓝 (t, x₀), u (t, z.2) ≤ φ z.2 :=
      (continuous_snd.tendsto (t, x₀)).eventually hle
    filter_upwards [h3, ball_mem_nhds _ hr] with z hz hzr hzt
    have hzt' : z.1 ≤ t := hzt
    have h4 : ∀ s ∈ Icc z.1 t, (s, z.2) ∈ ball (t, x₀) r := fun s hs ↦ by
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hzr ⊢
      refine ⟨lt_of_le_of_lt ?_ hzr.1, hzr.2⟩
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm z.1,
        abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg (sub_nonneg.2 hzt')]
      linarith [hs.1]
    have h5 : ∀ s ∈ Icc z.1 t, DifferentiableAt ℝ (fun s ↦ u (s, z.2)) s := fun s hs ↦
      hd (s, z.2) (hball _ (h4 s hs)).1
    have h6 := (convex_Icc z.1 t).mul_sub_le_image_sub_of_le_deriv (f := fun s ↦ u (s, z.2))
      (C := a - ε) (fun s hs ↦ (h5 s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (h5 s (interior_subset hs)).differentiableWithinAt)
      (fun s hs ↦ (hball _ (h4 s (interior_subset hs))).2.le) z.1 (left_mem_Icc.2 hzt') t
      (right_mem_Icc.2 hzt') hzt'
    have h7 : u z = u (z.1, z.2) := rfl
    rw [h7]
    linarith)
  have h3 : timeDeriv (fun z : ℝ × 𝔼 d ↦ φ z.2 + (a - ε) * (z.1 - t)) (t, x₀) = a - ε := by
    have h4 : HasDerivAt (fun s ↦ φ x₀ + (a - ε) * (s - t)) ((a - ε) * 1) t :=
      (((hasDerivAt_id t).sub_const t).const_mul (a - ε)).const_add (φ x₀)
    rw [mul_one] at h4
    exact h4.deriv
  have h4 : spaceHessian (fun z : ℝ × 𝔼 d ↦ φ z.2 + (a - ε) * (z.1 - t)) (t, x₀) =
      hessian φ x₀ := by
    simp [spaceHessian]
  rw [h3, h4] at h2
  dsimp only at h2
  linarith

/-- **A parabolic viscosity solution at a fixed time** is a viscosity solution of an elliptic
equation, if `∂ₜu` exists and is continuous. -/
theorem IsParabolicViscositySolution.slice (hU : IsOpen U)
    (hu : IsParabolicViscositySolution F f U u)
    (hd : ∀ z ∈ U, DifferentiableAt ℝ (fun s ↦ u (s, z.2)) z.1)
    (hc : ContinuousOn (timeDeriv u) U) (t : ℝ) :
    IsViscositySolution F (fun x ↦ f (t, x) + timeDeriv u (t, x)) {x | (t, x) ∈ U}
      fun x ↦ u (t, x) := by
  refine ⟨hu.sub.slice hU hd hc t, isViscositySuper_of_neg ?_⟩
  have h1 : timeDeriv (fun z ↦ -u z) = fun z ↦ -timeDeriv u z := by
    ext z
    exact deriv.fun_neg
  have h2 := hu.super.neg.slice hU (fun z hz ↦ (hd z hz).neg) (by rw [h1]; exact hc.neg) t
  simp only [h1] at h2
  simpa only [neg_add] using h2

/-! ### The second derivatives at two times -/

/-- The second difference of a function whose second derivatives have the oscillation `ω`. -/
theorem abs_secondDifference_sub_le {v : (𝔼 d) → ℝ} {x h : 𝔼 d} {R r ω : ℝ}
    (hv : ContDiffOn ℝ 2 v (ball x R)) (hrR : r < R) (hh : ‖h‖ ≤ r)
    (hω : ∀ y ∈ closedBall x r,
      ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) x‖ ≤ ω) :
    |v (x + h) + v (x - h) - 2 * v x - fderiv ℝ (fderiv ℝ v) x h h| ≤ 2 * (ω * r ^ 2) := by
  have hsub : closedBall x r ⊆ ball x R := closedBall_subset_ball hrR
  have h1 := norm_sub_taylor_two_le isOpen_ball hv hsub hω (y := x + h)
    (by simpa [mem_closedBall, dist_eq_norm] using hh)
  have h2 := norm_sub_taylor_two_le isOpen_ball hv hsub hω (y := x - h)
    (by simpa [mem_closedBall, dist_eq_norm] using hh)
  rw [add_sub_cancel_left, Real.norm_eq_abs, smul_eq_mul] at h1
  rw [sub_sub_cancel_left, Real.norm_eq_abs, smul_eq_mul] at h2
  simp only [map_neg, _root_.neg_apply, neg_neg] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- **The second derivatives at two times.** Let the second derivatives in space at the times `t'`
and `t`, and the time derivative between these times, have in `B_r(x)`, `r² = t − t'`, the
oscillation `ω`. Then the second derivatives at the two times differ by at most `6 ω`. -/
theorem norm_hessian_sub_le_of_time {x : 𝔼 d} {t t' R r ω : ℝ} (hr : 0 < r) (hrR : r < R)
    (htt : t - t' = r ^ 2) (hv : ContDiffOn ℝ 2 (fun y ↦ u (t, y)) (ball x R))
    (hv' : ContDiffOn ℝ 2 (fun y ↦ u (t', y)) (ball x R))
    (hω : ∀ y ∈ closedBall x r,
      ‖spaceFDeriv (spaceFDeriv u) (t, y) - spaceFDeriv (spaceFDeriv u) (t, x)‖ ≤ ω)
    (hω' : ∀ y ∈ closedBall x r,
      ‖spaceFDeriv (spaceFDeriv u) (t', y) - spaceFDeriv (spaceFDeriv u) (t', x)‖ ≤ ω)
    (hd : ∀ s ∈ Icc t' t, ∀ y ∈ closedBall x r, DifferentiableAt ℝ (fun s ↦ u (s, y)) s)
    (hτ : ∀ s ∈ Icc t' t, ∀ y ∈ closedBall x r,
      |timeDeriv u (s, y) - timeDeriv u (s, x)| ≤ ω) :
    ‖spaceFDeriv (spaceFDeriv u) (t, x) - spaceFDeriv (spaceFDeriv u) (t', x)‖ ≤ 6 * ω := by
  have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hω x (mem_closedBall_self hr.le))
  have htt' : t' ≤ t := by linarith [pow_pos hr 2]
  have hxR : x ∈ ball x R := mem_ball_self (hr.trans hrR)
  set H := spaceFDeriv (spaceFDeriv u) (t, x) with hH
  set H' := spaceFDeriv (spaceFDeriv u) (t', x) with hH'
  have hs : ∀ a b, H a b = H b a := fun a b ↦
    (hv.contDiffAt (isOpen_ball.mem_nhds hxR)).isSymmSndFDerivAt (by simp) a b
  have hs' : ∀ a b, H' a b = H' b a := fun a b ↦
    (hv'.contDiffAt (isOpen_ball.mem_nhds hxR)).isSymmSndFDerivAt (by simp) a b
  have key : ∀ h : 𝔼 d, ‖h‖ ≤ r → |H h h - H' h h| ≤ 6 * ω * r ^ 2 := fun h hh ↦ by
    have h1 := abs_secondDifference_sub_le hv hrR hh hω
    have h2 := abs_secondDifference_sub_le hv' hrR hh hω'
    have hp : x + h ∈ closedBall x r := by simpa [mem_closedBall, dist_eq_norm] using hh
    have hm : x - h ∈ closedBall x r := by simpa [mem_closedBall, dist_eq_norm] using hh
    have hx := mem_closedBall_self (x := x) hr.le
    have h3 : ∀ s ∈ Icc t' t, HasDerivAt (fun s ↦ u (s, x + h) + u (s, x - h) - 2 * u (s, x))
        (timeDeriv u (s, x + h) + timeDeriv u (s, x - h) - 2 * timeDeriv u (s, x)) s :=
      fun s hs ↦ ((hd s hs _ hp).hasDerivAt.add (hd s hs _ hm).hasDerivAt).sub
        ((hd s hs _ hx).hasDerivAt.const_mul 2)
    have h4 := (convex_Icc t' t).norm_image_sub_le_of_norm_deriv_le (C := 2 * ω)
      (fun s hs ↦ (h3 s hs).differentiableAt) (fun s hs ↦ by
        rw [(h3 s hs).deriv, Real.norm_eq_abs]
        have h5 := abs_le.1 (hτ s hs _ hp)
        have h6 := abs_le.1 (hτ s hs _ hm)
        exact abs_le.2 ⟨by linarith, by linarith⟩) (left_mem_Icc.2 htt') (right_mem_Icc.2 htt')
    rw [Real.norm_eq_abs, Real.norm_eq_abs, htt, abs_of_nonneg (sq_nonneg r)] at h4
    change |_ - H h h| ≤ _ at h1
    change |_ - H' h h| ≤ _ at h2
    rw [abs_le] at h1 h2 h4 ⊢
    constructor <;> linarith
  have h1 : ∀ a : 𝔼 d, |(H - H') a a| ≤ 6 * ω * ‖a‖ ^ 2 := fun a ↦ by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have ha0 := norm_pos_iff.2 ha
    have h2 := key ((r * ‖a‖⁻¹) • a) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ ha0.ne',
        mul_one])
    simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h2
    rw [← mul_sub, ← mul_sub, ← mul_assoc, abs_mul, abs_of_nonneg (by positivity)] at h2
    rw [_root_.sub_apply, _root_.sub_apply]
    calc |H a a - H' a a|
        = r * ‖a‖⁻¹ * (r * ‖a‖⁻¹) * |H a a - H' a a| * (‖a‖ ^ 2 / r ^ 2) := by field_simp
      _ ≤ 6 * ω * r ^ 2 * (‖a‖ ^ 2 / r ^ 2) := by gcongr
      _ = _ := by field_simp
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun a b ↦ ?_
  exact abs_apply_le_of_abs_apply_self_le (fun a b ↦ by
    simp only [_root_.sub_apply, hs a b, hs' a b]) h1 a b

/-! ### The interior estimate -/

/-- **The second derivatives at a fixed time.** In a ball of radius `1/8` around every point the
second derivatives in space exist, and they satisfy the elliptic Hölder estimate and the equation.
-/
theorem exists_holderBound_slice (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (f u : ℝ × (𝔼 d) → ℝ) (M N : ℝ), IsParabolicLipschitzData lam Lam F f u M N →
      ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F → 0 < M → |F 0| ≤ N →
      (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |f z| ≤ N) →
      (∀ z ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2),
        DifferentiableAt ℝ (fun t ↦ u (t, z.2)) z.1) ∧
      ParabolicHolderBound α (C * (M + N)) (timeDeriv u)
        (Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2)) ∧
      ∀ t ∈ Ioo (-(1 / 2) : ℝ) 0, ∀ x ∈ ball (0 : 𝔼 d) (1 / 4),
        ContDiffOn ℝ 2 (fun y ↦ u (t, y)) (ball x (1 / 8)) ∧
        HolderBound α (C * (M + N)) (fun y ↦ spaceFDeriv (spaceFDeriv u) (t, y)) (ball x (1 / 8)) ∧
        F (spaceHessian u (t, x)) - timeDeriv u (t, x) = f (t, x) := by
  obtain ⟨α₁, C₁, hα₁, hC₁, htime⟩ := exists_holderBound_timeDeriv (d := d) hd hl hlL
  obtain ⟨α₀, hα₀, hα₀1, hell⟩ := exists_holderBound_fderiv_fderiv_ball d hd hl hlL
  have hα : 0 < min (α₀ / 2) α₁ := lt_min (by linarith) hα₁
  have hαα : min (α₀ / 2) α₁ < α₀ := (min_le_left _ _).trans_lt (by linarith)
  set α := min (α₀ / 2) α₁
  obtain ⟨C₂, hC₂, hell⟩ := hell α hα hαα (1 / 4) (by norm_num) (by norm_num)
  refine ⟨α, C₁ + C₂ * (1 + C₁), hα, hαα.trans hα₀1, by positivity,
    fun F f u M N h hconc hM hF0 hfN ↦ ?_⟩
  have hN := h.nonneg
  obtain ⟨hdiff, hτ⟩ := htime α hα (min_le_right _ _) F f u M N h
  have hle : C₁ * (M + N) ≤ (C₁ + C₂ * (1 + C₁)) * (M + N) := by
    gcongr
    have : 0 ≤ C₂ * (1 + C₁) := by positivity
    linarith
  refine ⟨hdiff, hτ.mono subset_rfl hle, fun t ht x hx ↦ ?_⟩
  set U : Set (ℝ × 𝔼 d) := Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2) with hU
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_ball
  have hUc : U ⊆ cylinder 0 1 := by
    rw [← pastBox_one]
    refine prod_mono (fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩) (ball_subset_ball (by norm_num))
  have hBU : ∀ y ∈ ball x (1 / 4), (t, y) ∈ U := fun y hy ↦ by
    refine ⟨ht, ?_⟩
    rw [mem_ball] at hx hy ⊢
    linarith [dist_triangle y x 0]
  have hdistU : ∀ y y' : 𝔼 d, parabolicDist (t, y) (t, y') = dist y y' := fun y y' ↦ by
    simp [parabolicDist]
  have hτc : ContinuousOn (timeDeriv u) U := LocParabolicHolderOn.continuousOn
    (HolderBound.locHolderOn (X := ParabolicSpace (𝔼 d)) hτ hUo) hα
  have hsol := (h.solution.mono hUc).slice hUo hdiff hτc t
  have hg : HolderBound α (N + C₁ * (M + N)) (fun y ↦ f (t, y) + timeDeriv u (t, y))
      (ball x (1 / 4)) := by
    refine HolderBound.add ⟨hN, fun y hy ↦ hfN _ (hUc (hBU y hy)), fun y hy y' hy' ↦ ?_⟩
      ⟨hτ.nonneg, fun y hy ↦ hτ.norm_le _ (hBU y hy), fun y hy y' hy' ↦ ?_⟩
    · refine (h.lipschitz _ (hUc (hBU y hy)) _ (hUc (hBU y' hy'))).trans ?_
      have h1 : ‖((t, y) : ℝ × 𝔼 d) - (t, y')‖ = dist y y' := by
        simp [Prod.norm_def, dist_eq_norm]
      have h2 : dist y y' ≤ 1 := by
        rw [mem_ball] at hy hy'
        linarith [dist_triangle_right y y' x]
      rw [h1]
      gcongr
      exact Real.self_le_rpow_of_le_one dist_nonneg h2 (by linarith)
    · have h1 := hτ.norm_sub_le _ (hBU y hy) _ (hBU y' hy')
      change _ ≤ _ * parabolicDist (t, y) (t, y') ^ α at h1
      rwa [hdistU] at h1
  have hNN : N ≤ N + C₁ * (M + N) := le_add_of_nonneg_right hτ.nonneg
  obtain ⟨h1, h2⟩ := hell F _ _ M (N + C₁ * (M + N)) x h.elliptic hconc hM (hF0.trans hNN)
    (hsol.mono hBU) hg fun y hy ↦ h.bound _ (hUc (hBU y hy))
  rw [show (1 / 4 / 2 : ℝ) = 1 / 8 by norm_num] at h1 h2
  refine ⟨h1, h2.mono subset_rfl ?_, ?_⟩
  · have h3 : 0 ≤ C₁ * (M + N) := hτ.nonneg
    calc C₂ * (M + (N + C₁ * (M + N))) = C₂ * (1 + C₁) * (M + N) := by ring
      _ ≤ _ := by linarith
  · have hat : ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x :=
      h1.contDiffAt (ball_mem_nhds x (by norm_num))
    have hxU := hBU x (mem_ball_self (by norm_num))
    have h3 := hsol.sub.2 x hxU _ hat rfl (Eventually.of_forall fun _ ↦ le_rfl)
    have h4 := hsol.super.2 x hxU _ hat rfl (Eventually.of_forall fun _ ↦ le_rfl)
    change F (hessian (fun y ↦ u (t, y)) x) - timeDeriv u (t, x) = f (t, x)
    dsimp only at h3 h4
    linarith

/-- **The interior `C^{2,α}` estimate for concave fully nonlinear parabolic equations.** Let `u` be
a viscosity solution of `F(D²u) − ∂ₜu = f` in the unit cylinder with `|u| ≤ M`, where `F` is
uniformly elliptic and concave with `|F(0)| ≤ N`, and `|f|` and the Lipschitz constant of `f` are at
most `N`. Then in `(−1/2, 0) × B_{1/4}` the second derivatives in space exist, the equation holds
in the classical sense, and the bound and the Hölder constant of the second derivatives for the
parabolic distance are at most `C (M + N)`. The constants `α` and `C` depend only on `d`, `λ`, `Λ`.
-/
theorem exists_holderBound_spaceHessian (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (f u : ℝ × (𝔼 d) → ℝ) (M N : ℝ), IsParabolicLipschitzData lam Lam F f u M N →
      ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F → 0 < M → |F 0| ≤ N →
      (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |f z| ≤ N) →
      (∀ z ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4),
        ContDiffAt ℝ 2 (fun y ↦ u (z.1, y)) z.2 ∧
        DifferentiableAt ℝ (fun t ↦ u (t, z.2)) z.1 ∧
        F (spaceHessian u z) - timeDeriv u z = f z) ∧
      ParabolicHolderBound α (C * (M + N)) (spaceFDeriv (spaceFDeriv u))
        (Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4)) := by
  obtain ⟨α, C, hα, hα1, hC, hslice⟩ := exists_holderBound_slice (d := d) hd hl hlL
  refine ⟨α, C + 7 * C + 2 * C * ((1 / 16) ^ α)⁻¹, hα, hα1, by positivity,
    fun F f u M N h hconc hM hF0 hfN ↦ ?_⟩
  have hN := h.nonneg
  obtain ⟨hdiff, hτ, hsl⟩ := hslice F f u M N h hconc hM hF0 hfN
  have hsub : ball (0 : 𝔼 d) (1 / 4) ⊆ ball 0 (1 / 2) := ball_subset_ball (by norm_num)
  refine ⟨fun z hz ↦ ⟨(hsl z.1 hz.1 z.2 hz.2).1.contDiffAt (ball_mem_nhds _ (by norm_num)),
    hdiff z ⟨hz.1, hsub hz.2⟩, (hsl z.1 hz.1 z.2 hz.2).2.2⟩, ?_⟩
  set K := C * (M + N) with hK
  have hK0 : 0 ≤ K := by positivity
  -- the comparison of two times
  have htime : ∀ x ∈ ball (0 : 𝔼 d) (1 / 4), ∀ t ∈ Ioo (-(1 / 2) : ℝ) 0,
      ∀ t' ∈ Ioo (-(1 / 2) : ℝ) 0, t' ≤ t → √|t - t'| < 1 / 16 →
      ‖spaceFDeriv (spaceFDeriv u) (t, x) - spaceFDeriv (spaceFDeriv u) (t', x)‖ ≤
        6 * (K * √|t - t'| ^ α) := by
    intro x hx t ht t' ht' htt hr
    rcases eq_or_lt_of_le htt with rfl | htt
    · have h1 : spaceFDeriv (spaceFDeriv u) (t', x) - spaceFDeriv (spaceFDeriv u) (t', x) = 0 := by
        ext
        simp
      rw [h1]
      exact ContinuousLinearMap.opNorm_zero.trans_le (by positivity)
    have hr0 : 0 < √|t - t'| := Real.sqrt_pos.2 (abs_pos.2 (sub_pos.2 htt).ne')
    have hrs : t - t' = √|t - t'| ^ 2 := by
      rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos (sub_pos.2 htt)]
    set r := √|t - t'|
    have hcl : closedBall x r ⊆ ball x (1 / 8) := closedBall_subset_ball (by linarith)
    have hx8 : x ∈ ball x (1 / 8) := mem_ball_self (by norm_num)
    have hosc : ∀ s ∈ Ioo (-(1 / 2) : ℝ) 0, ∀ y ∈ closedBall x r,
        ‖spaceFDeriv (spaceFDeriv u) (s, y) - spaceFDeriv (spaceFDeriv u) (s, x)‖ ≤ K * r ^ α :=
      fun s hs y hy ↦ ((hsl s hs x hx).2.1.norm_sub_le y (hcl hy) x hx8).trans (by
        gcongr
        exact mem_closedBall.1 hy)
    have hmem : ∀ s ∈ Icc t' t, ∀ y ∈ closedBall x r,
        (s, y) ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2) := fun s hs y hy ↦ by
      refine ⟨⟨ht'.1.trans_le hs.1, hs.2.trans_lt ht.2⟩, ?_⟩
      have h1 := hcl hy
      rw [mem_ball] at hx h1 ⊢
      linarith [dist_triangle y x 0]
    refine norm_hessian_sub_le_of_time hr0 (by linarith : r < 1 / 8) hrs (hsl t ht x hx).1
      (hsl t' ht' x hx).1 (hosc t ht) (hosc t' ht') (fun s hs y hy ↦ hdiff _ (hmem s hs y hy))
      fun s hs y hy ↦ ?_
    have h1 := hτ.norm_sub_le _ (hmem s hs y hy) _ (hmem s hs x (mem_closedBall_self hr0.le))
    refine h1.trans ?_
    change K * parabolicDist (s, y) (s, x) ^ α ≤ _
    have h2 : parabolicDist (s, y) (s, x) = dist y x := by simp [parabolicDist]
    rw [h2]
    gcongr
    exact mem_closedBall.1 hy
  have hfin := parabolicHolderBound_of_local (g := spaceFDeriv (spaceFDeriv u))
    (S := Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4)) (K := 7 * K) (ρ := 1 / 16) hα.le hK0
    (by positivity) (by norm_num) (fun z hz ↦ (hsl z.1 hz.1 z.2 hz.2).2.1.norm_le z.2
      (mem_ball_self (by norm_num))) fun z hz w hw hzw ↦ by
    have h1 : √|z.1 - w.1| ≤ parabolicDist z w := le_max_left _ _
    have h2 : dist z.2 w.2 ≤ parabolicDist z w := le_max_right _ _
    have h3 : ‖spaceFDeriv (spaceFDeriv u) (z.1, z.2) - spaceFDeriv (spaceFDeriv u) (w.1, z.2)‖ ≤
        6 * (K * √|z.1 - w.1| ^ α) := by
      rcases le_total w.1 z.1 with h4 | h4
      · exact htime z.2 hz.2 _ hz.1 _ hw.1 h4 (h1.trans_lt hzw)
      · have h5 := htime z.2 hz.2 _ hw.1 _ hz.1 h4 (by
          rw [abs_sub_comm]
          exact h1.trans_lt hzw)
        rw [abs_sub_comm] at h5
        exact (norm_sub_rev _ _).trans_le h5
    have h4 := (hsl w.1 hw.1 z.2 hz.2).2.1.norm_sub_le z.2 (mem_ball_self (by norm_num)) w.2 (by
      rw [mem_ball, dist_comm]
      linarith)
    have h5 : K * √|z.1 - w.1| ^ α ≤ K * parabolicDist z w ^ α := by gcongr
    have h6 : K * dist z.2 w.2 ^ α ≤ K * parabolicDist z w ^ α := by gcongr
    refine (norm_sub_le_norm_sub_add_norm_sub _ (spaceFDeriv (spaceFDeriv u) (w.1, z.2)) _).trans ?_
    linarith
  refine hfin.mono subset_rfl (le_of_eq ?_)
  rw [hK]
  ring

end EllipticRegularity.Parabolic
