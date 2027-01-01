import PDEResLib.EllipticRegularity.Foundations.Mechanisms.DifferenceBootstrap
import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.Difference
import PDEResLib.EllipticRegularity.Elliptic.Viscosity.KrylovSafonov
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBoundPatching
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
* `exists_holder_increment`, `exists_holder_increment_of_isLipschitzData`: the Hölder estimate for
  the increments of a solution.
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
  simpa only [one_pow, mul_one, one_mul, inv_one, one_smul, add_comm h] using
    IsViscositySub.comp_affine hu h one_pos one_pos

/-- Translates of viscosity supersolutions. -/
theorem IsViscositySuper.comp_add_right (hu : IsViscositySuper (fun M x ↦ F M - f x) Ω u) (h : E) :
    IsViscositySuper (fun M x ↦ F M - f (x + h)) ((· + h) ⁻¹' Ω) fun x ↦ u (x + h) := by
  refine isViscositySuper_iff_neg.2 ?_
  simpa only [neg_sub, sub_neg_eq_add, neg_add_eq_sub] using
    hu.neg.comp_add_right (F := fun M ↦ -F (-M)) (f := fun x ↦ -f x) h

/-- A bounded function on a set `s` of finite measure satisfies `‖f‖_{L^p(s)} ≤ μ(s)^{1/p} N`. -/
theorem eLpNorm_restrict_le_of_forall_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (hμ : μ s ≠ ⊤) {g : X → ℝ}
    (hg : AEStronglyMeasurable g (μ.restrict s)) (p : ℕ) {N : ℝ} (h : ∀ x ∈ s, |g x| ≤ N) :
    eLpNorm g p (μ.restrict s) ≤ ENNReal.ofReal ((μ s).toReal ^ (p : ℝ)⁻¹ * N) := by
  refine (eLpNorm_le_of_ae_bound (C := N) hg ((ae_restrict_iff' hs).2 (ae_of_all _ h))).trans_eq ?_
  rw [Measure.restrict_apply_univ, ENNReal.toReal_natCast, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hμ]

/-- A bound `a ≤ K D^α` for `D < ρ` and a bound `a ≤ B` give a bound by a multiple of `D^α` for all
`D ≥ 0`. -/
theorem le_add_mul_rpow_of_lt_imp_le {a B K D ρ α : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (ha : a ≤ B) (h : D < ρ → a ≤ K * D ^ α) :
    a ≤ (K + B * (ρ ^ α)⁻¹) * D ^ α := by
  have hDα : 0 ≤ D ^ α := by positivity
  have h1 : 0 ≤ B * (ρ ^ α)⁻¹ := by positivity
  rcases lt_or_ge D ρ with h2 | h2
  · exact (h h2).trans (by gcongr; linarith)
  · have h3 : 1 ≤ (ρ ^ α)⁻¹ * D ^ α := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hρ.le h2 hα
    nlinarith [mul_le_mul_of_nonneg_left h3 hB, mul_nonneg hK hDα]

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
  obtain ⟨V, hV⟩ : ∃ V, V = (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ^ (d : ℝ)⁻¹ :=
    ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  refine ⟨α₀, C * (1 + V), hα₀, by positivity,
    fun α hα hαα u f z R M N hR hN hsub hsup hf hM hfN x hx y hy ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (mem_ball_self hR))
  have hmap := mapsTo_affine_ball z hR
  have hf' : ContinuousOn (fun a ↦ R ^ 2 * f (z + R • a))
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    continuousOn_const.mul (hf.comp (by fun_prop) hmap)
  have h2 := eLpNorm_restrict_le_of_forall_abs_le (μ := volume) measurableSet_ball
    measure_ball_lt_top.ne
    (hf'.aestronglyMeasurable measurableSet_ball) d (N := R ^ 2 * N) fun a ha ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      gcongr
      exact hfN _ (hmap ha)
  have ht1 : ‖x - y‖ / R ≤ 1 := by
    rw [div_le_one hR, ← dist_eq_norm]
    linarith [dist_triangle_right x y z, mem_ball.1 hx, mem_ball.1 hy]
  obtain ⟨x, hx', rfl⟩ := exists_mem_ball_affine_eq hR (ρ := 1 / 2)
    (by rwa [mul_one_div] : x ∈ ball z (R * (1 / 2)))
  obtain ⟨y, hy', rfl⟩ := exists_mem_ball_affine_eq hR (ρ := 1 / 2)
    (by rwa [mul_one_div] : y ∈ ball z (R * (1 / 2)))
  have hdist : ‖z + R • x - (z + R • y)‖ / R = dist x y := by
    rw [norm_add_smul_sub_add_smul z hR.le, mul_div_cancel_left₀ _ hR.ne', dist_eq_norm]
  rw [hdist] at ht1 ⊢
  have h4 := (hmain _ _ (hsub.rescale hR) (hsup.rescale hR) hf' M (fun a ha ↦ hM _ (hmap ha))
    x hx' y hy').trans (mul_le_mul' le_rfl (add_le_add le_rfl h2))
  rw [← hV, ← ENNReal.ofReal_add hM0 (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have h5 := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg ht1 hα.le hαα
  have h6 : M + V * (R ^ 2 * N) ≤ (1 + V) * (M + R ^ 2 * N) := by
    have : 0 ≤ V * M := by positivity
    have : 0 ≤ R ^ 2 * N := by positivity
    linarith
  calc _ ≤ C * dist x y ^ α₀ * (M + V * (R ^ 2 * N)) := h4
    _ ≤ C * dist x y ^ α * ((1 + V) * (M + R ^ 2 * N)) := by gcongr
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
  have hsub : ball y ρ ⊆ (· + h) ⁻¹' Ω := fun x hx ↦ hyh (by rwa [mem_ball, dist_add_right])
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
  refine (LipschitzOnWith.of_dist_le' (K := N) fun x hx y hy ↦ ?_).continuousOn
  rw [Real.dist_eq, dist_eq_norm]
  exact h.lipschitz x hx y hy

/-- **The Hölder estimate for the increments**, for the data of the interior estimates. The ball
`B_ρ(y)` and its translate by `h` lie in the unit ball if `‖y‖ + ‖h‖ + ρ ≤ 1`. -/
theorem exists_holder_increment_of_isLipschitzData (d : ℕ) (hd : 0 < d) {lam Lam : ℝ}
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α, 0 < α → α ≤ α₀ → ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (M N : ℝ), IsLipschitzData lam Lam F f u M N →
      ∀ (y h k : EuclideanSpace ℝ (Fin d)) (ρ A : ℝ), 0 < ρ → ‖y‖ + ‖h‖ + ρ ≤ 1 →
      (∀ x ∈ ball y ρ, |u (x + h) - u x| ≤ A) → ‖k‖ < ρ / 2 →
        |u (y + h + k) - u (y + h) - u (y + k) + u y| ≤ C * (‖k‖ / ρ) ^ α * (A + N * ‖h‖) := by
  obtain ⟨α₀, C, hα₀, hC, hinc⟩ := exists_holder_increment d hd hl hlL
  refine ⟨α₀, C, hα₀, hC, fun α hα hαα F f u M N hdata y h k ρ A hρ hy hA hk ↦ ?_⟩
  have hN := hdata.nonneg
  have h1 : ball y ρ ⊆ ball 0 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith [norm_nonneg h])
  have h2 : ball (y + h) ρ ⊆ ball 0 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith [norm_add_le y h])
  refine (hinc α hα hαα F u f _ y h ρ A (N * ‖h‖) hdata.elliptic hdata.solution hdata.continuousOn
    hρ (by positivity) h1 h2 hA (fun x hx ↦ ?_) k hk).trans ?_
  · simpa using hdata.lipschitz (x + h) (h2 (by rwa [mem_ball, dist_add_right])) x (h1 hx)
  · gcongr _ * (_ + ?_)
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ hρ.le (by linarith [norm_nonneg y, norm_nonneg h]))

/-- The second differences of a solution satisfy the assumptions of the bootstrap argument. -/
theorem exists_secondDifferenceData (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (f u : EuclideanSpace ℝ (Fin d) → ℝ) (M N : ℝ), IsLipschitzData lam Lam F f u M N →
      SecondDifferenceData α α C u (· + ·) (ball (0 : EuclideanSpace ℝ (Fin d))) M N := by
  obtain ⟨α, C, hα, hC, hinc⟩ := exists_holder_increment_of_isLipschitzData d hd hl hlL
  refine ⟨α, C * 2 ^ α, hα, by positivity, fun F f u M N hdata ↦
    { nonneg := hdata.nonneg
      mono := fun r s _ hrs _ ↦ ball_subset_ball hrs
      shift_mem := fun r s _ _ x hx h hh ↦ by
        rw [mem_ball_zero_iff] at hx ⊢
        linarith [norm_add_le x h]
      shift_shift := fun x h ↦ by rw [two_smul, add_assoc]
      bound := hdata.bound
      second := fun r s hr hrs hs x hx h k hh hk A hA hAu ↦ ?_ }⟩
  have hsr : 0 < s - r := by linarith
  rw [mem_ball_zero_iff] at hx
  refine (hinc α hα le_rfl F f u M N hdata x h k ((s - r) / 2) A (by linarith) (by linarith)
    (fun y hy ↦ hAu y (ball_subset_ball' (by rw [dist_zero_right]; linarith) hy))
    (by linarith)).trans_eq ?_
  rw [Real.div_rpow (norm_nonneg k) (by linarith), Real.div_rpow hsr.le two_pos.le,
    Real.rpow_neg hsr.le]
  field_simp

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
  have h1 := le_add_mul_rpow_of_lt_imp_le (a := |u (x + h) - u x|) (B := 2 * (M + N))
    (K := C * (M + N)) zero_le_one hg (norm_nonneg h) (by positivity) (by positivity)
    (by linarith [abs_sub (u (x + h)) (u x), hdata.bound _ (h34 hx), hdata.bound _ (h34 hxh)])
    fun hh ↦ by simpa using hboot u _ _ M N (hdiff F f u M N hdata) x hx h h0 hh
  rw [Real.rpow_one, Real.rpow_one] at h1
  exact h1.trans_eq (by ring)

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
  obtain ⟨α₀, C₁, hα₀, hC₁, hinc⟩ := exists_holder_increment_of_isLipschitzData d hd hl hlL
  obtain ⟨C, hC, hlip⟩ := exists_abs_sub_le_of_isLipschitzData d hd hl hlL
  set α := min α₀ (1 / 2) with hα
  have hα0 : 0 < α := by positivity
  set K := C₁ * ((1 / 8 : ℝ) ^ α)⁻¹ * (C + 1) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨α, (1 + 2 * ((1 / 16 : ℝ) ^ α)⁻¹) * (C + K), hα0,
    (min_le_right _ _).trans_lt (by norm_num), by positivity, fun F f u M N hdata ↦ ?_⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hdata.bound 0 (mem_ball_self one_pos))
  have hN := hdata.nonneg
  have hinc1 := hlip F f u M N hdata
  have hL : LipschitzOnWith (C * (M + N)).toNNReal u (ball 0 (1 / 2)) :=
    LipschitzOnWith.of_dist_le' fun x hx y hy ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      have h12 : ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆ ball 0 (3 / 4) :=
        ball_subset_ball (by norm_num)
      simpa using hinc1 y (h12 hy) (x - y) (by simpa using h12 hx)
  obtain ⟨p, hp, hpp⟩ := exists_hasFDerivAt_of_mixed_difference (K := K * (M + N)) hα0
    (by norm_num : (0 : ℝ) < 1 / 16) (by positivity) isOpen_ball hL (by
      intro y hy h k hh hk
      rw [mem_ball_zero_iff] at hy
      refine (hinc α hα0 (min_le_left _ _) F f u M N hdata y h k (1 / 8) (C * (M + N) * ‖h‖)
        (by norm_num) (by linarith) (fun x hx ↦ ?_) (by linarith)).trans ?_
      · have hx' : ‖x‖ < 5 / 8 := by linarith [norm_le_norm_sub_add x y, mem_ball_iff_norm.1 hx]
        exact hinc1 x (mem_ball_zero_iff.2 (by linarith)) h
          (mem_ball_zero_iff.2 (by linarith [norm_add_le x h]))
      · have h1 : C * (M + N) * ‖h‖ + N * ‖h‖ ≤ (C + 1) * (M + N) * ‖h‖ := by
          linarith [mul_nonneg hM (norm_nonneg h)]
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
        rw [Real.div_rpow (norm_nonneg _) (by norm_num), hK]
        ring)
  rw [Real.coe_toNNReal _ (by positivity)] at hp
  refine ⟨fun y hy ↦ (hp y hy).1.differentiableAt.differentiableWithinAt, ?_⟩
  rw [mul_assoc]
  refine (holderBound_of_local (f := p) (by norm_num) hα0 (by positivity)
    (fun y hy ↦ (hp y hy).2.trans ?_) fun y hy y' hy' hyy ↦ ?_).congr
    fun y hy ↦ (hp y hy).1.fderiv
  · gcongr
    exact le_add_of_nonneg_right hK0.le
  · rw [dist_eq_norm] at hyy ⊢
    refine (hpp y hy y' hy' hyy).trans ?_
    gcongr
    exact le_add_of_nonneg_left hC.le

end EllipticRegularity
