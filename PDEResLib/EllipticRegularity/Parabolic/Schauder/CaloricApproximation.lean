import PDEResLib.EllipticRegularity.Parabolic.Schauder.Caloric
import PDEResLib.EllipticRegularity.Parabolic.Schauder.ClassicalSolutions
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Interpolation
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Polynomials
import PDEResLib.Toolkit.Calculus.Differentiation.DerivativeInterpolation

/-!
# Taylor polynomials of solutions with constant coefficients

A smooth solution of `∂ₜv = tr(A₀ D²v)` on a backward cylinder `Q_r(z)` with `|v| ≤ N` differs on
the cylinder `Q_{θr}(z)` from its Taylor polynomial of parabolic degree two by at most `C N θ³`. The
derivatives are bounded by iterating the interior gradient bound.

## Main results

* `exists_derivative_bounds_of_isCaloric`: bounds of `Dv`, `D²v` and `∂ₜv` on smaller cylinders.
* `exists_oscillation_le_of_isCaloric`: `|v(y) − v(z)| ≤ C N θ` for `y ∈ Q_{θr}(z)`.
* `exists_hessian_oscillation_le_of_isCaloric`: the same for `D²v`.
* `IsC21On.abs_sub_parabPoly_le`: the Taylor polynomial of parabolic degree two of a function of
  class `C^{2,1}`, with the oscillations of `D²u` and `∂ₜu`.
* `exists_parabPoly_approx_of_isCaloric`: the approximation by polynomials.
-/

open Set Filter Metric Module
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A₀ : E →L[ℝ] E} {v : ℝ × E → ℝ} {U : Set (ℝ × E)}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A bound of the norm of the difference of two bilinear forms by the values. -/
theorem norm_sub_le_of_forall_apply [NormedSpace ℝ E] {L B : E →L[ℝ] E →L[ℝ] ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ b a, |L b a - B b a| ≤ C * ‖b‖ * ‖a‖) : ‖L - B‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound₂ _ hC h

/-- The second differential of the directional derivatives. -/
theorem IsCaloric.spaceFDeriv_spaceFDeriv_apply_apply (h : IsCaloric A₀ v U) (hU : IsOpen U)
    {y : ℝ × E} (hy : y ∈ U) (a b : E) :
    spaceFDeriv (fun z ↦ spaceFDeriv v z a) y b = spaceFDeriv (spaceFDeriv v) y b a := by
  have h2 := (contDiffAt_slice (contDiffAt_spaceFDeriv (m := 1) (h.contDiffAt hU hy 2)
    (by norm_num))).differentiableAt one_ne_zero
  have h3 := (h2.hasFDerivAt.clm_apply (hasFDerivAt_const a y.2)).fderiv
  change fderiv ℝ (fun x ↦ spaceFDeriv v (y.1, x) a) y.2 b = _
  rw [h3]
  simp [spaceFDeriv]

/-- **The interior gradient bound on a smaller cylinder**: if `|v| ≤ N` on `Q_r(z)`, then
`|Dv| ≤ C N/r` on `Q_{r/2}(z)`. -/
theorem exists_abs_spaceFDeriv_le_cylinder_of_isCaloric {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A₀ : E →L[ℝ] E), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (U : Set (ℝ × E)) (v : ℝ × E → ℝ) (z : ℝ × E) (r N : ℝ), IsOpen U → IsCaloric A₀ v U →
      0 < r → cylinder z r ⊆ U → (∀ y ∈ cylinder z r, |v y| ≤ N) →
      ∀ y ∈ cylinder z (r / 2), ∀ e, |spaceFDeriv v y e| ≤ C * N / r * ‖e‖ := by
  obtain ⟨C, hC, h⟩ := exists_abs_spaceFDeriv_le_of_isCaloric (E := E) hlam hLam
  refine ⟨2 * C, by positivity, fun A₀ hlow hup U v z r N hU hv hr hsub hN y hy e ↦ ?_⟩
  have h1 : Icc (y.1 - (r / 2) ^ 2) y.1 ×ˢ closedBall y.2 (r / 2) ⊆ cylinder z r := by
    refine prod_mono (fun t ht ↦ ⟨?_, ht.2.trans hy.1.2⟩) (closedBall_subset_ball' ?_)
    · nlinarith [hy.1.1, ht.1, sq_pos_of_pos hr]
    · linarith [mem_ball.1 hy.2]
  refine (h A₀ hlow hup U v y (r / 2) N hU hv (half_pos hr) (h1.trans hsub)
    (fun w hw ↦ hN w (h1 hw)) e).trans_eq ?_
  field_simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The distance in time from the center of a backward cylinder. -/
theorem abs_sub_le_of_mem_cylinder {z y : ℝ × E} {r : ℝ} (hy : y ∈ cylinder z r) :
    |y.1 - z.1| ≤ r ^ 2 :=
  abs_le.2 ⟨by linarith [hy.1.1], by linarith [hy.1.2, sq_nonneg r]⟩

/-- Solutions are of class `C^{2,1}`. -/
theorem IsCaloric.isC21On (h : IsCaloric A₀ v U) (hU : IsOpen U) : IsC21On v U :=
  (h.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)).isC21On hU

/-- **Bounds of the derivatives.** If `|v| ≤ N` on `Q_r(z)`, then `|Dv| ≤ C N/r` on `Q_{r/2}(z)`,
and `|D²v|` and `|∂ₜv|` are at most `C N/r²` on `Q_{r/4}(z)`. -/
theorem exists_derivative_bounds_of_isCaloric {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A₀ : E →L[ℝ] E), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (U : Set (ℝ × E)) (v : ℝ × E → ℝ) (z : ℝ × E) (r N : ℝ), IsOpen U → IsCaloric A₀ v U →
      0 < r → cylinder z r ⊆ U → (∀ y ∈ cylinder z r, |v y| ≤ N) →
      (∀ y ∈ cylinder z (r / 2), ‖spaceFDeriv v y‖ ≤ C * N / r) ∧
      ∀ y ∈ cylinder z (r / 4), ‖spaceFDeriv (spaceFDeriv v) y‖ ≤ C * N / r ^ 2 ∧
        |timeDeriv v y| ≤ C * N / r ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_abs_spaceFDeriv_le_cylinder_of_isCaloric (E := E) hlam hLam
  set n : ℝ := ((finrank ℝ E : ℕ) : ℝ)
  refine ⟨C + 2 * C ^ 2 + n * (Lam * (2 * C ^ 2)), by positivity,
    fun A₀ hlow hup U v z r N hU hv hr hsub hN ↦ ?_⟩
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN z (mem_cylinder_self z hr))
  have hc : 0 ≤ n * (Lam * (2 * C ^ 2)) := by positivity
  have hs2 : cylinder z (r / 2) ⊆ cylinder z r :=
    cylinder_subset_cylinder z (by positivity) (by linarith)
  have h1 := h A₀ hlow hup U v z r N hU hv hr hsub hN
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) (h1 y hy)).trans ?_
    gcongr
    nlinarith
  have hyU : y ∈ U := hsub (cylinder_subset_cylinder z (by positivity) (by linarith) hy)
  have h2 : ‖spaceFDeriv (spaceFDeriv v) y‖ ≤ 2 * C ^ 2 * N / r ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun b a ↦ ?_
    have h3 := h A₀ hlow hup U _ z (r / 2) (C * N / r * ‖a‖) hU (hv.spaceFDeriv_apply hU a)
      (half_pos hr) (hs2.trans hsub) (fun w hw ↦ h1 w hw a) y
      (by rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num]) b
    rw [hv.spaceFDeriv_spaceFDeriv_apply_apply hU hyU] at h3
    refine h3.trans_eq ?_
    field_simp
  refine ⟨h2.trans ?_, ?_⟩
  · gcongr
    linarith
  rw [hv.timeDeriv_eq y hyU]
  calc _ ≤ n * (‖A₀‖ * ‖spaceFDeriv (spaceFDeriv v) y‖) := abs_hessianTrace_le _ _
    _ ≤ n * (Lam * (2 * C ^ 2 * N / r ^ 2)) := by gcongr
    _ = n * (Lam * (2 * C ^ 2)) * N / r ^ 2 := by ring
    _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

/-- **The oscillation of solutions**: if `|v| ≤ N` on `Q_r(z)`, then `|v(y) − v(z)| ≤ C N θ` for
`y ∈ Q_{θr}(z)`, `θ ≤ 1/4`. -/
theorem exists_oscillation_le_of_isCaloric {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ} (hLam : 0 ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A₀ : E →L[ℝ] E), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (U : Set (ℝ × E)) (v : ℝ × E → ℝ) (z : ℝ × E) (r N θ : ℝ), IsOpen U → IsCaloric A₀ v U →
      0 < r → cylinder z r ⊆ U → (∀ y ∈ cylinder z r, |v y| ≤ N) → 0 < θ → θ ≤ 1 / 4 →
      ∀ y ∈ cylinder z (θ * r), |v y - v z| ≤ C * N * θ := by
  obtain ⟨C, hC, h⟩ := exists_derivative_bounds_of_isCaloric (E := E) hlam hLam
  refine ⟨2 * C, by positivity, fun A₀ hlow hup U v z r N θ hU hv hr hsub hN hθ hθ1 y hy ↦ ?_⟩
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN z (mem_cylinder_self z hr))
  obtain ⟨h1, h2⟩ := h A₀ hlow hup U v z r N hU hv hr hsub hN
  have hs4 : cylinder z (θ * r) ⊆ cylinder z (r / 4) :=
    cylinder_subset_cylinder z (by positivity) (by nlinarith)
  have h3 := (hv.isC21On hU).norm_sub_le (convex_Ioc _ _) (convex_ball _ _)
    ((cylinder_subset_cylinder z (by positivity) (by nlinarith)).trans hsub)
    (fun w hw ↦ h1 w (cylinder_subset_cylinder z (by positivity) (by nlinarith) hw))
    (fun w hw ↦ (h2 w (hs4 hw)).2) hy (mem_cylinder_self z (by positivity))
  refine h3.trans ((add_le_add (mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_cylinder hy)
    (by positivity)) (mul_le_mul_of_nonneg_left (mem_ball.1 hy.2).le (by positivity))).trans ?_)
  have e1 : C * N / r ^ 2 * (θ * r) ^ 2 = C * N * θ * θ := by field_simp
  have e2 : C * N / r * (θ * r) = C * N * θ := by field_simp
  have e3 : C * N * θ * θ ≤ C * N * θ * 1 := by
    gcongr
    linarith
  rw [e1, e2]
  linarith

/-- **The oscillation of the second differential**: if `|v| ≤ N` on `Q_r(z)`, then
`|D²v(y) − D²v(z)| ≤ C N θ/r²` for `y ∈ Q_{θr}(z)`, `θ ≤ 1/16`. -/
theorem exists_hessian_oscillation_le_of_isCaloric {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A₀ : E →L[ℝ] E), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (U : Set (ℝ × E)) (v : ℝ × E → ℝ) (z : ℝ × E) (r N θ : ℝ), IsOpen U → IsCaloric A₀ v U →
      0 < r → cylinder z r ⊆ U → (∀ y ∈ cylinder z r, |v y| ≤ N) → 0 < θ → θ ≤ 1 / 16 →
      ∀ y ∈ cylinder z (θ * r),
        ‖spaceFDeriv (spaceFDeriv v) y - spaceFDeriv (spaceFDeriv v) z‖ ≤ C * N * θ / r ^ 2 := by
  obtain ⟨C₁, hC₁, hder⟩ := exists_derivative_bounds_of_isCaloric (E := E) hlam hLam
  obtain ⟨C₂, hC₂, hosc⟩ := exists_oscillation_le_of_isCaloric (E := E) hlam hLam
  refine ⟨4 * C₂ * C₁, by positivity, fun A₀ hlow hup U v z r N θ hU hv hr hsub hN hθ hθ1 w hw ↦ ?_⟩
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN z (mem_cylinder_self z hr))
  have h2 := (hder A₀ hlow hup U v z r N hU hv hr hsub hN).2
  have hs4 : cylinder z (r / 4) ⊆ U :=
    (cylinder_subset_cylinder z (by positivity) (by linarith)).trans hsub
  have hwU := hs4 (cylinder_subset_cylinder z (by positivity) (by nlinarith) hw)
  refine norm_sub_le_of_forall_apply (by positivity) fun b a ↦ ?_
  have h4 := hosc A₀ hlow hup U _ z (r / 4) (C₁ * N / r ^ 2 * ‖b‖ * ‖a‖) (4 * θ) hU
    ((hv.spaceFDeriv_apply hU a).spaceFDeriv_apply hU b) (by positivity) hs4 (fun y hy ↦ by
      rw [hv.spaceFDeriv_spaceFDeriv_apply_apply hU (hs4 hy)]
      exact ContinuousLinearMap.le_of_opNorm₂_le_of_le _ (h2 y hy).1 le_rfl le_rfl)
    (by positivity) (by linarith) w (by convert hw using 2; ring)
  rw [hv.spaceFDeriv_spaceFDeriv_apply_apply hU hwU,
    hv.spaceFDeriv_spaceFDeriv_apply_apply hU (hsub (mem_cylinder_self z hr))] at h4
  refine h4.trans_eq ?_
  ring

omit [FiniteDimensional ℝ E] in
/-- **Taylor's formula of parabolic degree two.** If `|D²u − D²u(z)| ≤ η` and `|∂ₜu − a| ≤ η'` on
`Q_ρ(z)`, then `u` differs there from its polynomial of parabolic degree two with the time
derivative `a` by at most `(η + η') ρ²`. -/
theorem IsC21On.abs_sub_parabPoly_le (hu : IsC21On v U) (hU : IsOpen U) {z : ℝ × E} {ρ η η' a : ℝ}
    (hsub : cylinder z ρ ⊆ U)
    (h2 : ∀ w ∈ cylinder z ρ, ‖spaceFDeriv (spaceFDeriv v) w - spaceFDeriv (spaceFDeriv v) z‖ ≤ η)
    (h3 : ∀ w ∈ cylinder z ρ, |timeDeriv v w - a| ≤ η') {y : ℝ × E} (hy : y ∈ cylinder z ρ) :
    |v y - parabPoly z (v z) (spaceFDeriv v z) (spaceFDeriv (spaceFDeriv v) z) a y| ≤
      (η + η') * ρ ^ 2 := by
  have hz1 : z.1 ∈ Ioc (z.1 - ρ ^ 2) z.1 := ⟨by linarith [hy.1.1, hy.1.2], le_rfl⟩
  have hyx : ‖y.2 - z.2‖ ≤ ρ := (mem_ball_iff_norm.1 hy.2).le
  have hsubx : closedBall z.2 ‖y.2 - z.2‖ ⊆ ball z.2 ρ :=
    closedBall_subset_ball (mem_ball_iff_norm.1 hy.2)
  have hη : 0 ≤ η := (norm_nonneg _).trans (h2 y hy)
  have hη' : 0 ≤ η' := (abs_nonneg _).trans (h3 y hy)
  -- the expansion in space at the time `t₀`
  have e1 := norm_sub_taylor_two_le (f := fun x ↦ v (z.1, x)) (hU.preimage (by fun_prop))
    (hu.contDiffOn_slice hU z.1) (fun x hx ↦ hsub ⟨hz1, hsubx hx⟩)
    (fun x hx ↦ h2 (z.1, x) ⟨hz1, hsubx hx⟩) (mem_closedBall_iff_norm.2 le_rfl)
  -- the expansion in time
  have e2 := (convex_Ioc (z.1 - ρ ^ 2) z.1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ v (s, y.2) - a * (s - z.1)) (fun s hs ↦
      ((hu.differentiableAt_time (s, y.2) (hsub ⟨hs, hy.2⟩)).hasDerivAt.fun_sub
        (((hasDerivAt_id s).sub_const z.1).const_mul a)).hasDerivWithinAt)
    (fun s hs ↦ by simpa [timeDeriv] using h3 (s, y.2) ⟨hs, hy.2⟩) hz1 hy.1
  have e3 : v y - parabPoly z (v z) (spaceFDeriv v z) (spaceFDeriv (spaceFDeriv v) z) a y =
      (v (z.1, y.2) - quadPoly z.2 (v z) (spaceFDeriv v z) (spaceFDeriv (spaceFDeriv v) z) y.2) +
        (v y - a * (y.1 - z.1) - (v (z.1, y.2) - a * (z.1 - z.1))) := by
    rw [parabPoly]
    ring
  rw [e3, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (e1.trans (by gcongr)) (e2.trans ?_))
  gcongr
  exact abs_sub_le_of_mem_cylinder hy

/-- **Approximation by polynomials of parabolic degree two.** If `|v| ≤ N` on `Q_r(z)`, then `v`
differs on `Q_{θr}(z)`, `θ ≤ 1/16`, from a polynomial `p` with `∂ₜp = tr(A₀ D²p)` by at most
`C N θ³`. -/
theorem exists_parabPoly_approx_of_isCaloric {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A₀ : E →L[ℝ] E), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (U : Set (ℝ × E)) (v : ℝ × E → ℝ) (z : ℝ × E) (r N : ℝ), IsOpen U → IsCaloric A₀ v U →
      0 < r → cylinder z r ⊆ U → (∀ y ∈ cylinder z r, |v y| ≤ N) →
      ∃ c l B, (∀ a b, B a b = B b a) ∧ |c| ≤ C * N ∧ ‖l‖ ≤ C * N / r ∧ ‖B‖ ≤ C * N / r ^ 2 ∧
        ∀ θ, 0 < θ → θ ≤ 1 / 16 → ∀ y ∈ cylinder z (θ * r),
        |v y - parabPoly z c l B (hessianTrace A₀ B) y| ≤ C * N * θ ^ 3 := by
  obtain ⟨C₁, hC₁, hder⟩ := exists_derivative_bounds_of_isCaloric (E := E) hlam hLam
  obtain ⟨C₂, hC₂, hosc⟩ := exists_hessian_oscillation_le_of_isCaloric (E := E) hlam hLam
  set n : ℝ := ((finrank ℝ E : ℕ) : ℝ)
  refine ⟨C₂ * (1 + n * Lam) + 1 + C₁, by positivity,
    fun A₀ hlow hup U v z r N hU hv hr hsub hN ↦ ?_⟩
  have hzr := mem_cylinder_self z hr
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN z hzr)
  have hc : 0 ≤ C₂ * (1 + n * Lam) := by positivity
  obtain ⟨h1, h2⟩ := hder A₀ hlow hup U v z r N hU hv hr hsub hN
  refine ⟨v z, spaceFDeriv v z, spaceFDeriv (spaceFDeriv v) z,
    (hv.isC21On hU).spaceFDeriv_symm hU (hsub hzr), ?_, ?_, ?_, fun θ hθ hθ1 y hy ↦ ?_⟩
  · exact (hN z hzr).trans (le_mul_of_one_le_left hN0 (by linarith))
  · refine (h1 z (mem_cylinder_self z (half_pos hr))).trans ?_
    gcongr
    linarith
  · refine (h2 z (mem_cylinder_self z (by positivity))).1.trans ?_
    gcongr
    linarith
  have hθU : cylinder z (θ * r) ⊆ U :=
    (cylinder_subset_cylinder z (by positivity) (by nlinarith)).trans hsub
  have hD2 := hosc A₀ hlow hup U v z r N θ hU hv hr hsub hN hθ hθ1
  refine ((hv.isC21On hU).abs_sub_parabPoly_le hU (η' := n * (Lam * (C₂ * N * θ / r ^ 2))) hθU hD2
    (fun w hw ↦ ?_) hy).trans ?_
  · rw [hv.timeDeriv_eq w (hθU hw), ← hessianTrace_sub]
    refine (abs_hessianTrace_le _ _).trans ?_
    gcongr
    exact hD2 w hw
  · calc _ = C₂ * (1 + n * Lam) * N * θ ^ 3 := by
          field_simp
      _ ≤ _ := by
          gcongr
          linarith

end EllipticRegularity.Parabolic
