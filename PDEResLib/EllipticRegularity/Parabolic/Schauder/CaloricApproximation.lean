import PDEResLib.EllipticRegularity.Parabolic.Schauder.Caloric
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Interpolation
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Polynomials
import PDEResLib.Toolkit.Calculus.Differentiation.DerivativeInterpolation

/-!
# Taylor polynomials of solutions with constant coefficients

A smooth solution of `∂ₜv = tr(A₀ D²v)` on a backward cylinder `Q_r(z)` with `|v| ≤ N` differs on
the cylinder `Q_{θr}(z)` from its Taylor polynomial of parabolic degree two by at most `C N θ³`. The
derivatives are bounded by iterating the interior gradient bound.

## Main results

* `IsCaloric.exists_derivative_bounds`: bounds of `Dv`, `D²v` and `∂ₜv` on smaller cylinders.
* `exists_oscillation_le_of_isCaloric`: `|v(y) − v(z)| ≤ C N θ` for `y ∈ Q_{θr}(z)`.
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
  have h1 : ContDiffAt ℝ 2 v y := (h.contDiffOn.contDiffAt (hU.mem_nhds hy)).of_le
    (WithTop.coe_le_coe.2 le_top)
  have h2 := (contDiffAt_slice (contDiffAt_spaceFDeriv (m := 1) h1
    (by norm_num))).differentiableAt one_ne_zero
  have h3 := (h2.hasFDerivAt.clm_apply (hasFDerivAt_const a y.2)).fderiv
  change fderiv ℝ (fun x ↦ spaceFDeriv v (y.1, x) a) y.2 b = _
  rw [h3]
  simp [spaceFDeriv]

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
  obtain ⟨C, hC, h⟩ := exists_abs_spaceFDeriv_le_of_isCaloric (E := E) hlam hLam
  have hgrad : ∀ (A₀ : E →L[ℝ] E), (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      ∀ (U : Set (ℝ × E)) (v : ℝ × E → ℝ) (z : ℝ × E) (r N : ℝ), IsOpen U → IsCaloric A₀ v U →
      0 < r → cylinder z r ⊆ U → (∀ y ∈ cylinder z r, |v y| ≤ N) →
      ∀ y ∈ cylinder z (r / 2), ∀ e, |spaceFDeriv v y e| ≤ 2 * C * N / r * ‖e‖ := by
    intro A₀ hlow hup U v z r N hU hv hr hsub hN y hy e
    have h1 : Icc (y.1 - (r / 2) ^ 2) y.1 ×ˢ closedBall y.2 (r / 2) ⊆ cylinder z r := by
      refine prod_mono (fun t ht ↦ ⟨?_, ht.2.trans hy.1.2⟩) fun x hx ↦ ?_
      · nlinarith [hy.1.1, ht.1, sq_pos_of_pos hr]
      · have h2 := dist_triangle x y.2 z.2
        rw [mem_ball]
        linarith [mem_closedBall.1 hx, mem_ball.1 hy.2]
    refine (h A₀ hlow hup U v y (r / 2) N hU hv (half_pos hr) (h1.trans hsub)
      (fun w hw ↦ hN w (h1 hw)) e).trans_eq ?_
    field_simp
  set n : ℝ := ((finrank ℝ E : ℕ) : ℝ)
  set C₂ := 8 * C ^ 2 with hC₂
  refine ⟨2 * C + C₂ + n * (Lam * C₂), by positivity,
    fun A₀ hlow hup U v z r N hU hv hr hsub hN ↦ ?_⟩
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN z (mem_cylinder_self z hr))
  have hs2 : cylinder z (r / 2) ⊆ cylinder z r :=
    cylinder_subset_cylinder z (by positivity) (by linarith)
  have hs4 : cylinder z (r / 4) ⊆ cylinder z r :=
    cylinder_subset_cylinder z (by positivity) (by linarith)
  have h1 := hgrad A₀ hlow hup U v z r N hU hv hr hsub hN
  have h2 : ∀ y ∈ cylinder z (r / 4), ‖spaceFDeriv (spaceFDeriv v) y‖ ≤ C₂ * N / r ^ 2 := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun b a ↦ ?_
    have h3 := hgrad A₀ hlow hup U _ z (r / 2) (2 * C * N / r * ‖a‖) hU
      (hv.spaceFDeriv_apply hU a) (half_pos hr) (hs2.trans hsub) (fun w hw ↦ h1 w hw a) y
      (by rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num]) b
    rw [hv.spaceFDeriv_spaceFDeriv_apply_apply hU (hsub (hs4 hy))] at h3
    refine h3.trans_eq ?_
    rw [hC₂]
    field_simp
    ring
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ⟨?_, ?_⟩⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ (h1 y hy e).trans ?_
    gcongr
    have : 0 ≤ C₂ + n * (Lam * C₂) := by positivity
    linarith
  · refine (h2 y hy).trans ?_
    gcongr
    have : 0 ≤ 2 * C + n * (Lam * C₂) := by positivity
    linarith
  · rw [hv.timeDeriv_eq y (hsub (hs4 hy))]
    calc _ ≤ n * (‖A₀‖ * ‖spaceFDeriv (spaceFDeriv v) y‖) := abs_hessianTrace_le _ _
      _ ≤ n * (Lam * (C₂ * N / r ^ 2)) := by
          gcongr
          exact h2 y hy
      _ = n * (Lam * C₂) * N / r ^ 2 := by ring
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
  have hs : ∀ {c : ℝ}, 1 / 4 ≤ c → cylinder z (θ * r) ⊆ cylinder z (c * r) := fun hc ↦
    cylinder_subset_cylinder z (by positivity) (by gcongr; linarith)
  have hyz : |y.1 - z.1| ≤ (θ * r) ^ 2 :=
    abs_le.2 ⟨by linarith [hy.1.1], by linarith [hy.1.2, sq_nonneg (θ * r)]⟩
  have hsm : IsC21On v U := (hv.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)).isC21On hU
  refine (hsm.norm_sub_le (convex_Ioc _ _) (convex_ball _ _)
    ((cylinder_subset_cylinder z (by positivity) (by nlinarith)).trans hsub)
    (fun w hw ↦ h1 w (by simpa [div_eq_inv_mul] using hs (c := 2⁻¹) (by norm_num) hw))
    (fun w hw ↦ (h2 w (by simpa [div_eq_inv_mul] using hs (c := 4⁻¹) (by norm_num) hw)).2)
    hy (mem_cylinder_self z (by positivity))).trans ((add_le_add (mul_le_mul_of_nonneg_left hyz
      (by positivity)) (mul_le_mul_of_nonneg_left (mem_ball.1 hy.2).le (by positivity))).trans ?_)
  have e1 : C * N / r ^ 2 * (θ * r) ^ 2 = C * N * θ * θ := by field_simp
  have e2 : C * N / r * (θ * r) = C * N * θ := by field_simp
  have e3 : C * N * θ * θ ≤ C * N * θ * 1 := by
    gcongr
    linarith
  rw [e1, e2]
  linarith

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
  obtain ⟨C₂, hC₂, hosc⟩ := exists_oscillation_le_of_isCaloric (E := E) hlam hLam
  set n : ℝ := ((finrank ℝ E : ℕ) : ℝ)
  refine ⟨4 * C₂ * C₁ * (1 + n * Lam) + 1 + C₁, by positivity,
    fun A₀ hlow hup U v z r N hU hv hr hsub hN ↦ ?_⟩
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN z (mem_cylinder_self z hr))
  have hzr := mem_cylinder_self z hr
  have hs : ∀ y ∈ U, ContDiffAt ℝ 2 v y := fun y hy ↦
    (hv.contDiffOn.contDiffAt (hU.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨h1, h2⟩ := hder A₀ hlow hup U v z r N hU hv hr hsub hN
  have hs4 : cylinder z (r / 4) ⊆ cylinder z r :=
    cylinder_subset_cylinder z (by positivity) (by linarith)
  set B := spaceFDeriv (spaceFDeriv v) z with hB
  refine ⟨v z, spaceFDeriv v z, B, spaceFDeriv_spaceFDeriv_symm (hs z (hsub hzr)),
    ?_, ?_, ?_, fun θ hθ hθ1 y hy ↦ ?_⟩
  · refine (hN z hzr).trans (le_mul_of_one_le_left hN0 ?_)
    have : 0 ≤ 4 * C₂ * C₁ * (1 + n * Lam) + C₁ := by positivity
    linarith
  · refine (h1 z (mem_cylinder_self z (half_pos hr))).trans ?_
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  · refine (h2 z (mem_cylinder_self z (by positivity))).1.trans ?_
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  have hθr : 0 < θ * r := by positivity
  have hsθ : cylinder z (θ * r) ⊆ cylinder z r := cylinder_subset_cylinder z hθr.le (by nlinarith)
  -- the oscillation of the second differential
  set η := 4 * C₂ * C₁ * N * θ / r ^ 2 with hη
  have hη0 : 0 ≤ η := by positivity
  have hD2 : ∀ w ∈ cylinder z (θ * r), ‖spaceFDeriv (spaceFDeriv v) w - B‖ ≤ η := by
    intro w hw
    refine norm_sub_le_of_forall_apply hη0 fun b a ↦ ?_
    have hc := (hv.spaceFDeriv_apply hU a).spaceFDeriv_apply hU b
    have h3 : ∀ y ∈ cylinder z (r / 4),
        |spaceFDeriv (fun z ↦ spaceFDeriv v z a) y b| ≤ C₁ * N / r ^ 2 * ‖b‖ * ‖a‖ := fun y hy ↦ by
      rw [hv.spaceFDeriv_spaceFDeriv_apply_apply hU (hsub (hs4 hy))]
      refine ((spaceFDeriv (spaceFDeriv v) y).le_opNorm₂ b a).trans ?_
      gcongr
      exact (h2 y hy).1
    have h4 := hosc A₀ hlow hup U _ z (r / 4) _ (4 * θ) hU hc (by positivity) (hs4.trans hsub) h3
      (by positivity) (by linarith) w (by convert hw using 2; ring)
    rw [hv.spaceFDeriv_spaceFDeriv_apply_apply hU (hsub (hsθ hw)),
      hv.spaceFDeriv_spaceFDeriv_apply_apply hU (hsub hzr)] at h4
    refine h4.trans_eq ?_
    rw [hη]
    ring
  have hyx : ‖y.2 - z.2‖ ≤ θ * r := (mem_ball_iff_norm.1 hy.2).le
  have hz1 : z.1 ∈ Ioc (z.1 - (θ * r) ^ 2) z.1 := (mem_cylinder_self z hθr).1
  -- the expansion in space at the time `t₀`
  have e1 : |v (z.1, y.2) - quadPoly z.2 (v z) (spaceFDeriv v z) B y.2| ≤ η * (θ * r) ^ 2 := by
    have hUs : IsOpen ((fun x : E ↦ (z.1, x)) ⁻¹' U) := hU.preimage (by fun_prop)
    have hsubx : closedBall z.2 ‖y.2 - z.2‖ ⊆ ball z.2 (θ * r) :=
      closedBall_subset_ball (mem_ball_iff_norm.1 hy.2)
    have h3 := norm_sub_taylor_two_le (f := fun x ↦ v (z.1, x)) hUs
      (fun x hx ↦ (contDiffAt_slice (hs (z.1, x) hx)).contDiffWithinAt)
      (fun x hx ↦ hsub (hsθ ⟨hz1, hsubx hx⟩)) (fun x hx ↦ hD2 (z.1, x) ⟨hz1, hsubx hx⟩)
      (mem_closedBall_iff_norm.2 le_rfl)
    refine le_trans (le_of_eq ?_) (h3.trans (by gcongr))
    rfl
  -- the expansion in time
  have e2 : |v y - v (z.1, y.2) - hessianTrace A₀ B * (y.1 - z.1)| ≤
      n * (Lam * η) * (θ * r) ^ 2 := by
    have h3 := (convex_Ioc (z.1 - (θ * r) ^ 2) z.1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ v (s, y.2) - hessianTrace A₀ B * (s - z.1))
      (f' := fun s ↦ timeDeriv v (s, y.2) - hessianTrace A₀ B) (C := n * (Lam * η))
      (fun s hs' ↦ by
        have h4 : HasDerivAt (fun s : ℝ ↦ hessianTrace A₀ B * (s - z.1)) (hessianTrace A₀ B) s := by
          simpa using ((hasDerivAt_id s).sub_const z.1).const_mul (hessianTrace A₀ B)
        exact (((contDiffAt_slice_time (hs (s, y.2) (hsub (hsθ ⟨hs', hy.2⟩)))).differentiableAt
          two_ne_zero).hasDerivAt.sub h4).hasDerivWithinAt)
      (fun s hs' ↦ by
        have h4 : (s, y.2) ∈ cylinder z (θ * r) := ⟨hs', hy.2⟩
        have h5 : timeDeriv v (s, y.2) - hessianTrace A₀ B =
            hessianTrace A₀ (spaceFDeriv (spaceFDeriv v) (s, y.2) - B) := by
          rw [hv.timeDeriv_eq _ (hsub (hsθ h4)), hessianTrace_sub]
        rw [h5]
        refine (abs_hessianTrace_le _ _).trans ?_
        gcongr
        exact hD2 _ h4) hz1 hy.1
    simp only [sub_self, mul_zero, sub_zero] at h3
    refine le_trans (le_of_eq ?_) (h3.trans ?_)
    · rw [Real.norm_eq_abs]
      congr 1
      ring
    · gcongr
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hy.1.1], by linarith [hy.1.2, sq_nonneg (θ * r)]⟩
  have e3 : v y - parabPoly z (v z) (spaceFDeriv v z) B (hessianTrace A₀ B) y =
      (v y - v (z.1, y.2) - hessianTrace A₀ B * (y.1 - z.1)) +
        (v (z.1, y.2) - quadPoly z.2 (v z) (spaceFDeriv v z) B y.2) := by
    rw [parabPoly]
    ring
  rw [e3]
  have e4 : n * (Lam * η) * (θ * r) ^ 2 + η * (θ * r) ^ 2 =
      4 * C₂ * C₁ * (1 + n * Lam) * N * θ ^ 3 := by
    rw [hη]
    field_simp
    ring
  refine (abs_add_le _ _).trans ((add_le_add e2 e1).trans (e4.trans_le ?_))
  gcongr
  linarith

end EllipticRegularity.Parabolic
