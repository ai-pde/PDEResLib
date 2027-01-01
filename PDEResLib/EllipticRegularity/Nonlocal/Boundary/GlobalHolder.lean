import PDEResLib.EllipticRegularity.Nonlocal.Boundary.Localization

/-!
# Optimal global Hölder regularity for the Dirichlet problem

Solutions of `L u = f` in `Ω`, `u = 0` outside `Ω`, with a bounded right-hand side are Hölder
continuous on `ℝᵈ` with the exponent `s`, for operators of order `2 s` with homogeneous kernels and
bounded open sets with exterior balls of a fixed radius. The exponent is optimal: the solution for
the fractional Laplacian in the unit ball with a constant right-hand side is a multiple of
`(1 − |x|²)₊^s`.

## Main results

* `exists_holder_dirichlet`: the estimates `|u(x)| ≤ C sup|f| dist(x, Ωᶜ)^s` and
  `|u(x) − u(y)| ≤ C sup|f| |x − y|^s`.

## References

* X. Ros-Oton, J. Serra, *The Dirichlet problem for the fractional Laplacian: regularity up to the
  boundary*, J. Math. Pures Appl. 101 (2014).
* X. Ros-Oton, J. Serra, *Regularity theory for general stable operators*, J. Differential Equations
  260 (2016).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {s lam Lam : ℝ}

/-- **Boundary growth of solutions** of the Dirichlet problem with zero exterior values. -/
theorem exists_abs_le_infDist_rpow (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E) (Ω : Set E) (k f u : E → ℝ) (F : ℝ), 0 ≤ F → IsOpen Ω →
      Ω ⊆ ball a R → HasUniformExteriorBalls r Ω → IsStableKernel (2 * s) lam Lam k →
      Continuous u → IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f Ω u →
      (∀ x ∈ Ω, |f x| ≤ F) → (∀ x ∉ Ω, u x = 0) →
      ∀ x, |u x| ≤ C * F * infDist x Ωᶜ ^ s := by
  obtain ⟨C, hC, h⟩ := exists_le_infDist_rpow (d := d) hd hs hs1 hl hlL hr hR
  refine ⟨C, hC, fun a Ω k f u F hF hΩ hΩR hext hk huc hu hfF hout x ↦ ?_⟩
  by_cases hx : x ∈ Ω
  · obtain ⟨h1, h2⟩ := isNonlocalViscSol_iff.1 hu
    have h3 := h2.neg
    rw [linearNonlocal_reflect] at h3
    rw [abs_le']
    exact ⟨h a Ω k u F hF hΩ hΩR hext hk
        (h1.mono Subset.rfl fun x hx ↦ (abs_le.1 (hfF x hx)).1)
        (huc.upperSemicontinuous.upperSemicontinuousOn _) (fun x hx ↦ (hout x hx).le) x hx,
      h a Ω k (fun z ↦ -u z) F hF hΩ hΩR hext hk
        (h3.mono Subset.rfl fun x hx ↦ neg_le_neg (abs_le.1 (hfF x hx)).2)
        (huc.neg.upperSemicontinuous.upperSemicontinuousOn _)
        (fun x hx ↦ by rw [hout x hx, neg_zero]) x hx⟩
  · rw [hout x hx, abs_zero]
    have : 0 ≤ infDist x Ωᶜ ^ s := Real.rpow_nonneg infDist_nonneg _
    positivity

/-- **Interior estimate in terms of the distance to the boundary.** If `L u = f` in `Ω`, `|f| ≤ F`
and `|u| ≤ A dist(·, Ωᶜ)^s` on `ℝᵈ`, then `|u(x + h) − u(x)| ≤ C (A + ρ^s F) |h|^s` for
`ρ = dist(x, Ωᶜ)` and `|h| < ρ/8`. -/
theorem exists_abs_sub_le_of_infDist (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (k f u : E → ℝ) (A F : ℝ), 0 ≤ A → 0 ≤ F → IsOpen Ω →
      (Ωᶜ : Set E).Nonempty → IsStableKernel (2 * s) lam Lam k → Continuous u →
      ContinuousOn f Ω → IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f Ω u →
      (∀ x ∈ Ω, |f x| ≤ F) → (∀ x, |u x| ≤ A * infDist x Ωᶜ ^ s) →
      ∀ x ∈ Ω, ∀ h : E, ‖h‖ < infDist x Ωᶜ / 8 →
        |u (x + h) - u x| ≤ C * (A + infDist x Ωᶜ ^ s * F) * ‖h‖ ^ s := by
  obtain ⟨C, hC, hint⟩ := exists_abs_sub_le_of_growth (d := d) hd hs hs1 hl hlL
  refine ⟨2 * C, by positivity,
    fun Ω k f u A F hA hF hΩ hne hk huc hfc hu hfF huA x hx h hh ↦ ?_⟩
  set ρ := infDist x Ωᶜ with hρdef
  have hρ : 0 < ρ := (hΩ.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h ↦ h hx)
  set q := ρ / 2 with hq
  have hq0 : 0 < q := by positivity
  have hmaps : ∀ z ∈ ball (0 : E) 2, x + q • z ∈ Ω := fun z hz ↦ by
    by_contra hz'
    have h1 := infDist_le_dist_of_mem (x := x) (mem_compl hz')
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hq0.le] at h1
    have h2 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hq0
    linarith
  have hsol := hk.isNonlocalViscSol_comp_affine (by linarith : 0 ≤ 2 * s) hu x hq0 hmaps
  have hgrow : ∀ z : E, |u (x + q • z)| ≤ A * ρ ^ s * (1 + ‖z‖) ^ s := fun z ↦ by
    refine (huA _).trans ?_
    rw [mul_assoc, ← Real.mul_rpow hρ.le (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow infDist_nonneg ?_ hs.le) hA
    have h1 := infDist_le_infDist_add_dist (s := Ωᶜ) (x := x + q • z) (y := x)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hq0.le] at h1
    nlinarith [norm_nonneg z]
  have hz : ‖q⁻¹ • h‖ < 1 / 4 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hq0.le, inv_mul_lt_iff₀ hq0]
    linarith
  have h1 := hint k (fun z ↦ q ^ (2 * s) * f (x + q • z)) (fun z ↦ u (x + q • z)) (A * ρ ^ s)
    (q ^ (2 * s) * F) (by positivity) hk (by fun_prop) hgrow
    (continuousOn_const.mul (hfc.comp (by fun_prop) hmaps)) (fun z hz ↦ by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hfF _ (hmaps z hz)) (by positivity)) hsol (q⁻¹ • h)
    (mem_ball_zero_iff.2 hz)
  rw [smul_inv_smul₀ hq0.ne', smul_zero, add_zero, norm_smul, norm_inv, Real.norm_of_nonneg hq0.le,
    Real.mul_rpow (by positivity) (norm_nonneg h), Real.inv_rpow hq0.le] at h1
  refine h1.trans ?_
  have hqs : 0 < q ^ s := by positivity
  have e1 : ρ ^ s ≤ 2 * q ^ s := by
    have h2 : ρ ^ s = 2 ^ s * q ^ s := by
      rw [← Real.mul_rpow (by norm_num) hq0.le]
      congr 1
      rw [hq]
      ring
    have h3 : (2 : ℝ) ^ s ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1.le
      rwa [Real.rpow_one] at this
    rw [h2]
    exact mul_le_mul_of_nonneg_right h3 hqs.le
  have e2 : q ^ (2 * s) = q ^ s * q ^ s := by rw [two_mul, Real.rpow_add hq0]
  have e3 : q ^ s ≤ ρ ^ s := Real.rpow_le_rpow hq0.le (by linarith) hs.le
  have key : (A * ρ ^ s + q ^ (2 * s) * F) * (q ^ s)⁻¹ ≤ 2 * (A + ρ ^ s * F) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hqs, e2]
    have a1 := mul_le_mul_of_nonneg_left e1 hA
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3 hqs.le) hF
    have a3 : 0 ≤ q ^ s * ρ ^ s * F := by positivity
    linarith
  calc _ = C * ((A * ρ ^ s + q ^ (2 * s) * F) * (q ^ s)⁻¹) * ‖h‖ ^ s := by ring
    _ ≤ C * (2 * (A + ρ ^ s * F)) * ‖h‖ ^ s := by gcongr
    _ = _ := by ring

/-- **Global regularity for the Dirichlet problem.** Let `Ω ⊆ B_R(a)` be open with exterior balls of
radius `r`, and let `u` be a continuous viscosity solution of `L u = f` in `Ω`, `u = 0` outside `Ω`,
where `|f| ≤ F` and `L` has a homogeneous kernel of order `2 s`. Then `|u| ≤ C F dist(·, Ωᶜ)^s` and
`|u(x) − u(y)| ≤ C F |x − y|^s` on `ℝᵈ`, with `C` depending only on `d`, `s`, `λ`, `Λ`, `r`, `R`. -/
theorem exists_holder_dirichlet (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E) (Ω : Set E) (k f u : E → ℝ) (F : ℝ), 0 ≤ F → IsOpen Ω →
      Ω ⊆ ball a R → HasUniformExteriorBalls r Ω → IsStableKernel (2 * s) lam Lam k →
      Continuous u → ContinuousOn f Ω →
      IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f Ω u →
      (∀ x ∈ Ω, |f x| ≤ F) → (∀ x ∉ Ω, u x = 0) →
      (∀ x, |u x| ≤ C * F * infDist x Ωᶜ ^ s) ∧ ∀ x y, |u x - u y| ≤ C * F * ‖x - y‖ ^ s := by
  obtain ⟨A, hA, hgrow⟩ := exists_abs_le_infDist_rpow (d := d) hd hs hs1 hl hlL hr hR
  obtain ⟨C, hC, hint⟩ := exists_abs_sub_le_of_infDist (d := d) hd hs hs1 hl hlL
  set D := max (33 * A) (C * (A + (2 * R) ^ s)) with hD
  have hAD : A ≤ D := le_trans (by linarith) (le_max_left _ _)
  have hD0 : 0 < D := hA.trans_le hAD
  refine ⟨D, hD0, fun a Ω k f u F hF hΩ hΩR hext hk huc hfc hu hfF hout ↦ ?_⟩
  have huA := hgrow a Ω k f u F hF hΩ hΩR hext hk huc hu hfF hout
  have hρ0 : ∀ x, 0 ≤ infDist x Ωᶜ := fun x ↦ infDist_nonneg
  refine ⟨fun x ↦ (huA x).trans (by
    have := Real.rpow_nonneg (hρ0 x) s
    gcongr), ?_⟩
  -- it suffices to consider increments from points of `Ω`
  have main : ∀ x ∈ Ω, ∀ h : E, |u (x + h) - u x| ≤ D * F * ‖h‖ ^ s := fun x hx h ↦ by
    set ρ := infDist x Ωᶜ with hρdef
    rcases lt_or_ge ‖h‖ (ρ / 8) with hh | hh
    · have hne : (Ωᶜ : Set E).Nonempty := by
        have := nontrivial_euclidean hd
        by_contra! h
        exact NormedSpace.unbounded_univ ℝ E
          (isBounded_ball.subset ((compl_empty_iff.1 h).symm.subset.trans hΩR))
      have h1 := hint Ω k f u (A * F) F (by positivity) hF hΩ hne hk huc hfc hu hfF huA x hx h hh
      have h2 : ρ ≤ 2 * R := by
        by_contra! h2
        have h3 : ball x ρ ⊆ Ω := fun y hy ↦ by
          by_contra hy'
          have := infDist_le_dist_of_mem (x := x) (mem_compl hy')
          rw [dist_comm] at this
          exact absurd (mem_ball.1 hy) (not_lt.2 this)
        have := nontrivial_euclidean hd
        obtain ⟨e, he⟩ := exists_norm_eq E (by linarith : 0 ≤ 2 * R)
        have h4 := hΩR (h3 (show x + e ∈ ball x ρ by
          rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, he]))
        have h5 := hΩR hx
        rw [mem_ball] at h4 h5
        have h6 := dist_triangle_right (x + e) x a
        rw [dist_eq_norm, add_sub_cancel_left, he] at h6
        linarith
      have h3 : ρ ^ s ≤ (2 * R) ^ s := Real.rpow_le_rpow (hρ0 x) h2 hs.le
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      calc C * (A * F + ρ ^ s * F) = C * (A + ρ ^ s) * F := by ring
        _ ≤ C * (A + (2 * R) ^ s) * F := by gcongr
        _ ≤ D * F := mul_le_mul_of_nonneg_right (le_max_right _ _) hF
    · have h1 : |u x| ≤ A * F * (16 * ‖h‖) ^ s := (huA x).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hρ0 x) (by linarith [norm_nonneg h]) hs.le)
          (by positivity))
      have h2 : |u (x + h)| ≤ A * F * (16 * ‖h‖) ^ s := by
        refine (huA _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hρ0 _) ?_ hs.le)
          (by positivity))
        have h3 := infDist_le_infDist_add_dist (s := Ωᶜ) (x := x + h) (y := x)
        rw [dist_eq_norm, add_sub_cancel_left] at h3
        linarith [norm_nonneg h]
      have h3 : (16 * ‖h‖) ^ s ≤ 16 * ‖h‖ ^ s := by
        rw [Real.mul_rpow (by norm_num) (norm_nonneg h)]
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hs1.le
        rw [Real.rpow_one] at this
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ A * F)
      have h5 : 32 * A * F * ‖h‖ ^ s ≤ D * F * ‖h‖ ^ s := by
        have : 32 * A ≤ D := le_trans (by linarith) (le_max_left _ _)
        gcongr
      refine (abs_sub _ _).trans (le_trans ?_ h5)
      linarith
  intro x y
  by_cases hy : y ∈ Ω
  · simpa only [add_sub_cancel] using main y hy (x - y)
  by_cases hx : x ∈ Ω
  · have := main x hx (y - x)
    rwa [add_sub_cancel, abs_sub_comm, norm_sub_rev] at this
  · rw [hout x hx, hout y hy, sub_zero, abs_zero]
    positivity

end EllipticRegularity
