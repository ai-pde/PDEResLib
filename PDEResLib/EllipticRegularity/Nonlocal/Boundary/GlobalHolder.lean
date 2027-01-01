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
    exact abs_le'.2 ⟨h a Ω k u F hF hΩ hΩR hext hk
        (h1.mono Subset.rfl fun x hx ↦ (abs_le.1 (hfF x hx)).1)
        (huc.upperSemicontinuous.upperSemicontinuousOn _) (fun x hx ↦ (hout x hx).le) x hx,
      h a Ω k (fun z ↦ -u z) F hF hΩ hΩR hext hk
        (h3.mono Subset.rfl fun x hx ↦ neg_le_neg (abs_le.1 (hfF x hx)).2)
        (huc.neg.upperSemicontinuous.upperSemicontinuousOn _)
        (fun x hx ↦ by rw [hout x hx, neg_zero]) x hx⟩
  · rw [hout x hx, abs_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg infDist_nonneg _)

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
  set ρ := infDist x Ωᶜ
  have hρ : 0 < ρ := (hΩ.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h ↦ h hx)
  obtain ⟨q, hq⟩ : ∃ q, ρ = 2 * q := ⟨ρ / 2, by ring⟩
  have hq0 : 0 < q := by linarith
  have hn (z : E) : dist (x + q • z) x = q * ‖z‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hq0.le]
  have hmaps (z : E) (hz : z ∈ ball (0 : E) 2) : x + q • z ∈ Ω :=
    disjoint_compl_right_iff_subset.1 (disjoint_ball_infDist (x := x)) (by
      rw [mem_ball, hn]
      nlinarith [mem_ball_zero_iff.1 hz])
  have hgrow (z : E) : |u (x + q • z)| ≤ A * ρ ^ s * (1 + ‖z‖) ^ s := by
    refine (huA _).trans ?_
    rw [mul_assoc, ← Real.mul_rpow hρ.le (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow infDist_nonneg ?_ hs.le) hA
    have h1 := infDist_le_infDist_add_dist (s := Ωᶜ) (x := x + q • z) (y := x)
    rw [hn] at h1
    nlinarith [norm_nonneg z]
  have h1 := hint k (fun z ↦ q ^ (2 * s) * f (x + q • z)) (fun z ↦ u (x + q • z)) (A * ρ ^ s)
    (q ^ (2 * s) * F) (by positivity) hk (by fun_prop) hgrow
    (continuousOn_const.mul (hfc.comp (by fun_prop) hmaps)) (fun z hz ↦ by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hfF _ (hmaps z hz)) (by positivity))
    (hk.isNonlocalViscSol_comp_affine (by linarith : 0 ≤ 2 * s) hu x hq0 hmaps) (q⁻¹ • h)
    (mem_ball_zero_iff.2 (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hq0.le, inv_mul_lt_iff₀ hq0]
      linarith))
  rw [smul_inv_smul₀ hq0.ne', smul_zero, add_zero, norm_smul, norm_inv, Real.norm_of_nonneg hq0.le,
    Real.mul_rpow (by positivity) (norm_nonneg h), Real.inv_rpow hq0.le] at h1
  have hqs : 0 < q ^ s := by positivity
  have e1 : ρ ^ s ≤ 2 * q ^ s := hq ▸ mul_rpow_le_mul_rpow one_le_two hq0.le hs1.le
  have e3 : q ^ s ≤ ρ ^ s := Real.rpow_le_rpow hq0.le (by linarith) hs.le
  have key : (A * ρ ^ s + q ^ (2 * s) * F) * (q ^ s)⁻¹ ≤ 2 * (A + ρ ^ s * F) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hqs, two_mul s, Real.rpow_add hq0]
    have a1 := mul_le_mul_of_nonneg_left e1 hA
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3 hqs.le) hF
    have a3 : 0 ≤ q ^ s * ρ ^ s * F := by positivity
    linarith
  calc _ ≤ C * ((A * ρ ^ s + q ^ (2 * s) * F) * (q ^ s)⁻¹) * ‖h‖ ^ s := h1.trans_eq (by ring)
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
  set D := max (32 * A) (C * (A + (2 * R) ^ s))
  have hAD : 32 * A ≤ D := le_max_left _ _
  refine ⟨D, by linarith, fun a Ω k f u F hF hΩ hΩR hext hk huc hfc hu hfF hout ↦ ?_⟩
  have huA := hgrow a Ω k f u F hF hΩ hΩR hext hk huc hu hfF hout
  have hρ0 (x : E) : 0 ≤ infDist x Ωᶜ := infDist_nonneg
  obtain ⟨p, hp, hpa⟩ := exists_notMem_dist_eq hd hR.le hΩR
  refine ⟨fun x ↦ (huA x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hF) (Real.rpow_nonneg (hρ0 x) s)), ?_⟩
  -- it suffices to consider increments from points of `Ω`
  have main (x : E) (hx : x ∈ Ω) (h : E) : |u (x + h) - u x| ≤ D * F * ‖h‖ ^ s := by
    rcases lt_or_ge ‖h‖ (infDist x Ωᶜ / 8) with hh | hh
    · have h2 : infDist x Ωᶜ ≤ 2 * R := by
        linarith [infDist_le_dist_of_mem (x := x) (mem_compl hp), dist_triangle_right x p a,
          mem_ball.1 (hΩR hx)]
      refine (hint Ω k f u (A * F) F (by positivity) hF hΩ ⟨p, hp⟩ hk huc hfc hu hfF huA x hx h
        hh).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      calc C * (A * F + infDist x Ωᶜ ^ s * F) = C * (A + infDist x Ωᶜ ^ s) * F := by ring
        _ ≤ C * (A + (2 * R) ^ s) * F := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by linarith [Real.rpow_le_rpow (hρ0 x) h2 hs.le]) hC.le) hF
        _ ≤ D * F := mul_le_mul_of_nonneg_right (le_max_right _ _) hF
    · have h16 (z : E) (hz : infDist z Ωᶜ ≤ 16 * ‖h‖) : |u z| ≤ A * F * (16 * ‖h‖ ^ s) :=
        (huA z).trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (hρ0 z) hz hs.le).trans
          (mul_rpow_le_mul_rpow (by norm_num) (norm_nonneg h) hs1.le)) (by positivity))
      have h3 := infDist_le_infDist_add_dist (s := Ωᶜ) (x := x + h) (y := x)
      rw [dist_eq_norm, add_sub_cancel_left] at h3
      calc _ ≤ A * F * (16 * ‖h‖ ^ s) + A * F * (16 * ‖h‖ ^ s) :=
            (abs_sub _ _).trans (add_le_add (h16 _ (by linarith [norm_nonneg h]))
              (h16 _ (by linarith [norm_nonneg h])))
        _ = 32 * A * F * ‖h‖ ^ s := by ring
        _ ≤ _ := by gcongr
  intro x y
  by_cases hy : y ∈ Ω
  · simpa only [add_sub_cancel] using main y hy (x - y)
  by_cases hx : x ∈ Ω
  · have := main x hx (y - x)
    rwa [add_sub_cancel, abs_sub_comm, norm_sub_rev] at this
  · rw [hout x hx, hout y hy, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (by linarith) hF) (by positivity)

end EllipticRegularity
