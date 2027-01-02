import PDEResLib.EllipticRegularity.Nonlocal.Boundary.QuotientRegularity
import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.FractionalLaplacian

/-!
# Boundary regularity for the fractional Laplacian
 The Dirichlet problem `(−Δ)ˢ u = f` in `Ω`, `u = 0` outside `Ω`, with bounded `f`: the solution is
Hölder continuous of order `s` on `ℝᵈ`, and `u/dist(·, Ωᶜ)^s` is Hölder continuous up to the
boundary.

## Main results

* `isStableKernel_fracLaplacian`: the kernel of `−(−Δ)ˢ` is homogeneous of order `2 s`.
* `exists_holder_dirichlet_fracLaplacian`: the regularity of order `s`.
* `exists_holder_quotient_fracLaplacian`: the regularity of the quotient.

## References

* X. Ros-Oton, J. Serra, *The Dirichlet problem for the fractional Laplacian: regularity up to the
  boundary*, J. Math. Pures Appl. 101 (2014).
-/

open MeasureTheory Metric Set PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {s : ℝ}

/-- The kernel `C_{d,s} |y|^{−d−2s}` of `−(−Δ)ˢ` is a homogeneous kernel of order `2 s`. -/
theorem isStableKernel_fracLaplacian (hs1 : s < 1) :
    IsStableKernel (d := d) (2 * s) (fracLaplacianConst d s / (2 - 2 * s))
      (fracLaplacianConst d s / (2 - 2 * s)) fun y ↦ fracLaplacianConst d s * nlKernel d (2 * s) y
      := by
  have h : (2 - 2 * s) * (fracLaplacianConst d s / (2 - 2 * s)) = fracLaplacianConst d s :=
    mul_div_cancel₀ _ (by linarith)
  refine ⟨(measurable_nlKernel _).const_mul _, fun t y ht ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [nlKernel_smul _ ht.le]
    ring
  · rw [h]
  · rw [h]

/-- The operator `−(−Δ)ˢ` as a linear operator with a homogeneous kernel. -/
theorem neg_fracLaplacian_eq_linearNonlocal (s : ℝ) :
    (fun (v : E → ℝ) (x : E) ↦ -fracLaplacian s v x) =
      linearNonlocal fun _ y ↦ fracLaplacianConst d s * nlKernel d (2 * s) y := by
  funext v x
  exact fracLaplacian_eq_neg_linearNonlocal s v x

/-- **Regularity of order `s` for the fractional Laplacian.** Let `Ω ⊆ B_R(a)` be open with exterior
balls of radius `r`, and let `(−Δ)ˢ u = f` in `Ω`, `u = 0` outside `Ω`, `|f| ≤ F`. Then
`|u| ≤ C F dist(·, Ωᶜ)^s` and `|u(x) − u(y)| ≤ C F |x − y|^s` on `ℝᵈ`. -/
theorem exists_holder_dirichlet_fracLaplacian (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E) (Ω : Set E) (f u : E → ℝ) (F : ℝ), 0 ≤ F → IsOpen Ω →
      Ω ⊆ ball a R → HasUniformExteriorBalls r Ω → Continuous u → ContinuousOn f Ω →
      IsNonlocalViscSol (2 * s) (fun v x ↦ -fracLaplacian s v x) (fun x ↦ -f x) Ω u →
      (∀ x ∈ Ω, |f x| ≤ F) → (∀ x ∉ Ω, u x = 0) →
      (∀ x, |u x| ≤ C * F * infDist x Ωᶜ ^ s) ∧ ∀ x y, |u x - u y| ≤ C * F * ‖x - y‖ ^ s := by
  have hl : 0 < fracLaplacianConst d s / (2 - 2 * s) :=
    div_pos (fracLaplacianConst_pos hd.ne' hs hs1) (by linarith)
  obtain ⟨C, hC, h⟩ := exists_holder_dirichlet (d := d) hd hs hs1 hl le_rfl hr hR
  refine ⟨C, hC, fun a Ω f u F hF hΩ hΩR hext hu hfc hsol hfF hout ↦ ?_⟩
  rw [neg_fracLaplacian_eq_linearNonlocal] at hsol
  exact h a Ω _ (fun x ↦ -f x) u F hF hΩ hΩR hext (isStableKernel_fracLaplacian hs1) hu hfc.neg hsol
    (fun x hx ↦ by rw [abs_neg]; exact hfF x hx) hout

/-- **Boundary regularity for the fractional Laplacian.** Let `Ω ⊆ B_R(a)` be open with interior and
exterior balls of radius `r`, and let `(−Δ)ˢ u = f` in `Ω`, `u = 0` outside `Ω`, `|f| ≤ F`. Then
`u/dist(·, Ωᶜ)^s` is Hölder continuous in `Ω` with the constant `C F`. -/
theorem exists_holder_quotient_fracLaplacian (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (a : E) (Ω : Set E) (f u : E → ℝ) (F : ℝ), 0 ≤ F →
      IsOpen Ω → Ω ⊆ ball a R → HasUniformInteriorBalls r Ω → HasUniformExteriorBalls r Ω →
      Continuous u → ContinuousOn f Ω →
      IsNonlocalViscSol (2 * s) (fun v x ↦ -fracLaplacian s v x) (fun x ↦ -f x) Ω u →
      (∀ x ∈ Ω, |f x| ≤ F) → (∀ x ∉ Ω, u x = 0) → ∀ x ∈ Ω, ∀ y ∈ Ω,
        |u x / infDist x Ωᶜ ^ s - u y / infDist y Ωᶜ ^ s| ≤ C * F * ‖x - y‖ ^ α := by
  have hl : 0 < fracLaplacianConst d s / (2 - 2 * s) :=
    div_pos (fracLaplacianConst_pos hd.ne' hs hs1) (by linarith)
  obtain ⟨α, C, hα, hα1, hC, h⟩ :=
    exists_holder_quotient_dirichlet (d := d) hd hs hs1 hl le_rfl hr hR
  refine ⟨α, C, hα, hα1, hC, fun a Ω f u F hF hΩ hΩR hint hext hu hfc hsol hfF hout ↦ ?_⟩
  rw [neg_fracLaplacian_eq_linearNonlocal] at hsol
  exact h a Ω _ (fun x ↦ -f x) u F hF hΩ hΩR hint hext (isStableKernel_fracLaplacian hs1) hu hfc.neg
    hsol (fun x hx ↦ by rw [abs_neg]; exact hfF x hx) hout

end EllipticRegularity
