import PDEResLib.EllipticRegularity.Foundations.Mechanisms.WeightedAbsorption
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.ParabolicSpace
import PDEResLib.EllipticRegularity.Parabolic.Schauder.FrozenCoefficients

/-!
# The interior `C^{2+α,1+α/2}` estimate for parabolic equations

Let `u` be of class `C^{2,1}` and solve `∂ₜu = tr(A D²u) + b·∇u + c u + f` on a backward cylinder,
with coefficients and data that are Hölder continuous with the exponent `α` for the parabolic
distance. Then `D²u` and `∂ₜu` are Hölder continuous with the same exponent on the cylinder with
half the radius, up to the top, with a bound by the maximum of `|u|` and the Hölder norm of `f`.

The error made by freezing the coefficients contains `|D²u|`, which is absorbed with a weight that
vanishes at the bottom and the lateral boundary. No a priori Hölder bound of `D²u` is assumed.

The steps after the estimate at one point are proved relative to a convex set `W` of the space, and
are also used for half-spaces, where they give the estimates up to a flat lateral boundary.

## Main definitions

* `HasHessianEstimate`: the estimate at one point, relative to a set `W` of the space.

## Main results

* `le_of_local_absorption_cylinder`: absorption with a weight on backward cylinders.
* `HasHessianEstimate.exists_bound`, `exists_derivative_bounds_of_hessian_bound`,
  `HasHessianEstimate.exists_holder_estimate`: the bounds of the derivatives and the Hölder estimate
  from the estimate at every point.
* `exists_hessian_bound`: the interior bound of the second derivatives.
* `exists_derivative_bounds`: the interior bounds of all derivatives.
* `hessian_timeDeriv_sub_le_of_near`, `exists_holder_estimate_of_near`: the Hölder bounds of `D²u`
  and `∂ₜu` from those at nearby points.
* `exists_hessian_holder_estimate`: the **interior `C^{2+α,1+α/2}` estimate**.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter IV.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, American
  Mathematical Society, 1996, Chapter 8.
-/

open Set Metric Module Filter
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The norm of a difference of bilinear forms is symmetric. -/
theorem norm_bilin_sub_rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B B' : E →L[ℝ] E →L[ℝ] ℝ) : ‖B - B'‖ = ‖B' - B‖ :=
  norm_sub_rev B B'

section Weight

variable {E : Type*} [NormedAddCommGroup E]

/-- The parabolic distance from `y` to the bottom and the lateral boundary of the cylinder with the
center `z` and the radius `r`. -/
def boundaryDist (z : ℝ × E) (r : ℝ) (y : ℝ × E) : ℝ :=
  min (r - ‖y.2 - z.2‖) √(y.1 - (z.1 - r ^ 2))

/-- The distance to the boundary is continuous. -/
theorem continuous_boundaryDist (z : ℝ × E) (r : ℝ) : Continuous (boundaryDist z r) := by
  unfold boundaryDist
  fun_prop

/-- The distance to the boundary is nonnegative on the cylinder. -/
theorem boundaryDist_nonneg {z y : ℝ × E} {r : ℝ} (hy : y ∈ closedCylinder z r) :
    0 ≤ boundaryDist z r y :=
  le_min (sub_nonneg.2 (mem_closedBall_iff_norm.1 hy.2)) (Real.sqrt_nonneg _)

/-- Cylinders with half the distance to the boundary as the radius lie in the cylinder, and the
distance to the boundary is at least one half of the distance at the center. -/
theorem mem_and_half_boundaryDist_le {z w y : ℝ × E} {r : ℝ} (hw : w ∈ closedCylinder z r)
    (hy : y ∈ closedCylinder w (boundaryDist z r w / 2)) :
    y ∈ closedCylinder z r ∧ boundaryDist z r w / 2 ≤ boundaryDist z r y := by
  have hδ0 := boundaryDist_nonneg hw
  set δ := boundaryDist z r w with hδ
  have h1 : δ ≤ r - ‖w.2 - z.2‖ := min_le_left _ _
  have h2 : δ ^ 2 ≤ w.1 - (z.1 - r ^ 2) := by
    have h3 : δ ≤ √(w.1 - (z.1 - r ^ 2)) := min_le_right _ _
    calc δ ^ 2 ≤ √(w.1 - (z.1 - r ^ 2)) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (by linarith [hw.1.1])
  have h3 : ‖y.2 - w.2‖ ≤ δ / 2 := mem_closedBall_iff_norm.1 hy.2
  have h4 : ‖y.2 - z.2‖ ≤ ‖y.2 - w.2‖ + ‖w.2 - z.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h5 := hy.1.1
  refine ⟨⟨⟨by nlinarith [sq_nonneg δ], hy.1.2.trans hw.1.2⟩, mem_closedBall_iff_norm.2 ?_⟩,
    le_min (by linarith) (Real.le_sqrt_of_sq_le ?_)⟩
  · linarith
  · nlinarith [sq_nonneg δ]

end Weight

/-- The spatial gradient is bounded by the function and its second spatial differential. -/
theorem IsC21On.norm_spaceFDeriv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ × E → F} {U : Set (ℝ × E)} (hu : IsC21On u U)
    {y : ℝ × E} {h S K : ℝ} (hh : 0 < h) (hsub : ∀ x ∈ closedBall y.2 h, (y.1, x) ∈ U)
    (h0 : ∀ x ∈ closedBall y.2 h, ‖u (y.1, x)‖ ≤ S)
    (h2 : ∀ x ∈ closedBall y.2 h, ‖spaceFDeriv (spaceFDeriv u) (y.1, x)‖ ≤ K) :
    ‖spaceFDeriv u y‖ ≤ 2 * S / h + K * h :=
  norm_fderiv_le_of_norm_fderiv_fderiv_le (f := fun x ↦ u (y.1, x)) hh
    (fun x hx ↦ hu.differentiableAt_space (y.1, x) (hsub x hx))
    (fun x hx ↦ hu.differentiableAt_spaceFDeriv (y.1, x) (hsub x hx)) h0 h2

/-- **Interpolation** for the spatial gradient at the scale `δ`, relative to a convex set `W` of the
space which contains a ball of half the radius in every ball with the center in `W`. -/
theorem IsC21On.mul_norm_spaceFDeriv_le_within {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × E → ℝ} {U : Set (ℝ × E)} {W : Set E} (hu : IsC21On u U) (hW : Convex ℝ W)
    (hW' : ∀ ρ, HasInteriorBalls (1 / 2) ρ W W) {y : ℝ × E} {τ δ S P : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hy : y.2 ∈ W) (hsub : ∀ x ∈ closedBall y.2 (τ * δ) ∩ W, (y.1, x) ∈ U)
    (h0 : ∀ x ∈ closedBall y.2 (τ * δ) ∩ W, |u (y.1, x)| ≤ S)
    (h2 : ∀ x ∈ closedBall y.2 (τ * δ) ∩ W,
      δ ^ 2 * ‖spaceFDeriv (spaceFDeriv u) (y.1, x)‖ ≤ P) :
    δ * ‖spaceFDeriv u y‖ ≤ 8 * S / τ + 2 * τ * P :=
  mul_norm_fderiv_le_within (u := fun x ↦ u (y.1, x)) hW hW' hτ hδ hy
    (fun x hx ↦ hu.differentiableAt_space (y.1, x) (hsub x hx))
    (fun x hx ↦ hu.differentiableAt_spaceFDeriv (y.1, x) (hsub x hx)) h0 h2

/-- A ball in the time slice of a point of a closed cylinder lies in a larger closed cylinder. -/
theorem mk_mem_closedCylinder_of_mem_closedBall {E : Type*} [NormedAddCommGroup E] {z y : ℝ × E}
    {x : E} {r h R : ℝ} (hy : y ∈ closedCylinder z r) (hx : x ∈ closedBall y.2 h) (hR : h + r ≤ R)
    (hr : 0 ≤ r) (hrR : r ≤ R) : (y.1, x) ∈ closedCylinder z R :=
  ⟨(closedCylinder_subset_closedCylinder z hr hrR hy).1, mem_closedBall.2 (by
    linarith [dist_triangle x y.2 z.2, mem_closedBall.1 hx, mem_closedBall.1 hy.2])⟩

/-- The part of a backward cylinder in a half-space as a ball for the parabolic distance,
intersected with a set. -/
theorem cylinder_inter_eq_ball {E : Type*} [NormedAddCommGroup E]
    (z : ℝ × E) {R : ℝ} (hR : 0 < R) (V : Set (ℝ × E)) :
    cylinder z R ∩ V = ball (α := ParabolicSpace E) z R ∩ {y : ℝ × E | y.1 ≤ z.1 ∧ y ∈ V} := by
  ext y
  change y ∈ cylinder z R ∧ y ∈ V ↔ parabolicDist y z < R ∧ y.1 ≤ z.1 ∧ y ∈ V
  rw [parabolicDist, max_lt_iff, Real.sqrt_lt' hR, abs_lt]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨⟨by linarith, by nlinarith⟩, h3⟩, h2, h4⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    exact ⟨⟨⟨by linarith, h4⟩, h3⟩, h5⟩

/-- **Absorption with a weight** on backward cylinders. Let `g ≥ 0` be bounded on `Q_R(z₀) ∩ V`, and
suppose that `δ² g(z) ≤ a + δ² M / 8` whenever `z ∈ Q_R(z₀) ∩ V`, the closed cylinder `Q̄_δ(z)` lies
in `Q_R(z₀)` and `g ≤ M` on `Q̄_δ(z) ∩ V`. Then `(R − d(z, z₀))² g(z) ≤ 8 a` on `Q_R(z₀) ∩ V`, where
`d` is the parabolic distance. -/
theorem le_of_local_absorption_cylinder {E : Type*} [NormedAddCommGroup E] {V : Set (ℝ × E)}
    {z₀ : ℝ × E} {R a K : ℝ} {g : ℝ × E → ℝ} (hR : 0 < R) (hg0 : ∀ z ∈ cylinder z₀ R ∩ V, 0 ≤ g z)
    (hgK : ∀ z ∈ cylinder z₀ R ∩ V, g z ≤ K)
    (h : ∀ z ∈ cylinder z₀ R ∩ V, ∀ δ M, 0 < δ → δ ≤ R → closedCylinder z δ ⊆ cylinder z₀ R →
      (∀ y ∈ closedCylinder z δ ∩ V, g y ≤ M) →
        δ ^ 2 * g z ≤ a + (1 / 2) ^ (2 + 1) * (δ ^ 2 * M)) :
    ∀ z ∈ cylinder z₀ R ∩ V, (R - parabolicDist z z₀) ^ 2 * g z ≤ 2 ^ (2 + 1) * a := by
  have hball := fun W ↦ cylinder_inter_eq_ball z₀ hR W
  have key := le_of_local_absorption (X := ParabolicSpace E)
    (Ω := {y : ℝ × E | y.1 ≤ z₀.1 ∧ y ∈ V}) (x₀ := z₀) (R := R) (a := a) (k := 2) (K := K) (g := g)
    (fun z hz ↦ hg0 z (hball V ▸ hz)) (fun z hz ↦ hgK z (hball V ▸ hz)) fun z hz δ M hδ hδR hM ↦ by
      have hzc : z ∈ cylinder z₀ R ∩ V := hball V ▸ hz
      replace hδR : 2 * δ ≤ R - parabolicDist z z₀ := hδR
      have hz0 := parabolicDist_nonneg z z₀
      have hsub : closedCylinder z δ ⊆ cylinder z₀ R := fun y hy ↦ by
        have h2 : parabolicDist y z₀ < R := by
          linarith [parabolicDist_le_of_mem_closedCylinder hδ.le hy, parabolicDist_triangle y z z₀]
        have h3 : y ∈ cylinder z₀ R ∩ univ :=
          hball univ ▸ ⟨h2, hy.1.2.trans hzc.1.1.2, mem_univ y⟩
        exact h3.1
      exact h z hzc δ M hδ (by linarith) hsub fun y hy ↦ hM y
        ⟨parabolicDist_le_of_mem_closedCylinder hδ.le hy.1, hy.1.1.2.trans hzc.1.1.2, hy.2⟩
  exact fun z hz ↦ key z (hball V ▸ hz)

/-- **The estimate at one point** `z`, relative to a set `W` of the space: for all `σ ≤ 1`, bounds
`P₁` of `R |Du|` and `P₂` of `R² |D²u|` on `Q̄_{σR}(z) ∩ (ℝ × W)` give a bound of `D²u(z)` and the
approximation of `u` by a polynomial of parabolic degree two with the coefficients `u(z)`, `Du(z)`,
`D²u(z)`, with an error of the order `2 + α`. The size on the right side contains `P₂` only with the
factor `σ^{2+α}`, so that this term can be absorbed. -/
def HasHessianEstimate (W : Set (𝔼 d)) (α Φ S σ₀ C R : ℝ) (u : ℝ × (𝔼 d) → ℝ) (z : ℝ × 𝔼 d) :
    Prop :=
  ∀ σ P₁ P₂ : ℝ, 0 < σ → σ ≤ 1 →
    (∀ y ∈ closedCylinder z (σ * R) ∩ Prod.snd ⁻¹' W, R * ‖spaceFDeriv u y‖ ≤ P₁) →
    (∀ y ∈ closedCylinder z (σ * R) ∩ Prod.snd ⁻¹' W,
      R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P₂) →
    σ ^ 2 * (R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z‖) ≤
      C * (S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) ∧
    ∃ a, ∀ r, 0 < r → r ≤ σ₀ * (σ * R) → ∀ y ∈ cylinder z r ∩ Prod.snd ⁻¹' W,
      |u y - parabPoly z (u z) (spaceFDeriv u z) (spaceFDeriv (spaceFDeriv u) z) a y| ≤
        C * (S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) * (r / (σ * R)) ^ (2 + α)

/-- **The absorption estimate.** For every `θ > 0` the estimate at one point gives
`R² |D²u(z)| ≤ C (S + Φ) + θ R² sup |D²u|`, where the supremum is over `Q̄_R(z) ∩ (ℝ × W)` and
`|u| ≤ S` on this set. -/
theorem HasHessianEstimate.exists_absorption (d : ℕ+) {α θ σ₀ C₁ : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁)
    (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Set (𝔼 d)) (U : Set (ℝ × 𝔼 d)) (z : ℝ × 𝔼 d) (R Φ S P : ℝ)
      (u : ℝ × (𝔼 d) → ℝ), Convex ℝ W → (∀ ρ, HasInteriorBalls (1 / 2) ρ W W) →
      closedCylinder z R ∩ Prod.snd ⁻¹' W ⊆ U → z.2 ∈ W → 0 < R → 0 ≤ Φ → IsC21On u U →
      HasHessianEstimate W α Φ S σ₀ C₁ R u z →
      (∀ y ∈ closedCylinder z R ∩ Prod.snd ⁻¹' W, |u y| ≤ S) →
      (∀ y ∈ closedCylinder z R ∩ Prod.snd ⁻¹' W, ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P) →
      R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z‖ ≤ C * (S + Φ) + θ * (R ^ 2 * P) := by
  obtain ⟨τ, σ, C, hτ, hτ1, hσ, hσ1, hC, habs⟩ := exists_absorption_scale hα hC₁ hθ
  refine ⟨C, hC, fun W U z R Φ S P u hW hW' hsub hz hR hΦ hu hloc h0 h2 ↦ ?_⟩
  have hzV : z ∈ closedCylinder z R ∩ Prod.snd ⁻¹' W := ⟨mem_closedCylinder_self z hR.le, hz⟩
  have hP : 0 ≤ P := (norm_nonneg (spaceFDeriv (spaceFDeriv u) z)).trans (h2 z hzV)
  have hσR : σ * R ≤ R := mul_le_of_le_one_left hR.le (by linarith)
  have h2' : ∀ y ∈ closedCylinder z R ∩ Prod.snd ⁻¹' W,
      R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ R ^ 2 * P :=
    fun y hy ↦ mul_le_mul_of_nonneg_left (h2 y hy) (sq_nonneg R)
  refine habs ((abs_nonneg _).trans (h0 z hzV)) hΦ (by positivity)
    (hloc σ (8 * S / τ + 2 * τ * (R ^ 2 * P)) (R ^ 2 * P) hσ (by linarith) (fun y hy ↦ ?_)
      fun y hy ↦ h2' y ⟨closedCylinder_subset_closedCylinder z (by positivity) hσR hy.1, hy.2⟩).1
  have h1 : ∀ x ∈ closedBall y.2 (τ * R) ∩ W, (y.1, x) ∈ closedCylinder z R ∩ Prod.snd ⁻¹' W :=
    fun x hx ↦ ⟨mk_mem_closedCylinder_of_mem_closedBall hy.1 hx.1 (by
      linarith [mul_le_mul_of_nonneg_right hτ1 hR.le, mul_le_mul_of_nonneg_right hσ1 hR.le])
      (by positivity) hσR, hx.2⟩
  exact hu.mul_norm_spaceFDeriv_le_within hW hW' hτ hR hy.2 (fun x hx ↦ hsub (h1 x hx))
    (fun x hx ↦ h0 _ (h1 x hx)) fun x hx ↦ h2' _ (h1 x hx)

/-- **The bound of the second derivatives from the estimate at every point** of
`Q_R(z₀) ∩ (ℝ × W)`. The assumed bound `K` of `D²u` does not enter the estimate. -/
theorem HasHessianEstimate.exists_bound (d : ℕ+) {α σ₀ C₁ : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Set (𝔼 d)) (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (R Φ S K : ℝ)
      (u : ℝ × (𝔼 d) → ℝ), Convex ℝ W → (∀ ρ, HasInteriorBalls (1 / 2) ρ W W) →
      cylinder z₀ R ∩ Prod.snd ⁻¹' W ⊆ U → 0 < R → 0 ≤ Φ → IsC21On u U →
      (∀ z ∈ cylinder z₀ R ∩ Prod.snd ⁻¹' W, ∀ δ, 0 < δ → δ ≤ R →
        closedCylinder z δ ⊆ cylinder z₀ R → HasHessianEstimate W α Φ S σ₀ C₁ δ u z) →
      (∀ y ∈ cylinder z₀ R ∩ Prod.snd ⁻¹' W, |u y| ≤ S) →
      (∀ y ∈ cylinder z₀ R ∩ Prod.snd ⁻¹' W, ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ K) →
      ∀ y ∈ cylinder z₀ R ∩ Prod.snd ⁻¹' W,
        (R - parabolicDist y z₀) ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) := by
  obtain ⟨C, hC, habs⟩ := HasHessianEstimate.exists_absorption d (σ₀ := σ₀) hα hC₁
    (by positivity : (0 : ℝ) < (1 / 2) ^ (2 + 1))
  refine ⟨2 ^ (2 + 1) * C, by positivity,
    fun W U z₀ R Φ S K u hW hW' hsubU hR hΦ hu hloc h0 hK ↦ ?_⟩
  rw [mul_assoc]
  refine le_of_local_absorption_cylinder (K := K) (g := fun x ↦ ‖spaceFDeriv (spaceFDeriv u) x‖) hR
    (fun x _ ↦ ContinuousLinearMap.opNorm_nonneg (spaceFDeriv (spaceFDeriv u) x)) hK
    fun z hz δ M hδ hδR hsub hM ↦ ?_
  have hsub' := inter_subset_inter_left (Prod.snd ⁻¹' W) hsub
  exact habs W U z δ Φ S M u hW hW' (hsub'.trans hsubU) hz.2 hδ hΦ hu (hloc z hz δ hδ hδR hsub)
    (fun x hx ↦ h0 x (hsub' hx)) hM

/-- The estimate at every point of `Q_R(z₀)` and at every scale, for solutions with Hölder
continuous coefficients. -/
theorem exists_hasHessianEstimate (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (R Φ S : ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ), IsOpen U →
      cylinder z₀ R ⊆ U → IsSchauderCoeff (cylinder z₀ R) α lam Lam κ R A b c → IsC21On u U →
      (∀ y ∈ cylinder z₀ R, timeDeriv u y = hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) +
        spaceFDeriv u y (b y) + c y * u y + f y) →
      IsSchauderData (cylinder z₀ R) α Φ R f → (∀ y ∈ cylinder z₀ R, |u y| ≤ S) →
      ∀ z, ∀ δ, 0 < δ → δ ≤ R → closedCylinder z δ ⊆ cylinder z₀ R →
        HasHessianEstimate univ α Φ S 1 C δ u z := by
  obtain ⟨C, hC, h⟩ := exists_local_hessian_estimate d hα hα1 hlam Lam hκ
  refine ⟨C, hC, fun U z₀ R Φ S A b c f u hU hRU hco hu heq hf h0 z δ hδ hδR hsub σ P₁ P₂ hσ
    hσ1 ↦ ?_⟩
  have hσδ : closedCylinder z (σ * δ) ⊆ closedCylinder z δ :=
    closedCylinder_subset_closedCylinder z (by positivity) (mul_le_of_le_one_left hδ.le hσ1)
  have hV := hσδ.trans hsub
  have hf' := hf.mono hα.le hsub hδ hδR
  simp only [preimage_univ, inter_univ, one_mul]
  exact h U z δ σ Φ S P₁ P₂ A b c f u hU (hV.trans hRU) hδ hσ hσ1 (hco.mono hα.le hκ hV hδ hδR) hu
    (fun y hy ↦ heq y (hV hy)) (fun y hy ↦ hf'.abs_le y (hσδ hy))
    (fun y hy ↦ hf'.abs_sub_le y (hσδ hy) z (mem_closedCylinder_self z hδ.le))
    fun y hy ↦ h0 y (hV hy)

/-- **Interior bound of the second derivatives.** With `N = sup |u| + Φ`, where `Φ` is the size of
`f`, the second derivatives satisfy `R² |D²u| ≤ C N` on the closed cylinder with the radius
`5R/8`. -/
theorem exists_hessian_bound (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (R Φ S : ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ), IsOpen U →
      cylinder z₀ R ⊆ U → 0 < R → IsSchauderCoeff (cylinder z₀ R) α lam Lam κ R A b c →
      IsC21On u U →
      (∀ y ∈ cylinder z₀ R, timeDeriv u y = hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) +
        spaceFDeriv u y (b y) + c y * u y + f y) →
      IsSchauderData (cylinder z₀ R) α Φ R f →
      (∀ y ∈ cylinder z₀ R, |u y| ≤ S) →
      ∀ y ∈ closedCylinder z₀ (5 / 8 * R),
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) := by
  obtain ⟨C₁, hC₁, hloc⟩ := exists_hasHessianEstimate d hα hα1 hlam Lam hκ
  obtain ⟨C₂, hC₂, hbd⟩ := HasHessianEstimate.exists_bound d (σ₀ := 1) hα hC₁
  refine ⟨64 * C₂, by positivity,
    fun U z₀ R Φ S A b c f u hU hRU hR hco hu heq hf h0 y hy ↦ ?_⟩
  have hKR : closedCylinder z₀ (3 / 4 * R) ⊆ cylinder z₀ R :=
    closedCylinder_subset_cylinder z₀ (by positivity) (by linarith)
  have hcK := cylinder_subset_closedCylinder z₀ (3 / 4 * R)
  obtain ⟨K, hK⟩ := (isCompact_closedCylinder z₀ (3 / 4 * R)).exists_bound_of_continuousOn
    (hu.continuousOn_spaceFDeriv_two.mono (hKR.trans hRU)).norm
  have hyd := parabolicDist_le_of_mem_closedCylinder (by positivity) hy
  have key := hbd univ U z₀ (3 / 4 * R) Φ S K u
  simp only [preimage_univ, inter_univ] at key
  have h2 : (R / 8) ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C₂ * (S + Φ) :=
    le_trans (by gcongr; linarith) (key convex_univ hasInteriorBalls_half_univ
      ((hcK.trans hKR).trans hRU) (by positivity) (hf.nonneg (mem_cylinder_self z₀ hR)) hu
      (fun z _ δ hδ hδR hsub ↦ hloc U z₀ R Φ S A b c f u hU hRU hco hu heq hf h0 z δ hδ
        (by linarith) ((hsub.trans hcK).trans hKR)) (fun x hx ↦ h0 x (hKR (hcK hx)))
      (fun x hx ↦ (le_abs_self _).trans (hK x (hcK hx))) y
      (closedCylinder_subset_cylinder z₀ (by positivity) (by linarith) hy))
  linarith

/-- If `R |Du|` and `R² |D²u|` are at most `C (S + Φ)` at a point, where `S` and `Φ` are the sizes
of `u` and `f`, then these derivatives and `R² |∂ₜu|` have bounds of this form, by the equation. -/
theorem derivative_bounds_of_gradient_hessian {U : Set (ℝ × 𝔼 d)} {α lam Lam κ R Φ S C : ℝ}
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d} {c f u : ℝ × (𝔼 d) → ℝ}
    {y : ℝ × 𝔼 d} (hR : 0 < R) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hS : 0 ≤ S) (hΦ : 0 ≤ Φ)
    (hco : IsSchauderCoeff U α lam Lam κ R A b c) (hy : y ∈ U)
    (heq : timeDeriv u y = hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) +
      spaceFDeriv u y (b y) + c y * u y + f y) (hf : R ^ 2 * |f y| ≤ Φ) (h0 : |u y| ≤ S)
    (h1 : R * ‖spaceFDeriv u y‖ ≤ C * (S + Φ))
    (h2 : R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ)) :
    R * ‖spaceFDeriv u y‖ ≤ (C + (d * max Lam 0 * C + κ * C + κ + 1)) * (S + Φ) ∧
      R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤
        (C + (d * max Lam 0 * C + κ * C + κ + 1)) * (S + Φ) ∧
      R ^ 2 * |timeDeriv u y| ≤ (C + (d * max Lam 0 * C + κ * C + κ + 1)) * (S + Φ) := by
  have hΛ : 0 ≤ max Lam 0 := le_max_right _ _
  have hN : 0 ≤ C * (S + Φ) := by positivity
  have hle : C * (S + Φ) ≤ (C + (d * max Lam 0 * C + κ * C + κ + 1)) * (S + Φ) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨h1.trans hle, h2.trans hle,
    (abs_timeDeriv_le hR hκ hco hy heq hf h0 h1 h2).2.trans ?_⟩
  have h4 : d * Lam * (C * (S + Φ)) ≤ d * max Lam 0 * (C * (S + Φ)) := by
    gcongr
    exact le_max_left _ _
  linarith [mul_nonneg hκ hΦ]

/-- **The bounds of all derivatives from the bound of the second derivatives**, relative to a convex
set `W` of the space which contains a ball of half the radius in every ball with the center in `W`.
If `R² |D²u| ≤ C₂ (S + Φ)` on `Q̄_{5R/8}(z₀) ∩ (ℝ × W)`, then `R |Du|`, `R² |D²u|` and `R² |∂ₜu|`
have bounds of this form on `Q̄_{9R/16}(z₀) ∩ (ℝ × W)`. -/
theorem exists_derivative_bounds_of_hessian_bound (d : ℕ+) {κ C₂ : ℝ} (hκ : 0 ≤ κ) (hC₂ : 0 < C₂)
    (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Set (𝔼 d)) (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (R Φ S α lam : ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ),
      Convex ℝ W → (∀ ρ, HasInteriorBalls (1 / 2) ρ W W) →
      cylinder z₀ R ∩ Prod.snd ⁻¹' W ⊆ U → 0 < R →
      IsSchauderCoeff (cylinder z₀ R ∩ Prod.snd ⁻¹' W) α lam Lam κ R A b c → IsC21On u U →
      (∀ y ∈ cylinder z₀ R ∩ Prod.snd ⁻¹' W, timeDeriv u y =
        hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y +
          f y) →
      IsSchauderData (cylinder z₀ R ∩ Prod.snd ⁻¹' W) α Φ R f →
      (∀ y ∈ cylinder z₀ R ∩ Prod.snd ⁻¹' W, |u y| ≤ S) →
      (∀ y ∈ closedCylinder z₀ (5 / 8 * R) ∩ Prod.snd ⁻¹' W,
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C₂ * (S + Φ)) →
      ∀ y ∈ closedCylinder z₀ (9 / 16 * R) ∩ Prod.snd ⁻¹' W,
        R * ‖spaceFDeriv u y‖ ≤ C * (S + Φ) ∧
          R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) ∧
            R ^ 2 * |timeDeriv u y| ≤ C * (S + Φ) := by
  have hΛ0 : 0 ≤ max Lam 0 := le_max_right _ _
  set C₄ := 128 + C₂ with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  refine ⟨C₄ + (d * max Lam 0 * C₄ + κ * C₄ + κ + 1), by positivity,
    fun W U z₀ R Φ S α lam A b c f u hW hW' hRU hR hco hu heq hf h0 hH y hy ↦ ?_⟩
  have hVR : closedCylinder z₀ (5 / 8 * R) ∩ Prod.snd ⁻¹' W ⊆ cylinder z₀ R ∩ Prod.snd ⁻¹' W :=
    inter_subset_inter_left _ (closedCylinder_subset_cylinder z₀ (by positivity) (by linarith))
  have h1 : ∀ x ∈ closedBall y.2 (1 / 16 * R) ∩ W,
      (y.1, x) ∈ closedCylinder z₀ (5 / 8 * R) ∩ Prod.snd ⁻¹' W := fun x hx ↦
    ⟨mk_mem_closedCylinder_of_mem_closedBall hy.1 hx.1 (by linarith) (by positivity) (by linarith),
      hx.2⟩
  have hy5 := h1 y.2 ⟨mem_closedBall_self (by positivity), hy.2⟩
  have hyR := hVR hy5
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 y hyR)
  have hΦ := hf.nonneg hyR
  have h4 : 0 ≤ C₂ * (S + Φ) := by positivity
  refine derivative_bounds_of_gradient_hessian hR hκ hC₄0.le hS hΦ hco hyR (heq y hyR)
    (hf.abs_le y hyR) (h0 y hyR) ?_ ((hH y hy5).trans (by gcongr; linarith))
  have h3 := hu.mul_norm_spaceFDeriv_le_within hW hW' (by norm_num) hR hy.2
    (fun x hx ↦ hRU (hVR (h1 x hx))) (fun x hx ↦ h0 _ (hVR (h1 x hx))) fun x hx ↦ hH _ (h1 x hx)
  rw [hC₄, add_mul]
  linarith

/-- **Interior bounds of all derivatives.** With `N = sup |u| + Φ`, where `Φ` is the size of `f`,
`R |Du|`, `R² |D²u|` and `R² |∂ₜu|` are at most `C N` on the closed cylinder with the radius
`9R/16`. -/
theorem exists_derivative_bounds (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (R Φ S : ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ), IsOpen U →
      cylinder z₀ R ⊆ U → 0 < R → IsSchauderCoeff (cylinder z₀ R) α lam Lam κ R A b c →
      IsC21On u U →
      (∀ y ∈ cylinder z₀ R, timeDeriv u y = hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) +
        spaceFDeriv u y (b y) + c y * u y + f y) →
      IsSchauderData (cylinder z₀ R) α Φ R f →
      (∀ y ∈ cylinder z₀ R, |u y| ≤ S) →
      ∀ y ∈ closedCylinder z₀ (9 / 16 * R), R * ‖spaceFDeriv u y‖ ≤ C * (S + Φ) ∧
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) ∧
          R ^ 2 * |timeDeriv u y| ≤ C * (S + Φ) := by
  obtain ⟨C₂, hC₂, hbd⟩ := exists_hessian_bound d hα hα1 hlam Lam hκ
  obtain ⟨C, hC, h⟩ := exists_derivative_bounds_of_hessian_bound d hκ hC₂ Lam
  refine ⟨C, hC, fun U z₀ R Φ S A b c f u hU hRU hR hco hu heq hf h0 ↦ ?_⟩
  have key := h univ U z₀ R Φ S α lam A b c f u
  simp only [preimage_univ, inter_univ] at key
  exact key convex_univ hasInteriorBalls_half_univ hRU hR hco hu heq hf h0
    (hbd U z₀ R Φ S A b c f u hU hRU hR hco hu heq hf h0)

/-- Small closed cylinders with the center in the cylinder with half the radius. -/
theorem closedCylinder_subset_of_mem {E : Type*} [NormedAddCommGroup E] {z z₀ : ℝ × E}
    {R : ℝ} (hz : z ∈ cylinder z₀ (R / 2)) :
    closedCylinder z (1 / 16 * R) ⊆ closedCylinder z₀ (9 / 16 * R) := by
  intro y hy
  have h1 := dist_triangle y.2 z.2 z₀.2
  refine ⟨⟨?_, hy.1.2.trans hz.1.2⟩, mem_closedBall.2 ?_⟩
  · nlinarith [hy.1.1, hz.1.1, sq_nonneg R]
  · linarith [mem_closedBall.1 hy.2, mem_ball.1 hz.2]

/-- The trace of a difference of bilinear forms, with a factor `s`. -/
theorem mul_abs_hessianTrace_sub_le {A : (𝔼 d) →L[ℝ] 𝔼 d}
    {B B' : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} {s Λ X : ℝ} (hs : 0 ≤ s) (hA : ‖A‖ ≤ Λ)
    (hB : s * ‖B - B'‖ ≤ X) : s * |hessianTrace A (B - B')| ≤ d * Λ * X :=
  mul_abs_hessianTrace_le hs hA hB

/-- **The Hölder bounds of `D²u` and `∂ₜu` from bounds at near points.** Let `R² |D²u|` and
`R² |∂ₜu|` be bounded by `P` on `V`. Suppose that for the points `y`, `z` of `V` with
`y.1 ≤ z.1` and a parabolic distance at most `s R`, the Hölder bound holds for `D²u` with the
constant `M`, and for `∂ₜu − tr(A(z) D²u)` with the constant `M'`. Then the Hölder bounds hold for
all points of `V`. -/
theorem hessian_timeDeriv_sub_le_of_near {V : Set (ℝ × 𝔼 d)} {α R s P M M' Λ : ℝ}
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {u : ℝ × (𝔼 d) → ℝ} (hα : 0 ≤ α) (hR : 0 < R) (hs : 0 < s)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hM' : 0 ≤ M') (hΛ : 0 ≤ Λ) (hA : ∀ z ∈ V, ‖A z‖ ≤ Λ)
    (hH : ∀ y ∈ V, R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P)
    (hT : ∀ y ∈ V, R ^ 2 * |timeDeriv u y| ≤ P)
    (hnear : ∀ y ∈ V, ∀ z ∈ V, y.1 ≤ z.1 → 0 < parabolicDist y z → parabolicDist y z ≤ s * R →
      R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖ ≤
        M * (parabolicDist y z / R) ^ α ∧
      R ^ 2 * |(timeDeriv u y - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y)) -
        (timeDeriv u z - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z))| ≤
          M' * (parabolicDist y z / R) ^ α) :
    ∀ y ∈ V, ∀ z ∈ V,
      R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖ ≤
        (M + 2 * P * (1 / s) ^ α) * (parabolicDist y z / R) ^ α ∧
      R ^ 2 * |timeDeriv u y - timeDeriv u z| ≤
        (M' + d * Λ * M + 2 * P * (1 / s) ^ α) * (parabolicDist y z / R) ^ α := by
  have key : ∀ y ∈ V, ∀ z ∈ V, y.1 ≤ z.1 →
      R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖ ≤
        (M + 2 * P * (1 / s) ^ α) * (parabolicDist y z / R) ^ α ∧
      R ^ 2 * |timeDeriv u y - timeDeriv u z| ≤
        (M' + d * Λ * M + 2 * P * (1 / s) ^ α) * (parabolicDist y z / R) ^ α := by
    intro y hy z hz hyz
    have hp0 := parabolicDist_nonneg y z
    rcases hp0.eq_or_lt with hd0 | hd0
    · obtain rfl := eq_of_parabolicDist_eq_zero hd0.symm
      rw [_root_.sub_self, sub_self, abs_zero, mul_zero]
      refine ⟨?_, by positivity⟩
      rw [show ‖(0 : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ)‖ = 0 from ContinuousLinearMap.opNorm_zero, mul_zero]
      positivity
    constructor
    · refine le_mul_rpow_of_near hα hR hs hM hP hp0 ?_ fun h ↦ (hnear y hy z hz hyz hd0 h).1
      refine (mul_le_mul_of_nonneg_left (norm_sub_le (spaceFDeriv (spaceFDeriv u) y)
        (spaceFDeriv (spaceFDeriv u) z)) (sq_nonneg R)).trans ?_
      linarith [hH y hy, hH z hz]
    · refine le_mul_rpow_of_near hα hR hs (by positivity) hP hp0 ?_ fun h ↦ ?_
      · refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg R)).trans ?_
        linarith [hT y hy, hT z hz]
      -- the time derivative by the frozen equation
      obtain ⟨h1, h2⟩ := hnear y hy z hz hyz hd0 h
      have h3 := mul_abs_hessianTrace_sub_le (sq_nonneg R) (hA z hz) h1
      have h4 : timeDeriv u y - timeDeriv u z =
          ((timeDeriv u y - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y)) -
            (timeDeriv u z - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z))) +
          hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z) := by
        rw [hessianTrace_sub]
        ring
      rw [h4]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
      rw [mul_add]
      exact (add_le_add h2 h3).trans_eq (by ring)
  intro y hy z hz
  rcases le_total y.1 z.1 with h | h
  · exact key y hy z hz h
  · rw [parabolicDist_comm, norm_bilin_sub_rev, abs_sub_comm]
    exact key z hz y hy h

/-- **The Hölder estimates from comparisons at near points.** Suppose that on a set `V` the numbers
`R |Du|`, `R² |D²u|`, `R² |∂ₜu|` are at most `C₄ N`, and that for points `y`, `z` with `y.1 ≤ z.1`
and a parabolic distance at most `s R / 2` the second differentials satisfy a Hölder bound with the
constant `M N` at the scale `s R`, and `∂ₜu − tr(A(z) D²u)` with the constant `C₈ N` at the scale
`R`. Then all derivatives, and the Hölder seminorms of `D²u` and `∂ₜu`, are bounded by multiples of
`N`. -/
theorem exists_holder_estimate_of_near (d : ℕ+) {α s C₄ C₈ M Λ : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    (hC₄ : 0 < C₄) (hC₈ : 0 ≤ C₈) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Set (ℝ × 𝔼 d)) (R N : ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (u : ℝ × (𝔼 d) → ℝ), 0 < R → 0 ≤ N → (∀ z ∈ V, ‖A z‖ ≤ Λ) →
      (∀ y ∈ V, R * ‖spaceFDeriv u y‖ ≤ C₄ * N ∧
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C₄ * N ∧ R ^ 2 * |timeDeriv u y| ≤ C₄ * N) →
      (∀ y ∈ V, ∀ z ∈ V, y.1 ≤ z.1 → 0 < parabolicDist y z → parabolicDist y z ≤ s * R / 2 →
        (s * R) ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z - spaceFDeriv (spaceFDeriv u) y‖ ≤
          M * N * (parabolicDist y z / (s * R)) ^ α ∧
        R ^ 2 * |(timeDeriv u y - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y)) -
          (timeDeriv u z - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z))| ≤
            C₈ * N * (parabolicDist y z / R) ^ α) →
      (∀ y ∈ V, R * ‖spaceFDeriv u y‖ ≤ C * N ∧
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * N ∧ R ^ 2 * |timeDeriv u y| ≤ C * N) ∧
      ∀ y ∈ V, ∀ z ∈ V,
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖ ≤
          C * N * (parabolicDist y z / R) ^ α ∧
        R ^ 2 * |timeDeriv u y - timeDeriv u z| ≤ C * N * (parabolicDist y z / R) ^ α := by
  set C₇ := (1 / s) ^ 2 * (M * (1 / s) ^ α) with hC₇
  have hC₇0 : 0 ≤ C₇ := by positivity
  set C₉ := 2 * C₄ * (1 / (s / 2)) ^ α with hC₉
  have hC₉0 : 0 ≤ C₉ := by positivity
  have hdΛ : 0 ≤ d * Λ * C₇ := by positivity
  refine ⟨C₄ + (C₇ + (C₈ + d * Λ * C₇) + C₉), by positivity, fun V R N A u hR hN hA hbd hnear ↦
    ⟨fun y hy ↦ ?_, fun y hy z hz ↦ ?_⟩⟩
  · have hle : C₄ * N ≤ (C₄ + (C₇ + (C₈ + d * Λ * C₇) + C₉)) * N :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hN
    exact ⟨(hbd y hy).1.trans hle, (hbd y hy).2.1.trans hle, (hbd y hy).2.2.trans hle⟩
  have hδ : ∀ y z : ℝ × 𝔼 d, 0 ≤ parabolicDist y z / R := fun y z ↦
    div_nonneg (parabolicDist_nonneg y z) hR.le
  obtain ⟨h1, h2⟩ := hessian_timeDeriv_sub_le_of_near (V := V) (A := A) (u := u) (s := s / 2)
    (P := C₄ * N) (M := C₇ * N) (M' := C₈ * N) hα hR (by positivity) (by positivity)
    (by positivity) (by positivity) hΛ hA (fun y hy ↦ (hbd y hy).2.1) (fun y hy ↦ (hbd y hy).2.2)
    (fun y hy z hz hyz hd0 h ↦ by
      obtain ⟨h1, h2⟩ := hnear y hy z hz hyz hd0 (by linarith)
      refine ⟨?_, h2⟩
      have h3 : (parabolicDist y z / (s * R)) ^ α = (1 / s) ^ α * (parabolicDist y z / R) ^ α := by
        rw [← Real.mul_rpow (by positivity) (hδ y z)]
        congr 1
        field_simp
      rw [h3, norm_bilin_sub_rev] at h1
      calc _ = (1 / s) ^ 2 * ((s * R) ^ 2 *
            ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖) := by field_simp
        _ ≤ (1 / s) ^ 2 * (M * N * ((1 / s) ^ α * (parabolicDist y z / R) ^ α)) := by gcongr
        _ = _ := by rw [hC₇]; ring) y hy z hz
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hδ y z) _)),
    h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hδ y z) _))⟩
  · rw [hC₉]
    linarith [(by positivity : 0 ≤ (C₄ + (C₈ + d * Λ * C₇)) * N)]
  · rw [hC₉]
    linarith [(by positivity : 0 ≤ (C₄ + C₇) * N)]

/-- The size of the data in the estimate at one point at the scale `τ R`, `τ ≤ 1`, when the
derivatives are bounded by `K (S + Φ)`. -/
theorem local_size_le {S Φ K τ α : ℝ} (hS : 0 ≤ S) (hΦ : 0 ≤ Φ) (hK : 0 ≤ K) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hα : 0 ≤ α) :
    S + Φ + τ ^ 2 * (K * (S + Φ)) + τ ^ (2 + α) * (K * (S + Φ)) ≤ (1 + 2 * K) * (S + Φ) := by
  calc _ ≤ S + Φ + 1 * (K * (S + Φ)) + 1 * (K * (S + Φ)) := by
        gcongr
        exacts [pow_le_one₀ hτ hτ1, Real.rpow_le_one hτ hτ1 (by positivity)]
    _ = _ := by ring

/-- **The `C^{2+α,1+α/2}` estimate from the estimate at every point** of `Q_R(z₀) ∩ (ℝ × W)`, for
solutions whose second derivatives are bounded by `C₂ (S + Φ)` in `Q̄_{5R/8}(z₀) ∩ (ℝ × W)`. Here
`W` is a convex set of the space which contains a ball of half the radius in every ball with the
center in `W`. -/
theorem HasHessianEstimate.exists_holder_estimate (d : ℕ+) {α κ σ₀ C₁ C₂ : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hκ : 0 ≤ κ) (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ ≤ 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Set (𝔼 d)) (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (R Φ S lam : ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ),
      Convex ℝ W → (∀ ρ, HasInteriorBalls (1 / 2) ρ W W) → IsOpen U →
      cylinder z₀ R ∩ Prod.snd ⁻¹' W ⊆ U → 0 < R → 0 ≤ S → 0 ≤ Φ →
      IsSchauderCoeff (cylinder z₀ R ∩ Prod.snd ⁻¹' W) α lam Lam κ R A b c → IsC21On u U →
      (∀ y ∈ cylinder z₀ R ∩ Prod.snd ⁻¹' W, timeDeriv u y =
        hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y +
          f y) →
      IsSchauderData (cylinder z₀ R ∩ Prod.snd ⁻¹' W) α Φ R f →
      (∀ y ∈ cylinder z₀ R ∩ Prod.snd ⁻¹' W, |u y| ≤ S) →
      (∀ z ∈ cylinder z₀ R ∩ Prod.snd ⁻¹' W, ∀ δ, 0 < δ → δ ≤ R →
        closedCylinder z δ ⊆ cylinder z₀ R → HasHessianEstimate W α Φ S σ₀ C₁ δ u z) →
      (∀ y ∈ closedCylinder z₀ (5 / 8 * R) ∩ Prod.snd ⁻¹' W,
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C₂ * (S + Φ)) →
      (∀ y ∈ cylinder z₀ (R / 2) ∩ Prod.snd ⁻¹' W, R * ‖spaceFDeriv u y‖ ≤ C * (S + Φ) ∧
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) ∧
          R ^ 2 * |timeDeriv u y| ≤ C * (S + Φ)) ∧
      ∀ y ∈ cylinder z₀ (R / 2) ∩ Prod.snd ⁻¹' W, ∀ z ∈ cylinder z₀ (R / 2) ∩ Prod.snd ⁻¹' W,
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖ ≤
          C * (S + Φ) * (parabolicDist y z / R) ^ α ∧
        R ^ 2 * |timeDeriv u y - timeDeriv u z| ≤
          C * (S + Φ) * (parabolicDist y z / R) ^ α := by
  obtain ⟨C₄, hC₄, hbd⟩ := exists_derivative_bounds_of_hessian_bound d hκ hC₂ Lam
  obtain ⟨C₃, hC₃, hcomp⟩ := exists_quadratic_part_sub_le_of_approx_within d α
  obtain ⟨C, hC, hnear⟩ := exists_holder_estimate_of_near d (s := σ₀ / 16)
    (C₈ := 1 + 2 * κ * C₄ + κ + (d + 5) * κ * C₄ + 9 * κ * C₄) (M := C₃ * (C₁ * (1 + 2 * C₄))) hα.le
    (by positivity) hC₄ (by positivity) (by positivity) (le_max_right Lam 0)
  refine ⟨C, hC, fun W U z₀ R Φ S lam A b c f u hW hW' hU hRU hR hS hΦ hco hu heq hf h0 hloc hH ↦
    ?_⟩
  set V : Set (ℝ × 𝔼 d) := Prod.snd ⁻¹' W with hV
  have hbds := hbd W U z₀ R Φ S α lam A b c f u hW hW' hRU hR hco hu heq hf h0 hH
  have hVR : closedCylinder z₀ (9 / 16 * R) ⊆ cylinder z₀ R :=
    closedCylinder_subset_cylinder z₀ (by positivity) (by linarith)
  have hhalf : cylinder z₀ (R / 2) ∩ V ⊆ closedCylinder z₀ (9 / 16 * R) ∩ V :=
    inter_subset_inter_left _ ((cylinder_subset_closedCylinder z₀ _).trans
      (closedCylinder_subset_closedCylinder z₀ (by positivity) (by linarith)))
  have hhR := hhalf.trans (inter_subset_inter_left V hVR)
  have hsmall : ∀ z ∈ cylinder z₀ (R / 2) ∩ V,
      closedCylinder z (1 / 16 * R) ∩ V ⊆ closedCylinder z₀ (9 / 16 * R) ∩ V :=
    fun z hz ↦ inter_subset_inter_left _ (closedCylinder_subset_of_mem hz.1)
  have hσR : σ₀ / 16 * R ≤ 1 / 16 * R := by gcongr
  -- the approximation by the Taylor polynomials
  have happ : ∀ z ∈ cylinder z₀ (R / 2) ∩ V, ∃ a, ∀ r, 0 < r → r ≤ σ₀ / 16 * R →
      ∀ y ∈ cylinder z r ∩ V,
      |u y - parabPoly z (u z) (spaceFDeriv u z) (spaceFDeriv (spaceFDeriv u) z) a y| ≤
        C₁ * (1 + 2 * C₄) * (S + Φ) * (r / (σ₀ / 16 * R)) ^ (2 + α) := fun z hz ↦ by
    have hzV : closedCylinder z (1 * (1 / 16 * R)) ∩ V ⊆ closedCylinder z₀ (9 / 16 * R) ∩ V := by
      rw [one_mul]
      exact hsmall z hz
    obtain ⟨-, a, ha⟩ := hloc z (hhR hz) (1 / 16 * R) (by positivity) (by linarith)
      ((closedCylinder_subset_of_mem hz.1).trans hVR) 1 (C₄ * (S + Φ)) (C₄ * (S + Φ)) one_pos le_rfl
      (fun x hx ↦ le_trans (by gcongr; linarith) (hbds x (hzV hx)).1)
      fun x hx ↦ le_trans (by gcongr; linarith) (hbds x (hzV hx)).2.1
    refine ⟨a, fun r hr hrρ y hy ↦ (ha r hr (hrρ.trans_eq (by ring)) y hy).trans ?_⟩
    rw [mul_assoc C₁ (1 + 2 * C₄), one_mul (1 / 16 * R)]
    gcongr
    exact local_size_le hS hΦ hC₄.le zero_le_one le_rfl hα.le
  refine hnear (cylinder z₀ (R / 2) ∩ V) R (S + Φ) A u hR (by positivity)
    (fun z hz ↦ (hco.upper z (hhR hz)).trans (le_max_left Lam 0))
    (fun y hy ↦ hbds y (hhalf hy)) fun y hy z hz hyz hd0 h ↦ ?_
  obtain ⟨a, ha⟩ := happ z hz
  obtain ⟨a', ha'⟩ := happ y hy
  refine ⟨(hcomp W z y (σ₀ / 16 * R) (C₁ * (1 + 2 * C₄) * (S + Φ)) _ _ _ _ _ _ _ _ u hW'
    (by positivity) (by positivity) hy.2 (hu.spaceFDeriv_symm hU (hRU (hhR hz)))
    (hu.spaceFDeriv_symm hU (hRU (hhR hy))) ha ha' hyz hd0 h).trans_eq (by ring), ?_⟩
  have hzV := hsmall z hz
  have hzR := hzV.trans (inter_subset_inter_left V hVR)
  refine (abs_frozen_sub_le_within hW hW' hα.le hα1.le hR hκ (by positivity) (by linarith) hz.2
    (hzR.trans hRU) (hco.mono hα.le hκ hzR hR le_rfl) hu (fun x hx ↦ heq x (hzR hx))
    (fun x hx ↦ hf.abs_sub_le x (hzR hx) z (hhR hz)) (fun x hx ↦ h0 x (hzR hx))
    (fun x hx ↦ (hbds x (hzV hx)).1) (fun x hx ↦ (hbds x (hzV hx)).2.1)
    (fun x hx ↦ (hbds x (hzV hx)).2.2)
    ⟨mem_closedCylinder_of_parabolicDist_le hyz (by linarith : _ ≤ 1 / 16 * R), hy.2⟩).trans
      (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (div_nonneg (parabolicDist_nonneg y z) hR.le) _))
  linarith [mul_nonneg hκ hΦ]

/-- **Interior `C^{2+α,1+α/2}` estimate.** Let `u` be of class `C^{2,1}` and solve
`∂ₜu = tr(A D²u) + b·∇u + c u + f` in the backward cylinder `Q_R(z₀)`, where the coefficients are
elliptic and Hölder continuous for the parabolic distance `d` with the exponent `α ∈ (0, 1)`.
Suppose that `|u| ≤ S`, `R² |f| ≤ Φ` and `R² |f(y) − f(z)| ≤ Φ (d(y, z)/R)^α`. Then in `Q_{R/2}(z₀)`

`R |Du| ≤ C (S + Φ)`, `R² |D²u| ≤ C (S + Φ)`, `R² |∂ₜu| ≤ C (S + Φ)`,
`R² |D²u(y) − D²u(z)| ≤ C (S + Φ) (d(y, z)/R)^α`, `R² |∂ₜu(y) − ∂ₜu(z)| ≤ C (S + Φ) (d(y, z)/R)^α`.

The constant depends only on the dimension, `α`, the ellipticity constants and the bound `κ` of the
coefficients. No Hölder bound of `D²u` or `∂ₜu` is assumed. -/
theorem exists_hessian_holder_estimate (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (R Φ S : ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ), IsOpen U →
      cylinder z₀ R ⊆ U → 0 < R → IsSchauderCoeff (cylinder z₀ R) α lam Lam κ R A b c →
      IsC21On u U →
      (∀ y ∈ cylinder z₀ R, timeDeriv u y = hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) +
        spaceFDeriv u y (b y) + c y * u y + f y) →
      IsSchauderData (cylinder z₀ R) α Φ R f →
      (∀ y ∈ cylinder z₀ R, |u y| ≤ S) →
      (∀ y ∈ cylinder z₀ (R / 2), R * ‖spaceFDeriv u y‖ ≤ C * (S + Φ) ∧
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) ∧
          R ^ 2 * |timeDeriv u y| ≤ C * (S + Φ)) ∧
      ∀ y ∈ cylinder z₀ (R / 2), ∀ z ∈ cylinder z₀ (R / 2),
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖ ≤
          C * (S + Φ) * (parabolicDist y z / R) ^ α ∧
        R ^ 2 * |timeDeriv u y - timeDeriv u z| ≤
          C * (S + Φ) * (parabolicDist y z / R) ^ α := by
  obtain ⟨C₁, hC₁, hloc⟩ := exists_hasHessianEstimate d hα hα1 hlam Lam hκ
  obtain ⟨C₂, hC₂, hbd⟩ := exists_hessian_bound d hα hα1 hlam Lam hκ
  obtain ⟨C, hC, h⟩ := HasHessianEstimate.exists_holder_estimate d hα hα1 hκ one_pos le_rfl hC₁ hC₂
    Lam
  refine ⟨C, hC, fun U z₀ R Φ S A b c f u hU hRU hR hco hu heq hf h0 ↦ ?_⟩
  have hz₀ := mem_cylinder_self z₀ hR
  have key := h univ U z₀ R Φ S lam A b c f u
  simp only [preimage_univ, inter_univ] at key
  exact key convex_univ hasInteriorBalls_half_univ hU hRU hR ((abs_nonneg _).trans (h0 z₀ hz₀))
    (hf.nonneg hz₀) hco hu heq hf h0
    (fun z _ ↦ hloc U z₀ R Φ S A b c f u hU hRU hco hu heq hf h0 z)
    (hbd U z₀ R Φ S A b c f u hU hRU hR hco hu heq hf h0)

end EllipticRegularity.Parabolic
