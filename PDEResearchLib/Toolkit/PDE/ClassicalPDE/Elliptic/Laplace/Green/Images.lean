import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Green.Ball

/-!
# Dirichlet Green functions and the method of images

Let `E` be a finite-dimensional real inner product space, `Δ` Mathlib's Laplacian and `Φ` the
fundamental solution of `−Δ` (`Potentials/FundamentalSolution.lean`). A Dirichlet Green function
of `D ⊆ E` in the classical sense of Evans §2.2.4 is `G(x, y) = Φ(x − y) + H_y(x)` with `H_y`
continuous on `closure D`, `C²` and harmonic in `D`, and `G(·, y) = 0` on `∂D`.

## Main results

* `PDEResLib.Laplace.IsDirichletGreenFunction D G`: the definition above (for every pole
  `y ∈ D`); `isDirichletGreenFunction_univ`: `Φ(x − y)` is the Green function of the whole space.
* `PDEResLib.Laplace.isDirichletGreenFunction_ball`: the Green function `green R` of the ball
  (`Green/Ball.lean`, with the pole as first argument) is a Dirichlet Green function of
  `B(0, R)`; `green_comm` (symmetry) and `green_map` (invariance under linear isometries).
* `PDEResLib.Laplace.IsDirichletGreenFunction.reflect` — **the method of images**: if `G` is the
  Green function of `D`, `R` maps `D` to itself, leaves `G` invariant, fixes `∂P` pointwise and
  sends `D ∩ P` to the far side of `∂P`, then `G(x, y) − G(x, R y)` is the Green function of
  `D ∩ P`. Applied with `D = E` this gives half-space Green functions; with `D` a ball, half-ball
  Green functions.
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace EuclideanGeometry
open scoped RealInnerProductSpace Laplacian

noncomputable section

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Dirichlet Green functions -/

/-- **Dirichlet Green function** of the Laplacian on `D ⊆ E`: for every pole `y ∈ D`,
`G(x, y) = Φ(x − y) + H_y(x)` on `closure D \ {y}` with `H_y` continuous on `closure D`,
`C²` and harmonic in `D`, and `G(·, y) = 0` on `∂D`. -/
def IsDirichletGreenFunction (D : Set E) (G : E → E → ℝ) : Prop :=
  ∀ y ∈ D,
    (∃ H : E → ℝ, ContinuousOn H (closure D) ∧ (∀ x ∈ D, ContDiffAt ℝ 2 H x) ∧
      (∀ x ∈ D, Δ H x = 0) ∧
      ∀ x ∈ closure D, x ≠ y → G x y = fundamentalSolution (x - y) + H x) ∧
    ∀ x ∈ frontier D, G x y = 0

/-- The fundamental solution `Φ(x − y)` is the Green function of the whole space. -/
theorem isDirichletGreenFunction_univ :
    IsDirichletGreenFunction (univ : Set E) (fun x y => fundamentalSolution (x - y)) := by
  intro y _
  refine ⟨⟨fun _ => 0, continuousOn_const, fun x _ => contDiffAt_const,
    fun x _ => by simp, fun x _ _ => (add_zero _).symm⟩, fun x hx => absurd hx (by simp)⟩

/-! ## The ball -/

/-- **The Green function of the ball** `B(0,R)` is a Dirichlet Green function:
`(x, y) ↦ G(y, x) = Φ(x − y) − Φ((‖y‖/R)(x − y*))`. -/
theorem isDirichletGreenFunction_ball {R : ℝ} (hR : 0 < R) :
    IsDirichletGreenFunction (ball (0 : E) R) (fun x y => green R y x) := by
  intro y hy
  have hcl : closure (ball (0 : E) R) = closedBall 0 R := closure_ball 0 hR.ne'
  have hfr : frontier (ball (0 : E) R) = sphere 0 R := frontier_ball 0 hR.ne'
  have hdom := closedBall_subset_correctorDomain hR hy
  have hsm : ∀ x ∈ closedBall (0 : E) R, ContDiffAt ℝ 2 (corrector R y) x := fun x hx =>
    ((contDiffOn_corrector R y).contDiffAt ((isOpen_correctorDomain R y).mem_nhds
      (hdom hx))).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨⟨fun x => -corrector R y x, ?_, fun x hx => (hsm x (ball_subset_closedBall hx)).neg,
    fun x hx => ?_, fun x _ _ => ?_⟩, fun x hx => ?_⟩
  · rw [hcl]
    exact fun x hx => (hsm x hx).continuousAt.continuousWithinAt.neg
  · rw [show (fun x => -corrector R y x) = -corrector R y from rfl, laplacian_neg, Pi.neg_apply,
      laplacian_corrector R y (hdom (ball_subset_closedBall hx)), neg_zero]
  · dsimp only
    rw [green, sub_eq_add_neg]
  · rw [hfr] at hx
    exact green_eq_zero_of_mem_sphere hR y hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The identity behind the symmetry of the ball Green function:
`‖(‖x‖/R) (y − x*)‖² = ‖x‖² ‖y‖² / R² − 2⟪x, y⟫ + R²` for `x ≠ 0`, `R ≠ 0`. -/
theorem norm_smul_sub_inversion_sq {R : ℝ} (hR : R ≠ 0) {x : E} (hx : x ≠ 0) (y : E) :
    ‖(‖x‖ / R) • (y - inversion 0 R x)‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 / R ^ 2 - 2 * ⟪x, y⟫ + R ^ 2 := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hn : ‖inversion (0 : E) R x‖ = R ^ 2 / ‖x‖ := by
    simpa using dist_inversion_center (0 : E) x R
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real, hn, inversion_zero_eq,
    real_inner_smul_right, real_inner_comm]
  field_simp

omit [FiniteDimensional ℝ E] in
/-- **Symmetry of the Green function of the ball**: `G(x, y) = G(y, x)`. -/
theorem green_comm {R : ℝ} (hR : 0 < R) (x y : E) : green R x y = green R y x := by
  have hzero : ∀ z : E, z ≠ 0 → corrector R z 0 = fundamentalSolutionRadial E R := fun z hz => by
    rw [corrector_of_ne R hz, fundamentalSolution, zero_sub, norm_smul, norm_neg,
      show ‖inversion (0 : E) R z‖ = R ^ 2 / ‖z‖ by
        simpa using dist_inversion_center (0 : E) z R, Real.norm_of_nonneg (by positivity)]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hz]
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy; rfl
    · rw [green, green, corrector_zero, hzero y hy, zero_sub, sub_zero, fundamentalSolution,
        fundamentalSolution, norm_neg]
  · by_cases hy : y = 0
    · subst hy
      rw [green, green, corrector_zero, hzero x hx, zero_sub, sub_zero, fundamentalSolution,
        fundamentalSolution, norm_neg]
    · rw [green, green, corrector_of_ne R hx, corrector_of_ne R hy]
      congr 1
      · rw [fundamentalSolution, fundamentalSolution, norm_sub_rev]
      rw [fundamentalSolution, fundamentalSolution]
      congr 1
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_smul_sub_inversion_sq hR.ne' hx, norm_smul_sub_inversion_sq hR.ne' hy,
        real_inner_comm]
      ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The inversion in `∂B(0,R)` commutes with norm-preserving linear maps. -/
theorem inversion_zero_map (R : ℝ) (A : E →ₗ[ℝ] E) (hA : ∀ x, ‖A x‖ = ‖x‖) (y : E) :
    inversion 0 R (A y) = A (inversion 0 R y) := by
  rw [inversion_zero_eq, inversion_zero_eq, hA, map_smul]

omit [FiniteDimensional ℝ E] in
/-- **Invariance of the Green function of the ball** under norm-preserving linear maps:
`G(A x, A y) = G(x, y)`. -/
theorem green_map (R : ℝ) (A : E →ₗ[ℝ] E) (hA : ∀ x, ‖A x‖ = ‖x‖) (x y : E) :
    green R (A x) (A y) = green R x y := by
  have hinj : ∀ z, A z = 0 → z = 0 := fun z hz => norm_eq_zero.mp (by rw [← hA, hz, norm_zero])
  have hΦ : ∀ z, fundamentalSolution (A z) = fundamentalSolution z := fun z => by
    rw [fundamentalSolution, fundamentalSolution, hA]
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, green, green, corrector_zero, corrector_zero, sub_zero, sub_zero, hΦ]
  · have hAx : A x ≠ 0 := fun h => hx (hinj x h)
    rw [green, green, corrector_of_ne R hAx, corrector_of_ne R hx, ← map_sub, hΦ, hA x,
      inversion_zero_map R A hA, ← map_sub, ← map_smul, hΦ]

/-! ## The method of images -/

/-- **Method of images.** Let `G` be a Dirichlet Green function of the open set `D` and let
`R : E → E` satisfy
* `R` maps `D` into `D` and leaves `G` invariant: `G(R x, R y) = G(x, y)`;
* `R` fixes the boundary of the open set `P` pointwise;
* `R` sends every point of `D ∩ P` outside `closure (D ∩ P)`.

Then `G(x, y) − G(x, R y)` is a Dirichlet Green function of `D ∩ P`. -/
theorem IsDirichletGreenFunction.reflect {D P : Set E} (hD : IsOpen D) (hP : IsOpen P)
    {G : E → E → ℝ} (hG : IsDirichletGreenFunction D G) (R : E → E)
    (hRD : ∀ y ∈ D, R y ∈ D) (hsym : ∀ x y, G (R x) (R y) = G x y)
    (hRP : ∀ y ∈ D ∩ P, R y ∉ closure (D ∩ P)) (hfix : ∀ x ∈ frontier P, R x = x) :
    IsDirichletGreenFunction (D ∩ P) (fun x y => G x y - G x (R y)) := by
  intro y hy
  obtain ⟨⟨H, hHc, hHs, hHl, hHeq⟩, hHb⟩ := hG y hy.1
  obtain ⟨⟨H₂, hH₂c, hH₂s, hH₂l, hH₂eq⟩, hH₂b⟩ := hG (R y) (hRD y hy.1)
  have hRy : R y ∉ closure (D ∩ P) := hRP y hy
  have hclS : closure (D ∩ P) ⊆ closure D := closure_mono inter_subset_left
  have hS : IsOpen (D ∩ P) := hD.inter hP
  -- on `closure (D ∩ P)` the second pole `R y` is never hit
  have hne : ∀ x ∈ closure (D ∩ P), x ≠ R y := fun x hx h => hRy (h ▸ hx)
  have hΦ : ∀ x ∈ closure (D ∩ P),
      ContDiffAt ℝ 2 (fun x' => fundamentalSolution (x' - R y)) x := fun x hx =>
    (((contDiffOn_fundamentalSolution_sub (R y)).contDiffAt
      (isOpen_ne.mem_nhds (hne x hx))).of_le (WithTop.coe_le_coe.mpr le_top))
  have hGRy : ∀ x ∈ closure (D ∩ P),
      G x (R y) = fundamentalSolution (x - R y) + H₂ x :=
    fun x hx => hH₂eq x (hclS hx) (hne x hx)
  have hev : ∀ x ∈ D ∩ P, (fun x' => G x' (R y)) =ᶠ[𝓝 x]
      fun x' => fundamentalSolution (x' - R y) + H₂ x' := by
    intro x hx
    filter_upwards [hS.mem_nhds hx] with z hz
    exact hGRy z (subset_closure hz)
  refine ⟨⟨fun x => H x - G x (R y), ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- continuity on the closure
    refine (hHc.mono hclS).sub ?_
    refine ContinuousOn.congr ?_ (fun x hx => hGRy x hx)
    exact ContinuousOn.add (fun x hx => (hΦ x hx).continuousAt.continuousWithinAt)
      (hH₂c.mono hclS)
  · -- `C²` in the interior
    intro x hx
    exact (hHs x hx.1).sub (((hΦ x (subset_closure hx)).add (hH₂s x hx.1)).congr_of_eventuallyEq
      (hev x hx))
  · -- harmonic in the interior
    intro x hx
    have hx' : x ≠ R y := hne x (subset_closure hx)
    have h2 : ContDiffAt ℝ 2 (fun x' => G x' (R y)) x :=
      ((hΦ x (subset_closure hx)).add (hH₂s x hx.1)).congr_of_eventuallyEq (hev x hx)
    rw [show (fun x => H x - G x (R y)) = H - fun x => G x (R y) from rfl,
      (hHs x hx.1).laplacian_sub h2, hHl x hx.1, (laplacian_congr_nhds (hev x hx)).eq_of_nhds,
      show (fun x' => fundamentalSolution (x' - R y) + H₂ x') =
        (fun x' => fundamentalSolution (x' - R y)) + H₂ from rfl,
      (hΦ x (subset_closure hx)).laplacian_add (hH₂s x hx.1),
      laplacian_fundamentalSolution_sub hx', hH₂l x hx.1]
    ring
  · -- the singular decomposition
    intro x hx hxy
    show G x y - G x (R y) = fundamentalSolution (x - y) + (H x - G x (R y))
    rw [hHeq x (hclS hx) hxy]
    ring
  · -- boundary values
    intro x hx
    show G x y - G x (R y) = 0
    rcases frontier_inter_subset D P hx with ⟨hxD, _⟩ | ⟨_, hxP⟩
    · rw [hHb x hxD, hH₂b x hxD, sub_zero]
    · rw [← hsym x y, hfix x hxP, sub_self]

end PDEResLib.Laplace
