import PDE.Basics.Laplace.FundamentalSolutionND
import PDE.Basics.Heat.HeatMaximumPrincipleND

/-!
# Dirichlet Green Functions and the Method of Images

Dimension-parametric Dirichlet Green functions for the Laplacian on `E N = EuclideanSpace ℝ (Fin N)`
(`N ≥ 2`), in the classical sense of Choksi/Evans:

`G(x, y) = Φ_N(x − y) + H_y(x)` with `H_y` continuous on `closure D`, `C²` and harmonic in `D`,
and `G(·, y) = 0` on `∂D`.

## Main declarations

* `IsDirichletGreenFunction N D G` — the definition above (for every pole `y ∈ D`).
* `isDirichletGreenFunction_univ` — `Φ_N(x − y)` is the Green function of the whole space.
* `kelvinImage`, `ballGreen` — the Kelvin inversion `y ↦ y/‖y‖²` and the unit-ball Green function
  `Φ_N(x − y) − Φ_N(‖y‖ (x − y/‖y‖²))`; `isDirichletGreenFunction_ball`, `ballGreen_comm`
  (symmetry), `ballGreen_map` (invariance under linear isometries).
* `IsDirichletGreenFunction.reflect` — **the method of images**: if `G` is the Green function of
  `D`, `R` maps `D` to itself, leaves `G` invariant, fixes `∂P` pointwise and sends `D ∩ P` to the
  far side of `∂P`, then `G(x, y) − G(x, R y)` is the Green function of `D ∩ P`.  Applied with
  `D = ℝ^N` this gives half-space Green functions; with `D` the unit ball, half-ball Green
  functions.
* `laplacian_congr_of_eventuallyEq`, `laplacian_const`, `fundamentalSolution_congr_norm` — small
  Laplacian / radiality facts used along the way.
-/

open Heat Set Filter Topology InnerProductSpace RealInnerProductSpace Metric

namespace Laplace

/-! ## Laplacian bookkeeping -/

/-- Functions agreeing near `x` have the same Laplacian at `x`. -/
theorem laplacian_congr_of_eventuallyEq {n : ℕ} {f g : E n → ℝ} {x : E n} (h : f =ᶠ[𝓝 x] g) :
    Heat.laplacian f x = Heat.laplacian g x := by
  have hg : gradient f =ᶠ[𝓝 x] gradient g :=
    (h.fderiv (𝕜 := ℝ)).mono fun y hy => by simp only [gradient, hy]
  unfold Heat.laplacian Heat.div_field
  rw [hg.fderiv_eq]

/-- The Laplacian of a constant vanishes. -/
theorem laplacian_const {n : ℕ} (c : ℝ) (x : E n) : Heat.laplacian (fun _ : E n => c) x = 0 := by
  unfold Heat.laplacian Heat.div_field
  have : gradient (fun _ : E n => c) = fun _ => (0 : E n) := by
    funext y; exact gradient_fun_const y c
  rw [this, fderiv_fun_const]
  simp

/-- Difference of two `C²` functions: `Δ(f − g) = Δf − Δg`. -/
theorem laplacian_sub {n : ℕ} (f g : E n → ℝ) (x : E n) (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    Heat.laplacian (fun y => f y - g y) x = Heat.laplacian f x - Heat.laplacian g x := by
  have h : (fun y => f y - g y) = fun y => f y + (fun z => -g z) y :=
    funext fun y => sub_eq_add_neg _ _
  rw [h, Heat.laplacian_add n f (fun z => -g z) x hf hg.neg, Heat.laplacian_neg n g x, sub_eq_add_neg]

/-- The fundamental solution is radial: it depends only on the norm. -/
theorem fundamentalSolution_congr_norm {N : ℕ} {z z' : E N} (h : ‖z‖ = ‖z'‖) :
    fundamentalSolution N z = fundamentalSolution N z' := by
  unfold fundamentalSolution
  rw [h]

/-- The value of `Φ_N` on the unit sphere. -/
noncomputable def fundamentalSolutionUnit (N : ℕ) : ℝ :=
  if N = 2 then 0 else -(1 / ((N : ℝ) * ((N : ℝ) - 2) * unitBallVolume N))

theorem fundamentalSolution_of_norm_eq_one {N : ℕ} {z : E N} (hz : ‖z‖ = 1) :
    fundamentalSolution N z = fundamentalSolutionUnit N := by
  unfold fundamentalSolution fundamentalSolutionUnit
  rw [hz]
  simp

/-! ## Dirichlet Green functions -/

/-- **Dirichlet Green function** of the Laplacian on `D ⊆ ℝ^N`: for every pole `y ∈ D`,
`G(x, y) = Φ_N(x − y) + H_y(x)` on `closure D \ {y}` with `H_y` continuous on `closure D`,
`C²` and harmonic in `D`, and `G(·, y) = 0` on `∂D`. -/
def IsDirichletGreenFunction (N : ℕ) (D : Set (E N)) (G : E N → E N → ℝ) : Prop :=
  ∀ y ∈ D,
    (∃ H : E N → ℝ, ContinuousOn H (closure D) ∧ (∀ x ∈ D, ContDiffAt ℝ 2 H x) ∧
      (∀ x ∈ D, Heat.laplacian H x = 0) ∧
      ∀ x ∈ closure D, x ≠ y → G x y = fundamentalSolution N (x - y) + H x) ∧
    ∀ x ∈ frontier D, G x y = 0

/-- The fundamental solution `Φ_N(x − y)` is the Green function of the whole space. -/
theorem isDirichletGreenFunction_univ {N : ℕ} :
    IsDirichletGreenFunction N univ (fun x y => fundamentalSolution N (x - y)) := by
  intro y _
  refine ⟨⟨fun _ => 0, continuousOn_const, fun x _ => contDiffAt_const, fun x _ => laplacian_const 0 x,
    fun x _ _ => (add_zero _).symm⟩, fun x hx => absurd hx (by simp)⟩

/-! ## The unit ball: Kelvin inversion -/

/-- The Kelvin image `y* = y / ‖y‖²` of a point (with `0* = 0`). -/
noncomputable def kelvinImage {N : ℕ} (y : E N) : E N := (‖y‖ ^ 2)⁻¹ • y

theorem norm_kelvinImage {N : ℕ} {y : E N} (hy : y ≠ 0) : ‖kelvinImage y‖ = ‖y‖⁻¹ := by
  have h : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [kelvinImage, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs, abs_norm]
  field_simp

/-- The key identity behind the ball Green function:
`‖‖y‖ (x − y*)‖² = ‖y‖² ‖x‖² − 2⟪x, y⟫ + 1`. -/
theorem norm_smul_sub_kelvinImage_sq {N : ℕ} (x : E N) {y : E N} (hy : y ≠ 0) :
    ‖‖y‖ • (x - kelvinImage y)‖ ^ 2 = ‖y‖ ^ 2 * ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 := by
  have h : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [norm_smul, Real.norm_eq_abs, abs_norm, mul_pow, norm_sub_sq_real, norm_kelvinImage hy,
    kelvinImage, real_inner_smul_right]
  field_simp

/-- On the unit sphere, `‖‖y‖ (x − y*)‖ = ‖x − y‖`. -/
theorem norm_smul_sub_kelvinImage_of_norm_eq_one {N : ℕ} {x y : E N} (hx : ‖x‖ = 1)
    (hy : y ≠ 0) : ‖‖y‖ • (x - kelvinImage y)‖ = ‖x - y‖ := by
  have h1 := norm_smul_sub_kelvinImage_sq x hy
  rw [hx] at h1
  have h2 : ‖x - y‖ ^ 2 = ‖y‖ ^ 2 * 1 ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 := by
    rw [norm_sub_sq_real, hx]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

/-- **Green function of the unit ball** `B(0,1) ⊆ ℝ^N`:
`G(x, y) = Φ_N(x − y) − Φ_N(‖y‖ (x − y/‖y‖²))` for `y ≠ 0`, and `Φ_N(x) − Φ_N|_{S^{N−1}}` for
`y = 0`. -/
noncomputable def ballGreen (N : ℕ) (x y : E N) : ℝ :=
  if y = 0 then fundamentalSolution N x - fundamentalSolutionUnit N
  else fundamentalSolution N (x - y) - fundamentalSolution N (‖y‖ • (x - kelvinImage y))

theorem ballGreen_of_ne {N : ℕ} (x : E N) {y : E N} (hy : y ≠ 0) :
    ballGreen N x y =
      fundamentalSolution N (x - y) - fundamentalSolution N (‖y‖ • (x - kelvinImage y)) := by
  simp [ballGreen, hy]

theorem ballGreen_zero_right {N : ℕ} (x : E N) :
    ballGreen N x 0 = fundamentalSolution N x - fundamentalSolutionUnit N := by
  simp [ballGreen]

/-- The image term `x ↦ Φ_N(‖y‖ (x − y*))` is `C²` at every `x` with `‖x‖ < ‖y‖⁻¹`, in
particular on the closed unit ball when `‖y‖ < 1`. -/
theorem smul_sub_kelvinImage_ne_zero {N : ℕ} {x y : E N} (hy : y ≠ 0) (hxy : ‖x‖ < ‖y‖⁻¹) :
    ‖y‖ • (x - kelvinImage y) ≠ 0 := by
  intro h
  rw [smul_eq_zero, sub_eq_zero] at h
  rcases h with h | h
  · exact hy (norm_eq_zero.mp h)
  · rw [h, norm_kelvinImage hy] at hxy
    exact lt_irrefl _ hxy

theorem closedBall_norm_lt_inv {N : ℕ} {x y : E N} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) (hy0 : y ≠ 0) :
    ‖x‖ < ‖y‖⁻¹ := by
  have : (1 : ℝ) < ‖y‖⁻¹ := one_lt_inv₀ (norm_pos_iff.mpr hy0) |>.mpr hy
  linarith

/-- The unit ball Green function is a Dirichlet Green function (`N ≥ 2`). -/
theorem isDirichletGreenFunction_ball {N : ℕ} (hN : 2 ≤ N) :
    IsDirichletGreenFunction N (ball (0 : E N) 1) (ballGreen N) := by
  intro y hy
  rw [mem_ball, dist_zero_right] at hy
  have hcl : closure (ball (0 : E N) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : E N) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  by_cases hy0 : y = 0
  · subst hy0
    refine ⟨⟨fun _ => -fundamentalSolutionUnit N, continuousOn_const, fun x _ => contDiffAt_const,
      fun x _ => laplacian_const _ x, fun x _ _ => ?_⟩, fun x hx => ?_⟩
    · rw [ballGreen_zero_right, sub_zero, sub_eq_add_neg]
    · rw [hfr, mem_sphere_zero_iff_norm] at hx
      rw [ballGreen_zero_right, fundamentalSolution_of_norm_eq_one hx, sub_self]
  · -- the image point `y* = y/‖y‖²` lies outside the closed ball
    have hne : ∀ x : E N, ‖x‖ ≤ 1 → ‖y‖ • (x - kelvinImage y) ≠ 0 := fun x hx =>
      smul_sub_kelvinImage_ne_zero hy0 (closedBall_norm_lt_inv hx hy hy0)
    have hsmooth : ∀ x : E N, ‖x‖ ≤ 1 →
        ContDiffAt ℝ 2 (fun x' => fundamentalSolution N (‖y‖ • (x' - kelvinImage y))) x :=
      fun x hx => contDiffAt_fundamentalSolution_smul_sub hN (hne x hx)
    refine ⟨⟨fun x => -fundamentalSolution N (‖y‖ • (x - kelvinImage y)), ?_, ?_, ?_, ?_⟩,
      fun x hx => ?_⟩
    · rw [hcl]
      intro x hx
      rw [mem_closedBall, dist_zero_right] at hx
      exact (hsmooth x hx).continuousAt.continuousWithinAt.neg
    · intro x hx
      rw [mem_ball, dist_zero_right] at hx
      exact (hsmooth x hx.le).neg
    · intro x hx
      rw [mem_ball, dist_zero_right] at hx
      rw [Heat.laplacian_neg N, laplacian_comp_smul_sub_eq_zero (fundamentalSolution N)
        (norm_ne_zero_iff.mpr hy0) (kelvinImage y) x
        (laplacian_fundamentalSolution_eq_zero hN (hne x hx.le)), neg_zero]
    · intro x _ _
      rw [ballGreen_of_ne x hy0, sub_eq_add_neg]
    · rw [hfr, mem_sphere_zero_iff_norm] at hx
      rw [ballGreen_of_ne x hy0, fundamentalSolution_congr_norm
        (norm_smul_sub_kelvinImage_of_norm_eq_one hx hy0), sub_self]

/-- **Symmetry of the ball Green function**: `G(x, y) = G(y, x)`. -/
theorem ballGreen_comm {N : ℕ} (x y : E N) : ballGreen N x y = ballGreen N y x := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · subst hx hy; rfl
    · subst hx
      rw [ballGreen_zero_right, ballGreen_of_ne _ hy, zero_sub,
        fundamentalSolution_congr_norm (norm_neg y),
        fundamentalSolution_of_norm_eq_one (z := ‖y‖ • (0 - kelvinImage y))]
      rw [zero_sub, norm_smul, norm_neg, norm_kelvinImage hy, Real.norm_eq_abs, abs_norm,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy)]
  · by_cases hy : y = 0
    · subst hy
      rw [ballGreen_zero_right, ballGreen_of_ne _ hx, zero_sub,
        fundamentalSolution_congr_norm (norm_neg x),
        fundamentalSolution_of_norm_eq_one (z := ‖x‖ • (0 - kelvinImage x))]
      rw [zero_sub, norm_smul, norm_neg, norm_kelvinImage hx, Real.norm_eq_abs, abs_norm,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
    · rw [ballGreen_of_ne _ hy, ballGreen_of_ne _ hx,
        fundamentalSolution_congr_norm (norm_sub_rev x y)]
      congr 1
      apply fundamentalSolution_congr_norm
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_smul_sub_kelvinImage_sq x hy, norm_smul_sub_kelvinImage_sq y hx, real_inner_comm]
      ring

/-- The Kelvin image commutes with norm-preserving linear maps. -/
theorem kelvinImage_map {N : ℕ} (R : E N →ₗ[ℝ] E N) (hR : ∀ x, ‖R x‖ = ‖x‖) (y : E N) :
    kelvinImage (R y) = R (kelvinImage y) := by
  rw [kelvinImage, kelvinImage, hR, map_smul]

/-- **Invariance of the ball Green function** under norm-preserving linear maps:
`G(R x, R y) = G(x, y)`. -/
theorem ballGreen_map {N : ℕ} (R : E N →ₗ[ℝ] E N) (hR : ∀ x, ‖R x‖ = ‖x‖) (x y : E N) :
    ballGreen N (R x) (R y) = ballGreen N x y := by
  have hinj : ∀ z, R z = 0 → z = 0 := fun z hz => norm_eq_zero.mp (by rw [← hR, hz, norm_zero])
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, ballGreen_zero_right, ballGreen_zero_right, fundamentalSolution_congr_norm (hR x)]
  · have hRy : R y ≠ 0 := fun h => hy (hinj y h)
    rw [ballGreen_of_ne _ hRy, ballGreen_of_ne _ hy, ← map_sub, fundamentalSolution_congr_norm (hR _),
      kelvinImage_map R hR, ← map_sub, hR y, ← map_smul, fundamentalSolution_congr_norm (hR _)]

/-! ## The method of images -/

/-- **Method of images.**  Let `G` be a Dirichlet Green function of the open set `D` and let
`R : ℝ^N → ℝ^N` satisfy
* `R` maps `D` into `D` and leaves `G` invariant: `G(R x, R y) = G(x, y)`;
* `R` fixes the boundary of the open set `P` pointwise;
* `R` sends every point of `D ∩ P` outside `closure (D ∩ P)`.

Then `G(x, y) − G(x, R y)` is a Dirichlet Green function of `D ∩ P`. -/
theorem IsDirichletGreenFunction.reflect {N : ℕ} (hN : 2 ≤ N) {D P : Set (E N)} (hD : IsOpen D)
    (hP : IsOpen P) {G : E N → E N → ℝ} (hG : IsDirichletGreenFunction N D G)
    (R : E N → E N) (hRD : ∀ y ∈ D, R y ∈ D) (hsym : ∀ x y, G (R x) (R y) = G x y)
    (hRP : ∀ y ∈ D ∩ P, R y ∉ closure (D ∩ P)) (hfix : ∀ x ∈ frontier P, R x = x) :
    IsDirichletGreenFunction N (D ∩ P) (fun x y => G x y - G x (R y)) := by
  intro y hy
  obtain ⟨⟨H, hHc, hHs, hHl, hHeq⟩, hHb⟩ := hG y hy.1
  obtain ⟨⟨H₂, hH₂c, hH₂s, hH₂l, hH₂eq⟩, hH₂b⟩ := hG (R y) (hRD y hy.1)
  have hRy : R y ∉ closure (D ∩ P) := hRP y hy
  have hclS : closure (D ∩ P) ⊆ closure D := closure_mono inter_subset_left
  have hS : IsOpen (D ∩ P) := hD.inter hP
  -- on `closure (D ∩ P)` the second pole `R y` is never hit
  have hne : ∀ x ∈ closure (D ∩ P), x ≠ R y := fun x hx h => hRy (h ▸ hx)
  have hGRy : ∀ x ∈ closure (D ∩ P),
      G x (R y) = fundamentalSolution N (x - R y) + H₂ x :=
    fun x hx => hH₂eq x (hclS hx) (hne x hx)
  have hev : ∀ x ∈ D ∩ P, (fun x' => G x' (R y)) =ᶠ[𝓝 x]
      fun x' => fundamentalSolution N (x' - R y) + H₂ x' := by
    intro x hx
    filter_upwards [hS.mem_nhds hx] with z hz
    exact hGRy z (subset_closure hz)
  refine ⟨⟨fun x => H x - G x (R y), ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- continuity on the closure
    refine (hHc.mono hclS).sub ?_
    refine ContinuousOn.congr ?_ (fun x hx => hGRy x hx)
    refine ContinuousOn.add (fun x hx => ?_) (hH₂c.mono hclS)
    exact (contDiffAt_fundamentalSolution_translate hN
      (sub_ne_zero.mpr (hne x hx))).continuousAt.continuousWithinAt
  · -- `C²` in the interior
    intro x hx
    refine (hHs x hx.1).sub ?_
    refine ContDiffAt.congr_of_eventuallyEq ?_ (hev x hx)
    exact (contDiffAt_fundamentalSolution_translate hN
      (sub_ne_zero.mpr (hne x (subset_closure hx)))).add (hH₂s x hx.1)
  · -- harmonic in the interior
    intro x hx
    have hx' : x ≠ R y := hne x (subset_closure hx)
    have hΦ : ContDiffAt ℝ 2 (fun x' => fundamentalSolution N (x' - R y)) x :=
      contDiffAt_fundamentalSolution_translate hN (sub_ne_zero.mpr hx')
    have h2 : ContDiffAt ℝ 2 (fun x' => G x' (R y)) x :=
      ContDiffAt.congr_of_eventuallyEq (hΦ.add (hH₂s x hx.1)) (hev x hx)
    rw [laplacian_sub _ _ x (hHs x hx.1) h2, hHl x hx.1,
      laplacian_congr_of_eventuallyEq (hev x hx),
      Heat.laplacian_add N _ _ x hΦ (hH₂s x hx.1),
      laplacian_fundamentalSolution_translate_eq_zero hN (sub_ne_zero.mpr hx'), hH₂l x hx.1]
    ring
  · -- the singular decomposition
    intro x hx hxy
    show G x y - G x (R y) = fundamentalSolution N (x - y) + (H x - G x (R y))
    rw [hHeq x (hclS hx) hxy]
    ring
  · -- boundary values
    intro x hx
    show G x y - G x (R y) = 0
    rcases frontier_inter_subset D P hx with ⟨hxD, _⟩ | ⟨_, hxP⟩
    · rw [hHb x hxD, hH₂b x hxD, sub_zero]
    · rw [← hsym x y, hfix x hxP, sub_self]

end Laplace
