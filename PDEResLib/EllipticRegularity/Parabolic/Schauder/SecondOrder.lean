import PDEResLib.EllipticRegularity.Parabolic.Schauder.FrozenCoefficients

/-!
# The interior `C^{2+α,1+α/2}` estimate for parabolic equations

Let `u` be of class `C^{2,1}` and solve `∂ₜu = tr(A D²u) + b·∇u + c u + f` on a backward cylinder,
with coefficients and data that are Hölder continuous with the exponent `α` for the parabolic
distance. Then `D²u` and `∂ₜu` are Hölder continuous with the same exponent on the cylinder with
half the radius, up to the top, with a bound by the maximum of `|u|` and the Hölder norm of `f`.

The error made by freezing the coefficients contains `|D²u|`, which is absorbed at the point where
`|D²u|`, multiplied by the square of the parabolic distance to the bottom and the lateral boundary,
is maximal. No a priori Hölder bound of `D²u` is assumed.

## Main results

* `exists_hessian_bound`: the interior bound of the second derivatives.
* `exists_derivative_bounds`: the interior bounds of all derivatives.
* `hessian_timeDeriv_sub_le_of_near`: the Hölder bounds of `D²u` and `∂ₜu` from those at nearby
  points.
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

/-- **Interior bound of the second derivatives.** With `N = sup |u| + Φ`, where `Φ` is the size of
`f`, the second derivatives satisfy `R² |D²u| ≤ C N` on the closed cylinder with the radius `5R/8`.
The proof looks at the point where `|D²u|`, multiplied by the square of the distance to the
boundary, is maximal. -/
theorem exists_hessian_bound (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (R Φ S : ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ), IsOpen U →
      cylinder z₀ R ⊆ U → 0 < R → IsSchauderCoeff (cylinder z₀ R) α lam Lam κ R A b c →
      IsC21On u U →
      (∀ y ∈ cylinder z₀ R, timeDeriv u y = hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) +
        spaceFDeriv u y (b y) + c y * u y + f y) →
      (∀ y ∈ cylinder z₀ R, R ^ 2 * |f y| ≤ Φ) →
      (∀ y ∈ cylinder z₀ R, ∀ z ∈ cylinder z₀ R,
        R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α) →
      (∀ y ∈ cylinder z₀ R, |u y| ≤ S) →
      ∀ y ∈ closedCylinder z₀ (5 / 8 * R),
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) := by
  obtain ⟨C₁, hC₁, hloc⟩ := exists_local_hessian_estimate d hα hα1 hlam Lam hκ
  set τ := 1 / (16 * (C₁ + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 4 := by
    rw [hτ, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hτC : 4 * C₁ * τ ≤ 1 / 4 := by
    rw [hτ, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨σ, hσ, hσ1, hσC⟩ := exists_mul_rpow_le (a := 4 * C₁) hα (by positivity)
  set C₂ := 2 * (C₁ * (1 / σ ^ 2 + 2 / τ)) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨64 * C₂, by positivity, fun U z₀ R Φ S A b c f u hU hRU hR hco hu heq hf0 hf h0 ↦ ?_⟩
  have hz₀ : z₀ ∈ cylinder z₀ R := mem_cylinder_self z₀ hR
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z₀ hz₀)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z₀|).trans (hf0 z₀ hz₀)
  -- the maximum of the weighted second differential
  set r₀ := 3 / 4 * R with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  set Kc := closedCylinder z₀ r₀ with hKc
  have hKR : Kc ⊆ cylinder z₀ R := closedCylinder_subset_cylinder z₀ hr₀0.le (by linarith)
  set D := boundaryDist z₀ r₀ with hD
  obtain ⟨z, hzK, hzmax⟩ := (isCompact_closedCylinder z₀ r₀).exists_isMaxOn
    ⟨z₀, mem_closedCylinder_self z₀ hr₀0.le⟩
    (((continuous_boundaryDist z₀ r₀).pow 2).continuousOn.mul
      (hu.continuousOn_spaceFDeriv_two.mono (hKR.trans hRU)).norm)
  set S₂ := D z ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z‖ with hS₂
  have hS₂0 : 0 ≤ S₂ := by positivity
  have hmax : ∀ y ∈ Kc, D y ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ S₂ := fun y hy ↦ hzmax hy
  have hmain : S₂ ≤ C₂ * (S + Φ) := by
    rcases (boundaryDist_nonneg hzK).eq_or_lt with hDz | hDz
    · rw [hS₂, hD, ← hDz]
      have : 0 ≤ C₂ * (S + Φ) := by positivity
      simpa using this
    set δ := boundaryDist z₀ r₀ z with hδ
    have hδR : δ ≤ R := by
      have h1 := norm_nonneg (z.2 - z₀.2)
      have h2 : δ ≤ r₀ - ‖z.2 - z₀.2‖ := min_le_left _ _
      linarith
    -- the bounds of the derivatives near the maximum
    have hnear : ∀ y ∈ closedCylinder z (δ / 2), y ∈ Kc ∧ δ / 2 ≤ D y := fun y hy ↦
      mem_and_half_boundaryDist_le hzK hy
    have hH : ∀ y ∈ closedCylinder z (δ / 2), δ ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ 4 * S₂ :=
      fun y hy ↦ by
        obtain ⟨h1, h2⟩ := hnear y hy
        have h3 : (δ / 2) ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ S₂ :=
          le_trans (by gcongr) (hmax y h1)
        linarith
    have hG : ∀ y ∈ closedCylinder z (δ / 4),
        δ * ‖spaceFDeriv u y‖ ≤ 2 * S / τ + 4 * τ * S₂ := fun y hy ↦ by
      have h1 : ∀ x ∈ closedBall y.2 (τ * δ), (y.1, x) ∈ closedCylinder z (δ / 2) := fun x hx ↦ by
        refine ⟨(closedCylinder_subset_closedCylinder z (by positivity) (by linarith) hy).1, ?_⟩
        have h2 : τ * δ ≤ 1 / 4 * δ := by gcongr
        have h3 := dist_triangle x y.2 z.2
        exact mem_closedBall.2 (by linarith [mem_closedBall.1 hx, mem_closedBall.1 hy.2])
      have h2 : ∀ x ∈ closedBall y.2 (τ * δ), (y.1, x) ∈ cylinder z₀ R := fun x hx ↦
        hKR (hnear _ (h1 x hx)).1
      have h3 := hu.norm_spaceFDeriv_le (K := 4 * S₂ / δ ^ 2) (by positivity : 0 < τ * δ)
        (fun x hx ↦ hRU (h2 x hx)) (fun x hx ↦ h0 _ (h2 x hx))
        fun x hx ↦ (le_div_iff₀' (by positivity)).2 (hH _ (h1 x hx))
      calc δ * ‖spaceFDeriv u y‖ ≤ δ * (2 * S / (τ * δ) + 4 * S₂ / δ ^ 2 * (τ * δ)) := by gcongr
        _ = _ := by field_simp
    have hV : closedCylinder z (σ * δ) ⊆ closedCylinder z (δ / 4) :=
      closedCylinder_subset_closedCylinder z (by positivity) (by
        have : σ * δ ≤ 1 / 4 * δ := by gcongr
        linarith)
    have hV2 : closedCylinder z (σ * δ) ⊆ closedCylinder z (δ / 2) :=
      hV.trans (closedCylinder_subset_closedCylinder z (by positivity) (by linarith))
    have hVR : closedCylinder z (σ * δ) ⊆ cylinder z₀ R := fun y hy ↦ hKR (hnear y (hV2 hy)).1
    have hest := (hloc U z δ σ Φ S (2 * S / τ + 4 * τ * S₂) (4 * S₂) A b c f u hU (hVR.trans hRU)
      hDz hσ (hσ1.trans (by norm_num)) (hco.mono hα.le hκ hVR hDz hδR) hu
      (fun x hx ↦ heq x (hVR hx)) (fun x hx ↦ le_trans (by gcongr) (hf0 x (hVR hx)))
      (fun x hx ↦ by
        have := parabolicDist_nonneg x z
        exact le_trans (by gcongr) ((hf x (hVR hx) z (hKR hzK)).trans (by gcongr)))
      (fun x hx ↦ h0 x (hVR hx)) (fun x hx ↦ hG x (hV hx)) fun x hx ↦ hH x (hV2 hx)).1
    have h1 : σ ^ (2 + α) = σ ^ 2 * σ ^ α := by rw [Real.rpow_add hσ, Real.rpow_two]
    have h2 : S₂ ≤ C₁ * ((S + Φ) / σ ^ 2 + 2 * S / τ) + 4 * C₁ * τ * S₂ +
        4 * C₁ * σ ^ α * S₂ := by
      refine le_of_mul_le_mul_left (hest.trans_eq ?_) (by positivity : 0 < σ ^ 2)
      rw [h1]
      field_simp
      ring
    have h3 : 4 * C₁ * τ * S₂ ≤ 1 / 4 * S₂ := by gcongr
    have h4 : 4 * C₁ * σ ^ α * S₂ ≤ 1 / 4 * S₂ := by gcongr
    have h5 : C₁ * ((S + Φ) / σ ^ 2 + 2 * S / τ) ≤ C₁ * (1 / σ ^ 2 + 2 / τ) * (S + Φ) := by
      rw [mul_assoc C₁ _ (S + Φ)]
      refine mul_le_mul_of_nonneg_left ?_ hC₁.le
      calc (S + Φ) / σ ^ 2 + 2 * S / τ ≤ (S + Φ) / σ ^ 2 + 2 * S / τ + 2 / τ * Φ :=
            le_add_of_nonneg_right (by positivity)
        _ = _ := by ring
    rw [hC₂]
    linarith
  intro y hy
  have h1 : R / 8 ≤ D y := by
    refine le_min ?_ (Real.le_sqrt_of_sq_le ?_)
    · linarith [mem_closedBall_iff_norm.1 hy.2]
    · nlinarith [hy.1.1, sq_nonneg R]
  have h2 : (R / 8) ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ S₂ :=
    le_trans (by gcongr) (hmax y (closedCylinder_subset_closedCylinder z₀ (by positivity)
      (by linarith) hy))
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
      (∀ y ∈ cylinder z₀ R, R ^ 2 * |f y| ≤ Φ) →
      (∀ y ∈ cylinder z₀ R, ∀ z ∈ cylinder z₀ R,
        R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α) →
      (∀ y ∈ cylinder z₀ R, |u y| ≤ S) →
      ∀ y ∈ closedCylinder z₀ (9 / 16 * R), R * ‖spaceFDeriv u y‖ ≤ C * (S + Φ) ∧
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) ∧
          R ^ 2 * |timeDeriv u y| ≤ C * (S + Φ) := by
  obtain ⟨C₂, hC₂, hbd⟩ := exists_hessian_bound d hα hα1 hlam Lam hκ
  set Λ := max Lam 0 with hΛ
  have hΛ0 : 0 ≤ Λ := le_max_right _ _
  set C₄ := 32 + C₂ with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  set C₆ := d * Λ * C₄ + κ * C₄ + κ + 1 with hC₆
  have hC₆0 : 0 < C₆ := by positivity
  refine ⟨C₄ + C₆, by positivity, fun U z₀ R Φ S A b c f u hU hRU hR hco hu heq hf0 hf h0 ↦ ?_⟩
  have hz₀ : z₀ ∈ cylinder z₀ R := mem_cylinder_self z₀ hR
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z₀ hz₀)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z₀|).trans (hf0 z₀ hz₀)
  set N := S + Φ with hN
  have hN0 : 0 ≤ N := by positivity
  have hSN : S ≤ N := le_add_of_nonneg_right hΦ
  have hΦN : Φ ≤ N := le_add_of_nonneg_left hS
  set V := closedCylinder z₀ (9 / 16 * R) with hV
  have hVR : V ⊆ cylinder z₀ R := closedCylinder_subset_cylinder z₀ (by positivity) (by linarith)
  have hH := hbd U z₀ R Φ S A b c f u hU hRU hR hco hu heq hf0 hf h0
  have hH' : ∀ y ∈ V, R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C₄ * N := fun y hy ↦
    (hH y (closedCylinder_subset_closedCylinder z₀ (by positivity) (by linarith) hy)).trans (by
      gcongr
      linarith)
  have hG : ∀ y ∈ V, R * ‖spaceFDeriv u y‖ ≤ C₄ * N := fun y hy ↦ by
    have h1 : ∀ x ∈ closedBall y.2 (R / 16), (y.1, x) ∈ closedCylinder z₀ (5 / 8 * R) :=
      fun x hx ↦ by
        refine ⟨(closedCylinder_subset_closedCylinder z₀ (by positivity) (by linarith) hy).1, ?_⟩
        have h3 := dist_triangle x y.2 z₀.2
        exact mem_closedBall.2 (by linarith [mem_closedBall.1 hx, mem_closedBall.1 hy.2])
    have h2 : ∀ x ∈ closedBall y.2 (R / 16), (y.1, x) ∈ cylinder z₀ R := fun x hx ↦
      closedCylinder_subset_cylinder z₀ (by positivity) (by linarith) (h1 x hx)
    have h3 := hu.norm_spaceFDeriv_le (K := C₂ * N / R ^ 2) (by positivity : 0 < R / 16)
      (fun x hx ↦ hRU (h2 x hx)) (fun x hx ↦ h0 _ (h2 x hx))
      fun x hx ↦ (le_div_iff₀' (by positivity)).2 (hH _ (h1 x hx))
    calc R * ‖spaceFDeriv u y‖ ≤ R * (2 * S / (R / 16) + C₂ * N / R ^ 2 * (R / 16)) := by gcongr
      _ = 32 * S + C₂ * N / 16 := by
          field_simp
          ring
      _ ≤ _ := by
          have h4 : 0 ≤ C₂ * N := by positivity
          rw [hC₄, add_mul]
          linarith
  have hT : ∀ y ∈ V, R ^ 2 * |timeDeriv u y| ≤ C₆ * N := fun y hy ↦ by
    refine (abs_timeDeriv_le hR hκ hco (hVR hy) (heq y (hVR hy)) (hf0 y (hVR hy)) (h0 y (hVR hy))
      (hG y hy) (hH' y hy)).2.trans ?_
    calc d * Lam * (C₄ * N) + κ * (C₄ * N) + κ * S + Φ ≤
          d * Λ * (C₄ * N) + κ * (C₄ * N) + κ * N + N := by
          gcongr
          exact le_max_left _ _
      _ = _ := by rw [hC₆]; ring
  refine fun y hy ↦ ⟨(hG y hy).trans ?_, (hH' y hy).trans ?_, (hT y hy).trans ?_⟩
  · gcongr
    linarith
  · gcongr
    linarith
  · gcongr
    linarith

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
    (hB : s * ‖B - B'‖ ≤ X) : s * |hessianTrace A (B - B')| ≤ d * Λ * X := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hA
  have h1 := abs_hessianTrace_le A (B - B')
  rw [finrank_euclideanSpace_fin] at h1
  calc _ ≤ s * (d * (‖A‖ * ‖B - B'‖)) := by gcongr
    _ = d * ‖A‖ * (s * ‖B - B'‖) := by ring
    _ ≤ _ := by gcongr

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
      (∀ y ∈ cylinder z₀ R, R ^ 2 * |f y| ≤ Φ) →
      (∀ y ∈ cylinder z₀ R, ∀ z ∈ cylinder z₀ R,
        R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α) →
      (∀ y ∈ cylinder z₀ R, |u y| ≤ S) →
      (∀ y ∈ cylinder z₀ (R / 2), R * ‖spaceFDeriv u y‖ ≤ C * (S + Φ) ∧
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) ∧
          R ^ 2 * |timeDeriv u y| ≤ C * (S + Φ)) ∧
      ∀ y ∈ cylinder z₀ (R / 2), ∀ z ∈ cylinder z₀ (R / 2),
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖ ≤
          C * (S + Φ) * (parabolicDist y z / R) ^ α ∧
        R ^ 2 * |timeDeriv u y - timeDeriv u z| ≤
          C * (S + Φ) * (parabolicDist y z / R) ^ α := by
  obtain ⟨C₁, hC₁, hloc⟩ := exists_local_hessian_estimate d hα hα1 hlam Lam hκ
  obtain ⟨C₄, hC₄0, hbd⟩ := exists_derivative_bounds d hα hα1 hlam Lam hκ
  obtain ⟨C₃, hC₃, hcomp⟩ := exists_quadratic_part_sub_le_of_approx d α
  set Λ := max Lam 0 with hΛ
  have hΛ0 : 0 ≤ Λ := le_max_right _ _
  set C₅ := 1 + 2 * C₄ with hC₅
  set C₇ := 256 * (C₃ * (C₁ * C₅) * 16 ^ α) with hC₇
  have hC₇0 : 0 < C₇ := by positivity
  set C₈ := 1 + 2 * κ * C₄ + κ + (d + 3) * κ * C₄ + 3 * κ * C₄ with hC₈
  have hC₈0 : 0 < C₈ := by positivity
  set C₉ := 2 * C₄ * (1 / (1 / 32)) ^ α with hC₉
  have hC₉0 : 0 < C₉ := by positivity
  have hdΛ : 0 ≤ d * Λ * C₇ := by positivity
  refine ⟨C₄ + (C₇ + (C₈ + d * Λ * C₇) + C₉), by positivity,
    fun U z₀ R Φ S A b c f u hU hRU hR hco hu heq hf0 hf h0 ↦ ?_⟩
  have hz₀ : z₀ ∈ cylinder z₀ R := mem_cylinder_self z₀ hR
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z₀ hz₀)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z₀|).trans (hf0 z₀ hz₀)
  set N := S + Φ with hN
  have hN0 : 0 ≤ N := by positivity
  have hSN : S ≤ N := le_add_of_nonneg_right hΦ
  have hΦN : Φ ≤ N := le_add_of_nonneg_left hS
  set V := closedCylinder z₀ (9 / 16 * R) with hV
  have hVR : V ⊆ cylinder z₀ R := closedCylinder_subset_cylinder z₀ (by positivity) (by linarith)
  have hbds := hbd U z₀ R Φ S A b c f u hU hRU hR hco hu heq hf0 hf h0
  have hG : ∀ y ∈ V, R * ‖spaceFDeriv u y‖ ≤ C₄ * N := fun y hy ↦ (hbds y hy).1
  have hH' : ∀ y ∈ V, R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C₄ * N := fun y hy ↦
    (hbds y hy).2.1
  have hT : ∀ y ∈ V, R ^ 2 * |timeDeriv u y| ≤ C₄ * N := fun y hy ↦ (hbds y hy).2.2
  have hhalf : cylinder z₀ (R / 2) ⊆ V := (cylinder_subset_closedCylinder z₀ _).trans
    (closedCylinder_subset_closedCylinder z₀ (by positivity) (by linarith))
  -- small cylinders around the points
  have hsmall : ∀ z ∈ cylinder z₀ (R / 2), closedCylinder z (1 / 16 * R) ⊆ V := fun z hz ↦
    closedCylinder_subset_of_mem hz
  -- the approximation by the Taylor polynomials
  have happ : ∀ z ∈ cylinder z₀ (R / 2), ∃ a, ∀ r, 0 < r → r ≤ 1 / 16 * R → ∀ y ∈ cylinder z r,
      |u y - parabPoly z (u z) (spaceFDeriv u z) (spaceFDeriv (spaceFDeriv u) z) a y| ≤
        C₁ * C₅ * N * (r / (1 / 16 * R)) ^ (2 + α) := fun z hz ↦ by
    have hzV := hsmall z hz
    have hzR := hzV.trans hVR
    obtain ⟨-, a, ha⟩ := hloc U z R (1 / 16) Φ S (C₄ * N) (C₄ * N) A b c f u hU (hzR.trans hRU) hR
      (by norm_num) (by norm_num) (hco.mono hα.le hκ hzR hR le_rfl) hu
      (fun x hx ↦ heq x (hzR hx)) (fun x hx ↦ hf0 x (hzR hx))
      (fun x hx ↦ hf x (hzR hx) z (hVR (hhalf hz))) (fun x hx ↦ h0 x (hzR hx))
      (fun x hx ↦ hG x (hzV hx)) fun x hx ↦ hH' x (hzV hx)
    refine ⟨a, fun r hr hrρ y hy ↦ (ha r hr hrρ y hy).trans ?_⟩
    rw [mul_assoc C₁ C₅]
    gcongr
    have h1 : ((1 : ℝ) / 16) ^ (2 + α) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
    calc S + Φ + (1 / 16) ^ 2 * (C₄ * N) + (1 / 16) ^ (2 + α) * (C₄ * N) ≤
          N + 1 * (C₄ * N) + 1 * (C₄ * N) := by
          gcongr
          norm_num
      _ = _ := by rw [hC₅]; ring
  have hle : C₄ * N ≤ (C₄ + (C₇ + (C₈ + d * Λ * C₇) + C₉)) * N := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨fun y hy ↦ ⟨(hG y (hhalf hy)).trans hle, (hH' y (hhalf hy)).trans hle,
    (hT y (hhalf hy)).trans hle⟩, fun y hy z hz ↦ ?_⟩
  have hδ : 0 ≤ (parabolicDist y z / R) ^ α :=
    Real.rpow_nonneg (div_nonneg (parabolicDist_nonneg y z) hR.le) _
  obtain ⟨h1, h2⟩ := hessian_timeDeriv_sub_le_of_near (V := cylinder z₀ (R / 2)) (A := A) (u := u)
    (s := 1 / 32) (P := C₄ * N) (M := C₇ * N) (M' := C₈ * N) hα.le hR (by positivity)
    (by positivity) (by positivity) (by positivity) hΛ0
    (fun z hz ↦ (hco.upper z (hVR (hhalf hz))).trans (le_max_left Lam 0))
    (fun y hy ↦ hH' y (hhalf hy)) (fun y hy ↦ hT y (hhalf hy)) (fun y hy z hz hyz hd0 h ↦ by
    replace h : parabolicDist y z ≤ 1 / 16 * R / 2 := by linarith
    have hp0 := parabolicDist_nonneg y z
    set δ := (parabolicDist y z / R) ^ α with hδ
    have hδ0 : 0 ≤ δ := by positivity
    obtain ⟨a, ha⟩ := happ z hz
    obtain ⟨a', ha'⟩ := happ y hy
    have hyU := hRU (hVR (hhalf hy))
    have hzU := hRU (hVR (hhalf hz))
    have h1 := hcomp z y (1 / 16 * R) (C₁ * C₅ * N) _ _ _ _ _ _ _ _ u (by positivity)
      (by positivity) (hu.spaceFDeriv_symm hU hzU) (hu.spaceFDeriv_symm hU hyU) ha ha' hyz hd0 h
    have h2 : (parabolicDist y z / (1 / 16 * R)) ^ α = 16 ^ α * δ := by
      rw [hδ, ← Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      field_simp
    rw [h2, norm_bilin_sub_rev] at h1
    have h3 : R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖ ≤
        C₇ * N * δ := by
      calc _ = 256 * ((1 / 16 * R) ^ 2 *
            ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖) := by ring
        _ ≤ 256 * (C₃ * (C₁ * C₅ * N) * (16 ^ α * δ)) := by gcongr
        _ = 256 * (C₃ * (C₁ * C₅) * 16 ^ α) * N * δ := by ring
    have hzV := hsmall z hz
    have hzR := hzV.trans hVR
    have h4 := abs_frozen_sub_le hα.le hα1.le hR hκ (by positivity) (by linarith)
      (hzR.trans hRU) (hco.mono hα.le hκ hzR hR le_rfl) hu (fun x hx ↦ heq x (hzR hx))
      (fun x hx ↦ hf x (hzR hx) z (hVR (hhalf hz))) (fun x hx ↦ h0 x (hzR hx))
      (fun x hx ↦ hG x (hzV hx)) (fun x hx ↦ hH' x (hzV hx)) (fun x hx ↦ hT x (hzV hx))
      (mem_closedCylinder_of_parabolicDist_le hyz (by linarith : _ ≤ 1 / 16 * R))
    have h6 : Φ + 2 * κ * (C₄ * N) + κ * S + (d + 3) * κ * (C₄ * N) + 3 * κ * (C₄ * N) ≤
        C₈ * N := by
      calc _ ≤ N + 2 * κ * (C₄ * N) + κ * N + (d + 3) * κ * (C₄ * N) + 3 * κ * (C₄ * N) := by
            gcongr
        _ = _ := by rw [hC₈]; ring
    exact ⟨h3, h4.trans (mul_le_mul_of_nonneg_right h6 hδ0)⟩) y hy z hz
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right ?_ hδ), h2.trans (mul_le_mul_of_nonneg_right ?_ hδ)⟩
  · have : 0 ≤ (C₄ + (C₈ + d * Λ * C₇)) * N := by positivity
    rw [hC₉]
    linarith
  · have : 0 ≤ (C₄ + C₇) * N := by positivity
    rw [hC₉]
    linarith

end EllipticRegularity.Parabolic
