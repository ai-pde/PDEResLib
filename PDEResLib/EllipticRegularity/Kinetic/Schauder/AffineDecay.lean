import PDEResLib.EllipticRegularity.Kinetic.Schauder.Decay

/-!
# Pointwise approximation by affine functions of the velocity

If `L f` is bounded, then an affine function of the velocity approximates `f` on all cylinders
`Q_r(z)` with an error of the order `r^{1+α}`, for every `α < 1`.

## Main results

* `exists_kinetic_affine_step`: one step, from `Q_r(z)` to `Q_{θr}(z)`.
* `exists_kinetic_affine_approximation`: the approximation on all scales.
-/

open MeasureTheory Metric Set EllipticRegularity.Parabolic
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **One step of the approximation by affine functions.** If `|f − p| ≤ Y` and `|L f| ≤ E` on
`Q_r(z)` for an affine function `p` of the velocity, then there is another one which differs from
`f` by at most `C (θ² Y + r² E)` on the cylinders `Q_{θr}(z)`. -/
theorem exists_kinetic_affine_step (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (U : Set (Phase d)) (z : Phase d) (r E Y c : ℝ) (f : Phase d → ℝ)
        (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam → IsOpen U → IsKineticC2On f U →
      cyl z r ⊆ U → 0 < r → 0 < E → (∀ y ∈ cyl z r, |kolmogorovOp A f y| ≤ E) →
      (∀ y ∈ cyl z r, |f y - kinPoly z c l 0 0 y| ≤ Y) →
      ∃ c' l', ∀ θ, 0 < θ → θ ≤ 1 / 256 → ∀ y ∈ cyl z (θ * r),
        |f y - kinPoly z c' l' 0 0 y| ≤ C * (θ ^ 2 * Y + r ^ 2 * E) := by
  obtain ⟨C, hC, hstep⟩ := exists_kinPoly_approx_step d hlam Lam
  obtain ⟨K, hK, hcoeff⟩ := exists_kinPoly_coeff_le d
  refine ⟨C + 2 * 256 ^ 2 * (K * (C + 1)), by positivity,
    fun A U z r E Y c f l hlow hup hU hf hsub hr hE hε hY ↦ ?_⟩
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY z (self_mem_cyl z hr))
  have hE0 : 0 ≤ r ^ 2 * E := by positivity
  obtain ⟨c', l', B', a', hB', -, h⟩ := hstep A U z r 0 E Y c 0 f l 0 hlow hup hU hf hsub hr hE
    (by simpa using hε) (fun _ _ ↦ rfl) (by simp [hessianTrace]) hY
  obtain ⟨-, -, h1, h2⟩ := hcoeff z (1 / 256 * r) ((C + 1) * (Y + r ^ 2 * E)) (c' - c) (a' - 0)
    (l' - l) (B' - 0) (by positivity) (by simpa using hB') fun y hy ↦ by
      rw [← kinPoly_sub, Pi.sub_apply, ← sub_sub_sub_cancel_left _ _ (f y)]
      refine (abs_sub _ _).trans ((add_le_add (hY y ((kinetic d).cyl_mono z (by linarith) hy))
        (h _ (by norm_num) le_rfl y hy)).trans ?_)
      linarith [(by positivity : 0 ≤ C * Y)]
  refine ⟨c', l', fun θ hθ hθ1 y hy ↦ ?_⟩
  have h4 : |kinPoly z c' l' B' a' y - kinPoly z c' l' 0 0 y| ≤
      2 * 256 ^ 2 * (K * (C + 1)) * (θ ^ 2 * (Y + r ^ 2 * E)) := by
    rw [← Pi.sub_apply, kinPoly_sub]
    refine (abs_kinPoly_le hy).trans ?_
    simp only [sub_self, abs_zero, norm_zero, zero_mul, zero_add]
    linarith [(by positivity : 0 ≤ ‖B' - 0‖ * (θ * r) ^ 2),
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 256 ^ 2 * θ ^ 2)]
  refine (abs_sub_le _ (kinPoly z c' l' B' a' y) _).trans
    ((add_le_add (h θ hθ hθ1 y hy) h4).trans ?_)
  have hθ2 : θ ≤ 1 := by linarith
  have h5 : θ ^ 2 * (r ^ 2 * E) ≤ r ^ 2 * E := mul_le_of_le_one_left hE0 (pow_le_one₀ hθ.le hθ2)
  rw [add_mul, mul_add (θ ^ 2)]
  gcongr C * (?_ * Y + _) + _ * (_ + ?_)
  exact pow_le_pow_of_le_one hθ.le hθ2 (by norm_num)

/-- **Pointwise approximation by affine functions of the velocity** for a bounded right side. Let
`f` be a function of the kinetic class with `|f| ≤ X` and `|L f| ≤ N` on `Q_ρ(z)`. Then there is an
affine function of the velocity which approximates `f` on all cylinders `Q_r(z)` with the error
`C (X + ρ² N) (r/ρ)^{1+α}`. -/
theorem exists_kinetic_affine_approximation (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (U : Set (Phase d)) (z : Phase d) (ρ N X : ℝ) (f : Phase d → ℝ),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam → IsOpen U → IsKineticC2On f U →
      cyl z ρ ⊆ U → 0 < ρ → 0 < N → (∀ y ∈ cyl z ρ, |kolmogorovOp A f y| ≤ N) →
      (∀ y ∈ cyl z ρ, |f y| ≤ X) → ∃ c l, ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r,
        |f y - kinPoly z c l 0 0 y| ≤ C * (X + ρ ^ 2 * N) * (r / ρ) ^ (1 + α) := by
  obtain ⟨C₁, hC₁, hstep⟩ := exists_kinetic_affine_step d hlam Lam
  obtain ⟨θ, hθ, hθ1, hCθ⟩ := exists_mul_rpow_le_mul_rpow (by linarith : 1 + α < 2) C₁
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 256)
  rw [Real.rpow_two] at hCθ
  obtain ⟨C₂, hC₂, hiter⟩ := exists_pointwise_approximation_of_improvement
    (kineticAffineSpace d le_top) (fun p hp ↦ by
      obtain ⟨c, l, rfl⟩ := (mem_kineticAffineSpace 0).1 hp
      exact (contDiff_kinPoly (n := 0)).continuous) (β := 1 + α) (by positivity) (by linarith) hθ
    (hθ1.trans (by norm_num))
  refine ⟨C₂ * (1 + C₁), by positivity, fun A U z ρ N X f hlow hup hU hf hsub hρ hN hε hX ↦ ?_⟩
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX z (self_mem_cyl z hρ))
  obtain ⟨p, hp, hpu⟩ := hiter {p | ∃ c l, p = kinPoly z c l 0 0} z ρ X (C₁ * (ρ ^ 2 * N)) f _
    (fun _ hp ↦ (mem_kineticAffineSpace z).2 hp) hρ (hf.continuousOn.mono hsub) (by positivity)
    ⟨0, 0, rfl⟩ (by simpa [kinPoly, parabPoly, quadPoly] using hX) (by
      rintro r Y _ hr hrρ ⟨c, l, rfl⟩ hY
      have hrsub := (kinetic d).cyl_mono z hrρ
      have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY z (self_mem_cyl z hr))
      obtain ⟨c', l', h⟩ := hstep A U z r N Y c f l hlow hup hU hf (hrsub.trans hsub) hr hN
        (fun y hy ↦ hε y (hrsub hy)) hY
      refine ⟨_, ⟨c', l', rfl⟩, fun y hy ↦ (h θ hθ hθ1.le y hy).trans ?_⟩
      have h1 : (r / ρ) ^ 2 ≤ (r / ρ) ^ (1 + α) := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hr hρ) ((div_le_one hρ).2 hrρ)
          (by linarith)
      calc _ = C₁ * θ ^ 2 * Y + C₁ * (ρ ^ 2 * N) * (r / ρ) ^ 2 := by field_simp
        _ ≤ _ := by gcongr; linarith)
  obtain ⟨c, l, rfl⟩ := (mem_kineticAffineSpace z).1 hp
  refine ⟨c, l, fun r hr hrρ y hy ↦ (hpu r hr hrρ y hy).trans ?_⟩
  rw [mul_assoc C₂ (1 + C₁)]
  gcongr
  linarith [(by positivity : 0 ≤ C₁ * X), (by positivity : 0 ≤ ρ ^ 2 * N)]

end EllipticRegularity.Kinetic
