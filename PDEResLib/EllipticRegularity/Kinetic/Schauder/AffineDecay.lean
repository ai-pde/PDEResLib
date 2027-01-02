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
  obtain ⟨c', l', B', a', hB', -, h⟩ := hstep A U z r 0 E Y c 0 f l 0 hlow hup hU hf hsub hr hE
    (by simpa using hε) (fun _ _ ↦ rfl) (by simp [hessianTrace]) hY
  have hE0 : 0 ≤ r ^ 2 * E := by positivity
  obtain ⟨-, -, h1, h2⟩ := hcoeff z (1 / 256 * r) ((C + 1) * (Y + r ^ 2 * E)) (c' - c) (a' - 0)
    (l' - l) (B' - 0) (by positivity) (by simpa using hB') fun y hy ↦ by
      rw [← kinPoly_sub, Pi.sub_apply, abs_sub_comm]
      refine (abs_sub_le _ (f y) _).trans ?_
      rw [abs_sub_comm _ (f y)]
      have h1 := hY y ((kinetic d).cyl_mono z (by linarith) hy)
      have h2 := h _ (by norm_num) le_rfl y hy
      have h3 : C * ((1 / 256) ^ 3 * Y) ≤ C * Y := by gcongr; linarith
      linarith
  refine ⟨c', l', fun θ hθ hθ1 y hy ↦ ?_⟩
  have h3 := h θ hθ hθ1 y hy
  have h4 : |kinPoly z c' l' B' a' y - kinPoly z c' l' 0 0 y| ≤
      2 * 256 ^ 2 * (K * (C + 1)) * (θ ^ 2 * (Y + r ^ 2 * E)) := by
    rw [← Pi.sub_apply, kinPoly_sub]
    refine (abs_kinPoly_le hy).trans ?_
    simp only [sub_self, abs_zero, norm_zero, zero_mul, zero_add] at h1 h2 ⊢
    have h5 : 0 ≤ ‖B' - 0‖ * (θ * r) ^ 2 := by positivity
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
      (by positivity : 0 ≤ 256 ^ 2 * θ ^ 2)
    linarith
  refine (abs_sub_le _ (kinPoly z c' l' B' a' y) _).trans ((add_le_add h3 h4).trans ?_)
  have h7 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le (by linarith)
  have h8 : θ ^ 3 * Y ≤ θ ^ 2 * Y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ.le (by linarith) (by norm_num)) hY0
  have h9 : θ ^ 2 * (r ^ 2 * E) ≤ r ^ 2 * E := mul_le_of_le_one_left hE0 h7
  rw [add_mul]
  gcongr
  linarith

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
  obtain ⟨C₂, hC₂, hiter⟩ := (kineticAffineSpace d le_top).exists_approximation_of_improvement
    le_top (by positivity : 0 ≤ 1 + α) (by linarith) hθ (hθ1.trans (by norm_num))
  refine ⟨C₂ * (1 + C₁), by positivity, fun A U z ρ N X f hlow hup hU hf hsub hρ hN hε hX ↦ ?_⟩
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX z (self_mem_cyl z hρ))
  have hc : ∀ {r c l}, r ≤ ρ → ContinuousOn (f - kinPoly z c l 0 0) (cyl z r) := fun hr ↦
    (hf.continuousOn.mono (((kinetic d).cyl_mono z hr).trans hsub)).sub
      (contDiff_kinPoly (n := 0)).continuous.continuousOn
  have h0 : kinPoly z 0 0 0 0 = 0 := funext fun y ↦ by simp [kinPoly, parabPoly, quadPoly]
  obtain ⟨p, hp, hpu⟩ := hiter {p | ∃ c l, p = kinPoly z c l 0 0} z ρ X (C₁ * (ρ ^ 2 * N)) f _
    (fun _ hp ↦ (mem_kineticAffineSpace z).2 hp) hρ hX0 (by positivity) ⟨0, 0, rfl⟩
    ((eLpNorm_top_avgMeasure_cyl_le_iff hρ hX0 (hc le_rfl)).2 fun y hy ↦ by
      simpa [h0] using hX y hy) (by
      rintro r Y p hr hrρ hY ⟨c, l, rfl⟩ hpY
      obtain ⟨c', l', h⟩ := hstep A U z r N Y c f l hlow hup hU hf
        (((kinetic d).cyl_mono z hrρ).trans hsub) hr hN
        (fun y hy ↦ hε y ((kinetic d).cyl_mono z hrρ hy))
        ((eLpNorm_top_avgMeasure_cyl_le_iff hr hY (hc hrρ)).1 hpY)
      refine ⟨_, ⟨c', l', rfl⟩, (eLpNorm_top_avgMeasure_cyl_le_iff (by positivity) (by positivity)
        (hc ((mul_le_of_le_one_left hr.le (by linarith)).trans hrρ))).2 fun y hy ↦
          (h θ hθ hθ1.le y hy).trans ?_⟩
      have h1 : r ^ 2 * N ≤ ρ ^ 2 * N * (r / ρ) ^ (1 + α) := by
        have h2 := Real.rpow_le_rpow_of_exponent_ge (div_pos hr hρ) ((div_le_one hρ).2 hrρ)
          (by linarith : 1 + α ≤ 2)
        rw [Real.rpow_two] at h2
        calc r ^ 2 * N = ρ ^ 2 * N * (r / ρ) ^ 2 := by field_simp
          _ ≤ _ := by gcongr
      rw [Real.rpow_two] at hCθ
      have h3 := mul_le_mul_of_nonneg_right hCθ hY
      have h4 := mul_le_mul_of_nonneg_left h1 hC₁.le
      linarith)
  obtain ⟨c, l, rfl⟩ := (mem_kineticAffineSpace z).1 hp
  refine ⟨c, l, fun r hr hrρ y hy ↦ ((eLpNorm_top_avgMeasure_cyl_le_iff hr (by positivity)
    (hc hrρ)).1 (hpu r hr hrρ) y hy).trans ?_⟩
  rw [mul_assoc C₂ (1 + C₁)]
  gcongr
  have h1 : 0 ≤ C₁ * X := by positivity
  have h2 : 0 ≤ ρ ^ 2 * N := by positivity
  linarith

end EllipticRegularity.Kinetic
