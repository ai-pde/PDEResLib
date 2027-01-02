import PDEResLib.EllipticRegularity.Elliptic.Schauder.QuadraticDecay
import PDEResLib.EllipticRegularity.Kinetic.Schauder.Comparison

/-!
# Pointwise approximation by polynomials of kinetic degree two

If `L f` is Hölder continuous at `z`, then a polynomial of kinetic degree two approximates `f` on
all cylinders `Q_r(z)` with an error of the order `r^{2+α}`.

## Main results

* `exists_kinPoly_approx_step`: one step, from `Q_r(z)` to `Q_{θr}(z)`.
* `exists_kinetic_approximation`: the approximation on all scales.

## References

* C. Imbert, C. Mouhot, *The Schauder estimate in kinetic theory with application to a toy nonlinear
  model*, Ann. H. Lebesgue 4 (2021).
-/

open MeasureTheory Metric Set EllipticRegularity.Parabolic
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **One step of the approximation.** If `|f − p| ≤ Y` and `|L f − f₀| ≤ E` on `Q_r(z)` for a
polynomial `p` of kinetic degree two with `L p = f₀`, then there is another one which differs from
`f` by at most `C (θ³ Y + r² E)` on the cylinders `Q_{θr}(z)`. -/
theorem exists_kinPoly_approx_step (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (U : Set (Phase d)) (z : Phase d) (r f₀ E Y c a : ℝ) (f : Phase d → ℝ)
        (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam → IsOpen U → IsKineticC2On f U →
      cyl z r ⊆ U → 0 < r → 0 < E → (∀ y ∈ cyl z r, |kolmogorovOp A f y - f₀| ≤ E) →
      (∀ v v', B v v' = B v' v) → a - hessianTrace A B = f₀ →
      (∀ y ∈ cyl z r, |f y - kinPoly z c l B a y| ≤ Y) →
      ∃ c' l' B' a', (∀ v v', B' v v' = B' v' v) ∧ a' - hessianTrace A B' = f₀ ∧
        ∀ θ, 0 < θ → θ ≤ 1 / 256 → ∀ y ∈ cyl z (θ * r),
          |f y - kinPoly z c' l' B' a' y| ≤ C * (θ ^ 3 * Y + r ^ 2 * E) := by
  obtain ⟨C₁, hC₁, happ⟩ := exists_parabPoly_approx_of_isKineticC2On d hlam Lam
  refine ⟨64 * C₁, by positivity,
    fun A U z r f₀ E Y c a f l B hlow hup hU hf hsub hr hE hε hB htr hY ↦ ?_⟩
  set s := r / 4 with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨hw, hLw⟩ := hf.sub (A := A) (contDiff_kinPoly (z := z) (c := c) (l := l) (B := B)
    (a := a)).isKineticC2On hU
  have hmap : ∀ t, 0 < t → (kinetic d).map z s '' cyl 0 t = cyl z (s * t) :=
    fun t ht ↦ (kinetic d).map_cyl z s t hs0 ht
  have hm4 : ∀ y ∈ cyl 0 4, (kinetic d).map z s y ∈ cyl z r := fun y hy ↦ by
    have h := mem_image_of_mem ((kinetic d).map z s) hy
    rwa [hmap 4 (by norm_num), hs, div_mul_cancel₀ _ (by norm_num)] at h
  obtain ⟨c', l', B', hB', hp⟩ := happ A hlow hup _ _ Y (r ^ 2 * E) (C₁ * (r ^ 2 * E))
    (hU.preimage (contDiff_kinetic_map z s).continuous) (hw.comp_map z s)
    (fun y hy ↦ hsub (hm4 y hy)) (fun y hy ↦ hY _ (hm4 y hy)) (fun y hy ↦ by
      rw [kolmogorovOp_comp_map, hLw _ (hsub (hm4 y hy)), kolmogorovOp_kinPoly hB, htr, abs_mul,
        abs_sq]
      refine mul_le_mul ?_ (hε _ (hm4 y hy)) (abs_nonneg _) (sq_nonneg r)
      exact pow_le_pow_left₀ hs0.le (by linarith) 2) (by positivity)
  refine ⟨c + c', l + s⁻¹ • l', B + (s ^ 2)⁻¹ • B', a + (s ^ 2)⁻¹ * hessianTrace A B',
    fun v v' ↦ ?_, ?_, fun θ hθ hθ1 y hy ↦ ?_⟩
  · simp only [add_apply, smul_apply, hB v v', hB' v v']
  · rw [hessianTrace_add, hessianTrace_smul, ← htr]
    ring
  · obtain ⟨q, hq, rfl⟩ : y ∈ (kinetic d).map z s '' cyl 0 (4 * θ) := by
      rwa [hmap _ (by positivity), hs, show r / 4 * (4 * θ) = θ * r by ring]
    have h := hp (4 * θ) (by positivity) (by linarith) q hq
    rw [← kinPoly_comp_map (z := z) hs0.ne', Function.comp_apply, sub_sub] at h
    rw [← kinPoly_add]
    refine h.trans ?_
    have h1 : 0 ≤ C₁ * (r ^ 2 * E) := by positivity
    linarith

/-- **Improvement of the approximation** from `Q_r(z)` to `Q_{θr}(z)`, for a function `f` of the
kinetic class with `|L f − f₀| ≤ M (r/ρ)^α` on the cylinders `Q_r(z)`, `r ≤ ρ`. -/
theorem exists_improved_kinetic_approximation (d : ℕ) {α : ℝ} (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (U : Set (Phase d))
        (z : Phase d) (ρ f₀ M : ℝ) (f : Phase d → ℝ),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam → IsOpen U → IsKineticC2On f U →
      cyl z ρ ⊆ U → 0 < ρ → 0 < M →
      (∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r, |kolmogorovOp A f y - f₀| ≤ M * (r / ρ) ^ α) →
      ∀ (r Y c l B a), 0 < r → r ≤ ρ → (∀ v v', B v v' = B v' v) →
        a - hessianTrace A B = f₀ → (∀ y ∈ cyl z r, |f y - kinPoly z c l B a y| ≤ Y) →
        ∃ c' l' B' a', (∀ v v', B' v v' = B' v' v) ∧ a' - hessianTrace A B' = f₀ ∧
          ∀ y ∈ cyl z (θ * r), |f y - kinPoly z c' l' B' a' y| ≤
            θ ^ (2 + α) / 2 * Y + C * (ρ ^ 2 * M) * (r / ρ) ^ (2 + α) := by
  obtain ⟨C, hC, hstep⟩ := exists_kinPoly_approx_step d hlam Lam
  obtain ⟨θ, hθ, hθ1, hCθ⟩ := exists_mul_cube_le (C := C) hα1 (by norm_num : (0 : ℝ) < 1 / 256)
  refine ⟨θ, C, hθ, hθ1.trans_lt (by norm_num), hC,
    fun A U z ρ f₀ M f hlow hup hU hf hsub hρ hM hε r Y c l B a hr hrρ hB htr hY ↦ ?_⟩
  obtain ⟨c', l', B', a', hB', htr', h⟩ := hstep A U z r f₀ (M * (r / ρ) ^ α) Y c a f l B hlow hup
    hU hf (((kinetic d).cyl_mono z hrρ).trans hsub) hr (by positivity) (hε r hr hrρ) hB htr hY
  refine ⟨c', l', B', a', hB', htr', fun y hy ↦ (h θ hθ hθ1 y hy).trans ?_⟩
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY z (self_mem_cyl z hr))
  rw [mul_assoc C, ← sq_mul_rpow_div_eq hr hρ, mul_add, ← mul_assoc]
  gcongr

/-- **Pointwise approximation by polynomials of kinetic degree two.** Let `f` be a function of the
kinetic class near `Q_ρ(z)` with `|f| ≤ X` on `Q_ρ(z)` and `|L f − f₀| ≤ M (r/ρ)^α` on `Q_r(z)`,
`r ≤ ρ`. Then there is a polynomial which approximates `f` on all cylinders `Q_r(z)` with the error
`C N (r/ρ)^{2+α}`, where `N = X + ρ² |f₀| + ρ² M`. -/
theorem exists_kinetic_approximation (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (U : Set (Phase d)) (z : Phase d) (ρ f₀ M X : ℝ) (f : Phase d → ℝ),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam → IsOpen U → IsKineticC2On f U →
      cyl z ρ ⊆ U → 0 < ρ → 0 < M →
      (∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r, |kolmogorovOp A f y - f₀| ≤ M * (r / ρ) ^ α) →
      (∀ y ∈ cyl z ρ, |f y| ≤ X) →
      ∃ c l B a, (∀ v v', B v v' = B v' v) ∧ ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r,
        |f y - kinPoly z c l B a y| ≤
          C * (X + ρ ^ 2 * |f₀| + ρ ^ 2 * M) * (r / ρ) ^ (2 + α) := by
  obtain ⟨θ, C₁, hθ, hθ1, hC₁, hstep⟩ := exists_improved_kinetic_approximation d hα1 hlam Lam
  obtain ⟨C₂, hC₂, hiter⟩ := (kineticQuadraticSpace d le_top).exists_approximation_of_improvement
    le_top (by positivity : 0 ≤ 2 + α) (by linarith) hθ hθ1
  refine ⟨C₂ * (1 + 1 + C₁), by positivity,
    fun A U z ρ f₀ M X f hlow hup hU hf hsub hρ hM hε hX ↦ ?_⟩
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX z (self_mem_cyl z hρ))
  have hc : ∀ {r c l B a}, r ≤ ρ → ContinuousOn (f - kinPoly z c l B a) (cyl z r) := fun hr ↦
    (hf.continuousOn.mono (((kinetic d).cyl_mono z hr).trans hsub)).sub
      (contDiff_kinPoly (n := 0)).continuous.continuousOn
  have hstart : eLpNorm (f - kinPoly z 0 0 0 f₀) ⊤ ((kinetic d).avgMeasure z ρ) ≤
      ENNReal.ofReal (X + 1 * (ρ ^ 2 * |f₀|)) := by
    refine (eLpNorm_top_avgMeasure_cyl_le_iff hρ (by positivity) (hc le_rfl)).2 fun y hy ↦ ?_
    refine (abs_sub (f y) (kinPoly z 0 0 0 f₀ y)).trans (add_le_add (hX y hy) ?_)
    obtain ⟨h1, h2, -⟩ := mem_cyl.1 hy
    rw [show kinPoly z 0 0 0 f₀ y = f₀ * (y.1 - z.1) by simp [kinPoly, parabPoly, quadPoly],
      abs_mul, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by nlinarith⟩) (abs_nonneg _)
  obtain ⟨p, hp, hpu⟩ := hiter {p | ∃ c l B a, (∀ v v', B v v' = B v' v) ∧
      a - hessianTrace A B = f₀ ∧ p = kinPoly z c l B a} z ρ _ (C₁ * (ρ ^ 2 * M)) f _
    (fun _ ⟨c, l, B, a, hB, _, hp⟩ ↦ (mem_kineticQuadraticSpace z).2 ⟨c, l, B, a, hB, hp⟩) hρ
    (by positivity) (by positivity) ⟨0, 0, 0, f₀, fun _ _ ↦ rfl, by simp [hessianTrace], rfl⟩
    hstart (by
      rintro r Y p hr hrρ hY ⟨c, l, B, a, hB, htr, rfl⟩ hpY
      obtain ⟨c', l', B', a', hB', htr', h⟩ := hstep A U z ρ f₀ M f hlow hup hU hf hsub hρ hM hε r Y
        c l B a hr hrρ hB htr ((eLpNorm_top_avgMeasure_cyl_le_iff hr hY (hc hrρ)).1 hpY)
      exact ⟨_, ⟨c', l', B', a', hB', htr', rfl⟩,
        (eLpNorm_top_avgMeasure_cyl_le_iff (by positivity) (by positivity)
          (hc ((mul_le_of_le_one_left hr.le hθ1.le).trans hrρ))).2 h⟩)
  obtain ⟨c, l, B, a, hB, rfl⟩ := (mem_kineticQuadraticSpace z).1 hp
  refine ⟨c, l, B, a, hB, fun r hr hrρ y hy ↦ ((eLpNorm_top_avgMeasure_cyl_le_iff hr (by positivity)
    (hc hrρ)).1 (hpu r hr hrρ) y hy).trans ?_⟩
  rw [mul_assoc C₂ (1 + 1 + C₁)]
  gcongr
  exact weighted_add_three_le hX0 (by positivity) (by positivity) zero_le_one hC₁.le

end EllipticRegularity.Kinetic
