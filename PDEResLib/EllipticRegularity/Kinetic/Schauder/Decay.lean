import PDEResLib.EllipticRegularity.Elliptic.Schauder.QuadraticDecay
import PDEResLib.EllipticRegularity.Kinetic.Schauder.Comparison

/-!
# Pointwise approximation by polynomials of kinetic degree two

If `L f` is Hölder continuous at `z`, then a polynomial of kinetic degree two approximates `f` on
all cylinders `Q_r(z)` with an error of the order `r^{2+α}`.

## Main results

* `exists_pointwise_approximation_of_improvement`: the iteration over all scales in the maximum
  norm, for any approximation space of continuous functions.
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

/-- **Approximation by improvement in the maximum norm.** Let `P` be a set of elements of an
approximation space of continuous functions with the growth exponent `m < β`. If every approximation
of a continuous function `f` in `P` on `Q_r(z)` has an improvement on `Q_{θr}(z)`, then one element
of the space approximates `f` on all `Q_r(z)`, `r ≤ ρ`, with an error of the order `β`. -/
theorem exists_pointwise_approximation_of_improvement {m : ℝ}
    (V : ApproximationSpace (kinetic d) ⊤ m) (hV : ∀ p ∈ V.carrier, Continuous p) {β θ : ℝ}
    (hβ : 0 ≤ β) (hmβ : m < β) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Set (Phase d → ℝ)) (z : Phase d) (ρ X N : ℝ) (f p₀ : Phase d → ℝ),
      P ⊆ V.carrier → 0 < ρ → ContinuousOn f (cyl z ρ) → 0 ≤ N → p₀ ∈ P →
      (∀ y ∈ cyl z ρ, |f y - p₀ y| ≤ X) →
      (∀ (r Y : ℝ) (p : Phase d → ℝ), 0 < r → r ≤ ρ → p ∈ P → (∀ y ∈ cyl z r, |f y - p y| ≤ Y) →
        ∃ p' ∈ P, ∀ y ∈ cyl z (θ * r), |f y - p' y| ≤ θ ^ β / 2 * Y + N * (r / ρ) ^ β) →
      ∃ p ∈ V.carrier, ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r,
        |f y - p y| ≤ C * (X + N) * (r / ρ) ^ β := by
  obtain ⟨C, hC, hiter⟩ := V.exists_approximation_of_improvement le_top hβ hmβ hθ hθ1
  refine ⟨C, hC, fun P z ρ X N f p₀ hP hρ hf hN hp₀ hX hstep ↦ ?_⟩
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX z (self_mem_cyl z hρ))
  have hc : ∀ {r p}, r ≤ ρ → p ∈ V.carrier → ContinuousOn (f - p) (cyl z r) := fun hr hp ↦
    (hf.mono ((kinetic d).cyl_mono z hr)).sub (hV _ hp).continuousOn
  obtain ⟨p, hp, hpu⟩ := hiter P z ρ X N f p₀ hP hρ hX0 hN hp₀
    ((eLpNorm_top_avgMeasure_cyl_le_iff hρ hX0 (hc le_rfl (hP hp₀))).2 hX)
    fun r Y p hr hrρ hY hp h ↦ by
      obtain ⟨p', hp', h'⟩ := hstep r Y p hr hrρ hp
        ((eLpNorm_top_avgMeasure_cyl_le_iff hr hY (hc hrρ (hP hp))).1 h)
      exact ⟨p', hp', (eLpNorm_top_avgMeasure_cyl_le_iff (by positivity) (by positivity)
        (hc ((mul_le_of_le_one_left hr.le hθ1.le).trans hrρ) (hP hp'))).2 h'⟩
  exact ⟨p, hp, fun r hr hrρ ↦
    (eLpNorm_top_avgMeasure_cyl_le_iff hr (by positivity) (hc hrρ hp)).1 (hpu r hr hrρ)⟩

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
  obtain ⟨s, rfl⟩ : ∃ s, r = s * 4 := ⟨r / 4, by ring⟩
  have hs0 : 0 < s := by linarith
  obtain ⟨hw, hLw⟩ := hf.sub (A := A) (contDiff_kinPoly (z := z) (c := c) (l := l) (B := B)
    (a := a)).isKineticC2On hU
  have hm4 : ∀ y ∈ cyl 0 4, (kinetic d).map z s y ∈ cyl z (s * 4) := fun y ↦
    (kinetic_map_mem_cyl_zero_iff z y hs0).2
  obtain ⟨c', l', B', hB', hp⟩ := happ A hlow hup _ _ Y ((s * 4) ^ 2 * E) (C₁ * ((s * 4) ^ 2 * E))
    (hU.preimage (contDiff_kinetic_map z s).continuous) (hw.comp_map z s)
    (fun y hy ↦ hsub (hm4 y hy)) (fun y hy ↦ hY _ (hm4 y hy)) (fun y hy ↦ by
      rw [kolmogorovOp_comp_map, hLw _ (hsub (hm4 y hy)), kolmogorovOp_kinPoly hB, htr, abs_mul,
        abs_sq]
      gcongr
      exacts [by linarith, hε _ (hm4 y hy)]) (by positivity)
  refine ⟨c + c', l + s⁻¹ • l', B + (s ^ 2)⁻¹ • B', a + (s ^ 2)⁻¹ * hessianTrace A B',
    fun v v' ↦ ?_, ?_, fun θ hθ hθ1 y hy ↦ ?_⟩
  · simp only [add_apply, smul_apply, hB v v', hB' v v']
  · rw [hessianTrace_add, hessianTrace_smul, ← htr]
    ring
  · obtain ⟨q, rfl⟩ := (kinetic d).surjective_map z s hs0 y
    rw [show θ * (s * 4) = s * (4 * θ) by ring, kinetic_map_mem_cyl_zero_iff z q hs0] at hy
    have h := hp (4 * θ) (by positivity) (by linarith) q hy
    rw [← kinPoly_comp_map (z := z) hs0.ne', Function.comp_apply, sub_sub] at h
    rw [← kinPoly_add]
    refine h.trans ?_
    linarith [(by positivity : 0 ≤ C₁ * ((s * 4) ^ 2 * E))]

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
  obtain ⟨C₂, hC₂, hiter⟩ := exists_pointwise_approximation_of_improvement
    (kineticQuadraticSpace d le_top) (fun p hp ↦ by
      obtain ⟨c, l, B, a, -, rfl⟩ := (mem_kineticQuadraticSpace 0).1 hp
      exact (contDiff_kinPoly (n := 0)).continuous) (β := 2 + α) (by positivity) (by linarith) hθ
    hθ1
  refine ⟨C₂ * (1 + 1 + C₁), by positivity,
    fun A U z ρ f₀ M X f hlow hup hU hf hsub hρ hM hε hX ↦ ?_⟩
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX z (self_mem_cyl z hρ))
  have hstart : ∀ y ∈ cyl z ρ, |f y - kinPoly z 0 0 0 f₀ y| ≤ X + 1 * (ρ ^ 2 * |f₀|) := by
    intro y hy
    refine (abs_sub _ _).trans (add_le_add (hX y hy) ?_)
    obtain ⟨h1, h2, -⟩ := mem_cyl.1 hy
    rw [show kinPoly z 0 0 0 f₀ y = f₀ * (y.1 - z.1) by simp [kinPoly, parabPoly, quadPoly],
      mul_comm, abs_mul, one_mul]
    gcongr
    exact abs_le.2 ⟨by linarith, by nlinarith⟩
  obtain ⟨p, hp, hpu⟩ := hiter {p | ∃ c l B a, (∀ v v', B v v' = B v' v) ∧
      a - hessianTrace A B = f₀ ∧ p = kinPoly z c l B a} z ρ _ (C₁ * (ρ ^ 2 * M)) f _
    (fun _ ⟨c, l, B, a, hB, _, hp⟩ ↦ (mem_kineticQuadraticSpace z).2 ⟨c, l, B, a, hB, hp⟩) hρ
    (hf.continuousOn.mono hsub) (by positivity)
    ⟨0, 0, 0, f₀, fun _ _ ↦ rfl, by simp [hessianTrace], rfl⟩ hstart (by
      rintro r Y _ hr hrρ ⟨c, l, B, a, hB, htr, rfl⟩ hY
      obtain ⟨c', l', B', a', hB', htr', h⟩ :=
        hstep A U z ρ f₀ M f hlow hup hU hf hsub hρ hM hε r Y c l B a hr hrρ hB htr hY
      exact ⟨_, ⟨c', l', B', a', hB', htr', rfl⟩, h⟩)
  obtain ⟨c, l, B, a, hB, rfl⟩ := (mem_kineticQuadraticSpace z).1 hp
  refine ⟨c, l, B, a, hB, fun r hr hrρ y hy ↦ (hpu r hr hrρ y hy).trans ?_⟩
  rw [mul_assoc C₂ (1 + 1 + C₁)]
  gcongr
  exact weighted_add_three_le hX0 (by positivity) (by positivity) zero_le_one hC₁.le

end EllipticRegularity.Kinetic
