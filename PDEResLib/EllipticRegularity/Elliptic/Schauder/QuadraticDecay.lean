import PDEResLib.EllipticRegularity.Elliptic.Schauder.Decay
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Quadratic
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.DecayIteration

/-!
# Decay towards polynomials of degree two

Let `u` be a weak solution of `−∇·(A₀ ∇u) = f` with a constant matrix `A₀`. If `f` is Hölder
continuous at the point `z`, then `u` is approximated on the balls `B_r(z)` by a polynomial of
degree two, with an averaged error `r^{2+α}`. Only the behavior of `f` at the point `z` is used.

## Main results

* `exists_quadratic_decay`: one step of the decay.
* `exists_quadratic_approximation`: the approximation on all balls, with bounds of the coefficients.

## References

* L. A. Caffarelli, *Interior a priori estimates for solutions of fully nonlinear equations*, Ann.
  of Math. 130 (1989).
-/

open MeasureTheory TopologicalSpace Set Metric Module
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The comparison with a solution of the homogeneous equation, for a bounded right side. -/
theorem exists_comparison_of_bounded (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : 𝔼 d) (r ε : ℝ) (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (f w : (𝔼 d) → ℝ), 0 < r →
      0 ≤ ε → (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      IsWeakSolution ⟨ball z r, isOpen_ball⟩ (fun _ ↦ A₀) 0 f 0 w →
      AEStronglyMeasurable f (volume.restrict (ball z r)) →
      (∀ᵐ x ∂volume.restrict (ball z r), |f x| ≤ ε) →
      ∃ h : (𝔼 d) → ℝ, IsWeakSolution ⟨ball z r, isOpen_ball⟩ (fun _ ↦ A₀) 0 0 0 h ∧
        eLpNorm (fun x ↦ w x - h x) 2 ((euclidean d).avgMeasure z r) ≤
          ENNReal.ofReal (C * (r ^ 2 * ε)) := by
  set q : ℝ≥0 := d + 1 with hq
  have hqR : (q : ℝ) = d + 1 := by rw [hq]; push_cast; rfl
  have hq0 : (0 : ℝ) < q := by rw [hqR]; positivity
  have hq1 : 1 < q := by
    have : (0 : ℝ≥0) < d := by exact_mod_cast d.pos
    rw [hq]
    exact lt_add_of_pos_left 1 this
  obtain ⟨C, hC, h⟩ := exists_frozen_comparison d hq1 (by rw [hqR]; linarith [hq0]) hlam Lam
  set v := volume.real (ball (0 : 𝔼 d) 1) with hv
  have hv0 : 0 < v :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C * v ^ (1 / (q : ℝ)), by positivity, fun z r ε A₀ f w hr hε hlow hup hw hfm hf ↦ ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (ball z r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hA₀ : IsEllipticCoeff ⟨ball z r, isOpen_ball⟩ lam Lam fun _ : 𝔼 d ↦ A₀ :=
    ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup⟩
  obtain ⟨g, hg, hwg⟩ := h z r (fun _ ↦ A₀) A₀ 0 0 f w 0 0 hr hw hA₀ hA₀
    (ae_of_all _ fun x ↦ by simp) le_rfl aestronglyMeasurable_const (ae_of_all _ fun x ↦ by simp)
    le_rfl (MemLp.of_bound hfm ε hf) MemLp.zero
  refine ⟨g, hg, hwg.trans ?_⟩
  have hfq : eLpNorm f q (volume.restrict (ball z r)) ≤
      ENNReal.ofReal (r ^ ((d : ℝ) / q) * v ^ (1 / (q : ℝ)) * ε) := by
    refine (eLpNorm_le_of_ae_bound hfm hf).trans_eq ?_
    rw [Measure.restrict_apply_univ, volume_ball_eq z hr, ENNReal.coe_toReal,
      ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow (by positivity) hv0.le, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, one_div]
    rfl
  have h0 : eLpNorm (0 : (𝔼 d) → 𝔼 d) 2 ((euclidean d).avgMeasure z r) = 0 := eLpNorm_zero
  rw [h0, zero_mul, add_zero, ENNReal.ofReal_zero, zero_mul, add_zero, zero_add]
  refine (mul_le_mul_right (mul_le_mul_right hfq _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : r ^ (1 - (d : ℝ) / q) * r ^ ((d : ℝ) / q) = r := by
    rw [← Real.rpow_add hr, sub_add_cancel, Real.rpow_one]
  calc C * r * (r ^ (1 - (d : ℝ) / q) * (r ^ ((d : ℝ) / q) * v ^ (1 / (q : ℝ)) * ε)) =
        C * r * (r ^ (1 - (d : ℝ) / q) * r ^ ((d : ℝ) / q)) * v ^ (1 / (q : ℝ)) * ε := by ring
    _ = _ := by rw [h1]; ring

/-- **One step of the decay.** A solution `w` of `−∇·(A₀ ∇w) = f`, `|f| ≤ ε`, in `B_r(z)` differs
on `B_{θr}(z)` from a polynomial `p` of degree two with `tr(A₀ D²p) = 0` by at most
`C (θ³ X + θ^{-d} r² ε)`, where `X` is the average of `w` over `B_r(z)`. -/
theorem exists_quadratic_decay (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C θ₁ : ℝ, 0 < C ∧ 0 < θ₁ ∧ θ₁ < 1 ∧
      ∀ (z : 𝔼 d) (r ε X : ℝ) (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (f w : (𝔼 d) → ℝ), 0 < r → 0 ≤ ε → 0 ≤ X →
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      IsWeakSolution ⟨ball z r, isOpen_ball⟩ (fun _ ↦ A₀) 0 f 0 w →
      AEStronglyMeasurable f (volume.restrict (ball z r)) →
      (∀ᵐ x ∂volume.restrict (ball z r), |f x| ≤ ε) →
      eLpNorm w 2 ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal X →
      ∃ c l B, (∀ v v', B v v' = B v' v) ∧ hessianTrace A₀ B = 0 ∧ ∀ θ, 0 < θ → θ ≤ θ₁ →
        eLpNorm (w - quadPoly z c l B) 2 ((euclidean d).avgMeasure z (θ * r)) ≤
          ENNReal.ofReal (C * (θ ^ 3 * X + (1 / θ) ^ (d : ℕ) * (r ^ 2 * ε))) := by
  obtain ⟨C₂, hC₂, hcomp⟩ := exists_comparison_of_bounded d hlam Lam
  obtain ⟨C₄, θ₀, hC₄, hθ₀, hθ₀1, happ⟩ := exists_quadratic_approx_of_const (d : ℕ) hlam Lam
  refine ⟨C₂ * (1 + C₄) + C₄, θ₀, by positivity, hθ₀, hθ₀1,
    fun z r ε X A₀ f w hr hε hX hlow hup hw hfm hf hwX ↦ ?_⟩
  obtain ⟨h, hh, hwh⟩ := hcomp z r ε A₀ f w hr hε hlow hup hw hfm hf
  set Y := C₂ * (r ^ 2 * ε) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hhX : eLpNorm h 2 ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal (X + Y) := by
    have h1 : h = w - fun x ↦ w x - h x := by
      ext x
      simp
    rw [h1, ENNReal.ofReal_add hX hY0]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add hwX hwh)
  obtain ⟨c, l, B, hB, htr, hhp⟩ := happ A₀ hlow hup z r (X + Y) h hr (by positivity) hh hhX
  refine ⟨c, l, B, hB, htr, fun θ hθ hθ₁ ↦ ?_⟩
  have hθ1 : θ ≤ 1 := hθ₁.trans hθ₀1.le
  have hθr : 0 < θ * r := by positivity
  have hθrr : θ * r ≤ r := mul_le_of_le_one_left hr.le hθ1
  have h1 : eLpNorm (fun x ↦ w x - h x) 2 ((euclidean d).avgMeasure z (θ * r)) ≤
      ENNReal.ofReal ((1 / θ) ^ (d : ℕ) * Y) := by
    refine (CylinderGeometry.eLpNorm_avgMeasure_le (G := euclidean d) one_le_two z hθr hθrr
      _).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) hwh
    change (r / (θ * r)) ^ ((d : ℕ) : ℝ) = _
    rw [Real.rpow_natCast, div_mul_cancel_right₀ hr.ne', one_div]
  have h2 : eLpNorm (fun x ↦ h x - quadPoly z c l B x) 2 ((euclidean d).avgMeasure z (θ * r)) ≤
      ENNReal.ofReal (C₄ * (X + Y) * θ ^ 3) := by
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d) z hθr
    have hsub : ball z (θ * r) ⊆ ball z r := ball_subset_ball hθrr
    have hm : AEStronglyMeasurable (fun x ↦ h x - quadPoly z c l B x)
        ((euclidean d).avgMeasure z (θ * r)) :=
      ((hh.1.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)).sub
        continuous_quadPoly.aestronglyMeasurable).smul_measure _
    refine (eLpNorm_le_of_ae_bound (C := C₄ * (X + Y) * θ ^ 3) hm ?_).trans_eq (by simp)
    rw [CylinderGeometry.ae_avgMeasure_iff (G := euclidean d) z hθr]
    filter_upwards [ae_restrict_of_ae hhp, ae_restrict_mem measurableSet_ball] with x hx hxz
    refine (hx (ball_subset_ball (by gcongr) hxz)).trans ?_
    have h3 : ‖x - z‖ / r ≤ θ := (div_le_iff₀ hr).2 (mem_ball_iff_norm.1 hxz).le
    gcongr
  have h3 : w - quadPoly z c l B = (fun x ↦ w x - h x) + fun x ↦ h x - quadPoly z c l B x := by
    ext x
    simp
  rw [h3]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add h1 h2).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : θ ^ 3 ≤ (1 / θ) ^ (d : ℕ) :=
    (pow_le_one₀ hθ.le hθ1).trans (one_le_pow₀ ((one_le_div hθ).2 hθ1))
  have h5 : C₄ * Y * θ ^ 3 ≤ C₄ * Y * (1 / θ) ^ (d : ℕ) := by gcongr
  have h6 : 0 ≤ C₂ * (1 + C₄) * (θ ^ 3 * X) := by positivity
  have h7 : 0 ≤ C₄ * ((1 / θ) ^ (d : ℕ) * (r ^ 2 * ε)) := by positivity
  rw [hY] at h5 ⊢
  linarith

/-- The polynomial `p = −f₀ |y − z|²/(2 tr A₀)` satisfies `tr(A₀ D²p) = −f₀`, and it is bounded by
`|f₀| r²/lam` on `B_r(z)`. -/
theorem exists_quadPoly_hessianTrace_eq {lam : ℝ} (hlam : 0 < lam) {A₀ : (𝔼 d) →L[ℝ] 𝔼 d}
    (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) (f₀ : ℝ) (z : 𝔼 d) :
    ∃ B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ, (∀ v v', B v v' = B v' v) ∧ hessianTrace A₀ B = -f₀ ∧
      ∀ r, ∀ y ∈ ball z r, |quadPoly z 0 0 B y| ≤ r ^ 2 * |f₀| / lam := by
  set I : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ := innerSL ℝ
  have hI : ∀ v v', I v v' = inner ℝ v v' := fun _ _ ↦ rfl
  set T := hessianTrace A₀ I with hT
  have hTl : lam ≤ T := by
    refine le_trans ?_ (le_hessianTrace_innerSL hlow)
    rw [finrank_euclideanSpace_fin]
    exact le_mul_of_one_le_left hlam.le (by exact_mod_cast d.pos)
  have hT0 : 0 < T := hlam.trans_le hTl
  refine ⟨(-f₀ / T) • I, fun v v' ↦ ?_, ?_, fun r y hy ↦ ?_⟩
  · rw [smul_apply, smul_apply, smul_apply, smul_apply, hI, hI, real_inner_comm]
  · rw [hessianTrace_smul, ← hT, div_mul_cancel₀ _ hT0.ne']
  · have h1 : quadPoly z 0 0 ((-f₀ / T) • I) y = 1 / 2 * (-f₀ / T * ‖y - z‖ ^ 2) := by
      simp only [quadPoly, zero_apply, zero_add, smul_apply, hI, smul_eq_mul]
      rw [real_inner_self_eq_norm_sq]
    have h2 : ‖y - z‖ ≤ r := (mem_ball_iff_norm.1 hy).le
    rw [h1, abs_mul, abs_mul, abs_of_pos (one_half_pos (α := ℝ)), abs_div, abs_neg,
      abs_of_pos hT0,
      abs_of_nonneg (sq_nonneg ‖y - z‖)]
    calc 1 / 2 * (|f₀| / T * ‖y - z‖ ^ 2) ≤ 1 * (|f₀| / lam * r ^ 2) := by
          gcongr
          norm_num
      _ = _ := by ring

/-- For `α < 1` and small `θ`, the number `C θ³` is small with respect to `θ^{2+α}`. -/
private theorem exists_mul_cube_le {α C θ₁ : ℝ} (hα1 : α < 1) (hC : 0 < C) (hθ₁ : 0 < θ₁) :
    ∃ θ, 0 < θ ∧ θ ≤ θ₁ ∧ C * θ ^ 3 ≤ θ ^ (2 + α) / 2 := by
  have h1α : 0 < 1 - α := by linarith
  set θ := min θ₁ ((1 / (2 * C)) ^ (1 / (1 - α))) with hθd
  have hθ : 0 < θ := lt_min hθ₁ (by positivity)
  refine ⟨θ, hθ, min_le_left _ _, ?_⟩
  set t := θ ^ (2 + α) with ht
  have h1 : θ ^ (1 - α) ≤ 1 / (2 * C) := by
    calc θ ^ (1 - α) ≤ ((1 / (2 * C)) ^ (1 / (1 - α))) ^ (1 - α) :=
          Real.rpow_le_rpow hθ.le (min_le_right _ _) h1α.le
      _ = 1 / (2 * C) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one]
  have h2 : θ ^ 3 = t * θ ^ (1 - α) := by
    rw [ht, ← Real.rpow_add hθ, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  calc C * θ ^ 3 = C * t * θ ^ (1 - α) := by rw [h2]; ring
    _ ≤ C * t * (1 / (2 * C)) := by gcongr
    _ = t / 2 := by field_simp

/-- **Pointwise approximation by polynomials of degree two.** Let `−∇·(A₀ ∇u) = f` in `B_ρ(z)` with
`|f(x) − f₀| ≤ M (|x − z|/ρ)^α`. Then there is a polynomial of degree two which approximates `u` on
all balls `B_r(z)`, `r ≤ ρ`, with the averaged error `C N (r/ρ)^{2+α}`, where
`N = X + ρ² |f₀| + ρ² M` and `X` is the average of `u` over `B_ρ(z)`. -/
theorem exists_quadratic_approximation (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : 𝔼 d) (ρ f₀ M X : ℝ) (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (f u : (𝔼 d) → ℝ), 0 < ρ →
      0 ≤ M → 0 ≤ X → (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam →
      IsWeakSolution ⟨ball z ρ, isOpen_ball⟩ (fun _ ↦ A₀) 0 f 0 u →
      AEStronglyMeasurable f (volume.restrict (ball z ρ)) →
      (∀ᵐ x ∂volume.restrict (ball z ρ), |f x - f₀| ≤ M * (‖x - z‖ / ρ) ^ α) →
      eLpNorm u 2 ((euclidean d).avgMeasure z ρ) ≤ ENNReal.ofReal X →
      ∃ c l B, (∀ v v', B v v' = B v' v) ∧ ∀ r, 0 < r → r ≤ ρ →
        eLpNorm (u - quadPoly z c l B) 2 ((euclidean d).avgMeasure z r) ≤
          ENNReal.ofReal (C * (X + ρ ^ 2 * |f₀| + ρ ^ 2 * M) * (r / ρ) ^ (2 + α)) := by
  obtain ⟨C₁, θ₁, hC₁, hθ₁, hθ₁1, hdec⟩ := exists_quadratic_decay d hlam Lam
  obtain ⟨θ, hθ, hθθ₁, hCθ⟩ := exists_mul_cube_le hα1 hC₁ hθ₁
  have hθ1 : θ < 1 := hθθ₁.trans_lt hθ₁1
  have hβ : (0 : ℝ) ≤ 2 + α := by positivity
  obtain ⟨C₂, hC₂, hiter⟩ := exists_approximation_of_improvement (euclidean (d : ℕ)) one_le_two hβ
    hθ hθ1
  obtain ⟨C₃, hC₃, hcamp⟩ := (quadraticSpace (d : ℕ) one_le_two).existsUnique_approximation
    one_le_two hβ (by linarith : (2 : ℝ) < 2 + α)
  set D := C₁ * (1 / θ) ^ (d : ℕ) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨C₃ * (C₂ * (1 + 1 / lam + D)), by positivity,
    fun z ρ f₀ M X A₀ f u hρ hM hX hlow hup hu hfm hf huX ↦ ?_⟩
  set P : Set ((𝔼 d) → ℝ) := {p | ∃ c l B, (∀ v v', B v v' = B v' v) ∧ hessianTrace A₀ B = -f₀ ∧
    p = quadPoly z c l B} with hP
  obtain ⟨B₀, hB₀, htr₀, hsize⟩ := exists_quadPoly_hessianTrace_eq hlam hlow f₀ z
  -- the first polynomial
  have hstart : eLpNorm (u - quadPoly z 0 0 B₀) 2 ((euclidean d).avgMeasure z ρ) ≤
      ENNReal.ofReal (X + ρ ^ 2 * |f₀| / lam) := by
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d) z hρ
    rw [ENNReal.ofReal_add hX (by positivity)]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add huX ?_)
    refine (eLpNorm_le_of_ae_bound (C := ρ ^ 2 * |f₀| / lam)
      continuous_quadPoly.aestronglyMeasurable ?_).trans_eq (by simp)
    rw [CylinderGeometry.ae_avgMeasure_iff (G := euclidean d) z hρ]
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hsize ρ y hy
  -- the improvement from one scale to the next
  have hstep : ∀ (r Y : ℝ) (p : (𝔼 d) → ℝ), 0 < r → r ≤ ρ → 0 ≤ Y → p ∈ P →
      eLpNorm (u - p) 2 ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal Y →
      ∃ p' ∈ P, eLpNorm (u - p') 2 ((euclidean d).avgMeasure z (θ * r)) ≤
        ENNReal.ofReal (θ ^ (2 + α) / 2 * Y + D * (ρ ^ 2 * M) * (r / ρ) ^ (2 + α)) := by
    rintro r Y p hr hrρ hY ⟨c, l, B, hB, htr, rfl⟩ hpY
    have hsub : ball z r ⊆ ball z ρ := ball_subset_ball hrρ
    have hΩ : (⟨ball z r, isOpen_ball⟩ : Opens (𝔼 d)) ≤ ⟨ball z ρ, isOpen_ball⟩ := hsub
    have hfin : IsFiniteMeasure (volume.restrict (ball z r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hfm' : AEStronglyMeasurable f (volume.restrict (ball z r)) :=
      hfm.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hfε : ∀ᵐ x ∂volume.restrict (ball z r), |f x - f₀| ≤ M * (r / ρ) ^ α := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hf,
        ae_restrict_mem measurableSet_ball] with x hx hxz
      refine hx.trans ?_
      have := (mem_ball_iff_norm.1 hxz).le
      gcongr
    have hp : IsWeakSolution ⟨ball z r, isOpen_ball⟩ (fun _ ↦ A₀) 0 (fun _ ↦ f₀) 0
        (quadPoly z c l B) := by
      have h1 := isWeakSolution_of_contDiffOn (Ω := ⟨ball z r, isOpen_ball⟩) A₀
        (contDiff_quadPoly (z := z) (c := c) (l := l) (B := B)).contDiffOn
        (memWkp_of_contDiffOn_of_isCompact (Ω := ⊤) contDiff_quadPoly.contDiffOn
          (isCompact_closedBall z r) ball_subset_closedBall (subset_univ _))
      simpa only [fderiv_fderiv_quadPoly hB, htr, neg_neg] using h1
    have hfi : IntegrableOn f (ball z r) := by
      have h1 : Integrable (fun x ↦ f x - f₀) (volume.restrict (ball z r)) :=
        (MemLp.of_bound (p := 1) (hfm'.sub aestronglyMeasurable_const) _ hfε).integrable le_rfl
      exact (h1.add (integrable_const f₀)).congr (ae_of_all _ fun x ↦ sub_add_cancel (f x) f₀)
    have hsol := (hu.mono hΩ).sub_of_const hp hfi.locallyIntegrableOn
      (IntegrableOn.locallyIntegrableOn (integrable_const f₀))
    obtain ⟨c', l', B', hB', htr', hdecθ⟩ := hdec z r (M * (r / ρ) ^ α) Y A₀ _ _ hr
      (by positivity) hY hlow hup hsol (hfm'.sub aestronglyMeasurable_const) hfε hpY
    refine ⟨_, ⟨c + c', l + l', B + B', fun v v' ↦ ?_, ?_, rfl⟩, ?_⟩
    · simp only [add_apply, hB v v', hB' v v']
    · rw [hessianTrace_add, htr, htr', add_zero]
    · rw [← quadPoly_add, ← sub_sub]
      refine (hdecθ θ hθ hθθ₁).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : r ^ 2 * (M * (r / ρ) ^ α) = ρ ^ 2 * M * (r / ρ) ^ (2 + α) := by
        rw [Real.rpow_add (by positivity), Real.rpow_two]
        field_simp
      rw [h1, mul_add]
      refine add_le_add ?_ (le_of_eq ?_)
      · rw [← mul_assoc]
        gcongr
      · rw [hD]
        ring
  have happ := hiter P z ρ (X + ρ ^ 2 * |f₀| / lam) (D * (ρ ^ 2 * M)) u _ hρ (by positivity)
    (by positivity) ⟨0, 0, B₀, hB₀, htr₀, rfl⟩ hstart hstep
  -- the limit
  set N := X + ρ ^ 2 * |f₀| + ρ ^ 2 * M with hN
  have hN0 : 0 ≤ N := by positivity
  have hsum : X + ρ ^ 2 * |f₀| / lam + D * (ρ ^ 2 * M) ≤ (1 + 1 / lam + D) * N := by
    have h1 : 0 ≤ (1 / lam + D) * X + (1 + D) * (ρ ^ 2 * |f₀|) + (1 + 1 / lam) * (ρ ^ 2 * M) := by
      positivity
    calc X + ρ ^ 2 * |f₀| / lam + D * (ρ ^ 2 * M) ≤ X + ρ ^ 2 * |f₀| / lam + D * (ρ ^ 2 * M) +
          ((1 / lam + D) * X + (1 + D) * (ρ ^ 2 * |f₀|) + (1 + 1 / lam) * (ρ ^ 2 * M)) :=
          le_add_of_nonneg_right h1
      _ = _ := by rw [hN]; ring
  obtain ⟨p, ⟨hp, hpu⟩, -⟩ := hcamp z ρ (C₂ * (1 + 1 / lam + D) * N) u hρ (by positivity)
    fun r hr hrρ ↦ by
      obtain ⟨p, ⟨c, l, B, hB, -, rfl⟩, hpr⟩ := happ r hr hrρ
      refine ⟨_, (mem_quadraticSpace z).2 ⟨c, l, B, hB, rfl⟩,
        hpr.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      rw [mul_assoc C₂ _ N]
      gcongr
  obtain ⟨c, l, B, hB, rfl⟩ := (mem_quadraticSpace z).1 hp
  refine ⟨c, l, B, hB, fun r hr hrρ ↦ (hpu r hr hrρ).trans_eq ?_⟩
  congr 1
  ring

end EllipticRegularity
