import PDEResLib.EllipticRegularity.Elliptic.Schauder.Decay
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Iteration
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Quadratic
import PDEResLib.EllipticRegularity.Elliptic.Schauder.WeakDivergence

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
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  set q : ℝ≥0 := d + 1
  have hqR : (q : ℝ) = d + 1 := by simp [q]
  obtain ⟨C, hC, h⟩ := exists_frozen_comparison d (q := q)
    (by rw [← NNReal.coe_lt_coe, hqR, NNReal.coe_one]; linarith) (by rw [hqR]; linarith) hlam Lam
  set v := volume.real (ball (0 : 𝔼 d) 1)
  have hv0 : 0 < v := volume_real_ball_pos _
  refine ⟨C * v ^ (1 / (q : ℝ)), by positivity, fun z r ε A₀ f w hr hε hlow hup hw hfm hf ↦ ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (ball z r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hA₀ : IsEllipticCoeff ⟨ball z r, isOpen_ball⟩ lam Lam fun _ : 𝔼 d ↦ A₀ :=
    ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup⟩
  obtain ⟨g, hg, hwg⟩ := h z r (fun _ ↦ A₀) A₀ 0 0 f w 0 0 hr hw hA₀ hA₀
    (ae_of_all _ fun x ↦ by simp) le_rfl aestronglyMeasurable_const (ae_of_all _ fun x ↦ by simp)
    le_rfl (MemLp.of_bound hfm ε hf) MemLp.zero
  refine ⟨g, hg, hwg.trans ?_⟩
  have h0 : eLpNorm (0 : (𝔼 d) → 𝔼 d) 2 ((euclidean d).avgMeasure z r) = 0 := eLpNorm_zero
  rw [h0, zero_mul, add_zero, ENNReal.ofReal_zero, zero_mul, add_zero, zero_add]
  refine (mul_le_mul_right (mul_le_mul_right (CylinderGeometry.eLpNorm_cyl_le_of_ae_bound
    (G := euclidean d) hr hfm hf) _) _).trans_eq ?_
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
  refine ⟨C₄ * 1 + (1 + C₄) * C₂, θ₀, by positivity, hθ₀, hθ₀1,
    fun z r ε X A₀ f w hr hε hX hlow hup hw hfm hf hwX ↦ ?_⟩
  obtain ⟨h, hh, hwh⟩ := hcomp z r ε A₀ f w hr hε hlow hup hw hfm hf
  have hhX : eLpNorm h 2 ((euclidean d).avgMeasure z r) ≤
      ENNReal.ofReal (1 * X + C₂ * (r ^ 2 * ε)) := by
    rw [← sub_sub_cancel w h, one_mul, ENNReal.ofReal_add hX (by positivity)]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add hwX hwh)
  obtain ⟨c, l, B, hB, htr, hhp⟩ := happ A₀ hlow hup z r _ h hr (by positivity) hh hhX
  refine ⟨c, l, B, hB, htr, fun θ hθ hθ₁ ↦ ?_⟩
  have hθ1 : θ ≤ 1 := hθ₁.trans hθ₀1.le
  have hθr : 0 < θ * r := by positivity
  have hθrr : θ * r ≤ r := mul_le_of_le_one_left hr.le hθ1
  have h2 : ∀ᵐ x ∂volume.restrict (ball z (θ * r)),
      ‖h x - quadPoly z c l B x‖ ≤ C₄ * (1 * X + C₂ * (r ^ 2 * ε)) * θ ^ 3 := by
    filter_upwards [ae_restrict_of_ae hhp, ae_restrict_mem measurableSet_ball] with x hx hxz
    refine (hx (ball_subset_ball (by gcongr) hxz)).trans ?_
    have h3 : ‖x - z‖ / r ≤ θ := (div_le_iff₀ hr).2 (mem_ball_iff_norm.1 hxz).le
    gcongr
  have hm : AEStronglyMeasurable (h - quadPoly z c l B) (volume.restrict (ball z (θ * r))) :=
    (hh.1.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono (ball_subset_ball hθrr)
      le_rfl)).sub continuous_quadPoly.aestronglyMeasurable
  refine (CylinderGeometry.eLpNorm_sub_avgMeasure_le_of_ae_bound (G := euclidean d) one_le_two hθr
    hθrr (by positivity) (by positivity) hm hwh h2).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_mul_cancel_right₀ hr.ne', ← one_div]
  change (1 / θ) ^ ((d : ℕ) : ℝ) * _ + _ ≤ _
  rw [Real.rpow_natCast]
  exact decay_combination_le (by positivity) ((pow_le_one₀ hθ.le hθ1).trans
    (one_le_pow₀ ((one_le_div hθ).2 hθ1))) hC₂.le hC₄.le zero_le_one hX (by positivity)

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

/-- The bound of the right side on `B_r`, multiplied by `r²`, in terms of the scale `ρ`. -/
theorem sq_mul_rpow_div_eq {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (M α : ℝ) :
    r ^ 2 * (M * (r / ρ) ^ α) = ρ ^ 2 * M * (r / ρ) ^ (2 + α) := by
  rw [Real.rpow_add (by positivity), Real.rpow_two]
  field_simp

/-- For `α < 1` and small `θ`, the number `C θ³` is small with respect to `θ^{2+α}`. -/
theorem exists_mul_cube_le {α C θ₁ : ℝ} (hα1 : α < 1) (hθ₁ : 0 < θ₁) :
    ∃ θ, 0 < θ ∧ θ ≤ θ₁ ∧ C * θ ^ 3 ≤ θ ^ (2 + α) / 2 := by
  obtain ⟨θ, h1, h2, h3⟩ := exists_mul_rpow_le_mul_rpow (by linarith : 2 + α < 3) C
    (by norm_num : (0 : ℝ) < 1 / 2) hθ₁
  refine ⟨θ, h1, h2.le, ?_⟩
  rw [← Real.rpow_natCast]
  push_cast
  linarith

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
  obtain ⟨θ, hθ, hθθ₁, hCθ⟩ := exists_mul_cube_le (C := C₁) hα1 hθ₁
  obtain ⟨C₂, hC₂, hiter⟩ := (quadraticSpace (d : ℕ) one_le_two).exists_approximation_of_improvement
    one_le_two (by positivity : 0 ≤ 2 + α) (by linarith) hθ (hθθ₁.trans_lt hθ₁1)
  set D := C₁ * (1 / θ) ^ (d : ℕ) with hD
  refine ⟨C₂ * (1 + lam⁻¹ + D), by positivity,
    fun z ρ f₀ M X A₀ f u hρ hM hX hlow hup hu hfm hf huX ↦ ?_⟩
  set P : Set ((𝔼 d) → ℝ) := {p | ∃ c l B, (∀ v v', B v v' = B v' v) ∧ hessianTrace A₀ B = -f₀ ∧
    p = quadPoly z c l B}
  obtain ⟨B₀, hB₀, htr₀, hsize⟩ := exists_quadPoly_hessianTrace_eq hlam hlow f₀ z
  -- the first polynomial
  have hstart : eLpNorm (u - quadPoly z 0 0 B₀) 2 ((euclidean d).avgMeasure z ρ) ≤
      ENNReal.ofReal (X + lam⁻¹ * (ρ ^ 2 * |f₀|)) := by
    rw [ENNReal.ofReal_add hX (by positivity), ← div_eq_inv_mul]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add huX
      (CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound (G := euclidean d) hρ
        continuous_quadPoly.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_ball (hsize ρ))))
  -- the improvement from one scale to the next
  have hstep : ∀ (r Y : ℝ) (p : (𝔼 d) → ℝ), 0 < r → r ≤ ρ → 0 ≤ Y → p ∈ P →
      eLpNorm (u - p) 2 ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal Y →
      ∃ p' ∈ P, eLpNorm (u - p') 2 ((euclidean d).avgMeasure z (θ * r)) ≤
        ENNReal.ofReal (θ ^ (2 + α) / 2 * Y + D * (ρ ^ 2 * M) * (r / ρ) ^ (2 + α)) := by
    rintro r Y p hr hrρ hY ⟨c, l, B, hB, htr, rfl⟩ hpY
    have hsub : ball z r ⊆ ball z ρ := ball_subset_ball hrρ
    have hfin : IsFiniteMeasure (volume.restrict (ball z r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hfm' := hfm.mono_measure (Measure.restrict_mono hsub (le_refl volume))
    have hfε : ∀ᵐ x ∂volume.restrict (ball z r), |f x - f₀| ≤ M * (r / ρ) ^ α := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hf,
        ae_restrict_mem measurableSet_ball] with x hx hxz
      have := (mem_ball_iff_norm.1 hxz).le
      exact hx.trans (by gcongr)
    have hp := isWeakSolution_of_contDiffOn (Ω := ⟨ball z r, isOpen_ball⟩) A₀
      (contDiff_quadPoly (z := z) (c := c) (l := l) (B := B)).contDiffOn
      (memWkp_of_contDiffOn_of_isCompact (Ω := ⊤) contDiff_quadPoly.contDiffOn
        (isCompact_closedBall z r) ball_subset_closedBall (subset_univ _))
    simp only [fderiv_fderiv_quadPoly hB, htr, neg_neg] at hp
    have hfi : IntegrableOn f (ball z r) := Integrable.of_bound hfm' (M * (r / ρ) ^ α + |f₀|)
      (hfε.mono fun x hx ↦ sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans hx))
    have hsol := (hu.mono (show (⟨ball z r, isOpen_ball⟩ : Opens (𝔼 d)) ≤ ⟨ball z ρ, isOpen_ball⟩
      from hsub)).sub_of_const hp hfi.locallyIntegrableOn
        (IntegrableOn.locallyIntegrableOn (integrable_const f₀))
    obtain ⟨c', l', B', hB', htr', hdecθ⟩ := hdec z r (M * (r / ρ) ^ α) Y A₀ _ _ hr
      (by positivity) hY hlow hup hsol (hfm'.sub aestronglyMeasurable_const) hfε hpY
    refine ⟨_, ⟨c + c', l + l', B + B', fun v v' ↦ ?_, ?_, rfl⟩, ?_⟩
    · simp only [add_apply, hB v v', hB' v v']
    · rw [hessianTrace_add, htr, htr', add_zero]
    · rw [← quadPoly_add, ← sub_sub]
      refine (hdecθ θ hθ hθθ₁).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [sq_mul_rpow_div_eq hr hρ, mul_add, ← mul_assoc, ← mul_assoc C₁, ← hD, ← mul_assoc D]
      gcongr
  obtain ⟨p, hp, hpu⟩ := hiter P z ρ _ (D * (ρ ^ 2 * M)) u _
    (fun _ ⟨c, l, B, hB, _, hp⟩ ↦ (mem_quadraticSpace z).2 ⟨c, l, B, hB, hp⟩) hρ (by positivity)
    (by positivity) ⟨0, 0, B₀, hB₀, htr₀, rfl⟩ hstart hstep
  obtain ⟨c, l, B, hB, rfl⟩ := (mem_quadraticSpace z).1 hp
  refine ⟨c, l, B, hB, fun r hr hrρ ↦ (hpu r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc C₂ (1 + lam⁻¹ + D)]
  gcongr
  exact weighted_add_three_le hX (by positivity) (by positivity) (by positivity) (by positivity)

end EllipticRegularity
