import PDEResLib.EllipticRegularity.Kinetic.Schauder.FrozenCoefficients
import PDEResLib.EllipticRegularity.Kinetic.Schauder.GradientDecay

/-!
# Approximation of weak solutions by affine functions of the velocity

At a point where the matrix of a kinetic equation in divergence form is Hölder continuous with the
exponent `α`, weak solutions are approximated by one affine function of the velocity on all small
two-sided cylinders `Q_r`, with an error of the order `r^{1+α}`. This follows from the improvement
of the approximation at the unit scale by the Galilean scaling and iteration.

## Main results

* `IsHolderEllipticAt`: the assumption on the matrix at one point.
* `exists_velocity_affine_approximation`: the approximation on all scales.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ContDiff ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **The coefficients at the point `z`**: the matrix `A(z)` is elliptic, and `A(y)` differs from it
by at most `K r^α` on the two-sided cylinders `Q_r(z)`, `r ≤ ρ`. -/
structure IsHolderEllipticAt (α lam Lam K ρ : ℝ)
    (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (z : Phase d) :
    Prop where
  /-- The lower ellipticity bound. -/
  lower : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ
  /-- The upper ellipticity bound. -/
  upper : ‖A z‖ ≤ Lam
  /-- The variation of the matrix. -/
  norm_sub_le : ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cylTwo z r, ‖A y - A z‖ ≤ K * r ^ α

/-- The unit ball is mapped into the two-sided cylinders. -/
theorem mapsTo_kinetic_map_cylTwo (z : Phase d) {r : ℝ} (hr : 0 < r) :
    MapsTo ((kinetic d).map z r) (ball 0 1) (cylTwo z r) := fun y hy ↦ by
  have h := (twoSidedKinetic d).map_cyl z r 1 hr one_pos
  rw [mul_one] at h
  exact h.subset (mem_image_of_mem _ (cylTwo_zero_one.symm.subset hy))

/-- After the scaling to the unit ball, the flux of a weak solution is close to a constant
matrix. -/
private theorem IsEllipticCoeff.isNearConstantFlux {α lam Lam K ρ M r : ℝ} {z : Phase d}
    {A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b H : Phase d → EuclideanSpace ℝ (Fin d)} {g : Phase d → ℝ}
    (hA : IsEllipticCoeff (cylTwo z ρ) lam Lam A b) (hAz : IsHolderEllipticAt α lam Lam K ρ A z)
    (hg : ∀ᵐ y ∂volume.restrict (cylTwo z ρ), |g y| ≤ M) (hα1 : α ≤ 1) (hK : 0 ≤ K) (hr : 0 < r)
    (hrρ : r ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsNearConstantFlux (ball 0 1) (A z) ((K + Lam) * r ^ α) (r ^ 2 * M)
      (fun y ↦ r • H ((kinetic d).map z r y))
      (fun y ↦ r • A ((kinetic d).map z r y) (H ((kinetic d).map z r y)))
      fun y ↦ r ^ 2 * (inner ℝ (b ((kinetic d).map z r y)) (H ((kinetic d).map z r y)) +
        g ((kinetic d).map z r y)) := by
  have hm := mapsTo_kinetic_map_cylTwo z hr
  have hLam : 0 ≤ Lam := (norm_nonneg _).trans hAz.upper
  have hrα : r ≤ r ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr (hrρ.trans hρ1) hα1
  refine ⟨ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ ?_, ?_⟩
  · rw [map_smul, ← smul_sub, ← sub_apply, norm_smul, norm_smul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _
      ((hAz.norm_sub_le r hr hrρ _ (hm hy)).trans ?_) _) (norm_nonneg r)
    gcongr
    exact le_add_of_nonneg_right hLam
  · have h1 := (kinetic d).ae_restrict_comp_map hr
      (hm.mono_right ((twoSidedKinetic d).cyl_mono z hrρ)) (hA.abs_inner_add_le hg H)
    filter_upwards [h1] with y hy
    rw [abs_mul, abs_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg hr.le]
    have h2 : Lam * r ≤ (K + Lam) * r ^ α :=
      mul_le_mul (le_add_of_nonneg_left hK) hrα hr.le (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ r ^ 2)
    have h4 := mul_le_mul_of_nonneg_right h2
      (by positivity : 0 ≤ r * ‖H ((kinetic d).map z r y)‖)
    rw [Real.norm_eq_abs] at h3
    linarith

/-- **The approximation improves** from `Q_r(z)` to `Q_{θr}(z)`. -/
private theorem exists_velocity_improvement (d : ℕ) {α lam Lam K : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hK : 0 ≤ K) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < C ∧ ∀ ε, 0 < ε → ∃ σ, 0 < σ ∧ σ ≤ 1 ∧
      ∀ (z : Phase d) (ρ : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b H : Phase d → EuclideanSpace ℝ (Fin d)) (g f : Phase d → ℝ) (M : ℝ), ρ ≤ σ →
      IsWeakSolution (cylTwo z ρ) A b g f H → IsEllipticCoeff (cylTwo z ρ) lam Lam A b →
      IsHolderEllipticAt α lam Lam K ρ A z →
      AEStronglyMeasurable g (volume.restrict (cylTwo z ρ)) →
      (∀ᵐ y ∂volume.restrict (cylTwo z ρ), |g y| ≤ M) → 0 ≤ M →
      ∀ (r Y : ℝ) (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)), 0 < r → r ≤ ρ → 0 ≤ Y →
      eLpNorm (fun y ↦ f y - (v.1 + v.2 (y.2.2 - z.2.2))) 2 ((twoSidedKinetic d).avgMeasure z r) ≤
        ENNReal.ofReal Y →
      ∃ w : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        eLpNorm (fun y ↦ f y - (w.1 + w.2 (y.2.2 - z.2.2))) 2
          ((twoSidedKinetic d).avgMeasure z (θ * r)) ≤ ENNReal.ofReal (θ ^ (1 + α) / 2 * Y +
            (r / ρ) ^ (1 + α) * (ε * (ρ * ‖v.2‖) + C * (ρ ^ 2 * M))) := by
  obtain ⟨θ, η₀, C, hθ, hθ1, hη₀, hC, himp⟩ := exists_affine_improvement d hlam Lam hα1
  refine ⟨θ, C, hθ, hθ1, hC, fun ε hε ↦ ?_⟩
  have ht : Tendsto (fun σ : ℝ ↦ (K + Lam) * σ ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa [hα.ne'] using ((Real.continuousAt_rpow_const 0 α (.inr hα.le)).tendsto.const_mul
      (K + Lam)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨σ, hσε, hσ0, hσ1⟩ := ((ht.eventually_lt_const (lt_min hη₀ (div_pos hε hC))).and
    (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨hσ2, hσ3⟩ := lt_min_iff.1 hσε
  rw [lt_div_iff₀' hC] at hσ3
  refine ⟨σ, hσ0, hσ1, fun z ρ A b H g f M hρσ hf hA hAz hg hgM hM r Y v hr hrρ hY hfY ↦ ?_⟩
  have hρ := hr.trans_le hrρ
  have hLam : 0 ≤ Lam := (norm_nonneg _).trans hAz.upper
  have hsmall {t : ℝ} (ht : 0 ≤ t) (h : t ≤ σ) : (K + Lam) * t ^ α ≤ (K + Lam) * σ ^ α := by gcongr
  have hmap := (mapsTo_kinetic_map_cylTwo z hr).mono_right ((twoSidedKinetic d).cyl_mono z hrρ)
  have e (w : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :
      (fun y : Phase d ↦ f y - (w.1 + w.2 (y.2.2 - z.2.2))) ∘ (kinetic d).map z r =
        fun y ↦ (f ∘ (kinetic d).map z r) y - (w.1 + (r • w.2) y.2.2) := funext fun y ↦ by
    simp [kinetic]
  have hscale (t : ℝ) (ht : 0 < t) (w : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :=
    (e w) ▸ CylinderGeometry.eLpNorm_comp_map (G := twoSidedKinetic d) 2 z hr ht
      (fun y : Phase d ↦ f y - (w.1 + w.2 (y.2.2 - z.2.2)))
  obtain ⟨c, l, hcl⟩ := himp (A z) hAz.lower hAz.upper _ _ _ _ _ _ Y v.1 (r • v.2)
    ((hf.isDivergenceSolution hA hg hgM).comp_map hr hmap)
    (hA.isNearConstantFlux hAz hgM hα1.le hK hr hrρ (hρσ.trans hσ1)) (by positivity)
    ((hsmall hr.le (hrρ.trans hρσ)).trans hσ2.le) (by positivity) hY
    ((hscale 1 one_pos v).trans_le (by rwa [mul_one]))
  refine ⟨(c, r⁻¹ • l), ?_⟩
  have h1 := hscale θ hθ (c, r⁻¹ • l)
  rw [smul_inv_smul₀ hr.ne', mul_comm r θ] at h1
  refine (h1.symm.trans_le hcl).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
  have k0 : (r / ρ) ^ (1 + α) = r / ρ * (r ^ α / ρ ^ α) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.div_rpow hr.le hρ.le]
  have k1 : r ^ 2 ≤ (r / ρ) ^ (1 + α) * ρ ^ 2 := by
    have h2 := Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hρ).2 hrρ)
      (by linarith : 1 + α ≤ 2)
    rw [Real.rpow_two, div_pow] at h2
    exact (div_le_iff₀ (by positivity)).1 h2
  have k2 : C * ((K + Lam) * ρ ^ α) ≤ ε :=
    (mul_le_mul_of_nonneg_left (hsmall hρ.le hρσ) hC.le).trans hσ3.le
  have k3 := mul_le_mul_of_nonneg_left k2
    (by positivity : 0 ≤ (r / ρ) ^ (1 + α) * (ρ * ‖v.2‖))
  have k4 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ C * M)
  have k5 : C * ((K + Lam) * r ^ α * ‖r • v.2‖) =
      (r / ρ) ^ (1 + α) * (ρ * ‖v.2‖) * (C * ((K + Lam) * ρ ^ α)) := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, k0]
    field_simp
  linarith

/-- **Approximation at a point on all scales.** Let `f` be a weak solution in the two-sided cylinder
`Q_ρ(z)` with a small radius `ρ`. Then an affine function of the velocity approximates `f` on the
cylinders `Q_r(z)`, `r ≤ ρ`, with the error `C (X + ρ² M) (r/ρ)^{1+α}`, where `X` is the average of
`f` and `M` the bound of the source. -/
theorem exists_velocity_affine_approximation (d : ℕ) {α lam Lam K : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hK : 0 ≤ K) :
    ∃ σ C : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < C ∧ ∀ (z : Phase d) (ρ : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b H : Phase d → EuclideanSpace ℝ (Fin d)) (g f : Phase d → ℝ) (M X : ℝ), 0 < ρ → ρ ≤ σ →
      IsWeakSolution (cylTwo z ρ) A b g f H → IsEllipticCoeff (cylTwo z ρ) lam Lam A b →
      IsHolderEllipticAt α lam Lam K ρ A z →
      AEStronglyMeasurable g (volume.restrict (cylTwo z ρ)) →
      (∀ᵐ y ∂volume.restrict (cylTwo z ρ), |g y| ≤ M) → 0 ≤ M → 0 ≤ X →
      eLpNorm f 2 ((twoSidedKinetic d).avgMeasure z ρ) ≤ ENNReal.ofReal X →
      ∃ v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ ρ →
        eLpNorm (fun y ↦ f y - (v.1 + v.2 (y.2.2 - z.2.2))) 2
          ((twoSidedKinetic d).avgMeasure z r) ≤
            ENNReal.ofReal (C * (X + ρ ^ 2 * M) * (r / ρ) ^ (1 + α)) := by
  obtain ⟨θ, C₁, hθ, hθ1, hC₁, himp⟩ := exists_velocity_improvement d (Lam := Lam) hα hα1 hlam hK
  obtain ⟨K', hK', hcoef⟩ := exists_twoSided_affine_coeff_le d one_le_two
  obtain ⟨ε₀, C₂, hε₀, hC₂, hiter⟩ := (twoSidedAffineSpace d
    one_le_two).exists_approximation_of_improvement_of_slope
      (E := EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) one_le_two (by linarith : (1 : ℝ) < 1 + α) hθ hθ1 hK'
  obtain ⟨σ, hσ, hσ1, himp⟩ := himp ε₀ hε₀
  refine ⟨σ, C₂ * (1 + C₁), hσ, hσ1, by positivity,
    fun z ρ A b H g f M X hρ hρσ hf hA hAz hg hgM hM hX hfX ↦ ?_⟩
  obtain ⟨v, h⟩ := hiter (fun v y ↦ v.1 + v.2 (y.2.2 - z.2.2)) z ε₀ (C₁ * (ρ ^ 2 * M)) ρ X f
    (fun v w ↦ by ext y; simp; ring) (fun p ↦ mem_twoSidedAffineSpace z)
    (fun v r hr ↦ (ENNReal.ofReal_le_ofReal (le_max_right _ _)).trans (hcoef z r v.1 v.2 hr))
    hε₀.le le_rfl (by positivity) hρ hX hfX
    (himp z ρ A b H g f M hρσ hf hA hAz hg hgM hM)
  refine ⟨v, fun r hr hrρ ↦ (h r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc C₂ (1 + C₁)]
  gcongr
  linarith [mul_nonneg hC₁.le hX, (by positivity : 0 ≤ ρ ^ 2 * M)]

end EllipticRegularity.Kinetic
