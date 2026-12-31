import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.LowerBound
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Harnack

/-!
# The regularity of weak solutions of parabolic equations by Moser's method

Local boundedness by the iteration of reverse Hölder inequalities, and the lower bound from the past
by the logarithmic estimate, give a second proof of Hölder continuity and of the Harnack inequality
for `∂ₜu − ∇·(A ∇u) + b·∇u = 0` with bounded measurable coefficients.

## Main results

* `Moser.exists_ae_abs_le_of_isWeakSolution`: local boundedness of weak solutions.
* `Moser.exists_solutionsBoundedBelow`: the lower bound from the past.
* `Moser.exists_holder_representative_of_isWeakSolution`: Hölder continuity.
* `Moser.exists_harnack_of_isWeakSolution`: the **parabolic Harnack inequality**.

## Implementation notes

The Harnack inequality is derived from the lower bound by the expansion of positivity. Moser's
original proof compares the means of small positive and negative powers of the solution.

## References

* J. Moser, *A Harnack inequality for parabolic differential equations*, Communications on Pure and
  Applied Mathematics 17 (1964), 101–134.
* J. Moser, *On a pointwise estimate for parabolic differential equations*, Communications on Pure
  and Applied Mathematics 24 (1971), 727–740.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-- **Local boundedness of weak solutions, by Moser's iteration**: if
`∂ₜu − ∇·(A ∇u) + b·∇u = 0` on `(T₀, T₁) × Ω`, then
`ess sup_{Q_{R/2}(z)} |u| ≤ C (⨍_{Q_R(z)} u²)^{1/2}` on every cylinder `Q_R(z)` in it. -/
theorem Moser.exists_ae_abs_le_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSolution T₀ T₁ Ω A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
      ball z.2 R ⊆ Ω → B * R ≤ κ → ∀ᵐ y ∂volume.restrict (cylinder z (R / 2)),
        |u y| ≤ C * ((⨍⁻ y' in cylinder z R, ENNReal.ofReal (u y' ^ 2)) ^ (1 / 2 : ℝ)).toReal := by
  obtain ⟨C, hC, h⟩ := Moser.exists_ae_rpow_two_le d hlam Lam κ
  refine ⟨√C, Real.sqrt_pos.2 hC, fun T₀ T₁ Ω A b u Du B hu hA z R hR h0 h1 hΩ hκ ↦ ?_⟩
  have hball : openBall z.2 R ≤ Ω := hΩ
  have hu' := hu.mono h0 h1 hball
  have hA' := hA.mono (timeCylinder_mono h0 h1 hball)
  have hneg := hu'.neg
  rw [neg_zero, neg_zero] at hneg
  set I := ⨍⁻ y' in cylinder z R, ENNReal.ofReal (u y' ^ 2)
  have hI : I ≠ ⊤ := by
    refine (setLAverage_lt_top ?_).ne
    rw [restrict_cylinder]
    exact hu'.1.memLp.integrable_sq.lintegral_lt_top.ne
  have key {w : ℝ} (hw : ENNReal.ofReal w ^ (2 : ℝ) ≤ ENNReal.ofReal C * I) :
      w ≤ √C * (I ^ (1 / 2 : ℝ)).toReal := by
    rcases le_or_gt w 0 with h2 | h2
    · exact h2.trans (by positivity)
    rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hC.le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow h2.le, ← ENNReal.ofReal_toReal hI,
      ← ENNReal.ofReal_mul hC.le] at hw
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hw
  have hle (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hv : ∀ y, v y ^ 2 = u y ^ 2) :
      ⨍⁻ y in cylinder z R, ENNReal.ofReal (v y) ^ (2 : ℝ) ≤ I := by
    refine laverage_mono_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [ENNReal.rpow_two, ← hv y]
    rcases le_total (v y) 0 with h2 | h2
    · simp [ENNReal.ofReal_of_nonpos h2]
    · rw [ENNReal.ofReal_pow h2]
  filter_upwards [h hu'.isWeakSubsolution hA' hκ hR, h hneg.isWeakSubsolution hA' hκ hR]
    with y h2 h3
  have h4 := key (h2.trans (mul_le_mul' le_rfl (hle u fun _ ↦ rfl)))
  have h5 := key (h3.trans (mul_le_mul' le_rfl (hle (-u) fun y ↦ by simp)))
  rw [Pi.neg_apply] at h5
  exact abs_le.2 ⟨by linarith, h4⟩

/-- **The lower bound from the past**, from the logarithmic estimate. -/
theorem Moser.exists_solutionsBoundedBelow (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ SolutionsBoundedBelow d lam Lam κ μ₀ θ := by
  obtain ⟨θ, hθ, hθ1, h⟩ := Moser.exists_ae_le_of_isWeakSupersolution d hlam Lam κ hμ₀
  exact ⟨θ, hθ, hθ1, fun z R A b u Du B hR hu hA hκ hu0 hinfo ↦
    h hu.isWeakSupersolution hA hκ hR hu0 hinfo⟩

/-- **Hölder continuity of weak solutions, by Moser's method**: if `∂ₜu − ∇·(A ∇u) + b·∇u = 0` on
`(T₀, T₁) × Ω` and `Q_R(z)` is contained in it, then `u` is a.e. equal on `Q_{R/4}(z)` to a function
`v` with `|v(x) − v(y)| ≤ C (δ(x, y)/R)^α (⨍_{Q_R(z)} u²)^{1/2}`, where `δ` is the parabolic
distance. The constants depend only on the dimension, the ellipticity constants and a bound `κ` of
`B R`. -/
theorem Moser.exists_holder_representative_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSolution T₀ T₁ Ω A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
      ball z.2 R ⊆ Ω → B * R ≤ κ → ∃ v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        u =ᵐ[volume.restrict (cylinder z (R / 4))] v ∧ ∀ x y, |v x - v y| ≤
          C * (parabolicDist x y / R) ^ α *
            ((⨍⁻ y' in cylinder z R, ENNReal.ofReal (u y' ^ 2)) ^ (1 / 2 : ℝ)).toReal := by
  obtain ⟨C₁, hC₁, hbd⟩ := Moser.exists_ae_abs_le_of_isWeakSolution d hlam Lam κ
  obtain ⟨θ, hθ, hθ1, hlow⟩ := Moser.exists_solutionsBoundedBelow d hlam Lam κ (μ₀ := 1 / 2)
    (by norm_num)
  obtain ⟨α, C₂, hα, hC₂, hosc⟩ := hlow.exists_oscillationDecay hθ hθ1
  exact exists_solutionsHolder hC₁ hbd hα hC₂ hosc

/-- **The parabolic Harnack inequality, by Moser's method**: let `u ≥ 0` be a weak solution of
`∂ₜu − ∇·(A ∇u) + b·∇u = 0` on `(T₀, T₁) × Ω`. If `(t₀ − 64 r², t₀ + 60 r²) × B_{9r}(x₀)` is
contained in the domain, then `u(y) ≤ C u(w)` for almost all `y ∈ (t₀ − r²/4, t₀] × B_{r/2}(x₀)` and
`w ∈ (t₀ + 40 r², t₀ + 60 r²] × B_r(x₀)`. The constant depends only on the dimension, the
ellipticity constants and a bound `κ` of `B r`. -/
theorem Moser.exists_harnack_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSolution T₀ T₁ Ω A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      (∀ᵐ y ∂volume.restrict (timeCylinder T₀ T₁ Ω), 0 ≤ u y) →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → T₀ ≤ z.1 - 64 * r ^ 2 →
      z.1 + 60 * r ^ 2 ≤ T₁ → ball z.2 (9 * r) ⊆ Ω → B * r ≤ κ →
        ∀ᵐ y ∂volume.restrict (cylinder z (r / 2)),
          ∀ᵐ w ∂volume.restrict (Ioc (z.1 + 40 * r ^ 2) (z.1 + 60 * r ^ 2) ×ˢ ball z.2 r),
            u y ≤ C * u w := by
  obtain ⟨C₁, hC₁, hbd⟩ := Moser.exists_ae_abs_le_of_isWeakSolution d hlam Lam (8 * κ)
  exact exists_solutionsHarnack hC₁ hbd fun μ₀ hμ₀ ↦
    Moser.exists_solutionsBoundedBelow d hlam Lam (8 * κ) hμ₀

end EllipticRegularity.Parabolic
