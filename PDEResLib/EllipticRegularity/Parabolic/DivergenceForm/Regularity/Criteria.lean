import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Cylinder

/-!
# Two criteria for the regularity of weak solutions of parabolic equations

Hölder continuity and the Harnack inequality for `∂ₜu − ∇·(A ∇u) + b·∇u = 0` follow from two
properties of the solutions: local boundedness, and a lower bound for nonnegative solutions which
are not small on a fixed fraction of a cylinder in the past. The methods of De Giorgi and of Moser
are two proofs of these properties.

## Main definitions

* `SolutionsLocallyBounded`: weak solutions are bounded by their square mean.
* `SolutionsBoundedBelow`: the lower bound from the past.
* `SolutionsOscillationDecay`: the oscillation on cylinders of radius `r` decays like `r^α`.

## Main results

* `SolutionsBoundedBelow.exists_oscillationDecay`: the lower bound implies the decay of the
  oscillation.

## Implementation notes

The definitions name statements for all equations with ellipticity constants `lam` and `Lam` and
all cylinders with `B R ≤ κ`, with constants that do not depend on the equation.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- **Local boundedness** with the constant `C`: weak solutions satisfy
`|u| ≤ C (⨍_{Q_R(z)} u²)^{1/2}` on `Q_{R/2}(z)`. -/
def SolutionsLocallyBounded (d : ℕ+) (lam Lam κ C : ℝ) : Prop :=
  ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
    IsWeakSolution T₀ T₁ Ω A b 0 0 u Du →
    IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
    ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
    ball z.2 R ⊆ Ω → B * R ≤ κ → ∀ᵐ y ∂volume.restrict (cylinder z (R / 2)),
      |u y| ≤ C * ((⨍⁻ y' in cylinder z R, ENNReal.ofReal (u y' ^ 2)) ^ (1 / 2 : ℝ)).toReal

/-- **The lower bound from the past**: a solution `u ≥ 0` on `Q_R(t, x)` with `u ≥ 1` on a fraction
`μ₀` of `(t − R², t − R²/2] × B_{R/2}(x)` satisfies `u ≥ θ` on `Q_{R/4}(t, x)`. -/
def SolutionsBoundedBelow (d : ℕ+) (lam Lam κ μ₀ θ : ℝ) : Prop :=
  ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ), 0 < R →
    IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du →
    IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
    B * R ≤ κ → (∀ᵐ y ∂volume.restrict (cylinder z R), 0 ≤ u y) →
    ENNReal.ofReal μ₀ * volume (Ioc (z.1 - R ^ 2) (z.1 - R ^ 2 / 2) ×ˢ ball z.2 (R / 2)) ≤
      volume (Ioc (z.1 - R ^ 2) (z.1 - R ^ 2 / 2) ×ˢ ball z.2 (R / 2) ∩ {y | 1 ≤ u y}) →
    ∀ᵐ y ∂volume.restrict (cylinder z (R / 4)), θ ≤ u y

/-- **Oscillation decay** with the exponent `α`: if `|u| ≤ M` on `Q_R(z)`, then `u` differs from a
constant by at most `C (r/R)^α M` on `Q_r(w)`, for every `w ∈ Q_{R/2}(z)` and `r ≤ R/2`. -/
def SolutionsOscillationDecay (d : ℕ+) (lam Lam κ α C : ℝ) : Prop :=
  ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
    IsWeakSolution T₀ T₁ Ω A b 0 0 u Du →
    IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
    ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
    ball z.2 R ⊆ Ω → B * R ≤ κ → ∀ M : ℝ, (∀ᵐ y ∂volume.restrict (cylinder z R), |u y| ≤ M) →
    ∀ w ∈ cylinder z (R / 2), ∀ r, 0 < r → r ≤ R / 2 →
      ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (cylinder w r), |u y - c| ≤ C * (r / R) ^ α * M

/-- The solutions on `Q_R(z)` of all equations with given constants. -/
private def solutionClass (d : ℕ+) (lam Lam κ : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :=
  {u | ∃ A b Du B, IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du ∧
    IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b ∧ B * R ≤ κ}

/-- The solutions form a ball class. -/
private theorem isBallClass_solutionClass (d : ℕ+) (lam Lam κ : ℝ) :
    IsBallClass (parabolicBallFamily (euclideanBallFamily d)) (solutionClass d lam Lam κ) where
  restrict z r z' r' hr' hsub u := by
    rintro ⟨A, b, Du, B, hu, hA, hB⟩
    obtain ⟨hr, h1, h2, h3⟩ := parabolicCyl_subset_aux (euclideanBallFamily d) hr' hsub
    have h4 : openBall z'.2 r' ≤ openBall z.2 r := h1
    have h5 : r' ≤ r := le_of_sq_le_sq (by linarith) hr.le
    exact ⟨A, b, Du, B, hu.mono h2 h3 h4, hA.mono (timeCylinder_mono h2 h3 h4),
      (mul_le_mul_of_nonneg_left h5 hA.bound_nonneg).trans hB⟩
  affine z r u := by
    rintro ⟨A, b, Du, B, hu, hA, hB⟩ a c -
    exact ⟨A, b, a • Du, B, hu.const_mul_add (volume_cylinder_ne_top _ _ _ _) a c, hA, hB⟩
  neg z r u := by
    rintro ⟨A, b, Du, B, hu, hA, hB⟩
    have h := hu.neg
    rw [neg_zero, neg_zero] at h
    exact ⟨A, b, -Du, B, h, hA, hB⟩

/-- **Oscillation decay from the lower bound**: at every scale, `u` or its negative is not small on
half of the past region, so that the oscillation is reduced by a fixed factor. -/
theorem SolutionsBoundedBelow.exists_oscillationDecay {lam Lam κ θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (h : SolutionsBoundedBelow d lam Lam κ (1 / 2) θ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ SolutionsOscillationDecay d lam Lam κ α C := by
  have hMP : MeasureToPointwiseRegion (parabolicBallFamily (euclideanBallFamily d))
      (pastRegion (euclideanBallFamily d)) (solutionClass d lam Lam κ) (1 / 2) θ := by
    rintro z r hr u ⟨A, b, Du, B, hu, hA, hB⟩ hu1 hinfo
    change ∀ᵐ y ∂volume.restrict (parabolicCyl (euclideanBallFamily d) z r), u y ≤ 1 at hu1
    change ∀ᵐ y ∂volume.restrict (parabolicCyl (euclideanBallFamily d) z (r / 4)), u y ≤ 1 - θ
    rw [parabolicCyl_eq_cylinder z hr.le] at hu1
    rw [parabolicCyl_eq_cylinder z (by positivity)]
    have h1 := h z r A b _ _ B hr (hu.const_mul_add (volume_cylinder_ne_top _ _ _ _) (-1) 1) hA hB
      (hu1.mono fun y hy ↦ by linarith) (hinfo.trans (measure_mono fun y hy ↦ ⟨hy.1, by
        have h2 : u y ≤ 0 := hy.2
        change 1 ≤ -1 * u y + 1
        linarith⟩))
    exact h1.mono fun y hy ↦ by linarith
  obtain ⟨α, C, hα, hC, hdecay⟩ := exists_holder_region _ (isBallClass_solutionClass d lam Lam κ)
    le_rfl hθ hθ1 hMP
  refine ⟨α, C, hα, hC, fun T₀ T₁ Ω A b u Du B hu hA z R hR h0 h1 hΩ hκ M hM w hw r hr hrR ↦ ?_⟩
  have hsub := timeCylinder_mono h0 h1 (show openBall z.2 R ≤ Ω from hΩ)
  have h2 : ∀ᵐ y ∂volume.restrict (parabolicCyl (euclideanBallFamily d) z R), |u y| ≤ M := by
    rwa [parabolicCyl_eq_cylinder z hR.le]
  have h3 : w ∈ parabolicCyl (euclideanBallFamily d) z (R / 2) := by
    rwa [parabolicCyl_eq_cylinder z (half_pos hR).le]
  obtain ⟨c, hc⟩ := hdecay z R hR u ⟨A, b, Du, B, hu.mono h0 h1 hΩ, hA.mono hsub, hκ⟩ M h2 w h3 r
    hr hrR
  change ∀ᵐ y ∂volume.restrict (parabolicCyl (euclideanBallFamily d) w r), _ at hc
  rw [parabolicCyl_eq_cylinder w hr.le] at hc
  exact ⟨c, hc⟩

end EllipticRegularity.Parabolic
