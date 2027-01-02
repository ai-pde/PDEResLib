import PDEResLib.EllipticRegularity.Kinetic.Schauder.VelocityRepresentative

/-!
# Hölder continuity of the velocity gradient of weak solutions

Weak solutions of `(∂ₜ + v·∇ₓ) f = ∇ᵥ·(A ∇ᵥ f) + b·∇ᵥ f + g` with a Hölder continuous elliptic
matrix `A` and bounded `b`, `g` are of class `C^{1,α}` in the velocity, for the kinetic scaling.

## Main results

* `IsWeakSchauderSolution`: weak solutions with Hölder continuous coefficients.
* `IsEllipticCoeff.isHolderEllipticAt`: Hölder continuous matrices are elliptic at every point.
* `exists_velocity_gradient_holder`: the **interior Hölder estimate of the velocity gradient**.

## References

* C. Imbert, C. Mouhot, *The Schauder estimate in kinetic theory with application to a toy nonlinear
  model*, Ann. H. Lebesgue 4 (2021).
-/

open MeasureTheory Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ContDiff ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {U V : Set (Phase d)} {α lam Lam K : ℝ}
  {A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b H : Phase d → EuclideanSpace ℝ (Fin d)} {g f : Phase d → ℝ}

/-- Restriction of a weak solution to a smaller set. -/
theorem IsWeakSolution.mono (h : IsWeakSolution U A b g f H) (hV : V ⊆ U) :
    IsWeakSolution V A b g f H :=
  ⟨fun K hK ↦ h.memLp K (hK.trans hV), fun K hK ↦ h.memLp_grad K (hK.trans hV),
    fun φ hφ ↦ h.weakGrad φ (hφ.mono hV), fun φ hφ ↦ h.eq φ (hφ.mono hV)⟩

/-- Restriction of the coefficients to a smaller set. -/
theorem IsEllipticCoeff.mono (h : IsEllipticCoeff U lam Lam A b) (hV : V ⊆ U) :
    IsEllipticCoeff V lam Lam A b := by
  have r := Measure.restrict_mono hV (le_refl volume)
  exact ⟨h.aestronglyMeasurable.mono_measure r, h.lower.filter_mono (ae_mono r),
    h.upper.filter_mono (ae_mono r), h.aestronglyMeasurable_drift.mono_measure r,
    h.drift_le.filter_mono (ae_mono r)⟩

/-- A Hölder bound on the cylinders gives one on the two-sided cylinders. -/
theorem IsKineticHolderOn.norm_sub_le_of_mem_cylTwo {F : Type*} [NormedAddCommGroup F]
    {u : Phase d → F} (h : IsKineticHolderOn u U α K) {z w : Phase d} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ U) (hw : w ∈ cylTwo z r ∩ U) : ‖u w - u z‖ ≤ K * 2 ^ α * r ^ α := by
  rw [mul_assoc, ← Real.mul_rpow zero_le_two hr.le]
  rcases mem_cyl_or_mem_cyl hw.1 with h1 | h1
  · exact h z hz _ (by positivity) w ⟨h1, hw.2⟩
  · rw [norm_sub_rev]
    exact h w hw.2 _ (by positivity) z ⟨h1, hz⟩

/-- **Hölder continuous elliptic matrices** are elliptic at every point. -/
theorem IsEllipticCoeff.isHolderEllipticAt (h : IsEllipticCoeff U lam Lam A b) (hU : IsOpen U)
    (hα : 0 < α) (hA : IsKineticHolderOn A U α K) {z : Phase d} (hz : z ∈ U) {ρ : ℝ}
    (hρ : cylTwo z ρ ⊆ U) : IsHolderEllipticAt α lam Lam (K * 2 ^ α) ρ A z := by
  have hc : ContinuousOn A U := continuousOn_of_cylTwo_le hα fun z hz r hr w hw ↦
    hA.norm_sub_le_of_mem_cylTwo hr hz hw
  have h1 := (ae_restrict_iff' hU.measurableSet).1 (h.lower.and h.upper)
  have h2 := (Measure.dense_of_ae h1).open_subset_closure_inter hU hz
  have h3 := (hc z hz).mono (inter_subset_left (t := {y | y ∈ U →
    (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A y ξ) ξ) ∧ ‖A y‖ ≤ Lam}))
  exact ⟨fun ξ ↦ ContinuousWithinAt.closure_le h2 continuousWithinAt_const
    ((h3.clm_apply continuousWithinAt_const).inner continuousWithinAt_const)
      fun y hy ↦ (hy.2 hy.1).1 ξ,
    ContinuousWithinAt.closure_le h2 h3.norm continuousWithinAt_const fun y hy ↦ (hy.2 hy.1).2,
    fun r hr hrρ y hy ↦ hA.norm_sub_le_of_mem_cylTwo hr hz
      ⟨hy, hρ ((twoSidedKinetic d).cyl_mono z hrρ hy)⟩⟩

/-- **Weak solutions with Hölder continuous coefficients**: on the set `U`, the function `f` is a
weak solution of `(∂ₜ + v·∇ₓ) f = ∇ᵥ·(A ∇ᵥ f) + b·∇ᵥ f + g` with the weak velocity gradient `H`, the
matrix `A` is elliptic and Hölder continuous with the exponent `α` and the constant `K`, and `|g| ≤
M`. -/
structure IsWeakSchauderSolution (U : Set (Phase d)) (α lam Lam K M : ℝ)
    (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Phase d → EuclideanSpace ℝ (Fin d)) (g f : Phase d → ℝ)
    (H : Phase d → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The equation. -/
  isWeakSolution : IsWeakSolution U A b g f H
  /-- The ellipticity of the matrix and the bound of the drift. -/
  isEllipticCoeff : IsEllipticCoeff U lam Lam A b
  /-- The Hölder bound of the matrix. -/
  matrix_holder : IsKineticHolderOn A U α K
  /-- The source is measurable. -/
  aestronglyMeasurable_rhs : AEStronglyMeasurable g (volume.restrict U)
  /-- The bound of the source. -/
  abs_rhs_le : ∀ᵐ y ∂volume.restrict U, |g y| ≤ M

/-- **Approximation at all points of the half cylinder**, and the first-order expansion which
follows from it. -/
private theorem exists_velocity_expansion (d : ℕ) {α lam Lam K : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hK : 0 ≤ K) :
    ∃ σ C : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < C ∧ ∀ (z₀ : Phase d) (R : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b H : Phase d → EuclideanSpace ℝ (Fin d)) (g f : Phase d → ℝ) (M X : ℝ), 0 < R → R ≤ 1 →
      IsWeakSchauderSolution (cylTwo z₀ R) α lam Lam K M A b g f H → 0 ≤ M → 0 ≤ X →
      eLpNorm f 2 ((twoSidedKinetic d).avgMeasure z₀ R) ≤ ENNReal.ofReal X →
      ∃ (N : ℝ) (c : Phase d → ℝ) (l : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        IsVelocityAffineApprox α (σ * (R / 2)) N (cylTwo z₀ (R / 2)) f c l ∧
        IsVelocityExpansion α R (C * (X + R ^ 2 * M)) (cylTwo z₀ (R / 2)) c l := by
  obtain ⟨σ, C₁, hσ, hσ1, hC₁, happ⟩ := exists_velocity_affine_approximation d (Lam := Lam) hα hα1
    hlam (by positivity : 0 ≤ K * 2 ^ α)
  obtain ⟨C₂, hC₂, hexp⟩ := exists_isVelocityExpansion d hα
  set D := (twoSidedKinetic d).dim
  set s := 2 / σ with hs
  have hs1 : 1 ≤ s := (one_le_div hσ).2 (by linarith)
  refine ⟨σ, s ^ (1 + α) * (C₂ * ((1 + C₁) * s ^ D + C₁)), hσ, hσ1, by positivity,
    fun z₀ R A b H g f M X hR hR1 hf hM hX hfX ↦ ?_⟩
  set S := cylTwo z₀ (R / 2)
  set ρ := σ * (R / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ ≤ R / 2 := mul_le_of_le_one_left (by positivity) hσ1
  have hsR : s * ρ = R := by rw [hρ, hs]; field_simp
  have hsub {z : Phase d} (hz : z ∈ S) := cylTwo_subset_of_mem_half hz hρR
  have hX' (z : Phase d) (hz : z ∈ S) :
      eLpNorm f 2 ((twoSidedKinetic d).avgMeasure z ρ) ≤ ENNReal.ofReal (s ^ D * X) := by
    have h1 := CylinderGeometry.eLpNorm_avgMeasure_le_of_subset (G := twoSidedKinetic d) one_le_two
      hρ0 (by linarith) (hsub hz) f
    rw [← hsR, mul_div_cancel_right₀ _ hρ0.ne', hsR] at h1
    rw [ENNReal.ofReal_mul (by positivity)]
    exact h1.trans (mul_le_mul_right hfX _)
  choose! v hv using fun z (hz : z ∈ S) ↦ by
    have r := Measure.restrict_mono (hsub hz) (le_refl volume)
    exact happ z ρ A b H g f M (s ^ D * X) hρ0 (by nlinarith) (hf.isWeakSolution.mono (hsub hz))
      (hf.isEllipticCoeff.mono (hsub hz)) (hf.isEllipticCoeff.isHolderEllipticAt
        (isOpen_cylTwo _ _) hα hf.matrix_holder ((twoSidedKinetic d).cyl_mono z₀ (by linarith) hz)
          (hsub hz)) (hf.aestronglyMeasurable_rhs.mono_measure r)
      (hf.abs_rhs_le.filter_mono (ae_mono r)) hM (by positivity) (hX' z hz)
  refine ⟨_, fun z ↦ (v z).1, fun z ↦ (v z).2, hv, ?_⟩
  have h1 := (hexp S ρ _ (s ^ D * X) f _ _ hρ0 (by positivity) (by positivity) hv hX').rescale hα
    hρ0 hs1
  rw [hsR] at h1
  refine h1.mono_const hR ?_ fun z _ ↦ rfl
  rw [mul_assoc, mul_assoc C₂]
  gcongr
  have h2 : ρ ^ 2 * M ≤ R ^ 2 * M := by
    gcongr
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hC₁.le
  have h4 : 0 ≤ (1 + C₁) * s ^ D * (R ^ 2 * M) + C₁ * X := by positivity
  linarith

/-- **Interior Hölder estimate of the velocity gradient.** Let `f` be a weak solution of `(∂ₜ +
v·∇ₓ) f = ∇ᵥ·(A ∇ᵥ f) + b·∇ᵥ f + g` in the two-sided kinetic cylinder `Q_R(z₀)`, `R ≤ 1`, with an
elliptic matrix `A` which is Hölder continuous with the exponent `α ∈ (0, 1)`, and bounded `b` and
`g`. Then `f` has a representative in `Q_{R/2}(z₀)` which is differentiable in the velocity, its
weak velocity gradient is the classical one, and `R |∇ᵥ f|`, the Hölder seminorm of `∇ᵥ f` and the
first-order remainder are bounded by the average of `f` and the bound of `R² g`. -/
theorem exists_velocity_gradient_holder (d : ℕ) {α lam Lam K : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z₀ : Phase d) (R : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b H : Phase d → EuclideanSpace ℝ (Fin d)) (g f : Phase d → ℝ) (M X : ℝ), 0 < R → R ≤ 1 →
      IsWeakSchauderSolution (cylTwo z₀ R) α lam Lam K M A b g f H → 0 ≤ M → 0 ≤ X →
      eLpNorm f 2 ((twoSidedKinetic d).avgMeasure z₀ R) ≤ ENNReal.ofReal X →
      ∃ v : Phase d → ℝ, f =ᵐ[volume.restrict (cylTwo z₀ (R / 2))] v ∧
        (∀ᵐ z ∂volume.restrict (cylTwo z₀ (R / 2)),
          H z = (InnerProductSpace.toDual ℝ _).symm (vFDeriv v z)) ∧
        (∀ z ∈ cylTwo z₀ (R / 2), DifferentiableAt ℝ (fun w ↦ v (z.1, z.2.1, w)) z.2.2) ∧
        IsVelocityExpansion α R (C * (X + R ^ 2 * M)) (cylTwo z₀ (R / 2)) v (vFDeriv v) := by
  obtain ⟨σ, C, hσ, hσ1, hC, h⟩ := exists_velocity_expansion d (Lam := Lam) hα hα1 hlam hK
  refine ⟨C, hC, fun z₀ R A b H g f M X hR hR1 hf hM hX hfX ↦ ?_⟩
  obtain ⟨N, c, l, happ, hE⟩ := h z₀ R A b H g f M X hR hR1 hf hM hX hfX
  have hSo : IsOpen (cylTwo z₀ (R / 2)) := isOpen_cylTwo _ _
  have hder (z : Phase d) (hz : z ∈ cylTwo z₀ (R / 2)) := hE.hasFDerivAt hα hR hSo hz
  have hfR : IntegrableOn f (cylTwo z₀ R) := by
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := twoSidedKinetic d) z₀ hR
    have h1 : MemLp f 2 ((twoSidedKinetic d).avgMeasure z₀ R) :=
      memLp_iff_eLpNorm_of_isFiniteMeasure.2 (hfX.trans_lt ENNReal.ofReal_lt_top)
    have h2 := h1.integrable one_le_two
    rwa [CylinderGeometry.avgMeasure, integrable_smul_measure (ENNReal.inv_ne_zero.2
      (CylinderGeometry.measure_cyl_ne_top (G := twoSidedKinetic d) z₀ hR)) (ENNReal.inv_ne_top.2
        (CylinderGeometry.measure_cyl_ne_zero (G := twoSidedKinetic d) z₀ hR))] at h2
  have hfc := (ae_restrict_iff' hSo.measurableSet).2 (happ.ae_eq hα (by positivity)
    (isOpen_cylTwo z₀ R).measurableSet hfR fun z hz ↦ cylTwo_subset_of_mem_half hz
      (mul_le_of_le_one_left (by positivity) hσ1))
  have hsub := ((hf.isWeakSolution.isKineticSub hf.isEllipticCoeff hf.aestronglyMeasurable_rhs
    hf.abs_rhs_le).mono ((twoSidedKinetic d).cyl_mono z₀ (half_le_self hR.le)))
  refine ⟨c, hfc, ?_, fun z hz ↦ (hder z hz).differentiableAt,
    hE.mono_const hR le_rfl fun z hz ↦ (hder z hz).fderiv⟩
  filter_upwards [hsub.ae_eq_of_hasFDerivAt hSo hfc (hE.continuousOn hα hR) hder,
    ae_restrict_mem hSo.measurableSet] with z h1 hz
  rw [h1, vFDeriv, (hder z hz).fderiv]

end EllipticRegularity.Kinetic
