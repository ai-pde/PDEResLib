import PDEResLib.EllipticRegularity.Kinetic.Equation.EllipticSubsolutions

/-!
# Weak solutions of kinetic equations with measurable coefficients

The equation is `(∂ₜ + v · ∇ₓ) f = ∇ᵥ · (A ∇ᵥ f) + b · ∇ᵥ f + g`.

## Main definitions

* `IsEllipticCoeff U lam Lam A b`: `A` is measurable and elliptic, `b` is measurable and
  bounded.
* `IsWeakSolution U A b g f H`: weak solutions `f` with the velocity gradient `H`.

## Main results

* `IsWeakSolution.neg`: `-f` solves the equation with the source `-g`.
* `IsWeakSolution.isEllipticSub`: solutions are subsolutions with an elliptic flux.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **Uniformly elliptic coefficients** on `U`: `⟪A(z) ξ, ξ⟫ ≥ lam ‖ξ‖²`, `‖A(z)‖ ≤ Lam` and
`‖b(z)‖ ≤ Lam` for almost every `z ∈ U`. -/
structure IsEllipticCoeff (U : Set (Phase d)) (lam Lam : ℝ)
    (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Phase d → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The coefficients are measurable. -/
  aestronglyMeasurable : AEStronglyMeasurable A (volume.restrict U)
  /-- The lower bound. -/
  lower : ∀ᵐ z ∂volume.restrict U, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ
  /-- The upper bound. -/
  upper : ∀ᵐ z ∂volume.restrict U, ‖A z‖ ≤ Lam
  /-- The drift is measurable. -/
  aestronglyMeasurable_drift : AEStronglyMeasurable b (volume.restrict U)
  /-- The bound of the drift. -/
  drift_le : ∀ᵐ z ∂volume.restrict U, ‖b z‖ ≤ Lam

/-- **Weak solutions** of `(∂ₜ + v · ∇ₓ) f = ∇ᵥ · (A ∇ᵥ f) + b · ∇ᵥ f + g` on `U`, with the weak
velocity gradient `H` of `f`. -/
structure IsWeakSolution (U : Set (Phase d))
    (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Phase d → EuclideanSpace ℝ (Fin d)) (g f : Phase d → ℝ)
    (H : Phase d → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The function is locally square integrable. -/
  memLp : ∀ K ⊆ U, IsCompact K → MemLp f 2 (volume.restrict K)
  /-- The velocity gradient is locally square integrable. -/
  memLp_grad : ∀ K ⊆ U, IsCompact K → MemLp H 2 (volume.restrict K)
  /-- `H` is the weak velocity gradient. -/
  weakGrad : ∀ φ, IsTest U φ → ∀ w, ∫ z, f z * inner ℝ (vGrad φ z) w = -∫ z, φ z * inner ℝ (H z) w
  /-- The equation. -/
  eq : ∀ φ, IsTest U φ → ∫ z, (-(f z * transport φ z) + inner ℝ (A z (H z)) (vGrad φ z)) =
    ∫ z, (inner ℝ (b z) (H z) + g z) * φ z

variable {U : Set (Phase d)} {lam Lam M : ℝ} {f g : Phase d → ℝ}
  {A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b H : Phase d → EuclideanSpace ℝ (Fin d)}

/-- The equation is linear: `-f` is a solution with the source `-g`. -/
theorem IsWeakSolution.neg (h : IsWeakSolution U A b g f H) : IsWeakSolution U A b (-g) (-f) (-H) :=
  ⟨fun K hK hKc ↦ (h.memLp K hK hKc).neg, fun K hK hKc ↦ (h.memLp_grad K hK hKc).neg,
    fun φ hφ w ↦ by simpa [integral_neg] using congrArg Neg.neg (h.weakGrad φ hφ w),
    fun φ hφ ↦ by
      have := congrArg Neg.neg (h.eq φ hφ)
      rw [← integral_neg, ← integral_neg] at this
      convert this using 3 <;> simp <;> ring⟩

/-- **Weak solutions are subsolutions with an elliptic flux**, for a bounded source. -/
theorem IsWeakSolution.isEllipticSub (h : IsWeakSolution U A b g f H)
    (hA : IsEllipticCoeff U lam Lam A b) (hg : AEStronglyMeasurable g (volume.restrict U))
    (hgM : ∀ᵐ z ∂volume.restrict U, |g z| ≤ M) :
    IsEllipticSub U lam Lam f H (fun z ↦ A z (H z)) fun _ ↦ M := by
  have r {K : Set (Phase d)} (hK : K ⊆ U) := Measure.restrict_mono hK (le_refl volume)
  have hS : ∀ᵐ z ∂volume.restrict U, ‖A z (H z)‖ ≤ Lam * ‖H z‖ :=
    hA.upper.mono fun z hz ↦ (A z).le_of_opNorm_le hz _
  have hb : ∀ᵐ z ∂volume.restrict U, ‖inner ℝ (b z) (H z) + g z‖ ≤ Lam * ‖H z‖ + M := by
    filter_upwards [hA.drift_le, hgM] with z h1 h2
    exact (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans (by gcongr)) h2)
  have hi (K) (hK : K ⊆ U) (hKc : IsCompact K) :
      IntegrableOn (fun z ↦ Lam * ‖H z‖ + M) K := by
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    exact (((h.memLp_grad K hK hKc).integrable one_le_two).norm.const_mul Lam).add
      (integrable_const M)
  have hs : IsKineticSub U f H (fun z ↦ A z (H z)) fun z ↦ inner ℝ (b z) (H z) + g z :=
    ⟨h.memLp, h.memLp_grad, fun K hK hKc ↦ (h.memLp_grad K hK hKc).of_le_mul
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        (hA.aestronglyMeasurable.mono_measure (r hK))
          (h.memLp_grad K hK hKc).aestronglyMeasurable) (hS.filter_mono (ae_mono (r hK))),
      fun K hK hKc ↦ (hi K hK hKc).mono' (((hA.aestronglyMeasurable_drift.mono_measure (r hK)).inner
        (h.memLp_grad K hK hKc).aestronglyMeasurable).add (hg.mono_measure (r hK)))
          (hb.filter_mono (ae_mono (r hK))), h.weakGrad, fun φ hφ _ ↦ (h.eq φ hφ).le⟩
  exact ⟨hs.mono_source hi (hb.mono fun z hz ↦ (le_abs_self _).trans hz),
    hA.lower.mono fun z hz ↦ hz _, hS⟩

end EllipticRegularity.Kinetic
