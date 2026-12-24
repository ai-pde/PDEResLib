import PDEResLib.ConvexIntegration.Scheme.Iteration
import PDEResLib.ConvexIntegration.Transport.WeakSolution
import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability

/-!
# The step estimates of Proposition 3.1 in concrete form

`ConvexIntegration.Scheme.StepEstimates` phrases the estimates (26a)–(26d) of Proposition 3.1 of
Modena–Székelyhidi in an abstract normed-space setting. This file states the same estimates
*concretely*, for smooth periodic space-time functions on `ℝ × 𝕋^ι` measured with Mathlib's
`eLpNorm` on the torus measure `Torus.vol ι`:

* `ConvexIntegration.w1pNorm p v = ‖v‖_{L^p} + ∑ᵢ ‖∂ᵢ v‖_{L^p}`, the `W^{1,p}(𝕋^ι)` norm of a
  vector field;
* `ConvexIntegration.StepEstimatesLp p p' pt M η δ σ ρ₀ ρ₁ u₀ u₁ R₀ R₁`: the estimates
  (26a)–(26d), with `‖R(t)‖_{L¹}` as the defect size, exponents `1/p = p.toReal⁻¹`,
  `1/p' = p'.toReal⁻¹`, and `I_σ = (σ, 1 - σ)`;
* `ConvexIntegration.HasStepLp p p' pt M`: Proposition 3.1 itself: every classical solution
  `(ρ₀, u₀, R₀)` of the continuity-defect equation can be improved to a classical solution
  `(ρ₁, u₁, R₁)` satisfying `StepEstimatesLp`.

The bridge from `HasStepLp` to the abstract `Scheme.HasStep` (with `X = L^p`, `Y = L^{p'}`,
`Z = L^{p̃} × (L^{p̃})^ι`) is in `Scheme/LpScheme.lean`.
-/

open MeasureTheory Set Torus PDEResLib
open scoped ENNReal

namespace ConvexIntegration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `W^{1,p}(𝕋^ι)` norm `‖v‖_{L^p} + ∑ᵢ ‖∂ᵢ v‖_{L^p}` of a vector field. -/
noncomputable def w1pNorm (p : ℝ≥0∞) (v : (ι → ℝ) → ι → ℝ) : ℝ :=
  (eLpNormWithoutMeasurability v p (vol ι)).toReal + ∑ i, (eLpNormWithoutMeasurability (pd i v) p (vol ι)).toReal

/-- The velocity norm uses Mathlib's seminorm on continuously differentiable fields. -/
theorem w1pNorm_eq_of_contDiff (p : ℝ≥0∞) {v : (ι → ℝ) → ι → ℝ} (hv : ContDiff ℝ 1 v) :
    w1pNorm p v = (eLpNorm v p (vol ι)).toReal + ∑ i, (eLpNorm (pd i v) p (vol ι)).toReal := by
  unfold w1pNorm
  rw [eLpNormWithoutMeasurability_eq hv.continuous.aestronglyMeasurable]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg ENNReal.toReal
    (eLpNormWithoutMeasurability_eq (continuous_pd hv le_rfl i).aestronglyMeasurable)

/-- `w1pNorm p v` is nonnegative. -/
theorem w1pNorm_nonneg (p : ℝ≥0∞) (v : (ι → ℝ) → ι → ℝ) : 0 ≤ w1pNorm p v :=
  add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

/-- `(eLpNormWithoutMeasurability v p (vol ι)).toReal` is bounded above by `w1pNorm p v`. -/
theorem toReal_eLpNorm_le_w1pNorm (p : ℝ≥0∞) (v : (ι → ℝ) → ι → ℝ) :
    (eLpNormWithoutMeasurability v p (vol ι)).toReal ≤ w1pNorm p v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

/-- `(eLpNormWithoutMeasurability (pd i v) p (vol ι)).toReal` is bounded above by `w1pNorm p v`. -/
theorem toReal_eLpNorm_pd_le_w1pNorm (p : ℝ≥0∞) (v : (ι → ℝ) → ι → ℝ) (i : ι) :
    (eLpNormWithoutMeasurability (pd i v) p (vol ι)).toReal ≤ w1pNorm p v :=
  calc (eLpNormWithoutMeasurability (pd i v) p (vol ι)).toReal
      ≤ ∑ j, (eLpNormWithoutMeasurability (pd j v) p (vol ι)).toReal :=
        Finset.single_le_sum (f := fun j => (eLpNormWithoutMeasurability (pd j v) p (vol ι)).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    _ ≤ w1pNorm p v := le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- The estimates (26a)–(26d) of Proposition 3.1 for one step `(ρ₀, u₀, R₀) ↦ (ρ₁, u₁, R₁)` with
parameters `η, δ, σ`, in terms of `L^p` norms on the torus. -/
structure StepEstimatesLp (p p' pt : ℝ≥0∞) (M η δ σ : ℝ) (ρ₀ ρ₁ : ℝ → (ι → ℝ) → ℝ)
    (u₀ u₁ R₀ R₁ : ℝ → (ι → ℝ) → ι → ℝ) : Prop where
  /-- (26a) on `I_{σ/2}` -/
  ρ_le : ∀ t ∈ Iσ (σ / 2), (eLpNormWithoutMeasurability (fun x => ρ₁ t x - ρ₀ t x) p (vol ι)).toReal
    ≤ M * η * (eLpNormWithoutMeasurability (R₀ t) 1 (vol ι)).toReal ^ p.toReal⁻¹
  /-- (26a) off `I_{σ/2}` -/
  ρ_eq : ∀ t ∉ Iσ (σ / 2), ρ₁ t = ρ₀ t
  /-- (26b) on `I_{σ/2}` -/
  u_le : ∀ t ∈ Iσ (σ / 2), (eLpNormWithoutMeasurability (fun x => u₁ t x - u₀ t x) p' (vol ι)).toReal
    ≤ M * η⁻¹ * (eLpNormWithoutMeasurability (R₀ t) 1 (vol ι)).toReal ^ p'.toReal⁻¹
  /-- (26b) off `I_{σ/2}` -/
  u_eq : ∀ t ∉ Iσ (σ / 2), u₁ t = u₀ t
  /-- (26c) -/
  w_le : ∀ t, w1pNorm pt (fun x => u₁ t x - u₀ t x) ≤ δ
  /-- (26d) on `I_σ` -/
  defect_le : ∀ t ∈ Iσ σ, (eLpNormWithoutMeasurability (R₁ t) 1 (vol ι)).toReal ≤ δ
  /-- (26d) on `I_{σ/2}` -/
  defect_le_add : ∀ t ∈ Iσ (σ / 2),
    (eLpNormWithoutMeasurability (R₁ t) 1 (vol ι)).toReal ≤ (eLpNormWithoutMeasurability (R₀ t) 1 (vol ι)).toReal + δ
  /-- (26d) off `I_{σ/2}` -/
  defect_le_self : ∀ t ∉ Iσ (σ / 2),
    (eLpNormWithoutMeasurability (R₁ t) 1 (vol ι)).toReal ≤ (eLpNormWithoutMeasurability (R₀ t) 1 (vol ι)).toReal

/-- **Proposition 3.1** (concrete form): every classical solution of the continuity-defect
equation can be improved, with the estimates `StepEstimatesLp` and the constant `M`. -/
def HasStepLp (ι : Type*) [Fintype ι] [DecidableEq ι] (p p' pt : ℝ≥0∞) (M : ℝ) : Prop :=
  ∀ ⦃η δ σ : ℝ⦄, 0 < η → 0 < δ → 0 < σ →
    ∀ (ρ₀ : ℝ → (ι → ℝ) → ℝ) (u₀ R₀ : ℝ → (ι → ℝ) → ι → ℝ),
      IsClassicalDefectSolution ρ₀ u₀ R₀ →
      ∃ (ρ₁ : ℝ → (ι → ℝ) → ℝ) (u₁ R₁ : ℝ → (ι → ℝ) → ι → ℝ),
        IsClassicalDefectSolution ρ₁ u₁ R₁ ∧ StepEstimatesLp p p' pt M η δ σ ρ₀ ρ₁ u₀ u₁ R₀ R₁

/-! ### Algebra of `w1pNorm` -/

/-- `w1pNorm p (fun _ : ι → ℝ => (0 : ι → ℝ))` vanishes. -/
theorem w1pNorm_zero_fun (p : ℝ≥0∞) : w1pNorm p (fun _ : ι → ℝ => (0 : ι → ℝ)) = 0 := by
  unfold w1pNorm
  have h : ∀ i, pd i (fun _ : ι → ℝ => (0 : ι → ℝ)) = fun _ => 0 := fun i => by
    rw [pd_const]; rfl
  have h0 : eLpNormWithoutMeasurability (fun _ : ι → ℝ => (0 : ι → ℝ)) p (vol ι) = 0 :=
    eLpNormWithoutMeasurability_zero
  simp [h, h0]

section w1pAlgebra

variable {d : ℕ}

/-- `w1pNorm p (fun _ : Fin d → ℝ => (0 : Fin d → ℝ))` vanishes. -/
theorem w1pNorm_zero (p : ℝ≥0∞) :
    w1pNorm p (fun _ : Fin d → ℝ => (0 : Fin d → ℝ)) = 0 :=
  w1pNorm_zero_fun p

/-- `w1pNorm p v ≤ C₀ + d C₁` from the bounds `‖v‖_{L^p} ≤ C₀`, `‖∂ᵢ v‖_{L^p} ≤ C₁`. -/
theorem w1pNorm_le_of_le {p : ℝ≥0∞} {v : (Fin d → ℝ) → Fin d → ℝ} {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (h₀ : eLpNormWithoutMeasurability v p (vol (Fin d)) ≤ ENNReal.ofReal C₀)
    (h₁ : ∀ i, eLpNormWithoutMeasurability (pd i v) p (vol (Fin d)) ≤ ENNReal.ofReal C₁) :
    w1pNorm p v ≤ C₀ + d * C₁ := by
  unfold w1pNorm
  calc (eLpNormWithoutMeasurability v p (vol (Fin d))).toReal + ∑ i, (eLpNormWithoutMeasurability (pd i v) p (vol (Fin d))).toReal
      ≤ C₀ + ∑ _i : Fin d, C₁ :=
        add_le_add (ENNReal.toReal_le_of_le_ofReal hC₀ h₀)
          (Finset.sum_le_sum fun i _ => ENNReal.toReal_le_of_le_ofReal hC₁ (h₁ i))
    _ = C₀ + d * C₁ := by simp

/-- Subadditivity of the `W^{1,p}` norm on `C¹` periodic vector fields. -/
theorem w1pNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {v w : (Fin d → ℝ) → Fin d → ℝ}
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) (hvp : IsPeriodic v) (hwp : IsPeriodic w) :
    w1pNorm p (fun x => v x + w x) ≤ w1pNorm p v + w1pNorm p w := by
  have hvc := hv.continuous
  have hwc := hw.continuous
  have h0 : (eLpNorm (fun x => v x + w x) p (vol (Fin d))).toReal
      ≤ (eLpNorm v p (vol (Fin d))).toReal + (eLpNorm w p (vol (Fin d))).toReal := by
    rw [← ENNReal.toReal_add (hvp.eLpNorm_ne_top hvc p) (hwp.eLpNorm_ne_top hwc p)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨hvp.eLpNorm_ne_top hvc p, hwp.eLpNorm_ne_top hwc p⟩)
      (eLpNorm_add_le hp)
  have h1 : ∀ i, (eLpNorm (pd i fun x => v x + w x) p (vol (Fin d))).toReal
      ≤ (eLpNorm (pd i v) p (vol (Fin d))).toReal + (eLpNorm (pd i w) p (vol (Fin d))).toReal := by
    intro i
    have hvi : IsPeriodic (pd i v) := hvp.pd i
    have hwi : IsPeriodic (pd i w) := hwp.pd i
    have hvic : Continuous (pd i v) := continuous_pd hv le_rfl i
    have hwic : Continuous (pd i w) := continuous_pd hw le_rfl i
    have : (fun x => v x + w x) = v + w := rfl
    rw [this, pd_add (hv.differentiable one_ne_zero) (hw.differentiable one_ne_zero) i,
      ← ENNReal.toReal_add (hvi.eLpNorm_ne_top hvic p) (hwi.eLpNorm_ne_top hwic p)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨hvi.eLpNorm_ne_top hvic p, hwi.eLpNorm_ne_top hwic p⟩)
      (eLpNorm_add_le hp)
  rw [w1pNorm_eq_of_contDiff p (hv.add hw), w1pNorm_eq_of_contDiff p hv,
    w1pNorm_eq_of_contDiff p hw]
  calc (eLpNorm (fun x => v x + w x) p (vol (Fin d))).toReal
        + ∑ i, (eLpNorm (pd i fun x => v x + w x) p (vol (Fin d))).toReal
      ≤ ((eLpNorm v p (vol (Fin d))).toReal + (eLpNorm w p (vol (Fin d))).toReal)
        + ∑ i, ((eLpNorm (pd i v) p (vol (Fin d))).toReal
          + (eLpNorm (pd i w) p (vol (Fin d))).toReal) :=
        add_le_add h0 (Finset.sum_le_sum fun i _ => h1 i)
    _ = _ := by rw [Finset.sum_add_distrib]; ring

end w1pAlgebra

end ConvexIntegration
