import PDEResLib.KineticTheory.Transport.WeakSolutions.Operators.CompactTests
import PDEResLib.KineticTheory.Transport.WeakSolutions.Operators.PositionShift
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Constructions.Multiplication

/-! # Velocity multipliers on phase `L²`

Multiplication by a bounded continuous function of velocity, `f(x, v) ↦ m(v) f(x, v)`, as a bounded
operator on phase `L²`. It is self-adjoint, commutes with position translations and with other
velocity multipliers, and acts on embedded tests as the pointwise product.

## Main definitions and results

* `mulVelocityL2 m hm hb`: the multiplier, built from `C0Semigroup.mulL2`.
* `inner_mulVelocityL2`, `mulVelocityL2_translate`, `mulVelocityL2_comm`.
* `phaseTestL2_phaseTestMul`: `m · φ` embeds as `mulVelocityL2 m (φ)`.
* `tendsto_mulVelocityL2`: bounded multipliers tending to `1` tend strongly to the identity.
-/

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory

variable {d : ℕ}

local notation "L²" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))
local notation "τ" => translatePositionLp (E := ℝ) (volume : Measure (Vel d))

/-- A bounded velocity multiplier is bounded on phase space. -/
private theorem norm_velocity_le {m : Vel d → ℝ} (hb : ∃ C, ∀ v, |m v| ≤ C)
    (z : Vel d × Vel d) : ‖m z.2‖ ≤ hb.choose := by
  rw [Real.norm_eq_abs]
  exact hb.choose_spec z.2

/-- Multiplication by a bounded continuous function of velocity on phase `L²`. -/
def mulVelocityL2 (m : Vel d → ℝ) (hm : Continuous m) (hb : ∃ C, ∀ v, |m v| ≤ C) : L² →L[ℝ] L² :=
  C0Semigroup.mulL2 (fun z : Vel d × Vel d ↦ m z.2) (hm.comp continuous_snd).aestronglyMeasurable
    hb.choose (norm_velocity_le hb)

variable {m : Vel d → ℝ} (hm : Continuous m) (hb : ∃ C, ∀ v, |m v| ≤ C)

/-- The velocity multiplier acts by multiplication. -/
theorem coeFn_mulVelocityL2 (f : L²) :
    (mulVelocityL2 m hm hb f : Vel d × Vel d → ℝ) =ᵐ[volume] fun z ↦ m z.2 * f z :=
  C0Semigroup.coeFn_mulL2 _ _ _ _ f

/-- Velocity multipliers are self-adjoint. -/
theorem inner_mulVelocityL2 (f g : L²) :
    ⟪mulVelocityL2 m hm hb f, g⟫ = ⟪f, mulVelocityL2 m hm hb g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulVelocityL2 hm hb f, coeFn_mulVelocityL2 hm hb g] with z hf hg
  rw [hf, hg, Real.inner_apply, Real.inner_apply]
  ring

/-- Velocity multipliers commute with position translations. -/
theorem mulVelocityL2_translate (y : Vel d) (f : L²) :
    mulVelocityL2 m hm hb (τ y f) = τ y (mulVelocityL2 m hm hb f) := by
  have hp := translatePosition_measurePreserving (volume : Measure (Vel d)) (Y := Vel d) y
  refine Lp.ext ?_
  filter_upwards [coeFn_mulVelocityL2 hm hb (τ y f), coeFn_translatePositionLp volume y f,
    coeFn_translatePositionLp volume y (mulVelocityL2 m hm hb f),
    (coeFn_mulVelocityL2 hm hb f).comp_tendsto hp.quasiMeasurePreserving.tendsto_ae]
    with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- Two velocity multipliers commute. -/
theorem mulVelocityL2_comm {m' : Vel d → ℝ} (hm' : Continuous m') (hb' : ∃ C, ∀ v, |m' v| ≤ C)
    (f : L²) :
    mulVelocityL2 m hm hb (mulVelocityL2 m' hm' hb' f) =
      mulVelocityL2 m' hm' hb' (mulVelocityL2 m hm hb f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulVelocityL2 hm hb (mulVelocityL2 m' hm' hb' f),
    coeFn_mulVelocityL2 hm' hb' (mulVelocityL2 m hm hb f), coeFn_mulVelocityL2 hm hb f,
    coeFn_mulVelocityL2 hm' hb' f] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, mul_left_comm]

/-- On embedded tests the multiplier is the pointwise product. -/
theorem phaseTestL2_phaseTestMul (hw : ContDiff ℝ ∞ fun z : Vel d × Vel d ↦ m z.2)
    (φ : phaseTestFunctions d) :
    phaseTestL2 (phaseTestMul hw φ) = mulVelocityL2 m hm hb (phaseTestL2 φ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_phaseTestL2 (phaseTestMul hw φ), coeFn_mulVelocityL2 hm hb (phaseTestL2 φ),
    coeFn_phaseTestL2 φ] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, phaseTestMul_apply]

/-- Uniformly bounded multipliers converging pointwise to `1` converge strongly to the identity,
by dominated convergence. -/
theorem tendsto_mulVelocityL2 {χ : ℕ → Vel d → ℝ} (hχ : ∀ n, Continuous (χ n))
    (hb : ∀ n, ∃ C, ∀ v, |χ n v| ≤ C) {C : ℝ} (hC : ∀ n v, |χ n v| ≤ C)
    (hlim : ∀ v, Tendsto (fun n ↦ χ n v) atTop (𝓝 1)) (f : L²) :
    Tendsto (fun n ↦ mulVelocityL2 (χ n) (hχ n) (hb n) f) atTop (𝓝 f) := by
  have hsq (n : ℕ) : ‖mulVelocityL2 (χ n) (hχ n) (hb n) f - f‖ ^ 2 =
      ∫ z, (χ n z.2 - 1) ^ 2 * f z ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (mulVelocityL2 (χ n) (hχ n) (hb n) f) f,
      coeFn_mulVelocityL2 (hχ n) (hb n) f] with z h₁ h₂
    rw [Real.inner_apply, h₁, Pi.sub_apply, h₂]
    ring
  have hint : Tendsto (fun n ↦ ∫ z, (χ n z.2 - 1) ^ 2 * f z ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ z : Vel d × Vel d, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ (|C| + 1) ^ 2 * f z ^ 2)
      (fun n ↦ ?_) ((Lp.memLp f).integrable_sq.const_mul _) (fun n ↦ ?_) ?_
    · exact ((((hχ n).comp continuous_snd).sub continuous_const).pow 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable f).pow 2)
    · refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs (χ n z.2 - 1)]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
      rw [abs_one]
      linarith [hC n z.2, le_abs_self C]
    · refine ae_of_all _ fun z ↦ ?_
      have h := (((hlim z.2).sub_const 1).pow 2).mul_const (f z ^ 2)
      simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := hint.sqrt
  simp only [← hsq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h
  exact h

end KineticTheory
