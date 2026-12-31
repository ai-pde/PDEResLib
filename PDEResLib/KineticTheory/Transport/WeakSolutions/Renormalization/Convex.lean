import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-! # Convex renormalizing functions

A *renormalizing function* is a convex differentiable `β : ℝ → ℝ` with `β(0) = β'(0) = 0` and a
Lipschitz derivative. On `L²` it defines the continuous convex functional `Φ(g) = ∫ β(g)` and the
Lipschitz superposition operator `g ↦ β'(g)`, which is a subgradient of `Φ`.

## Main results

* `RenormalizingFunction.integralL2_add_inner_le`: `Φ(f) + ⟪β'(f), g - f⟫ ≤ Φ(g)`.
* `RenormalizingFunction.continuous_integralL2`: `Φ` is continuous on `L²`.
-/

open Filter MeasureTheory Set
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory

/-- A convex differentiable `β : ℝ → ℝ` with `β(0) = β'(0) = 0` and Lipschitz derivative `β'`. -/
structure RenormalizingFunction where
  /-- The function `β`. -/
  toFun : ℝ → ℝ
  /-- The derivative `β'`. -/
  derivFun : ℝ → ℝ
  /-- `β` is convex. -/
  convexOn : ConvexOn ℝ univ toFun
  /-- `β'` is the derivative of `β`. -/
  hasDerivAt : ∀ x, HasDerivAt toFun (derivFun x) x
  /-- A Lipschitz constant of `β'`. -/
  lipConst : ℝ≥0
  /-- `β'` is Lipschitz. -/
  lipschitzWith : LipschitzWith lipConst derivFun
  /-- `β(0) = 0`. -/
  toFun_zero : toFun 0 = 0
  /-- `β'(0) = 0`. -/
  derivFun_zero : derivFun 0 = 0

namespace RenormalizingFunction

/-- A renormalizing function is applied as a function. -/
instance : CoeFun RenormalizingFunction fun _ ↦ ℝ → ℝ := ⟨toFun⟩

variable (R : RenormalizingFunction)

/-- A renormalizing function is continuous. -/
theorem continuous : Continuous R :=
  continuous_iff_continuousAt.2 fun x ↦ (R.hasDerivAt x).continuousAt

/-- The tangent line lies below the graph. -/
theorem add_mul_sub_le (x y : ℝ) : R x + R.derivFun x * (y - x) ≤ R y := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := R.convexOn.le_slope_of_hasDerivAt (mem_univ x) (mem_univ y) h (R.hasDerivAt x)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at hs
    linarith
  · simp
  · have hs := R.convexOn.slope_le_of_hasDerivAt (mem_univ y) (mem_univ x) h (R.hasDerivAt x)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at hs
    linarith [show R.derivFun x * (y - x) = -(R.derivFun x * (x - y)) by ring]

/-- The derivative of a renormalizing function grows at most linearly. -/
theorem abs_derivFun_le (x : ℝ) : |R.derivFun x| ≤ R.lipConst * |x| := by
  simpa [R.derivFun_zero, Real.dist_eq] using R.lipschitzWith.dist_le_mul x 0

/-- One-sided bound for the difference of two values of a renormalizing function. -/
private theorem sub_le_mul (x y : ℝ) : R x - R y ≤ R.lipConst * |x| * |x - y| := by
  have h₁ := R.add_mul_sub_le x y
  have h₂ := neg_abs_le (R.derivFun x * (y - x))
  have h₃ := mul_le_mul_of_nonneg_right (R.abs_derivFun_le x) (abs_nonneg (x - y))
  rw [abs_mul, abs_sub_comm] at h₂
  linarith

/-- `|β(x) - β(y)| ≤ L (|x| + |y|) |x - y|`. -/
theorem abs_sub_le (x y : ℝ) : |R x - R y| ≤ R.lipConst * (|x| + |y|) * |x - y| := by
  have h₁ := R.sub_le_mul x y
  have h₂ := R.sub_le_mul y x
  have hx := mul_nonneg (mul_nonneg R.lipConst.coe_nonneg (abs_nonneg x)) (abs_nonneg (x - y))
  have hy := mul_nonneg (mul_nonneg R.lipConst.coe_nonneg (abs_nonneg y)) (abs_nonneg (x - y))
  have e : R.lipConst * (|x| + |y|) * |x - y| =
      R.lipConst * |x| * |x - y| + R.lipConst * |y| * |x - y| := by ring
  rw [abs_sub_comm y x] at h₂
  rw [abs_sub_le_iff, e]
  constructor <;> linarith

/-- A renormalizing function grows at most quadratically. -/
theorem abs_le (x : ℝ) : |R x| ≤ R.lipConst * x ^ 2 := by
  have h := R.abs_sub_le x 0
  rw [show R 0 = 0 from R.toFun_zero, sub_zero, sub_zero, abs_zero, add_zero, mul_assoc,
    ← sq, sq_abs] at h
  exact h

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The superposition operator `g ↦ β'(g)` on `L²`. -/
def compL2 (g : Lp ℝ 2 μ) : Lp ℝ 2 μ := R.lipschitzWith.compLp R.derivFun_zero g

/-- The composition operator is given by the derivative of `R` at `g`. -/
theorem coeFn_compL2 (g : Lp ℝ 2 μ) : R.compL2 g =ᵐ[μ] fun z ↦ R.derivFun (g z) :=
  R.lipschitzWith.coeFn_compLp R.derivFun_zero g

/-- The composition with the derivative of `R` is continuous on `L²`. -/
theorem continuous_compL2 : Continuous (R.compL2 (μ := μ)) :=
  R.lipschitzWith.continuous_compLp R.derivFun_zero

/-- The functional `Φ(g) = ∫ β(g)` on `L²`. -/
def integralL2 (g : Lp ℝ 2 μ) : ℝ := ∫ z, R (g z) ∂μ

/-- The function `R ∘ g` is integrable for `g` in `L²`. -/
theorem integrable_comp (g : Lp ℝ 2 μ) : Integrable (fun z ↦ R (g z)) μ :=
  ((Lp.memLp g).integrable_sq.const_mul R.lipConst).mono'
    (R.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact R.abs_le _)

/-- The product of the moduli of two `L²` functions is integrable. -/
private theorem integrable_abs_mul_abs (f g : Lp ℝ 2 μ) :
    Integrable (fun z ↦ |f z| * |g z|) μ := by
  have h := (Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm
  simp only [Real.norm_eq_abs] at h
  exact h

/-- The Cauchy–Schwarz inequality for the moduli of two `L²` functions. -/
private theorem integral_abs_mul_abs_le (f g : Lp ℝ 2 μ) :
    ∫ z, |f z| * |g z| ∂μ ≤ ‖f‖ * ‖g‖ := by
  calc ∫ z, |f z| * |g z| ∂μ = ⟪|f|, |g|⟫ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_abs f, Lp.coeFn_abs g] with z hf hg
        rw [Real.inner_apply, hf, hg, mul_comm]
    _ ≤ ‖|f|‖ * ‖|g|‖ := real_inner_le_norm _ _
    _ = ‖f‖ * ‖g‖ := by rw [norm_abs_eq_norm, norm_abs_eq_norm]

/-- `|Φ(f) - Φ(g)| ≤ L (‖f‖ + ‖g‖) ‖f - g‖`. -/
theorem abs_integralL2_sub_le (f g : Lp ℝ 2 μ) :
    |R.integralL2 f - R.integralL2 g| ≤ R.lipConst * (‖f‖ + ‖g‖) * ‖f - g‖ := by
  have hi := (integrable_abs_mul_abs f (f - g)).add (integrable_abs_mul_abs g (f - g))
  have hb : Integrable (fun z ↦ R.lipConst * (|f z| * |(f - g) z| + |g z| * |(f - g) z|)) μ :=
    hi.const_mul _
  rw [integralL2, integralL2, ← integral_sub (R.integrable_comp f) (R.integrable_comp g)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ z, |R (f z) - R (g z)| ∂μ
      ≤ ∫ z, R.lipConst * (|f z| * |(f - g) z| + |g z| * |(f - g) z|) ∂μ := by
        refine integral_mono_ae ((R.integrable_comp f).sub (R.integrable_comp g)).abs hb ?_
        filter_upwards [Lp.coeFn_sub f g] with z hz
        rw [hz, Pi.sub_apply, ← add_mul, ← mul_assoc]
        exact R.abs_sub_le _ _
    _ ≤ R.lipConst * (‖f‖ * ‖f - g‖ + ‖g‖ * ‖f - g‖) := by
        rw [integral_const_mul, integral_add (integrable_abs_mul_abs f (f - g))
          (integrable_abs_mul_abs g (f - g))]
        gcongr <;> exact integral_abs_mul_abs_le _ _
    _ = R.lipConst * (‖f‖ + ‖g‖) * ‖f - g‖ := by ring

/-- The integral of `R ∘ g` depends continuously on `g` in `L²`. -/
theorem continuous_integralL2 : Continuous (R.integralL2 (μ := μ)) := by
  refine continuous_iff_continuousAt.2 fun f ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h := ((continuous_const.mul (continuous_norm.add continuous_const)).mul
    (continuous_id.sub continuous_const).norm :
      Continuous fun g : Lp ℝ 2 μ ↦ R.lipConst * (‖g‖ + ‖f‖) * ‖g - f‖).tendsto' f 0
        (by simp)
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun g ↦ (Real.norm_eq_abs _).trans_le (R.abs_integralL2_sub_le g f)) h

/-- **Subgradient inequality**: `Φ(f) + ⟪β'(f), g - f⟫ ≤ Φ(g)`. -/
theorem integralL2_add_inner_le (f g : Lp ℝ 2 μ) :
    R.integralL2 f + ⟪R.compL2 f, g - f⟫ ≤ R.integralL2 g := by
  have he : (fun z ↦ ⟪R.compL2 f z, (g - f) z⟫) =ᵐ[μ]
      fun z ↦ R.derivFun (f z) * (g z - f z) := by
    filter_upwards [R.coeFn_compL2 f, Lp.coeFn_sub g f] with z h₁ h₂
    rw [Real.inner_apply, h₁, h₂, Pi.sub_apply, mul_comm]
  have hi := (L2.integrable_inner (R.compL2 f) (g - f)).congr he
  rw [L2.inner_def, integral_congr_ae he, integralL2, integralL2,
    ← integral_add (R.integrable_comp f) hi]
  exact integral_mono ((R.integrable_comp f).add hi) (R.integrable_comp g)
    fun z ↦ R.add_mul_sub_le _ _

end RenormalizingFunction

end KineticTheory
