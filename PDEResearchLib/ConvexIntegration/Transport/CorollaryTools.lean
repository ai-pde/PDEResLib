import PDEResearchLib.ConvexIntegration.Transport.WeakSolution
import PDEResearchLib.ConvexIntegration.BuildingBlocks.MikadoIntegrals
import PDEResearchLib.ConvexIntegration.Torus.LpReal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Ingredients for the corollaries of Theorem 1.2

Corollaries 1.3 and 1.4 of Modena–Székelyhidi apply Theorem 1.2 to a density of the form
`ρ̄(t, x) = χ(t) ρb(x)` with `χ = 0` near `t = 0`, `χ = 1` near `t = 1` and `∫ ρb = 0`. This file
provides

* `timeCutoff`: a smooth `χ : ℝ → [0, 1]` with `χ = 0` on `(-∞, 1/4]` and `χ = 1` on `[3/4, ∞)`;
* `timeProduct χ ρb`: the space-time density `χ(t) ρb(x)`, smooth periodic, with
  time-independent (zero) spatial mean when `∫ ρb = 0`;
* `modelDensity P`: a concrete smooth periodic `ρb` on `𝕋^d` (`d ≥ 2`) with `∫ ρb = 0` and
  `‖ρb‖_{L^p} ≠ 0` (a Mikado pipe with `μ = 2`), used for Corollary 1.4;
* `IsWeakSolution.zero`: `ρ ≡ 0` is a weak solution for every weakly divergence-free field,
  the "trivial" competitor in the non-uniqueness statement.
-/

open MeasureTheory Set Torus Filter Topology
open scoped ContDiff ENNReal

namespace ConvexIntegration

/-! ### The time cutoff -/

/-- `timeCutoff t = 0` for `t ≤ 1/4`, `= 1` for `t ≥ 3/4`, smooth with values in `[0, 1]`. -/
noncomputable def timeCutoff (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

/-- `timeCutoff` is smooth. -/
theorem contDiff_timeCutoff : ContDiff ℝ ∞ timeCutoff := by
  show ContDiff ℝ ∞ fun t => Real.smoothTransition (2 * t - 1 / 2)
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- If `t ≤ 1 / 4`, then `timeCutoff t` vanishes. -/
theorem timeCutoff_eq_zero {t : ℝ} (ht : t ≤ 1 / 4) : timeCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- If `3 / 4 ≤ t`, then `timeCutoff t` equals one. -/
theorem timeCutoff_eq_one {t : ℝ} (ht : 3 / 4 ≤ t) : timeCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `timeCutoff 0` vanishes. -/
@[simp] theorem timeCutoff_zero : timeCutoff 0 = 0 := timeCutoff_eq_zero (by norm_num)

/-- `timeCutoff 1` equals one. -/
@[simp] theorem timeCutoff_one : timeCutoff 1 = 1 := timeCutoff_eq_one (by norm_num)

/-! ### Densities of the form `χ(t) ρb(x)` -/

variable {ι : Type*}

/-- `timeProduct χ ρb t x = χ t * ρb x`. -/
noncomputable def timeProduct (χ : ℝ → ℝ) (ρb : (ι → ℝ) → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  χ t * ρb x

/-- Assume `χ` is smooth, `ρb` is smooth, and `ρb` is periodic. Then `timeProduct χ ρb` is smooth
and periodic. -/
theorem isSmoothPeriodic_timeProduct [Fintype ι] {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {ρb : (ι → ℝ) → ℝ}
    (hc : ContDiff ℝ ∞ ρb) (hp : IsPeriodic ρb) : IsSmoothPeriodic (timeProduct χ ρb) :=
  (IsSmoothPeriodic.ofTime hχ).mul (IsSmoothPeriodic.ofSpace hc hp)

/-- `∫ x, timeProduct χ ρb t x ∂(vol ι)` equals `χ t * ∫ x, ρb x ∂(vol ι)`. -/
theorem integral_timeProduct [Fintype ι] (χ : ℝ → ℝ) (ρb : (ι → ℝ) → ℝ) (t : ℝ) :
    ∫ x, timeProduct χ ρb t x ∂(vol ι) = χ t * ∫ x, ρb x ∂(vol ι) := by
  unfold timeProduct; exact integral_const_mul _ _

/-- The spatial mean of `χ(t) ρb` is time-independent when `∫ ρb = 0`. -/
theorem integral_timeProduct_eq [Fintype ι] (χ : ℝ → ℝ) {ρb : (ι → ℝ) → ℝ}
    (h0 : ∫ x, ρb x ∂(vol ι) = 0)
    (t : ℝ) : ∫ x, timeProduct χ ρb t x ∂(vol ι) = ∫ x, timeProduct χ ρb 0 x ∂(vol ι) := by
  rw [integral_timeProduct, integral_timeProduct, h0, mul_zero, mul_zero]

/-- `timeProduct timeCutoff ρb 0` is given pointwise by `fun _ => 0`. -/
theorem timeProduct_timeCutoff_zero (ρb : (ι → ℝ) → ℝ) :
    timeProduct timeCutoff ρb 0 = fun _ => 0 := by
  funext x; simp [timeProduct]

/-- `timeProduct timeCutoff ρb 1` equals `ρb`. -/
theorem timeProduct_timeCutoff_one (ρb : (ι → ℝ) → ℝ) : timeProduct timeCutoff ρb 1 = ρb := by
  funext x; simp [timeProduct]

/-! ### `ρ ≡ 0` is a weak solution -/

variable [Fintype ι] [DecidableEq ι]

/-- The zero density is a weak solution of the transport equation for every field `u` whose
time slices in `(0, 1)` are weakly divergence-free. -/
theorem IsWeakSolution.zero {u : ℝ → (ι → ℝ) → ι → ℝ}
    (hu : ∀ t ∈ Ioo (0 : ℝ) 1, IsWeaklyDivFree (u t)) :
    IsWeakSolution (fun _ _ => (0 : ℝ)) u where
  integrable φ := by simp [weakIntegrand]
  eq φ := by simp [weakIntegrand]
  divFree := hu

/-- The zero density solves the weak continuity equation for the given velocity. -/
theorem IsWeakSolution.zero_of {ρ : ℝ → (ι → ℝ) → ℝ} {u : ℝ → (ι → ℝ) → ι → ℝ}
    (h : IsWeakSolution ρ u) : IsWeakSolution (fun _ _ => (0 : ℝ)) u :=
  IsWeakSolution.zero h.divFree

/-! ### A concrete nonzero density with zero mean -/

section model

variable {d : ℕ} (P : Profile)

/-- A smooth periodic density on `𝕋^d` with zero mean and nonzero `L^p` norm: the Mikado pipe
in direction `0` with concentration `μ = 2`. -/
noncomputable def modelDensity (hd : 1 ≤ d) : (Fin d → ℝ) → ℝ :=
  pipe P 2 ⟨0, hd⟩

variable (hd : 1 ≤ d)

/-- `modelDensity P hd` is smooth. -/
theorem contDiff_modelDensity : ContDiff ℝ ∞ (modelDensity P hd) :=
  contDiff_pipe P le_rfl _

/-- `modelDensity P hd` is periodic. -/
theorem isPeriodic_modelDensity : IsPeriodic (modelDensity P hd) :=
  IsPeriodic.pipe P 2 _

/-- If `2 ≤ d`, then `∫ x, modelDensity P hd x ∂(vol (Fin d))` vanishes. -/
theorem integral_modelDensity (hd2 : 2 ≤ d) : ∫ x, modelDensity P hd x ∂(vol (Fin d)) = 0 :=
  integral_pipe P hd2 le_rfl _

/-- `∫ x, modelDensity P hd x ^ 2 ∂(vol (Fin d))` equals `(2⁻¹ : ℝ) ^ (d - 1)`. -/
theorem integral_modelDensity_sq :
    ∫ x, modelDensity P hd x ^ 2 ∂(vol (Fin d)) = (2⁻¹ : ℝ) ^ (d - 1) :=
  integral_pipe_sq P le_rfl _

/-- The model density is not a.e. zero. -/
theorem modelDensity_not_ae_zero : ¬ (modelDensity P hd =ᵐ[vol (Fin d)] 0) := by
  intro h
  have h2 : (fun x => modelDensity P hd x ^ 2) =ᵐ[vol (Fin d)] 0 := by
    filter_upwards [h] with x hx
    simp [hx]
  have := integral_eq_zero_of_ae h2
  rw [integral_modelDensity_sq] at this
  exact (pow_pos (by norm_num) _).ne' this

/-- `‖ρb‖_{L^p} ≠ 0` for every `p ≠ 0`. -/
theorem eLpNorm_modelDensity_ne_zero {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm (modelDensity P hd) p (vol (Fin d)) ≠ 0 := by
  intro h
  rw [eLpNorm_eq_zero_iff (contDiff_modelDensity P hd).continuous.aestronglyMeasurable hp] at h
  exact modelDensity_not_ae_zero P hd h

end model

end ConvexIntegration
