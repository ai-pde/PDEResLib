import PDEResLib.KineticTheory.Equations.Landau.Conservation
import PDEResLib.KineticTheory.Equations.Landau.Equation

/-!
# The collision integrals of a Landau solution converge

`collision γ f g = ∇ · (A[f]∇g − g b[f])` is built from the Bochner integrals `diffMatrix` and
`drift`, which read `0` for non-integrable integrands. For Schwartz `f` (and `γ ≥ 0`) both
integrands are absolutely integrable, so `A[f]`, `b[f]` are genuine convergent integrals (and the
flux is a Schwartz map, `Landau.fluxS_apply`, with `collision = tr ∇(flux)`,
`Landau.collisionS_apply`). Since `IsLandauSolution` asks for Schwartz velocity slices, this
applies to every slice of a Landau solution.

## Main statements

* `integrable_diffMatrix_integrand`, `integrable_drift_integrand`;
* `IsLandauSolution.collision_integrable`.
-/

open MeasureTheory Set
open scoped SchwartzMap

namespace KineticTheory.Landau

variable {d : ℕ} {γ : ℝ}

/-- For Schwartz `f` and `γ > −1`, the integrand of `A[f](v) w` is integrable. -/
theorem integrable_diffMatrix_integrand (hγ : -1 < γ) (f : 𝓢(Vel d, ℝ)) (v w : Vel d) :
    Integrable fun vs => f vs • kernel γ (v - vs) w := by
  have h := (integrable_convK_integrand (continuous_kernelCLM hγ) (norm_kernelCLM_le hγ)
    (ContinuousLinearMap.lsmul ℝ ℝ) f v).comp_sub_left v
  have h2 := (ContinuousLinearMap.apply ℝ (Vel d) w).integrable_comp h
  simpa using h2

/-- For Schwartz `f` and `γ ≥ 0`, the integrand of `b[f](v)` is integrable. -/
theorem integrable_drift_integrand (hγ : 0 ≤ γ) (f : 𝓢(Vel d, ℝ)) (v : Vel d) :
    Integrable fun vs => f vs • kernelDiv γ (v - vs) := by
  have h := (integrable_convK_integrand (continuous_kernelDiv hγ) (norm_kernelDiv_le_pow hγ)
    (ContinuousLinearMap.lsmul ℝ ℝ) f v).comp_sub_left v
  simpa using h

/-- **The collision integrals of a Landau solution converge** (`γ ≥ 0`): for every `t ∈ [0, T)`
and `x`, the integrands defining `A[f(t, x, ·)](v) w` and `b[f(t, x, ·)](v)` are integrable. -/
theorem IsLandauSolution.collision_integrable {ε₀ T : ℝ} {f : ℝ → Vel 3 → Vel 3 → ℝ}
    (hf : IsLandauSolution γ ε₀ T f) (hγ : 0 ≤ γ) {t : ℝ} (ht : t ∈ Ico 0 T) (x : Vel 3) :
    (∀ v w : Vel 3, Integrable fun vs => f t x vs • kernel γ (v - vs) w) ∧
      ∀ v : Vel 3, Integrable fun vs => f t x vs • kernelDiv γ (v - vs) := by
  obtain ⟨φ, hφ⟩ := hf.2.1 t ht x
  rw [← hφ]
  exact ⟨integrable_diffMatrix_integrand (by linarith) φ, integrable_drift_integrand hγ φ⟩

end KineticTheory.Landau
