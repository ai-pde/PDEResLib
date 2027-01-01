import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The mean in `L²` and functions vanishing on a set

Two elementary facts on the mean `⨍ u` of a real function `u ∈ L²(ν)` for a finite measure `ν`,
used to pass from the Poincaré–Wirtinger inequality to the Poincaré inequality for functions
vanishing on a set of positive measure (Gilbarg–Trudinger, (7.45); the Sobolev statements are
`PDEResLib.exists_eLpNorm_le_of_ae_eq_zero`, `Sobolev/Poincare/Mean/Basic.lean`, and
`PDEResLib.exists_eLpNorm_le_of_convex_of_measure_le`, `Sobolev/Compactness/
Consequences.lean`). Nothing here involves derivatives.

## Main results

* `PDEResLib.integral_sq_eq_integral_sq_sub_average_add`: the **orthogonal decomposition**
  `∫ u² = ∫ (u - ⨍ u)² + ν(univ) (⨍ u)²`.
* `PDEResLib.measureReal_mul_sq_average_le`: if `u = 0` on a measurable set `Z`, then
  `ν(Z) (⨍ u)² ≤ ∫ (u - ⨍ u)²`.
-/

open MeasureTheory Set

noncomputable section

namespace PDEResLib

variable {α : Type*} {m : MeasurableSpace α} {ν : Measure α} [IsFiniteMeasure ν] {u : α → ℝ}

/-- **The orthogonal decomposition of `L²` at the mean**: for `u ∈ L²(ν)`, `ν` finite,
`∫ u² = ∫ (u - ⨍ u)² + ν(univ) (⨍ u)²`. -/
theorem integral_sq_eq_integral_sq_sub_average_add (hu : MemLp u 2 ν) :
    ∫ x, u x ^ 2 ∂ν = ∫ x, (u x - ⨍ y, u y ∂ν) ^ 2 ∂ν + ν.real univ * (⨍ y, u y ∂ν) ^ 2 := by
  set c : ℝ := ⨍ y, u y ∂ν
  have hc : MemLp (fun x ↦ u x - c) 2 ν := hu.sub (memLp_const c)
  have h1 : Integrable (fun x ↦ 2 * c * (u x - c)) ν := (hc.integrable one_le_two).const_mul _
  calc ∫ x, u x ^ 2 ∂ν = ∫ x, (u x - c) ^ 2 + (2 * c * (u x - c) + c ^ 2) ∂ν := by
        congr 1 with x; ring
    _ = _ := by
        rw [integral_add hc.integrable_sq (by fun_prop),
          integral_add h1 (integrable_const _), integral_const_mul, integral_sub_average,
          integral_const, smul_eq_mul, mul_zero, zero_add]

/-- **Functions vanishing on a set**: if `u ∈ L²(ν)`, `ν` finite, vanishes on a measurable set
`Z`, then `ν(Z) (⨍ u)² ≤ ∫ (u - ⨍ u)²`. -/
theorem measureReal_mul_sq_average_le (hu : MemLp u 2 ν) {Z : Set α} (hZ : MeasurableSet Z)
    (hZ0 : ∀ x ∈ Z, u x = 0) :
    ν.real Z * (⨍ y, u y ∂ν) ^ 2 ≤ ∫ x, (u x - ⨍ y, u y ∂ν) ^ 2 ∂ν := by
  set c : ℝ := ⨍ y, u y ∂ν
  have hint : Integrable (fun x ↦ (u x - c) ^ 2) ν := (hu.sub (memLp_const c)).integrable_sq
  calc ν.real Z * c ^ 2 = ∫ x in Z, (u x - c) ^ 2 ∂ν := by
        rw [setIntegral_congr_fun hZ (g := fun _ ↦ c ^ 2) fun x hx ↦ by simp [hZ0 x hx],
          setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x, (u x - c) ^ 2 ∂ν :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)

end PDEResLib
