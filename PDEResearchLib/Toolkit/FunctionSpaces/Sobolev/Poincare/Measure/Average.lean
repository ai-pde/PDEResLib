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
  have hu1 : Integrable u ν := hu.integrable one_le_two
  have hu2 : Integrable (fun x => u x ^ 2) ν := hu.integrable_sq
  have hmean : ∫ x, u x ∂ν = ν.real univ * c := by
    rw [← measure_smul_average ν u, smul_eq_mul]
  have hexp : ∀ x, (u x - c) ^ 2 = u x ^ 2 - 2 * c * u x + c ^ 2 := fun x => by ring
  have h1 : ∫ x, (u x - c) ^ 2 ∂ν =
      ∫ x, u x ^ 2 ∂ν - 2 * c * ∫ x, u x ∂ν + ν.real univ * c ^ 2 := by
    simp only [hexp]
    have h2 : Integrable (fun x => u x ^ 2 - 2 * c * u x) ν := hu2.sub (hu1.const_mul _)
    rw [integral_add h2 (integrable_const _), integral_sub hu2 (hu1.const_mul _),
      integral_const_mul, integral_const, smul_eq_mul]
  rw [h1, hmean]
  ring

/-- **Functions vanishing on a set**: if `u ∈ L²(ν)`, `ν` finite, vanishes on a measurable set
`Z`, then `ν(Z) (⨍ u)² ≤ ∫ (u - ⨍ u)²`. -/
theorem measureReal_mul_sq_average_le (hu : MemLp u 2 ν) {Z : Set α} (hZ : MeasurableSet Z)
    (hZ0 : ∀ x ∈ Z, u x = 0) :
    ν.real Z * (⨍ y, u y ∂ν) ^ 2 ≤ ∫ x, (u x - ⨍ y, u y ∂ν) ^ 2 ∂ν := by
  set c : ℝ := ⨍ y, u y ∂ν
  have hint : Integrable (fun x => (u x - c) ^ 2) ν := (hu.sub (memLp_const c)).integrable_sq
  calc ν.real Z * c ^ 2 = ∫ x in Z, (u x - c) ^ 2 ∂ν := by
        rw [setIntegral_congr_fun hZ (g := fun _ => c ^ 2) fun x hx => by simp [hZ0 x hx],
          setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x, (u x - c) ^ 2 ∂ν :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => sq_nonneg _)

end PDEResLib
