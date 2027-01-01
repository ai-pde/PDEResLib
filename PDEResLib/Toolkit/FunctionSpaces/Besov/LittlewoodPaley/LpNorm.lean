import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.Tempered
import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# The `L^p` size of a tempered distribution

For `1 ≤ p ≤ ∞` and a tempered distribution `T ∈ 𝓢'(V, ℂ)`,

  `distLpNorm p T = ⨅ {‖f‖_{L^p} | f ∈ L^p, T = f}`  (in `ℝ≥0∞`).

Because `L^p ↪ 𝓢'` is injective (`PDEResLib.injective_lp_toTemperedDistribution`), this is
`‖f‖_{L^p}` when
`T` is represented by `f ∈ L^p`, and `∞` when `T` is not an `L^p` function (`distLpNorm_coe`,
`distLpNorm_eq_top`). This is the size used for the Littlewood–Paley blocks `Δ_j u` of a general
tempered distribution `u` in the Besov norm. It mirrors Mathlib's `MemSobolev`, where membership
also means "represented by an `Lp` function".

We prove the seminorm properties (`distLpNorm_add_le`, `distLpNorm_smul`, `distLpNorm_neg`) and
definiteness (`eq_zero_of_distLpNorm_eq_zero`).
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

noncomputable section

namespace Besov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The `L^p` size of a tempered distribution: `‖f‖_{L^p}` if `T = f ∈ L^p`, `∞` otherwise. -/
def distLpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : 𝓢'(V, ℂ)) : ℝ≥0∞ :=
  ⨅ (f : Lp ℂ p (volume : Measure V)) (_ : (f : 𝓢'(V, ℂ)) = T), ‖f‖ₑ

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `((f - g : Lp ℂ p volume) : 𝓢'(V, ℂ))` equals `(f : 𝓢'(V, ℂ)) - (g : 𝓢'(V, ℂ))`. -/
theorem coe_Lp_sub (f g : Lp ℂ p (volume : Measure V)) :
    ((f - g : Lp ℂ p volume) : 𝓢'(V, ℂ)) = (f : 𝓢'(V, ℂ)) - (g : 𝓢'(V, ℂ)) :=
  map_sub (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume p) f g

/-- `((0 : Lp ℂ p (volume : Measure V)) : 𝓢'(V, ℂ))` vanishes. -/
theorem coe_Lp_zero : ((0 : Lp ℂ p (volume : Measure V)) : 𝓢'(V, ℂ)) = 0 :=
  map_zero (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume p)

/-- If `(f : 𝓢'(V, ℂ)) = T`, then `distLpNorm p T` is bounded above by the extended norm of `f`.
-/
theorem distLpNorm_le {T : 𝓢'(V, ℂ)} (f : Lp ℂ p (volume : Measure V))
    (hf : (f : 𝓢'(V, ℂ)) = T) : distLpNorm p T ≤ ‖f‖ₑ :=
  iInf₂_le f hf

/-- `distLpNorm p (f : 𝓢'(V, ℂ))` equals the extended norm of `f`. -/
@[simp]
theorem distLpNorm_coe (f : Lp ℂ p (volume : Measure V)) : distLpNorm p (f : 𝓢'(V, ℂ)) = ‖f‖ₑ := by
  refine le_antisymm (distLpNorm_le f rfl) (le_iInf₂ fun g hg ↦ ?_)
  rw [PDEResLib.injective_lp_toTemperedDistribution hg]

/-- If `∀ f : Lp ℂ p (volume : Measure V), (f : 𝓢'(V, ℂ)) ≠ T`, then `distLpNorm p T` equals `∞`.
-/
theorem distLpNorm_eq_top {T : 𝓢'(V, ℂ)}
    (h : ∀ f : Lp ℂ p (volume : Measure V), (f : 𝓢'(V, ℂ)) ≠ T) : distLpNorm p T = ∞ := by
  simp only [distLpNorm]
  exact le_antisymm le_top (le_iInf₂ fun f hf ↦ absurd hf (h f))

/-- A distribution of finite `L^p` size is an `L^p` function, with that norm. -/
theorem exists_eq_of_distLpNorm_ne_top {T : 𝓢'(V, ℂ)} (h : distLpNorm p T ≠ ∞) :
    ∃ f : Lp ℂ p (volume : Measure V), (f : 𝓢'(V, ℂ)) = T ∧ ‖f‖ₑ = distLpNorm p T := by
  by_contra hno
  push Not at hno
  refine h (distLpNorm_eq_top fun f hf ↦ ?_)
  exact hno f hf (by rw [← hf, distLpNorm_coe])

/-- `distLpNorm p (0 : 𝓢'(V, ℂ))` vanishes. -/
@[simp]
theorem distLpNorm_zero : distLpNorm p (0 : 𝓢'(V, ℂ)) = 0 := by
  have := distLpNorm_coe (p := p) (0 : Lp ℂ p (volume : Measure V))
  rw [coe_Lp_zero, eNorm_zero] at this
  exact this

/-- `distLpNorm p (T + S)` is bounded above by `distLpNorm p T + distLpNorm p S`. -/
theorem distLpNorm_add_le (T S : 𝓢'(V, ℂ)) :
    distLpNorm p (T + S) ≤ distLpNorm p T + distLpNorm p S := by
  by_cases hT : distLpNorm p T = ∞
  · simp [hT]
  by_cases hS : distLpNorm p S = ∞
  · simp [hS]
  obtain ⟨f, rfl, -⟩ := exists_eq_of_distLpNorm_ne_top hT
  obtain ⟨g, rfl, -⟩ := exists_eq_of_distLpNorm_ne_top hS
  rw [← PDEResLib.coe_lp_add, distLpNorm_coe, distLpNorm_coe, distLpNorm_coe]
  exact eNorm_add_le _ _

/-- `distLpNorm p (c • T)` equals `‖c‖ₑ * distLpNorm p T`. -/
theorem distLpNorm_smul (c : ℂ) (T : 𝓢'(V, ℂ)) :
    distLpNorm p (c • T) = ‖c‖ₑ * distLpNorm p T := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul ℂ T, distLpNorm_zero, eNorm_zero, zero_mul]
  have key {c : ℂ} (hc : c ≠ 0) (T : 𝓢'(V, ℂ)) :
      distLpNorm p (c • T) ≤ ‖c‖ₑ * distLpNorm p T := by
    by_cases hT : distLpNorm p T = ∞
    · simp [hT, ENNReal.mul_top, hc]
    obtain ⟨f, rfl, -⟩ := exists_eq_of_distLpNorm_ne_top hT
    rw [← PDEResLib.coe_lp_smul, distLpNorm_coe, distLpNorm_coe, eNorm_smul]
  refine (key hc T).antisymm ?_
  have h := mul_le_mul_right (key (inv_ne_zero hc) (c • T)) ‖c‖ₑ
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul, ← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc,
    eNorm_one, one_mul] at h

/-- The `L^p` norm of a tempered distribution is unchanged under negation. -/
theorem distLpNorm_neg (T : 𝓢'(V, ℂ)) : distLpNorm p (-T) = distLpNorm p T := by
  rw [← neg_one_smul ℂ T, distLpNorm_smul]
  simp

/-- The triangle inequality for a difference of tempered distributions. -/
theorem distLpNorm_sub_le (T S : 𝓢'(V, ℂ)) :
    distLpNorm p (T - S) ≤ distLpNorm p T + distLpNorm p S := by
  rw [sub_eq_add_neg]
  exact (distLpNorm_add_le T (-S)).trans_eq (by rw [distLpNorm_neg])

/-- If `distLpNorm p T = 0`, then `T` vanishes. -/
theorem eq_zero_of_distLpNorm_eq_zero {T : 𝓢'(V, ℂ)} (h : distLpNorm p T = 0) : T = 0 := by
  obtain ⟨f, rfl, hf⟩ := exists_eq_of_distLpNorm_ne_top (h ▸ ENNReal.zero_ne_top)
  rw [h, eNorm_eq_zero] at hf
  rw [hf, coe_Lp_zero]

/-- `distLpNorm p (∑ i ∈ s, T i)` is bounded above by `∑ i ∈ s, distLpNorm p (T i)`. -/
theorem distLpNorm_sum_le {ι : Type*} (s : Finset ι) (T : ι → 𝓢'(V, ℂ)) :
    distLpNorm p (∑ i ∈ s, T i) ≤ ∑ i ∈ s, distLpNorm p (T i) :=
  Finset.le_sum_of_subadditive _ distLpNorm_zero.le distLpNorm_add_le s T

end Besov
