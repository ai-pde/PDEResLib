import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# The `L^p` size of a tempered distribution

For `1 ≤ p ≤ ∞` and a tempered distribution `T ∈ 𝓢'(V, ℂ)`,

  `distLpNorm p T = ⨅ {‖f‖_{L^p} | f ∈ L^p, T = f}`  (in `ℝ≥0∞`).

Because `L^p ↪ 𝓢'` is injective (`Lp.toTemperedDistribution_injective`), this is `‖f‖_{L^p}` when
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

/-- The embedding `L^p ↪ 𝓢'` is injective. -/
theorem Lp.toTemperedDistribution_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective fun f : Lp ℂ p (volume : Measure V) => (f : 𝓢'(V, ℂ)) := by
  have h := MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure V)) (p := p)
  exact LinearMap.ker_eq_bot.mp h

/-- The `L^p` size of a tempered distribution: `‖f‖_{L^p}` if `T = f ∈ L^p`, `∞` otherwise. -/
def distLpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : 𝓢'(V, ℂ)) : ℝ≥0∞ :=
  ⨅ (f : Lp ℂ p (volume : Measure V)) (_ : (f : 𝓢'(V, ℂ)) = T), ‖f‖ₑ

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `((f + g : Lp ℂ p volume) : 𝓢'(V, ℂ))` equals `(f : 𝓢'(V, ℂ)) + (g : 𝓢'(V, ℂ))`. -/
theorem coe_Lp_add (f g : Lp ℂ p (volume : Measure V)) :
    ((f + g : Lp ℂ p volume) : 𝓢'(V, ℂ)) = (f : 𝓢'(V, ℂ)) + (g : 𝓢'(V, ℂ)) :=
  map_add (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume p) f g

/-- `((c • f : Lp ℂ p volume) : 𝓢'(V, ℂ))` equals `c • (f : 𝓢'(V, ℂ))`. -/
theorem coe_Lp_smul (c : ℂ) (f : Lp ℂ p (volume : Measure V)) :
    ((c • f : Lp ℂ p volume) : 𝓢'(V, ℂ)) = c • (f : 𝓢'(V, ℂ)) :=
  map_smul (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume p) c f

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
  refine le_antisymm (distLpNorm_le f rfl) (le_iInf₂ fun g hg => ?_)
  rw [Lp.toTemperedDistribution_injective p hg]

/-- If `∀ f : Lp ℂ p (volume : Measure V), (f : 𝓢'(V, ℂ)) ≠ T`, then `distLpNorm p T` equals `∞`.
-/
theorem distLpNorm_eq_top {T : 𝓢'(V, ℂ)}
    (h : ∀ f : Lp ℂ p (volume : Measure V), (f : 𝓢'(V, ℂ)) ≠ T) : distLpNorm p T = ∞ := by
  simp only [distLpNorm]
  exact le_antisymm le_top (le_iInf₂ fun f hf => absurd hf (h f))

/-- A distribution of finite `L^p` size is an `L^p` function, with that norm. -/
theorem exists_eq_of_distLpNorm_ne_top {T : 𝓢'(V, ℂ)} (h : distLpNorm p T ≠ ∞) :
    ∃ f : Lp ℂ p (volume : Measure V), (f : 𝓢'(V, ℂ)) = T ∧ ‖f‖ₑ = distLpNorm p T := by
  by_contra hno
  push Not at hno
  refine h (distLpNorm_eq_top fun f hf => ?_)
  exact hno f hf (by rw [← hf, distLpNorm_coe])

/-- `distLpNorm p (0 : 𝓢'(V, ℂ))` vanishes. -/
@[simp]
theorem distLpNorm_zero : distLpNorm p (0 : 𝓢'(V, ℂ)) = 0 := by
  have := distLpNorm_coe (p := p) (0 : Lp ℂ p (volume : Measure V))
  rw [coe_Lp_zero, enorm_zero] at this
  exact this

/-- `distLpNorm p (T + S)` is bounded above by `distLpNorm p T + distLpNorm p S`. -/
theorem distLpNorm_add_le (T S : 𝓢'(V, ℂ)) :
    distLpNorm p (T + S) ≤ distLpNorm p T + distLpNorm p S := by
  by_cases hT : distLpNorm p T = ∞
  · simp [hT]
  by_cases hS : distLpNorm p S = ∞
  · simp [hS]
  obtain ⟨f, rfl, hf⟩ := exists_eq_of_distLpNorm_ne_top hT
  obtain ⟨g, rfl, hg⟩ := exists_eq_of_distLpNorm_ne_top hS
  calc distLpNorm p ((f : 𝓢'(V, ℂ)) + (g : 𝓢'(V, ℂ)))
        = distLpNorm p ((f + g : Lp ℂ p volume) : 𝓢'(V, ℂ)) := by rw [coe_Lp_add]
    _ = ‖f + g‖ₑ := distLpNorm_coe _
    _ ≤ ‖f‖ₑ + ‖g‖ₑ := enorm_add_le _ _
    _ = _ := by rw [hf, hg]

/-- `distLpNorm p (c • T)` equals `‖c‖ₑ * distLpNorm p T`. -/
theorem distLpNorm_smul (c : ℂ) (T : 𝓢'(V, ℂ)) :
    distLpNorm p (c • T) = ‖c‖ₑ * distLpNorm p T := by
  by_cases hc : c = 0
  · rw [hc, zero_smul ℂ T, distLpNorm_zero, enorm_zero, zero_mul]
  apply le_antisymm
  · by_cases hT : distLpNorm p T = ∞
    · rw [hT, ENNReal.mul_top (by simpa using hc)]; exact le_top
    obtain ⟨f, rfl, hf⟩ := exists_eq_of_distLpNorm_ne_top hT
    refine le_of_eq ?_
    calc distLpNorm p (c • (f : 𝓢'(V, ℂ)))
          = distLpNorm p ((c • f : Lp ℂ p volume) : 𝓢'(V, ℂ)) := by rw [coe_Lp_smul]
      _ = ‖c‖ₑ * ‖f‖ₑ := by rw [distLpNorm_coe, enorm_smul]
      _ = ‖c‖ₑ * distLpNorm p (f : 𝓢'(V, ℂ)) := by rw [hf]
  · by_cases hcT : distLpNorm p (c • T) = ∞
    · rw [hcT]; exact le_top
    obtain ⟨g, hg, hgn⟩ := exists_eq_of_distLpNorm_ne_top hcT
    have hT : T = ((c⁻¹ • g : Lp ℂ p volume) : 𝓢'(V, ℂ)) := by
      rw [coe_Lp_smul, hg, smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine le_of_eq ?_
    calc ‖c‖ₑ * distLpNorm p T = ‖c‖ₑ * (‖c⁻¹‖ₑ * ‖g‖ₑ) := by
          rw [hT, distLpNorm_coe, enorm_smul]
      _ = ‖g‖ₑ := by
          rw [← mul_assoc, ← enorm_mul, mul_inv_cancel₀ hc, enorm_one, one_mul]
      _ = distLpNorm p (c • T) := hgn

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
  rw [h, enorm_eq_zero] at hf
  rw [hf, coe_Lp_zero]

/-- `distLpNorm p (∑ i ∈ s, T i)` is bounded above by `∑ i ∈ s, distLpNorm p (T i)`. -/
theorem distLpNorm_sum_le {ι : Type*} (s : Finset ι) (T : ι → 𝓢'(V, ℂ)) :
    distLpNorm p (∑ i ∈ s, T i) ≤ ∑ i ∈ s, distLpNorm p (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (distLpNorm_add_le _ _).trans (add_le_add le_rfl ih)

end Besov
