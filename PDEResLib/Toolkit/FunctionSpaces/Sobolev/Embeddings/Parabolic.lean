import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.GagliardoNirenberg

/-!
# The parabolic Sobolev embedding

Let `E` be a real normed space of dimension `n ≥ 1` with an additive Haar measure `μ`, `Ω ⊆ E`
open, and `(T, ν)` any measure space of times (for instance an interval with Lebesgue measure).
There is a constant `C = C(E, μ)` such that for every `w : T × E → ℝ` whose time slices
`w(t) = w(t, ·)` lie in `W₀^{1,2}(Ω)` with `|Dw(t)| ≤ G(t, ·)` a.e., for `ν`-a.e. `t`,

`‖w‖_{L^{2(n+2)/n}(T × Ω)} ≤ C (ess sup_{t} ‖w(t)‖_{L²(Ω)})^{2/(n+2)} ‖G‖_{L²(T × Ω)}^{n/(n+2)}`

(Ladyzhenskaya–Solonnikov–Ural'tseva, Ch. II, (3.4)): the energy space
`V₂ = L^∞(L²) ∩ L²(W₀^{1,2})` embeds into `L^{2(n+2)/n}`. The space-time norms are taken with
respect to the product measure `ν.prod (μ.restrict Ω)`, and the statement is slice-wise: no
Bochner space and no joint measurability of `Dw` is needed, only that of the majorant `G`.

## Main results

* `PDEResLib.exists_eLpNorm_le_parabolic_mul`: the parabolic embedding in multiplicative form.

## Implementation notes

The proof raises the Gagliardo–Nirenberg inequality on a slice
(`PDEResLib.exists_eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_weakFDeriv_rpow`,
`‖v‖_{2(n+2)/n} ≤ C ‖v‖₂^{2/(n+2)} ‖Dv‖₂^{n/(n+2)}` on `W₀^{1,2}(Ω)`) to the power
`Q = 2(n+2)/n`, which gives `∫_Ω |w(t)|^Q ≤ C^Q (ess sup ‖w‖₂)^{4/n} ∫_Ω G(t)²`, and integrates in
`t`. The upper Tonelli inequality `MeasureTheory.lintegral_prod_le` holds without measurability,
so `w` needs none; `G` must be a.e.-measurable for the equality
`∫_T ∫_Ω G² = ‖G‖²_{L²(T × Ω)}`.
-/

open MeasureTheory TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `‖f‖_{L^r}^r = ∫⁻ ‖f‖ₑ^r` for real `r > 0`. -/
private theorem eLpNorm_ofReal_rpow_eq_lintegral {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    (f : α → ℝ) {r : ℝ} (hr : 0 < r) :
    eLpNormWithoutMeasurability f (ENNReal.ofReal r) ρ ^ r = ∫⁻ x, ‖f x‖ₑ ^ r ∂ρ := by
  have h := eLpNorm_rpow_toReal_eq_lintegral (f := f) (ν := ρ)
    (ENNReal.ofReal_ne_zero_iff.2 hr) ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hr.le] at h

/-- **The parabolic Sobolev embedding, multiplicative form** (Ladyzhenskaya–Solonnikov–Ural'tseva,
Ch. II, (3.4)). There is `C = C(E, μ)` such that, for every measure space of times `(T, ν)`, every
open `Ω ⊆ E` and every `w : T × E → ℝ` whose slices `w(t)` lie in `W₀^{1,2}(Ω)` with
`|Dw(t)| ≤ G(t, ·)` a.e. on `Ω`, for `ν`-a.e. `t`,
`‖w‖_{L^{2(n+2)/n}(T × Ω)} ≤ C (ess sup_t ‖w(t)‖_{L²(Ω)})^{2/(n+2)} ‖G‖_{L²(T × Ω)}^{n/(n+2)}`,
`n = dim E`, the space-time norms taken with respect to `ν.prod (μ.restrict Ω)`. -/
theorem exists_eLpNorm_le_parabolic_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ {T : Type u} [MeasurableSpace T] (ν : Measure T) (Ω : Opens E)
      (w G : T × E → ℝ), AEMeasurable G (ν.prod (μ.restrict Ω)) →
      (∀ᵐ t ∂ν, MemWkpZero μ Ω 2 1 (fun x => w (t, x)) ∧
        ∀ᵐ x ∂μ.restrict Ω, ‖weakFDeriv μ Ω (fun x => w (t, x)) x‖ ≤ G (t, x)) →
      eLpNormWithoutMeasurability w (ENNReal.ofReal (2 * ((finrank ℝ E : ℝ) + 2) / finrank ℝ E))
          (ν.prod (μ.restrict Ω)) ≤
        C * essSup (fun t => eLpNormWithoutMeasurability (fun x => w (t, x)) 2 (μ.restrict Ω)) ν ^
            (2 / ((finrank ℝ E : ℝ) + 2)) *
          eLpNormWithoutMeasurability G 2 (ν.prod (μ.restrict Ω)) ^
            ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + 2)) := by
  obtain ⟨C, hGN⟩ := exists_eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_weakFDeriv_rpow μ hn
  refine ⟨C, fun {T} _ ν Ω w G hG hslice => ?_⟩
  set n := finrank ℝ E
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Q : ℝ := 2 * ((n : ℝ) + 2) / n
  have hQ : 0 < Q := by positivity
  set a : ℝ := 2 / ((n : ℝ) + 2)
  set b : ℝ := (n : ℝ) / ((n : ℝ) + 2)
  have haQ : a * Q = 4 / n := by simp only [a, Q]; field_simp; ring
  have hbQ : b * Q = 2 := by simp only [b, Q]; field_simp
  set μΩ := μ.restrict (Ω : Set E)
  set A := essSup (fun t => eLpNormWithoutMeasurability (fun x => w (t, x)) 2 μΩ) ν
  set B := eLpNormWithoutMeasurability G 2 (ν.prod μΩ)
  set K := (C : ℝ≥0∞) ^ Q * A ^ (4 / (n : ℝ))
  have hpow : ∀ X Y : ℝ≥0∞, ((C : ℝ≥0∞) * X ^ a * Y ^ b) ^ Q =
      (C : ℝ≥0∞) ^ Q * X ^ (4 / (n : ℝ)) * Y ^ 2 := fun X Y => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hQ.le, ENNReal.mul_rpow_of_nonneg _ _ hQ.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, haQ, hbQ, ENNReal.rpow_two]
  -- Gagliardo–Nirenberg on almost every slice, raised to the power `Q`
  have hslice' : ∀ᵐ t ∂ν,
      ∫⁻ x, ‖w (t, x)‖ₑ ^ Q ∂μΩ ≤ K * ∫⁻ x, ‖G (t, x)‖ₑ ^ 2 ∂μΩ := by
    filter_upwards [hslice, ae_le_essSup (f := fun t => eLpNormWithoutMeasurability (fun x => w (t, x)) 2 μΩ)
      (μ := ν)] with t ⟨hv, hvG⟩ hAt
    have hDm := (hv.1.memLp_weakFDeriv le_rfl).aestronglyMeasurable
    have hWm := hv.memLp.aestronglyMeasurable
    have hD : eLpNorm (weakFDeriv μ Ω fun x => w (t, x)) 2 μΩ ≤
        eLpNormWithoutMeasurability (fun x => G (t, x)) 2 μΩ := by
      rw [← eLpNormWithoutMeasurability_eq hDm]
      exact eLpNormWithoutMeasurability_mono_eNorm_ae (hvG.mono fun x hx => by
        simp only [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hx.trans (Real.le_norm_self _)))
    rw [eLpNormWithoutMeasurability_eq hWm] at hAt
    rw [← eLpNorm_ofReal_rpow_eq_lintegral _ hQ, eLpNormWithoutMeasurability_eq hWm, ← eLpNorm_two_sq]
    calc _ ≤ ((C : ℝ≥0∞) * eLpNorm (fun x => w (t, x)) 2 μΩ ^ a *
          eLpNormWithoutMeasurability (fun x => G (t, x)) 2 μΩ ^ b) ^ Q := by
          refine ENNReal.rpow_le_rpow ((hGN Ω _ hv).trans ?_) hQ.le
          gcongr
      _ ≤ _ := by
        rw [hpow]
        exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hAt (by positivity))) le_rfl
  -- Tonelli
  have key : eLpNormWithoutMeasurability w (ENNReal.ofReal Q) (ν.prod μΩ) ^ Q ≤ ((C : ℝ≥0∞) * A ^ a * B ^ b) ^ Q := by
    have hGm : AEMeasurable (fun z => ‖G z‖ₑ ^ 2) (ν.prod μΩ) := hG.enorm.pow_const _
    rw [eLpNorm_ofReal_rpow_eq_lintegral _ hQ, hpow, eLpNorm_two_sq]
    calc _ ≤ ∫⁻ t, ∫⁻ x, ‖w (t, x)‖ₑ ^ Q ∂μΩ ∂ν :=
        lintegral_prod_le (μ := ν) (ν := μΩ) (fun z : T × E => ‖w z‖ₑ ^ Q)
      _ ≤ ∫⁻ t, K * ∫⁻ x, ‖G (t, x)‖ₑ ^ 2 ∂μΩ ∂ν := lintegral_mono_ae hslice'
      _ = _ := by rw [lintegral_const_mul'' _ hGm.lintegral_prod_right', lintegral_prod _ hGm]
  exact (ENNReal.rpow_le_rpow_iff hQ).mp key

end PDEResLib
