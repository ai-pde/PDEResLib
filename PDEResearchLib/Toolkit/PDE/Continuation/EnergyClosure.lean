import PDEResearchLib.Toolkit.PDE.Continuation.Bootstrap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Closing a nonlinear energy estimate under smallness

The last step of the energy method. Along a solution, an energy functional `𝓔` (typically a
modified energy, equivalent to the norm) satisfies the integrated inequality

  `𝓔(t) + ∫ₛᵗ 𝒟 ≤ 𝓔(s) + ∫ₛᵗ 𝒩`,

where `𝒟 ≥ 0` is the dissipation and `𝒩` the nonlinear contribution. If `𝒩 ≤ θ 𝒟` with `θ < 1`
the nonlinear term is absorbed (`add_mul_integral_le_of_le_add_integral`); in the paper form
`𝒩 ≤ ω(𝓔) 𝒟` with `ω` monotone (for instance `ω r = C √r`) this holds as long as the energy stays
below a level `η` with `ω η ≤ θ` (`add_mul_integral_le_of_nonlinear_le`).

`HasAprioriEstimate.of_energy_inequality` turns such an inequality, valid on every segment from
time `0`, into the a priori estimate of `Bootstrap.lean` under the bootstrap assumption
`e ≤ δ`: with a modified energy `M` satisfying `c₁ e ≤ M ≤ c₂ e` on trajectory values and
`c₁ E ≤ M₀ ≤ c₂ E` on states, and `ω (c₂ δ) ≤ θ < 1`, the constants are `C₁ = c₂ / c₁` and
`C₂ = c₂ / (1 − θ)`.

The integrated inequality is what the hypocoercive entropy inequality for weak solutions
(`GelfandTriple.MemW.entropy_sub_add_integral_le`, `Toolkit/PDE/Hypocoercivity`) produces, with the
nonlinearity as the source.

## Main results

* `PDEResLib.add_mul_integral_le_of_le_add_integral`
* `PDEResLib.add_mul_integral_le_of_nonlinear_le`
* `PDEResLib.HasAprioriEstimate.of_energy_inequality`

## References

* R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, J. Funct. Anal. 262 (2012),
  Propositions 6.5 and 6.7 (`d/dt 𝓔 + 𝒟 ≲ 𝓔^{1/2} 𝒟` while `𝓔 ≤ 1`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PDEResLib

/-- **Absorption of the nonlinear term.** If `𝓔 + ∫ₛᵗ 𝒟 ≤ 𝓔₀ + ∫ₛᵗ 𝒩` and `𝒩 ≤ θ 𝒟` almost
everywhere on `(s, t)`, then `𝓔 + (1 − θ) ∫ₛᵗ 𝒟 ≤ 𝓔₀`. -/
theorem add_mul_integral_le_of_le_add_integral {𝓔 𝓔₀ θ s t : ℝ} {𝒟 𝒩 : ℝ → ℝ} (hst : s ≤ t)
    (hD : IntervalIntegrable 𝒟 volume s t) (hN : IntervalIntegrable 𝒩 volume s t)
    (hNθ : ∀ᵐ τ ∂volume.restrict (Ioo s t), 𝒩 τ ≤ θ * 𝒟 τ)
    (h : 𝓔 + ∫ τ in s..t, 𝒟 τ ≤ 𝓔₀ + ∫ τ in s..t, 𝒩 τ) :
    𝓔 + (1 - θ) * ∫ τ in s..t, 𝒟 τ ≤ 𝓔₀ := by
  have hle : ∫ τ in s..t, 𝒩 τ ≤ ∫ τ in s..t, θ * 𝒟 τ := by
    refine intervalIntegral.integral_mono_ae_restrict hst hN (hD.const_mul θ) ?_
    rwa [← restrict_Ioo_eq_restrict_Icc]
  rw [intervalIntegral.integral_const_mul] at hle
  linarith

/-- **Nonlinear absorption under smallness.** If `𝓔 + ∫ₛᵗ 𝒟 ≤ 𝓔₀ + ∫ₛᵗ 𝒩`, and almost everywhere
on `(s, t)` the dissipation is nonnegative, `𝒩 ≤ ω (M) 𝒟` for a monotone `ω`, and the energy `M`
stays below `η` with `ω η ≤ θ`, then `𝓔 + (1 − θ) ∫ₛᵗ 𝒟 ≤ 𝓔₀`. -/
theorem add_mul_integral_le_of_nonlinear_le {𝓔 𝓔₀ θ η s t : ℝ} {𝒟 𝒩 M ω : ℝ → ℝ}
    (hst : s ≤ t) (hD : IntervalIntegrable 𝒟 volume s t) (hN : IntervalIntegrable 𝒩 volume s t)
    (hω : Monotone ω) (hωη : ω η ≤ θ)
    (hDnn : ∀ᵐ τ ∂volume.restrict (Ioo s t), 0 ≤ 𝒟 τ)
    (hNω : ∀ᵐ τ ∂volume.restrict (Ioo s t), 𝒩 τ ≤ ω (M τ) * 𝒟 τ)
    (hM : ∀ᵐ τ ∂volume.restrict (Ioo s t), M τ ≤ η)
    (h : 𝓔 + ∫ τ in s..t, 𝒟 τ ≤ 𝓔₀ + ∫ τ in s..t, 𝒩 τ) :
    𝓔 + (1 - θ) * ∫ τ in s..t, 𝒟 τ ≤ 𝓔₀ := by
  refine add_mul_integral_le_of_le_add_integral hst hD hN ?_ h
  filter_upwards [hDnn, hNω, hM] with τ hD₀ hN₀ hM₀
  exact hN₀.trans (mul_le_mul_of_nonneg_right ((hω hM₀).trans hωη) hD₀)

variable {X Y : Type*} {P : ℝ → ℝ → X → (ℝ → Y) → X → Prop} {I : Set X}

/-- **The a priori estimate from an energy inequality.** Let `M : Y → ℝ`, `M₀ : X → ℝ` be modified
energies equivalent to the energies `e'` and `E' ≥ 0` (`c₁ e' ≤ M ≤ c₂ e'`, `c₁ E' ≤ M₀ ≤ c₂ E'`,
`0 < c₁`, `0 ≤ c₂`), let `d ≥ 0` be the dissipation and `n ≤ ω (M) d` the nonlinear term, with `ω`
monotone and `ω (c₂ δ) ≤ θ < 1`. If every segment from time `0` of an admissible state satisfies
the integrated inequality `M (u t) + ∫₀ᵗ d ≤ M₀ x + ∫₀ᵗ n` for almost every `t` and at the final
time (with final state `y` in place of `u t`), then the a priori estimate holds in the regime
`e' ≤ δ` with `C₁ = c₂ / c₁`, `C₂ = c₂ / (1 − θ)`, no decay profile, and no smallness of the
data. -/
theorem HasAprioriEstimate.of_energy_inequality {E' M₀ : X → ℝ} {e' d n M : Y → ℝ}
    {ω : ℝ → ℝ} {c₁ c₂ θ δ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hθ : θ < 1) (hδ : 0 ≤ δ)
    (hE' : ∀ x, 0 ≤ E' x) (hd : ∀ v, 0 ≤ d v)
    (hM : ∀ v, c₁ * e' v ≤ M v ∧ M v ≤ c₂ * e' v)
    (hM₀ : ∀ x, c₁ * E' x ≤ M₀ x ∧ M₀ x ≤ c₂ * E' x)
    (hω : Monotone ω) (hωδ : ω (c₂ * δ) ≤ θ) (hn : ∀ v, n v ≤ ω (M v) * d v)
    (hineq : ∀ ⦃b : ℝ⦄ ⦃x : X⦄ ⦃u : ℝ → Y⦄ ⦃y : X⦄, 0 < b → x ∈ I → P 0 b x u y →
      IntegrableOn (fun t => d (u t)) (Ioo 0 b) ∧ IntegrableOn (fun t => n (u t)) (Ioo 0 b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 b),
        M (u t) + ∫ τ in (0 : ℝ)..t, d (u τ) ≤ M₀ x + ∫ τ in (0 : ℝ)..t, n (u τ)) ∧
      M₀ y + ∫ τ in (0 : ℝ)..b, d (u τ) ≤ M₀ x + ∫ τ in (0 : ℝ)..b, n (u τ)) :
    HasAprioriEstimate (fun x => ENNReal.ofReal (E' x)) (fun v => ENNReal.ofReal (e' v))
      (fun v => ENNReal.ofReal (d v)) P I ⊤ (ENNReal.ofReal δ) ⊤ (c₂ / c₁).toNNReal
      (c₂ / (1 - θ)).toNNReal fun _ => 1 := by
  intro b x u y hb hx _ hP hB
  obtain ⟨hdi, hni, hae, hend⟩ := hineq hb hx hP
  have hθ' : 0 < 1 - θ := sub_pos.2 hθ
  have hII {t : ℝ} (ht : t ∈ Icc 0 b) (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo 0 b)) :
      IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2 (hf.mono_set (Ioo_subset_Ioo_right ht.2))
  -- the nonlinear term is absorbed on `(0, b)`
  have hsmall : ∀ᵐ τ ∂volume.restrict (Ioo 0 b), n (u τ) ≤ θ * d (u τ) := by
    filter_upwards [hB.1] with τ hτ
    have he'δ : e' (u τ) ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ).1 hτ
    have hMδ : M (u τ) ≤ c₂ * δ := (hM _).2.trans (mul_le_mul_of_nonneg_left he'δ hc₂)
    exact (hn _).trans (mul_le_mul_of_nonneg_right ((hω hMδ).trans hωδ) (hd _))
  have hclose {t : ℝ} (ht : t ∈ Icc 0 b) {m : ℝ}
      (h : m + ∫ τ in (0 : ℝ)..t, d (u τ) ≤ M₀ x + ∫ τ in (0 : ℝ)..t, n (u τ)) :
      m + (1 - θ) * ∫ τ in (0 : ℝ)..t, d (u τ) ≤ M₀ x :=
    add_mul_integral_le_of_le_add_integral ht.1 (hII ht _ hdi) (hII ht _ hni)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hsmall) h
  have hpos {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ∫ τ in (0 : ℝ)..t, d (u τ) :=
    intervalIntegral.integral_nonneg ht fun τ _ => hd _
  have hC₁ : (((c₂ / c₁).toNNReal : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (E' x) =
      ENNReal.ofReal (c₂ / c₁ * E' x) :=
    (ENNReal.ofReal_mul (div_nonneg hc₂ hc₁.le)).symm
  -- from `c₁ m' ≤ c₂ E' x` to the energy bound
  have hbound {m' : ℝ} (h : c₁ * m' ≤ c₂ * E' x) :
      ENNReal.ofReal m' ≤ ((c₂ / c₁).toNNReal : ℝ≥0∞) * ENNReal.ofReal (E' x) := by
    rw [hC₁]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [one_mul]
    have htI' : t ∈ Icc 0 b := Ioo_subset_Icc_self htI
    have h := hclose htI' ht
    have := mul_nonneg hθ'.le (hpos htI'.1)
    exact hbound (by linarith [(hM (u t)).1, (hM₀ x).2])
  · have h := hclose ⟨hb.le, le_rfl⟩ hend
    have := mul_nonneg hθ'.le (hpos hb.le)
    exact hbound (by linarith [(hM₀ y).1, (hM₀ x).2])
  · have h := hclose ⟨hb.le, le_rfl⟩ hend
    have hy : 0 ≤ M₀ y := (mul_nonneg hc₁.le (hE' y)).trans (hM₀ y).1
    have hlin : ENNReal.ofReal (∫ t in Ioo 0 b, d (u t)) =
        ∫⁻ t in Ioo 0 b, ENNReal.ofReal (d (u t)) :=
      ofReal_integral_eq_lintegral_ofReal hdi (ae_of_all _ fun t => hd _)
    have hint : ∫ t in Ioo 0 b, d (u t) = ∫ τ in (0 : ℝ)..b, d (u τ) := by
      rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
    rw [← hlin, hint]
    change _ ≤ ENNReal.ofReal (c₂ / (1 - θ)) * ENNReal.ofReal (E' x)
    rw [← ENNReal.ofReal_mul (div_nonneg hc₂ hθ'.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ']
    linarith [(hM₀ x).2]

end PDEResLib
