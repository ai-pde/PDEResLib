import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fatou's lemma for bounds

`PDEResLib.lintegral_le_of_tendsto`: if `f n → g` almost everywhere and `∫⁻ f n ≤ C` eventually,
then `∫⁻ g ≤ C`.

If `0 ≤ f n → g` almost everywhere and `∫ f n ≤ B n` with `B n → b`, then `g` is integrable and
`∫ g ≤ b` (`PDEResLib.integrable_and_integral_le_of_tendsto`): the form of Fatou's lemma in which
bounds on approximations are passed to their limit.
-/

open MeasureTheory Filter Topology

namespace PDEResLib

/-- **Fatou's lemma for bounds**: if `f i → g` almost everywhere and `∫⁻ f i ≤ C` eventually, then
`∫⁻ g ≤ C`. -/
theorem lintegral_le_of_tendsto {α ι : Type*} [MeasurableSpace α] {ν : Measure α} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {f : ι → α → ENNReal} {g : α → ENNReal} {C : ENNReal}
    (hf : ∀ i, AEMeasurable (f i) ν) (hlim : ∀ᵐ x ∂ν, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hle : ∀ᶠ i in l, ∫⁻ x, f i x ∂ν ≤ C) : ∫⁻ x, g x ∂ν ≤ C :=
  calc ∫⁻ x, g x ∂ν = ∫⁻ x, liminf (fun i ↦ f i x) l ∂ν :=
        lintegral_congr_ae (hlim.mono fun _ hx ↦ hx.liminf_eq.symm)
    _ ≤ liminf (fun i ↦ ∫⁻ x, f i x ∂ν) l := lintegral_liminf_le' hf
    _ ≤ C := liminf_le_of_frequently_le' hle.frequently

/-- **Fatou's lemma for bounded integrals**: if `0 ≤ f n`, `f n → g`
almost everywhere and `∫ f n ≤ B n → b`, then `g` is integrable and `∫ g ≤ b`. -/
theorem integrable_and_integral_le_of_tendsto {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} {B : ℕ → ℝ} {b : ℝ} (hf : ∀ n, Integrable (f n) ν)
    (h0 : ∀ n, 0 ≤ᵐ[ν] f n) (hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hB : Tendsto B atTop (𝓝 b)) (hle : ∀ n, ∫ x, f n x ∂ν ≤ B n) :
    Integrable g ν ∧ ∫ x, g x ∂ν ≤ b := by
  have hg0 : 0 ≤ᵐ[ν] g := by
    filter_upwards [hlim, ae_all_iff.2 h0] with x hx h using ge_of_tendsto' hx h
  have hgm := aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hf n).aestronglyMeasurable) hlim
  have hb : 0 ≤ b := ge_of_tendsto' hB fun n ↦ (integral_nonneg_of_ae (h0 n)).trans (hle n)
  have h : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤ ENNReal.ofReal b := calc
    _ = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (f n x)) atTop ∂ν := lintegral_congr_ae
      (hlim.mono fun x hx ↦ (ENNReal.tendsto_ofReal hx).liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x) ∂ν) atTop :=
      lintegral_liminf_le' fun n ↦ (hf n).aemeasurable.ennreal_ofReal
    _ ≤ liminf (fun n ↦ ENNReal.ofReal (B n)) atTop := liminf_le_liminf (.of_forall fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (h0 n)]
      exact ENNReal.ofReal_le_ofReal (hle n))
    _ = _ := (ENNReal.tendsto_ofReal hB).liminf_eq
  refine ⟨⟨hgm, (hasFiniteIntegral_iff_ofReal hg0).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  simpa [integral_eq_lintegral_of_nonneg_ae hg0 hgm] using ENNReal.toReal_le_of_le_ofReal hb h

end PDEResLib
