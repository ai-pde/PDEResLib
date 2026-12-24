import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The trace inequality in a Lipschitz chart

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space and `1 ≤ p < ∞`. For a Lipschitz chart of `Ω` (graph of an `L`-Lipschitz `g` over
`ker ℓ`, transversal `v`) and a `C¹` function `u` on `E`, integrating along `v` from the graph
gives the **chart trace inequality**

  `∫_{∂Ω ∩ cylinder} ‖u‖ᵖ dσ ≤ C ∫_{Ω ∩ cylinder} (‖u‖ᵖ + ‖Du‖ᵖ) dμ`,

with `σ = boundaryMeasure Ω` and an explicit `C` depending only on the chart, the cylinder and
`p` (not on `u`, and not on compact support of `u`).

## Main results

* `PDEResLib.enorm_le_enorm_add_lintegral_Ioo`, `PDEResLib.ofReal_mul_enorm_rpow_le_lintegral_Ioo`:
  the one-dimensional inequality on `(0, h)`, for any `C¹` function (no compact support):
  `h ‖f 0‖ᵖ ≤ 2^{p-1} (∫_0^h ‖f‖ᵖ + hᵖ ∫_0^h ‖f'‖ᵖ)`.
* `LipschitzChart.lintegral_boundaryMeasure_le`: the chart inequality with the explicit constant
  `(1 + L ‖v‖)^{n-1} 2^{p-1} max 1 (η ‖v‖)ᵖ / (c η)`.
* `LipschitzChart.exists_lintegral_boundaryMeasure_le`: existence form, for every Haar `μ`.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T0b. The integration along `v` uses
  only that the segments `{Φ y + t v : 0 < t < η}` over the ball lie in `Ω`, Tonelli over graph
  regions (`PDEResLib.setLIntegral_graphRegion_eq`, `Domains/GraphCoordinates.lean`) and the
  chart comparison of
  `Domains/Boundary/Measure.lean`; no derivative of `g` is used, so Lipschitz charts suffice.
* The one-dimensional step uses `‖f 0‖ ≤ ‖f t‖ + ∫_0^h ‖f'‖` and Hölder's inequality, so it needs
  no smoothing of `‖·‖ᵖ` (in particular none for `p = 1`, and none for a non-smooth norm on `F`).
  It gives the additive form `‖u‖ᵖ_{Lᵖ} + ‖Du‖ᵖ_{Lᵖ}` (for `p = 2`, `h = 1` the constant `2` of the
  old cylinder inequality), which is the form used by the trace operator.
* All integrals are lower Lebesgue integrals of `ℝ≥0∞`-valued functions, so no integrability
  hypotheses appear.
-/

open MeasureTheory Measure Set Metric Module Filter Topology
open scoped NNReal ENNReal

namespace PDEResLib

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ### The one-dimensional inequality -/

section OneDim

variable {f f' : ℝ → F} {h : ℝ}

/-- `‖f 0‖ ≤ ‖f t‖ + ∫_0^h ‖f'‖` for `0 < t < h`, for `f` continuous on `[0, h]` with integrable
derivative `f'` on `(0, h)`. -/
theorem enorm_le_enorm_add_lintegral_Ioo (hf : ContinuousOn f (Icc 0 h))
    (hf' : ∀ s ∈ Ioo 0 h, HasDerivAt f (f' s) s) (hint : IntegrableOn f' (Icc 0 h)) {t : ℝ}
    (ht : t ∈ Ioo 0 h) : ‖f 0‖ₑ ≤ ‖f t‖ₑ + ∫⁻ s in Ioo 0 h, ‖f' s‖ₑ := by
  have hsub : Icc 0 t ⊆ Icc 0 h := Icc_subset_Icc_right ht.2.le
  have hftc : ∫ s in (0 : ℝ)..t, f' s = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le (hf.mono hsub)
      (fun s hs => hf' s ⟨hs.1, hs.2.trans ht.2⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).2 (hint.mono_set hsub))
  have h0 : f 0 = f t - ∫ s in (0 : ℝ)..t, f' s := by rw [hftc, sub_sub_cancel]
  rw [h0]
  refine (enorm_sub_le).trans (add_le_add le_rfl ?_)
  rw [intervalIntegral.integral_of_le ht.1.le]
  exact (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono_set fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩)

/-- **One-dimensional trace inequality** on `(0, h)`, `1 ≤ p`: for `f` continuous on `[0, h]`
with integrable derivative `f'` on `(0, h)`,
`h ‖f 0‖ᵖ ≤ 2^{p-1} (∫_0^h ‖f‖ᵖ + hᵖ ∫_0^h ‖f'‖ᵖ)`. No compact support is assumed. -/
theorem ofReal_mul_enorm_rpow_le_lintegral_Ioo {p : ℝ} (hp : 1 ≤ p)
    (hf : ContinuousOn f (Icc 0 h)) (hf' : ∀ s ∈ Ioo 0 h, HasDerivAt f (f' s) s)
    (hint : IntegrableOn f' (Icc 0 h)) :
    ENNReal.ofReal h * ‖f 0‖ₑ ^ p ≤ 2 ^ (p - 1) * ((∫⁻ t in Ioo 0 h, ‖f t‖ₑ ^ p) +
      ENNReal.ofReal h ^ p * ∫⁻ t in Ioo 0 h, ‖f' t‖ₑ ^ p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  set I := ∫⁻ s in Ioo 0 h, ‖f' s‖ₑ
  set J := ∫⁻ s in Ioo 0 h, ‖f' s‖ₑ ^ p
  set H := ENNReal.ofReal h
  -- Hölder: `(∫ ‖f'‖)ᵖ ≤ h^{p-1} ∫ ‖f'‖ᵖ`
  have hHolder : I ^ p ≤ H ^ (p - 1) * J := by
    have hm : AEStronglyMeasurable f' (volume.restrict (Ioo 0 h)) :=
      (hint.mono_set Ioo_subset_Icc_self).aestronglyMeasurable
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal p)
      (by simpa using hp) hm
    rw [eLpNorm_one_eq_lintegral_eNorm hm, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by simpa using zero_lt_one.trans_le hp) ENNReal.ofReal_ne_top hm,
      ENNReal.toReal_ofReal hp0, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_one, div_one] at h1
    calc I ^ p ≤ (J ^ (1 / p) * H ^ (1 - 1 / p)) ^ p := ENNReal.rpow_le_rpow h1 hp0
      _ = J ^ (1 / p * p) * H ^ ((1 - 1 / p) * p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      _ = H ^ (p - 1) * J := by
        have hp' : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
        rw [show 1 / p * p = 1 by field_simp, show (1 - 1 / p) * p = p - 1 by field_simp,
          ENNReal.rpow_one, mul_comm]
  have hpt : ∀ t ∈ Ioo 0 h, ‖f 0‖ₑ ^ p ≤ 2 ^ (p - 1) * (‖f t‖ₑ ^ p + H ^ (p - 1) * J) := by
    intro t ht
    calc ‖f 0‖ₑ ^ p ≤ (‖f t‖ₑ + I) ^ p :=
          ENNReal.rpow_le_rpow (enorm_le_enorm_add_lintegral_Ioo hf hf' hint ht) hp0
      _ ≤ 2 ^ (p - 1) * (‖f t‖ₑ ^ p + I ^ p) := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
      _ ≤ _ := by gcongr
  have hH : H * H ^ (p - 1) = H ^ p := by
    have h1 := ENNReal.rpow_add_of_nonneg (x := H) 1 (p - 1) zero_le_one (by linarith)
    rw [ENNReal.rpow_one, add_sub_cancel] at h1
    exact h1.symm
  calc H * ‖f 0‖ₑ ^ p = ∫⁻ _ in Ioo 0 h, ‖f 0‖ₑ ^ p := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    _ ≤ ∫⁻ t in Ioo 0 h, 2 ^ (p - 1) * (‖f t‖ₑ ^ p + H ^ (p - 1) * J) :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = 2 ^ (p - 1) * ((∫⁻ t in Ioo 0 h, ‖f t‖ₑ ^ p) + H * (H ^ (p - 1) * J)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          ENNReal.ofNat_ne_top), lintegral_add_right _ measurable_const, setLIntegral_const,
          Real.volume_Ioo, sub_zero, mul_comm (H ^ (p - 1) * J)]
    _ = _ := by rw [← mul_assoc, hH]

end OneDim

/-! ### The trace inequality on segments and in a chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Trace inequality on a segment**: for `u` of class `C¹`, a point `x₀`, a direction `w` and
`η ≥ 0`, `η ‖u x₀‖ᵖ ≤ 2^{p-1} max 1 (η ‖w‖)ᵖ ∫_0^η (‖u‖ᵖ + ‖Du‖ᵖ)(x₀ + t w) dt`. -/
theorem ofReal_mul_enorm_rpow_le_lintegral_segment {p : ℝ} (hp : 1 ≤ p) {η : ℝ} {u : E → F}
    (hu : ContDiff ℝ 1 u) (x₀ w : E) :
    ENNReal.ofReal η * ‖u x₀‖ₑ ^ p ≤ 2 ^ (p - 1) * max 1 ((ENNReal.ofReal η * ‖w‖ₑ) ^ p) *
      ∫⁻ t in Ioo 0 η, (‖u (x₀ + t • w)‖ₑ ^ p + ‖fderiv ℝ u (x₀ + t • w)‖ₑ ^ p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hline : Continuous fun t : ℝ => x₀ + t • w :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (x₀ + t • w))
      (fderiv ℝ u (x₀ + t • w) w) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => x₀ + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x₀
    exact (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1
  have hcont : Continuous fun t : ℝ => u (x₀ + t • w) := hu.continuous.comp hline
  have hDcont : Continuous fun t : ℝ => fderiv ℝ u (x₀ + t • w) :=
    (hu.continuous_fderiv one_ne_zero).comp hline
  have h1 := ofReal_mul_enorm_rpow_le_lintegral_Ioo (h := η) hp hcont.continuousOn
    (fun s _ => hderiv s) (hDcont.clm_apply continuous_const).integrableOn_Icc
  simp only [zero_smul, add_zero] at h1
  set M := max 1 ((ENNReal.ofReal η * ‖w‖ₑ) ^ p)
  set a := ∫⁻ t in Ioo 0 η, ‖u (x₀ + t • w)‖ₑ ^ p
  set b := ∫⁻ t in Ioo 0 η, ‖fderiv ℝ u (x₀ + t • w)‖ₑ ^ p
  have hb : ENNReal.ofReal η ^ p * ∫⁻ t in Ioo 0 η, ‖fderiv ℝ u (x₀ + t • w) w‖ₑ ^ p ≤
      (ENNReal.ofReal η * ‖w‖ₑ) ^ p * b := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, mul_assoc,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 enorm_ne_top)]
    refine mul_le_mul_right (lintegral_mono fun t => ?_) _
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0, mul_comm]
    exact ENNReal.rpow_le_rpow (ContinuousLinearMap.le_opENorm _ _) hp0
  calc ENNReal.ofReal η * ‖u x₀‖ₑ ^ p
      ≤ 2 ^ (p - 1) * (a + ENNReal.ofReal η ^ p *
          ∫⁻ t in Ioo 0 η, ‖fderiv ℝ u (x₀ + t • w) w‖ₑ ^ p) := h1
    _ ≤ 2 ^ (p - 1) * (M * a + M * b) := by
        refine mul_le_mul_right (add_le_add (le_mul_of_one_le_left' (le_max_left _ _))
          (hb.trans (mul_le_mul_left (le_max_right _ _) _))) _
    _ = 2 ^ (p - 1) * M * (a + b) := by ring
    _ = _ := by rw [lintegral_add_left (hcont.enorm.measurable.pow_const p)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- **Chart trace inequality**, explicit form: let `c` be a Lipschitz chart of `Ω` (constant `L`,
transversal `v`), `0 < η`, and let the graph coordinates push `μ` forward to
`c₀ • ν.prod volume` with `ν = μHE[n-1]` on `ker ℓ`. For `u` of class `C¹` and `1 ≤ p`,

  `c₀ η ∫_{cylinder} ‖u‖ᵖ dσ ≤ (1 + L ‖v‖)^{n-1} 2^{p-1} max 1 (η ‖v‖)ᵖ
    ∫_{Ω ∩ cylinder} (‖u‖ᵖ + ‖Du‖ᵖ) dμ`,

`σ = boundaryMeasure Ω`, for the subcylinder of radius `ρ ≤ r` and height `η ≤ h`. -/
theorem LipschitzChart.lintegral_boundaryMeasure_le (c : LipschitzChart Ω) {μ : Measure E}
    {p : ℝ} (hp : 1 ≤ p) {ρ η : ℝ} (hρ : ρ ≤ c.r) (hη0 : 0 < η) (hη : η ≤ c.h) {c₀ : ℝ≥0}
    (hμ : μ.map (kerProdEquivAlong c.ℓ c.hv) =
      c₀ • (μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))).prod volume)
    {u : E → F} (hu : ContDiff ℝ 1 u) :
    c₀ * ENNReal.ofReal η * ∫⁻ x in c.cylinder ρ η, ‖u x‖ₑ ^ p ∂boundaryMeasure Ω ≤
      ((1 + c.L * ‖c.v‖₊ : ℝ≥0) : ℝ≥0∞) ^ (finrank ℝ E - 1) * 2 ^ (p - 1) *
        max 1 ((ENNReal.ofReal η * ‖c.v‖ₑ) ^ p) *
          ∫⁻ x in Ω ∩ c.cylinder ρ η, (‖u x‖ₑ ^ p + ‖fderiv ℝ u x‖ₑ ^ p) ∂μ := by
  haveI := isAddHaarMeasure_euclideanHausdorffMeasure_ker c.hv
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  set ν := (μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ)))
  set π := kerProjAlong c.ℓ c.hv
  set B := ball (π c.center) ρ
  set Φ := graphAlong c.ℓ c.v c.g
  set K := ((1 + c.L * ‖c.v‖₊ : ℝ≥0) : ℝ≥0∞) ^ (finrank ℝ E - 1)
  set M := 2 ^ (p - 1) * max 1 ((ENNReal.ofReal η * ‖c.v‖ₑ) ^ p)
  set G : E → ℝ≥0∞ := fun x => ‖u x‖ₑ ^ p + ‖fderiv ℝ u x‖ₑ ^ p
  have hup : Measurable fun x => ‖u x‖ₑ ^ p := hu.continuous.enorm.measurable.pow_const p
  have hG : Measurable G :=
    hup.add ((hu.continuous_fderiv one_ne_zero).enorm.measurable.pow_const p)
  have hMt : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    ENNReal.ofNat_ne_top) (max_lt ENNReal.one_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top))).ne
  -- the boundary integral is bounded by an integral over the ball of `ker ℓ`
  have hA : ∫⁻ x in c.cylinder ρ η, ‖u x‖ₑ ^ p ∂boundaryMeasure Ω ≤
      K * ∫⁻ y in B, ‖u (Φ y)‖ₑ ^ p ∂ν := by
    calc _ ≤ ∫⁻ x, ‖u x‖ₑ ^ p ∂(K • (ν.restrict B).map Φ) :=
          lintegral_mono' (c.boundaryMeasure_restrict_cylinder_le hρ hη0 hη) le_rfl
      _ = _ := by
          rw [lintegral_smul_measure, lintegral_map hup
            (continuous_graphAlong c.continuous_g).measurable, smul_eq_mul]
  -- the one-dimensional inequality along `v` from each graph point
  have hB : ∀ y, ENNReal.ofReal η * ‖u (Φ y)‖ₑ ^ p ≤
      M * ∫⁻ t in Ioo 0 η, G ((y : E) + (c.g y + t) • c.v) := fun y => by
    have h := ofReal_mul_enorm_rpow_le_lintegral_segment (F := F) hp (η := η) hu (Φ y) c.v
    have heq : ∀ t : ℝ, Φ y + t • c.v = (y : E) + (c.g y + t) • c.v := fun t => by
      rw [show Φ y = (y : E) + c.g y • c.v from rfl, add_smul, add_assoc]
    simp_rw [heq] at h
    exact h
  -- the region swept by the segments lies in `Ω ∩ cylinder`
  have hR : {x | π x ∈ B ∧ c.ℓ x - c.g (π x) ∈ Ioo 0 η} ⊆ Ω ∩ c.cylinder ρ η := by
    rintro x ⟨hxB, hx0, hxη⟩
    have hxc : x ∈ c.cylinder ρ η := by
      refine ⟨?_, ?_⟩
      · rw [map_sub, ← mem_ball_iff_norm]
        exact hxB
      · rw [abs_lt]
        constructor <;> linarith
    exact ⟨c.supergraph_subset_of_le hρ hη ⟨hxc, by linarith⟩, hxc⟩
  have hF := setLIntegral_graphRegion_eq c.hv c.continuous_g.measurable hμ
    (measurableSet_ball (x := π c.center) (ε := ρ)) (measurableSet_Ioo (a := (0 : ℝ)) (b := η)) hG
  calc c₀ * ENNReal.ofReal η * ∫⁻ x in c.cylinder ρ η, ‖u x‖ₑ ^ p ∂boundaryMeasure Ω
      ≤ c₀ * ENNReal.ofReal η * (K * ∫⁻ y in B, ‖u (Φ y)‖ₑ ^ p ∂ν) := mul_le_mul_right hA _
    _ = K * (c₀ * ∫⁻ y in B, ENNReal.ofReal η * ‖u (Φ y)‖ₑ ^ p ∂ν) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ K * (c₀ * ∫⁻ y in B, (M * ∫⁻ t in Ioo 0 η, G ((y : E) + (c.g y + t) • c.v)) ∂ν) :=
        mul_le_mul_right (mul_le_mul_right (lintegral_mono hB) _) _
    _ = K * M * (c₀ * ∫⁻ y in B, (∫⁻ t in Ioo 0 η, G ((y : E) + (c.g y + t) • c.v)) ∂ν) := by
        rw [lintegral_const_mul' _ _ hMt]
        ring
    _ = K * M * ∫⁻ x in {x | π x ∈ B ∧ c.ℓ x - c.g (π x) ∈ Ioo 0 η}, G x ∂μ := by rw [hF]
    _ ≤ K * M * ∫⁻ x in Ω ∩ c.cylinder ρ η, G x ∂μ := mul_le_mul_right (lintegral_mono_set hR) _
    _ = _ := by simp only [K, M, G, mul_assoc]

/-- **Chart trace inequality**: for a Lipschitz chart of `Ω`, a subcylinder of radius `ρ ≤ r` and
height `0 < η ≤ h`, an additive Haar measure `μ` and `1 ≤ p`, there is a constant `C` such that
`∫_{cylinder} ‖u‖ᵖ dσ ≤ C ∫_{Ω ∩ cylinder} (‖u‖ᵖ + ‖Du‖ᵖ) dμ` for every `C¹` function `u`. -/
theorem LipschitzChart.exists_lintegral_boundaryMeasure_le (c : LipschitzChart Ω)
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 ≤ p) {ρ η : ℝ} (hρ : ρ ≤ c.r)
    (hη0 : 0 < η) (hη : η ≤ c.h) :
    ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ 1 u →
      ∫⁻ x in c.cylinder ρ η, ‖u x‖ₑ ^ p ∂boundaryMeasure Ω ≤
        C * ∫⁻ x in Ω ∩ c.cylinder ρ η, (‖u x‖ₑ ^ p + ‖fderiv ℝ u x‖ₑ ^ p) ∂μ := by
  haveI := isAddHaarMeasure_euclideanHausdorffMeasure_ker c.hv
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  obtain ⟨c₀, hc₀, hμ⟩ := exists_map_kerProdEquivAlong_eq_smul c.hv μ
    (μHE[finrank ℝ E - 1] : Measure (LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ)))
  set D : ℝ≥0∞ := c₀ * ENNReal.ofReal η
  set B : ℝ≥0∞ := ((1 + c.L * ‖c.v‖₊ : ℝ≥0) : ℝ≥0∞) ^ (finrank ℝ E - 1) * 2 ^ (p - 1) *
    max 1 ((ENNReal.ofReal η * ‖c.v‖ₑ) ^ p)
  have hD0 : D ≠ 0 :=
    mul_ne_zero (ENNReal.coe_ne_zero.2 hc₀.ne') (ENNReal.ofReal_pos.2 hη0).ne'
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.coe_ne_top) (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      ENNReal.ofNat_ne_top)) (max_lt ENNReal.one_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top))).ne
  refine ⟨(D⁻¹ * B).toNNReal, fun u hu => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hD0) hBt), mul_assoc]
  calc ∫⁻ x in c.cylinder ρ η, ‖u x‖ₑ ^ p ∂boundaryMeasure Ω
      = D⁻¹ * (D * ∫⁻ x in c.cylinder ρ η, ‖u x‖ₑ ^ p ∂boundaryMeasure Ω) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDt, one_mul]
    _ ≤ _ := mul_le_mul_right (c.lintegral_boundaryMeasure_le hp hρ hη0 hη hμ hu) _

end Chart

end PDEResLib
