import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.RellichLq
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Conjugate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.PotentialEstimate
import PDEResLib.Toolkit.HarmonicAnalysis.Potential.RieszPotentialLp

/-!
# The Sobolev inequality `W^{1,p}(Ω) ⊆ L^{p*}(Ω)` on convex sets

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `μ`,
`1 < p < n`, `p* = np/(n - p)` and `F` a real Banach space. On a bounded convex open set `Ω`, every
`f ∈ W^{1,p}(Ω; F)` satisfies `‖f‖_{L^{p*}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})`, with `C` depending
on `Ω` only through bounds on its diameter and from below on its measure. No extension operator
is used.

## Main results

* `PDEResLib.exists_rpow_mul_measure_le_lintegral_rpow_mul`: **weak-type `(p, p*)` estimate for
  the Riesz potential of order `1`**, `t^{p*} |{I G ≥ t}| ≤ C ‖G‖_{Lᵖ}^{p*}`.
* `PDEResLib.exists_rpow_mul_measure_lt_enorm_le_of_convex`: **weak-type Sobolev–Poincaré
  inequality** on convex sets, `λ^{p*} |{x ∈ Ω : |Ω|^{-1/p} ‖f‖_{Lᵖ(Ω)} + λ < ‖f x‖}| ≤
  C ‖Df‖_{Lᵖ(Ω)}^{p*}`, for `f ∈ W^{1,p}(Ω; F)`, `F` any Banach space.
* `PDEResLib.eLpNorm_sobolevConjugate_le_of_contDiffOn_of_convex`: the Sobolev inequality for `C¹`
  functions with an explicit constant.
* `PDEResLib.exists_eLpNorm_sobolevConjugate_le_of_convex`: **the Sobolev inequality**, uniformly
  over convex sets of diameter `≤ D` and measure `≥ m`;
  `PDEResLib.exists_eLpNorm_sobolevConjugate_le_of_convex_of_isBounded` (one set),
  `PDEResLib.MemWkp.memLp_sobolevConjugate_of_convex` (membership) and
  `PDEResLib.exists_eLpNorm_sobolevConjugate_le_ball` (balls of a fixed radius, uniformly in the
  centre: the local Sobolev inequality on all translates of a cube or a ball).

## Implementation notes

* **Potential bound.** On a convex set, `‖ψ x‖` is at most the mean of `‖ψ‖` plus a multiple of the
  Riesz potential of order `1` of `1_Ω ‖Dψ‖` (`PDEResLib.enorm_le_of_contDiffOn_of_convex`), for
  smooth `ψ` with values in a Banach space. The Hardy–Littlewood–Sobolev inequality
  (`PDEResLib.eLpNorm_rieszPotential_le`) bounds the potential `Lᵖ → L^{p*}`, which gives the strong
  inequality with a constant depending on `Ω` only through its diameter and measure.
* **Sobolev functions.** The strong inequality passes to `W^{1,p}(Ω)` by density up to the
  boundary (`PDEResLib.MemWkp.eLpNorm_le_of_forall_contDiff_of_convex`). The weak-type one uses the
  potential estimate for Sobolev functions (`PDEResLib.MemWkp.ae_enorm_sub_setAverage_le`).
* The weak-type estimate for the potential is Chebyshev's inequality for the strong one.
* `p = 1` is not covered: the potential is only of weak type there. Under the cone condition the
  case `p = 1` is in `Sobolev/Embeddings/Cone/CriticalOne.lean`, by truncation.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 7.8.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, 1970, Chapter V.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Auxiliary `Lᵖ` facts -/

section Aux

variable {α : Type*} [MeasurableSpace α]

/-- The mean `|Ω|⁻¹ ∫_Ω ‖ψ‖` is at most `|Ω|^{-1/p} ‖ψ‖_{Lᵖ(Ω)}`. -/
private theorem inv_mul_lintegral_le {F : Type*} [NormedAddCommGroup F] {ν : Measure α}
    {Ω : Set α} (hΩ0 : ν Ω ≠ 0) (hΩt : ν Ω ≠ ∞) {ψ : α → F}
    (hψ : AEStronglyMeasurable ψ (ν.restrict Ω)) {p : ℝ} (hp : 1 ≤ p) :
    (ν Ω)⁻¹ * ∫⁻ y in Ω, ‖ψ y‖ₑ ∂ν ≤
      (ν Ω ^ (1 / p))⁻¹ * eLpNorm ψ (ENNReal.ofReal p) (ν.restrict Ω) := by
  have hp0 : 0 < p := by linarith
  have hA : ∫⁻ y in Ω, ‖ψ y‖ₑ ∂ν ≤
      eLpNorm ψ (ENNReal.ofReal p) (ν.restrict Ω) * ν Ω ^ (1 - 1 / p) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal p)
      (by simpa using hp) hψ
    rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop), Measure.restrict_apply_univ,
      ENNReal.toReal_ofReal hp0.le] at this
    simpa using this
  calc (ν Ω)⁻¹ * ∫⁻ y in Ω, ‖ψ y‖ₑ ∂ν
      ≤ (ν Ω)⁻¹ * (eLpNorm ψ (ENNReal.ofReal p) (ν.restrict Ω) * ν Ω ^ (1 - 1 / p)) := by gcongr
    _ = (ν Ω ^ (-1 : ℝ) * ν Ω ^ (1 - 1 / p)) * eLpNorm ψ (ENNReal.ofReal p) (ν.restrict Ω) := by
        rw [ENNReal.rpow_neg_one]; ring
    _ = _ := by
        rw [← ENNReal.rpow_add _ _ hΩ0 hΩt, ← ENNReal.rpow_neg]
        congr 2; ring

end Aux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The weak-type estimate for the Riesz potential -/

section WeakType

variable [Nontrivial E]

omit [Nontrivial E] in
/-- The potential `∫ ‖w‖^{1-n} G(x - w) dw`, `n = dim E`, is `PDEResLib.rieszPotential μ 1 G`. -/
theorem lintegral_enorm_rpow_mul_sub_eq_rieszPotential (G : E → ℝ≥0∞) (x : E) :
    ∫⁻ w, ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)) * G (x - w) ∂μ = rieszPotential μ 1 G x := by
  rw [rieszPotential, ← lintegral_sub_left_eq_self _ x]
  simp

variable (μ) in
omit [Nontrivial E] in
/-- **Weak-type `(p, p*)` estimate for the Riesz potential of order `1`**: for `1 < p < n`,
`n = dim E`, there is `C < ∞` with `t^{p*} μ{I G ≥ t} ≤ C ‖G‖_{Lᵖ}^{p*}` for every measurable
`G : E → ℝ≥0∞` and `0 < t < ∞`, where `I G(x) = ∫ ‖w‖^{1-n} G(x - w) dw` and
`p* = np/(n - p)`. -/
theorem exists_rpow_mul_measure_le_lintegral_rpow_mul {p : ℝ} (hp : 1 < p)
    (hpn : p < finrank ℝ E) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ G : E → ℝ≥0∞, Measurable G → ∀ t : ℝ≥0∞, t ≠ ∞ →
      t ^ (finrank ℝ E * p / (finrank ℝ E - p)) *
        μ {x | t ≤ ∫⁻ w, ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)) * G (x - w) ∂μ} ≤
      C * eLpNorm G (ENNReal.ofReal p) μ ^ (finrank ℝ E * p / (finrank ℝ E - p)) := by
  set Q : ℝ := finrank ℝ E * p / (finrank ℝ E - p) with hQ
  have hQ0 : 0 < Q := div_pos (by nlinarith) (by linarith)
  have hQe : (Q.toNNReal : ℝ) = Q := Real.coe_toNNReal _ hQ0.le
  have hpe : (p.toNNReal : ℝ) = p := Real.coe_toNNReal _ (by linarith)
  refine ⟨rieszPotentialConst μ 1 p ^ Q, ENNReal.rpow_ne_top_of_nonneg hQ0.le
    (rieszPotentialConst_lt_top one_pos hp (by linarith)).ne, fun G hG t _ ↦ ?_⟩
  simp only [lintegral_enorm_rpow_mul_sub_eq_rieszPotential]
  have h := eLpNorm_rieszPotential_le (μ := μ) one_pos (hp.trans hpn) (p := p.toNNReal)
    (q := Q.toNNReal) (by simpa using hp) (by
      have : (finrank ℝ E : ℝ) ≠ 0 := by linarith
      rw [hQe, hpe, hQ]; field_simp) hG.aemeasurable
  rw [hpe] at h
  have hc := mul_meas_ge_le_pow_eLpNorm' μ (p := (Q.toNNReal : ℝ≥0∞)) (by simpa using hQ0)
    ENNReal.coe_ne_top (f := rieszPotential μ 1 G) t
  simp only [eNorm_eq_self, ENNReal.coe_toReal, hQe] at hc
  calc _ ≤ _ := hc
    _ ≤ (rieszPotentialConst μ 1 p * eLpNorm G (ENNReal.ofReal p) μ) ^ Q :=
      ENNReal.rpow_le_rpow h hQ0.le
    _ = _ := ENNReal.mul_rpow_of_nonneg _ _ hQ0.le

end WeakType

/-! ### Weak-type Sobolev–Poincaré inequality on convex sets -/

section WeakSobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable [Nontrivial E]

omit [Nontrivial E] in
/-- **Weak-type Sobolev–Poincaré inequality on convex sets, uniform form**: for `1 < p < n`,
`n = dim E`, `p* = np/(n - p)`, `D` and `m > 0` there is `C < ∞` such that for every convex open
set `Ω` of diameter at most `D` and measure at least `m`, every `f ∈ W^{1,p}(Ω; F)` and every
`0 ≤ λ < ∞`,
`λ^{p*} |{x ∈ Ω : |Ω|^{-1/p} ‖f‖_{Lᵖ(Ω)} + λ < ‖f x‖}| ≤ C ‖Df‖_{Lᵖ(Ω)}^{p*}`. -/
theorem exists_rpow_mul_measure_lt_enorm_le_of_convex {p : ℝ≥0} (hp : 1 < p)
    (hpn : p < finrank ℝ E) (D : ℝ) {m : ℝ≥0∞} (hm : m ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ Ω : Opens E, Convex ℝ (Ω : Set E) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ D) → m ≤ μ Ω → ∀ f : E → F, MemWkp μ Ω p 1 f →
      ∀ l : ℝ≥0∞, l ≠ ∞ →
        l ^ (sobolevConjugate (finrank ℝ E) p : ℝ) * μ {x | x ∈ Ω ∧
          (μ Ω ^ (1 / (p : ℝ)))⁻¹ * eLpNorm f p (μ.restrict Ω) + l < ‖f x‖ₑ} ≤
        C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ^
          (sobolevConjugate (finrank ℝ E) p : ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hpn' : (p : ℝ) < finrank ℝ E := by exact_mod_cast hpn
  have hn : 0 < finrank ℝ E := by exact_mod_cast (zero_lt_one.trans hp).trans hpn
  have hnR : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  obtain ⟨Cw, hCw, hw⟩ := exists_rpow_mul_measure_le_lintegral_rpow_mul μ hp1 hpn'
  rw [coe_sobolevConjugate hpn.le]
  set Q : ℝ := (finrank ℝ E : ℝ) * p / (finrank ℝ E - p)
  have hQ0 : 0 < Q := div_pos (by positivity) (by linarith)
  set D' := max D 1
  have hD' : 0 < D' := one_pos.trans_le (le_max_right _ _)
  set c := m⁻¹ * ENNReal.ofReal (D' ^ finrank ℝ E / finrank ℝ E)
  have hct : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hm) ENNReal.ofReal_ne_top
  refine ⟨c ^ Q * Cw, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hQ0.le hct) hCw,
    fun Ω hΩc hΩD hmΩ f hf l hl ↦ ?_⟩
  have hΩ0 : μ Ω ≠ 0 := (hm.bot_lt.trans_le hmΩ).ne'
  have hΩt : μ Ω ≠ ∞ := (isBounded_iff.2 ⟨D, fun x hx y hy ↦ hΩD x hx y hy⟩).measure_lt_top.ne
  have hc0 : c ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top hΩt hmΩ))
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hDf := hf.memLp_weakFDeriv le_rfl
  -- a measurable representative of `|Df|`, extended by zero
  set G : E → ℝ≥0∞ := (Ω : Set E).indicator fun z ↦ ‖hDf.aestronglyMeasurable.mk _ z‖ₑ
  have hGm : Measurable G :=
    hDf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm.indicator Ω.isOpen.measurableSet
  have hGN : eLpNorm G p μ = eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
      eLpNorm_eNorm _ hDf.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable,
      ← eLpNorm_congr_ae hDf.aestronglyMeasurable.ae_eq_mk, eLpNorm_weakFDeriv]
  have hpot (x : E) : ∫⁻ z in Ω, rieszKernel (x - z) * ‖weakFDeriv μ Ω f z‖ₑ ∂μ ≤
      ∫⁻ w, ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)) * G (x - w) ∂μ := by
    rw [← lintegral_sub_left_eq_self (fun w ↦ ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)) * G (x - w)) x,
      ← lintegral_indicator Ω.isOpen.measurableSet]
    refine lintegral_mono_ae ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1
      hDf.aestronglyMeasurable.ae_eq_mk,
      compl_mem_ae_iff.2 (measure_singleton (μ := μ) x)] with z hz hzx
    by_cases h : z ∈ (Ω : Set E)
    · simp only [G, sub_sub_cancel, indicator_of_mem h, ← hz h]
      rw [rieszKernel, ← ofReal_norm (x - z),
        ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzx)))]
    · simp [h]
  have hsub : {x | x ∈ Ω ∧ (μ Ω ^ (1 / (p : ℝ)))⁻¹ * eLpNorm f p (μ.restrict Ω) + l < ‖f x‖ₑ}
      ≤ᵐ[μ] {x | c⁻¹ * l ≤ ∫⁻ w, ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)) * G (x - w) ∂μ} := by
    have h1 := (ae_restrict_iff' Ω.isOpen.measurableSet).1
      ((hf.mono_exponent (by exact_mod_cast hp.le) hΩt).ae_enorm_sub_setAverage_le hn hΩc hD'
        (fun x hx y hy ↦ (dist_eq_norm x y).symm.trans_le ((hΩD x hx y hy).trans (le_max_left _ _)))
        Ω.isOpen.measurableSet subset_rfl hΩ0)
    filter_upwards [h1] with x hx ⟨hxΩ, hlt⟩
    have h2 := (enorm_setAverage_le f (Ω : Set E)).trans
      (inv_mul_lintegral_le hΩ0 hΩt hf.aestronglyMeasurable hp1.le)
    rw [ENNReal.ofReal_coe_nnreal] at h2
    have h3 : ‖f x‖ₑ ≤ ‖f x - ⨍ y in Ω, f y ∂μ‖ₑ + ‖⨍ y in Ω, f y ∂μ‖ₑ := by
      simpa using eNorm_add_le (f x - ⨍ y in Ω, f y ∂μ) (⨍ y in Ω, f y ∂μ)
    change c⁻¹ * l ≤ _
    rw [ENNReal.inv_mul_le_iff hc0 hct]
    refine (ENNReal.add_le_add_iff_left (a := (μ Ω ^ (1 / (p : ℝ)))⁻¹ *
      eLpNorm f p (μ.restrict Ω)) ?_).1 (hlt.le.trans (h3.trans ?_))
    · exact fun h ↦ by rw [h, top_add] at hlt; exact not_top_lt hlt
    rw [add_comm]
    refine add_le_add h2 ((hx hxΩ).trans (mul_le_mul' ?_ (hpot x)))
    exact mul_le_mul_left (ENNReal.inv_le_inv.2 hmΩ) _
  have h := hw G hGm (c⁻¹ * l) (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc0) hl)
  rw [ENNReal.ofReal_coe_nnreal, hGN] at h
  calc _ ≤ c ^ Q * ((c⁻¹ * l) ^ Q *
        μ {x | c⁻¹ * l ≤ ∫⁻ w, ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)) * G (x - w) ∂μ}) := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hQ0.le,
          ENNReal.mul_inv_cancel_left hc0 hct]
        exact mul_le_mul_right (measure_mono_ae hsub) _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right h _

end WeakSobolev

/-! ### The Sobolev inequality on convex sets -/

section Strong

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Sobolev inequality for `C¹` functions on convex sets, explicit constant**: for `1 < p < n`,
`n = dim E`, `Ω` convex and open with `Ω ⊆ closedBall x D` for `x ∈ Ω`, and `ψ ∈ C¹(Ω; F)`,
`‖ψ‖_{L^{p*}(Ω)} ≤ |Ω|^{-1/n} ‖ψ‖_{Lᵖ(Ω)} + (Dⁿ/n) |Ω|⁻¹ C_HLS ‖Dψ‖_{Lᵖ(Ω)}`, where
`C_HLS = rieszPotentialConst μ 1 p` is the constant of the Hardy–Littlewood–Sobolev inequality. -/
theorem eLpNorm_sobolevConjugate_le_of_contDiffOn_of_convex [Nontrivial E] {p : ℝ≥0}
    (hp : 1 < p) (hpn : p < finrank ℝ E) {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) {D : ℝ}
    (hD : 0 < D) (hΩD : ∀ x ∈ Ω, Ω ⊆ closedBall x D) (hΩ0 : μ Ω ≠ 0) {ψ : E → F}
    (hψ : ContDiffOn ℝ 1 ψ Ω) :
    eLpNorm ψ (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) ≤
      (μ Ω)⁻¹ ^ (1 / (finrank ℝ E : ℝ)) * eLpNorm ψ p (μ.restrict Ω) +
        (μ Ω)⁻¹ * ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) * rieszPotentialConst μ 1 p *
          eLpNorm (fderiv ℝ ψ) p (μ.restrict Ω) := by
  obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := nonempty_of_measure_ne_zero hΩ0
  have hmt : μ Ω ≠ ∞ := ((measure_mono (hΩD x₀ hx₀)).trans_lt measure_closedBall_lt_top).ne
  have hp0 : 0 < p := zero_lt_one.trans hp
  set q := sobolevConjugate (finrank ℝ E) p with hq
  have hpq := inv_sobolevConjugate hp0 hpn
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by simpa using (sobolevConjugate_pos hp0 hpn).ne'
  have hq1 : (1 : ℝ≥0∞) ≤ q := by
    exact_mod_cast (hp.trans (lt_sobolevConjugate hp0 hpn)).le
  set G : E → ℝ≥0∞ := Ω.indicator fun z ↦ ‖fderiv ℝ ψ z‖ₑ with hG
  have hGm : Measurable G := (measurable_fderiv ℝ ψ).eNorm.indicator hΩ.measurableSet
  have hψm : AEStronglyMeasurable ψ (μ.restrict Ω) :=
    hψ.continuousOn.aestronglyMeasurable hΩ.measurableSet
  have hGN : eLpNorm G p μ = eLpNorm (fderiv ℝ ψ) p (μ.restrict Ω) := by
    rw [hG, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet,
      eLpNorm_eNorm _ ((hψ.continuousOn_fderiv_of_isOpen hΩ le_rfl).aestronglyMeasurable
        hΩ.measurableSet)]
  set c := (μ Ω)⁻¹ * ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E)
  have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hΩ0) ENNReal.ofReal_ne_top
  have hRm := (measurable_rieszPotential_of_aemeasurable (μ := μ) (α := 1) hGm.aemeasurable)
  set a := (μ Ω)⁻¹ * ∫⁻ y in Ω, ‖ψ y‖ₑ ∂μ
  have hpt : ∀ x ∈ Ω, ‖ψ x‖ₑ ≤ a + c * rieszPotential μ 1 G x := fun x hx ↦ by
    refine (enorm_le_of_contDiffOn_of_convex (μ := μ) hΩ hΩc hD hΩD hΩ0 hψ hx).trans ?_
    rw [← lintegral_enorm_rpow_mul_sub_eq_rieszPotential]
    gcongr
    exact indicator_le_self _ _ _
  have ha : a * μ Ω ^ (1 / (q : ℝ)) ≤ (μ Ω)⁻¹ ^ (1 / (finrank ℝ E : ℝ)) *
      eLpNorm ψ p (μ.restrict Ω) := by
    have h := inv_mul_lintegral_le hΩ0 hmt hψm (p := p) (by exact_mod_cast hp.le)
    rw [ENNReal.ofReal_coe_nnreal] at h
    refine (mul_le_mul_left h _).trans_eq ?_
    rw [mul_right_comm, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hΩ0 hmt, ENNReal.inv_rpow,
      ← ENNReal.rpow_neg]
    congr 2
    simp only [one_div, hq, hpq]
    ring
  calc eLpNorm ψ q (μ.restrict Ω)
      ≤ eLpNorm ((fun _ ↦ a) + fun x ↦ c * rieszPotential μ 1 G x) q (μ.restrict Ω) := by
        refine eLpNorm_mono_eNorm_ae (by fun_prop) ?_
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
        simpa using hpt x hx
    _ ≤ a * μ Ω ^ (1 / (q : ℝ)) + c * eLpNorm (rieszPotential μ 1 G) q μ := by
        refine (eLpNorm_add_le hq1).trans (add_le_add ?_ ?_)
        · rw [eLpNorm_const _ hq0 (by simpa [Measure.restrict_eq_zero] using hΩ0)]
          simp
        · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
          exact eLpNorm_const_mul_ennreal hc hRm.aemeasurable hq0 ENNReal.coe_ne_top
    _ ≤ _ := by
        refine add_le_add ha ?_
        rw [mul_assoc c, ← hGN]
        gcongr
        exact eLpNorm_rieszPotential_le one_pos (by exact_mod_cast hp.trans hpn) hp
          (by rw [hpq, one_div]) hGm.aemeasurable

/-- **Sobolev inequality on convex sets, uniform form**: for `1 < p < n`, `n = dim E`,
`p* = np/(n - p)`, `D` and `m > 0` there is `C < ∞` such that
`‖f‖_{L^{p*}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for every convex open set `Ω` of diameter at
most `D` and measure at least `m` and every `f ∈ W^{1,p}(Ω; F)`, `F` any Banach space. No extension
operator is used. -/
theorem exists_eLpNorm_sobolevConjugate_le_of_convex {p : ℝ≥0} (hp : 1 < p)
    (hpn : p < finrank ℝ E) (D : ℝ) {m : ℝ≥0∞} (hm : m ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ Ω : Opens E, Convex ℝ (Ω : Set E) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ D) → m ≤ μ Ω → ∀ f : E → F, MemWkp μ Ω p 1 f →
        eLpNorm f (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) ≤
          C * (eLpNorm f p (μ.restrict Ω) +
            eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)) := by
  have hn : 0 < finrank ℝ E := by exact_mod_cast (zero_lt_one.trans hp).trans hpn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  set D' := max D 1
  have hD' : 0 < D' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hm' : m⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hm
  set A := m⁻¹ ^ (1 / (finrank ℝ E : ℝ)) with hAdef
  set B := m⁻¹ * ENNReal.ofReal (D' ^ finrank ℝ E / finrank ℝ E) * rieszPotentialConst μ 1 p
    with hBdef
  have hA : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hm'
  have hB : B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hm' ENNReal.ofReal_ne_top)
    (rieszPotentialConst_lt_top one_pos (by exact_mod_cast hp)
      (by rw [one_mul]; exact_mod_cast hpn)).ne
  refine ⟨A + B, ENNReal.add_ne_top.2 ⟨hA, hB⟩, fun Ω hΩc hΩD hmΩ f hf ↦ ?_⟩
  have hΩ0 : μ Ω ≠ 0 := ((pos_iff_ne_zero.2 hm).trans_le hmΩ).ne'
  have hΩb : Bornology.IsBounded (Ω : Set E) :=
    isBounded_iff.2 ⟨D, fun x hx y hy ↦ hΩD x hx y hy⟩
  have hΩD' : ∀ x ∈ (Ω : Set E), (Ω : Set E) ⊆ closedBall x D' := fun x hx y hy ↦
    mem_closedBall.2 ((hΩD y hy x hx).trans (le_max_left _ _))
  refine (hf.eLpNorm_le_of_forall_contDiff_of_convex (by exact_mod_cast hp.le)
    ENNReal.coe_ne_top hΩc hΩb hA hB fun φ hφ _ ↦ ?_).trans ?_
  · refine (eLpNorm_sobolevConjugate_le_of_contDiffOn_of_convex (μ := μ) hp hpn Ω.isOpen hΩc hD'
      hΩD' hΩ0 hφ.contDiffOn).trans ?_
    rw [hAdef, hBdef]
    gcongr
  · rw [mul_add]
    gcongr
    · exact le_self_add
    · exact le_add_self

/-- **Sobolev inequality on a bounded convex set**: for `Ω` bounded, convex and open and
`1 < p < n = dim E`, there is `C < ∞` with `‖f‖_{L^{p*}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})`,
`p* = np/(n - p)`, for every `f ∈ W^{1,p}(Ω; F)`. -/
theorem exists_eLpNorm_sobolevConjugate_le_of_convex_of_isBounded {Ω : Opens E} {p : ℝ≥0}
    (hp : 1 < p) (hpn : p < finrank ℝ E) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      eLpNorm f (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) ≤
        C * (eLpNorm f p (μ.restrict Ω) +
          eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)) := by
  rcases eq_or_ne (μ Ω) 0 with hΩ0 | hΩ0
  · refine ⟨0, ENNReal.zero_ne_top, fun f _ ↦ ?_⟩
    rw [Measure.restrict_eq_zero.2 hΩ0]
    simp
  obtain ⟨D, hD⟩ := isBounded_iff.1 hΩb
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_sobolevConjugate_le_of_convex (μ := μ) (F := F) hp hpn D hΩ0
  exact ⟨C, hC, h Ω hΩc (fun x hx y hy ↦ hD hx hy) le_rfl⟩

/-- **`W^{1,p}(Ω) ⊆ L^{p*}(Ω)` on bounded convex sets**: for `Ω` bounded, convex and open and
`1 < p < n = dim E`, every `f ∈ W^{1,p}(Ω; F)` lies in `L^{p*}(Ω)`,
`p* = np/(n - p)`. -/
theorem MemWkp.memLp_sobolevConjugate_of_convex {Ω : Opens E} {p : ℝ≥0} {f : E → F}
    (hf : MemWkp μ Ω p 1 f) (hp : 1 < p) (hpn : p < finrank ℝ E)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) :
    MemLp f (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_sobolevConjugate_le_of_convex_of_isBounded (μ := μ) (F := F)
    hp hpn hΩc hΩb
  have hfL : MemLp f p (μ.restrict Ω) := memWkp_zero_iff.1 (hf.of_le zero_le_one)
  refine (memLp_iff_eLpNorm_of_ne_zero (by
    exact_mod_cast (sobolevConjugate_pos (zero_lt_one.trans hp) hpn).ne')).2
    ((h f hf).trans_lt (ENNReal.mul_lt_top hC.lt_top ?_))
  exact ENNReal.add_lt_top.2
    ⟨hfL.eLpNorm_lt_top, (hf.memLp_weakIteratedFDeriv le_rfl).eLpNorm_lt_top⟩

/-- **Uniform Sobolev inequality on balls of a fixed radius**: for `1 < p < n = dim E` and
`r > 0` there is `C < ∞` with `‖f‖_{L^{p*}(B(y, r))} ≤ C (‖f‖_{Lᵖ(B(y, r))} + ‖Df‖_{Lᵖ(B(y, r))})`,
`p* = np/(n - p)`, for every centre `y` and every `f ∈ W^{1,p}(B(y, r); F)`. The balls
are those of the norm of `E` (cubes for the sup norm). -/
theorem exists_eLpNorm_sobolevConjugate_le_ball {p : ℝ≥0} (hp : 1 < p) (hpn : p < finrank ℝ E)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (y : E) (f : E → F), MemWkp μ ⟨ball y r, isOpen_ball⟩ p 1 f →
      eLpNorm f (sobolevConjugate (finrank ℝ E) p) (μ.restrict (ball y r)) ≤
        C * (eLpNorm f p (μ.restrict (ball y r)) +
          eLpNorm (weakIteratedFDeriv μ ⟨ball y r, isOpen_ball⟩ 1 f) p
            (μ.restrict (ball y r))) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_sobolevConjugate_le_of_convex (μ := μ) (F := F) hp hpn (2 * r)
    (measure_ball_pos μ (0 : E) hr).ne'
  refine ⟨C, hC, fun y f hf ↦ h ⟨ball y r, isOpen_ball⟩ (convex_ball y r) (fun x hx z hz ↦ ?_)
    (Measure.addHaar_ball_center μ y r).ge f hf⟩
  have hx' : dist x y < r := hx
  have hz' : dist z y < r := hz
  linarith [dist_triangle_right x z y]

end Strong

end PDEResLib
