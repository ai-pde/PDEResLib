import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.Potential
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.RieszPotential
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.StarShaped

/-!
# The potential estimate on convex sets

Let `E` be a real normed space of dimension `n ≥ 1` with an additive Haar measure `μ`, `U ⊆ E` an
open convex set of diameter at most `D`, and `S ⊆ U` a set of positive finite measure. The
**potential estimate** (Gilbarg–Trudinger, Lemma 7.16) bounds the oscillation of a function around
its mean over `S` by the Riesz potential of its gradient:

`|u(x) - ⨍_S u| ≤ (Dⁿ / (n μ(S))) ∫_U |x - z|^{1-n} |Du(z)| dz`.

## Main results

* `PDEResLib.enorm_sub_setAverage_le_of_contDiffOn`: the estimate for every `x ∈ U` and
  `u ∈ C¹(U)` integrable on `S`; it follows from the bound of `∫_U |u(y) - u(x)| dy`
  (`PDEResLib.lintegral_enorm_sub_le_of_convex`).
* `PDEResLib.MemWkp.ae_enorm_sub_setAverage_le`: the estimate for a.e. `x ∈ U` and
  `u ∈ W^{1,1}(U; F)`, `U` bounded: approximate `u` by test functions in `W^{1,1}(U)`
  (`MemWkp.exists_testFunction_tendsto_of_convex`) and pass to the limit in `L¹(U)`, using the
  kernel bound `PDEResLib.exists_lintegral_rieszKernel_le` to control the potentials.

Auxiliary: `PDEResLib.measurable_lintegral_rieszKernel_mul` (measurability of the potential).
-/

open MeasureTheory Set Metric Module Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `‖⨍_S φ - v‖ ≤ μ(S)⁻¹ ∫_S ‖φ - v‖` for `0 < μ(S) < ∞`, `φ` integrable on `S` and any `v`. -/
theorem enorm_setAverage_sub_const_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {S : Set α}
    (hS0 : ν S ≠ 0) (hSt : ν S ≠ ∞) {φ : α → F} (hφ : IntegrableOn φ S ν) (v : F) :
    ‖(⨍ y in S, φ y ∂ν) - v‖ₑ ≤ (ν S)⁻¹ * ∫⁻ y in S, ‖φ y - v‖ₑ ∂ν := by
  simpa only [ENNReal.rpow_one] using enorm_setAverage_sub_rpow_le hS0 hSt hφ v le_rfl

/-- **Passing to the limit in a.e. inequalities**: if `f ≤ g + h m` a.e. for every `m` and
`∫ h m → 0`, then `f ≤ g` a.e. -/
theorem ae_le_of_forall_ae_le_add_of_tendsto_lintegral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f g : α → ℝ≥0∞} {h : ℕ → α → ℝ≥0∞} (hh : ∀ m, AEMeasurable (h m) ν)
    (hle : ∀ m, ∀ᵐ x ∂ν, f x ≤ g x + h m x)
    (hlim : Tendsto (fun m ↦ ∫⁻ x, h m x ∂ν) atTop (𝓝 0)) : ∀ᵐ x ∂ν, f x ≤ g x := by
  have h0 : ∫⁻ x, ⨅ m, h m x ∂ν = 0 :=
    le_antisymm (ge_of_tendsto' hlim fun m ↦ lintegral_mono fun x ↦ iInf_le _ m) bot_le
  filter_upwards [(lintegral_eq_zero_iff' (.iInf hh)).1 h0, ae_all_iff.2 hle] with x hx hx'
  calc f x ≤ ⨅ m, (g x + h m x) := le_iInf hx'
    _ = g x := by rw [← ENNReal.add_iInf, hx, Pi.zero_apply, add_zero]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- `‖Dφ - Du‖ = ‖D¹φ - D¹u‖`: the classical and weak differentials may be compared as linear or as
`1`-multilinear maps. -/
theorem norm_fderiv_sub_weakFDeriv {Ω : Opens E} (φ u : E → F) (x : E) :
    ‖fderiv ℝ φ x - weakFDeriv μ Ω u x‖ =
      ‖iteratedFDeriv ℝ 1 φ x - weakIteratedFDeriv μ Ω 1 u x‖ := by
  rw [← (continuousMultilinearCurryFin1 ℝ E F).norm_map, map_sub]
  congr 2
  ext v
  simp [iteratedFDeriv_one_apply]

/-- **The potential estimate for `C¹` functions** (Gilbarg–Trudinger, Lemma 7.16): for `U` open and
convex of diameter at most `D`, `S ⊆ U` with `0 < μ(S) < ∞`, `φ ∈ C¹(U)` integrable on
`S` and `x ∈ U`, `|φ(x) - ⨍_S φ| ≤ μ(S)⁻¹ (Dⁿ / n) ∫_U |x - z|^{1-n} |Dφ(z)| dz`. -/
theorem enorm_sub_setAverage_le_of_contDiffOn (hn : 0 < finrank ℝ E) {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U) {D : ℝ}
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ D) {S : Set E} (hSU : S ⊆ U)
    (hS0 : μ S ≠ 0) (hSt : μ S ≠ ∞) {φ : E → F} (hφ : ContDiffOn ℝ 1 φ U)
    (hint : IntegrableOn φ S μ) {x : E} (hx : x ∈ U) :
    ‖φ x - ⨍ y in S, φ y ∂μ‖ₑ ≤ (μ S)⁻¹ * ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
      ∫⁻ z in U, rieszKernel (x - z) * ‖fderiv ℝ φ z‖ₑ ∂μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  rw [eNorm_sub_rev, mul_assoc]
  refine (enorm_setAverage_sub_const_le hS0 hSt hint _).trans (mul_le_mul_right ?_ _)
  refine (lintegral_mono_set hSU).trans ((lintegral_enorm_sub_le_of_convex hU hconv hφ hx
    fun y hy ↦ by simpa [dist_eq_norm] using hdiam y hy x hx).trans_eq ?_)
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) x)] with z hz
  rw [mul_comm, rieszKernel_sub_comm, rieszKernel, ← ofReal_norm (z - x),
    ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hz))]

omit [μ.IsAddHaarMeasure] in
/-- The Riesz potential `x ↦ ∫_Ω |x - z|^{1-n} h(z) dz` of an a.e.-measurable `h` is measurable. -/
theorem measurable_lintegral_rieszKernel_mul [SigmaFinite μ] {Ω : Set E} {h : E → ℝ≥0∞}
    (hh : AEMeasurable h (μ.restrict Ω)) :
    Measurable fun x ↦ ∫⁻ z in Ω, rieszKernel (x - z) * h z ∂μ := by
  have e : (fun x ↦ ∫⁻ z in Ω, rieszKernel (x - z) * h z ∂μ) =
      fun x ↦ ∫⁻ z in Ω, rieszKernel (x - z) * hh.mk h z ∂μ := funext fun x ↦
    lintegral_congr_ae (hh.ae_eq_mk.mono fun z hz ↦ by simp only [hz])
  rw [e]
  exact ((measurable_rieszKernel.comp measurable_sub).mul
    (hh.measurable_mk.comp measurable_snd)).lintegral_prod_right'

/-- **The potential estimate for `W^{1,1}` functions** on a convex set: for `Ω` open, convex, of
diameter at most `D`, `S ⊆ Ω` with `μ(S) > 0` and `u ∈ W^{1,1}(Ω; F)`,
`|u(x) - ⨍_S u| ≤ μ(S)⁻¹ (Dⁿ / n) ∫_Ω |x - z|^{1-n} |Du(z)| dz` for a.e. `x ∈ Ω`. -/
theorem MemWkp.ae_enorm_sub_setAverage_le (hn : 0 < finrank ℝ E) {Ω : Opens E}
    (hconv : Convex ℝ (Ω : Set E)) {D : ℝ}
    (hdiam : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D) {S : Set E}
    (hSΩ : S ⊆ Ω) (hS0 : μ S ≠ 0) {u : E → F} (hu : MemWkp μ Ω 1 1 u) :
    ∀ᵐ x ∂μ.restrict Ω, ‖u x - ⨍ y in S, u y ∂μ‖ₑ ≤
      (μ S)⁻¹ * ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
        ∫⁻ z in Ω, rieszKernel (x - z) * ‖weakFDeriv μ Ω u z‖ₑ ∂μ := by
  have hb : Bornology.IsBounded (Ω : Set E) :=
    Metric.isBounded_iff.2 ⟨D, fun x hx y hy ↦ by rw [dist_eq_norm]; exact hdiam x hx y hy⟩
  have hΩt : μ Ω ≠ ∞ := hb.measure_lt_top.ne
  have hSt : μ S ≠ ∞ := ne_top_of_le_ne_top hΩt (measure_mono hSΩ)
  obtain ⟨K, hK⟩ := exists_lintegral_rieszKernel_le μ hn
  obtain ⟨φ, hφ⟩ := hu.exists_testFunction_tendsto_of_convex le_rfl ENNReal.one_ne_top hb hconv
  set c : ℝ≥0∞ := (μ S)⁻¹ * ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E)
  have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hS0) ENNReal.ofReal_ne_top
  set M : ℝ≥0∞ := K * μ Ω ^ (1 / (finrank ℝ E : ℝ))
  have hM : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩt)
  set e : ℕ → E → ℝ≥0∞ := fun m x ↦ ‖φ m x - u x‖ₑ
  set δ : ℕ → E → ℝ≥0∞ := fun m z ↦ ‖fderiv ℝ (φ m) z - weakFDeriv μ Ω u z‖ₑ
  set V : ℕ → E → ℝ≥0∞ := fun m x ↦ ∫⁻ z in Ω, rieszKernel (x - z) * δ m z ∂μ
  have hφ1 (m : ℕ) : ContDiff ℝ 1 (φ m) := (φ m).contDiff.of_le (by exact_mod_cast le_top)
  have hφi (m : ℕ) : Integrable (φ m) μ :=
    (φ m).continuous.integrable_of_hasCompactSupport (φ m).hasCompactSupport
  have huS : IntegrableOn u S μ :=
    IntegrableOn.mono_set (memLp_one_iff_integrable.1 hu.memLp) hSΩ
  have hDu := (hu.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have hem (m : ℕ) : AEStronglyMeasurable (fun x ↦ φ m x - u x) (μ.restrict Ω) :=
    (φ m).continuous.aestronglyMeasurable.sub hu.memLp.aestronglyMeasurable
  have hδm (m : ℕ) : AEStronglyMeasurable (fun x ↦ fderiv ℝ (φ m) x - weakFDeriv μ Ω u x)
      (μ.restrict Ω) := ((hφ1 m).continuous_fderiv one_ne_zero).aestronglyMeasurable.sub hDu
  have hVm (m : ℕ) : Measurable (V m) := measurable_lintegral_rieszKernel_mul (hδm m).eNorm
  -- the convergences `φ m → u` and `Dφ m → Du` in `L¹(Ω)`
  have he : Tendsto (fun m ↦ ∫⁻ x in Ω, e m x ∂μ) atTop (𝓝 0) :=
    (hφ 0 (Nat.zero_le 1)).congr fun m ↦
      (eLpNorm_iteratedFDeriv_zero_sub ..).trans (eLpNorm_one_eq_lintegral_eNorm (hem m))
  have hδ : Tendsto (fun m ↦ ∫⁻ z in Ω, δ m z ∂μ) atTop (𝓝 0) :=
    (hφ 1 le_rfl).congr fun m ↦
      (eLpNorm_iteratedFDeriv_one_sub ..).trans (eLpNorm_one_eq_lintegral_eNorm (hδm m))
  refine ae_le_of_forall_ae_le_add_of_tendsto_lintegral
    (h := fun m x ↦ e m x + (μ S)⁻¹ * ∫⁻ y in Ω, e m y ∂μ + c * V m x)
    (fun m ↦ ((hem m).eNorm.add_const _).add ((hVm m).const_mul c).aemeasurable)
    (fun m ↦ ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_) ?_
  · -- the pointwise bound, from the estimate for `φ m`
    have hV : ∫⁻ z in Ω, rieszKernel (x - z) * ‖fderiv ℝ (φ m) z‖ₑ ∂μ ≤
        ∫⁻ z in Ω, rieszKernel (x - z) * ‖weakFDeriv μ Ω u z‖ₑ ∂μ + V m x := by
      refine (lintegral_mono fun z ↦ ?_).trans_eq (lintegral_add_left'
        ((measurable_rieszKernel.comp (measurable_const.sub measurable_id)).aemeasurable.mul
          hDu.eNorm) _)
      refine (mul_le_mul_right ?_ _).trans_eq (mul_add _ _ _)
      simpa using eNorm_add_le (weakFDeriv μ Ω u z) (fderiv ℝ (φ m) z - weakFDeriv μ Ω u z)
    have havg : ‖⨍ y in S, φ m y ∂μ - ⨍ y in S, u y ∂μ‖ₑ ≤ (μ S)⁻¹ * ∫⁻ y in Ω, e m y ∂μ := by
      simp only [setAverage_eq, ← smul_sub, ← integral_sub (hφi m).integrableOn huS]
      rw [← setAverage_eq]
      exact (enorm_setAverage_le _ S).trans (mul_le_mul_right (lintegral_mono_set hSΩ) _)
    calc ‖u x - ⨍ y in S, u y ∂μ‖ₑ = ‖(u x - φ m x) + (⨍ y in S, φ m y ∂μ - ⨍ y in S, u y ∂μ) +
          (φ m x - ⨍ y in S, φ m y ∂μ)‖ₑ := by congr 1; abel
      _ ≤ e m x + (μ S)⁻¹ * (∫⁻ y in Ω, e m y ∂μ) + c *
          ((∫⁻ z in Ω, rieszKernel (x - z) * ‖weakFDeriv μ Ω u z‖ₑ ∂μ) + V m x) :=
        (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans
          (add_le_add (eNorm_sub_rev _ _).le havg)) ((enorm_sub_setAverage_le_of_contDiffOn hn
            Ω.isOpen hconv hdiam hSΩ hS0 hSt (hφ1 m).contDiffOn (hφi m).integrableOn hx).trans
            (mul_le_mul_right hV _)))
      _ = _ := by ring
  · -- the errors tend to zero in `L¹(Ω)`
    have hlim : Tendsto (fun m ↦ ∫⁻ x in Ω, e m x ∂μ + (μ S)⁻¹ * (∫⁻ y in Ω, e m y ∂μ) * μ Ω +
        c * (M * ∫⁻ z in Ω, δ m z ∂μ)) atTop (𝓝 0) := by
      simpa using (he.add (ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul he
        (.inr (ENNReal.inv_ne_top.2 hS0))) (.inr hΩt))).add
        (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hδ (.inr hM)) (.inr hc))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun m ↦ ?_
    dsimp only
    rw [lintegral_add_right _ ((hVm m).const_mul c), lintegral_add_right _ measurable_const,
      setLIntegral_const, lintegral_const_mul' _ _ hc]
    gcongr
    exact setLIntegral_lintegral_rieszKernel_le
      (fun z ↦ by simpa only [rieszKernel_sub_comm] using hK z Ω) (hδm m).eNorm

end PDEResLib
