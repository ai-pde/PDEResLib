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

/-- **The potential estimate for `C¹` functions** (Gilbarg–Trudinger, Lemma 7.16): for `U` open and
convex of diameter at most `D`, `S ⊆ U` with `0 < μ(S) < ∞`, `φ ∈ C¹(U)` integrable on
`S` and `x ∈ U`, `|φ(x) - ⨍_S φ| ≤ μ(S)⁻¹ (Dⁿ / n) ∫_U |x - z|^{1-n} |Dφ(z)| dz`. -/
theorem enorm_sub_setAverage_le_of_contDiffOn (hn : 0 < finrank ℝ E) {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ D) {S : Set E} (hSU : S ⊆ U)
    (hS0 : μ S ≠ 0) (hSt : μ S ≠ ∞) {φ : E → F} (hφ : ContDiffOn ℝ 1 φ U)
    (hint : IntegrableOn φ S μ) {x : E} (hx : x ∈ U) :
    ‖φ x - ⨍ y in S, φ y ∂μ‖ₑ ≤ (μ S)⁻¹ * ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
      ∫⁻ z in U, rieszKernel (x - z) * ‖fderiv ℝ φ z‖ₑ ∂μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSt
  have hμS : μ.real S ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hS0, hSt⟩
  have e : φ x - ⨍ y in S, φ y ∂μ = ⨍ y in S, (φ x - φ y) ∂μ := by
    simp only [setAverage_eq, integral_sub (integrable_const _) hint, setIntegral_const, smul_sub,
      smul_smul, inv_mul_cancel₀ hμS, one_smul]
  rw [e, mul_assoc]
  refine (enorm_setAverage_le _ _).trans (mul_le_mul_right ?_ _)
  simp only [eNorm_sub_rev (φ x)]
  refine (lintegral_mono_set hSU).trans ((lintegral_enorm_sub_le_of_convex hU hconv hφ hx hD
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
    (hconv : Convex ℝ (Ω : Set E)) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D) {S : Set E}
    (hSΩ : S ⊆ Ω) (hS0 : μ S ≠ 0) {u : E → F} (hu : MemWkp μ Ω 1 1 u) :
    ∀ᵐ x ∂μ.restrict Ω, ‖u x - ⨍ y in S, u y ∂μ‖ₑ ≤
      (μ S)⁻¹ * ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
        ∫⁻ z in Ω, rieszKernel (x - z) * ‖weakFDeriv μ Ω u z‖ₑ ∂μ := by
  set n := finrank ℝ E
  set ν := μ.restrict (Ω : Set E)
  have hb : Bornology.IsBounded (Ω : Set E) :=
    Metric.isBounded_iff.2 ⟨D, fun x hx y hy ↦ by rw [dist_eq_norm]; exact hdiam x hx y hy⟩
  have hΩt : μ Ω ≠ ∞ := hb.measure_lt_top.ne
  have hSt : μ S ≠ ∞ := ne_top_of_le_ne_top hΩt (measure_mono hSΩ)
  obtain ⟨K, hK⟩ := exists_lintegral_rieszKernel_le μ hn
  obtain ⟨φ, hφ⟩ := hu.exists_testFunction_tendsto_of_convex le_rfl ENNReal.one_ne_top hb hconv
  set c : ℝ≥0∞ := (μ S)⁻¹ * ENNReal.ofReal (D ^ n / n)
  have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hS0) ENNReal.ofReal_ne_top
  set L : E → ℝ≥0∞ := fun x ↦ ‖u x - ⨍ y in S, u y ∂μ‖ₑ
  set Du : E → ℝ≥0∞ := fun z ↦ ‖weakFDeriv μ Ω u z‖ₑ
  set R : E → ℝ≥0∞ := fun x ↦ ∫⁻ z in Ω, rieszKernel (x - z) * Du z ∂μ
  set δ : ℕ → E → ℝ≥0∞ := fun m z ↦
    ‖iteratedFDeriv ℝ 1 (φ m) z - weakIteratedFDeriv μ Ω 1 u z‖ₑ
  set e : ℕ → E → ℝ≥0∞ := fun m x ↦ ‖φ m x - u x‖ₑ
  have hDu : AEMeasurable Du ν := (hu.memLp_weakFDeriv le_rfl).aestronglyMeasurable.eNorm
  have huS : IntegrableOn u S μ :=
    IntegrableOn.mono_set (memLp_one_iff_integrable.1 hu.memLp) hSΩ
  have hφi : ∀ m, Integrable (φ m) μ := fun m ↦
    (φ m).continuous.integrable_of_hasCompactSupport (φ m).hasCompactSupport
  -- the convergences
  have hm (j m : ℕ) (hj : j ≤ 1) : AEStronglyMeasurable (fun x ↦
      iteratedFDeriv ℝ j (φ m) x - weakIteratedFDeriv μ Ω j u x) ν :=
    (((φ m).contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable.sub
      (hu.memLp_weakIteratedFDeriv hj).aestronglyMeasurable)
  have he : Tendsto (fun m ↦ ∫⁻ x in Ω, e m x ∂μ) atTop (𝓝 0) := by
    refine (hφ 0 (Nat.zero_le 1)).congr fun m ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (hm 0 m (Nat.zero_le 1))]
    refine lintegral_congr fun x ↦ ?_
    rw [weakIteratedFDeriv_zero_apply, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.eNorm_map]
  have hδ : Tendsto (fun m ↦ ∫⁻ z in Ω, δ m z ∂μ) atTop (𝓝 0) := by
    refine (hφ 1 le_rfl).congr fun m ↦ ?_
    exact eLpNorm_one_eq_lintegral_eNorm (hm 1 m le_rfl)
  have hkm : ∀ x, Measurable fun z : E ↦ rieszKernel (x - z) := fun x ↦
    measurable_rieszKernel.comp (measurable_const.sub measurable_id)
  have hδm : ∀ m, AEMeasurable (δ m) ν := fun m ↦
    (((φ m).contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable.sub
      (hu.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable).eNorm
  set V : ℕ → E → ℝ≥0∞ := fun m x ↦ ∫⁻ z in Ω, rieszKernel (x - z) * δ m z ∂μ
  set a : ℕ → ℝ≥0∞ := fun m ↦ (μ S)⁻¹ * ∫⁻ y in Ω, e m y ∂μ
  -- the pointwise bound
  have hpt : ∀ m, ∀ x ∈ (Ω : Set E), L x ≤ e m x + a m + c * (R x + V m x) := by
    intro m x hx
    have hA := enorm_sub_setAverage_le_of_contDiffOn (μ := μ) hn Ω.isOpen hconv hD hdiam hSΩ
      hS0 hSt ((φ m).contDiff.of_le (by exact_mod_cast le_top)).contDiffOn
      (hφi m).integrableOn hx
    have hfd : ∀ z, ‖fderiv ℝ (φ m) z‖ₑ ≤ Du z + δ m z := fun z ↦ by
      have e1 : ‖fderiv ℝ (φ m) z‖ₑ = ‖iteratedFDeriv ℝ 1 (φ m) z‖ₑ := by
        simp only [← ofReal_norm, norm_iteratedFDeriv_one]
      have e2 : Du z = ‖weakIteratedFDeriv μ Ω 1 u z‖ₑ := by
        simp only [Du, ← ofReal_norm, norm_weakFDeriv]
      rw [e1, e2]
      simp only [δ, ← ofReal_norm]
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖iteratedFDeriv ℝ 1 (φ m) z‖
          = ‖weakIteratedFDeriv μ Ω 1 u z +
              (iteratedFDeriv ℝ 1 (φ m) z - weakIteratedFDeriv μ Ω 1 u z)‖ := by
            rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have hRm : ∫⁻ z in Ω, rieszKernel (x - z) * ‖fderiv ℝ (φ m) z‖ₑ ∂μ ≤ R x + V m x := by
      calc _ ≤ ∫⁻ z in Ω, (rieszKernel (x - z) * Du z + rieszKernel (x - z) * δ m z) ∂μ :=
            lintegral_mono fun z ↦ by rw [← mul_add]; exact mul_le_mul_right (hfd z) _
        _ = _ := lintegral_add_left' ((hkm x).aemeasurable.mul hDu) _
    have havg : ‖⨍ y in S, φ m y ∂μ - ⨍ y in S, u y ∂μ‖ₑ ≤ a m := by
      have hsub : ⨍ y in S, φ m y ∂μ - ⨍ y in S, u y ∂μ = ⨍ y in S, (φ m y - u y) ∂μ := by
        simp only [setAverage_eq, ← smul_sub, integral_sub (hφi m).integrableOn huS]
      rw [hsub]
      exact (enorm_setAverage_le _ S).trans
        (mul_le_mul_right (lintegral_mono_set hSΩ) _)
    calc L x = ‖(u x - φ m x) + (φ m x - ⨍ y in S, φ m y ∂μ) +
          (⨍ y in S, φ m y ∂μ - ⨍ y in S, u y ∂μ)‖ₑ := by simp only [L]; congr 1; abel
      _ ≤ ‖u x - φ m x‖ₑ + ‖φ m x - ⨍ y in S, φ m y ∂μ‖ₑ +
          ‖⨍ y in S, φ m y ∂μ - ⨍ y in S, u y ∂μ‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)
      _ ≤ e m x + c * (R x + V m x) + a m := by
        refine add_le_add (add_le_add (by rw [eNorm_sub_rev]) (hA.trans ?_)) havg
        exact mul_le_mul_right hRm _
      _ = e m x + a m + c * (R x + V m x) := add_right_comm _ _ _
  -- the integrated bound
  have hV : ∀ m, ∫⁻ x in Ω, V m x ∂μ ≤ K * μ Ω ^ (1 / (n : ℝ)) * ∫⁻ z in Ω, δ m z ∂μ := by
    intro m
    have hprod : AEMeasurable (Function.uncurry fun x z ↦ rieszKernel (x - z) * δ m z)
        (ν.prod ν) :=
      (measurable_rieszKernel.comp measurable_sub).aemeasurable.mul
        ((hδm m).comp_snd (μ := ν))
    simp only [V]
    rw [lintegral_lintegral_swap hprod]
    calc ∫⁻ z in Ω, ∫⁻ x in Ω, rieszKernel (x - z) * δ m z ∂μ ∂μ
        = ∫⁻ z in Ω, (∫⁻ x in Ω, rieszKernel (z - x) ∂μ) * δ m z ∂μ := by
          refine lintegral_congr fun z ↦ ?_
          simp_rw [rieszKernel_sub_comm _ z]
          exact lintegral_mul_const _ (hkm z)
      _ ≤ ∫⁻ z in Ω, (K * μ Ω ^ (1 / (n : ℝ))) * δ m z ∂μ :=
          lintegral_mono fun z ↦ mul_le_mul_left (hK z Ω) _
      _ = _ := lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩt))
  have hbound : ∀ m, ∫⁻ x in Ω, (L x - c * R x) ∂μ ≤ ∫⁻ x in Ω, e m x ∂μ + a m * μ Ω +
      c * (K * μ Ω ^ (1 / (n : ℝ)) * ∫⁻ z in Ω, δ m z ∂μ) := by
    intro m
    have hem : AEMeasurable (e m) ν :=
      ((φ m).continuous.aestronglyMeasurable.sub hu.memLp.aestronglyMeasurable).eNorm
    calc ∫⁻ x in Ω, (L x - c * R x) ∂μ ≤ ∫⁻ x in Ω, (e m x + a m + c * V m x) ∂μ := by
          refine setLIntegral_mono' Ω.isOpen.measurableSet fun x hx ↦ ?_
          rw [tsub_le_iff_right]
          refine (hpt m x hx).trans (le_of_eq ?_)
          ring
      _ = ∫⁻ x in Ω, e m x ∂μ + a m * μ Ω + c * ∫⁻ x in Ω, V m x ∂μ := by
          rw [lintegral_add_left' (f := fun x ↦ e m x + a m) (hem.add aemeasurable_const),
            lintegral_add_left' (f := e m) hem, setLIntegral_const,
            lintegral_const_mul' _ _ hc]
      _ ≤ _ := by gcongr; exact hV m
  -- passing to the limit
  have hlim : Tendsto (fun m ↦ ∫⁻ x in Ω, e m x ∂μ + a m * μ Ω +
      c * (K * μ Ω ^ (1 / (n : ℝ)) * ∫⁻ z in Ω, δ m z ∂μ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ a m * μ Ω) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.const_mul he (Or.inr (ENNReal.inv_ne_top.2 hS0))) (Or.inr hΩt)
    have h2 : Tendsto (fun m ↦ c * (K * μ Ω ^ (1 / (n : ℝ)) * ∫⁻ z in Ω, δ m z ∂μ)) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hδ (Or.inr
        (ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩt)))) (Or.inr hc)
    simpa using (he.add h1).add h2
  have h0 : ∫⁻ x in Ω, (L x - c * R x) ∂μ = 0 :=
    le_antisymm (ge_of_tendsto' hlim hbound) bot_le
  have hmeas : AEMeasurable (fun x ↦ L x - c * R x) ν :=
    ((hu.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm).sub
      ((measurable_lintegral_rieszKernel_mul hDu).const_mul c).aemeasurable
  filter_upwards [(lintegral_eq_zero_iff' hmeas).1 h0] with x hx
  exact tsub_eq_zero_iff_le.1 hx

end PDEResLib
