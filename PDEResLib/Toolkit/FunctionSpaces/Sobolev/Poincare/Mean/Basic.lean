import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.PotentialEstimate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

/-!
# Poincaré inequalities with the mean over a subset

Let `E` be a real normed space of dimension `n ≥ 1` with an additive Haar measure `μ`, `Ω ⊆ E` an
open convex set of diameter at most `D`, and `S ⊆ Ω` a set of positive measure. For
`u ∈ W^{1,p}(Ω; F)`, `1 ≤ p ≤ ∞` (Gilbarg–Trudinger, Lemmas 7.12, 7.16 and (7.45)):

`‖u - ⨍_S u‖_{Lᵖ(Ω)} ≤ C Dⁿ μ(S)^{-(1 - 1/n)} ‖Du‖_{Lᵖ(Ω)}`,

with the explicit constant `C = 2 (n μ(B(0,1)) + 2) / n`. The constant is explicit in `D` and
`μ(S)`, so it scales correctly (on a ball of radius `r`, `Dⁿ μ(S)^{-(1 - 1/n)} ≲ r` when
`μ(S) ≳ rⁿ`). For Lebesgue measure on `ℝⁿ`, `μ(B(0,1)) = π^{n/2} / Γ(n/2 + 1)`
(`Sobolev/Poincare/Mean/Constants.lean`).

## Main results

* `PDEResLib.MemWkp.eLpNorm_sub_setAverage_le`: **Poincaré with the mean over a subset**.
* `PDEResLib.MemWkp.eLpNorm_le_of_ae_eq_zero`: **Poincaré for functions vanishing on a set of
  positive measure**: `‖u‖_{Lᵖ(Ω)} ≤ C Dⁿ μ(Z)^{-(1 - 1/n)} ‖Du‖_{Lᵖ(Ω)}` if `u = 0` a.e. on `Z`.
* `PDEResLib.MemWkp.eLpNorm_sub_average_le`: **Poincaré–Wirtinger** (`S = Ω`).
* `PDEResLib.exists_eLpNorm_sub_setAverage_le`, `PDEResLib.exists_eLpNorm_le_of_ae_eq_zero`,
  `PDEResLib.exists_eLpNorm_sub_average_le`: the same with a constant `C = C(E, μ)` quantified
  existentially, uniformly in `Ω`, `D`, `S`, `p` and `u`.

The proof combines the potential estimate (`PDEResLib.MemWkp.ae_enorm_sub_setAverage_le`) for the
mean over `Ω` with the Schur test (`PDEResLib.eLpNorm_lintegral_rieszKernel_le`), and bounds the
difference of the means over `Ω` and `S` with the kernel bound on `S`
(`PDEResLib.lintegral_rieszKernel_le`, constant `n μ(B(0,1)) + 1`).

Auxiliary: `PDEResLib.eLpNorm_sub_setAverage_le_of_kernel_bound` (the estimate with the explicit
constant `2 (K + 1) / n` for any kernel-bound constant `K`),
`PDEResLib.lintegral_rieszKernel_le_nnreal`, `PDEResLib.inv_mul_rpow_one_div_eq`,
`PDEResLib.rpow_neg_one_sub_one_div_le`.
-/

open MeasureTheory Set Metric Module Filter TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `a⁻¹ a^{1/n} = a^{-(1 - 1/n)}` for `0 < a < ∞`. -/
theorem inv_mul_rpow_one_div_eq {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞) (n : ℝ) :
    a⁻¹ * a ^ (1 / n) = a ^ (-(1 - 1 / n)) := by
  rw [← ENNReal.rpow_neg_one a, ← ENNReal.rpow_add _ _ ha0 hat]; congr 1; ring

/-- `t ↦ t^{-(1 - 1/n)}` is antitone for `n ≥ 1`. -/
theorem rpow_neg_one_sub_one_div_le {a b : ℝ≥0∞} (hab : a ≤ b) {n : ℝ} (hn : 1 ≤ n) :
    b ^ (-(1 - 1 / n)) ≤ a ^ (-(1 - 1 / n)) := by
  have hs : 0 ≤ 1 - 1 / n := by
    rw [sub_nonneg]; exact div_le_one_of_le₀ hn (by linarith)
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hab hs)

/-- The Poincaré inequality with the mean over a subset `S`, with the constant `2 (K + 1) / n` of
the kernel bound `∫_A |x - z|^{1-n} dz ≤ K μ(A)^{1/n}`. -/
theorem eLpNorm_sub_setAverage_le_of_kernel_bound (hn : 0 < finrank ℝ E) {K : ℝ≥0}
    (hK : ∀ (x : E) (A : Set E), ∫⁻ z in A, rieszKernel (x - z) ∂μ ≤
      K * μ A ^ (1 / (finrank ℝ E : ℝ)))
    {Ω : Opens E} (hconv : Convex ℝ (Ω : Set E)) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D) {S : Set E}
    (hSΩ : S ⊆ Ω) (hS0 : μ S ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → F}
    (hu : MemWkp μ Ω p 1 u) :
    eLpNorm (fun x => u x - ⨍ y in S, u y ∂μ) p (μ.restrict Ω) ≤
      ENNReal.ofReal (2 * (K + 1) / finrank ℝ E * D ^ finrank ℝ E) *
        μ S ^ (-(1 - 1 / (finrank ℝ E : ℝ))) * eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) := by
  set n := finrank ℝ E
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set ν := μ.restrict (Ω : Set E)
  have hb : Bornology.IsBounded (Ω : Set E) :=
    Metric.isBounded_iff.2 ⟨D, fun x hx y hy => by rw [dist_eq_norm]; exact hdiam x hx y hy⟩
  have hΩt : μ Ω ≠ ∞ := hb.measure_lt_top.ne
  have hΩ0 : μ Ω ≠ 0 := fun h => hS0 (measure_mono_null hSΩ h)
  have hSt : μ S ≠ ∞ := ne_top_of_le_ne_top hΩt (measure_mono hSΩ)
  have hν0 : ν ≠ 0 := by rwa [Ne, Measure.restrict_eq_zero]
  have hu1 : MemWkp μ Ω 1 1 u := hu.mono_exponent hp hΩt
  set Du : E → ℝ≥0∞ := fun z => ‖weakFDeriv μ Ω u z‖ₑ
  have hDm := (hu.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have hDu : AEMeasurable Du ν := hDm.eNorm
  set V : E → ℝ≥0∞ := fun x => ∫⁻ z in Ω, rieszKernel (x - z) * Du z ∂μ
  set cD : ℝ≥0∞ := ENNReal.ofReal (D ^ n / n)
  set uΩ := ⨍ y in Ω, u y ∂μ
  set uS := ⨍ y in S, u y ∂μ
  set G := eLpNorm (weakFDeriv μ Ω u) p ν
  have hGDu : eLpNorm Du p ν = G := eLpNorm_eNorm _ hDm
  -- the potential estimate for the mean over `Ω`
  have hpt := hu1.ae_enorm_sub_setAverage_le (μ := μ) hn hconv hD hdiam Ω.isOpen.measurableSet
    subset_rfl hΩ0
  set c : ℝ≥0∞ := (μ Ω)⁻¹ * cD
  have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hΩ0) ENNReal.ofReal_ne_top
  -- term 1: `‖u - u_Ω‖_p ≤ c K μ(Ω)^{1/n} ‖Du‖_p`
  have hT1 : eLpNorm (fun x => u x - uΩ) p ν ≤ c * (K * μ Ω ^ (1 / (n : ℝ))) * G := by
    have h1 : eLpNorm (fun x => u x - uΩ) p ν ≤ c.toNNReal • eLpNorm V p ν :=
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
        (hu.aestronglyMeasurable.sub aestronglyMeasurable_const) (hpt.mono fun x hx => by
        rw [ENNReal.coe_toNNReal hc, enorm_eq_self]; exact hx) p
    have h2 := eLpNorm_lintegral_rieszKernel_le (μ := μ) (W := Ω) (fun x => hK x Ω) hDu hp
    rw [hGDu] at h2
    calc eLpNorm (fun x => u x - uΩ) p ν ≤ c * eLpNorm V p ν := by
          rwa [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal hc] at h1
      _ ≤ c * (K * μ Ω ^ (1 / (n : ℝ)) * G) := mul_le_mul_right h2 _
      _ = _ := (mul_assoc _ _ _).symm
  -- term 2: the difference of the means
  have huS : IntegrableOn u S μ :=
    IntegrableOn.mono_set (memLp_one_iff_integrable.1 hu1.memLp) hSΩ
  have hkm : ∀ x, Measurable fun z : E => rieszKernel (x - z) := fun x =>
    measurable_rieszKernel.comp (measurable_const.sub measurable_id)
  have hVS : ∫⁻ y in S, V y ∂μ ≤ K * μ S ^ (1 / (n : ℝ)) * ∫⁻ z in Ω, Du z ∂μ := by
    have hprod : AEMeasurable (Function.uncurry fun y z => rieszKernel (y - z) * Du z)
        ((μ.restrict S).prod ν) :=
      (measurable_rieszKernel.comp measurable_sub).aemeasurable.mul
        (hDu.comp_snd (μ := μ.restrict S))
    simp only [V]
    rw [lintegral_lintegral_swap hprod]
    calc ∫⁻ z in Ω, ∫⁻ y in S, rieszKernel (y - z) * Du z ∂μ ∂μ
        = ∫⁻ z in Ω, (∫⁻ y in S, rieszKernel (z - y) ∂μ) * Du z ∂μ := by
          refine lintegral_congr fun z => ?_
          simp_rw [rieszKernel_sub_comm _ z]
          exact lintegral_mul_const _ (hkm z)
      _ ≤ ∫⁻ z in Ω, (K * μ S ^ (1 / (n : ℝ))) * Du z ∂μ :=
          lintegral_mono fun z => mul_le_mul_left (hK z S) _
      _ = _ := lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hSt))
  have hL1 : ∫⁻ z in Ω, Du z ∂μ ≤ G * μ Ω ^ (1 - 1 / p.toReal) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hDm
    rw [eLpNorm_one_eq_lintegral_eNorm hDm, Measure.restrict_apply_univ] at h
    simpa using h
  have hμS : (μ S).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hS0, hSt⟩
  have hdiff : ‖uΩ - uS‖ₑ ≤
      (μ S)⁻¹ * (c * (K * μ S ^ (1 / (n : ℝ)) * (G * μ Ω ^ (1 - 1 / p.toReal)))) := by
    haveI : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSt
    have e : uΩ - uS = ⨍ y in S, (uΩ - u y) ∂μ := by
      simp only [uS, setAverage_eq, integral_sub (integrable_const _) huS, setIntegral_const,
        measureReal_def, smul_sub, smul_smul, inv_mul_cancel₀ hμS, one_smul]
    have hint : ∀ᵐ y ∂μ.restrict S, ‖u y - uΩ‖ₑ ≤ c * V y :=
      ae_restrict_of_ae_restrict_of_subset hSΩ hpt
    rw [e]
    calc ‖⨍ y in S, (uΩ - u y) ∂μ‖ₑ ≤ (μ S)⁻¹ * ∫⁻ y in S, ‖uΩ - u y‖ₑ ∂μ :=
          enorm_setAverage_le _ _
      _ ≤ (μ S)⁻¹ * ∫⁻ y in S, c * V y ∂μ :=
          mul_le_mul_right (lintegral_mono_ae (hint.mono fun y hy => by rwa [enorm_sub_rev])) _
      _ = (μ S)⁻¹ * (c * ∫⁻ y in S, V y ∂μ) := by rw [lintegral_const_mul' _ _ hc]
      _ ≤ _ := mul_le_mul_right (mul_le_mul_right (hVS.trans (mul_le_mul_right hL1 _)) _) _
  have hT2 : eLpNorm (fun _ : E => uΩ - uS) p ν ≤
      (μ S)⁻¹ * (c * (K * μ S ^ (1 / (n : ℝ)) * (G * μ Ω ^ (1 - 1 / p.toReal)))) *
        μ Ω ^ (1 / p.toReal) := by
    rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' hν0, Measure.restrict_apply_univ]
    exact mul_le_mul_left hdiff _
  -- combining the two terms
  have htri : eLpNorm (fun x => u x - uS) p ν ≤
      eLpNorm (fun x => u x - uΩ) p ν + eLpNorm (fun _ : E => uΩ - uS) p ν := by
    have e : (fun x => u x - uS) = (fun x => u x - uΩ) + fun _ : E => uΩ - uS := by
      ext x; simp
    rw [e]
    exact eLpNorm_add_le (μ := ν) hp
  have hb1 : c * (K * μ Ω ^ (1 / (n : ℝ))) * G ≤
      cD * K * μ S ^ (-(1 - 1 / (n : ℝ))) * G := by
    calc c * (K * μ Ω ^ (1 / (n : ℝ))) * G
        = cD * K * ((μ Ω)⁻¹ * μ Ω ^ (1 / (n : ℝ))) * G := by simp only [c]; ring
      _ ≤ _ := by
        rw [inv_mul_rpow_one_div_eq hΩ0 hΩt]
        exact mul_le_mul_left (mul_le_mul_right
          (rpow_neg_one_sub_one_div_le (measure_mono hSΩ) hn1) _) _
  have hb2 : (μ S)⁻¹ * (c * (K * μ S ^ (1 / (n : ℝ)) * (G * μ Ω ^ (1 - 1 / p.toReal)))) *
      μ Ω ^ (1 / p.toReal) = cD * K * μ S ^ (-(1 - 1 / (n : ℝ))) * G := by
    have hΩ1 : (μ Ω)⁻¹ * (μ Ω ^ (1 - 1 / p.toReal) * μ Ω ^ (1 / p.toReal)) = 1 := by
      rw [← ENNReal.rpow_add _ _ hΩ0 hΩt, sub_add_cancel, ENNReal.rpow_one,
        ENNReal.inv_mul_cancel hΩ0 hΩt]
    calc (μ S)⁻¹ * (c * (K * μ S ^ (1 / (n : ℝ)) * (G * μ Ω ^ (1 - 1 / p.toReal)))) *
          μ Ω ^ (1 / p.toReal)
        = cD * K * ((μ S)⁻¹ * μ S ^ (1 / (n : ℝ))) *
            ((μ Ω)⁻¹ * (μ Ω ^ (1 - 1 / p.toReal) * μ Ω ^ (1 / p.toReal))) * G := by
          simp only [c]; ring
      _ = _ := by rw [hΩ1, inv_mul_rpow_one_div_eq hS0 hSt, mul_one]
  have hconst : 2 * (cD * K) ≤ ENNReal.ofReal (2 * (K + 1) / n * D ^ n) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hDn : 0 ≤ D ^ n := pow_nonneg hD.le n
    have hK0 : (0 : ℝ) ≤ K := K.2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hnR.le
    nlinarith
  calc eLpNorm (fun x => u x - uS) p ν
      ≤ cD * K * μ S ^ (-(1 - 1 / (n : ℝ))) * G + cD * K * μ S ^ (-(1 - 1 / (n : ℝ))) * G :=
        htri.trans (add_le_add (hT1.trans hb1) (hT2.trans hb2.le))
    _ = 2 * (cD * K) * μ S ^ (-(1 - 1 / (n : ℝ))) * G := by ring
    _ ≤ _ := mul_le_mul_left (mul_le_mul_left hconst _) _

/-- The kernel bound `PDEResLib.lintegral_rieszKernel_le` with its constant `n μ(B(0,1)) + 1`
written in `ℝ≥0`, as needed by `PDEResLib.eLpNorm_sub_setAverage_le_of_kernel_bound`. -/
theorem lintegral_rieszKernel_le_nnreal (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) (x : E) (A : Set E) :
    ∫⁻ z in A, rieszKernel (x - z) ∂μ ≤
      ((finrank ℝ E * (μ (ball (0 : E) 1)).toNNReal + 1 : ℝ≥0) : ℝ≥0∞) *
        μ A ^ (1 / (finrank ℝ E : ℝ)) := by
  simpa [ENNReal.coe_toNNReal measure_ball_lt_top.ne] using lintegral_rieszKernel_le μ hn x A

/-- **Poincaré inequality with the mean over a subset, explicit constant** (Gilbarg–Trudinger,
(7.45)): for every open convex `Ω` of diameter at most `D`, every `S ⊆ Ω` with `μ(S) > 0`, every
`1 ≤ p ≤ ∞` and every `u ∈ W^{1,p}(Ω; F)`,
`‖u - ⨍_S u‖_{Lᵖ(Ω)} ≤ C Dⁿ μ(S)^{-(1 - 1/n)} ‖Du‖_{Lᵖ(Ω)}` with `C = 2 (n μ(B(0,1)) + 2) / n`.
(`S` need not be measurable.)

For Lebesgue measure on `ℝⁿ`, `μ(B(0,1)) = π^{n/2} / Γ(n/2 + 1)`; this `C` is smaller than the
classical constant `4 (2ⁿ / n) (2 ∫_{B(0,1)} |y|^{1-n} dy + 1)`. -/
theorem MemWkp.eLpNorm_sub_setAverage_le (hn : 0 < finrank ℝ E) {Ω : Opens E}
    (hconv : Convex ℝ (Ω : Set E)) {D : ℝ}
    (hdiam : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D) {S : Set E}
    (hSΩ : S ⊆ Ω) (hS0 : μ S ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → F}
    (hu : MemWkp μ Ω p 1 u) :
    eLpNorm (fun x => u x - ⨍ y in S, u y ∂μ) p (μ.restrict Ω) ≤
      ENNReal.ofReal (2 * (finrank ℝ E * μ.real (ball (0 : E) 1) + 2) / finrank ℝ E *
          D ^ finrank ℝ E) *
        μ S ^ (-(1 - 1 / (finrank ℝ E : ℝ))) * eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hD : 0 < D := by
    by_contra hD
    refine hS0 (measure_mono_null hSΩ (Set.Subsingleton.measure_zero (fun x hx y hy => ?_) μ))
    have := (hdiam x hx y hy).trans (not_lt.1 hD)
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have h := eLpNorm_sub_setAverage_le_of_kernel_bound hn (lintegral_rieszKernel_le_nnreal μ hn)
    hconv hD hdiam hSΩ hS0 hp hu
  have hK : ((finrank ℝ E * (μ (ball (0 : E) 1)).toNNReal + 1 : ℝ≥0) : ℝ) + 1 =
      finrank ℝ E * μ.real (ball (0 : E) 1) + 2 := by
    push_cast; rw [Measure.real]; ring
  rwa [hK] at h

/-- **Poincaré inequality for functions vanishing on a set of positive measure, explicit
constant**: `‖u‖_{Lᵖ(Ω)} ≤ C Dⁿ μ(Z)^{-(1 - 1/n)} ‖Du‖_{Lᵖ(Ω)}`, `C = 2 (n μ(B(0,1)) + 2) / n`,
for every open convex `Ω` of diameter at most `D`, every `Z ⊆ Ω` with `μ(Z) > 0`, `1 ≤ p ≤ ∞` and
`u ∈ W^{1,p}(Ω; F)` with `u = 0` a.e. on `Z`. -/
theorem MemWkp.eLpNorm_le_of_ae_eq_zero (hn : 0 < finrank ℝ E) {Ω : Opens E}
    (hconv : Convex ℝ (Ω : Set E)) {D : ℝ}
    (hdiam : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D) {Z : Set E}
    (hZΩ : Z ⊆ Ω) (hZ0 : μ Z ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → F}
    (hu : MemWkp μ Ω p 1 u) (hu0 : ∀ᵐ x ∂μ.restrict Z, u x = 0) :
    eLpNorm u p (μ.restrict Ω) ≤
      ENNReal.ofReal (2 * (finrank ℝ E * μ.real (ball (0 : E) 1) + 2) / finrank ℝ E *
          D ^ finrank ℝ E) *
        μ Z ^ (-(1 - 1 / (finrank ℝ E : ℝ))) * eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) := by
  have h := hu.eLpNorm_sub_setAverage_le hn hconv hdiam hZΩ hZ0 hp
  rwa [average_congr hu0, average_zero, funext fun x => sub_zero (u x)] at h

/-- **Poincaré–Wirtinger inequality, explicit constant**:
`‖u - ⨍_Ω u‖_{Lᵖ(Ω)} ≤ C Dⁿ μ(Ω)^{-(1 - 1/n)} ‖Du‖_{Lᵖ(Ω)}`, `C = 2 (n μ(B(0,1)) + 2) / n`, for
every nonempty open convex `Ω` of diameter at most `D`, `1 ≤ p ≤ ∞` and `u ∈ W^{1,p}(Ω; F)`. On a
ball of radius `r` (`D = 2r`) the right side is `C 2ⁿ μ(B(0,1))^{-(1 - 1/n)} r ‖Du‖_{Lᵖ}`. -/
theorem MemWkp.eLpNorm_sub_average_le (hn : 0 < finrank ℝ E) {Ω : Opens E}
    (hconv : Convex ℝ (Ω : Set E)) (hne : (Ω : Set E).Nonempty) {D : ℝ}
    (hdiam : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : E → F} (hu : MemWkp μ Ω p 1 u) :
    eLpNorm (fun x => u x - ⨍ y in Ω, u y ∂μ) p (μ.restrict Ω) ≤
      ENNReal.ofReal (2 * (finrank ℝ E * μ.real (ball (0 : E) 1) + 2) / finrank ℝ E *
          D ^ finrank ℝ E) *
        μ Ω ^ (-(1 - 1 / (finrank ℝ E : ℝ))) * eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) :=
  hu.eLpNorm_sub_setAverage_le hn hconv hdiam subset_rfl (Ω.isOpen.measure_ne_zero μ hne) hp

/-- **Poincaré inequality with the mean over a subset** (Gilbarg–Trudinger, (7.45)): there is
`C = C(E, μ) > 0` such that for every open convex `Ω` of diameter at most `D`, every `S ⊆ Ω` with
`μ(S) > 0`, every `1 ≤ p ≤ ∞` and every `u ∈ W^{1,p}(Ω; F)`,
`‖u - ⨍_S u‖_{Lᵖ(Ω)} ≤ C Dⁿ μ(S)^{-(1 - 1/n)} ‖Du‖_{Lᵖ(Ω)}`. (`S` need not be measurable.)
Explicitly `C = 2 (n μ(B(0,1)) + 2) / n` (`PDEResLib.MemWkp.eLpNorm_sub_setAverage_le`). -/
theorem exists_eLpNorm_sub_setAverage_le (μ : Measure E) [μ.IsAddHaarMeasure] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (hn : 0 < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E), Convex ℝ (Ω : Set E) → ∀ D : ℝ,
      (∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D) → ∀ S : Set E, S ⊆ Ω → μ S ≠ 0 →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ u : E → F, MemWkp μ Ω p 1 u →
        eLpNorm (fun x => u x - ⨍ y in S, u y ∂μ) p (μ.restrict Ω) ≤
          ENNReal.ofReal (C * D ^ finrank ℝ E) * μ S ^ (-(1 - 1 / (finrank ℝ E : ℝ))) *
            eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) :=
  ⟨_, by positivity, fun _ hconv _ hdiam _ hSΩ hS0 _ hp _ hu =>
    hu.eLpNorm_sub_setAverage_le hn hconv hdiam hSΩ hS0 hp⟩

/-- **Poincaré inequality for functions vanishing on a set of positive measure**: there is
`C = C(E, μ) > 0` such that `‖u‖_{Lᵖ(Ω)} ≤ C Dⁿ μ(Z)^{-(1 - 1/n)} ‖Du‖_{Lᵖ(Ω)}` for every open
convex `Ω` of diameter at most `D`, every `Z ⊆ Ω` with `μ(Z) > 0`, `1 ≤ p ≤ ∞` and
`u ∈ W^{1,p}(Ω; F)` with `u = 0` a.e. on `Z`. Explicitly `C = 2 (n μ(B(0,1)) + 2) / n`
(`PDEResLib.MemWkp.eLpNorm_le_of_ae_eq_zero`). -/
theorem exists_eLpNorm_le_of_ae_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (hn : 0 < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E), Convex ℝ (Ω : Set E) → ∀ D : ℝ,
      (∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D) → ∀ Z : Set E, Z ⊆ Ω → μ Z ≠ 0 →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ u : E → F, MemWkp μ Ω p 1 u → (∀ᵐ x ∂μ.restrict Z, u x = 0) →
        eLpNorm u p (μ.restrict Ω) ≤
          ENNReal.ofReal (C * D ^ finrank ℝ E) * μ Z ^ (-(1 - 1 / (finrank ℝ E : ℝ))) *
            eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) :=
  ⟨_, by positivity, fun _ hconv _ hdiam _ hZΩ hZ0 _ hp _ hu hu0 =>
    hu.eLpNorm_le_of_ae_eq_zero hn hconv hdiam hZΩ hZ0 hp hu0⟩

/-- **Poincaré–Wirtinger inequality with explicit constant**: there is `C = C(E, μ) > 0` with
`‖u - ⨍_Ω u‖_{Lᵖ(Ω)} ≤ C Dⁿ μ(Ω)^{-(1 - 1/n)} ‖Du‖_{Lᵖ(Ω)}` for every nonempty open convex `Ω` of
diameter at most `D`, `1 ≤ p ≤ ∞` and `u ∈ W^{1,p}(Ω; F)`. Explicitly
`C = 2 (n μ(B(0,1)) + 2) / n` (`PDEResLib.MemWkp.eLpNorm_sub_average_le`). -/
theorem exists_eLpNorm_sub_average_le (μ : Measure E) [μ.IsAddHaarMeasure] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (hn : 0 < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E), Convex ℝ (Ω : Set E) → (Ω : Set E).Nonempty → ∀ D : ℝ,
      (∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ u : E → F, MemWkp μ Ω p 1 u →
        eLpNorm (fun x => u x - ⨍ y in Ω, u y ∂μ) p (μ.restrict Ω) ≤
          ENNReal.ofReal (C * D ^ finrank ℝ E) * μ Ω ^ (-(1 - 1 / (finrank ℝ E : ℝ))) *
            eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) :=
  ⟨_, by positivity, fun _ hconv hne _ hdiam _ hp _ hu =>
    hu.eLpNorm_sub_average_le hn hconv hne hdiam hp⟩

end PDEResLib
