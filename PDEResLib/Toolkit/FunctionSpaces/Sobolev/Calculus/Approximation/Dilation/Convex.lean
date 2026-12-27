import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Smoothing
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# Dilations of Sobolev functions on convex sets

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space, `c ∈ E` and `0 < a ≤ 1`. The homothety `x ↦ c + a • (x - c)` contracts towards `c`.
This file proves the quantitative estimate behind the extension-free Rellich–Kondrachov theorem on
convex sets (`Sobolev/Compactness/Convex.lean`): if `Ω` is open, convex, contains `c` and
lies in `closedBall c R`, then every `f ∈ W^{1,p}(Ω; F)` satisfies, for `1 ≤ p < ∞`,
`‖f - f (c + a • (· - c))‖_{Lᵖ(Ω)} ≤ R (1 - a) a^{-n/p} ‖Df‖_{Lᵖ(Ω)}`, `n = dim E`.

## Main results

* `PDEResLib.eLpNorm_sub_comp_homothety_le_of_contDiffOn`: the estimate for `C¹` functions on an
  open set `A` which is star-shaped with respect to `c` along `[a, 1]`.
* `PDEResLib.MemWkp.eLpNorm_sub_comp_homothety_le_of_subset`: the estimate for
  `f ∈ W^{1,p}(Ω; F)` on an open star-shaped piece `A` of a compact subset of `Ω`.
* `PDEResLib.MemWkp.eLpNorm_sub_comp_homothety_le`: **the dilation estimate** for
  `f ∈ W^{1,p}(Ω; F)` on a convex open set `Ω ∋ c` contained in `closedBall c R`.

## Implementation notes

* For smooth `ψ`, `ψ x - ψ (c + a (x - c))` is the integral of `Dψ` along the segment from
  `c + a (x - c)` to `x`; Jensen's inequality, Tonelli and the change of variables under the
  homotheties `x ↦ c + s (x - c)`, `a ≤ s ≤ 1` (`PDEResLib.lintegral_comp_homothety`, in
  `Sobolev/Calculus/ChangeOfVariables/Linear.lean`), give the bound.
* No smooth approximation of `f` up to `∂Ω` is available (Meyers–Serrin is not used). Instead
  `Ω` is exhausted by the sets `A_s = c + s (Ω - c)`, `s ↑ 1`, whose closures are compact subsets of
  `Ω` by convexity; on `A_s` the mollifications of `f` converge in `W^{1,p}`, and the estimate on
  `Ω` follows by monotone convergence (`PDEResLib.eLpNorm_restrict_iUnion_le`,
  `Sobolev/Basic/Lp.lean`).
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The dilation estimate for `C¹` functions -/

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Dilation estimate for `C¹` functions**: let `A` be open, `‖x - c‖ ≤ R` on `A`, `0 < a ≤ 1`,
and `A` star-shaped with respect to `c` along `[a, 1]` (`c + t (x - c) ∈ A` for `x ∈ A`,
`a ≤ t ≤ 1`). For `ψ ∈ C¹(A; F)` and `1 ≤ p < ∞`,
`‖ψ - ψ (c + a • (· - c))‖_{Lᵖ(A)} ≤ R (1 - a) (a⁻ⁿ)^{1/p} ‖Dψ‖_{Lᵖ(A)}`, `n = dim E`. -/
theorem eLpNorm_sub_comp_homothety_le_of_contDiffOn {A : Set E} (hA : IsOpen A) (c : E) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hstar : ∀ x ∈ A, ∀ t ∈ Icc a 1, c + t • (x - c) ∈ A) {R : ℝ}
    (hR : ∀ x ∈ A, ‖x - c‖ ≤ R) {ψ : E → F} (hψ : ContDiffOn ℝ 1 ψ A) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    eLpNorm (fun x => ψ x - ψ (c + a • (x - c))) p (μ.restrict A) ≤
      ENNReal.ofReal (R * (1 - a)) * ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ ^ (1 / p.toReal) *
        eLpNorm (fderiv ℝ ψ) p (μ.restrict A) := by
  set n := finrank ℝ E
  set q := p.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 1 ≤ q := by simpa using ENNReal.toReal_mono hp hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hAm : MeasurableSet A := hA.measurableSet
  set G : E → ℝ≥0∞ := A.indicator fun y => ‖fderiv ℝ ψ y‖ₑ with hG_def
  have hG : Measurable G := (measurable_fderiv ℝ ψ).enorm.indicator hAm
  set I : Set ℝ := Icc 0 1
  have hI1 : ∫⁻ _s in I, (1 : ℝ≥0∞) = 1 := by simp [I]
  set σ : ℝ → ℝ := fun s => 1 - s * (1 - a) with hσ_def
  have hσ : ∀ s ∈ I, σ s ∈ Icc a 1 := fun s hs => by
    simp only [σ, mem_Icc]
    constructor <;> nlinarith [hs.1, hs.2]
  have hpath : ∀ x : E, ∀ s : ℝ, x - s • ((1 - a) • (x - c)) = c + σ s • (x - c) := by
    intro x s
    simp only [σ]
    module
  -- the pointwise bound along the segment from `c + a (x - c)` to `x`
  have hpt : ∀ x ∈ A, ‖ψ x - ψ (c + a • (x - c))‖ₑ ≤
      ENNReal.ofReal (R * (1 - a)) * ∫⁻ s in I, G (c + σ s • (x - c)) := by
    intro x hx
    have hseg : ∀ s ∈ I, x - s • ((1 - a) • (x - c)) ∈ A := fun s hs => by
      rw [hpath]
      exact hstar x hx _ (hσ s hs)
    have h := enorm_sub_le_lintegral_enorm_fderiv hA hψ hseg
    have hend : x - (1 - a) • (x - c) = c + a • (x - c) := by module
    rw [hend, enorm_sub_rev] at h
    refine h.trans ?_
    gcongr ?_ * ?_
    · rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [hR x hx])
    · refine le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_)
      have hm := hseg s hs
      rw [hpath] at hm
      simp only [hG_def]
      rw [indicator_of_mem hm, hpath]
  -- after Jensen's inequality
  have hpt' : ∀ x ∈ A, ‖ψ x - ψ (c + a • (x - c))‖ₑ ^ q ≤
      ENNReal.ofReal (R * (1 - a)) ^ q * ∫⁻ s in I, G (c + σ s • (x - c)) ^ q := by
    intro x hx
    calc ‖ψ x - ψ (c + a • (x - c))‖ₑ ^ q
        ≤ (ENNReal.ofReal (R * (1 - a)) * ∫⁻ s in I, G (c + σ s • (x - c))) ^ q :=
          ENNReal.rpow_le_rpow (hpt x hx) hq0.le
      _ = ENNReal.ofReal (R * (1 - a)) ^ q * (∫⁻ s in I, G (c + σ s • (x - c))) ^ q :=
          ENNReal.mul_rpow_of_nonneg _ _ hq0.le
      _ ≤ ENNReal.ofReal (R * (1 - a)) ^ q * ∫⁻ s in I, G (c + σ s • (x - c)) ^ q := by
          gcongr
          have h := lintegral_mul_rpow_le (μ := volume.restrict I)
            (w := fun _ => 1) (h := fun s => G (c + σ s • (x - c))) measurable_const
            (hG.comp (measurable_const.add ((measurable_const.sub (measurable_id.mul
              measurable_const)).smul measurable_const))) hI1 hq
          simpa only [one_mul] using h
  have hGm : Measurable fun z : E × ℝ => G (c + σ z.2 • (z.1 - c)) ^ q :=
    (hG.comp (measurable_const.add ((measurable_const.sub (measurable_snd.mul
      measurable_const)).smul (measurable_fst.sub measurable_const)))).pow_const q
  -- integration in `x`
  have hlin : ∫⁻ x in A, ‖ψ x - ψ (c + a • (x - c))‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal (R * (1 - a)) ^ q * ENNReal.ofReal (a ^ n)⁻¹ *
        ∫⁻ y in A, ‖fderiv ℝ ψ y‖ₑ ^ q ∂μ := by
    calc ∫⁻ x in A, ‖ψ x - ψ (c + a • (x - c))‖ₑ ^ q ∂μ
        ≤ ∫⁻ x in A, ENNReal.ofReal (R * (1 - a)) ^ q *
            (∫⁻ s in I, G (c + σ s • (x - c)) ^ q) ∂μ := setLIntegral_mono' hAm hpt'
      _ ≤ ∫⁻ x, ENNReal.ofReal (R * (1 - a)) ^ q * (∫⁻ s in I, G (c + σ s • (x - c)) ^ q) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (R * (1 - a)) ^ q *
            ∫⁻ s in I, ∫⁻ x, G (c + σ s • (x - c)) ^ q ∂μ := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le
            ENNReal.ofReal_ne_top), lintegral_lintegral_swap hGm.aemeasurable]
      _ ≤ ENNReal.ofReal (R * (1 - a)) ^ q *
            ∫⁻ _s in I, ENNReal.ofReal (a ^ n)⁻¹ * ∫⁻ y, G y ^ q ∂μ := by
          gcongr _ * ?_
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
          have hσs := hσ s hs
          have hσ0 : 0 < σ s := ha0.trans_le hσs.1
          rw [lintegral_comp_homothety (μ := μ) c hσ0.ne' (fun y => G y ^ q)]
          gcongr
          rw [abs_of_pos (pow_pos hσ0 n)]
          exact pow_le_pow_left₀ ha0.le hσs.1 n
      _ = ENNReal.ofReal (R * (1 - a)) ^ q * ENNReal.ofReal (a ^ n)⁻¹ *
            ∫⁻ y in A, ‖fderiv ℝ ψ y‖ₑ ^ q ∂μ := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
            mul_assoc, ← lintegral_indicator hAm]
          congr 2
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ A
          · simp [hG_def, hy]
          · simp [hG_def, hy, ENNReal.zero_rpow_of_pos hq0]
  have hT : Continuous (fun x : E => c + a • (x - c)) :=
    continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const))
  have hmaps : MapsTo (fun x : E => c + a • (x - c)) A A :=
    fun x hx => hstar x hx a ⟨le_rfl, ha1⟩
  have hf : AEStronglyMeasurable (fun x => ψ x - ψ (c + a • (x - c))) (μ.restrict A) :=
    (hψ.continuousOn.sub (hψ.continuousOn.comp hT.continuousOn hmaps)).aestronglyMeasurable hAm
  have hd : AEStronglyMeasurable (fderiv ℝ ψ) (μ.restrict A) :=
    (hψ.continuousOn_fderiv_of_isOpen hA le_rfl).aestronglyMeasurable hAm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hd]
  calc (∫⁻ x in A, ‖ψ x - ψ (c + a • (x - c))‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ (ENNReal.ofReal (R * (1 - a)) ^ q * ENNReal.ofReal (a ^ n)⁻¹ *
          ∫⁻ y in A, ‖fderiv ℝ ψ y‖ₑ ^ q ∂μ) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hlin (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

end Smooth

/-! ### The dilation estimate for Sobolev functions -/

section Sobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {f : E → F}

/-- **Dilation estimate on a compactly contained piece**: let `f ∈ W^{1,p}(Ω; F)`,
`1 ≤ p < ∞`, and let `A ⊆ K ⊆ Ω` with `A` open, `K` compact, `‖x - c‖ ≤ R` on `A`, and `A`
star-shaped with respect to `c` along `[a, 1]`, `0 < a ≤ 1`. Then
`‖f - f (c + a • (· - c))‖_{Lᵖ(A)} ≤ R (1 - a) (a⁻ⁿ)^{1/p} ‖Df‖_{Lᵖ(Ω)}`. -/
theorem MemWkp.eLpNorm_sub_comp_homothety_le_of_subset (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {A K : Set E} (hA : IsOpen A) (hK : IsCompact K) (hAK : A ⊆ K)
    (hKΩ : K ⊆ Ω) (c : E) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hstar : ∀ x ∈ A, ∀ t ∈ Icc a 1, c + t • (x - c) ∈ A) {R : ℝ}
    (hR : ∀ x ∈ A, ‖x - c‖ ≤ R) :
    eLpNorm (fun x => f x - f (c + a • (x - c))) p (μ.restrict A) ≤
      ENNReal.ofReal (R * (1 - a)) * ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ ^ (1 / p.toReal) *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hAm : MeasurableSet A := hA.measurableSet
  have hAΩ : A ⊆ Ω := hAK.trans hKΩ
  set C : ℝ≥0∞ := ENNReal.ofReal (R * (1 - a)) * ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ ^
    (1 / p.toReal)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  set c' : ℝ≥0∞ := ENNReal.ofReal |a ^ finrank ℝ E|⁻¹ ^ (1 / p.toReal)
  have hc' : c' ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  set D := eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)
  set φ : ℕ → ContDiffBump (0 : E) := fun j => bumpOfRadius E (1 / ((j : ℝ) + 1))
  have hφ : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  set ψ : ℕ → E → F := fun j => (φ j).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  have hloc : LocallyIntegrableOn f Ω μ := locallyIntegrableOn_of_memLp_restrict hf.memLp hp1
  have hTA : ∀ x ∈ A, c + a • (x - c) ∈ A := fun x hx => hstar x hx a ⟨le_rfl, ha1⟩
  have hTc : Continuous fun x : E => c + a • (x - c) :=
    continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const))
  -- convergence of the mollifications on `K`
  have hα := tendsto_eLpNorm_restrict_normed_convolution_sub (μ := μ) hK hKΩ hφ hp1 hp hf.memLp
  have hβ := hf.tendsto_eLpNorm_restrict_iteratedFDeriv_normed_convolution_sub hp1 hp hK hKΩ hφ
    le_rfl
  -- the bound along the mollifications
  have hbound : ∀ᶠ j in atTop, eLpNorm (fun x => f x - f (c + a • (x - c))) p (μ.restrict A) ≤
      eLpNorm (ψ j - f) p (μ.restrict K) +
        C * (eLpNorm (fun x => iteratedFDeriv ℝ 1 (ψ j) x - weakIteratedFDeriv μ Ω 1 f x) p
          (μ.restrict K) + D) + c' * eLpNorm (ψ j - f) p (μ.restrict K) := by
    filter_upwards [hφ.eventually (hK.eventually_subset_shrinkOpens hKΩ)] with j hj
    have hψ : ContDiffOn ℝ 1 (ψ j) A :=
      ((contDiffOn_normed_convolution (φ j) hloc).of_le
        (by exact_mod_cast le_top)).mono (hAK.trans hj)
    have hψc : ContinuousOn (ψ j) A := hψ.continuousOn
    have hψTc : ContinuousOn (fun x => ψ j (c + a • (x - c))) A :=
      hψc.comp hTc.continuousOn hTA
    have hfA : AEStronglyMeasurable f (μ.restrict A) :=
      hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hAΩ le_rfl)
    have hfT : AEStronglyMeasurable (fun x => f (c + a • (x - c))) (μ.restrict A) :=
      AEStronglyMeasurable.comp_homothety Ω.isOpen.measurableSet hf.aestronglyMeasurable c
        ha0.ne' fun x hx => hAΩ (hTA x hx)
    have hdecomp : (fun x => f x - f (c + a • (x - c))) =
        ((fun x => f x - ψ j x) + fun x => ψ j x - ψ j (c + a • (x - c))) +
          fun x => ψ j (c + a • (x - c)) - f (c + a • (x - c)) := by
      funext x
      simp only [Pi.add_apply]
      abel
    have hKA : eLpNorm (ψ j - f) p (μ.restrict A) ≤ eLpNorm (ψ j - f) p (μ.restrict K) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hAK le_rfl)
    rw [hdecomp]
    refine (eLpNorm_add_le hp1).trans
      (add_le_add ((eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)) ?_)
    · -- the difference `f - ψ j`
      rw [← eLpNorm_neg]
      refine le_of_eq_of_le ?_ hKA
      congr 1
      funext x
      simp
    · -- the smooth dilation estimate
      refine (eLpNorm_sub_comp_homothety_le_of_contDiffOn hA c ha0 ha1 hstar hR hψ hp1
        hp).trans ?_
      gcongr
      have hD := (hf.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
      have hd := hψ.continuousOn_fderiv_of_isOpen hA le_rfl
      have hD1 : ContinuousOn (iteratedFDeriv ℝ 1 (ψ j)) A := by
        have h1 : iteratedFDeriv ℝ 1 (ψ j) = fun x =>
            (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ (ψ j) x) := by
          ext x m
          simp
        rw [h1]
        exact (continuousMultilinearCurryFin1 ℝ E F).symm.continuous.comp_continuousOn hd
      calc eLpNorm (fderiv ℝ (ψ j)) p (μ.restrict A)
          = eLpNorm (iteratedFDeriv ℝ 1 (ψ j)) p (μ.restrict A) :=
            eLpNorm_congr_norm_ae (hd.aestronglyMeasurable hAm)
              (hD1.aestronglyMeasurable hAm)
              (Eventually.of_forall fun x => (norm_iteratedFDeriv_one _).symm)
        _ ≤ eLpNorm (iteratedFDeriv ℝ 1 (ψ j) - weakIteratedFDeriv μ Ω 1 f) p (μ.restrict A) +
              eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict A) :=
            eLpNorm_le_eLpNorm_sub_add (hD1.aestronglyMeasurable hAm)
              (hD.mono_measure (Measure.restrict_mono hAΩ le_rfl)) hp1
        _ ≤ _ := by
            gcongr
            · exact eLpNorm_mono_measure _ (Measure.restrict_mono hAK le_rfl)
            · exact eLpNorm_mono_measure _ (Measure.restrict_mono hAΩ le_rfl)
    · -- the dilated difference
      have hm : AEStronglyMeasurable (fun x => ψ j (c + a • (x - c)) - f (c + a • (x - c)))
          (μ.restrict A) := (hψTc.aestronglyMeasurable hAm).sub hfT
      rw [← eLpNormWithoutMeasurability_eq hm]
      refine (eLpNorm_comp_homothety_le (μ := μ) c ha0.ne' hp0 hp hAm hAm hTA (ψ j - f)).trans ?_
      rw [eLpNormWithoutMeasurability_eq ((hψc.aestronglyMeasurable hAm).sub hfA)]
      gcongr
  have hlim : Tendsto (fun j => eLpNorm (ψ j - f) p (μ.restrict K) +
      C * (eLpNorm (fun x => iteratedFDeriv ℝ 1 (ψ j) x - weakIteratedFDeriv μ Ω 1 f x) p
        (μ.restrict K) + D) + c' * eLpNorm (ψ j - f) p (μ.restrict K)) atTop
      (𝓝 (0 + C * (0 + D) + c' * 0)) :=
    (hα.add (ENNReal.Tendsto.const_mul (hβ.add tendsto_const_nhds) (Or.inr hC))).add
      (ENNReal.Tendsto.const_mul hα (Or.inr hc'))
  rw [zero_add, zero_add, mul_zero, add_zero] at hlim
  exact ge_of_tendsto hlim hbound

/-- **Dilation estimate on convex sets**: let `Ω` be open and convex, `c ∈ Ω`, `‖x - c‖ ≤ R` on `Ω`
and `0 < a ≤ 1`. Every `f ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞`, satisfies
`‖f - f (c + a • (· - c))‖_{Lᵖ(Ω)} ≤ R (1 - a) (a⁻ⁿ)^{1/p} ‖Df‖_{Lᵖ(Ω)}`, `n = dim E`. -/
theorem MemWkp.eLpNorm_sub_comp_homothety_le (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E)) {c : E} (hc : c ∈ Ω) {R : ℝ}
    (hR : ∀ x ∈ Ω, ‖x - c‖ ≤ R) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    eLpNorm (fun x => f x - f (c + a • (x - c))) p (μ.restrict Ω) ≤
      ENNReal.ofReal (R * (1 - a)) * ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ ^ (1 / p.toReal) *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hΩb : Bornology.IsBounded (Ω : Set E) :=
    isBounded_closedBall.subset fun x hx => by simpa [dist_eq_norm] using hR x hx
  have hcint : c ∈ interior (Ω : Set E) := by rwa [Ω.isOpen.interior_eq]
  -- the exhaustion `A k = c + s k (Ω - c)`, `s k = 1 - 1 / (k + 2) ↑ 1`
  set s : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2) with hs_def
  have hs0 : ∀ k, 0 < s k := fun k => by
    have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    simp only [s]; linarith
  have hs1 : ∀ k, s k < 1 := fun k => by
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    simp only [s]
    linarith
  have hsmono : Monotone s := fun k l hkl => by
    simp only [s]
    gcongr
  set A : ℕ → Set E := fun k => (fun x => c + (s k)⁻¹ • (x - c)) ⁻¹' Ω with hA_def
  have hAcont : ∀ k, Continuous fun x : E => c + (s k)⁻¹ • (x - c) := fun k =>
    continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const))
  have hAo : ∀ k, IsOpen (A k) := fun k => Ω.isOpen.preimage (hAcont k)
  -- the point `x ∈ A k` is `c + s k (y - c)` with `y ∈ Ω`
  have hxy : ∀ k x, x = c + s k • ((c + (s k)⁻¹ • (x - c)) - c) := fun k x => by
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (hs0 k).ne', one_smul,
      add_sub_cancel]
  have hseg : ∀ y ∈ (Ω : Set E), ∀ t ∈ Icc (0 : ℝ) 1, c + t • (y - c) ∈ (Ω : Set E) :=
    fun y hy t ht => hΩc.add_smul_sub_mem hc hy ht
  have hAΩ : ∀ k, A k ⊆ Ω := fun k x hx => by
    rw [hxy k x]
    exact hseg _ hx (s k) ⟨(hs0 k).le, (hs1 k).le⟩
  have hstar : ∀ k, ∀ x ∈ A k, ∀ t ∈ Icc a 1, c + t • (x - c) ∈ A k := by
    intro k x hx t ht
    show c + (s k)⁻¹ • ((c + t • (x - c)) - c) ∈ (Ω : Set E)
    rw [add_sub_cancel_left, smul_comm, ← add_sub_cancel_left c ((s k)⁻¹ • (x - c))]
    exact hseg _ hx t ⟨ha0.le.trans ht.1, ht.2⟩
  have hAmono : Monotone A := by
    intro k l hkl x hx
    show c + (s l)⁻¹ • (x - c) ∈ (Ω : Set E)
    have h : c + (s l)⁻¹ • (x - c) =
        c + (s k / s l) • ((c + (s k)⁻¹ • (x - c)) - c) := by
      rw [add_sub_cancel_left, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ (hs0 k).ne',
        one_div]
    rw [h]
    exact hseg _ hx _ ⟨(div_pos (hs0 k) (hs0 l)).le, (div_le_one (hs0 l)).2 (hsmono hkl)⟩
  have hAU : (⋃ k, A k) = Ω := by
    refine Subset.antisymm (iUnion_subset hAΩ) fun x hx => ?_
    have hlim : Tendsto (fun k => c + (s k)⁻¹ • (x - c)) atTop (𝓝 (c + (1 : ℝ)⁻¹ • (x - c))) := by
      refine tendsto_const_nhds.add (Tendsto.smul_const (Tendsto.inv₀ ?_ one_ne_zero) _)
      have h : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have h' : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h
      rwa [sub_zero] at h'
    rw [inv_one, one_smul, add_sub_cancel] at hlim
    obtain ⟨k, hk⟩ := (hlim.eventually (Ω.isOpen.mem_nhds hx)).exists
    exact mem_iUnion.2 ⟨k, hk⟩
  -- each `A k` lies in the compact set `c + s k (closure Ω - c) ⊆ Ω`
  have hK : ∀ k, IsCompact ((fun y => c + s k • (y - c)) '' closure (Ω : Set E)) := fun k =>
    hΩb.isCompact_closure.image
      (continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const)))
  have hKΩ : ∀ k, (fun y => c + s k • (y - c)) '' closure (Ω : Set E) ⊆ Ω := by
    rintro k _ ⟨y, hy, rfl⟩
    have h := hΩc.add_smul_sub_mem_interior' hy hcint (t := 1 - s k)
      ⟨by linarith [hs1 k], by linarith [hs0 k]⟩
    rw [Ω.isOpen.interior_eq] at h
    convert h using 1
    module
  have hAK : ∀ k, A k ⊆ (fun y => c + s k • (y - c)) '' closure (Ω : Set E) := fun k x hx =>
    ⟨_, subset_closure hx, (hxy k x).symm⟩
  have hpiece : ∀ k, eLpNorm (fun x => f x - f (c + a • (x - c))) p (μ.restrict (A k)) ≤
      ENNReal.ofReal (R * (1 - a)) * ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ ^ (1 / p.toReal) *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := fun k =>
    hf.eLpNorm_sub_comp_homothety_le_of_subset hp1 hp (hAo k) (hK k) (hAK k) (hKΩ k) c ha0 ha1
      (hstar k) fun x hx => hR x (hAΩ k hx)
  have hm : AEStronglyMeasurable (fun x => f x - f (c + a • (x - c))) (μ.restrict Ω) :=
    hf.aestronglyMeasurable.sub (AEStronglyMeasurable.comp_homothety Ω.isOpen.measurableSet
      hf.aestronglyMeasurable c ha0.ne' fun x hx => hΩc.add_smul_sub_mem hc hx ⟨ha0.le, ha1⟩)
  rw [← eLpNormWithoutMeasurability_eq hm]
  have h := eLpNorm_restrict_iUnion_le hp0 hp (fun k => (hAo k).measurableSet) hAmono
    (fun k => eLpNormWithoutMeasurability_le.trans (hpiece k))
  rwa [hAU] at h

end Sobolev

end PDEResLib
