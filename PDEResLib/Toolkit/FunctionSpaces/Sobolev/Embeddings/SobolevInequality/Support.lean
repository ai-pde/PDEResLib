import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.OneDimensional
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

/-!
# The Sobolev inequality on the support

Let `E` be a real normed space of dimension `n ≥ 1` with an additive Haar measure `μ`. For
`1 ≤ p < ∞` there is a constant `S = S(E, μ, p)` such that

`‖w‖_{Lᵖ(Ω)} ≤ S μ(A)^{1/n} ‖Dw‖_{Lᵖ(Ω)}`

for every open `Ω` of finite measure, every `w ∈ W₀^{1,p}(Ω)` and every set `A` outside of which
`w = 0` (Gilbarg–Trudinger (7.44)). More generally
`‖w‖_{Lʳ} ≤ S μ(A)^{1/n + 1/r - 1/p} ‖Dw‖_{Lᵖ}` for `1 ≤ r < ∞` with `1/p - 1/n < 1/r`.
The proof picks `s ≤ p` with `1/s = min 1 (1/r + 1/n)` and an embedding
`W₀^{1,s}(Ω) ⊂ L^q(Ω)`, `1/q = 1/s - 1/n`, with a constant independent of `Ω`
(`q = ∞`, `s = 1` if `n = 1`); `Dw = 0` a.e. on `{w = 0}` (Stampacchia), so Hölder on `A` gives
`‖Dw‖_{L^s} ≤ μ(A)^{1/s - 1/p} ‖Dw‖_{Lᵖ}` and `‖w‖_{Lʳ} ≤ μ(A)^{1/r - 1/q} ‖w‖_{L^q}`.

## Main results

* `PDEResLib.MemWkpZero.mono_exponent`: `W₀^{k,p}(Ω) ⊆ W₀^{k,q}(Ω)` for `q ≤ p` and `μ Ω < ∞`.
* `PDEResLib.eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_eq_zero`: Hölder on the support,
  `‖g‖_{Lᵖ} ≤ ν(A)^{1/p - 1/q} ‖g‖_{L^q}` for `p ≤ q` and `g = 0` off `A`.
* `PDEResLib.exists_eLpNorm_top_le_eLpNorm_fderiv_of_finrank_eq_one` and
  `PDEResLib.exists_eLpNorm_top_le_of_finrank_eq_one`: in dimension one,
  `‖φ‖_∞ ≤ C ‖Dφ‖_{L¹}` on `C¹_c(E; F)`, hence `‖u‖_{L^∞(Ω)} ≤ C ‖Du‖_{L¹(Ω)}` on `W₀^{1,1}(Ω; F)`.
* `PDEResLib.exists_eLpNorm_le_measure_rpow_mul_of_exponents`: **the Sobolev inequality on the
  support** with two exponents.
* `PDEResLib.exists_eLpNorm_le_measure_rpow_mul_of_ae_eq_zero`: the case `r = p`.
-/

open MeasureTheory TopologicalSpace Filter Topology Set Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E}

/-! ### Lowering the exponent in `W₀^{k,p}` -/

omit [μ.IsAddHaarMeasure] in
/-- **Lowering the exponent**: `W₀^{k,p}(Ω) ⊆ W₀^{k,q}(Ω)` for `q ≤ p` if `μ Ω < ∞`. -/
theorem MemWkpZero.mono_exponent {p q : ℝ≥0∞} {k : ℕ} {f : E → F}
    (h : MemWkpZero μ Ω p k f) (hqp : q ≤ p) (hΩ : μ Ω ≠ ∞) : MemWkpZero μ Ω q k f := by
  refine ⟨MemWkp.mono_exponent h.1 hqp hΩ, ?_⟩
  obtain ⟨φ, hφ⟩ := h.2
  refine ⟨φ, fun j hj ↦ ?_⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · have hm (n : ℕ) : AEStronglyMeasurable (fun x ↦
        iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ Ω j f x) (μ.restrict Ω) :=
      ((φ n).contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable.sub
        (h.1.memLp_weakIteratedFDeriv hj).aestronglyMeasurable
    exact tendsto_const_nhds.congr fun n ↦ (eLpNorm_exponent_zero (hm n)).symm
  have hexp : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hp
    · simp
    have hq : q ≠ ∞ := ne_top_of_le_ne_top hp hqp
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (ENNReal.toReal_pos hq0 hq)
      (ENNReal.toReal_mono hp hqp)
  have hν : (μ.restrict Ω) univ ^ (1 / q.toReal - 1 / p.toReal) ≠ ∞ := by
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_ne_top_of_nonneg hexp hΩ
  have hlim := ENNReal.Tendsto.mul_const (hφ j hj) (Or.inr hν)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) fun n ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp ?_
  exact ((φ n).contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    ).aestronglyMeasurable.sub (h.1.memLp_weakIteratedFDeriv hj).aestronglyMeasurable

/-! ### Hölder on the support -/

/-- **Hölder on the support**: if `g = 0` a.e. outside `A` and `p ≤ q`, then
`‖g‖_{Lᵖ(ν)} ≤ ‖g‖_{L^q(ν)} ν(A)^{1/p - 1/q}`. -/
theorem eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_eq_zero {α G : Type*} {m : MeasurableSpace α}
    {ν : Measure α} [NormedAddCommGroup G] {g : α → G} {A : Set α} {p q : ℝ≥0∞}
    (hgA : ∀ᵐ x ∂ν, x ∉ A → g x = 0) (hg : AEStronglyMeasurable g ν) (hpq : p ≤ q) :
    eLpNorm g p ν ≤ eLpNorm g q ν * ν A ^ (1 / p.toReal - 1 / q.toReal) := by
  set A' := toMeasurable ν A
  have hA' : MeasurableSet A' := measurableSet_toMeasurable ν A
  have hind : g =ᵐ[ν] A'.indicator g := by
    filter_upwards [hgA] with x hx
    by_cases hxA : x ∈ A'
    · rw [indicator_of_mem hxA]
    · rw [indicator_of_notMem hxA, hx fun h ↦ hxA (subset_toMeasurable ν A h)]
  rw [eLpNorm_congr_ae hind, eLpNorm_indicator_eq_eLpNorm_restrict hA'.nullMeasurableSet,
    ← measure_toMeasurable A,
    ← Measure.restrict_apply_univ]
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hg.restrict).trans
    (mul_le_mul_left (eLpNorm_mono_measure g Measure.restrict_le_self) _)

/-! ### Dimension one -/

/-- **`W^{1,1} ⊂ L^∞` on test functions in dimension one**: if `dim E = 1`, there is `C` with
`‖φ‖_∞ ≤ C ‖Dφ‖_{L¹}` for every `φ ∈ C¹_c(E; F)`. -/
theorem exists_eLpNorm_top_le_eLpNorm_fderiv_of_finrank_eq_one (μ : Measure E)
    [μ.IsAddHaarMeasure] (hE : finrank ℝ E = 1) :
    ∃ C : ℝ≥0, ∀ φ : E → F, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ ∞ μ ≤ C * eLpNorm (fderiv ℝ φ) 1 μ := by
  let L : ℝ ≃L[ℝ] E :=
    (LinearEquiv.ofFinrankEq ℝ E (by rw [hE, finrank_self])).toContinuousLinearEquiv
  obtain ⟨c, -, hmap⟩ := exists_map_continuousLinearEquiv_eq_smul volume μ L
  refine ⟨‖(L : ℝ →L[ℝ] E)‖₊ * c, fun φ hφ hφc ↦ ?_⟩
  set ψ : ℝ → F := φ ∘ L
  have hψ : ContDiff ℝ 1 ψ := hφ.comp L.contDiff
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph L.toHomeomorph
  have hderiv : ∀ t, ‖deriv ψ t‖ₑ ≤ ‖(L : ℝ →L[ℝ] E)‖₊ * ‖fderiv ℝ φ (L t)‖ₑ := by
    intro t
    have hd : HasDerivAt ψ (fderiv ℝ φ (L t) (L 1)) t :=
      (hφ.differentiable one_ne_zero (L t)).hasFDerivAt.comp_hasDerivAt t
        (L : ℝ →L[ℝ] E).hasFDerivAt.hasDerivAt
    rw [hd.deriv]
    refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
    rw [mul_comm]
    gcongr
    calc ‖L 1‖ₑ = ‖(L : ℝ →L[ℝ] E) 1‖ₑ := rfl
      _ ≤ ‖(L : ℝ →L[ℝ] E)‖ₑ * ‖(1 : ℝ)‖ₑ := ContinuousLinearMap.le_opENorm _ _
      _ = ‖(L : ℝ →L[ℝ] E)‖₊ := by simp [eNorm_eq_nnNorm]
  have hmeas : Measurable fun y ↦ ‖fderiv ℝ φ y‖ₑ :=
    (hφ.continuous_fderiv one_ne_zero).eNorm.measurable
  have hbound : ∀ x, ‖φ x‖ₑ ≤ ‖(L : ℝ →L[ℝ] E)‖₊ * c * ∫⁻ y, ‖fderiv ℝ φ y‖ₑ ∂μ := by
    intro x
    have hx : φ x = ψ (L.symm x) := by simp [ψ]
    calc ‖φ x‖ₑ = ‖ψ (L.symm x)‖ₑ := by rw [hx]
      _ ≤ ∫⁻ t, ‖deriv ψ t‖ₑ := enorm_le_lintegral_enorm_deriv hψ hψc _
      _ ≤ ∫⁻ t, ‖(L : ℝ →L[ℝ] E)‖₊ * ‖fderiv ℝ φ (L t)‖ₑ := lintegral_mono hderiv
      _ = ‖(L : ℝ →L[ℝ] E)‖₊ * ∫⁻ y, ‖fderiv ℝ φ y‖ₑ ∂(volume.map L) := by
        rw [lintegral_map hmeas L.continuous.measurable]
        exact lintegral_const_mul _ (hmeas.comp L.continuous.measurable)
      _ = _ := by rw [hmap, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
  rw [eLpNorm_exponent_top hφ.continuous.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm (hφ.continuous_fderiv one_ne_zero).aestronglyMeasurable]
  exact essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ by simpa [mul_assoc] using hbound x)

/-- **`W₀^{1,1}(Ω) ⊂ L^∞(Ω)` in dimension one**: if `dim E = 1`, there is `C` with
`‖u‖_{L^∞(Ω)} ≤ C ‖Du‖_{L¹(Ω)}` for every open `Ω` and every `u ∈ W₀^{1,1}(Ω; F)`. -/
theorem exists_eLpNorm_top_le_of_finrank_eq_one (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hE : finrank ℝ E = 1) :
    ∃ C : ℝ≥0, ∀ (Ω : Opens E) (u : E → F), MemWkpZero μ Ω 1 1 u →
      eLpNorm u ∞ (μ.restrict Ω) ≤ C * eLpNorm (weakIteratedFDeriv μ Ω 1 u) 1 (μ.restrict Ω) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_top_le_eLpNorm_fderiv_of_finrank_eq_one (F := F) μ hE
  exact ⟨C, fun Ω u hu ↦ hu.eLpNorm_le_of_forall_contDiff le_rfl C hC⟩

/-! ### The Sobolev inequality on the support -/

/-- **The Sobolev inequality on the support, with two exponents**: for `1 ≤ p, r < ∞` with
`1/p - 1/n < 1/r`, `n = dim E ≥ 1`, there is `S` such that
`‖w‖_{Lʳ(Ω)} ≤ S μ(A)^{1/n + 1/r - 1/p} ‖Dw‖_{Lᵖ(Ω)}` for every open `Ω` of finite measure, every
`w ∈ W₀^{1,p}(Ω)` and every set `A` with `w = 0` a.e. on `Ω \ A`. -/
theorem exists_eLpNorm_le_measure_rpow_mul_of_exponents (μ : Measure E) [μ.IsAddHaarMeasure]
    {p r : ℝ≥0} (hp : 1 ≤ p) (hr : 1 ≤ r) (hn : 0 < finrank ℝ E)
    (hpr : 1 / (p : ℝ) - 1 / (finrank ℝ E : ℝ) < 1 / (r : ℝ)) :
    ∃ S : ℝ≥0, ∀ (Ω : Opens E), μ Ω ≠ ∞ → ∀ w : E → ℝ, MemWkpZero μ Ω p 1 w →
      ∀ A : Set E, (∀ᵐ x ∂μ.restrict Ω, x ∉ A → w x = 0) →
      eLpNorm w r (μ.restrict Ω) ≤ S * μ A ^ (1 / (finrank ℝ E : ℝ) + 1 / (r : ℝ) - 1 / (p : ℝ)) *
        eLpNorm (weakIteratedFDeriv μ Ω 1 w) p (μ.restrict Ω) := by
  set n := finrank ℝ E with hn_def
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  -- the exponent `s ≤ p` with `1/s = min 1 (1/r + 1/n)`, and an embedding `W₀^{1,s} ⊂ L^q`
  obtain ⟨s, q, C, hs1, hsp, hrq, hqs, hC⟩ : ∃ (s : ℝ≥0) (q : ℝ≥0∞) (C : ℝ≥0), 1 ≤ s ∧ s ≤ p ∧
      (r : ℝ≥0∞) ≤ q ∧ 1 / q.toReal = 1 / (s : ℝ) - 1 / (n : ℝ) ∧
      ∀ (Ω : Opens E) (w : E → ℝ), MemWkpZero μ Ω s 1 w →
        eLpNorm w q (μ.restrict Ω) ≤ C * eLpNorm (weakIteratedFDeriv μ Ω 1 w) s (μ.restrict Ω) := by
    rcases (Nat.one_le_iff_ne_zero.2 hn.ne').eq_or_lt with hn1 | hn2
    · obtain ⟨C, hC⟩ := exists_eLpNorm_top_le_of_finrank_eq_one μ ℝ hn1.symm
      exact ⟨1, ∞, C, le_rfl, hp, le_top, by simp [← hn1], hC⟩
    · have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      set m : ℝ := min 1 (1 / (r : ℝ) + 1 / (n : ℝ)) with hm
      have hmn : 1 / (n : ℝ) < m := by
        refine lt_min ?_ (by linarith [one_div_pos.2 hr0])
        rw [div_lt_one hn0]
        linarith
      have hm0 : 0 < m := (one_div_pos.2 hn0).trans hmn
      set s : ℝ≥0 := ⟨m⁻¹, by positivity⟩
      have hsm : (s : ℝ) = m⁻¹ := rfl
      have hs1 : 1 ≤ s := by
        rw [← NNReal.coe_le_coe, hsm, NNReal.coe_one]
        exact (one_le_inv₀ hm0).2 (min_le_left _ _)
      have hsn : s < n := by
        rw [← NNReal.coe_lt_coe, hsm]
        have := inv_strictAnti₀ (one_div_pos.2 hn0) hmn
        simpa using this
      have hsp : s ≤ p := by
        rw [← NNReal.coe_le_coe, hsm, inv_le_comm₀ hm0 hp0]
        refine le_min (inv_le_one_of_one_le₀ hpR) ?_
        rw [← one_div]
        linarith
      have hs0 : 0 < s := zero_lt_one.trans_le hs1
      have hinv : ((sobolevConjugate n s : ℝ≥0) : ℝ)⁻¹ = 1 / (s : ℝ) - 1 / (n : ℝ) := by
        rw [inv_sobolevConjugate hs0 hsn, one_div, one_div]
      refine ⟨s, sobolevConjugate n s, SNormLESNormFDerivOfEqConst ℝ μ s, hs1, hsp, ?_, ?_,
        fun Ω w hw ↦ hw.eLpNorm_le_eLpNorm_weakIteratedFDeriv_sobolevConjugate hs1 hsn⟩
      · have hq0 : (0 : ℝ) < sobolevConjugate n s := by
          have : 0 < ((sobolevConjugate n s : ℝ≥0) : ℝ)⁻¹ := by
            rw [hinv, hsm, one_div, inv_inv]
            linarith
          exact inv_pos.1 this
        rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, ← inv_le_inv₀ hq0 hr0, hinv, hsm, one_div,
          inv_inv, ← one_div (r : ℝ)]
        linarith [min_le_right 1 (1 / (r : ℝ) + 1 / (n : ℝ))]
      · rw [ENNReal.coe_toReal, one_div, hinv]
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le one_pos (by exact_mod_cast hs1)
  refine ⟨C, fun Ω hΩ w hw A hA ↦ ?_⟩
  -- `Dw = 0` a.e. off `A`, and Hölder on `A` for `w` and `Dw`
  have hDA : ∀ᵐ x ∂μ.restrict Ω, x ∉ A → weakFDeriv μ Ω w x = 0 := by
    filter_upwards [hA, MemWkp.ae_weakFDeriv_eq_zero_of_eq hw.1 0] with x h1 h2 hx
    exact h2 (h1 hx)
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_eq_zero hA hw.memLp.aestronglyMeasurable hrq
  have h2 := hC Ω w (hw.mono_exponent (ENNReal.coe_le_coe.2 hsp) hΩ)
  have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_eq_zero hDA
    (hw.1.memLp_weakFDeriv le_rfl).aestronglyMeasurable (ENNReal.coe_le_coe.2 hsp)
  simp_rw [eLpNorm_weakFDeriv] at h3
  simp only [ENNReal.coe_toReal] at h1 h3
  set ν := μ.restrict Ω
  have hrq' : 0 ≤ 1 / (r : ℝ) - 1 / q.toReal := by
    rcases eq_or_ne q ∞ with rfl | hq
    · simp
    · exact sub_nonneg.2 (one_div_le_one_div_of_le hr0 (by simpa using ENNReal.toReal_mono hq hrq))
  have hsp' : 0 ≤ 1 / (s : ℝ) - 1 / (p : ℝ) :=
    sub_nonneg.2 (one_div_le_one_div_of_le hs0 (by exact_mod_cast hsp))
  have hsum : ν A ^ (1 / (r : ℝ) - 1 / q.toReal) * ν A ^ (1 / (s : ℝ) - 1 / (p : ℝ)) =
      ν A ^ (1 / (n : ℝ) + 1 / (r : ℝ) - 1 / (p : ℝ)) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hrq' hsp', hqs]
    congr 1
    ring
  calc eLpNorm w r ν
      ≤ C * (eLpNorm (weakIteratedFDeriv μ Ω 1 w) p ν * ν A ^ (1 / (s : ℝ) - 1 / (p : ℝ))) *
          ν A ^ (1 / (r : ℝ) - 1 / q.toReal) :=
        h1.trans (mul_le_mul_left (h2.trans (mul_le_mul_right h3 _)) _)
    _ = C * ν A ^ (1 / (n : ℝ) + 1 / (r : ℝ) - 1 / (p : ℝ)) *
          eLpNorm (weakIteratedFDeriv μ Ω 1 w) p ν := by
        rw [← hsum]; ring
    _ ≤ _ := mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow
        (Measure.restrict_le_self A) (by linarith)) _) _

/-- **The Sobolev inequality on the support** (Gilbarg–Trudinger (7.44)): for `1 ≤ p < ∞` and
`n = dim E ≥ 1` there is `S` such that `‖w‖_{Lᵖ(Ω)} ≤ S μ(A)^{1/n} ‖Dw‖_{Lᵖ(Ω)}` for every open
`Ω` of finite measure, every `w ∈ W₀^{1,p}(Ω)` and every set `A` with `w = 0` a.e. on `Ω \ A`. -/
theorem exists_eLpNorm_le_measure_rpow_mul_of_ae_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0} (hp : 1 ≤ p) (hn : 0 < finrank ℝ E) :
    ∃ S : ℝ≥0, ∀ (Ω : Opens E), μ Ω ≠ ∞ → ∀ w : E → ℝ, MemWkpZero μ Ω p 1 w →
      ∀ A : Set E, (∀ᵐ x ∂μ.restrict Ω, x ∉ A → w x = 0) →
      eLpNorm w p (μ.restrict Ω) ≤ S * μ A ^ (1 / (finrank ℝ E : ℝ)) *
        eLpNorm (weakIteratedFDeriv μ Ω 1 w) p (μ.restrict Ω) := by
  have hnR : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  obtain ⟨S, hS⟩ := exists_eLpNorm_le_measure_rpow_mul_of_exponents μ hp hp hn
    (by linarith [one_div_pos.2 hnR])
  exact ⟨S, fun Ω hΩ w hw A hA ↦ by simpa only [add_sub_cancel_right] using hS Ω hΩ w hw A hA⟩

end PDEResLib
