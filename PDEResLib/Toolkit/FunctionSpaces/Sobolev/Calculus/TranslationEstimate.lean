import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Smoothing
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Homogeneous

/-!
# The translation estimate for `W^{1,p}`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space, `Ω : Opens E` and `1 ≤ p < ∞`. If the segment `[x, x + h]` lies in `Ω` for every
`x ∈ A`, then every `f ∈ W^{1,p}(Ω; F)` satisfies
`‖f (· + h) - f‖_{Lᵖ(A)} ≤ ‖h‖ ‖Df‖_{Lᵖ(Ω)}` (operator norm of `Df`).

## Main results

* `PDEResLib.isOpen_setOf_forall_add_smul_mem`: `{x | [x, x + h] ⊆ U}` is open for open `U`.
* `PDEResLib.lintegral_sub_comp_add_rpow_le_of_contDiffOn`,
  `PDEResLib.eLpNorm_sub_comp_add_le_of_contDiffOn`: the estimate for `C¹` functions on an open
  set `V` containing the segments, `∫_A ‖ψ (x + h) - ψ x‖^q ≤ ‖h‖^q ∫_V ‖Dψ‖^q`.
* `MemWkp.eLpNorm_sub_comp_add_le_of_subset`: the estimate when the segments lie in an open set
  `V` contained in a compact subset of `Ω`.
* `MemWkp.eLpNorm_sub_comp_add_le`: **the translation estimate** for `f ∈ W^{1,p}(Ω; F)`, for any
  open `Ω` (not necessarily bounded) and any set `A` (not necessarily measurable);
  `MemWkp.lintegral_sub_comp_add_rpow_le` and `MemWkp.lintegral_sub_comp_add_sq_le` (`p = 2`): the
  integrated forms.
* Translations of sets, for an invariant `μ` and arbitrary sets:
  `PDEResLib.setLIntegral_comp_add_right_le`, `PDEResLib.setLIntegral_comp_add_left_le`
  (`∫_C F(x + a) ≤ ∫_K F` if `C + a ⊆ K`), `PDEResLib.ae_eq_comp_add_right_restrict`,
  `PDEResLib.eLpNorm_comp_add_right_restrict_le` and
  `PDEResLib.setLIntegral_enorm_sub_comp_add_congr` (translation differences only depend on the
  a.e. class).
* `WkpSpace.eLpNorm_sub_comp_add_le`: the bundled form
  `‖u (· + h) - u‖_{Lᵖ(A)} ≤ ‖h‖ ‖u‖_{W^{k,p}(Ω)}`, `k ≥ 1` (inner-product space `E`).

## Implementation notes

* For smooth `ψ` this is the segment estimate `PDEResLib.lintegral_enorm_sub_rpow_le_of_segments`
  with the translation invariance of `μ`; `MemWkp.eLpNorm_comp_sub_le_of_contDiffOn` passes it to
  Sobolev functions.
* No smooth approximation up to `∂Ω` is used (no Meyers–Serrin). The open set of admissible
  points is exhausted by the open sets `B n` of points whose segment lies in
  `W n = {‖y‖ < n, infEDist y Ωᶜ > 1 / n}`, whose closure is a compact subset of `Ω`. On `B n` the
  mollifications of `f` converge in `W^{1,p}`, and the estimate on the union follows by monotone
  convergence (`eLpNorm_restrict_iUnion_le`). `infEDist` (rather than `infDist`) handles
  `Ω = E`, where `Ωᶜ = ∅`.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

/-! ### Segments in open sets -/

/-- For an open set `U` and a vector `h`, the set of points `x` whose segment `[x, x + h]` lies in
`U` is open. -/
theorem isOpen_setOf_forall_add_smul_mem {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (h : E) :
    IsOpen {x : E | ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U} := by
  rw [Metric.isOpen_iff]
  intro x hx
  have hK : IsCompact ((fun t : ℝ ↦ x + t • h) '' Icc 0 1) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨ε, hε, hsub⟩ := hK.exists_thickening_subset_open hU (by
    rintro _ ⟨t, ht, rfl⟩
    exact hx t ht)
  refine ⟨ε, hε, fun y hy t ht ↦ hsub ?_⟩
  rw [mem_thickening_iff]
  refine ⟨x + t • h, ⟨t, ht, rfl⟩, ?_⟩
  rwa [dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ### The translation estimate for `C¹` functions -/

section Smooth

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A function a.e. strongly measurable on `Ω` composed with the translation by `h` is a.e. strongly
measurable on every set `A` with `A + h ⊆ Ω`. -/
theorem AEStronglyMeasurable.comp_add_right_restrict [μ.IsAddLeftInvariant]
    {G : Type*} [TopologicalSpace G] {g : E → G}
    {S : Set E} (hS : MeasurableSet S) (hg : AEStronglyMeasurable g (μ.restrict S)) {A : Set E}
    {h : E} (hA : ∀ x ∈ A, x + h ∈ S) :
    AEStronglyMeasurable (fun x ↦ g (x + h)) (μ.restrict A) := by
  have hmp := (measurePreserving_add_right μ h).restrict_preimage hS
  have hsub : A ⊆ (· + h) ⁻¹' S := fun x hx ↦ hA x hx
  exact (hg.comp_measurePreserving hmp).mono_measure (Measure.restrict_mono hsub le_rfl)

omit [μ.IsAddHaarMeasure] in
/-- **Translation estimate for `C¹` functions**, integrated form: if `ψ` is `C¹` on an open set `V`
and `x + t h ∈ V` for all `x ∈ A`, `t ∈ [0, 1]`, then for `q ≥ 1`,
`∫_A ‖ψ (x + h) - ψ x‖^q ≤ ‖h‖^q ∫_V ‖Dψ‖^q`. -/
theorem lintegral_sub_comp_add_rpow_le_of_contDiffOn [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {ψ : E → F} {V : Set E} (hV : IsOpen V)
    (hψ : ContDiffOn ℝ 1 ψ V) {A : Set E} {h : E}
    (hAV : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ V) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x in A, ‖ψ (x + h) - ψ x‖ₑ ^ q ∂μ ≤ ‖h‖ₑ ^ q * ∫⁻ x in V, ‖fderiv ℝ ψ x‖ₑ ^ q ∂μ := by
  have hB := (isOpen_setOf_forall_add_smul_mem hV h).measurableSet
  refine (lintegral_mono_set (t := {x | ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ V}) hAV).trans ?_
  simpa using lintegral_enorm_sub_rpow_le_of_segments (c := 1) (b := fun x ↦ x) (d := fun _ ↦ -h)
    hV hψ hV.measurableSet subset_rfl measurable_id measurable_const (ae_of_all _ fun _ ↦ le_rfl)
    (ae_restrict_of_forall_mem hB fun x hx s hs ↦ by simpa using hx s hs)
    (fun s _ P _ ↦ (setLIntegral_le_lintegral _ _).trans (by
      simpa using (lintegral_add_right_eq_self P (s • h)).le)) hq

omit [μ.IsAddHaarMeasure] in
/-- **Translation estimate for `C¹` functions**: if `ψ` is `C¹` on an open set `V` and
`x + t h ∈ V` for all `x ∈ A`, `t ∈ [0, 1]`, then for `1 ≤ p < ∞`,
`‖ψ (· + h) - ψ‖_{Lᵖ(A)} ≤ ‖h‖ ‖Dψ‖_{Lᵖ(V)}` (operator norm). -/
theorem eLpNorm_sub_comp_add_le_of_contDiffOn [μ.IsAddLeftInvariant] [SigmaFinite μ]
    {ψ : E → F} {V : Set E} (hV : IsOpen V)
    (hψ : ContDiffOn ℝ 1 ψ V) {A : Set E} {h : E}
    (hAV : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ V) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    eLpNorm (fun x ↦ ψ (x + h) - ψ x) p (μ.restrict A) ≤
      ‖h‖ₑ * eLpNorm (fderiv ℝ ψ) p (μ.restrict V) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  have h0 : A ⊆ V := fun x hx ↦ by simpa using hAV x hx 0 (by simp)
  have h1 : ∀ x ∈ A, x + h ∈ V := fun x hx ↦ by simpa using hAV x hx 1 (by simp)
  have hm := hψ.continuousOn.aestronglyMeasurable hV.measurableSet (μ := μ)
  have hf : AEStronglyMeasurable (fun x ↦ ψ (x + h) - ψ x) (μ.restrict A) :=
    (AEStronglyMeasurable.comp_add_right_restrict hV.measurableSet hm h1).sub
      (hm.mono_measure (Measure.restrict_mono h0 le_rfl))
  have hd := (hψ.continuousOn_fderiv_of_isOpen hV le_rfl).aestronglyMeasurable (μ := μ)
    hV.measurableSet
  rw [eLpNorm_le_iff_lintegral_rpow_le hf hp0 hp, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    eLpNorm_rpow_toReal_eq_lintegral hp0 hp hd]
  exact lintegral_sub_comp_add_rpow_le_of_contDiffOn hV hψ hAV hq

end Smooth

/-! ### The translation estimate for Sobolev functions -/

section Sobolev

variable {Ω : Opens E} {p : ℝ≥0∞} {f : E → F}

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

/-- **Translation estimate on a compactly contained piece**: let `f ∈ W^{1,p}(Ω; F)`,
`1 ≤ p < ∞`, and let `V ⊆ K ⊆ Ω` with `V` open and `K` compact. If `x + t h ∈ V` for all `x ∈ A`,
`t ∈ [0, 1]`, then `‖f (· + h) - f‖_{Lᵖ(A)} ≤ ‖h‖ ‖Df‖_{Lᵖ(Ω)}`. -/
theorem MemWkp.eLpNorm_sub_comp_add_le_of_subset (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {V K : Set E} (hV : IsOpen V) (hK : IsCompact K) (hVK : V ⊆ K) (hKΩ : K ⊆ Ω)
    {A : Set E} {h : E} (hAV : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ V) :
    eLpNorm (fun x ↦ f (x + h) - f x) p (μ.restrict A) ≤
      ‖h‖ₑ * eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω) := by
  refine hf.eLpNorm_comp_sub_le_of_contDiffOn hp1 hp hV hK hVK hKΩ
    (fun x hx ↦ hVK (by simpa using hAV x hx 0 (by simp))) (T := (· + h)) ENNReal.one_ne_top
    eNorm_ne_top (fun g _ ↦ ?_) fun ψ hψ ↦ eLpNorm_sub_comp_add_le_of_contDiffOn hV hψ hAV hp1 hp
  have hAK : A ⊆ (· + h) ⁻¹' K := fun x hx ↦ hVK (by simpa using hAV x hx 1 (by simp))
  rw [one_mul, ← eLpNorm_comp_add_right h g p K]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hAK le_rfl)

/-- **The translation estimate for `W^{1,p}`**: let `f ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞`, and let
`A ⊆ E` and `h ∈ E` be such that the segment `[x, x + h]` lies in `Ω` for every `x ∈ A`. Then
`‖f (· + h) - f‖_{Lᵖ(A)} ≤ ‖h‖ ‖Df‖_{Lᵖ(Ω)}` (operator norm). Neither `Ω` bounded nor `A`
measurable is needed. -/
theorem MemWkp.eLpNorm_sub_comp_add_le (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {A : Set E} {h : E} (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    eLpNorm (fun x ↦ f (x + h) - f x) p (μ.restrict A) ≤
      ‖h‖ₑ * eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set C : Set E := (Ω : Set E)ᶜ
  -- the interior pieces `W n = {‖y‖ < n, d(y, Ωᶜ) > 1 / n}` and their closed versions `L n`
  set W : ℕ → Set E := fun n ↦ {y | ‖y‖ < n ∧ (n : ℝ≥0∞)⁻¹ < infEDist y C}
  set L : ℕ → Set E := fun n ↦ {y | ‖y‖ ≤ n ∧ (n : ℝ≥0∞)⁻¹ ≤ infEDist y C}
  have hdist : Continuous (fun y : E ↦ infEDist y C) := continuous_infEDist
  have hWo : ∀ n, IsOpen (W n) := fun n ↦
    (isOpen_lt continuous_norm (continuous_const (y := (n : ℝ)))).inter
      (isOpen_lt (continuous_const (y := (n : ℝ≥0∞)⁻¹)) hdist)
  have hWL : ∀ n, W n ⊆ L n := fun n y hy ↦ ⟨hy.1.le, hy.2.le⟩
  have hLc : ∀ n, IsCompact (L n) := fun n ↦
    isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_norm (continuous_const (y := (n : ℝ)))).inter
      (isClosed_le (continuous_const (y := (n : ℝ≥0∞)⁻¹)) hdist))
      ((isBounded_closedBall (x := (0 : E)) (r := n)).subset fun y hy ↦ by
        simpa using hy.1)
  have hLΩ : ∀ n, L n ⊆ Ω := fun n y hy ↦ by
    have hpos : 0 < infEDist y C :=
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)).trans_le hy.2
    rw [infEDist_pos_iff_notMem_closure] at hpos
    by_contra hyΩ
    exact hpos (subset_closure hyΩ)
  -- the points whose segment lies in `W n`
  set B : ℕ → Set E := fun n ↦ {x | ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ W n}
  have hBo : ∀ n, IsOpen (B n) := fun n ↦ isOpen_setOf_forall_add_smul_mem (hWo n) h
  have hWmono : Monotone W := fun n m hnm y hy ↦
    ⟨hy.1.trans_le (by exact_mod_cast hnm),
      (ENNReal.inv_le_inv.2 (by exact_mod_cast hnm)).trans_lt hy.2⟩
  have hBmono : Monotone B := fun n m hnm x hx t ht ↦ hWmono hnm (hx t ht)
  have hAB : A ⊆ ⋃ n, B n := by
    intro x hx
    set S := (fun t : ℝ ↦ x + t • h) '' Icc 0 1
    have hS : IsCompact S := isCompact_Icc.image (by fun_prop)
    obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open Ω.isOpen (by
      rintro _ ⟨t, ht, rfl⟩
      exact hA x hx t ht)
    obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt R
    obtain ⟨n₂, hn₂⟩ := ENNReal.exists_inv_nat_lt (ENNReal.ofReal_pos.2 hδ).ne'
    refine mem_iUnion.2 ⟨max n₁ n₂, fun t ht ↦ ?_⟩
    have hy : x + t • h ∈ S := ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · have h₁ := hR hy
      rw [mem_closedBall, dist_zero_right] at h₁
      exact h₁.trans_lt (hn₁.trans_le (by exact_mod_cast le_max_left n₁ n₂))
    · refine (ENNReal.inv_le_inv.2 (by exact_mod_cast le_max_right n₁ n₂)).trans_lt
        (hn₂.trans_le (le_infEDist.2 fun z hz ↦ ?_))
      by_contra hlt
      rw [not_le, edist_lt_ofReal] at hlt
      exact hz (hsub (closedBall_subset_cthickening hy δ (mem_closedBall'.2 hlt.le)))
  have hpiece : ∀ n, eLpNorm (fun x ↦ f (x + h) - f x) p (μ.restrict (B n)) ≤
      ‖h‖ₑ * eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω) := fun n ↦
    hf.eLpNorm_sub_comp_add_le_of_subset hp1 hp (hWo n) (hLc n) (hWL n) (hLΩ n)
      fun x hx ↦ hx
  have hsegment : ∀ x ∈ ⋃ n, B n, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω := by
    intro x hx t ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact hLΩ n (hWL n (hn t ht))
  have h₀ : (⋃ n, B n) ⊆ (Ω : Set E) := fun x hx ↦ by
    simpa using hsegment x hx 0 (by simp)
  have h₁ : ∀ x ∈ ⋃ n, B n, x + h ∈ Ω := fun x hx ↦ by
    simpa using hsegment x hx 1 (by simp)
  have hm : AEStronglyMeasurable (fun x ↦ f (x + h) - f x) (μ.restrict (⋃ n, B n)) :=
    (AEStronglyMeasurable.comp_add_right_restrict Ω.isOpen.measurableSet
      hf.aestronglyMeasurable h₁).sub
      (hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono h₀ le_rfl))
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono hAB le_rfl)).trans ?_
  exact eLpNorm_restrict_iUnion_le hp0 hp (fun n ↦ (hBo n).measurableSet) hBmono
    fun n ↦ (hpiece n)

/-- **The translation estimate for `W^{1,p}`, integrated form**: under the assumptions of
`MemWkp.eLpNorm_sub_comp_add_le`, `∫_A ‖f (x + h) - f x‖ᵖ ≤ ‖h‖ᵖ ∫_Ω ‖Df‖ᵖ`. -/
theorem MemWkp.lintegral_sub_comp_add_rpow_le (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {A : Set E} {h : E} (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    ∫⁻ x in A, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ≤
      ‖h‖ₑ ^ p.toReal * ∫⁻ x in Ω, ‖weakFDeriv μ Ω f x‖ₑ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h₁ := hf.eLpNorm_sub_comp_add_le hp1 hp hA
  have h0 : A ⊆ (Ω : Set E) := fun x hx ↦ by simpa using hA x hx 0 (by simp)
  have h1 : ∀ x ∈ A, x + h ∈ Ω := fun x hx ↦ by simpa using hA x hx 1 (by simp)
  have hm : AEStronglyMeasurable (fun x ↦ f (x + h) - f x) (μ.restrict A) :=
    (AEStronglyMeasurable.comp_add_right_restrict Ω.isOpen.measurableSet
      hf.aestronglyMeasurable h1).sub
      (hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono h0 le_rfl))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable]
    at h₁
  have h₂ := ENNReal.rpow_le_rpow h₁ hq0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
    ENNReal.rpow_one] at h₂

/-- **The translation estimate for `H¹ = W^{1,2}`**: under the assumptions of
`MemWkp.eLpNorm_sub_comp_add_le`, `∫_A ‖f (x + h) - f x‖² ≤ ‖h‖² ∫_Ω ‖Df‖²`. -/
theorem MemWkp.lintegral_sub_comp_add_sq_le (hf : MemWkp μ Ω 2 1 f) {A : Set E} {h : E}
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    ∫⁻ x in A, ‖f (x + h) - f x‖ₑ ^ 2 ∂μ ≤ ‖h‖ₑ ^ 2 * ∫⁻ x in Ω, ‖weakFDeriv μ Ω f x‖ₑ ^ 2 ∂μ := by
  simpa using hf.lintegral_sub_comp_add_rpow_le one_le_two ENNReal.ofNat_ne_top hA

end Sobolev

end General

/-! ### The translation estimate in the bundled space `W^{k,p}(Ω; F)` -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- **The translation estimate in `W^{k,p}(Ω; F)`**, `k ≥ 1`, `1 ≤ p < ∞`: if the segment
`[x, x + h]` lies in `Ω` for every `x ∈ A`, then
`‖u (· + h) - u‖_{Lᵖ(A)} ≤ ‖h‖ ‖u‖_{W^{k,p}(Ω)}`. -/
theorem WkpSpace.eLpNorm_sub_comp_add_le (hp : p ≠ ∞) (hk : 1 ≤ k) (u : WkpSpace μ Ω p k F)
    {A : Set E} {h : E} (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    eLpNorm (fun x ↦ u (x + h) - u x) p (μ.restrict A) ≤ ‖h‖ₑ * ‖u‖ₑ := by
  refine ((u.memWkp.of_le hk).eLpNorm_sub_comp_add_le Fact.out hp hA).trans ?_
  gcongr
  exact u.eLpNorm_weakFDeriv_le_enorm hk

end Bundled

/-! ### Translations of sets -/

section Translation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {G : Type*} [NormedAddCommGroup G]

/-- Translation into a set: if `x + a ∈ K` for every `x ∈ C`, then
`∫_C F(x + a) dμ ≤ ∫_K F dμ`. No measurability is needed. -/
theorem setLIntegral_comp_add_right_le [μ.IsAddRightInvariant] (F : E → ℝ≥0∞) {C K : Set E} (a : E)
    (hCK : ∀ x ∈ C, x + a ∈ K) : ∫⁻ x in C, F (x + a) ∂μ ≤ ∫⁻ x in K, F x ∂μ := by
  rw [(measurePreserving_add_right μ a).setLIntegral_comp_emb (measurableEmbedding_addRight a)]
  exact lintegral_mono_set (by rintro _ ⟨x, hx, rfl⟩; exact hCK x hx)

/-- Translation into a set: if `a + x ∈ K` for every `x ∈ C`, then
`∫_C F(a + x) dμ ≤ ∫_K F dμ`. No measurability is needed. -/
theorem setLIntegral_comp_add_left_le [μ.IsAddLeftInvariant] (F : E → ℝ≥0∞) {C K : Set E} (a : E)
    (hCK : ∀ x ∈ C, a + x ∈ K) : ∫⁻ x in C, F (a + x) ∂μ ≤ ∫⁻ x in K, F x ∂μ := by
  rw [(measurePreserving_add_left μ a).setLIntegral_comp_emb (measurableEmbedding_addLeft a)]
  exact lintegral_mono_set (by rintro _ ⟨x, hx, rfl⟩; exact hCK x hx)

omit [NormedAddCommGroup G] in
/-- Functions which agree a.e. on `Ω` agree a.e. on `A` after translation by `h`, if
`A + h ⊆ Ω`. Neither `Ω` nor `A` need be measurable. -/
theorem ae_eq_comp_add_right_restrict [SFinite μ] [μ.IsAddRightInvariant] {f₁ f₂ : E → G}
    {Ω A : Set E} {h : E}
    (hf : f₁ =ᵐ[μ.restrict Ω] f₂) (hA : ∀ x ∈ A, x + h ∈ Ω) :
    (fun x ↦ f₁ (x + h)) =ᵐ[μ.restrict A] fun x ↦ f₂ (x + h) := by
  rw [← Measure.restrict_toMeasurable_of_sfinite] at hf
  have hmp := (measurePreserving_add_right μ h).restrict_preimage (measurableSet_toMeasurable μ Ω)
  exact ae_restrict_of_ae_restrict_of_subset
    (fun x hx ↦ mem_preimage.2 (subset_toMeasurable μ Ω (hA x hx)))
    (hmp.quasiMeasurePreserving.ae_eq_comp hf)

/-- `‖g(· + h)‖_{L^q(A)} ≤ ‖g‖_{L^q(Ω)}` if `A + h ⊆ Ω`. No measurability is needed. -/
theorem eLpNorm_comp_add_right_restrict_le [SFinite μ] [μ.IsAddRightInvariant] (g : E → G)
    {Ω A : Set E} {h : E}
    (hA : ∀ x ∈ A, x + h ∈ Ω) (q : ℝ≥0∞) :
    eLpNorm (fun x ↦ g (x + h)) q (μ.restrict A) ≤ eLpNorm g q (μ.restrict Ω) := by
  rw [← Measure.restrict_toMeasurable_of_sfinite Ω]
  have hmp := (measurePreserving_add_right μ h).restrict_preimage (measurableSet_toMeasurable μ Ω)
  calc eLpNorm (fun x ↦ g (x + h)) q (μ.restrict A)
      ≤ eLpNorm (fun x ↦ g (x + h)) q (μ.restrict ((· + h) ⁻¹' toMeasurable μ Ω)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono
          (fun x hx ↦ mem_preimage.2 (subset_toMeasurable μ Ω (hA x hx))) le_rfl)
    _ = _ := by
        rw [← hmp.map_eq, (measurableEmbedding_addRight h).eLpNorm_map_measure]
        rfl

/-- Translation differences only depend on the a.e. class on `Ω`: if `g₁ = g₂` a.e. on `Ω`,
`A ⊆ Ω` and `A + h ⊆ Ω`, then `∫_A ‖g₁(x + h) - g₁ x‖^q = ∫_A ‖g₂(x + h) - g₂ x‖^q`. -/
theorem setLIntegral_enorm_sub_comp_add_congr [SFinite μ] [μ.IsAddRightInvariant]
    {g₁ g₂ : E → G} {Ω A : Set E} {h : E}
    (hg : g₁ =ᵐ[μ.restrict Ω] g₂) (hAΩ : A ⊆ Ω) (hAh : ∀ x ∈ A, x + h ∈ Ω) (q : ℝ) :
    ∫⁻ x in A, ‖g₁ (x + h) - g₁ x‖ₑ ^ q ∂μ = ∫⁻ x in A, ‖g₂ (x + h) - g₂ x‖ₑ ^ q ∂μ := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_eq_comp_add_right_restrict hg hAh,
    ae_restrict_of_ae_restrict_of_subset hAΩ hg] with x h₁ h₂
  rw [h₁, h₂]

end Translation

end PDEResLib
