import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate
import PDEResLib.Toolkit.MeasureTheory.Integrals.MinkowskiIntegralInequality
import PDEResLib.Toolkit.MeasureTheory.Lp.LpLimitUniqueness

/-!
# Sobolev functions along segments; difference quotients

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space and `Ω : Opens E`. A weak derivative `g` of `f` along `h` integrates along almost every
segment in `Ω`: `f (x + h) - f x = ∫₀¹ g (x + t • h) dt` for a.e. `x` whose segment `[x, x + h]`
lies in `Ω`. This gives the difference-quotient estimates of Evans §5.8.2, Theorem 3 (i), with the
sharp constant `1` and the directional derivative `Df · h` in place of `‖h‖ ‖Df‖`, for every
`1 ≤ p ≤ ∞`, and the convergence of difference quotients to the weak derivative in `Lᵖ`, `p < ∞`.
Nothing is assumed of `Ω` (no translation invariance, no boundedness) or of the set `A` of base
points (no measurability) beyond the segment condition.

## Main results

* Measure theory along segments: `PDEResLib.ae_ae_add_smul_notMem` (a null set is met by almost no
  segment), `PDEResLib.ae_ae_comp_add_smul_eq`, `PDEResLib.ae_intervalIntegral_comp_add_smul_congr`
  (a.e. equal functions have a.e. the same segment integrals),
  `PDEResLib.setLIntegral_enorm_intervalIntegral_rpow_le` (Jensen and Tonelli),
  `PDEResLib.lintegral_setLIntegral_comp_add_smul_le`,
  `PDEResLib.setLIntegral_enorm_intervalIntegral_comp_add_smul_rpow_le`
  (`∫_A ‖∫₀¹ G (x + t • h) dt‖^q ≤ ∫_S ‖G‖^q`) and `PDEResLib.ae_intervalIntegrable_comp_add_smul`.
* `PDEResLib.eLpNorm_intervalIntegral_le`: Minkowski's inequality for averages over segments.
* `PDEResLib.sub_eq_intervalIntegral_fderiv`: the fundamental theorem of calculus along a segment
  for `C¹` functions.
* **Weak derivatives integrate along segments**:
  `HasWeakLineDeriv.ae_intervalIntegrable_and_sub_eq`,
  `HasWeakLineDeriv.ae_restrict_sub_eq_intervalIntegral` and
  `MemWkp.ae_restrict_sub_eq_intervalIntegral` (`f (x + h) - f x = ∫₀¹ Df (x + t • h) h dt`), and
  for difference quotients `HasWeakLineDeriv.ae_restrict_slope_eq_intervalIntegral`,
  `MemWkp.ae_restrict_slope_eq_intervalIntegral`.
* **The sharp difference estimate**, `1 ≤ p ≤ ∞`: `HasWeakLineDeriv.eLpNorm_sub_comp_add_le`,
  `MemWkp.eLpNorm_sub_comp_add_le_weakFDeriv_apply` (`‖f (· + h) - f‖_{Lᵖ(A)} ≤ ‖Df · h‖_{Lᵖ(Ω)}`),
  and for difference quotients `HasWeakLineDeriv.eLpNorm_slope_le`, `MemWkp.eLpNorm_slope_le`
  (`‖t⁻¹ (f (· + t • v) - f)‖_{Lᵖ(A)} ≤ ‖Df · v‖_{Lᵖ(Ω)}`).
* **Convergence of difference quotients**, `1 ≤ p < ∞`:
  `HasWeakLineDeriv.tendsto_eLpNorm_slope_sub`, `MemWkp.tendsto_eLpNorm_slope_sub`
  (`t⁻¹ (f (· + t • v) - f) → Df · v` in `Lᵖ(A)` if `A + [-δ, δ] v ⊆ Ω`).

## Implementation notes

* The integral identity is local. Near a point whose segment lies in `Ω`, `f` and `g` are replaced
  by their restrictions to a bounded neighbourhood `V` of the segment, extended by zero. These are
  integrable on `E`; the identity holds for their mollifications at the segments away from the
  complement of `V`, and both sides converge in `L¹` (`PDEResLib.eLpNorm_intervalIntegral_le`). The
  local statements are combined by `MeasureTheory.measure_null_of_locally_null`.
* The sharp difference estimate is Minkowski's inequality for the average over the segment.
* Statements hold for every representative of `f` and `g`: segment integrals of a.e. equal
  functions agree a.e. (`ae_ae_add_smul_notMem`, by Tonelli and translation invariance).
* `MemWkp.eLpNorm_sub_comp_add_le_weakFDeriv_apply` refines the operator-norm estimate
  `MemWkp.eLpNorm_sub_comp_add_le_of_one_le` of `Sobolev/Calculus/TranslationEstimateTop.lean`.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal Convolution ContDiff

noncomputable section

namespace PDEResLib

section Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A null set is met by almost no segment: for a `μ`-null set `N` and `h ∈ E`, for `μ`-a.e. `x`
the point `x + t • h` lies outside `N` for a.e. `t ∈ ℝ`. -/
theorem ae_ae_add_smul_notMem {N : Set E} (hN : μ N = 0) (h : E) :
    ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, x + t • h ∉ N := by
  set N' := toMeasurable μ N
  have hN' : MeasurableSet N' := measurableSet_toMeasurable μ N
  have hm : Measurable fun z : E × ℝ ↦ z.1 + z.2 • h :=
    measurable_fst.add (measurable_snd.smul measurable_const)
  have hS : MeasurableSet {z : E × ℝ | z.1 + z.2 • h ∈ N'} := hm hN'
  have h0 : (μ.prod volume) {z : E × ℝ | z.1 + z.2 • h ∈ N'} = 0 := by
    rw [Measure.prod_apply_symm hS]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t ↦ ?_)
    change μ ((fun x ↦ x + t • h) ⁻¹' N') = 0
    rw [measure_preimage_add_right, measure_toMeasurable, hN]
  have := Measure.ae_ae_of_ae_prod ((measure_eq_zero_iff_ae_notMem).1 h0)
  filter_upwards [this] with x hx
  filter_upwards [hx] with t ht hmem
  exact ht (subset_toMeasurable μ N hmem)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Functions which agree a.e. on a measurable set `S` agree a.e. along almost every segment in
`S`: for `μ`-a.e. `x` whose segment `[x, x + h]` lies in `S`, `g₁ (x + t • h) = g₂ (x + t • h)`
for a.e. `t ∈ [0, 1]`. -/
theorem ae_ae_comp_add_smul_eq {β : Type*} {g₁ g₂ : E → β} {S : Set E} (hS : MeasurableSet S)
    (hg : g₁ =ᵐ[μ.restrict S] g₂) (h : E) :
    ∀ᵐ x ∂μ, (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ S) →
      ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 → g₁ (x + t • h) = g₂ (x + t • h) := by
  have hN := ae_iff.1 ((ae_restrict_iff' hS).1 hg)
  filter_upwards [ae_ae_add_smul_notMem hN h] with x hx hseg
  filter_upwards [hx] with t ht htI
  by_contra hne
  exact ht fun hmem ↦ hne (hmem (hseg t htI))

/-- Functions which agree a.e. on a measurable set `S` have a.e. the same integrals along the
segments `[x, x + h]` contained in `S`. -/
theorem ae_intervalIntegral_comp_add_smul_congr {g₁ g₂ : E → F} {S : Set E} (hS : MeasurableSet S)
    (hg : g₁ =ᵐ[μ.restrict S] g₂) (h : E) :
    ∀ᵐ x ∂μ, (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ S) →
      (IntervalIntegrable (fun t ↦ g₁ (x + t • h)) volume 0 1 ↔
        IntervalIntegrable (fun t ↦ g₂ (x + t • h)) volume 0 1) ∧
      ∫ t in (0 : ℝ)..1, g₁ (x + t • h) = ∫ t in (0 : ℝ)..1, g₂ (x + t • h) := by
  filter_upwards [ae_ae_comp_add_smul_eq hS hg h] with x hx hseg
  have h₁ : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 → g₁ (x + t • h) = g₂ (x + t • h) := by
    filter_upwards [hx hseg] with t ht htI
    rw [uIoc_of_le zero_le_one] at htI
    exact ht (Ioc_subset_Icc_self htI)
  have h₂ : (fun t ↦ g₁ (x + t • h)) =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)]
      fun t ↦ g₂ (x + t • h) := (ae_restrict_iff' measurableSet_uIoc).2 h₁
  refine ⟨?_, intervalIntegral.integral_congr_ae h₁⟩
  simp only [intervalIntegrable_iff]
  exact ⟨fun hi ↦ hi.congr_fun_ae h₂, fun hi ↦ hi.congr_fun_ae h₂.symm⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
  [μ.IsAddRightInvariant] in
/-- **Jensen's inequality and Tonelli for averages over `[0, 1]`**: for `q ≥ 1` and any set `A`,
`∫_A ‖∫₀¹ H x s ds‖^q ≤ ∫₀¹ ∫_A ‖H x s‖^q`. -/
theorem setLIntegral_enorm_intervalIntegral_rpow_le {H : E → ℝ → F}
    (hH : StronglyMeasurable (Function.uncurry H)) (A : Set E) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x in A, ‖∫ s in (0 : ℝ)..1, H x s‖ₑ ^ q ∂μ ≤
      ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x in A, ‖H x s‖ₑ ^ q ∂μ := by
  have hI1 : ∫⁻ _s in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) = 1 := by simp
  have hpt : ∀ x, ‖∫ s in (0 : ℝ)..1, H x s‖ₑ ^ q ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖H x s‖ₑ ^ q := by
    intro x
    have hm : Measurable fun s ↦ ‖H x s‖ₑ :=
      (hH.comp_measurable (measurable_const.prodMk measurable_id)).eNorm
    calc ‖∫ s in (0 : ℝ)..1, H x s‖ₑ ^ q ≤ (∫⁻ s in Ioc (0 : ℝ) 1, ‖H x s‖ₑ) ^ q := by
          gcongr
          rw [intervalIntegral.integral_of_le zero_le_one]
          exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖H x s‖ₑ ^ q := by
          have := lintegral_mul_rpow_le (μ := volume.restrict (Ioc (0 : ℝ) 1)) (w := fun _ ↦ 1)
            (h := fun s ↦ ‖H x s‖ₑ) measurable_const hm hI1 hq
          simpa only [one_mul] using this
  have hm2 : Measurable fun z : E × ℝ ↦ ‖H z.1 z.2‖ₑ ^ q :=
    hH.eNorm.pow_const q
  calc ∫⁻ x in A, ‖∫ s in (0 : ℝ)..1, H x s‖ₑ ^ q ∂μ
      ≤ ∫⁻ x in A, (∫⁻ s in Ioc (0 : ℝ) 1, ‖H x s‖ₑ ^ q) ∂μ := lintegral_mono fun x ↦ hpt x
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x in A, ‖H x s‖ₑ ^ q ∂μ :=
        lintegral_lintegral_swap (f := fun x s ↦ ‖H x s‖ₑ ^ q) hm2.aemeasurable

/-- **Minkowski's inequality for averages over `[0, 1]`**: if `‖H(·, s)‖_{Lᵖ} ≤ C` for every
`s ∈ (0, 1]`, then `‖∫₀¹ H(·, s) ds‖_{Lᵖ} ≤ C`. -/
theorem eLpNorm_intervalIntegral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [SigmaFinite ν]
    {H : α → ℝ → F} (hH : StronglyMeasurable (Function.uncurry H)) {p C : ℝ≥0∞} (hp : 1 ≤ p)
    (hC : ∀ s ∈ Ioc (0 : ℝ) 1, eLpNorm (fun x ↦ H x s) p ν ≤ C) :
    eLpNorm (fun x ↦ ∫ s in (0 : ℝ)..1, H x s) p ν ≤ C := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine (MinkowskiIntegral.eLpNorm_integral_le (ν := volume.restrict (Ioc (0 : ℝ) 1)) hH
    hp).trans ((setLIntegral_mono' measurableSet_Ioc hC).trans ?_)
  simp

omit [SecondCountableTopology E] [SFinite μ] in
/-- Translates along a segment: if `x + t • h ∈ S` for all `x ∈ A`, `t ∈ [0, 1]`, then
`∫₀¹ ∫_A G (x + t • h) ≤ ∫_S G`. No measurability is needed. -/
theorem lintegral_setLIntegral_comp_add_smul_le (G : E → ℝ≥0∞) {A S : Set E} {h : E}
    (hAS : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ S) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in A, G (x + t • h) ∂μ ≤ ∫⁻ y in S, G y ∂μ := by
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in A, G (x + t • h) ∂μ
      ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, ∫⁻ y in S, G y ∂μ :=
        setLIntegral_mono' measurableSet_Ioc fun t ht ↦
          setLIntegral_comp_add_right_le G _ fun x hx ↦ hAS x hx t (Ioc_subset_Icc_self ht)
    _ = ∫⁻ y in S, G y ∂μ := by simp

/-- **Averages along segments in `Lᵠ`**: if `x + t • h ∈ S` for all `x ∈ A`, `t ∈ [0, 1]`, then
`∫_A ‖∫₀¹ G (x + t • h) dt‖^q ≤ ∫_S ‖G‖^q` for `q ≥ 1`. -/
theorem setLIntegral_enorm_intervalIntegral_comp_add_smul_rpow_le {G : E → F}
    (hG : StronglyMeasurable G) {A S : Set E} {h : E}
    (hAS : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ S) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x in A, ‖∫ t in (0 : ℝ)..1, G (x + t • h)‖ₑ ^ q ∂μ ≤ ∫⁻ y in S, ‖G y‖ₑ ^ q ∂μ :=
  (setLIntegral_enorm_intervalIntegral_rpow_le (H := fun x t ↦ G (x + t • h))
    (hG.comp_measurable (measurable_fst.add (measurable_snd.smul measurable_const))) A hq).trans
    (lintegral_setLIntegral_comp_add_smul_le (fun y ↦ ‖G y‖ₑ ^ q) hAS)

omit [NormedSpace ℝ F] in
/-- An integrable function is integrable along almost every segment `[x, x + h]`. -/
theorem ae_intervalIntegrable_comp_add_smul {G : E → F} (hG : StronglyMeasurable G)
    (hGi : Integrable G μ) (h : E) :
    ∀ᵐ x ∂μ, IntervalIntegrable (fun t ↦ G (x + t • h)) volume 0 1 := by
  have hm : Measurable fun z : E × ℝ ↦ ‖G (z.1 + z.2 • h)‖ₑ :=
    (hG.comp_measurable (measurable_fst.add (measurable_snd.smul measurable_const))).eNorm
  have hfin : ∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ‖G (x + t • h)‖ₑ) ∂μ < ⊤ := by
    rw [lintegral_lintegral_swap (f := fun x t ↦ ‖G (x + t • h)‖ₑ) hm.aemeasurable]
    have := lintegral_setLIntegral_comp_add_smul_le (μ := μ) (fun y ↦ ‖G y‖ₑ) (A := univ)
      (S := univ) (h := h) fun _ _ _ _ ↦ mem_univ _
    simp only [Measure.restrict_univ] at this
    exact this.trans_lt hGi.2
  filter_upwards [ae_lt_top' hm.lintegral_prod_right'.aemeasurable hfin.ne] with x hx
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact ⟨(hG.comp_measurable (measurable_const.add (measurable_id.smul measurable_const)) :
    StronglyMeasurable fun t : ℝ ↦ G (x + t • h)).aestronglyMeasurable, hx⟩

end Measure

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Fundamental theorem of calculus along a segment** for a `C¹` function:
`φ (x + h) - φ x = ∫₀¹ Dφ (x + t • h) h dt`. -/
theorem sub_eq_intervalIntegral_fderiv {φ : E → F} (hφ : ContDiff ℝ 1 φ) (x h : E) :
    φ (x + h) - φ x = ∫ t in (0 : ℝ)..1, fderiv ℝ φ (x + t • h) h := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ φ (x + t • h)) (fderiv ℝ φ (x + t • h) h) t := by
    intro t _
    have h₁ : HasDerivAt (fun t : ℝ ↦ x + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    exact (hφ.differentiable one_ne_zero (x + t • h)).hasFDerivAt.comp_hasDerivAt t h₁
  have hcont : Continuous fun t : ℝ ↦ fderiv ℝ φ (x + t • h) h :=
    ((hφ.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp

/-- The integral identity for mollifications: if `g` is a weak derivative of `f` along `h` on `V`
and the segment `[x, x + h]` has distance more than the radius of `ρ` from the complement of `V`,
then `(ρ * f) (x + h) - (ρ * f) x = ∫₀¹ (ρ * g) (x + t • h) dt`. -/
private theorem normed_convolution_sub_eq_intervalIntegral {V : Opens E} {f g : E → F} {h : E}
    (hfg : HasWeakLineDeriv μ V f h g) (hf : Integrable f μ) (ρ : ContDiffBump (0 : E)) {x : E}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ shrinkOpens V ρ.rOut) :
    (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (x + h) -
      (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
        ∫ t in (0 : ℝ)..1, (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) (x + t • h) := by
  have hloc : LocallyIntegrableOn f (⊤ : Opens E) μ := hf.locallyIntegrable.locallyIntegrableOn _
  have hs := contDiffOn_normed_convolution (μ := μ) ρ hloc
  rw [shrinkOpens_top, Opens.coe_top, contDiffOn_univ] at hs
  rw [sub_eq_intervalIntegral_fderiv (hs.of_le (by simp)) x h]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact (fderiv_normed_convolution_apply ρ hloc (by simp) h).trans (hfg.convolution_fderiv_apply_eq
    ρ.contDiff_normed (support_normed_subset_closedBall ρ) (hx t ht))

/-- The integral identity along segments with distance at least `r > 0` from the complement of `V`,
for integrable functions (by mollification). -/
private theorem ae_restrict_sub_eq_of_integrable {V : Opens E} {f g : E → F} {h : E}
    (hfg : HasWeakLineDeriv μ V f h g) (hf : Integrable f μ) (hg : Integrable g μ)
    (hgm : StronglyMeasurable g) {A : Set E} (hAm : MeasurableSet A) {r : ℝ} (hr : 0 < r)
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ shrinkOpens V r) :
    ∀ᵐ x ∂μ.restrict A, f (x + h) - f x = ∫ t in (0 : ℝ)..1, g (x + t • h) := by
  set ρ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := tendsto_bumpOfRadius_one_div_rOut E
  set Fn : ℕ → E → F := fun n ↦ (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  set Gn : ℕ → E → F := fun n ↦ (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hc {u : E → F} (hu : Integrable u μ) (n : ℕ) :
      Continuous ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) :=
    (ρ n).hasCompactSupport_normed.continuous_convolution_left _ (ρ n).continuous_normed
      hu.locallyIntegrable
  have hFl := tendsto_eLpNorm_normed_convolution_sub (μ := μ) hρ le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hf)
  have hGl := tendsto_eLpNorm_normed_convolution_sub (μ := μ) hρ le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hg)
  -- both sides are the limit in `L¹(A)` of the identity for the mollifications
  refine LpCauchyLimit.ae_eq_of_tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub one_ne_zero one_ne_zero
    (f := fun n x ↦ Fn n (x + h) - Fn n x) (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using hFl.add hFl) (fun _ ↦ zero_le) fun n ↦ ?_)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hGl
      (Eventually.of_forall fun _ ↦ zero_le) ?_)
  · have e : (fun x ↦ Fn n (x + h) - Fn n x) - (fun x ↦ f (x + h) - f x) =
        (Fn n - f) ∘ (· + h) - (Fn n - f) := by ext x; simp; abel
    rw [e]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((eLpNorm_sub_le le_rfl).trans_eq ?_)
    rw [eLpNorm_comp_measurePreserving ((hc hf n).aestronglyMeasurable.sub hf.1)
      (measurePreserving_add_right μ h)]
  · filter_upwards [hρ.eventually (gt_mem_nhds hr)] with n hn
    have hm : StronglyMeasurable (Gn n - g) := (hc hg n).stronglyMeasurable.sub hgm
    have e : (fun x ↦ Fn n (x + h) - Fn n x) - (fun x ↦ ∫ t in (0 : ℝ)..1, g (x + t • h))
        =ᵐ[μ.restrict A] fun x ↦ ∫ t in (0 : ℝ)..1, (Gn n - g) (x + t • h) := by
      filter_upwards [ae_restrict_of_ae (ae_intervalIntegrable_comp_add_smul hgm hg h),
        ae_restrict_mem hAm] with x hx hxA
      simp only [Pi.sub_apply, Fn, normed_convolution_sub_eq_intervalIntegral hfg hf (ρ n)
        fun t ht ↦ shrinkOpens_anti hn.le (hA x hxA t ht)]
      exact (intervalIntegral.integral_sub
        (((hc hg n).comp (by fun_prop)).intervalIntegrable 0 1) hx).symm
    rw [eLpNorm_congr_ae e]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (eLpNorm_intervalIntegral_le
      (H := fun x t ↦ (Gn n - g) (x + t • h)) (hm.comp_measurable (measurable_fst.add
        (measurable_snd.smul measurable_const))) le_rfl fun s _ ↦ ?_)
    exact (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
      (measurePreserving_add_right μ (s • h))).le

/-- **Weak derivatives integrate along segments** (integrability and the identity): if `g` is a
weak derivative of `f` along `h` on `Ω`, then for `μ`-a.e. `x` whose segment `[x, x + h]` lies in
`Ω`, `t ↦ g (x + t • h)` is integrable on `[0, 1]` and `f (x + h) - f x = ∫₀¹ g (x + t • h) dt`. -/
theorem HasWeakLineDeriv.ae_intervalIntegrable_and_sub_eq {Ω : Opens E} {f g : E → F} {h : E}
    (hfg : HasWeakLineDeriv μ Ω f h g) :
    ∀ᵐ x ∂μ, (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) →
      IntervalIntegrable (fun t ↦ g (x + t • h)) volume 0 1 ∧
        f (x + h) - f x = ∫ t in (0 : ℝ)..1, g (x + t • h) := by
  -- it suffices to prove the statement near every point `x₀` whose segment lies in `Ω`
  refine measure_null_of_locally_null _ fun x₀ hx₀' ↦ ?_
  have hx₀ : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • h ∈ Ω := (Classical.not_imp.1 hx₀').1
  have hS : IsCompact ((fun t : ℝ ↦ x₀ + t • h) '' Icc 0 1) := isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hδΩ⟩ := hS.exists_cthickening_subset_open Ω.isOpen (image_subset_iff.2 hx₀)
  let V : Opens E := ⟨thickening δ ((fun t : ℝ ↦ x₀ + t • h) '' Icc 0 1), isOpen_thickening⟩
  have hV : ∀ x ∈ ball x₀ (δ / 2), ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ shrinkOpens V (δ / 2) := by
    refine fun x hx t ht ↦ mem_shrinkOpens.2 fun y hy ↦ mem_thickening_iff.2
      ⟨x₀ + t • h, ⟨t, ht, rfl⟩, (dist_triangle y (x + t • h) _).trans_lt ?_⟩
    rw [dist_add_right]
    linarith [mem_closedBall.1 hy, mem_ball.1 hx]
  -- replace `f` and `g` by integrable functions which agree with them on `V`
  have hint {u : E → F} (hu : LocallyIntegrableOn u Ω μ) : IntegrableOn u V μ :=
    (hu.integrableOn_compact_subset hδΩ hS.cthickening).mono_set (thickening_subset_cthickening _ _)
  have hVm : MeasurableSet (V : Set E) := V.isOpen.measurableSet
  have hVe (u : E → F) : u =ᵐ[μ.restrict V] (V : Set E).indicator u :=
    (indicator_ae_eq_restrict hVm.nullMeasurableSet).symm
  have hgi := hint hfg.2.1
  set G : E → F := (V : Set E).indicator (hgi.1.mk g)
  have hGm : StronglyMeasurable G := hgi.1.stronglyMeasurable_mk.indicator hVm
  have hgG : g =ᵐ[μ.restrict V] G := hgi.1.ae_eq_mk.trans (hVe _)
  have hGi : Integrable G μ := IntegrableOn.integrable_indicator (hgi.congr hgi.1.ae_eq_mk) hVm
  have key := ae_restrict_sub_eq_of_integrable
    ((hfg.mono ((thickening_subset_cthickening _ _).trans hδΩ)).congr_ae
      (hVe f) hgG) ((hint hfg.1).integrable_indicator hVm) hGi hGm
    measurableSet_ball (half_pos hδ) hV
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x₀ (half_pos hδ)), ?_⟩
  rw [← Measure.restrict_apply' measurableSet_ball]
  change ∀ᵐ x ∂μ.restrict (ball x₀ (δ / 2)), _
  filter_upwards [key, ae_restrict_of_ae (ae_intervalIntegrable_comp_add_smul hGm hGi h),
    ae_restrict_of_ae (ae_intervalIntegral_comp_add_smul_congr hVm hgG h),
    ae_restrict_mem measurableSet_ball] with x h1 h2 h3 hx _
  have hxV : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ (V : Set E) := fun t ht ↦
    shrinkOpens_le (half_pos hδ).le (hV x hx t ht)
  rw [indicator_of_mem (by simpa using hxV 1 ⟨zero_le_one, le_rfl⟩),
    indicator_of_mem (by simpa using hxV 0 ⟨le_rfl, zero_le_one⟩)] at h1
  exact ⟨(h3 hxV).1.2 h2, h1.trans (h3 hxV).2.symm⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A property holding a.e. among the points whose segment `[x, x + h]` lies in the open set `Ω`
holds a.e. on every set `A` of such points. -/
theorem ae_restrict_of_ae_forall_add_smul_mem {Ω : Set E} (hΩ : IsOpen Ω) {A : Set E} {h : E}
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) {P : E → Prop}
    (H : ∀ᵐ x ∂μ, (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) → P x) : ∀ᵐ x ∂μ.restrict A, P x :=
  ae_restrict_of_ae_restrict_of_subset
    (show A ⊆ {x | ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω} from fun x hx ↦ hA x hx)
    ((ae_restrict_iff' (isOpen_setOf_forall_add_smul_mem hΩ h).measurableSet).2 H)

/-- **Weak derivatives integrate along segments**: if `g` is a weak derivative of `f` along `h` on
`Ω` and the segment `[x, x + h]` lies in `Ω` for every `x ∈ A`, then
`f (x + h) - f x = ∫₀¹ g (x + t • h) dt` for a.e. `x ∈ A`. No measurability of `A` and no
translation invariance of `Ω` are needed. -/
theorem HasWeakLineDeriv.ae_restrict_sub_eq_intervalIntegral {Ω : Opens E} {f g : E → F}
    {h : E} (hfg : HasWeakLineDeriv μ Ω f h g) {A : Set E}
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    ∀ᵐ x ∂μ.restrict A, f (x + h) - f x = ∫ t in (0 : ℝ)..1, g (x + t • h) :=
  ae_restrict_of_ae_forall_add_smul_mem Ω.isOpen hA
    (hfg.ae_intervalIntegrable_and_sub_eq.mono fun _ hx hseg ↦ (hx hseg).2)

/-- **Sobolev functions integrate their weak differential along segments**: for
`f ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, and a set `A` of points whose segment `[x, x + h]` lies in `Ω`,
`f (x + h) - f x = ∫₀¹ Df (x + t • h) h dt` for a.e. `x ∈ A`. -/
theorem MemWkp.ae_restrict_sub_eq_intervalIntegral {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
    {f : E → F} (hf : MemWkp μ Ω p k f) (hk : 1 ≤ k) {A : Set E} {h : E}
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    ∀ᵐ x ∂μ.restrict A, f (x + h) - f x = ∫ t in (0 : ℝ)..1, weakFDeriv μ Ω f (x + t • h) h :=
  ((hf.hasWeakFDeriv_weakFDeriv hk).2 h).ae_restrict_sub_eq_intervalIntegral hA

/-- **Difference quotients are averages of the weak derivative**: if `g` is a weak derivative of
`f` along `v` on `Ω`, `t ≠ 0` and the segment `[x, x + t • v]` lies in `Ω` for every `x ∈ A`, then
`t⁻¹ (f (x + t • v) - f x) = ∫₀¹ g (x + s • t • v) ds` for a.e. `x ∈ A`. -/
theorem HasWeakLineDeriv.ae_restrict_slope_eq_intervalIntegral {Ω : Opens E} {f g : E → F}
    {v : E} (hfg : HasWeakLineDeriv μ Ω f v g) {A : Set E} {t : ℝ} (ht : t ≠ 0)
    (hA : ∀ x ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ Ω) :
    ∀ᵐ x ∂μ.restrict A,
      t⁻¹ • (f (x + t • v) - f x) = ∫ s in (0 : ℝ)..1, g (x + s • (t • v)) := by
  filter_upwards [(hfg.smul_direction t).ae_restrict_sub_eq_intervalIntegral hA] with x hx
  rw [hx]
  simp only [Pi.smul_apply, intervalIntegral.integral_smul, inv_smul_smul₀ ht]

/-- **Difference quotients of Sobolev functions are averages of the weak differential**: for
`f ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, `t ≠ 0` and a set `A` of points whose segment `[x, x + t • v]` lies
in `Ω`, `t⁻¹ (f (x + t • v) - f x) = ∫₀¹ Df (x + s • t • v) v ds` for a.e. `x ∈ A`. -/
theorem MemWkp.ae_restrict_slope_eq_intervalIntegral {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
    {f : E → F} (hf : MemWkp μ Ω p k f) (hk : 1 ≤ k) {A : Set E} {t : ℝ} (ht : t ≠ 0) {v : E}
    (hA : ∀ x ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ Ω) :
    ∀ᵐ x ∂μ.restrict A, t⁻¹ • (f (x + t • v) - f x) =
      ∫ s in (0 : ℝ)..1, weakFDeriv μ Ω f (x + s • (t • v)) v :=
  ((hf.hasWeakFDeriv_weakFDeriv hk).2 v).ae_restrict_slope_eq_intervalIntegral ht hA

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- An `L^∞` bound along almost all of a segment bounds the average over the segment. -/
theorem enorm_intervalIntegral_le_of_ae_le {G : ℝ → F} {M : ℝ≥0∞}
    (hG : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ‖G t‖ₑ ≤ M) : ‖∫ t in (0 : ℝ)..1, G t‖ₑ ≤ M := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ‖G t‖ₑ ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, M :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2
          (hG.mono fun t ht ht' ↦ ht (Ioc_subset_Icc_self ht')))
    _ = M := by simp

/-- **The sharp difference estimate**: if `g` is a weak derivative of `f` along `h` on `Ω` and the
segment `[x, x + h]` lies in `Ω` for every `x ∈ A`, then for `1 ≤ p ≤ ∞`,
`‖f (· + h) - f‖_{Lᵖ(A)} ≤ ‖g‖_{Lᵖ(Ω)}`. -/
theorem HasWeakLineDeriv.eLpNorm_sub_comp_add_le {Ω : Opens E} {f g : E → F} {h : E}
    (hfg : HasWeakLineDeriv μ Ω f h g) {A : Set E}
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    eLpNorm (fun x ↦ f (x + h) - f x) p (μ.restrict A) ≤ eLpNorm g p (μ.restrict Ω) := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hgm : AEStronglyMeasurable g (μ.restrict Ω) := hfg.2.1.aestronglyMeasurable
  set G : E → F := (Ω : Set E).indicator (hgm.mk g)
  have hGm : StronglyMeasurable G := hgm.stronglyMeasurable_mk.indicator hΩm
  have hgG : g =ᵐ[μ.restrict Ω] G := hgm.ae_eq_mk.trans
    (indicator_ae_eq_restrict hΩm.nullMeasurableSet).symm
  rw [eLpNorm_congr_ae ((hfg.congr_ae .rfl hgG).ae_restrict_sub_eq_intervalIntegral hA)]
  -- Minkowski's inequality, and translation invariance of `‖G‖_{Lᵖ(E)} = ‖g‖_{Lᵖ(Ω)}`
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (eLpNorm_intervalIntegral_le
    (H := fun x t ↦ G (x + t • h)) (hGm.comp_measurable (measurable_fst.add
      (measurable_snd.smul measurable_const))) hp1 fun s _ ↦ ?_)
  refine (eLpNorm_comp_measurePreserving hGm.aestronglyMeasurable
    (measurePreserving_add_right μ (s • h))).trans_le ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet,
    eLpNorm_congr_ae hgm.ae_eq_mk]

/-- **The sharp difference estimate for `W^{1,p}`**: for `f ∈ W^{k,p}(Ω; F)`, `k ≥ 1`,
`1 ≤ p ≤ ∞`, and a set `A` of points whose segment `[x, x + h]` lies in `Ω`,
`‖f (· + h) - f‖_{Lᵖ(A)} ≤ ‖Df · h‖_{Lᵖ(Ω)}`. This refines
`MemWkp.eLpNorm_sub_comp_add_le_of_one_le` (`‖h‖ ‖Df‖` with the operator norm). -/
theorem MemWkp.eLpNorm_sub_comp_add_le_weakFDeriv_apply {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
    {f : E → F} (hf : MemWkp μ Ω p k f) (hk : 1 ≤ k) (hp1 : 1 ≤ p) {A : Set E} {h : E}
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    eLpNorm (fun x ↦ f (x + h) - f x) p (μ.restrict A) ≤
      eLpNorm (fun x ↦ weakFDeriv μ Ω f x h) p (μ.restrict Ω) :=
  ((hf.hasWeakFDeriv_weakFDeriv hk).2 h).eLpNorm_sub_comp_add_le hA hp1

/-- **The difference-quotient estimate** (Evans §5.8.2, Theorem 3 (i), with constant `1`): if `g`
is a weak derivative of `f` along `v` on `Ω` and the segment `[x, x + t • v]` lies in `Ω` for every
`x ∈ A`, then for `1 ≤ p ≤ ∞`, `‖t⁻¹ (f (· + t • v) - f)‖_{Lᵖ(A)} ≤ ‖g‖_{Lᵖ(Ω)}`. -/
theorem HasWeakLineDeriv.eLpNorm_slope_le {Ω : Opens E} {f g : E → F} {v : E}
    (hfg : HasWeakLineDeriv μ Ω f v g) {A : Set E} {t : ℝ}
    (hA : ∀ x ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ Ω) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    eLpNorm (fun x ↦ t⁻¹ • (f (x + t • v) - f x)) p (μ.restrict A) ≤
      eLpNorm g p (μ.restrict Ω) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h₁ := (hfg.smul_direction t).eLpNorm_sub_comp_add_le hA hp1
  rw [show (fun x ↦ t⁻¹ • (f (x + t • v) - f x)) = t⁻¹ • fun x ↦ f (x + t • v) - f x from rfl,
    eLpNorm_const_smul]
  calc ‖t⁻¹‖ₑ * eLpNorm (fun x ↦ f (x + t • v) - f x) p (μ.restrict A)
      ≤ ‖t⁻¹‖ₑ * eLpNorm (t • g) p (μ.restrict Ω) := by gcongr
    _ = eLpNorm g p (μ.restrict Ω) := by
      rw [eLpNorm_const_smul, ← mul_assoc, ← eNorm_mul, inv_mul_cancel₀ ht, eNorm_one, one_mul]

/-- **The difference-quotient estimate for `W^{1,p}`** (Evans §5.8.2, Theorem 3 (i), with
constant `1`): for `f ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, `1 ≤ p ≤ ∞`, and a set `A` of points whose
segment `[x, x + t • v]` lies in `Ω`, `‖t⁻¹ (f (· + t • v) - f)‖_{Lᵖ(A)} ≤ ‖Df · v‖_{Lᵖ(Ω)}`. -/
theorem MemWkp.eLpNorm_slope_le {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f : E → F}
    (hf : MemWkp μ Ω p k f) (hk : 1 ≤ k) (hp1 : 1 ≤ p) {A : Set E} {t : ℝ} {v : E}
    (hA : ∀ x ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ Ω) :
    eLpNorm (fun x ↦ t⁻¹ • (f (x + t • v) - f x)) p (μ.restrict A) ≤
      eLpNorm (fun x ↦ weakFDeriv μ Ω f x v) p (μ.restrict Ω) :=
  ((hf.hasWeakFDeriv_weakFDeriv hk).2 v).eLpNorm_slope_le hA hp1

/-- The difference quotient minus the weak derivative `g` is an average of translation differences
of `g`, at the points whose segment `[x, x + t • v]` lies in `Ω`. Here `G` is any function which
agrees with `g` a.e. on `Ω`. -/
private theorem HasWeakLineDeriv.slope_sub_ae_eq {Ω : Opens E} {f g G : E → F} {v : E}
    (hfg : HasWeakLineDeriv μ Ω f v g) (hgG : g =ᵐ[μ.restrict Ω] G) {t : ℝ} (ht : t ≠ 0)
    {A : Set E} (hA : ∀ x ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ Ω) :
    (fun x ↦ t⁻¹ • (f (x + t • v) - f x) - g x) =ᵐ[μ.restrict A] fun x ↦
      ∫ s in (0 : ℝ)..1, (G (x + s • (t • v)) - G x) := by
  filter_upwards [ae_restrict_of_ae_forall_add_smul_mem Ω.isOpen hA
      ((hfg.congr_ae .rfl hgG).smul_direction t).ae_intervalIntegrable_and_sub_eq,
    ae_restrict_of_ae_restrict_of_subset (fun x hx ↦ by
      simpa using hA x hx 0 ⟨le_rfl, zero_le_one⟩) hgG] with x h₁ h₂
  have hint : IntervalIntegrable (fun s ↦ G (x + s • (t • v))) volume 0 1 :=
    (h₁.1.smul t⁻¹).congr fun s _ ↦ inv_smul_smul₀ ht _
  rw [h₁.2, h₂, intervalIntegral.integral_sub hint intervalIntegrable_const]
  simp [inv_smul_smul₀ ht]

/-- **Difference quotients converge to the weak derivative in `Lᵖ`**, `1 ≤ p < ∞`: if `g ∈ Lᵖ(Ω)`
is a weak derivative of `f` along `v` on `Ω` and `x + s • v ∈ Ω` for all `x ∈ A` and
`|s| ≤ δ` (some `δ > 0`), then `‖t⁻¹ (f (· + t • v) - f) - g‖_{Lᵖ(A)} → 0` as `t → 0`. -/
theorem HasWeakLineDeriv.tendsto_eLpNorm_slope_sub {Ω : Opens E} {f g : E → F} {v : E}
    (hfg : HasWeakLineDeriv μ Ω f v g) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hg : MemLp g p (μ.restrict Ω)) {A : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ x ∈ A, ∀ s ∈ Icc (-δ) δ, x + s • v ∈ Ω) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ t⁻¹ • (f (x + t • v) - f x) - g x) p (μ.restrict A))
      (𝓝[≠] 0) (𝓝 0) := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hgg' := hg.aestronglyMeasurable.ae_eq_mk
  set G : E → F := (Ω : Set E).indicator (hg.aestronglyMeasurable.mk g)
  have hgG : g =ᵐ[μ.restrict Ω] G := hgg'.trans
    (indicator_ae_eq_restrict hΩm.nullMeasurableSet).symm
  have hGm : StronglyMeasurable G := hg.aestronglyMeasurable.stronglyMeasurable_mk.indicator hΩm
  have hGp : MemLp G p μ := (memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2 (hg.ae_eq hgg')
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hηε⟩ := Metric.eventually_nhds_iff.1
    (ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_comp_sub_sub (μ := μ) hp1 hp hGp) ε hε)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| * ‖v‖ < η := by
    have : Continuous fun t : ℝ ↦ |t| * ‖v‖ := by fun_prop
    exact nhdsWithin_le_nhds ((this.tendsto 0).eventually (gt_mem_nhds (by simpa using hη)))
  filter_upwards [self_mem_nhdsWithin, hsmall,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) hδ)] with t ht htη htδ
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at htδ
  have hA' : ∀ x ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ Ω := fun x hx s hs ↦ by
    have hst : |s * t| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans htδ
    rw [smul_smul]
    exact hA x hx _ (abs_le.1 hst)
  rw [eLpNorm_congr_ae (hfg.slope_sub_ae_eq hgG ht hA')]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (eLpNorm_intervalIntegral_le
    ((hGm.comp_measurable (measurable_fst.add (measurable_snd.smul measurable_const))).sub
      (hGm.comp_measurable measurable_fst)) hp1 fun s hs ↦ ?_)
  have h := hηε (y := -(s • t • v)) (by
    rw [dist_zero_right, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs.1]
    exact (mul_le_of_le_one_left (by positivity) hs.2).trans_lt htη)
  simpa only [sub_neg_eq_add] using h

/-- **Difference quotients of `W^{1,p}` functions converge to the weak derivative in `Lᵖ`**,
`1 ≤ p < ∞`: for `f ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, and `x + s • v ∈ Ω` for all `x ∈ A`, `|s| ≤ δ`
(some `δ > 0`), `‖t⁻¹ (f (· + t • v) - f) - Df · v‖_{Lᵖ(A)} → 0` as `t → 0`. -/
theorem MemWkp.tendsto_eLpNorm_slope_sub {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f : E → F}
    (hf : MemWkp μ Ω p k f) (hk : 1 ≤ k) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (v : E) {A : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hA : ∀ x ∈ A, ∀ s ∈ Icc (-δ) δ, x + s • v ∈ Ω) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ t⁻¹ • (f (x + t • v) - f x) -
      weakFDeriv μ Ω f x v) p (μ.restrict A)) (𝓝[≠] 0) (𝓝 0) :=
  ((hf.hasWeakFDeriv_weakFDeriv hk).2 v).tendsto_eLpNorm_slope_sub hp1 hp
    ((ContinuousLinearMap.apply ℝ F v).comp_memLp' (hf.memLp_weakFDeriv hk)) hδ hA

end Sobolev

end PDEResLib
