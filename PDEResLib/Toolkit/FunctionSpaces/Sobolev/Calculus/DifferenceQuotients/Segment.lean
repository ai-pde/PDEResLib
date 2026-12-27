import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate
import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity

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

* The integral identity is proved on the whole space for integrable `f`, `g` by mollification:
  the identity holds for the smooth mollifications, and both sides converge in `L¹(E)`
  (`setLIntegral_enorm_intervalIntegral_comp_add_smul_rpow_le` with `q = 1`). On a general `Ω` it
  is local: near a point whose segment lies in `Ω`, a smooth cutoff equal to `1` near the segment
  reduces it to the whole space (`HasWeakLineDeriv.contDiff_smul`,
  `HasWeakLineDeriv.indicator_of_ae_eq_zero`), and countably many such neighbourhoods cover the
  open set of admissible points (`TopologicalSpace.countable_cover_nhdsWithin`).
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
  have hm : Measurable fun z : E × ℝ => z.1 + z.2 • h :=
    measurable_fst.add (measurable_snd.smul measurable_const)
  have hS : MeasurableSet {z : E × ℝ | z.1 + z.2 • h ∈ N'} := hm hN'
  have h0 : (μ.prod volume) {z : E × ℝ | z.1 + z.2 • h ∈ N'} = 0 := by
    rw [Measure.prod_apply_symm hS]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t => ?_)
    change μ ((fun x => x + t • h) ⁻¹' N') = 0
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
  exact ht fun hmem => hne (hmem (hseg t htI))

/-- Functions which agree a.e. on a measurable set `S` have a.e. the same integrals along the
segments `[x, x + h]` contained in `S`. -/
theorem ae_intervalIntegral_comp_add_smul_congr {g₁ g₂ : E → F} {S : Set E} (hS : MeasurableSet S)
    (hg : g₁ =ᵐ[μ.restrict S] g₂) (h : E) :
    ∀ᵐ x ∂μ, (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ S) →
      (IntervalIntegrable (fun t => g₁ (x + t • h)) volume 0 1 ↔
        IntervalIntegrable (fun t => g₂ (x + t • h)) volume 0 1) ∧
      ∫ t in (0 : ℝ)..1, g₁ (x + t • h) = ∫ t in (0 : ℝ)..1, g₂ (x + t • h) := by
  filter_upwards [ae_ae_comp_add_smul_eq hS hg h] with x hx hseg
  have h₁ : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 → g₁ (x + t • h) = g₂ (x + t • h) := by
    filter_upwards [hx hseg] with t ht htI
    rw [uIoc_of_le zero_le_one] at htI
    exact ht (Ioc_subset_Icc_self htI)
  have h₂ : (fun t => g₁ (x + t • h)) =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)]
      fun t => g₂ (x + t • h) := (ae_restrict_iff' measurableSet_uIoc).2 h₁
  refine ⟨?_, intervalIntegral.integral_congr_ae h₁⟩
  simp only [intervalIntegrable_iff]
  exact ⟨fun hi => hi.congr_fun_ae h₂, fun hi => hi.congr_fun_ae h₂.symm⟩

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
    have hm : Measurable fun s => ‖H x s‖ₑ :=
      (hH.comp_measurable (measurable_const.prodMk measurable_id)).enorm
    calc ‖∫ s in (0 : ℝ)..1, H x s‖ₑ ^ q ≤ (∫⁻ s in Ioc (0 : ℝ) 1, ‖H x s‖ₑ) ^ q := by
          gcongr
          rw [intervalIntegral.integral_of_le zero_le_one]
          exact enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖H x s‖ₑ ^ q := by
          have := lintegral_mul_rpow_le (μ := volume.restrict (Ioc (0 : ℝ) 1)) (w := fun _ => 1)
            (h := fun s => ‖H x s‖ₑ) measurable_const hm hI1 hq
          simpa only [one_mul] using this
  have hm2 : Measurable fun z : E × ℝ => ‖H z.1 z.2‖ₑ ^ q :=
    hH.enorm.pow_const q
  calc ∫⁻ x in A, ‖∫ s in (0 : ℝ)..1, H x s‖ₑ ^ q ∂μ
      ≤ ∫⁻ x in A, (∫⁻ s in Ioc (0 : ℝ) 1, ‖H x s‖ₑ ^ q) ∂μ := lintegral_mono fun x => hpt x
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x in A, ‖H x s‖ₑ ^ q ∂μ :=
        lintegral_lintegral_swap (f := fun x s => ‖H x s‖ₑ ^ q) hm2.aemeasurable

omit [SecondCountableTopology E] [SFinite μ] in
/-- Translates along a segment: if `x + t • h ∈ S` for all `x ∈ A`, `t ∈ [0, 1]`, then
`∫₀¹ ∫_A G (x + t • h) ≤ ∫_S G`. No measurability is needed. -/
theorem lintegral_setLIntegral_comp_add_smul_le (G : E → ℝ≥0∞) {A S : Set E} {h : E}
    (hAS : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ S) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in A, G (x + t • h) ∂μ ≤ ∫⁻ y in S, G y ∂μ := by
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in A, G (x + t • h) ∂μ
      ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, ∫⁻ y in S, G y ∂μ :=
        setLIntegral_mono' measurableSet_Ioc fun t ht =>
          setLIntegral_comp_add_right_le G _ fun x hx => hAS x hx t (Ioc_subset_Icc_self ht)
    _ = ∫⁻ y in S, G y ∂μ := by simp

/-- **Averages along segments in `Lᵠ`**: if `x + t • h ∈ S` for all `x ∈ A`, `t ∈ [0, 1]`, then
`∫_A ‖∫₀¹ G (x + t • h) dt‖^q ≤ ∫_S ‖G‖^q` for `q ≥ 1`. -/
theorem setLIntegral_enorm_intervalIntegral_comp_add_smul_rpow_le {G : E → F}
    (hG : StronglyMeasurable G) {A S : Set E} {h : E}
    (hAS : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ S) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x in A, ‖∫ t in (0 : ℝ)..1, G (x + t • h)‖ₑ ^ q ∂μ ≤ ∫⁻ y in S, ‖G y‖ₑ ^ q ∂μ :=
  (setLIntegral_enorm_intervalIntegral_rpow_le (H := fun x t => G (x + t • h))
    (hG.comp_measurable (measurable_fst.add (measurable_snd.smul measurable_const))) A hq).trans
    (lintegral_setLIntegral_comp_add_smul_le (fun y => ‖G y‖ₑ ^ q) hAS)

omit [NormedSpace ℝ F] in
/-- An integrable function is integrable along almost every segment `[x, x + h]`. -/
theorem ae_intervalIntegrable_comp_add_smul {G : E → F} (hG : StronglyMeasurable G)
    (hGi : Integrable G μ) (h : E) :
    ∀ᵐ x ∂μ, IntervalIntegrable (fun t => G (x + t • h)) volume 0 1 := by
  have hm : Measurable fun z : E × ℝ => ‖G (z.1 + z.2 • h)‖ₑ :=
    (hG.comp_measurable (measurable_fst.add (measurable_snd.smul measurable_const))).enorm
  have hfin : ∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ‖G (x + t • h)‖ₑ) ∂μ < ⊤ := by
    rw [lintegral_lintegral_swap (f := fun x t => ‖G (x + t • h)‖ₑ) hm.aemeasurable]
    have := lintegral_setLIntegral_comp_add_smul_le (μ := μ) (fun y => ‖G y‖ₑ) (A := univ)
      (S := univ) (h := h) fun _ _ _ _ => mem_univ _
    simp only [Measure.restrict_univ] at this
    exact this.trans_lt hGi.2
  filter_upwards [ae_lt_top' hm.lintegral_prod_right'.aemeasurable hfin.ne] with x hx
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact ⟨(hG.comp_measurable (measurable_const.add (measurable_id.smul measurable_const)) :
    StronglyMeasurable fun t : ℝ => G (x + t • h)).aestronglyMeasurable, hx⟩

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
      HasDerivAt (fun t : ℝ => φ (x + t • h)) (fderiv ℝ φ (x + t • h) h) t := by
    intro t _
    have h₁ : HasDerivAt (fun t : ℝ => x + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    exact (hφ.differentiable one_ne_zero (x + t • h)).hasFDerivAt.comp_hasDerivAt t h₁
  have hcont : Continuous fun t : ℝ => fderiv ℝ φ (x + t • h) h :=
    ((hφ.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp

/-- The integral identity along segments on the whole space, for integrable functions with
strongly measurable representatives (by mollification). -/
private theorem ae_sub_eq_of_stronglyMeasurable {f g : E → F} {h : E}
    (hfg : HasWeakLineDeriv μ ⊤ f h g) (hfm : StronglyMeasurable f) (hgm : StronglyMeasurable g)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, f (x + h) - f x = ∫ t in (0 : ℝ)..1, g (x + t • h) := by
  set ρ : ℕ → ContDiffBump (0 : E) := fun n => bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  set Fn : ℕ → E → F := fun n => (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  set Gn : ℕ → E → F := fun n => (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hloc : LocallyIntegrableOn f (⊤ : Opens E) μ := hfg.1
  have hmem : ∀ n (x : E), x ∈ shrinkOpens (⊤ : Opens E) (ρ n).rOut := fun n x => by simp
  have hsmooth : ∀ n, ContDiff ℝ ∞ (Fn n) := fun n => by
    have := contDiffOn_normed_convolution (μ := μ) (ρ n) hloc
    rwa [shrinkOpens_top, Opens.coe_top, contDiffOn_univ] at this
  have hderiv : ∀ n x, fderiv ℝ (Fn n) x h = Gn n x := fun n x => by
    rw [fderiv_normed_convolution_apply (ρ n) hloc (hmem n x) h]
    exact hfg.convolution_fderiv_apply_eq (ρ n).contDiff_normed
      (support_normed_subset_closedBall (ρ n)) (hmem n x)
  have hGc : ∀ n, Continuous (Gn n) := fun n => by
    have : Gn n = fun x => fderiv ℝ (Fn n) x h := funext fun x => (hderiv n x).symm
    rw [this]
    exact ((hsmooth n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hFc : ∀ n, Continuous (Fn n) := fun n => (hsmooth n).continuous
  have hftc : ∀ n x, Fn n (x + h) - Fn n x = ∫ t in (0 : ℝ)..1, Gn n (x + t • h) := fun n x => by
    rw [sub_eq_intervalIntegral_fderiv ((hsmooth n).of_le (by simp)) x h]
    simp only [hderiv]
  have hFl : Tendsto (fun n => eLpNorm (Fn n - f) 1 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub hρ le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 hf)
  have hGl : Tendsto (fun n => eLpNorm (Gn n - g) 1 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub hρ le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 hg)
  -- the defect `D`
  set D : E → F := fun x => f (x + h) - f x - ∫ t in (0 : ℝ)..1, g (x + t • h)
  have hseg : Measurable fun z : E × ℝ => z.1 + z.2 • h :=
    measurable_fst.add (measurable_snd.smul measurable_const)
  have hDm : StronglyMeasurable D := by
    have h₁ : StronglyMeasurable fun x => ∫ t in Ioc (0 : ℝ) 1, g (x + t • h) :=
      (hgm.comp_measurable hseg).integral_prod_right'
    have h₂ : D = fun x => f (x + h) - f x - ∫ t in Ioc (0 : ℝ) 1, g (x + t • h) :=
      funext fun x => by simp only [D, intervalIntegral.integral_of_le zero_le_one]
    rw [h₂]
    exact ((hfm.comp_measurable (measurable_add_const h)).sub hfm).sub h₁
  have hbound : ∀ n, ∫⁻ x, ‖D x‖ₑ ∂μ ≤
      2 * eLpNorm (Fn n - f) 1 μ + eLpNorm (Gn n - g) 1 μ := by
    intro n
    set a : E → F := Fn n - f
    have ham : StronglyMeasurable a := (hFc n).stronglyMeasurable.sub hfm
    have hbm : StronglyMeasurable (Gn n - g) := (hGc n).stronglyMeasurable.sub hgm
    have hpt : ∀ᵐ x ∂μ, ‖D x‖ₑ ≤ ‖a (x + h)‖ₑ + ‖a x‖ₑ +
        ‖∫ t in (0 : ℝ)..1, (Gn n - g) (x + t • h)‖ₑ := by
      filter_upwards [ae_intervalIntegrable_comp_add_smul hgm hg h] with x hx
      have hGi : IntervalIntegrable (fun t => Gn n (x + t • h)) volume 0 1 :=
        ((hGc n).comp (by fun_prop)).intervalIntegrable 0 1
      have heq : D x = (∫ t in (0 : ℝ)..1, (Gn n - g) (x + t • h)) - (a (x + h) - a x) := by
        simp only [D, a, Pi.sub_apply]
        rw [intervalIntegral.integral_sub hGi hx, ← hftc n x]
        abel
      rw [heq]
      calc _ ≤ ‖∫ t in (0 : ℝ)..1, (Gn n - g) (x + t • h)‖ₑ + ‖a (x + h) - a x‖ₑ := enorm_sub_le
        _ ≤ ‖∫ t in (0 : ℝ)..1, (Gn n - g) (x + t • h)‖ₑ + (‖a (x + h)‖ₑ + ‖a x‖ₑ) :=
          add_le_add le_rfl enorm_sub_le
        _ = _ := add_comm _ _
    have h₁ : ∫⁻ x, ‖a (x + h)‖ₑ ∂μ = eLpNorm a 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm ham.aestronglyMeasurable]
      exact lintegral_add_right_eq_self (fun x => ‖a x‖ₑ) h
    have h₂ : ∫⁻ x, ‖∫ t in (0 : ℝ)..1, (Gn n - g) (x + t • h)‖ₑ ∂μ ≤ eLpNorm (Gn n - g) 1 μ := by
      have := setLIntegral_enorm_intervalIntegral_comp_add_smul_rpow_le (μ := μ) hbm
        (A := univ) (S := univ) (h := h) (fun _ _ _ _ => mem_univ _) le_rfl
      simpa [eLpNorm_one_eq_lintegral_eNorm hbm.aestronglyMeasurable] using this
    calc ∫⁻ x, ‖D x‖ₑ ∂μ
        ≤ ∫⁻ x, ‖a (x + h)‖ₑ + ‖a x‖ₑ + ‖∫ t in (0 : ℝ)..1, (Gn n - g) (x + t • h)‖ₑ ∂μ :=
          lintegral_mono_ae hpt
      _ = ∫⁻ x, ‖a (x + h)‖ₑ ∂μ + ∫⁻ x, ‖a x‖ₑ ∂μ +
            ∫⁻ x, ‖∫ t in (0 : ℝ)..1, (Gn n - g) (x + t • h)‖ₑ ∂μ := by
          rw [lintegral_add_left (f := fun x => ‖a (x + h)‖ₑ + ‖a x‖ₑ)
            ((ham.comp_measurable (measurable_add_const h)).enorm.add ham.enorm),
            lintegral_add_left (f := fun x => ‖a (x + h)‖ₑ)
            (ham.comp_measurable (measurable_add_const h)).enorm]
      _ ≤ 2 * eLpNorm (Fn n - f) 1 μ + eLpNorm (Gn n - g) 1 μ := by
          rw [h₁, ← eLpNorm_one_eq_lintegral_eNorm ham.aestronglyMeasurable, two_mul]
          exact add_le_add le_rfl h₂
  have hlim : Tendsto (fun n => 2 * eLpNorm (Fn n - f) 1 μ + eLpNorm (Gn n - g) 1 μ) atTop
      (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul hFl (Or.inr ENNReal.ofNat_ne_top)).add hGl
  have h0 : ∫⁻ x, ‖D x‖ₑ ∂μ = 0 := le_antisymm (ge_of_tendsto' hlim hbound) zero_le
  rw [lintegral_eq_zero_iff hDm.enorm] at h0
  filter_upwards [h0] with x hx
  simpa [D, sub_eq_zero] using hx

/-- The integral identity along segments on the whole space, for integrable functions. -/
private theorem ae_sub_eq_of_integrable {f g : E → F} {h : E} (hfg : HasWeakLineDeriv μ ⊤ f h g)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, IntervalIntegrable (fun t => g (x + t • h)) volume 0 1 ∧
      f (x + h) - f x = ∫ t in (0 : ℝ)..1, g (x + t • h) := by
  have hff := hf.1.ae_eq_mk
  have hgg := hg.1.ae_eq_mk
  have hfg' : HasWeakLineDeriv μ ⊤ (hf.1.mk f) h (hg.1.mk g) :=
    hfg.congr_ae (by simpa using hff) (by simpa using hgg)
  have key := ae_sub_eq_of_stronglyMeasurable hfg' hf.1.stronglyMeasurable_mk
    hg.1.stronglyMeasurable_mk (hf.congr hff) (hg.congr hgg)
  have hshift : (fun x => f (x + h)) =ᵐ[μ] fun x => hf.1.mk f (x + h) :=
    (measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp hff
  filter_upwards [key, hff, hshift, ae_intervalIntegrable_comp_add_smul
    hg.1.stronglyMeasurable_mk (hg.congr hgg) h, ae_intervalIntegral_comp_add_smul_congr
    MeasurableSet.univ (by simpa using hgg) h] with x h1 h2 h3 h4 h5
  have h5' := h5 fun _ _ => mem_univ _
  exact ⟨h5'.1.2 h4, by rw [h3, h2, h1, h5'.2]⟩

/-- **Weak derivatives integrate along segments** (integrability and the identity): if `g` is a
weak derivative of `f` along `h` on `Ω`, then for `μ`-a.e. `x` whose segment `[x, x + h]` lies in
`Ω`, `t ↦ g (x + t • h)` is integrable on `[0, 1]` and `f (x + h) - f x = ∫₀¹ g (x + t • h) dt`. -/
theorem HasWeakLineDeriv.ae_intervalIntegrable_and_sub_eq {Ω : Opens E} {f g : E → F} {h : E}
    (hfg : HasWeakLineDeriv μ Ω f h g) :
    ∀ᵐ x ∂μ, (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) →
      IntervalIntegrable (fun t => g (x + t • h)) volume 0 1 ∧
        f (x + h) - f x = ∫ t in (0 : ℝ)..1, g (x + t • h) := by
  set B : Set E := {x | ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω}
  set P : E → Prop := fun x => IntervalIntegrable (fun t => g (x + t • h)) volume 0 1 ∧
    f (x + h) - f x = ∫ t in (0 : ℝ)..1, g (x + t • h)
  -- the statement near a point of `B`, by a cutoff and the case of the whole space
  have hloc : ∀ x₀ ∈ B, ∃ U ∈ 𝓝 x₀, ∀ᵐ x ∂μ, x ∈ U → P x := by
    intro x₀ hx₀
    set S : Set E := (fun t : ℝ => x₀ + t • h) '' Icc 0 1
    have hS : IsCompact S := isCompact_Icc.image (by fun_prop)
    have hSΩ : S ⊆ Ω := by
      rintro _ ⟨t, ht, rfl⟩
      exact hx₀ t ht
    obtain ⟨δ, hδ, hδΩ⟩ := hS.exists_cthickening_subset_open Ω.isOpen hSΩ
    obtain ⟨χ, hχs, hχc, hχΩ, hχ1⟩ :=
      exists_contDiff_eqOn_one_tsupport_subset hS.cthickening Ω.isOpen hδΩ
    set V : Set E := thickening δ S
    have hVΩ : V ⊆ Ω := (thickening_subset_cthickening δ S).trans hδΩ
    have hV : ∀ x ∈ ball x₀ δ, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ V := by
      intro x hx t ht
      rw [mem_thickening_iff]
      exact ⟨x₀ + t • h, ⟨t, ht, rfl⟩, by rwa [dist_add_right]⟩
    have hχV : ∀ y ∈ V, χ y = 1 := fun y hy => hχ1 (thickening_subset_cthickening δ S hy)
    have hdχV : ∀ y ∈ V, fderiv ℝ χ y = 0 := fun y hy => by
      have : χ =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
        eventually_of_mem (isOpen_thickening.mem_nhds hy) hχV
      rw [this.fderiv_eq, fderiv_const_apply]
    have hoff : ∀ y, y ∉ tsupport χ → χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
    have hoff' : ∀ y, y ∉ tsupport χ → fderiv ℝ χ y = 0 := fun y hy =>
      Function.notMem_support.1 fun h' => hy (support_fderiv_subset ℝ h')
    have hext := (hfg.contDiff_smul hχs).indicator_of_ae_eq_zero hχc hχΩ
      (Eventually.of_forall fun y hy => by simp [hoff y hy])
      (Eventually.of_forall fun y hy => by simp [hoff y hy, hoff' y hy]) ⊤
    have hint : ∀ {u : E → F}, LocallyIntegrableOn u (⊤ : Opens E) μ →
        (∀ y, y ∉ tsupport χ → u y = 0) → Integrable u μ := by
      intro u hu hu0
      rw [Opens.coe_top, locallyIntegrableOn_univ] at hu
      exact (integrableOn_iff_integrable_of_support_subset fun y hy => by
        by_contra hy'
        exact hy (hu0 y hy')).1 (hu.integrableOn_isCompact hχc)
    have hfi := hint hext.1 fun y hy => by simp [hoff y hy]
    have hgi := hint hext.2.1 fun y hy => by simp [hoff y hy, hoff' y hy]
    refine ⟨ball x₀ δ, ball_mem_nhds x₀ hδ, ?_⟩
    filter_upwards [ae_sub_eq_of_integrable hext hfi hgi] with x hxe hx
    have hfeq : ∀ y ∈ V, (Ω : Set E).indicator (fun y => χ y • f y) y = f y := fun y hy => by
      simp [indicator_of_mem (hVΩ hy), hχV y hy]
    have hgeq : ∀ y ∈ V, (Ω : Set E).indicator (fun y => χ y • g y + fderiv ℝ χ y h • f y) y =
        g y := fun y hy => by
      simp [indicator_of_mem (hVΩ hy), hχV y hy, hdχV y hy]
    have hseq : EqOn (fun t : ℝ => (Ω : Set E).indicator
        (fun y => χ y • g y + fderiv ℝ χ y h • f y) (x + t • h)) (fun t : ℝ => g (x + t • h))
        (uIcc 0 1) := fun t ht =>
      hgeq _ (hV x hx t (by rwa [uIcc_of_le zero_le_one] at ht))
    refine ⟨hxe.1.congr fun t ht => hseq (uIoc_subset_uIcc ht), ?_⟩
    have h0 : x ∈ V := by simpa using hV x hx 0 ⟨le_rfl, zero_le_one⟩
    have h1 : x + h ∈ V := by simpa using hV x hx 1 ⟨zero_le_one, le_rfl⟩
    rw [← hfeq _ h1, ← hfeq _ h0, hxe.2, intervalIntegral.integral_congr hseq]
  -- a countable cover of `B`
  choose! U hU hP using hloc
  obtain ⟨T, hTB, hTc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := B) (f := U) fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx)
  have hall : ∀ᵐ x ∂μ, ∀ y ∈ T, x ∈ U y → P x := (ae_ball_iff hTc).2 fun y hy => hP y (hTB hy)
  filter_upwards [hall] with x hx hxB
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hxB)
  exact hx y hy hxy

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A property holding a.e. among the points whose segment `[x, x + h]` lies in the open set `Ω`
holds a.e. on every set `A` of such points. -/
theorem ae_restrict_of_ae_forall_add_smul_mem {Ω : Set E} (hΩ : IsOpen Ω) {A : Set E} {h : E}
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) {P : E → Prop}
    (H : ∀ᵐ x ∂μ, (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) → P x) : ∀ᵐ x ∂μ.restrict A, P x :=
  ae_restrict_of_ae_restrict_of_subset
    (show A ⊆ {x | ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω} from fun x hx => hA x hx)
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
    (hfg.ae_intervalIntegrable_and_sub_eq.mono fun _ hx hseg => (hx hseg).2)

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
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ‖G t‖ₑ ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, M :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2
          (hG.mono fun t ht ht' => ht (Ioc_subset_Icc_self ht')))
    _ = M := by simp

/-- **The sharp difference estimate**: if `g` is a weak derivative of `f` along `h` on `Ω` and the
segment `[x, x + h]` lies in `Ω` for every `x ∈ A`, then for `1 ≤ p ≤ ∞`,
`‖f (· + h) - f‖_{Lᵖ(A)} ≤ ‖g‖_{Lᵖ(Ω)}`. -/
theorem HasWeakLineDeriv.eLpNorm_sub_comp_add_le {Ω : Opens E} {f g : E → F} {h : E}
    (hfg : HasWeakLineDeriv μ Ω f h g) {A : Set E}
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    eLpNorm (fun x => f (x + h) - f x) p (μ.restrict A) ≤ eLpNorm g p (μ.restrict Ω) := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hgm : AEStronglyMeasurable g (μ.restrict Ω) := hfg.2.1.aestronglyMeasurable
  set g' := hgm.mk g
  have hgg' : g =ᵐ[μ.restrict Ω] g' := hgm.ae_eq_mk
  have hid : (fun x => f (x + h) - f x) =ᵐ[μ.restrict A]
      fun x => ∫ t in (0 : ℝ)..1, g' (x + t • h) :=
    ae_restrict_of_ae_forall_add_smul_mem Ω.isOpen hA (by
      filter_upwards [hfg.ae_intervalIntegrable_and_sub_eq,
        ae_intervalIntegral_comp_add_smul_congr hΩm hgg' h] with x h₁ h₂ hseg
      rw [(h₁ hseg).2, (h₂ hseg).2])
  have hgm' := hgm.stronglyMeasurable_mk
  have hpath : Measurable (fun z : E × ℝ => z.1 + z.2 • h) :=
    measurable_fst.add (measurable_snd.smul measurable_const)
  have hm : AEStronglyMeasurable (fun x => ∫ t in (0 : ℝ)..1, g' (x + t • h))
      (μ.restrict A) := by
    rw [show (fun x => ∫ t in (0 : ℝ)..1, g' (x + t • h)) =
      (fun x => ∫ t in Ioc (0 : ℝ) 1, g' (x + t • h)) from
      funext fun _ => intervalIntegral.integral_of_le zero_le_one]
    exact ((hgm'.comp_measurable hpath).integral_prod_right').aestronglyMeasurable
  rw [eLpNorm_congr_ae hid]
  rcases eq_or_ne p ⊤ with rfl | hp
  · -- `p = ∞`: an a.e. bound along a.e. segment
    set M := eLpNorm g ⊤ (μ.restrict Ω)
    have hM : ∀ᵐ y ∂μ, y ∈ (Ω : Set E) → ‖g' y‖ₑ ≤ M := by
      refine (ae_restrict_iff' hΩm).1 ?_
      filter_upwards [hgg', ae_le_eLpNormEssSup (f := g) (μ := μ.restrict Ω)] with y h₁ h₂
      rw [← h₁]
      simpa only [M, eLpNorm_exponent_top hgm] using h₂
    rw [eLpNorm_exponent_top hm]
    refine eLpNormEssSup_le_of_ae_enorm_bound (ae_restrict_of_ae_forall_add_smul_mem Ω.isOpen hA ?_)
    filter_upwards [ae_ae_add_smul_notMem (ae_iff.1 hM) h] with x hx hseg
    refine enorm_intervalIntegral_le_of_ae_le ?_
    filter_upwards [hx] with t ht htI
    by_contra hlt
    exact ht fun h' => hlt (h' (hseg t htI))
  · -- `p < ∞`: Jensen's inequality
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
    rw [eLpNorm_congr_ae hgg', eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hgm'.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    exact setLIntegral_enorm_intervalIntegral_comp_add_smul_rpow_le hgm.stronglyMeasurable_mk hA hq

/-- **The sharp difference estimate for `W^{1,p}`**: for `f ∈ W^{k,p}(Ω; F)`, `k ≥ 1`,
`1 ≤ p ≤ ∞`, and a set `A` of points whose segment `[x, x + h]` lies in `Ω`,
`‖f (· + h) - f‖_{Lᵖ(A)} ≤ ‖Df · h‖_{Lᵖ(Ω)}`. This refines
`MemWkp.eLpNorm_sub_comp_add_le_of_one_le` (`‖h‖ ‖Df‖` with the operator norm). -/
theorem MemWkp.eLpNorm_sub_comp_add_le_weakFDeriv_apply {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
    {f : E → F} (hf : MemWkp μ Ω p k f) (hk : 1 ≤ k) (hp1 : 1 ≤ p) {A : Set E} {h : E}
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    eLpNorm (fun x => f (x + h) - f x) p (μ.restrict A) ≤
      eLpNorm (fun x => weakFDeriv μ Ω f x h) p (μ.restrict Ω) :=
  ((hf.hasWeakFDeriv_weakFDeriv hk).2 h).eLpNorm_sub_comp_add_le hA hp1

/-- **The difference-quotient estimate** (Evans §5.8.2, Theorem 3 (i), with constant `1`): if `g`
is a weak derivative of `f` along `v` on `Ω` and the segment `[x, x + t • v]` lies in `Ω` for every
`x ∈ A`, then for `1 ≤ p ≤ ∞`, `‖t⁻¹ (f (· + t • v) - f)‖_{Lᵖ(A)} ≤ ‖g‖_{Lᵖ(Ω)}`. -/
theorem HasWeakLineDeriv.eLpNorm_slope_le {Ω : Opens E} {f g : E → F} {v : E}
    (hfg : HasWeakLineDeriv μ Ω f v g) {A : Set E} {t : ℝ}
    (hA : ∀ x ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ Ω) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    eLpNorm (fun x => t⁻¹ • (f (x + t • v) - f x)) p (μ.restrict A) ≤
      eLpNorm g p (μ.restrict Ω) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h₁ := (hfg.smul_direction t).eLpNorm_sub_comp_add_le hA hp1
  rw [show (fun x => t⁻¹ • (f (x + t • v) - f x)) = t⁻¹ • fun x => f (x + t • v) - f x from rfl,
    eLpNorm_const_smul]
  calc ‖t⁻¹‖ₑ * eLpNorm (fun x => f (x + t • v) - f x) p (μ.restrict A)
      ≤ ‖t⁻¹‖ₑ * eLpNorm (t • g) p (μ.restrict Ω) := by gcongr
    _ = eLpNorm g p (μ.restrict Ω) := by
      rw [eLpNorm_const_smul, ← mul_assoc, ← enorm_mul, inv_mul_cancel₀ ht, enorm_one, one_mul]

/-- **The difference-quotient estimate for `W^{1,p}`** (Evans §5.8.2, Theorem 3 (i), with
constant `1`): for `f ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, `1 ≤ p ≤ ∞`, and a set `A` of points whose
segment `[x, x + t • v]` lies in `Ω`, `‖t⁻¹ (f (· + t • v) - f)‖_{Lᵖ(A)} ≤ ‖Df · v‖_{Lᵖ(Ω)}`. -/
theorem MemWkp.eLpNorm_slope_le {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f : E → F}
    (hf : MemWkp μ Ω p k f) (hk : 1 ≤ k) (hp1 : 1 ≤ p) {A : Set E} {t : ℝ} {v : E}
    (hA : ∀ x ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ Ω) :
    eLpNorm (fun x => t⁻¹ • (f (x + t • v) - f x)) p (μ.restrict A) ≤
      eLpNorm (fun x => weakFDeriv μ Ω f x v) p (μ.restrict Ω) :=
  ((hf.hasWeakFDeriv_weakFDeriv hk).2 v).eLpNorm_slope_le hA hp1

/-- **Difference quotients converge to the weak derivative in `Lᵖ`**, `1 ≤ p < ∞`: if `g ∈ Lᵖ(Ω)`
is a weak derivative of `f` along `v` on `Ω` and `x + s • v ∈ Ω` for all `x ∈ A` and
`|s| ≤ δ` (some `δ > 0`), then `‖t⁻¹ (f (· + t • v) - f) - g‖_{Lᵖ(A)} → 0` as `t → 0`. -/
theorem HasWeakLineDeriv.tendsto_eLpNorm_slope_sub {Ω : Opens E} {f g : E → F} {v : E}
    (hfg : HasWeakLineDeriv μ Ω f v g) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hg : MemLp g p (μ.restrict Ω)) {A : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ x ∈ A, ∀ s ∈ Icc (-δ) δ, x + s • v ∈ Ω) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => t⁻¹ • (f (x + t • v) - f x) - g x) p (μ.restrict A))
      (𝓝[≠] 0) (𝓝 0) := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  set g' := hg.aestronglyMeasurable.mk g
  have hgg' : g =ᵐ[μ.restrict Ω] g' := hg.aestronglyMeasurable.ae_eq_mk
  set G : E → F := (Ω : Set E).indicator g'
  have hGm : StronglyMeasurable G := hg.aestronglyMeasurable.stronglyMeasurable_mk.indicator hΩm
  have hGp : MemLp G p μ := (memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2 (hg.ae_eq hgg')
  -- the points whose segment `[x, x + t • v]` lies in `Ω`
  set B : ℝ → Set E := fun t => {x | ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ Ω}
  have hBm : ∀ t, MeasurableSet (B t) := fun t =>
    (isOpen_setOf_forall_add_smul_mem Ω.isOpen (t • v)).measurableSet
  have hAB : ∀ t, |t| ≤ δ → A ⊆ B t := by
    intro t ht x hx s hs
    rw [smul_smul]
    refine hA x hx _ ⟨?_, ?_⟩ <;>
      nlinarith [abs_le.1 ht, hs.1, hs.2, abs_nonneg t, mul_le_mul_of_nonneg_left hs.2 hδ.le]
  -- on `B t`, the difference quotient minus `g` is an average of translation differences
  have hrep : ∀ t : ℝ, t ≠ 0 →
      (fun x => t⁻¹ • (f (x + t • v) - f x) - g x) =ᵐ[μ.restrict (B t)]
        fun x => ∫ s in (0 : ℝ)..1, (G (x + s • (t • v)) - G x) := by
    intro t ht
    have hseg : ∀ x ∈ B t, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ Ω := fun x hx => hx
    filter_upwards [ae_restrict_of_ae_forall_add_smul_mem Ω.isOpen hseg
      (hfg.smul_direction t).ae_intervalIntegrable_and_sub_eq,
      ae_restrict_of_ae_forall_add_smul_mem Ω.isOpen hseg
        (ae_intervalIntegral_comp_add_smul_congr hΩm hgg' (t • v)),
      ae_restrict_of_ae_restrict_of_subset (fun x (hx : x ∈ B t) => by
        simpa using hx 0 ⟨le_rfl, zero_le_one⟩) hgg', ae_restrict_mem (hBm t)]
      with x h₁ h₂ h₃ hx
    have hx0 : x ∈ (Ω : Set E) := by simpa using hx 0 ⟨le_rfl, zero_le_one⟩
    have hGeq : EqOn (fun s : ℝ => G (x + s • (t • v))) (fun s => g' (x + s • (t • v)))
        (uIcc 0 1) := fun s hs =>
      indicator_of_mem (hx s (by rwa [uIcc_of_le zero_le_one] at hs)) _
    have hint : IntervalIntegrable (fun s => g (x + s • (t • v))) volume 0 1 := by
      have := h₁.1.smul t⁻¹
      refine this.congr fun s _ => ?_
      simp [smul_smul, inv_mul_cancel₀ ht]
    have hintG : IntervalIntegrable (fun s => G (x + s • (t • v))) volume 0 1 :=
      (h₂.1.1 hint).congr fun s hs => (hGeq (uIoc_subset_uIcc hs)).symm
    have hI : f (x + t • v) - f x = t • ∫ s in (0 : ℝ)..1, g (x + s • (t • v)) := by
      rw [h₁.2]
      simp only [Pi.smul_apply, intervalIntegral.integral_smul]
    rw [intervalIntegral.integral_sub hintG intervalIntegrable_const,
      intervalIntegral.integral_const, hI, inv_smul_smul₀ ht, h₂.2,
      intervalIntegral.integral_congr hGeq.symm, h₃]
    simp [G, indicator_of_mem hx0]
  -- the estimate
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := Metric.eventually_nhds_iff.1
    (ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_comp_sub_sub (μ := μ) hp1 hp hGp) ε hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ (η / (‖v‖ + 1)), lt_min hδ (by positivity), fun t ht ht0 => ?_⟩
  rw [Real.dist_eq, sub_zero, lt_min_iff] at ht
  have ht0' : t ≠ 0 := ht0
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono (hAB t ht.1.le) le_rfl)).trans ?_
  have hH : StronglyMeasurable (Function.uncurry fun x s => G (x + s • (t • v)) - G x) :=
    ((hGm.comp_measurable (measurable_fst.add (measurable_snd.smul measurable_const))).sub
      (hGm.comp_measurable measurable_fst) :
        StronglyMeasurable fun z : E × ℝ => G (z.1 + z.2 • (t • v)) - G z.1)
  have hm : AEStronglyMeasurable (fun x => ∫ s in (0 : ℝ)..1, G (x + s • (t • v)) - G x)
      (μ.restrict (B t)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hH.integral_prod_right'.aestronglyMeasurable
  rw [eLpNorm_congr_ae (hrep t ht0'), eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm]
  have hbd : ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫⁻ x in B t, ‖G (x + s • (t • v)) - G x‖ₑ ^ p.toReal ∂μ ≤ ε ^ p.toReal := by
    intro s hs
    have hw : dist (-(s • t • v)) 0 < η := by
      rw [dist_zero_right, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hs.1]
      calc s * (|t| * ‖v‖) ≤ 1 * (|t| * (‖v‖ + 1)) := by
            gcongr
            · exact hs.2
            · linarith
        _ < η / (‖v‖ + 1) * (‖v‖ + 1) := by
            rw [one_mul]
            exact mul_lt_mul_of_pos_right ht.2 (by positivity)
        _ = η := div_mul_cancel₀ η (by positivity)
    have h₁ := hηε hw
    simp only [sub_neg_eq_add] at h₁
    have hD : AEStronglyMeasurable (fun x => G (x + s • (t • v)) - G x) μ :=
      ((hGm.comp_measurable (measurable_add_const _)).sub hGm).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hD] at h₁
    have h₂ := ENNReal.rpow_le_rpow h₁ hq0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h₂
    exact (setLIntegral_le_lintegral _ _).trans h₂
  calc (∫⁻ x in B t, ‖∫ s in (0 : ℝ)..1, (G (x + s • (t • v)) - G x)‖ₑ ^ p.toReal ∂μ) ^
        (1 / p.toReal)
      ≤ (∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x in B t, ‖G (x + s • (t • v)) - G x‖ₑ ^ p.toReal ∂μ) ^
          (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (setLIntegral_enorm_intervalIntegral_rpow_le hH (B t) hq)
          (by positivity)
    _ ≤ (∫⁻ _s in Ioc (0 : ℝ) 1, ε ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioc hbd) (by positivity)
    _ = ε := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
          ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- **Difference quotients of `W^{1,p}` functions converge to the weak derivative in `Lᵖ`**,
`1 ≤ p < ∞`: for `f ∈ W^{k,p}(Ω; F)`, `k ≥ 1`, and `x + s • v ∈ Ω` for all `x ∈ A`, `|s| ≤ δ`
(some `δ > 0`), `‖t⁻¹ (f (· + t • v) - f) - Df · v‖_{Lᵖ(A)} → 0` as `t → 0`. -/
theorem MemWkp.tendsto_eLpNorm_slope_sub {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f : E → F}
    (hf : MemWkp μ Ω p k f) (hk : 1 ≤ k) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (v : E) {A : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hA : ∀ x ∈ A, ∀ s ∈ Icc (-δ) δ, x + s • v ∈ Ω) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => t⁻¹ • (f (x + t • v) - f x) -
      weakFDeriv μ Ω f x v) p (μ.restrict A)) (𝓝[≠] 0) (𝓝 0) :=
  ((hf.hasWeakFDeriv_weakFDeriv hk).2 v).tendsto_eLpNorm_slope_sub hp1 hp
    ((ContinuousLinearMap.apply ℝ F v).comp_memLp' (hf.memLp_weakFDeriv hk)) hδ hA

end Sobolev

end PDEResLib
