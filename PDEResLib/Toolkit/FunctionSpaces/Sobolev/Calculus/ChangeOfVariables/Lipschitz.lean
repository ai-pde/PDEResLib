import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Diffeo
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.BiLipschitz

/-!
# Weak differentials under Lipschitz and bi-Lipschitz changes of variables

Let `E`, `E'` be finite-dimensional real normed spaces with additive Haar measures `μ`, `μ'`,
`F` a real Banach space, `U ⊆ E` and `V ⊆ E'` open. This file proves:

1. **Lipschitz functions are weakly differentiable**: a function `f : E → F` that is locally
   Lipschitz on `U` and has the derivative `Df x` at a.e. `x ∈ U` (for finite-dimensional `F`
   this is automatic, by Rademacher's theorem) has the weak differential `Df` on `U`. For a
   bounded `U` and finite-dimensional `F`, Lipschitz functions on `U` lie in `W^{1,p}(U)` for
   every `p` (in particular `W^{1,∞}`).
2. **The chain rule for Lipschitz changes of variables**: if `Φ : E → E'` is `L`-Lipschitz on `U`
   with `Φ(U) ⊆ V` and does not concentrate mass on compact subsets of `U`, then
   `D (u ∘ Φ)(x) = Du(Φ x) ∘ DΦ(x)` weakly on `U` for every `u` with weak differential `Du` on
   `V`, `DΦ = fderiv ℝ Φ` the a.e. derivative.
3. **`W^{1,p}` is invariant under bi-Lipschitz maps** (`E' = E`): if `T` is `L`-Lipschitz on `U`,
   `T(U) ⊆ V`, and a left inverse `S` of `T` is `L'`-Lipschitz on `V`, then `u ∘ T ∈ W^{1,p}(U)`
   for `u ∈ W^{1,p}(V)`, `1 ≤ p ≤ ∞` (no assumption on `p` is needed), with
   `‖u ∘ T‖_{Lᵖ(U)} ≤ (L' ^ n)^{1/p} ‖u‖_{Lᵖ(V)}` and
   `‖D (u ∘ T)‖_{Lᵖ(U)} ≤ L (L' ^ n)^{1/p} ‖Du‖_{Lᵖ(V)}`, `n = dim E`.

## Main results

* `PDEResLib.hasWeakFDeriv_of_locallyLipschitzOn`,
  `PDEResLib.hasWeakFDeriv_fderiv_of_lipschitzOnWith`,
  `PDEResLib.memWkp_one_of_lipschitzOnWith`.
* `PDEResLib.HasWeakFDeriv.comp_lipschitzOnWith`, `PDEResLib.MemWkp.comp_lipschitzOnWith`,
  `PDEResLib.MemWkp.weakFDeriv_comp_lipschitzOnWith_ae_eq`,
  `PDEResLib.MemWkp.eLpNorm_weakFDeriv_comp_lipschitzOnWith_le`.
* `PDEResLib.MemWkp.comp_lipschitzOnWith_of_leftInvOn`,
  `PDEResLib.eLpNorm_comp_le_of_leftInvOn_of_lipschitzOnWith`,
  `PDEResLib.MemWkp.eLpNorm_weakFDeriv_comp_lipschitzOnWith_of_leftInvOn_le`: bi-Lipschitz
  invariance of `W^{1,p}` with explicit constants.

## Implementation notes

* (1) is reduced to real-valued functions by testing against continuous linear functionals
  (`SeparatingDual`), extending `ℓ ∘ f` from a compact neighbourhood of the support of the test
  function to a globally Lipschitz function (McShane, `LipschitzOnWith.extend_real`) and using
  Mathlib's integration by parts for Lipschitz functions
  (`LipschitzWith.integral_lineDeriv_mul_eq`).
* (2) follows the proof of the `C¹` chain rule `HasWeakFDeriv.comp_contDiffOn`
  (`Sobolev/Calculus/ChangeOfVariables/Diffeo.lean`): mollify `u`; the compositions `uₙ ∘ Φ` are
  locally Lipschitz, hence weakly differentiable by (1), with the a.e. derivative
  `Duₙ(Φ x) ∘ DΦ(x)`; pass to the limit with the closure criterion
  `hasWeakFDeriv_of_tendsto_lintegral`, using `‖DΦ‖ ≤ L` on `U`.
* (3) combines (2) with the domination `(μ.restrict U).map T ≤ L' ^ n • μ.restrict V`
  (`Sobolev/Calculus/ChangeOfVariables/BiLipschitz.lean`).
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Topology Module
open scoped ENNReal NNReal ContDiff Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ### Lipschitz functions are weakly differentiable -/

section Lipschitz

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ F] [CompleteSpace F] in
/-- A compact neighbourhood of a compact `K ⊆ W` inside the open set `W` on which a function
locally Lipschitz on `W` is Lipschitz. -/
private theorem exists_compact_nhds_lipschitzOnWith {W : Set E} (hW : IsOpen W) {f : E → F}
    (hf : LocallyLipschitzOn W f) {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ K' : Set E, ∃ C : ℝ≥0, K ⊆ interior K' ∧ K' ⊆ W ∧ LipschitzOnWith C f K' := by
  obtain ⟨K', hK', hKK', hK'W⟩ := exists_compact_between hK hW hKW
  obtain ⟨C, hC⟩ := (hf.mono hK'W).exists_lipschitzOnWith_of_compact hK'
  exact ⟨K', C, hKK', hK'W, hC⟩

/-- **Locally Lipschitz functions are weakly differentiable**: if `f : E → F` is locally Lipschitz
on the open set `W` and `Df` is an a.e. strongly measurable a.e. derivative of `f` on `W`, then
`Df` is a weak differential of `f` on `W`. -/
theorem hasWeakFDeriv_of_locallyLipschitzOn {W : Opens E} {f : E → F} {Df : E → E →L[ℝ] F}
    (hf : LocallyLipschitzOn (W : Set E) f) (hDf : ∀ᵐ x ∂μ, x ∈ W → HasFDerivAt f (Df x) x)
    (hDfm : AEStronglyMeasurable Df (μ.restrict W)) : HasWeakFDeriv μ W f Df := by
  have hfi : LocallyIntegrableOn f W μ :=
    hf.continuousOn.locallyIntegrableOn W.isOpen.measurableSet
  have hDfi : LocallyIntegrableOn Df W μ := by
    rw [locallyIntegrableOn_iff W.isOpen.isLocallyClosed]
    intro K hKW hK
    obtain ⟨K', C, hKK', -, hC⟩ := exists_compact_nhds_lipschitzOnWith W.isOpen hf hK hKW
    have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    refine memLp_one_iff_integrable.1 (MemLp.of_bound (hDfm.mono_measure
      (Measure.restrict_mono hKW le_rfl)) C ?_)
    filter_upwards [(ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx ↦ hx),
      ae_restrict_of_ae hDf] with x hxK hx
    rw [← (hx (hKW hxK)).fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.1 (hKK' hxK)) hC
  refine ⟨hDfi, fun v ↦ hasWeakLineDeriv_iff_integral.2 ⟨hfi,
    (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hDfi, fun φ ↦ ?_⟩⟩
  have hDfvi : LocallyIntegrableOn (fun x ↦ Df x v) W μ :=
    (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hDfi
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro ℓ
  rw [map_neg, ← ℓ.integral_comp_comm (integrable_fderiv_testFunction_smul φ v hfi),
    ← ℓ.integral_comp_comm (TestFunction.integrable_smul φ hDfvi)]
  simp only [map_smul, smul_eq_mul]
  -- the real-valued identity, via a Lipschitz extension of `ℓ ∘ f`
  set K := tsupport (φ : E → ℝ)
  obtain ⟨K', C, hKK', -, hC⟩ :=
    exists_compact_nhds_lipschitzOnWith W.isOpen hf φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨h, hh, hEq⟩ := (ℓ.lipschitzWith.comp_lipschitzOnWith hC).extend_real
  obtain ⟨Cφ, hφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport
    φ.contDiff (by simp)
  have hibp := hh.integral_lineDeriv_mul_eq hφ φ.hasCompactSupport v (μ := μ)
  have h1 : (fun x ↦ fderiv ℝ φ x v * ℓ (f x)) = fun x ↦ -(lineDeriv ℝ φ x (-v) * h x) := by
    funext x
    rw [((φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (-v)).lineDeriv,
      map_neg, neg_mul, neg_neg]
    by_cases hxK : x ∈ K
    · rw [← hEq (interior_subset (hKK' hxK))]
      rfl
    · rw [fderiv_of_notMem_tsupport ℝ hxK, zero_apply, zero_mul, zero_mul]
  have h2 : (fun x ↦ lineDeriv ℝ h x v * φ x) =ᵐ[μ] fun x ↦ φ x * ℓ (Df x v) := by
    filter_upwards [hDf] with x hx
    by_cases hxK : x ∈ K
    · have hK'x : K' ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 (hKK' hxK)
      have hd : HasFDerivAt h (ℓ.comp (Df x)) x :=
        (ℓ.hasFDerivAt.comp x (hx (φ.tsupport_subset hxK))).congr_of_eventuallyEq
          (eventuallyEq_of_mem hK'x fun y hy ↦ (hEq hy).symm)
      rw [(hd.hasLineDerivAt v).lineDeriv, mul_comm]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero, zero_mul]
  rw [h1, integral_neg, ← integral_congr_ae h2, hibp]

/-- **Lipschitz functions are weakly differentiable** (finite-dimensional values): a function
`f : E → F` that is Lipschitz on the open set `W`, `F` finite-dimensional, has the weak
differential `fderiv ℝ f` (its a.e. derivative, Rademacher) on `W`. -/
theorem hasWeakFDeriv_fderiv_of_lipschitzOnWith [FiniteDimensional ℝ F] {W : Opens E}
    {f : E → F} {L : ℝ≥0} (hf : LipschitzOnWith L f W) : HasWeakFDeriv μ W f (fderiv ℝ f) :=
  hasWeakFDeriv_of_locallyLipschitzOn (fun _ _ ↦ ⟨L, W, self_mem_nhdsWithin, hf⟩)
    ((hf.ae_differentiableAt_of_isOpen W.isOpen).mono fun _ hx hxW ↦ (hx hxW).hasFDerivAt)
    (measurable_fderiv ℝ f).aestronglyMeasurable

/-- **Lipschitz functions are in `W^{1,p}` on bounded sets**: a function with finite-dimensional
values that is Lipschitz on a bounded open set `W` lies in `W^{1,p}(W)` for every `p`, in
particular in `W^{1,∞}(W)`; its weak differential is `fderiv ℝ f`, bounded by the Lipschitz
constant. -/
theorem memWkp_one_of_lipschitzOnWith [FiniteDimensional ℝ F] {W : Opens E}
    (hW : Bornology.IsBounded (W : Set E)) {f : E → F} {L : ℝ≥0} (hf : LipschitzOnWith L f W)
    (p : ℝ≥0∞) : MemWkp μ W p 1 f := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW.measure_lt_top.ne
  refine memWkp_one_iff.2 ⟨?_, _, hasWeakFDeriv_fderiv_of_lipschitzOnWith hf,
    MemLp.of_bound (measurable_fderiv ℝ f).aestronglyMeasurable L
      ((ae_restrict_iff' W.isOpen.measurableSet).2 (Eventually.of_forall fun x hx ↦
        norm_fderiv_le_of_lipschitzOn ℝ (W.isOpen.mem_nhds hx) hf))⟩
  rcases (W : Set E).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he, Measure.restrict_empty]
    exact memLp_measure_zero
  obtain ⟨R, hR⟩ := hW.subset_closedBall x₀
  refine MemLp.of_bound (hf.continuousOn.aestronglyMeasurable W.isOpen.measurableSet)
    (‖f x₀‖ + L * R) ((ae_restrict_iff' W.isOpen.measurableSet).2
      (Eventually.of_forall fun x hx ↦ ?_))
  have h1 := hf.dist_le_mul x hx x₀ hx₀
  have h2 : dist x x₀ ≤ R := hR hx
  calc ‖f x‖ ≤ ‖f x₀‖ + dist (f x) (f x₀) := by
        rw [dist_eq_norm]
        linarith [norm_le_norm_add_norm_sub' (f x) (f x₀)]
    _ ≤ ‖f x₀‖ + L * R := by gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)

end Lipschitz

/-! ### The chain rule for Lipschitz changes of variables -/

section ChainRule

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {μ' : Measure E'} [μ'.IsAddHaarMeasure]
  {Φ : E → E'} {U : Opens E} {V : Opens E'}

omit [μ.IsAddHaarMeasure] [CompleteSpace F] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] [μ'.IsAddHaarMeasure] in
/-- Local integrability of `x ↦ G x ∘ B x` for `G ∈ L¹_loc(U)` and a bounded measurable `B`. -/
private theorem locallyIntegrableOn_comp_of_norm_le {G : E → E' →L[ℝ] F}
    {B : E → E →L[ℝ] E'} (hG : LocallyIntegrableOn G U μ)
    (hB : AEStronglyMeasurable B (μ.restrict U)) {M : ℝ} (hM : ∀ x ∈ (U : Set E), ‖B x‖ ≤ M) :
    LocallyIntegrableOn (fun x ↦ (G x).comp (B x)) U μ := by
  rw [locallyIntegrableOn_iff U.isOpen.isLocallyClosed] at hG ⊢
  intro K hKU hK
  have hGK := hG K hKU hK
  refine (hGK.norm.const_mul M).mono'
    ((ContinuousLinearMap.compL ℝ E E' F).aestronglyMeasurable_comp₂ hGK.aestronglyMeasurable
      (hB.mono_measure (Measure.restrict_mono hKU le_rfl))) ?_
  refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_)
  calc ‖(G x).comp (B x)‖ ≤ ‖G x‖ * ‖B x‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M * ‖G x‖ := by
        rw [mul_comm]
        gcongr
        exact hM x (hKU hx)

/-- **Chain rule for weak differentials under a Lipschitz change of variables**: let `Φ` be
`L`-Lipschitz on `U` with `Φ(U) ⊆ V`, such that for every compact `K ⊆ U` the pushforward of
`μ.restrict K` is dominated by `C_K • μ'` (`C_K < ∞`). If `Du` is a weak differential of `u` on
`V`, then `x ↦ Du(Φ x) ∘ DΦ(x)` is a weak differential of `u ∘ Φ` on `U`, `DΦ = fderiv ℝ Φ` the
a.e. derivative of `Φ`. -/
theorem HasWeakFDeriv.comp_lipschitzOnWith {u : E' → F} {Du : E' → E' →L[ℝ] F}
    (h : HasWeakFDeriv μ' V u Du) {L : ℝ≥0} (hΦ : LipschitzOnWith L Φ U) (hmaps : MapsTo Φ U V)
    (hdom : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (μ.restrict K).map Φ ≤ C • μ') :
    HasWeakFDeriv μ U (u ∘ Φ) (fun x ↦ (Du (Φ x)).comp (fderiv ℝ Φ x)) := by
  have hc : ContinuousOn Φ U := hΦ.continuousOn
  have hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L := fun x hx ↦
    norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds hx) hΦ
  have hu := h.locallyIntegrableOn
  have hDu := h.locallyIntegrableOn_deriv
  refine hasWeakFDeriv_of_tendsto_lintegral (hu.comp_of_map_le hc hmaps hdom)
    (locallyIntegrableOn_comp_of_norm_le (hDu.comp_of_map_le hc hmaps hdom)
      (measurable_fderiv ℝ Φ).aestronglyMeasurable hM) fun K hK hKU ↦ ?_
  obtain ⟨C, hC, hdK⟩ := hdom K hK hKU
  have hcK := hc.mono hKU
  have hdK' := map_restrict_le_smul_restrict_image hK hcK hdK
  have hKV : MapsTo Φ K V := fun x hx ↦ hmaps (hKU hx)
  have hK' : IsCompact (Φ '' K) := hK.image_of_continuousOn hcK
  obtain ⟨δ, hδ, hK'δ⟩ := hK'.exists_subset_shrinkOpens (image_subset_iff.2 hKV)
  let W : Opens E :=
    ⟨U ∩ Φ ⁻¹' shrinkOpens V δ, hc.isOpen_inter_preimage U.isOpen (shrinkOpens V δ).isOpen⟩
  have hKW : K ⊆ W := fun x hx ↦ ⟨hKU hx, hK'δ (mem_image_of_mem Φ hx)⟩
  set φ : ℕ → ContDiffBump (0 : E') := fun n ↦ bumpOfRadius E' (1 / ((n : ℝ) + 1))
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E').comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  have hev : ∀ᶠ n in atTop, shrinkOpens V δ ≤ shrinkOpens V (φ n).rOut :=
    (hφ.eventually (Iio_mem_nhds hδ)).mono fun n hn ↦ shrinkOpens_anti hn.le
  set uₙ : ℕ → E' → F := fun n ↦ (φ n).normed μ' ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ'] u with huₙ
  refine ⟨W, fun n ↦ uₙ n ∘ Φ, fun n x ↦ (fderiv ℝ (uₙ n) (Φ x)).comp (fderiv ℝ Φ x),
    hKW, ?_, tendsto_lintegral_normed_convolution_comp_sub hu hK hcK hKV hC hdK', ?_⟩
  · filter_upwards [hev] with n hn
    have hsm : ContDiffOn ℝ ∞ (uₙ n) (shrinkOpens V δ) :=
      (contDiffOn_normed_convolution (φ n) hu).mono hn
    have hat : ∀ y ∈ shrinkOpens V δ, ContDiffAt ℝ ∞ (uₙ n) y := fun y hy ↦
      hsm.contDiffAt ((shrinkOpens V δ).isOpen.mem_nhds hy)
    refine hasWeakFDeriv_of_locallyLipschitzOn (fun x hx ↦ ?_) ?_ ?_
    · obtain ⟨K₁, t, ht, hK₁⟩ := ((hat _ hx.2).of_le (by simp)).exists_lipschitzOnWith
      refine ⟨K₁ * L, U ∩ Φ ⁻¹' t, mem_nhdsWithin_of_mem_nhds (inter_mem
        (U.isOpen.mem_nhds hx.1) ((hc.continuousAt (U.isOpen.mem_nhds hx.1)).preimage_mem_nhds
          ht)), hK₁.comp (hΦ.mono inter_subset_left) fun y hy ↦ hy.2⟩
    · filter_upwards [hΦ.ae_differentiableAt_of_isOpen (μ := μ) U.isOpen] with x hxd hxW
      exact ((hat _ hxW.2).differentiableAt (by simp)).hasFDerivAt.comp x
        (hxd hxW.1).hasFDerivAt
    · have h1 : ContinuousOn (fun x ↦ fderiv ℝ (uₙ n) (Φ x)) W :=
        (hsm.continuousOn_fderiv_of_isOpen (shrinkOpens V δ).isOpen (by simp)).comp
          (hc.mono inter_subset_left) fun x hx ↦ hx.2
      exact (ContinuousLinearMap.compL ℝ E E' F).aestronglyMeasurable_comp₂
        (h1.aestronglyMeasurable W.isOpen.measurableSet)
        (measurable_fderiv ℝ Φ).aestronglyMeasurable
  · have hlim := ENNReal.Tendsto.const_mul
      (tendsto_lintegral_normed_convolution_comp_sub hDu hK hcK hKV hC hdK')
      (Or.inr (ENNReal.coe_ne_top (r := L)))
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hev] with n hn
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' hK.measurableSet fun x hx ↦ ?_
    have hxδ : Φ x ∈ shrinkOpens V (φ n).rOut :=
      hn (hK'δ (mem_image_of_mem Φ hx))
    rw [huₙ, h.fderiv_normed_convolution (φ n) hxδ,
      ← ContinuousLinearMap.sub_comp, mul_comm]
    refine (ContinuousLinearMap.opENorm_comp_le _ _).trans ?_
    gcongr
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hM x (hKU hx))

variable {p : ℝ≥0∞} {u : E' → F} {L : ℝ≥0} {C : ℝ≥0∞}

/-- **`W^{1,p}` under Lipschitz changes of variables**: if `Φ` is `L`-Lipschitz on `U`,
`Φ(U) ⊆ V` and `(μ.restrict U).map Φ ≤ C • μ'` with `C < ∞`, then `u ∘ Φ ∈ W^{1,p}(U)` for every
`u ∈ W^{1,p}(V)` (any `p`). -/
theorem MemWkp.comp_lipschitzOnWith (h : MemWkp μ' V p 1 u) (hΦ : LipschitzOnWith L Φ U)
    (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤) (hdom : (μ.restrict U).map Φ ≤ C • μ') :
    MemWkp μ U p 1 (u ∘ Φ) := by
  have hΦm : AEMeasurable Φ (μ.restrict U) :=
    hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
  have hdomV := map_restrict_le_smul_restrict_of_mapsTo U.isOpen.measurableSet
    V.isOpen.measurableSet hΦm hmaps hdom
  obtain ⟨hu, Du, hDu, hDup⟩ := memWkp_one_iff.1 h
  refine memWkp_one_iff.2 ⟨hu.comp_of_map_le hΦm hdomV hC, _, hDu.comp_lipschitzOnWith hΦ hmaps
    fun _ _ hKU ↦ ⟨C, hC, map_restrict_le_of_subset hKU hΦm hdom⟩, ?_⟩
  have hm := (ContinuousLinearMap.compL ℝ E E' F).aestronglyMeasurable_comp₂
    (hDup.aestronglyMeasurable.comp_of_map_le hΦm hdomV)
    (measurable_fderiv ℝ Φ).aestronglyMeasurable (μ := μ.restrict U)
  exact (hDup.comp_of_map_le hΦm hdomV hC).of_le_mul hm
    (ae_restrict_of_forall_mem U.isOpen.measurableSet fun x hx ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzOn ℝ
          (U.isOpen.mem_nhds hx) hΦ) (norm_nonneg _))))

/-- **Chain rule for the weak differential** under a Lipschitz change of variables: under the
hypotheses of `MemWkp.comp_lipschitzOnWith`, `D (u ∘ Φ)(x) = Du(Φ x) ∘ DΦ(x)` for a.e. `x ∈ U`. -/
theorem MemWkp.weakFDeriv_comp_lipschitzOnWith_ae_eq (h : MemWkp μ' V p 1 u)
    (hΦ : LipschitzOnWith L Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
    (hdom : (μ.restrict U).map Φ ≤ C • μ') :
    weakFDeriv μ U (u ∘ Φ) =ᵐ[μ.restrict U]
      fun x ↦ (weakFDeriv μ' V u (Φ x)).comp (fderiv ℝ Φ x) :=
  ((h.hasWeakFDeriv_weakFDeriv le_rfl).comp_lipschitzOnWith hΦ hmaps fun _ _ hKU ↦
    ⟨C, hC, map_restrict_le_of_subset hKU
      (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet) hdom⟩).weakFDeriv_ae_eq

/-- **`Lᵖ` bound for the weak differential** under a Lipschitz change of variables:
`‖D (u ∘ Φ)‖_{Lᵖ(U)} ≤ L C^{1/p} ‖Du‖_{Lᵖ(V)}`. -/
theorem MemWkp.eLpNorm_weakFDeriv_comp_lipschitzOnWith_le (h : MemWkp μ' V p 1 u)
    (hΦ : LipschitzOnWith L Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
    (hdom : (μ.restrict U).map Φ ≤ C • μ') :
    eLpNorm (weakFDeriv μ U (u ∘ Φ)) p (μ.restrict U) ≤
      L * (C ^ (1 / p).toReal * eLpNorm (weakFDeriv μ' V u) p (μ'.restrict V)) := by
  rw [eLpNorm_congr_ae (h.weakFDeriv_comp_lipschitzOnWith_ae_eq hΦ hmaps hC hdom)]
  refine (eLpNorm_comp_fderiv_le (h.memLp_weakFDeriv le_rfl).aestronglyMeasurable hΦ.continuousOn
    (measurable_fderiv ℝ Φ).aestronglyMeasurable hmaps hdom
    (M := L) (fun x hx ↦ norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds hx) hΦ) p).trans ?_
  rw [ENNReal.ofReal_coe_nnreal]

end ChainRule

/-! ### Bi-Lipschitz invariance of `W^{1,p}` -/

section BiLipschitz

variable {U V : Opens E} {T S : E → E} {L L' : ℝ≥0} {p : ℝ≥0∞} {u : E → F}

/-- The domination constant `L' ^ dim E` of a bi-Lipschitz map, as a measure inequality on the
whole space. -/
private theorem map_restrict_le_of_leftInvOn' (hT : LipschitzOnWith L T U)
    (hS : LipschitzOnWith L' S V) (hmaps : MapsTo T U V) (hleft : LeftInvOn S T U) :
    (μ.restrict U).map T ≤ ENNReal.ofReal ((L' : ℝ) ^ finrank ℝ E) • μ :=
  (map_restrict_le_of_leftInvOn_of_lipschitzOnWith U.isOpen.measurableSet V.isOpen
    hT.continuousOn hS hmaps
    hleft).trans (by gcongr; exact Measure.restrict_le_self)

/-- **`W^{1,p}` is invariant under bi-Lipschitz maps**: if `T` is `L`-Lipschitz on `U`,
`T(U) ⊆ V`, and `T` has a left inverse `S` that is `L'`-Lipschitz on `V`, then `u ∘ T ∈ W^{1,p}(U)`
for every `u ∈ W^{1,p}(V)`, with weak differential `D (u ∘ T)(x) = Du(T x) ∘ DT(x)`
(`MemWkp.weakFDeriv_comp_lipschitzOnWith_ae_eq`). -/
theorem MemWkp.comp_lipschitzOnWith_of_leftInvOn (h : MemWkp μ V p 1 u)
    (hT : LipschitzOnWith L T U) (hS : LipschitzOnWith L' S V) (hmaps : MapsTo T U V)
    (hleft : LeftInvOn S T U) : MemWkp μ U p 1 (u ∘ T) :=
  h.comp_lipschitzOnWith hT hmaps ENNReal.ofReal_ne_top
    (map_restrict_le_of_leftInvOn' hT hS hmaps hleft)

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- **`Lᵖ` bound for bi-Lipschitz compositions**:
`‖u ∘ T‖_{Lᵖ(U)} ≤ (L' ^ dim E)^{1/p} ‖u‖_{Lᵖ(V)}`. -/
theorem eLpNorm_comp_le_of_leftInvOn_of_lipschitzOnWith
    (hu : AEStronglyMeasurable u (μ.restrict V)) (hT : ContinuousOn T U)
    (hS : LipschitzOnWith L' S V) (hmaps : MapsTo T U V) (hleft : LeftInvOn S T U) :
    eLpNorm (u ∘ T) p (μ.restrict U) ≤
      ENNReal.ofReal ((L' : ℝ) ^ finrank ℝ E) ^ (1 / p).toReal * eLpNorm u p (μ.restrict V) :=
  eLpNorm_comp_le_of_map_le hu (hT.aemeasurable U.isOpen.measurableSet)
    (map_restrict_le_of_leftInvOn_of_lipschitzOnWith U.isOpen.measurableSet V.isOpen hT hS
    hmaps hleft) p

/-- **`Lᵖ` bound for the weak differential of bi-Lipschitz compositions**:
`‖D (u ∘ T)‖_{Lᵖ(U)} ≤ L (L' ^ dim E)^{1/p} ‖Du‖_{Lᵖ(V)}`. -/
theorem MemWkp.eLpNorm_weakFDeriv_comp_lipschitzOnWith_of_leftInvOn_le (h : MemWkp μ V p 1 u)
    (hT : LipschitzOnWith L T U) (hS : LipschitzOnWith L' S V) (hmaps : MapsTo T U V)
    (hleft : LeftInvOn S T U) :
    eLpNorm (weakFDeriv μ U (u ∘ T)) p (μ.restrict U) ≤
      L * (ENNReal.ofReal ((L' : ℝ) ^ finrank ℝ E) ^ (1 / p).toReal *
        eLpNorm (weakFDeriv μ V u) p (μ.restrict V)) := by
  rw [eLpNorm_congr_ae (h.weakFDeriv_comp_lipschitzOnWith_ae_eq hT hmaps ENNReal.ofReal_ne_top
    (map_restrict_le_of_leftInvOn' hT hS hmaps hleft))]
  refine (eLpNorm_comp_fderiv_le (h.memLp_weakFDeriv le_rfl).aestronglyMeasurable hT.continuousOn
    (measurable_fderiv ℝ _).aestronglyMeasurable hmaps
    (map_restrict_le_of_leftInvOn_of_lipschitzOnWith U.isOpen.measurableSet V.isOpen
      hT.continuousOn hS hmaps
      hleft |>.trans (by gcongr; exact Measure.restrict_le_self))
    (M := L) (fun x hx ↦ norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds hx) hT) p).trans ?_
  rw [ENNReal.ofReal_coe_nnreal]

end BiLipschitz

end PDEResLib
