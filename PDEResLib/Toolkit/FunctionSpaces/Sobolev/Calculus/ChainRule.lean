import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic

/-!
# The chain rule for weak derivatives

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open,
`F`, `H` real Banach spaces and `G : F → H` a `C¹` map with bounded derivative, `‖DG‖ ≤ C`. This
file proves the chain rule `D(G ∘ u) = DG(u) ∘ Du` for weak differentials
(`Sobolev/Basic/Defs.lean`) and its consequences in `W^{1,p}(Ω; F)` (Evans §5.10, Problem 17).

## Main results

* `PDEResLib.HasWeakFDeriv.comp_contDiff`: if `Du` is a weak differential of `u` on `Ω`, then
  `x ↦ DG(u x) ∘ Du x` is a weak differential of `G ∘ u` on `Ω`. Only local integrability of `u`
  and `Du` is used, so there is no condition on `p`. The scalar form
  `PDEResLib.HasWeakFDeriv.comp_contDiff_real` (`G : ℝ → ℝ`, `D(G ∘ u) = G'(u) • Du`) is the input
  of the truncation results (`Sobolev/Calculus/Truncation.lean`).
* `PDEResLib.MemWkp.comp_contDiff`: `u ∈ W^{1,p}(Ω; F)` and `G ∘ u ∈ Lᵖ(Ω)` give
  `G ∘ u ∈ W^{1,p}(Ω; H)`; the `Lᵖ` condition holds when `G 0 = 0`
  (`PDEResLib.MemWkp.comp_contDiff_of_map_zero`) or `μ Ω < ∞`
  (`PDEResLib.MemWkp.comp_contDiff_of_measure_ne_top`).
* `PDEResLib.MemWkp.weakFDeriv_comp_contDiff`: `D(G ∘ u) = DG(u) ∘ Du` a.e. on `Ω`, and the bound
  `PDEResLib.MemWkp.eLpNorm_weakFDeriv_comp_contDiff_le`: `‖D(G ∘ u)‖_p ≤ C ‖Du‖_p`.
* `Lᵖ` bounds for compositions with an `L`-Lipschitz map:
  `PDEResLib.eLpNorm_comp_le_of_lipschitzWith_of_map_zero` (`‖G ∘ f‖_p ≤ L ‖f‖_p` if `G 0 = 0`) and
  `PDEResLib.eLpNorm_comp_le_of_lipschitzWith` (`‖G ∘ f‖_p ≤ ‖G 0‖_p + L ‖f‖_p`, `1 ≤ p`).
* Auxiliary: `PDEResLib.lipschitzWith_of_norm_fderiv_le`. (Local integrability under a domination
  `‖g‖ ≤ a + b ‖f‖`, `PDEResLib.locallyIntegrableOn_of_norm_le_add`, and the limits of the pairings,
  `PDEResLib.tendsto_integral_smul_of_tendsto_lintegral`, are in `Sobolev/Basic/WeakDeriv.lean`.)

## Implementation notes

By `PDEResLib.hasWeakFDeriv_of_tendsto_lintegral` (`Sobolev/Basic/WeakDeriv.lean`) it is enough to
approximate `G ∘ u` and `DG(u) ∘ Du` in `L¹(K)`, for every compact `K ⊆ Ω`, by functions with weak
differentials near `K`. The approximations are `G ∘ uₙ`, where the mollifications `uₙ` of `u`
(`Sobolev/Calculus/Mollification/Basic.lean`) are smooth near `K`, `Duₙ = ρₙ ⋆ Du` there, and
`uₙ → u`, `Duₙ → Du` in `L¹(K)`. The functions converge by the Lipschitz bound. The differentials
converge along a subsequence with `uₙ → u` a.e. on `K`, by `‖DG‖ ≤ C` and dominated convergence
for `(DG(uₙ) - DG(u)) ∘ Du`.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set
open scoped ContDiff Topology Convolution ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {Ω : Opens E}

variable [μ.IsAddHaarMeasure] {G : F → H} {C : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [CompleteSpace H]
in
/-- A differentiable map with derivative bounded by `C` is Lipschitz with constant `C⁺`. -/
theorem lipschitzWith_of_norm_fderiv_le (hG : Differentiable ℝ G)
    (hC : ∀ y, ‖fderiv ℝ G y‖ ≤ C) : LipschitzWith C.toNNReal G :=
  lipschitzWith_of_nnNorm_fderiv_le hG fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC y).trans (Real.le_coe_toNNReal C)

variable {u : E → F} {Du : E → E →L[ℝ] F}

omit [NormedSpace ℝ F] [NormedSpace ℝ H] [CompleteSpace F] [CompleteSpace H] in
omit [μ.IsAddHaarMeasure] in
/-- `G ∘ u` is locally integrable on `Ω` for `u` locally integrable on `Ω` and `G` Lipschitz. -/
private theorem locallyIntegrableOn_comp_of_lipschitzWith [IsFiniteMeasureOnCompacts μ]
    (hu : LocallyIntegrableOn u Ω μ)
    {L : ℝ≥0} (hL : LipschitzWith L G) : LocallyIntegrableOn (fun x ↦ G (u x)) Ω μ :=
  locallyIntegrableOn_of_norm_le_add hu (hL.continuous.comp_aestronglyMeasurable
    hu.aestronglyMeasurable) ‖G 0‖ L fun x ↦ by
      have h := hL.norm_sub_le (u x) 0
      rw [sub_zero] at h
      linarith [norm_le_norm_add_norm_sub' (G (u x)) (G 0)]

omit [CompleteSpace F] [CompleteSpace H] [μ.IsAddHaarMeasure] in
/-- `x ↦ DG(u x) ∘ Du x` is locally integrable on `Ω` for `Du` locally integrable on `Ω`, `u`
a.e. strongly measurable and `DG` continuous and bounded by `C`. -/
private theorem locallyIntegrableOn_fderiv_comp [IsFiniteMeasureOnCompacts μ]
    (hu : AEStronglyMeasurable u (μ.restrict Ω))
    (hDu : LocallyIntegrableOn Du Ω μ) (hDG : Continuous (fderiv ℝ G))
    (hC : ∀ y, ‖fderiv ℝ G y‖ ≤ C) :
    LocallyIntegrableOn (fun x ↦ (fderiv ℝ G (u x)).comp (Du x)) Ω μ :=
  locallyIntegrableOn_of_norm_le_add hDu
    ((ContinuousLinearMap.compL ℝ E F H).aestronglyMeasurable_comp₂
      (hDG.comp_aestronglyMeasurable hu) hDu.aestronglyMeasurable) 0 C fun x ↦ by
      rw [zero_add]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

/-! ### The chain rule -/

/-- **Chain rule for weak differentials**: if `Du` is a weak differential of `u : E → F` on `Ω` and
`G : F → H` is `C¹` with bounded derivative, then `x ↦ DG(u x) ∘ Du x` is a weak differential of
`G ∘ u` on `Ω`. No integrability beyond the local integrability of `u` and `Du` is needed. -/
theorem HasWeakFDeriv.comp_contDiff (hu : HasWeakFDeriv μ Ω u Du) (hG : ContDiff ℝ 1 G)
    (hC : ∀ y, ‖fderiv ℝ G y‖ ≤ C) :
    HasWeakFDeriv μ Ω (fun x ↦ G (u x)) (fun x ↦ (fderiv ℝ G (u x)).comp (Du x)) := by
  have hL := lipschitzWith_of_norm_fderiv_le (hG.differentiable one_ne_zero) hC
  have hDG := hG.continuous_fderiv one_ne_zero
  have hu1 := hu.locallyIntegrableOn
  have hu2 := hu.locallyIntegrableOn_deriv
  refine hasWeakFDeriv_of_tendsto_lintegral (locallyIntegrableOn_comp_of_lipschitzWith hu1 hL)
    (locallyIntegrableOn_fderiv_comp hu1.aestronglyMeasurable hu2 hDG hC) fun K hK hKΩ ↦ ?_
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  -- the mollifiers, of radii small enough that `V ⊆ Ω_ε`
  have hmoll := tendsto_bumpOfRadius_one_div_rOut E
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmoll.eventually (hVc.eventually_subset_shrinkOpens hVΩ))
  set ψ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / (((n + N : ℕ) : ℝ) + 1))
  have hψ : Tendsto (fun n ↦ (ψ n).rOut) atTop (𝓝 0) := hmoll.comp (tendsto_add_atTop_nat N)
  have hVψ (n : ℕ) : V ⊆ shrinkOpens Ω (ψ n).rOut :=
    subset_closure.trans (hN _ (Nat.le_add_left N n))
  set w : ℕ → E → F := fun n ↦ (ψ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
  set Dw : ℕ → E → E →L[ℝ] F := fun n ↦ (ψ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Du
  have hw (n : ℕ) : ContDiffOn ℝ ∞ (w n) V := (contDiffOn_normed_convolution _ hu1).mono (hVψ n)
  have hwK (n : ℕ) : AEStronglyMeasurable (w n) (μ.restrict K) :=
    ((hw n).continuousOn.mono hKV).aestronglyMeasurable hK.measurableSet
  have huK := (hu1.integrableOn_compact_subset hKΩ hK).aestronglyMeasurable
  have hDuK := hu2.integrableOn_compact_subset hKΩ hK
  have hconv_u : Tendsto (fun n ↦ eLpNorm (w n - u) 1 (μ.restrict K)) atTop (𝓝 0) :=
    tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := ⟨V, hVo⟩) hK hKV hψ le_rfl
      ENNReal.one_ne_top (memLp_one_iff_integrable.2
        ((hu1.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure))
  have hconv_Du : Tendsto (fun n ↦ eLpNorm (Dw n - Du) 1 (μ.restrict K)) atTop (𝓝 0) :=
    tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := ⟨V, hVo⟩) hK hKV hψ le_rfl
      ENNReal.one_ne_top (memLp_one_iff_integrable.2
        ((hu2.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure))
  -- a subsequence converging a.e. on `K`
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hconv_u).exists_seq_tendsto_ae
  refine ⟨⟨V, hVo⟩, fun i x ↦ G (w (ns i) x), fun i x ↦
    (fderiv ℝ G (w (ns i) x)).comp (Dw (ns i) x),
    hKV, .of_forall fun i ↦ ?_, ?_, ?_⟩
  · refine (hasWeakFDeriv_of_contDiffOn (hG.comp_contDiffOn ((hw (ns i)).of_le (by simp)))).congr_ae
      .rfl (ae_restrict_of_forall_mem hVo.measurableSet fun x hx ↦ ?_)
    rw [fderiv_comp x (hG.differentiable one_ne_zero _)
      (((hw _).differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hx)),
      hu.fderiv_normed_convolution _ (hVψ _ hx)]
  · have hlim := ENNReal.Tendsto.const_mul (hconv_u.comp hns.tendsto_atTop)
      (.inr (ENNReal.coe_ne_top (r := C.toNNReal)))
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun i ↦ le_trans ?_ (mul_le_mul_right lintegral_eNorm_le_eLpNorm_one _)
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← eDist_eq_eNorm_sub, Pi.sub_apply, ← eDist_eq_eNorm_sub]
    exact hL _ _
  -- `DG(w) ∘ Dw - DG(u) ∘ Du = DG(w) ∘ (Dw - Du) + (DG(w) - DG(u)) ∘ Du`
  · have hYm {h : E → F} (hh : AEStronglyMeasurable h (μ.restrict K)) :
        AEStronglyMeasurable (fun x ↦ (fderiv ℝ G (h x)).comp (Du x)) (μ.restrict K) :=
      (ContinuousLinearMap.compL ℝ E F H).aestronglyMeasurable_comp₂
        (hDG.comp_aestronglyMeasurable hh) hDuK.aestronglyMeasurable
    have hY : Tendsto (fun i ↦ ∫⁻ x in K, ‖(fderiv ℝ G (w (ns i) x)).comp (Du x) -
        (fderiv ℝ G (u x)).comp (Du x)‖ₑ ∂μ) atTop (𝓝 0) := by
      simp only [← ofReal_norm]
      refine tendsto_lintegral_norm_of_dominated_convergence (bound := fun x ↦ C * ‖Du x‖)
        (fun i ↦ hYm (hwK _))
        (hDuK.norm.const_mul C).2 (fun i ↦ .of_forall fun x ↦ ?_) ?_
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hC _)
      · filter_upwards [hae] with x hx
        exact (((hDG.clm_comp continuous_const).tendsto (u x)).comp hx)
    have hlim := (ENNReal.Tendsto.const_mul (hconv_Du.comp hns.tendsto_atTop)
      (.inr (ENNReal.ofReal_ne_top (r := C)))).add hY
    rw [mul_zero, add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun i ↦ le_trans ?_ (add_le_add (mul_le_mul_right lintegral_eNorm_le_eLpNorm_one _) le_rfl)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono fun x ↦ ?_).trans_eq
      (lintegral_add_right' _ ((hYm (hwK _)).sub (hYm huK)).eNorm)
    dsimp only
    rw [← sub_add_sub_cancel _ ((fderiv ℝ G (w (ns i) x)).comp (Du x)),
      ← ContinuousLinearMap.comp_sub]
    refine (eNorm_add_le (E := E →L[ℝ] H) _ _).trans (add_le_add_left ?_ _)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul ((norm_nonneg _).trans (hC 0))]
    exact ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))

/-- **Chain rule for real-valued functions**: if `Du` is a weak differential of `u : E → ℝ` on
`Ω` and `G : ℝ → ℝ` is `C¹` with `|G'| ≤ C`, then `x ↦ G'(u x) • Du x` is a weak differential of
`G ∘ u` on `Ω`. -/
theorem HasWeakFDeriv.comp_contDiff_real {u : E → ℝ} {Du : E → E →L[ℝ] ℝ} {G : ℝ → ℝ}
    (hu : HasWeakFDeriv μ Ω u Du) (hG : ContDiff ℝ 1 G) (hC : ∀ t, |deriv G t| ≤ C) :
    HasWeakFDeriv μ Ω (fun x ↦ G (u x)) (fun x ↦ deriv G (u x) • Du x) := by
  refine (hu.comp_contDiff hG (C := C) fun t ↦ ?_).congr_ae (EventuallyEq.refl _ _)
    (ae_of_all _ fun x ↦ ?_)
  · rw [← norm_deriv_eq_norm_fderiv]
    exact hC t
  · ext w
    simp [fderiv_eq_smul_deriv, mul_comm]

namespace MemWkp

/-- **Chain rule in `W^{1,p}`**: for `u ∈ W^{1,p}(Ω; F)` and `G : F → H` of class `C¹` with
bounded derivative such that `G ∘ u ∈ Lᵖ(Ω)`, `G ∘ u ∈ W^{1,p}(Ω; H)`. The `Lᵖ` condition holds if
`G 0 = 0` (`MemWkp.comp_contDiff_of_map_zero`) or if `μ Ω < ∞`
(`MemWkp.comp_contDiff_of_measure_ne_top`). -/
theorem comp_contDiff {p : ℝ≥0∞} (hu : MemWkp μ Ω p 1 u) (hG : ContDiff ℝ 1 G)
    (hC : ∀ y, ‖fderiv ℝ G y‖ ≤ C) (hGu : MemLp (fun x ↦ G (u x)) p (μ.restrict Ω)) :
    MemWkp μ Ω p 1 (fun x ↦ G (u x)) := by
  have hD := (hu.hasWeakFDeriv_weakFDeriv le_rfl).comp_contDiff hG hC
  refine memWkp_one_iff.2 ⟨hGu, _, hD, (hu.memLp_weakFDeriv le_rfl).of_le_mul
    hD.locallyIntegrableOn_deriv.aestronglyMeasurable (c := C) (ae_of_all _ fun x ↦ ?_)⟩
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

/-- **The weak differential of `G ∘ u`**: `D(G ∘ u) = DG(u) ∘ Du` a.e. on `Ω`, for
`u ∈ W^{1,p}(Ω; F)` and `G` of class `C¹` with bounded derivative. -/
theorem weakFDeriv_comp_contDiff {p : ℝ≥0∞} (hu : MemWkp μ Ω p 1 u) (hG : ContDiff ℝ 1 G)
    (hC : ∀ y, ‖fderiv ℝ G y‖ ≤ C) :
    weakFDeriv μ Ω (fun x ↦ G (u x)) =ᵐ[μ.restrict Ω]
      fun x ↦ (fderiv ℝ G (u x)).comp (weakFDeriv μ Ω u x) :=
  ((hu.hasWeakFDeriv_weakFDeriv le_rfl).comp_contDiff hG hC).weakFDeriv_ae_eq

/-- **Chain rule in `W^{1,p}`, `G 0 = 0`**: for `u ∈ W^{1,p}(Ω; F)` and `G : F → H` of class `C¹`
with bounded derivative and `G 0 = 0`, `G ∘ u ∈ W^{1,p}(Ω; H)`. -/
theorem comp_contDiff_of_map_zero {p : ℝ≥0∞} (hu : MemWkp μ Ω p 1 u) (hG : ContDiff ℝ 1 G)
    (hC : ∀ y, ‖fderiv ℝ G y‖ ≤ C) (hG0 : G 0 = 0) : MemWkp μ Ω p 1 (fun x ↦ G (u x)) := by
  have hL := lipschitzWith_of_norm_fderiv_le (hG.differentiable one_ne_zero) hC
  refine hu.comp_contDiff hG hC (hu.memLp.of_le_mul (hL.continuous.comp_aestronglyMeasurable
    hu.aestronglyMeasurable) (c := C.toNNReal) (ae_of_all _ fun x ↦ ?_))
  simpa [hG0] using hL.norm_sub_le (u x) 0

/-- **Chain rule in `W^{1,p}` on a set of finite measure**: for `μ Ω < ∞`, `u ∈ W^{1,p}(Ω; F)` and
`G : F → H` of class `C¹` with bounded derivative, `G ∘ u ∈ W^{1,p}(Ω; H)`. -/
theorem comp_contDiff_of_measure_ne_top {p : ℝ≥0∞} (hΩ : μ Ω ≠ ⊤) (hu : MemWkp μ Ω p 1 u)
    (hG : ContDiff ℝ 1 G) (hC : ∀ y, ‖fderiv ℝ G y‖ ≤ C) :
    MemWkp μ Ω p 1 (fun x ↦ G (u x)) := by
  have hL := lipschitzWith_of_norm_fderiv_le (hG.differentiable one_ne_zero) hC
  have : IsFiniteMeasure (μ.restrict Ω) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  refine hu.comp_contDiff hG hC (((memLp_const ‖G 0‖).add (hu.memLp.norm.const_mul
    (C.toNNReal : ℝ))).of_le (hL.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_))
  have h := hL.norm_sub_le (u x) 0
  rw [sub_zero] at h
  simp only [Pi.add_apply, Real.norm_eq_abs]
  refine (norm_le_norm_add_norm_sub' (G (u x)) (G 0)).trans (le_trans ?_ (le_abs_self _))
  linarith

/-- **`Lᵖ` bound for the weak differential of `G ∘ u`**: `‖D(G ∘ u)‖_{Lᵖ(Ω)} ≤ C ‖Du‖_{Lᵖ(Ω)}` for
`u ∈ W^{1,p}(Ω; F)` and `‖DG‖ ≤ C`. -/
theorem eLpNorm_weakFDeriv_comp_contDiff_le {p : ℝ≥0∞} (hu : MemWkp μ Ω p 1 u)
    (hG : ContDiff ℝ 1 G) (hC : ∀ y, ‖fderiv ℝ G y‖ ≤ C) :
    eLpNorm (weakFDeriv μ Ω (fun x ↦ G (u x))) p (μ.restrict Ω) ≤
      ENNReal.ofReal C * eLpNorm (weakFDeriv μ Ω u) p (μ.restrict Ω) := by
  rw [eLpNorm_congr_ae (hu.weakFDeriv_comp_contDiff hG hC)]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((ContinuousLinearMap.compL ℝ E F _).aestronglyMeasurable_comp₂
      ((hG.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable hu.memLp.aestronglyMeasurable)
      (hu.memLp_weakFDeriv le_rfl).aestronglyMeasurable) (ae_of_all _ fun x ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) p

end MemWkp

/-! ### `Lᵖ` bounds for compositions with Lipschitz maps -/

section Lipschitz

variable {α : Type*} {m : MeasurableSpace α} {ν : Measure α} {p : ℝ≥0∞} {L : ℝ≥0} {f : α → F}

omit [NormedSpace ℝ F] [NormedSpace ℝ H] [CompleteSpace F] [CompleteSpace H] in
/-- `‖G ∘ f‖_{Lᵖ} ≤ L ‖f‖_{Lᵖ}` for an `L`-Lipschitz map `G` with `G 0 = 0` (any `p`). -/
theorem eLpNorm_comp_le_of_lipschitzWith_of_map_zero (hL : LipschitzWith L G) (hG0 : G 0 = 0) :
    eLpNorm (fun x ↦ G (f x)) p ν ≤ L * eLpNorm f p ν := by
  by_cases hf : AEStronglyMeasurable f ν
  swap
  · -- the right side is `∞`, unless `L = 0` and `G` is constant
    rcases eq_or_ne L 0 with rfl | hL'
    · have h0 : (fun x ↦ G (f x)) = 0 := funext fun x ↦ by
        simpa [hG0] using hL.norm_sub_le (f x) 0
      rw [h0, eLpNorm_zero]
      exact zero_le
    · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (by simpa using hL')]
      exact le_top
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := ν) (f := fun x ↦ G (f x)) (g := f)
    (hL.continuous.comp_aestronglyMeasurable hf) (c := L)
    (ae_of_all _ fun x ↦ by simpa [hG0] using hL.norm_sub_le (f x) 0) p
  rwa [ENNReal.ofReal_coe_nnreal] at h

omit [NormedSpace ℝ F] [NormedSpace ℝ H] [CompleteSpace F] [CompleteSpace H] in
/-- `‖G ∘ f‖_{Lᵖ} ≤ ‖G 0‖_{Lᵖ} + L ‖f‖_{Lᵖ}` for an `L`-Lipschitz map `G`, `1 ≤ p`; for a finite
measure `ν ≠ 0` and `p ≠ 0` the first term is `‖G 0‖ ν(α)^{1/p}` (`eLpNorm_const`). -/
theorem eLpNorm_comp_le_of_lipschitzWith (hL : LipschitzWith L G) (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm (fun x ↦ G (f x)) p ν ≤ eLpNorm (fun _ ↦ G 0) p ν + L * eLpNorm f p ν := by
  calc eLpNorm (fun x ↦ G (f x)) p ν
      ≤ eLpNorm ((fun _ ↦ ‖G 0‖) + fun x ↦ (L : ℝ) * ‖f x‖) p ν := by
        refine eLpNorm_mono_real (hL.continuous.comp_aestronglyMeasurable hf) fun x ↦ ?_
        have h := hL.norm_sub_le (f x) 0
        rw [sub_zero] at h
        simp only [Pi.add_apply]
        linarith [norm_le_norm_add_norm_sub' (G (f x)) (G 0)]
    _ ≤ eLpNorm (fun _ ↦ ‖G 0‖) p ν + eLpNorm (fun x ↦ (L : ℝ) * ‖f x‖) p ν :=
        eLpNorm_add_le hp
    _ = eLpNorm (fun _ ↦ G 0) p ν + L * eLpNorm f p ν := by
        congr 1
        · exact eLpNorm_norm (fun _ : α ↦ G 0) aestronglyMeasurable_const
        · rw [show (fun x ↦ (L : ℝ) * ‖f x‖) = (L : ℝ) • fun x ↦ ‖f x‖ from rfl,
            eLpNorm_const_smul, eLpNorm_norm _ hf]
          simp

end Lipschitz

end PDEResLib
