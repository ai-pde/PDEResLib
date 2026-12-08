import PDEResearchLib.Toolkit.PDE.LinearEvolution.Setting
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakLimitClosedConvex

/-!
# Weak limits preserve the combined energy bound

If `uₖ ⇀ u` weakly in `L²(0, T; W)` and every `uₖ` satisfies the combined energy bound

  `‖L uₖ(t)‖² + c ∫₀ᵗ ‖uₖ‖²_W ≤ E`   for a.e. `t ∈ (0, T)`

(`L : W → H` continuous linear, `c ≥ 0`), then so does `u`
(`TimeDependent.ae_norm_sq_add_integral_le_of_weakTendsto`). The set of such `w ∈ L²(0, T; W)`
is convex (both terms are convex in `w`) and closed (an `L²`-convergent sequence has an a.e.
convergent subsequence, and `w ↦ ∫₀ᵗ ‖w‖²` is continuous on `L²(0, T; W)` for each `t`), hence
weakly sequentially closed (`WeakConv.mem_of_weakTendsto_of_isClosed_convex`).

This is the limit step of the combined bound `‖u(t)‖²_H + c ∫₀ᵗ ‖u‖²_W ≤ E` for the weak
solutions of `Limit.lean`: the regularized solutions satisfy it by Theorem 3
(`LinearEvolutionData.energy_le_of_isViscousWeakSolution`).
-/

open MeasureTheory Set Filter Topology WeakConv
open scoped ENNReal

noncomputable section

namespace PDEResLib.TimeDependent

variable {W H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {T c E : ℝ}

/-- `‖a x + b y‖² ≤ a ‖x‖² + b ‖y‖²` for `a, b ≥ 0`, `a + b = 1`. -/
private theorem norm_smul_add_smul_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : F) :
    ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]

/-- `‖w|_{(0, t]}‖²_{L²} = ∫₀ᵗ ‖w‖²` for `w ∈ L²(0, T; W)`, `t ∈ (0, T)`. -/
private theorem norm_restrict_Ioc_sq {t : ℝ} (ht : t ∈ Ioo 0 T)
    (w : Lp W 2 (volume.restrict (Ioo 0 T))) :
    ‖LpToLpRestrictCLM ℝ W ℝ (volume.restrict (Ioo 0 T)) 2 (Ioc 0 t) w‖ ^ 2 =
      ∫ s in 0..t, ‖w s‖ ^ 2 := by
  have hμ : (volume.restrict (Ioo 0 T)).restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) := by
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Ioo_right ht.2)]
  rw [norm_sq_eq_integral_norm_sq, intervalIntegral.integral_of_le ht.1.le, ← hμ]
  refine integral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Ioc 0 t) w] with s hs
  rw [hs]

/-- The set of `w ∈ L²(0, T; W)` with `‖L w(t)‖² + c ‖w|_{(0, t]}‖²_{L²} ≤ E` for a.e. `t`. -/
private def energySet (L : W →L[ℝ] H) (T c E : ℝ) : Set (Lp W 2 (volume.restrict (Ioo 0 T))) :=
  {w | ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖L (w t)‖ ^ 2 +
    c * ‖LpToLpRestrictCLM ℝ W ℝ (volume.restrict (Ioo 0 T)) 2 (Ioc 0 t) w‖ ^ 2 ≤ E}

private theorem convex_energySet (L : W →L[ℝ] H) (hc : 0 ≤ c) :
    Convex ℝ (energySet L T c E) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  have h1 : (a • w₁ + b • w₂ : Lp W 2 (volume.restrict (Ioo 0 T))) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t => a • w₁ t + b • w₂ t := by
    filter_upwards [Lp.coeFn_add (a • w₁) (b • w₂), Lp.coeFn_smul a w₁, Lp.coeFn_smul b w₂]
      with t h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply]
  show ∀ᵐ t ∂volume.restrict (Ioo 0 T), _
  filter_upwards [h1, hw₁, hw₂] with t ht ht₁ ht₂
  set R := LpToLpRestrictCLM ℝ W ℝ (volume.restrict (Ioo 0 T)) 2 (Ioc 0 t)
  rw [ht, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  have k1 := norm_smul_add_smul_sq_le ha hb hab (L (w₁ t)) (L (w₂ t))
  have k2 := mul_le_mul_of_nonneg_left (norm_smul_add_smul_sq_le ha hb hab (R w₁) (R w₂)) hc
  have k3 := mul_le_mul_of_nonneg_left ht₁ ha
  have k4 := mul_le_mul_of_nonneg_left ht₂ hb
  have k5 : a * E + b * E = E := by rw [← add_mul, hab, one_mul]
  linarith

private theorem isClosed_energySet (L : W →L[ℝ] H) : IsClosed (energySet L T c E) := by
  rw [← isSeqClosed_iff_isClosed]
  intro w wlim hw hlim
  have hsn : Tendsto (fun n => eLpNorm (⇑(w n) - ⇑wlim) 2 (volume.restrict (Ioo 0 T))) atTop
      (𝓝 0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' w wlim).mp hlim
  have hmeas : TendstoInMeasure (volume.restrict (Ioo 0 T)) (fun n => ⇑(w n)) atTop ⇑wlim :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => Lp.aestronglyMeasurable (w n))
      (Lp.aestronglyMeasurable wlim) hsn
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i, ‖L (w (ns i) t)‖ ^ 2 +
      c * ‖LpToLpRestrictCLM ℝ W ℝ (volume.restrict (Ioo 0 T)) 2 (Ioc 0 t) (w (ns i))‖ ^ 2 ≤
        E :=
    ae_all_iff.mpr fun i => hw (ns i)
  show ∀ᵐ t ∂volume.restrict (Ioo 0 T), _
  filter_upwards [hae, hall] with t ht hbd
  set R := LpToLpRestrictCLM ℝ W ℝ (volume.restrict (Ioo 0 T)) 2 (Ioc 0 t)
  have h1 : Tendsto (fun i => ‖L (w (ns i) t)‖ ^ 2 + c * ‖R (w (ns i))‖ ^ 2) atTop
      (𝓝 (‖L (wlim t)‖ ^ 2 + c * ‖R wlim‖ ^ 2)) :=
    (((L.continuous.tendsto _).comp ht).norm.pow 2).add
      ((((R.continuous.tendsto _).comp (hlim.comp hns.tendsto_atTop)).norm.pow 2).const_mul c)
  exact le_of_tendsto' h1 hbd

/-- **Weak limits preserve the combined energy bound.** If `uₖ ⇀ u` weakly in `L²(0, T; W)`,
`L : W → H` is continuous linear, `c ≥ 0`, and `‖L uₖ(t)‖² + c ∫₀ᵗ ‖uₖ‖² ≤ E` for a.e.
`t ∈ (0, T)` and every `k`, then `‖L u(t)‖² + c ∫₀ᵗ ‖u‖² ≤ E` for a.e. `t ∈ (0, T)`. -/
theorem ae_norm_sq_add_integral_le_of_weakTendsto [CompleteSpace W] (L : W →L[ℝ] H) (hc : 0 ≤ c)
    {u : ℕ → Lp W 2 (volume.restrict (Ioo 0 T))} {ulim : Lp W 2 (volume.restrict (Ioo 0 T))}
    (hconv : WeakTendsto u ulim)
    (hu : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖L (u k t)‖ ^ 2 + c * ∫ s in 0..t, ‖u k s‖ ^ 2 ≤ E) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖L (ulim t)‖ ^ 2 + c * ∫ s in 0..t, ‖ulim s‖ ^ 2 ≤ E := by
  have hmem : ∀ k, u k ∈ energySet L T c E := fun k => by
    show ∀ᵐ t ∂volume.restrict (Ioo 0 T), _
    filter_upwards [hu k, ae_restrict_mem measurableSet_Ioo] with t h ht
    rwa [norm_restrict_Ioc_sq ht]
  have hlim := mem_of_weakTendsto_of_isClosed_convex (isClosed_energySet L)
    (convex_energySet L hc) hmem hconv
  filter_upwards [show ∀ᵐ t ∂volume.restrict (Ioo 0 T), _ from hlim,
    ae_restrict_mem measurableSet_Ioo] with t h ht
  rwa [norm_restrict_Ioc_sq ht] at h

end PDEResLib.TimeDependent
