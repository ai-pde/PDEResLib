import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChainRule
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero

/-!
# The chain rule in `W₀^{1,p}`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open,
`F`, `H` real Banach spaces and `1 ≤ p < ∞`. This file shows that `W₀^{1,p}(Ω)`
(`PDEResLib.MemWkpZero`, `Sobolev/Basic/Zero.lean`) is stable under the chain rule.

## Main results

* `PDEResLib.MemWkpZero.comp_contDiff`: `u ∈ W₀^{1,p}(Ω; F)` and `G : F → H` of class `C¹` with
  bounded derivative and `G 0 = 0` give `G ∘ u ∈ W₀^{1,p}(Ω; H)`.

## Implementation notes

The closedness of `W₀^{1,p}(Ω)` under limits in `W^{1,p}(Ω)` is `PDEResLib.memWkpZero_of_tendsto`
(`Sobolev/Basic/Zero.lean`). `W₀^{1,p}` is described through test functions `φₙ → u` with
`Dφₙ → Du` (the unbundled definition, so no inner product on `E` is needed). For `G ∘ u`, a
subsequence of the `φₙ` converges a.e.; the functions `G ∘ φₙ` are `C¹` with compact support in
`Ω`, hence in `W₀^{1,p}` (their mollifications are test functions on `Ω`), and converge to `G ∘ u`
in `W^{1,p}(Ω)` by the Lipschitz bound and dominated convergence
(`PDEResLib.tendsto_eLpNorm_zero_of_dominated`). The triangle inequalities for `Lᵖ` norms of
operator-valued functions are taken through their (real) pointwise norms: unifying the `ENorm`
instances of `E →L[ℝ] H` coming from `NormedAddCommGroup` and from `ESeminormedAddMonoid` is very
slow.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric
open scoped ContDiff Topology Convolution ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {Ω : Opens E} {p : ℝ≥0∞}

/-! ### `W₀^{1,p}` in terms of the weak differential -/

section Criterion

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The order-`1` derivatives measure the differentials:
`‖D¹φ x - D¹f x‖ = ‖Dφ x - Df x‖`. -/
private theorem norm_iteratedFDeriv_one_sub_weakIteratedFDeriv_one (φ f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 1 φ x - weakIteratedFDeriv μ Ω 1 f x‖ =
      ‖fderiv ℝ φ x - weakFDeriv μ Ω f x‖ := by
  have h : iteratedFDeriv ℝ 1 φ x - weakIteratedFDeriv μ Ω 1 f x =
      (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ φ x - weakFDeriv μ Ω f x) := by
    ext m
    simp [weakIteratedFDeriv_one_eq]
  rw [h, LinearIsometryEquiv.norm_map]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Composing with a linear isometry in the target does not change the `L^p` norm. -/
private theorem eLpNorm_comp_linearIsometryEquiv {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : G ≃ₗᵢ[ℝ] H) (g : E → G) (ν : Measure E) :
    eLpNorm (fun x ↦ T (g x)) p ν = eLpNorm g p ν := by
  by_cases hm : AEStronglyMeasurable g ν
  · exact eLpNorm_congr_norm_ae (T.continuous.comp_aestronglyMeasurable hm) hm
      (ae_of_all _ fun x ↦ T.norm_map (g x))
  · have hm' : ¬ AEStronglyMeasurable (fun x ↦ T (g x)) ν := fun h ↦
      hm (by simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
        T.symm.continuous.comp_aestronglyMeasurable h)
    rw [eLpNorm_of_not_aestronglyMeasurable hm', eLpNorm_of_not_aestronglyMeasurable hm]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- `f ∈ W₀^{1,p}(Ω)` iff `f ∈ W^{1,p}(Ω)` and some test functions converge to `f` in `Lᵖ(Ω)`, with
their differentials converging to the weak differential of `f`. -/
theorem memWkpZero_one_iff {f : E → F} :
    MemWkpZero μ Ω p 1 f ↔ MemWkp μ Ω p 1 f ∧ ∃ φ : ℕ → 𝓓(Ω, F),
      Tendsto (fun n ↦ eLpNorm (fun x ↦ φ n x - f x) p (μ.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ fderiv ℝ (φ n) x - weakFDeriv μ Ω f x) p
        (μ.restrict Ω)) atTop (𝓝 0) := by
  refine and_congr_right fun _ ↦ exists_congr fun φ ↦ ?_
  have e₀ (n : ℕ) :
      eLpNorm (fun x ↦ iteratedFDeriv ℝ 0 (φ n) x - weakIteratedFDeriv μ Ω 0 f x)
          p (μ.restrict Ω) = eLpNorm (fun x ↦ φ n x - f x) p (μ.restrict Ω) := by
    have he : (fun x ↦ iteratedFDeriv ℝ 0 (φ n) x - weakIteratedFDeriv μ Ω 0 f x) =
        fun x ↦ (continuousMultilinearCurryFin0 ℝ E F).symm (φ n x - f x) := by
      funext x
      rw [iteratedFDeriv_zero_eq_comp, weakIteratedFDeriv_zero_apply, Function.comp_apply, map_sub]
    rw [he, eLpNorm_comp_linearIsometryEquiv]
  have e₁ (n : ℕ) :
      eLpNorm (fun x ↦ iteratedFDeriv ℝ 1 (φ n) x - weakIteratedFDeriv μ Ω 1 f x)
          p (μ.restrict Ω) =
        eLpNorm (fun x ↦ fderiv ℝ (φ n) x - weakFDeriv μ Ω f x) p (μ.restrict Ω) := by
    have he : (fun x ↦ iteratedFDeriv ℝ 1 (φ n) x - weakIteratedFDeriv μ Ω 1 f x) =
        fun x ↦ (continuousMultilinearCurryFin1 ℝ E F).symm
          (fderiv ℝ (φ n) x - weakFDeriv μ Ω f x) := by
      ext x v
      simp [weakIteratedFDeriv_one_eq]
    rw [he, eLpNorm_comp_linearIsometryEquiv]
  refine ⟨fun h ↦ ⟨(h 0 (Nat.zero_le 1)).congr e₀, (h 1 le_rfl).congr e₁⟩, fun h j hj ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
  · exact h.1.congr fun n ↦ (e₀ n).symm
  · exact h.2.congr fun n ↦ (e₁ n).symm

end Criterion

/-! ### Compactly supported `C¹` functions -/

/-- **Compactly supported `C¹` functions are in `W₀^{1,p}`**: a `C¹` function with compact support
in `Ω` lies in `W₀^{1,p}(Ω)`, `1 ≤ p < ∞` (its mollifications are test functions on `Ω`). -/
private theorem memWkpZero_of_contDiff (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : E → F}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω) :
    MemWkpZero μ Ω p 1 g := by
  have hmem : ∀ j ≤ 1, MemLp (iteratedFDeriv ℝ j g) p μ := fun j hj ↦
    (hg.continuous_iteratedFDeriv (by exact_mod_cast hj)).memLp_of_hasCompactSupport
      (hgc.iteratedFDeriv j)
  have hgE : MemWkp μ ⊤ p 1 g :=
    memWkp_of_contDiffOn hg.contDiffOn fun j hj ↦ by rw [restrict_top_eq]; exact hmem j hj
  have hgΩ' : MemWkp μ Ω p 1 g :=
    memWkp_of_contDiffOn hg.contDiffOn fun j hj ↦ (hmem j hj).restrict _
  obtain ⟨δ, hδ, hsub⟩ := hgc.isCompact.exists_cthickening_subset_open Ω.isOpen hgΩ
  have hmoll : Tendsto (fun n : ℕ ↦ (bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmoll.eventually
    (gt_mem_nhds hδ))
  set ρ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / (((n + N : ℕ) : ℝ) + 1))
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    hmoll.comp (tendsto_add_atTop_nat N)
  have hρδ : ∀ n, (ρ n).rOut < δ := fun n ↦ hN _ (Nat.le_add_left N n)
  set w : ℕ → E → F := fun n ↦ (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hw : ∀ n, ContDiff ℝ ∞ (w n) := fun n ↦ hgE.contDiff_normed_convolution hp (ρ n)
  have hwc : ∀ n, HasCompactSupport (w n) := fun n ↦
    (ρ n).hasCompactSupport_normed.convolution _ hgc
  have hwΩ : ∀ n, tsupport (w n) ⊆ Ω := fun n ↦ by
    refine (closure_minimal ?_ isClosed_cthickening).trans
      ((cthickening_mono (hρδ n).le _).trans hsub)
    refine (support_convolution_subset _).trans ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at ha
    refine mem_cthickening_of_dist_le _ b _ _ (subset_tsupport g hb) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact ha.le
  refine ⟨hgΩ', fun n ↦ ⟨w n, hw n, hwc n, hwΩ n⟩, fun j hj ↦ ?_⟩
  have h := hgE.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub hp hp' hρ hj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le)
    fun n ↦ ?_
  have hE := weakIteratedFDeriv_ae_eq_iteratedFDeriv (μ := μ) (Ω := ⊤) hg.contDiffOn hj
  rw [restrict_top_eq] at hE
  calc eLpNorm (fun x ↦ iteratedFDeriv ℝ j (w n) x - weakIteratedFDeriv μ Ω j g x) p
        (μ.restrict Ω)
      = eLpNorm (fun x ↦ iteratedFDeriv ℝ j (w n) x - iteratedFDeriv ℝ j g x) p
          (μ.restrict Ω) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [weakIteratedFDeriv_ae_eq_iteratedFDeriv (μ := μ) (Ω := Ω)
          hg.contDiffOn hj] with x hx
        rw [hx]
    _ ≤ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (w n) x - iteratedFDeriv ℝ j g x) p μ :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = _ := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [hE] with x hx
        rw [hx]

/-! ### The chain rule in `W₀^{1,p}` -/

variable {G : F → H} {C : ℝ} {u : E → F}

omit [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] [CompleteSpace H] in
/-- If bounded operators `A n` tend to zero almost everywhere and `D` is in `L^p`, then `A n ∘ D`
tends to zero in `L^p`. -/
private theorem tendsto_eLpNorm_comp_of_tendsto_zero
    {A : ℕ → E → F →L[ℝ] H} {D : E → E →L[ℝ] F} {ν : Measure E}
    (hp : p ≠ ⊤) (hD : MemLp D p ν) {C : ℝ}
    (hA : ∀ n, AEStronglyMeasurable (A n) ν)
    (hbound : ∀ n x, ‖A n x‖ ≤ C)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ A n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ (A n x).comp (D x)) p ν) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_zero_of_dominated hp
    (fun n ↦ (ContinuousLinearMap.compL ℝ E F H).aestronglyMeasurable_comp₂
      (hA n) hD.aestronglyMeasurable) (hD.norm.const_mul C) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hbound n x) (norm_nonneg _))
  · filter_upwards [hlim] with x hx
    have h := (((ContinuousLinearMap.compL ℝ E F H).flip (D x)).continuous.tendsto 0).comp hx
    rwa [map_zero] at h

/-- **Continuity of `u ↦ G ∘ u` along a.e. convergent sequences**: if `g n → u` a.e. on `Ω` with
`D (g n) → D u` in `Lᵖ(Ω)`, `1 ≤ p < ∞`, then `D (G ∘ g n) → D (G ∘ u)` in `Lᵖ(Ω)`. -/
private theorem tendsto_eLpNorm_weakFDeriv_comp_sub (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {g : ℕ → E → F} (hgW : ∀ n, MemWkp μ Ω p 1 (g n)) (hW : MemWkp μ Ω p 1 u)
    (hG : ContDiff ℝ 1 G) (hC : ∀ y, ‖fderiv ℝ G y‖ ≤ C)
    (hconv1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ weakFDeriv μ Ω (g n) x - weakFDeriv μ Ω u x) p
      (μ.restrict Ω)) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun n ↦ g n x) atTop (𝓝 (u x))) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ weakFDeriv μ Ω (fun y ↦ G (g n y)) x -
      weakFDeriv μ Ω (fun y ↦ G (u y)) x) p (μ.restrict Ω)) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hDG : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hDu := hW.memLp_weakFDeriv le_rfl
  -- `D(G ∘ g n) - D(G ∘ u) = DG(g n) ∘ (D g n - Du) + (DG(g n) - DG(u)) ∘ Du`
  have hA : ∀ n, AEStronglyMeasurable (fun x ↦
      (fderiv ℝ G (g n x)).comp (weakFDeriv μ Ω (g n) x - weakFDeriv μ Ω u x)) (μ.restrict Ω) :=
    fun n ↦ (ContinuousLinearMap.compL ℝ E F H).aestronglyMeasurable_comp₂
      (hDG.comp_aestronglyMeasurable (hgW n).aestronglyMeasurable)
      (((hgW n).memLp_weakFDeriv le_rfl).aestronglyMeasurable.sub hDu.aestronglyMeasurable)
  have hAlim : Tendsto (fun n ↦ eLpNorm (fun x ↦
      (fderiv ℝ G (g n x)).comp (weakFDeriv μ Ω (g n) x - weakFDeriv μ Ω u x)) p
        (μ.restrict Ω)) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_le_mul C hA (fun n ↦ ae_of_all _ fun x ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) hconv1
  have hBlim : Tendsto (fun n ↦ eLpNorm (fun x ↦
      (fderiv ℝ G (g n x) - fderiv ℝ G (u x)).comp (weakFDeriv μ Ω u x)) p
        (μ.restrict Ω)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_comp_of_tendsto_zero hp' hDu (C := 2 * C) ?_ ?_ ?_
    · intro n
      exact (hDG.comp_aestronglyMeasurable (hgW n).aestronglyMeasurable).sub
        (hDG.comp_aestronglyMeasurable hW.aestronglyMeasurable)
    · intro n x
      linarith [norm_sub_le (fderiv ℝ G (g n x)) (fderiv ℝ G (u x)), hC (g n x), hC (u x)]
    · filter_upwards [hae] with x hx
      simpa only [Function.comp_def, sub_self] using
        ((hDG.tendsto (u x)).comp hx).sub_const (fderiv ℝ G (u x))
  have hlim := hAlim.add hBlim
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    fun n ↦ ?_
  have he : (fun x ↦ weakFDeriv μ Ω (fun y ↦ G (g n y)) x -
      weakFDeriv μ Ω (fun y ↦ G (u y)) x) =ᵐ[μ.restrict Ω]
      (fun x ↦ (fderiv ℝ G (g n x)).comp (weakFDeriv μ Ω (g n) x - weakFDeriv μ Ω u x)) +
        (fun x ↦ (fderiv ℝ G (g n x) - fderiv ℝ G (u x)).comp (weakFDeriv μ Ω u x)) := by
    filter_upwards [hW.weakFDeriv_comp_contDiff hG hC, (hgW n).weakFDeriv_comp_contDiff hG hC]
      with x h₁ h₂
    rw [h₁, h₂, Pi.add_apply, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    abel
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_add_le
    (f := fun x ↦ (fderiv ℝ G (g n x)).comp (weakFDeriv μ Ω (g n) x - weakFDeriv μ Ω u x))
    (g := fun x ↦ (fderiv ℝ G (g n x) - fderiv ℝ G (u x)).comp (weakFDeriv μ Ω u x))
    (μ := μ.restrict Ω) hp

/-- **Chain rule in `W₀^{1,p}`**: for `u ∈ W₀^{1,p}(Ω; F)`, `1 ≤ p < ∞`, and `G : F → H` of class
`C¹` with bounded derivative and `G 0 = 0`, `G ∘ u ∈ W₀^{1,p}(Ω; H)`. -/
theorem MemWkpZero.comp_contDiff (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : MemWkpZero μ Ω p 1 u)
    (hG : ContDiff ℝ 1 G) (hC : ∀ y, ‖fderiv ℝ G y‖ ≤ C) (hG0 : G 0 = 0) :
    MemWkpZero μ Ω p 1 (fun x ↦ G (u x)) := by
  obtain ⟨hW, φ, hφ0, hφ1⟩ := memWkpZero_one_iff.1 hu
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hL := lipschitzWith_of_norm_fderiv_le (hG.differentiable one_ne_zero) hC
  -- a subsequence of the test functions converging a.e.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp0 hφ0).exists_seq_tendsto_ae
  have hns' := hns.tendsto_atTop
  have hconv1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ weakFDeriv μ Ω (φ (ns n)) x -
      weakFDeriv μ Ω u x) p (μ.restrict Ω)) atTop (𝓝 0) := by
    refine (hφ1.comp hns').congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [weakFDeriv_ae_eq_fderiv (μ := μ) (Ω := Ω)
      ((φ (ns n)).contDiff.of_le (by simp)).contDiffOn] with x hx
    rw [hx]
  refine memWkpZero_of_tendsto hp (g := fun n x ↦ G (φ (ns n) x)) (fun n ↦
    memWkpZero_of_contDiff hp hp' (hG.comp ((φ (ns n)).contDiff.of_le (by simp)))
      ((φ (ns n)).hasCompactSupport.comp_left hG0)
      ((tsupport_comp_subset hG0 _).trans (φ (ns n)).tsupport_subset))
    (hW.comp_contDiff_of_map_zero hG hC hG0) ?_
    (tendsto_eLpNorm_weakFDeriv_comp_sub hp hp' (g := fun n ↦ φ (ns n))
      (fun n ↦ memWkp_testFunction _) hW hG hC hconv1 hae)
  have hm : ∀ n, AEStronglyMeasurable (fun x ↦ G (φ (ns n) x) - G (u x)) (μ.restrict Ω) :=
    fun n ↦ (hG.continuous.comp (φ (ns n)).contDiff.continuous).aestronglyMeasurable.sub
      (hG.continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable)
  exact tendsto_eLpNorm_zero_of_ae_le_mul (C.toNNReal : ℝ) hm
    (fun n ↦ ae_of_all _ fun x ↦ hL.norm_sub_le _ _) (hφ0.comp hns')

end PDEResLib
