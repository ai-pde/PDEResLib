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
`Ω`, hence in `W₀^{1,p}` (they are `C¹` limits of test functions,
`PDEResLib.exists_seq_testFunction_tendstoUniformly`), and converge to `G ∘ u`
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
/-- `f ∈ W₀^{1,p}(Ω)` iff `f ∈ W^{1,p}(Ω)` and some test functions converge to `f` in `Lᵖ(Ω)`, with
their differentials converging to the weak differential of `f`. -/
theorem memWkpZero_one_iff {f : E → F} :
    MemWkpZero μ Ω p 1 f ↔ MemWkp μ Ω p 1 f ∧ ∃ φ : ℕ → 𝓓(Ω, F),
      Tendsto (fun n ↦ eLpNorm (fun x ↦ φ n x - f x) p (μ.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ fderiv ℝ (φ n) x - weakFDeriv μ Ω f x) p
        (μ.restrict Ω)) atTop (𝓝 0) := by
  refine and_congr_right fun _ ↦ exists_congr fun φ ↦ ?_
  refine ⟨fun h ↦ ⟨(h 0 zero_le_one).congr fun _ ↦ eLpNorm_iteratedFDeriv_zero_sub ..,
    (h 1 le_rfl).congr fun _ ↦ eLpNorm_iteratedFDeriv_one_sub ..⟩, fun h j hj ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
  · exact h.1.congr fun _ ↦ (eLpNorm_iteratedFDeriv_zero_sub ..).symm
  · exact h.2.congr fun _ ↦ (eLpNorm_iteratedFDeriv_one_sub ..).symm

end Criterion

/-! ### Compactly supported `C¹` functions -/

/-- **Compactly supported `C¹` functions are in `W₀^{1,p}`**: a `C¹` function with compact support
in `Ω` lies in `W₀^{1,p}(Ω)`, `p < ∞` (its mollifications are test functions on `Ω`). -/
private theorem memWkpZero_of_contDiff (hp' : p ≠ ⊤) {g : E → F}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω) :
    MemWkpZero μ Ω p 1 g := by
  obtain ⟨K, φ, hK, -, hφK, hφ, hDφ⟩ := exists_seq_testFunction_tendstoUniformly hg hgc hgΩ
  have hD := (hasWeakFDeriv_of_contDiffOn (μ := μ) (Ω := Ω) hg.contDiffOn).weakFDeriv_ae_eq
  refine memWkpZero_one_iff.2 ⟨memWkp_of_contDiffOn hg.contDiffOn fun j hj ↦
    ((hg.continuous_iteratedFDeriv (by exact_mod_cast hj)).memLp_of_hasCompactSupport
      (hgc.iteratedFDeriv j)).restrict _, φ, tendsto_eLpNorm_sub_of_tendstoUniformly hp'
      (fun n ↦ (φ n).contDiff.continuous.aestronglyMeasurable) hK (fun n x hx ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφK n h)) hφ,
    (tendsto_eLpNorm_sub_of_tendstoUniformly hp' (fun n ↦
      ((φ n).contDiff.continuous_fderiv (by simp)).aestronglyMeasurable) hK (fun n x hx ↦
      fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hφK n h)) hDφ).congr fun n ↦ eLpNorm_congr_ae
        (hD.mono fun x hx ↦ by simp only [hx])⟩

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
    memWkpZero_of_contDiff hp' (hG.comp ((φ (ns n)).contDiff.of_le (by simp)))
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
