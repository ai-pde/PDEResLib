import PDEResLib.Toolkit.MeasureTheory.Lp.NormCongr
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLaplacianSecondDerivative
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLaplacianSchwartz
import PDEResLib.Toolkit.MeasureTheory.Convolution.Mollifier
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# The Calderón–Zygmund inequality for the Laplacian: from Schwartz functions to `C²_c`

This module proves `CZLaplacian.SecondDerivativeLp n p` for every `n` and every `1 < p < ∞`
(`CZLaplacian.secondDerivativeLp`):

  `‖∂ᵢ∂ⱼ v‖_{L^p(ℝⁿ)} ≤ C_CZ(n, p) ‖Δv‖_{L^p(ℝⁿ)}`  for all `v ∈ C²_c(ℝⁿ)`.

The Schwartz case is `CZLaplacianSchwartz.lp_estimate`; the extension to `v ∈ C²_c` is by
**mollification**: with the normalized bumps `ρₘ` of radius `1/(m+1)`
(`PDEResLib.bumpOfRadius`), `vₘ = ρₘ ⋆ v`
(`mollify`) is `C^∞_c ⊂ 𝓢`, its coordinate Hessian is the mollification of the coordinate Hessian
of `v` (`coordHessian_mollify`: the derivatives fall on the `C²` factor), and
`‖∂ᵢ∂ⱼvₘ − ∂ᵢ∂ⱼv‖_p → 0`, `‖Δvₘ − Δv‖_p → 0` (`tendsto_eLpNorm_mollify_sub`, the `Lᵖ`
convergence of mollifiers `PDEResLib.tendsto_eLpNorm_normed_convolution_sub` applied to the
functions `∂ᵢ∂ⱼv`). Passing to the limit in `‖∂ᵢ∂ⱼvₘ‖_p ≤ C‖Δvₘ‖_p` gives the claim.
Real-valued functions are embedded in the complex Schwartz space via `ℝ ↪ ℂ`
(`fderiv_ofReal_comp_apply`, `eLpNorm_ofReal_comp`).
-/

open MeasureTheory Filter Topology Metric
open scoped ContDiff Convolution SchwartzMap ENNReal

noncomputable section

namespace CZLaplacian

variable {n : ℕ}

/-! ### Mollification of `C²_c` functions on `ℝⁿ` -/

/-- The mollification `vₘ = ρₘ ⋆ v`, `ρₘ` the normalized bump of radius `1/(m+1)` on `ℝⁿ`. -/
def mollify (m : ℕ) (v : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  (PDEResLib.bumpOfRadius (EuclideanSpace ℝ (Fin n)) (1 / ((m : ℝ) + 1))).normed volume
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v

/-- If `v` is continuous, then `mollify m v` is smooth. -/
theorem contDiff_mollify (m : ℕ) {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v) :
    ContDiff ℝ ∞ (mollify m v) :=
  ContDiffBump.hasCompactSupport_normed _ |>.contDiff_convolution_left _
    (ContDiffBump.contDiff_normed _) hv.locallyIntegrable

/-- If `v` has compact support, then `mollify m v` has compact support. -/
theorem hasCompactSupport_mollify (m : ℕ) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvc : HasCompactSupport v) : HasCompactSupport (mollify m v) :=
  (ContDiffBump.hasCompactSupport_normed _).convolution _ hvc

/-- The derivative of a mollification of a `C¹_c` function falls on that function:
`∂_e (ρₘ ⋆ g) = ρₘ ⋆ ∂_e g`. -/
theorem fderiv_mollify_apply (m : ℕ) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (x e : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (mollify m g) x e = mollify m (fun a ↦ fderiv ℝ g a e) x := by
  have hρ : LocallyIntegrable
      ((PDEResLib.bumpOfRadius (EuclideanSpace ℝ (Fin n)) (1 / ((m : ℝ) + 1))).normed volume)
      volume :=
    (ContDiffBump.integrable_normed _).locallyIntegrable
  have hd := hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hρ hg x
  rw [mollify, hd.fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hρ (hgc.fderiv ℝ)
    (hg.continuous_fderiv one_ne_zero) x e

/-- `∂ⱼ v` of a `C²_c` function is `C¹_c`. -/
theorem contDiff_coordDeriv {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v) (j : Fin n) :
    ContDiff ℝ 1 (fun a ↦ fderiv ℝ v a (EuclideanSpace.single j 1)) :=
  (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- If `v` has compact support, then the map `fun a ↦ fderiv ℝ v a (EuclideanSpace.single j 1)`
has compact support. -/
theorem hasCompactSupport_coordDeriv {v : EuclideanSpace ℝ (Fin n) → ℝ} (hvc : HasCompactSupport v)
    (j : Fin n) : HasCompactSupport (fun a ↦ fderiv ℝ v a (EuclideanSpace.single j 1)) :=
  (hvc.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single j 1)) rfl

/-- If `v` is twice continuously differentiable, then `coordHessian v i j` is continuous. -/
theorem continuous_coordHessian {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v)
    (i j : Fin n) : Continuous (coordHessian v i j) :=
  ((contDiff_coordDeriv hv j).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- If `v` has compact support, then `coordHessian v i j` has compact support. -/
theorem hasCompactSupport_coordHessian {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvc : HasCompactSupport v) (i j : Fin n) : HasCompactSupport (coordHessian v i j) :=
  hasCompactSupport_coordDeriv (hasCompactSupport_coordDeriv hvc j) i

/-- If `v` is twice continuously differentiable, then `laplacianCoord v` is continuous. -/
theorem continuous_laplacianCoord {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (laplacianCoord v) :=
  continuous_finsetSum _ fun k _ ↦ continuous_coordHessian hv k k

/-- **The Hessian of a mollification is the mollification of the Hessian** (`v ∈ C²_c`). -/
theorem coordHessian_mollify (m : ℕ) {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v)
    (hvc : HasCompactSupport v) (i j : Fin n) :
    coordHessian (mollify m v) i j = mollify m (coordHessian v i j) := by
  funext x
  unfold coordHessian
  have h1 : (fun y ↦ fderiv ℝ (mollify m v) y (EuclideanSpace.single j 1)) =
      mollify m (fun a ↦ fderiv ℝ v a (EuclideanSpace.single j 1)) :=
    funext fun y ↦ fderiv_mollify_apply m (hv.of_le one_le_two) hvc y _
  rw [h1, fderiv_mollify_apply m (contDiff_coordDeriv hv j) (hasCompactSupport_coordDeriv hvc j)]

/-! ### Convergence of mollifications in `L^p` -/

/-- `‖ρₘ ⋆ f − f‖_{L^p} → 0` for `f ∈ L^p`, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_mollify_sub {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) :
    Tendsto (fun m ↦ eLpNorm (fun x ↦ mollify m f x - f x) p volume) atTop (𝓝 0) :=
  PDEResLib.tendsto_eLpNorm_normed_convolution_sub
    ((PDEResLib.tendsto_bumpOfRadius_rOut (EuclideanSpace ℝ (Fin n))).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)) hp1 hpt hf

/-! ### Real functions as complex Schwartz functions -/

/-- `∂_e (ℝ ↪ ℂ ∘ g) = ℝ ↪ ℂ ∘ ∂_e g` for differentiable `g`. -/
theorem fderiv_ofReal_comp_apply {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Differentiable ℝ g)
    (x e : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ ((g y : ℝ) : ℂ)) x e = ((fderiv ℝ g x e : ℝ) : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x (hg x).hasFDerivAt).fderiv
  change fderiv ℝ (Complex.ofRealCLM ∘ g) x e = _
  rw [h]
  rfl

/-- `‖ℝ ↪ ℂ ∘ g‖_{L^p} = ‖g‖_{L^p}`. -/
theorem eLpNorm_ofReal_comp (g : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ ((g x : ℝ) : ℂ)) p volume = eLpNorm g p volume :=
  PDEResLib.eLpNorm_congr_norm_ae_of_iff
    Complex.isometry_ofReal.isEmbedding.aestronglyMeasurable_comp_iff
    (Eventually.of_forall fun x ↦ by simp)

/-- The coordinate Hessian commutes with `ℝ ↪ ℂ` for `C²` functions. -/
theorem coordHessian_ofReal_comp {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v)
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ((v z : ℝ) : ℂ)) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) = ((coordHessian v i j x : ℝ) : ℂ) := by
  have h1 : (fun y ↦ fderiv ℝ (fun z ↦ ((v z : ℝ) : ℂ)) y (EuclideanSpace.single j 1)) =
      fun y ↦ ((fderiv ℝ v y (EuclideanSpace.single j 1) : ℝ) : ℂ) :=
    funext fun y ↦ fderiv_ofReal_comp_apply (hv.differentiable (by norm_num)) y _
  rw [h1, fderiv_ofReal_comp_apply ((contDiff_coordDeriv hv j).differentiable one_ne_zero)]
  rfl

/-! ### The Calderón–Zygmund inequality for `C²_c` functions -/

/-- **Extension from Schwartz functions to `C²_c`.** If `‖∂ᵢ∂ⱼu‖_p ≤ C‖Δu‖_p` for all complex
Schwartz `u`, then `‖∂ᵢ∂ⱼv‖_p ≤ C‖Δv‖_p` for all real `v ∈ C²_c` (`1 ≤ p < ∞`). -/
theorem eLpNorm_coordHessian_le_of_schwartz {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) {C : ℝ}
    (hS : ∀ (i j : Fin n) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      eLpNorm (CZLaplacianSchwartz.hess i j u : EuclideanSpace ℝ (Fin n) → ℂ) p volume ≤
        ENNReal.ofReal C *
          eLpNorm (CZLaplacianSchwartz.lap u : EuclideanSpace ℝ (Fin n) → ℂ) p volume)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v)
    (i j : Fin n) :
    eLpNorm (coordHessian v i j) p volume ≤
      ENNReal.ofReal C * eLpNorm (laplacianCoord v) p volume := by
  -- the mollifications `vₘ` and their Schwartz complexifications `uₘ`
  have hvm : ∀ m, ContDiff ℝ ∞ (mollify m v) := fun m ↦ contDiff_mollify m hv.continuous
  have hvmc : ∀ m, HasCompactSupport (mollify m v) := fun m ↦ hasCompactSupport_mollify m hvc
  have hvm2 : ∀ m, ContDiff ℝ 2 (mollify m v) := fun m ↦
    (hvm m).of_le (WithTop.coe_le_coe.mpr le_top)
  let u : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := fun m ↦
    ((hvmc m).comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hvm m) : ContDiff ℝ ∞ fun x ↦ ((mollify m v x : ℝ) : ℂ))
  have hu : ∀ m, (u m : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ ((mollify m v x : ℝ) : ℂ) :=
    fun m ↦ rfl
  -- Hessian and Laplacian of `uₘ` are those of `vₘ`
  have hhess : ∀ m (i j : Fin n),
      (CZLaplacianSchwartz.hess i j (u m) : EuclideanSpace ℝ (Fin n) → ℂ) =
        fun x ↦ ((coordHessian (mollify m v) i j x : ℝ) : ℂ) := by
    intro m i j
    rw [CZLaplacianSchwartz.hess_coe, hu]
    funext x
    exact coordHessian_ofReal_comp (hvm2 m) i j x
  have hlap : ∀ m, (CZLaplacianSchwartz.lap (u m) : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x ↦ ((laplacianCoord (mollify m v) x : ℝ) : ℂ) := by
    intro m
    rw [CZLaplacianSchwartz.lap_coe, hu]
    funext x
    unfold laplacianCoord
    push_cast
    exact Finset.sum_congr rfl fun k _ ↦ coordHessian_ofReal_comp (hvm2 m) k k x
  -- the Schwartz estimate for `vₘ`
  have hest : ∀ m, eLpNorm (coordHessian (mollify m v) i j) p volume ≤
      ENNReal.ofReal C * eLpNorm (laplacianCoord (mollify m v)) p volume := by
    intro m
    have := hS i j (u m)
    rwa [hhess, hlap, eLpNorm_ofReal_comp, eLpNorm_ofReal_comp] at this
  -- measurability
  have hmeasH : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 2 g → ∀ (k l : Fin n),
      AEStronglyMeasurable (coordHessian g k l) volume :=
    fun g hg k l ↦ (continuous_coordHessian hg k l).aestronglyMeasurable
  -- the error terms
  set a : ℕ → ℝ≥0∞ := fun m ↦
    eLpNorm (coordHessian (mollify m v) i j - coordHessian v i j) p volume with ha
  set b : ℕ → ℝ≥0∞ := fun m ↦
    ∑ k, eLpNorm (coordHessian (mollify m v) k k - coordHessian v k k) p volume with hb
  have hconv : ∀ k l : Fin n, Tendsto (fun m ↦
      eLpNorm (coordHessian (mollify m v) k l - coordHessian v k l) p volume) atTop (𝓝 0) := by
    intro k l
    have h := tendsto_eLpNorm_mollify_sub
      ((continuous_coordHessian hv k l).memLp_of_hasCompactSupport
        (hasCompactSupport_coordHessian hvc k l)) hp1 hpt
    refine h.congr fun m ↦ ?_
    congr 1
    funext x
    rw [Pi.sub_apply, coordHessian_mollify m hv hvc]
  have ha0 : Tendsto a atTop (𝓝 0) := hconv i j
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun k _ ↦ hconv k k
    simpa [hb] using this
  -- the bound for each `m`
  have hbound : ∀ m, eLpNorm (coordHessian v i j) p volume ≤
      a m + ENNReal.ofReal C * (b m + eLpNorm (laplacianCoord v) p volume) := by
    intro m
    have hF := hmeasH _ (hvm2 m) i j
    have hG := hmeasH _ hv i j
    have hΔm : AEStronglyMeasurable (laplacianCoord (mollify m v)) volume :=
      (continuous_laplacianCoord (hvm2 m)).aestronglyMeasurable
    have hΔ : AEStronglyMeasurable (laplacianCoord v) volume :=
      (continuous_laplacianCoord hv).aestronglyMeasurable
    have hsum : eLpNorm (laplacianCoord (mollify m v) - laplacianCoord v) p volume ≤ b m := by
      have heq : laplacianCoord (mollify m v) - laplacianCoord v =
          ∑ k, (coordHessian (mollify m v) k k - coordHessian v k k) := by
        funext x
        simp only [Pi.sub_apply, laplacianCoord, Finset.sum_apply, Finset.sum_sub_distrib]
      rw [heq]
      exact eLpNorm_sum_le hp1
    calc eLpNorm (coordHessian v i j) p volume
        = eLpNorm (coordHessian (mollify m v) i j -
            (coordHessian (mollify m v) i j - coordHessian v i j)) p volume := by
          congr 1; funext x; simp
      _ ≤ eLpNorm (coordHessian (mollify m v) i j) p volume + a m :=
          eLpNorm_sub_le hp1
      _ ≤ ENNReal.ofReal C * eLpNorm (laplacianCoord (mollify m v)) p volume + a m :=
          add_le_add (hest m) le_rfl
      _ ≤ ENNReal.ofReal C * (b m + eLpNorm (laplacianCoord v) p volume) + a m := by
          gcongr
          calc eLpNorm (laplacianCoord (mollify m v)) p volume
              = eLpNorm ((laplacianCoord (mollify m v) - laplacianCoord v) + laplacianCoord v)
                  p volume := by rw [sub_add_cancel]
            _ ≤ eLpNorm (laplacianCoord (mollify m v) - laplacianCoord v) p volume +
                  eLpNorm (laplacianCoord v) p volume := eLpNorm_add_le hp1
            _ ≤ _ := add_le_add hsum le_rfl
      _ = _ := add_comm _ _
  -- pass to the limit
  have hlim : Tendsto
      (fun m ↦ a m + ENNReal.ofReal C * (b m + eLpNorm (laplacianCoord v) p volume)) atTop
      (𝓝 (0 + ENNReal.ofReal C * (0 + eLpNorm (laplacianCoord v) p volume))) :=
    ha0.add (ENNReal.Tendsto.const_mul (hb0.add tendsto_const_nhds) (Or.inr ENNReal.ofReal_ne_top))
  rw [zero_add, zero_add] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-- **The Calderón–Zygmund inequality for the Laplacian**: for every dimension `n` and every
`1 < p < ∞`, `CZLaplacian.SecondDerivativeLp n p` holds, i.e. there is `C_CZ(n, p) ≥ 0` with
`‖∂ᵢ∂ⱼv‖_{L^p} ≤ C_CZ ‖Δv‖_{L^p}` for all `v ∈ C²_c(ℝⁿ)` and all `i, j`. -/
theorem secondDerivativeLp (n : ℕ) {p : ℝ} (hp : 1 < p) : SecondDerivativeLp n p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, fun _ _ _ i ↦ i.elim0⟩
  · have hp1 : 1 < ENNReal.ofReal p := ENNReal.one_lt_ofReal.2 hp
    obtain ⟨C, hC0, hC⟩ := CZLaplacianSchwartz.lp_estimate hn hp1 ENNReal.ofReal_ne_top
    exact ⟨C, hC0, fun v hv hvc i j ↦
      eLpNorm_coordHessian_le_of_schwartz hp1.le ENNReal.ofReal_ne_top hC hv hvc i j⟩

end CZLaplacian

end
