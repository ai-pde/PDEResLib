import Mathlib.Analysis.Calculus.MeanValue
import PDE.FunctionSpaces.SobolevSpace.MollificationConvergence
import PDE.FunctionSpaces.SobolevSpace.SobolevExtensionBall

/-!
# `W^{1,∞}` functions have Lipschitz representatives

Every `v ∈ W^{1,∞}(ℝᵈ)` agrees a.e. with a Lipschitz function, with Lipschitz constant controlled
by `‖∇v‖_{L^∞}` and sup-norm controlled by `‖v‖_{L^∞}`; via the extension operator of
`SobolevExtensionBall.lean` the same holds for `W^{1,∞}(B)`, `B = (-1,1)ᵈ` the sup-norm unit ball
(Evans, §5.8, Theorem 4; the source of Problem 1427).

**Proof (mollification).** For `v ∈ W^{1,∞}(ℝᵈ)` the mollifications `v_n = v ⋆ η_n` are smooth
with `∂ᵢv_n = (∂ᵢv) ⋆ η_n` (`fderiv_mollify_eq_mollify_weakDeriv`), so `|∂ᵢv_n| ≤ ‖∂ᵢv‖_{L^∞}`
everywhere (`abs_mollify_univ_le`) and `‖Dv_n(x)‖ ≤ d · L` for the sup norm
(`norm_fderiv_mollify_le_of_weakDeriv_bounded`); the mean value inequality makes `v_n`
`(d·L)`-Lipschitz (`lipschitzWith_mollify_of_weakDeriv_bounded`). Since `v_n → v` a.e. (Lebesgue
differentiation, `ae_tendsto_mollify_class`), `v` is `(d·L)`-Lipschitz on a set `A` of full measure;
the McShane extension (`LipschitzOnWith.extend_real`) of `v|_A`, clamped to `[−M, M]`, is the
required representative (`exists_lipschitz_representative_univ`).

Main results:

* `Sobolev.ae_abs_le_norm`, `Sobolev.ae_abs_weakDeriv_le_norm` — for `v ∈ W^{1,∞}(U)`,
  `|v| ≤ ‖v‖_{W^{1,∞}}` and `|∂ᵢv| ≤ ‖v‖_{W^{1,∞}}` a.e.
* `Sobolev.exists_lipschitz_representative_univ` — the `ℝᵈ` statement with explicit constants.
* `Sobolev.exists_lipschitz_representative_ball` — **`W^{1,∞}(B) ⊂ C^{0,1}(closure B)`**: there is
  `C = C(d)` such that every `u ∈ W^{1,∞}(B)` agrees a.e. on `B` with a function `F : ℝᵈ → ℝ` that is
  `(d · C ‖u‖)`-Lipschitz (sup norm) with `|F| ≤ C ‖u‖` everywhere.
-/

open MeasureTheory ENNReal Filter Topology Set
open scoped Convolution

namespace Sobolev

variable {d : ℕ+}

/-! ### `L^∞` bounds -/

/-- An `L^∞` function is a.e. bounded by (the real value of) its `L^∞` norm. -/
theorem ae_abs_le_toReal_eLpNorm_top {μ : Measure (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (hf : eLpNorm f ⊤ μ ≠ ⊤) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top (aestronglyMeasurable_of_eLpNorm_ne_top hf), Real.eNorm_eq_ofReal_abs] at hx
  have h2 : ENNReal.ofReal |f x| ≤ ENNReal.ofReal (eLpNorm f ⊤ μ).toReal := by
    rw [ENNReal.ofReal_toReal hf]
    exact hx
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h2

variable {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- `|v| ≤ ‖v‖_{W^{1,∞}(U)}` a.e. on `U` for `v ∈ W^{1,∞}(U)`. -/
theorem ae_abs_le_norm (v : WkpU d 1 ⊤ U hU) :
    ∀ᵐ x ∂(μU d U), |(v : (Fin d → ℝ) → ℝ) x| ≤ ‖v‖ := by
  have h1 := ae_abs_le_toReal_eLpNorm_top (WkpU.memLp v).eLpNorm_ne_top
  have h2 : (eLpNorm (v : (Fin d → ℝ) → ℝ) ⊤ (μU d U)).toReal ≤ ‖v‖ := by
    have h := WkpU.norm_toLp_le v
    rw [Lp.norm_def] at h
    simp only [WkpU.toLp] at h
    rw [eLpNorm_congr_ae (WkpU.memLp v).coeFn_toLp] at h
    exact h
  filter_upwards [h1] with x hx
  exact hx.trans h2

/-- `|∂ᵢv| ≤ ‖v‖_{W^{1,∞}(U)}` a.e. on `U` for `v ∈ W^{1,∞}(U)`. -/
theorem ae_abs_weakDeriv_le_norm (v : WkpU d 1 ⊤ U hU) (i : Fin d) :
    ∀ᵐ x ∂(μU d U),
      |(WkpU.weakDeriv v 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x| ≤ ‖v‖ := by
  have h1 := ae_abs_le_toReal_eLpNorm_top
    (WkpU.weakDeriv_memLp v 1 le_rfl (fun _ ↦ i)).eLpNorm_ne_top
  have h2 : (eLpNorm (WkpU.weakDeriv v 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) ⊤
      (μU d U)).toReal ≤ ‖v‖ := by
    have h := WkpU.norm_derivtoLp_le v 1 le_rfl (fun _ ↦ i)
    rw [Lp.norm_def] at h
    simp only [WkpU.derivtoLp] at h
    rw [eLpNorm_congr_ae (WkpU.weakDeriv_memLp v 1 le_rfl (fun _ ↦ i)).coeFn_toLp] at h
    exact h
  filter_upwards [h1] with x hx
  exact hx.trans h2

/-! ### Mollification of a bounded function -/

/-- **Sup bound for the mollification**: if `|g| ≤ C` a.e., then `|g ⋆ η| ≤ C` everywhere. -/
theorem abs_mollify_univ_le (φ : ContDiffBump (0 : Fin d → ℝ))
    (g : (Fin d → ℝ) →ₘ[μU d univ] ℝ) {C : ℝ}
    (hg : ∀ᵐ x ∂(μU d univ), |(g : (Fin d → ℝ) → ℝ) x| ≤ C) (x : Fin d → ℝ) :
    |mollify φ univ g x| ≤ C := by
  have hg1 : ∀ᵐ t ∂(volume.restrict univ), |(g : (Fin d → ℝ) → ℝ) t| ≤ C := hg
  rw [Measure.restrict_univ] at hg1
  have hg' : ∀ᵐ t ∂volume, |extZ univ g t| ≤ C := by
    filter_upwards [hg1] with t ht
    simpa [extZ] using ht
  simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hint : Integrable (fun t ↦ C * φ.normed volume (x - t)) volume :=
    (integrable_normed_shift φ x).const_mul C
  have hbound : ∀ᵐ t ∂volume,
      ‖extZ univ g t * φ.normed volume (x - t)‖ ≤ C * φ.normed volume (x - t) := by
    filter_upwards [hg'] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_right ht (φ.nonneg_normed _)
  calc |∫ t, extZ univ g t * φ.normed volume (x - t)|
      = ‖∫ t, extZ univ g t * φ.normed volume (x - t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, C * φ.normed volume (x - t) := norm_integral_le_of_norm_le hint hbound
    _ = C := by rw [integral_const_mul, integral_normed_shift, mul_one]

/-- **Gradient bound for the mollification of a `W^{1,∞}` function**: if `|∂ᵢv| ≤ L` a.e. for all
`i`, then `‖D(v ⋆ η)(x)‖ ≤ d · L` (operator norm for the sup norm on `ℝᵈ`). -/
theorem norm_fderiv_mollify_le_of_weakDeriv_bounded (v : WkpU d 1 ⊤ univ isOpen_univ)
    {L : ℝ} (hL : 0 ≤ L)
    (hv : ∀ i : Fin d, ∀ᵐ x ∂(μU d univ),
      |(WkpU.weakDeriv v 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x| ≤ L)
    (φ : ContDiffBump (0 : Fin d → ℝ)) (x : Fin d → ℝ) :
    ‖fderiv ℝ (mollify φ univ v.val.val) x‖ ≤ (d : ℝ) * L := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hpart : ∀ i : Fin d, |fderiv ℝ (mollify φ univ v.val.val) x (Pi.single i 1)| ≤ L := by
    intro i
    rw [fderiv_mollify_eq_mollify_weakDeriv φ v i x (subset_univ _)]
    exact abs_mollify_univ_le φ _ (hv i) x
  calc ‖fderiv ℝ (mollify φ univ v.val.val) x w‖
      = |∑ i : Fin d, w i * fderiv ℝ (mollify φ univ v.val.val) x (Pi.single i 1)| := by
        conv_lhs => rw [hw]
        rw [map_sum, Real.norm_eq_abs]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
    _ ≤ ∑ i : Fin d, |w i * fderiv ℝ (mollify φ univ v.val.val) x (Pi.single i 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖w‖ * L := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul ?_ (hpart i) (abs_nonneg _) (norm_nonneg _)
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm w i
    _ = (d : ℝ) * L * ‖w‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The mollification of a `W^{1,∞}` function is Lipschitz** with constant `d · L`, where
`|∂ᵢv| ≤ L` a.e. for all `i` (sup norm on `ℝᵈ`). -/
theorem lipschitzWith_mollify_of_weakDeriv_bounded (v : WkpU d 1 ⊤ univ isOpen_univ)
    {L : ℝ} (hL : 0 ≤ L)
    (hv : ∀ i : Fin d, ∀ᵐ x ∂(μU d univ),
      |(WkpU.weakDeriv v 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x| ≤ L)
    (φ : ContDiffBump (0 : Fin d → ℝ)) :
    LipschitzWith ((d : ℝ) * L).toNNReal (mollify φ univ v.val.val) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) ?_ fun x ↦ ?_
  · exact (mollify_contDiff φ isOpen_univ (WkpU.memLp v) (n := 1)).differentiable (by simp)
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
    exact norm_fderiv_mollify_le_of_weakDeriv_bounded v hL hv φ x

/-! ### The Lipschitz representative -/

/-- **`W^{1,∞}(ℝᵈ)` functions have Lipschitz representatives.** If `v ∈ W^{1,∞}(ℝᵈ)`, `|∂ᵢv| ≤ L`
a.e. for all `i` and `|v| ≤ M` a.e. (`L, M ≥ 0`), then there is `F : ℝᵈ → ℝ`, `(d·L)`-Lipschitz (sup norm),
with `|F| ≤ M` everywhere and `F = v` a.e. -/
theorem exists_lipschitz_representative_univ (v : WkpU d 1 ⊤ univ isOpen_univ)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hv : ∀ i : Fin d, ∀ᵐ x ∂(μU d univ),
      |(WkpU.weakDeriv v 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x| ≤ L)
    (hvM : ∀ᵐ x ∂(μU d univ), |(v : (Fin d → ℝ) → ℝ) x| ≤ M) :
    ∃ F : (Fin d → ℝ) → ℝ, LipschitzWith ((d : ℝ) * L).toNNReal F ∧ (∀ x, |F x| ≤ M) ∧
      (⇑v : (Fin d → ℝ) → ℝ) =ᵐ[μU d univ] F := by
  set K : NNReal := ((d : ℝ) * L).toNNReal with hK
  have hconv : ∀ᵐ x ∂(μU d univ), Tendsto (fun n ↦ mollify (Mollifier.stdBumpSeq n) univ v.val.val x)
      atTop (𝓝 ((v : (Fin d → ℝ) → ℝ) x)) :=
    ae_tendsto_mollify_class isOpen_univ (LplocLocallyIntegU d 1 le_rfl univ isOpen_univ v.val.2)
  set A : Set (Fin d → ℝ) := {x | Tendsto (fun n ↦ mollify (Mollifier.stdBumpSeq n) univ v.val.val x)
      atTop (𝓝 ((v : (Fin d → ℝ) → ℝ) x)) ∧ |(v : (Fin d → ℝ) → ℝ) x| ≤ M} with hA
  have hAae : ∀ᵐ x ∂(μU d univ), x ∈ A := by
    filter_upwards [hconv, hvM] with x h1 h2
    exact ⟨h1, h2⟩
  have hlip : LipschitzOnWith K (⇑v : (Fin d → ℝ) → ℝ) A := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hn : ∀ n, dist (mollify (Mollifier.stdBumpSeq n) univ v.val.val x)
        (mollify (Mollifier.stdBumpSeq n) univ v.val.val y) ≤ K * dist x y :=
      fun n ↦ (lipschitzWith_mollify_of_weakDeriv_bounded v hL hv
        (Mollifier.stdBumpSeq n)).dist_le_mul x y
    have hlim : Tendsto (fun n ↦ dist (mollify (Mollifier.stdBumpSeq n) univ v.val.val x)
        (mollify (Mollifier.stdBumpSeq n) univ v.val.val y)) atTop
        (𝓝 (dist ((v : (Fin d → ℝ) → ℝ) x) ((v : (Fin d → ℝ) → ℝ) y))) :=
      hx.1.dist hy.1
    exact le_of_tendsto' hlim hn
  obtain ⟨G, hG, hGv⟩ := hlip.extend_real
  refine ⟨fun x ↦ max (min (G x) M) (-M), (hG.min_const M).max_const (-M), fun x ↦ ?_, ?_⟩
  · rw [abs_le]
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  · filter_upwards [hAae] with x hx
    have h1 : G x = (v : (Fin d → ℝ) → ℝ) x := (hGv hx).symm
    have h2 := abs_le.mp hx.2
    show (v : (Fin d → ℝ) → ℝ) x = max (min (G x) M) (-M)
    rw [h1, min_eq_left h2.2, max_eq_left h2.1]

/-- **`W^{1,∞}(B) ⊂ C^{0,1}`** for the sup-norm unit ball `B = (-1,1)ᵈ`: there is `C = C(d) ≥ 0`
such that every `u ∈ W^{1,∞}(B)` agrees a.e. on `B` with a function `F : ℝᵈ → ℝ` which is
`(d · C ‖u‖)`-Lipschitz (sup norm) and satisfies `|F| ≤ C ‖u‖` everywhere. -/
theorem exists_lipschitz_representative_ball :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : WkpU d 1 ⊤ (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball,
        ∃ F : (Fin d → ℝ) → ℝ, LipschitzWith ((d : ℝ) * (C * ‖u‖)).toNNReal F ∧
          (∀ x, |F x| ≤ C * ‖u‖) ∧
          (⇑u : (Fin d → ℝ) → ℝ) =ᵐ[μU d (Metric.ball 0 1)] F := by
  obtain ⟨C, hC0, hE⟩ := exists_extension_ball (d := d) (p := ⊤)
  refine ⟨C, hC0, fun u ↦ ?_⟩
  obtain ⟨v, hv_ae, -, hv_norm⟩ := hE u
  have hL : 0 ≤ C * ‖u‖ := by positivity
  obtain ⟨F, hF, hFM, hvF⟩ := exists_lipschitz_representative_univ v hL hL
    (fun i ↦ (ae_abs_weakDeriv_le_norm v i).mono fun x hx ↦ hx.trans hv_norm)
    ((ae_abs_le_norm v).mono fun x hx ↦ hx.trans hv_norm)
  refine ⟨F, hF, hFM, ?_⟩
  exact hv_ae.symm.trans (ae_mono (Measure.restrict_mono (subset_univ _) le_rfl) hvF)

end Sobolev
