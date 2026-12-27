import PDEResLib.ConvexIntegration.Scheme.LimitFunctions
import PDEResLib.ConvexIntegration.Transport.Limit

/-!
# `W^{1,p̃}` regularity of the limit field

**Generic part** (any sequence `s_q` of classical solutions, used by both the 2018 scheme and
the 2019 test paper): if the `W^{1,p̃}` observables `w_q(t) = (u_q(t), (∂ᵢ u_q(t))ᵢ)` converge to
`L(t)` for `t ∈ s`, with `L` continuous on `s`, and `u(t)` agrees a.e. with the first component of
`L(t)`, then `u ∈ C(s; W^{1,p̃})` (`continuousW1p_of_tendsto_w`), with weak gradient the second
component of `L`. The a.e. identification follows from any `L^{r'}` convergence `u_q(t) → u(t)`
(`ae_eq_fst_of_tendsto_w`); the weak-gradient identity comes from integration by parts for the
smooth `u_q` (`integral_fst_mul_pd_of_tendsto_w`).

**The `L^p` scheme**: for the limit functions of `Scheme/LimitFunctions.lean`,
`LpIterationData.continuousW1p` gives `u ∈ C([0,1]; W^{1,p̃}(𝕋^{n+1}))`, the identification
using the `L^{p'}` convergence of `u_q`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration

/-- Passing to the limit in `∫ f_q g` when `f_q → f` in `L¹` and `g` is bounded. -/
theorem tendsto_integral_mul_of_tendsto {ι : Type*} [Fintype ι] {fq : ℕ → (ι → ℝ) → ℝ}
    {f g : (ι → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x, ‖g x‖ ≤ C)
    (hgm : AEStronglyMeasurable g (vol ι)) (hfq : ∀ q, Integrable (fq q) (vol ι))
    (hf : Integrable f (vol ι))
    (h : Tendsto (fun q => (eLpNorm (fun x => fq q x - f x) 1 (vol ι)).toReal) atTop (𝓝 0)) :
    Tendsto (fun q => ∫ x, fq q x * g x ∂(vol ι)) atTop (𝓝 (∫ x, f x * g x ∂(vol ι))) := by
  have hint : ∀ q, Integrable (fun x => fq q x * g x) (vol ι) := fun q =>
    (hfq q).mul_bdd hgm (Eventually.of_forall hg)
  have hintf : Integrable (fun x => f x * g x) (vol ι) := hf.mul_bdd hgm (Eventually.of_forall hg)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun q => norm_nonneg _) (fun q => ?_) (by simpa using h.const_mul C)
  rw [← integral_sub (hint q) hintf]
  have e : (fun x => fq q x * g x - f x * g x) = fun x => (fq q x - f x) * g x := by
    funext x; ring
  rw [e]
  have hdiff : Integrable (fun x => fq q x - f x) (vol ι) := (hfq q).sub hf
  have hm : AEStronglyMeasurable (fun x => (fq q x - f x) * g x) (vol ι) :=
    hdiff.aestronglyMeasurable.mul hgm
  have e' : (fun x => C * (fq q x - f x)) = C • fun x => fq q x - f x := by
    funext x; simp
  calc ‖∫ x, (fq q x - f x) * g x ∂(vol ι)‖
      ≤ (eLpNorm (fun x => (fq q x - f x) * g x) 1 (vol ι)).toReal :=
        norm_integral_le_eLpNorm_one.trans_eq (congrArg ENNReal.toReal
          (PDEResLib.eLpNormWithoutMeasurability_eq hm))
    _ ≤ (eLpNorm (fun x => C * (fq q x - f x)) 1 (vol ι)).toReal := by
        refine ENNReal.toReal_mono ?_ (eLpNorm_mono hm fun x => ?_)
        · rw [e', eLpNorm_const_smul, Real.enorm_eq_ofReal hC]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (memLp_one_iff_integrable.2 hdiff).eLpNorm_ne_top
        · rw [norm_mul, norm_mul, Real.norm_of_nonneg hC, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hg x) (norm_nonneg _)
    _ = C * (eLpNorm (fun x => fq q x - f x) 1 (vol ι)).toReal := by
        rw [e', eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal hC,
          ENNReal.toReal_ofReal hC]

/-! ### Limits of `W^{1,p̃}` observables of classical solutions -/

section w1pLimit

variable {n : ℕ} {pt : ℝ≥0∞} [Fact (1 ≤ pt)] (sq : ℕ → ClassicalDefect (Fin (n + 1)))

/-- `‖(u_q(t) − L₁)ⱼ‖_{L¹} → 0` when `w_q(t) → L`. -/
theorem tendsto_eLpNorm_u_coord_of_tendsto_w {t : ℝ} {L : W1pSpace (Fin (n + 1)) pt}
    (hL : Tendsto (fun q => (sq q).w pt t) atTop (𝓝 L)) (j : Fin (n + 1)) :
    Tendsto (fun q => (eLpNorm (fun x => (sq q).u t x j - L.1 x j) 1
      (vol (Fin (n + 1)))).toReal) atTop (𝓝 0) := by
  set g := L.1 with hg
  have hd : Tendsto (fun q => dist ((sq q).u_smooth.toLp pt t) g) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hL.fst_nhds
  refine squeeze_zero (fun q => ENNReal.toReal_nonneg) (fun q => ?_) hd
  have hA : AEStronglyMeasurable (fun x => (sq q).u t x - g x) (vol (Fin (n + 1))) :=
    ((sq q).u_smooth.continuous_slice t).aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)
  calc (eLpNorm (fun x => (sq q).u t x j - g x j) 1 (vol (Fin (n + 1)))).toReal
      ≤ (eLpNorm (fun x => (sq q).u t x - g x) pt (vol (Fin (n + 1)))).toReal := by
        refine ENNReal.toReal_mono ?_ ?_
        · rw [(sq q).u_smooth.eLpNorm_sub_coe pt g t]; exact edist_ne_top _ _
        · exact (Torus.eLpNorm_apply_le_of_aestronglyMeasurable hA j 1).trans
            (eLpNorm_le_eLpNorm_of_le Fact.out hA)
    _ = dist ((sq q).u_smooth.toLp pt t) g := by
        rw [(sq q).u_smooth.eLpNorm_sub_coe pt g t, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- `‖(∂ᵢ u_q(t) − (L₂)ᵢ)ⱼ‖_{L¹} → 0` when `w_q(t) → L`. -/
theorem tendsto_eLpNorm_pd_u_coord_of_tendsto_w {t : ℝ} {L : W1pSpace (Fin (n + 1)) pt}
    (hL : Tendsto (fun q => (sq q).w pt t) atTop (𝓝 L)) (i j : Fin (n + 1)) :
    Tendsto (fun q => (eLpNorm (fun x => pd i ((sq q).u t) x j - (L.2 i) x j) 1
      (vol (Fin (n + 1)))).toReal) atTop (𝓝 0) := by
  set G := L.2 i with hG
  have hd : Tendsto (fun q => dist (((sq q).pd_u_smooth i).toLp pt t) G) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 (tendsto_pi_nhds.1 hL.snd_nhds i)
  refine squeeze_zero (fun q => ENNReal.toReal_nonneg) (fun q => ?_) hd
  have hc : Continuous (pd i ((sq q).u t)) :=
    continuous_pd ((sq q).u_smooth.contDiff_slice t) (by simp) i
  have hA : AEStronglyMeasurable (fun x => pd i ((sq q).u t) x - G x) (vol (Fin (n + 1))) :=
    hc.aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)
  calc (eLpNorm (fun x => pd i ((sq q).u t) x j - G x j) 1 (vol (Fin (n + 1)))).toReal
      ≤ (eLpNorm (fun x => pd i ((sq q).u t) x - G x) pt (vol (Fin (n + 1)))).toReal := by
        refine ENNReal.toReal_mono ?_ ?_
        · rw [((sq q).pd_u_smooth i).eLpNorm_sub_coe pt G t]; exact edist_ne_top _ _
        · exact (Torus.eLpNorm_apply_le_of_aestronglyMeasurable hA j 1).trans
            (eLpNorm_le_eLpNorm_of_le Fact.out hA)
    _ = dist (((sq q).pd_u_smooth i).toLp pt t) G := by
        rw [((sq q).pd_u_smooth i).eLpNorm_sub_coe pt G t, edist_dist,
          ENNReal.toReal_ofReal dist_nonneg]

/-- The weak gradient identity `∫ (L₁)ⱼ ∂ᵢψ = − ∫ (L₂)ᵢⱼ ψ` for the limit `L` of `w_q(t)`. -/
theorem integral_fst_mul_pd_of_tendsto_w {t : ℝ} {L : W1pSpace (Fin (n + 1)) pt}
    (hL : Tendsto (fun q => (sq q).w pt t) atTop (𝓝 L)) (i j : Fin (n + 1))
    {ψ : (Fin (n + 1) → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψp : IsPeriodic ψ) :
    ∫ x, L.1 x j * pd i ψ x ∂(vol (Fin (n + 1)))
      = - ∫ x, (L.2 i) x j * ψ x ∂(vol (Fin (n + 1))) := by
  set g := L.1 with hg
  set G := L.2 i with hG
  have hpdc : Continuous (pd i ψ) := continuous_pd hψ (by simp) i
  obtain ⟨C₁, hC₁⟩ := (hψp.pd i).exists_bound hpdc
  obtain ⟨C₂, hC₂⟩ := hψp.exists_bound hψ.continuous
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have hA : Tendsto (fun q => ∫ x, (sq q).u t x j * pd i ψ x ∂(vol (Fin (n + 1)))) atTop
      (𝓝 (∫ x, g x j * pd i ψ x ∂(vol (Fin (n + 1))))) := by
    refine tendsto_integral_mul_of_tendsto hC₁0 hC₁ hpdc.aestronglyMeasurable (fun q => ?_) ?_
      (tendsto_eLpNorm_u_coord_of_tendsto_w sq hL j)
    · exact integrable_vol_of_continuous
        (continuous_coord ((sq q).u_smooth.continuous_slice t) j)
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j).integrable_comp
        ((Lp.memLp g).integrable Fact.out)
  have hB : Tendsto (fun q => ∫ x, pd i ((sq q).u t) x j * ψ x ∂(vol (Fin (n + 1)))) atTop
      (𝓝 (∫ x, G x j * ψ x ∂(vol (Fin (n + 1))))) := by
    refine tendsto_integral_mul_of_tendsto hC₂0 hC₂ hψ.continuous.aestronglyMeasurable
      (fun q => ?_) ?_ (tendsto_eLpNorm_pd_u_coord_of_tendsto_w sq hL i j)
    · exact integrable_vol_of_continuous
        (continuous_coord (continuous_pd ((sq q).u_smooth.contDiff_slice t) (by simp) i) j)
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j).integrable_comp
        ((Lp.memLp G).integrable Fact.out)
  -- integration by parts for the smooth approximations
  have hq : ∀ q, ∫ x, (sq q).u t x j * pd i ψ x ∂(vol (Fin (n + 1)))
      = - ∫ x, pd i ((sq q).u t) x j * ψ x ∂(vol (Fin (n + 1))) := by
    intro q
    have hv : Differentiable ℝ ((sq q).u t) :=
      ((sq q).u_smooth.contDiff_slice t).differentiable (by simp)
    rw [Torus.integral_mul_pd
      ((contDiff_coord ((sq q).u_smooth.contDiff_slice t) j).of_le (by exact_mod_cast le_top))
      (hψ.of_le (by exact_mod_cast le_top)) (((sq q).u_smooth.periodic t).apply j) hψp i]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [Torus.pd_apply_coord hv i j x]
  have hB' : Tendsto (fun q => ∫ x, (sq q).u t x j * pd i ψ x ∂(vol (Fin (n + 1)))) atTop
      (𝓝 (- ∫ x, G x j * ψ x ∂(vol (Fin (n + 1))))) := by
    simp_rw [hq]; exact hB.neg
  exact tendsto_nhds_unique hA hB'

/-- If `w_q(t) → L` and `u_q(t) → v` in `L^{r'}`, then `v = L₁` a.e. (compared in `L^r`,
`1 ≤ r ≤ min(r', p̃)`). -/
theorem ae_eq_fst_of_tendsto_w {t : ℝ} {L : W1pSpace (Fin (n + 1)) pt}
    (hL : Tendsto (fun q => (sq q).w pt t) atTop (𝓝 L)) {v : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hv : AEStronglyMeasurable v (vol (Fin (n + 1)))) {r r' : ℝ≥0∞} (hr1 : 1 ≤ r) (hrpt : r ≤ pt)
    (hrr' : r ≤ r')
    (hconv : Tendsto (fun q => eLpNorm (fun x => (sq q).u t x - v x) r' (vol (Fin (n + 1))))
      atTop (𝓝 0)) :
    v =ᵐ[vol (Fin (n + 1))] ⇑L.1 := by
  set g := L.1 with hg
  have hr0 : r ≠ 0 := (one_pos.trans_le hr1).ne'
  have hmeas : AEStronglyMeasurable (fun x => v x - g x) (vol (Fin (n + 1))) :=
    hv.sub (Lp.aestronglyMeasurable _)
  have hbound : ∀ q, eLpNorm (fun x => v x - g x) r (vol (Fin (n + 1)))
      ≤ edist ((sq q).u_smooth.toLp pt t) g
        + eLpNorm (fun x => (sq q).u t x - v x) r' (vol (Fin (n + 1))) := by
    intro q
    have hA : AEStronglyMeasurable (fun x => (sq q).u t x - g x) (vol (Fin (n + 1))) :=
      ((sq q).u_smooth.continuous_slice t).aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)
    have hB : AEStronglyMeasurable (fun x => (sq q).u t x - v x) (vol (Fin (n + 1))) :=
      ((sq q).u_smooth.continuous_slice t).aestronglyMeasurable.sub hv
    have e : (fun x => v x - g x)
        = (fun x => (sq q).u t x - g x) - fun x => (sq q).u t x - v x := by
      funext x; simp only [Pi.sub_apply]; abel
    calc eLpNorm (fun x => v x - g x) r (vol (Fin (n + 1)))
        ≤ eLpNorm (fun x => (sq q).u t x - g x) r (vol (Fin (n + 1)))
          + eLpNorm (fun x => (sq q).u t x - v x) r (vol (Fin (n + 1))) := by
          rw [e]; exact eLpNorm_sub_le hr1
      _ ≤ eLpNorm (fun x => (sq q).u t x - g x) pt (vol (Fin (n + 1)))
          + eLpNorm (fun x => (sq q).u t x - v x) r' (vol (Fin (n + 1))) :=
          add_le_add (eLpNorm_le_eLpNorm_of_le hrpt hA) (eLpNorm_le_eLpNorm_of_le hrr' hB)
      _ = _ := by rw [(sq q).u_smooth.eLpNorm_sub_coe pt g t]
  have hT1 : Tendsto (fun q => edist ((sq q).u_smooth.toLp pt t) g) atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 hL.fst_nhds
  have hT := hT1.add hconv
  rw [add_zero] at hT
  have hzero : eLpNorm (fun x => v x - g x) r (vol (Fin (n + 1))) = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto' hT hbound)
  have h0 := (eLpNorm_eq_zero_iff hr0).1 hzero
  filter_upwards [h0] with x hx
  exact sub_eq_zero.1 hx

/-- **`u ∈ C(s; W^{1,p̃})` from converging `W^{1,p̃}` observables.** If `w_q(t) → L(t)` for
`t ∈ s`, `L` is continuous on `s`, and `u(t) = L(t)₁` a.e., then `u ∈ C(s; W^{1,p̃})` with weak
gradient `L(t)₂`. -/
theorem continuousW1p_of_tendsto_w {u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {L : ℝ → W1pSpace (Fin (n + 1)) pt} {s : Set ℝ} (hLc : ContinuousOn L s)
    (hL : ∀ t ∈ s, Tendsto (fun q => (sq q).w pt t) atTop (𝓝 (L t)))
    (hae : ∀ t ∈ s, u t =ᵐ[vol (Fin (n + 1))] ⇑(L t).1) :
    ContinuousW1p u pt s := by
  refine ⟨fun t x i => (L t).2 i x, fun t ht => ⟨(Lp.memLp _).ae_eq (hae t ht).symm,
    fun i => Lp.memLp _⟩, ?_, fun i => ?_, fun t ht i j ψ hψ hψp => ?_⟩
  · intro t₀ ht₀
    have hc : ContinuousOn (fun t => (L t).1) s := continuous_fst.comp_continuousOn hLc
    refine (tendsto_iff_edist_tendsto_0.1 (hc t₀ ht₀)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Lp.edist_def]
    rw [← PDEResLib.eLpNormWithoutMeasurability_eq
      ((Lp.aestronglyMeasurable (L t).1).sub (Lp.aestronglyMeasurable (L t₀).1))]
    refine PDEResLib.eLpNormWithoutMeasurability_congr_ae ?_
    filter_upwards [hae t ht, hae t₀ ht₀] with x h1 h2
    rw [Pi.sub_apply, h1, h2]
  · intro t₀ ht₀
    have hc : ContinuousOn (fun t => (L t).2 i) s :=
      (continuous_apply i).comp_continuousOn (continuous_snd.comp_continuousOn hLc)
    refine (tendsto_iff_edist_tendsto_0.1 (hc t₀ ht₀)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [Lp.edist_def]
    exact (PDEResLib.eLpNormWithoutMeasurability_eq
      ((Lp.aestronglyMeasurable ((L t).2 i)).sub
        (Lp.aestronglyMeasurable ((L t₀).2 i)))).symm
  · have hu : ∫ x, u t x j * pd i ψ x ∂(vol (Fin (n + 1)))
        = ∫ x, (L t).1 x j * pd i ψ x ∂(vol (Fin (n + 1))) := by
      refine integral_congr_ae ?_
      filter_upwards [hae t ht] with x hx
      rw [hx]
    rw [hu]
    exact integral_fst_mul_pd_of_tendsto_w sq (hL t ht) i j hψ hψp

end w1pLimit

namespace LpIterationData

variable {n : ℕ} {p p' pt : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ pt)]
  (D : LpIterationData n p p' pt)

/-- The `L^{p'}` limit `u(t)` and the first component of the `W^{1,p̃}` limit agree a.e. -/
theorem u_ae_eq_limw_fst (t : ℝ) : D.u t =ᵐ[vol (Fin (n + 1))] ⇑((D.limw t).1) := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [D.u_eq_of_mem ht]
    have hconv : Tendsto (fun q => eLpNorm (fun x => (D.sq q).u t x - (D.limu t) x) p'
        (vol (Fin (n + 1)))) atTop (𝓝 0) := by
      refine (tendsto_iff_edist_tendsto_0.1 (D.tendsto_limu ht)).congr fun q => ?_
      have h1 := D.eLpNorm_u_sq_sub_u ht q
      rw [D.u_eq_of_mem ht] at h1
      exact h1.symm
    exact ae_eq_fst_of_tendsto_w D.sq (D.tendsto_limw t) (Lp.aestronglyMeasurable _)
      (le_min Fact.out Fact.out) (min_le_right _ _) (min_le_left _ _) hconv
  · rw [D.u_eq_of_notMem ht, D.limw_eq_off ht, w_fst]
    exact (D.s₀.u_smooth.coeFn_toLp pt t).symm

/-- **`u ∈ C([0,1]; W^{1,p̃})`.** -/
theorem continuousW1p : ContinuousW1p D.u pt (Icc 0 1) :=
  continuousW1p_of_tendsto_w D.sq D.continuous_limw.continuousOn (fun t _ => D.tendsto_limw t)
    fun t _ => D.u_ae_eq_limw_fst t

end LpIterationData

end ConvexIntegration
