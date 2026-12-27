import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.OscillationEstimate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# Hölder continuity of `W^{1,p}(E; F)` functions for `p > n`

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `F` a real Banach space and `n < p < ∞`, `1 ≤ p`. Morrey's inequality: every
`f ∈ W^{1,p}(E; F)` has a continuous representative `g` with

* `μ(B(x, r))^{1/p} ‖g x‖ ≤ ‖f‖_{Lᵖ(B(x, r))} + r (1 - n/p)⁻¹ ‖Df‖_{Lᵖ(B(x, r))}` for every ball,
  hence `‖g‖_∞ ≤ μ(B(0, 1))^{-1/p} (‖f‖_{Lᵖ} + (1 - n/p)⁻¹ ‖Df‖_{Lᵖ})`;
* `‖g x - g y‖ ≤ 3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖x - y‖^{1 - n/p} ‖Df‖_{Lᵖ(B)}`, where `B` is the
  ball of radius `‖x - y‖` around the midpoint of `x` and `y`; hence `g` is Hölder continuous
  with exponent `1 - n/p` and `eHolderNorm (1 - n/p) g ≤ 3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖Df‖_{Lᵖ}`.

Here `Df = weakFDeriv μ ⊤ f` is measured pointwise in the operator norm. The same holds on
`W₀^{1,p}(Ω; F)` for every open `Ω`, with norms over `Ω`, through the extension by zero.

## Main results

* `PDEResLib.MemWkp.exists_contDiff_tendsto`: approximation of `f ∈ W^{1,p}(E; F)` by `C¹_c`
  functions in the form `ψₖ → f`, `Dψₖ → Df` in `Lᵖ`.
* `PDEResLib.MemWkp.exists_continuous_ae_eq_estimates`: the continuous representative with the
  local sup and Hölder estimates (Morrey's inequality).
* `PDEResLib.MemWkp.exists_holderWith_ae_eq`: a representative which is `HolderWith` with exponent
  `1 - n/p` and bounded by `μ(B(0, 1))^{-1/p} (‖f‖_{Lᵖ} + (1 - n/p)⁻¹ ‖Df‖_{Lᵖ})`;
  `PDEResLib.MemWkp.exists_memHolder_ae_eq` and the bound on Mathlib's `eHolderNorm`,
  `PDEResLib.MemWkp.exists_eHolderNorm_le`.
* `PDEResLib.MemWkp.eLpNorm_top_le`: `W^{1,p}(E; F) ⊆ L^∞(E; F)` with the explicit bound.
* `PDEResLib.MemWkp.tendsto_sub_div_rpow`, `PDEResLib.MemWkp.tendsto_secondDiff_div_rpow`: at
  every point, `‖g (x + h) - g x‖` and `‖g (x + h) + g (x - h) - 2 g x‖` are `o(‖h‖^{1 - n/p})`,
  since `‖Df‖_{Lᵖ(B(x, r))} → 0` as `r → 0` (`PDEResLib.tendsto_eLpNorm_restrict_ball`).
* `PDEResLib.MemWkpZero.exists_holderWith_ae_eq`, `PDEResLib.MemWkpZero.eLpNorm_top_le`: the same
  for `W₀^{1,p}(Ω; F)`, any open `Ω`.

## Implementation notes

* The estimates for `C¹` functions are in `Sobolev/Embeddings/Holder/OscillationEstimate.lean`. The
  sup bound applied to `ψₖ - ψₘ` shows that the approximating `C¹_c` functions converge uniformly;
  the uniform limit is continuous and agrees a.e. with the `Lᵖ` limit `f`, and the estimates pass
  to the limit since the `Lᵖ` norms over balls converge.
* Triangle inequalities for `Lᵖ` norms of operator-valued functions are taken through real-valued
  pointwise norms (`PDEResLib.eLpNorm_le_add_of_norm_le`).
* The Hölder exponent is `(1 - n/p).toNNReal` with `n / p.toReal`, as Mathlib's Hölder exponents
  are in `ℝ≥0`.
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-- A pointwise triangle bound `‖u x‖ ≤ ‖v x‖ + ‖w x‖` gives `‖u‖_p ≤ ‖v‖_p + ‖w‖_p`
(`1 ≤ p`), for functions with values in possibly different normed groups. -/
theorem eLpNorm_le_add_of_norm_le {α G H₁ H₂ : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup G] [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] {u : α → G}
    {v : α → H₁} {w : α → H₂} (hv : AEStronglyMeasurable v ν) (hw : AEStronglyMeasurable w ν)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (h : ∀ x, ‖u x‖ ≤ ‖v x‖ + ‖w x‖) :
    eLpNormWithoutMeasurability u p ν ≤ eLpNorm v p ν + eLpNorm w p ν := by
  have hb : AEStronglyMeasurable (fun x => ‖v x‖ + ‖w x‖) ν := hv.norm.add hw.norm
  calc eLpNormWithoutMeasurability u p ν ≤ eLpNorm (fun x => ‖v x‖ + ‖w x‖) p ν := by
        rw [← eLpNormWithoutMeasurability_eq hb]
        refine eLpNormWithoutMeasurability_mono_eNorm_ae (Eventually.of_forall fun x => ?_)
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (h x)
    _ ≤ eLpNorm (fun x => ‖v x‖) p ν + eLpNorm (fun x => ‖w x‖) p ν := eLpNorm_add_le hp1
    _ = _ := by rw [eLpNorm_norm _ hv, eLpNorm_norm _ hw]

private theorem eLpNorm_le_add_of_norm_le_of_aestronglyMeasurable {α G H₁ H₂ : Type*}
    [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup G]
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] {u : α → G} {v : α → H₁} {w : α → H₂}
    (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν) (hw : AEStronglyMeasurable w ν)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (h : ∀ x, ‖u x‖ ≤ ‖v x‖ + ‖w x‖) :
    eLpNorm u p ν ≤ eLpNorm v p ν + eLpNorm w p ν := by
  rw [← eLpNormWithoutMeasurability_eq hu]
  exact eLpNorm_le_add_of_norm_le hv hw hp h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} {f : E → F}

/-! ### Approximation by `C¹_c` functions -/

/-- **Approximation in `W^{1,p}(E; F)`** (`1 ≤ p < ∞`): there are `ψₖ ∈ C¹_c(E; F)` with
`ψₖ → f` and `Dψₖ → Df` in `Lᵖ`, `Df = weakFDeriv μ ⊤ f`. -/
theorem MemWkp.exists_contDiff_tendsto (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) :
    ∃ ψ : ℕ → E → F, (∀ k, ContDiff ℝ 1 (ψ k)) ∧ (∀ k, HasCompactSupport (ψ k)) ∧
      Tendsto (fun k => eLpNorm (fun x => ψ k x - f x) p μ) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => fderiv ℝ (ψ k) x - weakFDeriv μ ⊤ f x) p μ) atTop
        (𝓝 0) := by
  obtain ⟨φ, hφ⟩ := hf.exists_testFunction_tendsto hp1 hpt
  have hfD (j : ℕ) (hj : j ≤ 1) : AEStronglyMeasurable (weakIteratedFDeriv μ ⊤ j f) μ := by
    simpa only [restrict_top_eq] using (hf.memLp_weakIteratedFDeriv hj).aestronglyMeasurable
  have hfm : AEStronglyMeasurable f μ := by
    simpa only [restrict_top_eq] using hf.memLp.aestronglyMeasurable
  have hDfm : AEStronglyMeasurable (weakFDeriv μ ⊤ f) μ := by
    simpa only [restrict_top_eq] using (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  refine ⟨fun k => φ k, fun k => (φ k).contDiff.of_le (by exact_mod_cast le_top),
    fun k => (φ k).hasCompactSupport, (hφ 0 (Nat.zero_le _)).congr fun k => ?_,
    (hφ 1 le_rfl).congr fun k => ?_⟩
  · refine eLpNorm_congr_norm_ae
      ((continuous_iteratedFDeriv_testFunction (φ k) 0).aestronglyMeasurable.sub (hfD 0 (by decide)))
      ((φ k).contDiff.continuous.aestronglyMeasurable.sub hfm) (Eventually.of_forall fun x => ?_)
    have : iteratedFDeriv ℝ 0 (φ k) x - weakIteratedFDeriv μ ⊤ 0 f x =
        (continuousMultilinearCurryFin0 ℝ E F).symm (φ k x - f x) := by
      rw [weakIteratedFDeriv_zero_apply, map_sub]
      congr 1
    rw [this, LinearIsometryEquiv.norm_map]
  · refine eLpNorm_congr_norm_ae
      ((continuous_iteratedFDeriv_testFunction (φ k) 1).aestronglyMeasurable.sub (hfD 1 le_rfl))
      (((φ k).contDiff.continuous_fderiv (by simp)).aestronglyMeasurable.sub hDfm)
      (Eventually.of_forall fun x => ?_)
    have : iteratedFDeriv ℝ 1 (φ k) x - weakIteratedFDeriv μ ⊤ 1 f x =
        (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ (φ k) x - weakFDeriv μ ⊤ f x) := by
      rw [weakIteratedFDeriv_one_eq, map_sub]
      congr 1
      ext m; simp [iteratedFDeriv_one_apply]
    rw [this, LinearIsometryEquiv.norm_map]

/-! ### Morrey's inequality on `W^{1,p}(E; F)` -/

/-- **Morrey's inequality on `W^{1,p}(E; F)`**, `n < p < ∞`, `1 ≤ p`: `f` has a continuous
representative `g` with the local sup bound
`μ(B(x, r))^{1/p} ‖g x‖ ≤ ‖f‖_{Lᵖ(B(x, r))} + r (1 - n/p)⁻¹ ‖Df‖_{Lᵖ(B(x, r))}` and the local
Hölder bound `‖g x - g y‖ ≤ 3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖x - y‖^{1 - n/p} ‖Df‖_{Lᵖ(B)}`,
`B = B(midpoint x y, ‖x - y‖)`. -/
theorem MemWkp.exists_continuous_ae_eq_estimates (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p)
    (hpt : p ≠ ⊤) (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ g : E → F, Continuous g ∧ g =ᵐ[μ] f ∧
      (∀ x : E, ∀ r : ℝ, 0 < r → μ (ball x r) ^ (1 / p.toReal) * ‖g x‖ₑ ≤
        eLpNorm f p (μ.restrict (ball x r)) + ENNReal.ofReal r *
          ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
            eLpNorm (weakFDeriv μ ⊤ f) p (μ.restrict (ball x r))) ∧
      ∀ x y : E, ‖g x - g y‖ₑ ≤ 3 * μ (ball 0 1) ^ (-(1 / p.toReal)) *
        ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
          ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E / p.toReal)) *
            eLpNorm (weakFDeriv μ ⊤ f) p (μ.restrict (ball (midpoint ℝ x y) ‖x - y‖)) := by
  obtain ⟨ψ, hψc, hψs, hψf, hψD⟩ := hf.exists_contDiff_tendsto hp1 hpt
  set c := ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹
  set Df := weakFDeriv μ ⊤ f
  have hfm : AEStronglyMeasurable f μ := by
    simpa only [restrict_top_eq] using (memWkp_one_iff.1 (hf.of_le (le_refl 1))).1.aestronglyMeasurable
  have hDfm : AEStronglyMeasurable Df μ := by
    simpa only [restrict_top_eq] using (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have hψm : ∀ k, AEStronglyMeasurable (ψ k) μ := fun k => (hψc k).continuous.aestronglyMeasurable
  have hDψm : ∀ k, AEStronglyMeasurable (fun x => fderiv ℝ (ψ k) x) μ := fun k =>
    ((hψc k).continuous_fderiv one_ne_zero).aestronglyMeasurable
  set A := μ (ball (0 : E) 1) ^ (1 / p.toReal)
  have hB1 : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
  have hA0 : A ≠ 0 := (ENNReal.rpow_pos hB1 measure_ball_lt_top.ne).ne'
  have hAt : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg' hB1 measure_ball_lt_top.ne
  -- the error sequence
  set e : ℕ → ℝ≥0∞ := fun k => eLpNorm (fun x => ψ k x - f x) p μ +
    c * eLpNorm (fun x => fderiv ℝ (ψ k) x - Df x) p μ
  have he : Tendsto e atTop (𝓝 0) := by
    simpa using hψf.add (ENNReal.Tendsto.const_mul hψD (Or.inr ENNReal.ofReal_ne_top))
  -- the sup bound for differences
  have hdiff : ∀ k m x, A * ‖ψ k x - ψ m x‖ₑ ≤ e k + e m := by
    intro k m x
    have hc : ContDiff ℝ 1 (ψ k - ψ m) := (hψc k).sub (hψc m)
    have h := enorm_le_of_ball (μ := μ) isOpen_univ hc.contDiffOn one_pos (subset_univ _)
      hp1 hnp (x := x)
    rw [Measure.addHaar_ball_center, ENNReal.ofReal_one, one_mul] at h
    have hfd : fderiv ℝ (ψ k - ψ m) = fun y => fderiv ℝ (ψ k) y - fderiv ℝ (ψ m) y := by
      funext y
      exact fderiv_sub ((hψc k).differentiable one_ne_zero y) ((hψc m).differentiable one_ne_zero y)
    rw [hfd] at h
    refine h.trans ?_
    have h1 : eLpNorm (ψ k - ψ m) p (μ.restrict (ball x 1)) ≤
        eLpNorm (fun x => ψ k x - f x) p μ + eLpNorm (fun x => ψ m x - f x) p μ := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (eLpNorm_le_add_of_norm_le_of_aestronglyMeasurable ((hψm k).sub (hψm m))
          ((hψm k).sub hfm) ((hψm m).sub hfm) hp1 fun y => ?_)
      calc ‖(ψ k - ψ m) y‖ = ‖(ψ k y - f y) - (ψ m y - f y)‖ := by simp
        _ ≤ _ := norm_sub_le _ _
    have h2 : eLpNorm (fun y => fderiv ℝ (ψ k) y - fderiv ℝ (ψ m) y) p
          (μ.restrict (ball x 1)) ≤
        eLpNorm (fun x => fderiv ℝ (ψ k) x - Df x) p μ +
          eLpNorm (fun x => fderiv ℝ (ψ m) x - Df x) p μ := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (eLpNorm_le_add_of_norm_le_of_aestronglyMeasurable ((hDψm k).sub (hDψm m))
          ((hDψm k).sub hDfm) ((hDψm m).sub hDfm) hp1 fun y => ?_)
      calc ‖fderiv ℝ (ψ k) y - fderiv ℝ (ψ m) y‖ =
            ‖(fderiv ℝ (ψ k) y - Df y) - (fderiv ℝ (ψ m) y - Df y)‖ := by
            congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    calc _ ≤ (eLpNorm (fun x => ψ k x - f x) p μ + eLpNorm (fun x => ψ m x - f x) p μ) +
          c * (eLpNorm (fun x => fderiv ℝ (ψ k) x - Df x) p μ +
            eLpNorm (fun x => fderiv ℝ (ψ m) x - Df x) p μ) := by gcongr
      _ = e k + e m := by simp only [e]; ring
  -- uniform Cauchy property
  have hcauchy : UniformCauchySeqOn ψ atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hε' : 0 < A * ENNReal.ofReal (ε / 2) :=
      ENNReal.mul_pos hA0 (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hε'))
    refine ⟨N, fun k hk m hm x _ => ?_⟩
    have hlt : A * ‖ψ k x - ψ m x‖ₑ < A * ENNReal.ofReal ε := by
      calc A * ‖ψ k x - ψ m x‖ₑ ≤ e k + e m := hdiff k m x
        _ < A * ENNReal.ofReal (ε / 2) + A * ENNReal.ofReal (ε / 2) :=
            ENNReal.add_lt_add (hN k hk) (hN m hm)
        _ = A * ENNReal.ofReal ε := by
            rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have := (ENNReal.mul_lt_mul_iff_right hA0 hAt).1 hlt
    rw [dist_eq_norm]
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at this
  -- the uniform limit
  have hlim : ∀ x, ∃ l, Tendsto (fun k => ψ k x) atTop (𝓝 l) := fun x =>
    cauchySeq_tendsto_of_complete (hcauchy.cauchySeq (mem_univ x))
  choose g hg using hlim
  have hunif : TendstoUniformly ψ g atTop :=
    tendstoUniformlyOn_univ.1 (hcauchy.tendstoUniformlyOn_of_tendsto fun x _ => hg x)
  have hgc : Continuous g :=
    hunif.continuous (Frequently.of_forall fun k => (hψc k).continuous)
  -- `g = f` a.e.
  have hgf : g =ᵐ[μ] f := by
    have hmeas := tendstoInMeasure_of_tendsto_eLpNorm (by positivity) (by simpa only [Pi.sub_def] using hψf)
    obtain ⟨ns, hns_mono, hns⟩ := hmeas.exists_seq_tendsto_ae
    filter_upwards [hns] with x hx
    exact tendsto_nhds_unique ((hg x).comp hns_mono.tendsto_atTop) hx
  -- convergence of the local norms of the derivatives
  have hDloc : ∀ S : Set E, ∀ k, eLpNorm (fun y => fderiv ℝ (ψ k) y) p (μ.restrict S) ≤
      eLpNorm Df p (μ.restrict S) + eLpNorm (fun x => fderiv ℝ (ψ k) x - Df x) p μ := by
    intro S k
    refine (eLpNorm_le_add_of_norm_le_of_aestronglyMeasurable (hDψm k).restrict hDfm.restrict ((hDψm k).sub hDfm).restrict hp1
      fun y => ?_).trans (add_le_add le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self))
    calc ‖fderiv ℝ (ψ k) y‖ = ‖Df y + (fderiv ℝ (ψ k) y - Df y)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  refine ⟨g, hgc, hgf, fun x r hr => ?_, fun x y => ?_⟩
  · -- the local sup bound
    have hk : ∀ k, μ (ball x r) ^ (1 / p.toReal) * ‖ψ k x‖ₑ ≤
        (eLpNorm f p (μ.restrict (ball x r)) + eLpNorm (fun x => ψ k x - f x) p μ) +
          ENNReal.ofReal r * c * (eLpNorm Df p (μ.restrict (ball x r)) +
            eLpNorm (fun x => fderiv ℝ (ψ k) x - Df x) p μ) := by
      intro k
      refine (enorm_le_of_ball (μ := μ) isOpen_univ (hψc k).contDiffOn hr (subset_univ _)
        hp1 hnp).trans (add_le_add ?_ (mul_le_mul_right (hDloc _ k) _))
      refine (eLpNorm_le_add_of_norm_le_of_aestronglyMeasurable (hψm k).restrict hfm.restrict ((hψm k).sub hfm).restrict hp1
        fun y => ?_).trans (add_le_add le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self))
      calc ‖ψ k y‖ = ‖f y + (ψ k y - f y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    refine le_of_tendsto_of_tendsto' (b := (atTop : Filter ℕ)) ?_ ?_ hk
    · exact ENNReal.Tendsto.const_mul ((continuous_enorm.tendsto _).comp (hg x))
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne))
    · have := (tendsto_const_nhds (x := eLpNorm f p (μ.restrict (ball x r)))).add hψf
      have h2 := ENNReal.Tendsto.const_mul
        ((tendsto_const_nhds (x := eLpNorm Df p (μ.restrict (ball x r)))).add hψD)
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) :
          _ ∨ ENNReal.ofReal r * c ≠ ⊤)
      simpa using this.add h2
  · -- the Hölder bound
    rcases subsingleton_or_nontrivial E with hE | hE
    · simp [Subsingleton.elim x y]
    set B := ball (midpoint ℝ x y) ‖x - y‖
    set K := 3 * μ (ball (0 : E) 1) ^ (-(1 / p.toReal)) * c *
      ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E / p.toReal))
    have hKt : K ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ?_)
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
      exact ENNReal.rpow_ne_top_of_ne_zero hB1.ne' measure_ball_lt_top.ne
    have hk : ∀ k, ‖ψ k x - ψ k y‖ₑ ≤ K * (eLpNorm Df p (μ.restrict B) +
        eLpNorm (fun x => fderiv ℝ (ψ k) x - Df x) p μ) := fun k =>
      (enorm_sub_le_of_ball (μ := μ) isOpen_univ (hψc k).contDiffOn (subset_univ _) hp1
        hnp).trans (mul_le_mul_right (hDloc B k) _)
    refine le_of_tendsto_of_tendsto' ((continuous_enorm.tendsto _).comp ((hg x).sub (hg y))) ?_ hk
    simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hψD) (Or.inr hKt)

omit [BorelSpace E] in
/-- Dividing by `μ(B(0, 1))^{1/p}`: `A X ≤ Y` gives `X ≤ μ(B(0, 1))^{-1/p} Y`. -/
theorem le_rpow_neg_mul_of_mul_le {X Y : ℝ≥0∞} {P : ℝ}
    (h : μ (ball (0 : E) 1) ^ (1 / P) * X ≤ Y) : X ≤ μ (ball (0 : E) 1) ^ (-(1 / P)) * Y := by
  have hB1 : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
  have hA0 : μ (ball (0 : E) 1) ^ (1 / P) ≠ 0 := (ENNReal.rpow_pos hB1 measure_ball_lt_top.ne).ne'
  have hAt : μ (ball (0 : E) 1) ^ (1 / P) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero hB1.ne' measure_ball_lt_top.ne
  rw [ENNReal.rpow_neg]
  calc X = (μ (ball (0 : E) 1) ^ (1 / P))⁻¹ * (μ (ball (0 : E) 1) ^ (1 / P) * X) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 hAt, one_mul]
    _ ≤ _ := by gcongr

/-- **Morrey's inequality, global form**: for `f ∈ W^{1,p}(E; F)`, `n < p < ∞`, `1 ≤ p`, there is
a representative `g` which is Hölder continuous with exponent `1 - n/p`,
`HolderWith (3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖Df‖_{Lᵖ}) (1 - n/p) g`, and bounded:
`‖g x‖ ≤ μ(B(0, 1))^{-1/p} (‖f‖_{Lᵖ} + (1 - n/p)⁻¹ ‖Df‖_{Lᵖ})`. -/
theorem MemWkp.exists_holderWith_ae_eq (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ g : E → F, g =ᵐ[μ] f ∧
      HolderWith (3 * μ (ball 0 1) ^ (-(1 / p.toReal)) *
        ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
          eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p μ).toNNReal
        (1 - finrank ℝ E / p.toReal).toNNReal g ∧
      ∀ x, ‖g x‖ₑ ≤ μ (ball 0 1) ^ (-(1 / p.toReal)) * (eLpNorm f p μ +
        ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ * eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p μ)
    := by
  obtain ⟨-, ha⟩ := exponent_bounds_of_lt hp1 hnp
  obtain ⟨g, -, hgf, hsup, hhol⟩ := hf.exists_continuous_ae_eq_estimates hp1 hpt hnp
  have hB1 : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
  have hD : MemLp (weakIteratedFDeriv μ ⊤ 1 f) p μ := by
    simpa only [restrict_top_eq] using hf.memLp_weakIteratedFDeriv le_rfl
  have hw : AEStronglyMeasurable (weakFDeriv μ ⊤ f) μ := by
    simpa only [restrict_top_eq] using (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have hnorm (ν : Measure E) (hν : ν ≤ μ) :
      eLpNorm (weakFDeriv μ ⊤ f) p ν = eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p ν :=
    eLpNorm_congr_norm_ae (hw.mono_measure hν) (hD.aestronglyMeasurable.mono_measure hν)
      (Eventually.of_forall fun x => norm_weakFDeriv f x)
  have hDf := hD.eLpNorm_ne_top
  refine ⟨g, hgf, fun x y => ?_, fun x => le_rpow_neg_mul_of_mul_le ?_⟩
  · rw [edist_eq_enorm_sub, ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_ne_zero hB1.ne'
        measure_ball_lt_top.ne)) ENNReal.ofReal_ne_top) hDf), Real.coe_toNNReal _ (by linarith),
      edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by linarith), dist_eq_norm]
    refine (hhol x y).trans ?_
    rw [← hnorm μ le_rfl]
    calc _ ≤ 3 * μ (ball 0 1) ^ (-(1 / p.toReal)) * ENNReal.ofReal (1 - ↑(finrank ℝ E) /
          p.toReal)⁻¹ * ENNReal.ofReal (‖x - y‖ ^ (1 - ↑(finrank ℝ E) / p.toReal)) *
            eLpNorm (weakFDeriv μ ⊤ f) p μ := by
          gcongr
          exact Measure.restrict_le_self
      _ = _ := by ring
  · have h := hsup x 1 one_pos
    rw [Measure.addHaar_ball_center, ENNReal.ofReal_one, one_mul] at h
    refine h.trans (add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self) ?_)
    rw [← hnorm μ le_rfl]
    gcongr
    exact Measure.restrict_le_self

/-- `W^{1,p}(E; F) ⊆ C^{0, 1 - n/p}(E; F)`: for `n < p < ∞`, `1 ≤ p`, every `f ∈ W^{1,p}(E; F)`
has a continuous representative with
`eHolderNorm (1 - n/p) g ≤ 3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖Df‖_{Lᵖ}` (in particular
`MemHolder (1 - n/p) g`). -/
theorem MemWkp.exists_eHolderNorm_le (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ g : E → F, Continuous g ∧ g =ᵐ[μ] f ∧ MemHolder (1 - finrank ℝ E / p.toReal).toNNReal g ∧
      eHolderNorm (1 - finrank ℝ E / p.toReal).toNNReal g ≤ 3 * μ (ball 0 1) ^ (-(1 / p.toReal)) *
        ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ * eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p μ
    := by
  obtain ⟨-, ha⟩ := exponent_bounds_of_lt hp1 hnp
  obtain ⟨g, hgf, hg, -⟩ := hf.exists_holderWith_ae_eq hp1 hpt hnp
  refine ⟨g, hg.continuous (Real.toNNReal_pos.2 (by linarith)), hgf, hg.memHolder,
    hg.eHolderNorm_le.trans ENNReal.coe_toNNReal_le_self⟩

/-- **`W^{1,p}(E; F) ⊆ L^∞(E; F)`** for `n < p < ∞`, `1 ≤ p`:
`‖f‖_{L^∞} ≤ μ(B(0, 1))^{-1/p} (‖f‖_{Lᵖ} + (1 - n/p)⁻¹ ‖Df‖_{Lᵖ})`. -/
theorem MemWkp.eLpNorm_top_le (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    eLpNorm f ⊤ μ ≤ μ (ball 0 1) ^ (-(1 / p.toReal)) * (eLpNorm f p μ +
      ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
        eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p μ) := by
  obtain ⟨g, hgf, -, hsup⟩ := hf.exists_holderWith_ae_eq hp1 hpt hnp
  rw [← eLpNorm_congr_ae hgf, eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall hsup)

/-! ### `W₀^{1,p}(Ω; F)` -/

section Zero

variable {Ω : Opens E}

/-- The extension by zero of `f ∈ W₀^{1,p}(Ω; F)` lies in `W^{1,p}(E; F)`, with the same `Lᵖ`
norms of the function and of its weak differential. -/
theorem MemWkpZero.memWkp_indicator_eLpNorm (hf : MemWkpZero μ Ω p 1 f) (hp1 : 1 ≤ p) :
    MemWkp μ ⊤ p 1 ((Ω : Set E).indicator f) ∧
      eLpNorm ((Ω : Set E).indicator f) p μ = eLpNorm f p (μ.restrict Ω) ∧
      eLpNorm (weakIteratedFDeriv μ ⊤ 1 ((Ω : Set E).indicator f)) p μ =
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  haveI : Fact (1 ≤ p) := ⟨hp1⟩
  have hΩ : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  refine ⟨hf.memWkp_indicator le_top, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet, ?_⟩
  have hae := hf.weakIteratedFDeriv_indicator_ae_eq (Ω' := ⊤) le_top le_rfl
  rw [restrict_top_eq] at hae
  set D := weakIteratedFDeriv μ Ω 1 f
  have hDm : AEStronglyMeasurable D (μ.restrict Ω) :=
    (hf.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
  have hI := ((hf.memWkp_indicator le_top).memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
  rw [restrict_top_eq] at hI
  calc eLpNorm (weakIteratedFDeriv μ ⊤ 1 ((Ω : Set E).indicator f)) p μ
      = eLpNorm ((Ω : Set E).indicator fun x => ‖D x‖) p μ :=
        eLpNorm_congr_norm_ae hI
          ((aestronglyMeasurable_indicator_iff hΩ).2 hDm.norm) (hae.mono fun x hx => by
          rw [hx, norm_indicator_eq_indicator_norm, Real.norm_of_nonneg
            (indicator_nonneg (fun _ _ => norm_nonneg _) _)])
    _ = eLpNorm (fun x => ‖D x‖) p (μ.restrict Ω) := eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet
    _ = eLpNorm D p (μ.restrict Ω) := eLpNorm_norm _ hDm

/-- **Morrey's inequality on `W₀^{1,p}(Ω; F)`**, any open `Ω`, `n < p < ∞`, `1 ≤ p`: the extension
by zero of `f` has a representative `g` on `E` which is Hölder continuous with exponent `1 - n/p`
and constant `3 μ(B(0, 1))^{-1/p} (1 - n/p)⁻¹ ‖Df‖_{Lᵖ(Ω)}`, and bounded by
`μ(B(0, 1))^{-1/p} (‖f‖_{Lᵖ(Ω)} + (1 - n/p)⁻¹ ‖Df‖_{Lᵖ(Ω)})`. -/
theorem MemWkpZero.exists_holderWith_ae_eq (hf : MemWkpZero μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hpt : p ≠ ⊤) (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ g : E → F, g =ᵐ[μ] (Ω : Set E).indicator f ∧
      HolderWith (3 * μ (ball 0 1) ^ (-(1 / p.toReal)) *
        ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
          eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)).toNNReal
        (1 - finrank ℝ E / p.toReal).toNNReal g ∧
      ∀ x, ‖g x‖ₑ ≤ μ (ball 0 1) ^ (-(1 / p.toReal)) * (eLpNorm f p (μ.restrict Ω) +
        ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
          eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)) := by
  obtain ⟨hW, h0, h1⟩ := hf.memWkp_indicator_eLpNorm hp1
  rw [← h0, ← h1]
  exact hW.exists_holderWith_ae_eq hp1 hpt hnp

/-- **`W₀^{1,p}(Ω; F) ⊆ L^∞(Ω; F)`**, any open `Ω`, `n < p < ∞`, `1 ≤ p`:
`‖f‖_{L^∞(Ω)} ≤ μ(B(0, 1))^{-1/p} (‖f‖_{Lᵖ(Ω)} + (1 - n/p)⁻¹ ‖Df‖_{Lᵖ(Ω)})`. -/
theorem MemWkpZero.eLpNorm_top_le (hf : MemWkpZero μ Ω p 1 f) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) :
    eLpNorm f ⊤ (μ.restrict Ω) ≤ μ (ball 0 1) ^ (-(1 / p.toReal)) *
      (eLpNorm f p (μ.restrict Ω) + ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹ *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)) := by
  obtain ⟨hW, h0, h1⟩ := hf.memWkp_indicator_eLpNorm hp1
  rw [← h0, ← h1, ← eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet]
  exact hW.eLpNorm_top_le hp1 hpt hnp

end Zero

/-! ### The local Hölder modulus is `o(‖h‖^{1 - n/p})` -/

/-- `Lᵖ` norms over shrinking balls tend to `0`: for `‖u‖_{Lᵖ} < ∞`, `0 < p < ∞`,
`‖u‖_{Lᵖ(B(x, r))} → 0` as `r → 0⁺`. -/
theorem tendsto_eLpNorm_restrict_ball [Nontrivial E] {G : Type*} [NormedAddCommGroup G]
    {u : E → G} (hu : eLpNorm u p μ ≠ ⊤) (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (x : E) :
    Tendsto (fun r : ℝ => eLpNorm u p (μ.restrict (ball x r))) (𝓝[>] 0) (𝓝 0) := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hum := aestronglyMeasurable_of_eLpNorm_ne_top hu
  have hlin : ∫⁻ y, ‖u y‖ₑ ^ p.toReal ∂μ ≠ ⊤ :=
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hpt hu.lt_top).ne
  have hmeas : Tendsto (μ ∘ fun r => ball x r) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball (0 : E) 1))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (0 ^ finrank ℝ E) * μ (ball (0 : E) 1))) :=
      ENNReal.Tendsto.mul_const (((ENNReal.continuous_ofReal.comp (continuous_pow _)).tendsto
        0).mono_left nhdsWithin_le_nhds) (Or.inr measure_ball_lt_top.ne)
    rw [zero_pow finrank_pos.ne', ENNReal.ofReal_zero, zero_mul] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp [Measure.addHaar_ball μ x hr.le]
  have h2 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp
    (tendsto_setLIntegral_zero hlin hmeas)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  refine h2.congr fun r => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (hum.mono_measure Measure.restrict_le_self)]
  rfl

/-- **The Hölder modulus is `o(‖h‖^α)`**, `α = 1 - n/p`: for `f ∈ W^{1,p}(E; F)`, `n < p < ∞`,
`1 ≤ p`, and every continuous representative `g` of `f`,
`‖g (x + h) - g x‖ / ‖h‖^α → 0` as `h → 0`, `h ≠ 0`, at every point `x`. -/
theorem MemWkp.tendsto_sub_div_rpow (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) {g : E → F} (hgc : Continuous g) (hgf : g =ᵐ[μ] f)
    (x : E) :
    Tendsto (fun h : E => ‖g (x + h) - g x‖ / ‖h‖ ^ (1 - finrank ℝ E / p.toReal)) (𝓝[≠] 0)
      (𝓝 0) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : ({0}ᶜ : Set E) = ∅ := by
      ext y; simp [Subsingleton.elim y 0]
    rw [this, nhdsWithin_empty]
    exact tendsto_bot
  obtain ⟨hq, ha⟩ := exponent_bounds_of_lt hp1 hnp
  obtain ⟨g', hg'c, hg'f, -, hhol⟩ := hf.exists_continuous_ae_eq_estimates hp1 hpt hnp
  have hgg : g = g' := (Continuous.ae_eq_iff_eq μ hgc hg'c).1 (hgf.trans hg'f.symm)
  subst hgg
  set α := 1 - finrank ℝ E / p.toReal
  set K := 3 * μ (ball (0 : E) 1) ^ (-(1 / p.toReal)) *
    ENNReal.ofReal (1 - finrank ℝ E / p.toReal)⁻¹
  set L : ℝ → ℝ≥0∞ := fun r => eLpNorm (weakFDeriv μ ⊤ f) p (μ.restrict (ball x r))
  have hB1 : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
    (ENNReal.rpow_ne_top_of_ne_zero hB1.ne' measure_ball_lt_top.ne)) ENNReal.ofReal_ne_top
  have hDf : eLpNorm (weakFDeriv μ ⊤ f) p μ ≠ ⊤ := by
    simpa only [restrict_top_eq] using (hf.memLp_weakFDeriv le_rfl).eLpNorm_ne_top
  have hLt : ∀ r, L r ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top hDf (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hL := tendsto_eLpNorm_restrict_ball hDf (by positivity) hpt x
  have hnorm : Tendsto (fun h : E => 2 * ‖h‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun h : E => 2 * ‖h‖) (𝓝 0) (𝓝 (2 * ‖(0 : E)‖)) :=
        (continuous_const.mul continuous_norm).tendsto 0
      rw [norm_zero, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      exact mul_pos two_pos (norm_pos_iff.2 hh)
  have hlim : Tendsto (fun h : E => (K * L (2 * ‖h‖)).toReal) (𝓝[≠] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (hL.comp hnorm) (Or.inr hKt)
    rw [mul_zero] at this
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  refine squeeze_zero' (Eventually.of_forall fun h => by positivity) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  have hpos : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hm : dist x (midpoint ℝ (x + h) x) = ‖h‖ / 2 := by
    rw [dist_right_midpoint, Real.norm_two, dist_eq_norm, add_sub_cancel_left]; ring
  have hsub : ball (midpoint ℝ (x + h) x) ‖h‖ ⊆ ball x (2 * ‖h‖) := by
    intro z hz
    rw [mem_ball] at hz ⊢
    have := dist_triangle z (midpoint ℝ (x + h) x) x
    rw [dist_comm (midpoint ℝ (x + h) x) x, hm] at this
    linarith
  have h1 := hhol (x + h) x
  rw [add_sub_cancel_left] at h1
  have h2 : ‖g (x + h) - g x‖ₑ ≤ ENNReal.ofReal (‖h‖ ^ α) * (K * L (2 * ‖h‖)) := by
    refine h1.trans ?_
    calc _ = ENNReal.ofReal (‖h‖ ^ α) * (K * eLpNorm (weakFDeriv μ ⊤ f) p
          (μ.restrict (ball (midpoint ℝ (x + h) x) ‖h‖))) := by simp only [K, α]; ring
      _ ≤ _ := by
          gcongr
          exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hKt (hLt _))) h2
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Second differences**: for `f ∈ W^{1,p}(E; F)`, `n < p < ∞`, `1 ≤ p`, and every continuous
representative `g` of `f`, `‖g (x + h) + g (x - h) - 2 g x‖ / ‖h‖^{1 - n/p} → 0` as `h → 0`,
`h ≠ 0`, at every point `x`. -/
theorem MemWkp.tendsto_secondDiff_div_rpow (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p)
    (hpt : p ≠ ⊤) (hnp : (finrank ℝ E : ℝ≥0∞) < p) {g : E → F} (hgc : Continuous g)
    (hgf : g =ᵐ[μ] f) (x : E) :
    Tendsto (fun h : E => ‖g (x + h) + g (x - h) - (2 : ℝ) • g x‖ /
      ‖h‖ ^ (1 - finrank ℝ E / p.toReal)) (𝓝[≠] 0) (𝓝 0) := by
  have h1 := hf.tendsto_sub_div_rpow hp1 hpt hnp hgc hgf x
  have hneg : Tendsto (fun h : E => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (continuous_neg (G := E)).tendsto 0
      rw [neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      exact neg_ne_zero.2 hh
  have h2 := h1.comp hneg
  simp only [Function.comp_def, norm_neg, ← sub_eq_add_neg] at h2
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine squeeze_zero (fun h => by positivity) (fun h => ?_) h12
  rw [← add_div]
  gcongr
  calc ‖g (x + h) + g (x - h) - (2 : ℝ) • g x‖ = ‖(g (x + h) - g x) + (g (x - h) - g x)‖ := by
        rw [two_smul]; congr 1; abel
    _ ≤ _ := norm_add_le _ _

end PDEResLib
