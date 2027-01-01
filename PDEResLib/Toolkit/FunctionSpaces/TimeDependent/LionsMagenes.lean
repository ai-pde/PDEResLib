import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Reflection

/-!
# The Lions–Magenes theorem on a Gelfand triple

Let `V ⊂ H ⊂ V'` be a Gelfand triple (`PDEResLib.GelfandTriple`: `V` a real Banach space, `H` a
real Hilbert space, `ι : V → H` continuous, injective, with dense range), `a < b`, `1 ≤ p ≤ ∞` and
`q` the conjugate exponent. If `u ∈ Lᵖ(a, b; V)` and the weak derivative of `jι ∘ u` is
`w ∈ L^q(a, b; V')` (`G.MemW a b p q u w`), then `ι ∘ u` has a representative `ũ ∈ C([a, b]; H)`,
and the **energy identity**

  `‖ũ t‖² = ‖ũ s‖² + 2 ∫_s^t ⟨w τ, u τ⟩ dτ`,   `s, t ∈ [a, b]`,

holds (Roubíček, *Nonlinear partial differential equations with applications*, Lemma 7.3; for
`p = 2`: Lions–Magenes, Showalter, *Monotone operators in Banach space and nonlinear PDE*,
Prop. III.1.2, and Evans §5.9, Thm. 3 for `V = H¹₀`). No reflexivity or separability of `V` is
assumed.

## Main definitions

* `PDEResLib.GelfandTriple.continuousRep G a b u : ℝ → H`: the continuous representative of
  `ι ∘ u` on `[a, b]` (`0` if none exists).

## Main results

* `GelfandTriple.MemW.exists_continuousOn_norm_sq_eq`: the Lions–Magenes theorem.
* `GelfandTriple.MemW.continuousOn_continuousRep`, `GelfandTriple.MemW.continuousRep_ae_eq`,
  `GelfandTriple.MemW.norm_continuousRep_sq_eq` (energy identity) and
  `GelfandTriple.MemW.norm_continuousRep_sq_le` (the `sup` bound
  `‖ũ t‖² ≤ (‖ι‖ (b - a)^{-1/p} ‖u‖_{Lᵖ(V)})² + 2 ‖w‖_{L^q(V')} ‖u‖_{Lᵖ(V)}`).
* `GelfandTriple.eqOn_continuousRep` (uniqueness), `GelfandTriple.continuousRep_congr_ae`.
* `GelfandTriple.norm_sq_ι_sub_eq_integral`: the energy identity for `C¹` functions.
* `TimeDependent.eLpNorm_restrict_normed_convolution_le`: `‖ρ ⋆ f‖_{Lᵖ(K)} ≤ ‖f‖_{Lᵖ(Ω)}` for
  `K ⊆ Ω_r`, `1 ≤ p ≤ ∞`.
* `TimeDependent.sq_le_sq_average_add`: a pointwise bound from `x² ≤ e(s)² + K` for all `s`. The
  interval estimates used (Hölder's inequality, `|∫_s^t g| ≤ ∫_a^b G`) are in
  `TimeDependent/Basic.lean`.

## Implementation notes

* **Proof.** The Hilbert-space proof through the Riesz map of `V` (as in Evans) does not apply to a
  Banach `V`. Instead `u` and `w` are extended to `(2a - b, 2b - a)` by even and odd reflection
  (`MemW.comp_reflect`, `TimeDependent/Reflection.lean`) and mollified in time with the core's
  Banach-valued mollifiers (`Toolkit/MeasureTheory/Convolution/Mollifier.lean`); since `[a, b]` is
  interior to the extended interval, `jι (uₙ') = wₙ` on `[a, b]`
  (`HasWeakLineDeriv.convolution_fderiv_apply_eq`). The `C¹` energy identity and the elementary
  bound `sq_le_sq_average_add` give
  `sup_{[a, b]} ‖ι (uₙ - uₘ)‖² ≲ ‖uₙ - uₘ‖²_{L¹} + ‖wₙ - wₘ‖_{L^q} ‖uₙ - uₘ‖_{Lᵖ}`, so `ι ∘ uₙ`
  converges uniformly on `[a, b]`; the limit is `ι ∘ u` a.e. and inherits the energy identity.
* **Exponents.** `p` and `q` are Hölder conjugate (`[p.HolderConjugate q]`), `1 ≤ p ≤ ∞`,
  including the endpoint pairs `(1, ∞)` and `(∞, 1)`. Mollifications converge in `L¹` and in the
  finite one of the two exponents, and are bounded in the other one
  (`TimeDependent.eLpNorm_restrict_normed_convolution_le`, `‖ρ ⋆ f‖_{L^∞} ≤ ‖f‖_{L^∞}`); so in the
  Cauchy estimate the cross term is (bounded) × (→ 0). In the limit of `∫ ⟨wₙ, uₙ⟩` the factor
  with infinite exponent is handled by dominated convergence along a subsequence on which
  `uₙ → u` and `wₙ → w` a.e. (`TimeDependent.tendsto_integral_norm_mul_norm`).
* **The representative as a function.** `continuousRep` is defined by choice, without hypotheses,
  so that it can be written in statements (initial conditions `ũ a = u₀`); the theorems give its
  properties under the hypotheses of the Lions–Magenes theorem.
-/

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal RealInnerProductSpace Convolution Interval ContDiff

noncomputable section

namespace PDEResLib

namespace TimeDependent

variable {a b : ℝ}

/-! ### An elementary bound -/

section Aux

/-- **A pointwise bound from a two-sided integral inequality**: if `x² ≤ e(s)² + K` for all
`s ∈ (a, b)`, with `e ≥ 0` integrable on `(a, b)`, then `x² ≤ ((b - a)⁻¹ ∫_a^b e)² + K`. -/
theorem sq_le_sq_average_add (hab : a < b) {e : ℝ → ℝ} (he : IntegrableOn e (Ioo a b))
    (he0 : ∀ s ∈ Ioo a b, 0 ≤ e s) {x K : ℝ} (h : ∀ s ∈ Ioo a b, x ^ 2 ≤ e s ^ 2 + K) :
    x ^ 2 ≤ ((b - a)⁻¹ * ∫ s in Ioo a b, e s) ^ 2 + K := by
  rcases le_or_gt (x ^ 2 - K) 0 with hc | hc
  · nlinarith [sq_nonneg ((b - a)⁻¹ * ∫ s in Ioo a b, e s)]
  have hpos : 0 < b - a := sub_pos.2 hab
  set c := Real.sqrt (x ^ 2 - K)
  have hce : ∀ s ∈ Ioo a b, c ≤ e s := fun s hs ↦ by
    rw [← Real.sqrt_sq (he0 s hs)]; exact Real.sqrt_le_sqrt (by linarith [h s hs])
  have hint : (b - a) * c ≤ ∫ s in Ioo a b, e s := by
    have := setIntegral_mono_on (integrableOn_const (by simp)) he measurableSet_Ioo hce
    rwa [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul] at this
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hav : c ≤ (b - a)⁻¹ * ∫ s in Ioo a b, e s := by
    rw [inv_mul_eq_div, le_div_iff₀ hpos]; linarith
  have hcx : x ^ 2 - K = c ^ 2 := (Real.sq_sqrt hc.le).symm
  nlinarith [mul_le_mul hav hav hc0 (hc0.trans hav)]

/-- **Mollification does not increase the `Lᵖ` norm, locally**: if `K ⊆ Ω_r` is measurable, `r` the
radius of `φ`, then `‖φ ⋆ f‖_{Lᵖ(K)} ≤ ‖f‖_{Lᵖ(Ω)}` for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_restrict_normed_convolution_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Opens ℝ} (φ : ContDiffBump (0 : ℝ)) {K : Set ℝ} (hK : MeasurableSet K)
    (hKΩ : K ⊆ shrinkOpens Ω φ.rOut) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → X}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p (volume.restrict K) ≤
      eLpNorm f p (volume.restrict Ω) := by
  have hΩ : MeasurableSet (Ω : Set ℝ) := Ω.isOpen.measurableSet
  calc eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p (volume.restrict K)
      = eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Ω : Set ℝ).indicator f)
          p (volume.restrict K) := by
        refine eLpNorm_congr_ae (ae_restrict_of_forall_mem hK fun x hx ↦ ?_)
        refine convolution_eq_of_eqOn _ (support_normed_subset_closedBall φ) fun y hy ↦ ?_
        exact (indicator_of_mem (mem_shrinkOpens.1 (hKΩ hx) hy) f).symm
    _ ≤ eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Ω : Set ℝ).indicator f)
          p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ eLpNorm ((Ω : Set ℝ).indicator f) p volume :=
        eLpNorm_normed_convolution_le φ hp ((aestronglyMeasurable_indicator_iff hΩ).2 hf)
    _ = eLpNorm f p (volume.restrict Ω) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet

end Aux

end TimeDependent

open TimeDependent

namespace GelfandTriple

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (G : GelfandTriple V H)

/-- **Energy identity for differentiable functions**: if `v : ℝ → V` has a derivative `v'`
continuous on `[s, t]`, then `‖ι v t‖² - ‖ι v s‖² = 2 ∫_s^t ⟨jι (v' τ), v τ⟩`. -/
theorem norm_sq_ι_sub_eq_integral {v v' : ℝ → V} {s t : ℝ}
    (hd : ∀ τ ∈ uIcc s t, HasDerivAt v (v' τ) τ) (hc : ContinuousOn v' (uIcc s t)) :
    ‖G.ι (v t)‖ ^ 2 - ‖G.ι (v s)‖ ^ 2 = 2 * ∫ τ in s..t, G.jι (v' τ) (v τ) := by
  have hd' : ∀ τ ∈ uIcc s t, HasDerivAt (fun τ ↦ ‖G.ι (v τ)‖ ^ 2)
      (2 * ⟪G.ι (v τ), G.ι (v' τ)⟫) τ := fun τ hτ ↦
    (G.ι.hasFDerivAt.comp_hasDerivAt τ (hd τ hτ)).norm_sq
  have hvc : ContinuousOn v (uIcc s t) := fun τ hτ ↦ (hd τ hτ).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun τ ↦ 2 * ⟪G.ι (v τ), G.ι (v' τ)⟫) (uIcc s t) :=
    continuousOn_const.mul ((G.ι.continuous.comp_continuousOn hvc).inner
      (G.ι.continuous.comp_continuousOn hc))
  have hint : IntervalIntegrable (fun τ ↦ 2 * ⟪G.ι (v τ), G.ι (v' τ)⟫) volume s t :=
    hcont.intervalIntegrable
  calc
    _ = ∫ τ in s..t, 2 * ⟪G.ι (v τ), G.ι (v' τ)⟫ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hint).symm
    _ = ∫ τ in s..t, 2 * G.jι (v' τ) (v τ) :=
      intervalIntegral.integral_congr fun τ _ ↦
        congrArg (2 * ·) ((real_inner_comm _ _).trans (G.jι_apply _ _).symm)
    _ = _ := intervalIntegral.integral_const_mul _ _

variable {G} {a b : ℝ} {p q : ℝ≥0∞} {u : ℝ → V} {w : ℝ → StrongDual ℝ V}

/-- **Smooth approximations** of `u` and of its derivative `w` on `[a, b]`: mollifications of the
reflected extensions. They converge in `L¹` and in the finite ones of the exponents `p`, `q`, and
are bounded in `Lᵖ(a, b; V)` and `L^q(a, b; V')`. -/
private theorem MemW.exists_smooth_approx [p.HolderConjugate q] (hab : a < b)
    (h : G.MemW a b p q u w) :
    ∃ (un un' : ℕ → ℝ → V) (wn : ℕ → ℝ → StrongDual ℝ V) (Du Dw : ℝ),
      (∀ n, ∀ t ∈ Icc a b, HasDerivAt (un n) (un' n t) t) ∧
      (∀ n, ContinuousOn (un' n) (Icc a b)) ∧ (∀ n, ContinuousOn (un n) (Icc a b)) ∧
      (∀ n, ContinuousOn (wn n) (Icc a b)) ∧ (∀ n, ∀ t ∈ Icc a b, G.jι (un' n t) = wn n t) ∧
      Tendsto (fun n ↦ eLpNorm (un n - u) 1 (volume.restrict (Ioo a b))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (wn n - w) 1 (volume.restrict (Ioo a b))) atTop (𝓝 0) ∧
      (p ≠ ⊤ → Tendsto (fun n ↦ eLpNorm (un n - u) p (volume.restrict (Ioo a b))) atTop (𝓝 0)) ∧
      (q ≠ ⊤ → Tendsto (fun n ↦ eLpNorm (wn n - w) q (volume.restrict (Ioo a b))) atTop (𝓝 0)) ∧
      (∀ n, (eLpNorm (un n - u) p (volume.restrict (Ioo a b))).toReal ≤ Du) ∧
      ∀ n, (eLpNorm (wn n - w) q (volume.restrict (Ioo a b))).toReal ≤ Dw := by
  have hp1 : 1 ≤ p := ENNReal.HolderTriple.le p q 1
  have hq1 : 1 ≤ q := ENNReal.HolderTriple.le q p 1
  have hpos : 0 < b - a := sub_pos.2 hab
  /- Step 1: the reflected extension to `(2a - b, 2b - a)` and its mollifications `uₙ`, `wₙ`, of
  radius `rₙ = (b - a) / (n + 2) < b - a`, smooth on a neighbourhood of `[a, b]`. -/
  have hR := h.comp_reflect hab hq1
  set ub : ℝ → V := fun t ↦ u (reflect a b t) with hub
  set wb : ℝ → StrongDual ℝ V := fun t ↦ reflectSign a b t • w (reflect a b t) with hwb
  set Ω' : Opens ℝ := ⟨Ioo (2 * a - b) (2 * b - a), isOpen_Ioo⟩ with hΩ'
  have hubL : LocallyIntegrableOn ub Ω' :=
    IntegrableOn.locallyIntegrableOn (hR.memLp.integrable hp1)
  have hwbL : LocallyIntegrableOn wb Ω' :=
    IntegrableOn.locallyIntegrableOn (hR.memLp_deriv.integrable hq1)
  set r : ℕ → ℝ := fun n ↦ (b - a) / ((n + 2 : ℕ) : ℝ) with hr
  have hr0 : ∀ n, 0 < r n := fun n ↦ div_pos hpos (by positivity)
  have hrlt : ∀ n, r n < b - a := fun n ↦ by
    have h1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [hr, div_lt_iff₀ (by positivity)]
    nlinarith
  have hrt : Tendsto r atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 2)
  set φ : ℕ → ContDiffBump (0 : ℝ) := fun n ↦ bumpOfRadius ℝ (r n) with hφ
  have hφr : ∀ n, (φ n).rOut = r n := fun n ↦ bumpOfRadius_rOut (hr0 n)
  have hK : ∀ n, Icc a b ⊆ shrinkOpens Ω' (φ n).rOut := by
    intro n t ht
    rw [SetLike.mem_coe, mem_shrinkOpens, hφr, Real.closedBall_eq_Icc]
    intro x hx
    have := hrlt n
    exact ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
  set un : ℕ → ℝ → V := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ub with hun
  set wn : ℕ → ℝ → StrongDual ℝ V := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] wb with hwn
  set un' : ℕ → ℝ → V := fun n t ↦ fderiv ℝ (un n) t 1 with hun'
  have hS : ∀ n, IsOpen (shrinkOpens Ω' (φ n).rOut : Set ℝ) := fun n ↦ (shrinkOpens Ω' _).isOpen
  have hcdu : ∀ n, ContDiffOn ℝ ∞ (un n) (shrinkOpens Ω' (φ n).rOut) := fun n ↦
    contDiffOn_normed_convolution (φ n) hubL
  have hcdw : ∀ n, ContDiffOn ℝ ∞ (wn n) (shrinkOpens Ω' (φ n).rOut) := fun n ↦
    contDiffOn_normed_convolution (φ n) hwbL
  have hdu : ∀ n, ∀ t ∈ Icc a b, HasDerivAt (un n) (un' n t) t := fun n t ht ↦
    (((hcdu n).differentiableOn (by simp)).differentiableAt
      ((hS n).mem_nhds (hK n ht))).hasFDerivAt.hasDerivAt
  have hcu' : ∀ n, ContinuousOn (un' n) (Icc a b) := fun n ↦
    (((hcdu n).continuousOn_fderiv_of_isOpen (hS n) (by simp)).clm_apply
      continuousOn_const).mono (hK n)
  have hcu : ∀ n, ContinuousOn (un n) (Icc a b) := fun n ↦ (hcdu n).continuousOn.mono (hK n)
  have hcw : ∀ n, ContinuousOn (wn n) (Icc a b) := fun n ↦ (hcdw n).continuousOn.mono (hK n)
  /- Step 2: `jι (uₙ') = wₙ` on `[a, b]` (weak derivatives commute with mollification). -/
  have hjw : ∀ n, ∀ t ∈ Icc a b, G.jι (un' n t) = wn n t := by
    intro n t ht
    have hx := hK n ht
    have hks : Function.support ((φ n).normed volume) ⊆ Metric.closedBall 0 (φ n).rOut :=
      support_normed_subset_closedBall (φ n)
    have hk'c : Continuous (fun s ↦ fderiv ℝ ((φ n).normed volume) s 1) :=
      ((φ n).contDiff_normed (n := 1)).continuous_fderiv one_ne_zero |>.clm_apply continuous_const
    have hk's : Function.support (fun s ↦ fderiv ℝ ((φ n).normed volume) s 1) ⊆
        Metric.closedBall 0 (φ n).rOut :=
      (Function.support_comp_subset (g := fun L : ℝ →L[ℝ] ℝ ↦ L 1) rfl _).trans
        ((support_fderiv_subset ℝ).trans (closure_minimal hks Metric.isClosed_closedBall))
    have hex := convolutionExistsAt_of_locallyIntegrableOn (ContinuousLinearMap.lsmul ℝ ℝ)
      hubL hk'c hk's hx (φ n).rOut_pos.le
    have h1 : un' n t = ((fun s ↦ fderiv ℝ ((φ n).normed volume) s 1)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ub) t :=
      fderiv_normed_convolution_apply (φ n) hubL hx 1
    have h2 : G.jι (((fun s ↦ fderiv ℝ ((φ n).normed volume) s 1)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ub) t) =
        ((fun s ↦ fderiv ℝ ((φ n).normed volume) s 1)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun s ↦ G.jι (ub s))) t := by
      simp only [convolution_def]
      rw [← G.jι.integral_comp_comm hex.integrable]
      simp
    rw [h1, h2]
    exact hR.hasWeakLineDeriv.convolution_fderiv_apply_eq (φ n).contDiff_normed hks hx
  /- Step 3: `uₙ → u` and `wₙ → w` in `L¹(a, b)`, in `Lᵖ(a, b; V)` resp. `L^q(a, b; V')` if the
  exponent is finite, and `uₙ`, `wₙ` are bounded in `Lᵖ` resp. `L^q` in all cases. -/
  set μ : Measure ℝ := volume.restrict (Ioo a b) with hμ
  have hrt' : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := hrt.congr fun n ↦ (hφr n).symm
  have hconvu : ∀ s : ℝ≥0∞, 1 ≤ s → s ≠ ⊤ → MemLp ub s (volume.restrict Ω') →
      Tendsto (fun n ↦ eLpNorm (un n - u) s μ) atTop (𝓝 0) := fun s hs hs' hf ↦ by
    refine (tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := Ω') isCompact_Icc
      (Icc_subset_Ioo_reflect hab) hrt' hs hs' hf).congr fun n ↦ ?_
    rw [hμ, restrict_Ioo_eq_restrict_Icc]
    refine eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)
    change un n t - u (reflect a b t) = un n t - u t
    rw [reflect_of_mem_Icc ht]
  have hconvw : ∀ s : ℝ≥0∞, 1 ≤ s → s ≠ ⊤ → MemLp wb s (volume.restrict Ω') →
      Tendsto (fun n ↦ eLpNorm (wn n - w) s μ) atTop (𝓝 0) := fun s hs hs' hf ↦ by
    refine (tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := Ω') isCompact_Icc
      (Icc_subset_Ioo_reflect hab) hrt' hs hs' hf).congr fun n ↦ ?_
    rw [hμ, restrict_Ioo_eq_restrict_Icc]
    refine eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)
    change wn n t - reflectSign a b t • w (reflect a b t) = wn n t - w t
    rw [reflect_of_mem_Icc ht, reflectSign_of_mem_Icc ht, one_smul]
  have hdconv1 := hconvu 1 le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 (hR.memLp.integrable hp1))
  have hzconv1 := hconvw 1 le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 (hR.memLp_deriv.integrable hq1))
  have hIoo : ∀ n, Ioo a b ⊆ shrinkOpens Ω' (φ n).rOut := fun n ↦ Ioo_subset_Icc_self.trans (hK n)
  have hdB : ∀ n, (eLpNorm (un n - u) p μ).toReal ≤
      (eLpNorm ub p (volume.restrict Ω')).toReal + (eLpNorm u p μ).toReal := fun n ↦
    (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hR.memLp.eLpNorm_ne_top, h.memLp.eLpNorm_ne_top⟩)
      ((eLpNorm_sub_le (f := un n) (g := u) (μ := μ) hp1).trans (add_le_add
        (eLpNorm_restrict_normed_convolution_le (φ n) measurableSet_Ioo (hIoo n) hp1
          hR.memLp.aestronglyMeasurable) le_rfl))).trans_eq
          (ENNReal.toReal_add hR.memLp.eLpNorm_ne_top h.memLp.eLpNorm_ne_top)
  have heB : ∀ n, (eLpNorm (wn n - w) q μ).toReal ≤
      (eLpNorm wb q (volume.restrict Ω')).toReal + (eLpNorm w q μ).toReal := fun n ↦
    (ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨hR.memLp_deriv.eLpNorm_ne_top, h.memLp_deriv.eLpNorm_ne_top⟩)
      ((eLpNorm_sub_le (f := wn n) (g := w) (μ := μ) hq1).trans (add_le_add
        (eLpNorm_restrict_normed_convolution_le (φ n) measurableSet_Ioo (hIoo n) hq1
          hR.memLp_deriv.aestronglyMeasurable) le_rfl))).trans_eq
      (ENNReal.toReal_add hR.memLp_deriv.eLpNorm_ne_top h.memLp_deriv.eLpNorm_ne_top)
  exact ⟨un, un', wn, _, _, hdu, hcu', hcu, hcw, hjw, hdconv1, hzconv1,
    fun hp ↦ hconvu p hp1 hp hR.memLp, fun hq ↦ hconvw q hq1 hq hR.memLp_deriv, hdB, heB⟩

/-- **The Cauchy estimate**: for two functions `v₁`, `v₂` whose difference satisfies the energy
identity with `z₁ - z₂`, the difference is bounded in `H`, uniformly on `[a, b]`, by the distances
of `v₁`, `v₂` to `u` in `L¹` and `Lᵖ` and of `z₁`, `z₂` to `w` in `L^q`. -/
private theorem norm_ι_sub_sq_le_of_energy [p.HolderConjugate q] (hab : a < b) {v₁ v₂ : ℝ → V}
    {z₁ z₂ : ℝ → StrongDual ℝ V} (hv₁ : ContinuousOn v₁ (Icc a b))
    (hv₂ : ContinuousOn v₂ (Icc a b)) (hD₁ : MemLp (v₁ - u) p (volume.restrict (Ioo a b)))
    (hD₂ : MemLp (v₂ - u) p (volume.restrict (Ioo a b)))
    (hZ₁ : MemLp (z₁ - w) q (volume.restrict (Ioo a b)))
    (hZ₂ : MemLp (z₂ - w) q (volume.restrict (Ioo a b)))
    (hE : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖G.ι (v₁ t - v₂ t)‖ ^ 2 - ‖G.ι (v₁ s - v₂ s)‖ ^ 2 =
      2 * ∫ τ in s..t, (z₁ τ - z₂ τ) (v₁ τ - v₂ τ)) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖G.ι (v₁ t) - G.ι (v₂ t)‖ ^ 2 ≤
      ((b - a)⁻¹ * (‖G.ι‖ * (b - a) ^ (1 - (1 : ℝ≥0∞).toReal⁻¹)) *
        ((eLpNorm (v₁ - u) 1 (volume.restrict (Ioo a b))).toReal +
          (eLpNorm (v₂ - u) 1 (volume.restrict (Ioo a b))).toReal)) ^ 2 +
      2 * (((eLpNorm (z₁ - w) q (volume.restrict (Ioo a b))).toReal +
          (eLpNorm (z₂ - w) q (volume.restrict (Ioo a b))).toReal) *
        ((eLpNorm (v₁ - u) p (volume.restrict (Ioo a b))).toReal +
          (eLpNorm (v₂ - u) p (volume.restrict (Ioo a b))).toReal)) := by
  have hp1 : 1 ≤ p := ENNReal.HolderTriple.le p q 1
  have hpos : 0 < b - a := sub_pos.2 hab
  set μ : Measure ℝ := volume.restrict (Ioo a b)
  set d₁ : ℝ := (eLpNorm (v₁ - u) p μ).toReal
  set d₂ : ℝ := (eLpNorm (v₂ - u) p μ).toReal
  set e₁ : ℝ := (eLpNorm (z₁ - w) q μ).toReal
  set e₂ : ℝ := (eLpNorm (z₂ - w) q μ).toReal
  set ℓ₁ : ℝ := (eLpNorm (v₁ - u) 1 μ).toReal
  set ℓ₂ : ℝ := (eLpNorm (v₂ - u) 1 μ).toReal
  have hHi : ∀ {f : ℝ → StrongDual ℝ V} {g : ℝ → V}, MemLp f q μ → MemLp g p μ →
      IntegrableOn (fun τ ↦ ‖f τ‖ * ‖g τ‖) (Ioo a b) :=
    fun hf hg ↦ hf.norm.integrable_mul hg.norm
  set c : ℝ := (b - a) ^ (1 - (1 : ℝ≥0∞).toReal⁻¹)
  have hL₁ : ∫ τ in Ioo a b, ‖(v₁ - u) τ‖ ≤ c * ℓ₁ := setIntegral_norm_le_eLpNorm hab.le le_rfl
    (memLp_one_iff_integrable.2 (hD₁.integrable hp1))
  have hL₂ : ∫ τ in Ioo a b, ‖(v₂ - u) τ‖ ≤ c * ℓ₂ := setIntegral_norm_le_eLpNorm hab.le le_rfl
    (memLp_one_iff_integrable.2 (hD₂.integrable hp1))
  have hL₁i : IntegrableOn (fun τ ↦ ‖(v₁ - u) τ‖) (Ioo a b) := (hD₁.integrable hp1).norm
  have hL₂i : IntegrableOn (fun τ ↦ ‖(v₂ - u) τ‖) (Ioo a b) := (hD₂.integrable hp1).norm
  set C : ℝ := (b - a)⁻¹ * (‖G.ι‖ * c) with hC
  set Gb : ℝ → ℝ := fun τ ↦
    ‖(z₁ - w) τ‖ * ‖(v₁ - u) τ‖ + ‖(z₁ - w) τ‖ * ‖(v₂ - u) τ‖ +
      ‖(z₂ - w) τ‖ * ‖(v₁ - u) τ‖ + ‖(z₂ - w) τ‖ * ‖(v₂ - u) τ‖ with hGb
  have hGbI : IntegrableOn Gb (Ioo a b) :=
    (((hHi (hZ₁) (hD₁)).add (hHi (hZ₁) (hD₂))).add (hHi (hZ₂) (hD₁))).add
      (hHi (hZ₂) (hD₂))
  have hH₁₁ := integral_norm_mul_norm_le hZ₁ hD₁
  have hH₁₂ := integral_norm_mul_norm_le hZ₁ hD₂
  have hH₂₁ := integral_norm_mul_norm_le hZ₂ hD₁
  have hH₂₂ := integral_norm_mul_norm_le hZ₂ hD₂
  have hGb_le : ∫ τ in Ioo a b, Gb τ ≤ (e₁ + e₂) * (d₁ + d₂) := by
    have i₁ := (hHi hZ₁ hD₁).add (hHi hZ₁ hD₂)
    have i₂ := i₁.add (hHi hZ₂ hD₁)
    simp only [hGb]
    rw [integral_add (by exact i₂) (hHi hZ₂ hD₂), integral_add (by exact i₁) (hHi hZ₂ hD₁),
      integral_add (hHi hZ₁ hD₁) (hHi hZ₁ hD₂), add_mul, mul_add, mul_add]
    linarith only [hH₁₁, hH₁₂, hH₂₁, hH₂₂]
  have hnu : ∀ τ, ‖v₁ τ - v₂ τ‖ ≤ ‖(v₁ - u) τ‖ + ‖(v₂ - u) τ‖ := fun τ ↦ by
    simpa using norm_sub_le (v₁ τ - u τ) (v₂ τ - u τ)
  have hnw : ∀ τ, ‖z₁ τ - z₂ τ‖ ≤ ‖(z₁ - w) τ‖ + ‖(z₂ - w) τ‖ := fun τ ↦ by
    simpa using norm_sub_le (z₁ τ - w τ) (z₂ τ - w τ)
  have hpt : ∀ τ, |(z₁ τ - z₂ τ) (v₁ τ - v₂ τ)| ≤ Gb τ := fun τ ↦ by
    rw [← Real.norm_eq_abs]
    calc ‖(z₁ τ - z₂ τ) (v₁ τ - v₂ τ)‖ ≤ ‖z₁ τ - z₂ τ‖ * ‖v₁ τ - v₂ τ‖ :=
          (z₁ τ - z₂ τ).le_opNorm _
      _ ≤ (‖(z₁ - w) τ‖ + ‖(z₂ - w) τ‖) * (‖(v₁ - u) τ‖ + ‖(v₂ - u) τ‖) :=
          mul_le_mul (hnw τ) (hnu τ) (norm_nonneg _) (by positivity)
      _ = Gb τ := by rw [hGb]; ring
  have hvI : IntegrableOn (fun τ ↦ ‖G.ι (v₁ τ - v₂ τ)‖) (Ioo a b) :=
    ((G.ι.continuous.comp_continuousOn ((hv₁).sub (hv₂))).norm.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hsq := sq_le_sq_average_add hab hvI (fun _ _ ↦ norm_nonneg _)
    (x := ‖G.ι (v₁ t - v₂ t)‖) (K := 2 * ∫ τ in Ioo a b, Gb τ) fun s hs ↦ by
      have h1 := hE s (Ioo_subset_Icc_self hs) t ht
      have h2 := abs_intervalIntegral_le_setIntegral hGbI (Eventually.of_forall hpt)
        (Ioo_subset_Icc_self hs) ht
      have h3 := le_abs_self (∫ τ in s..t, (z₁ τ - z₂ τ) (v₁ τ - v₂ τ))
      linarith
  have hint : ∫ τ in Ioo a b, ‖G.ι (v₁ τ - v₂ τ)‖ ≤ ‖G.ι‖ * (c * ℓ₁ + c * ℓ₂) := by
    calc ∫ τ in Ioo a b, ‖G.ι (v₁ τ - v₂ τ)‖
        ≤ ∫ τ in Ioo a b, ‖G.ι‖ * (‖(v₁ - u) τ‖ + ‖(v₂ - u) τ‖) :=
          setIntegral_mono_on hvI (((hL₁i).add (hL₂i)).const_mul _) measurableSet_Ioo
            fun τ _ ↦ (G.ι.le_opNorm _).trans (by gcongr; exact hnu τ)
      _ = ‖G.ι‖ * ((∫ τ in Ioo a b, ‖(v₁ - u) τ‖) + ∫ τ in Ioo a b, ‖(v₂ - u) τ‖) := by
          rw [integral_const_mul, integral_add (hL₁i) (hL₂i)]
      _ ≤ ‖G.ι‖ * (c * ℓ₁ + c * ℓ₂) := by gcongr
  have hav0 : 0 ≤ (b - a)⁻¹ * ∫ τ in Ioo a b, ‖G.ι (v₁ τ - v₂ τ)‖ :=
    mul_nonneg (inv_nonneg.2 hpos.le) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      norm_nonneg _)
  have hav : (b - a)⁻¹ * ∫ τ in Ioo a b, ‖G.ι (v₁ τ - v₂ τ)‖ ≤ C * (ℓ₁ + ℓ₂) := by
    calc (b - a)⁻¹ * ∫ τ in Ioo a b, ‖G.ι (v₁ τ - v₂ τ)‖
        ≤ (b - a)⁻¹ * (‖G.ι‖ * (c * ℓ₁ + c * ℓ₂)) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hpos.le)
      _ = C * (ℓ₁ + ℓ₂) := by rw [hC]; ring
  rw [← map_sub]
  calc ‖G.ι (v₁ t - v₂ t)‖ ^ 2
      ≤ ((b - a)⁻¹ * ∫ τ in Ioo a b, ‖G.ι (v₁ τ - v₂ τ)‖) ^ 2 +
          2 * ∫ τ in Ioo a b, Gb τ := hsq
    _ ≤ (C * (ℓ₁ + ℓ₂)) ^ 2 + 2 * ((e₁ + e₂) * (d₁ + d₂)) := by
      gcongr

omit [CompleteSpace V] in
/-- **Difference of two pairings**: `|∫ₛᵗ ⟨f, g⟩ - ∫ₛᵗ ⟨w, u⟩|` is at most the integral over
`(a, b)` of `‖f - w‖ ‖g - u‖ + ‖f - w‖ ‖u‖ + ‖g - u‖ ‖w‖`. -/
private theorem abs_integral_pairing_sub_le {a b s t : ℝ} {f w : ℝ → StrongDual ℝ V} {g u : ℝ → V}
    (hfg : IntervalIntegrable (fun τ ↦ f τ (g τ)) volume s t)
    (hwu : IntervalIntegrable (fun τ ↦ w τ (u τ)) volume s t)
    (i1 : IntegrableOn (fun τ ↦ ‖(f - w) τ‖ * ‖(g - u) τ‖) (Ioo a b))
    (i2 : IntegrableOn (fun τ ↦ ‖(f - w) τ‖ * ‖u τ‖) (Ioo a b))
    (i3 : IntegrableOn (fun τ ↦ ‖(g - u) τ‖ * ‖w τ‖) (Ioo a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |(∫ τ in s..t, f τ (g τ)) - ∫ τ in s..t, w τ (u τ)| ≤
      (∫ τ in Ioo a b, ‖(f - w) τ‖ * ‖(g - u) τ‖) + (∫ τ in Ioo a b, ‖(f - w) τ‖ * ‖u τ‖) +
        ∫ τ in Ioo a b, ‖(g - u) τ‖ * ‖w τ‖ := by
  have hpt : ∀ τ, |f τ (g τ) - w τ (u τ)| ≤
      ‖(f - w) τ‖ * ‖(g - u) τ‖ + ‖(f - w) τ‖ * ‖u τ‖ + ‖(g - u) τ‖ * ‖w τ‖ := by
    intro τ
    have e1 : f τ (g τ) - w τ (u τ) =
        (f - w) τ ((g - u) τ) + (f - w) τ (u τ) + w τ ((g - u) τ) := by
      simp only [Pi.sub_apply, sub_apply, map_sub]
      ring
    rw [e1, ← Real.norm_eq_abs, mul_comm ‖(g - u) τ‖]
    refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_) <;>
      exact ContinuousLinearMap.le_opNorm _ _
  rw [← intervalIntegral.integral_sub hfg hwu]
  refine (abs_intervalIntegral_le_setIntegral ((i1.add i2).add i3)
    (Eventually.of_forall hpt) hs ht).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add, integral_add]
  all_goals first | exact i1 | exact i2 | exact i1.add i2 | exact i3

/-- **The Lions–Magenes theorem** (continuity in `H` and the energy identity) on a Gelfand triple
`V ⊂ H ⊂ V'` with `V` a Banach space. Let `1 ≤ p ≤ ∞` and `q` its conjugate exponent. If
`u ∈ Lᵖ(a, b; V)` has weak derivative `u' = w ∈ L^q(a, b; V')` (`G.MemW a b p q u w`), then
`ι ∘ u` agrees a.e. on `(a, b)` with a function `ũ` continuous on `[a, b]` with values in `H`, and

  `‖ũ t‖² = ‖ũ s‖² + 2 ∫_s^t ⟨w τ, u τ⟩ dτ`   for all `s, t ∈ [a, b]`.

This is Roubíček's Lemma 7.3 (Lions–Magenes, Showalter Prop. III.1.2 for `p = 2`), including the
endpoint pairs `(p, q) = (1, ∞)` and `(∞, 1)`; no reflexivity or separability of `V` is assumed.
The proof extends `u` and `w` by reflection across `a` and `b` (`MemW.comp_reflect`), mollifies in
time, and passes to the limit in the energy identity of the smooth approximations, which are
Cauchy in `C([a, b]; H)`. -/
theorem MemW.exists_continuousOn_norm_sq_eq [p.HolderConjugate q] (hab : a < b)
    (h : G.MemW a b p q u w) :
    ∃ ũ : ℝ → H, ContinuousOn ũ (Icc a b) ∧
      ũ =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ G.ι (u t)) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖ũ t‖ ^ 2 = ‖ũ s‖ ^ 2 + 2 * ∫ τ in s..t, w τ (u τ) := by
  have hp1 : 1 ≤ p := ENNReal.HolderTriple.le p q 1
  have hq1 : 1 ≤ q := ENNReal.HolderTriple.le q p 1
  have hpq : p ≠ ⊤ ∨ q ≠ ⊤ := by
    by_contra! hc
    have := ENNReal.HolderConjugate.inv_add_inv_eq_one p q
    simp [hc.1, hc.2] at this
  /- Steps 1–3: the mollifications `uₙ`, `wₙ` of the reflected extensions. -/
  obtain ⟨un, un', wn, Du, Dw, hdu, hcu', hcu, hcw, hjw, hdconv1, hzconv1, hdconv, hzconv, hdB,
    heB⟩ := h.exists_smooth_approx hab
  set μ : Measure ℝ := volume.restrict (Ioo a b) with hμ
  have hunL : ∀ n, MemLp (un n) p μ := fun n ↦ memLp_of_continuousOn_Icc (hcu n)
  have hwnL : ∀ n, MemLp (wn n) q μ := fun n ↦ memLp_of_continuousOn_Icc (hcw n)
  have hD : ∀ n, MemLp (un n - u) p μ := fun n ↦ (hunL n).sub h.memLp
  have hZ : ∀ n, MemLp (wn n - w) q μ := fun n ↦ (hwnL n).sub h.memLp_deriv
  set d : ℕ → ℝ := fun n ↦ (eLpNorm (un n - u) p μ).toReal with hd
  set e : ℕ → ℝ := fun n ↦ (eLpNorm (wn n - w) q μ).toReal with he
  set d1 : ℕ → ℝ := fun n ↦ (eLpNorm (un n - u) 1 μ).toReal with hd1
  have hd1t : Tendsto d1 atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdconv1
    rwa [ENNReal.toReal_zero] at this
  have hdt : p ≠ ⊤ → Tendsto d atTop (𝓝 0) := fun hp ↦ by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hdconv hp)
    rwa [ENNReal.toReal_zero] at this
  have het : q ≠ ⊤ → Tendsto e atTop (𝓝 0) := fun hq ↦ by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hzconv hq)
    rwa [ENNReal.toReal_zero] at this
  have hd0 : ∀ n, 0 ≤ d n := fun n ↦ ENNReal.toReal_nonneg
  have he0 : ∀ n, 0 ≤ e n := fun n ↦ ENNReal.toReal_nonneg
  /- The cross terms: one of `d`, `e` tends to `0` (the one with finite exponent), the other one
  is bounded. -/
  obtain ⟨γ, hγt, hγ⟩ : ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
      ∀ n m, (e n + e m) * (d n + d m) ≤ γ n + γ m := by
    rcases hpq with hp | hq
    · refine ⟨fun n ↦ 2 * Dw * d n, by simpa using (hdt hp).const_mul (2 * Dw), fun n m ↦ ?_⟩
      have := mul_le_mul_of_nonneg_right (add_le_add (heB n) (heB m))
        (add_nonneg (hd0 n) (hd0 m))
      linarith
    · refine ⟨fun n ↦ 2 * Du * e n, by simpa using (het hq).const_mul (2 * Du), fun n m ↦ ?_⟩
      have := mul_le_mul_of_nonneg_left (add_le_add (hdB n) (hdB m))
        (add_nonneg (he0 n) (he0 m))
      linarith
  -- Hölder bounds
  have hH : ∀ i j, ∫ τ in Ioo a b, ‖(wn i - w) τ‖ * ‖(un j - u) τ‖ ≤ e i * d j :=
    fun i j ↦ integral_norm_mul_norm_le (hZ i) (hD j)
  have hHi : ∀ {f : ℝ → StrongDual ℝ V} {g : ℝ → V}, MemLp f q μ → MemLp g p μ →
      IntegrableOn (fun τ ↦ ‖f τ‖ * ‖g τ‖) (Ioo a b) :=
    fun hf hg ↦ hf.norm.integrable_mul hg.norm
  /- Step 4: the energy identity for `uₙ` and for `uₙ - uₘ`. -/
  have hEn : ∀ n m, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖G.ι (un n t - un m t)‖ ^ 2 - ‖G.ι (un n s - un m s)‖ ^ 2 =
        2 * ∫ τ in s..t, (wn n τ - wn m τ) (un n τ - un m τ) := by
    intro n m s hs t ht
    have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
    rw [G.norm_sq_ι_sub_eq_integral (v := fun τ ↦ un n τ - un m τ)
      (v' := fun τ ↦ un' n τ - un' m τ)
      (fun τ hτ ↦ (hdu n τ (hsub hτ)).sub (hdu m τ (hsub hτ)))
      (((hcu' n).sub (hcu' m)).mono hsub)]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    simp only [map_sub, hjw n τ (hsub hτ), hjw m τ (hsub hτ)]
  have hE1 : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖G.ι (un n t)‖ ^ 2 - ‖G.ι (un n s)‖ ^ 2 = 2 * ∫ τ in s..t, wn n τ (un n τ) := by
    intro n s hs t ht
    have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
    rw [G.norm_sq_ι_sub_eq_integral (fun τ hτ ↦ hdu n τ (hsub hτ)) ((hcu' n).mono hsub)]
    congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ by simp only [hjw n τ (hsub hτ)]
  /- Step 5: the Cauchy estimate in `C([a, b]; H)`. -/
  set C : ℝ := (b - a)⁻¹ * (‖G.ι‖ * (b - a) ^ (1 - (1 : ℝ≥0∞).toReal⁻¹))
  have hkey : ∀ n m, ∀ t ∈ Icc a b, ‖G.ι (un n t) - G.ι (un m t)‖ ^ 2 ≤
      (C * (d1 n + d1 m)) ^ 2 + 2 * ((e n + e m) * (d n + d m)) := fun n m t ht ↦
    norm_ι_sub_sq_le_of_energy hab (hcu n) (hcu m) (hD n) (hD m) (hZ n) (hZ m) (hEn n m) ht
  set β : ℕ → ℝ := fun n ↦ 2 * C ^ 2 * d1 n ^ 2 + 2 * γ n with hβ
  have hkey' : ∀ n m, ∀ t ∈ Icc a b, ‖G.ι (un n t) - G.ι (un m t)‖ ^ 2 ≤ β n + β m := by
    intro n m t ht
    refine (hkey n m t ht).trans ?_
    have h1 : (C * (d1 n + d1 m)) ^ 2 ≤ 2 * C ^ 2 * (d1 n ^ 2 + d1 m ^ 2) := by
      nlinarith [sq_nonneg (d1 n - d1 m), sq_nonneg C]
    have h2 := hγ n m
    simp only [hβ]
    linarith
  have hβt : Tendsto β atTop (𝓝 0) := by
    have := ((hd1t.pow 2).const_mul (2 * C ^ 2)).add (hγt.const_mul 2)
    simpa using this
  /- Step 6: the uniform limit `ũ` of `ι ∘ uₙ` on `[a, b]`. -/
  set Vs : ℕ → ℝ → H := fun n t ↦ G.ι (un n t) with hVs
  have hVcont : ∀ n, ContinuousOn (Vs n) (Icc a b) := fun n ↦
    G.ι.continuous.comp_continuousOn (hcu n)
  have hUC : UniformCauchySeqOn Vs atTop (Icc a b) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hβt) (ε ^ 2 / 2) (by positivity)
    have hlt : ∀ m, N₀ ≤ m → β m < ε ^ 2 / 2 := fun m hm ↦ by
      have := hN₀ m hm
      rw [Real.dist_eq, sub_zero] at this
      exact (abs_lt.1 this).2
    refine ⟨N₀, fun m hm n hn t ht ↦ ?_⟩
    have hsq : dist (Vs m t) (Vs n t) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm]
      linarith [hkey' m n t ht, hlt m hm, hlt n hn]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have hlim : ∀ t ∈ Icc a b, ∃ l, Tendsto (fun n ↦ Vs n t) atTop (𝓝 l) := fun t ht ↦
    cauchySeq_tendsto_of_complete (hUC.cauchySeq ht)
  obtain ⟨ũ, hũdef⟩ : ∃ ũ : ℝ → H, ∀ t, ũ t = limUnder atTop (fun n ↦ Vs n t) :=
    ⟨_, fun _ ↦ rfl⟩
  have hũt : ∀ t ∈ Icc a b, Tendsto (fun n ↦ Vs n t) atTop (𝓝 (ũ t)) := fun t ht ↦ by
    rw [hũdef]; exact tendsto_nhds_limUnder (hlim t ht)
  have hunif : TendstoUniformlyOn Vs ũ atTop (Icc a b) :=
    hUC.tendstoUniformlyOn_of_tendsto hũt
  /- A subsequence along which `uₙ → u` and `wₙ → w` a.e. on `(a, b)`. -/
  have hTMu : TendstoInMeasure μ un atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hdconv1
  have hTMw : TendstoInMeasure μ wn atTop w :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hzconv1
  obtain ⟨ns₁, hns₁, hae₁⟩ := hTMu.exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂, hae₂⟩ := (hTMw.comp hns₁.tendsto_atTop).exists_seq_tendsto_ae
  set ns : ℕ → ℕ := fun k ↦ ns₁ (ns₂ k) with hns
  have hnst : Tendsto ns atTop atTop := hns₁.tendsto_atTop.comp hns₂.tendsto_atTop
  have haeu : ∀ᵐ τ ∂μ, Tendsto (fun k ↦ (un (ns k) - u) τ) atTop (𝓝 0) :=
    hae₁.mono fun τ hτ ↦ by
      simpa using ((hτ.comp hns₂.tendsto_atTop).sub_const (u τ))
  have haew : ∀ᵐ τ ∂μ, Tendsto (fun k ↦ (wn (ns k) - w) τ) atTop (𝓝 0) :=
    hae₂.mono fun τ hτ ↦ by simpa using hτ.sub_const (w τ)
  refine ⟨ũ, hunif.continuousOn (Eventually.of_forall hVcont).frequently, ?_, ?_⟩
  · /- Step 7: `ũ = ι ∘ u` a.e. on `(a, b)`, along the a.e. convergent subsequence. -/
    filter_upwards [hae₁, ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact tendsto_nhds_unique ((hũt t (Ioo_subset_Icc_self htI)).comp hns₁.tendsto_atTop)
      ((G.ι.continuous.tendsto _).comp ht)
  · /- Step 8: the energy identity, as the limit of the energy identities of the `uₙ`. -/
    intro s hs t ht
    have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
    have hwuI : IntegrableOn (fun τ ↦ w τ (u τ)) (Ioo a b) :=
      (hHi h.memLp_deriv h.memLp).mono'
        ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂
        h.memLp_deriv.aestronglyMeasurable
          h.memLp.aestronglyMeasurable) (Eventually.of_forall fun τ ↦ (w τ).le_opNorm (u τ))
    have hwuI' : IntervalIntegrable (fun τ ↦ w τ (u τ)) volume s t := by
      refine (IntegrableOn.mono_set ?_ (uIcc_subset_Icc hs ht)).intervalIntegrable
      rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
      exact hwuI
    set I₁ : ℕ → ℝ := fun n ↦ ∫ τ in Ioo a b, ‖(wn n - w) τ‖ * ‖(un n - u) τ‖ with hI₁
    set I₂ : ℕ → ℝ := fun n ↦ ∫ τ in Ioo a b, ‖(wn n - w) τ‖ * ‖u τ‖ with hI₂
    set I₃ : ℕ → ℝ := fun n ↦ ∫ τ in Ioo a b, ‖(un n - u) τ‖ * ‖w τ‖ with hI₃
    have hbd : ∀ n, |(∫ τ in s..t, wn n τ (un n τ)) - ∫ τ in s..t, w τ (u τ)| ≤
        I₁ n + I₂ n + I₃ n := by
      intro n
      have hcI : IntervalIntegrable (fun τ ↦ wn n τ (un n τ)) volume s t :=
        (((hcw n).mono hsub).clm_apply ((hcu n).mono hsub)).intervalIntegrable
      have i1 := hHi (hZ n) (hD n)
      have i2 := hHi (hZ n) h.memLp
      have i3 : IntegrableOn (fun τ ↦ ‖(un n - u) τ‖ * ‖w τ‖) (Ioo a b) :=
        (hHi h.memLp_deriv (hD n)).congr (Eventually.of_forall fun τ ↦ mul_comm _ _)
      exact abs_integral_pairing_sub_le hcI hwuI' i1 i2 i3 hs ht
    have hI₁t : Tendsto I₁ atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ setIntegral_nonneg measurableSet_Ioo fun τ _ ↦ by positivity)
        (fun n ↦ (hH n n).trans (show e n * d n ≤ γ n / 2 by linarith [hγ n n])) ?_
      simpa using hγt.div_const 2
    have hI₂t : Tendsto (fun k ↦ I₂ (ns k)) atTop (𝓝 0) :=
      tendsto_integral_norm_mul_norm h.memLp (fun k ↦ hZ (ns k)) haew (fun k ↦ heB (ns k))
        fun hq ↦ (hzconv hq).comp hnst
    have hI₃t : Tendsto (fun k ↦ I₃ (ns k)) atTop (𝓝 0) :=
      tendsto_integral_norm_mul_norm (p := q) (q := p) h.memLp_deriv (fun k ↦ hD (ns k)) haeu
        (fun k ↦ hdB (ns k)) fun hp ↦ (hdconv hp).comp hnst
    have hIn : Tendsto (fun k ↦ ∫ τ in s..t, wn (ns k) τ (un (ns k) τ)) atTop
        (𝓝 (∫ τ in s..t, w τ (u τ))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hbd (ns k)).trans_eq' ?_) ?_
      · exact Real.norm_eq_abs _
      · simpa using ((hI₁t.comp hnst).add hI₂t).add hI₃t
    have hL : Tendsto (fun k ↦ ‖Vs (ns k) t‖ ^ 2) atTop (𝓝 (‖ũ t‖ ^ 2)) :=
      (((hũt t ht).comp hnst).norm).pow 2
    have hRt : Tendsto (fun k ↦ ‖Vs (ns k) s‖ ^ 2 + 2 * ∫ τ in s..t, wn (ns k) τ (un (ns k) τ))
        atTop (𝓝 (‖ũ s‖ ^ 2 + 2 * ∫ τ in s..t, w τ (u τ))) :=
      ((((hũt s hs).comp hnst).norm).pow 2).add (hIn.const_mul 2)
    refine tendsto_nhds_unique hL (hRt.congr fun k ↦ ?_)
    have := hE1 (ns k) s hs t ht
    simp only [hVs]
    linarith

/-! ### The continuous representative in `H` -/

variable (G) in
/-- The **continuous representative in `H`** of `ι ∘ u` on `[a, b]`: a function continuous on
`[a, b]` that agrees a.e. on `(a, b)` with `t ↦ ι (u t)`, if one exists, and `0` otherwise. Such a
function is unique on `[a, b]` (`GelfandTriple.eqOn_continuousRep`); under the hypotheses of the
Lions–Magenes theorem it exists (`MemW.continuousOn_continuousRep`, `MemW.continuousRep_ae_eq`). -/
def continuousRep (a b : ℝ) (u : ℝ → V) : ℝ → H :=
  open Classical in
  if h : ∃ ũ : ℝ → H, ContinuousOn ũ (Icc a b) ∧
      ũ =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ G.ι (u t)) then h.choose else 0

/-- If `ũ` is continuous on `Icc a b`, then `G.continuousRep a b u` is continuous on `Icc a b` and
`G.continuousRep a b u` agrees with the map `fun t ↦ G.ι (u t)` almost everywhere with respect to
`volume.restrict (Ioo a b)`. -/
theorem continuousRep_spec {ũ : ℝ → H} (hc : ContinuousOn ũ (Icc a b))
    (hae : ũ =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ G.ι (u t))) :
    ContinuousOn (G.continuousRep a b u) (Icc a b) ∧
      G.continuousRep a b u =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ G.ι (u t)) := by
  have hex : ∃ ũ : ℝ → H, ContinuousOn ũ (Icc a b) ∧
      ũ =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ G.ι (u t)) := ⟨ũ, hc, hae⟩
  rw [continuousRep, dite_eq_left hex]
  exact hex.choose_spec

/-- **Uniqueness of the continuous representative**: a function continuous on `[a, b]` that agrees
a.e. on `(a, b)` with `ι ∘ u` is `G.continuousRep a b u` on `[a, b]`. -/
theorem eqOn_continuousRep (hab : a ≠ b) {ũ : ℝ → H} (hc : ContinuousOn ũ (Icc a b))
    (hae : ũ =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ G.ι (u t))) :
    EqOn (G.continuousRep a b u) ũ (Icc a b) :=
  eqOn_Icc_of_ae_eq hab (continuousRep_spec hc hae).1 hc
    ((continuousRep_spec hc hae).2.trans hae.symm)

/-- The continuous representative only depends on the a.e. class of `u` on `(a, b)`. -/
theorem continuousRep_congr_ae (hab : a < b) {u₁ u₂ : ℝ → V}
    (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) :
    EqOn (G.continuousRep a b u₁) (G.continuousRep a b u₂) (Icc a b) := by
  have e : (fun t ↦ G.ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ G.ι (u₂ t)) :=
    h.fun_comp G.ι
  by_cases hex : ∃ ũ : ℝ → H, ContinuousOn ũ (Icc a b) ∧
      ũ =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ G.ι (u₁ t))
  · obtain ⟨ũ, hc, hae⟩ := hex
    exact (G.eqOn_continuousRep hab.ne hc hae).trans
      (G.eqOn_continuousRep hab.ne hc (hae.trans e)).symm
  · have hex' : ¬∃ ũ : ℝ → H, ContinuousOn ũ (Icc a b) ∧
        ũ =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ G.ι (u₂ t)) := fun ⟨ũ, hc, hae⟩ ↦
      hex ⟨ũ, hc, hae.trans e.symm⟩
    intro t _
    rw [continuousRep, dite_eq_right hex, continuousRep, dite_eq_right hex']

namespace MemW

variable [p.HolderConjugate q]

/-- **Lions–Magenes**: for `G.MemW a b p q u w`, `p, q` conjugate, the representative
`G.continuousRep a b u` is continuous on `[a, b]`. -/
theorem continuousOn_continuousRep (hab : a < b)
    (h : G.MemW a b p q u w) : ContinuousOn (G.continuousRep a b u) (Icc a b) := by
  obtain ⟨ũ, hc, hae, -⟩ := h.exists_continuousOn_norm_sq_eq hab
  exact (continuousRep_spec hc hae).1

/-- **Lions–Magenes**: `G.continuousRep a b u = ι ∘ u` a.e. on `(a, b)`. -/
theorem continuousRep_ae_eq (hab : a < b) (h : G.MemW a b p q u w) :
    G.continuousRep a b u =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ G.ι (u t)) := by
  obtain ⟨ũ, hc, hae, -⟩ := h.exists_continuousOn_norm_sq_eq hab
  exact (continuousRep_spec hc hae).2

/-- **The energy identity** (Lions–Magenes): for `G.MemW a b p q u w`, `p, q` conjugate, and
`s, t ∈ [a, b]`, `‖ũ t‖² = ‖ũ s‖² + 2 ∫_s^t ⟨w τ, u τ⟩ dτ`, with `ũ = G.continuousRep a b u`. -/
theorem norm_continuousRep_sq_eq (hab : a < b)
    (h : G.MemW a b p q u w) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖G.continuousRep a b u t‖ ^ 2 =
      ‖G.continuousRep a b u s‖ ^ 2 + 2 * ∫ τ in s..t, w τ (u τ) := by
  obtain ⟨ũ, hc, hae, hE⟩ := h.exists_continuousOn_norm_sq_eq hab
  have heq := G.eqOn_continuousRep hab.ne hc hae
  rw [heq ht, heq hs]
  exact hE s hs t ht

/-- The pairing `t ↦ ⟨w t, u t⟩` is integrable on `(a, b)` for `u ∈ Lᵖ(V)`, `w ∈ L^q(V')`,
`p, q` conjugate. -/
theorem integrableOn_apply (h : G.MemW a b p q u w) :
    IntegrableOn (fun τ ↦ w τ (u τ)) (Ioo a b) :=
  (h.memLp_deriv.norm.integrable_mul h.memLp.norm).mono'
    ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂
    h.memLp_deriv.aestronglyMeasurable
      h.memLp.aestronglyMeasurable) (Eventually.of_forall fun τ ↦ (w τ).le_opNorm (u τ))

/-- **The `sup` bound** of the Lions–Magenes theorem: for `t ∈ [a, b]`,
`‖ũ t‖² ≤ (‖ι‖ (b - a)^{-1/p} ‖u‖_{Lᵖ(V)})² + 2 ‖w‖_{L^q(V')} ‖u‖_{Lᵖ(V)}`, with
`ũ = G.continuousRep a b u`. In particular
`sup_{[a, b]} ‖ũ‖ ≤ C (‖u‖_{Lᵖ(V)} + ‖w‖_{L^q(V')})`. -/
theorem norm_continuousRep_sq_le (hab : a < b) (h : G.MemW a b p q u w) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖G.continuousRep a b u t‖ ^ 2 ≤
      (‖G.ι‖ * (b - a) ^ (-p.toReal⁻¹) * (eLpNorm u p (volume.restrict (Ioo a b))).toReal) ^ 2 +
        2 * ((eLpNorm w q (volume.restrict (Ioo a b))).toReal *
          (eLpNorm u p (volume.restrict (Ioo a b))).toReal) := by
  have hp1 : 1 ≤ p := ENNReal.HolderTriple.le p q 1
  have hpos : 0 < b - a := sub_pos.2 hab
  set ũ := G.continuousRep a b u
  have hc := h.continuousOn_continuousRep hab
  have hae := h.continuousRep_ae_eq hab
  have hI : Integrable (fun τ ↦ ‖w τ‖ * ‖u τ‖) (volume.restrict (Ioo a b)) :=
    h.memLp_deriv.norm.integrable_mul h.memLp.norm
  have hũI : IntegrableOn (fun τ ↦ ‖ũ τ‖) (Ioo a b) :=
    (hc.norm.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hsq := sq_le_sq_average_add hab hũI (fun _ _ ↦ norm_nonneg _) (x := ‖ũ t‖)
    (K := 2 * ∫ τ in Ioo a b, ‖w τ‖ * ‖u τ‖) fun s hs ↦ by
      have h1 := h.norm_continuousRep_sq_eq hab (Ioo_subset_Icc_self hs) ht
      have h2 := abs_intervalIntegral_le_setIntegral (g := fun τ ↦ w τ (u τ)) hI
        (Eventually.of_forall fun τ ↦ by
          rw [← Real.norm_eq_abs]; exact (w τ).le_opNorm (u τ)) (Ioo_subset_Icc_self hs) ht
      have h3 := le_abs_self (∫ τ in s..t, w τ (u τ))
      linarith
  have hint : ∫ τ in Ioo a b, ‖ũ τ‖ ≤
      ‖G.ι‖ * ((b - a) ^ (1 - p.toReal⁻¹) * (eLpNorm u p (volume.restrict (Ioo a b))).toReal) := by
    calc ∫ τ in Ioo a b, ‖ũ τ‖ = ∫ τ in Ioo a b, ‖G.ι (u τ)‖ :=
          integral_congr_ae (hae.mono fun τ hτ ↦ by simp only [ũ] at hτ ⊢; rw [hτ])
      _ ≤ ∫ τ in Ioo a b, ‖G.ι‖ * ‖u τ‖ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((h.memLp.integrable hp1).norm.const_mul _)
            (Eventually.of_forall fun τ ↦ G.ι.le_opNorm (u τ))
      _ = ‖G.ι‖ * ∫ τ in Ioo a b, ‖u τ‖ := integral_const_mul _ _
      _ ≤ _ := by gcongr; exact setIntegral_norm_le_eLpNorm hab.le hp1 h.memLp
  have hav0 : 0 ≤ (b - a)⁻¹ * ∫ τ in Ioo a b, ‖ũ τ‖ :=
    mul_nonneg (inv_nonneg.2 hpos.le) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      norm_nonneg _)
  have hav : (b - a)⁻¹ * ∫ τ in Ioo a b, ‖ũ τ‖ ≤
      ‖G.ι‖ * (b - a) ^ (-p.toReal⁻¹) * (eLpNorm u p (volume.restrict (Ioo a b))).toReal := by
    have e : (b - a)⁻¹ * (b - a) ^ (1 - p.toReal⁻¹) = (b - a) ^ (-p.toReal⁻¹) := by
      rw [Real.rpow_sub hpos, Real.rpow_one, Real.rpow_neg hpos.le]
      field_simp
    calc (b - a)⁻¹ * ∫ τ in Ioo a b, ‖ũ τ‖
        ≤ (b - a)⁻¹ * (‖G.ι‖ * ((b - a) ^ (1 - p.toReal⁻¹) *
            (eLpNorm u p (volume.restrict (Ioo a b))).toReal)) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hpos.le)
      _ = _ := by rw [← e]; ring
  have hH := integral_norm_mul_norm_le h.memLp_deriv h.memLp
  calc ‖ũ t‖ ^ 2 ≤ ((b - a)⁻¹ * ∫ τ in Ioo a b, ‖ũ τ‖) ^ 2 +
        2 * ∫ τ in Ioo a b, ‖w τ‖ * ‖u τ‖ := hsq
    _ ≤ _ := by gcongr

end MemW

end GelfandTriple

end PDEResLib
