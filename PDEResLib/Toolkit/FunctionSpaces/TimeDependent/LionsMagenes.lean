import PDEResLib.Toolkit.Calculus.Differentiation.HolderLimits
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
  (`HasWeakLineDeriv.clm_fderiv_normed_convolution_eq`). The `C¹` energy identity and Hölder's
  inequality give, for all `s, t ∈ [a, b]`,
  `‖ι (uₙ - uₘ)(t)‖² ≤ ‖ι (uₙ - uₘ)(s)‖² + 2 ‖wₙ - wₘ‖_{L^q} ‖uₙ - uₘ‖_{Lᵖ}`. With `s` a point where
  `uₙ(s) → u(s)`, `ι ∘ uₙ` converges uniformly on `[a, b]`; the limit is `ι ∘ u` a.e. and inherits
  the energy identity.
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

/-- **Mollifications of an extension**: if `f ∈ L^s(Ω)` agrees with `g` on `[a, b] ⊆ Ω`, then
`φₙ ⋆ f → g` in measure on `(a, b)`, and in `L^s(a, b)` if `s < ∞`, and `φₙ ⋆ f` is bounded in
`L^s(a, b)`. -/
private theorem tendsto_normed_convolution_of_eqOn {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {Ω : Opens ℝ}
    [IsFiniteMeasure (volume.restrict (Ω : Set ℝ))]
    {φ : ℕ → ContDiffBump (0 : ℝ)} (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    (hK : ∀ n, Icc a b ⊆ shrinkOpens Ω (φ n).rOut) (hΩ : Icc a b ⊆ Ω) {s : ℝ≥0∞} (hs : 1 ≤ s)
    {f g : ℝ → X} (hf : MemLp f s (volume.restrict Ω)) (hfg : EqOn f g (Icc a b)) :
    let v := fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
    TendstoInMeasure (volume.restrict (Ioo a b)) v atTop g ∧
      (s ≠ ⊤ → Tendsto (fun n ↦ eLpNorm (v n - g) s (volume.restrict (Ioo a b))) atTop (𝓝 0)) ∧
      ∃ D, ∀ n, (eLpNorm (v n - g) s (volume.restrict (Ioo a b))).toReal ≤ D := by
  intro v
  have hae : f =ᵐ[volume.restrict (Ioo a b)] g :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hfg (Ioo_subset_Icc_self ht)
  have hsub (n : ℕ) (r : ℝ≥0∞) : eLpNorm (v n - f) r (volume.restrict (Ioo a b)) =
      eLpNorm (v n - g) r (volume.restrict (Ioo a b)) := eLpNorm_congr_ae (.sub .rfl hae)
  have hconv (r : ℝ≥0∞) (hr : 1 ≤ r) (hr' : r ≠ ⊤) (hf : MemLp f r (volume.restrict Ω)) :
      Tendsto (fun n ↦ eLpNorm (v n - g) r (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
    simp_rw [← hsub, restrict_Ioo_eq_restrict_Icc]
    exact tendsto_eLpNorm_restrict_normed_convolution_sub isCompact_Icc hΩ hφ hr hr' hf
  refine ⟨tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hconv 1 le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 (hf.integrable hs))), fun hs' ↦ hconv s hs hs' hf,
    _, fun n ↦ ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hf.eLpNorm_ne_top⟩)
      (((hsub n s).symm.le.trans (eLpNorm_sub_le hs)).trans (add_le_add
        (eLpNorm_restrict_normed_convolution_le (φ n) measurableSet_Ioo
          (Ioo_subset_Icc_self.trans (hK n)) hs hf.aestronglyMeasurable)
        (eLpNorm_mono_measure _ (Measure.restrict_mono (Ioo_subset_Icc_self.trans hΩ) le_rfl))))⟩

/-- **Smooth approximations** of `u` and of its derivative `w` on `[a, b]`: mollifications of the
reflected extensions. They converge a.e. on `(a, b)` and in `Lᵖ(a, b; V)` and `L^q(a, b; V')` if the
exponent is finite, and are bounded in these spaces. -/
private theorem MemW.exists_smooth_approx [p.HolderConjugate q] (hab : a < b)
    (h : G.MemW a b p q u w) :
    ∃ (un un' : ℕ → ℝ → V) (wn : ℕ → ℝ → StrongDual ℝ V) (Du Dw : ℝ),
      (∀ n, ∀ t ∈ Icc a b, HasDerivAt (un n) (un' n t) t) ∧
      (∀ n, ContinuousOn (un' n) (Icc a b)) ∧ (∀ n, ∀ t ∈ Icc a b, G.jι (un' n t) = wn n t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ un n t) atTop (𝓝 (u t))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ wn n t) atTop (𝓝 (w t))) ∧
      (p ≠ ⊤ → Tendsto (fun n ↦ eLpNorm (un n - u) p (volume.restrict (Ioo a b))) atTop (𝓝 0)) ∧
      (q ≠ ⊤ → Tendsto (fun n ↦ eLpNorm (wn n - w) q (volume.restrict (Ioo a b))) atTop (𝓝 0)) ∧
      (∀ n, (eLpNorm (un n - u) p (volume.restrict (Ioo a b))).toReal ≤ Du) ∧
      ∀ n, (eLpNorm (wn n - w) q (volume.restrict (Ioo a b))).toReal ≤ Dw := by
  have hp1 : 1 ≤ p := ENNReal.HolderTriple.le p q 1
  have hq1 : 1 ≤ q := ENNReal.HolderTriple.le q p 1
  have hR := h.comp_reflect hab hq1
  set Ω : Opens ℝ := ⟨Ioo (2 * a - b) (2 * b - a), isOpen_Ioo⟩
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set ℝ)) :=
    inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioo _ _)))
  have hubL : LocallyIntegrableOn (fun t ↦ u (reflect a b t)) Ω :=
    IntegrableOn.locallyIntegrableOn (hR.memLp.integrable hp1)
  -- mollifiers of radius `rₙ < b - a`
  obtain ⟨r, -, hr, hrt⟩ := exists_seq_strictAnti_tendsto' (sub_pos.2 hab)
  let φ (n : ℕ) : ContDiffBump (0 : ℝ) := bumpOfRadius ℝ (r n)
  have hφr (n : ℕ) : (φ n).rOut = r n := bumpOfRadius_rOut (hr n).1
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by simpa only [hφr] using hrt
  have hK (n : ℕ) : Icc a b ⊆ shrinkOpens Ω (φ n).rOut := fun t ht ↦ by
    rw [SetLike.mem_coe, mem_shrinkOpens, hφr, Real.closedBall_eq_Icc]
    exact fun x hx ↦ ⟨by linarith [hx.1, ht.1, (hr n).2], by linarith [hx.2, ht.2, (hr n).2]⟩
  obtain ⟨hmu, hcu, Du, hDu⟩ := tendsto_normed_convolution_of_eqOn hφ hK
    (Icc_subset_Ioo_reflect hab) hp1 hR.memLp fun t ht ↦ by rw [reflect_of_mem_Icc ht]
  obtain ⟨hmw, hcw, Dw, hDw⟩ := tendsto_normed_convolution_of_eqOn (g := w) hφ hK
    (Icc_subset_Ioo_reflect hab) hq1 hR.memLp_deriv fun t ht ↦ by
      rw [reflect_of_mem_Icc ht, reflectSign_of_mem_Icc ht, one_smul]
  -- a common subsequence which converges almost everywhere
  obtain ⟨n₁, hn₁, hae₁⟩ := hmu.exists_seq_tendsto_ae
  obtain ⟨n₂, hn₂, hae₂⟩ := (hmw.comp hn₁.tendsto_atTop).exists_seq_tendsto_ae
  have hn := hn₁.tendsto_atTop.comp hn₂.tendsto_atTop
  have hcd (n : ℕ) := contDiffOn_normed_convolution (φ n) hubL
  have hS (n : ℕ) := (shrinkOpens Ω (φ n).rOut).isOpen
  exact ⟨_, fun k t ↦ fderiv ℝ _ t 1, _, Du, Dw,
    fun k t ht ↦ (((hcd (n₁ (n₂ k))).differentiableOn (by simp)).differentiableAt
      ((hS _).mem_nhds (hK _ ht))).hasFDerivAt.hasDerivAt,
    fun k ↦ (((hcd _).continuousOn_fderiv_of_isOpen (hS _) (by simp)).clm_apply
      continuousOn_const).mono (hK _),
    fun k t ht ↦ hR.hasWeakLineDeriv.clm_fderiv_normed_convolution_eq hubL _ (hK _ ht),
    hae₁.mono fun t ht ↦ ht.comp hn₂.tendsto_atTop, hae₂, fun hp ↦ (hcu hp).comp hn,
    fun hq ↦ (hcw hq).comp hn, fun k ↦ hDu _, fun k ↦ hDw _⟩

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

/-- The pairing `t ↦ ⟨w t, u t⟩` is integrable on `(a, b)` for `u ∈ Lᵖ(V)`, `w ∈ L^q(V')`,
`p, q` conjugate. -/
theorem MemW.integrableOn_apply [p.HolderConjugate q] (h : G.MemW a b p q u w) :
    IntegrableOn (fun τ ↦ w τ (u τ)) (Ioo a b) :=
  (h.memLp_deriv.norm.integrable_mul h.memLp.norm).mono'
    ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂
    h.memLp_deriv.aestronglyMeasurable
      h.memLp.aestronglyMeasurable) (Eventually.of_forall fun τ ↦ (w τ).le_opNorm (u τ))

/-- The energy identity on `[a, b]` with the derivative written in the dual space: if `v` has the
continuous derivative `v'` and `jι ∘ v' = z`, then `‖ι v t‖² - ‖ι v s‖² = 2 ∫_s^t ⟨z τ, v τ⟩`. -/
private theorem norm_sq_ι_sub_eq_integral_of_jι {v v' : ℝ → V} {z : ℝ → StrongDual ℝ V}
    (hd : ∀ τ ∈ Icc a b, HasDerivAt v (v' τ) τ) (hc : ContinuousOn v' (Icc a b))
    (hz : ∀ τ ∈ Icc a b, G.jι (v' τ) = z τ) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖G.ι (v t)‖ ^ 2 - ‖G.ι (v s)‖ ^ 2 = 2 * ∫ τ in s..t, z τ (v τ) := by
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  rw [G.norm_sq_ι_sub_eq_integral (fun τ hτ ↦ hd τ (hsub hτ)) (hc.mono hsub)]
  exact congrArg (2 * ·) (intervalIntegral.integral_congr fun τ hτ ↦ by
    simp only [hz τ (hsub hτ)])

/-- If `e`, `d ≥ 0` are bounded sequences and one of them tends to `0`, then
`(eₙ + eₘ) (dₙ + dₘ) ≤ γₙ + γₘ` with a sequence `γ → 0`. -/
private theorem exists_tendsto_zero_mul_add_le {e d : ℕ → ℝ} (he : ∀ n, 0 ≤ e n)
    (hd : ∀ n, 0 ≤ d n) {A B : ℝ} (heA : ∀ n, e n ≤ A) (hdB : ∀ n, d n ≤ B)
    (h : Tendsto e atTop (𝓝 0) ∨ Tendsto d atTop (𝓝 0)) :
    ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧ ∀ n m, (e n + e m) * (d n + d m) ≤ γ n + γ m := by
  rcases h with h | h
  · refine ⟨fun n ↦ 2 * B * e n, by simpa using h.const_mul (2 * B), fun n m ↦ ?_⟩
    linarith [mul_le_mul_of_nonneg_left (add_le_add (hdB n) (hdB m)) (add_nonneg (he n) (he m))]
  · refine ⟨fun n ↦ 2 * A * d n, by simpa using h.const_mul (2 * A), fun n m ↦ ?_⟩
    linarith [mul_le_mul_of_nonneg_right (add_le_add (heA n) (heA m)) (add_nonneg (hd n) (hd m))]

/-- The triangle inequality for the distances of `f` and `g` to `h` in `Lˢ`, as real numbers. -/
private theorem toReal_eLpNorm_sub_le {X : Type*} [NormedAddCommGroup X] {μ : Measure ℝ}
    {s : ℝ≥0∞} (hs : 1 ≤ s) {f g h : ℝ → X} (hf : MemLp (f - h) s μ) (hg : MemLp (g - h) s μ) :
    (eLpNorm (f - g) s μ).toReal ≤ (eLpNorm (f - h) s μ).toReal + (eLpNorm (g - h) s μ).toReal := by
  refine ENNReal.toReal_le_add ?_ hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  simpa using eLpNorm_sub_le (f := f - h) (g := g - h) (μ := μ) hs

/-- Convergence of the pairings `∫ₛᵗ ⟨wₙ, uₙ⟩` if `uₙ → u` and `wₙ → w` almost everywhere, the
distances in `Lᵖ` and `L^q` are bounded, tend to zero for finite exponents, and have products that
tend to zero. -/
private theorem MemW.tendsto_intervalIntegral_pairing [p.HolderConjugate q]
    (h : G.MemW a b p q u w) {un : ℕ → ℝ → V} {wn : ℕ → ℝ → StrongDual ℝ V} {γ : ℕ → ℝ} {Du Dw : ℝ}
    (hcu : ∀ n, ContinuousOn (un n) (Icc a b)) (hcw : ∀ n, ContinuousOn (wn n) (Icc a b))
    (hZ : ∀ n, MemLp (wn n - w) q (volume.restrict (Ioo a b)))
    (hD : ∀ n, MemLp (un n - u) p (volume.restrict (Ioo a b))) (hγt : Tendsto γ atTop (𝓝 0))
    (hγ : ∀ n, (eLpNorm (wn n - w) q (volume.restrict (Ioo a b))).toReal *
      (eLpNorm (un n - u) p (volume.restrict (Ioo a b))).toReal ≤ γ n / 2)
    (haeu : ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ un n t) atTop (𝓝 (u t)))
    (haew : ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ wn n t) atTop (𝓝 (w t)))
    (hdB : ∀ n, (eLpNorm (un n - u) p (volume.restrict (Ioo a b))).toReal ≤ Du)
    (heB : ∀ n, (eLpNorm (wn n - w) q (volume.restrict (Ioo a b))).toReal ≤ Dw)
    (hdconv : p ≠ ⊤ →
      Tendsto (fun n ↦ eLpNorm (un n - u) p (volume.restrict (Ioo a b))) atTop (𝓝 0))
    (hzconv : q ≠ ⊤ →
      Tendsto (fun n ↦ eLpNorm (wn n - w) q (volume.restrict (Ioo a b))) atTop (𝓝 0))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Tendsto (fun n ↦ ∫ τ in s..t, wn n τ (un n τ)) atTop (𝓝 (∫ τ in s..t, w τ (u τ))) := by
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hHi {f : ℝ → StrongDual ℝ V} {g : ℝ → V} (hf : MemLp f q (volume.restrict (Ioo a b)))
      (hg : MemLp g p (volume.restrict (Ioo a b))) :
      IntegrableOn (fun τ ↦ ‖f τ‖ * ‖g τ‖) (Ioo a b) := hf.norm.integrable_mul hg.norm
  have hwuI : IntervalIntegrable (fun τ ↦ w τ (u τ)) volume s t := by
    refine (IntegrableOn.mono_set ?_ hsub).intervalIntegrable
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact h.integrableOn_apply
  have hI₁ : Tendsto (fun n ↦ ∫ τ, ‖(wn n - w) τ‖ * ‖(un n - u) τ‖ ∂volume.restrict (Ioo a b))
      atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ integral_nonneg fun τ ↦ by positivity)
      (fun n ↦ (integral_norm_mul_norm_le (hZ n) (hD n)).trans (hγ n))
      (by simpa using hγt.div_const 2)
  have hI₂ := tendsto_integral_norm_mul_norm h.memLp hZ
    (haew.mono fun τ hτ ↦ by simpa using hτ.sub_const (w τ)) heB hzconv
  have hI₃ := tendsto_integral_norm_mul_norm (p := q) (q := p) h.memLp_deriv hD
    (haeu.mono fun τ hτ ↦ by simpa using hτ.sub_const (u τ)) hdB hdconv
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦
      abs_integral_pairing_sub_le (((hcw n).mono hsub).clm_apply
        ((hcu n).mono hsub)).intervalIntegrable hwuI (hHi (hZ n) (hD n)) (hHi (hZ n) h.memLp)
        ((hHi h.memLp_deriv (hD n)).congr (.of_forall fun τ ↦ mul_comm _ _)) hs ht)
      (by simpa using (hI₁.add hI₂).add hI₃))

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
  obtain ⟨un, un', wn, Du, Dw, hdu, hcu', hjw, haeu, haew, hdconv, hzconv, hdB, heB⟩ :=
    h.exists_smooth_approx hab
  have hcu (n : ℕ) : ContinuousOn (un n) (Icc a b) := fun t ht ↦
    (hdu n t ht).continuousAt.continuousWithinAt
  have hcw (n : ℕ) : ContinuousOn (wn n) (Icc a b) :=
    (G.jι.continuous.comp_continuousOn (hcu' n)).congr fun t ht ↦ (hjw n t ht).symm
  set μ : Measure ℝ := volume.restrict (Ioo a b) with hμ
  have hD (n : ℕ) : MemLp (un n - u) p μ := (memLp_of_continuousOn_Icc (hcu n)).sub h.memLp
  have hZ (n : ℕ) : MemLp (wn n - w) q μ := (memLp_of_continuousOn_Icc (hcw n)).sub h.memLp_deriv
  have hHi {f : ℝ → StrongDual ℝ V} {g : ℝ → V} (hf : MemLp f q μ) (hg : MemLp g p μ) :
      IntegrableOn (fun τ ↦ ‖f τ‖ * ‖g τ‖) (Ioo a b) := hf.norm.integrable_mul hg.norm
  set d : ℕ → ℝ := fun n ↦ (eLpNorm (un n - u) p μ).toReal
  set e : ℕ → ℝ := fun n ↦ (eLpNorm (wn n - w) q μ).toReal
  have hd0 (n : ℕ) : 0 ≤ d n := ENNReal.toReal_nonneg
  have he0 (n : ℕ) : 0 ≤ e n := ENNReal.toReal_nonneg
  -- one of `d`, `e` tends to `0` (the one with finite exponent), the other one is bounded
  obtain ⟨γ, hγt, hγ⟩ : ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
      ∀ n m, (e n + e m) * (d n + d m) ≤ γ n + γ m := by
    have hpq : p ≠ ⊤ ∨ q ≠ ⊤ := by
      by_contra! hc
      simpa [hc.1, hc.2] using ENNReal.HolderConjugate.inv_add_inv_eq_one p q
    have h0 {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) :
        Tendsto (fun n ↦ (f n).toReal) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf
    exact exists_tendsto_zero_mul_add_le he0 hd0 heB hdB
      (hpq.symm.imp (fun hq ↦ h0 (hzconv hq)) fun hp ↦ h0 (hdconv hp))
  /- The energy identity for `uₙ - uₘ` bounds `‖ι (uₙ - uₘ)(t)‖` by its value at any `s`. -/
  have hkey (n m : ℕ) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      ‖G.ι (un n t) - G.ι (un m t)‖ ^ 2 ≤
        ‖G.ι (un n s) - G.ι (un m s)‖ ^ 2 + 2 * (γ n + γ m) := by
    have hE := norm_sq_ι_sub_eq_integral_of_jι (G := G) (z := wn n - wn m)
      (fun τ hτ ↦ (hdu n τ hτ).sub (hdu m τ hτ)) ((hcu' n).sub (hcu' m))
      (fun τ hτ ↦ by simp [hjw n τ hτ, hjw m τ hτ]) hs ht
    have hu := (memLp_of_continuousOn_Icc (p := p) (hcu n)).sub (memLp_of_continuousOn_Icc (hcu m))
    have hw := (memLp_of_continuousOn_Icc (p := q) (hcw n)).sub (memLp_of_continuousOn_Icc (hcw m))
    have hi := (le_abs_self _).trans ((abs_intervalIntegral_le_setIntegral (hHi hw hu)
      (.of_forall fun τ ↦ ((wn n - wn m) τ).le_opNorm ((un n - un m) τ)) hs ht).trans
        ((integral_norm_mul_norm_le hw hu).trans (mul_le_mul
          (toReal_eLpNorm_sub_le hq1 (hZ n) (hZ m)) (toReal_eLpNorm_sub_le hp1 (hD n) (hD m))
          ENNReal.toReal_nonneg (add_nonneg (he0 n) (he0 m)))))
    simp only [Pi.sub_apply, map_sub] at hE hi
    linarith [hγ n m]
  /- With `s` a point where `uₙ(s) → u(s)`, the functions `ι ∘ uₙ` converge uniformly. -/
  have hμ0 : NeBot (ae μ) := ae_restrict_neBot.2 (by simpa using hab)
  obtain ⟨s₀, hs₀, hs₀I⟩ := (haeu.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hUC : UniformCauchySeqOn (fun n t ↦ G.ι (un n t)) atTop (Icc a b) := by
    have hι := (G.ι.continuous.tendsto _).comp hs₀
    have hβ : Tendsto (fun m : ℕ × ℕ ↦ ‖G.ι (un m.1 s₀) - G.ι (un m.2 s₀)‖ ^ 2 +
        2 * (γ m.1 + γ m.2)) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa using (((hι.comp tendsto_fst).sub (hι.comp tendsto_snd)).norm.pow 2).add
        (((hγt.comp tendsto_fst).add (hγt.comp tendsto_snd)).const_mul 2)
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
    filter_upwards [hβ.eventually_lt_const (pow_pos hε 2)] with m hm t ht
    refine hεU (lt_of_pow_lt_pow_left₀ 2 hε.le ?_)
    rw [dist_eq_norm]
    exact (hkey m.1 m.2 (Ioo_subset_Icc_self hs₀I) ht).trans_lt hm
  obtain ⟨ũ, hũ⟩ := hUC.exists_tendstoUniformlyOn
  have hũt (t : ℝ) (ht : t ∈ Icc a b) := hũ.tendsto_at ht
  refine ⟨ũ, hũ.continuousOn (.of_forall fun n ↦
    G.ι.continuous.comp_continuousOn (hcu n)), ?_, fun s hs t ht ↦ ?_⟩
  · filter_upwards [haeu, ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact tendsto_nhds_unique (hũt t (Ioo_subset_Icc_self htI)) ((G.ι.continuous.tendsto _).comp ht)
  /- The energy identity, as the limit of the energy identities of the `uₙ`. -/
  have hIn := h.tendsto_intervalIntegral_pairing hcu hcw hZ hD hγt (fun n ↦ by linarith [hγ n n])
    haeu haew hdB heB hdconv hzconv hs ht
  refine tendsto_nhds_unique ((hũt t ht).norm.pow 2)
    ((((hũt s hs).norm.pow 2).add (hIn.const_mul 2)).congr fun n ↦ ?_)
  linarith [norm_sq_ι_sub_eq_integral_of_jι (hdu n) (hcu' n) (hjw n) hs ht]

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
