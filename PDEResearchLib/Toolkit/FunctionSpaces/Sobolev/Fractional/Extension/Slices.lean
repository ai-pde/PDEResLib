import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Extension.HarmonicPrelim

/-!
# Half-line traces and the partial Fourier transform of `C¹_c` functions on `E ⊕ ℝ`

## The half-line trace inequality

For a compactly supported `C¹` function `g : ℝ → F` (`F` a real inner-product space, e.g. `ℂ`),
the half-line Gauss–Green identity

  `‖g(0)‖² = -∫₀^∞ (d/dt)‖g(t)‖² dt = -2 ∫₀^∞ ⟪g(t), g'(t)⟫ dt`

(`norm_sq_zero_eq_neg_intervalIntegral_inner`, on `[0, R]` with `g(R) = 0`) gives the
**trace inequalities**

* `norm_sq_zero_le_two_integral_Ioi`: `‖g(0)‖² ≤ 2 ∫₀^∞ ‖g‖ ‖g'‖`;
* `norm_sq_zero_le_integral_Ioi_div_add_mul`: `‖g(0)‖² ≤ ε⁻¹ ∫₀^∞ ‖g‖² + ε ∫₀^∞ ‖g'‖²`, `ε > 0`;
* `enorm_sq_zero_le_two_lintegral_Ioi`: `‖g(0)‖ₑ² ≤ 2 ∫⁻₀^∞ ‖g‖ₑ ‖g'‖ₑ`, and the Cauchy–Schwarz
  form `enorm_sq_zero_le_two_mul_sqrt_mul_sqrt`: `‖g(0)‖ₑ² ≤ 2 ‖g‖_{L²(0,∞)} ‖g'‖_{L²(0,∞)}`;
* `ofReal_mul_enorm_sq_zero_le_lintegral_Ioi`: `a ‖g(0)‖² ≤ ∫₀^∞ a² ‖g‖² + ‖g'‖²` for `a ≥ 0`.

The derivative may be given as a function `g'` with `HasDerivAt g (g' t) t`, which is convenient
when `g` is a parametric integral.

## Slices and the partial Fourier transform

Let `E` be a finite-dimensional real inner-product space with Lebesgue measure. For
`u : WithLp 2 (E × ℝ) → ℝ`, `partialFourier u ξ z = 𝓕_x[u(·, z)](ξ)` is the Fourier transform in
the horizontal variable and `vertDeriv u = ∂_z u`. For `u ∈ C¹_c`:

* `hasDerivAt_partialFourier`: `∂_z û = (∂_z u)^`;
* `fourier_fderiv_apply_slice`: `𝓕_x[∂_v u(·, z)] = dirDerivSymbol ξ v û (∂_z u)^`;
* `lintegral_enorm_fderiv_slice` (Plancherel slice by slice):
  `∫ ‖∇u(x, z)‖² dx = ∫ 4π²‖ξ‖² |û(ξ, z)|² + |∂_z û(ξ, z)|² dξ`;
* `lintegral_mul_enorm_partialFourier_zero_le` (**trace inequality**):
  `2π ∫ ‖ξ‖ |û(ξ, 0)|² dξ ≤ ∫_{z > 0} ‖∇u‖²`.
-/

open MeasureTheory FourierTransform Complex Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### The half-line trace inequality -/

section HalfLine

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A compactly supported function on `ℝ` vanishes beyond some `R > 0`. -/
private theorem exists_pos_forall_eq_zero {G : Type*} [NormedAddCommGroup G] {g : ℝ → G}
    (hgc : HasCompactSupport g) : ∃ R : ℝ, 0 < R ∧ ∀ t, R ≤ t → g t = 0 := by
  obtain ⟨r, hr⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 0 + 1, by positivity, fun t ht => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
  have := hr hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  linarith [le_max_left r 0, le_abs_self t]

/-- `‖g‖²` has compact support when `g` has. -/
private theorem hasCompactSupport_norm_sq {G : Type*} [NormedAddCommGroup G] {g : ℝ → G}
    (hgc : HasCompactSupport g) : HasCompactSupport (fun t => ‖g t‖ ^ 2) :=
  HasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) hgc.norm (by simp)

/-- The derivative of a compactly supported function has compact support. -/
private theorem hasCompactSupport_of_hasDerivAt {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g g' : ℝ → G} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hgc : HasCompactSupport g) : HasCompactSupport g' := by
  have : g' = deriv g := funext fun t => ((hg t).deriv).symm
  rw [this]; exact hgc.deriv

/-- **Half-line Gauss–Green identity**: if `g(R) = 0`, `g` has derivative `g'` on `[0, R]` and
`⟪g, g'⟫` is interval integrable, then `‖g(0)‖² = -∫₀^R 2⟪g(t), g'(t)⟫ dt`. -/
theorem norm_sq_zero_eq_neg_intervalIntegral_inner {g g' : ℝ → F} {R : ℝ}
    (hg : ∀ t ∈ uIcc 0 R, HasDerivAt g (g' t) t)
    (hint : IntervalIntegrable (fun t => 2 * ⟪g t, g' t⟫) volume 0 R) (hR : g R = 0) :
    ‖g 0‖ ^ 2 = -∫ t in (0 : ℝ)..R, 2 * ⟪g t, g' t⟫ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => (hg t ht).norm_sq) hint, hR,
    norm_zero]
  ring

/-- **Trace inequality**: `‖g(0)‖² ≤ 2 ∫₀^∞ ‖g(t)‖ ‖g'(t)‖ dt` for a compactly supported `C¹`
function `g` with derivative `g'`. -/
theorem norm_sq_zero_le_two_integral_Ioi {g g' : ℝ → F} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hgc : HasCompactSupport g) :
    ‖g 0‖ ^ 2 ≤ 2 * ∫ t in Ioi (0 : ℝ), ‖g t‖ * ‖g' t‖ := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_forall_eq_zero hgc
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hψc : Continuous fun t => ‖g t‖ * ‖g' t‖ := hcont.norm.mul hg'.norm
  have hψi : Integrable (fun t => ‖g t‖ * ‖g' t‖) :=
    hψc.integrable_of_hasCompactSupport hgc.norm.mul_right
  rw [norm_sq_zero_eq_neg_intervalIntegral_inner (fun t _ => hg t)
    ((continuous_const.mul (hcont.inner hg')).intervalIntegrable _ _) (hR R le_rfl)]
  have h1 : -∫ t in (0 : ℝ)..R, 2 * ⟪g t, g' t⟫ ≤ ∫ t in (0 : ℝ)..R, 2 * (‖g t‖ * ‖g' t‖) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on hRpos.le
    · exact ((continuous_const.mul (hcont.inner hg')).neg).intervalIntegrable _ _
    · exact (continuous_const.mul hψc).intervalIntegrable _ _
    · intro t _
      have := abs_real_inner_le_norm (g t) (g' t)
      have := neg_abs_le ⟪g t, g' t⟫
      nlinarith
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hRpos.le]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact setIntegral_mono_set hψi.integrableOn
    (Filter.Eventually.of_forall fun t => by positivity)
    (Filter.Eventually.of_forall fun t (ht : t ∈ Ioc 0 R) => ht.1)

/-- Young's inequality `2ab ≤ a²/ε + εb²` for `ε > 0`. -/
private theorem two_mul_mul_le_div_add_mul {ε a b : ℝ} (hε : 0 < ε) :
    2 * (a * b) ≤ a ^ 2 / ε + ε * b ^ 2 := by
  rw [div_add' _ _ _ hε.ne', le_div_iff₀ hε]
  nlinarith [sq_nonneg (a - ε * b)]

/-- **Trace inequality with a free parameter**: for `ε > 0`,
`‖g(0)‖² ≤ ε⁻¹ ∫₀^∞ ‖g‖² + ε ∫₀^∞ ‖g'‖²`. -/
theorem norm_sq_zero_le_integral_Ioi_div_add_mul {g g' : ℝ → F}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') (hgc : HasCompactSupport g) {ε : ℝ}
    (hε : 0 < ε) :
    ‖g 0‖ ^ 2 ≤ (∫ t in Ioi (0 : ℝ), ‖g t‖ ^ 2) / ε + ε * ∫ t in Ioi (0 : ℝ), ‖g' t‖ ^ 2 := by
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hi1 : Integrable (fun t => ‖g t‖ ^ 2) :=
    (hcont.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_norm_sq hgc)
  have hi2 : Integrable (fun t => ‖g' t‖ ^ 2) :=
    (hg'.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hasCompactSupport_of_hasDerivAt hg hgc))
  refine (norm_sq_zero_le_two_integral_Ioi hg hg' hgc).trans ?_
  calc 2 * ∫ t in Ioi (0 : ℝ), ‖g t‖ * ‖g' t‖
      = ∫ t in Ioi (0 : ℝ), 2 * (‖g t‖ * ‖g' t‖) := by rw [integral_const_mul]
    _ ≤ ∫ t in Ioi (0 : ℝ), (‖g t‖ ^ 2 / ε + ε * ‖g' t‖ ^ 2) := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
        · exact ((hi1.div_const ε).add (hi2.const_mul ε)).integrableOn
        · exact Filter.Eventually.of_forall fun t => two_mul_mul_le_div_add_mul hε
    _ = (∫ t in Ioi (0 : ℝ), ‖g t‖ ^ 2) / ε + ε * ∫ t in Ioi (0 : ℝ), ‖g' t‖ ^ 2 := by
        rw [integral_add (hi1.div_const ε).integrableOn (hi2.const_mul ε).integrableOn,
          integral_div, integral_const_mul]

/-- `‖g(0)‖² ≤ ∫₀^∞ ‖g‖² + ∫₀^∞ ‖g'‖²` for a compactly supported `C¹` function. -/
theorem norm_sq_zero_le_integral_Ioi_add {g g' : ℝ → F} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hgc : HasCompactSupport g) :
    ‖g 0‖ ^ 2 ≤ (∫ t in Ioi (0 : ℝ), ‖g t‖ ^ 2) + ∫ t in Ioi (0 : ℝ), ‖g' t‖ ^ 2 := by
  simpa using norm_sq_zero_le_integral_Ioi_div_add_mul hg hg' hgc one_pos

/-- **Trace inequality, lower-integral form**: `‖g(0)‖ₑ² ≤ 2 ∫⁻₀^∞ ‖g‖ₑ ‖g'‖ₑ`. -/
theorem enorm_sq_zero_le_two_lintegral_Ioi {g g' : ℝ → F} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hgc : HasCompactSupport g) :
    ‖g 0‖ₑ ^ 2 ≤ 2 * ∫⁻ t in Ioi (0 : ℝ), ‖g t‖ₑ * ‖g' t‖ₑ := by
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hψi : Integrable (fun t => ‖g t‖ * ‖g' t‖) :=
    (hcont.norm.mul hg'.norm).integrable_of_hasCompactSupport hgc.norm.mul_right
  have hl : ∫⁻ t in Ioi (0 : ℝ), ‖g t‖ₑ * ‖g' t‖ₑ =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), ‖g t‖ * ‖g' t‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hψi.integrableOn
      (Filter.Eventually.of_forall fun t => by positivity)]
    refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [hl, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (norm_sq_zero_le_two_integral_Ioi hg hg' hgc)

/-- **Trace inequality, Cauchy–Schwarz form**:
`‖g(0)‖ₑ² ≤ 2 (∫⁻₀^∞ ‖g‖ₑ²)^{1/2} (∫⁻₀^∞ ‖g'‖ₑ²)^{1/2}`. -/
theorem enorm_sq_zero_le_two_mul_sqrt_mul_sqrt {g g' : ℝ → F}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') (hgc : HasCompactSupport g) :
    ‖g 0‖ₑ ^ 2 ≤ 2 * ((∫⁻ t in Ioi (0 : ℝ), ‖g t‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
      (∫⁻ t in Ioi (0 : ℝ), ‖g' t‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  refine (enorm_sq_zero_le_two_lintegral_Ioi hg hg' hgc).trans ?_
  gcongr
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
    hcont.enorm.aemeasurable hg'.enorm.aemeasurable

/-- `‖g(0)‖² ≤ ∫₀^∞ ‖g‖² + ∫₀^∞ ‖g'‖²` for `g ∈ C¹_c`, with `g' = deriv g`. -/
theorem norm_sq_zero_le_integral_Ioi_add_of_contDiff {g : ℝ → F} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    ‖g 0‖ ^ 2 ≤ (∫ t in Ioi (0 : ℝ), ‖g t‖ ^ 2) + ∫ t in Ioi (0 : ℝ), ‖deriv g t‖ ^ 2 :=
  norm_sq_zero_le_integral_Ioi_add (fun t => (hg.differentiable one_ne_zero t).hasDerivAt)
    (hg.continuous_deriv le_rfl) hgc

/-- `‖g(0)‖ₑ² ≤ 2 ∫⁻₀^∞ ‖g‖ₑ ‖g'‖ₑ` for `g ∈ C¹_c`, with `g' = deriv g`. -/
theorem enorm_sq_zero_le_two_lintegral_Ioi_of_contDiff {g : ℝ → F} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    ‖g 0‖ₑ ^ 2 ≤ 2 * ∫⁻ t in Ioi (0 : ℝ), ‖g t‖ₑ * ‖deriv g t‖ₑ :=
  enorm_sq_zero_le_two_lintegral_Ioi (fun t => (hg.differentiable one_ne_zero t).hasDerivAt)
    (hg.continuous_deriv le_rfl) hgc

/-- **Weighted trace inequality**: for `g ∈ C¹_c(ℝ; F)` and `a ≥ 0`,
`a ‖g(0)‖² ≤ ∫₀^∞ a² ‖g‖² + ‖g'‖²`. -/
theorem ofReal_mul_enorm_sq_zero_le_lintegral_Ioi {g g' : ℝ → F}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') (hgc : HasCompactSupport g) {a : ℝ}
    (ha : 0 ≤ a) :
    ENNReal.ofReal a * ‖g 0‖ₑ ^ 2 ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (a ^ 2) * ‖g t‖ₑ ^ 2 + ‖g' t‖ₑ ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hi1 : Integrable fun t => ‖g t‖ ^ 2 :=
    (hcont.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_norm_sq hgc)
  have hi2 : Integrable fun t => ‖g' t‖ ^ 2 :=
    (hg'.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hasCompactSupport_of_hasDerivAt hg hgc))
  have h := norm_sq_zero_le_integral_Ioi_div_add_mul hg hg' hgc (inv_pos.mpr ha)
  have hR : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (a ^ 2) * ‖g t‖ₑ ^ 2 + ‖g' t‖ₑ ^ 2 =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), a ^ 2 * ‖g t‖ ^ 2 + ‖g' t‖ ^ 2) := by
    have hi3 : Integrable fun t => a ^ 2 * ‖g t‖ ^ 2 + ‖g' t‖ ^ 2 := (hi1.const_mul _).add hi2
    rw [ofReal_integral_eq_lintegral_ofReal hi3.integrableOn
      (Filter.Eventually.of_forall fun t => by positivity)]
    refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hR, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul ha.le,
    integral_add (hi1.const_mul _).integrableOn hi2.integrableOn, integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  calc a * ‖g 0‖ ^ 2
      ≤ a * ((∫ t in Ioi (0 : ℝ), ‖g t‖ ^ 2) / a⁻¹ +
          a⁻¹ * ∫ t in Ioi (0 : ℝ), ‖g' t‖ ^ 2) := mul_le_mul_of_nonneg_left h ha.le
    _ = _ := by field_simp

end HalfLine

/-! ### Slices of compactly supported functions on `E ⊕ ℝ` -/

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] {f : WithLp 2 (E × ℝ) → G}

omit [NormedSpace ℝ E] in
/-- A continuous compactly supported `f` on `E ⊕ ℝ` has slices bounded by `M 1_{‖x‖ ≤ R}`,
vanishing for `|z| ≥ R`, uniformly in `z`. -/
theorem exists_slice_bound (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ R M : ℝ, 0 < R ∧ ∀ x z, ‖f (WithLp.toLp 2 (x, z))‖ ≤
      (Metric.closedBall (0 : E) R).indicator (fun _ => M) x ∧
      (R ≤ |z| → f (WithLp.toLp 2 (x, z)) = 0) := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hfc.isCompact.isBounded
  have h0 : ∀ p, r < ‖p‖ → f p = 0 := fun p hp => by
    by_contra h
    have := hr (subset_tsupport f h)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  refine ⟨max r 0 + 1, M, by positivity, fun x z => ⟨?_, fun hz => h0 _ ?_⟩⟩
  · by_cases hx : x ∈ Metric.closedBall (0 : E) (max r 0 + 1)
    · rw [Set.indicator_of_mem hx]; exact hM _
    · rw [Set.indicator_of_notMem hx, h0, norm_zero]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact lt_of_lt_of_le (by linarith [le_max_left r 0]) (hx.le.trans
        (WithLp.norm_fst_le (β := ℝ) _ (WithLp.toLp 2 (x, z))))
  · have := WithLp.norm_snd_le (α := E) (β := ℝ) (WithLp.toLp 2 (x, z))
    have h2 : ‖(WithLp.toLp 2 (x, z) : WithLp 2 (E × ℝ)).snd‖ = |z| := rfl
    linarith [le_max_left r 0]

omit [NormedSpace ℝ E] in
/-- Slices `x ↦ f(x, z)` of compactly supported functions are compactly supported. -/
theorem hasCompactSupport_slice (hfc : HasCompactSupport f) (z : ℝ) :
    HasCompactSupport (fun x : E => f (WithLp.toLp 2 (x, z))) := by
  refine HasCompactSupport.intro (hfc.isCompact.image (f := fun p => (WithLp.ofLp p).1)
    (by fun_prop)) fun x hx => image_eq_zero_of_notMem_tsupport fun hp => hx ⟨_, hp, rfl⟩

/-- `z ↦ (x, z)` has derivative `(0, 1)`. -/
theorem hasDerivAt_toLp_snd (x : E) (z : ℝ) :
    HasDerivAt (fun t : ℝ => (WithLp.toLp 2 (x, t) : WithLp 2 (E × ℝ)))
      (WithLp.toLp 2 (0, 1)) z := by
  have h := ((hasDerivAt_id z).smul_const
    (WithLp.toLp 2 (0, 1) : WithLp 2 (E × ℝ))).const_add (WithLp.toLp 2 (x, 0))
  have e : (fun t : ℝ => (WithLp.toLp 2 (x, t) : WithLp 2 (E × ℝ))) =
      fun t => WithLp.toLp 2 (x, 0) + id t • WithLp.toLp 2 (0, 1) := by
    funext t
    rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
    simp
  rw [e]
  simpa using h

variable (E) in
/-- The horizontal inclusion `y ↦ (y, 0)` of `E` into `E ⊕ ℝ`. -/
def horizontalInclusion : E →L[ℝ] WithLp 2 (E × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ E ℝ

/-- `horizontalInclusion E y = (y, 0)`. -/
@[simp] theorem horizontalInclusion_apply (y : E) :
    horizontalInclusion E y = WithLp.toLp 2 (y, 0) := by
  simp [horizontalInclusion]

end Slice

/-! ### The partial Fourier transform -/

section PartialFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **partial Fourier transform** in the horizontal variable:
`partialFourier u ξ z = 𝓕_x[u(·, z)](ξ) = ∫ e^{-2πi⟪x, ξ⟫} u(x, z) dx`. -/
def partialFourier (u : WithLp 2 (E × ℝ) → ℝ) (ξ : E) (z : ℝ) : ℂ :=
  𝓕 (fun x : E => (u (WithLp.toLp 2 (x, z)) : ℂ)) ξ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The vertical derivative `∂_z u(p) = Du(p) (0, 1)`. -/
def vertDeriv (u : WithLp 2 (E × ℝ) → ℝ) (p : WithLp 2 (E × ℝ)) : ℝ :=
  fderiv ℝ u p (WithLp.toLp 2 (0, 1))

variable {u : WithLp 2 (E × ℝ) → ℝ}

/-- The dominating function `M 1_{‖x‖ ≤ R}` is integrable. -/
private theorem integrable_indicator_closedBall (R M : ℝ) :
    Integrable ((Metric.closedBall (0 : E) R).indicator (fun _ => M)) :=
  (integrableOn_const (measure_closedBall_lt_top (x := 0) (r := R)).ne).integrable_indicator
    measurableSet_closedBall

/-- `partialFourier u ξ z = ∫ e^{-2πi⟪x, ξ⟫} u(x, z) dx`. -/
theorem partialFourier_eq (u : WithLp 2 (E × ℝ) → ℝ) (ξ : E) (z : ℝ) :
    partialFourier u ξ z = ∫ x, (𝐞 (-⟪x, ξ⟫) : ℂ) * (u (WithLp.toLp 2 (x, z)) : ℂ) := by
  simp [partialFourier, Real.fourier_eq, Circle.smul_def]

/-- Slices of `u ∈ C_c` are integrable. -/
theorem integrable_slice (hu : Continuous u) (huc : HasCompactSupport u) (z : ℝ) :
    Integrable (fun x : E => (u (WithLp.toLp 2 (x, z)) : ℂ)) :=
  (by fun_prop : Continuous fun x : E => (u (WithLp.toLp 2 (x, z)) : ℂ))
    |>.integrable_of_hasCompactSupport ((hasCompactSupport_slice huc z).comp_left
      Complex.ofReal_zero)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `∂_z u` is continuous for `u ∈ C¹`. -/
theorem continuous_vertDeriv (hu : ContDiff ℝ 1 u) : Continuous (vertDeriv u) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `∂_z u` is compactly supported when `u` is. -/
theorem hasCompactSupport_vertDeriv (huc : HasCompactSupport u) :
    HasCompactSupport (vertDeriv u) :=
  huc.fderiv_apply (𝕜 := ℝ) _

/-- `(ξ, z) ↦ û(ξ, z)` is continuous for `u ∈ C_c`. -/
theorem continuous_partialFourier (hu : Continuous u) (huc : HasCompactSupport u) :
    Continuous (fun q : E × ℝ => partialFourier u q.1 q.2) := by
  obtain ⟨R, M, -, hRM⟩ := exists_slice_bound hu huc
  simp_rw [partialFourier_eq]
  refine continuous_of_dominated (fun q => (by fun_prop : Continuous fun x : E =>
      (𝐞 (-⟪x, q.1⟫) : ℂ) * (u (WithLp.toLp 2 (x, q.2)) : ℂ)).aestronglyMeasurable)
    (fun q => Filter.Eventually.of_forall fun x => ?_)
    (integrable_indicator_closedBall R M) (Filter.Eventually.of_forall fun x => by fun_prop)
  rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real]
  exact (hRM x q.2).1

/-- `ξ ↦ û(ξ, z)` is continuous for `u ∈ C_c`. -/
theorem continuous_partialFourier_left (hu : Continuous u) (huc : HasCompactSupport u) (z : ℝ) :
    Continuous fun ξ : E => partialFourier u ξ z :=
  (continuous_partialFourier hu huc).comp (f := fun ξ : E => (ξ, z)) (by fun_prop)

/-- `z ↦ û(ξ, z)` is continuous for `u ∈ C_c`. -/
theorem continuous_partialFourier_right (hu : Continuous u) (huc : HasCompactSupport u) (ξ : E) :
    Continuous fun z : ℝ => partialFourier u ξ z :=
  (continuous_partialFourier hu huc).comp (f := fun z : ℝ => (ξ, z)) (by fun_prop)

/-- `û(ξ, z) = 0` for `|z|` large, uniformly in `ξ`, when `u` is compactly supported. -/
theorem exists_partialFourier_eq_zero (huc : HasCompactSupport u) :
    ∃ R, 0 < R ∧ ∀ ξ z, R ≤ |z| → partialFourier u ξ z = 0 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp huc.isCompact.isBounded
  refine ⟨max r 0 + 1, by positivity, fun ξ z hz => ?_⟩
  have h : ∀ x : E, u (WithLp.toLp 2 (x, z)) = 0 := fun x => by
    by_contra h
    have h1 := hr (subset_tsupport u h)
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := WithLp.norm_snd_le (α := E) (β := ℝ) (WithLp.toLp 2 (x, z))
    have h3 : ‖(WithLp.toLp 2 (x, z) : WithLp 2 (E × ℝ)).snd‖ = |z| := rfl
    linarith [le_max_left r 0]
  simp [partialFourier_eq, h]

/-- **Differentiation under the partial Fourier transform**: `∂_z û(ξ, z) = 𝓕_x[∂_z u(·, z)](ξ)`
for `u ∈ C¹_c`. -/
theorem hasDerivAt_partialFourier (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) (ξ : E)
    (z : ℝ) : HasDerivAt (partialFourier u ξ) (partialFourier (vertDeriv u) ξ z) z := by
  obtain ⟨R, M, -, hRM⟩ :=
    exists_slice_bound (continuous_vertDeriv hu) (hasCompactSupport_vertDeriv huc)
  have hmeas : ∀ t, AEStronglyMeasurable (fun x : E =>
      (𝐞 (-⟪x, ξ⟫) : ℂ) * (u (WithLp.toLp 2 (x, t)) : ℂ)) :=
    fun t => (by have := hu.continuous; fun_prop : Continuous _).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := z) Filter.univ_mem
    (F' := fun t x => (𝐞 (-⟪x, ξ⟫) : ℂ) * (vertDeriv u (WithLp.toLp 2 (x, t)) : ℂ))
    (Filter.Eventually.of_forall hmeas)
    ((Real.fourierIntegral_convergent_iff (μ := volume) ξ).mpr
      (integrable_slice hu.continuous huc z) |>.congr (Filter.Eventually.of_forall fun x => by
        simp [Circle.smul_def]))
    (by have := continuous_vertDeriv hu; fun_prop : Continuous _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x t _ => by
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real]; exact (hRM x t).1)
    (integrable_indicator_closedBall R M)
    (Filter.Eventually.of_forall fun x t _ => by
      have h1 : HasDerivAt (fun s => u (WithLp.toLp 2 (x, s)))
          (vertDeriv u (WithLp.toLp 2 (x, t))) t :=
        ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_toLp_snd x t)
      exact h1.ofReal_comp.const_mul _)
  have e1 : partialFourier u ξ = fun t => ∫ x, (𝐞 (-⟪x, ξ⟫) : ℂ) * (u (WithLp.toLp 2 (x, t)) : ℂ) :=
    funext (partialFourier_eq u ξ)
  rw [e1, partialFourier_eq]
  exact h.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The slice `x ↦ u(x, z)` has derivative `Du(x, z) ∘ horizontalInclusion E`. -/
theorem hasFDerivAt_slice (hu : ContDiff ℝ 1 u) (x : E) (z : ℝ) :
    HasFDerivAt (fun y : E => (u (WithLp.toLp 2 (y, z)) : ℂ))
      (Complex.ofRealCLM ∘L (fderiv ℝ u (WithLp.toLp 2 (x, z)) ∘L horizontalInclusion E)) x := by
  have e : (fun y : E => (WithLp.toLp 2 (y, z) : WithLp 2 (E × ℝ))) =
      fun y => horizontalInclusion E y + WithLp.toLp 2 (0, z) := by
    funext y; rw [horizontalInclusion_apply, ← WithLp.toLp_add]; simp
  have h : HasFDerivAt (fun y : E => (WithLp.toLp 2 (y, z) : WithLp 2 (E × ℝ)))
      (horizontalInclusion E) x := by
    rw [e]; exact (horizontalInclusion E).hasFDerivAt.add_const _
  exact Complex.ofRealCLM.hasFDerivAt.comp x
    (((hu.differentiable one_ne_zero _).hasFDerivAt).comp x h)

/-- `𝓕 (g₁ + c g₂) = 𝓕 g₁ + c 𝓕 g₂` for integrable `g₁, g₂`. -/
private theorem fourier_add_const_mul {g₁ g₂ : E → ℂ} (h₁ : Integrable g₁) (h₂ : Integrable g₂)
    (c : ℂ) (ξ : E) : 𝓕 (fun x => g₁ x + c * g₂ x) ξ = 𝓕 g₁ ξ + c * 𝓕 g₂ ξ := by
  simp only [Real.fourier_eq, smul_add]
  rw [integral_add ((Real.fourierIntegral_convergent_iff ξ).mpr h₁)
    ((Real.fourierIntegral_convergent_iff ξ).mpr (h₂.const_mul c)), ← smul_eq_mul (a := c),
    ← integral_smul]
  simp_rw [smul_eq_mul, Circle.smul_def, smul_eq_mul]
  congr 2; funext x; ring

/-- **Directional derivatives on the Fourier side**: for `u ∈ C¹_c`,
`𝓕_x[∂_v u(·, z)](ξ) = 2πi⟪v_x, ξ⟫ û(ξ, z) + v_z ∂_z û(ξ, z)`. -/
theorem fourier_fderiv_apply_slice (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (v : WithLp 2 (E × ℝ)) (ξ : E) (z : ℝ) :
    𝓕 (fun x : E => (fderiv ℝ u (WithLp.toLp 2 (x, z)) v : ℂ)) ξ =
      dirDerivSymbol ξ v (partialFourier u ξ z) (partialFourier (vertDeriv u) ξ z) := by
  set f := fun y : E => (u (WithLp.toLp 2 (y, z)) : ℂ)
  have hfd : fderiv ℝ f = fun x =>
      Complex.ofRealCLM ∘L (fderiv ℝ u (WithLp.toLp 2 (x, z)) ∘L horizontalInclusion E) :=
    funext fun x => (hasFDerivAt_slice hu x z).fderiv
  have hfc : HasCompactSupport f := (hasCompactSupport_slice huc z).comp_left Complex.ofReal_zero
  have hint : Integrable (fderiv ℝ f) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hfc.fderiv (𝕜 := ℝ))
    rw [hfd]
    have : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
    fun_prop
  have hx : 𝓕 (fun x => fderiv ℝ f x (WithLp.ofLp v).1) ξ =
      2 * Real.pi * I * ⟪(WithLp.ofLp v).1, ξ⟫ * partialFourier u ξ z := by
    rw [← Real.fourier_continuousLinearMap_apply hint,
      Real.fourier_fderiv (integrable_slice hu.continuous huc z)
        (fun x => (hasFDerivAt_slice hu x z).differentiableAt) hint]
    have hi : ∀ w : E, innerSL ℝ ξ w = ⟪w, ξ⟫ := fun w => real_inner_comm w ξ
    simp only [VectorFourier.fourierSMulRight_apply, neg_apply, hi, partialFourier, smul_eq_mul,
      Complex.real_smul, neg_smul]
    ring
  have hv : ∀ p, (fderiv ℝ u p v : ℂ) =
      (fderiv ℝ u p (WithLp.toLp 2 ((WithLp.ofLp v).1, 0)) : ℂ) +
        (WithLp.ofLp v).2 * vertDeriv u p := by
    intro p
    have e : v = WithLp.toLp 2 ((WithLp.ofLp v).1, 0) +
        (WithLp.ofLp v).2 • (WithLp.toLp 2 (0, 1) : WithLp 2 (E × ℝ)) := by
      rw [← WithLp.toLp_smul, ← WithLp.toLp_add]; simp; rfl
    conv_lhs => rw [e]
    simp [vertDeriv]
  simp_rw [hv]
  have hsl : ∀ x, (fderiv ℝ u (WithLp.toLp 2 (x, z)) (WithLp.toLp 2 ((WithLp.ofLp v).1, 0)) : ℂ) =
      fderiv ℝ f x (WithLp.ofLp v).1 := fun x => by simp [hfd]
  simp_rw [hsl]
  rw [fourier_add_const_mul (hint.apply_continuousLinearMap _)
    (integrable_slice (continuous_vertDeriv hu) (hasCompactSupport_vertDeriv huc) z), hx]
  rfl

/-- `‖(r : ℂ)‖ₑ = ‖r‖ₑ`. -/
private theorem enorm_ofReal_complex (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

/-- **Plancherel on slices**: for `u ∈ C¹_c`,
`∫ ‖∇u(x, z)‖² dx = ∫ 4π²‖ξ‖² |û(ξ, z)|² + |∂_z û(ξ, z)|² dξ`. -/
theorem lintegral_enorm_fderiv_slice (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) (z : ℝ) :
    ∫⁻ x, ‖fderiv ℝ u (WithLp.toLp 2 (x, z))‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖partialFourier u ξ z‖ₑ ^ 2 +
        ‖partialFourier (vertDeriv u) ξ z‖ₑ ^ 2 := by
  have b := stdOrthonormalBasis ℝ (WithLp 2 (E × ℝ))
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hcont : ∀ i, Continuous fun x : E => (fderiv ℝ u (WithLp.toLp 2 (x, z)) (b i) : ℂ) :=
    fun i => by fun_prop
  have hint : ∀ i, Integrable fun x : E => (fderiv ℝ u (WithLp.toLp 2 (x, z)) (b i) : ℂ) :=
    fun i => (hcont i).integrable_of_hasCompactSupport
      ((hasCompactSupport_slice (huc.fderiv_apply (𝕜 := ℝ) (b i)) z).comp_left
        Complex.ofReal_zero)
  have hpu := continuous_partialFourier_left hu.continuous huc z
  have hpd := continuous_partialFourier_left (continuous_vertDeriv hu)
    (hasCompactSupport_vertDeriv huc) z
  calc ∫⁻ x, ‖fderiv ℝ u (WithLp.toLp 2 (x, z))‖ₑ ^ 2
      = ∫⁻ x, ∑ i, ‖(fderiv ℝ u (WithLp.toLp 2 (x, z)) (b i) : ℂ)‖ₑ ^ 2 := by
        simp_rw [enorm_sq_eq_sum_enorm_apply_sq b, enorm_ofReal_complex]
    _ = ∑ i, ∫⁻ x, ‖(fderiv ℝ u (WithLp.toLp 2 (x, z)) (b i) : ℂ)‖ₑ ^ 2 :=
        lintegral_finsetSum' _ fun i _ => ((hcont i).aemeasurable.enorm.pow_const 2)
    _ = ∑ i, ∫⁻ ξ, ‖dirDerivSymbol ξ (b i) (partialFourier u ξ z)
          (partialFourier (vertDeriv u) ξ z)‖ₑ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← lintegral_enorm_fourier_sq_of_integrable (hint i)]
        simp_rw [fourier_fderiv_apply_slice hu huc]
    _ = ∫⁻ ξ, ∑ i, ‖dirDerivSymbol ξ (b i) (partialFourier u ξ z)
          (partialFourier (vertDeriv u) ξ z)‖ₑ ^ 2 := by
        refine (lintegral_finsetSum' _ fun i _ => ?_).symm
        exact (Continuous.aemeasurable (by unfold dirDerivSymbol; fun_prop)).enorm.pow_const 2
    _ = _ := by simp_rw [sum_enorm_dirDerivSymbol_sq b]

/-- **Trace inequality** on the Fourier side: for `u ∈ C¹_c(E ⊕ ℝ)`,
`2π ∫ ‖ξ‖ |û(ξ, 0)|² dξ ≤ ∫_{z > 0} ‖∇u‖²`. -/
theorem lintegral_mul_enorm_partialFourier_zero_le (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    ∫⁻ ξ, ENNReal.ofReal (2 * Real.pi * ‖ξ‖) * ‖partialFourier u ξ 0‖ₑ ^ 2 ≤
      ∫⁻ p in {p : WithLp 2 (E × ℝ) | 0 < (WithLp.ofLp p).2}, ‖fderiv ℝ u p‖ₑ ^ 2 := by
  have hpu := continuous_partialFourier hu.continuous huc
  have hpd := continuous_partialFourier (continuous_vertDeriv hu) (hasCompactSupport_vertDeriv huc)
  rw [lintegral_upperHalfSpace ((measurable_fderiv ℝ u).enorm.pow_const 2).aemeasurable]
  simp_rw [lintegral_enorm_fderiv_slice hu huc]
  have h1 : Measurable fun q : ℝ × E => partialFourier u q.2 q.1 :=
    (hpu.comp (f := Prod.swap) continuous_swap).measurable
  have h2 : Measurable fun q : ℝ × E => partialFourier (vertDeriv u) q.2 q.1 :=
    (hpd.comp (f := Prod.swap) continuous_swap).measurable
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
  refine lintegral_mono fun ξ => ?_
  obtain ⟨R, -, hR⟩ := exists_partialFourier_eq_zero (u := u) huc
  have h := ofReal_mul_enorm_sq_zero_le_lintegral_Ioi (hasDerivAt_partialFourier hu huc ξ)
    (continuous_partialFourier_right (continuous_vertDeriv hu) (hasCompactSupport_vertDeriv huc) ξ)
    (HasCompactSupport.intro (isCompact_closedBall 0 R) fun t ht => hR ξ t (by
      rw [Metric.mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at ht
      exact ht.le)) (by positivity : 0 ≤ 2 * Real.pi * ‖ξ‖)
  refine h.trans_eq (lintegral_congr fun t => ?_)
  congr 3
  ring

end PartialFourier

end PDEResLib
