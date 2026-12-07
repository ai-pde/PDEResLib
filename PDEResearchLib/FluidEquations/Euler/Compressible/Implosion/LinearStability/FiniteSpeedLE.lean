import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Compact
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Generator
import PDEResearchLib.Toolkit.ODE.Inequalities.GronwallInequalities

/-!
# Finite speed of propagation for `L_E` beyond the sonic point (inputs of Proposition 4.9)

Ingredients of `LE_finite_propagation` (`Semigroup.lean`):

* `orbit_map_eq_zero`: **abstract localized energy argument.** If `S : H → G` is bounded and
  `Re⟨S A x, S x⟩ ≤ ω‖S x‖²` on the domain of the generator `A` of `T`, then `S x = 0` implies
  `S (T t x) = 0` (Grönwall for `‖S T(t) x‖²`).
* `cutL2`: the localized `L²` map `X^n_{ℂ,η} → L²(ℝ³)`, the extension of `W ↦ θW` for a compactly
  supported smooth `θ`.
* `exists_re_integral_LE_cutoff_le`: the **local energy inequality** for `L_E` with the weight
  `θ²`, `θ` a radial cutoff that is nonincreasing in `|X|` and constant on `B(0, ξ*)`: the boundary
  term `∫ θ ∂_rθ ⟨A_r W, W⟩` has a sign since all characteristic speeds are outgoing beyond the
  sonic point (`c̄_x ξ + Ū − C̄ ≥ 0` for `ξ ≥ ξ*`, (3.5b)).
* `mem_supportedOut_of_cutL2_eq_zero`: a field of `X^{2k}_{ℂ,η}` whose localized `L²` norm on
  `B(0, a)` vanishes lies in `supportedOut ρ` for `ρ < a` (multiplier `1 − χ` and the integration by
  parts `exists_l2_partner`).
-/

open PDEResLib (bracket bracket_pos continuous_bracket_rpow)
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

/-! ### The abstract localized energy argument -/

section Abstract

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- **Localized energy argument**: `Re⟨S A x, S x⟩ ≤ ω‖S x‖²` on `D(A)` and `S x = 0` give
`S T(t) x = 0`. -/
theorem orbit_map_eq_zero (T : C0Semigroup ℂ H) (S : H →L[ℂ] G) {om : ℝ}
    (hd : ∀ x : T.generator.domain,
      RCLike.re ⟪S (T.generator x), S x⟫_ℂ ≤ om * ‖S (x : H)‖ ^ 2)
    (x : T.generator.domain) (h0 : S x = 0) {t : ℝ} (ht : 0 ≤ t) : S (T t x) = 0 := by
  letI : InnerProductSpace ℝ G := InnerProductSpace.rclikeToReal ℂ G
  set E : ℝ → ℝ := fun s => ‖S (T s x)‖ ^ 2
  have hcont : ContinuousOn E (Ici 0) :=
    ((S.continuous.comp_continuousOn (T.continuousOn_apply x)).norm).pow 2
  have hder : ∀ s, 0 < s → HasDerivAt E
      (2 * RCLike.re ⟪S (T s (T.generator x)), S (T s x)⟫_ℂ) s := by
    intro s hs
    have h := ((S.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (T.hasDerivAt_apply x hs)).norm_sq
    convert h using 1
    · rfl
    · rw [real_inner_comm, real_inner_eq_re_inner ℂ]
      simp
  have hineq : ∀ s, 0 < s → 2 * RCLike.re ⟪S (T s (T.generator x)), S (T s x)⟫_ℂ ≤
      (2 * om) * E s := by
    intro s hs
    have h := hd ⟨T s x, T.apply_mem_domain x.2 hs.le⟩
    rw [T.generator_apply_apply x hs.le] at h
    simp only [E]
    linarith
  have hg := Gronwall.le_mul_exp_of_hasDerivAt_le hcont hder hineq ht
  have hE0 : E 0 = 0 := by simp [E, h0]
  rw [hE0, zero_mul] at hg
  have : ‖S (T t x)‖ ^ 2 = 0 := le_antisymm hg (sq_nonneg _)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

end Abstract

/-! ### The localized `L²` map -/

section CutL2

/-- If `θ` is smooth, then `fun X => θ X • (W : R3 → St5) X` belongs to $L^2$ with respect to
`(volume : Measure R3)`. -/
theorem memLp_cut {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (W : radialTest) :
    MemLp (fun X => θ X • (W : R3 → St5) X) 2 (volume : Measure R3) :=
  (hθ.continuous.smul W.2.1.continuous).memLp_of_hasCompactSupport
    (W.2.2.1.mono fun X hX h0 => hX (by simp [h0]))

/-- If `θ` is smooth and `θ` has compact support, then there exists `C : ℝ` such that `C` is
nonnegative and for every `W : radialTest`, `∫ X, ‖θ X • (W : R3 → St5) X‖ ^ 2` is bounded above
by `C * xNormSq p.φ1 p.η p.ϖ n W`. -/
theorem exists_integral_cut_le (p : XPar) (n : ℕ) {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : radialTest,
      ∫ X, ‖θ X • (W : R3 → St5) X‖ ^ 2 ≤ C * xNormSq p.φ1 p.η p.ϖ n W := by
  obtain ⟨r0, hr0⟩ := hθc.isCompact.isBounded.subset_closedBall (0 : R3)
  obtain ⟨Θ, hΘ0, hΘ⟩ := exists_abs_le_of_compact hθ hθc
  obtain ⟨C, hC0, hC⟩ := exists_integral_ball_le p n r0
  refine ⟨Θ ^ 2 * C, by positivity, fun W => ?_⟩
  have hc := W.2.1.continuous
  have hi : Integrable fun X => ‖(W : R3 → St5) X‖ ^ 2 :=
    integrable_of_test (hc.norm.pow 2) W.2.2.1 fun X h0 => by simp [h0]
  have e : ∫ X, ‖θ X • (W : R3 → St5) X‖ ^ 2 =
      ∫ X in Metric.closedBall 0 r0, ‖θ X • (W : R3 → St5) X‖ ^ 2 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => ?_).symm
    have : θ X = 0 := image_eq_zero_of_notMem_tsupport fun h => hX (hr0 h)
    simp [this]
  rw [e, mul_assoc]
  refine (setIntegral_mono_on ((memLp_cut hθ W).integrable_norm_pow two_ne_zero).integrableOn
    (hi.const_mul (Θ ^ 2)).integrableOn Metric.isClosed_closedBall.measurableSet
      fun X _ => ?_).trans ?_
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΘ X) 2) (sq_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC W) (by positivity)

/-- **The localized `L²` map** `X^n_{ℂ,η} → L²(ℝ³)`, the extension of `W ↦ θW`. -/
def cutL2 (p : XPar) (n : ℕ) {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
    XC p n →L[ℂ] Lp St5 2 (volume : Measure R3) :=
  let f : PreX p n →ₗ[ℂ] Lp St5 2 (volume : Measure R3) :=
    { toFun := fun W => (memLp_cut hθ (show radialTest from W)).toLp _
      map_add' := fun V W => by
        rw [← MemLp.toLp_add]
        congr 1
        funext X
        change θ X • (((show radialTest from V) : R3 → St5) X +
          ((show radialTest from W) : R3 → St5) X) = _
        rw [smul_add]
        rfl
      map_smul' := fun c W => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        congr 1
        funext X
        change θ X • (c • ((show radialTest from W) : R3 → St5) X) =
          c • (θ X • ((show radialTest from W) : R3 → St5) X)
        rw [smul_comm] }
  let h := exists_integral_cut_le p n hθ hθc
  (f.mkContinuous (√h.choose) fun W => by
    have h1 := h.choose_spec.2 (show radialTest from W)
    have h2 : ‖W‖ ^ 2 = xNormSq p.φ1 p.η p.ϖ n (show radialTest from W) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      rfl
    have h3 : ‖f W‖ ^ 2 = ∫ X, ‖θ X • ((show radialTest from W) : R3 → St5) X‖ ^ 2 := by
      change ‖(memLp_cut hθ (show radialTest from W)).toLp _‖ ^ 2 = _
      rw [PDEResLib.norm_toLp_two_eq_sqrt_integral, Real.sq_sqrt
        (integral_nonneg fun _ => sq_nonneg _)]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [h3, mul_pow, Real.sq_sqrt h.choose_spec.1, h2]
    exact h1).extend UniformSpace.Completion.toComplL

/-- If `θ` is smooth and `θ` has compact support, then `cutL2 p n hθ hθc (ofRad W)` equals
`(memLp_cut hθ W).toLp _`. -/
theorem cutL2_ofRad (p : XPar) (n : ℕ) {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (W : radialTest) :
    cutL2 p n hθ hθc (ofRad W) = (memLp_cut hθ W).toLp _ :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) _

/-- If `θ` is smooth and `θ` has compact support, then `⟪cutL2 p n hθ hθc (ofRad V), cutL2 p n hθ
hθc (ofRad W)⟫_ℂ` is the integral `∫ X, ((θ X ^ 2 : ℝ) : ℂ) * ⟪(V : R3 → St5) X, (W : R3 → St5)
X⟫_ℂ`. -/
theorem inner_cutL2_ofRad (p : XPar) (n : ℕ) {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (V W : radialTest) :
    ⟪cutL2 p n hθ hθc (ofRad V), cutL2 p n hθ hθc (ofRad W)⟫_ℂ =
      ∫ X, ((θ X ^ 2 : ℝ) : ℂ) * ⟪(V : R3 → St5) X, (W : R3 → St5) X⟫_ℂ := by
  rw [cutL2_ofRad, cutL2_ofRad, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cut hθ V).coeFn_toLp, (memLp_cut hθ W).coeFn_toLp] with X h1 h2
  rw [h1, h2, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_left, inner_smul_right, ← mul_assoc]
  simp [sq]

end CutL2

/-! ### Vanishing on a ball implies membership in `supportedOut` -/

section Support

variable (P : ImplodingProfile)

/-- The radial profile of a cutoff equal to `1` on `[0, a]` and `0` on `[b, ∞)`. -/
def cut2 (a b ξ : ℝ) : ℝ := Real.smoothTransition ((b ^ 2 - ξ ^ 2) / (b ^ 2 - a ^ 2))

/-- `fun X : R3 => cut2 a b ‖X‖` is smooth. -/
theorem contDiff_cut2 (a b : ℝ) : ContDiff ℝ ∞ fun X : R3 => cut2 a b ‖X‖ :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- Assume `0 ≤ a`, `a < b`, `0 ≤ ξ`, and `ξ ≤ a`. Then `cut2 a b ξ` equals one. -/
theorem cut2_eq_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {ξ : ℝ} (hξ : 0 ≤ ξ) (h : ξ ≤ a) :
    cut2 a b ξ = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by nlinarith)]
  nlinarith

/-- Assume `0 ≤ a`, `a < b`, and `b ≤ ξ`. Then `cut2 a b ξ` vanishes. -/
theorem cut2_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {ξ : ℝ} (h : b ≤ ξ) :
    cut2 a b ξ = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by nlinarith))
  nlinarith

/-- If `0 ≤ a` and `a < b`, then the topological support of `(fun X : R3 => cut2 a b ‖X‖)` is
contained in `Metric.closedBall 0 b`. -/
theorem tsupport_cut2_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    tsupport (fun X : R3 => cut2 a b ‖X‖) ⊆ Metric.closedBall 0 b := by
  refine closure_minimal (fun X hX => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hX (cut2_eq_zero ha hab (le_of_lt (not_le.1 h)))

/-- If `0 ≤ a` and `a < b`, then `(fun X : R3 => cut2 a b ‖X‖)` has compact support. -/
theorem hasCompactSupport_cut2 {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    HasCompactSupport (fun X : R3 => cut2 a b ‖X‖) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R3) b) fun _ hX =>
    image_eq_zero_of_notMem_tsupport (f := fun X : R3 => cut2 a b ‖X‖)
      fun h => hX (tsupport_cut2_subset ha hab h)

/-- The multiplier on `X^0_{ℂ,η}`. -/
theorem exists_mulX_zero (p : XPar) {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) {σ : ℝ → ℝ} (hσ : ∀ X, θ X = σ ‖X‖) :
    ∃ M : XC p 0 →L[ℂ] XC p 0, ∀ W : radialTest, M (ofRad W) = ofRad (mulRad hθ hσ W) := by
  obtain ⟨Θ, hΘ0, hΘ⟩ := exists_abs_le_of_compact hθ hθc
  have hb : ∀ W : radialTest, xNormSq p.φ1 p.η p.ϖ 0 (mulRad hθ hσ W) ≤
      Θ ^ 2 * xNormSq p.φ1 p.η p.ϖ 0 W := by
    intro W
    change RCLike.re (l2Inner p.η ((mulRad hθ hσ W : radialTest) : R3 → St5)
      (mulRad hθ hσ W)) ≤ Θ ^ 2 * RCLike.re (l2Inner p.η W W)
    rw [re_l2Inner_self, re_l2Inner_self, ← integral_const_mul]
    have hc := W.2.1.continuous
    refine integral_mono (integrable_of_test ((continuous_bracket_rpow _).mul
      (LinearStability.continuous_wNormSq' (hθ.continuous.smul hc))) W.2.2.1 fun X h0 => by
        simp [mulRad, h0, wNormSq]) ((integrable_of_test ((continuous_bracket_rpow _).mul
      (LinearStability.continuous_wNormSq'
          hc)) W.2.2.1 fun X h0 => by simp [h0, wNormSq]).const_mul _)
      fun X => ?_
    change bracket X ^ p.η * wNormSq (θ X • (W : R3 → St5) X) ≤ _
    rw [wNormSq_real_smul]
    have h3 : θ X ^ 2 ≤ Θ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΘ X) 2
    have := mul_le_mul_of_nonneg_right h3 (mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) p.η).le
      (wNormSq_nonneg ((W : R3 → St5) X)))
    linarith
  let f : PreX p 0 →ₗ[ℂ] XC p 0 := (ofRadL p 0).comp (mulRad hθ hσ)
  refine ⟨(f.mkContinuous Θ fun W => ?_).extend UniformSpace.Completion.toComplL,
    fun W => ?_⟩
  · have h1 := hb (show radialTest from W)
    have h2 : ‖W‖ ^ 2 = xNormSq p.φ1 p.η p.ϖ 0 (show radialTest from W) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      rfl
    have h3 : ‖f W‖ ^ 2 = xNormSq p.φ1 p.η p.ϖ 0 (mulRad hθ hσ (show radialTest from W)) :=
      norm_ofRad_sq _
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [h3, mul_pow, h2]
    exact h1
  · exact ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe _) _

/-- Assume `0 < ϖ`, `θ` is smooth, `θ` has compact support, and `∀ X, θ X = σ ‖X‖`. Then there
exists `M : XC (w.par η ϖ hϖ) (2 * k) →L[ℂ] XC (w.par η ϖ hϖ) (2 * k)` such that for every `W :
radialTest`, `M (ofRad W)` equals `ofRad (mulRad hθ hσ W)`. -/
theorem exists_mulX_all {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) (k : ℕ) {ϖ : ℝ}
    (hϖ : 0 < ϖ) {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) {σ : ℝ → ℝ}
    (hσ : ∀ X, θ X = σ ‖X‖) :
    ∃ M : XC (w.par η ϖ hϖ) (2 * k) →L[ℂ] XC (w.par η ϖ hϖ) (2 * k),
      ∀ W : radialTest, M (ofRad W) = ofRad (mulRad hθ hσ W) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact exists_mulX_zero _ hθ hθc hσ
  · exact exists_mulX P w η hk hϖ hθ hθc hσ

/-- If `∀ V : radialTest, IsRealField (V : R3 → St5) → ⟪(ofRad V : XC p n), y⟫_ℂ = 0`, then `y`
vanishes. -/
theorem inner_ofRad_eq_zero_of_real {p : XPar} {n : ℕ} {y : XC p n}
    (h : ∀ V : radialTest, IsRealField (V : R3 → St5) → ⟪(ofRad V : XC p n), y⟫_ℂ = 0) :
    y = 0 := by
  have hall : ∀ V : radialTest, ⟪(ofRad V : XC p n), y⟫_ℂ = 0 := by
    intro V
    set re : radialTest := (1 / 2 : ℂ) • (V + cjRad V)
    set im : radialTest := (-Complex.I / 2) • (V - cjRad V)
    have hre : IsRealField (re : R3 → St5) := fun X c => by
      change (((1 / 2 : ℂ) • ((V : R3 → St5) X + cjL ((V : R3 → St5) X))) c).im = 0
      simp
    have him : IsRealField (im : R3 → St5) := fun X c => by
      change (((-Complex.I / 2) • ((V : R3 → St5) X - cjL ((V : R3 → St5) X))) c).im = 0
      simp [Complex.sub_im]
    have hV : V = re + Complex.I • im := by
      simp only [re, im, smul_smul]
      rw [show Complex.I * (-Complex.I / 2) = 1 / 2 by
        rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; norm_num]
      module
    clear_value re im
    have e2 : (ofRad V : XC p n) = ofRad re + Complex.I • ofRad im := by
      have := congrArg (ofRadL p n) hV
      rw [map_add, map_smul] at this
      exact this
    rw [e2, inner_add_left, inner_smul_left, h re hre, h im him]
    simp
  have hz : ∀ z : XC p n, ⟪z, y⟫_ℂ = 0 := fun z =>
    (denseRange_ofRad p n).induction_on (p := fun z => ⟪z, y⟫_ℂ = 0) z
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hall
  exact inner_self_eq_zero.1 (hz y)

/-- **Vanishing on a ball implies membership in `supportedOut`.** If `θ = 1` on `B̄(0, a)` and
`θx = 0` in `L²`, then `x ∈ supportedOut ρ` for `0 ≤ ρ < a`. -/
theorem mem_supportedOut_of_cutL2_eq_zero {χ : R3 → ℝ} (w : Phi1Weight P χ) {η ϖ : ℝ}
    (hϖ : 0 < ϖ) (k : ℕ) {ρ a : ℝ} (hρ : 0 ≤ ρ) (hρa : ρ < a) {θ : R3 → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθ1 : ∀ X, ‖X‖ ≤ a → θ X = 1)
    {x : XC (w.par η ϖ hϖ) (2 * k)} (hx : cutL2 _ _ hθ hθc x = 0) :
    x ∈ supportedOut (w.par η ϖ hϖ) (2 * k) ρ := by
  set a' := (ρ + a) / 2
  have hρa' : ρ < a' := by simp only [a']; linarith
  have ha'a : a' < a := by simp only [a']; linarith
  set ψ : R3 → ℝ := fun X => cut2 ρ a' ‖X‖
  have hψ : ContDiff ℝ ∞ ψ := contDiff_cut2 ρ a'
  have hψc : HasCompactSupport ψ := hasCompactSupport_cut2 hρ hρa'
  have hψs : tsupport ψ ⊆ Metric.closedBall 0 a' := tsupport_cut2_subset hρ hρa'
  have hσψ : ∀ X, ψ X = cut2 ρ a' ‖X‖ := fun X => rfl
  obtain ⟨M, hM⟩ := exists_mulX_all P w η k hϖ hψ hψc hσψ
  -- `(1 − M) x ∈ supportedOut ρ`
  have h1 : ∀ y, y - M y ∈ supportedOut (w.par η ϖ hϖ) (2 * k) ρ := by
    intro y
    refine (denseRange_ofRad (w.par η ϖ hϖ) (2 * k)).induction_on (p := fun y => y - M y ∈
      supportedOut (w.par η ϖ hϖ) (2 * k) ρ) y ((Submodule.isClosed_topologicalClosure _).preimage
        (continuous_id.sub M.continuous)) fun W => ?_
    rw [hM]
    have e : (ofRad W : XC (w.par η ϖ hϖ) (2 * k)) - ofRad (mulRad hψ hσψ W) =
        ofRad (W - mulRad hψ hσψ W) := by
      rw [show (ofRad (W - mulRad hψ hσψ W) : XC (w.par η ϖ hϖ) (2 * k)) =
        ofRadL (w.par η ϖ hϖ) (2 * k) (W - mulRad hψ hσψ W) from rfl, map_sub]
      rfl
    rw [e]
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, fun X hX => ?_, rfl⟩)
    change (W : R3 → St5) X - ψ X • (W : R3 → St5) X = 0
    rw [show ψ X = 1 from cut2_eq_one hρ hρa' (norm_nonneg _) hX.le, one_smul, sub_self]
  -- `M x = 0`
  have h2 : M x = 0 := by
    refine inner_ofRad_eq_zero_of_real fun V hV => ?_
    obtain ⟨g, -, hg⟩ := exists_l2_partner P w η ϖ k V hV
    have hFm : MemLp (fun X => ((bracket X ^ η * ψ X : ℝ) : ℂ) • Dm ((g : R3 → St5) X)) 2
        (volume : Measure R3) :=
      (((Complex.continuous_ofReal.comp ((continuous_bracket_rpow η).mul hψ.continuous)).smul
        (Dm.continuous.comp g.2.1.continuous))).memLp_of_hasCompactSupport
        (hψc.mono fun X hX h0 => hX (by simp [h0]))
    set F := hFm.toLp _
    have key : ∀ y : XC (w.par η ϖ hϖ) (2 * k), ⟪(ofRad V : XC (w.par η ϖ hϖ) (2 * k)), M y⟫_ℂ =
        ⟪F, cutL2 (w.par η ϖ hϖ) (2 * k) hθ hθc y⟫_ℂ := by
      intro y
      refine (denseRange_ofRad (w.par η ϖ hϖ) (2 * k)).induction_on (p := fun y =>
        ⟪(ofRad V : XC (w.par η ϖ hϖ) (2 * k)), M y⟫_ℂ =
          ⟪F, cutL2 (w.par η ϖ hϖ) (2 * k) hθ hθc y⟫_ℂ) y
        (isClosed_eq (continuous_const.inner M.continuous)
          (continuous_const.inner (cutL2 (w.par η ϖ hϖ) (2 * k) hθ hθc).continuous)) fun W => ?_
      rw [hM, inner_ofRad]
      change xInner w.field η ϖ (2 * k) (V : R3 → St5)
        ((mulRad hψ hσψ W : radialTest) : R3 → St5) = _
      rw [hg, cutL2_ofRad, MeasureTheory.L2.inner_def]
      unfold l2Inner
      refine integral_congr_ae ?_
      filter_upwards [hFm.coeFn_toLp, (memLp_cut hθ W).coeFn_toLp] with X h3 h4
      rw [h3, h4]
      change ((bracket X ^ η : ℝ) : ℂ) * wInner ((g : R3 → St5) X) (ψ X • (W : R3 → St5) X) = _
      by_cases hX : ψ X = 0
      · simp [hX, wInner]
      · have hθX : θ X = 1 := hθ1 X (by
          have := hψs (subset_tsupport _ hX)
          rw [Metric.mem_closedBall, dist_zero_right] at this
          linarith)
        rw [hθX, one_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
          inner_Dm_left, Complex.conj_ofReal]
        simp only [wInner, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        push_cast
        simp only [mul_comm, mul_assoc, mul_left_comm]
        rfl
    rw [key, hx, inner_zero_right]
  have := h1 x
  rwa [h2, sub_zero] at this

end Support

/-! ### The local energy inequality for `L_E` -/

section Energy

variable (P : ImplodingProfile)

/-- If `0 ≤ N` and `S ^ 2 ≤ N ^ 2 * Q`, then `-(N * (r ^ 2 + Q))` is bounded above by `2 * r * S`.
-/
theorem two_mul_ge_of_sq_le {N r S Q : ℝ} (hN : 0 ≤ N) (hS : S ^ 2 ≤ N ^ 2 * Q) :
    -(N * (r ^ 2 + Q)) ≤ 2 * r * S := by
  rcases hN.eq_or_lt with h0 | hpos
  · subst h0
    have : S = 0 := by nlinarith [sq_nonneg S]
    subst this; simp
  · have h1 := sq_nonneg (N * r + S)
    have h2 : N * (2 * r * S) ≥ N * (-(N * (r ^ 2 + Q))) := by nlinarith
    exact le_of_mul_le_mul_left h2 hpos

/-- `X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2` equals the squared norm of `X`. -/
theorem sum_sq_three (X : R3) : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 = ‖X‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- The real part of `⟪v, Sm i v⟫_ℂ` equals `2 * ((v (uIdx i)).re * (v 3).re + (v (uIdx i)).im *
(v 3).im)`. -/
theorem re_inner_Sm_right (i : Fin 3) (v : St5) :
    RCLike.re ⟪v, Sm i v⟫_ℂ = 2 * ((v (uIdx i)).re * (v 3).re + (v (uIdx i)).im * (v 3).im) := by
  rw [PiLp.inner_apply]
  simp only [Sm_apply, RCLike.inner_apply, map_sum]
  fin_cases i <;> simp [Fin.sum_univ_five, uIdx] <;> ring

/-- The coupling term: `Σᵢ Xᵢ Re⟨v, Sᵢ v⟩ ≥ −|X| |v|²`. -/
theorem sum_re_inner_Sm_ge (X : R3) (v : St5) :
    -(‖X‖ * ‖v‖ ^ 2) ≤ ∑ i : Fin 3, X i * RCLike.re ⟪v, Sm i v⟫_ℂ := by
  simp only [re_inner_Sm_right, Fin.sum_univ_three]
  have hN := sum_sq_three X
  set r0 := (v (uIdx 0)).re
  set r1 := (v (uIdx 1)).re
  set r2 := (v (uIdx 2)).re
  set m0 := (v (uIdx 0)).im
  set m1 := (v (uIdx 1)).im
  set m2 := (v (uIdx 2)).im
  have hv : r0 ^ 2 + m0 ^ 2 + r1 ^ 2 + m1 ^ 2 + r2 ^ 2 + m2 ^ 2 + (v 3).re ^ 2 + (v 3).im ^ 2 ≤
      ‖v‖ ^ 2 := by
    have h0 : uIdx 0 = 0 := rfl
    have h1 : uIdx 1 = 1 := rfl
    have h2 : uIdx 2 = 2 := rfl
    simp only [r0, r1, r2, m0, m1, m2, h0, h1, h2]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    simp only [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [mul_self_nonneg (v 4).re, mul_self_nonneg (v 4).im]
  have hcs1 : (X 0 * r0 + X 1 * r1 + X 2 * r2) ^ 2 ≤ ‖X‖ ^ 2 * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) := by
    rw [← hN]
    nlinarith [sq_nonneg (X 0 * r1 - X 1 * r0), sq_nonneg (X 0 * r2 - X 2 * r0),
      sq_nonneg (X 1 * r2 - X 2 * r1)]
  have hcs2 : (X 0 * m0 + X 1 * m1 + X 2 * m2) ^ 2 ≤ ‖X‖ ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) := by
    rw [← hN]
    nlinarith [sq_nonneg (X 0 * m1 - X 1 * m0), sq_nonneg (X 0 * m2 - X 2 * m0),
      sq_nonneg (X 1 * m2 - X 2 * m1)]
  have e1 := two_mul_ge_of_sq_le (norm_nonneg X) (r := (v 3).re) hcs1
  have e2 := two_mul_ge_of_sq_le (norm_nonneg X) (r := (v 3).im) hcs2
  have hX := norm_nonneg X
  nlinarith

/-- **The outgoing structure**: `Σᵢ Xᵢ Re⟨v, Aᵢ(X)v⟩ ≥ |X|(c̄_x|X| + Ū − C̄)|v|²`. -/
theorem sum_re_inner_Acoef_ge (X : R3) (v : St5) :
    ‖X‖ * (P.cx * ‖X‖ + P.U ‖X‖ - P.C ‖X‖) * ‖v‖ ^ 2 ≤
      ∑ i : Fin 3, X i * RCLike.re ⟪v, Acoef (limBg P) 0 i X v⟫_ℂ := by
  have hS := sum_re_inner_Sm_ge X v
  have hC : 0 < P.C ‖X‖ := P.soundField_pos X
  have e : ∀ i : Fin 3, X i * RCLike.re ⟪v, Acoef (limBg P) 0 i X v⟫_ℂ =
      X i * (P.cx * X i + velField P.U X i) * ‖v‖ ^ 2 +
        P.C ‖X‖ * (X i * RCLike.re ⟪v, Sm i v⟫_ℂ) := by
    intro i
    have hvv : RCLike.re ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := inner_self_eq_norm_sq v
    rw [Acoef, matOf_aMat, inner_add_right, inner_smul_right, inner_smul_right, map_add]
    simp only [limBg, soundField, RCLike.re_to_complex, Complex.re_ofReal_mul] at hvv ⊢
    rw [hvv]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hU : ∑ i : Fin 3, X i * (P.cx * X i + velField P.U X i) =
      P.cx * ‖X‖ ^ 2 + P.U ‖X‖ * ‖X‖ := by
    simp only [velField, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    have e2 : X 0 * (P.cx * X 0 + P.U ‖X‖ / ‖X‖ * X 0) + X 1 * (P.cx * X 1 +
        P.U ‖X‖ / ‖X‖ * X 1) + X 2 * (P.cx * X 2 + P.U ‖X‖ / ‖X‖ * X 2) =
        (P.cx + P.U ‖X‖ / ‖X‖) * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) := by ring
    rw [e2, sum_sq_three]
    rcases eq_or_ne ‖X‖ 0 with h0 | h0
    · rw [h0]; simp
    · field_simp
  rw [hU]
  have := mul_le_mul_of_nonneg_left hS hC.le
  nlinarith [norm_nonneg X, sq_nonneg ‖v‖]

/-- The argument `q(X) = (b² − |X|²)/(b² − a²)` of the cutoff `cut2 a b`. -/
def cutArg (a b : ℝ) (X : R3) : ℝ := (b ^ 2 - ‖X‖ ^ 2) / (b ^ 2 - a ^ 2)

/-- `fderiv ℝ (fun Y : R3 => cut2 a b ‖Y‖ ^ 2) X (e3 i)` equals `2 * cut2 a b ‖X‖ * deriv
Real.smoothTransition (cutArg a b X) * (-(2 * X i) / (b ^ 2 - a ^ 2))`. -/
theorem fderiv_cut2_sq (a b : ℝ) (X : R3) (i : Fin 3) :
    fderiv ℝ (fun Y : R3 => cut2 a b ‖Y‖ ^ 2) X (e3 i) =
      2 * cut2 a b ‖X‖ * deriv Real.smoothTransition (cutArg a b X) *
        (-(2 * X i) / (b ^ 2 - a ^ 2)) := by
  have e0 : cutArg a b = fun y => (b ^ 2 - ‖y‖ ^ 2) * (b ^ 2 - a ^ 2)⁻¹ := by
    funext y; simp [cutArg, div_eq_mul_inv]
  have hq := ((hasStrictFDerivAt_norm_sq X).hasFDerivAt.const_sub (b ^ 2)).mul_const
    ((b ^ 2 - a ^ 2)⁻¹)
  rw [← e0] at hq
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (cutArg a b X))
      (cutArg a b X) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _ |>.hasDerivAt
  have hθ := hst.comp_hasFDerivAt X hq
  have h2 := hθ.pow 2
  have e : (fun Y : R3 => cut2 a b ‖Y‖ ^ 2) = fun Y => (Real.smoothTransition ∘ cutArg a b) Y ^ 2 :=
    rfl
  rw [e, h2.fderiv]
  simp [cut2, cutArg, EuclideanSpace.inner_single_right]
  ring

/-- The derivative of `Real.smoothTransition` at `y` is nonnegative. -/
theorem deriv_smoothTransition_nonneg (y : ℝ) : 0 ≤ deriv Real.smoothTransition y :=
  Real.smoothTransition.monotone.deriv_nonneg

/-- If `1 < y`, then the derivative of `Real.smoothTransition` at `y` vanishes. -/
theorem deriv_smoothTransition_of_one_lt {y : ℝ} (hy : 1 < y) :
    deriv Real.smoothTransition y = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 :=
    (lt_mem_nhds hy).mono fun z hz => Real.smoothTransition.one_of_one_le hz.le
  rw [h.deriv_eq]
  simp

/-- **Sign of the boundary term**: `Σᵢ ∂ᵢ(θ²) Re⟨v, Aᵢ v⟩ ≤ 0` for the cutoff `θ = cut2 a b`,
`ξ* ≤ a < b` (outgoing characteristics beyond the sonic point). -/
theorem sum_fderiv_cut2_sq_mul_le {a b : ℝ} (ha : sonicPt P ≤ a) (hab : a < b) (X : R3)
    (v : St5) :
    ∑ i : Fin 3, fderiv ℝ (fun Y : R3 => cut2 a b ‖Y‖ ^ 2) X (e3 i) *
      RCLike.re ⟪v, Acoef (limBg P) 0 i X v⟫_ℂ ≤ 0 := by
  have ha0 : 0 < a := (sonicPt_pos P).trans_le ha
  have hd : 0 < b ^ 2 - a ^ 2 := by nlinarith
  simp only [fderiv_cut2_sq]
  set c := 2 * cut2 a b ‖X‖ * deriv Real.smoothTransition (cutArg a b X)
  have e : ∑ i : Fin 3, c * (-(2 * X i) / (b ^ 2 - a ^ 2)) *
      RCLike.re ⟪v, Acoef (limBg P) 0 i X v⟫_ℂ =
      -(c * (2 / (b ^ 2 - a ^ 2))) *
        ∑ i : Fin 3, X i * RCLike.re ⟪v, Acoef (limBg P) 0 i X v⟫_ℂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e]
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg zero_le_two (Real.smoothTransition.nonneg _))
    (deriv_smoothTransition_nonneg _)
  by_cases hX : a ≤ ‖X‖
  · have h1 := sum_re_inner_Acoef_ge P X v
    obtain ⟨c0, hc0, hrep⟩ := P.repulsive
    have hout := outgoing_integrated P (c0 := c0) (fun ξ hξ => hrep ξ hξ) (ha.trans hX)
    have h2 : 0 ≤ ‖X‖ * (P.cx * ‖X‖ + P.U ‖X‖ - P.C ‖X‖) * ‖v‖ ^ 2 := by
      have : 0 ≤ P.cx * ‖X‖ + P.U ‖X‖ - P.C ‖X‖ := le_trans (by
        have := ha.trans hX; nlinarith) hout
      positivity
    have h3 : 0 ≤ c * (2 / (b ^ 2 - a ^ 2)) := by positivity
    nlinarith
  · have hq : 1 < cutArg a b X := by
      rw [cutArg, lt_div_iff₀ hd]
      have := norm_nonneg X
      nlinarith [not_le.1 hX]
    have : c = 0 := by simp [c, deriv_smoothTransition_of_one_lt hq]
    simp [this]

/-- `⟪Acoef (limBg P) 0 i X x, y⟫_ℂ` equals `⟪x, Acoef (limBg P) 0 i X y⟫_ℂ`. -/
theorem inner_Acoef_left (i : Fin 3) (X : R3) (x y : St5) :
    ⟪Acoef (limBg P) 0 i X x, y⟫_ℂ = ⟪x, Acoef (limBg P) 0 i X y⟫_ℂ := by
  have h : IsSelfAdjoint (Acoef (limBg P) 0 i X) :=
    isSelfAdjoint_matOf fun j l => aMat_symm i _ _ j l
  have := ContinuousLinearMap.adjoint_inner_left (Acoef (limBg P) 0 i X) y x
  rwa [ContinuousLinearMap.isSelfAdjoint_iff'.1 h] at this

/-- **The local energy inequality for `L_E`** with the weight `θ² = cut2(a, b)²`, `ξ* ≤ a < b`. -/
theorem exists_integral_LE_cut_le {a b : ℝ} (ha : sonicPt P ≤ a) (hab : a < b) :
    ∃ om : ℝ, ∀ W : R3 → St5, IsTestField W →
      ∫ X, cut2 a b ‖X‖ ^ 2 * RCLike.re ⟪LE P W X, W X⟫_ℂ ≤
        om * ∫ X, cut2 a b ‖X‖ ^ 2 * ‖W X‖ ^ 2 := by
  -- the pairing `(A, v) ↦ A v` as a real bilinear map
  set B := ContinuousLinearMap.restrictScalarsL ℂ St5 St5 ℝ ℝ
  set w : R3 → ℝ := fun X => cut2 a b ‖X‖ ^ 2
  have hw : ContDiff ℝ ∞ w := (contDiff_cut2 a b).pow 2
  have hA : ∀ i, ContDiff ℝ ∞ fun X => Acoef (limBg P) 0 i X := fun i =>
    (limBg_smooth P 0).contDiff_Acoef i
  have hZ : ContDiff ℝ ∞ fun X => Zcoef (limBg P) 0 X := (limBg_smooth P 0).contDiff_Zcoef
  set D : Fin 3 → R3 → (St5 →L[ℂ] St5) :=
    fun i X => fderiv ℝ (fun Y => Acoef (limBg P) 0 i Y) X (e3 i)
  have hD : ∀ i, Continuous (D i) := fun i =>
    ((hA i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdw : ∀ i, Continuous fun X => fderiv ℝ w X (e3 i) := fun i =>
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  -- the bound on the zero-order terms on `B̄(0, b)`
  have hg : Continuous fun X => (1 / 2 : ℝ) * ∑ i, ‖D i X‖ + ‖Zcoef (limBg P) 0 X‖ :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ => (hD i).norm)).add
      hZ.continuous.norm
  obtain ⟨K1, hK1⟩ := (isCompact_closedBall (0 : R3) b).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨|K1|, fun W hW => ?_⟩
  have hc := hW.1.continuous
  have hpd : ∀ i, Continuous (HyperbolicEquations.pd i W) := fun i =>
    (contDiff_pd hW.1 i).continuous
  have hAc : ∀ i, Continuous fun X => Acoef (limBg P) 0 i X := fun i => (hA i).continuous
  -- integration by parts in each direction
  have hibp : ∀ i, ∫ X, -(w X * RCLike.re ⟪Acoef (limBg P) 0 i X
      (HyperbolicEquations.pd i W X), W X⟫_ℂ) =
      ∫ X, (1 / 2 : ℝ) * (w X * RCLike.re ⟪W X, D i X (W X)⟫_ℂ +
        fderiv ℝ w X (e3 i) * RCLike.re ⟪W X, Acoef (limBg P) 0 i X (W X)⟫_ℂ) := by
    intro i
    have hv : ContDiff ℝ ∞ fun X => Acoef (limBg P) 0 i X (W X) :=
      B.isBoundedBilinearMap.contDiff.comp ((hA i).prodMk hW.1)
    have hI := integral_ibp hw hW.1 hW.2 hv i
    have hpdv : ∀ X, HyperbolicEquations.pd i (fun X => Acoef (limBg P) 0 i X (W X)) X =
        D i X (W X) + Acoef (limBg P) 0 i X (HyperbolicEquations.pd i W X) := by
      intro X
      have h := B.hasFDerivAt_of_bilinear
        ((hA i).differentiable (by simp) X).hasFDerivAt
        (hW.1.differentiable (by simp) X).hasFDerivAt
      simp only [HyperbolicEquations.pd, D]
      rw [show (fun X => Acoef (limBg P) 0 i X (W X)) =
        fun y => B (Acoef (limBg P) 0 i y) (W y) from rfl, h.fderiv]
      simp [B, add_comm]
    simp only [hpdv, inner_add_right, map_add] at hI
    have hs : ∀ X, RCLike.re ⟪W X, Acoef (limBg P) 0 i X (HyperbolicEquations.pd i W X)⟫_ℂ =
        RCLike.re ⟪HyperbolicEquations.pd i W X, Acoef (limBg P) 0 i X (W X)⟫_ℂ := fun X => by
      rw [← inner_Acoef_left, inner_re_symm]
    have hs2 : ∀ X, RCLike.re ⟪Acoef (limBg P) 0 i X (HyperbolicEquations.pd i W X), W X⟫_ℂ =
        RCLike.re ⟪HyperbolicEquations.pd i W X, Acoef (limBg P) 0 i X (W X)⟫_ℂ := fun X => by
      rw [inner_Acoef_left]
    simp only [hs] at hI
    simp only [hs2]
    have i1 : Integrable fun X => w X * RCLike.re ⟪HyperbolicEquations.pd i W X,
        Acoef (limBg P) 0 i X (W X)⟫_ℂ :=
      integrable_of_test (hw.continuous.mul (RCLike.continuous_re.comp ((hpd i).inner
        (hv.continuous)))) hW.2 fun X h0 => by simp [h0]
    have i2 : Integrable fun X => w X * RCLike.re ⟪W X, D i X (W X)⟫_ℂ :=
      integrable_of_test (hw.continuous.mul (RCLike.continuous_re.comp (hc.inner
        (B.continuous₂.comp ((hD i).prodMk hc))))) hW.2
        fun X h0 => by simp [h0]
    have i3 : Integrable fun X => fderiv ℝ w X (e3 i) *
        RCLike.re ⟪W X, Acoef (limBg P) 0 i X (W X)⟫_ℂ :=
      integrable_of_test ((hdw i).mul (RCLike.continuous_re.comp (hc.inner
        hv.continuous))) hW.2 fun X h0 => by simp [h0]
    have e1 : ∫ X, -(w X * (RCLike.re ⟪W X, D i X (W X)⟫_ℂ +
        RCLike.re ⟪HyperbolicEquations.pd i W X, Acoef (limBg P) 0 i X (W X)⟫_ℂ) +
        fderiv ℝ w X (e3 i) * RCLike.re ⟪W X, Acoef (limBg P) 0 i X (W X)⟫_ℂ) =
        -(∫ X, w X * RCLike.re ⟪W X, D i X (W X)⟫_ℂ) -
          (∫ X, w X * RCLike.re ⟪HyperbolicEquations.pd i W X,
            Acoef (limBg P) 0 i X (W X)⟫_ℂ) -
          ∫ X, fderiv ℝ w X (e3 i) * RCLike.re ⟪W X, Acoef (limBg P) 0 i X (W X)⟫_ℂ := by
      simp only [mul_add]
      have i12 : Integrable fun X => w X * RCLike.re ⟪W X, D i X (W X)⟫_ℂ +
          w X * RCLike.re ⟪HyperbolicEquations.pd i W X, Acoef (limBg P) 0 i X (W X)⟫_ℂ :=
        i2.add i1
      rw [integral_neg, integral_add i12 i3, integral_add i2 i1]
      ring
    rw [e1] at hI
    rw [integral_neg, integral_const_mul, integral_add i2 i3]
    linarith
  -- the energy identity
  set G : R3 → ℝ := fun X => ∑ i : Fin 3, (1 / 2 : ℝ) * (w X * RCLike.re ⟪W X, D i X (W X)⟫_ℂ +
      fderiv ℝ w X (e3 i) * RCLike.re ⟪W X, Acoef (limBg P) 0 i X (W X)⟫_ℂ) +
    w X * RCLike.re ⟪Zcoef (limBg P) 0 X (W X), W X⟫_ℂ
  have hZW : Continuous fun X => Zcoef (limBg P) 0 X (W X) :=
    B.continuous₂.comp (hZ.continuous.prodMk hc)
  have iZ : Integrable fun X => w X * RCLike.re ⟪Zcoef (limBg P) 0 X (W X), W X⟫_ℂ :=
    integrable_of_test (hw.continuous.mul (RCLike.continuous_re.comp (hZW.inner hc))) hW.2
      fun X h0 => by simp [h0]
  have iA : ∀ i, Integrable fun X => -(w X * RCLike.re ⟪Acoef (limBg P) 0 i X
      (HyperbolicEquations.pd i W X), W X⟫_ℂ) := fun i =>
    (integrable_of_test (hw.continuous.mul (RCLike.continuous_re.comp
      ((B.continuous₂.comp ((hAc i).prodMk (hpd i))).inner hc))) hW.2
      fun X h0 => by simp [h0]).neg
  have hAv : ∀ i, Continuous fun X => Acoef (limBg P) 0 i X (W X) := fun i =>
    B.continuous₂.comp ((hAc i).prodMk hc)
  have iG : ∀ i, Integrable fun X => (1 / 2 : ℝ) * (w X * RCLike.re ⟪W X, D i X (W X)⟫_ℂ +
      fderiv ℝ w X (e3 i) * RCLike.re ⟪W X, Acoef (limBg P) 0 i X (W X)⟫_ℂ) := fun i =>
    ((integrable_of_test (hw.continuous.mul (RCLike.continuous_re.comp (hc.inner
      (B.continuous₂.comp ((hD i).prodMk hc))))) hW.2
      fun X h0 => by simp [h0]).add (integrable_of_test ((hdw i).mul
        (RCLike.continuous_re.comp (hc.inner (hAv i)))) hW.2 fun X h0 => by simp [h0])).const_mul _
  have hf : ∀ X, w X * RCLike.re ⟪LE P W X, W X⟫_ℂ =
      ∑ i : Fin 3, -(w X * RCLike.re ⟪Acoef (limBg P) 0 i X (HyperbolicEquations.pd i W X),
        W X⟫_ℂ) + w X * RCLike.re ⟪Zcoef (limBg P) 0 X (W X), W X⟫_ℂ := by
    intro X
    simp only [LE, opE, inner_add_left, inner_neg_left, sum_inner, map_add, map_neg, map_sum,
      mul_add, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  have hid : ∫ X, w X * RCLike.re ⟪LE P W X, W X⟫_ℂ = ∫ X, G X := by
    simp only [hf, G]
    rw [integral_add (integrable_finsetSum _ fun i _ => iA i) iZ,
      integral_add (integrable_finsetSum _ fun i _ => iG i) iZ,
      integral_finsetSum _ fun i _ => iA i, integral_finsetSum _ fun i _ => iG i]
    simp only [hibp]
  rw [hid, ← integral_const_mul]
  have iR : Integrable fun X => |K1| * (cut2 a b ‖X‖ ^ 2 * ‖W X‖ ^ 2) :=
    (integrable_of_test (hw.continuous.mul (hc.norm.pow 2)) hW.2
      fun X h0 => by simp [h0]).const_mul _
  refine integral_mono ((integrable_finsetSum _ fun i _ => iG i).add iZ) iR fun X => ?_
  have hsign := sum_fderiv_cut2_sq_mul_le P ha hab X (W X)
  have hw0 : 0 ≤ w X := sq_nonneg _
  have hre : ∀ (M : St5 →L[ℂ] St5) (v : St5), RCLike.re ⟪v, M v⟫_ℂ ≤ ‖M‖ * ‖v‖ ^ 2 :=
    fun M v => (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
      have := M.le_opNorm v
      nlinarith [norm_nonneg v, norm_nonneg M]))
  have hre' : ∀ (M : St5 →L[ℂ] St5) (v : St5), RCLike.re ⟪M v, v⟫_ℂ ≤ ‖M‖ * ‖v‖ ^ 2 :=
    fun M v => by rw [inner_re_symm]; exact hre M v
  have hsplit : G X = (1 / 2 : ℝ) * ∑ i : Fin 3, fderiv ℝ w X (e3 i) *
      RCLike.re ⟪W X, Acoef (limBg P) 0 i X (W X)⟫_ℂ + w X * ((1 / 2 : ℝ) *
        ∑ i : Fin 3, RCLike.re ⟪W X, D i X (W X)⟫_ℂ +
          RCLike.re ⟪Zcoef (limBg P) 0 X (W X), W X⟫_ℂ) := by
    simp only [G, Finset.mul_sum]
    rw [mul_add, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hZb : (1 / 2 : ℝ) * ∑ i : Fin 3, RCLike.re ⟪W X, D i X (W X)⟫_ℂ +
      RCLike.re ⟪Zcoef (limBg P) 0 X (W X), W X⟫_ℂ ≤
      ((1 / 2 : ℝ) * ∑ i, ‖D i X‖ + ‖Zcoef (limBg P) 0 X‖) * ‖W X‖ ^ 2 := by
    have h1 : ∑ i : Fin 3, RCLike.re ⟪W X, D i X (W X)⟫_ℂ ≤ (∑ i, ‖D i X‖) * ‖W X‖ ^ 2 := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hre _ _
    have h2 := hre' (Zcoef (limBg P) 0 X) (W X)
    nlinarith
  rw [hsplit]
  have hneg : (1 / 2 : ℝ) * ∑ i : Fin 3, fderiv ℝ w X (e3 i) *
      RCLike.re ⟪W X, Acoef (limBg P) 0 i X (W X)⟫_ℂ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsign
  by_cases hX : X ∈ Metric.closedBall (0 : R3) b
  · have hK := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hK1 X hX).trans (le_abs_self K1))
    have := mul_le_mul_of_nonneg_left (hZb.trans (mul_le_mul_of_nonneg_right hK
      (sq_nonneg _))) hw0
    change _ ≤ |K1| * (w X * ‖W X‖ ^ 2)
    nlinarith
  · have : w X = 0 := by
      have hb : b ≤ ‖X‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hX; exact hX.le
      simp [w, cut2_eq_zero ((sonicPt_pos P).le.trans ha) hab hb]
    change _ ≤ |K1| * (w X * ‖W X‖ ^ 2)
    rw [this]
    simp only [zero_mul, mul_zero, add_zero]
    exact hneg

end Energy

end LinearStability

end FluidEquations.CompressibleEuler.Implosion
