import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleyWeakType

/-!
# Weak type `(1,1)` of a Calderón–Zygmund convolution operator

Let `K : ℝⁿ → ℂ` (`n ≥ 1`) be a bounded continuous kernel satisfying the **Hörmander condition**

  `∫_{‖x − c‖ > 2r} ‖K(x − y) − K(x − c)‖ dx ≤ C_H`   whenever `‖y − c‖ ≤ r`, `r > 0`,

and suppose the convolution operator `T h = K ∗ h` (`ConvolutionL2.conv K h x = ∫ K(x − y) h(y) dy`)
satisfies the `L²` bound `∫ ‖K ∗ h‖² ≤ C₂ ∫ ‖h‖²` for all integrable `h`. Then `T` is of
**weak type `(1,1)`**:

  `|{‖K ∗ f‖ > λ}| ≤ (C/λ) ‖f‖₁`   for all integrable `f` and `λ > 0`

(`CZKernel.weakType11`), with the explicit constant `C = weakConst n C_H C₂` depending only on
`n`, `C_H`, `C₂` (not on `K`). The proof is the Calderón–Zygmund method, exactly as for the
Littlewood–Paley square function (`LittlewoodPaleySquare.IsSmoothDecomposition.weakType11`):

* `f = g + b` at height `λ` (`CalderonZygmund.goodPart`, `badPart`), `‖g‖_∞ ≤ 2^n λ`, `‖g‖₁ ≤ ‖f‖₁`,
  `b = ∑_Q b_Q` with `b_Q = 𝟙_Q (f − ⨍_Q f)` on the Calderón–Zygmund cubes `Q`, `∑_Q |Q| ≤ ‖f‖₁/λ`;
* `K ∗ f = K ∗ g + K ∗ b`, so `{‖Tf‖ > λ} ⊆ {‖Tg‖ > λ/2} ∪ Ω* ∪ ({‖Tb‖ > λ/2} ∖ Ω*)`, where
  `Ω* = ⋃_Q Q*` with `Q* = closedBall c_Q (2 n 2^j)` the enlarged cubes
  (`LittlewoodPaleySquare.enlargedSet`), `|Ω*| ≤ (2n)^n |B(0,1)| ‖f‖₁/λ`;
* good part: Chebyshev and the `L²` bound, `|{‖Tg‖ > λ/2}| ≤ 4C₂ ‖g‖₂²/λ² ≤ 4C₂ 2^n ‖f‖₁/λ`;
* bad part: by the mean-zero property `K ∗ b_Q (x) = ∫_Q (K(x − y) − K(x − c_Q)) b_Q(y) dy`
  (`conv_badPart_eq`), so by the Hörmander condition `∫_{(Q*)ᶜ} ‖K ∗ b_Q‖ ≤ C_H ‖b_Q‖₁`
  (`lintegral_compl_enlargedCube_conv_le`); since `K ∗ b = ∑_Q K ∗ b_Q`
  (`conv_sub_goodPart_eq_tsum`), `∫_{(Ω*)ᶜ} ‖K ∗ b‖ ≤ C_H ∑_Q ‖b_Q‖₁ ≤ 2 C_H ‖f‖₁`
  (`lintegral_compl_enlargedSet_conv_le`), and Chebyshev gives `|{‖Tb‖ > λ/2} ∖ Ω*| ≤ 4C_H ‖f‖₁/λ`.
-/

open MeasureTheory Metric Set CalderonZygmund ConvolutionL2 LittlewoodPaleySquare
open scoped ENNReal

noncomputable section

namespace CZKernel

variable {n : ℕ}

/-! ### Elementary facts about `K ∗ h` for bounded continuous `K` and integrable `h` -/

/-- The integrand `y ↦ K(x − y) h(y)` is integrable. -/
theorem integrable_conv_integrand_of_continuous {K h : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ K (x - y) * h y) :=
  hh.bdd_mul ((hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ hK (x - y))

/-- `K ∗ h` is continuous (dominated convergence). -/
theorem continuous_conv_of_continuous {K h : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) : Continuous (conv K h) := by
  refine continuous_of_dominated (bound := fun y ↦ M * ‖h y‖) (fun x ↦
    ((hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hh.aestronglyMeasurable) (fun x ↦ Filter.Eventually.of_forall fun y ↦ ?_)
    (hh.norm.const_mul M) (Filter.Eventually.of_forall fun y ↦
      (hKc.comp (continuous_id.sub continuous_const)).mul continuous_const)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)

/-- The norm of a convolution with a bounded continuous kernel is measurable. -/
theorem measurable_enorm_conv {K h : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) :
    Measurable fun x ↦ ‖conv K h x‖ₑ :=
  (continuous_conv_of_continuous hKc hK hh).measurable.eNorm

/-- `K ∗ f = K ∗ g + K ∗ (f − g)`. -/
theorem conv_eq_conv_add_conv_sub {K f g : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f) (hg : Integrable g)
    (x : EuclideanSpace ℝ (Fin n)) :
    conv K f x = conv K g x + conv K (f - g) x := by
  unfold conv
  rw [← integral_add (integrable_conv_integrand_of_continuous hKc hK hg x)
    (integrable_conv_integrand_of_continuous hKc hK (hf.sub hg) x)]
  congr 1
  funext y
  simp only [Pi.sub_apply]
  ring

/-! ### The pieces of a bad part: the mean-zero representation -/

/-- **Mean-zero representation**: `K ∗ b_Q (x) = ∫_Q (K(x − y) − K(x − c_Q)) b_Q(y) dy`. -/
theorem conv_badPart_eq {K : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hKc : Continuous K)
    (hK : ∀ x, ‖K x‖ ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ)
    (Q : DyadicCube n) (x : EuclideanSpace ℝ (Fin n)) :
    conv K (badPart f l Q) x =
      ∫ y in Q.set, (K (x - y) - K (x - Q.corner)) * badPart f l Q y := by
  have hb : Integrable (badPart f l Q) := integrable_badPart hf Q
  have h1 : Integrable (fun y ↦ K (x - y) * badPart f l Q y) :=
    integrable_conv_integrand_of_continuous hKc hK hb x
  have h2 : Integrable (fun y ↦ K (x - Q.corner) * badPart f l Q y) := hb.const_mul _
  have h3 : ∫ y in Q.set, K (x - Q.corner) * badPart f l Q y = 0 := by
    rw [integral_const_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ badPart_of_notMem hy,
      integral_badPart, mul_zero]
  simp_rw [sub_mul]
  rw [integral_sub h1.integrableOn h2.integrableOn, h3, sub_zero, conv,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [badPart_of_notMem hy, mul_zero]]

/-- `‖K ∗ b_Q (x)‖ ≤ ∫_Q ‖K(x − y) − K(x − c_Q)‖ ‖b_Q(y)‖ dy`. -/
theorem enorm_conv_badPart_le {K : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hKc : Continuous K)
    (hK : ∀ x, ‖K x‖ ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ)
    (Q : DyadicCube n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖conv K (badPart f l Q) x‖ₑ ≤
      ∫⁻ y in Q.set, ‖K (x - y) - K (x - Q.corner)‖ₑ * ‖badPart f l Q y‖ₑ := by
  rw [conv_badPart_eq hKc hK hf l Q x]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  simp_rw [eNorm_mul]

/-- **The bad part away from its cube**: `∫_{(Q*)ᶜ} ‖K ∗ b_Q‖ ≤ C_H ‖b_Q‖₁`. -/
theorem lintegral_compl_enlargedCube_conv_le (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ}
    {M : ℝ} (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) {CH : ℝ≥0∞} (hCH : CH ≠ ∞)
    (hH : ∀ (c y : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → ‖y - c‖ ≤ r →
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ ≤ CH)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ) (Q : DyadicCube n) :
    ∫⁻ x in (enlargedCube Q)ᶜ, ‖conv K (badPart f l Q) x‖ₑ ≤
      CH * ∫⁻ x, ‖badPart f l Q x‖ₑ := by
  have hb : Integrable (badPart f l Q) := integrable_badPart hf Q
  have hr : (0 : ℝ) < n * 2 ^ Q.j := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x y ↦
    ‖K (x - y) - K (x - Q.corner)‖ₑ with hF
  have hFmeas : Measurable (Function.uncurry F) := by
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        K (p.1 - p.2) - K (p.1 - Q.corner) :=
      (hKc.comp (continuous_fst.sub continuous_snd)).sub
        (hKc.comp (continuous_fst.sub continuous_const))
    exact hc.measurable.eNorm
  have hprod : AEMeasurable (Function.uncurry fun x y ↦ F x y * ‖badPart f l Q y‖ₑ)
      ((volume.restrict (enlargedCube Q)ᶜ).prod (volume.restrict Q.set)) :=
    hFmeas.aemeasurable.mul hb.aestronglyMeasurable.eNorm.restrict.comp_snd
  calc ∫⁻ x in (enlargedCube Q)ᶜ, ‖conv K (badPart f l Q) x‖ₑ
      ≤ ∫⁻ x in (enlargedCube Q)ᶜ, ∫⁻ y in Q.set, F x y * ‖badPart f l Q y‖ₑ :=
        lintegral_mono fun x ↦ enorm_conv_badPart_le hKc hK hf l Q x
    _ = ∫⁻ y in Q.set, ∫⁻ x in (enlargedCube Q)ᶜ, F x y * ‖badPart f l Q y‖ₑ :=
        lintegral_lintegral_swap hprod
    _ = ∫⁻ y in Q.set, (∫⁻ x in (enlargedCube Q)ᶜ, F x y) * ‖badPart f l Q y‖ₑ := by
        refine lintegral_congr fun y ↦ ?_
        exact lintegral_mul_const' _ _ eNorm_ne_top
    _ ≤ ∫⁻ y in Q.set, CH * ‖badPart f l Q y‖ₑ := by
        refine setLIntegral_mono' Q.measurableSet_set fun y hy ↦ ?_
        gcongr
        rw [compl_enlargedCube]
        exact hH Q.corner y _ hr (DyadicCube.norm_sub_le_of_mem hy Q.corner_mem_set)
    _ = CH * ∫⁻ y in Q.set, ‖badPart f l Q y‖ₑ := lintegral_const_mul' _ _ hCH
    _ = CH * ∫⁻ y, ‖badPart f l Q y‖ₑ := by rw [setLIntegral_enorm_badPart]

/-- `K ∗ (f − g) = ∑_Q K ∗ b_Q` pointwise. -/
theorem conv_sub_goodPart_eq_tsum {K : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hKc : Continuous K)
    (hK : ∀ x, ‖K x‖ ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    conv K (f - goodPart f l) x =
      ∑' Q : czCubes f l, conv K (badPart f l (Q : DyadicCube n)) x := by
  have hb : Integrable (f - goodPart f l) := integrable_sub_goodPart hf
  have hint := integrable_conv_integrand_of_continuous hKc hK hb x
  rw [conv, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := czSet f l)
      (fun y hy ↦ by rw [sub_goodPart_eq_zero_of_notMem hy, mul_zero]),
    ← iUnion_czCubes_subtype,
    integral_iUnion (fun Q ↦ Q.val.measurableSet_set) pairwise_disjoint_czCubes_subtype
      hint.integrableOn]
  refine tsum_congr fun Q ↦ ?_
  rw [← integral_indicator Q.val.measurableSet_set, conv]
  congr 1
  funext y
  rw [Set.indicator_mul_right, indicator_sub_goodPart Q.property]

/-! ### The bad part outside `Ω*` -/

/-- `∫_{(Ω*)ᶜ} ‖K ∗ (f − g)‖ ≤ 2 C_H ‖f‖₁`. -/
theorem lintegral_compl_enlargedSet_conv_le (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ}
    {M : ℝ} (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) {CH : ℝ≥0∞} (hCH : CH ≠ ∞)
    (hH : ∀ (c y : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → ‖y - c‖ ≤ r →
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ ≤ CH)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ) :
    ∫⁻ x in (enlargedSet f l)ᶜ, ‖conv K (f - goodPart f l) x‖ₑ ≤ 2 * CH * ∫⁻ x, ‖f x‖ₑ := by
  have hmeas : ∀ Q : czCubes f l, AEMeasurable
      (fun x ↦ ‖conv K (badPart f l (Q : DyadicCube n)) x‖ₑ)
      (volume.restrict (enlargedSet f l)ᶜ) := fun Q ↦
    (measurable_enorm_conv hKc hK (integrable_badPart hf _)).aemeasurable
  calc ∫⁻ x in (enlargedSet f l)ᶜ, ‖conv K (f - goodPart f l) x‖ₑ
      ≤ ∫⁻ x in (enlargedSet f l)ᶜ,
          ∑' Q : czCubes f l, ‖conv K (badPart f l (Q : DyadicCube n)) x‖ₑ := by
        refine lintegral_mono fun x ↦ ?_
        rw [conv_sub_goodPart_eq_tsum hKc hK hf l x]
        exact eNorm_tsum_le_tsum_eNorm
    _ = ∑' Q : czCubes f l, ∫⁻ x in (enlargedSet f l)ᶜ,
          ‖conv K (badPart f l (Q : DyadicCube n)) x‖ₑ := lintegral_tsum hmeas
    _ ≤ ∑' Q : czCubes f l, ∫⁻ x in (enlargedCube (Q : DyadicCube n))ᶜ,
          ‖conv K (badPart f l (Q : DyadicCube n)) x‖ₑ :=
        tsum_le_tsum fun Q ↦ lintegral_mono_set (compl_enlargedSet_subset Q.property)
    _ ≤ ∑' Q : czCubes f l, CH * ∫⁻ x, ‖badPart f l (Q : DyadicCube n) x‖ₑ :=
        tsum_le_tsum fun Q ↦
          lintegral_compl_enlargedCube_conv_le hn hKc hK hCH hH hf l Q
    _ = CH * ∑' Q : czCubes f l, ∫⁻ x, ‖badPart f l (Q : DyadicCube n) x‖ₑ := ENNReal.tsum_mul_left
    _ ≤ CH * (2 * ∫⁻ x, ‖f x‖ₑ) := by gcongr; exact tsum_lintegral_enorm_badPart_le
    _ = 2 * CH * ∫⁻ x, ‖f x‖ₑ := by ring

/-! ### Assembly -/

/-- The weak type `(1,1)` constant: `4 C₂ 2^n + (2n)^n |B(0,1)| + 4 C_H + 1`. -/
def weakConst (n : ℕ) (CH : ℝ≥0∞) (C₂ : ℝ) : ℝ :=
  4 * C₂ * 2 ^ n + (2 * n : ℝ) ^ n * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal +
    4 * CH.toReal + 1

/-- The constant of the weak-type estimate is positive. -/
theorem weakConst_pos (n : ℕ) (CH : ℝ≥0∞) {C₂ : ℝ} (hC₂ : 0 ≤ C₂) : 0 < weakConst n CH C₂ := by
  unfold weakConst
  positivity

/-- Chebyshev for the square: `|{ε < S}| ≤ (∫ S²)/ε²`. -/
theorem volume_lt_le_lintegral_sq_div {S : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hS : Measurable S)
    {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hε : ε ≠ ∞) :
    volume {x | ε < S x} ≤ (∫⁻ x, S x ^ 2) / ε ^ 2 := by
  have h1 : {x | ε < S x} ⊆ {x | ε ^ 2 ≤ S x ^ 2} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact pow_le_pow_left hx.le 2
  refine (measure_mono h1).trans ?_
  exact meas_ge_le_lintegral_div (hS.pow_const 2).aemeasurable (pow_ne_zero 2 hε0)
    (ENNReal.pow_ne_top hε)

/-- **Weak type `(1,1)` for a Calderón–Zygmund convolution operator**: for `n ≥ 1`, a bounded
continuous kernel `K` with Hörmander constant `C_H` and `L²` constant `C₂`,
`|{‖K ∗ f‖ > λ}| ≤ (weakConst n C_H C₂ / λ) ‖f‖₁` for all integrable `f` and `λ > 0`. -/
theorem weakType11 (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hKc : Continuous K)
    (hK : ∀ x, ‖K x‖ ≤ M) {CH : ℝ≥0∞} (hCH : CH ≠ ∞)
    (hH : ∀ (c y : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → ‖y - c‖ ≤ r →
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ ≤ CH)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hL2 : ∀ h : EuclideanSpace ℝ (Fin n) → ℂ, Integrable h →
      ∫⁻ x, ‖conv K h x‖ₑ ^ 2 ≤ ENNReal.ofReal C₂ * ∫⁻ x, ‖h x‖ₑ ^ 2)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) {l : ℝ} (hl : 0 < l) :
    volume {x | ENNReal.ofReal l < ‖conv K f x‖ₑ} ≤
      ENNReal.ofReal (weakConst n CH C₂ / l) * ∫⁻ x, ‖f x‖ₑ := by
  set B : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hB
  have hBt : B ≠ ∞ := measure_ball_lt_top.ne
  set c₁ : ℝ := 4 * C₂ * 2 ^ n with hc₁
  set c₂ : ℝ := (2 * n : ℝ) ^ n * B.toReal with hc₂
  set c₃ : ℝ := 4 * CH.toReal with hc₃
  have hconst : weakConst n CH C₂ = c₁ + c₂ + c₃ + 1 := rfl
  set g := goodPart f l with hg
  set b := f - goodPart f l with hb
  have hgi : Integrable g := integrable_goodPart hf
  have hbi : Integrable b := integrable_sub_goodPart hf
  set I : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ with hI
  have hl2 : 0 < l / 2 := by positivity
  have hl2' : ENNReal.ofReal (l / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hl2).ne'
  -- the splitting
  have hsplit : {x | ENNReal.ofReal l < ‖conv K f x‖ₑ} ⊆
      {x | ENNReal.ofReal (l / 2) < ‖conv K g x‖ₑ} ∪
        (enlargedSet f l ∪ ({x | ENNReal.ofReal (l / 2) < ‖conv K b x‖ₑ} ∩
          (enlargedSet f l)ᶜ)) := by
    intro x hx
    have hle : ‖conv K f x‖ₑ ≤ ‖conv K g x‖ₑ + ‖conv K b x‖ₑ := by
      rw [conv_eq_conv_add_conv_sub hKc hK hf hgi x]
      exact eNorm_add_le _ _
    rcases MarcinkiewiczWeak11.lt_half_or_lt_half hl hle hx with h1 | h2
    · exact Or.inl h1
    · by_cases hΩ : x ∈ enlargedSet f l
      · exact Or.inr (Or.inl hΩ)
      · exact Or.inr (Or.inr ⟨h2, hΩ⟩)
  -- the good part
  have hgood : volume {x | ENNReal.ofReal (l / 2) < ‖conv K g x‖ₑ} ≤
      ENNReal.ofReal (c₁ / l) * I := by
    refine (volume_lt_le_lintegral_sq_div (measurable_enorm_conv hKc hK hgi) hl2'
      ENNReal.ofReal_ne_top).trans ?_
    have h2 := lintegral_enorm_goodPart_sq_le hn hf hl (l := l)
    calc (∫⁻ x, ‖conv K g x‖ₑ ^ 2) / ENNReal.ofReal (l / 2) ^ 2
        ≤ ENNReal.ofReal C₂ * (2 ^ n * ENNReal.ofReal l * I) / ENNReal.ofReal (l / 2) ^ 2 := by
          gcongr
          exact (hL2 g hgi).trans (by gcongr)
      _ = ENNReal.ofReal (C₂ * (2 ^ n * l) / (l / 2) ^ 2) * I := by
          have e : ENNReal.ofReal (C₂ * (2 ^ n * l) / (l / 2) ^ 2) =
              ENNReal.ofReal C₂ * (2 ^ n * ENNReal.ofReal l) / ENNReal.ofReal (l / 2) ^ 2 := by
            conv_lhs => rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul hC₂,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
              ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hl2.le]
          rw [e]
          simp only [div_eq_mul_inv]
          ring
      _ = ENNReal.ofReal (c₁ / l) * I := by
          congr 2
          rw [hc₁]
          field_simp
          ring
  -- the enlarged cubes
  have hΩ : volume (enlargedSet f l) ≤ ENNReal.ofReal (c₂ / l) * I := by
    refine (volume_enlargedSet_le hl).trans (le_of_eq ?_)
    rw [← hB, hc₂, ENNReal.ofReal_div_of_pos hl, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hBt, div_eq_mul_inv, div_eq_mul_inv]
    ring
  -- the bad part outside `Ω*`
  have hbadpart : volume ({x | ENNReal.ofReal (l / 2) < ‖conv K b x‖ₑ} ∩
      (enlargedSet f l)ᶜ) ≤ ENNReal.ofReal (c₃ / l) * I := by
    refine (volume_inter_compl_le (measurable_enorm_conv hKc hK hbi) hl).trans ?_
    calc (∫⁻ x in (enlargedSet f l)ᶜ, ‖conv K b x‖ₑ) / ENNReal.ofReal (l / 2)
        ≤ (2 * CH * I) / ENNReal.ofReal (l / 2) :=
          ENNReal.div_le_div_right (lintegral_compl_enlargedSet_conv_le hn hKc hK hCH hH hf l) _
      _ = ENNReal.ofReal (c₃ / l) * I := by
          have e : c₃ / l = (2 * CH.toReal) / (l / 2) := by rw [hc₃]; field_simp; ring
          rw [e, ENNReal.ofReal_div_of_pos hl2, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal hCH, ENNReal.ofReal_ofNat]
          simp only [div_eq_mul_inv]
          ring
  -- sum
  calc volume {x | ENNReal.ofReal l < ‖conv K f x‖ₑ}
      ≤ volume ({x | ENNReal.ofReal (l / 2) < ‖conv K g x‖ₑ} ∪
          (enlargedSet f l ∪ ({x | ENNReal.ofReal (l / 2) < ‖conv K b x‖ₑ} ∩
            (enlargedSet f l)ᶜ))) := measure_mono hsplit
    _ ≤ volume {x | ENNReal.ofReal (l / 2) < ‖conv K g x‖ₑ} +
          (volume (enlargedSet f l) +
            volume ({x | ENNReal.ofReal (l / 2) < ‖conv K b x‖ₑ} ∩ (enlargedSet f l)ᶜ)) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal (c₁ / l) * I + (ENNReal.ofReal (c₂ / l) * I + ENNReal.ofReal (c₃ / l) * I) :=
        add_le_add hgood (add_le_add hΩ hbadpart)
    _ = ENNReal.ofReal ((c₁ + c₂ + c₃) / l) * I := by
        rw [add_div, add_div, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        ring
    _ ≤ ENNReal.ofReal (weakConst n CH C₂ / l) * I := by
        rw [hconst]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (by linarith) hl.le)) _

end CZKernel

end
