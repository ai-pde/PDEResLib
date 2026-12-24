import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Defs
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic

/-!
# The Gagliardo seminorm: algebra, Fatou's lemma, integral formulas

Basic theory of the difference quotient `PDEResLib.fracDiffQuot p s g` and of the Gagliardo
(Sobolev–Slobodeckij) seminorm `PDEResLib.fracDiffENorm μ Ω p s g = [g]_{W^{s,p}(Ω)}`
(`Sobolev/Fractional/Defs.lean`), for a real normed space `E`, a measure `μ`, an arbitrary set
`Ω ⊆ E`, values in any real normed space `G`, and every exponent `p` (including `p = ∞`, the a.e.
Hölder seminorm). Here `n = dim E`.

## Main results

* The difference quotient: linearity (`fracDiffQuot_add`, `fracDiffQuot_const_smul`, ...), its
  norm `‖g x - g y‖ / ‖x - y‖^{s + n/p}` (`norm_fracDiffQuot`, `enorm_fracDiffQuot`,
  `enorm_fracDiffQuot_rpow`, `norm_fracDiffQuot_swap`), the pointwise bound under a Lipschitz map
  (`norm_fracDiffQuot_comp_le`), and measurability (`fracDiffQuot_congr_ae`,
  `MeasureTheory.StronglyMeasurable.fracDiffQuot`,
  `MeasureTheory.AEStronglyMeasurable.fracDiffQuot`).
* Seminorm identities which hold for every `g`: `fracDiffENorm_zero`, `fracDiffENorm_const`,
  `fracDiffENorm_neg`, `fracDiffENorm_const_smul`, `fracDiffENorm_congr_ae`,
  `fracDiffENorm_mono_set` (any sets `Ω' ⊆ Ω`), comparison of increments
  (`fracDiffENorm_le_mul_of_norm_sub_le`, `fracDiffENorm_congr_norm`,
  `fracDiffENorm_continuousLinearMap_comp_le`, `fracDiffENorm_linearIsometry_comp`), the `p = ∞`
  form `fracDiffENorm_top` (ess sup of `‖g x - g y‖ / ‖x - y‖ˢ`), the single integral over `Ω × Ω`
  `fracDiffENorm_rpow_eq_lintegral_prod` (`0 < p < ∞`), and `fracDiffENorm_of_subsingleton`.
* For a.e. strongly measurable functions: the triangle inequality `fracDiffENorm_add_le`,
  `fracDiffENorm_sub_le` (`1 ≤ p`), for finite sums `fracDiffENorm_sum_le` and
  `fracDiffENorm_le_mul_sum_of_norm_sub_le` (`[f] ≤ C Σᵢ [gᵢ]` when the increments of `f` are
  bounded by `C Σᵢ` those of the `gᵢ`), `memLp_fracDiffQuot`, `fracDiffENorm_eq_zero_iff`.
* **Fatou and lower semicontinuity**: `fracDiffENorm_le_liminf`, `fracDiffENorm_le_of_tendsto_ae`,
  `fracDiffENorm_le_of_tendsto` (along `Lᵖ(Ω)` convergence), `lowerSemicontinuous_fracDiffENorm`.
* **Integral formulas** (`0 < p < ∞`): `fracDiffENorm_rpow_eq_lintegral`,
  `fracDiffENorm_eq_lintegral` (`∫_Ω ∫_Ω ‖g x - g y‖ᵖ / ‖x - y‖^{n + sp}`),
  `fracDiffENorm_le_lintegral` (no measurability), and on the whole space for an invariant `μ` the
  **translation form** `fracDiffENorm_rpow_eq_lintegral_translation`
  (`[g]ᵖ = ∫ ‖g(· + h) - g‖_{Lᵖ}ᵖ / ‖h‖^{n + sp} dh`).
* `fracDiffQuot_ae_eq_of_tendsto`: closedness of the graph of the difference quotient
  (`gₙ → g` in `Lᵖ(Ω)` and `fracDiffQuot p s gₙ → Q` in `Lᵖ(Ω × Ω)` give `fracDiffQuot p s g = Q`).
* `fracDiffENorm_two_toFrobenius_sq`: for `p = 2` and an inner-product space `E`, the seminorm of a
  multilinear-map-valued function in the Frobenius norm is the `ℓ²` sum of those of its values on
  basis tuples.
* `fracDiffENorm_normed_convolution_le`: mollification does not increase the seminorm on the whole
  space (additive Haar measure, `1 ≤ p < ∞`).

## Implementation notes

The seminorm is given by the lower-integral formula for the extended Lᵖ seminorm. Identities that hold for every `g` carry no
measurability hypothesis; subadditivity and Fatou's lemma need `AEStronglyMeasurable g
(μ.restrict Ω)`. Results on products of restricted measures assume `[SFinite μ]`.
-/

open MeasureTheory TopologicalSpace Filter Set Topology
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

/-! ### The difference quotient -/

section DiffQuot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {p : ℝ≥0∞} {s : ℝ} {f g : E → G}

/-- The real dimension of `E`, as a real number. -/
local notation "n" => (Module.finrank ℝ E : ℝ)

/-- Unfolding `fracDiffQuot`. -/
theorem fracDiffQuot_apply (z : E × E) :
    fracDiffQuot p s g z = (‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) : ℝ) • (g z.1 - g z.2) :=
  rfl

/-- The difference quotient vanishes on the diagonal. -/
@[simp]
theorem fracDiffQuot_diag (x : E) : fracDiffQuot p s g (x, x) = 0 := by
  simp [fracDiffQuot]

/-- The difference quotient of a constant function vanishes. -/
@[simp]
theorem fracDiffQuot_const (c : G) : fracDiffQuot p s (fun _ : E => c) = 0 := by
  ext z
  simp [fracDiffQuot]

/-- The difference quotient of `0` vanishes. -/
@[simp]
theorem fracDiffQuot_zero : fracDiffQuot p s (0 : E → G) = 0 :=
  fracDiffQuot_const 0

/-- The difference quotient is odd in `g`. -/
theorem fracDiffQuot_neg (g : E → G) : fracDiffQuot p s (-g) = -fracDiffQuot p s g := by
  ext z
  simp only [fracDiffQuot, Pi.neg_apply]
  rw [← smul_neg, neg_sub, neg_sub_neg]

/-- The difference quotient is additive in `g`. -/
theorem fracDiffQuot_add (f g : E → G) :
    fracDiffQuot p s (f + g) = fracDiffQuot p s f + fracDiffQuot p s g := by
  ext z
  simp only [fracDiffQuot, Pi.add_apply, ← smul_add]
  congr 1
  abel

/-- The difference quotient commutes with subtraction. -/
theorem fracDiffQuot_sub (f g : E → G) :
    fracDiffQuot p s (f - g) = fracDiffQuot p s f - fracDiffQuot p s g := by
  rw [sub_eq_add_neg, fracDiffQuot_add, fracDiffQuot_neg, ← sub_eq_add_neg]

/-- The difference quotient is homogeneous for any scalar field acting on `G`. -/
theorem fracDiffQuot_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 G]
    [SMulCommClass ℝ 𝕜 G] (c : 𝕜) (g : E → G) :
    fracDiffQuot p s (c • g) = c • fracDiffQuot p s g := by
  ext z
  simp only [fracDiffQuot, Pi.smul_apply, ← smul_sub]
  exact smul_comm _ _ _

/-- The norm of the difference quotient: `‖g x - g y‖ / ‖x - y‖^{s + n/p}` (both sides vanish on
the diagonal). -/
theorem norm_fracDiffQuot (z : E × E) :
    ‖fracDiffQuot p s g z‖ = ‖g z.1 - g z.2‖ / ‖z.1 - z.2‖ ^ (s + n * p⁻¹.toReal) := by
  rw [fracDiffQuot_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_neg (norm_nonneg _), inv_mul_eq_div]

/-- The extended norm of the difference quotient: `‖g x - g y‖ₑ / ‖x - y‖ₑ^{s + n/p}`. -/
theorem enorm_fracDiffQuot (z : E × E) :
    ‖fracDiffQuot p s g z‖ₑ = ‖g z.1 - g z.2‖ₑ / ‖z.1 - z.2‖ₑ ^ (s + n * p⁻¹.toReal) := by
  rcases eq_or_ne z.1 z.2 with h | h
  · obtain ⟨x, y⟩ := z
    simp only at h
    subst h
    simp
  have hr : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  rw [← ofReal_norm, norm_fracDiffQuot, ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hr _),
    ofReal_norm, ← ENNReal.ofReal_rpow_of_pos hr, ofReal_norm]

/-- The `p`-th power of the extended norm of the difference quotient, `0 < p < ∞`:
`‖g x - g y‖ₑᵖ / ‖x - y‖ₑ^{n + sp}`. -/
theorem enorm_fracDiffQuot_rpow (hp0 : p ≠ 0) (hp : p ≠ ⊤) (z : E × E) :
    ‖fracDiffQuot p s g z‖ₑ ^ p.toReal =
      ‖g z.1 - g z.2‖ₑ ^ p.toReal / ‖z.1 - z.2‖ₑ ^ (n + s * p.toReal) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [enorm_fracDiffQuot, ENNReal.div_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul]
  congr 2
  rw [ENNReal.toReal_inv, add_mul, mul_assoc, inv_mul_cancel₀ hq.ne', mul_one, add_comm]

/-- **Pointwise comparison under a Lipschitz map**: if `‖Φ x - Φ y‖ ≤ L ‖x - y‖` and
`s + n/p ≥ 0`, then `‖Q_{g ∘ Φ}(x, y)‖ ≤ L^{s + n/p} ‖Q_g(Φ x, Φ y)‖`. -/
theorem norm_fracDiffQuot_comp_le (he : 0 ≤ s + n * p⁻¹.toReal) {Φ : E → E} {L : ℝ≥0}
    (g : E → G) (z : E × E) (hz : ‖Φ z.1 - Φ z.2‖ ≤ L * ‖z.1 - z.2‖) :
    ‖fracDiffQuot p s (g ∘ Φ) z‖ ≤
      (L : ℝ) ^ (s + n * p⁻¹.toReal) * ‖fracDiffQuot p s g (Prod.map Φ Φ z)‖ := by
  rw [norm_fracDiffQuot, norm_fracDiffQuot]
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
  set e := s + n * p⁻¹.toReal
  rcases eq_or_ne (g (Φ z.1)) (g (Φ z.2)) with h | h
  · rw [h, sub_self, norm_zero, zero_div, zero_div, mul_zero]
  have hΦ : Φ z.1 ≠ Φ z.2 := fun h' => h (by rw [h'])
  have hz' : z.1 ≠ z.2 := fun h' => hΦ (by rw [h'])
  have h₁ : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hz')
  have h₂ : 0 < ‖Φ z.1 - Φ z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hΦ)
  have h₃ : ‖Φ z.1 - Φ z.2‖ ^ e ≤ (L : ℝ) ^ e * ‖z.1 - z.2‖ ^ e := by
    rw [← Real.mul_rpow L.coe_nonneg h₁.le]
    exact Real.rpow_le_rpow h₂.le hz he
  rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos h₁ _) (Real.rpow_pos_of_pos h₂ _)]
  calc ‖g (Φ z.1) - g (Φ z.2)‖ * ‖Φ z.1 - Φ z.2‖ ^ e
      ≤ ‖g (Φ z.1) - g (Φ z.2)‖ * ((L : ℝ) ^ e * ‖z.1 - z.2‖ ^ e) :=
        mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)
    _ = _ := by ring

variable [MeasurableSpace E]

/-- Difference quotients of functions which are a.e. equal for `ν` are a.e. equal for `ν ⊗ ν`. -/
theorem fracDiffQuot_congr_ae {ν : Measure E} (h : f =ᵐ[ν] g) :
    fracDiffQuot p s f =ᵐ[ν.prod ν] fracDiffQuot p s g := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp h,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp h] with z h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  simp only [fracDiffQuot, h₁, h₂]

variable [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- The difference quotient of a strongly measurable function is strongly measurable. -/
theorem _root_.MeasureTheory.StronglyMeasurable.fracDiffQuot (hg : StronglyMeasurable g)
    (p : ℝ≥0∞) (s : ℝ) : StronglyMeasurable (fracDiffQuot p s g) := by
  have h : Measurable fun z : E × E => ‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) :=
    ((continuous_fst.sub continuous_snd).norm.measurable).pow_const _
  exact h.stronglyMeasurable.smul
    ((hg.comp_measurable measurable_fst).sub (hg.comp_measurable measurable_snd))

/-- The difference quotient of an a.e. strongly measurable function is a.e. strongly measurable
for the product measure. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.fracDiffQuot {ν : Measure E}
    (hg : AEStronglyMeasurable g ν) (p : ℝ≥0∞) (s : ℝ) :
    AEStronglyMeasurable (fracDiffQuot p s g) (ν.prod ν) :=
  (hg.stronglyMeasurable_mk.fracDiffQuot p s).aestronglyMeasurable.congr
    (fracDiffQuot_congr_ae hg.ae_eq_mk).symm

end DiffQuot

/-! ### The Gagliardo seminorm: algebra, sets, a.e. congruence -/

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {μ : Measure E} {Ω Ω' : Set E} {p : ℝ≥0∞} {s : ℝ} {f g : E → G}

/-- The real dimension of `E`, as a real number. -/
local notation "n" => (Module.finrank ℝ E : ℝ)

/-- On the whole space, `[g]_{W^{s,p}(E)} = ‖fracDiffQuot p s g‖_{Lᵖ(μ ⊗ μ)}`. -/
@[simp]
theorem fracDiffENorm_univ :
    fracDiffENorm μ univ p s g = eLpNormWithoutMeasurability (fracDiffQuot p s g) p (μ.prod μ) := by
  rw [fracDiffENorm, Measure.restrict_univ]

/-- Constant functions have vanishing seminorm. -/
@[simp]
theorem fracDiffENorm_const (c : G) : fracDiffENorm μ Ω p s (fun _ : E => c) = 0 := by
  simp [fracDiffENorm]

/-- `[0]_{W^{s,p}(Ω)} = 0`. -/
@[simp]
theorem fracDiffENorm_zero : fracDiffENorm μ Ω p s (0 : E → G) = 0 :=
  fracDiffENorm_const 0

/-- `[-g]_{W^{s,p}(Ω)} = [g]_{W^{s,p}(Ω)}`, for every `g`. -/
@[simp]
theorem fracDiffENorm_neg (g : E → G) : fracDiffENorm μ Ω p s (-g) = fracDiffENorm μ Ω p s g := by
  rw [fracDiffENorm, fracDiffQuot_neg, fracDiffENorm]
  exact eLpNormWithoutMeasurability_congr_eNorm_ae
    (Eventually.of_forall fun z => eNorm_neg (fracDiffQuot p s g z))

/-- **Homogeneity**, for every `g` and any normed field of scalars acting on `G`:
`[c g]_{W^{s,p}(Ω)} = ‖c‖ [g]_{W^{s,p}(Ω)}`. -/
theorem fracDiffENorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 G]
    [SMulCommClass ℝ 𝕜 G] (c : 𝕜) (g : E → G) :
    fracDiffENorm μ Ω p s (c • g) = ‖c‖ₑ * fracDiffENorm μ Ω p s g := by
  rw [fracDiffENorm, fracDiffQuot_const_smul, eLpNormWithoutMeasurability_const_smul, fracDiffENorm]

/-- The seminorm only depends on the a.e. class of `g` on `Ω` (no measurability needed). -/
theorem fracDiffENorm_congr_ae (h : f =ᵐ[μ.restrict Ω] g) :
    fracDiffENorm μ Ω p s f = fracDiffENorm μ Ω p s g :=
  eLpNormWithoutMeasurability_congr_ae (fracDiffQuot_congr_ae h)

/-- **Comparison of increments**: if `‖f x - f y‖ ≤ C ‖g x - g y‖` for all `x, y`, then
`[f]_{W^{s,p}(Ω)} ≤ C [g]_{W^{s,p}(Ω)}`. The values of `f` and `g` may lie in different spaces. -/
theorem fracDiffENorm_le_mul_of_norm_sub_le {f : E → G'} {C : ℝ≥0}
    (h : ∀ x y, ‖f x - f y‖ ≤ C * ‖g x - g y‖) :
    fracDiffENorm μ Ω p s f ≤ C * fracDiffENorm μ Ω p s g := by
  have hquot : ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω),
      ‖fracDiffQuot p s f z‖ ≤ (C : ℝ) * ‖fracDiffQuot p s g z‖ :=
    Eventually.of_forall fun z => by
      rw [norm_fracDiffQuot, norm_fracDiffQuot, mul_div_assoc']
      exact div_le_div_of_nonneg_right (h z.1 z.2) (Real.rpow_nonneg (norm_nonneg _) _)
  simpa [fracDiffENorm] using eLpNormWithoutMeasurability_le_mul_of_ae_le_mul (p := p) hquot

/-- If `‖f x - f y‖ = ‖g x - g y‖` for all `x, y`, the seminorms of `f` and `g` agree. -/
theorem fracDiffENorm_congr_norm {f : E → G'} (h : ∀ x y, ‖f x - f y‖ = ‖g x - g y‖) :
    fracDiffENorm μ Ω p s f = fracDiffENorm μ Ω p s g := by
  refine eLpNormWithoutMeasurability_congr_eNorm_ae (Eventually.of_forall fun z => ?_)
  rw [← ofReal_norm, ← ofReal_norm, norm_fracDiffQuot, norm_fracDiffQuot, h]

/-- `[g]_{W^{s,p}(Ω)}ᵖ` as a single integral over `Ω × Ω`, for every `g` and `0 < p < ∞`:
`∫ ‖g x - g y‖ᵖ / ‖x - y‖^{n + sp} d(μ|_Ω ⊗ μ|_Ω)`. -/
theorem fracDiffENorm_rpow_eq_lintegral_prod (hp0 : p ≠ 0) (hp : p ≠ ⊤) (g : E → G) :
    fracDiffENorm μ Ω p s g ^ p.toReal = ∫⁻ z, ‖g z.1 - g z.2‖ₑ ^ p.toReal /
      ‖z.1 - z.2‖ₑ ^ (n + s * p.toReal) ∂((μ.restrict Ω).prod (μ.restrict Ω)) := by
  rw [fracDiffENorm, eLpNormWithoutMeasurability_eq_lintegral hp0 hp, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ENNReal.toReal_pos hp0 hp).ne', ENNReal.rpow_one]
  simp only [enorm_fracDiffQuot_rpow hp0 hp]

/-- On a trivial space every Gagliardo seminorm vanishes. -/
theorem fracDiffENorm_of_subsingleton [Subsingleton E] (g : E → G) :
    fracDiffENorm μ Ω p s g = 0 := by
  have h : fracDiffQuot p s g = 0 := funext fun z => by
    simp [fracDiffQuot_apply, Subsingleton.elim z.1 z.2]
  rw [fracDiffENorm, h, eLpNormWithoutMeasurability_zero]

section Restrict

variable [SFinite μ]

/-- **Restriction**: `[g]_{W^{s,p}(Ω')} ≤ [g]_{W^{s,p}(Ω)}` for `Ω' ⊆ Ω`, for every `g` and
arbitrary sets. -/
theorem fracDiffENorm_mono_set (h : Ω' ⊆ Ω) (g : E → G) :
    fracDiffENorm μ Ω' p s g ≤ fracDiffENorm μ Ω p s g :=
  eLpNormWithoutMeasurability_mono_measure (Measure.prod_mono (Measure.restrict_mono h le_rfl)
    (Measure.restrict_mono h le_rfl))

/-- The seminorm on a set is at most the seminorm on the whole space. -/
theorem fracDiffENorm_le_univ (g : E → G) :
    fracDiffENorm μ Ω p s g ≤ fracDiffENorm μ univ p s g :=
  fracDiffENorm_mono_set (subset_univ Ω) g

end Restrict

variable [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- **Triangle inequality** (`1 ≤ p`) for a.e. strongly measurable `f, g` (the seminorm is a lower
integral, which is not subadditive on non-measurable functions). -/
theorem fracDiffENorm_add_le (hp : 1 ≤ p) (hf : AEStronglyMeasurable f (μ.restrict Ω))
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s (f + g) ≤ fracDiffENorm μ Ω p s f + fracDiffENorm μ Ω p s g := by
  simp only [fracDiffENorm, fracDiffQuot_add]
  rw [eLpNormWithoutMeasurability_eq ((hf.fracDiffQuot p s).add (hg.fracDiffQuot p s)),
    eLpNormWithoutMeasurability_eq (hf.fracDiffQuot p s),
    eLpNormWithoutMeasurability_eq (hg.fracDiffQuot p s)]
  exact eLpNorm_add_le hp

/-- `[f - g]_{W^{s,p}(Ω)} ≤ [f]_{W^{s,p}(Ω)} + [g]_{W^{s,p}(Ω)}` (`1 ≤ p`, `f, g` a.e. strongly
measurable). -/
theorem fracDiffENorm_sub_le (hp : 1 ≤ p) (hf : AEStronglyMeasurable f (μ.restrict Ω))
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s (f - g) ≤ fracDiffENorm μ Ω p s f + fracDiffENorm μ Ω p s g := by
  rw [sub_eq_add_neg, ← fracDiffENorm_neg (μ := μ) (Ω := Ω) (p := p) (s := s) g]
  exact fracDiffENorm_add_le hp hf hg.neg

/-- Finite seminorm makes the difference quotient an `Lᵖ(Ω × Ω)` function. -/
theorem memLp_fracDiffQuot (hg : AEStronglyMeasurable g (μ.restrict Ω))
    (h : fracDiffENorm μ Ω p s g < ⊤) :
    MemLp (fracDiffQuot p s g) p ((μ.restrict Ω).prod (μ.restrict Ω)) := by
  change eLpNormWithoutMeasurability (fracDiffQuot p s g) p _ < ⊤ at h
  rw [eLpNormWithoutMeasurability_eq (hg.fracDiffQuot p s)] at h
  exact h

/-- `[Σᵢ gᵢ]_{W^{s,p}(Ω)} ≤ Σᵢ [gᵢ]_{W^{s,p}(Ω)}` for finitely many a.e. strongly measurable
`gᵢ` (`1 ≤ p`). -/
theorem fracDiffENorm_sum_le {ι : Type*} (S : Finset ι) {g : ι → E → G} (hp : 1 ≤ p)
    (hg : ∀ i ∈ S, AEStronglyMeasurable (g i) (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s (fun x => ∑ i ∈ S, g i x) ≤
      ∑ i ∈ S, fracDiffENorm μ Ω p s (g i) := by
  have e : fracDiffQuot p s (fun x => ∑ i ∈ S, g i x) = ∑ i ∈ S, fracDiffQuot p s (g i) := by
    funext z
    simp only [fracDiffQuot_apply, Finset.sum_apply]
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  have hm : AEStronglyMeasurable (∑ i ∈ S, fracDiffQuot p s (g i))
      ((μ.restrict Ω).prod (μ.restrict Ω)) :=
    Finset.aestronglyMeasurable_sum _ fun i hi => (hg i hi).fracDiffQuot p s
  simp only [fracDiffENorm, e, eLpNormWithoutMeasurability_eq hm]
  exact (eLpNorm_sum_le hp).trans_eq (Finset.sum_congr rfl fun i hi =>
    (eLpNormWithoutMeasurability_eq ((hg i hi).fracDiffQuot p s)).symm)

end Algebra

/-! ### Lower semicontinuity and integral formulas -/

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} {Ω : Set E} {p : ℝ≥0∞} {s : ℝ} {g : E → G}

/-- **Fatou's lemma**: if `f j → g` a.e. on `Ω` and the `f j` are a.e. strongly measurable on
`Ω`, then `[g]_{W^{s,p}(Ω)} ≤ liminf [f j]_{W^{s,p}(Ω)}`. -/
theorem fracDiffENorm_le_liminf {f : ℕ → E → G}
    (hf : ∀ j, AEStronglyMeasurable (f j) (μ.restrict Ω))
    (h : ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    fracDiffENorm μ Ω p s g ≤ liminf (fun j => fracDiffENorm μ Ω p s (f j)) atTop := by
  have hlim : ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω),
      Tendsto (fun j => fracDiffQuot p s (f j) z) atTop (𝓝 (fracDiffQuot p s g z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with z h₁ h₂
    exact (h₁.sub h₂).const_smul _
  have hg := (aestronglyMeasurable_of_tendsto_ae atTop hf h).fracDiffQuot p s
  simp only [fracDiffENorm, eLpNormWithoutMeasurability_eq hg,
    eLpNormWithoutMeasurability_eq ((hf _).fracDiffQuot p s)]
  exact Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j => (hf j).fracDiffQuot p s) _ hg hlim

/-- **Lower semicontinuity under a.e. convergence**: if `f j → g` a.e. on `Ω` and
`[f j]_{W^{s,p}(Ω)} ≤ S` for all `j`, then `[g]_{W^{s,p}(Ω)} ≤ S`. -/
theorem fracDiffENorm_le_of_tendsto_ae {f : ℕ → E → G}
    (hf : ∀ j, AEStronglyMeasurable (f j) (μ.restrict Ω))
    (h : ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun j => f j x) atTop (𝓝 (g x))) {S : ℝ≥0∞}
    (hS : ∀ j, fracDiffENorm μ Ω p s (f j) ≤ S) : fracDiffENorm μ Ω p s g ≤ S :=
  (fracDiffENorm_le_liminf hf h).trans (liminf_le_of_frequently_le' (Frequently.of_forall hS))

/-- The real dimension of `E`, as a real number. -/
local notation "n" => (Module.finrank ℝ E : ℝ)

variable [SFinite μ]

/-- **The double-integral formula**, `0 < p < ∞`, for a.e. strongly measurable `g` (Tonelli):
`[g]_{W^{s,p}(Ω)}ᵖ = ∫_Ω ∫_Ω ‖g x - g y‖ᵖ / ‖x - y‖^{n + sp} dμ(y) dμ(x)`. -/
theorem fracDiffENorm_rpow_eq_lintegral (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s g ^ p.toReal =
      ∫⁻ x in Ω, ∫⁻ y in Ω, ‖g x - g y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ (n + s * p.toReal) ∂μ ∂μ := by
  rw [fracDiffENorm, eLpNormWithoutMeasurability_eq_lintegral hp0 hp, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ENNReal.toReal_pos hp0 hp).ne', ENNReal.rpow_one,
    lintegral_prod _ ((hg.fracDiffQuot p s).enorm.pow_const _)]
  simp only [enorm_fracDiffQuot_rpow hp0 hp]

end Integral

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} [SFinite μ] {p : ℝ≥0∞} {s : ℝ} {g : E → G}

/-- The real dimension of `E`, as a real number. -/
local notation "n" => (Module.finrank ℝ E : ℝ)

/-- **The translation form** on the whole space, for a left-invariant `μ`, `0 < p < ∞` and a.e.
strongly measurable `g`:
`[g]_{W^{s,p}(E)}ᵖ = ∫ ‖g(· + h) - g‖_{Lᵖ}ᵖ / ‖h‖^{n + sp} dμ(h)`. -/
theorem fracDiffENorm_rpow_eq_lintegral_translation [μ.IsAddLeftInvariant] (hp0 : p ≠ 0)
    (hp : p ≠ ⊤) (hg : AEStronglyMeasurable g μ) :
    fracDiffENorm μ univ p s g ^ p.toReal = ∫⁻ h,
      eLpNorm (fun x => g (x + h) - g x) p μ ^ p.toReal / ‖h‖ₑ ^ (n + s * p.toReal) ∂μ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hm := hg.stronglyMeasurable_mk
  set g₀ := hg.mk g
  have hR : ∀ h : E, eLpNorm (fun x => g (x + h) - g x) p μ =
      eLpNorm (fun x => g₀ (x + h) - g₀ x) p μ := fun h => by
    refine eLpNorm_congr_ae ?_
    filter_upwards [(measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp
      hg.ae_eq_mk, hg.ae_eq_mk] with x h₁ h₂
    simp only [Function.comp_apply] at h₁
    rw [h₁, h₂]
  simp only [hR]
  have hc : fracDiffENorm μ univ p s g = fracDiffENorm μ univ p s g₀ :=
    fracDiffENorm_congr_ae (by rw [Measure.restrict_univ]; exact hg.ae_eq_mk)
  rw [hc, fracDiffENorm_rpow_eq_lintegral hp0 hp hm.aestronglyMeasurable]
  simp only [Measure.restrict_univ]
  have hmeas : ∀ h : E, Measurable fun x => ‖g₀ (x + h) - g₀ x‖ₑ ^ p.toReal := fun h =>
    (((hm.comp_measurable (measurable_add_const h)).sub hm).enorm).pow_const _
  calc ∫⁻ x, ∫⁻ y, ‖g₀ x - g₀ y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ (n + s * p.toReal) ∂μ ∂μ
      = ∫⁻ x, ∫⁻ h, ‖g₀ (x + h) - g₀ x‖ₑ ^ p.toReal / ‖h‖ₑ ^ (n + s * p.toReal) ∂μ ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_add_left_eq_self _ x]
        congr 1
        ext h
        rw [enorm_sub_rev (g₀ x), show x - (x + h) = -h by abel, enorm_neg]
    _ = ∫⁻ h, ∫⁻ x, ‖g₀ (x + h) - g₀ x‖ₑ ^ p.toReal / ‖h‖ₑ ^ (n + s * p.toReal) ∂μ ∂μ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        refine Measurable.div ?_ ((measurable_snd.enorm).pow_const _)
        exact (((hm.comp_measurable measurable_add).sub
          (hm.comp_measurable measurable_fst)).enorm).pow_const _
    _ = _ := by
        refine lintegral_congr fun h => ?_
        simp only [div_eq_mul_inv]
        have hgh : AEStronglyMeasurable (fun x => g₀ (x + h) - g₀ x) μ :=
          ((hm.comp_measurable (measurable_add_const h)).sub hm).aestronglyMeasurable
        rw [lintegral_mul_const _ (hmeas h), eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hgh,
          ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

end Translation

/-! ### Closedness of the graph of the difference quotient -/

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Closedness of the graph of the difference quotient**: if `gₙ → g` in `Lᵖ(Ω)` and the
difference quotients `fracDiffQuot p s gₙ` converge in `Lᵖ(Ω × Ω)` to `Q`, then
`fracDiffQuot p s g = Q` a.e. on `Ω × Ω`. -/
theorem fracDiffQuot_ae_eq_of_tendsto {μ : Measure E} {Ω : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} {g : ℕ → Lp G p (μ.restrict Ω)} {g₀ : Lp G p (μ.restrict Ω)}
    (hg : Tendsto g atTop (𝓝 g₀)) {Q : ℕ → Lp G p ((μ.restrict Ω).prod (μ.restrict Ω))}
    {Q₀ : Lp G p ((μ.restrict Ω).prod (μ.restrict Ω))} (hQ : Tendsto Q atTop (𝓝 Q₀))
    (hgQ : ∀ n, fracDiffQuot p s (g n) =ᵐ[(μ.restrict Ω).prod (μ.restrict Ω)] Q n) :
    fracDiffQuot p s g₀ =ᵐ[(μ.restrict Ω).prod (μ.restrict Ω)] Q₀ := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hae'⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hQ.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
    Measure.quasiMeasurePreserving_snd.ae hae, hae', ae_all_iff.2 hgQ] with z h₁ h₂ h₃ h₄
  have h := (((h₁.sub h₂).const_smul
    (‖z.1 - z.2‖ ^ (-(s + Module.finrank ℝ E * p⁻¹.toReal)) : ℝ)).comp hms.tendsto_atTop)
  exact tendsto_nhds_unique (h.congr fun j => h₄ _) h₃

end Graph

/-! ### The Frobenius norm componentwise -/

section Frobenius

open FrobeniusMultilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end Frobenius

/-! ### Mollification -/

section Mollification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

end Mollification

end PDEResLib
