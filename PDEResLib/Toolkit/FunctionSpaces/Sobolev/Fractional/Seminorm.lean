import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Defs
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate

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
  (`[g]ᵖ = ∫ ‖g(· + h) - g‖_{Lᵖ}ᵖ / ‖h‖^{n + sp} dh`), the case `Ω = univ` of
  `fracDiffENorm_rpow_eq_lintegral_translation_restrict` on measurable sets.
* **Near the diagonal**: `enorm_sub_rpow_le_mul_div_of_norm_le`,
  `enorm_sub_rpow_le_mul_enorm_fracDiffQuot_rpow` (`‖g x - g y‖ᵖ ≤ R^{n+sp} ‖Q_g(x, y)‖ᵖ` for
  `‖x - y‖ ≤ R`) and `enorm_sub_setAverage_rpow_le_mul_lintegral` (`‖g x - ⨍_B g‖ᵖ` against
  `∫_Ω ‖g x - g z‖ᵖ / ‖x - z‖^{n + sp} dz`), from which the oscillation estimates follow.
* `fracDiffQuot_ae_eq_of_tendsto`: closedness of the graph of the difference quotient
  (`gₙ → g` in `Lᵖ(Ω)` and `fracDiffQuot p s gₙ → Q` in `Lᵖ(Ω × Ω)` give `fracDiffQuot p s g = Q`).
* `fracDiffENorm_two_toFrobenius_sq`: for `p = 2` and an inner-product space `E`, the seminorm of a
  multilinear-map-valued function in the Frobenius norm is the `ℓ²` sum of those of its values on
  basis tuples.
* `fracDiffENorm_normed_convolution_le`: mollification does not increase the seminorm on the whole
  space (additive Haar measure, `1 ≤ p < ∞`).

## Implementation notes

The seminorm is given by the lower-integral formula for the extended Lᵖ seminorm. Identities that
hold for every `g` carry no measurability hypothesis; subadditivity and Fatou's lemma need
`AEStronglyMeasurable g (μ.restrict Ω)`. Results on products of restricted measures assume
`[SFinite μ]`.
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
theorem fracDiffQuot_const (c : G) : fracDiffQuot p s (fun _ : E ↦ c) = 0 := by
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
  · simp [fracDiffQuot_apply, h]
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
  rw [ENNReal.toReal_inv, add_mul, mul_assoc, inv_mul_cancel₀ hq.ne', mul_one, add_comm]

/-- **Pointwise comparison under a Lipschitz map**: if `‖Φ x - Φ y‖ ≤ L ‖x - y‖` and
`s + n/p ≥ 0`, then `‖Q_{g ∘ Φ}(x, y)‖ ≤ L^{s + n/p} ‖Q_g(Φ x, Φ y)‖`. -/
theorem norm_fracDiffQuot_comp_le (he : 0 ≤ s + n * p⁻¹.toReal) {Φ : E → E} {L : ℝ≥0}
    (g : E → G) (z : E × E) (hz : ‖Φ z.1 - Φ z.2‖ ≤ L * ‖z.1 - z.2‖) :
    ‖fracDiffQuot p s (g ∘ Φ) z‖ ≤
      (L : ℝ) ^ (s + n * p⁻¹.toReal) * ‖fracDiffQuot p s g (Prod.map Φ Φ z)‖ := by
  rw [norm_fracDiffQuot, norm_fracDiffQuot]
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
  rcases eq_or_ne (g (Φ z.1)) (g (Φ z.2)) with h | h
  · simp [h]
  have hΦ : Φ z.1 ≠ Φ z.2 := fun h' ↦ h (by rw [h'])
  have h₁ : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h' ↦ hΦ (by rw [h']))
  have h₂ : 0 < ‖Φ z.1 - Φ z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hΦ)
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), mul_right_comm,
    ← Real.mul_rpow L.coe_nonneg h₁.le, mul_comm]
  gcongr

/-- The difference quotient is symmetric in norm: `‖Q_g(y, x)‖ = ‖Q_g(x, y)‖`. -/
theorem norm_fracDiffQuot_swap (g : E → G) (z : E × E) :
    ‖fracDiffQuot p s g z.swap‖ = ‖fracDiffQuot p s g z‖ := by
  rw [norm_fracDiffQuot, norm_fracDiffQuot, Prod.fst_swap, Prod.snd_swap, norm_sub_rev (g z.2),
    norm_sub_rev z.2]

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
  have h : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ (-(s + n * p⁻¹.toReal)) :=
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

local notation "n" => (Module.finrank ℝ E : ℝ)

/-- Unfolding `fracDiffENorm`. -/
theorem fracDiffENorm_def :
    fracDiffENorm μ Ω p s g = eLpNorm (fracDiffQuot p s g) p ((μ.restrict Ω).prod (μ.restrict Ω)) :=
  rfl

/-- On the whole space, `[g]_{W^{s,p}(E)} = ‖fracDiffQuot p s g‖_{Lᵖ(μ ⊗ μ)}`. -/
@[simp]
theorem fracDiffENorm_univ :
    fracDiffENorm μ univ p s g = eLpNorm (fracDiffQuot p s g) p (μ.prod μ) := by
  rw [fracDiffENorm, Measure.restrict_univ]

/-- Constant functions have vanishing seminorm. -/
@[simp]
theorem fracDiffENorm_const (c : G) : fracDiffENorm μ Ω p s (fun _ : E ↦ c) = 0 := by
  simp [fracDiffENorm]

/-- `[0]_{W^{s,p}(Ω)} = 0`. -/
@[simp]
theorem fracDiffENorm_zero : fracDiffENorm μ Ω p s (0 : E → G) = 0 :=
  fracDiffENorm_const 0

/-- `[-g]_{W^{s,p}(Ω)} = [g]_{W^{s,p}(Ω)}`, for every `g`. -/
@[simp]
theorem fracDiffENorm_neg (g : E → G) : fracDiffENorm μ Ω p s (-g) = fracDiffENorm μ Ω p s g := by
  rw [fracDiffENorm, fracDiffQuot_neg, eLpNorm_neg, fracDiffENorm]

/-- **Homogeneity**, for every `g` and any normed field of scalars acting on `G`:
`[c g]_{W^{s,p}(Ω)} = ‖c‖ [g]_{W^{s,p}(Ω)}`. -/
theorem fracDiffENorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 G]
    [SMulCommClass ℝ 𝕜 G] (c : 𝕜) (g : E → G) :
    fracDiffENorm μ Ω p s (c • g) = ‖c‖ₑ * fracDiffENorm μ Ω p s g := by
  rw [fracDiffENorm, fracDiffQuot_const_smul, eLpNorm_const_smul, fracDiffENorm]

/-- The seminorm only depends on the a.e. class of `g` on `Ω` (no measurability needed). -/
theorem fracDiffENorm_congr_ae (h : f =ᵐ[μ.restrict Ω] g) :
    fracDiffENorm μ Ω p s f = fracDiffENorm μ Ω p s g :=
  eLpNorm_congr_ae (fracDiffQuot_congr_ae h)

/-- **Comparison of increments**: if `‖f x - f y‖ ≤ C ‖g x - g y‖` for all `x, y`, then
`[f]_{W^{s,p}(Ω)} ≤ C [g]_{W^{s,p}(Ω)}`, if the difference quotient of `f` is a.e. strongly
measurable (`AEStronglyMeasurable.fracDiffQuot`). The values of `f` and `g` may lie in different
spaces. -/
theorem fracDiffENorm_le_mul_of_norm_sub_le {f : E → G'} {C : ℝ≥0}
    (hf : AEStronglyMeasurable (fracDiffQuot p s f) ((μ.restrict Ω).prod (μ.restrict Ω)))
    (h : ∀ x y, ‖f x - f y‖ ≤ C * ‖g x - g y‖) :
    fracDiffENorm μ Ω p s f ≤ C * fracDiffENorm μ Ω p s g := by
  have hquot : ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω),
      ‖fracDiffQuot p s f z‖ ≤ (C : ℝ) * ‖fracDiffQuot p s g z‖ :=
    Eventually.of_forall fun z ↦ by
      rw [norm_fracDiffQuot, norm_fracDiffQuot, mul_div_assoc']
      exact div_le_div_of_nonneg_right (h z.1 z.2) (Real.rpow_nonneg (norm_nonneg _) _)
  simpa [fracDiffENorm] using eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf hquot p

/-- If `‖f x - f y‖ = ‖g x - g y‖` for all `x, y`, the seminorms of `f` and `g` agree,
if their difference quotients are a.e. strongly measurable. -/
theorem fracDiffENorm_congr_norm {f : E → G'}
    (hf : AEStronglyMeasurable (fracDiffQuot p s f) ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hg : AEStronglyMeasurable (fracDiffQuot p s g) ((μ.restrict Ω).prod (μ.restrict Ω)))
    (h : ∀ x y, ‖f x - f y‖ = ‖g x - g y‖) :
    fracDiffENorm μ Ω p s f = fracDiffENorm μ Ω p s g := by
  refine eLpNorm_congr_norm_ae hf hg (Eventually.of_forall fun z ↦ ?_)
  rw [norm_fracDiffQuot, norm_fracDiffQuot, h]

omit [MeasurableSpace E] in
/-- The difference quotient commutes with continuous linear maps of the values. -/
theorem fracDiffQuot_continuousLinearMap_comp (A : G →L[ℝ] G') (g : E → G) :
    fracDiffQuot p s (fun x ↦ A (g x)) = fun z ↦ A (fracDiffQuot p s g z) := by
  funext z
  simp only [fracDiffQuot_apply, map_smul, map_sub]

/-- Postcomposition with a continuous linear map of the values:
`[A ∘ g]_{W^{s,p}(Ω)} ≤ ‖A‖ [g]_{W^{s,p}(Ω)}`. -/
theorem fracDiffENorm_continuousLinearMap_comp_le (A : G →L[ℝ] G') (g : E → G) :
    fracDiffENorm μ Ω p s (fun x ↦ A (g x)) ≤ ‖A‖ₑ * fracDiffENorm μ Ω p s g := by
  rw [fracDiffENorm, fracDiffQuot_continuousLinearMap_comp, fracDiffENorm]
  by_cases hg : AEStronglyMeasurable (fracDiffQuot p s g) ((μ.restrict Ω).prod (μ.restrict Ω))
  · rw [← ofReal_norm]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (A.continuous.comp_aestronglyMeasurable hg)
      (Eventually.of_forall fun z ↦ A.le_opNorm _) p
  · rcases eq_or_ne A 0 with rfl | hA
    · simp
    · rw [eLpNorm_of_not_aestronglyMeasurable hg, ENNReal.mul_top (by
        rw [← ofReal_norm]; exact (ENNReal.ofReal_pos.2 (norm_pos_iff.2 hA)).ne')]
      exact le_top

/-- Postcomposition with a linear isometry of the values preserves the seminorm. -/
theorem fracDiffENorm_linearIsometry_comp (A : G →ₗᵢ[ℝ] G') (g : E → G) :
    fracDiffENorm μ Ω p s (fun x ↦ A (g x)) = fracDiffENorm μ Ω p s g := by
  have e : fracDiffQuot p s (fun x ↦ A (g x)) = fun z ↦ A (fracDiffQuot p s g z) :=
    fracDiffQuot_continuousLinearMap_comp A.toContinuousLinearMap g
  rw [fracDiffENorm, e]
  exact eLpNorm_congr_norm_ae_of_iff A.isometry.isEmbedding.aestronglyMeasurable_comp_iff
    (Eventually.of_forall fun z ↦ A.norm_map _)

/-- Postcomposition with a linear isometric equivalence of the values preserves the seminorm. -/
theorem fracDiffENorm_linearIsometryEquiv_comp (A : G ≃ₗᵢ[ℝ] G') (g : E → G) :
    fracDiffENorm μ Ω p s (fun x ↦ A (g x)) = fracDiffENorm μ Ω p s g :=
  fracDiffENorm_linearIsometry_comp A.toLinearIsometry g

/-- For `p = ∞`, the seminorm is the a.e. `s`-Hölder seminorm
`ess sup_{(x, y) ∈ Ω × Ω} ‖g x - g y‖ / ‖x - y‖ˢ`. -/
theorem fracDiffENorm_top
    (hg : AEStronglyMeasurable (fracDiffQuot ⊤ s g) ((μ.restrict Ω).prod (μ.restrict Ω))) :
    fracDiffENorm μ Ω ⊤ s g = essSup (fun z : E × E ↦ ‖g z.1 - g z.2‖ₑ / ‖z.1 - z.2‖ₑ ^ s)
      ((μ.restrict Ω).prod (μ.restrict Ω)) := by
  simp [fracDiffENorm, eLpNorm_exponent_top hg, eLpNormEssSup, enorm_fracDiffQuot]

/-- The double integral is an upper bound (`0 < p < ∞`), for an arbitrary measure `μ`. -/
theorem fracDiffENorm_le_lintegral (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hg : AEStronglyMeasurable (fracDiffQuot p s g) ((μ.restrict Ω).prod (μ.restrict Ω))) :
    fracDiffENorm μ Ω p s g ≤ (∫⁻ x in Ω, ∫⁻ y in Ω,
      ‖g x - g y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ (n + s * p.toReal) ∂μ ∂μ) ^ (1 / p.toReal) := by
  rw [fracDiffENorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg]
  gcongr
  exact (lintegral_prod_le _).trans_eq (by simp only [enorm_fracDiffQuot_rpow hp0 hp])

/-- `[g]_{W^{s,p}(Ω)}ᵖ` as a single integral over `Ω × Ω`, for `0 < p < ∞` and an a.e. strongly
measurable difference quotient:
`∫ ‖g x - g y‖ᵖ / ‖x - y‖^{n + sp} d(μ|_Ω ⊗ μ|_Ω)`. -/
theorem fracDiffENorm_rpow_eq_lintegral_prod (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hg : AEStronglyMeasurable (fracDiffQuot p s g) ((μ.restrict Ω).prod (μ.restrict Ω))) :
    fracDiffENorm μ Ω p s g ^ p.toReal = ∫⁻ z, ‖g z.1 - g z.2‖ₑ ^ p.toReal /
      ‖z.1 - z.2‖ₑ ^ (n + s * p.toReal) ∂((μ.restrict Ω).prod (μ.restrict Ω)) := by
  rw [fracDiffENorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ENNReal.toReal_pos hp0 hp).ne', ENNReal.rpow_one]
  simp only [enorm_fracDiffQuot_rpow hp0 hp]

/-- On a trivial space every Gagliardo seminorm vanishes. -/
theorem fracDiffENorm_of_subsingleton [Subsingleton E] (g : E → G) :
    fracDiffENorm μ Ω p s g = 0 := by
  have h : fracDiffQuot p s g = 0 := funext fun z ↦ by
    simp [fracDiffQuot_apply, Subsingleton.elim z.1 z.2]
  rw [fracDiffENorm, h, eLpNorm_zero]

section Restrict

variable [SFinite μ]

/-- **Restriction**: `[g]_{W^{s,p}(Ω')} ≤ [g]_{W^{s,p}(Ω)}` for `Ω' ⊆ Ω`, for every `g` and
arbitrary sets. -/
theorem fracDiffENorm_mono_set (h : Ω' ⊆ Ω) (g : E → G) :
    fracDiffENorm μ Ω' p s g ≤ fracDiffENorm μ Ω p s g :=
  eLpNorm_mono_measure _ (Measure.prod_mono (Measure.restrict_mono h le_rfl)
    (Measure.restrict_mono h le_rfl))

/-- The seminorm on a set is at most the seminorm on the whole space. -/
theorem fracDiffENorm_le_univ (g : E → G) :
    fracDiffENorm μ Ω p s g ≤ fracDiffENorm μ univ p s g :=
  fracDiffENorm_mono_set (subset_univ Ω) g

end Restrict

variable [OpensMeasurableSpace E] [SecondCountableTopology E]

omit [OpensMeasurableSpace E] [SecondCountableTopology E] in
/-- **Triangle inequality** (`1 ≤ p`). No measurability is needed. -/
theorem fracDiffENorm_add_le (hp : 1 ≤ p) :
    fracDiffENorm μ Ω p s (f + g) ≤ fracDiffENorm μ Ω p s f + fracDiffENorm μ Ω p s g := by
  simpa [fracDiffENorm, fracDiffQuot_add] using eLpNorm_add_le hp

omit [OpensMeasurableSpace E] [SecondCountableTopology E] in
/-- `[f - g]_{W^{s,p}(Ω)} ≤ [f]_{W^{s,p}(Ω)} + [g]_{W^{s,p}(Ω)}` (`1 ≤ p`, `f, g` a.e. strongly
measurable). -/
theorem fracDiffENorm_sub_le (hp : 1 ≤ p) :
    fracDiffENorm μ Ω p s (f - g) ≤ fracDiffENorm μ Ω p s f + fracDiffENorm μ Ω p s g := by
  rw [sub_eq_add_neg, ← fracDiffENorm_neg (μ := μ) (Ω := Ω) (p := p) (s := s) g]
  exact fracDiffENorm_add_le hp

omit [OpensMeasurableSpace E] [SecondCountableTopology E] in
/-- Finite seminorm makes the difference quotient an `Lᵖ(Ω × Ω)` function (`p ≠ 0`). -/
theorem memLp_fracDiffQuot (hp : p ≠ 0)
    (h : fracDiffENorm μ Ω p s g < ⊤) :
    MemLp (fracDiffQuot p s g) p ((μ.restrict Ω).prod (μ.restrict Ω)) := by
  exact (memLp_iff_eLpNorm_of_ne_zero hp).2 h

omit [OpensMeasurableSpace E] [SecondCountableTopology E] in
/-- The seminorm vanishes iff `g x = g y` for a.e. `(x, y) ∈ Ω × Ω` (`p ≠ 0`). -/
theorem fracDiffENorm_eq_zero_iff (hp : p ≠ 0) :
    fracDiffENorm μ Ω p s g = 0 ↔
      ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω), g z.1 = g z.2 := by
  rw [fracDiffENorm, eLpNorm_eq_zero_iff hp]
  refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
  rw [Pi.zero_apply, ← norm_eq_zero, norm_fracDiffQuot, div_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]
  refine ⟨fun h ↦ h.elim id fun h' ↦ ?_, Or.inl⟩
  rcases (Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).1 h' with ⟨h₁, -⟩
  rw [norm_eq_zero, sub_eq_zero] at h₁
  rw [h₁]

omit [OpensMeasurableSpace E] [SecondCountableTopology E] in
/-- `[Σᵢ gᵢ]_{W^{s,p}(Ω)} ≤ Σᵢ [gᵢ]_{W^{s,p}(Ω)}` for finitely many `gᵢ` (`1 ≤ p`). -/
theorem fracDiffENorm_sum_le {ι : Type*} (S : Finset ι) {g : ι → E → G} (hp : 1 ≤ p) :
    fracDiffENorm μ Ω p s (fun x ↦ ∑ i ∈ S, g i x) ≤
      ∑ i ∈ S, fracDiffENorm μ Ω p s (g i) := by
  have e : fracDiffQuot p s (fun x ↦ ∑ i ∈ S, g i x) = ∑ i ∈ S, fracDiffQuot p s (g i) := by
    funext z
    simp only [fracDiffQuot_apply, Finset.sum_apply]
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  simpa [fracDiffENorm, e] using eLpNorm_sum_le hp

/-- **Triangle inequality for sums of increments** (`1 ≤ p`): if
`‖f x - f y‖ ≤ C Σ_{i ∈ t} ‖gᵢ x - gᵢ y‖` for all `x, y` and `f` and the `gᵢ` are a.e. strongly
measurable on `Ω`, then `[f]_{W^{s,p}(Ω)} ≤ C Σ_{i ∈ t} [gᵢ]_{W^{s,p}(Ω)}`. -/
theorem fracDiffENorm_le_mul_sum_of_norm_sub_le {ι : Type*} (t : Finset ι) {f : E → G'}
    {g : ι → E → G} {C : ℝ≥0} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable (fracDiffQuot p s f) ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hg : ∀ i ∈ t, AEStronglyMeasurable (g i) (μ.restrict Ω))
    (h : ∀ x y, ‖f x - f y‖ ≤ C * ∑ i ∈ t, ‖g i x - g i y‖) :
    fracDiffENorm μ Ω p s f ≤ C * ∑ i ∈ t, fracDiffENorm μ Ω p s (g i) := by
  set ν := (μ.restrict Ω).prod (μ.restrict Ω)
  have h₁ : fracDiffENorm μ Ω p s f ≤
      eLpNorm ((C : ℝ) • ∑ i ∈ t, fun z ↦ ‖fracDiffQuot p s (g i) z‖) p ν := by
    refine eLpNorm_mono_real hf fun z ↦ ?_
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, norm_fracDiffQuot]
    rw [← Finset.sum_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right (h z.1 z.2) (Real.rpow_nonneg (norm_nonneg _) _)
  refine h₁.trans ?_
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  gcongr
  refine (eLpNorm_sum_le hp).trans_eq ?_
  exact Finset.sum_congr rfl fun i hi ↦ eLpNorm_norm _ ((hg i hi).fracDiffQuot p s)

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
    (h : ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun j ↦ f j x) atTop (𝓝 (g x))) :
    fracDiffENorm μ Ω p s g ≤ liminf (fun j ↦ fracDiffENorm μ Ω p s (f j)) atTop := by
  have hlim : ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω),
      Tendsto (fun j ↦ fracDiffQuot p s (f j) z) atTop (𝓝 (fracDiffQuot p s g z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with z h₁ h₂
    exact (h₁.sub h₂).const_smul _
  have hg := (aestronglyMeasurable_of_tendsto_ae atTop hf h).fracDiffQuot p s
  exact Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j ↦ (hf j).fracDiffQuot p s) _ hg hlim

/-- **Lower semicontinuity under a.e. convergence**: if `f j → g` a.e. on `Ω` and
`[f j]_{W^{s,p}(Ω)} ≤ S` for all `j`, then `[g]_{W^{s,p}(Ω)} ≤ S`. -/
theorem fracDiffENorm_le_of_tendsto_ae {f : ℕ → E → G}
    (hf : ∀ j, AEStronglyMeasurable (f j) (μ.restrict Ω))
    (h : ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun j ↦ f j x) atTop (𝓝 (g x))) {S : ℝ≥0∞}
    (hS : ∀ j, fracDiffENorm μ Ω p s (f j) ≤ S) : fracDiffENorm μ Ω p s g ≤ S :=
  (fracDiffENorm_le_liminf hf h).trans (liminf_le_of_frequently_le' (Frequently.of_forall hS))

/-- **Lower semicontinuity under `Lᵖ(Ω)` convergence**: if `f j → g` in `Lᵖ(Ω)` and
`[f j]_{W^{s,p}(Ω)} ≤ S` for all `j`, then `[g]_{W^{s,p}(Ω)} ≤ S`. -/
theorem fracDiffENorm_le_of_tendsto [Fact (1 ≤ p)] {f : ℕ → Lp G p (μ.restrict Ω)}
    {u : Lp G p (μ.restrict Ω)} (hf : Tendsto f atTop (𝓝 u)) {S : ℝ≥0∞}
    (hS : ∀ j, fracDiffENorm μ Ω p s (f j) ≤ S) : fracDiffENorm μ Ω p s u ≤ S := by
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  exact fracDiffENorm_le_of_tendsto_ae (fun j ↦ Lp.aestronglyMeasurable (f (ns j))) hae
    fun j ↦ hS _

/-- The Gagliardo seminorm is **lower semicontinuous** on `Lᵖ(Ω)`. -/
theorem lowerSemicontinuous_fracDiffENorm [Fact (1 ≤ p)] :
    LowerSemicontinuous fun u : Lp G p (μ.restrict Ω) ↦ fracDiffENorm μ Ω p s u := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun S ↦ IsSeqClosed.isClosed ?_
  exact fun f u hf hu ↦ fracDiffENorm_le_of_tendsto hu hf

local notation "n" => (Module.finrank ℝ E : ℝ)

variable [SFinite μ]

/-- **The double-integral formula**, `0 < p < ∞`, for a.e. strongly measurable `g` (Tonelli):
`[g]_{W^{s,p}(Ω)}ᵖ = ∫_Ω ∫_Ω ‖g x - g y‖ᵖ / ‖x - y‖^{n + sp} dμ(y) dμ(x)`. -/
theorem fracDiffENorm_rpow_eq_lintegral (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s g ^ p.toReal =
      ∫⁻ x in Ω, ∫⁻ y in Ω, ‖g x - g y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ (n + s * p.toReal) ∂μ ∂μ := by
  rw [fracDiffENorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hg.fracDiffQuot p s),
    ← ENNReal.rpow_mul,
    one_div_mul_cancel (ENNReal.toReal_pos hp0 hp).ne', ENNReal.rpow_one,
    lintegral_prod _ ((hg.fracDiffQuot p s).eNorm.pow_const _)]
  simp only [enorm_fracDiffQuot_rpow hp0 hp]

/-- **The double-integral formula**, `0 < p < ∞`, for a.e. strongly measurable `g`:
`[g]_{W^{s,p}(Ω)} = (∫_Ω ∫_Ω ‖g x - g y‖ᵖ / ‖x - y‖^{n + sp} dμ(y) dμ(x))^{1/p}`. -/
theorem fracDiffENorm_eq_lintegral (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s g = (∫⁻ x in Ω, ∫⁻ y in Ω,
      ‖g x - g y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ (n + s * p.toReal) ∂μ ∂μ) ^ (1 / p.toReal) := by
  rw [fracDiffENorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hg.fracDiffQuot p s),
    lintegral_prod _ ((hg.fracDiffQuot p s).eNorm.pow_const _)]
  simp only [enorm_fracDiffQuot_rpow hp0 hp]

end Integral

/-! ### Increments and averages over sets of bounded diameter -/

section Near

variable {E : Type*} [NormedAddCommGroup E] {G : Type*} [NormedAddCommGroup G]

/-- Almost every point of `s`, measurable or not, with respect to `μ.restrict s` is in the closure
of `s`. -/
theorem ae_restrict_mem_closure {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} {s : Set α} : ∀ᵐ x ∂μ.restrict s, x ∈ closure s :=
  ae_restrict_of_ae_restrict_of_subset subset_closure
    (ae_restrict_mem isClosed_closure.measurableSet)

/-- **Kernel bound near the diagonal**: if `‖x - y‖ ≤ R` and `e ≥ 0`, then
`‖g x - g y‖^q ≤ R^e (‖g x - g y‖^q / ‖x - y‖^e)` (`q > 0`). -/
theorem enorm_sub_rpow_le_mul_div_of_norm_le (g : E → G) {q e R : ℝ} (hq : 0 < q) (he : 0 ≤ e)
    {x y : E} (hxy : ‖x - y‖ ≤ R) :
    ‖g x - g y‖ₑ ^ q ≤ ENNReal.ofReal R ^ e * (‖g x - g y‖ₑ ^ q / ‖x - y‖ₑ ^ e) := by
  rcases eq_or_ne x y with rfl | hne
  · simp [ENNReal.zero_rpow_of_pos hq]
  have h0 : ‖x - y‖ₑ ^ e ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (by simpa [sub_eq_zero] using hne)) eNorm_ne_top).ne'
  have ht : ‖x - y‖ₑ ^ e ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he eNorm_ne_top
  calc ‖g x - g y‖ₑ ^ q = ‖x - y‖ₑ ^ e * (‖g x - g y‖ₑ ^ q / ‖x - y‖ₑ ^ e) :=
        (ENNReal.mul_div_cancel h0 ht).symm
    _ ≤ _ := by
        gcongr
        simpa using ENNReal.ofReal_le_ofReal hxy

variable [NormedSpace ℝ E] [MeasurableSpace E] [NormedSpace ℝ G] {μ : Measure E} {Ω B : Set E}
  {p : ℝ≥0∞} {s : ℝ} {g : E → G}

local notation "n" => (Module.finrank ℝ E : ℝ)

omit [MeasurableSpace E] in
/-- **Kernel lower bound near the diagonal**, in terms of the difference quotient: if
`‖x - y‖ ≤ R`, `0 < p < ∞` and `n + sp ≥ 0`, then `‖g x - g y‖ᵖ ≤ R^{n+sp} ‖Q_g(x, y)‖ᵖ`. -/
theorem enorm_sub_rpow_le_mul_enorm_fracDiffQuot_rpow (g : E → G) (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (he : 0 ≤ n + s * p.toReal) {R : ℝ} {z : E × E} (hz : ‖z.1 - z.2‖ ≤ R) :
    ‖g z.1 - g z.2‖ₑ ^ p.toReal ≤
      ENNReal.ofReal R ^ (n + s * p.toReal) * ‖fracDiffQuot p s g z‖ₑ ^ p.toReal := by
  rw [enorm_fracDiffQuot_rpow hp0 hp]
  exact enorm_sub_rpow_le_mul_div_of_norm_le g (ENNReal.toReal_pos hp0 hp) he hz

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **The average is controlled by the `Lᵖ` norm**: for `B ⊆ U` with `0 < μ(B) < ∞`, `g`
integrable on `B` and `1 ≤ p < ∞`, `‖⨍_B g‖ₑ ≤ μ(B)^{-1/p} ‖g‖_{Lᵖ(U)}`. -/
theorem enorm_setAverage_le_eLpNorm [CompleteSpace G] {U B : Set E} (hBU : B ⊆ U) (hB0 : μ B ≠ 0)
    (hBt : μ B ≠ ∞) (hgB : IntegrableOn g B μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ‖⨍ z in B, g z ∂μ‖ₑ ≤ (μ B)⁻¹ ^ p.toReal⁻¹ * eLpNorm g p (μ.restrict U) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have h := enorm_const_sub_setAverage_rpow_le hB0 hBt hgB hp hp' (0 : G)
  simp only [zero_sub, eNorm_neg] at h
  rw [← eLpNorm_rpow_toReal_eq_lintegral hp0 hp' hgB.aestronglyMeasurable] at h
  refine le_trans ?_ (mul_le_mul' le_rfl
    (eLpNorm_mono_measure g (Measure.restrict_mono hBU le_rfl)))
  rwa [← ENNReal.rpow_le_rpow_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.rpow_inv_rpow hq.ne']

/-- **Distance to an average**: if `B ⊆ Ω` has finite positive measure, `g` is integrable on `B`,
`1 ≤ p < ∞`, `n + sp ≥ 0` and `‖x - z‖ ≤ R` for `z ∈ B`, then
`‖g x - ⨍_B g‖ᵖ ≤ μ(B)⁻¹ R^{n + sp} ∫_Ω ‖g x - g z‖ᵖ / ‖x - z‖^{n + sp} dμ(z)`. -/
theorem enorm_sub_setAverage_rpow_le_mul_lintegral [CompleteSpace G] (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (he : 0 ≤ n + s * p.toReal) (hB : MeasurableSet B) (hBΩ : B ⊆ Ω) (hB0 : μ B ≠ 0)
    (hBt : μ B ≠ ⊤) (hg : IntegrableOn g B μ) {x : E} {R : ℝ} (hR : ∀ z ∈ B, ‖x - z‖ ≤ R) :
    ‖g x - ⨍ z in B, g z ∂μ‖ₑ ^ p.toReal ≤ (μ B)⁻¹ * ENNReal.ofReal R ^ (n + s * p.toReal) *
      ∫⁻ z in Ω, ‖g x - g z‖ₑ ^ p.toReal / ‖x - z‖ₑ ^ (n + s * p.toReal) ∂μ := by
  refine (enorm_const_sub_setAverage_rpow_le hB0 hBt hg hp1 hp (g x)).trans ?_
  rw [mul_assoc, ← lintegral_const_mul' (ENNReal.ofReal R ^ _) _ (by finiteness)]
  refine mul_le_mul' le_rfl ?_
  exact (setLIntegral_mono' hB fun z hz ↦ enorm_sub_rpow_le_mul_div_of_norm_le g
    (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp) he (hR z hz)).trans
      (lintegral_mono_set hBΩ)

end Near

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} [SFinite μ] {p : ℝ≥0∞} {s : ℝ} {g : E → G}

local notation "n" => (Module.finrank ℝ E : ℝ)

omit [NormedSpace ℝ E] [SecondCountableTopology E] [NormedSpace ℝ G] in
/-- `‖g(· + h) - g‖_{L^p(A)} ≤ 2 ‖g‖_{L^p(Ω)}` if `A ⊆ Ω` and `A + h ⊆ Ω`. -/
theorem eLpNorm_sub_comp_add_le_two_mul [μ.IsAddRightInvariant] (hp : 1 ≤ p) {Ω A : Set E}
    (g : E → G) (hAΩ : A ⊆ Ω) {h : E} (hAh : ∀ x ∈ A, x + h ∈ Ω) :
    eLpNorm (fun x ↦ g (x + h) - g x) p (μ.restrict A) ≤ 2 * eLpNorm g p (μ.restrict Ω) :=
  (eLpNorm_sub_le hp).trans ((add_le_add (eLpNorm_comp_add_right_restrict_le g hAh p)
    (eLpNorm_mono_measure _ (Measure.restrict_mono hAΩ le_rfl))).trans_eq (two_mul _).symm)

/-- **The translation form on a measurable set** `Ω`, for a left-invariant `μ`, `0 < p < ∞` and `g`
a.e. strongly measurable on `Ω`:
`[g]_{W^{s,p}(Ω)}ᵖ = ∫ (∫_{Ω ∩ (Ω - h)} ‖g(x + h) - g(x)‖ᵖ dμ(x)) / ‖h‖^{n+sp} dμ(h)`. -/
theorem fracDiffENorm_rpow_eq_lintegral_translation_restrict [μ.IsAddLeftInvariant] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hp0 : p ≠ 0) (hp : p ≠ ⊤) (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s g ^ p.toReal = ∫⁻ h,
      (∫⁻ x in Ω ∩ (· + h) ⁻¹' Ω, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ) /
        ‖h‖ₑ ^ (n + s * p.toReal) ∂μ := by
  have hm := hg.stronglyMeasurable_mk
  simp only [fun h : E ↦ setLIntegral_enorm_sub_comp_add_congr (A := Ω ∩ (· + h) ⁻¹' Ω) (h := h)
    hg.ae_eq_mk inter_subset_left (fun x hx ↦ hx.2) p.toReal]
  rw [fracDiffENorm_congr_ae hg.ae_eq_mk]
  set g₀ := hg.mk g
  have hF : Measurable fun z : E × E ↦
      ‖g₀ z.1 - g₀ z.2‖ₑ ^ p.toReal / ‖z.1 - z.2‖ₑ ^ (n + s * p.toReal) :=
    (((hm.comp_measurable measurable_fst).sub (hm.comp_measurable measurable_snd)).eNorm.pow_const
      _).div ((measurable_fst.sub measurable_snd).eNorm.pow_const _)
  have hT := measurePreserving_prod_add μ μ
  rw [fracDiffENorm_rpow_eq_lintegral_prod hp0 hp (hm.aestronglyMeasurable.fracDiffQuot p s),
    Measure.prod_restrict, ← hT.setLIntegral_comp_preimage (hΩ.prod hΩ) hF,
    ← lintegral_indicator (hT.measurable (hΩ.prod hΩ))]
  refine (lintegral_prod_symm _ ((hF.comp hT.measurable).indicator
    (hT.measurable (hΩ.prod hΩ))).aemeasurable).trans (lintegral_congr fun h ↦ ?_)
  rw [div_eq_mul_inv, ← lintegral_mul_const _
    (f := fun x ↦ ‖g₀ (x + h) - g₀ x‖ₑ ^ p.toReal)
    (((hm.comp_measurable (measurable_add_const h)).sub hm).eNorm.pow_const _),
    ← lintegral_indicator (hΩ.inter (hΩ.preimage (measurable_add_const h)))]
  refine lintegral_congr fun x ↦ ?_
  simp [indicator, div_eq_mul_inv, eNorm_sub_rev (g₀ x), add_comm]
  rfl

/-- **The translation form** on the whole space, for a left-invariant `μ`, `0 < p < ∞` and a.e.
strongly measurable `g`:
`[g]_{W^{s,p}(E)}ᵖ = ∫ ‖g(· + h) - g‖_{Lᵖ}ᵖ / ‖h‖^{n + sp} dμ(h)`. -/
theorem fracDiffENorm_rpow_eq_lintegral_translation [μ.IsAddLeftInvariant] (hp0 : p ≠ 0)
    (hp : p ≠ ⊤) (hg : AEStronglyMeasurable g μ) :
    fracDiffENorm μ univ p s g ^ p.toReal = ∫⁻ h,
      eLpNorm (fun x ↦ g (x + h) - g x) p μ ^ p.toReal / ‖h‖ₑ ^ (n + s * p.toReal) ∂μ := by
  rw [fracDiffENorm_rpow_eq_lintegral_translation_restrict .univ hp0 hp
    (by rwa [Measure.restrict_univ])]
  simp only [preimage_univ, inter_self, Measure.restrict_univ]
  exact lintegral_congr fun h ↦ congrArg (· / _) (eLpNorm_rpow_toReal_eq_lintegral hp0 hp
    ((hg.comp_measurePreserving (measurePreserving_add_right μ h)).sub hg)).symm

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
  exact tendsto_nhds_unique (h.congr fun j ↦ h₄ _) h₃

end Graph

/-! ### The Frobenius norm componentwise -/

section Frobenius

open FrobeniusMultilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Frobenius norm componentwise**: for `D : E → E [×k]→L[ℝ] F` a.e. strongly measurable on
`Ω` and `b = stdOrthonormalBasis ℝ E`,
`[D]²_{W^{σ,2}(Ω)} = Σ_t [D (b ∘ t)]²_{W^{σ,2}(Ω)}`, `D` measured pointwise in the Frobenius
norm. -/
theorem fracDiffENorm_two_toFrobenius_sq {μ : Measure E} {Ω : Set E} {σ : ℝ} {k : ℕ}
    {D : E → E [×k]→L[ℝ] F} (hD : AEStronglyMeasurable D (μ.restrict Ω)) :
    fracDiffENorm μ Ω 2 σ (fun x ↦ toFrobenius (D x)) ^ 2 =
      ∑ t : Fin k → Fin (Module.finrank ℝ E),
        fracDiffENorm μ Ω 2 σ (fun x ↦ D x fun i ↦ stdOrthonormalBasis ℝ E (t i)) ^ 2 := by
  have hDt : ∀ t : Fin k → Fin (Module.finrank ℝ E), AEStronglyMeasurable
      (fun x ↦ D x fun i ↦ stdOrthonormalBasis ℝ E (t i)) (μ.restrict Ω) := fun t ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) F
      fun i ↦ stdOrthonormalBasis ℝ E (t i)).continuous.comp_aestronglyMeasurable hD
  simp only [fracDiffENorm, eLpNorm_two_sq ((hDt _).fracDiffQuot 2 σ),
    eLpNorm_two_sq ((continuous_toFrobenius.comp_aestronglyMeasurable hD).fracDiffQuot 2 σ)]
  rw [← lintegral_finsetSum' _ fun t _ ↦ ?_]
  · simp only [fracDiffQuot, ← toFrobenius_sub, ← toFrobenius_smul, enorm_toFrobenius_sq]
    rfl
  · exact ((hDt t).fracDiffQuot 2 σ).eNorm.pow_const 2

end Frobenius

/-! ### Mollification -/

section Mollification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The increments of a mollification are the mollification of the increments:
`(ρ ⋆ g)(x + h) - (ρ ⋆ g)(x) = (ρ ⋆ (g(· + h) - g))(x)`. -/
theorem normed_convolution_comp_add_sub {μ : Measure E} [μ.IsAddHaarMeasure] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : ContDiffBump (0 : E)) {g : E → G}
    (hg : LocallyIntegrable g μ) (h x : E) :
    (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) (x + h) -
        (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun y ↦ g (y + h) - g y) x := by
  have hex := (φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hg
  simp only [convolution_def]
  rw [← integral_sub (hex (x + h)) (hex x)]
  simp only [ContinuousLinearMap.lsmul_apply, smul_sub, add_sub_right_comm]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Mollification does not increase the Gagliardo seminorm** on the whole space: for an
additive Haar measure `μ`, `1 ≤ p < ∞` and a locally integrable `g`,
`[φ.normed μ ⋆ g]_{W^{σ,p}(E)} ≤ [g]_{W^{σ,p}(E)}`. -/
theorem fracDiffENorm_normed_convolution_le {μ : Measure E}
    [μ.IsAddHaarMeasure]
    (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : E → G}
    (hg : LocallyIntegrable g μ) (σ : ℝ) :
    fracDiffENorm μ univ p σ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) ≤
      fracDiffENorm μ univ p σ g := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hcont := (φ.hasCompactSupport_normed (μ := μ)).continuous_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hg
  rw [← ENNReal.rpow_le_rpow_iff (ENNReal.toReal_pos hp0 hp'),
    fracDiffENorm_rpow_eq_lintegral_translation hp0 hp' hcont.aestronglyMeasurable,
    fracDiffENorm_rpow_eq_lintegral_translation hp0 hp' hg.aestronglyMeasurable]
  gcongr
  simp only [normed_convolution_comp_add_sub φ hg]
  exact eLpNorm_normed_convolution_le φ hp
    ((hg.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right μ h)).sub
      hg.aestronglyMeasurable)

end Mollification

end PDEResLib
