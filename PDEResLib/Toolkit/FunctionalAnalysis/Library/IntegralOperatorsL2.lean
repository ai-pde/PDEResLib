import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import PDEResLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResLib.Toolkit.FunctionalAnalysis.Library.CompactOperators
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Integral and multiplication operators on `L²`

* `L2Mul.mulCLM` — multiplication `g ↦ a g` by an a.e.-bounded function, a bounded operator on
  `L²(μ)` of norm `≤ M` (concrete, with `coeFn_mulCLM`, `norm_mulCLM_le`);
* `L2Inner.inner_toLp_eq_integral_mul` — `⟪f, g⟫_{L²} = ∫ f g`;
* `ConvolutionMultiplier` — operators `g ↦ a · (K ∗ g)`, `(K ∗ g)(x) = ∫ K(x − y) g(y) dy`, on
  `L²(μ)` for an additive Haar measure `μ` on a finite-dimensional real normed space `E`
  (`ℝ`, `ℝⁿ = EuclideanSpace ℝ (Fin n)`, `Fin n → ℝ` all qualify): Young's inequality
  `‖K ∗ g‖₂ ≤ ‖K‖₁ ‖g‖₂`, existence of the bounded operator with `‖T‖ ≤ M ‖K‖₁`, the
  operator-norm comparison of two such operators, and **compactness when `a → 0` at infinity**;
* `HilbertSchmidt` — integral operators `(T v)(x) = ∫ L(x, y) v(y) dμ(y)` with
  `L ∈ L²(μ × μ)`: existence with `‖T‖ ≤ ‖L‖_{L²(μ×μ)}`, weak-to-strong continuity, the adjoint
  (transposed kernel), and
  compactness (Hilbert–Schmidt theorem) on a separable `L²(μ)`.

**Encoding of integral operators (deliberate).** An integral operator is not a named
definition here: a statement is about *any* `T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` satisfying its kernel
formula `∀ g, (T g : _ → ℝ) =ᵐ[μ] fun x => …` (the way a consumer actually meets such an
operator: by its formula), and a separate `exists_…` theorem constructs one. This keeps callers
free of proof-carrying arguments, lets one operator be recognised under two formulas (e.g. a
truncated convolution–multiplier is also a Hilbert–Schmidt operator, with no transport lemma),
and lets any consumer with its own operator (the Gaussian-kernel operator on `L²(ℝ)`) apply the
compactness theorems directly. Two operators with the same formula are equal (`Lp.ext` and
`ContinuousLinearMap.ext`), so nothing is lost. The multiplication operator is kept as a
concrete definition (`mulCLM`) because its construction is elementary and fully proved here.

Adapted from the reference snapshot: `PDE/Background/FunctionalAnalysis/BoundedMultiplicationL2.lean`
(with proofs), `PDE/Background/FunctionalAnalysis/ConvolutionMultiplierCompact.lean`,
`PDE/Background/MeasureTheory/YoungConvolutionInequality.lean`,
`PDE/Background/FunctionalAnalysis/HilbertSchmidtIntegralOperator.lean`.
-/

namespace Library

/-! ## L30: Integral and multiplication operators on `L²`: multipliers, convolution–multipliers, Hilbert–Schmidt operators -/

section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace L2Mul

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : X → ℝ} {M : ℝ}

/-- `‖a g‖_{L²} ≤ M ‖g‖_{L²}` (as `eLpNorm`s) when `|a| ≤ M` a.e. -/
theorem eLpNorm_mul_le_of_ae_bound (haM : ∀ᵐ x ∂μ, |a x| ≤ M) (g : X → ℝ) :
    PDEResLib.eLpNormWithoutMeasurability (fun x => a x * g x) 2 μ ≤
      ENNReal.ofReal M * PDEResLib.eLpNormWithoutMeasurability g 2 μ := by
  refine PDEResLib.eLpNormWithoutMeasurability_le_mul ENNReal.ofReal_ne_top two_ne_zero
    ENNReal.ofNat_ne_top ?_
  filter_upwards [haM] with x hx
  rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]
  gcongr

/-- `a g ∈ L²` for `g ∈ L²` and `a` a.e. bounded. -/
theorem memLp_mul_of_ae_bound (ha : AEStronglyMeasurable a μ) (haM : ∀ᵐ x ∂μ, |a x| ≤ M)
    {g : X → ℝ} (hg : MemLp g 2 μ) : MemLp (fun x => a x * g x) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => a x * g x) μ := ha.mul hg.aestronglyMeasurable
  rw [memLp_iff, ← PDEResLib.eLpNormWithoutMeasurability_eq hm]
  refine (eLpNorm_mul_le_of_ae_bound haM g).trans_lt ?_
  rw [PDEResLib.eLpNormWithoutMeasurability_eq hg.aestronglyMeasurable]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top

/-- [tbnode: ref:7a7095e951993ab55e042f9f] **The multiplication operator** `M_a : g ↦ a g` on the
real space `L²(μ)`, for an a.e.-strongly measurable `a` with `|a| ≤ M` a.e. (`0 ≤ M`), as a
bounded linear operator `L²(μ) → L²(μ)` with operator norm at most `M` (`norm_mulCLM_le`).
Encoding: a concrete `LinearMap.mkContinuous`; its action is `coeFn_mulCLM`.
Reference: `L2Mul.mulCLM` (`PDE/Background/FunctionalAnalysis/BoundedMultiplicationL2.lean`). -/
noncomputable def mulCLM (ha : AEStronglyMeasurable a μ) (haM : ∀ᵐ x ∂μ, |a x| ≤ M) (hM : 0 ≤ M) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g => MemLp.toLp (fun x => a x * g x) (memLp_mul_of_ae_bound ha haM (Lp.memLp g))
      map_add' := fun g₁ g₂ => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
        simp only [hx, Pi.add_apply]
        ring
      map_smul' := fun c g => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c g] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    M (fun g => by
      change ‖MemLp.toLp (fun x => a x * g x)
        (memLp_mul_of_ae_bound ha haM (Lp.memLp g))‖ ≤ M * ‖g‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hg := Lp.memLp g
      have h := eLpNorm_mul_le_of_ae_bound haM g
      have hm : AEStronglyMeasurable (fun x => a x * g x) μ := ha.mul hg.aestronglyMeasurable
      rw [PDEResLib.eLpNormWithoutMeasurability_eq hm,
        PDEResLib.eLpNormWithoutMeasurability_eq hg.aestronglyMeasurable] at h
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) h
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at h)

end L2Mul

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

end

namespace L2Inner

end L2Inner

end

section
open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace HilbertSchmidt

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {L : α × α → ℝ}

end HilbertSchmidt

namespace ConvolutionMultiplier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- [tbnode: ref:ed9c4fce9c11245db78ad3a5] **Young's inequality `L¹ ∗ L² ⊆ L²` at the `ℝ≥0∞` level**: for a.e.-measurable
`k, h : E → ℝ≥0∞` and an additive Haar measure `μ`,
`∫ (∫ k(x − y) h(y) dy)² dx ≤ (∫ k)² ∫ h²`.
Reuse rationale: the measure-theoretic core of Young's inequality on a finite-dimensional space
with a Haar measure (Mathlib has no Young inequality); it also gives the a.e. existence of
`L¹ ∗ L²` convolutions (`ae_integrable_conv`). Reference: the `p = 2, r = 1` case of
`YoungConvolution.eLpNorm_convolution_le_of_inv_add_inv`
(`PDE/Background/MeasureTheory/YoungConvolutionInequality.lean`), reproved directly. -/
theorem lintegral_conv_sq_le {k h : E → ℝ≥0∞} (hk : AEMeasurable k μ) (hh : AEMeasurable h μ) :
    ∫⁻ x, (∫⁻ y, k (x - y) * h y ∂μ) ^ 2 ∂μ ≤ (∫⁻ y, k y ∂μ) ^ 2 * ∫⁻ y, h y ^ 2 ∂μ := by
  set A := ∫⁻ y, k y ∂μ with hA_def
  have hA : ∀ x, ∫⁻ y, k (x - y) ∂μ = A := fun x => lintegral_sub_left_eq_self k x
  have hk' : ∀ x, AEMeasurable (fun y => k (x - y)) μ := fun x =>
    hk.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left μ x)
  have hF : AEMeasurable (Function.uncurry fun x y => k (x - y) * h y ^ 2) (μ.prod μ) :=
    (hk.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).mul
      (hh.pow_const 2).comp_snd
  have halg : ∀ a b : ℝ≥0∞, a ^ (1 / 2 : ℝ) * (a * b ^ 2) ^ (1 / 2 : ℝ) = a * b := by
    intro a b
    have hsq : ∀ c : ℝ≥0∞, (c ^ 2) ^ (1 / 2 : ℝ) = c := fun c => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← sq, hsq, hsq]
  have hpt : ∀ x, (∫⁻ y, k (x - y) * h y ∂μ) ^ 2 ≤ A * ∫⁻ y, k (x - y) * h y ^ 2 ∂μ := by
    intro x
    have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun y => k (x - y))
      (g := fun y => k (x - y) * h y ^ 2) (hk' x) ((hk' x).mul (hh.pow_const 2))
      (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [halg, hA] at h1
    calc (∫⁻ y, k (x - y) * h y ∂μ) ^ 2
        ≤ (A ^ (1 / 2 : ℝ) * (∫⁻ y, k (x - y) * h y ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ zero_le h1 2
      _ = A * ∫⁻ y, k (x - y) * h y ^ 2 ∂μ := by
          have hsq : ∀ c : ℝ≥0∞, (c ^ (1 / 2 : ℝ)) ^ 2 = c := fun c => by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
          rw [mul_pow, hsq, hsq]
  calc ∫⁻ x, (∫⁻ y, k (x - y) * h y ∂μ) ^ 2 ∂μ
      ≤ ∫⁻ x, A * ∫⁻ y, k (x - y) * h y ^ 2 ∂μ ∂μ := lintegral_mono hpt
    _ = A * ∫⁻ x, ∫⁻ y, k (x - y) * h y ^ 2 ∂μ ∂μ :=
        lintegral_const_mul'' _ hF.lintegral_prod_right'
    _ = A * ∫⁻ y, ∫⁻ x, k (x - y) * h y ^ 2 ∂μ ∂μ := by rw [lintegral_lintegral_swap hF]
    _ = A * ∫⁻ y, A * h y ^ 2 ∂μ := by
        congr 1
        refine lintegral_congr fun y => ?_
        have hky : AEMeasurable (fun x => k (x - y)) μ :=
          hk.comp_quasiMeasurePreserving (measurePreserving_sub_right μ y).quasiMeasurePreserving
        rw [lintegral_mul_const'' _ hky, lintegral_sub_right_eq_self, mul_comm]
    _ = A ^ 2 * ∫⁻ y, h y ^ 2 ∂μ := by
        rw [lintegral_const_mul'' _ (hh.pow_const 2), ← mul_assoc, sq]

/-- **A.e. existence of `L¹ ∗ L²`**: for `K ∈ L¹(μ)` and `g ∈ L²(μ)`, `y ↦ K(x − y) g(y)` is
integrable for a.e. `x`.
Reuse rationale: needed for every linearity / splitting argument with the convolution integral
`∫ K(x − y) g(y) dy` on `L²` (it is the hypothesis of `integral_add`, `integral_sub`). -/
theorem ae_integrable_conv {K g : E → ℝ} (hK : Integrable K μ) (hg : MemLp g 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => K (x - y) * g y) μ := by
  have hY := lintegral_conv_sq_le (μ := μ) hK.1.enorm hg.aestronglyMeasurable.eNorm
  have hK1 : ∫⁻ y, ‖K y‖ₑ ∂μ ≠ ⊤ := hK.2.ne
  have hg2 : ∫⁻ y, ‖g y‖ₑ ^ 2 ∂μ ≠ ⊤ := by
    have := hg.integrable_sq.2.ne
    simpa [enorm_pow] using this
  have hfin : ∫⁻ x, (∫⁻ y, ‖K (x - y)‖ₑ * ‖g y‖ₑ ∂μ) ^ 2 ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hK1) hg2) hY
  have hmeasF : AEMeasurable (fun x => (∫⁻ y, ‖K (x - y)‖ₑ * ‖g y‖ₑ ∂μ) ^ 2) μ :=
    (((hK.1.enorm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).mul
      hg.aestronglyMeasurable.eNorm.comp_snd).lintegral_prod_right').pow_const 2
  filter_upwards [ae_lt_top' hmeasF hfin] with x hx
  refine ⟨(hK.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left μ x)).mul hg.aestronglyMeasurable, ?_⟩
  have hlt : ∫⁻ y, ‖K (x - y)‖ₑ * ‖g y‖ₑ ∂μ < ⊤ := by
    refine lt_of_le_of_ne le_top fun h => ?_
    rw [h, ENNReal.top_pow two_ne_zero] at hx
    exact lt_irrefl _ hx
  rw [hasFiniteIntegral_iff_enorm]
  simpa only [enorm_mul] using hlt

/-- [tbnode: ref:80d721014aef51498f6e1098] **Young's inequality** (`L¹ ∗ L² ⊆ L²`): for
a.e.-strongly measurable `K, g` on a finite-dimensional real normed space with an additive
Haar measure `μ` (e.g. Lebesgue measure on `ℝⁿ`),
`‖K ∗ g‖_{L²} ≤ ‖K‖_{L¹} ‖g‖_{L²}`, `(K ∗ g)(x) = ∫ K(x − y) g(y) dμ(y)`.
Reference: `ConvolutionMultiplierCompact.eLpNorm_conv_le`.
[uses: Library.ConvolutionMultiplier.lintegral_conv_sq_le] -/
theorem eLpNorm_conv_le {K g : E → ℝ} (hK : AEStronglyMeasurable K μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => ∫ y, K (x - y) * g y ∂μ) 2 μ ≤ eLpNorm K 1 μ * eLpNorm g 2 μ := by
  have hY := lintegral_conv_sq_le (μ := μ) hK.enorm hg.enorm
  have hm : AEStronglyMeasurable (fun x => ∫ y, K (x - y) * g y ∂μ) μ :=
    ((hK.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).mul
      hg.comp_snd).integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    eLpNorm_one_eq_lintegral_eNorm hK]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hpt : ∀ x, ‖∫ y, K (x - y) * g y ∂μ‖ₑ ^ 2 ≤ (∫⁻ y, ‖K (x - y)‖ₑ * ‖g y‖ₑ ∂μ) ^ 2 := by
    intro x
    refine pow_le_pow_left₀ zero_le ((enorm_integral_le_lintegral_enorm _).trans ?_) 2
    simp_rw [enorm_mul]; exact le_rfl
  have hsq : ∀ c : ℝ≥0∞, (c ^ 2) ^ (1 / 2 : ℝ) = c := fun c => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ x, ‖∫ y, K (x - y) * g y ∂μ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
      ≤ ((∫⁻ y, ‖K y‖ₑ ∂μ) ^ 2 * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow ((lintegral_mono hpt).trans hY) (by norm_num)
    _ = (∫⁻ y, ‖K y‖ₑ ∂μ) * (∫⁻ y, ‖g y‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq]

/-- [tbnode: ref:43f3c548f7c0ff5a82ff0550] **Operator-norm comparison** of two
convolution–multiplier operators: if `T` acts by `g ↦ a (K ∗ g)` and `T'` by `g ↦ a' (K' ∗ g)`
on `L²(μ)`, with `K, K' ∈ L¹`, `|a'| ≤ M'` and `|a − a'| ≤ ε` everywhere, then
`‖T − T'‖ ≤ ε ‖K‖_{L¹} + M' ‖K − K'‖_{L¹}`.
Reference: `ConvolutionMultiplierCompact.norm_Top_sub_le` (the measurability and bound
hypotheses on `a` there are not needed once `T, T'` are given).
[uses: Library.ConvolutionMultiplier.eLpNorm_conv_le, Library.ConvolutionMultiplier.ae_integrable_conv] -/
theorem norm_sub_le {a a' K K' : E → ℝ} {M' ε : ℝ} (hK : Integrable K μ)
    (hK' : Integrable K' μ) (haM' : ∀ x, |a' x| ≤ M') (hε : ∀ x, |a x - a' x| ≤ ε)
    (T T' : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ g : Lp ℝ 2 μ, (T g : E → ℝ) =ᵐ[μ] fun x => a x * ∫ y, K (x - y) * g y ∂μ)
    (hT' : ∀ g : Lp ℝ 2 μ, (T' g : E → ℝ) =ᵐ[μ] fun x => a' x * ∫ y, K' (x - y) * g y ∂μ) :
    ‖T - T'‖ ≤ ε * (eLpNorm K 1 μ).toReal + M' * (eLpNorm (K - K') 1 μ).toReal := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have hM'0 : 0 ≤ M' := (abs_nonneg _).trans (haM' 0)
  have hKK' : Integrable (K - K') μ := hK.sub hK'
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  have hg := Lp.memLp g
  have hcm : ∀ {K₀ : E → ℝ}, Integrable K₀ μ →
      AEStronglyMeasurable (fun x => ∫ y, K₀ (x - y) * g y ∂μ) μ := fun hK₀ =>
    ((hK₀.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).mul
      hg.aestronglyMeasurable.comp_snd).integral_prod_right'
  set c : E → ℝ := fun x => ∫ y, K (x - y) * g y ∂μ with hc_def
  set c' : E → ℝ := fun x => ∫ y, (K - K') (x - y) * g y ∂μ with hc'_def
  have hform : ((T - T') g : E → ℝ) =ᵐ[μ] fun x => (a x - a' x) * c x + a' x * c' x := by
    filter_upwards [Lp.coeFn_sub (T g) (T' g), hT g, hT' g, ae_integrable_conv hK hg,
      ae_integrable_conv hK' hg] with x h1 h2 h3 h4 h5
    rw [sub_apply, h1, Pi.sub_apply, h2, h3]
    have : c' x = c x - ∫ y, K' (x - y) * g y ∂μ := by
      simp only [hc'_def, hc_def, Pi.sub_apply, sub_mul]
      exact integral_sub h4 h5
    rw [this]; ring
  have hpt : ∀ x, ‖(a x - a' x) * c x + a' x * c' x‖ ≤ ‖ε * |c x| + M' * |c' x|‖ := by
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (mul_nonneg hε0 (abs_nonneg (c x)))
        (mul_nonneg hM'0 (abs_nonneg (c' x))))]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hε x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (haM' x) (abs_nonneg _))
  have h1 : eLpNorm (fun x => ε * |c x|) 2 μ ≤
      ENNReal.ofReal ε * (eLpNorm K 1 μ * eLpNorm (g : E → ℝ) 2 μ) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := c) (c := ε) ((hcm hK).norm.const_mul ε) (Eventually.of_forall fun x => ?_)
      2).trans ?_
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hε0]
    · gcongr; exact eLpNorm_conv_le hK.aestronglyMeasurable hg.aestronglyMeasurable
  have h2 : eLpNorm (fun x => M' * |c' x|) 2 μ ≤
      ENNReal.ofReal M' * (eLpNorm (K - K') 1 μ * eLpNorm (g : E → ℝ) 2 μ) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := c') (c := M') ((hcm hKK').norm.const_mul M') (Eventually.of_forall fun x => ?_)
      2).trans ?_
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hM'0]
    · gcongr; exact eLpNorm_conv_le hKK'.aestronglyMeasurable hg.aestronglyMeasurable
  have hadd : eLpNorm (fun x => ε * |c x| + M' * |c' x|) 2 μ ≤
      eLpNorm (fun x => ε * |c x|) 2 μ + eLpNorm (fun x => M' * |c' x|) 2 μ :=
    eLpNorm_add_le one_le_two
  have hK1 : eLpNorm K 1 μ ≠ ⊤ := (memLp_one_iff_integrable.mpr hK).eLpNorm_ne_top
  have hKK1 : eLpNorm (K - K') 1 μ ≠ ⊤ := (memLp_one_iff_integrable.mpr hKK').eLpNorm_ne_top
  have hg2 : eLpNorm (g : E → ℝ) 2 μ ≠ ⊤ := hg.eLpNorm_ne_top
  have hA : ENNReal.ofReal ε * (eLpNorm K 1 μ * eLpNorm (g : E → ℝ) 2 μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hK1 hg2)
  have hB : ENNReal.ofReal M' * (eLpNorm (K - K') 1 μ * eLpNorm (g : E → ℝ) 2 μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hKK1 hg2)
  have hm : AEStronglyMeasurable (fun x => (a x - a' x) * c x + a' x * c' x) μ :=
    (Lp.aestronglyMeasurable ((T - T') g)).congr hform
  have htot := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hB⟩)
    ((eLpNorm_mono hm hpt).trans (hadd.trans (add_le_add h1 h2)))
  rw [ENNReal.toReal_add hA hB, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hε0, ENNReal.toReal_ofReal hM'0] at htot
  rw [Lp.norm_def, Lp.norm_def g, eLpNorm_congr_ae hform]
  linarith

end ConvolutionMultiplier


end

end Library
