import PDEResLib.Toolkit.MeasureTheory.Integrals.MinkowskiIntegralInequality
import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability
import PDEResLib.Toolkit.HarmonicAnalysis.Interpolation.WeakLpNorm
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Young's inequality for convolutions along a measure-preserving kernel

A **convolution kernel** on a measure space `(X, μ)` is a measurable map `T : X → X → X`
(`T x t` plays the role of `t⁻¹ ∘ x`, or `x − t` in an abelian group) such that both partial maps
`t ↦ T x t` and `x ↦ T x t` preserve `μ` (`IsKernel`). This covers convolution on any unimodular
group (`T x t = t⁻¹ x`), in particular the kinetic (Galilean) group of
`EllipticRegularity/Abstract/Kinetic/Young.lean`. The convolutions are

  `(k ⋆ f)(x) = ∫ k(t) f(T x t) dμ(t)` (`conv`),   `(f ⋆ m)(x) = ∫ f(T x t) dm(t)` (`convMeasure`).

## Main results

* `eLpNorm_conv_le_of_inv_add_inv` — **Young's inequality**: for `p, r, q ∈ [1, ∞]` with
  `1/p + 1/r = 1 + 1/q`, `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`;
* `eLpNorm_convMeasure_le` — for a finite measure `m` and `p ∈ [1, ∞]`,
  `‖f ⋆ m‖_{L^p} ≤ ‖f‖_{L^p} m(X)` (Minkowski's integral inequality);
* `wnorm_convMeasure_le` — for `1 < p < ∞`,
  `‖f ⋆ m‖_{L^{p,weak}} ≤ (p/(p−1)) ‖f‖_{L^{p,weak}} m(X)`, with the sup-form weak quasinorm
  `WeakLp.wnorm`. The factor `p/(p−1)` cannot be dropped: the weak quasinorm is not a norm, and
  `g = |x|^{−1/2}` on `ℝ`, `m = (δ₀ + δ₁)/2` give
  `‖g‖_{L^{2,weak}} = √2 < 1.75 ≤ ‖g ⋆ m‖_{L^{2,weak}}`.
  The proof goes through the normable functional `sup_E |E|^{1/p − 1} ∫_E |g|`:
  `setLIntegral_enorm_le_wnorm` (layer cake) and `wnorm_le_of_setLIntegral_le`.

The finite-exponent proof is the three-factor Hölder argument of
`YoungConvolution.eLpNorm_convolution_le`
(`Toolkit/MeasureTheory/Convolution/YoungInequality.lean`), with translation invariance replaced
by the two measure-preservation properties of `T`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.KernelConvolution

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X → X}

/-- `T` is a **convolution kernel** for `μ`: jointly measurable, and measure-preserving in each
variable. (`T x t` plays the role of `t⁻¹ ∘ x`.) -/
structure IsKernel (μ : Measure X) (T : X → X → X) : Prop where
  /-- The two-variable kernel map is jointly measurable. -/
  measurable : Measurable fun z : X × X => T z.1 z.2
  /-- For each fixed first argument the kernel map preserves measure. -/
  left : ∀ x, MeasurePreserving (T x) μ μ
  /-- For each fixed second argument the kernel map preserves measure. -/
  right : ∀ t, MeasurePreserving (fun x => T x t) μ μ

/-- The convolution `(k ⋆ f)(x) = ∫ k(t) f(T x t) dμ(t)`. -/
def conv (μ : Measure X) (T : X → X → X) (k f : X → ℝ) (x : X) : ℝ :=
  ∫ t, k t * f (T x t) ∂μ

/-- The convolution with a measure, `(f ⋆ m)(x) = ∫ f(T x t) dm(t)`. -/
def convMeasure (T : X → X → X) (f : X → ℝ) (m : Measure X) (x : X) : ℝ :=
  ∫ t, f (T x t) ∂m

/-- `‖(k ⋆ f)(x)‖ₑ ≤ ∫⁻ ‖k(t)‖ₑ ‖f(T x t)‖ₑ dt`. -/
theorem enorm_conv_le (k f : X → ℝ) (x : X) :
    ‖conv μ T k f x‖ₑ ≤ ∫⁻ t, ‖k t‖ₑ * ‖f (T x t)‖ₑ ∂μ :=
  (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun _ => enorm_mul _ _))

/-- The convolution only depends on the a.e. classes of `k` and `f` (for every `x`). -/
theorem conv_eq_mk (hT : IsKernel μ T) {k f : X → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) : conv μ T k f = conv μ T (hk.mk k) (hf.mk f) := by
  funext x
  refine integral_congr_ae ?_
  have h1 := (hT.left x).quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk
  filter_upwards [h1, hk.ae_eq_mk] with t h1 h2
  simp only [Function.comp_apply] at h1
  rw [h1, h2]

private theorem stronglyMeasurable_conv [SFinite μ] (hT : IsKernel μ T) {k f : X → ℝ}
    (hk : StronglyMeasurable k) (hf : StronglyMeasurable f) :
    StronglyMeasurable (conv μ T k f) :=
  ((hk.comp_measurable measurable_snd).mul (hf.comp_measurable hT.measurable)).integral_prod_right'

/-! ### Young's inequality, finite exponents -/

section Finite

variable {Φ Ψ : X → ℝ≥0∞}

/-- The pointwise three-factor Hölder inequality behind Young's inequality. -/
theorem lintegral_mul_le_rpow (hT : IsKernel μ T) (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 + 1 / q) (x : X) :
    ∫⁻ t, Φ t * Ψ (T x t) ∂μ ≤
      (∫⁻ t, Φ t ^ r * Ψ (T x t) ^ p ∂μ) ^ (1 / q) * (∫⁻ t, Φ t ^ r ∂μ) ^ (1 / r - 1 / q) *
        (∫⁻ t, Ψ t ^ p ∂μ) ^ (1 / p - 1 / q) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hr1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have hw1 : 0 ≤ 1 / q := by positivity
  have hw2 : 0 ≤ 1 / r - 1 / q := by linarith
  have hw3 : 0 ≤ 1 / p - 1 / q := by linarith
  have hFx : Measurable (fun t => Ψ (T x t)) := hΨ.comp (hT.left x).measurable
  have hfac : ∀ t, Φ t * Ψ (T x t) =
      (Φ t ^ r * Ψ (T x t) ^ p) ^ (1 / q) * (Φ t ^ r) ^ (1 / r - 1 / q) *
        (Ψ (T x t) ^ p) ^ (1 / p - 1 / q) := by
    intro t
    rw [ENNReal.mul_rpow_of_nonneg _ _ hw1, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have e1 : Φ t ^ (r * (1 / q)) * Ψ (T x t) ^ (p * (1 / q)) * Φ t ^ (r * (1 / r - 1 / q)) *
        Ψ (T x t) ^ (p * (1 / p - 1 / q)) =
        (Φ t ^ (r * (1 / q)) * Φ t ^ (r * (1 / r - 1 / q))) *
          (Ψ (T x t) ^ (p * (1 / q)) * Ψ (T x t) ^ (p * (1 / p - 1 / q))) := by ring
    rw [e1, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    have e2 : r * (1 / q) + r * (1 / r - 1 / q) = 1 := by field_simp; ring
    have e3 : p * (1 / q) + p * (1 / p - 1 / q) = 1 := by field_simp; ring
    rw [e2, e3, ENNReal.rpow_one, ENNReal.rpow_one]
  set f3 : Fin 3 → X → ℝ≥0∞ :=
    ![fun t => Φ t ^ r * Ψ (T x t) ^ p, fun t => Φ t ^ r, fun t => Ψ (T x t) ^ p] with hf3
  set w3 : Fin 3 → ℝ := ![1 / q, 1 / r - 1 / q, 1 / p - 1 / q] with hw3def
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin 3)), AEMeasurable (f3 i) μ := by
    intro i _
    fin_cases i
    · exact ((hΦ.pow_const r).mul (hFx.pow_const p)).aemeasurable
    · exact (hΦ.pow_const r).aemeasurable
    · exact (hFx.pow_const p).aemeasurable
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w3 i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [hw3def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w3 i := by
    intro i _
    fin_cases i
    · exact hw1
    · exact hw2
    · exact hw3
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ hmeas hsum hnn
  rw [Fin.prod_univ_three] at h
  simp only [hf3, hw3def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  have hFint : ∫⁻ t, Ψ (T x t) ^ p ∂μ = ∫⁻ t, Ψ t ^ p ∂μ :=
    (hT.left x).lintegral_comp (hΨ.pow_const p)
  rw [hFint] at h
  calc ∫⁻ t, Φ t * Ψ (T x t) ∂μ
      = ∫⁻ t, (Φ t ^ r * Ψ (T x t) ^ p) ^ (1 / q) * (Φ t ^ r) ^ (1 / r - 1 / q) *
          (Ψ (T x t) ^ p) ^ (1 / p - 1 / q) ∂μ := lintegral_congr hfac
    _ ≤ _ := by
        refine le_trans (le_of_eq ?_) h
        refine lintegral_congr fun t => ?_
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

variable [SFinite μ]

/-- **Young's inequality** (finite exponents): for `1 ≤ p, r`, `0 < q` with
`1/p + 1/r = 1 + 1/q`, `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_conv_le (hT : IsKernel μ T) {k f : X → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    eLpNorm (conv μ T k f) (ENNReal.ofReal q) μ ≤
      eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ := by
  rw [conv_eq_mk hT hk hf, eLpNorm_congr_ae hk.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  set k' := hk.mk k
  set f' := hf.mk f
  have hk' : StronglyMeasurable k' := hk.stronglyMeasurable_mk
  have hf' : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have hc : AEStronglyMeasurable (conv μ T k' f') μ :=
    (stronglyMeasurable_conv hT hk' hf').aestronglyMeasurable
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hr1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have hw2 : 0 ≤ 1 / r - 1 / q := by linarith
  have hw3 : 0 ≤ 1 / p - 1 / q := by linarith
  set Φ : X → ℝ≥0∞ := fun t => ‖k' t‖ₑ with hΦdef
  set Ψ : X → ℝ≥0∞ := fun t => ‖f' t‖ₑ with hΨdef
  have hΦ : Measurable Φ := hk.stronglyMeasurable_mk.measurable.enorm
  have hΨ : Measurable Ψ := hf.stronglyMeasurable_mk.measurable.enorm
  set A := ∫⁻ t, Φ t ^ r ∂μ with hA
  set B := ∫⁻ t, Ψ t ^ p ∂μ with hB
  have hkA : eLpNorm k' (ENNReal.ofReal r) μ = A ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top
        hk'.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr0.le]
  have hfB : eLpNorm f' (ENNReal.ofReal p) μ = B ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
        hf'.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
  rw [hkA, hfB, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top hc,
    ENNReal.toReal_ofReal hq.le]
  set C := A ^ ((1 / r - 1 / q) * q) * B ^ ((1 / p - 1 / q) * q) with hC
  have hpt : ∀ x, ‖conv μ T k' f' x‖ₑ ^ q ≤ (∫⁻ t, Φ t ^ r * Ψ (T x t) ^ p ∂μ) * C := by
    intro x
    have h1 := (enorm_conv_le k' f' x).trans (lintegral_mul_le_rpow hT hΦ hΨ hp hr hq hpqr x)
    have h2 := ENNReal.rpow_le_rpow h1 hq.le
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
      ENNReal.rpow_one, hC, mul_assoc]
  have hprod : Measurable (fun z : X × X => Φ z.2 ^ r * Ψ (T z.1 z.2) ^ p) :=
    ((hΦ.comp measurable_snd).pow_const r).mul ((hΨ.comp hT.measurable).pow_const p)
  have hdouble : ∫⁻ x, ∫⁻ t, Φ t ^ r * Ψ (T x t) ^ p ∂μ ∂μ = A * B := by
    rw [lintegral_lintegral_swap hprod.aemeasurable]
    have : ∀ t, ∫⁻ x, Φ t ^ r * Ψ (T x t) ^ p ∂μ = Φ t ^ r * B := by
      intro t
      have hm : Measurable (fun x => Ψ (T x t) ^ p) :=
        (hΨ.comp (hT.right t).measurable).pow_const p
      rw [lintegral_const_mul _ hm, hB]
      congr 1
      exact (hT.right t).lintegral_comp (hΨ.pow_const p)
    simp_rw [this]
    rw [lintegral_mul_const _ (hΦ.pow_const r)]
  have hint : ∫⁻ x, ‖conv μ T k' f' x‖ₑ ^ q ∂μ ≤ A ^ (q / r) * B ^ (q / p) := by
    calc ∫⁻ x, ‖conv μ T k' f' x‖ₑ ^ q ∂μ
        ≤ ∫⁻ x, (∫⁻ t, Φ t ^ r * Ψ (T x t) ^ p ∂μ) * C ∂μ := lintegral_mono hpt
      _ = (∫⁻ x, ∫⁻ t, Φ t ^ r * Ψ (T x t) ^ p ∂μ ∂μ) * C :=
          lintegral_mul_const _ hprod.lintegral_prod_right'
      _ = A * B * C := by rw [hdouble]
      _ = A ^ (q / r) * B ^ (q / p) := by
          rw [hC]
          have e1 : A * B * (A ^ ((1 / r - 1 / q) * q) * B ^ ((1 / p - 1 / q) * q)) =
              (A ^ (1 : ℝ) * A ^ ((1 / r - 1 / q) * q)) *
                (B ^ (1 : ℝ) * B ^ ((1 / p - 1 / q) * q)) := by
            rw [ENNReal.rpow_one, ENNReal.rpow_one]; ring
          rw [e1, ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity),
            ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity)]
          congr 2 <;> (field_simp; ring)
  calc (∫⁻ x, ‖conv μ T k' f' x‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ (A ^ (q / r) * B ^ (q / p)) ^ (1 / q) := ENNReal.rpow_le_rpow hint (by positivity)
    _ = A ^ (1 / r) * B ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        congr 2 <;> field_simp

end Finite

/-! ### The endpoint cases -/

section Endpoints

/-- **Young's inequality, `q = ∞`** (Hölder): for `1/p + 1/r = 1`,
`‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_conv_le_top (hT : IsKernel μ T) {k f : X → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r : ℝ} (hpr : p.HolderConjugate r) :
    PDEResLib.eLpNormWithoutMeasurability (conv μ T k f) ∞ μ ≤
      PDEResLib.eLpNormWithoutMeasurability k (ENNReal.ofReal r) μ * PDEResLib.eLpNormWithoutMeasurability f (ENNReal.ofReal p) μ := by
  rw [PDEResLib.eLpNormWithoutMeasurability_top, PDEResLib.eLpNormWithoutMeasurability_eq hk,
    PDEResLib.eLpNormWithoutMeasurability_eq hf, conv_eq_mk hT hk hf, eLpNorm_congr_ae hk.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  set k' := hk.mk k
  set f' := hf.mk f
  have hk' : StronglyMeasurable k' := hk.stronglyMeasurable_mk
  have hf' : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have hp0 : 0 < p := hpr.pos
  have hr0 : 0 < r := hpr.symm.pos
  have hΦ : Measurable fun t => ‖k' t‖ₑ := hk.stronglyMeasurable_mk.measurable.enorm
  have hΨ : Measurable fun t => ‖f' t‖ₑ := hf.stronglyMeasurable_mk.measurable.enorm
  have hkA : eLpNorm k' (ENNReal.ofReal r) μ = (∫⁻ t, ‖k' t‖ₑ ^ r ∂μ) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top
        hk'.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr0.le]
  have hfB : eLpNorm f' (ENNReal.ofReal p) μ = (∫⁻ t, ‖f' t‖ₑ ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
        hf'.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
  rw [hkA, hfB]
  refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun x => ?_)
  refine (enorm_conv_le k' f' x).trans ?_
  have hFx : Measurable (fun t => ‖f' (T x t)‖ₑ) := hΨ.comp (hT.left x).measurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpr.symm (f := fun t => ‖k' t‖ₑ)
    (g := fun t => ‖f' (T x t)‖ₑ) hΦ.aemeasurable hFx.aemeasurable
  simp only [Pi.mul_apply] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  exact (hT.left x).lintegral_comp (hΨ.pow_const p)

/-- **Young's inequality, `q = ∞`, `p = 1`**: `‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^∞} ‖f‖_{L^1}`. -/
theorem eLpNorm_conv_le_top_left (hT : IsKernel μ T) {k f : X → ℝ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    PDEResLib.eLpNormWithoutMeasurability (conv μ T k f) ∞ μ ≤ PDEResLib.eLpNormWithoutMeasurability k ∞ μ * PDEResLib.eLpNormWithoutMeasurability f 1 μ := by
  rw [PDEResLib.eLpNormWithoutMeasurability_top, PDEResLib.eLpNormWithoutMeasurability_eq hk,
    PDEResLib.eLpNormWithoutMeasurability_eq hf, conv_eq_mk hT hk hf, eLpNorm_congr_ae hk.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  set k' := hk.mk k
  set f' := hf.mk f
  have hk' : StronglyMeasurable k' := hk.stronglyMeasurable_mk
  have hf' : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have hΨ : Measurable fun t => ‖f' t‖ₑ := hf.stronglyMeasurable_mk.measurable.enorm
  rw [eLpNorm_exponent_top hk'.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hf'.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun x => ?_)
  refine (enorm_conv_le k' f' x).trans ?_
  have hFx : Measurable (fun t => ‖f' (T x t)‖ₑ) := hΨ.comp (hT.left x).measurable
  calc ∫⁻ t, ‖k' t‖ₑ * ‖f' (T x t)‖ₑ ∂μ ≤ ∫⁻ t, eLpNormEssSup k' μ * ‖f' (T x t)‖ₑ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_le_eLpNormEssSup (f := k') (μ := μ)] with t ht
        gcongr
    _ = eLpNormEssSup k' μ * ∫⁻ t, ‖f' t‖ₑ ∂μ := by
        rw [lintegral_const_mul _ hFx, (hT.left x).lintegral_comp hΨ]

/-- **Young's inequality, `q = ∞`, `r = 1`**: `‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^1} ‖f‖_{L^∞}`. -/
theorem eLpNorm_conv_le_top_right (hT : IsKernel μ T) {k f : X → ℝ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    PDEResLib.eLpNormWithoutMeasurability (conv μ T k f) ∞ μ ≤ PDEResLib.eLpNormWithoutMeasurability k 1 μ * PDEResLib.eLpNormWithoutMeasurability f ∞ μ := by
  rw [PDEResLib.eLpNormWithoutMeasurability_top, PDEResLib.eLpNormWithoutMeasurability_eq hk,
    PDEResLib.eLpNormWithoutMeasurability_eq hf, conv_eq_mk hT hk hf, eLpNorm_congr_ae hk.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  set k' := hk.mk k
  set f' := hf.mk f
  have hk' : StronglyMeasurable k' := hk.stronglyMeasurable_mk
  have hf' : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have hΦ : Measurable fun t => ‖k' t‖ₑ := hk.stronglyMeasurable_mk.measurable.enorm
  rw [eLpNorm_exponent_top hf'.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hk'.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun x => ?_)
  refine (enorm_conv_le k' f' x).trans ?_
  have hae : ∀ᵐ t ∂μ, ‖f' (T x t)‖ₑ ≤ eLpNormEssSup f' μ :=
    (hT.left x).quasiMeasurePreserving.ae (ae_le_eLpNormEssSup (f := f') (μ := μ))
  calc ∫⁻ t, ‖k' t‖ₑ * ‖f' (T x t)‖ₑ ∂μ ≤ ∫⁻ t, ‖k' t‖ₑ * eLpNormEssSup f' μ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with t ht
        gcongr
    _ = (∫⁻ t, ‖k' t‖ₑ ∂μ) * eLpNormEssSup f' μ := lintegral_mul_const _ hΦ

end Endpoints

/-! ### Young's inequality for exponents in `[1, ∞]` -/

/-- **Young's inequality** for exponents `p, r, q ∈ [1, ∞]` with `1/p + 1/r = 1 + 1/q`:
`‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_conv_le_of_inv_add_inv [SFinite μ] (hT : IsKernel μ T) {k f : X → ℝ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (conv μ T k f) q μ ≤ eLpNorm k r μ * eLpNorm f p μ := by
  have hconv : AEStronglyMeasurable (conv μ T k f) μ := by
    rw [conv_eq_mk hT hk hf]
    exact (stronglyMeasurable_conv hT hk.stronglyMeasurable_mk hf.stronglyMeasurable_mk).aestronglyMeasurable
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
  have hpinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  have hrinv : r⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr
  have hqtop : 1 + q⁻¹ ≤ 1 → q = ∞ := by
    intro h
    have h1 : q⁻¹ ≤ 0 :=
      (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (h.trans (le_of_eq (add_zero _).symm))
    exact ENNReal.inv_eq_zero.mp (le_antisymm h1 bot_le)
  by_cases hpt : p = ∞
  · subst hpt
    rw [ENNReal.inv_top, zero_add] at hpqr
    have hq : q = ∞ := hqtop (hpqr ▸ hrinv)
    have hr1 : r = 1 := by
      rw [hq, ENNReal.inv_top, add_zero] at hpqr
      exact ENNReal.inv_eq_one.mp hpqr
    subst hq; subst hr1
    simpa only [PDEResLib.eLpNormWithoutMeasurability_eq hconv,
      PDEResLib.eLpNormWithoutMeasurability_eq hk, PDEResLib.eLpNormWithoutMeasurability_eq hf]
      using eLpNorm_conv_le_top_right hT hk hf
  by_cases hrt : r = ∞
  · subst hrt
    rw [ENNReal.inv_top, add_zero] at hpqr
    have hq : q = ∞ := hqtop (hpqr ▸ hpinv)
    have hp1 : p = 1 := by
      rw [hq, ENNReal.inv_top, add_zero] at hpqr
      exact ENNReal.inv_eq_one.mp hpqr
    subst hq; subst hp1
    simpa only [PDEResLib.eLpNormWithoutMeasurability_eq hconv,
      PDEResLib.eLpNormWithoutMeasurability_eq hk, PDEResLib.eLpNormWithoutMeasurability_eq hf]
      using eLpNorm_conv_le_top_left hT hk hf
  have hpR : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  have hrR : 1 ≤ r.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hrt hr
  have hrR0 : 0 < r.toReal := by linarith
  have hsum : (p⁻¹ + r⁻¹).toReal = 1 / p.toReal + 1 / r.toReal := by
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hr0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, one_div, one_div]
  by_cases hqt : q = ∞
  · subst hqt
    rw [ENNReal.inv_top, add_zero] at hpqr
    have hsum1 : 1 / p.toReal + 1 / r.toReal = 1 := by
      rw [← hsum, hpqr, ENNReal.toReal_one]
    have hp1 : 1 < p.toReal := by
      rcases eq_or_lt_of_le hpR with h | h
      · exfalso
        rw [← h, div_one] at hsum1
        have : 1 / r.toReal = 0 := by linarith
        rw [one_div, inv_eq_zero] at this
        exact hrR0.ne' this
      · exact h
    have hconj : p.toReal.HolderConjugate r.toReal := by
      rw [Real.holderConjugate_iff]
      exact ⟨hp1, by rw [← one_div, ← one_div]; exact hsum1⟩
    have h := eLpNorm_conv_le_top hT hk hf hconj
    simpa only [PDEResLib.eLpNormWithoutMeasurability_eq hconv,
      PDEResLib.eLpNormWithoutMeasurability_eq hk, PDEResLib.eLpNormWithoutMeasurability_eq hf,
      ENNReal.ofReal_toReal hrt, ENNReal.ofReal_toReal hpt] using h
  · have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, ENNReal.inv_zero, add_top] at hpqr
      exact absurd hpqr (ne_of_lt (lt_of_le_of_lt (add_le_add hpinv hrinv) (by simp)))
    have hqR0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    have hrel : 1 / p.toReal + 1 / r.toReal = 1 + 1 / q.toReal := by
      rw [← hsum, hpqr, ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hq0),
        ENNReal.toReal_one, ENNReal.toReal_inv, one_div]
    have h := eLpNorm_conv_le hT hk hf hpR hrR hqR0 hrel
    rwa [ENNReal.ofReal_toReal hrt, ENNReal.ofReal_toReal hpt, ENNReal.ofReal_toReal hqt] at h

/-! ### Convolution with a finite measure -/

section Measure

variable [SigmaFinite μ] {m : Measure X}

/-- `f ⋆ m` only depends on the a.e. class of `f` (up to a `μ`-null set of points). -/
theorem convMeasure_ae_eq_mk [SFinite m] (hT : IsKernel μ T) {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) : convMeasure T f m =ᵐ[μ] convMeasure T (hf.mk f) m := by
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hf.ae_eq_mk)
  have hS : MeasurableSet {z : X × X | T z.1 z.2 ∈ N} := hT.measurable hNm
  have hprod : (μ.prod m) {z : X × X | T z.1 z.2 ∈ N} = 0 := by
    rw [Measure.prod_apply_symm hS]
    have : ∀ t, μ ((fun x => (x, t)) ⁻¹' {z : X × X | T z.1 z.2 ∈ N}) = 0 := fun t =>
      ((hT.right t).measure_preimage hNm.nullMeasurableSet).trans hN0
    exact (lintegral_congr fun t => this t).trans lintegral_zero
  have hae := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 hprod)
  filter_upwards [hae] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hx] with t ht
  by_contra hne
  exact ht (hsub hne)

/-- `‖f ⋆ m‖_{L^p} ≤ ‖f‖_{L^p} m(X)` for strongly measurable `f`. -/
theorem eLpNorm_convMeasure_le_of_stronglyMeasurable [IsFiniteMeasure m] (hT : IsKernel μ T)
    {f : X → ℝ} (hf : StronglyMeasurable f) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (convMeasure T f m) p μ ≤ eLpNorm f p μ * m univ := by
  have hsm : StronglyMeasurable (fun z : X × X => f (T z.1 z.2)) :=
    hf.comp_measurable hT.measurable
  have key : ∀ t, eLpNorm (f ∘ fun x => T x t) p μ = eLpNorm f p μ := fun t =>
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (hT.right t)
  have hmink : eLpNorm (convMeasure T f m) p μ ≤ ∫⁻ t, eLpNorm (f ∘ fun x => T x t) p μ ∂m := by
    rcases eq_or_ne p ⊤ with rfl | hpt
    · exact MinkowskiIntegral.eLpNorm_integral_le_top (f := fun z : X × X => f (T z.1 z.2)) hsm
    · exact MinkowskiIntegral.eLpNorm_integral_le_of_ne_top
        (f := fun z : X × X => f (T z.1 z.2)) hsm hp hpt
  calc eLpNorm (convMeasure T f m) p μ ≤ ∫⁻ t, eLpNorm (f ∘ fun x => T x t) p μ ∂m := hmink
    _ = ∫⁻ _, eLpNorm f p μ ∂m := lintegral_congr key
    _ = eLpNorm f p μ * m univ := lintegral_const _

/-- **Convolution with a finite measure** (Minkowski): `‖f ⋆ m‖_{L^p} ≤ ‖f‖_{L^p} m(X)` for
`p ∈ [1, ∞]`. -/
theorem eLpNorm_convMeasure_le [IsFiniteMeasure m] (hT : IsKernel μ T) {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (convMeasure T f m) p μ ≤ eLpNorm f p μ * m univ := by
  rw [eLpNorm_congr_ae (convMeasure_ae_eq_mk hT hf), eLpNorm_congr_ae hf.ae_eq_mk]
  exact eLpNorm_convMeasure_le_of_stronglyMeasurable hT hf.stronglyMeasurable_mk hp

end Measure

/-! ### The weak-type bound -/

section Weak

/-- The weak quasinorm is invariant under a measure-preserving change of variables. -/
theorem wnorm_comp_measurePreserving {g : X → ℝ} (hg : Measurable g) {φ : X → X}
    (hφ : MeasurePreserving φ μ μ) (p : ℝ) :
    WeakLp.wnorm (fun x => g (φ x)) p μ = WeakLp.wnorm g p μ := by
  unfold WeakLp.wnorm
  congr 1; funext l; congr 1; funext _
  have hm : MeasurableSet {y | l < ‖g y‖} := measurableSet_lt measurable_const hg.norm
  rw [show {x | l < ‖g (φ x)‖} = φ ⁻¹' {y | l < ‖g y‖} from rfl,
    hφ.measure_preimage hm.nullMeasurableSet]

/-- The real identity behind the layer-cake bound: with `s₀ = w a^{−1/p}`,
`a s₀ + w^p s₀^{1−p}/(p−1) = (p/(p−1)) w a^{1−1/p}`. -/
theorem layer_cake_identity {p w a : ℝ} (hp : 1 < p) (hw : 0 < w) (ha : 0 < a) :
    a * (w * a ^ (-1 / p)) + w ^ p * (-(w * a ^ (-1 / p)) ^ (-p + 1) / (-p + 1)) =
      p / (p - 1) * w * a ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have h1 : a * (w * a ^ (-1 / p)) = w * a ^ (1 - 1 / p) := by
    rw [show a * (w * a ^ (-1 / p)) = w * (a ^ (1 : ℝ) * a ^ (-1 / p)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add ha]
    congr 2; ring
  have h2 : w ^ p * (w * a ^ (-1 / p)) ^ (-p + 1) = w * a ^ (1 - 1 / p) := by
    rw [Real.mul_rpow hw.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le, ← mul_assoc,
      ← Real.rpow_add hw, show p + (-p + 1) = 1 by ring, Real.rpow_one]
    congr 2; field_simp; ring
  have h3 : w ^ p * (-(w * a ^ (-1 / p)) ^ (-p + 1) / (-p + 1)) =
      w ^ p * (w * a ^ (-1 / p)) ^ (-p + 1) / (p - 1) := by
    rw [show -p + 1 = -(p - 1) by ring, div_neg, neg_div, neg_neg, mul_div_assoc]
  rw [h3, h2, h1]
  field_simp
  ring

/-- The **layer-cake bound**: on a set `E` of finite measure,
`∫_E |g| ≤ (p/(p−1)) ‖g‖_{L^{p,weak}} |E|^{1 − 1/p}` for `1 < p`. -/
theorem setLIntegral_enorm_le_wnorm {g : X → ℝ} (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 < p)
    {E : Set X} (hEfin : μ E ≠ ⊤) :
    ∫⁻ x in E, ‖g x‖ₑ ∂μ ≤
      ENNReal.ofReal (p / (p - 1)) * WeakLp.wnorm g p μ * μ E ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have he : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp.le
  set W := WeakLp.wnorm g p μ with hW
  rcases eq_or_ne (μ E) 0 with hE0 | hE0
  · rw [Measure.restrict_eq_zero.2 hE0, lintegral_zero_measure]; exact zero_le
  rcases eq_or_ne W ⊤ with hWt | hWt
  · rw [hWt, ENNReal.mul_top (by simp [ENNReal.ofReal_eq_zero]; positivity),
      ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 hE0) hEfin).ne']
    exact le_top
  -- layer cake on `μ|_E`
  have hlayer : ∫⁻ x in E, ‖g x‖ₑ ∂μ = ∫⁻ t in Ioi 0, (μ.restrict E) {x | t < ‖g x‖} := by
    rw [← lintegral_eq_lintegral_meas_lt (μ.restrict E) (ae_of_all _ fun x => norm_nonneg (g x))
      hg.norm.restrict]
    exact lintegral_congr fun x => (ofReal_norm _).symm
  -- the distribution bound `μ{|g| > t} ≤ (W/t)^p`
  have hdist : ∀ t : ℝ, 0 < t → μ {x | t < ‖g x‖} ≤ (W / ENNReal.ofReal t) ^ p := by
    intro t ht
    have h1 := WeakLp.le_wnorm g p μ ht
    have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
    have h2 : μ {x | t < ‖g x‖} ^ (1 / p) ≤ W / ENNReal.ofReal t := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h1
    calc μ {x | t < ‖g x‖} = (μ {x | t < ‖g x‖} ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow h2 hp0.le
  have hrestr : ∀ t, (μ.restrict E) {x | t < ‖g x‖} ≤ μ {x | t < ‖g x‖} := fun t =>
    (Measure.restrict_le_self : μ.restrict E ≤ μ) _
  rw [hlayer]
  rcases eq_or_ne W 0 with hW0 | hW0
  · -- `W = 0`: the distribution function vanishes
    calc ∫⁻ t in Ioi (0 : ℝ), (μ.restrict E) {x | t < ‖g x‖}
        ≤ ∫⁻ t in Ioi (0 : ℝ), 0 := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          refine (hrestr t).trans ((hdist t ht).trans (le_of_eq ?_))
          rw [hW0, ENNReal.zero_div, ENNReal.zero_rpow_of_pos hp0]
      _ = 0 := lintegral_zero
      _ ≤ _ := zero_le
  -- main case: `0 < W < ∞`, `0 < |E| < ∞`
  set w := W.toReal
  set a := (μ E).toReal
  have hw : 0 < w := ENNReal.toReal_pos hW0 hWt
  have ha : 0 < a := ENNReal.toReal_pos hE0 hEfin
  have hWw : W = ENNReal.ofReal w := (ENNReal.ofReal_toReal hWt).symm
  have hEa : μ E = ENNReal.ofReal a := (ENNReal.ofReal_toReal hEfin).symm
  set s₀ := w * a ^ (-1 / p)
  have hs₀ : 0 < s₀ := mul_pos hw (Real.rpow_pos_of_pos ha _)
  have hneg : -p < -1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => w ^ p * t ^ (-p)) (Ioi s₀) :=
    (integrableOn_Ioi_rpow_of_lt hneg hs₀).const_mul _
  have hsplit : Ioi (0 : ℝ) = Ioc 0 s₀ ∪ Ioi s₀ := (Ioc_union_Ioi_eq_Ioi hs₀.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) s₀) (Ioi s₀) :=
    Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_le.2 h2)
  calc ∫⁻ t in Ioi 0, (μ.restrict E) {x | t < ‖g x‖}
      = (∫⁻ t in Ioc 0 s₀, (μ.restrict E) {x | t < ‖g x‖}) +
          ∫⁻ t in Ioi s₀, (μ.restrict E) {x | t < ‖g x‖} := by
        rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    _ ≤ (∫⁻ _ in Ioc 0 s₀, μ E) + ∫⁻ t in Ioi s₀, ENNReal.ofReal (w ^ p * t ^ (-p)) := by
        refine add_le_add ?_ ?_
        · refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
          calc (μ.restrict E) {x | t < ‖g x‖} ≤ (μ.restrict E) univ := measure_mono (subset_univ _)
            _ = μ E := Measure.restrict_apply_univ E
        · refine setLIntegral_mono' measurableSet_Ioi fun t (ht : s₀ < t) => ?_
          have ht0 : 0 < t := hs₀.trans ht
          refine (hrestr t).trans ((hdist t ht0).trans (le_of_eq ?_))
          rw [hWw, ← ENNReal.ofReal_div_of_pos ht0,
            ENNReal.ofReal_rpow_of_nonneg (div_nonneg hw.le ht0.le) hp0.le,
            Real.div_rpow hw.le ht0.le, Real.rpow_neg ht0.le, div_eq_mul_inv]
    _ = ENNReal.ofReal (a * s₀ + w ^ p * (-s₀ ^ (-p + 1) / (-p + 1))) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, hEa, ← ENNReal.ofReal_mul ha.le,
          ← ofReal_integral_eq_lintegral_ofReal hint
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : s₀ < t) =>
              mul_nonneg (Real.rpow_nonneg hw.le _) (Real.rpow_nonneg (hs₀.trans ht).le _)),
          integral_const_mul, integral_Ioi_rpow_of_lt hneg hs₀,
          ← ENNReal.ofReal_add (mul_nonneg ha.le hs₀.le)]
        refine mul_nonneg (Real.rpow_nonneg hw.le _) ?_
        rw [show -p + 1 = -(p - 1) by ring, div_neg, neg_div, neg_neg]
        exact div_nonneg (Real.rpow_nonneg hs₀.le _) hp1.le
    _ = ENNReal.ofReal (p / (p - 1)) * W * μ E ^ (1 - 1 / p) := by
        rw [layer_cake_identity hp hw ha, hWw, hEa, ENNReal.ofReal_rpow_of_nonneg ha.le he,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- **Weak `L^p` from integrals over sets of finite measure**: if
`∫_E |h| ≤ A |E|^{1 − 1/p}` for every measurable `E` of finite measure, then
`‖h‖_{L^{p,weak}} ≤ A` (`1 < p`, `μ` σ-finite). -/
theorem wnorm_le_of_setLIntegral_le [SigmaFinite μ] {h : X → ℝ} (hh : Measurable h) {p : ℝ}
    (hp : 1 < p) {A : ℝ≥0∞}
    (hA : ∀ E, MeasurableSet E → μ E ≠ ⊤ → ∫⁻ x in E, ‖h x‖ₑ ∂μ ≤ A * μ E ^ (1 - 1 / p)) :
    WeakLp.wnorm h p μ ≤ A := by
  have hp0 : 0 < p := by linarith
  have he : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp.le
  rw [WeakLp.wnorm_le_iff]
  intro l hl
  rcases eq_or_ne A ⊤ with rfl | hAt
  · exact le_top
  have hl0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  set S := {x | l < ‖h x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hh.norm
  -- the bound on the finite pieces `S ∩ Sₙ`
  have hpiece : ∀ n, μ (S ∩ spanningSets μ n) ≤ (A / ENNReal.ofReal l) ^ p := by
    intro n
    set b := μ (S ∩ spanningSets μ n)
    have hbt : b ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
    have hSn : MeasurableSet (S ∩ spanningSets μ n) := hS.inter (measurableSet_spanningSets μ n)
    have hlow : ENNReal.ofReal l * b ≤ A * b ^ (1 - 1 / p) := by
      refine le_trans ?_ (hA _ hSn hbt)
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hSn fun x hx => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx.1.le
    rcases eq_or_ne b 0 with hb0 | hb0
    · rw [hb0]; exact zero_le
    have hc0 : b ^ (1 - 1 / p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb0) hbt).ne'
    have hct : b ^ (1 - 1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he hbt
    have hsplit : b = b ^ (1 / p) * b ^ (1 - 1 / p) := by
      rw [← ENNReal.rpow_add _ _ hb0 hbt, show 1 / p + (1 - 1 / p) = 1 by ring, ENNReal.rpow_one]
    have h1 : ENNReal.ofReal l * b ^ (1 / p) ≤ A := by
      have h0 : ENNReal.ofReal l * b ^ (1 / p) * b ^ (1 - 1 / p) ≤ A * b ^ (1 - 1 / p) := by
        rw [mul_assoc, ← hsplit]; exact hlow
      exact (ENNReal.mul_le_mul_iff_left hc0 hct).1 h0
    have h2 : b ^ (1 / p) ≤ A / ENNReal.ofReal l := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hl0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h1
    calc b = (b ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow h2 hp0.le
  have hS' : μ S ≤ (A / ENNReal.ofReal l) ^ p := by
    rw [← Measure.iSup_restrict_spanningSets_of_measurableSet hS]
    refine iSup_le fun n => ?_
    rw [Measure.restrict_apply hS]
    exact hpiece n
  calc ENNReal.ofReal l * μ S ^ (1 / p)
      ≤ ENNReal.ofReal l * ((A / ENNReal.ofReal l) ^ p) ^ (1 / p) := by
        gcongr
    _ = A := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
          ENNReal.mul_div_cancel hl0 ENNReal.ofReal_ne_top]

/-- **The weak-type bound for convolution with a finite measure**: for `1 < p`,
`‖f ⋆ m‖_{L^{p,weak}} ≤ (p/(p−1)) ‖f‖_{L^{p,weak}} m(X)`. (The constant `1` is false: see the
module docstring.) -/
theorem wnorm_convMeasure_le [SigmaFinite μ] {m : Measure X} [IsFiniteMeasure m]
    (hT : IsKernel μ T) {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    WeakLp.wnorm (convMeasure T f m) p μ ≤
      ENNReal.ofReal (p / (p - 1)) * WeakLp.wnorm f p μ * m univ := by
  rw [WeakLp.wnorm_congr_ae (convMeasure_ae_eq_mk hT hf), WeakLp.wnorm_congr_ae hf.ae_eq_mk]
  set f' := hf.mk f
  have hf' : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have hsm : StronglyMeasurable (fun z : X × X => f' (T z.1 z.2)) :=
    hf'.comp_measurable hT.measurable
  have hmeas : Measurable (convMeasure T f' m) := hsm.integral_prod_right'.measurable
  refine wnorm_le_of_setLIntegral_le hmeas hp fun E _ hEfin => ?_
  have hprod : Measurable fun z : X × X => ‖f' (T z.1 z.2)‖ₑ := hsm.measurable.enorm
  calc ∫⁻ x in E, ‖convMeasure T f' m x‖ₑ ∂μ
      ≤ ∫⁻ x in E, ∫⁻ t, ‖f' (T x t)‖ₑ ∂m ∂μ :=
        lintegral_mono fun x => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ t, ∫⁻ x in E, ‖f' (T x t)‖ₑ ∂μ ∂m := lintegral_lintegral_swap hprod.aemeasurable
    _ ≤ ∫⁻ t, ENNReal.ofReal (p / (p - 1)) * WeakLp.wnorm f' p μ * μ E ^ (1 - 1 / p) ∂m := by
        refine lintegral_mono fun t => ?_
        have h := setLIntegral_enorm_le_wnorm (g := fun x => f' (T x t))
          (hf'.measurable.comp (hT.right t).measurable).aemeasurable hp hEfin
        rwa [wnorm_comp_measurePreserving hf'.measurable (hT.right t)] at h
    _ = ENNReal.ofReal (p / (p - 1)) * WeakLp.wnorm f' p μ * m univ * μ E ^ (1 - 1 / p) := by
        rw [lintegral_const]; ring

end Weak

end EllipticRegularity.KernelConvolution
