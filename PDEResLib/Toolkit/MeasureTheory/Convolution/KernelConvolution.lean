import PDEResLib.Toolkit.HarmonicAnalysis.Interpolation.WeakLpNorm
import PDEResLib.Toolkit.MeasureTheory.Convolution.KernelYoung
import PDEResLib.Toolkit.MeasureTheory.Integrals.MinkowskiIntegralInequality

/-!
# Young's inequality for convolutions along a measure-preserving kernel

A **convolution kernel** on a measure space `(X, μ)` is a measurable map `T : X → X → X`
(`T x t` plays the role of `t⁻¹ ∘ x`, or `x − t` in an abelian group) such that both partial maps
`t ↦ T x t` and `x ↦ T x t` preserve `μ` (`IsKernel`). This covers convolution on any unimodular
group (`T x t = t⁻¹ x`), for example the Galilean group of kinetic equations. The convolutions
are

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
  `WeakLp.setLIntegral_enorm_le_wnorm` (layer cake) and
  `WeakLp.wnorm_le_of_setLIntegral_le`.

Young's inequality is the case `K(x, t) = |f(T x t)|` of Young's inequality for positive kernels
(`PDEResLib.eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le`), since all slices of this kernel have the
same `L^p` norm as `f`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace PDEResLib.KernelConvolution

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X → X}

/-- `T` is a **convolution kernel** for `μ`: jointly measurable, and measure-preserving in each
variable. (`T x t` plays the role of `t⁻¹ ∘ x`.) -/
structure IsKernel (μ : Measure X) (T : X → X → X) : Prop where
  /-- The two-variable kernel map is jointly measurable. -/
  measurable : Measurable fun z : X × X ↦ T z.1 z.2
  /-- For each fixed first argument the kernel map preserves measure. -/
  left : ∀ x, MeasurePreserving (T x) μ μ
  /-- For each fixed second argument the kernel map preserves measure. -/
  right : ∀ t, MeasurePreserving (fun x ↦ T x t) μ μ

/-- The convolution `(k ⋆ f)(x) = ∫ k(t) f(T x t) dμ(t)`. -/
def conv (μ : Measure X) (T : X → X → X) (k f : X → ℝ) (x : X) : ℝ :=
  ∫ t, k t * f (T x t) ∂μ

/-- The convolution with a measure, `(f ⋆ m)(x) = ∫ f(T x t) dm(t)`. -/
def convMeasure (T : X → X → X) (f : X → ℝ) (m : Measure X) (x : X) : ℝ :=
  ∫ t, f (T x t) ∂m

/-- `‖(k ⋆ f)(x)‖ₑ ≤ ∫⁻ ‖k(t)‖ₑ ‖f(T x t)‖ₑ dt`. -/
theorem enorm_conv_le (k f : X → ℝ) (x : X) :
    ‖conv μ T k f x‖ₑ ≤ ∫⁻ t, ‖k t‖ₑ * ‖f (T x t)‖ₑ ∂μ :=
  (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun _ ↦ eNorm_mul _ _))

/-- The convolution only depends on the a.e. classes of `k` and `f` (for every `x`). -/
theorem conv_eq_mk (hT : IsKernel μ T) {k f : X → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) : conv μ T k f = conv μ T (hk.mk k) (hf.mk f) := by
  funext x
  exact integral_congr_ae (hk.ae_eq_mk.mul
    ((hT.left x).quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk))

/-- A convolution kernel pulls null sets back to null sets of the product with any measure. -/
private theorem IsKernel.quasiMeasurePreserving [SFinite μ] {m : Measure X} [SFinite m]
    (hT : IsKernel μ T) :
    QuasiMeasurePreserving (fun z : X × X ↦ T z.1 z.2) (μ.prod m) μ :=
  .prod_of_left hT.measurable.aemeasurable (.of_forall fun t ↦ (hT.right t).quasiMeasurePreserving)

/-! ### Young's inequality -/

section Young

/-- The pointwise three-factor Hölder inequality behind Young's inequality. -/
theorem lintegral_mul_le_rpow {Φ Ψ : X → ℝ≥0∞} (hT : IsKernel μ T) (hΦ : Measurable Φ)
    (hΨ : Measurable Ψ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) (x : X) :
    ∫⁻ t, Φ t * Ψ (T x t) ∂μ ≤
      (∫⁻ t, Φ t ^ r * Ψ (T x t) ^ p ∂μ) ^ (1 / q) * (∫⁻ t, Φ t ^ r ∂μ) ^ (1 / r - 1 / q) *
        (∫⁻ t, Ψ t ^ p ∂μ) ^ (1 / p - 1 / q) := by
  rw [← (hT.left x).lintegral_comp (hΨ.pow_const p)]
  exact lintegral_mul_le_rpow_mul_rpow_mul_rpow hΦ.aemeasurable
    (hΨ.comp (hT.left x).measurable).aemeasurable hp hr hq hpqr

variable [SFinite μ]

/-- **Young's inequality** for exponents `p, r, q ∈ [1, ∞]` with `1/p + 1/r = 1 + 1/q`:
`‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_conv_le_of_inv_add_inv (hT : IsKernel μ T) {k f : X → ℝ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (conv μ T k f) q μ ≤ eLpNorm k r μ * eLpNorm f p μ := by
  have hfT := hf.comp_quasiMeasurePreserving (hT.quasiMeasurePreserving (m := μ))
  rw [← eLpNorm_eNorm k hk, ← eLpNorm_eNorm f hf]
  refine (eLpNorm_mono_eNorm (hk.comp_snd.mul hfT).integral_prod_right' (enorm_conv_le k f)).trans
    (eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le (K := fun x t ↦ ‖f (T x t)‖ₑ) hk.eNorm
      hfT.eNorm hp hr hpqr (.of_forall fun x ↦ ?_) (.of_forall fun t ↦ ?_))
  · exact (eLpNorm_comp_measurePreserving hf.eNorm.aestronglyMeasurable (hT.left x)).le
  · exact (eLpNorm_comp_measurePreserving hf.eNorm.aestronglyMeasurable (hT.right t)).le

/-- **Young's inequality** (finite exponents): for `1 ≤ p, r`, `0 < q` with
`1/p + 1/r = 1 + 1/q`, `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_conv_le (hT : IsKernel μ T) {k f : X → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    eLpNorm (conv μ T k f) (ENNReal.ofReal q) μ ≤
      eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ :=
  eLpNorm_conv_le_of_inv_add_inv hT hk hf (by simpa) (by simpa)
    (inv_ofReal_add_inv_ofReal (by linarith) (by linarith) hq hpqr)

/-- **Young's inequality, `q = ∞`** (Hölder): for `1/p + 1/r = 1`,
`‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_conv_le_top (hT : IsKernel μ T) {k f : X → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r : ℝ} (hpr : p.HolderConjugate r) :
    eLpNorm (conv μ T k f) ∞ μ ≤
      eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ :=
  have := hpr.ennrealOfReal
  eLpNorm_conv_le_of_inv_add_inv hT hk hf (by simpa using hpr.lt.le)
    (by simpa using hpr.symm.lt.le) (by simpa using ENNReal.HolderConjugate.inv_add_inv_eq_one _ _)

/-- **Young's inequality, `q = ∞`, `p = 1`**: `‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^∞} ‖f‖_{L^1}`. -/
theorem eLpNorm_conv_le_top_left (hT : IsKernel μ T) {k f : X → ℝ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (conv μ T k f) ∞ μ ≤ eLpNorm k ∞ μ * eLpNorm f 1 μ :=
  eLpNorm_conv_le_of_inv_add_inv hT hk hf le_rfl le_top (by simp)

/-- **Young's inequality, `q = ∞`, `r = 1`**: `‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^1} ‖f‖_{L^∞}`. -/
theorem eLpNorm_conv_le_top_right (hT : IsKernel μ T) {k f : X → ℝ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (conv μ T k f) ∞ μ ≤ eLpNorm k 1 μ * eLpNorm f ∞ μ :=
  eLpNorm_conv_le_of_inv_add_inv hT hk hf le_top le_rfl (by simp)

end Young

/-! ### Convolution with a finite measure -/

section Measure

variable [SigmaFinite μ] {m : Measure X}

/-- `f ⋆ m` only depends on the a.e. class of `f` (up to a `μ`-null set of points). -/
theorem convMeasure_ae_eq_mk [SFinite m] (hT : IsKernel μ T) {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) : convMeasure T f m =ᵐ[μ] convMeasure T (hf.mk f) m := by
  have h := (hT.quasiMeasurePreserving (m := m)).ae_eq_comp hf.ae_eq_mk
  exact (Measure.ae_ae_of_ae_prod h).mono fun x hx ↦ integral_congr_ae hx

/-- `‖f ⋆ m‖_{L^p} ≤ ‖f‖_{L^p} m(X)` for strongly measurable `f`. -/
theorem eLpNorm_convMeasure_le_of_stronglyMeasurable [IsFiniteMeasure m] (hT : IsKernel μ T)
    {f : X → ℝ} (hf : StronglyMeasurable f) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (convMeasure T f m) p μ ≤ eLpNorm f p μ * m univ := by
  refine (MinkowskiIntegral.eLpNorm_integral_le (hf.comp_measurable hT.measurable) hp).trans_eq ?_
  rw [← lintegral_const]
  exact lintegral_congr fun t ↦ eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (hT.right t)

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

/-- **The weak-type bound for convolution with a finite measure**: for `1 < p`,
`‖f ⋆ m‖_{L^{p,weak}} ≤ (p/(p−1)) ‖f‖_{L^{p,weak}} m(X)`. (The constant `1` is false: see the
module docstring.) -/
theorem wnorm_convMeasure_le [SigmaFinite μ] {m : Measure X} [IsFiniteMeasure m]
    (hT : IsKernel μ T) {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    WeakLp.wnorm (convMeasure T f m) p μ ≤
      ENNReal.ofReal (p / (p - 1)) * WeakLp.wnorm f p μ * m univ := by
  rw [WeakLp.wnorm_congr_ae (convMeasure_ae_eq_mk hT hf), WeakLp.wnorm_congr_ae hf.ae_eq_mk]
  have hf' := hf.stronglyMeasurable_mk
  have hsm := hf'.comp_measurable hT.measurable
  refine WeakLp.wnorm_le_of_setLIntegral_le hsm.integral_prod_right'.measurable hp fun E _ hE ↦ ?_
  calc _ ≤ ∫⁻ x in E, ∫⁻ t, ‖hf.mk f (T x t)‖ₑ ∂m ∂μ :=
        lintegral_mono fun x ↦ eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ t, ∫⁻ x in E, ‖hf.mk f (T x t)‖ₑ ∂μ ∂m :=
        lintegral_lintegral_swap hsm.measurable.eNorm.aemeasurable
    _ ≤ ∫⁻ _, ENNReal.ofReal (p / (p - 1)) * WeakLp.wnorm (hf.mk f) p μ * μ E ^ (1 - 1 / p) ∂m :=
        lintegral_mono fun t ↦ WeakLp.wnorm_comp_measurePreserving hf'.measurable (hT.right t) p ▸
          WeakLp.setLIntegral_enorm_le_wnorm
            (hf'.measurable.comp (hT.right t).measurable).aemeasurable hp hE
    _ = _ := by rw [lintegral_const, mul_right_comm]

end Weak

end PDEResLib.KernelConvolution
