import PDEResLib.Toolkit.MeasureTheory.Convolution.KernelYoung
import PDEResLib.Toolkit.MeasureTheory.Integrals.MinkowskiIntegralInequality
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.HarmonicAnalysis.Interpolation.WeakLpNorm

/-!
# Young's inequality for convolutions along a measure-preserving kernel

A **convolution kernel** on a measure space `(X, μ)` is a measurable map `T : X → X → X`
(`T x t` plays the role of `t⁻¹ ∘ x`, or `x − t` in an abelian group) such that both partial maps
`t ↦ T x t` and `x ↦ T x t` preserve `μ` (`IsKernel`). This covers convolution on any unimodular
group (`T x t = t⁻¹ x`), in particular the kinetic (Galilean) group of
`EllipticRegularity/Kinetic/Convolution/Young.lean`. The convolutions are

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

Young's inequality is the case `K(x, t) = |f(T x t)|` of Young's inequality for positive kernels
(`PDEResLib.eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le`), since all slices of this kernel have the
same `L^p` norm as `f`.
-/

open MeasureTheory Set Filter PDEResLib
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.KernelConvolution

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
  exact PDEResLib.lintegral_mul_le_rpow_mul_rpow_mul_rpow hΦ.aemeasurable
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
    (PDEResLib.eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le (K := fun x t ↦ ‖f (T x t)‖ₑ) hk.eNorm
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
    (PDEResLib.inv_ofReal_add_inv_ofReal (by linarith) (by linarith) hq hpqr)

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

/-- The weak quasinorm is invariant under a measure-preserving change of variables. -/
theorem wnorm_comp_measurePreserving {g : X → ℝ} (hg : Measurable g) {φ : X → X}
    (hφ : MeasurePreserving φ μ μ) (p : ℝ) :
    WeakLp.wnorm (fun x ↦ g (φ x)) p μ = WeakLp.wnorm g p μ := by
  refine iSup_congr fun l ↦ iSup_congr fun _ ↦ ?_
  rw [← hφ.measure_preimage (measurableSet_lt measurable_const hg.norm).nullMeasurableSet]
  rfl

/-- The real identity behind the layer-cake bound: with `s₀ = w a^{−1/p}`,
`a s₀ + w^p s₀^{1−p}/(p−1) = (p/(p−1)) w a^{1−1/p}`. -/
theorem layer_cake_identity {p w a : ℝ} (hp : 1 < p) (hw : 0 < w) (ha : 0 < a) :
    a * (w * a ^ (-1 / p)) + w ^ p * (-(w * a ^ (-1 / p)) ^ (-p + 1) / (-p + 1)) =
      p / (p - 1) * w * a ^ (1 - 1 / p) := by
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 < b ∧ b ^ p = a :=
    ⟨a ^ p⁻¹, by positivity, Real.rpow_inv_rpow ha.le (by linarith)⟩
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp1' : -p + 1 ≠ 0 := by linarith
  have hb1 : (b ^ p) ^ (-1 / p) = b⁻¹ := by
    rw [← Real.rpow_mul hb.le, mul_div_cancel₀ _ (by linarith), Real.rpow_neg_one]
  have hb2 : (b ^ p) ^ (1 - 1 / p) = b ^ p / b := by
    rw [← Real.rpow_mul hb.le, mul_sub, mul_one_div_cancel (by linarith), mul_one,
      Real.rpow_sub_one hb.ne']
  rw [hb1, hb2, Real.rpow_add_one (by positivity), Real.rpow_neg (by positivity),
    Real.mul_rpow hw.le (by positivity), Real.inv_rpow hb.le]
  field_simp
  ring

/-- `λ m^{1/p} ≤ B` if and only if `m ≤ (B/λ)^p`. -/
private theorem ofReal_mul_rpow_one_div_le_iff {l p : ℝ} (hl : 0 < l) (hp : 0 < p) {m B : ℝ≥0∞} :
    ENNReal.ofReal l * m ^ (1 / p) ≤ B ↔ m ≤ (B / ENNReal.ofReal l) ^ p := by
  rw [one_div, ← ENNReal.rpow_inv_le_iff hp, mul_comm,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hl).ne') (.inl ENNReal.ofReal_ne_top)]

/-- The **layer-cake bound**: on a set `E` of finite measure,
`∫_E |g| ≤ (p/(p−1)) ‖g‖_{L^{p,weak}} |E|^{1 − 1/p}` for `1 < p`. -/
theorem setLIntegral_enorm_le_wnorm {g : X → ℝ} (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 < p)
    {E : Set X} (hEfin : μ E ≠ ⊤) :
    ∫⁻ x in E, ‖g x‖ₑ ∂μ ≤
      ENNReal.ofReal (p / (p - 1)) * WeakLp.wnorm g p μ * μ E ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have he : 0 ≤ 1 - 1 / p := sub_nonneg.2 ((div_le_one hp0).2 hp.le)
  set W := WeakLp.wnorm g p μ with hW
  rcases eq_or_ne (μ E) 0 with hE0 | hE0
  · simp [Measure.restrict_eq_zero.2 hE0]
  rcases eq_or_ne W ⊤ with hWt | hWt
  · rw [hWt, ENNReal.mul_top (by simpa using div_pos hp0 hp1),
      ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 hE0) hEfin).ne']
    exact le_top
  have hdist (t : ℝ) (ht : 0 < t) : (μ.restrict E) {x | t < ‖g x‖} ≤ (W / ENNReal.ofReal t) ^ p :=
    (Measure.restrict_apply_le _ _).trans
      ((ofReal_mul_rpow_one_div_le_iff ht hp0).1 (WeakLp.le_wnorm g p μ ht))
  have hlayer : ∫⁻ x in E, ‖g x‖ₑ ∂μ = ∫⁻ t in Ioi 0, (μ.restrict E) {x | t < ‖g x‖} := by
    simp_rw [← ofReal_norm]
    exact lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun x ↦ norm_nonneg _) hg.norm.restrict
  rw [hlayer]
  rcases eq_or_ne W 0 with hW0 | hW0
  · refine (setLIntegral_mono' measurableSet_Ioi hdist).trans ?_
    simp [hW0, hp0]
  obtain ⟨w, hw, hWw⟩ : ∃ w : ℝ, 0 < w ∧ W = ENNReal.ofReal w :=
    ⟨_, ENNReal.toReal_pos hW0 hWt, (ENNReal.ofReal_toReal hWt).symm⟩
  obtain ⟨a, ha, hEa⟩ : ∃ a : ℝ, 0 < a ∧ μ E = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_pos hE0 hEfin, (ENNReal.ofReal_toReal hEfin).symm⟩
  have hs : 0 < w * a ^ (-1 / p) := by positivity
  rw [← Ioc_union_Ioi_eq_Ioi hs.le]
  calc _ ≤ (∫⁻ _ in Ioc 0 (w * a ^ (-1 / p)), μ E) +
        ∫⁻ t in Ioi (w * a ^ (-1 / p)), ENNReal.ofReal (w ^ p) * ENNReal.ofReal (t ^ (-p)) := by
        refine (lintegral_union_le _ _ _).trans (add_le_add (lintegral_mono fun t ↦
          (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ E))
          (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_))
        have ht0 : 0 < t := hs.trans ht
        refine (hdist t ht0).trans_eq ?_
        rw [hWw, ← ENNReal.ofReal_div_of_pos ht0, ENNReal.ofReal_rpow_of_nonneg (by positivity)
          hp0.le, Real.div_rpow hw.le ht0.le, Real.rpow_neg ht0.le, div_eq_mul_inv,
          ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
        have h0 : 0 ≤ -(w * a ^ (-1 / p)) ^ (-p + 1) / (-p + 1) :=
          div_nonneg_of_nonpos (neg_nonpos.2 (by positivity)) (by linarith)
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, hEa, ← ENNReal.ofReal_mul ha.le,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_rpow (by linarith) hs,
          ← neg_div, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), layer_cake_identity hp hw ha, hWw,
          ENNReal.ofReal_rpow_of_nonneg ha.le he,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- **Weak `L^p` from integrals over sets of finite measure**: if
`∫_E |h| ≤ A |E|^{1 − 1/p}` for every measurable `E` of finite measure, then
`‖h‖_{L^{p,weak}} ≤ A` (`1 < p`, `μ` σ-finite). -/
theorem wnorm_le_of_setLIntegral_le [SigmaFinite μ] {h : X → ℝ} (hh : Measurable h) {p : ℝ}
    (hp : 1 < p) {A : ℝ≥0∞}
    (hA : ∀ E, MeasurableSet E → μ E ≠ ⊤ → ∫⁻ x in E, ‖h x‖ₑ ∂μ ≤ A * μ E ^ (1 - 1 / p)) :
    WeakLp.wnorm h p μ ≤ A := by
  have hp0 : 0 < p := by linarith
  refine WeakLp.wnorm_le_iff.2 fun l hl ↦ (ofReal_mul_rpow_one_div_le_iff hl hp0).2 ?_
  by_contra! hlt
  obtain ⟨E, hE, hES, hlt, hEt⟩ :=
    Measure.exists_subset_measure_lt_top (measurableSet_lt measurable_const hh.norm) hlt
  refine hlt.not_ge ((ofReal_mul_rpow_one_div_le_iff hl hp0).1 ?_)
  have hE0 : μ E ≠ 0 := (bot_le.trans_lt hlt).ne'
  have hc : μ E ^ (1 - 1 / p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hE0) hEt.ne).ne'
  have hct : μ E ^ (1 - 1 / p) ≠ ⊤ := by finiteness
  rw [← ENNReal.mul_le_mul_iff_left hc hct, mul_assoc, ← ENNReal.rpow_add _ _ hE0 hEt.ne,
    add_sub_cancel, ENNReal.rpow_one, ← setLIntegral_const]
  refine (setLIntegral_mono' hE fun x hx ↦ ?_).trans (hA E hE hEt.ne)
  exact (ENNReal.ofReal_le_ofReal (hES hx).le).trans_eq (ofReal_norm _)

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
  refine wnorm_le_of_setLIntegral_le hsm.integral_prod_right'.measurable hp fun E _ hE ↦ ?_
  calc _ ≤ ∫⁻ x in E, ∫⁻ t, ‖hf.mk f (T x t)‖ₑ ∂m ∂μ :=
        lintegral_mono fun x ↦ eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ t, ∫⁻ x in E, ‖hf.mk f (T x t)‖ₑ ∂μ ∂m :=
        lintegral_lintegral_swap hsm.measurable.eNorm.aemeasurable
    _ ≤ ∫⁻ _, ENNReal.ofReal (p / (p - 1)) * WeakLp.wnorm (hf.mk f) p μ * μ E ^ (1 - 1 / p) ∂m :=
        lintegral_mono fun t ↦ wnorm_comp_measurePreserving hf'.measurable (hT.right t) p ▸
          setLIntegral_enorm_le_wnorm (hf'.measurable.comp (hT.right t).measurable).aemeasurable
            hp hE
    _ = _ := by rw [lintegral_const, mul_right_comm]

end Weak

end EllipticRegularity.KernelConvolution
