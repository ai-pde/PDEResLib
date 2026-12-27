import PDEResLib.ConvexIntegration.Transport.WeakSolution
import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability

/-!
# Passing to the limit in the weak formulation

The convex-integration scheme produces smooth solutions `(ρ_q, u_q, R_q)` of the
continuity-defect equation with, on every compact subinterval `[a, b] ⊆ (0, 1)`,

  `sup_{t ∈ [a,b]} ‖ρ_q(t) − ρ(t)‖_{L^p} → 0`, `sup_{t ∈ [a,b]} ‖u_q(t) − u(t)‖_{L^{p'}} → 0`,
  `sup_{t ∈ [a,b]} ‖R_q(t)‖_{L¹} → 0`.

This file proves that the limit `(ρ, u)` is then a weak solution of the transport equation
(part (b) of Theorem 1.2 of Modena–Székelyhidi, the paragraph after Lemma 3.2):

* `ConvexIntegration.TendstoLocUnifLp F f p`: locally uniform (in time) `L^p(𝕋)` convergence;
* `ConvexIntegration.norm_integral_weakIntegrand_sub_le`: the Hölder estimate for the difference
  of two weak integrands at a fixed time (`‖ρ_q − ρ‖_p ‖∂ₜφ + u_q·∇φ‖_{p'}
  + ‖ρ‖_p ‖(u_q − u)·∇φ‖_{p'}`);
* `ConvexIntegration.norm_integral_defectIntegrand_le`: `|∫ R·∇φ| ≤ d ‖∇φ‖_∞ ‖R‖_{L¹}`;
* `ConvexIntegration.integrable_and_tendsto_integral_of_tendstoUniformlyOn`: the elementary
  passage to the limit in `∫_ℝ g_q(t) dt` under uniform convergence on `[a, b]`;
* `ConvexIntegration.isWeakSolution_of_tendsto`: the main theorem.

Hölder's inequality is Mathlib's (`MemLp.integrable_mul`, `eLpNorm_smul_le_mul_eLpNorm`), in the
integral form `abs_integral_mul_le`.
-/

open MeasureTheory Set Filter Topology Torus PDEResLib
open scoped ENNReal

namespace ConvexIntegration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Locally uniform `L^p` convergence in time -/

/-- `F q → f` in `L^p(𝕋^ι)`, uniformly on every compact `[a, b] ⊆ (0, 1)`. -/
def TendstoLocUnifLp {E : Type*} [NormedAddCommGroup E] (F : ℕ → ℝ → (ι → ℝ) → E)
    (f : ℝ → (ι → ℝ) → E) (p : ℝ≥0∞) : Prop :=
  ∀ a b : ℝ, 0 < a → b < 1 →
    Tendsto (fun q => ⨆ t ∈ Icc a b, eLpNormWithoutMeasurability (fun x => F q t x - f t x) p (vol ι)) atTop (𝓝 0)

omit [DecidableEq ι] in
/-- Assume `0 < a`, `b < 1`, `0 < ε`, and `TendstoLocUnifLp F f p`. Then eventually along `atTop`
in the variable `q`, for every `t ∈ Icc a b`, the $L^{p}$ seminorm of `fun x => F q t x - f t x`
for `vol ι` is bounded above by `ε`. -/
theorem TendstoLocUnifLp.eventually {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → ℝ → (ι → ℝ) → E} {f : ℝ → (ι → ℝ) → E} {p : ℝ≥0∞} (h : TendstoLocUnifLp F f p)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ t ∈ Icc a b, eLpNormWithoutMeasurability (fun x => F q t x - f t x) p (vol ι) ≤ ε :=
  (ENNReal.tendsto_nhds_zero.1 (h a b ha hb) ε hε).mono fun _ hq t ht => iSup₂_le_iff.1 hq t ht

/-- `f` is bounded in `L^p(𝕋^ι)` on every compact `[a, b] ⊆ (0, 1)`. -/
def LocBddLp {E : Type*} [NormedAddCommGroup E] (f : ℝ → (ι → ℝ) → E) (p : ℝ≥0∞) : Prop :=
  ∀ a b : ℝ, 0 < a → b < 1 → ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, (eLpNormWithoutMeasurability (f t) p (vol ι)).toReal ≤ B

/-! ### Sums `∑ᵢ vᵢ gᵢ` with bounded `g` -/

section sum_mul

variable {r : ℝ≥0∞} {v : (ι → ℝ) → ι → ℝ} {g : ι → (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
/-- If `∀ i x, |g i x| ≤ C`, then the absolute value of `∑ i, v x i * g i x` is bounded above by
`(Fintype.card ι * C) * ‖v x‖`. -/
theorem abs_sum_mul_le {C : ℝ} (hgC : ∀ i x, |g i x| ≤ C) (x : ι → ℝ) :
    |∑ i, v x i * g i x| ≤ (Fintype.card ι * C) * ‖v x‖ := by
  calc |∑ i, v x i * g i x| ≤ ∑ i, |v x i * g i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖v x‖ * C := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (by simpa using norm_le_pi_norm (v x) i) (hgC i x) (abs_nonneg _)
          (norm_nonneg _)
    _ = (Fintype.card ι * C) * ‖v x‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [DecidableEq ι] in
/-- If `v` is almost everywhere strongly measurable with respect to `vol ι` and `∀ i, Continuous
(g i)`, then `(fun x => ∑ i, v x i * g i x)` is almost everywhere strongly measurable with respect
to `vol ι`. -/
theorem aestronglyMeasurable_sum_mul (hv : AEStronglyMeasurable v (vol ι))
    (hg : ∀ i, Continuous (g i)) :
    AEStronglyMeasurable (fun x => ∑ i, v x i * g i x) (vol ι) := by
  have h := Finset.aestronglyMeasurable_sum (μ := vol ι) Finset.univ
    (f := fun i x => v x i * g i x) (fun i _ =>
    ((continuous_apply i).comp_aestronglyMeasurable hv).mul (hg i).aestronglyMeasurable)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [Finset.sum_apply]

omit [DecidableEq ι] in
/-- If `0 ≤ C` and `∀ i x, |g i x| ≤ C`, then the $L^{r}$ seminorm of `(fun x => ∑ i, v x i * g i
x)` for `vol ι` is bounded above by `ENNReal.ofReal (Fintype.card ι * C) * eLpNorm v r (vol ι)`.
-/
theorem eLpNorm_sum_mul_le {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ i x, |g i x| ≤ C) :
    PDEResLib.eLpNormWithoutMeasurability (fun x => ∑ i, v x i * g i x) r (vol ι)
      ≤ ENNReal.ofReal (Fintype.card ι * C) * PDEResLib.eLpNormWithoutMeasurability v r (vol ι) :=
  PDEResLib.eLpNormWithoutMeasurability_le_mul_of_ae_le_mul
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_sum_mul_le hgC x)

omit [DecidableEq ι] in
private theorem eLpNorm_sum_mul_le_of_aestronglyMeasurable (hv : AEStronglyMeasurable v (vol ι))
    (hg : ∀ i, Continuous (g i)) {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ i x, |g i x| ≤ C) :
    eLpNorm (fun x => ∑ i, v x i * g i x) r (vol ι)
      ≤ ENNReal.ofReal (Fintype.card ι * C) * eLpNorm v r (vol ι) := by
  simpa only [PDEResLib.eLpNormWithoutMeasurability_eq (aestronglyMeasurable_sum_mul hv hg),
    PDEResLib.eLpNormWithoutMeasurability_eq hv] using eLpNorm_sum_mul_le (v := v) (r := r) hC hgC

omit [DecidableEq ι] in
/-- Assume `v` belongs to $L^{r}$ with respect to `vol ι`, `∀ i, Continuous (g i)`, `0 ≤ C`, and
`∀ i x, |g i x| ≤ C`. Then `(fun x => ∑ i, v x i * g i x)` belongs to $L^{r}$ with respect to `vol
ι`. -/
theorem memLp_sum_mul (hv : MemLp v r (vol ι)) (hg : ∀ i, Continuous (g i)) {C : ℝ} (hC : 0 ≤ C)
    (hgC : ∀ i x, |g i x| ≤ C) : MemLp (fun x => ∑ i, v x i * g i x) r (vol ι) :=
  (eLpNorm_sum_mul_le_of_aestronglyMeasurable hv.aestronglyMeasurable hg hC hgC).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.eLpNorm_lt_top)

end sum_mul

/-! ### Estimates at a fixed time -/

/-- **Hölder's inequality**: `|∫ f g| ≤ ‖f‖_{L^p} ‖g‖_{L^q}` for `1/p + 1/q = 1`. -/
private theorem abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f g : α → ℝ} (hf : MemLp f p μ)
    (hg : MemLp g q μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  refine (abs_integral_le_integral_abs).trans ?_
  have h1 : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    h1.abs.aestronglyMeasurable, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) ?_
  have h : eLpNorm (fun x => f x * g x) 1 μ ≤ eLpNorm f p μ * eLpNorm g q μ :=
    eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1)
      hf.aestronglyMeasurable hg.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable] at h
  simpa only [Real.enorm_eq_ofReal_abs] using h

omit [DecidableEq ι] in
/-- The norm of `∫ x, f x ∂(vol ι)` is bounded above by `(eLpNorm f 1 (vol ι)).toReal`. -/
theorem norm_integral_le_eLpNorm_one {f : (ι → ℝ) → ℝ} :
    ‖∫ x, f x ∂(vol ι)‖ ≤ (PDEResLib.eLpNormWithoutMeasurability f 1 (vol ι)).toReal := by
  rw [PDEResLib.eLpNormWithoutMeasurability_eq_lintegral one_ne_zero ENNReal.one_ne_top]
  simpa only [ENNReal.toReal_one, one_div_one, ENNReal.rpow_one, ofReal_norm] using
    norm_integral_le_lintegral_norm (μ := vol ι) f

/-- A uniform bound `C` on `|∂ₜφ|` and all `|∂ᵢφ|`. -/
theorem TestFunction.exists_bound (φ : TestFunction ι) :
    ∃ C, 0 ≤ C ∧ (∀ t x, |dt φ t x| ≤ C) ∧ ∀ i t x, |pd i (φ t) x| ≤ C := by
  obtain ⟨C₀, hC₀, h₀⟩ := φ.exists_bound_dt
  choose Ci hCi hi using fun i => φ.exists_bound_pd i
  have hsum : 0 ≤ ∑ i, Ci i := Finset.sum_nonneg fun i _ => hCi i
  refine ⟨C₀ + ∑ i, Ci i, add_nonneg hC₀ hsum, fun t x => ?_, fun i t x => ?_⟩
  · exact (h₀ t x).trans (le_add_of_nonneg_right hsum)
  · calc |pd i (φ t) x| ≤ Ci i := hi i t x
      _ ≤ ∑ j, Ci j := Finset.single_le_sum (fun j _ => hCi j) (Finset.mem_univ i)
      _ ≤ C₀ + ∑ j, Ci j := le_add_of_nonneg_left hC₀

/-- `|∫_{𝕋} R · ∇φ| ≤ d ‖∇φ‖_∞ ‖R‖_{L¹}`. -/
theorem norm_integral_defectIntegrand_le {R : ℝ → (ι → ℝ) → ι → ℝ} (φ : TestFunction ι)
    {C : ℝ} (hC : 0 ≤ C) (hφC : ∀ i t x, |pd i (φ t) x| ≤ C) {t : ℝ}
    (hR : MemLp (R t) 1 (vol ι)) :
    ‖∫ x, defectIntegrand R φ t x ∂(vol ι)‖
      ≤ (Fintype.card ι * C) * (eLpNorm (R t) 1 (vol ι)).toReal := by
  have hg : ∀ i, Continuous (fun x => pd i (φ t) x) := fun i =>
    continuous_pd (φ.smooth.contDiff_slice t) (by simp) i
  have hm : AEStronglyMeasurable (defectIntegrand R φ t) (vol ι) :=
    aestronglyMeasurable_sum_mul hR.aestronglyMeasurable hg
  refine (norm_integral_le_eLpNorm_one.trans_eq
    (congrArg ENNReal.toReal (PDEResLib.eLpNormWithoutMeasurability_eq hm))).trans ?_
  have h := eLpNorm_sum_mul_le_of_aestronglyMeasurable (r := 1) hR.aestronglyMeasurable hg hC
    fun i x => hφC i t x
  calc (eLpNorm (defectIntegrand R φ t) 1 (vol ι)).toReal
      ≤ (ENNReal.ofReal (Fintype.card ι * C) * eLpNorm (R t) 1 (vol ι)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR.eLpNorm_ne_top) h
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

section holder

variable {p p' : ℝ≥0∞} [ENNReal.HolderConjugate p p']

/-- The Hölder estimate for the difference of two weak integrands at a fixed time. -/
theorem norm_integral_weakIntegrand_sub_le {ρ₁ ρ₂ : ℝ → (ι → ℝ) → ℝ}
    {u₁ u₂ : ℝ → (ι → ℝ) → ι → ℝ} (φ : TestFunction ι) {C : ℝ} (hC : 0 ≤ C)
    (hφt : ∀ t x, |dt φ t x| ≤ C) (hφC : ∀ i t x, |pd i (φ t) x| ≤ C) {t : ℝ}
    (h1 : MemLp (ρ₁ t) p (vol ι)) (h2 : MemLp (ρ₂ t) p (vol ι))
    (k1 : MemLp (u₁ t) p' (vol ι)) (k2 : MemLp (u₂ t) p' (vol ι)) :
    ‖(∫ x, weakIntegrand ρ₁ u₁ φ t x ∂(vol ι)) - ∫ x, weakIntegrand ρ₂ u₂ φ t x ∂(vol ι)‖
      ≤ (eLpNorm (fun x => ρ₁ t x - ρ₂ t x) p (vol ι)).toReal
          * (C * (1 + Fintype.card ι * (eLpNorm (u₁ t) p' (vol ι)).toReal))
        + (eLpNorm (ρ₂ t) p (vol ι)).toReal
          * (Fintype.card ι * C * (eLpNorm (fun x => u₁ t x - u₂ t x) p' (vol ι)).toReal) := by
  set D : ℝ := (Fintype.card ι : ℝ) with hD
  set G₁ : (ι → ℝ) → ℝ := fun x => dt φ t x + ∑ i, u₁ t x i * pd i (φ t) x with hG₁
  set G₂ : (ι → ℝ) → ℝ := fun x => dt φ t x + ∑ i, u₂ t x i * pd i (φ t) x with hG₂
  have hdt : MemLp (dt φ t) p' (vol ι) :=
    (φ.smooth.dt.periodic t).memLp (φ.smooth.dt.continuous_slice t) p'
  have hpd : ∀ i, Continuous (pd i (φ t)) := fun i =>
    continuous_pd (φ.smooth.contDiff_slice t) (by simp) i
  have hS₁ : MemLp (fun x => ∑ i, u₁ t x i * pd i (φ t) x) p' (vol ι) :=
    memLp_sum_mul k1 hpd hC fun i x => hφC i t x
  have hS₂ : MemLp (fun x => ∑ i, u₂ t x i * pd i (φ t) x) p' (vol ι) :=
    memLp_sum_mul k2 hpd hC fun i x => hφC i t x
  have hG₁m : MemLp G₁ p' (vol ι) := hdt.add hS₁
  have hG₂m : MemLp G₂ p' (vol ι) := hdt.add hS₂
  have hG₁₂ : MemLp (fun x => G₁ x - G₂ x) p' (vol ι) := hG₁m.sub hG₂m
  have h12 : MemLp (fun x => ρ₁ t x - ρ₂ t x) p (vol ι) := h1.sub h2
  have k12 : MemLp (fun x => u₁ t x - u₂ t x) p' (vol ι) := k1.sub k2
  have hp'1 : 1 ≤ p' := ENNReal.HolderConjugate.one_le p' p
  -- bound on `G₁`
  have bG₁ : (eLpNorm G₁ p' (vol ι)).toReal ≤ C * (1 + D * (eLpNorm (u₁ t) p' (vol ι)).toReal) := by
    have e1 : eLpNorm G₁ p' (vol ι)
        ≤ eLpNorm (dt φ t) p' (vol ι)
          + eLpNorm (fun x => ∑ i, u₁ t x i * pd i (φ t) x) p' (vol ι) :=
      eLpNorm_add_le hp'1
    have e2 : eLpNorm (dt φ t) p' (vol ι) ≤ ENNReal.ofReal C := by
      rw [← PDEResLib.eLpNormWithoutMeasurability_eq hdt.aestronglyMeasurable]
      exact eLpNorm_le_of_forall_le fun x => by rw [Real.norm_eq_abs]; exact hφt t x
    have e3 := eLpNorm_sum_mul_le_of_aestronglyMeasurable (r := p') k1.aestronglyMeasurable hpd hC
      fun i x => hφC i t x
    have hfin : ENNReal.ofReal (D * C) * eLpNorm (u₁ t) p' (vol ι) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top k1.eLpNorm_ne_top
    calc (eLpNorm G₁ p' (vol ι)).toReal
        ≤ (ENNReal.ofReal C + ENNReal.ofReal (D * C) * eLpNorm (u₁ t) p' (vol ι)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfin⟩)
            (e1.trans (add_le_add e2 e3))
      _ = C + D * C * (eLpNorm (u₁ t) p' (vol ι)).toReal := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal (by positivity)]
      _ = C * (1 + D * (eLpNorm (u₁ t) p' (vol ι)).toReal) := by ring
  -- bound on `G₁ - G₂`
  have bG₁₂ : (eLpNorm (fun x => G₁ x - G₂ x) p' (vol ι)).toReal
      ≤ D * C * (eLpNorm (fun x => u₁ t x - u₂ t x) p' (vol ι)).toReal := by
    have e : (fun x => G₁ x - G₂ x) = fun x => ∑ i, (u₁ t x - u₂ t x) i * pd i (φ t) x := by
      funext x
      simp only [hG₁, hG₂, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Pi.sub_apply,
        sub_mul]
    rw [e]
    have e3 := eLpNorm_sum_mul_le_of_aestronglyMeasurable (r := p') k12.aestronglyMeasurable hpd hC fun i x => hφC i t x
    calc (eLpNorm (fun x => ∑ i, (u₁ t x - u₂ t x) i * pd i (φ t) x) p' (vol ι)).toReal
        ≤ (ENNReal.ofReal (D * C) * eLpNorm (fun x => u₁ t x - u₂ t x) p' (vol ι)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top k12.eLpNorm_ne_top) e3
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  -- split the difference
  have i₁ : Integrable (fun x => ρ₁ t x * G₁ x) (vol ι) :=
    h1.integrable_mul hG₁m
  have i₂ : Integrable (fun x => ρ₂ t x * G₂ x) (vol ι) :=
    h2.integrable_mul hG₂m
  have i₃ : Integrable (fun x => (ρ₁ t x - ρ₂ t x) * G₁ x) (vol ι) :=
    h12.integrable_mul hG₁m
  have i₄ : Integrable (fun x => ρ₂ t x * (G₁ x - G₂ x)) (vol ι) :=
    h2.integrable_mul hG₁₂
  have hsplit : (∫ x, weakIntegrand ρ₁ u₁ φ t x ∂(vol ι)) - ∫ x, weakIntegrand ρ₂ u₂ φ t x ∂(vol ι)
      = (∫ x, (ρ₁ t x - ρ₂ t x) * G₁ x ∂(vol ι)) + ∫ x, ρ₂ t x * (G₁ x - G₂ x) ∂(vol ι) := by
    rw [← integral_add i₃ i₄]
    show (∫ x, ρ₁ t x * G₁ x ∂(vol ι)) - ∫ x, ρ₂ t x * G₂ x ∂(vol ι) = _
    rw [← integral_sub i₁ i₂]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hH₁ := abs_integral_mul_le (μ := vol ι) h12 hG₁m
  have hH₂ := abs_integral_mul_le (μ := vol ι) h2 hG₁₂
  rw [hsplit, Real.norm_eq_abs]
  calc |(∫ x, (ρ₁ t x - ρ₂ t x) * G₁ x ∂(vol ι)) + ∫ x, ρ₂ t x * (G₁ x - G₂ x) ∂(vol ι)|
      ≤ |∫ x, (ρ₁ t x - ρ₂ t x) * G₁ x ∂(vol ι)| + |∫ x, ρ₂ t x * (G₁ x - G₂ x) ∂(vol ι)| :=
        abs_add_le _ _
    _ ≤ (eLpNorm (fun x => ρ₁ t x - ρ₂ t x) p (vol ι)).toReal * (eLpNorm G₁ p' (vol ι)).toReal
        + (eLpNorm (ρ₂ t) p (vol ι)).toReal
          * (eLpNorm (fun x => G₁ x - G₂ x) p' (vol ι)).toReal := add_le_add hH₁ hH₂
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left bG₁ ENNReal.toReal_nonneg)
        (mul_le_mul_of_nonneg_left bG₁₂ ENNReal.toReal_nonneg)

end holder

/-! ### Passing to the limit in time integrals -/

/-- If `g_q` and `g` vanish outside `[a, b]`, the `g_q` are integrable and `g_q → g` uniformly on
`[a, b]`, then `g` is integrable and `∫ g_q → ∫ g`. -/
theorem integrable_and_tendsto_integral_of_tendstoUniformlyOn {gq : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {a b : ℝ} (hgq : ∀ q, Integrable (gq q)) (hgq0 : ∀ q t, t ∉ Icc a b → gq q t = 0)
    (hg0 : ∀ t, t ∉ Icc a b → g t = 0) (hlim : TendstoUniformlyOn gq g atTop (Icc a b)) :
    Integrable g ∧ Tendsto (fun q => ∫ t, gq q t) atTop (𝓝 (∫ t, g t)) := by
  have hpt : ∀ t, Tendsto (fun q => gq q t) atTop (𝓝 (g t)) := by
    intro t
    by_cases ht : t ∈ Icc a b
    · exact hlim.tendsto_at ht
    · simp only [hgq0 _ t ht, hg0 t ht]; exact tendsto_const_nhds
  have hmeas : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun q => (hgq q).aestronglyMeasurable)
      (Eventually.of_forall hpt)
  obtain ⟨N, hN⟩ : ∃ N, ∀ t ∈ Icc a b, dist (g t) (gq N t) < 1 :=
    ((Metric.tendstoUniformlyOn_iff.1 hlim) 1 one_pos).exists
  have hint : Integrable g := by
    have hG : Integrable (fun t => |gq N t| + (Icc a b).indicator (fun _ => (1 : ℝ)) t) :=
      (hgq N).abs.add ((integrable_indicator_iff measurableSet_Icc).2
        (continuous_const.integrableOn_Icc))
    refine hG.mono' hmeas (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    by_cases ht : t ∈ Icc a b
    · rw [indicator_of_mem ht]
      have := hN t ht
      rw [Real.dist_eq] at this
      calc |g t| = |gq N t + (g t - gq N t)| := by ring_nf
        _ ≤ |gq N t| + |g t - gq N t| := abs_add_le _ _
        _ ≤ |gq N t| + 1 := by linarith
    · rw [hg0 t ht, abs_zero]
      exact add_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) t)
  refine ⟨hint, ?_⟩
  have hvol : volume (Icc a b) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hm : 0 ≤ max (b - a) 0 := le_max_right _ _
  have hε' : 0 < ε / (max (b - a) 0 + 1) := div_pos hε (by linarith)
  obtain ⟨N', hN'⟩ := Filter.eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hlim) _ hε')
  refine ⟨N', fun q hq => ?_⟩
  have hbound : ∀ t ∈ Icc a b, ‖gq q t - g t‖ ≤ ε / (max (b - a) 0 + 1) := fun t ht => by
    rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]; exact (hN' q hq t ht).le
  calc dist (∫ t, gq q t) (∫ t, g t) = ‖∫ t, (gq q t - g t)‖ := by
        rw [Real.dist_eq, integral_sub (hgq q) hint]; rfl
    _ = ‖∫ t in Icc a b, (gq q t - g t)‖ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          rw [hgq0 q t ht, hg0 t ht, sub_zero]]
    _ ≤ ε / (max (b - a) 0 + 1) * volume.real (Icc a b) :=
        norm_setIntegral_le_of_norm_le_const hvol hbound
    _ = ε / (max (b - a) 0 + 1) * max (b - a) 0 := by rw [Real.volume_real_Icc]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

/-! ### The limit theorem -/

section main

variable {p p' : ℝ≥0∞} [ENNReal.HolderConjugate p p']

/-- The hypotheses of the limit theorem: weak defect solutions `(ρ_q, u_q, R_q)` with
`ρ_q(t) ∈ L^p`, `u_q(t) ∈ L^{p'}`, `R_q(t) ∈ L¹`, converging locally uniformly in time to
`(ρ, u, 0)` in `L^p`, `L^{p'}`, `L¹`, with `ρ`, `u` locally bounded in `L^p`, `L^{p'}`. -/
structure LimitData (ρq : ℕ → ℝ → (ι → ℝ) → ℝ) (uq Rq : ℕ → ℝ → (ι → ℝ) → ι → ℝ)
    (ρ : ℝ → (ι → ℝ) → ℝ) (u : ℝ → (ι → ℝ) → ι → ℝ) (p p' : ℝ≥0∞) : Prop where
  /-- For every `q`, `IsWeakDefectSolution (ρq q) (uq q) (Rq q)`. -/
  weak : ∀ q, IsWeakDefectSolution (ρq q) (uq q) (Rq q)
  /-- For every `q t`, if `t` belongs to `Ioo (0 : ℝ) 1`, then `ρq q t` belongs to $L^{p}$ with
  respect to `vol ι`. -/
  ρq_memLp : ∀ q t, t ∈ Ioo (0 : ℝ) 1 → MemLp (ρq q t) p (vol ι)
  /-- For every `q t`, if `t` belongs to `Ioo (0 : ℝ) 1`, then `uq q t` belongs to the Lebesgue
  space of exponent `p'` with respect to `vol ι`. -/
  uq_memLp : ∀ q t, t ∈ Ioo (0 : ℝ) 1 → MemLp (uq q t) p' (vol ι)
  /-- For every `q t`, if `t` belongs to `Ioo (0 : ℝ) 1`, then `Rq q t` belongs to $L^1$ with
  respect to `vol ι`. -/
  Rq_memLp : ∀ q t, t ∈ Ioo (0 : ℝ) 1 → MemLp (Rq q t) 1 (vol ι)
  /-- For every `t ∈ Ioo (0 : ℝ) 1`, `ρ t` belongs to $L^{p}$ with respect to `vol ι`. -/
  ρ_memLp : ∀ t ∈ Ioo (0 : ℝ) 1, MemLp (ρ t) p (vol ι)
  /-- For every `t ∈ Ioo (0 : ℝ) 1`, `u t` belongs to the Lebesgue space of exponent `p'` with
  respect to `vol ι`. -/
  u_memLp : ∀ t ∈ Ioo (0 : ℝ) 1, MemLp (u t) p' (vol ι)
  /-- The limiting density has locally bounded spatial $L^p$ norm in time. -/
  ρ_bdd : LocBddLp ρ p
  /-- The limiting velocity has locally bounded spatial norm at the conjugate exponent. -/
  u_bdd : LocBddLp u p'
  /-- The approximants converge locally uniformly in time in the indicated spatial Lebesgue norm.
  -/
  ρ_lim : TendstoLocUnifLp ρq ρ p
  /-- The approximants converge locally uniformly in time in the indicated spatial Lebesgue norm.
  -/
  u_lim : TendstoLocUnifLp uq u p'
  /-- The defects converge to zero locally uniformly in time in spatial $L^1$. -/
  R_lim : TendstoLocUnifLp Rq (fun _ _ => 0) 1

namespace LimitData

variable {ρq : ℕ → ℝ → (ι → ℝ) → ℝ} {uq Rq : ℕ → ℝ → (ι → ℝ) → ι → ℝ}
  {ρ : ℝ → (ι → ℝ) → ℝ} {u : ℝ → (ι → ℝ) → ι → ℝ} (h : LimitData ρq uq Rq ρ u p p')

include h

/-- The time integrands of the weak formulation converge uniformly on the time support of the test
function. -/
theorem tendstoUniformlyOn_integral_weakIntegrand (φ : TestFunction ι) :
    TendstoUniformlyOn (fun q t => ∫ x, weakIntegrand (ρq q) (uq q) φ t x ∂(vol ι))
      (fun t => ∫ x, weakIntegrand ρ u φ t x ∂(vol ι)) atTop (Icc φ.a φ.b) := by
  obtain ⟨C, hC, hφt, hφC⟩ := φ.exists_bound
  obtain ⟨Bρ, hBρ0, hBρ⟩ := h.ρ_bdd φ.a φ.b φ.a_pos φ.b_lt_one
  obtain ⟨Bu, hBu0, hBu⟩ := h.u_bdd φ.a φ.b φ.a_pos φ.b_lt_one
  set D : ℝ := (Fintype.card ι : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  set K : ℝ := C * (1 + D * (Bu + 1)) + Bρ * (D * C) with hK
  have hK0 : 0 ≤ K := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hr : 0 < ε / (2 * (K + 1)) := by positivity
  set r := ε / (2 * (K + 1)) with hr_def
  have hp'1 : 1 ≤ p' := ENNReal.HolderConjugate.one_le p' p
  filter_upwards [h.ρ_lim.eventually φ.a_pos φ.b_lt_one (ENNReal.ofReal_pos.2 hr),
    h.u_lim.eventually φ.a_pos φ.b_lt_one (ENNReal.ofReal_pos.2 hr),
    h.u_lim.eventually φ.a_pos φ.b_lt_one (ENNReal.ofReal_pos.2 one_pos)] with q hρ hu hu1 t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := φ.Icc_subset_Ioo ht
  have hρm := h.ρ_memLp t ht'
  have hum := h.u_memLp t ht'
  have hρqm := h.ρq_memLp q t ht'
  have huqm := h.uq_memLp q t ht'
  have hρdiff : AEStronglyMeasurable (fun x => ρq q t x - ρ t x) (vol ι) :=
    (hρqm.sub hρm).aestronglyMeasurable
  have hdiff : MemLp (fun x => uq q t x - u t x) p' (vol ι) := huqm.sub hum
  have hBu' := hBu t ht
  rw [eLpNormWithoutMeasurability_eq hum.aestronglyMeasurable] at hBu'
  have δρ : (eLpNorm (fun x => ρq q t x - ρ t x) p (vol ι)).toReal ≤ r :=
    ENNReal.toReal_le_of_le_ofReal hr.le (by
      rw [← eLpNormWithoutMeasurability_eq hρdiff]
      exact hρ t ht)
  have δu : (eLpNorm (fun x => uq q t x - u t x) p' (vol ι)).toReal ≤ r :=
    ENNReal.toReal_le_of_le_ofReal hr.le (by
      rw [← eLpNormWithoutMeasurability_eq hdiff.aestronglyMeasurable]
      exact hu t ht)
  have δu1 : (eLpNorm (fun x => uq q t x - u t x) p' (vol ι)).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [← eLpNormWithoutMeasurability_eq hdiff.aestronglyMeasurable]
      exact hu1 t ht)
  have huq_le : (eLpNorm (uq q t) p' (vol ι)).toReal ≤ Bu + 1 := by
    have e : uq q t = (fun x => uq q t x - u t x) + u t := by funext x; simp
    have := eLpNorm_add_le (μ := vol ι) (f := fun x => uq q t x - u t x) (g := u t) hp'1
    rw [← e] at this
    calc (eLpNorm (uq q t) p' (vol ι)).toReal
        ≤ (eLpNorm (fun x => uq q t x - u t x) p' (vol ι)
            + eLpNorm (u t) p' (vol ι)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hdiff.eLpNorm_ne_top, hum.eLpNorm_ne_top⟩) this
      _ = (eLpNorm (fun x => uq q t x - u t x) p' (vol ι)).toReal
            + (eLpNorm (u t) p' (vol ι)).toReal := ENNReal.toReal_add hdiff.eLpNorm_ne_top hum.eLpNorm_ne_top
      _ ≤ 1 + Bu := add_le_add δu1 hBu'
      _ = Bu + 1 := add_comm _ _
  have hmain := norm_integral_weakIntegrand_sub_le (p := p) (p' := p') φ hC hφt hφC hρqm hρm
    huqm hum
  rw [dist_comm, Real.dist_eq, ← Real.norm_eq_abs]
  have hρt : (eLpNorm (ρ t) p (vol ι)).toReal ≤ Bρ := by
    rw [← eLpNormWithoutMeasurability_eq hρm.aestronglyMeasurable]
    exact hBρ t ht
  calc ‖(∫ x, weakIntegrand (ρq q) (uq q) φ t x ∂(vol ι))
          - ∫ x, weakIntegrand ρ u φ t x ∂(vol ι)‖
      ≤ _ := hmain
    _ ≤ r * (C * (1 + D * (Bu + 1))) + Bρ * (D * C * r) := by
        have hnn1 : 0 ≤ C * (1 + D * (eLpNorm (uq q t) p' (vol ι)).toReal) := by positivity
        have hnn2 : 0 ≤ (eLpNorm (ρ t) p (vol ι)).toReal := ENNReal.toReal_nonneg
        refine add_le_add ?_ ?_
        · exact mul_le_mul δρ (by gcongr) hnn1 hr.le
        · exact mul_le_mul hρt (by gcongr) (by positivity) hBρ0
    _ = r * K := by ring
    _ < ε := by
        rw [hr_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

omit [p.HolderConjugate p'] in
/-- The defect terms converge uniformly to zero on the time support of the test function. -/
theorem tendstoUniformlyOn_integral_defectIntegrand (φ : TestFunction ι) :
    TendstoUniformlyOn (fun q t => ∫ x, defectIntegrand (Rq q) φ t x ∂(vol ι)) (fun _ => 0)
      atTop (Icc φ.a φ.b) := by
  obtain ⟨C, hC, -, hφC⟩ := φ.exists_bound
  set D : ℝ := (Fintype.card ι : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hr : 0 < ε / (D * C + 1) := by positivity
  filter_upwards [h.R_lim.eventually φ.a_pos φ.b_lt_one (ENNReal.ofReal_pos.2 hr)] with q hR t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := φ.Icc_subset_Ioo ht
  have hRm := h.Rq_memLp q t ht'
  have hR' : (eLpNorm (Rq q t) 1 (vol ι)).toReal ≤ ε / (D * C + 1) := by
    have := hR t ht
    simp only [sub_zero, eLpNormWithoutMeasurability_eq hRm.aestronglyMeasurable] at this
    exact ENNReal.toReal_le_of_le_ofReal hr.le this
  rw [dist_comm, dist_zero_right]
  calc ‖∫ x, defectIntegrand (Rq q) φ t x ∂(vol ι)‖
      ≤ D * C * (eLpNorm (Rq q t) 1 (vol ι)).toReal :=
        norm_integral_defectIntegrand_le φ hC hφC hRm
    _ ≤ D * C * (ε / (D * C + 1)) := by gcongr
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Passage to the limit**: the limit `(ρ, u)` is a weak solution of the transport equation. -/
theorem isWeakSolution : IsWeakSolution ρ u where
  integrable φ :=
    (integrable_and_tendsto_integral_of_tendstoUniformlyOn (fun q => (h.weak q).integrable φ)
      (fun q t ht => by rw [weakIntegrand_eq_zero φ ht]; simp)
      (fun t ht => by rw [weakIntegrand_eq_zero φ ht]; simp)
      (h.tendstoUniformlyOn_integral_weakIntegrand φ)).1
  eq φ := by
    obtain ⟨-, hA⟩ := integrable_and_tendsto_integral_of_tendstoUniformlyOn
      (fun q => (h.weak q).integrable φ)
      (fun q t ht => by rw [weakIntegrand_eq_zero φ ht]; simp)
      (fun t ht => by rw [weakIntegrand_eq_zero φ ht]; simp)
      (h.tendstoUniformlyOn_integral_weakIntegrand φ)
    obtain ⟨-, hD⟩ := integrable_and_tendsto_integral_of_tendstoUniformlyOn
      (fun q => (h.weak q).integrable_defect φ)
      (fun q t ht => by rw [defectIntegrand_eq_zero φ ht]; simp)
      (fun _ _ => rfl) (h.tendstoUniformlyOn_integral_defectIntegrand φ)
    have hAq : Tendsto (fun q => ∫ t, ∫ x, weakIntegrand (ρq q) (uq q) φ t x ∂(vol ι)) atTop
        (𝓝 0) := by
      have e : (fun q => ∫ t, ∫ x, weakIntegrand (ρq q) (uq q) φ t x ∂(vol ι))
          = fun q => - ∫ t, ∫ x, defectIntegrand (Rq q) φ t x ∂(vol ι) :=
        funext fun q => (h.weak q).eq φ
      rw [e]
      simpa using hD.neg
    exact tendsto_nhds_unique hA hAq
  divFree t ht ψ hψ hψp := by
    have hpdc : ∀ i, Continuous (pd i ψ) := fun i => continuous_pd hψ (by simp) i
    choose Ci hCi using fun i => (hψp.pd i).exists_bound (hpdc i)
    set C : ℝ := ∑ i, |Ci i| with hC
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hCb : ∀ i x, |pd i ψ x| ≤ C := fun i x => by
      have h1 := hCi i x
      rw [Real.norm_eq_abs] at h1
      exact (h1.trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (Ci j)) (Finset.mem_univ i))
    set D : ℝ := (Fintype.card ι : ℝ) with hD
    have hD0 : 0 ≤ D := by positivity
    have hp'1 : 1 ≤ p' := ENNReal.HolderConjugate.one_le p' p
    set W : ℕ → ℝ := fun q => ∫ x, ∑ i, uq q t x i * pd i ψ x ∂(vol ι) with hW
    have hW0 : ∀ q, W q = 0 := fun q => (h.weak q).divFree t ht ψ hψ hψp
    have hum := h.u_memLp t ht
    have hint : ∀ q, Integrable (fun x => ∑ i, uq q t x i * pd i ψ x) (vol ι) := fun q =>
      (memLp_sum_mul (h.uq_memLp q t ht) hpdc hC0 hCb).integrable hp'1
    have hintu : Integrable (fun x => ∑ i, u t x i * pd i ψ x) (vol ι) :=
      (memLp_sum_mul hum hpdc hC0 hCb).integrable hp'1
    have hlim : Tendsto W atTop (𝓝 (∫ x, ∑ i, u t x i * pd i ψ x ∂(vol ι))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hr : 0 < ε / (D * C + 1) := by positivity
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
        (h.u_lim.eventually ht.1 ht.2 (ENNReal.ofReal_pos.2 hr))
      refine ⟨N, fun q hq => ?_⟩
      have hdiff : MemLp (fun x => uq q t x - u t x) p' (vol ι) := (h.uq_memLp q t ht).sub hum
      have hdiff1 : MemLp (fun x => uq q t x - u t x) 1 (vol ι) := hdiff.mono_exponent hp'1
      have hδ : (eLpNorm (fun x => uq q t x - u t x) 1 (vol ι)).toReal ≤ ε / (D * C + 1) :=
        ENNReal.toReal_le_of_le_ofReal hr.le
          ((eLpNorm_le_eLpNorm_of_exponent_le hp'1).trans (by
            rw [← eLpNormWithoutMeasurability_eq hdiff.aestronglyMeasurable]
            exact hN q hq t (left_mem_Icc.2 le_rfl)))
      have e : W q - ∫ x, ∑ i, u t x i * pd i ψ x ∂(vol ι)
          = ∫ x, ∑ i, (uq q t x - u t x) i * pd i ψ x ∂(vol ι) := by
        rw [← integral_sub (hint q) hintu]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Pi.sub_apply, ← Finset.sum_sub_distrib, sub_mul]
      rw [Real.dist_eq, ← Real.norm_eq_abs, e]
      calc ‖∫ x, ∑ i, (uq q t x - u t x) i * pd i ψ x ∂(vol ι)‖
          ≤ (eLpNorm (fun x => ∑ i, (uq q t x - u t x) i * pd i ψ x) 1 (vol ι)).toReal :=
            norm_integral_le_eLpNorm_one.trans_eq (congrArg ENNReal.toReal
              (PDEResLib.eLpNormWithoutMeasurability_eq
                (aestronglyMeasurable_sum_mul hdiff1.aestronglyMeasurable hpdc)))
        _ ≤ (ENNReal.ofReal (D * C) * eLpNorm (fun x => uq q t x - u t x) 1 (vol ι)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiff1.eLpNorm_ne_top)
              (eLpNorm_sum_mul_le_of_aestronglyMeasurable hdiff1.aestronglyMeasurable hpdc hC0 hCb)
        _ = D * C * (eLpNorm (fun x => uq q t x - u t x) 1 (vol ι)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        _ ≤ D * C * (ε / (D * C + 1)) := by gcongr
        _ < ε := by
            rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
            nlinarith
    have h0 : Tendsto W atTop (𝓝 0) := by
      rw [show W = fun _ => 0 from funext hW0]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim h0

end LimitData

end main

end ConvexIntegration
