import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Calculus
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian

/-!
# A chain rule inequality for convex functionals on a Gelfand triple

Let `V ⊂ H ⊂ V'` be a Gelfand triple and `u ∈ L²(a, b; V)` with `u' = w ∈ L²(a, b; V')`
(`GelfandTriple.MemW a b 2 2 u w`), `ũ` its continuous representative in `H`. Let `Φ : H → ℝ` be
continuous and let `N : V → V` (continuous, `‖N v‖ ≤ C ‖v‖`) give subgradients of `Φ` at the
points of `V`:

  `Φ(ι v) + 2 ⟪ι (N v), y − ι v⟫ ≤ Φ(y)`   for all `v ∈ V`, `y ∈ H`.

Then (`GelfandTriple.MemW.le_add_two_mul_integral_of_subgradient`)

  `Φ(ũ(t)) ≤ Φ(ũ(a)) + 2 ∫ₐᵗ ⟨w, N u⟩`   for `t ∈ [a, b]`.

For `Φ(y) = ‖y‖²`, `N = id` this is half of the energy identity of Lions–Magenes; for
`H = L²(ν)`, `Φ(y) = ‖min(y, 0)‖²` and `N v` the negative part of `v` it is the energy inequality
for the negative part used in Stampacchia's method (`Positivity/Stampacchia.lean`); for
`Φ(y) = ‖(y − k)₊‖²` it is the one of the maximum principle.

## Proof

No time regularization of `u` and no differentiability of `Φ` are needed. Convexity at a point
`τ` where `ũ(τ) = ι u(τ)` gives `Φ(ũ(τ)) − Φ(ũ(τ − h)) ≤ 2 ⟪ι N u(τ), ũ(τ) − ũ(τ − h)⟫
= 2 h ⟨Sₕ w(τ), N u(τ)⟩` with the backward **Steklov average** `Sₕ w(τ) = h⁻¹ ∫_{τ−h}^τ w`
(`GelfandTriple.MemW.inner_continuousRep_sub_eq`), where `ũ` is extended by `ũ(a)` and `w` by `0` to
the left of `a`. Integrating over `τ ∈ (a, t)` the left side telescopes to
`∫_{t−h}^t Φ(ũ) − ∫_{a−h}^a Φ(ũ)`; divided by `h` it tends to `Φ(ũ(t)) − Φ(ũ(a))`
(continuity of `Φ ∘ ũ`), while `Sₕ w → w` in `L²(V')` (the Steklov average is the convolution with
the kernel `h⁻¹ 𝟙_{[0, h]}`, an approximate identity,
`PDEResLib.tendsto_eLpNorm_convolution_sub_of_support_subset`) and `N u ∈ L²(V)`.

## Main results

* `GelfandTriple.MemW.inner_continuousRep_sub_eq`: `⟪ũ(t) − ũ(s), ι v⟫ = ∫ₛᵗ ⟨w, v⟩`.
* `GelfandTriple.MemW.le_add_two_mul_integral_of_subgradient`: the chain rule inequality.
* `TimeDependent.tendsto_average_sub_left`, `TimeDependent.tendsto_average_add_right`: one-sided
  averages of a function continuous on `[a, b]` converge to its values.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Convolution Interval

noncomputable section

namespace PDEResLib

namespace TimeDependent

/-! ### One-sided averages of continuous functions -/

/-- `|∫_y^z f − (z − y) c| ≤ ε (z − y)` if `|f − c| ≤ ε` on `[y, z]`. -/
theorem abs_intervalIntegral_sub_mul_le {f : ℝ → ℝ} {y z c ε : ℝ} (hyz : y ≤ z)
    (hf : IntervalIntegrable f volume y z) (hb : ∀ s ∈ Icc y z, |f s - c| ≤ ε) :
    |(∫ s in y..z, f s) - (z - y) * c| ≤ ε * (z - y) := by
  have e : (∫ s in y..z, f s) - (z - y) * c = ∫ s in y..z, (f s - c) := by
    rw [intervalIntegral.integral_sub hf intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul]
  rw [e, ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := z) (C := ε)
    (f := fun s ↦ f s - c) fun s hs ↦ by
      rw [uIoc_of_le hyz] at hs
      exact (Real.norm_eq_abs _).trans_le (hb s (Ioc_subset_Icc_self hs))
  rwa [abs_of_nonneg (sub_nonneg.2 hyz)] at this

/-- **Left averages converge**: for `f` continuous on `[a, b]` and `a < x ≤ b`,
`h⁻¹ ∫_{x−h}^x f → f(x)` as `h → 0⁺`. -/
theorem tendsto_average_sub_left {f : ℝ → ℝ} {a b x : ℝ} (hf : ContinuousOn f (Icc a b))
    (hx : x ∈ Ioc a b) :
    Tendsto (fun h ↦ h⁻¹ * ∫ s in (x - h)..x, f s) (𝓝[>] 0) (𝓝 (f x)) := by
  have hm := Icc_mem_nhdsLE_of_mem hx
  have hd := (intervalIntegral.integral_hasDerivWithinAt_right (s := Iic x) (t := Iic x)
    IntervalIntegrable.refl
    ((hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x).filter_mono
      (nhdsWithin_le_of_mem hm)) ((hf x (Ioc_subset_Icc_self hx)).mono_of_mem_nhdsWithin hm)).mono
        Iio_subset_Iic_self
  have h := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1 hd
  rw [show 𝓝[<] x = map (x + ·) (𝓝[<] (-0)) by simp, tendsto_map'_iff] at h
  refine (h.comp tendsto_neg_nhdsGT).congr fun t ↦ ?_
  simp [slope, intervalIntegral.integral_symm x, ← sub_eq_add_neg]

/-- **Right averages converge**: for `f` continuous on `[a, b]` and `a ≤ x < b`,
`h⁻¹ ∫_x^{x+h} f → f(x)` as `h → 0⁺`. -/
theorem tendsto_average_add_right {f : ℝ → ℝ} {a b x : ℝ} (hf : ContinuousOn f (Icc a b))
    (hx : x ∈ Ico a b) :
    Tendsto (fun h ↦ h⁻¹ * ∫ s in x..(x + h), f s) (𝓝[>] 0) (𝓝 (f x)) := by
  have hm := Icc_mem_nhdsGT_of_mem hx
  have hd := (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici x) (t := Ioi x)
    IntervalIntegrable.refl
    ((hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x).filter_mono
      (nhdsWithin_le_of_mem hm)) ((hf x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin hm)).mono
        Ioi_subset_Ici_self
  have h := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd
  rw [show 𝓝[>] x = map (x + ·) (𝓝[>] 0) by simp, tendsto_map'_iff] at h
  simpa [slope, Function.comp_def] using h

end TimeDependent

/-! ### The Steklov kernel -/

section Steklov

/-- The kernel `h⁻¹ 𝟙_{[0, h)}` of the backward Steklov average. -/
private def steklovKernel (h : ℝ) : ℝ → ℝ :=
  (Ico 0 h).indicator fun _ ↦ h⁻¹

/-- The Steklov kernel is integrable. -/
private theorem integrable_steklovKernel (h : ℝ) : Integrable (steklovKernel h) :=
  (integrableOn_const (C := h⁻¹) (s := Ico 0 h) (μ := volume)
    measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico

/-- The Steklov kernel has integral `1`. -/
private theorem integral_steklovKernel {h : ℝ} (hh : 0 < h) : ∫ s, steklovKernel h s = 1 := by
  rw [steklovKernel, integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico,
    max_eq_left (by linarith), sub_zero, smul_eq_mul, mul_inv_cancel₀ hh.ne']

/-- The Steklov kernel is supported in `[-h, h]`. -/
private theorem support_steklovKernel_subset (h : ℝ) :
    Function.support (steklovKernel h) ⊆ Metric.closedBall 0 h := by
  refine Set.support_indicator_subset.trans fun s hs ↦ ?_
  rw [Real.closedBall_eq_Icc]
  exact ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩

/-- **Steklov averages converge in `Lᵖ`**: `‖Kₕ ⋆ g − g‖_p → 0` as `h → 0⁺`,
`Kₕ = h⁻¹ 𝟙_{[0, h)}`. -/
private theorem tendsto_eLpNorm_steklov_sub {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {g : ℝ → G} (hg : MemLp g p volume) :
    Tendsto (fun h ↦ eLpNorm (steklovKernel h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) p
      volume) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_eLpNorm_convolution_sub_of_support_subset (r := id)
    (Eventually.of_forall integrable_steklovKernel)
    (Eventually.of_forall fun h ↦ Eventually.of_forall fun s ↦ ?_)
    (eventually_mem_nhdsWithin.mono fun h hh ↦ integral_steklovKernel hh)
    (Eventually.of_forall support_steklovKernel_subset)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hp hp' hg
  simp only [steklovKernel, Pi.zero_apply]
  by_cases hs : s ∈ Ico 0 h
  · rw [indicator_of_mem hs]
    exact inv_nonneg.2 (hs.1.trans hs.2.le)
  · rw [indicator_of_notMem hs]

/-- For `h ≥ 0`, `a ≤ x < b` and `g` extended by `0` from `(a, b)`,
`Kₕ ⋆ g (x) = h⁻¹ ∫_{max(x−h, a)}^x g`. -/
private theorem steklovKernel_convolution_indicator {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (g : ℝ → G) {h a b x : ℝ} (hh : 0 ≤ h) (hx : x ∈ Ico a b) :
    (steklovKernel h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Ioo a b).indicator g) x =
      h⁻¹ • ∫ s in (max (x - h) a)..x, g s := by
  have e (s : ℝ) : steklovKernel h (x - s) • (Ioo a b).indicator g s =
      (Ioc (max (x - h) a) x).indicator (fun s ↦ h⁻¹ • g s) s := by
    have hs : s ∈ Ioc (max (x - h) a) x ↔ x - s ∈ Ico 0 h ∧ s ∈ Ioo a b := by
      simp only [mem_Ioc, mem_Ico, mem_Ioo, max_lt_iff]
      have := hx.2
      constructor <;> intro _ <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> grind
    by_cases h1 : x - s ∈ Ico 0 h <;> by_cases h2 : s ∈ Ioo a b <;>
      simp [steklovKernel, indicator, hs, h1, h2]
  rw [convolution_lsmul_swap, integral_congr_ae (ae_of_all _ e), integral_indicator
    measurableSet_Ioc, integral_smul, intervalIntegral.integral_of_le (by grind)]

end Steklov

namespace GelfandTriple

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {G : GelfandTriple V H}
  {a b : ℝ} {p q : ℝ≥0∞} {u : ℝ → V} {w : ℝ → StrongDual ℝ V}

namespace MemW

/-- **Increments of the continuous representative, tested by `ι v`**: for `G.MemW a b p q u w`,
`p, q` conjugate, `v ∈ V` and `s, t ∈ [a, b]`, `⟪ũ(t) − ũ(s), ι v⟫ = ∫ₛᵗ ⟨w, v⟩`,
`ũ = G.continuousRep a b u`. -/
theorem inner_continuousRep_sub_eq [p.HolderConjugate q] (hab : a < b) (h : G.MemW a b p q u w)
    (v : V) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ⟪G.continuousRep a b u t - G.continuousRep a b u s, G.ι v⟫ = ∫ τ in s..t, w τ v := by
  have hc : G.MemW a b p q (fun _ ↦ v) 0 := by
    refine ⟨memLp_const v, MemLp.zero (ε := StrongDual ℝ V), ?_⟩
    exact (hasWeakLineDeriv_of_contDiffOn contDiffOn_const 1).congr_ae EventuallyEq.rfl
      (Eventually.of_forall fun τ ↦ by simp)
  have e := h.inner_continuousRep_eq hab hc hs ht
  have hrep : ∀ τ ∈ Icc a b, G.continuousRep a b (fun _ ↦ v) τ = G.ι v := fun τ hτ ↦
    G.eqOn_continuousRep hab.ne continuousOn_const (Eventually.of_forall fun _ ↦ rfl) hτ
  rw [hrep t ht, hrep s hs] at e
  simp only [Pi.zero_apply, zero_apply, add_zero] at e
  rw [inner_sub_left, e]
  ring

/-- **Chain rule inequality for a convex functional** on a Gelfand triple `V ⊂ H ⊂ V'`. Let
`u ∈ L²(a, b; V)` with `u' = w ∈ L²(a, b; V')`, `ũ = G.continuousRep a b u`, `Φ : H → ℝ`
continuous, and `N : V → V` continuous with `‖N v‖ ≤ C ‖v‖`, giving subgradients
`Φ(ι v) + 2 ⟪ι (N v), y − ι v⟫ ≤ Φ(y)` (`v ∈ V`, `y ∈ H`). Then for `t ∈ [a, b]`

  `Φ(ũ(t)) ≤ Φ(ũ(a)) + 2 ∫ₐᵗ ⟨w, N u⟩`.

(Example: `H = L²(ν)`, `Φ(y) = ‖min(y, 0)‖²`, `N v = min(v, 0)`.) -/
theorem le_add_two_mul_integral_of_subgradient (hab : a < b) (h : G.MemW a b 2 2 u w)
    {Φ : H → ℝ} (hΦ : Continuous Φ) {N : V → V} (hN : Continuous N) {C : ℝ}
    (hNC : ∀ v, ‖N v‖ ≤ C * ‖v‖) (hsub : ∀ v y, Φ (G.ι v) + 2 * ⟪G.ι (N v), y - G.ι v⟫ ≤ Φ y)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Φ (G.continuousRep a b u t) ≤ Φ (G.continuousRep a b u a) + 2 * ∫ τ in a..t, w τ (N (u τ)) := by
  set ũ := G.continuousRep a b u
  have hz : MemLp (fun τ ↦ N (u τ)) 2 (volume.restrict (Ioo a b)) :=
    h.memLp.of_le_mul (hN.comp_aestronglyMeasurable h.memLp.aestronglyMeasurable)
      (ae_of_all _ fun τ ↦ hNC (u τ))
  have hIt : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  have hzt := hz.mono_measure (Measure.restrict_mono_set volume hIt)
  -- `Φ ∘ ũ`, extended by constants
  set f : ℝ → ℝ := IccExtend hab.le ((Icc a b).domRestrict fun τ ↦ Φ (ũ τ))
  have hf : Continuous f := (continuousOn_iff_continuous_domRestrict.1
    (hΦ.comp_continuousOn (h.continuousOn_continuousRep hab))).Icc_extend'
  have hfe : ∀ τ ≤ b, f τ = Φ (ũ (max τ a)) := fun τ hτ ↦ by
    simp [f, IccExtend, projIcc, hτ, max_comm]
  have hfi (x y : ℝ) : IntervalIntegrable f volume x y := hf.intervalIntegrable x y
  -- the Steklov averages of `w`
  have hg : MemLp ((Ioo a b).indicator w) 2 volume :=
    (memLp_indicator_iff_restrict (ε := StrongDual ℝ V) measurableSet_Ioo.nullMeasurableSet).2
      h.memLp_deriv
  set S : ℝ → ℝ → StrongDual ℝ V := fun ε ↦
    steklovKernel ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Ioo a b).indicator w
  have hS (ε : ℝ) : MemLp (S ε) 2 (volume.restrict (Ioo a t)) :=
    (memLp_convolution_lsmul (integrable_steklovKernel ε) hg one_le_two).restrict _
  have hstep : ∀ ε > 0, ε⁻¹ * (∫ τ in (t - ε)..t, f τ) - ε⁻¹ * (∫ τ in (a - ε)..a, f τ) ≤
      2 * ∫ τ in Ioo a t, S ε τ (N (u τ)) := fun ε hε ↦ by
    have hfε : Continuous fun τ ↦ f (τ - ε) := by fun_prop
    have hmono : ∫ τ in Ioo a t, (f τ - f (τ - ε)) ≤
        ∫ τ in Ioo a t, 2 * ε * S ε τ (N (u τ)) := by
      refine integral_mono_ae ?_ ((integrable_bilin_of_memLp
        (ContinuousLinearMap.id ℝ (StrongDual ℝ V)) (hS ε) hzt).1.const_mul _) ?_
      · exact ((hf.sub hfε).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae_restrict_of_subset hIt
        (h.continuousRep_ae_eq hab)] with τ hτ h1
      have hτb := (hIt hτ).2
      have hm : max (τ - ε) a ∈ Icc a b := ⟨le_max_right _ _, by grind⟩
      have hs := hsub (u τ) (ũ (max (τ - ε) a))
      have hA := h.inner_continuousRep_sub_eq hab (N (u τ)) hm (Ioo_subset_Icc_self (hIt hτ))
      have hw := TimeDependent.intervalIntegrable_of_memLp hab.le one_le_two h.memLp_deriv
      rw [← h1, ← neg_sub, inner_neg_right, real_inner_comm, hA,
        ← ContinuousLinearMap.intervalIntegral_apply (hw.mono_set
          (uIcc_subset_uIcc (Icc_subset_uIcc hm) (Icc_subset_uIcc (Ioo_subset_Icc_self (hIt hτ)))))]
        at hs
      have hS' : S ε τ = ε⁻¹ • _ := steklovKernel_convolution_indicator w hε.le ⟨hτ.1.le, hτb⟩
      simp only [hS', smul_apply, smul_eq_mul, hfe τ hτb.le, hfe (τ - ε) (by linarith),
        max_eq_left hτ.1.le]
      field_simp
      linarith
    rw [← TimeDependent.intervalIntegral_eq_setIntegral_Ioo ht.1,
      intervalIntegral.integral_sub (hfi _ _) (hfε.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_right f ε, integral_const_mul,
      intervalIntegral.integral_interval_sub_interval_comm' (hfi _ _) (hfi _ _) (hfi _ _)] at hmono
    rw [← mul_sub, inv_mul_le_iff₀ hε]
    linarith
  -- the limit `ε → 0⁺`
  obtain ⟨ε, hε⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  have hlim := tendsto_integral_bilin_of_tendsto_eLpNorm (p := 2) (q := 2)
    (ContinuousLinearMap.id ℝ (StrongDual ℝ V)) (fun n ↦ hS (ε n)) (hg.restrict (Ioo a t))
    (fun _ ↦ hzt) hzt (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_eLpNorm_steklov_sub one_le_two ENNReal.ofNat_ne_top hg).comp hε)
      (fun _ ↦ zero_le) fun _ ↦ eLpNorm_mono_measure _ Measure.restrict_le_self) (by simp)
  have hav (x : ℝ) := (TimeDependent.tendsto_average_sub_left (a := x - 1) (b := x)
    hf.continuousOn ⟨by linarith, le_rfl⟩).comp hε
  have hfin := le_of_tendsto_of_tendsto ((hav t).sub (hav a)) (hlim.const_mul 2)
    ((hε.eventually self_mem_nhdsWithin).mono fun n hn ↦ hstep _ hn)
  rw [hfe t ht.2, hfe a hab.le, max_eq_left ht.1, max_self, setIntegral_congr_fun
    (g := fun τ ↦ w τ (N (u τ))) measurableSet_Ioo fun τ hτ ↦ by simp [hIt hτ],
    ← TimeDependent.intervalIntegral_eq_setIntegral_Ioo ht.1] at hfin
  linarith

end MemW

end GelfandTriple

end PDEResLib
