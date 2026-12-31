import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Calculus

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
(`GelfandTriple.MemW.inner_continuousRep_sub_eq`). Integrating over `τ ∈ (a + h, t)` the left side
telescopes to `∫_{t−h}^t Φ(ũ) − ∫_a^{a+h} Φ(ũ)`; divided by `h` it tends to `Φ(ũ(t)) − Φ(ũ(a))`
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

/-- `h⁻¹ I − c = h⁻¹ (I − h c)` for `h ≠ 0`, bounded by `ε / 2 < ε` from
`|I − h c| ≤ (ε / 2) h`. -/
private theorem abs_inv_mul_sub_lt {I c h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hI : |I - h * c| ≤ ε / 2 * h) : |h⁻¹ * I - c| < ε := by
  have e : h⁻¹ * I - c = h⁻¹ * (I - h * c) := by field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hh)]
  calc h⁻¹ * |I - h * c| ≤ h⁻¹ * (ε / 2 * h) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **Left averages converge**: for `f` continuous on `[a, b]` and `a < x ≤ b`,
`h⁻¹ ∫_{x−h}^x f → f(x)` as `h → 0⁺`. -/
theorem tendsto_average_sub_left {f : ℝ → ℝ} {a b x : ℝ} (hf : ContinuousOn f (Icc a b))
    (hx : x ∈ Ioc a b) :
    Tendsto (fun h ↦ h⁻¹ * ∫ s in (x - h)..x, f s) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousWithinAt_iff.1 (hf x (Ioc_subset_Icc_self hx)) (ε / 2)
    (half_pos hε)
  refine ⟨min δ (x - a), lt_min hδ (sub_pos.2 hx.1), fun {h} hh hhd ↦ ?_⟩
  have hh0 : 0 < h := hh
  rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hhd
  have h1 := min_le_left δ (x - a)
  have h2 := min_le_right δ (x - a)
  have hsub : Icc (x - h) x ⊆ Icc a b := Icc_subset_Icc (by linarith) hx.2
  have hI : IntervalIntegrable f volume (x - h) x :=
    (hf.mono (by rwa [uIcc_of_le (by linarith)])).intervalIntegrable
  have key := abs_intervalIntegral_sub_mul_le (c := f x) (ε := ε / 2) (by linarith) hI
    fun s hs ↦ by
      have := hfδ (hsub hs) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
      rw [Real.dist_eq] at this
      exact this.le
  rw [Real.dist_eq]
  exact abs_inv_mul_sub_lt hh0 hε (by simpa using key)

/-- **Right averages converge**: for `f` continuous on `[a, b]` and `a ≤ x < b`,
`h⁻¹ ∫_x^{x+h} f → f(x)` as `h → 0⁺`. -/
theorem tendsto_average_add_right {f : ℝ → ℝ} {a b x : ℝ} (hf : ContinuousOn f (Icc a b))
    (hx : x ∈ Ico a b) :
    Tendsto (fun h ↦ h⁻¹ * ∫ s in x..(x + h), f s) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousWithinAt_iff.1 (hf x (Ico_subset_Icc_self hx)) (ε / 2)
    (half_pos hε)
  refine ⟨min δ (b - x), lt_min hδ (sub_pos.2 hx.2), fun {h} hh hhd ↦ ?_⟩
  have hh0 : 0 < h := hh
  rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hhd
  have h1 := min_le_left δ (b - x)
  have h2 := min_le_right δ (b - x)
  have hsub : Icc x (x + h) ⊆ Icc a b := Icc_subset_Icc hx.1 (by linarith)
  have hI : IntervalIntegrable f volume x (x + h) :=
    (hf.mono (by rwa [uIcc_of_le (by linarith)])).intervalIntegrable
  have key := abs_intervalIntegral_sub_mul_le (c := f x) (ε := ε / 2) (by linarith) hI
    fun s hs ↦ by
      have := hfδ (hsub hs) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
      rw [Real.dist_eq] at this
      exact this.le
  rw [Real.dist_eq]
  exact abs_inv_mul_sub_lt hh0 hε (by simpa using key)

end TimeDependent

/-! ### The Steklov kernel -/

section Steklov

/-- The kernel `h⁻¹ 𝟙_{[0, h]}` of the backward Steklov average. -/
private def steklovKernel (h : ℝ) : ℝ → ℝ :=
  (Icc 0 h).indicator fun _ ↦ h⁻¹

/-- The Steklov kernel is integrable. -/
private theorem integrable_steklovKernel (h : ℝ) : Integrable (steklovKernel h) :=
  (integrableOn_const (C := h⁻¹) (s := Icc 0 h) (μ := volume)
    measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

/-- The Steklov kernel has integral `1`. -/
private theorem integral_steklovKernel {h : ℝ} (hh : 0 < h) : ∫ s, steklovKernel h s = 1 := by
  rw [steklovKernel, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    max_eq_left (by linarith), sub_zero, smul_eq_mul, mul_inv_cancel₀ hh.ne']

/-- The Steklov kernel is supported in `[-h, h]`. -/
private theorem support_steklovKernel_subset (h : ℝ) :
    Function.support (steklovKernel h) ⊆ Metric.closedBall 0 h := by
  refine Set.support_indicator_subset.trans fun s hs ↦ ?_
  rw [Real.closedBall_eq_Icc]
  exact ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩

/-- **Steklov averages converge in `Lᵖ`**: `‖Kₕ ⋆ g − g‖_p → 0` as `h → 0⁺`,
`Kₕ = h⁻¹ 𝟙_{[0, h]}`. -/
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
  by_cases hs : s ∈ Icc 0 h
  · rw [indicator_of_mem hs]
    exact inv_nonneg.2 (hs.1.trans hs.2)
  · rw [indicator_of_notMem hs]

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
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · subst hta; simp
  set μ : Measure ℝ := volume.restrict (Ioo a b) with hμ
  set ũ := G.continuousRep a b u
  set f : ℝ → ℝ := fun τ ↦ Φ (ũ τ) with hfdef
  have hc := h.continuousOn_continuousRep hab
  have hae := h.continuousRep_ae_eq hab
  have hf : ContinuousOn f (Icc a b) := hΦ.comp_continuousOn hc
  have hfi : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable f volume x y := fun x hx y hy ↦
    (hf.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  set z : ℝ → V := fun τ ↦ N (u τ) with hzdef
  have hz : MemLp z 2 μ :=
    MemLp.of_le_mul h.memLp (hN.comp_aestronglyMeasurable h.memLp.aestronglyMeasurable)
    (Eventually.of_forall fun τ ↦ hNC (u τ))
  -- pairings with `z` are integrable on `(a, b)`
  have hpair : ∀ {F : ℝ → StrongDual ℝ V}, MemLp F 2 μ →
      IntegrableOn (fun τ ↦ F τ (z τ)) (Ioo a b) :=
    fun {F} hF ↦ (hF.norm.integrable_mul hz.norm).mono'
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂
      hF.aestronglyMeasurable hz.aestronglyMeasurable)
      (Eventually.of_forall fun τ ↦ (F _).le_opNorm _)
  have hii : ∀ {φ : ℝ → ℝ}, IntegrableOn φ (Ioo a b) → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      IntervalIntegrable φ volume x y := fun hφ x hx y hy ↦ by
    refine (IntegrableOn.mono_set ?_ (uIcc_subset_Icc hx hy)).intervalIntegrable
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact hφ
  -- the Steklov averages of `w`
  set g : ℝ → StrongDual ℝ V := (Ioo a b).indicator w with hgdef
  have hg : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict (ε := StrongDual ℝ V) measurableSet_Ioo.nullMeasurableSet).2
      h.memLp_deriv
  set S : ℝ → ℝ → StrongDual ℝ V := fun ε ↦
    steklovKernel ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g with hSdef
  have hS : ∀ ε, MemLp (S ε) 2 volume := fun ε ↦
    memLp_convolution_lsmul (integrable_steklovKernel ε) hg one_le_two
  have hSv : ∀ ε, 0 < ε → ∀ᵐ τ, τ ∈ Ioo (a + ε) b → ∀ v,
      S ε τ v = ε⁻¹ * ∫ σ in (τ - ε)..τ, w σ v := by
    intro ε hε
    filter_upwards [ae_convolutionExistsAt_lsmul (integrable_steklovKernel ε) hg one_le_two]
      with τ hτ hτI v
    have hint : Integrable (fun s ↦ steklovKernel ε s • g (τ - s)) := hτ
    rw [hSdef]
    simp only
    rw [convolution_lsmul, ContinuousLinearMap.integral_apply hint]
    have e1 : (fun s ↦ (steklovKernel ε s • g (τ - s)) v) =
        (Icc 0 ε).indicator (fun s ↦ ε⁻¹ * g (τ - s) v) := by
      funext s
      by_cases hs : s ∈ Icc 0 ε
      · simp [steklovKernel, indicator_of_mem hs]
      · simp [steklovKernel, indicator_of_notMem hs]
    rw [e1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hε.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun σ ↦ g σ v), sub_zero]
    congr 1
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le (by linarith)] at hσ
    have hσI : σ ∈ Ioo a b := ⟨by linarith [hσ.1, hτI.1], by linarith [hσ.2, hτI.2]⟩
    simp only [hgdef, indicator_of_mem hσI]
  /- Step 1: for `0 < ε < t - a`,
  `ε⁻¹ ∫_{t−ε}^t f − ε⁻¹ ∫_a^{a+ε} f ≤ 2 ∫_{a+ε}^t ⟨Sε, z⟩`. -/
  have hstep : ∀ ε ∈ Ioo 0 (t - a), ε⁻¹ * (∫ τ in (t - ε)..t, f τ) -
      ε⁻¹ * (∫ τ in a..(a + ε), f τ) ≤ 2 * ∫ τ in (a + ε)..t, S ε τ (z τ) := by
    intro ε hε
    have hε0 := hε.1
    have hεt : a + ε < t := by linarith [hε.2]
    have hm : Icc (a + ε) t ⊆ Icc a b := Icc_subset_Icc (by linarith) ht.2
    have hSz : IntegrableOn (fun τ ↦ S ε τ (z τ)) (Ioo a b) := hpair ((hS ε).restrict _)
    have hshift : IntervalIntegrable (fun τ ↦ f (τ - ε)) volume (a + ε) t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hεt.le]
      refine hf.comp (continuousOn_id.sub continuousOn_const) fun τ hτ ↦ ?_
      exact ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
    have hmono : ∫ τ in (a + ε)..t, (f τ - f (τ - ε)) ≤
        ∫ τ in (a + ε)..t, 2 * ε * S ε τ (z τ) := by
      refine intervalIntegral.integral_mono_ae_restrict hεt.le
        ((hfi _ (hm ⟨le_rfl, hεt.le⟩) _ (hm ⟨hεt.le, le_rfl⟩)).sub hshift)
        ((hii hSz _ (hm ⟨le_rfl, hεt.le⟩) _ (hm ⟨hεt.le, le_rfl⟩)).const_mul _) ?_
      rw [← restrict_Ioo_eq_restrict_Icc]
      have hae' := ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo (by linarith : a ≤ a + ε) ht.2) hae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae', ae_restrict_of_ae (hSv ε hε0)]
        with τ hτ h1 h2
      have hτI : τ ∈ Ioo (a + ε) b := ⟨hτ.1, hτ.2.trans_le ht.2⟩
      have hs := hsub (u τ) (ũ (τ - ε))
      have hA := h.inner_continuousRep_sub_eq hab (z τ) (s := τ - ε) (t := τ)
        ⟨by linarith [hτ.1], by linarith [hτI.2]⟩ ⟨by linarith [hτ.1], hτI.2.le⟩
      have hS' := h2 hτI (z τ)
      have hεS : ε * S ε τ (z τ) = ∫ σ in (τ - ε)..τ, w σ (z τ) := by
        rw [hS']; field_simp
      rw [← h1] at hs
      have hinner : ⟪G.ι (N (u τ)), ũ (τ - ε) - ũ τ⟫ = -⟪ũ τ - ũ (τ - ε), G.ι (z τ)⟫ := by
        rw [real_inner_comm, ← inner_neg_left, neg_sub]
      rw [hinner, hA, ← hεS] at hs
      simp only [hfdef]
      linarith
    have e1 : ∫ τ in (a + ε)..t, f (τ - ε) = ∫ τ in a..(t - ε), f τ := by
      rw [intervalIntegral.integral_comp_sub_right f ε, add_sub_cancel_right]
    have hta' : t - ε ∈ Icc a b := ⟨by linarith [hε.2], by linarith [ht.2]⟩
    have haε : a + ε ∈ Icc a b := hm ⟨le_rfl, hεt.le⟩
    have hA1 := intervalIntegral.integral_add_adjacent_intervals (hfi a ⟨le_rfl, hab.le⟩ _ haε)
      (hfi _ haε t ht)
    have hA2 := intervalIntegral.integral_add_adjacent_intervals (hfi a ⟨le_rfl, hab.le⟩ _ hta')
      (hfi _ hta' t ht)
    rw [intervalIntegral.integral_sub (hfi _ haε t ht) hshift, e1,
      intervalIntegral.integral_const_mul] at hmono
    have key : (∫ τ in (t - ε)..t, f τ) - (∫ τ in a..(a + ε), f τ) ≤
        ε * (2 * ∫ τ in (a + ε)..t, S ε τ (z τ)) := by nlinarith
    rw [← mul_sub]
    calc ε⁻¹ * ((∫ τ in (t - ε)..t, f τ) - ∫ τ in a..(a + ε), f τ)
        ≤ ε⁻¹ * (ε * (2 * ∫ τ in (a + ε)..t, S ε τ (z τ))) :=
          mul_le_mul_of_nonneg_left key (inv_nonneg.2 hε0.le)
      _ = _ := by field_simp
  /- Step 2: `∫_{a+ε}^t ⟨Sε, z⟩ → ∫_a^t ⟨w, z⟩` as `ε → 0⁺`. -/
  have hwz : IntegrableOn (fun τ ↦ w τ (z τ)) (Ioo a b) := hpair h.memLp_deriv
  set Z : ℝ := (eLpNorm z 2 μ).toReal
  have hlim : Tendsto (fun ε ↦ ∫ τ in (a + ε)..t, S ε τ (z τ)) (𝓝[>] 0)
      (𝓝 (∫ τ in a..t, w τ (z τ))) := by
    set Ψ : ℝ → ℝ := fun y ↦ ∫ τ in a..y, w τ (z τ)
    have hΨ : Tendsto (fun ε ↦ Ψ (a + ε)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousOn Ψ (Icc a b) := by
        have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
          (f := fun τ ↦ w τ (z τ))
          (by rw [uIcc_of_le hab.le, IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hwz)
        rwa [uIcc_of_le hab.le] at this
      have h1 : Tendsto (fun ε ↦ a + ε) (𝓝[>] 0) (𝓝[Icc a b] a) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · simpa using (tendsto_const_nhds (x := a)).add
            (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ))))
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab)] with ε hε
          exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
      have := (hcont a ⟨le_rfl, hab.le⟩).tendsto.comp h1
      simpa [Ψ, Function.comp_def] using this
    have hD : Tendsto (fun ε ↦ (eLpNorm (S ε - g) 2 volume).toReal * Z) (𝓝[>] 0) (𝓝 0) := by
      have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_eLpNorm_steklov_sub one_le_two ENNReal.ofNat_ne_top hg)).mul_const Z
      simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hD.add hΨ.abs)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hta)] with ε hε
    have hεt : a + ε < t := by linarith [hε.2]
    have haε : a + ε ∈ Icc a b := ⟨by linarith [hε.1], by linarith [ht.2]⟩
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hSz : IntegrableOn (fun τ ↦ S ε τ (z τ)) (Ioo a b) := hpair ((hS ε).restrict _)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hii hwz a ha _ haε)
      (hii hwz _ haε t ht)
    have hdiff : (∫ τ in (a + ε)..t, S ε τ (z τ)) - ∫ τ in a..t, w τ (z τ) =
        (∫ τ in (a + ε)..t, (S ε τ (z τ) - w τ (z τ))) - Ψ (a + ε) := by
      rw [intervalIntegral.integral_sub (hii hSz _ haε t ht) (hii hwz _ haε t ht), ← hsplit]
      ring
    have hSg : MemLp (S ε - g) 2 μ := ((hS ε).sub hg).restrict _
    have hb1 : |∫ τ in (a + ε)..t, (S ε τ (z τ) - w τ (z τ))| ≤
        ∫ τ in Ioo a b, ‖(S ε - g) τ‖ * ‖z τ‖ := by
      refine TimeDependent.abs_intervalIntegral_le_setIntegral
        (hSg.norm.integrable_mul hz.norm) ?_ haε ht
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [← Real.norm_eq_abs]
      have e : S ε τ (z τ) - w τ (z τ) = (S ε - g) τ (z τ) := by
        simp [hgdef, indicator_of_mem hτ]
      rw [e]
      exact ContinuousLinearMap.le_opNorm _ _
    have hb2 : ∫ τ in Ioo a b, ‖(S ε - g) τ‖ * ‖z τ‖ ≤
        (eLpNorm (S ε - g) 2 volume).toReal * Z := by
      refine (TimeDependent.integral_norm_mul_norm_le hSg hz).trans ?_
      gcongr
      · exact ((hS ε).sub hg).eLpNorm_ne_top
      · exact Measure.restrict_le_self
    rw [Real.norm_eq_abs, hdiff]
    calc |(∫ τ in (a + ε)..t, (S ε τ (z τ) - w τ (z τ))) - Ψ (a + ε)|
        ≤ |∫ τ in (a + ε)..t, (S ε τ (z τ) - w τ (z τ))| + |Ψ (a + ε)| := abs_sub _ _
      _ ≤ (eLpNorm (S ε - g) 2 volume).toReal * Z + |Ψ (a + ε)| := by linarith
  /- Step 3: the limit `ε → 0⁺`. -/
  have hL := (TimeDependent.tendsto_average_sub_left hf ⟨hta, ht.2⟩).sub
    (TimeDependent.tendsto_average_add_right hf ⟨le_rfl, hab⟩)
  have hfin := le_of_tendsto_of_tendsto hL (hlim.const_mul 2)
    (by filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hta)] with ε hε using hstep ε hε)
  simp only [hfdef] at hfin
  linarith

end MemW

end GelfandTriple

end PDEResLib
