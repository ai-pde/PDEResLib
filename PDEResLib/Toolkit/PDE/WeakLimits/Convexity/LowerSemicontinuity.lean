import Mathlib.Analysis.Convex.Approximation
import Mathlib.MeasureTheory.Function.Holder
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.DunfordPettis
import PDEResLib.Toolkit.PDE.WeakLimits.Convexity.IntegralLimits

/-!
# Convex integrals are weakly lower semicontinuous

Let `φ` be a convex lower semicontinuous function on a separable normed space `F`, and let
`fₙ, f₀` be functions on a `σ`-finite measure space such that the integrals of `fₙ` over every set
of finite measure converge weakly to the integral of `f₀`. Then
`∫ φ⁺(f₀) ≤ liminf ∫ φ⁺(fₙ)`, where `φ⁺ = max(φ, 0)`.

The hypothesis holds for sequences which converge weakly in some `Lᵖ`, `1 ≤ p < ∞`, or weakly-* in
`L^∞`.

## Main definitions

* `PDEResLib.TendstoSetIntegral f f₀ μ`: convergence of the integrals over sets of finite measure.

## Main results

* `PDEResLib.TendstoWeakL1.tendstoSetIntegral`, `PDEResLib.tendstoSetIntegral_of_weakTendsto_Lp`.
* `PDEResLib.TendstoSetIntegral.lintegral_convex_le_liminf`: **weak lower semicontinuity**.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Convergence of the integrals over all sets of finite measure, tested with functionals. -/
structure TendstoSetIntegral (f : ℕ → α → F) (f₀ : α → F) (μ : Measure α) : Prop where
  /-- The members are integrable on sets of finite measure. -/
  integrableOn : ∀ n s, MeasurableSet s → μ s < ⊤ → IntegrableOn (f n) s μ
  /-- The limit is integrable on sets of finite measure. -/
  integrableOn_limit : ∀ s, MeasurableSet s → μ s < ⊤ → IntegrableOn f₀ s μ
  /-- The integrals converge. -/
  tendsto : ∀ s, MeasurableSet s → μ s < ⊤ → ∀ ℓ : F →L[ℝ] ℝ,
    Tendsto (fun n ↦ ∫ x in s, ℓ (f n x) ∂μ) atTop (𝓝 (∫ x in s, ℓ (f₀ x) ∂μ))

/-- Convergence of the integrals over sets is inherited by measurable subsets. -/
theorem TendstoSetIntegral.restrict {f : ℕ → α → F} {f₀ : α → F} (h : TendstoSetIntegral f f₀ μ)
    {t : Set α} (ht : MeasurableSet t) : TendstoSetIntegral f f₀ (μ.restrict t) := by
  have e {s : Set α} (hs : MeasurableSet s) :
      (μ.restrict t).restrict s = μ.restrict (s ∩ t) := Measure.restrict_restrict hs
  have hfin {s : Set α} (hs : MeasurableSet s) (hμs : μ.restrict t s < ⊤) : μ (s ∩ t) < ⊤ := by
    rwa [Measure.restrict_apply hs] at hμs
  refine ⟨fun n s hs hμs ↦ ?_, fun s hs hμs ↦ ?_, fun s hs hμs ℓ ↦ ?_⟩
  · rw [IntegrableOn, e hs]
    exact h.integrableOn n _ (hs.inter ht) (hfin hs hμs)
  · rw [IntegrableOn, e hs]
    exact h.integrableOn_limit _ (hs.inter ht) (hfin hs hμs)
  · rw [e hs]
    exact h.tendsto _ (hs.inter ht) (hfin hs hμs) ℓ

/-- Weak convergence in `L¹` implies convergence of the integrals over sets. -/
theorem TendstoWeakL1.tendstoSetIntegral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : ℕ → α → H} {f₀ : α → H} (h : TendstoWeakL1 f f₀ μ)
    (hf : ∀ n, Integrable (f n) μ) (hf₀ : Integrable f₀ μ) : TendstoSetIntegral f f₀ μ where
  integrableOn n s _ _ := (hf n).integrableOn
  integrableOn_limit s _ _ := hf₀.integrableOn
  tendsto s hs _ ℓ := by
    set ξ := (InnerProductSpace.toDual ℝ H).symm ℓ
    have hξ (z : H) : ℓ z = ⟪z, ξ⟫ := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have e (w : α → H) : ∫ x in s, ℓ (w x) ∂μ = ∫ x, ⟪w x, s.indicator (fun _ ↦ ξ) x⟫ ∂μ := by
      rw [← integral_indicator hs]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ s <;> simp [hx, hξ]
    simp only [e]
    exact h.tendsto_integral (stronglyMeasurable_const.indicator hs) (C := ‖ξ‖)
      fun x ↦ norm_indicator_le_norm_self (fun _ ↦ ξ) x

/-- Weak convergence in `Lᵖ`, `p ≥ 1`, implies convergence of the integrals over sets. -/
theorem tendstoSetIntegral_of_weakTendsto_Lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → Lp F p μ} {f₀ : Lp F p μ} (h : WeakConv.WeakTendsto f f₀) :
    TendstoSetIntegral (fun n ↦ f n) f₀ μ where
  integrableOn n s _ hμs := by
    have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ((Lp.memLp (f n)).restrict s).integrable Fact.out
  integrableOn_limit s _ hμs := by
    have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ((Lp.memLp f₀).restrict s).integrable Fact.out
  tendsto s hs hμs ℓ := by
    have hq : ENNReal.HolderConjugate p (ENNReal.conjExponent p) := .conjExponent Fact.out
    have hq1 : Fact (1 ≤ ENNReal.conjExponent p) := ⟨hq.symm.one_le⟩
    set B := (ContinuousLinearMap.id ℝ (F →L[ℝ] ℝ)).flip
    set g := indicatorConstLp (ENNReal.conjExponent p) hs hμs.ne ℓ
    have e (w : Lp F p μ) : B.lpPairing μ p (ENNReal.conjExponent p) w g =
        ∫ x in s, ℓ (w x) ∂μ := by
      rw [B.lpPairing_eq_integral, ← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.conjExponent p) (hs := hs)
        (hμs := hμs.ne) (c := ℓ)] with x hx
      rw [show g x = _ from hx]
      by_cases hxs : x ∈ s <;> simp [hxs, B]
    have := h ((B.lpPairing μ p (ENNReal.conjExponent p)).flip g)
    simpa only [ContinuousLinearMap.flip_apply, e] using this

variable {f : ℕ → α → F} {f₀ : α → F}

/-- The limit can be changed on a set of measure zero. -/
theorem TendstoSetIntegral.congr_limit (h : TendstoSetIntegral f f₀ μ) {g₀ : α → F}
    (e : f₀ =ᵐ[μ] g₀) : TendstoSetIntegral f g₀ μ where
  integrableOn := h.integrableOn
  integrableOn_limit s hs hμs := (h.integrableOn_limit s hs hμs).congr (ae_restrict_of_ae e)
  tendsto s hs hμs ℓ := by
    rw [← integral_congr_ae ((ae_restrict_of_ae e).mono fun x hx ↦ congrArg ℓ hx)]
    exact h.tendsto s hs hμs ℓ

/-- The bound with one affine minorant: `∫ (ℓ(f₀) + c)⁺ ≤ liminf ∫ (ℓ(fₙ) + c)⁺`. -/
private theorem lintegral_affine_le_liminf [IsFiniteMeasure μ] (h : TendstoSetIntegral f f₀ μ)
    (hf₀ : StronglyMeasurable f₀) (ℓ : F →L[ℝ] ℝ) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal (ℓ (f₀ x) + c) ∂μ ≤
      liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (ℓ (f n x) + c) ∂μ) atTop := by
  set t := {x | 0 ≤ ℓ (f₀ x) + c}
  have ht : MeasurableSet t := measurableSet_le measurable_const
    ((ℓ.continuous.comp_stronglyMeasurable hf₀).measurable.add_const c)
  have hi {w : α → F} (hw : IntegrableOn w t μ) :
      Integrable (fun x ↦ ℓ (w x) + c) (μ.restrict t) :=
    (ℓ.integrable_comp hw).add (integrable_const c)
  have hf (n : ℕ) := h.integrableOn n t ht (measure_lt_top _ _)
  have hl := h.integrableOn_limit t ht (measure_lt_top _ _)
  have h1 : Tendsto (fun n ↦ ENNReal.ofReal (∫ x in t, (ℓ (f n x) + c) ∂μ)) atTop
      (𝓝 (ENNReal.ofReal (∫ x in t, (ℓ (f₀ x) + c) ∂μ))) := by
    simp only [integral_add (ℓ.integrable_comp (hf _)) (integrable_const c),
      integral_add (ℓ.integrable_comp hl) (integrable_const c)]
    exact ENNReal.tendsto_ofReal ((h.tendsto t ht (measure_lt_top _ _) ℓ).add_const _)
  rw [← setLIntegral_eq_of_support_subset (s := t) fun x hx ↦
      (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hx)).le, ← ofReal_integral_eq_lintegral_ofReal
    (hi hl) ((ae_restrict_iff' ht).2 (.of_forall fun x hx ↦ hx)), ← h1.liminf_eq]
  refine liminf_le_liminf (.of_forall fun n ↦ ?_)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi (hf n))]
  exact ((ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le).trans (setLIntegral_le_lintegral _ _)

/-- **Convex integrals are weakly lower semicontinuous**: if `φ` is convex and lower
semicontinuous and the integrals of `fₙ` over sets of finite measure converge weakly to those of
`f₀`, then `∫ φ⁺(f₀) ≤ liminf ∫ φ⁺(fₙ)`. For `φ ≥ 0` this is the statement for `φ` itself. -/
theorem TendstoSetIntegral.lintegral_convex_le_liminf [SigmaFinite μ] [SecondCountableTopology F]
    (h : TendstoSetIntegral f f₀ μ) (hf₀ : AEStronglyMeasurable f₀ μ) {φ : F → ℝ}
    (hφ : ConvexOn ℝ univ φ) (hc : LowerSemicontinuous φ) :
    ∫⁻ x, ENNReal.ofReal (φ (f₀ x)) ∂μ ≤
      liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (φ (f n x)) ∂μ) atTop := by
  obtain ⟨g₀, hg₀, e⟩ := hf₀
  replace h := h.congr_limit e
  rw [lintegral_congr_ae (e.mono fun x hx ↦ congrArg (fun z ↦ ENNReal.ofReal (φ z)) hx)]
  -- `φ` is the supremum of countably many affine functions
  obtain ⟨ℓ, c, hle, hsup⟩ := hφ.real_univ_sSup_of_nat_affine_eq hc
  have hsup' (z : F) : ENNReal.ofReal (φ z) = ⨆ i, ENNReal.ofReal (ℓ i z + c i) := by
    rw [← hsup, iSup_apply]
    exact ENNReal.ofReal_mono.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
      ⟨φ z, forall_mem_range.2 fun i ↦ hle i z⟩
  simp only [hsup' (g₀ _)]
  refine lintegral_iSup_le_liminf_of_forall_setLIntegral_le (fun i ↦
    (((ℓ i).continuous.comp_stronglyMeasurable hg₀).measurable.add_const _).ennreal_ofReal)
    fun i s hs hμs ↦ ?_
  have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact (lintegral_affine_le_liminf (h.restrict hs) hg₀ (ℓ i) (c i)).trans (liminf_le_liminf
    (.of_forall fun n ↦ lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hle i _)))

end PDEResLib
