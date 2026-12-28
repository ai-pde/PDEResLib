import PDEResLib.Toolkit.PDE.WeakLimits.Convexity.LowerSemicontinuity
import PDEResLib.Toolkit.PDE.WeakLimits.Oscillation.TwoValues

/-!
# Weak lower semicontinuity implies convexity

If `f ↦ ∫_Ω φ(f)` is lower semicontinuous along bounded weakly convergent sequences, then `φ` is
convex. The proof uses functions which oscillate between two values.

## Main results

* `PDEResLib.convexOn_of_integral_le_liminf`.
* `PDEResLib.eq_of_tendsto_integral`: a function `φ` for which `∫_Ω φ(f)` is weakly continuous is
  affine.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (μ) in
/-- For `0 < θ < 1` there are functions `fₙ` with values in `{a, b}` which converge weakly to
`θ a + (1 - θ) b` and such that `∫_Ω φ(fₙ) → |Ω| (θ φ(a) + (1 - θ) φ(b))` for every `φ`. -/
theorem exists_seq_oscillating [Nontrivial E] [CompleteSpace F] {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hμΩ : μ Ω ≠ ⊤) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (a b : F) :
    ∃ f : ℕ → E → F, (∀ n, StronglyMeasurable (f n)) ∧ (∀ n x, f n x = a ∨ f n x = b) ∧
      TendstoSetIntegral f (fun _ ↦ θ • a + (1 - θ) • b) (μ.restrict Ω) ∧
      ∀ φ : F → ℝ, Tendsto (fun n ↦ ∫ x in Ω, φ (f n x) ∂μ) atTop
        (𝓝 (μ.real Ω * (θ * φ a + (1 - θ) * φ b))) := by
  classical
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  obtain ⟨P, hP, h⟩ := exists_seq_tendsto_setIntegral μ (E := E) h0 h1
  set f : ℕ → E → F := fun n x ↦ if x ∈ P n then a else b
  have hf (n : ℕ) : StronglyMeasurable (f n) :=
    stronglyMeasurable_const.ite (hP n) stronglyMeasurable_const
  -- integrals of functions of `fₙ` over measurable subsets of `Ω`
  have key {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (ψ : F → G)
      {s : Set E} (hs : MeasurableSet s) : Tendsto (fun n ↦ ∫ x in s, ψ (f n x) ∂(μ.restrict Ω))
        atTop (𝓝 ((μ.restrict Ω).real s • (θ • ψ a + (1 - θ) • ψ b))) := by
    have hφ : Integrable ((s ∩ Ω).indicator (1 : E → ℝ)) μ :=
      (integrable_indicator_iff (hs.inter hΩ)).2 (integrableOn_const
        ((measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.2 hμΩ)).ne)
    have h2 := tendsto_integral_piecewise hP hφ (h _ hφ) (ψ a) (ψ b)
    rw [integral_indicator_one (hs.inter hΩ), ← measureReal_restrict_apply hs] at h2
    refine h2.congr fun n ↦ ?_
    rw [Measure.restrict_restrict hs, ← integral_indicator (hs.inter hΩ)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s ∩ Ω <;> by_cases hxP : x ∈ P n <;> simp [f, hx, hxP]
  refine ⟨f, hf, fun n x ↦ ?_, ⟨fun n s _ _ ↦ ?_, fun s _ _ ↦ integrable_const _,
    fun s hs _ ℓ ↦ ?_⟩, fun φ ↦ ?_⟩
  · by_cases hx : x ∈ P n <;> simp [f, hx]
  · refine Integrable.of_bound (hf n).aestronglyMeasurable (max ‖a‖ ‖b‖) (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ P n <;> simp [f, hx]
  · have := key (fun z ↦ ℓ z) hs
    rw [setIntegral_const]
    simpa using this
  · simpa using key φ MeasurableSet.univ

/-- **Weak lower semicontinuity implies convexity**: if `∫_Ω φ(f₀) ≤ liminf ∫_Ω φ(fₙ)` for all
bounded sequences which converge weakly, then `φ` is convex. No regularity of `φ` is assumed. -/
theorem convexOn_of_integral_le_liminf [Nontrivial E] [CompleteSpace F] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (h0 : μ Ω ≠ 0) (hμΩ : μ Ω ≠ ⊤) {φ : F → ℝ}
    (h : ∀ (f : ℕ → E → F) (f₀ : E → F), (∀ n, StronglyMeasurable (f n)) →
      (∃ M : ℝ, ∀ n x, ‖f n x‖ ≤ M) → TendstoSetIntegral f f₀ (μ.restrict Ω) →
      ∫ x in Ω, φ (f₀ x) ∂μ ≤ liminf (fun n ↦ ∫ x in Ω, φ (f n x) ∂μ) atTop) :
    ConvexOn ℝ univ φ := by
  have hr : 0 < μ.real Ω := ENNReal.toReal_pos h0 hμΩ
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
  obtain rfl : t = 1 - s := by linarith
  rcases hs.eq_or_lt with rfl | hs
  · simp
  rcases ht.eq_or_lt with ht | ht
  · obtain rfl : s = 1 := by linarith
    simp
  obtain ⟨f, hf, hab, hw, hlim⟩ := exists_seq_oscillating μ hΩ hμΩ hs (by linarith) a b
  have h1 := h f _ hf ⟨max ‖a‖ ‖b‖, fun n x ↦ by rcases hab n x with h | h <;> simp [h]⟩ hw
  rw [(hlim φ).liminf_eq, setIntegral_const, smul_eq_mul] at h1
  exact le_of_mul_le_mul_left h1 hr

/-- **Only affine functions are weakly continuous**: if `∫_Ω φ(fₙ) → ∫_Ω φ(f₀)` for all bounded
sequences which converge weakly, then `φ` respects convex combinations. -/
theorem eq_of_tendsto_integral [Nontrivial E] [CompleteSpace F] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (h0 : μ Ω ≠ 0) (hμΩ : μ Ω ≠ ⊤) {φ : F → ℝ}
    (h : ∀ (f : ℕ → E → F) (f₀ : E → F), (∀ n, StronglyMeasurable (f n)) →
      (∃ M : ℝ, ∀ n x, ‖f n x‖ ≤ M) → TendstoSetIntegral f f₀ (μ.restrict Ω) →
      Tendsto (fun n ↦ ∫ x in Ω, φ (f n x) ∂μ) atTop (𝓝 (∫ x in Ω, φ (f₀ x) ∂μ)))
    (a b : F) {θ : ℝ} (h1 : 0 < θ) (h2 : θ < 1) :
    φ (θ • a + (1 - θ) • b) = θ * φ a + (1 - θ) * φ b := by
  have hr : μ.real Ω ≠ 0 := (ENNReal.toReal_pos h0 hμΩ).ne'
  obtain ⟨f, hf, hab, hw, hlim⟩ := exists_seq_oscillating μ hΩ hμΩ h1 h2 a b
  have h3 := h f _ hf ⟨max ‖a‖ ‖b‖, fun n x ↦ by rcases hab n x with h | h <;> simp [h]⟩ hw
  rw [setIntegral_const, smul_eq_mul] at h3
  exact mul_left_cancel₀ hr (tendsto_nhds_unique h3 (hlim φ))

end PDEResLib
