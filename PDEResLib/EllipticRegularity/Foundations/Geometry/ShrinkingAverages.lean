import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Functions with small averages over shrinking sets

A nonnegative function on an open set vanishes almost everywhere if its averages over the translates
`z + Q_n` of sets `Q_n` which shrink to the origin tend to zero, locally uniformly in `z`. The sets
`Q_n` may have any shape, so this applies to backward parabolic cylinders, for which Lebesgue's
differentiation theorem for balls is not available.

## Main results

* `ae_eq_zero_of_averages_tendsto_zero`: the statement for a sequence of sets.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace EllipticRegularity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-- The integral over a small ball is bounded by averages over translates of a small set. -/
private theorem measure_mul_setLIntegral_le {g : X → ℝ≥0∞} (hg : Measurable g) {Q : Set X}
    {z₀ : X} {δ : ℝ} (hQm : MeasurableSet Q) (hQ : Q ⊆ closedBall 0 δ) {e : ℝ≥0∞}
    (h : ∀ z ∈ closedBall z₀ (2 * δ), ∫⁻ w in Q, g (z + w) ∂μ ≤ e * μ Q) :
    μ Q * ∫⁻ y in closedBall z₀ δ, g y ∂μ ≤ μ Q * (e * μ (closedBall z₀ (2 * δ))) := by
  have h1 : ∀ w ∈ Q, ∫⁻ y in closedBall z₀ δ, g y ∂μ ≤
      ∫⁻ z in closedBall z₀ (2 * δ), g (z + w) ∂μ := fun w hw ↦ by
    rw [← lintegral_indicator isClosed_closedBall.measurableSet,
      ← lintegral_indicator isClosed_closedBall.measurableSet,
      ← lintegral_add_right_eq_self ((closedBall z₀ δ).indicator g) w]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z + w ∈ closedBall z₀ δ
    · have h2 : z ∈ closedBall z₀ (2 * δ) := by
        rw [mem_closedBall_iff_norm] at hz ⊢
        have h3 := mem_closedBall_zero_iff.1 (hQ hw)
        have h4 : z - z₀ = z + w - z₀ - w := by abel
        rw [h4]
        linarith [norm_sub_le (z + w - z₀) w]
      rw [indicator_of_mem hz, indicator_of_mem h2]
    · rw [indicator_of_notMem hz]
      exact zero_le
  have hm : Measurable fun p : X × X ↦ g (p.2 + p.1) :=
    hg.comp (measurable_snd.add measurable_fst)
  calc μ Q * ∫⁻ y in closedBall z₀ δ, g y ∂μ =
        ∫⁻ _ in Q, ∫⁻ y in closedBall z₀ δ, g y ∂μ ∂μ := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ w in Q, ∫⁻ z in closedBall z₀ (2 * δ), g (z + w) ∂μ ∂μ := setLIntegral_mono' hQm h1
    _ = ∫⁻ z in closedBall z₀ (2 * δ), ∫⁻ w in Q, g (z + w) ∂μ ∂μ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _ in closedBall z₀ (2 * δ), e * μ Q ∂μ :=
        setLIntegral_mono' isClosed_closedBall.measurableSet h
    _ = _ := by
        rw [setLIntegral_const]
        ring

/-- **Vanishing averages over shrinking sets.** Let `Q_n` be sets of positive measure which are
contained in balls around the origin with radii tending to zero. If for every closed ball in `S` and
every `e > 0` the averages of `g ≥ 0` over `z + Q_n` are at most `e` for all `z` in the ball and all
large `n`, then `g = 0` almost everywhere on the open set `S`. -/
theorem ae_eq_zero_of_averages_tendsto_zero {g : X → ℝ≥0∞} (hg : Measurable g) {S : Set X}
    (hS : IsOpen S) {Q : ℕ → Set X} (hQm : ∀ n, MeasurableSet (Q n)) (hQ0 : ∀ n, μ (Q n) ≠ 0)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hQ : ∀ n, Q n ⊆ closedBall 0 (δ n))
    (h : ∀ z₀ r, closedBall z₀ r ⊆ S → ∀ e : ℝ≥0∞, e ≠ 0 → ∀ᶠ n in atTop,
      ∀ z ∈ closedBall z₀ r, ∫⁻ w in Q n, g (z + w) ∂μ ≤ e * μ (Q n)) :
    ∀ᵐ x ∂μ.restrict S, g x = 0 := by
  have hloc : ∀ x ∈ S, ∃ r, 0 < r ∧ ∫⁻ y in closedBall x r, g y ∂μ = 0 := fun x hx ↦ by
    obtain ⟨r, hr, hrS⟩ := nhds_basis_closedBall.mem_iff.1 (hS.mem_nhds hx)
    refine ⟨r / 2, half_pos hr, ?_⟩
    have h2r : 2 * (r / 2) = r := by ring
    set V := μ (closedBall x r) with hV
    have hV0 : V ≠ 0 := (measure_closedBall_pos μ x hr).ne'
    have hVt : V ≠ ⊤ := measure_closedBall_lt_top.ne
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun e he _ ↦ ?_)
    rw [zero_add]
    have he' : (e : ℝ≥0∞) / V ≠ 0 :=
      ENNReal.div_ne_zero.2 ⟨by exact_mod_cast he.ne', hVt⟩
    obtain ⟨n, hn, hnδ⟩ := ((h x r hrS _ he').and
      (hδ.eventually (ge_mem_nhds (half_pos hr)))).exists
    have h1 := measure_mul_setLIntegral_le (μ := μ) (z₀ := x) hg (hQm n)
      ((hQ n).trans (closedBall_subset_closedBall hnδ)) (by rwa [h2r])
    have hfin : μ (Q n) ≠ ⊤ :=
      ((measure_mono (hQ n)).trans_lt measure_closedBall_lt_top).ne
    rw [h2r, ENNReal.div_mul_cancel hV0 hVt] at h1
    exact (ENNReal.mul_le_mul_iff_right (hQ0 n) hfin).1 h1
  rw [ae_restrict_iff' hS.measurableSet]
  refine ae_iff.2 (measure_null_of_locally_null _ fun x hx ↦ ?_)
  obtain ⟨hxS, -⟩ : x ∈ S ∧ ¬g x = 0 := by simpa using hx
  obtain ⟨r, hr, h0⟩ := hloc x hxS
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr)),
    ?_⟩
  have h1 := (ae_restrict_iff' isClosed_closedBall.measurableSet).1
    ((lintegral_eq_zero_iff hg).1 h0)
  refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 h1)
  exact fun h2 ↦ hy.1 fun _ ↦ h2 hy.2

end EllipticRegularity
