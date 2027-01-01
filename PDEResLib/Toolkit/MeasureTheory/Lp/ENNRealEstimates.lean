import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Limits and estimates in `[0, ∞]` and for `Lᵖ` seminorms

Small general facts that replace steps otherwise repeated in many approximation arguments.

## Main results

* `PDEResLib.exists_seq_tendsto_zero_of_forall_exists_le`: if for every `ε ≠ 0` there is a point at
  which a family of errors is at most `ε`, then some sequence makes all errors tend to `0`.
* `PDEResLib.tendsto_zero_of_le_const_mul`: `fᵢ ≤ C gᵢ` and `gᵢ → 0` imply `fᵢ → 0`.
* `PDEResLib.one_div_toReal_le_one_div_toReal`: `1 / p ≤ 1 / q` for `0 < q ≤ p ≤ ∞`.
* `PDEResLib.exists_add_le_of_tendsto_zero`: the `ε / 2` argument for two successive
  approximations, simultaneously for finitely many errors.
* `PDEResLib.eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub`: `‖f - h‖_p ≤ ‖f - g‖_p + ‖g - h‖_p`.
* `PDEResLib.eLpNorm_le_of_ae_norm_le_add`: `‖f‖ ≤ c₁ ‖g‖ + c₂ ‖h‖` a.e. gives the same inequality
  for the `Lᵖ` norms.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PDEResLib

/-- **From `ε` to a sequence**: if for every `ε ≠ 0` there is `x` with `d j x ≤ ε` for all `j ∈ s`,
then there is a sequence `x n` with `d j (x n) → 0` for all `j ∈ s`. -/
theorem exists_seq_tendsto_zero_of_forall_exists_le {X J : Type*} {d : J → X → ℝ≥0∞} {s : Set J}
    (h : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ x, ∀ j ∈ s, d j x ≤ ε) :
    ∃ x : ℕ → X, ∀ j ∈ s, Tendsto (fun n ↦ d j (x n)) atTop (𝓝 0) := by
  choose x hx using fun n : ℕ ↦ h (n : ℝ≥0∞)⁻¹ (by simp)
  exact ⟨x, fun j hj ↦ tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero fun n ↦ hx n j hj⟩

/-- If `gᵢ → 0` and `fᵢ ≤ C gᵢ` eventually, `C < ∞`, then `fᵢ → 0`. -/
theorem tendsto_zero_of_le_const_mul {ι : Type*} {l : Filter ι} {f g : ι → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hg : Tendsto g l (𝓝 0)) (h : ∀ᶠ i in l, f i ≤ C * g i) : Tendsto f l (𝓝 0) :=
  tendsto_nhds_bot_mono (by simpa using ENNReal.Tendsto.const_mul hg (.inr hC)) h

/-- `1 / p ≤ 1 / q` for `0 < q ≤ p ≤ ∞`, with `1 / ∞ = 0`. -/
theorem one_div_toReal_le_one_div_toReal {p q : ℝ≥0∞} (hq : q ≠ 0) (hqp : q ≤ p) :
    1 / p.toReal ≤ 1 / q.toReal := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp
  · exact one_div_le_one_div_of_le (ENNReal.toReal_pos hq (ne_top_of_le_ne_top hp hqp))
      (ENNReal.toReal_mono hp hqp)

/-- **Two successive approximations**: if finitely many errors `b j i` tend to `0` and, for each
`i`, the errors `c j i m` tend to `0` in `m`, then for every `ε ≠ 0` there are `i` and `m` with
`b j i + c j i m ≤ ε` for all `j`. -/
theorem exists_add_le_of_tendsto_zero {ι κ J : Type*} {l : Filter ι} [l.NeBot] {l' : Filter κ}
    [l'.NeBot] {s : Set J} (hs : s.Finite) {b : J → ι → ℝ≥0∞} {c : J → ι → κ → ℝ≥0∞}
    (hb : ∀ j ∈ s, Tendsto (b j) l (𝓝 0)) (hc : ∀ i, ∀ j ∈ s, Tendsto (c j i) l' (𝓝 0))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ i m, ∀ j ∈ s, b j i + c j i m ≤ ε := by
  have hε2 := ENNReal.half_pos hε
  obtain ⟨i, hi⟩ := ((eventually_all_finite hs).2 fun j hj ↦
    ENNReal.tendsto_nhds_zero.1 (hb j hj) _ hε2).exists
  obtain ⟨m, hm⟩ := ((eventually_all_finite hs).2 fun j hj ↦
    ENNReal.tendsto_nhds_zero.1 (hc i j hj) _ hε2).exists
  exact ⟨i, m, fun j hj ↦ (add_le_add (hi j hj) (hm j hj)).trans_eq (ENNReal.add_halves ε)⟩

/-- **The triangle inequality for differences**: `‖f - h‖_p ≤ ‖f - g‖_p + ‖g - h‖_p`, `1 ≤ p`. -/
theorem eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] {ν : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) (f g h : α → G) :
    eLpNorm (fun x ↦ f x - h x) p ν ≤
      eLpNorm (fun x ↦ f x - g x) p ν + eLpNorm (fun x ↦ g x - h x) p ν := by
  simpa only [Pi.add_def, sub_add_sub_cancel] using
    eLpNorm_add_le (f := fun x ↦ f x - g x) (g := fun x ↦ g x - h x) (μ := ν) hp

/-- Convergence of `‖uₙ - v‖_{Lᵖ(ν)}` to `0` passes to every smaller measure `ν' ≤ ν`, for instance
to the restrictions of `ν`. -/
theorem tendsto_eLpNorm_mono_measure {α G ι : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {ν ν' : Measure α} {p : ℝ≥0∞} {l : Filter ι} {u : ι → α → G} (hν : ν' ≤ ν)
    (h : Tendsto (fun i ↦ eLpNorm (u i) p ν) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (u i) p ν') l (𝓝 0) :=
  tendsto_nhds_bot_mono' h fun i ↦ eLpNorm_mono_measure (u i) hν

/-- `‖f - h‖_{Lᵖ(ν')} ≤ ‖f - g‖_{Lᵖ(ν)} + ‖h - g‖_{Lᵖ(ν)}` for `ν' ≤ ν` and `1 ≤ p`. -/
theorem eLpNorm_sub_le_of_le_measure {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {ν ν' : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) (hν : ν' ≤ ν) (f g h : α → G) :
    eLpNorm (fun x ↦ f x - h x) p ν' ≤
      eLpNorm (fun x ↦ f x - g x) p ν + eLpNorm (fun x ↦ h x - g x) p ν :=
  (eLpNorm_mono_measure _ hν).trans ((eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub hp f g h).trans_eq
    (congrArg _ (eLpNorm_sub_comm g h p ν)))

/-- If `‖f‖ ≤ c₁ ‖g‖ + c₂ ‖h‖` a.e., then `‖f‖_{Lᵖ} ≤ c₁ ‖g‖_{Lᵖ} + c₂ ‖h‖_{Lᵖ}` (`1 ≤ p`). -/
theorem eLpNorm_le_of_ae_norm_le_add {α E F G : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] {f : α → E} {g : α → F}
    {h : α → G} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ c₁ * ‖g x‖ + c₂ * ‖h x‖) :
    eLpNorm f p μ ≤ ENNReal.ofReal c₁ * eLpNorm g p μ + ENNReal.ofReal c₂ * eLpNorm h p μ := by
  refine (eLpNorm_mono_ae_real hf hle).trans ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_))
  · refine (eLpNorm_const_smul_le (c := c₁) (f := fun x ↦ ‖g x‖)).trans ?_
    rw [eLpNorm_norm _ hg, Real.eNorm_eq_ofReal hc₁]
  · refine (eLpNorm_const_smul_le (c := c₂) (f := fun x ↦ ‖h x‖)).trans ?_
    rw [eLpNorm_norm _ hh, Real.eNorm_eq_ofReal hc₂]

end PDEResLib
