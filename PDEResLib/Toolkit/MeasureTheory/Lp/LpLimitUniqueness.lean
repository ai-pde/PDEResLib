import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Uniqueness of `L^p` limits

If a sequence of functions converges to `h` in `L^p(μ)` and to `h'` in `L^q(μ)` (for two possibly
different exponents `p, q ≠ 0`), then `h = h'` almost everywhere: both convergences imply
convergence in measure, whose limit is a.e. unique (`tendstoInMeasure_ae_unique`).

This is the step "the `L¹`-limit and the `L²`-limit agree where they overlap" in completeness
arguments for spaces defined by several norms (e.g. `‖·‖_{L¹(B)} + ‖·‖_{L²}`).

An `L^p` limit also agrees almost everywhere with an almost everywhere pointwise limit. In
particular a sequence of continuous functions which is uniformly Cauchy has a continuous limit which
represents the `L^p` limit (`LpCauchyLimit.exists_continuous_ae_eq_of_enorm_sub_le`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LpCauchyLimit

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

/-- If `f n → h` in `L^p(μ)` and `f n → h'` in `L^q(μ)` with `p, q ≠ 0`, then `h = h'` a.e. -/
theorem ae_eq_of_tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0)
    {f : ℕ → α → E} {h h' : α → E}
    (hL : Tendsto (fun n ↦ eLpNorm (f n - h) p μ) atTop (𝓝 0))
    (hL' : Tendsto (fun n ↦ eLpNorm (f n - h') q μ) atTop (𝓝 0)) : h =ᵐ[μ] h' :=
  tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm hp hL)
    (tendstoInMeasure_of_tendsto_eLpNorm hq hL')

/-- If `f n → h` in `L^p` (`p ≠ 0`) and `f n → g` a.e. pointwise, then `h = g` a.e. -/
theorem ae_eq_of_tendsto_eLpNorm_of_tendsto_ae {p : ℝ≥0∞} (hp : p ≠ 0) {f : ℕ → α → E}
    {g h : α → E}
    (hL : Tendsto (fun n ↦ eLpNorm (f n - h) p μ) atTop (𝓝 0))
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : h =ᵐ[μ] g := by
  have hmeas : TendstoInMeasure μ f atTop h := tendstoInMeasure_of_tendsto_eLpNorm hp hL
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hae, hpt] with x hx hx'
  exact tendsto_nhds_unique hx (hx'.comp hns.tendsto_atTop)

/-- **Continuous limits**: let `f n` be continuous with values in a Banach space, `f n → h` in
`L^p(μ)`, `p ≠ 0`, and `‖f k x - f m x‖ ≤ C (e k + e m)` for all `x`, with `e n → 0`. Then `f n`
converges everywhere to a continuous function, which is equal to `h` a.e. -/
theorem exists_continuous_ae_eq_of_enorm_sub_le [TopologicalSpace α] [CompleteSpace E] {p : ℝ≥0∞}
    (hp : p ≠ 0) {f : ℕ → α → E} {h : α → E} (hf : ∀ n, Continuous (f n))
    (hL : Tendsto (fun n ↦ eLpNorm (f n - h) p μ) atTop (𝓝 0)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0))
    (hle : ∀ k m x, ‖f k x - f m x‖ₑ ≤ C * (e k + e m)) :
    ∃ g : α → E, Continuous g ∧ g =ᵐ[μ] h ∧ ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  have hlim : Tendsto (fun n : ℕ × ℕ ↦ C * (e n.1 + e n.2)) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      ((he.comp tendsto_fst).add (he.comp tendsto_snd)) (.inr hC)
  have hc : UniformCauchySeqOn f atTop Set.univ := fun u hu ↦ by
    obtain ⟨ε, hε, hu⟩ := mem_uniformity_edist.1 hu
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x _
    exact hu ((eDist_eq_eNorm_sub _ _).trans_le (hle _ _ x) |>.trans_lt hn)
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hc.cauchySeq (Set.mem_univ x))
  exact ⟨g, (tendstoUniformlyOn_univ.1 (hc.tendstoUniformlyOn_of_tendsto fun x _ ↦ hg x)).continuous
    (.of_forall hf), (ae_eq_of_tendsto_eLpNorm_of_tendsto_ae hp hL (.of_forall hg)).symm, hg⟩

end LpCauchyLimit
