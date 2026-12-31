import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Uniqueness of `L^p` limits

If a sequence of functions converges to `h` in `L^p(μ)` and to `h'` in `L^q(μ)` (for two possibly
different exponents `p, q ≠ 0`), then `h = h'` almost everywhere: both convergences imply
convergence in measure, whose limit is a.e. unique (`tendstoInMeasure_ae_unique`).

This is the step "the `L¹`-limit and the `L²`-limit agree where they overlap" in completeness
arguments for spaces defined by several norms (e.g. `‖·‖_{L¹(B)} + ‖·‖_{L²}`).

An `L^p` limit also agrees almost everywhere with an almost everywhere pointwise limit.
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

end LpCauchyLimit
