import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Leibniz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.KernelBounds

/-!
# Nonnegative test functions

Nonnegative Sobolev functions, cut off inside an open set, are limits of nonnegative test functions.
This extends the weak formulation of an elliptic inequality from smooth test functions to
functions such as `η² (u − k)₊`.

## Main results

* `exists_testFunction_nonneg_tendsto`: for `g ≥ 0` in `W^{1,p}(E)` and a smooth cutoff `χ ≥ 0` with
  compact support in `Ω`, the product `χ g` is a limit in `W^{1,p}(Ω)` of nonnegative test
  functions.

## Implementation notes

The approximations are `ρ_ε ⋆ (χ g)`: mollification keeps the sign, and for small `ε` it keeps the
support inside `Ω`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapters 7 and 8.
-/

open MeasureTheory TopologicalSpace Filter Set
open scoped Distributions ENNReal Topology Convolution ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} {g χ : E → ℝ}

/-- **Nonnegative approximation**: if `g ≥ 0` is in `W^{1,p}(E)`, `1 ≤ p < ∞`, and `χ ≥ 0` is smooth
with compact support in `Ω`, then nonnegative test functions on `Ω` converge to `χ g` in `Lᵖ(Ω)`,
with their differentials converging to the weak differential of `χ g`. -/
theorem exists_testFunction_nonneg_tendsto (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hg : MemWkp μ ⊤ p 1 g)
    (hg0 : ∀ x, 0 ≤ g x) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ Ω) (hχ0 : ∀ x, 0 ≤ χ x) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), (∀ n x, 0 ≤ φ n x) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ φ n x - χ x * g x) p (μ.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ fderiv ℝ (φ n) x -
        weakFDeriv μ Ω (fun x ↦ χ x * g x) x) p (μ.restrict Ω)) atTop (𝓝 0) := by
  have hh : MemWkp μ ⊤ p 1 fun x ↦ χ x * g x :=
    MemWkp.contDiff_smul_of_hasCompactSupport (hχ.of_le (by simp)) hχc hg
  have hhL : MemLp (fun x ↦ χ x * g x) p μ := by simpa using hh.memLp
  have hD := hh.hasWeakFDeriv_weakFDeriv le_rfl
  obtain ⟨δ, hδ, hsub⟩ := hχc.isCompact.exists_cthickening_subset_open Ω.isOpen hχΩ
  have hmoll := tendsto_bumpOfRadius_one_div_rOut E
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmoll.eventually (gt_mem_nhds hδ))
  set ρ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / (((n + N : ℕ) : ℝ) + 1))
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := hmoll.comp (tendsto_add_atTop_nat N)
  have hsupp (n : ℕ) : tsupport ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
      fun x ↦ χ x * g x) ⊆ Metric.cthickening δ (tsupport χ) :=
    closure_minimal ((support_normed_convolution_subset (ρ n) _).trans <|
      (Metric.cthickening_mono (hN _ (Nat.le_add_left N n)).le _).trans <|
        Metric.cthickening_subset_of_subset _ ((Function.support_mul_subset_left _ _).trans
          subset_closure)) Metric.isClosed_cthickening
  refine ⟨fun n ↦ ⟨_, hh.contDiff_normed_convolution hp (ρ n),
    hχc.isCompact.cthickening.of_isClosed_subset (isClosed_tsupport _) (hsupp n),
    (hsupp n).trans hsub⟩,
    fun n x ↦ integral_nonneg fun t ↦ mul_nonneg ((ρ n).nonneg_normed t)
      (mul_nonneg (hχ0 _) (hg0 _)),
    tendsto_eLpNorm_mono_measure Measure.restrict_le_self
      (tendsto_eLpNorm_normed_convolution_sub hρ hp hp' hhL), ?_⟩
  refine (tendsto_eLpNorm_mono_measure Measure.restrict_le_self
    (tendsto_eLpNorm_normed_convolution_sub hρ hp hp'
      (by simpa using hh.memLp_weakFDeriv le_rfl))).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [(hD.mono (le_top : Ω ≤ ⊤)).weakFDeriv_ae_eq] with x hx
  rw [hx, Pi.sub_apply, ← hD.fderiv_normed_convolution (ρ n) (by simp)]
  rfl

end EllipticRegularity
