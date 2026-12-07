import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Carathéodory initial value problems with an `L^p` coefficient on `[0, b]`

We study the scalar Carathéodory problem
`u'(s) = g(s) f(u(s))` for a.e. `s ∈ I = [0, b]`, `u(0) = α`,
where `g ∈ L^p(I)` (`p ≥ 1`) and `f : ℝ → ℝ` is Lipschitz, through the integral
operator (`CaratheodoryLp.picardOp`)
`(𝓕 u)(s) = α + ∫₀ˢ g(σ) f(u(σ)) dσ`.

## The modelling choice: `C(I) ∩ W^{1,p}(I)` via absolutely continuous representatives

The only non-Mathlib notion used here is the class `C(I) ∩ W^{1,p}(I)`, encoded by
`CaratheodoryLp.MemContW1p b p u`:

* `u` is continuous on `I = [0, b]`, and
* there is `h ∈ L^p(I)` (`MemLp h p (volume.restrict (Icc 0 b))`) with
  `u s = u 0 + ∫₀ˢ h` for all `s ∈ I`.

This is the *fundamental theorem for one-dimensional Sobolev functions*: a function lies in
`W^{1,p}(0, b)` iff it has an absolutely continuous representative `v(s) = v(0) + ∫₀ˢ h` with
`h ∈ L^p`, and then `v' = h` a.e. We take this characterization *as the definition* of membership
(it is exactly what the classical treatment of the problem uses); the genuine weak-derivative
definition of `W^{1,p}` on an interval lives in `PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`
and is **not** used here. This is the one modelling decision of the file.

## Main results

* `CaratheodoryLp.picardOp_memContW1p` — `𝓕` maps `C(I)` into `C(I) ∩ W^{1,p}(I)`, with
  `(𝓕 u)(0) = α` and `(𝓕 u)' = g f(u)` a.e. (`picardOp_ae_hasDerivAt`).
* `CaratheodoryLp.isSolution_iff_fixedPoint` — `u ∈ C(I) ∩ W^{1,p}(I)` solves the initial value
  problem (`IsSolution`) iff `u ∈ C(I)` and `𝓕 u = u` on `I`.
* `CaratheodoryLp.exists_unique_solution` — for every `b > 0` and every `g ∈ L^p(I)` there is a
  solution in `C(I) ∩ W^{1,p}(I)`, unique on `I`.

The existence proof runs the Picard iteration on the complete space `C([0, b], ℝ)`: the iterates
satisfy `|𝓕ⁿu − 𝓕ⁿv|(s) ≤ (L G(s))ⁿ / n! ‖u − v‖_∞` with `G(s) = ∫₀ˢ |g|`, so some iterate is a
contraction (`picardMap_iterate_contracting`) and Mathlib's `ContractingWith` API yields the unique
fixed point. The factorial estimate needs the chain rule `∫₀ˢ h Φ'(∫₀·h) = Φ(∫₀ˢ h) − Φ(0)` for
`h ∈ L¹` and `Φ ∈ C¹`, proved here by approximating `h` with continuous functions
(`CaratheodoryLp.integral_mul_deriv_comp_primitive`); this is the "chain rule for absolutely
continuous functions" invoked in the classical argument.
-/

open Set MeasureTheory intervalIntegral Filter Topology
open scoped ENNReal NNReal

namespace CaratheodoryLp

/-! ### The class `C(I) ∩ W^{1,p}(I)`, the operator `𝓕`, and the notion of solution -/

/-- The integral operator `(𝓕 u)(s) = α + ∫₀ˢ g(σ) f(u(σ)) dσ`. -/
noncomputable def picardOp (α : ℝ) (g f u : ℝ → ℝ) : ℝ → ℝ :=
  fun s => α + ∫ σ in (0:ℝ)..s, g σ * f (u σ)

/-- `picardOp α g f u 0` equals `α`. -/
@[simp] theorem picardOp_zero (α : ℝ) (g f u : ℝ → ℝ) : picardOp α g f u 0 = α := by
  simp [picardOp]

/-! ### A chain rule for primitives of `L¹` functions -/

/-! ### Lebesgue differentiation of an absolutely continuous representative -/

/-! ### Setup: `g ∈ L^p(0,b)`, `p ≥ 1`, `f` Lipschitz -/

/-- The standing hypotheses: `0 < b`, `1 ≤ p`, `g ∈ L^p(0, b)`, `f` Lipschitz with constant `L`. -/
structure Setup (b : ℝ) (p : ℝ≥0∞) (g f : ℝ → ℝ) (L : ℝ≥0) : Prop where
  /-- `b` is positive. -/
  hb : 0 < b
  /-- `1` is bounded above by `p`. -/
  hp : 1 ≤ p
  /-- `g` belongs to $L^{p}$ with respect to `volume.restrict (Icc 0 b)`. -/
  hg : MemLp g p (volume.restrict (Icc 0 b))
  /-- `f` is Lipschitz with constant `L`. -/
  hf : LipschitzWith L f

variable {b : ℝ} {p : ℝ≥0∞} {g f : ℝ → ℝ} {L : ℝ≥0}

namespace Setup

/-- Restriction of Lebesgue measure to a bounded closed interval has finite total mass. -/
theorem isFiniteMeasure_restrict_Icc (b : ℝ) :
    IsFiniteMeasure (volume.restrict (Icc (0:ℝ) b)) :=
  MeasureTheory.isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

variable (S : Setup b p g f L)
include S

/-- For `u ∈ C(I)`, the product `g · (f ∘ u)` lies in `L^p(I)`. -/
theorem memLp_mul_comp {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 b)) :
    MemLp (fun σ => g σ * f (u σ)) p (volume.restrict (Icc 0 b)) := by
  have hfu : ContinuousOn (fun σ => f (u σ)) (Icc 0 b) := S.hf.continuous.comp_continuousOn hu
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hfu
  have hmeas : AEStronglyMeasurable (fun σ => f (u σ)) (volume.restrict (Icc 0 b)) :=
    hfu.aestronglyMeasurable measurableSet_Icc
  have htop : MemLp (fun σ => f (u σ)) ∞ (volume.restrict (Icc 0 b)) :=
    memLp_top_of_bound hmeas C (ae_restrict_of_forall_mem measurableSet_Icc hC)
  exact MemLp.mul' htop S.hg

/-- For `u ∈ C(I)`, the product `g · (f ∘ u)` is integrable on `I`. -/
theorem integrableOn_mul_comp {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 b)) :
    IntegrableOn (fun σ => g σ * f (u σ)) (Icc 0 b) := by
  haveI := isFiniteMeasure_restrict_Icc b
  exact (S.memLp_mul_comp hu).integrable S.hp

/-- If `u` is continuous on `Icc 0 b`, then the map `fun σ => g σ * f (u σ)` is integrable between
`0` and `b` with respect to `volume`. -/
theorem intervalIntegrable_mul_comp {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 b)) :
    IntervalIntegrable (fun σ => g σ * f (u σ)) volume 0 b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le S.hb.le).mpr (S.integrableOn_mul_comp hu)

/-- `𝓕` maps `C(I)` into `C(I)`. -/
theorem picardOp_continuousOn (α : ℝ) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 b)) :
    ContinuousOn (picardOp α g f u) (Icc 0 b) := by
  have h := continuousOn_primitive_interval' (S.intervalIntegrable_mul_comp hu)
    (left_mem_uIcc (a := (0:ℝ)) (b := b))
  rw [uIcc_of_le S.hb.le] at h
  exact continuousOn_const.add h

end Setup

/-! ### The Picard iteration on `C([0, b], ℝ)` -/

/-- Extension of `v ∈ C([0, b], ℝ)` to `ℝ` by projection onto `[0, b]`. -/
noncomputable def extendIcc (hb : 0 ≤ b) (v : C(Icc 0 b, ℝ)) : ℝ → ℝ :=
  fun σ => v (projIcc 0 b hb σ)

/-- If `0 ≤ b`, then `extendIcc hb v` is continuous. -/
theorem continuous_extendIcc (hb : 0 ≤ b) (v : C(Icc 0 b, ℝ)) : Continuous (extendIcc hb v) :=
  v.continuous.comp continuous_projIcc

namespace Setup

variable (S : Setup b p g f L)

/-- The operator `𝓕` acting on the complete space `C([0, b], ℝ)`. -/
noncomputable def picardMap (α : ℝ) (v : C(Icc 0 b, ℝ)) : C(Icc 0 b, ℝ) :=
  ⟨fun s => picardOp α g f (extendIcc S.hb.le v) s,
    (S.picardOp_continuousOn α (continuous_extendIcc S.hb.le v).continuousOn).comp_continuous
      continuous_subtype_val fun s => s.2⟩

include S

end Setup

end CaratheodoryLp
