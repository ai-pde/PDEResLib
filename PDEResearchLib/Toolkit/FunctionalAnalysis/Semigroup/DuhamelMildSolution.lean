import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic
import PDEResearchLib.Toolkit.ODE.Inequalities.GronwallInequalitiesExtensions

/-!
# Mild solutions of the abstract Duhamel equation: existence and uniqueness

Let `X` be a Banach space, `S(s) : X → X` (`s ∈ ℝ`) bounded operators with `‖S(s)‖ ≤ 1`,
jointly continuous in `(s, f)` (a strongly continuous contraction family, e.g. a `C₀`-semigroup
extended by `S(s) = id` for `s ≤ 0`), `N : X → X` globally `1`-Lipschitz, and `w : [0,T] → X`
continuous. A *mild solution* on `[0, T]` is `u ∈ C([0,T]; X)` with

  `u(t) = w(t) + ∫₀ᵗ S(s) N(u(t − s)) ds`   (Bochner integral in `X`).

* `duhamel_uniqueness`: **uniqueness** — needs only `‖S(s)‖ ≤ 1` and the Lipschitz bound: the
  difference `φ(t) = ‖u(t) − v(t)‖` satisfies `φ(t) ≤ ∫₀ᵗ φ` (Minkowski + contraction + Lipschitz),
  hence vanishes by the integral Grönwall inequality (`eq_zero_of_le_integral`).
* `exists_mildSolution`: **existence** — Picard iteration in the Banach space `C([0,T]; X)`.
  The Picard map `𝓕u(t) = w(t) + ∫₀ᵗ S(t − r) N(u(r)) dr` (`picard`) is well defined by joint
  continuity of `(t, r) ↦ S(t − r) N(u(r))`, and its iterates satisfy
  `‖𝓕ᵐu(t) − 𝓕ᵐv(t)‖ ≤ tᵐ/m! ‖u − v‖_∞` (`norm_iterate_picard_sub_le`), so some iterate is a
  contraction and the Banach fixed-point theorem applies (this replaces the equivalent weighted
  norm `sup e^{−λt}‖u(t)‖` of the textbook argument).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Duhamel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## Uniqueness -/


/-! ## Existence: Picard iteration in `C([0,T]; X)` -/

section Existence

variable {T : ℝ}

/-- Extension of `u ∈ C([0,T]; X)` to `ℝ` by the nearest-point projection onto `[0,T]`. -/
noncomputable def ext (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, X)) (t : ℝ) : X := u (projIcc 0 T hT t)

omit [NormedSpace ℝ X] in
/-- If `0 ≤ T`, then `ext hT u` is continuous. -/
lemma continuous_ext (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, X)) : Continuous (ext hT u) :=
  u.continuous.comp continuous_projIcc

omit [NormedSpace ℝ X] in
/-- If `0 ≤ T` and `t ∈ Icc 0 T`, then `ext hT u t` equals `u ⟨t, ht⟩`. -/
lemma ext_of_mem (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, X)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ext hT u t = u ⟨t, ht⟩ := by
  simp [ext, projIcc_of_mem hT ht]

variable (hT : 0 ≤ T) (S : ℝ → X →L[ℝ] X) (hSc : Continuous fun p : ℝ × X => S p.1 p.2)
  (N : X → X) (hN : ∀ a b, ‖N a - N b‖ ≤ ‖a - b‖) (w : ℝ → X) (hw : ContinuousOn w (Icc 0 T))

omit [NormedSpace ℝ X] in
include hN in
/-- `N` is continuous. -/
lemma continuous_N : Continuous N :=
  (LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]; exact hN a b).continuous

include hSc hN in
/-- Joint continuity of the Duhamel integrand `(t, r) ↦ S(t − r) N(u(r))`. -/
lemma continuous_integrand (u : C(Icc (0 : ℝ) T, X)) :
    Continuous fun p : ℝ × ℝ => S (p.1 - p.2) (N (ext hT u p.2)) :=
  hSc.comp ((continuous_fst.sub continuous_snd).prodMk
    ((continuous_N N hN).comp ((continuous_ext hT u).comp continuous_snd)))

/-- The Picard map `𝓕u(t) = w(t) + ∫₀ᵗ S(t − r) N(u(r)) dr` on `C([0,T]; X)`. -/
noncomputable def picard (u : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, X) :=
  ⟨fun t => w t + ∫ r in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - r) (N (ext hT u r)), by
    refine hw.restrict.add ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (t : Icc (0 : ℝ) T) (r : ℝ) => S ((t : ℝ) - r) (N (ext hT u r))) ?_
      continuous_subtype_val
    exact (continuous_integrand hT S hSc N hN u).comp
      (continuous_subtype_val.prodMap continuous_id)⟩

variable (hS : ∀ s, ‖S s‖ ≤ 1)

variable [CompleteSpace X]

end Existence

end Duhamel
