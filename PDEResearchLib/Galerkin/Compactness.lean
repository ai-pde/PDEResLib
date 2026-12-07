import PDEResearchLib.Galerkin.Setting
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertWeakCompactness
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakLimits
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Abstract Galerkin theory, III: weak compactness and integral functionals

* `exists_weak_subseq_L2`: bounded sequences in `L²(0,T; X)`, `X` a separable real Hilbert space,
  have weakly convergent subsequences (from pde_ai's `bounded_seq_weak_subseq_in_hilbert`);
* `tendsto_clm_of_weak`: weak convergence passes through continuous linear functionals (Riesz);
* `exists_clm_integral`: `u ↦ ∫₀ᵀ g(t)(u(t))` is a continuous linear functional on `L²(0,T; X)`
  for `g ∈ L²(0,T; X')`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

/-- Bounded sequences in a separable real Hilbert space have weakly convergent subsequences.
Infinite-dimensional case: pde_ai's `bounded_seq_weak_subseq_in_hilbert`; finite-dimensional
case: Bolzano–Weierstrass (`tendsto_subseq_of_bounded`), strong ⇒ weak. -/
theorem exists_weak_subseq_of_bounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {x : ℕ → E} {C : ℝ}
    (hb : ∀ n, ‖x n‖ ≤ C) :
    ∃ (s : ℕ → ℕ) (a : E), StrictMono s ∧
      ∀ y, Tendsto (fun k => ⟪x (s k), y⟫) atTop (𝓝 ⟪a, y⟫) := by
  by_cases hfin : FiniteDimensional ℝ E
  · haveI := hfin
    haveI : ProperSpace E := FiniteDimensional.proper_real E
    obtain ⟨a, -, s, hs, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall
      (x := (0 : E)) (r := C)) (fun n => mem_closedBall_zero_iff.2 (hb n))
    exact ⟨s, a, hs, fun y => hlim.inner tendsto_const_nhds⟩
  · exact bounded_seq_weak_subseq_in_hilbert hfin hb

/-- A bounded sequence in time-dependent `L²` has a subsequence converging weakly against every
test vector. -/
theorem exists_weak_subseq_L2 {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nontrivial X] {T : ℝ} (hT : 0 < T)
    {x : ℕ → Lp X 2 (volume.restrict (Ioc (0 : ℝ) T))} {C : ℝ} (hb : ∀ n, ‖x n‖ ≤ C) :
    ∃ (s : ℕ → ℕ) (a : Lp X 2 (volume.restrict (Ioc (0 : ℝ) T))), StrictMono s ∧
      ∀ y, Tendsto (fun k => ⟪x (s k), y⟫) atTop (𝓝 ⟪a, y⟫) := by
  -- `0 < T` (and `Nontrivial X`) would make `L²(0,T;X)` infinite-dimensional; not needed, since
  -- `exists_weak_subseq_of_bounded` also covers the finite-dimensional case.
  have _ : 0 < T := hT
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  haveI : SecondCountableTopology (Lp X 2 (volume.restrict (Ioc (0 : ℝ) T))) :=
    Lp.SecondCountableTopology
  exact exists_weak_subseq_of_bounded hb

/-- Weak convergence against inner products implies convergence under every continuous linear
functional. -/
theorem tendsto_clm_of_weak {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x : ℕ → E} {a : E}
    (h : ∀ y, Tendsto (fun k => ⟪x k, y⟫) atTop (𝓝 ⟪a, y⟫)) (ℓ : E →L[ℝ] ℝ) :
    Tendsto (fun k => ℓ (x k)) atTop (𝓝 (ℓ a)) :=
  clm_tendsto_of_weak ℓ h

/-- Pairing pointwise with a square-integrable dual-valued function and integrating defines a
continuous linear functional on `L²`. -/
theorem exists_clm_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ}
    (g : ℝ → StrongDual ℝ X) (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) T))) :
    ∃ ℓ : Lp X 2 (volume.restrict (Ioc (0 : ℝ) T)) →L[ℝ] ℝ,
      ∀ u, ℓ u = ∫ t in Ioc (0 : ℝ) T, g t (u t) := by
  -- Mathlib's Hölder pairing `Lp X' 2 × Lp X 2 → ℝ`, `(g, u) ↦ ∫ g(t)(u(t))`
  let B : StrongDual ℝ X →L[ℝ] X →L[ℝ] ℝ := ContinuousLinearMap.id ℝ (StrongDual ℝ X)
  refine ⟨B.lpPairing (volume.restrict (Ioc (0 : ℝ) T)) 2 2 (hg.toLp g), fun u => ?_⟩
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with t ht
  simp [B, ht]

end AbstractGalerkin
