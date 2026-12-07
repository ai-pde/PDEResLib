import Mathlib
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.LpDuality
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.RellichKondrachovC1
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevOneDim

/-! ## L335: Weak convergence in `W^{k,p}(U)`: `f ↦ ∂ˢf` as a bounded operator, weak limits of the `Lᵖ` classes and weak derivatives, weak sequential compactness in `W^{1,p}(U)`, weak-to-strong `L²` convergence under a compact embedding, Rellich–Kondrachov on smooth domains -/

/-!
# Weak convergence in Sobolev spaces

* `WkpU.derivtoLpCLM`: `f ↦ ∂ˢf ∈ Lᵖ(U)` as a continuous linear map; `gradEmbedding`:
  `w ↦ (w, ∂₁w, …, ∂_d w)` into `Lᵖ(U) × Lᵖ(U)^d`, injective and bounded below;
* `lpLocOfLp`, `isWeakMultiDerivU_of_weakTendsto`, `exists_WkpU_of_weakTendsto`: weak-derivative
  identities pass to weak `Lᵖ` limits, so component weak limits assemble to an element of
  `W^{1,p}(U)`; `weakTendsto_of_components`: weak convergence in `W^{1,p}(U)` from weak convergence
  of `u` and all `∂ᵢu` in `Lᵖ(U)`;
* `weakTendsto_toLp_of_weakTendsto`: weak convergence in `W^{k,p}(U)` passes to `Lᵖ(U)`;
* `exists_subseq_weakTendsto_W1p`: weak sequential compactness of bounded sets of `W^{1,p}(U)`,
  `U` bounded, `1 < p < ∞`;
* `tendsto_toLp_of_weakTendsto_of_compact`: under `CompactEmbeddingH1L2 U hU`, an `H¹`-bounded
  sequence converging weakly in `L²(U)` converges strongly there;
  `compactEmbeddingH1L2_of_hasSmoothBoundary`: Rellich–Kondrachov on bounded smooth domains.
Reference: `PDE/FunctionSpaces/SobolevSpace/W1pWeakCompactness.lean`, `WeakDerivCLM.lean`,
`WeakH1ToStrongL2.lean`, `TracePoincareCompactEmbedding.lean`, `RellichKondrachovC1Domain.lean`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Library

open WeakConv

namespace Sobolev

variable {d : ℕ+} {k : ℕ} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### `f ↦ ∂ˢf` as a continuous linear map -/

/-- If `n ≤ k`, then `WkpU.derivtoLp (f + g) n hn s` equals `WkpU.derivtoLp f n hn s +
WkpU.derivtoLp g n hn s`. -/
theorem WkpU.derivtoLp_add (f g : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU.derivtoLp (f + g) n hn s = WkpU.derivtoLp f n hn s + WkpU.derivtoLp g n hn s := by
  have h := WkpU.derivToLp_sub (f + g) g n hn s
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

/-- `f ↦ Dˢf ∈ Lᵖ(U)` as a linear map. -/
noncomputable def WkpU.derivtoLpₗ (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU d k p U hU →ₗ[ℝ] Lp ℝ p (μU d U) where
  toFun f := WkpU.derivtoLp f n hn s
  map_add' f g := WkpU.derivtoLp_add f g n hn s
  map_smul' c f := WkpU.derivtoLp_smul c f n hn s

/-- `f ↦ Dˢf ∈ Lᵖ(U)` as a continuous linear map of operator norm `≤ 1`. -/
noncomputable def WkpU.derivtoLpCLM (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU d k p U hU →L[ℝ] Lp ℝ p (μU d U) :=
  LinearMap.mkContinuous (WkpU.derivtoLpₗ n hn s) 1 fun f => by
    rw [one_mul]; exact WkpU.norm_derivtoLp_le f n hn s

/-- If `n ≤ k`, then `WkpU.derivtoLpCLM n hn s f` equals `WkpU.derivtoLp f n hn s`. -/
@[simp] theorem WkpU.derivtoLpCLM_apply (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d)
    (f : WkpU d k p U hU) :
    WkpU.derivtoLpCLM n hn s f = WkpU.derivtoLp f n hn s := rfl

/-! ### `L^p(U)` classes as `L¹_loc(U)` classes -/

/-- An `L^p(U)` class (`1 ≤ p`) as an `L¹_loc(U)` class. -/
def lpLocOfLp (g : Lp ℝ p (μU d U)) : Lp_locU d 1 U :=
  ⟨(g : (Fin d → ℝ) →ₘ[μU d U] ℝ), fun C hC hCU => by
    have h1 : MemLp (⇑g) p ((μU d U).restrict C) := (Lp.memLp g).restrict C
    unfold μU at h1
    rw [Measure.restrict_restrict hC.measurableSet, Set.inter_eq_left.mpr hCU] at h1
    haveI : IsFiniteMeasure (volume.restrict C) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
    exact h1.mono_exponent (Fact.out : 1 ≤ p)⟩

/-! ### Weak-derivative identities pass to weak limits -/

/-! ### From weak convergence of the components to weak convergence in `W^{1,p}(U)` -/

end Sobolev

end Library

end

namespace Library

section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}


end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Filter Topology Set Bornology
open scoped ENNReal InnerProductSpace
open GeneralizedDivergenceStandalone

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}


variable {m : ℕ}


end Sobolev

end

end Library
