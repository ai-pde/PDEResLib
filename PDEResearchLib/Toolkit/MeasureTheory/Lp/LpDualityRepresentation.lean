import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.LpDuality

/-!
# Duality of `L^p` spaces: every functional on `L^p` is an `L^q` pairing

For a finite measure `μ`, `1 < p < ∞` and `1/p + 1/q = 1`, every bounded linear functional
`Λ : L^p(μ) → ℝ` is of the form `Λ f = ∫ f g dμ` for a (unique) `g ∈ L^q(μ)` (Riesz
representation for `L^p`, Evans Appendix D / Brezis Theorem 4.11). The proof is the classical
Radon–Nikodym argument:

* `s ↦ Λ(1_s)` is a signed measure (`functionalMeasure`), absolutely continuous w.r.t. `μ`;
* its Radon–Nikodym derivative `g` (`repFun`) satisfies `Λ(1_s) = ∫_s g` for every measurable `s`,
  hence `Λ f = ∫ f g` for all bounded measurable `f` (`apply_eq_integral_of_bounded`);
* the **duality bound** `‖g‖_{L^q} ≤ ‖Λ‖` follows by testing against the bounded functions
  `sign(g)·min(|g|,N)^{q−1}` (`eLpNorm_le_of_forall_integral_mul_le`), so `g ∈ L^q`;
* density of bounded functions in `L^p` gives `Λ f = ∫ f g` for all `f ∈ L^p`
  (`apply_eq_integral`, `exists_Lq_rep`).

The duality-norm lemma `eLpNorm_le_of_forall_integral_mul_le` is independent of `Λ` and reusable:
an integrable `g` with `|∫ f g| ≤ C ‖f‖_{L^p}` for all bounded measurable `f` lies in `L^q` with
`‖g‖_{L^q} ≤ C`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LpDuality

variable {α : Type*}

/-! ### The duality-norm lemma -/


section DualityNorm

variable [MeasurableSpace α] {μ : Measure α}

end DualityNorm

/-! ### The signed measure `s ↦ Λ(1_s)` of a functional on `L^p` -/

section FunctionalMeasure

variable [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `L^p(μ)` class of the indicator function of a measurable set (`μ` finite). -/
def indLp (μ : Measure α) [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] {s : Set α}
    (hs : MeasurableSet s) : Lp ℝ p μ :=
  toolkit_unfold% (_root_.Library.LpDuality.indLp μ p hs)

variable (Λ : Lp ℝ p μ →L[ℝ] ℝ)

open scoped Classical in
/-- The set function `s ↦ Λ(1_s)` (and `0` on non-measurable sets). -/
def functionalSetFun (s : Set α) : ℝ :=
  toolkit_unfold% (@_root_.Library.LpDuality.functionalSetFun α _ μ _ p _ Λ s)

end FunctionalMeasure

/-! ### The Radon–Nikodym representative and the representation theorem -/

section Representation

variable [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The pairing `f ↦ ∫ f g` with a fixed `g ∈ L^q` as a bounded linear functional on `L^p`. -/
def pairingCLM {q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q] (g : Lp ℝ q μ) :
    Lp ℝ p μ →L[ℝ] ℝ :=
  toolkit_unfold% (_root_.Library.LpDuality.pairingCLM g)

omit [IsFiniteMeasure μ] in
theorem pairingCLM_apply {q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q] (g : Lp ℝ q μ)
    (f : Lp ℝ p μ) : pairingCLM g f = ∫ x, f x * g x ∂μ := by
  unfold pairingCLM
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  simp [ContinuousLinearMap.mul_apply']

variable (hpt : p ≠ ⊤) (Λ : Lp ℝ p μ →L[ℝ] ℝ)
include hpt Λ

/-- The representing function of `Λ`: the Radon–Nikodym derivative of `s ↦ Λ(1_s)`. -/
def repFun : α → ℝ :=
  toolkit_unfold% (@_root_.Library.LpDuality.repFun α _ μ _ p _ hpt Λ)

/-- The representing element `g ∈ L^q` of `Λ`. -/
def rep {q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp1 : 1 < p) : Lp ℝ q μ :=
  toolkit_unfold% (@_root_.Library.LpDuality.rep α _ μ _ p _ hpt Λ q _ hp1)

end Representation

end LpDuality

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  LpDuality.functionalSetFun.congr_simp
  LpDuality.indLp.congr_simp
  LpDuality.indLp.eq_1
  LpDuality.pairingCLM.congr_simp
  LpDuality.rep.congr_simp
  LpDuality.rep.eq_1
  LpDuality.repFun.congr_simp
