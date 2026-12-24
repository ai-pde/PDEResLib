import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability
import Mathlib
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.RellichKondrachovC1
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.HigherOrderSobolev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.AffineDilation
import PDEResLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevEmbeddingApparatus

/-! ## L352: Sobolev–Slobodeckij spaces `W^{s,q}(U)` on open sets: the Slobodeckij seminorm, the `W^{s,q}` norm and convergence, fractional Rellich compactness on Lipschitz domains, concentrating bumps -/

/-!
# Sobolev–Slobodeckij spaces `W^{s,q}(U)`, `s ≥ 0` real

For an open `U ⊆ ℝᵈ`, a real order `s ≥ 0` with integer part `k = ⌊s⌋₊` and fractional part
`σ = Int.fract s ∈ [0, 1)`, and `1 ≤ q ≤ ∞`, `W^{s,q}(U)` consists of the `u ∈ W^{k,q}(U)` whose
top-order weak derivatives `Dᵗu` (`t : Fin k → Fin d`) have finite Slobodeckij seminorm

  `[g]_{σ,q,U} = ‖(x, y) ↦ (g x − g y) / |x − y|^{σ + d/q}‖_{L^q(U × U)}`

(`|x − y|` Euclidean; `1/∞ = 0`, so `q = ∞` gives the `σ`-Hölder seminorm). In particular
`Hˢ(U) = W^{s,2}(U)`.

* `Sobolev.slobENorm σ q U g` — the Slobodeckij seminorm of a function (in `ℝ≥0∞`);
* `Sobolev.WkpU.wsqENorm s u` — the `W^{s,q}(U)` norm `‖u‖_{W^{⌊s⌋,q}} + Σ_{|t| = ⌊s⌋} [Dᵗu]_{σ,q}`
  of `u ∈ W^{⌊s⌋,q}(U)` (no seminorm term for integer `s`); membership is `wsqENorm s u < ⊤`;
* `Sobolev.TendstoWsq s q U hU f g` — convergence `f j → g` in `W^{s,q}(U)` of plain functions;
* `Sobolev.WkpU.enorm_le_wsqENorm` — the inclusion `W^{s,q}(U) ⊆ W^{⌊s⌋,q}(U)` has norm `≤ 1`;
* `Sobolev.sobolev_exponent_iff` — the exponent bookkeeping of `H^t ⋐ W^{s,q}`;
* `Sobolev.exists_subseq_tendsto_of_slobENorm_le_of_hasLipschitzBoundary` — fractional
  Rellich–Kondrachov `W^{σ,2}(Ω) ⋐ L²(Ω)` on bounded Lipschitz domains, `σ > 0`, with its
  domain-independent core `FractionalRellich.totallyBounded_of_slobENorm_le`;
* `Sobolev.exists_subseq_tendsto_of_topComponent_slobENorm_le`, `Sobolev.fractionalRellich_two_add`
  — `W^{n+σ,2}(Ω) ⋐ Hⁿ(Ω)`, in particular `H^{2+ε}(Ω) ⋐ H²(Ω)`, `0 < ε < 1`;
* `Sobolev.slobENorm_congr_ae`, `slobENorm_const_mul`, `slobENorm_mono_set`,
  `slobENorm_comp_affMap_const`, `slobENorm_univ_lt_top_of_contDiff`, `slobENorm_pos_of_not_const` —
  a.e. congruence, homogeneity, monotonicity in the set, the dilation law, finiteness on `C¹_c`,
  positivity on non-constant continuous functions;
* `Sobolev.concBump`, `Sobolev.exists_wsqENorm_concBump_le`, `Sobolev.not_tendstoWsq_concBump` —
  the concentrating bumps `c^a η(c(x − x₀))`: uniformly bounded in `H^t` for `a = d/2 − t`, and
  never convergent in `W^{s,q}` when `a + s − d/q ≥ 0` (with the classical-derivative API
  `iterDerivAlong_concBump`, `componentToLp_ae_eq_iterDerivAlong`).

Reference: `PDE/FunctionSpaces/SobolevSpace/SlobodeckijDomain.lean`, `SlobodeckijBanach.lean`,
`FractionalRellichLipschitz.lean`, `FractionalEmbeddingSharpnessConcentration.lean`.
-/

noncomputable section

open MeasureTheory Filter Topology Set Bornology Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Library

namespace Sobolev

variable {d : ℕ+}

/-! ### The Slobodeckij seminorm and the `W^{s,q}` norm -/

/-- The **Slobodeckij seminorm** `[g]_{σ,q,U} = ‖(x, y) ↦ (g x − g y) / |x − y|^{σ + d/q}‖_{L^q(U × U)}`
of a function `g : ℝᵈ → ℝ` on `U`, as an extended real; for `q < ∞` this is
`(∫_U ∫_U |g x − g y|^q / |x − y|^{d + σq} dx dy)^{1/q}`, for `q = ∞` (`q.toReal = 0`, `d / 0 = 0`)
the `σ`-Hölder seminorm `ess sup |g x − g y| / |x − y|^σ`.
Encoding: a plain function `g` (callers pass `⇑(Dᵗu)` or a classical function), `|x − y|` the
Euclidean length `‖WithLp.toLp 2 (x − y)‖` of `Fin d → ℝ` written inline (the ambient sup norm
would give an equivalent seminorm, but the textbook kernel is Euclidean), and the product measure
`μU d U ⊗ μU d U`; on the diagonal the quotient is `0` by Lean's convention, a null set.
Reference: `Sobolev.slobENorm` (`PDE/FunctionSpaces/SobolevSpace/SlobodeckijDomain.lean`). -/
def slobENorm (σ : ℝ) (q : ℝ≥0∞) (U : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  PDEResLib.eLpNormWithoutMeasurability (fun z : (Fin d → ℝ) × (Fin d → ℝ) =>
      (g z.1 - g z.2) /
        ‖(WithLp.toLp 2 (z.1 - z.2) : EuclideanSpace ℝ (Fin d))‖ ^ (σ + (d : ℝ) / q.toReal))
    q ((μU d U).prod (μU d U))

variable {U : Set (Fin d → ℝ)} {hU : IsOpen U} {q : ℝ≥0∞}

/-- The **Sobolev–Slobodeckij norm** of `u ∈ W^{⌊s⌋₊,q}(U)`, as an extended real:
`‖u‖_{W^{s,q}(U)} = ‖u‖_{W^{⌊s⌋,q}(U)} + Σ_{t : Fin ⌊s⌋ → Fin d} [Dᵗu]_{s − ⌊s⌋, q, U}`, the
seminorm term being absent when `s` is an integer; `u ∈ W^{s,q}(U)` iff this is `< ⊤`.
Encoding: elements of `W^{s,q}(U)` are elements `u` of the Library's integer-order space
`WkpU d ⌊s⌋₊ q U hU` with finite norm (no new type: the inclusion into `W^{⌊s⌋,q}` is the identity,
and all integer-order API applies verbatim); `Dᵗu` is the top component
`WkpU.componentToLp u ⟨Fin.last ⌊s⌋₊, t⟩` (`u` itself when `⌊s⌋₊ = 0`), indexed by ordered tuples
as everywhere in the Library (each multi-index counted with multiplicity: an equivalent norm).
Reference: `Sobolev.WkpU.wsqENorm` (`PDE/FunctionSpaces/SobolevSpace/SlobodeckijDomain.lean`). -/
def WkpU.wsqENorm [Fact (1 ≤ q)] (s : ℝ) (u : WkpU d ⌊s⌋₊ q U hU) : ℝ≥0∞ :=
  ‖u‖ₑ + if Int.fract s = 0 then 0 else
    ∑ t : Fin ⌊s⌋₊ → Fin d,
      slobENorm (Int.fract s) q U (WkpU.componentToLp u ⟨Fin.last ⌊s⌋₊, t⟩)

/-- [tbnode: ref:096d237ff0156148b6b7e18a] **The inclusion `W^{s,q}(U) ↪ W^{⌊s⌋,q}(U)` has norm
`≤ 1`**: `‖u‖_{W^{⌊s⌋,q}(U)} ≤ ‖u‖_{W^{s,q}(U)}` for every `u ∈ W^{⌊s⌋₊,q}(U)`. In this encoding
(elements of `W^{s,q}(U)` are elements of `WkpU d ⌊s⌋₊ q U hU` with finite `wsqENorm`) the
reference's continuous linear inclusion `WsqU d s U hU →L[ℝ] WkpU d ⌊s⌋₊ 2 U hU` is the identity,
and its operator-norm bound is this inequality (every `q`, not only `q = 2`).
Reference: `Sobolev.WsqU.toHkCLM`
(`PDE/FunctionSpaces/SobolevSpace/SlobodeckijBanach.lean`, lines 270–271).
[uses: WkpU.wsqENorm] -/
theorem WkpU.enorm_le_wsqENorm [Fact (1 ≤ q)] (s : ℝ) (u : WkpU d ⌊s⌋₊ q U hU) :
    ‖u‖ₑ ≤ WkpU.wsqENorm s u :=
  le_self_add

/-! ### Fractional Rellich compactness `W^{σ,2}(U) ⋐ L²(U)` by averaged shifted mollifications -/

namespace FractionalRellich

section CompLp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
variable {β : Type*} [MetricSpace β] [MeasurableSpace β] [BorelSpace β] [CompactSpace β]

omit [CompactSpace β] in
/-- A bounded continuous function composed with a measurable map lies in `L²` of a finite
measure.
Reuse rationale: membership half of the composition map `compLp`.
Reference: `Sobolev.FractionalRellich.memLp_comp_of_measurable`
(`PDE/FunctionSpaces/SobolevSpace/FractionalRellichMollification.lean`). -/
theorem memLp_comp_of_measurable {ψ : α → β} (hψ : Measurable ψ) (F : β →ᵇ ℝ) :
    MemLp (fun x => F (ψ x)) 2 μ := by
  refine MemLp.of_bound (F.continuous.measurable.comp hψ).aestronglyMeasurable ‖F‖
    (ae_of_all _ fun x => ?_)
  exact F.norm_coe_le_norm (ψ x)

omit [CompactSpace β] in
/-- The composition map `(β →ᵇ ℝ) → L²(μ)`, `F ↦ F ∘ ψ`.
Reuse rationale: turns sup-norm compactness (Arzelà–Ascoli) into `L²` compactness.
Reference: `Sobolev.FractionalRellich.compLp`
(`PDE/FunctionSpaces/SobolevSpace/FractionalRellichMollification.lean`). -/
noncomputable def compLp {ψ : α → β} (hψ : Measurable ψ) (F : β →ᵇ ℝ) : Lp ℝ 2 μ :=
  (memLp_comp_of_measurable (μ := μ) hψ F).toLp _

omit [CompactSpace β] in
/-- The representative of `compLp`.
Reuse rationale: the defining property of `compLp`.
Reference: `Sobolev.FractionalRellich.coeFn_compLp`. -/
theorem coeFn_compLp {ψ : α → β} (hψ : Measurable ψ) (F : β →ᵇ ℝ) :
    (compLp (μ := μ) hψ F : α → ℝ) =ᵐ[μ] fun x => F (ψ x) :=
  (memLp_comp_of_measurable hψ F).coeFn_toLp

end CompLp

variable {d : ℕ+}

end FractionalRellich

/-! ### Fractional Rellich compactness on Lipschitz domains -/

open GeneralizedDivergenceStandalone

/-! ### Slobodeckij seminorm: congruence, scaling, finiteness, positivity -/

section SlobodeckijAPI

open Library.Sobolev.Affine

/-- **`[g]_{σ,q,U}` only depends on `g` a.e. on `U`.**
Reuse rationale: the basic well-definedness fact of the Slobodeckij seminorm on `Lᵖ` classes.
Reference: `Sobolev.slobENorm_congr_ae` (`PDE/FunctionSpaces/SobolevSpace/SlobodeckijScaling.lean`). -/
theorem slobENorm_congr_ae (σ : ℝ) (q : ℝ≥0∞) {U : Set (Fin d → ℝ)} {g g' : (Fin d → ℝ) → ℝ}
    (h : g =ᵐ[μU d U] g') : slobENorm σ q U g = slobENorm σ q U g' := by
  haveI : SFinite (μU d U) := by unfold μU; infer_instance
  unfold slobENorm
  refine PDEResLib.eLpNormWithoutMeasurability_congr_ae ?_
  set N : Set (Fin d → ℝ) := {x | g x ≠ g' x} with hNdef
  have hN : μU d U N = 0 := h
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun z hz => ?_) (measure_union_null (s := N ×ˢ univ)
    (t := univ ×ˢ N) ?_ ?_)
  · simp only [mem_union, mem_prod, mem_univ, and_true, true_and, hNdef, mem_setOf_eq]
    by_contra hcon
    simp only [not_or, not_not] at hcon
    apply hz
    simp only [hcon.1, hcon.2]
  · rw [Measure.prod_prod, hN, zero_mul]
  · rw [Measure.prod_prod, hN, mul_zero]

/-- **Homogeneity**: `[a g]_{σ,q,U} = |a| [g]_{σ,q,U}`.
Reuse rationale: basic seminorm property.
Reference: `Sobolev.slobENorm_const_smul`
(`PDE/FunctionSpaces/SobolevSpace/ConcentratingBumpSobolev.lean`). -/
theorem slobENorm_const_mul (σ : ℝ) (q : ℝ≥0∞) (U : Set (Fin d → ℝ)) (a : ℝ)
    (g : (Fin d → ℝ) → ℝ) :
    slobENorm σ q U (fun x => a * g x) = ‖a‖ₑ * slobENorm σ q U g := by
  unfold slobENorm
  have hker : (fun z : (Fin d → ℝ) × (Fin d → ℝ) => (a * g z.1 - a * g z.2) /
      ‖(WithLp.toLp 2 (z.1 - z.2) : EuclideanSpace ℝ (Fin d))‖ ^ (σ + (d : ℝ) / q.toReal)) =
      a • fun z : (Fin d → ℝ) × (Fin d → ℝ) => (g z.1 - g z.2) /
      ‖(WithLp.toLp 2 (z.1 - z.2) : EuclideanSpace ℝ (Fin d))‖ ^ (σ + (d : ℝ) / q.toReal) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, mul_div_assoc]
  rw [hker, PDEResLib.eLpNormWithoutMeasurability_const_smul]

end SlobodeckijAPI

/-! ### Concentrating bumps -/

end Sobolev

end Library

namespace Library


section
open MeasureTheory Set Bornology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {q : ℝ≥0∞}

/-- **Homogeneity of the Sobolev–Slobodeckij norm**: `‖c u‖_{W^{s,q}(U)} = |c| ‖u‖_{W^{s,q}(U)}`.
Reuse rationale: the basic norm property of `W^{s,q}`; it closes `W^{s,q}` (finite `wsqENorm`)
under scalar multiplication, in particular under `u ↦ −u` (data sign conventions of weak
formulations).
[uses: Library.Sobolev.WkpU.wsqENorm, Library.Sobolev.slobENorm_const_mul,
Library.Sobolev.slobENorm_congr_ae, Library.WkpU.toLp_smul, Library.Sobolev.WkpU.derivtoLp_smul] -/
theorem WkpU.wsqENorm_smul [Fact (1 ≤ q)] (s : ℝ) (c : ℝ) (u : WkpU d ⌊s⌋₊ q U hU) :
    WkpU.wsqENorm s (c • u) = ‖c‖ₑ * WkpU.wsqENorm s u := by
  have hn : ‖c • u‖ₑ = ‖c‖ₑ * ‖u‖ₑ := by
    have h : WkpUNorm ⌊s⌋₊ q (c • u) = |c| * WkpUNorm ⌊s⌋₊ q u := WkpUNorm_smul (Fact.out) c u
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs,
      ← ENNReal.ofReal_mul (abs_nonneg c)]
    exact congrArg ENNReal.ofReal h
  have hc : ∀ x, WkpU.componentToLp (c • u) x = c • WkpU.componentToLp u x := by
    rintro ⟨⟨_ | n, hn⟩, t⟩
    · exact WkpU.toLp_smul c u
    · exact WkpU.derivtoLp_smul c u ⟨n + 1, Nat.succ_pos n⟩ (Nat.lt_succ_iff.mp hn) t
  unfold WkpU.wsqENorm
  rw [hn]
  split_ifs with h
  · rw [add_zero, add_zero]
  · rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hc, ← slobENorm_const_mul]
    exact slobENorm_congr_ae _ _ (Lp.coeFn_smul c _)

end Sobolev

namespace Sobolev.DomainEN

open GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN

end

end Library

namespace Library


open MeasureTheory
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### Iterated lower-order inclusions -/

/-! ### The Laplacian element -/

end Sobolev

end Library

namespace Library


section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal


end

end Library
