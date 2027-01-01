import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Basic

/-!
# Abstract linear evolution problems: the setting

The setting of the duality (Lions) existence theory for a linear evolution equation

  `∂ₜ u + S u + B(t) u = F`,   `u(0) = u₀`,

on `(0, T)`, posed variationally in three real Hilbert spaces with continuous inclusions

  `V ↪ W ↪ H`

(`H` the pivot or energy space, `W` the dissipation space, `V` a smaller space on which the
regularized problem is solved). The operators are given by bilinear forms (no operator domains):

* a **quasi-skew form** `σ : V × H → ℝ`, bounded, with `|σ(v, v)| ≤ C_σ ‖v‖²_H` on `V`
  (exact skewness `σ(v, v) = 0` is the case `C_σ = 0`, `abs_apply_self_le_zero_of_skew`;
  `S` is the conservative part, e.g. a transport operator, up to a lower order error);
* a **Gårding form** `b(t) : W × V → ℝ`, `‖b(t)‖ ≤ M(t)`, `M ∈ L²(0, T)`, with the Gårding
  inequality `b(t; v, v) ≥ c ‖v‖²_W − a(t) ‖v‖²_H` for `v ∈ V`, `c > 0`, `0 ≤ a ∈ L¹(0, T)`.

The first argument of `b(t)` is the solution slot (in `W`), the second the test slot (in `V`).

Tests are `C¹` functions `h : ℝ → V` vanishing on `[T, ∞)` (`backwardTests`). A **weak solution**
`u : (0, T) → W` with initial value `u₀ ∈ H` and source `F ∈ L²(0, T; W')` satisfies, for every
test `h`,

  `∫₀ᵀ (−⟪u, ∂ₜ h⟫_H − σ(h, u) + b(t; u, h)) dt = ⟪u₀, h(0)⟫_H + ∫₀ᵀ ⟨F, h⟩ dt`

(the operator `S` enters through the transpose of `σ`, `⟨S u, h⟩ = −σ(h, u)`, defined for
`u ∈ H`). The
**regularized** problem adds `κ r(u, h)` for a bounded form `r` on `V` coercive modulo `H`, with
solution `u : (0, T) → V`.

## Main definitions

* `PDEResLib.LinearEvolutionData`: the spaces, the inclusions, the horizon `T` and the two forms
  with their hypotheses.
* `PDEResLib.TimeDependent.backwardTests V T`: the test space.
* `LinearEvolutionData.IsWeakSolution`, `LinearEvolutionData.IsViscousWeakSolution`.
* `LinearEvolutionData.adjointDual h t ∈ W'`, `LinearEvolutionData.viscousAdjointDual κ r h t ∈ V'`:
  the pointwise images of a test under the adjoint operator.
* `PDEResLib.TimeDependent.l2Rep μ g ∈ L²(μ; E)`: the Riesz representative of `g ∈ L²(μ; E')`,
  with `⟪u, l2Rep μ g⟫ = ∫ g t (u t) dμ` (`TimeDependent.inner_l2Rep`).

## Main results

* `PDEResLib.TimeDependent.memLp_clm_apply`, `PDEResLib.TimeDependent.memLp_flip_apply`: Hölder's
  inequality for `t ↦ B(t) u(t)` and `t ↦ B(t)(·, u(t))`.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace PDEResLib

namespace TimeDependent

/-! ### The Riesz representative of an `L²` family of functionals -/

section Apply

variable {α E F G : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]

/-- `t ↦ B(t) u(t)` is in `Lʳ(μ; F)` for `B ∈ Lᵖ(μ; E →L[ℝ] F)` and `u ∈ L^q(μ; E)`, if
`1/r = 1/p + 1/q`. -/
theorem memLp_clm_apply {B : α → E →L[ℝ] F} {u : α → E} (hB : MemLp B p μ) (hu : MemLp u q μ) :
    MemLp (fun t ↦ B t (u t)) r μ :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).memLp_of_bilin r hB hu

/-- `t ↦ B(t)(·, u(t))` is in `Lʳ(μ; E →L[ℝ] G)` for `B ∈ Lᵖ(μ; E →L[ℝ] F →L[ℝ] G)` and
`u ∈ L^q(μ; F)`, if `1/r = 1/p + 1/q`. -/
theorem memLp_flip_apply {B : α → E →L[ℝ] F →L[ℝ] G} {u : α → F} (hB : MemLp B p μ)
    (hu : MemLp u q μ) : MemLp (fun t ↦ (B t).flip (u t)) r μ := by
  have h : MemLp (fun t ↦ (B t).flip) p μ :=
    MemLp.of_le (E := F →L[ℝ] E →L[ℝ] G) (F := E →L[ℝ] F →L[ℝ] G) hB
      ((ContinuousLinearMap.flipₗᵢ ℝ E F G).continuous.comp_aestronglyMeasurable
        hB.aestronglyMeasurable) (Eventually.of_forall fun t ↦ (B t).opNorm_flip.le)
  exact memLp_clm_apply h hu

end Apply

section L2Rep

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

variable (μ) in
/-- The **Riesz representative** in `L²(μ; E)` of a family `g ∈ L²(μ; E')` of functionals:
`t ↦ (toDual ℝ E)⁻¹ (g t)` (and `0` if `g ∉ L²`). It satisfies
`⟪u, l2Rep μ g⟫ = ∫ g t (u t) dμ` (`inner_l2Rep`). -/
def l2Rep (g : α → StrongDual ℝ E) : Lp E 2 μ :=
  open Classical in
  if hg : MemLp g 2 μ then
    (MemLp.linearIsometryEquiv_comp (InnerProductSpace.toDual ℝ E).symm hg).toLp _
  else 0

/-- `l2Rep μ g` is a.e. the pointwise Riesz representative of `g`. -/
theorem l2Rep_ae_eq {g : α → StrongDual ℝ E} (hg : MemLp g 2 μ) :
    l2Rep μ g =ᵐ[μ] fun t ↦ (InnerProductSpace.toDual ℝ E).symm (g t) := by
  simpa [l2Rep, dite_eq_left hg] using MemLp.coeFn_toLp _

/-- `⟪u, l2Rep μ g⟫ = ∫ g t (u t) dμ`. -/
theorem inner_l2Rep {g : α → StrongDual ℝ E} (hg : MemLp g 2 μ) (u : Lp E 2 μ) :
    ⟪u, l2Rep μ g⟫ = ∫ t, g t (u t) ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [l2Rep_ae_eq hg] with t ht
  rw [ht, real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- `‖l2Rep μ g‖ = ‖g‖_{L²(μ; E')}`. -/
theorem norm_l2Rep {g : α → StrongDual ℝ E} (hg : MemLp g 2 μ) :
    ‖l2Rep μ g‖ = (eLpNorm g 2 μ).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (l2Rep_ae_eq hg)]
  congr 1
  exact eLpNorm_congr_norm_ae
    (MemLp.linearIsometryEquiv_comp (InnerProductSpace.toDual ℝ E).symm hg).aestronglyMeasurable
    hg.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ LinearIsometryEquiv.norm_map _ _)

omit [CompleteSpace E] in
/-- `‖u‖²_{L²(μ; E)} = ∫ ‖u t‖² dμ`. -/
theorem norm_sq_eq_integral_norm_sq (u : Lp E 2 μ) : ‖u‖ ^ 2 = ∫ t, ‖u t‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ real_inner_self_eq_norm_sq _)

/-- `‖l2Rep μ g‖² = ∫ ‖g t‖² dμ`. -/
theorem norm_l2Rep_sq {g : α → StrongDual ℝ E} (hg : MemLp g 2 μ) :
    ‖l2Rep μ g‖ ^ 2 = ∫ t, ‖g t‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_integral_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [l2Rep_ae_eq hg] with t ht
  rw [ht, LinearIsometryEquiv.norm_map]

/-- The pairing `t ↦ g t (u t)` of `g ∈ L²(μ; E')` and `u ∈ L²(μ; E)` is integrable. -/
theorem integrable_apply_of_memLp {g : α → StrongDual ℝ E} (hg : MemLp g 2 μ) (u : Lp E 2 μ) :
    Integrable (fun t ↦ g t (u t)) μ := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u (l2Rep μ g)).congr ?_
  filter_upwards [l2Rep_ae_eq hg] with t ht
  rw [ht, real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- `l2Rep` is additive on `L²(μ; E')`. -/
theorem l2Rep_add {g₁ g₂ : α → StrongDual ℝ E} (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) :
    l2Rep μ (g₁ + g₂) = l2Rep μ g₁ + l2Rep μ g₂ := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [l2Rep_ae_eq (MemLp.add (ε := StrongDual ℝ E) hg₁ hg₂), l2Rep_ae_eq hg₁,
    l2Rep_ae_eq hg₂, Lp.coeFn_add (l2Rep μ g₁) (l2Rep μ g₂)] with t h h₁ h₂ h₃
  rw [h, h₃]
  simp only [Pi.add_apply]
  rw [h₁, h₂, map_add]

/-- `l2Rep` is homogeneous on `L²(μ; E')`. -/
theorem l2Rep_smul {g : α → StrongDual ℝ E} (hg : MemLp g 2 μ) (c : ℝ) :
    l2Rep μ (c • g) = c • l2Rep μ g := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [l2Rep_ae_eq (MemLp.const_smul (F := StrongDual ℝ E) hg c), l2Rep_ae_eq hg,
    Lp.coeFn_smul c (l2Rep μ g)] with t h h₁ h₂
  rw [h, h₂]
  simp only [Pi.smul_apply]
  rw [h₁, map_smulₛₗ]
  simp

end L2Rep

/-! ### Tests -/

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **backward tests** on `[0, T]`: `C¹` functions `h : ℝ → V` vanishing on `[T, ∞)`. -/
def backwardTests (T : ℝ) : Submodule ℝ (ℝ → V) where
  carrier := {h | ContDiff ℝ 1 h ∧ ∀ t, T ≤ t → h t = 0}
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1, fun t ht ↦ by simp [hf.2 t ht, hg.2 t ht]⟩
  zero_mem' := ⟨contDiff_const, fun _ _ ↦ rfl⟩
  smul_mem' := fun c _ hf ↦ ⟨hf.1.const_smul c, fun t ht ↦ by simp [hf.2 t ht]⟩

variable {V} {T : ℝ}

/-- Membership in the backward tests. -/
theorem mem_backwardTests {h : ℝ → V} :
    h ∈ backwardTests V T ↔ ContDiff ℝ 1 h ∧ ∀ t, T ≤ t → h t = 0 :=
  Iff.rfl

/-- A backward test is differentiable. -/
theorem differentiable_of_mem_backwardTests {h : ℝ → V} (hh : h ∈ backwardTests V T) :
    Differentiable ℝ h :=
  (contDiff_one_iff_deriv.1 hh.1).1

/-- The derivative of a backward test is continuous. -/
theorem continuous_deriv_of_mem_backwardTests {h : ℝ → V} (hh : h ∈ backwardTests V T) :
    Continuous (deriv h) :=
  (contDiff_one_iff_deriv.1 hh.1).2

/-- The derivative of a sum of backward tests. -/
theorem deriv_add_of_mem_backwardTests {h₁ h₂ : ℝ → V} (hh₁ : h₁ ∈ backwardTests V T)
    (hh₂ : h₂ ∈ backwardTests V T) (t : ℝ) :
    deriv (h₁ + h₂) t = deriv h₁ t + deriv h₂ t :=
  deriv_add (differentiable_of_mem_backwardTests hh₁ t)
    (differentiable_of_mem_backwardTests hh₂ t)

/-- The derivative of a multiple of a backward test. -/
theorem deriv_smul_of_mem_backwardTests {h : ℝ → V} (hh : h ∈ backwardTests V T) (c : ℝ)
    (t : ℝ) : deriv (c • h) t = c • deriv h t :=
  deriv_const_smul c (differentiable_of_mem_backwardTests hh t)

end TimeDependent

open TimeDependent

/-- An **exactly skew** form, `σ(v, v) = 0`, is quasi-skew with constant `0`: use `skewConst := 0`
in `LinearEvolutionData`. -/
theorem abs_apply_self_le_zero_of_skew {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {σ : V →L[ℝ] H →L[ℝ] ℝ} {ι : V →L[ℝ] H}
    (hσ : ∀ v, σ v (ι v) = 0) (v : V) : |σ v (ι v)| ≤ 0 * ‖ι v‖ ^ 2 := by
  simp [hσ]

/-- **Data of an abstract linear evolution problem** `∂ₜ u + S u + B(t) u = F` on `(0, T)`, in
real Hilbert spaces `V ↪ W ↪ H`: the inclusions (with `V → H` injective with dense range), a
bounded quasi-skew form `σ` on `V × H` (`|σ(v, v)| ≤ C_σ ‖v‖²_H`) and a Gårding form `b(t)` on
`W × V`, square integrable in `t`, satisfying `b(t; v, v) ≥ c ‖v‖²_W − a(t) ‖v‖²_H`. (Model
case: a linear kinetic equation, `σ` the transport, `b(t)` the linearized collision operator.) -/
structure LinearEvolutionData (V W H : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] where
  /-- The time horizon. -/
  T : ℝ
  /-- The time horizon is positive. -/
  T_pos : 0 < T
  /-- The inclusion `V → W`. -/
  incVW : V →L[ℝ] W
  /-- The inclusion `W → H`. -/
  incWH : W →L[ℝ] H
  /-- The inclusion `V → H` is injective. -/
  injective : Function.Injective (incWH ∘L incVW)
  /-- The inclusion `V → H` has dense range. -/
  denseRange : DenseRange (incWH ∘L incVW)
  /-- The quasi-skew form `σ : V × H → ℝ`. -/
  skewForm : V →L[ℝ] H →L[ℝ] ℝ
  /-- The constant `C_σ` in the quasi-skewness bound `|σ(v, v)| ≤ C_σ ‖v‖²_H`. -/
  skewConst : ℝ
  /-- The quasi-skewness constant is nonnegative. -/
  skewConst_nonneg : 0 ≤ skewConst
  /-- The form `σ` is quasi-skew. -/
  abs_skewForm_self_le : ∀ v,
    |skewForm v (incWH (incVW v))| ≤ skewConst * ‖incWH (incVW v)‖ ^ 2
  /-- The Gårding form `b(t) : W × V → ℝ` (solution slot first, test slot second). -/
  gardingForm : ℝ → W →L[ℝ] V →L[ℝ] ℝ
  /-- The Gårding form is square integrable in time. -/
  memLp_gardingForm : MemLp gardingForm 2 (volume.restrict (Ioo 0 T))
  /-- The coercivity constant `c` of the Gårding inequality. -/
  gardingConst : ℝ
  /-- The coercivity constant is positive. -/
  gardingConst_pos : 0 < gardingConst
  /-- The coefficient `a(t)` of the Gårding inequality. -/
  gardingCoeff : ℝ → ℝ
  /-- The coefficient `a` is integrable in time. -/
  integrableOn_gardingCoeff : IntegrableOn gardingCoeff (Ioo 0 T)
  /-- The coefficient `a` is nonnegative. -/
  gardingCoeff_nonneg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ gardingCoeff t
  /-- The Gårding inequality `b(t; v, v) ≥ c ‖v‖²_W − a(t) ‖v‖²_H`. -/
  garding : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V,
    gardingConst * ‖incVW v‖ ^ 2 - gardingCoeff t * ‖incWH (incVW v)‖ ^ 2 ≤
      gardingForm t (incVW v) v

namespace LinearEvolutionData

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : LinearEvolutionData V W H)

/-- The inclusion `V → H`. -/
def ι : V →L[ℝ] H :=
  P.incWH ∘L P.incVW

/-- `ι = incWH ∘ incVW`. -/
theorem ι_apply (v : V) : P.ι v = P.incWH (P.incVW v) :=
  rfl

/-- The Gelfand triple `V ⊂ H ⊂ V'`. -/
def gelfand : GelfandTriple V H :=
  ⟨P.ι, P.injective, P.denseRange⟩

/-- The embedding of the Gelfand triple is `ι`. -/
@[simp]
theorem gelfand_ι : P.gelfand.ι = P.ι :=
  rfl

/-- The time measure `dt` on `(0, T)`. -/
abbrev μ : Measure ℝ :=
  volume.restrict (Ioo 0 P.T)

/-- The time measure on `(0, T)` is finite. -/
instance : IsFiniteMeasure P.μ :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

/-- The quasi-skewness bound, `|σ(v, v)| ≤ C_σ ‖v‖²_H`, in terms of `ι = incWH ∘ incVW`. -/
theorem abs_skewForm_ι_self_le (v : V) :
    |P.skewForm v (P.ι v)| ≤ P.skewConst * ‖P.ι v‖ ^ 2 :=
  P.abs_skewForm_self_le v

/-- The **adjoint image** of a test `h` at time `t`, as a functional on the solution space `W`:
`w ↦ −⟪w, ∂ₜ h(t)⟫_H − σ(h(t), w) + b(t; w, h(t))`. -/
def adjointDual (h : ℝ → V) (t : ℝ) : StrongDual ℝ W :=
  -((innerSL ℝ (P.ι (deriv h t))).comp P.incWH) - (P.skewForm (h t)).comp P.incWH +
    (P.gardingForm t).flip (h t)

/-- Evaluation of the adjoint image of a test. -/
theorem adjointDual_apply (h : ℝ → V) (t : ℝ) (w : W) :
    P.adjointDual h t w = -⟪P.incWH w, P.ι (deriv h t)⟫ - P.skewForm (h t) (P.incWH w) +
      P.gardingForm t w (h t) := by
  simp [adjointDual, real_inner_comm]

/-- The **adjoint image of the regularized problem** at time `t`, as a functional on `V`:
`v ↦ (adjointDual h t) v + κ r(v, h(t))`. -/
def viscousAdjointDual (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) (h : ℝ → V) (t : ℝ) : StrongDual ℝ V :=
  (P.adjointDual h t).comp P.incVW + κ • r.flip (h t)

/-- Evaluation of the adjoint image of a test for the regularized problem. -/
theorem viscousAdjointDual_apply (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) (h : ℝ → V) (t : ℝ) (v : V) :
    P.viscousAdjointDual κ r h t v = -⟪P.ι v, P.ι (deriv h t)⟫ - P.skewForm (h t) (P.ι v) +
      P.gardingForm t (P.incVW v) (h t) + κ * r v (h t) := by
  simp [viscousAdjointDual, adjointDual_apply, ι_apply]

/-- The **data functional** `h ↦ ⟪u₀, h(0)⟫_H + ∫₀ᵀ ⟨F, h⟩`. -/
def dataFunctional (u₀ : H) (F : ℝ → StrongDual ℝ W) (h : ℝ → V) : ℝ :=
  ⟪u₀, P.ι (h 0)⟫ + ∫ t in Ioo 0 P.T, F t (P.incVW (h t))

/-- **Weak solution** of `∂ₜ u + S u + B(t) u = F`, `u(0) = u₀`: for every backward test `h`,
`∫₀ᵀ (−⟪u, ∂ₜ h⟫_H − σ(h, u) + b(t; u, h)) = ⟪u₀, h(0)⟫_H + ∫₀ᵀ ⟨F, h⟩`. -/
def IsWeakSolution (u₀ : H) (F : ℝ → StrongDual ℝ W) (u : ℝ → W) : Prop :=
  ∀ h ∈ backwardTests V P.T,
    ∫ t in Ioo 0 P.T, (-⟪P.incWH (u t), P.ι (deriv h t)⟫ - P.skewForm (h t) (P.incWH (u t)) +
      P.gardingForm t (u t) (h t)) = P.dataFunctional u₀ F h

/-- **Weak solution of the regularized problem** `∂ₜ u + S u + B(t) u + κ R u = F`,
`u(0) = u₀`, with `R` given by the form `r` on `V`: for every backward test `h`,
`∫₀ᵀ (−⟪u, ∂ₜ h⟫_H − σ(h, u) + b(t; u, h) + κ r(u, h)) = ⟪u₀, h(0)⟫_H + ∫₀ᵀ ⟨F, h⟩`. -/
def IsViscousWeakSolution (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) (u₀ : H) (F : ℝ → StrongDual ℝ W)
    (u : ℝ → V) : Prop :=
  ∀ h ∈ backwardTests V P.T,
    ∫ t in Ioo 0 P.T, (-⟪P.ι (u t), P.ι (deriv h t)⟫ - P.skewForm (h t) (P.ι (u t)) +
      P.gardingForm t (P.incVW (u t)) (h t) + κ * r (u t) (h t)) = P.dataFunctional u₀ F h

end LinearEvolutionData

end PDEResLib
