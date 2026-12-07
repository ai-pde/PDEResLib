import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Contrib.B1.EllipticRegularity
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.Sequences

namespace GraduateBatchB1
open _root_.Library

/-!
# Linear parabolic equations in divergence form: weak time derivatives, weak solutions,
# and improved regularity (Evans §7.1)

Adapted from the reference PDE snapshot:
`PDE/Methods/Galerkin/Parabolic/{WeakFormulation,HilbertWeakTimeDerivative,WeakTimeDerivativeLimit}.lean`,
`PDE/Regularity/Parabolic/{ImprovedRegularityDivergenceForm,ImprovedRegularityH2Lift,
ImprovedRegularitySmoothDomainsProof,ImprovedRegularitySpectralDomainBound,SpectralGalerkinLimit}.lean`.

Encoding decisions (frozen): a time-dependent function is an element of a Mathlib Bochner space
`Lp E p (volume.restrict (Icc 0 T))` (`L2TH10U`, `L2TH10U_dual`, `L2TL2`, `LinfTL2`); weak time
derivatives are tested against `C¹` bumps compactly supported in `(0,T)` (`IsTimeTestFn`) and
spatial test vectors; the initial value is read off from the `C([0,T];L²)` representative
(`HasInitialValue`).
Porting note for provers: every sorry-bodied statement tagged `[tbnode: …]` cites the reference
declaration it adapts; that declaration has a complete proof in the cited file of the reference
snapshot (`../archon_harness/reference_data/source/PDE/…`).  Port it, copying the reference proof
and whatever reference dependencies it needs into `Contrib/B1/` under `namespace Library`.
-/

namespace Library
open _root_.Library

/-! ## L11: Weak time derivatives, parabolic weak solutions, improved regularity -/

section
-- Adapted from reference `PDE/Methods/Galerkin/Parabolic/WeakFormulation.lean` (selected declarations)
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable (P : ParabolicCoeffs d)
/-- Admissible time test function: `C¹`, compactly supported inside the open interval `(0,T)`. -/
def IsTimeTestFn (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioo 0 T

/-- `w` is the **weak time derivative** of `u` in the Gelfand triple `H¹₀ ⊂ L² ⊂ H⁻¹`: for every
`H¹₀` test vector `v` and every admissible time bump `φ`, integration by parts holds,
`∫₀ᵀ φ'(t)·⟨u(t),v⟩ dt = −∫₀ᵀ φ(t)·⟨w(t),v⟩ dt`. -/
def IsWeakTimeDeriv (T : ℝ)
    (u : L2TH10U d U hU T) (w : L2TH10U_dual d U hU T) : Prop :=
  ∀ (v : H1U0 d U hU) (φ : ℝ → ℝ), IsTimeTestFn T φ →
    (∫ t in Set.Icc (0:ℝ) T, deriv φ t * ((H1U0_inclusion_Hinv (u t)) v))
      = - ∫ t in Set.Icc (0:ℝ) T, φ t * ((w t) v)
end

section
-- Adapted from reference `PDE/Methods/Galerkin/Parabolic/HilbertWeakTimeDerivative.lean` (selected declarations)
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace HilbertBochner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}
/-- **Weak time derivative in `L²(0,T;H)`.** `f' ∈ L²(0,T;H)` is the weak time derivative of
`f ∈ L²(0,T;H)` when `∫₀ᵀ φ'(t) ⟪f(t), v⟫ dt = −∫₀ᵀ φ(t) ⟪f'(t), v⟫ dt` for every `v ∈ H` and
every `φ ∈ C¹_c((0,T))`; i.e. `f ∈ H¹(0,T;H)` with derivative `f'`. -/
def IsWeakTimeDerivHilbert (T : ℝ) (f f' : Lp H 2 (volume.restrict (Icc (0:ℝ) T))) : Prop :=
  ∀ (v : H) (φ : ℝ → ℝ), IsTimeTestFn T φ →
    ∫ t in Icc (0:ℝ) T, deriv φ t * ⟪f t, v⟫_ℝ = - ∫ t in Icc (0:ℝ) T, φ t * ⟪f' t, v⟫_ℝ

end HilbertBochner
end

section
-- Adapted from reference `PDE/Methods/Galerkin/Parabolic/WeakTimeDerivativeLimit.lean` (selected declarations)
open MeasureTheory Filter Topology
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/GelfandTriple.lean`
open MeasureTheory ENNReal Filter Topology
/-- The `L² → H⁻¹` inclusion evaluates by the `L²` inner product.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GelfandTriple.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp] lemma L2ToHinv_apply {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) (v : H1U0 d U hU) :
    L2ToHinv (hU := hU) f v = inner ℝ f (WkpU.toLp v.val) := rfl

/-- The unbundled `H¹₀ → H⁻¹` inclusion evaluates by the `L²` pairing.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GelfandTriple.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp] lemma H1U0_to_Hinv_apply {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u v : H1U0 d U hU) :
    H1U0_to_Hinv u v = inner ℝ (WkpU.toLp u.val) (WkpU.toLp v.val) := rfl

/-- The bundled `H¹₀ → H⁻¹` inclusion evaluates by the `L²` pairing.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/GelfandTriple.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp] lemma H1U0_inclusion_Hinv_apply {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (a b : H1U0 d U hU) :
    (H1U0_inclusion_Hinv a) b = inner ℝ (WkpU.toLp a.val) (WkpU.toLp b.val) := rfl

end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/WeakLimits.lean`
open MeasureTheory ENNReal Filter Topology NNReal
/-- Reuse rationale: ported reference infrastructure (`PDE/Background/FunctionalAnalysis/WeakLimits.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma clm_tendsto_of_tendsto_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Λ : E →L[ℝ] ℝ) {xseq : ℕ → E} {x : E}
    (hweak : ∀ ψ : E, Tendsto (fun n => inner ℝ (xseq n) ψ) atTop (𝓝 (inner ℝ x ψ))) :
    Tendsto (fun n => Λ (xseq n)) atTop (𝓝 (Λ x)) := by
  set ψ : E := LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E) Λ with hψ
  have hΛ : ∀ y : E, Λ y = inner ℝ y ψ := by
    intro y
    rw [hψ, real_inner_comm]
    exact Eq.symm InnerProductSpace.toDual_symm_apply
  simp_rw [hΛ]
  exact hweak ψ

/-- Finiteness of the restricted time measure on `[0,T]`.
Reuse rationale: ported reference infrastructure (`PDE/Background/FunctionalAnalysis/WeakLimits.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
instance isFiniteMeasure_restrict_Icc {T : ℝ} :
    IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) T)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩

end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/LimitPassage.lean`
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The bilinear form `parabilinform (P)(u) ·`, as a **continuous linear functional** on `H¹₀`
in its second argument (linear by `parabilinform_add_right`/`_smul_right`, bounded by
`parabilinform_bound`).  Used to build the defect functional in the density argument.
Reuse rationale: ported reference infrastructure (`PDE/Methods/Galerkin/Parabolic/LimitPassage.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def parabilinform_clm {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (P : ParabolicCoeffs d) {M : ℝ} (hP_bdd : P.IsBounded M) (u : H1U0 d U hU) :
    H1U0 d U hU →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => parabilinform P u v
      map_add' := parabilinform_add_right (P := P) hP_bdd u
      map_smul' := fun k v => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact parabilinform_smul_right (P := P) k u v }
    (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖u‖)
    (fun v => by
      rw [Real.norm_eq_abs]
      exact parabilinform_bound (P := P) M hP_bdd u v)

/-- Reuse rationale: ported reference infrastructure (`PDE/Methods/Galerkin/Parabolic/LimitPassage.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp] lemma parabilinform_clm_apply {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (P : ParabolicCoeffs d) {M : ℝ} (hP_bdd : P.IsBounded M) (u v : H1U0 d U hU) :
    parabilinform_clm P hP_bdd u v = parabilinform P u v := rfl

end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/WeakTimeDerivativeLimit.lean`
open MeasureTheory Filter Topology
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}


end

section
open MeasureTheory Filter Topology
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end

section
-- Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityDivergenceForm.lean` (selected declarations)
open MeasureTheory Set Bornology
open scoped InnerProductSpace ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- **Weak solution** of `uₜ + Lu = f`, `u = 0` on `∂U` (Evans §7.1.1, Def. 5, without the
initial condition): `u ∈ L²(0,T;H¹₀)`, its weak time derivative `u' ∈ L²(0,T;H⁻¹)`
(`IsWeakTimeDeriv`), and `⟨u'(t), v⟩ + B[u(t), v] = (f(t), v)_{L²(U)}` for a.e. `t ∈ [0,T]` and
every `v ∈ H¹₀(U)`. -/
def IsWeakSolutionDivForm (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (T : ℝ) (f : L2TL2 d U T)
    (u : L2TH10U d U hU T) (u' : L2TH10U_dual d U hU T) : Prop :=
  IsWeakTimeDeriv T u u' ∧
    ∀ v : H1U0 d U hU, ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)),
      (u' t) v + principalForm a (u t) v = ⟪f t, WkpU.toLp v.val⟫_ℝ

end Parabolic.ImprovedRegularity
end

section
-- Adapted from reference `PDE/Regularity/Parabolic/SpectralGalerkinLimit.lean` (selected declarations)
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace WeakConv
open _root_.Library.WeakConv
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
end WeakConv
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
section Form
variable (E : DirichletEigenbasisH1 a U hU) (ha : ∀ i j, Measurable (a i j)) {Λ : ℝ}
  (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
  (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x)
include hΛ hsym
end Form
namespace DirichletEigenbasisH1
open _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1
variable (E : DirichletEigenbasisH1 a U hU)
end DirichletEigenbasisH1
section Main
variable (E : DirichletEigenbasisH1 a U hU) (ha : ∀ i j, Measurable (a i j)) {Λ : ℝ}
  (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
  (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x)
include hΛ hsym
end Main

end Parabolic.ImprovedRegularity
end

section
-- Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityH2Lift.lean` (selected declarations)
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section Lift
variable (R : Lp ℝ 2 (μU d U) →L[ℝ] H1U0 d U hU)
  (hreg : ∀ h : Lp ℝ 2 (μU d U), ∃ w₂ : Sobolev.H2H10 d U hU, Sobolev.H2H10.toH1U0 w₂ = R h)

end Lift
variable {m : ℕ} {Ω : Set (EN m)}
end Parabolic.ImprovedRegularity
end

section
-- Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularitySmoothDomainsProof.lean` (selected declarations)
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}

end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`
open MeasureTheory Set Filter Topology ENNReal
namespace SobolevOneDim
/-- The ambient space `ℝ¹ = R1` of the Sobolev layer (written with `d = (1 : ℕ+)` so that
the dimension unifies with the library's `Lp_locU d`, `WkpU d`, `IsWeakMultiDerivU`).
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
abbrev R1 : Type := Fin ((1 : ℕ+) : ℕ) → ℝ

/-- The open interval `(a, b)` as a subset of `ℝ¹ = R1`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def Ioo1 (a b : ℝ) : Set R1 := {x | a < x 0 ∧ x 0 < b}

/-- The identification `ℝ → R1`, `t ↦ (fun _ => t)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def emb (t : ℝ) : R1 := fun _ => t

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp] theorem emb_apply (t : ℝ) (i : Fin ((1 : ℕ+) : ℕ)) : emb t i = t := rfl

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem Ioo1_subset_pi_Icc (a b : ℝ) : Ioo1 a b ⊆ univ.pi fun _ : Fin ((1 : ℕ+) : ℕ) => Icc a b := by
  intro x hx i _
  rw [Fin.fin_one_eq_zero i]
  exact ⟨hx.1.le, hx.2.le⟩

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isCompact_pi_Icc (a b : ℝ) : IsCompact (univ.pi fun _ : Fin ((1 : ℕ+) : ℕ) => Icc a b) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isBounded_Ioo1 (a b : ℝ) : Bornology.IsBounded (Ioo1 a b) :=
  (isCompact_pi_Icc a b).isBounded.subset (Ioo1_subset_pi_Icc a b)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
instance isFiniteMeasure_μU_Ioo1 (a b : ℝ) : IsFiniteMeasure (μU 1 (Ioo1 a b)) :=
  ⟨Sobolev.measure_lt_top_of_isBounded (isBounded_Ioo1 a b)⟩

variable {a b : ℝ}
end SobolevOneDim
end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/HilbertWeakTimeDerivative.lean`
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace HilbertBochner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

end HilbertBochner
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/DuBoisReymond1D.lean`
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace DuBoisReymond
open Background.FunctionalAnalysis.TestFunctionPairingND

end DuBoisReymond
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/DuBoisReymondL1Interval1D.lean`
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace DuBoisReymond

end DuBoisReymond
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/WeakDerivativeIntervalPrimitive.lean`
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SobolevOneDim

end SobolevOneDim
end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/HilbertTimeTrace.lean`
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal Interval
namespace HilbertBochner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}
omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- `L²(0,T;H) ⊂ L¹(0,T;H)`.
Reuse rationale: ported reference infrastructure (`PDE/Methods/Galerkin/Parabolic/HilbertTimeTrace.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma integrableOn_Icc (f : Lp H 2 (volume.restrict (Icc (0:ℝ) T))) :
    IntegrableOn f (Icc (0:ℝ) T) :=
  (Lp.memLp f).integrable one_le_two

omit [CompleteSpace H] in
/-- `‖f‖²_{L²(0,T;H)} = ∫₀ᵀ ‖f(t)‖² dt`.
Reuse rationale: ported reference infrastructure (`PDE/Methods/Galerkin/Parabolic/HilbertTimeTrace.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma norm_sq_eq_integral (f : Lp H 2 (volume.restrict (Icc (0:ℝ) T))) :
    ‖f‖ ^ 2 = ∫ t in Icc (0:ℝ) T, ‖f t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun t => real_inner_self_eq_norm_sq _)

omit [CompleteSpace H] in
/-- `t ↦ ‖f(t)‖²` is integrable on `[0,T]`.
Reuse rationale: ported reference infrastructure (`PDE/Methods/Galerkin/Parabolic/HilbertTimeTrace.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma integrable_norm_sq (f : Lp H 2 (volume.restrict (Icc (0:ℝ) T))) :
    Integrable (fun t => ‖f t‖ ^ 2) (volume.restrict (Icc (0:ℝ) T)) :=
  (L2.integrable_inner f f).congr (Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)

end HilbertBochner
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularitySmoothDomainsProof.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}

section Empty
variable (hU0 : U = ∅)
include hU0
end Empty
end Parabolic.ImprovedRegularity
end

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}


end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityH2Lift.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section Lift
variable (R : Lp ℝ 2 (μU d U) →L[ℝ] H1U0 d U hU)
  (hreg : ∀ h : Lp ℝ 2 (μU d U), ∃ w₂ : Sobolev.H2H10 d U hU, Sobolev.H2H10.toH1U0 w₂ = R h)
end Lift

variable {m : ℕ} {Ω : Set (EN m)}
end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityUniqueness.lean`
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}

end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularitySmoothDomainsProof.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}


section Empty
variable (hU0 : U = ∅)
include hU0
end Empty
end Parabolic.ImprovedRegularity
end

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}

section Empty
variable (hU0 : U = ∅)
include hU0

end Empty
end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularitySmoothDomainsProof.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}

section Empty
variable (hU0 : U = ∅)
include hU0


end Empty
end Parabolic.ImprovedRegularity
end

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
section Empty
variable (hU0 : U = ∅)
include hU0

end Empty
end Parabolic.ImprovedRegularity
end

section
-- Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularitySpectralDomainBound.lean` (selected declarations)
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/CalculusMeasureTheory/PDEDomains.lean`
open Real Set Metric Filter Function Pointwise InnerProductSpace
open scoped BigOperators Topology Classical
open GeneralizedDivergenceStandalone

namespace PDEDomain
end PDEDomain
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Elliptic.H2Garding
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/H2GardingLaplacianPairing.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_lowFn {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {b : Fin d → (Fin d → ℝ) → ℝ}
    {c : (Fin d → ℝ) → ℝ} {M : ℝ} (ha : ∀ i j, ContDiff ℝ 1 (a i j)) (hbc : ∀ i, Continuous (b i))
    (hc : Continuous c) (hMd : ∀ i j, ∀ x ∈ U, |fderiv ℝ (a i j) x (Pi.single j 1)| ≤ M)
    (hMb : ∀ i, ∀ x ∈ U, |b i x| ≤ M) (hMc : ∀ x ∈ U, |c x| ≤ M) (u : HkU d 2 U hU) :
    MemLp (lowFn a b c u) 2 (μU d U) := by
  have h1 := memLp_finsetSum' (μ := μU d U) Finset.univ fun i (_ : i ∈ Finset.univ) =>
    memLp_finsetSum' (μ := μU d U) Finset.univ fun j (_ : j ∈ Finset.univ) =>
      memLp_bdd_mul hU
        (((ha i j).continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := Pi.single j 1)))
        (hMd i j) (memLp_D1 u i)
  have h2 := memLp_finsetSum' (μ := μU d U) Finset.univ fun i (_ : i ∈ Finset.univ) =>
    memLp_bdd_mul hU (hbc i) (hMb i) (memLp_D1 u i)
  have h3 := memLp_bdd_mul hU hc hMc (memLp_coe u)
  convert (h1.sub h2).sub h3 using 1
  funext x
  simp [lowFn, Finset.sum_apply]

end Elliptic.H2Garding
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/DirichletLinfCoefficients.lean`
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {Λ : ℝ} (ha : ∀ i j, Measurable (a i j))
end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DivergenceForm/GlobalH2EstimateFromGarding.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Elliptic.H2Garding
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- `Lu = −(Σᵢⱼ aⁱʲ ∂ᵢⱼu) − (lower-order part)` pointwise.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/GlobalH2EstimateFromGarding.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem opFn_eq_neg_prinFn_sub_lowFn (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (b : Fin d → (Fin d → ℝ) → ℝ) (c : (Fin d → ℝ) → ℝ) (u : HkU d 2 U hU) (x : Fin d → ℝ) :
    opFn a b c u x = -(prinFn a u x) - lowFn a b c u x := by
  unfold opFn prinFn lowFn
  simp only [Finset.sum_add_distrib]
  ring

/-- `Lu ∈ L²(U)` for `u ∈ H²(U)` when `aⁱʲ ∈ C¹`, `bⁱ, c` continuous, all bounded on `U`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Elliptic/DivergenceForm/GlobalH2EstimateFromGarding.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_opFn {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {b : Fin d → (Fin d → ℝ) → ℝ}
    {c : (Fin d → ℝ) → ℝ} {M : ℝ} (ha : ∀ i j, ContDiff ℝ 1 (a i j)) (hbc : ∀ i, Continuous (b i))
    (hc : Continuous c) (hMa : ∀ i j, ∀ x ∈ U, |a i j x| ≤ M)
    (hMd : ∀ i j, ∀ x ∈ U, |fderiv ℝ (a i j) x (Pi.single j 1)| ≤ M)
    (hMb : ∀ i, ∀ x ∈ U, |b i x| ≤ M) (hMc : ∀ x ∈ U, |c x| ≤ M) (u : HkU d 2 U hU) :
    MemLp (opFn a b c u) 2 (μU d U) := by
  have h := ((memLp_prinFn (hU := hU) (fun i j => (ha i j).continuous) hMa u).neg).sub
    (memLp_lowFn (hU := hU) ha hbc hc hMd hMb hMc u)
  have heq : opFn a b c u = fun x => -(prinFn a u x) - lowFn a b c u x :=
    funext (opFn_eq_neg_prinFn_sub_lowFn a b c u)
  rw [heq]
  exact h

end Elliptic.H2Garding
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityO2cEquation.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Elliptic.H2Garding
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic.H2Garding
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The test function `φ ∈ C_c^∞(U)` as an element of `H¹₀(U)`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/ImprovedRegularityO2cEquation.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def testH1U0 {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) : H1U0 d U hU :=
  ⟨Sobolev.testElem 2 hφ, subset_closure (Sobolev.testElem_mem_baseSet hφ)⟩

variable {m : ℕ} {Ω : Set (EN m)}
end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/DirichletEigenbasisProjection.lean`
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
open Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
namespace DirichletEigenbasisH1
open _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} (E : DirichletEigenbasisH1 a U hU)
/-- The `L²` shadows of `φ₀, …, φ_{m−1}` are orthonormal.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletEigenbasisProjection.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma orthonormal_fin (m : ℕ) :
    Orthonormal ℝ (fun k : Fin m => WkpU.toLp (E.φ (k : ℕ)).val) :=
  E.orthonormal_L2.comp _ Fin.val_injective

/-- Compatibility alias for
`GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.orthonormal_fin`. -/
private noncomputable abbrev _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.orthonormal_finFromB1 := @_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.orthonormal_fin


section Form
variable (ha : ∀ i j, Measurable (a i j)) {Λ : ℝ}
  (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
  (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x)
include hΛ hsym
end Form
end DirichletEigenbasisH1
end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularitySpectralDomainBound.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- `Lu = opFn A 0 0 u ∈ L²(U)` for `u ∈ H²(U)`, `A ∈ C^∞`, bounded `U`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/ImprovedRegularitySpectralDomainBound.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_opFn_of_contDiff (hb : IsBounded U) {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (u : HkU d 2 U hU) :
    MemLp (Elliptic.H2Garding.opFn A 0 0 u) 2 (μU d U) := by
  obtain ⟨M, -, hMa, hMd, hMb, hMc⟩ := Elliptic.H2Garding.exists_coeff_bound hb (b := 0) (c := 0)
    (fun i j => (hA i j).of_le (WithTop.coe_le_coe.mpr le_top)) (fun _ => continuous_const)
    continuous_const
  exact Elliptic.H2Garding.memLp_opFn (fun i j => (hA i j).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ => continuous_const) continuous_const hMa hMd hMb hMc u

/-- `Lu` as an element of `L²(U)`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/ImprovedRegularitySpectralDomainBound.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def opFnLp (hb : IsBounded U) {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (u : HkU d 2 U hU) : Lp ℝ 2 (μU d U) :=
  (memLp_opFn_of_contDiff hb hA u).toLp _


end Parabolic.ImprovedRegularity
end

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Parabolic.ImprovedRegularity
end

section
-- Adapted from reference `PDE/Regularity/Parabolic/SpectralGalerkinLimit.lean` (selected declarations)
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace WeakConv
open _root_.Library.WeakConv
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
end WeakConv
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
section Form
variable (E : DirichletEigenbasisH1 a U hU) (ha : ∀ i j, Measurable (a i j)) {Λ : ℝ}
  (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
  (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x)
include hΛ hsym
end Form
namespace DirichletEigenbasisH1
open _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1
variable (E : DirichletEigenbasisH1 a U hU)
end DirichletEigenbasisH1
section Main
variable (E : DirichletEigenbasisH1 a U hU) (ha : ∀ i j, Measurable (a i j)) {Λ : ℝ}
  (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
  (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x)
include hΛ hsym
end Main

end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/HilbertWeakCompactness.lean`
open Filter Topology
open scoped ENNReal
end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Basis/EllipticInverse.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- The compact self-adjoint operator `S = ι ∘ R : L²(U) → L²(U)`.
Reuse rationale: ported reference infrastructure (`PDE/Methods/Galerkin/Basis/EllipticInverse.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def solOpL2 {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    Lp ℝ 2 (μU d U) →L[ℝ] Lp ℝ 2 (μU d U) :=
  H1U0.toL2CLM.comp (solOp (hU := hU))

end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Basis/SpectralEigenbasis.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Basis/GalerkinBasis.lean`
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Reuse rationale: ported reference infrastructure (`PDE/Methods/Galerkin/Basis/GalerkinBasis.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
structure GalerkinBasis (d : ℕ+) (U : Set (Fin d → ℝ)) (hU : IsOpen U) where

  /-- The sequence of Galerkin trial functions with homogeneous Dirichlet boundary data. -/
  w : ℕ → H1U0 d U hU
  /-- The family `(fun k : ℕ => WkpU.toLp (w k).val)` is orthonormal over `ℝ`. -/
  orthonormal_L2 :
    Orthonormal ℝ (fun k : ℕ => WkpU.toLp (w k).val)
  /-- For every `{k j : ℕ}`, if `k` differs from `j`, then `inner ℝ (w k) (w j)` equals `(0 : ℝ)`.
  -/
  orthogonal_H1 :
    ∀ {k j : ℕ}, k ≠ j → inner ℝ (w k) (w j) = (0 : ℝ)
  /-- `(Submodule.span ℝ (Set.range (fun k : ℕ => WkpU.toLp (w k).val))).topologicalClosure`
  equals `⊤`. -/
  dense_L2 :
    (Submodule.span ℝ
      (Set.range (fun k : ℕ => WkpU.toLp (w k).val))).topologicalClosure = ⊤
  /-- `(Submodule.span ℝ (Set.range w)).topologicalClosure` equals `⊤`. -/
  dense_H1 :
    (Submodule.span ℝ (Set.range w)).topologicalClosure = ⊤
  -- The L²-orthogonal projection onto span{w₀,…,w_{m-1}} is non-expansive in the H¹ norm.
  -- (Holds for the eigenfunction basis Evans uses; not derivable from the two orthogonalities
  -- alone, so it is recorded as a defining property of the Galerkin basis.)
  /-- For every `(m : ℕ) (v : H1U0 d U hU)`, the norm of `∑ k : Fin m, (inner ℝ (WkpU.toLp v.val)
  (WkpU.toLp (w (k : ℕ)).val) : ℝ) • w (k : ℕ)` is bounded above by the norm of `v`. -/
  projL2_H1_le :
    ∀ (m : ℕ) (v : H1U0 d U hU),
      ‖∑ k : Fin m,
          (inner ℝ (WkpU.toLp v.val) (WkpU.toLp (w (k : ℕ)).val) : ℝ) • w (k : ℕ)‖ ≤ ‖v‖

section EigenGalerkin
variable (φ : ℕ → Lp ℝ 2 (μU d U)) (μs : ℕ → ℝ)
/-- The candidate Galerkin vector: `wₖ := μₖ⁻¹ • R φₖ`.
Reuse rationale: ported reference infrastructure (`PDE/Methods/Galerkin/Basis/GalerkinBasis.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def eigenGalerkin (k : ℕ) : H1U0 d U hU :=
  (μs k)⁻¹ • solOp (hU := hU) (φ k)

end EigenGalerkin

end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/WeakFormulation.lean`
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable (P : ParabolicCoeffs d)

end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/WeakLimits.lean`
open MeasureTheory ENNReal Filter Topology NNReal

end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/HilbertWeakTimeDerivative.lean`
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace HilbertBochner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

end HilbertBochner
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/MeasureTheory/MollifiersAndConvolution.lean`
open MeasureTheory Metric Filter Topology Set
open scoped Convolution
namespace Mollifier
open _root_.Library.Mollifier
variable {d : ℕ+}
/-- Local notation for `(Fin d → ℝ)`. -/
local notation "X" => (Fin d → ℝ)

end Mollifier
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/DirichletSpectralTheorem.lean`
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
open Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section FormCLM
variable (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (ha : ∀ i j, Measurable (a i j)) (Λ : ℝ)
variable {a Λ}
end FormCLM
section Resolvent
variable {B : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ} (hB : IsCoercive B)
end Resolvent
section Eigenbasis
variable {B : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ}
end Eigenbasis
namespace DirichletEigenbasisH1
open _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} (E : DirichletEigenbasisH1 a U hU)

end DirichletEigenbasisH1
end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/DirichletEigenbasisProjection.lean`
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
open Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
namespace DirichletEigenbasisH1
open _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} (E : DirichletEigenbasisH1 a U hU)
/-- The `L²` coefficient `cₖ(w) = (ι w, ι φₖ)_{L²}`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletEigenbasisProjection.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def coeff (w : H1U0 d U hU) (k : ℕ) : ℝ :=
  ⟪WkpU.toLp w.val, WkpU.toLp (E.φ k).val⟫_ℝ

/-- The spectral projection `Pₘ w = Σ_{k<m} cₖ(w) φₖ`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletEigenbasisProjection.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def proj (m : ℕ) (w : H1U0 d U hU) : H1U0 d U hU :=
  ∑ k : Fin m, (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.coeff (E := E)) w (k : ℕ) • E.φ (k : ℕ)

/-- `ι Pₘ w = Σ_{k<m} cₖ ι φₖ`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletEigenbasisProjection.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma toLp_proj (m : ℕ) (w : H1U0 d U hU) :
    WkpU.toLp ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.proj (E := E)) m w).val = ∑ k : Fin m, (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.coeff (E := E)) w (k : ℕ) • WkpU.toLp (E.φ (k : ℕ)).val := by
  rw [← H1U0.toL2CLM_apply]
  unfold proj
  rw [map_sum]
  simp only [map_smul, H1U0.toL2CLM_apply]


/-- `(ι φₖ, ι Pₘ w) = cₖ(w)` for `k < m`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletEigenbasisProjection.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma inner_toLp_proj (m : ℕ) (w : H1U0 d U hU) (k : Fin m) :
    ⟪WkpU.toLp (E.φ (k : ℕ)).val, WkpU.toLp ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.proj (E := E)) m w).val⟫_ℝ = (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.coeff (E := E)) w (k : ℕ) := by
  rw [toLp_proj]
  exact (E.orthonormal_finFromB1 m).inner_right_fintype (fun k : Fin m => (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.coeff (E := E)) w (k : ℕ)) k

section Form
variable (ha : ∀ i j, Measurable (a i j)) {Λ : ℝ}
  (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
  (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x)
include hΛ hsym
/-- `B[Pₘ w, v] = Σ_{k<m} cₖ μₖ (ι φₖ, ι v)`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletEigenbasisProjection.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma form_proj (m : ℕ) (w v : H1U0 d U hU) :
    principalFormCLM (hU := hU) a ha Λ ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.proj (E := E)) m w) v
      = ∑ k : Fin m, (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.coeff (E := E)) w (k : ℕ) *
          (E.μ (k : ℕ) * ⟪WkpU.toLp (E.φ (k : ℕ)).val, WkpU.toLp v.val⟫_ℝ) := by
  unfold proj
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_apply, smul_eq_mul,
    principalFormCLM_apply_of_symm ha hΛ hsym, E.weakEigen]

/-- `B[Pₘ w, Pₘ w] = Σ_{k<m} μₖ cₖ²`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletEigenbasisProjection.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma form_proj_self (m : ℕ) (w : H1U0 d U hU) :
    principalFormCLM (hU := hU) a ha Λ ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.proj (E := E)) m w) ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.proj (E := E)) m w)
      = ∑ k : Fin m, E.μ (k : ℕ) * (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.coeff (E := E)) w (k : ℕ) ^ 2 := by
  rw [form_proj E ha hΛ hsym]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_toLp_proj]
  ring

/-- `B[Pₘ w, w] = Σ_{k<m} μₖ cₖ² = B[Pₘ w, Pₘ w]`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletEigenbasisProjection.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma form_proj_left (m : ℕ) (w : H1U0 d U hU) :
    principalFormCLM (hU := hU) a ha Λ ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.proj (E := E)) m w) w
      = ∑ k : Fin m, E.μ (k : ℕ) * (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.coeff (E := E)) w (k : ℕ) ^ 2 := by
  rw [form_proj E ha hΛ hsym]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm]
  unfold coeff
  ring

/-- **`B`-monotonicity of the spectral projection**: `B[Pₘ w, Pₘ w] ≤ B[w, w]`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletEigenbasisProjection.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma form_proj_le (hB : IsCoercive (principalFormCLM (hU := hU) a ha Λ)) (m : ℕ)
    (w : H1U0 d U hU) :
    principalFormCLM (hU := hU) a ha Λ ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.proj (E := E)) m w) ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.proj (E := E)) m w)
      ≤ principalFormCLM (hU := hU) a ha Λ w w := by
  obtain ⟨P, hP⟩ : ∃ P : H1U0 d U hU, P = (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.proj (E := E)) m w := ⟨_, rfl⟩
  have h1 : principalFormCLM (hU := hU) a ha Λ P w = principalFormCLM (hU := hU) a ha Λ P P := by
    rw [hP, form_proj_left E ha hΛ hsym, form_proj_self E ha hΛ hsym]
  have h2 : principalFormCLM (hU := hU) a ha Λ w P = principalFormCLM (hU := hU) a ha Λ P P := by
    rw [principalFormCLM_symm ha hΛ hsym w P, h1]
  have h3 : principalFormCLM (hU := hU) a ha Λ (w - P) (w - P)
      = principalFormCLM (hU := hU) a ha Λ w w - principalFormCLM (hU := hU) a ha Λ w P
        - principalFormCLM (hU := hU) a ha Λ P w + principalFormCLM (hU := hU) a ha Λ P P := by
    simp only [map_sub, sub_apply]
    ring
  have hnn : 0 ≤ principalFormCLM (hU := hU) a ha Λ (w - P) (w - P) := by
    obtain ⟨β, hβ, hβB⟩ := id hB
    exact le_trans (by positivity) (hβB (w - P))
  rw [← hP]
  linarith

/-- Compatibility alias for
`GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.form_proj_le`. -/
private noncomputable abbrev _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.form_proj_leFromB1 := @_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.form_proj_le


/-- **Uniform `H¹₀` bound** on the spectral projections: `‖Pₘ w‖ ≤ √(‖B‖/β) ‖w‖`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletEigenbasisProjection.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_norm_proj_le (hB : IsCoercive (principalFormCLM (hU := hU) a ha Λ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (w : H1U0 d U hU), ‖(_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.proj (E := E)) m w‖ ≤ C * ‖w‖ := by
  obtain ⟨β, hβ, hβB⟩ := id hB
  refine ⟨Real.sqrt (‖principalFormCLM (hU := hU) a ha Λ‖ / β), Real.sqrt_nonneg _,
    fun m w => ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : H1U0 d U hU, P = (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.proj (E := E)) m w := ⟨_, rfl⟩
  have h1 : β * ‖P‖ * ‖P‖ ≤ principalFormCLM (hU := hU) a ha Λ P P := hβB P
  have h2 : principalFormCLM (hU := hU) a ha Λ P P ≤ principalFormCLM (hU := hU) a ha Λ w w := by
    rw [hP]; exact E.form_proj_leFromB1 ha hΛ hsym hB m w
  have h3 : principalFormCLM (hU := hU) a ha Λ w w
      ≤ ‖principalFormCLM (hU := hU) a ha Λ‖ * ‖w‖ * ‖w‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((principalFormCLM (hU := hU) a ha Λ).le_opNorm₂ w w))
  have h4 : ‖P‖ ^ 2 ≤ (‖principalFormCLM (hU := hU) a ha Λ‖ / β) * ‖w‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    nlinarith
  rw [← hP]
  calc ‖P‖ = Real.sqrt (‖P‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((‖principalFormCLM (hU := hU) a ha Λ‖ / β) * ‖w‖ ^ 2) := Real.sqrt_le_sqrt h4
    _ = Real.sqrt (‖principalFormCLM (hU := hU) a ha Λ‖ / β) * ‖w‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

end Form
end DirichletEigenbasisH1
end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`
open MeasureTheory Set Filter Topology ENNReal
namespace SobolevOneDim

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem measurePreserving_emb : MeasurePreserving emb volume volume := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ)
  exact h

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem measurableEmbedding_emb : MeasurableEmbedding emb :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integrableOn_Ioo1_iff {a b : ℝ} (f : R1 → ℝ) :
    IntegrableOn f (Ioo1 a b) ↔ IntegrableOn (fun t => f (emb t)) (Ioo a b) := by
  have h := measurePreserving_emb.integrableOn_comp_preimage measurableEmbedding_emb
    (f := f) (s := Ioo1 a b)
  exact h.symm

variable {a b : ℝ}
/-- The extension by zero of `t ↦ g (emb t)` outside `(a, b)`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def gExt (a b : ℝ) (g : R1 → ℝ) : ℝ → ℝ :=
  (Ioo a b).indicator fun t => g (emb t)

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integrable_gExt {g : R1 → ℝ} (hg : IntegrableOn g (Ioo1 a b)) :
    Integrable (gExt a b g) :=
  ((integrableOn_Ioo1_iff g).mp hg).integrable_indicator measurableSet_Ioo

/-- The primitive `x ↦ ∫_a^{x₀} g` of `g`, as a function on `ℝ¹`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def primitive (a b : ℝ) (g : R1 → ℝ) (x : R1) : ℝ :=
  ∫ t in a..(x 0), gExt a b g t

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem continuous_primitive {g : R1 → ℝ} (hg : IntegrableOn g (Ioo1 a b)) :
    Continuous (primitive a b g) :=
  (intervalIntegral.continuous_primitive (fun _ _ => (integrable_gExt hg).intervalIntegrable) a).comp
    (continuous_apply 0)

end SobolevOneDim
end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/HilbertTimeTrace.lean`
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal Interval
namespace HilbertBochner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}
end HilbertBochner
end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/ODEMethods/AbsolutelyContinuous.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
/-- A scalar `Lᵖ` function times a fixed vector is `Lᵖ`.  Used to lift the Galerkin derivative
coefficients `deriv dₖ ∈ L²(0,T)` to the vector-valued `u'ₘ = ∑ₖ (deriv dₖ) • wₖ`, where in the
absolutely continuous regime `deriv dₖ` is merely square integrable, not continuous.
Reuse rationale: ported reference infrastructure (`PDE/Methods/ODEMethods/AbsolutelyContinuous.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem _root_.GraduateBatchB1.MeasureTheory.MemLp.smul_const {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {p : ℝ≥0∞} {f : α → ℝ}
    (hf : MemLp f p μ) (c : E) : MemLp (fun x => f x • c) p μ := by
  refine MemLp.of_le_mul (c := ‖c‖) hf (hf.aestronglyMeasurable.smul_const c) ?_
  filter_upwards with x
  rw [norm_smul]
  exact le_of_eq (mul_comm _ _)

section
open _root_.AbsolutelyContinuousOnInterval
variable {X : Type*} [PseudoMetricSpace X]
/-- A constant function is absolutely continuous.
Reuse rationale: ported reference infrastructure (`PDE/Methods/ODEMethods/AbsolutelyContinuous.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem _root_.GraduateBatchB1.AbsolutelyContinuousOnInterval.const (c : X) (a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b := by
  have h : LipschitzOnWith 0 (fun _ : ℝ => c) (Set.uIcc a b) :=
    (LipschitzWith.const c).lipschitzOnWith
  exact h.absolutelyContinuousOnInterval

/-- Absolute continuity on `uIcc a b` only depends on the values of the function on `uIcc a b`:
the `ε`-`δ` condition quantifies over interval endpoints drawn from `uIcc a b`.
Reuse rationale: ported reference infrastructure (`PDE/Methods/ODEMethods/AbsolutelyContinuous.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem _root_.GraduateBatchB1.AbsolutelyContinuousOnInterval.congr_of_eqOn {f g : ℝ → X} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (h : Set.EqOn f g (Set.uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := hf ε hε
  refine ⟨δ, hδpos, fun E hE hlen => ?_⟩
  have hsum : ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2)
      = ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) :=
    Finset.sum_congr rfl (fun i hi => by
      rw [← h (hE.1 i hi).1, ← h (hE.1 i hi).2])
  rw [hsum]
  exact hδ E hE hlen

/-- Compatibility alias for `GraduateBatchB1.AbsolutelyContinuousOnInterval.congr_of_eqOn`. -/
private noncomputable abbrev _root_.AbsolutelyContinuousOnInterval.congr_of_eqOnFromB1 := @_root_.GraduateBatchB1.AbsolutelyContinuousOnInterval.congr_of_eqOn


/-- A finite sum of absolutely continuous functions is absolutely continuous.
Reuse rationale: ported reference infrastructure (`PDE/Methods/ODEMethods/AbsolutelyContinuous.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem _root_.GraduateBatchB1.AbsolutelyContinuousOnInterval.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) a b := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; simpa using AbsolutelyContinuousOnInterval.const (0:ℝ) a b
  | @insert i s hi ih =>
      intro h
      have h1 : AbsolutelyContinuousOnInterval (f i) a b := h i (Finset.mem_insert_self i s)
      have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      exact (h1.add h2).congr_of_eqOnFromB1 (fun t _ => by simp [Finset.sum_insert hi])

variable {y v : ℝ → ℝ} {a b : ℝ}
/-- **Integral equation ⟹ absolute continuity.**  If `y` is given on `uIcc a b` by the indefinite
integral of an interval-integrable `v`, then `y` is absolutely continuous on `uIcc a b`.

This is the entry point from a Carathéodory ODE solution: `affine_ode_exists_global_ac` delivers
precisely `y t = y₀ + ∫₀ᵗ (field)`, and the field is integrable.
Reuse rationale: ported reference infrastructure (`PDE/Methods/ODEMethods/AbsolutelyContinuous.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem _root_.GraduateBatchB1.AbsolutelyContinuousOnInterval.of_integral_eq (hv : IntervalIntegrable v volume a b)
    (hy : ∀ t ∈ Set.uIcc a b, y t = y a + ∫ s in a..t, v s) :
    AbsolutelyContinuousOnInterval y a b := by
  refine ((_root_.GraduateBatchB1.AbsolutelyContinuousOnInterval.const (y a) a b).add
    (hv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr_of_eqOnFromB1 ?_
  intro t ht
  simpa using (hy t ht).symm

end
/-- A `C¹` function is absolutely continuous on every compact interval.  Used for the `C¹` time
test functions of `IsTimeTestFn`, which must be paired against absolutely continuous coefficients
in `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`.
Reuse rationale: ported reference infrastructure (`PDE/Methods/ODEMethods/AbsolutelyContinuous.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem _root_.GraduateBatchB1.ContDiff.absolutelyContinuousOnInterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    AbsolutelyContinuousOnInterval f a b :=
  (hf.contDiffOn (s := Set.uIcc a b)).absolutelyContinuousOnInterval


end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/SpectralGalerkinODE.lean`
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
section ScalarODE
variable {T : ℝ}

end ScalarODE
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}

namespace DirichletEigenbasisH1
open _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1
variable (E : DirichletEigenbasisH1 a U hU)
/-- The spectral Galerkin approximant `uₘ(t) = ∑_{k<m} dₖ(t) φₖ ∈ Vₘ ⊂ H¹₀(U)` (for `dₖ = dₖ'`
this is `uₘ'(t)`).
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinODE.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def spectralApprox {m : ℕ} (dC : Fin m → ℝ → ℝ) (t : ℝ) : H1U0 d U hU :=
  ∑ k : Fin m, dC k t • E.φ (k : ℕ)

/-- Compatibility alias for
`GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox`. -/
private noncomputable abbrev _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApproxFromB1 := @_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox


/-- Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinODE.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem toLp_spectralApprox {m : ℕ} (dC : Fin m → ℝ → ℝ) (t : ℝ) :
    WkpU.toLp ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) dC t).val
      = ∑ k : Fin m, dC k t • WkpU.toLp (E.φ (k : ℕ)).val := by
  rw [← H1U0.toL2CLM_apply]
  unfold spectralApprox
  rw [map_sum]
  simp only [map_smul, H1U0.toL2CLM_apply]

/-- `‖ι uₘ(t)‖²_{L²} = ∑_{k<m} dₖ(t)²`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinODE.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem norm_toLp_spectralApprox_sq {m : ℕ} (dC : Fin m → ℝ → ℝ) (t : ℝ) :
    ‖WkpU.toLp ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) dC t).val‖ ^ 2 = ∑ k : Fin m, dC k t ^ 2 := by
  rw [toLp_spectralApprox, ← real_inner_self_eq_norm_sq, (E.orthonormal_finFromB1 m).inner_sum]
  simp only [RCLike.conj_to_real, sq]

/-- `(ι uₘ(t), ι φₗ) = dₗ(t)` for `l < m`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinODE.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem inner_toLp_spectralApprox_basis {m : ℕ} (dC : Fin m → ℝ → ℝ) (t : ℝ) (l : Fin m) :
    ⟪WkpU.toLp ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) dC t).val, WkpU.toLp (E.φ (l : ℕ)).val⟫_ℝ = dC l t := by
  rw [toLp_spectralApprox]
  exact (E.orthonormal_finFromB1 m).inner_left_fintype (fun k : Fin m => dC k t) l

section Form
variable (ha : ∀ i j, Measurable (a i j)) {Λ : ℝ}
  (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
  (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x)
include ha hΛ hsym
/-- `B[uₘ(t), v] = ∑_{k<m} dₖ(t) μₖ (ι φₖ, ι v)`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinODE.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem form_spectralApprox {m : ℕ} (dC : Fin m → ℝ → ℝ) (t : ℝ) (v : H1U0 d U hU) :
    principalForm a ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) dC t) v
      = ∑ k : Fin m, dC k t *
          (E.μ (k : ℕ) * ⟪WkpU.toLp (E.φ (k : ℕ)).val, WkpU.toLp v.val⟫_ℝ) := by
  rw [← principalFormCLM_apply_of_symm ha hΛ hsym]
  unfold spectralApprox
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_apply, smul_eq_mul, principalFormCLM_apply_of_symm ha hΛ hsym, E.weakEigen]

end Form
end DirichletEigenbasisH1
end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/EnergyEstimates.lean`
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/LimitPassage.lean`
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/GalerkinProjectionConvergence.lean`
open MeasureTheory Filter Topology
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The `L²` shadows `ι wₖ` of a Galerkin basis form a Hilbert basis of `L²(U)`.
Reuse rationale: ported reference infrastructure (`PDE/Methods/Galerkin/Parabolic/GalerkinProjectionConvergence.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def GalerkinBasis.hilbertBasisL2 (G : GalerkinBasis d U hU) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (μU d U)) :=
  HilbertBasis.mk G.orthonormal_L2 (le_of_eq G.dense_L2.symm)

/-- Reuse rationale: ported reference infrastructure (`PDE/Methods/Galerkin/Parabolic/GalerkinProjectionConvergence.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp] lemma GalerkinBasis.hilbertBasisL2_apply (G : GalerkinBasis d U hU) (k : ℕ) :
    G.hilbertBasisL2 k = WkpU.toLp (G.w k).val := by
  unfold GalerkinBasis.hilbertBasisL2
  rw [HilbertBasis.coe_mk]

end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/GelfandTripleEnergyIdentity.lean`
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Parabolic
open _root_.Library.Parabolic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}

/-- For absolutely continuous `Cₖ(t) = αₖ + ∫₀ᵗ gₖ` (`gₖ ∈ L¹(0,T)`),
`∑_{k<m} Cₖ(t)² − ∑_{k<m} Cₖ(t₀)² = 2 ∫_{t₀}^t ∑_{k<m} Cₖ gₖ` for `t₀, t ∈ [0,T]`.
Reuse rationale: ported reference infrastructure (`PDE/Methods/Galerkin/Parabolic/GelfandTripleEnergyIdentity.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma sum_sq_primitive_sub_eq_integral {T : ℝ} (hT : 0 < T) (g : ℕ → ℝ → ℝ) (α : ℕ → ℝ)
    (hg : ∀ k, IntervalIntegrable (g k) volume 0 T) (m : ℕ) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ∑ k : Fin m, (α k + ∫ s in (0:ℝ)..t, g k s) ^ 2
      - ∑ k : Fin m, (α k + ∫ s in (0:ℝ)..t₀, g k s) ^ 2
      = 2 * ∫ s in t₀..t, ∑ k : Fin m, (α k + ∫ r in (0:ℝ)..s, g k r) * g k s := by
  set C : ℕ → ℝ → ℝ := fun k t => α k + ∫ s in (0:ℝ)..t, g k s with hC
  have hCac : ∀ k, AbsolutelyContinuousOnInterval (C k) 0 T := fun k =>
    (AbsolutelyContinuousOnInterval.const (α k) 0 T).add
      ((hg k).absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
  have hCderiv : ∀ k, ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (C k) (g k t) t := by
    intro k
    filter_upwards [(hg k).ae_hasDerivAt_integral] with t ht htI
    exact (ht htI 0 left_mem_uIcc).const_add (α k)
  have hsub : uIcc t₀ t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc ht₀ ht
  have hk : ∀ k : Fin m, (C k t) ^ 2 - (C k t₀) ^ 2 = 2 * ∫ s in t₀..t, C k s * g k s := by
    intro k
    have hac : AbsolutelyContinuousOnInterval (C k) t₀ t := (hCac k).mono hsub
    have h1 := hac.integral_deriv_mul_eq_sub hac
    have h2 : ∫ x in t₀..t, deriv (C k) x * C k x + C k x * deriv (C k) x
        = ∫ x in t₀..t, 2 * (C k x * g k x) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hCderiv k] with x hx hxI
      rw [(hx (hsub (uIoc_subset_uIcc hxI))).deriv]
      ring
    rw [h2, intervalIntegral.integral_const_mul] at h1
    rw [sq, sq]
    linarith
  show ∑ k : Fin m, (C k t) ^ 2 - ∑ k : Fin m, (C k t₀) ^ 2
    = 2 * ∫ s in t₀..t, ∑ k : Fin m, C k s * g k s
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun k _ => hk k), ← Finset.mul_sum,
    ← intervalIntegral.integral_finsetSum]
  intro k _
  exact ((hg k).mono_set hsub).continuousOn_mul ((hCac k).continuousOn.mono hsub)

end Parabolic
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
namespace DirichletEigenbasisH1
open _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1
variable (E : DirichletEigenbasisH1 a U hU)
/-- **Spectral coefficient system**: `cₖ` is absolutely continuous on `[0,T]` and
`cₖ' + μₖ cₖ = (h(t), φₖ)_{L²}` for a.e. `t ∈ [0,T]`, `k < m`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def IsSpectralCoeffs (T : ℝ) {m : ℕ} (h : L2TL2 d U T) (c : Fin m → ℝ → ℝ) : Prop :=
  ∀ k : Fin m, AbsolutelyContinuousOnInterval (c k) 0 T ∧
    ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)),
      deriv (c k) t + E.μ k * c k t = ⟪h t, WkpU.toLp (E.φ k).val⟫_ℝ

/-- Compatibility alias for
`GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffs`. -/
private noncomputable abbrev _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffsFromB1 := @_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffs

variable {E}
namespace IsSpectralCoeffs
variable {m : ℕ} {h : L2TL2 d U T} {c : Fin m → ℝ → ℝ}
/-- Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem ac (hc : (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffs (E := E)) T h c) (k : Fin m) :
    AbsolutelyContinuousOnInterval (c k) 0 T := (hc k).1

/-- Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem ode (hc : (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffs (E := E)) T h c) (k : Fin m) :
    ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)),
      deriv (c k) t + E.μ k * c k t = ⟪h t, WkpU.toLp (E.φ k).val⟫_ℝ := (hc k).2

/-- Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem continuousOn (hc : (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffs (E := E)) T h c) (k : Fin m) :
    ContinuousOn (c k) (Icc (0:ℝ) T) :=
  (hc.ac k).continuousOn.mono Icc_subset_uIcc

/-- Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem intervalIntegrable_deriv (hc : (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffs (E := E)) T h c) (k : Fin m) :
    IntervalIntegrable (deriv (c k)) volume 0 T :=
  (hc.ac k).intervalIntegrable_deriv

/-- **FTC**: `cₖ(t) = cₖ(0) + ∫₀ᵗ cₖ'` for `t ∈ [0,T]`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem eq_add_integral_deriv (hc : (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffs (E := E)) T h c) (k : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) : c k t = c k 0 + ∫ s in (0:ℝ)..t, deriv (c k) s := by
  have hsub : uIcc (0:ℝ) t ⊆ uIcc (0:ℝ) T := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2
  have := ((hc.ac k).mono hsub).integral_deriv_eq_sub
  linarith

/-- `t ↦ vₘ(t)` is continuous on `[0,T]`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem continuousOn_spectralApprox (hc : (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffs (E := E)) T h c) :
    ContinuousOn (fun t => (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) c t) (Icc (0:ℝ) T) := by
  unfold spectralApprox
  exact continuousOn_finsetSum _ fun k _ => (hc.continuousOn k).smul continuousOn_const

/-- **Energy identity, scalar form** (source (5)): for `s, t ∈ [0,T]`,
`‖ι vₘ(t)‖² − ‖ι vₘ(s)‖² = 2 ∫ₛᵗ ∑_{k<m} cₖ cₖ'`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem norm_sq_sub_eq_integral (hT : 0 < T) (hc : (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffs (E := E)) T h c) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) :
    ‖WkpU.toLp ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) c t).val‖ ^ 2 - ‖WkpU.toLp (E.spectralApproxFromB1 c s).val‖ ^ 2
      = 2 * ∫ r in s..t, ∑ k : Fin m, c k r * deriv (c k) r := by
  classical
  set cN : ℕ → ℝ → ℝ := fun k => if hk : k < m then c ⟨k, hk⟩ else 0 with hcN
  set gN : ℕ → ℝ → ℝ := fun k => if hk : k < m then deriv (c ⟨k, hk⟩) else 0 with hgN
  have hcNk : ∀ k : Fin m, cN (k : ℕ) = c k := fun k => by simp [hcN, k.isLt]
  have hgNk : ∀ k : Fin m, gN (k : ℕ) = deriv (c k) := fun k => by simp [hgN, k.isLt]
  have hg : ∀ k, IntervalIntegrable (gN k) volume 0 T := by
    intro k
    by_cases hk : k < m
    · have : gN k = deriv (c ⟨k, hk⟩) := by simp [hgN, hk]
      rw [this]; exact hc.intervalIntegrable_deriv _
    · have : gN k = 0 := by simp [hgN, hk]
      rw [this]; exact intervalIntegrable_const
  have hprim : ∀ k : Fin m, ∀ r ∈ Icc (0:ℝ) T,
      cN (k : ℕ) 0 + ∫ x in (0:ℝ)..r, gN (k : ℕ) x = c k r := by
    intro k r hr
    rw [hcNk, hgNk, hc.eq_add_integral_deriv k hr]
  have key := sum_sq_primitive_sub_eq_integral hT gN (fun k => cN k 0) hg m hs ht
  rw [norm_toLp_spectralApprox_sq, norm_toLp_spectralApprox_sq]
  have hL : ∀ r ∈ Icc (0:ℝ) T, ∑ k : Fin m, (cN (k : ℕ) 0 + ∫ x in (0:ℝ)..r, gN (k : ℕ) x) ^ 2
      = ∑ k : Fin m, c k r ^ 2 := fun r hr =>
    Finset.sum_congr rfl fun k _ => by rw [hprim k r hr]
  rw [hL t ht, hL s hs] at key
  rw [key]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  have hr' : r ∈ Icc (0:ℝ) T := uIcc_subset_Icc hs ht hr
  exact Finset.sum_congr rfl fun k _ => by rw [hprim k r hr', hgNk]

end IsSpectralCoeffs

section Form
variable (E) (ha : ∀ i j, Measurable (a i j)) {Λ : ℝ}
  (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
  (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x)
include ha hΛ hsym
/-- `B[vₘ(t), vₘ(t)] = ∑_{k<m} μₖ cₖ(t)²`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem form_spectralApprox_self {m : ℕ} (c : Fin m → ℝ → ℝ) (t : ℝ) :
    principalForm a ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) c t) (E.spectralApproxFromB1 c t)
      = ∑ k : Fin m, E.μ (k : ℕ) * c k t ^ 2 := by
  rw [form_spectralApprox E ha hΛ hsym]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm, inner_toLp_spectralApprox_basis]
  ring

/-- The integrand of the energy identity: for a.e. `t`,
`∑_{k<m} cₖ cₖ' = (h(t), ι vₘ(t))_{L²} − B[vₘ(t), vₘ(t)]`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem sum_mul_deriv_ae {m : ℕ} {h : L2TL2 d U T} {c : Fin m → ℝ → ℝ}
    (hc : (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffs (E := E)) T h c) :
    ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) T)),
      ∑ k : Fin m, c k t * deriv (c k) t
        = ⟪h t, WkpU.toLp ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) c t).val⟫_ℝ
          - principalForm a ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) c t) (E.spectralApproxFromB1 c t) := by
  filter_upwards [ae_all_iff.2 hc.ode] with t ht
  rw [form_spectralApprox_self E ha hΛ hsym, toLp_spectralApprox, inner_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right]
  have := ht k
  have hk : deriv (c k) t = ⟪h t, WkpU.toLp (E.φ k).val⟫_ℝ - E.μ k * c k t := by linarith
  rw [hk]
  ring

/-- **Energy inequality** (source (6)–(7) before taking suprema): with `β` a coercivity constant
of `B`, for `t ∈ [0,T]`,
`‖ι vₘ(t)‖² + ∫₀ᵗ B[vₘ, vₘ] ≤ ‖ι vₘ(0)‖² + (1/β) ∫₀ᵗ ‖h‖²`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem norm_sq_add_integral_form_le {β : ℝ} (hβ : 0 < β)
    (hβB : ∀ u : H1U0 d U hU, β * ‖u‖ * ‖u‖ ≤ principalFormCLM (hU := hU) a ha Λ u u)
    (hT : 0 < T) {m : ℕ} {h : L2TL2 d U T} {c : Fin m → ℝ → ℝ}
    (hc : (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffs (E := E)) T h c) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ‖WkpU.toLp ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) c t).val‖ ^ 2
        + ∫ r in (0:ℝ)..t, ∑ k : Fin m, E.μ (k : ℕ) * c k r ^ 2
      ≤ ‖WkpU.toLp ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) c 0).val‖ ^ 2 + (1 / β) * ∫ r in (0:ℝ)..t, ‖h r‖ ^ 2 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) T := left_mem_Icc.2 hT.le
  have hE := hc.norm_sq_sub_eq_integral hT h0 ht
  -- pointwise a.e. bound of the integrand
  have hpt : ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) t)),
      2 * ∑ k : Fin m, c k r * deriv (c k) r
        ≤ (1 / β) * ‖h r‖ ^ 2 - ∑ k : Fin m, E.μ (k : ℕ) * c k r ^ 2 := by
    have hmono : volume.restrict (Icc (0:ℝ) t) ≤ volume.restrict (Icc (0:ℝ) T) :=
      Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
    filter_upwards [ae_mono hmono (sum_mul_deriv_ae E ha hΛ hsym hc)] with r hr
    rw [hr, ← form_spectralApprox_self E ha hΛ hsym]
    set v := E.spectralApproxFromB1 c r
    have h1 : ⟪h r, WkpU.toLp v.val⟫_ℝ ≤ ‖h r‖ * ‖WkpU.toLp v.val‖ := real_inner_le_norm _ _
    have h2 : 2 * (‖h r‖ * ‖WkpU.toLp v.val‖)
        ≤ (1 / β) * ‖h r‖ ^ 2 + β * ‖WkpU.toLp v.val‖ ^ 2 := by
      have e : β * ((1 / β) * ‖h r‖ ^ 2 + β * ‖WkpU.toLp v.val‖ ^ 2)
          = ‖h r‖ ^ 2 + (β * ‖WkpU.toLp v.val‖) ^ 2 := by
        field_simp
      have : β * (2 * (‖h r‖ * ‖WkpU.toLp v.val‖))
          ≤ β * ((1 / β) * ‖h r‖ ^ 2 + β * ‖WkpU.toLp v.val‖ ^ 2) := by
        rw [e]; nlinarith [sq_nonneg (‖h r‖ - β * ‖WkpU.toLp v.val‖)]
      exact le_of_mul_le_mul_left this hβ
    have h3 : ‖WkpU.toLp v.val‖ ≤ ‖v‖ := H1U0.l2_norm_le_norm v
    have h4 : β * ‖WkpU.toLp v.val‖ ^ 2 ≤ principalForm a v v := by
      rw [← principalFormCLM_apply_of_symm ha hΛ hsym]
      have h5 : ‖WkpU.toLp v.val‖ * ‖WkpU.toLp v.val‖ ≤ ‖v‖ * ‖v‖ :=
        mul_le_mul h3 h3 (norm_nonneg _) (norm_nonneg _)
      have h6 := mul_le_mul_of_nonneg_left h5 hβ.le
      have := hβB v
      nlinarith
    nlinarith
  -- integrability of both sides on `[0,t]`
  have hsub : uIcc (0:ℝ) t ⊆ uIcc (0:ℝ) T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2
  have hI1 : IntervalIntegrable (fun r => 2 * ∑ k : Fin m, c k r * deriv (c k) r) volume 0 t := by
    refine IntervalIntegrable.const_mul ?_ 2
    have : (fun r => ∑ k : Fin m, c k r * deriv (c k) r)
        = ∑ k : Fin m, fun r => c k r * deriv (c k) r := by
      funext r; simp [Finset.sum_apply]
    rw [this]
    refine IntervalIntegrable.sum _ fun k _ => ?_
    exact ((hc.intervalIntegrable_deriv k).mono_set hsub).continuousOn_mul
      ((hc.continuousOn k).mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2))
  have hI2 : IntervalIntegrable (fun r => ‖h r‖ ^ 2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    have hI : IntegrableOn (fun r => ‖h r‖ ^ 2) (Icc (0:ℝ) T) volume :=
      HilbertBochner.integrable_norm_sq h
    exact hI.mono_set (Icc_subset_Icc le_rfl ht.2)
  have hI3 : IntervalIntegrable (fun r => ∑ k : Fin m, E.μ (k : ℕ) * c k r ^ 2) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1]
    exact continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul (((hc.continuousOn k).mono (Icc_subset_Icc le_rfl ht.2)).pow 2)
  have hint := intervalIntegral.integral_mono_ae_restrict ht.1 hI1 ((hI2.const_mul _).sub hI3) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hI2.const_mul _) hI3,
    intervalIntegral.integral_const_mul] at hint
  linarith

/-- **Uniform energy bound** for all spectral Galerkin approximants (source (6)–(7)): with `β`
a coercivity constant of `B` there is `C = C(β)` such that for every `m`, every forcing
`h ∈ L²(0,T;L²)` and every solution `c` of the spectral coefficient system,

* `‖ι vₘ(t)‖²_{L²} ≤ C (‖h‖² + ‖ι vₘ(0)‖²)` for all `t ∈ [0,T]`;
* `∫₀ᵀ ‖vₘ(t)‖²_{H¹₀} dt ≤ C (‖h‖² + ‖ι vₘ(0)‖²)`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinEnergy.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem exists_energy_bound {β : ℝ} (hβ : 0 < β)
    (hβB : ∀ u : H1U0 d U hU, β * ‖u‖ * ‖u‖ ≤ principalFormCLM (hU := hU) a ha Λ u u)
    (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (h : L2TL2 d U T) (c : Fin m → ℝ → ℝ),
      (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.IsSpectralCoeffs (E := E)) T h c →
      (∀ t ∈ Icc (0:ℝ) T, ‖WkpU.toLp ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) c t).val‖ ^ 2
          ≤ C * (‖h‖ ^ 2 + ‖WkpU.toLp ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) c 0).val‖ ^ 2)) ∧
      ∫ t in Icc (0:ℝ) T, ‖(_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) c t‖ ^ 2
          ≤ C * (‖h‖ ^ 2 + ‖WkpU.toLp ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApprox (E := E)) c 0).val‖ ^ 2) := by
  set K : ℝ := 1 + 1 / β with hK
  have hK1 : 1 ≤ K := by simp only [hK]; linarith [one_div_pos.2 hβ]
  have hKβ : 1 / β ≤ K := by simp only [hK]; linarith
  refine ⟨K * K, by positivity, fun m h c hc => ?_⟩
  have hTT : (T:ℝ) ∈ Icc (0:ℝ) T := right_mem_Icc.2 hT.le
  have hnorm : ‖h‖ ^ 2 = ∫ r in (0:ℝ)..T, ‖h r‖ ^ 2 := by
    rw [HilbertBochner.norm_sq_eq_integral, intervalIntegral.integral_of_le hT.le,
      integral_Icc_eq_integral_Ioc]
  have hI2 : IntervalIntegrable (fun r => ‖h r‖ ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    exact HilbertBochner.integrable_norm_sq h
  set A := ‖h‖ ^ 2 + ‖WkpU.toLp (E.spectralApproxFromB1 c 0).val‖ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  -- the key inequality at a time `t`
  have hkey : ∀ t ∈ Icc (0:ℝ) T,
      ‖WkpU.toLp (E.spectralApproxFromB1 c t).val‖ ^ 2
        + ∫ r in (0:ℝ)..t, ∑ k : Fin m, E.μ (k : ℕ) * c k r ^ 2 ≤ K * A := by
    intro t ht
    have h1 := norm_sq_add_integral_form_le E ha hΛ hsym hβ hβB hT hc ht
    have h2 : ∫ r in (0:ℝ)..t, ‖h r‖ ^ 2 ≤ ∫ r in (0:ℝ)..T, ‖h r‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun r => by positivity) hI2
    have h3 : (1 / β) * ∫ r in (0:ℝ)..t, ‖h r‖ ^ 2 ≤ K * ‖h‖ ^ 2 := by
      rw [hnorm]
      exact mul_le_mul hKβ h2 (intervalIntegral.integral_nonneg ht.1 fun r _ => by positivity)
        (by linarith)
    have h4 : ‖WkpU.toLp (E.spectralApproxFromB1 c 0).val‖ ^ 2
        ≤ K * ‖WkpU.toLp (E.spectralApproxFromB1 c 0).val‖ ^ 2 :=
      le_mul_of_one_le_left (by positivity) hK1
    simp only [hA]
    linarith
  refine ⟨fun t ht => ?_, ?_⟩
  · have h1 := hkey t ht
    have h2 : 0 ≤ ∫ r in (0:ℝ)..t, ∑ k : Fin m, E.μ (k : ℕ) * c k r ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun r _ =>
        Finset.sum_nonneg fun k _ => mul_nonneg (E.pos _).le (sq_nonneg _)
    have h3 : K * A ≤ K * K * A := by
      have : K * A ≤ K * (K * A) := le_mul_of_one_le_left (by positivity) hK1
      linarith
    linarith
  · -- `β ‖vₘ(r)‖² ≤ B[vₘ(r), vₘ(r)] = ∑ μₖ cₖ(r)²`
    have hpt : ∀ r, β * ‖E.spectralApproxFromB1 c r‖ ^ 2 ≤ ∑ k : Fin m, E.μ (k : ℕ) * c k r ^ 2 := by
      intro r
      rw [← form_spectralApprox_self E ha hΛ hsym, ← principalFormCLM_apply_of_symm ha hΛ hsym]
      have := hβB (E.spectralApproxFromB1 c r)
      nlinarith
    have hI3 : IntervalIntegrable (fun r => ∑ k : Fin m, E.μ (k : ℕ) * c k r ^ 2) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hT.le]
      exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((hc.continuousOn k).pow 2)
    have hI4 : IntervalIntegrable (fun r => β * ‖E.spectralApproxFromB1 c r‖ ^ 2) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hT.le]
      exact continuousOn_const.mul ((hc.continuousOn_spectralApprox).norm.pow 2)
    have hint := intervalIntegral.integral_mono_on hT.le hI4 hI3 fun r _ => hpt r
    rw [intervalIntegral.integral_const_mul] at hint
    have h1 := hkey T hTT
    have h2 : 0 ≤ ‖WkpU.toLp (E.spectralApproxFromB1 c T).val‖ ^ 2 := by positivity
    have hconv : ∫ t in Icc (0:ℝ) T, ‖E.spectralApproxFromB1 c t‖ ^ 2
        = ∫ r in (0:ℝ)..T, ‖E.spectralApproxFromB1 c r‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc]
    rw [hconv]
    have h3 : β * ∫ r in (0:ℝ)..T, ‖E.spectralApproxFromB1 c r‖ ^ 2 ≤ K * A := by linarith
    have h4 : ∫ r in (0:ℝ)..T, ‖E.spectralApproxFromB1 c r‖ ^ 2 ≤ (1 / β) * (K * A) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ]
      linarith
    calc ∫ r in (0:ℝ)..T, ‖E.spectralApproxFromB1 c r‖ ^ 2 ≤ (1 / β) * (K * A) := h4
      _ ≤ K * (K * A) := mul_le_mul_of_nonneg_right hKβ (by positivity)
      _ = K * K * A := by ring

end Form
end DirichletEigenbasisH1
end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/WeakConvergenceHilbert.lean`
open Filter Topology
open scoped InnerProductSpace
namespace WeakConv
open _root_.Library.WeakConv
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Weak lower semicontinuity of the norm** (frequently form): if `uⱼ ⇀ u` and
`‖uⱼ‖ ≤ c` for infinitely many `j`, then `‖u‖ ≤ c`.
Reuse rationale: ported reference infrastructure (`PDE/Background/FunctionalAnalysis/WeakConvergenceHilbert.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem WeakTendsto.norm_le_of_frequently {u : ℕ → H} {u₀ : H} (h : WeakTendsto u u₀) {c : ℝ}
    (hc : ∃ᶠ n in atTop, ‖u n‖ ≤ c) : ‖u₀‖ ≤ c := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖u₀‖ := by
    obtain ⟨n, hn⟩ := hc.exists
    exact lt_of_le_of_lt (norm_nonneg _) (lt_of_le_of_lt hn hlt)
  have ht : Tendsto (fun n => ⟪u n, u₀⟫_ℝ) atTop (𝓝 (‖u₀‖ * ‖u₀‖)) := by
    have := h.tendsto_inner u₀
    rwa [real_inner_self_eq_norm_mul_norm] at this
  have hev : ∀ᶠ n in atTop, c * ‖u₀‖ < ⟪u n, u₀⟫_ℝ :=
    ht.eventually_const_lt (by nlinarith)
  obtain ⟨n, hn, hn'⟩ := (hc.and_eventually hev).exists
  have : ⟪u n, u₀⟫_ℝ ≤ c * ‖u₀‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  linarith


section RCLike
variable {𝕜 : Type*} [RCLike 𝕜]
end RCLike
end WeakConv
end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/WeakTimeDerivativeLimit.lean`
open MeasureTheory Filter Topology
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/SpectralGalerkinLift.lean`
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
namespace DirichletEigenbasisH1
open _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1
variable (E : DirichletEigenbasisH1 a U hU)

/-- The derivatives of spectral coefficients are square integrable on `[0,T]`
(`cₖ' = (h, φₖ) − μₖ cₖ` a.e.).
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinLift.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_deriv_of_isSpectralCoeffs {m : ℕ} {h : L2TL2 d U T} {c : Fin m → ℝ → ℝ}
    (hc : E.IsSpectralCoeffsFromB1 T h c) (k : Fin m) :
    MemLp (deriv (c k)) 2 (volume.restrict (Icc (0:ℝ) T)) := by
  have h1 : MemLp (fun t => ⟪h t, WkpU.toLp (E.φ k).val⟫_ℝ) 2 (volume.restrict (Icc (0:ℝ) T)) := by
    have := (Lp.memLp h).inner_const (𝕜 := ℝ) (WkpU.toLp (E.φ k).val)
    exact this
  have h2 : MemLp (fun t => E.μ k * c k t) 2 (volume.restrict (Icc (0:ℝ) T)) := by
    have hcont : ContinuousOn (fun t => E.μ k * c k t) (Icc (0:ℝ) T) :=
      continuousOn_const.mul (hc.continuousOn k)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Icc) C ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun t ht => hC t ht
  refine (h1.sub h2).ae_eq ?_
  filter_upwards [hc.ode k] with t ht
  simp only [Pi.sub_apply]
  linarith

/-- The derivative approximant `wₘ = ∑ cₖ' φₖ` of spectral coefficients is in `L²(0,T;H¹₀)`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinLift.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem memLp_spectralApprox_deriv {m : ℕ} {h : L2TL2 d U T} {c : Fin m → ℝ → ℝ}
    (hc : E.IsSpectralCoeffsFromB1 T h c) :
    MemLp (fun t => E.spectralApproxFromB1 (fun k => deriv (c k)) t) 2
      (volume.restrict (Icc (0:ℝ) T)) := by
  simp only [_root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApproxFromB1, spectralApprox]
  exact memLp_finsetSum _ fun k _ => _root_.GraduateBatchB1.MeasureTheory.MemLp.smul_const (_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.memLp_deriv_of_isSpectralCoeffs E hc k) _

/-- The lift of `t ↦ ∑_{k<m} cₖ(t) φₖ` to `L²(0,T;H¹₀(U))`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinLift.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def spectralApproxLift {m : ℕ} (c : Fin m → ℝ → ℝ)
    (hmem : MemLp (fun t => E.spectralApproxFromB1 c t) 2 (volume.restrict (Icc (0:ℝ) T))) :
    L2TH10U d U hU T :=
  hmem.toLp _

/-- Compatibility alias for
`GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApproxLift`.
-/
private noncomputable abbrev _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApproxLiftFromB1 := @_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.spectralApproxLift

/-- The lift of the derivative approximant `wₘ = ∑ cₖ' φₖ`, as an element of `L²(0,T;H⁻¹)`
through the Gelfand inclusion `ι`.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/SpectralGalerkinLift.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def spectralApproxDerivLift {m : ℕ} {h : L2TL2 d U T} {c : Fin m → ℝ → ℝ}
    (hc : E.IsSpectralCoeffsFromB1 T h c) : L2TH10U_dual d U hU T :=
  H1U0_inclusion_Hinv.compLp (E.spectralApproxLiftFromB1 (fun k => deriv (c k))
    ((_root_.GraduateBatchB1.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1.memLp_spectralApprox_deriv (E := E)) hc))

section Form
variable (ha : ∀ i j, Measurable (a i j)) {Λ : ℝ}
  (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
  (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x)
include ha hΛ hsym

end Form
end DirichletEigenbasisH1

end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/GelfandTripleTimeTrace.lean`
open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace Interval
namespace Parabolic
open _root_.Library.Parabolic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}

end Parabolic
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityTimeTrace.lean`
open MeasureTheory Set Bornology
open scoped InnerProductSpace
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}

end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityUniqueness.lean`
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}

end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/WeakLimitClosedConvex.lean`
open Filter Topology MeasureTheory ENNReal
open scoped InnerProductSpace
namespace WeakConv
open _root_.Library.WeakConv
section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- **Closed convex sets are weakly sequentially closed** (real Hilbert space).
Reuse rationale: ported reference infrastructure (`PDE/Background/FunctionalAnalysis/WeakLimitClosedConvex.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem mem_of_weakTendsto_of_isClosed_convex {K : Set H} (hK : IsClosed K) (hKc : Convex ℝ K)
    {u : ℕ → H} {u₀ : H} (hu : ∀ n, u n ∈ K) (h : WeakTendsto u u₀) : u₀ ∈ K := by
  have hne : K.Nonempty := ⟨u 0, hu 0⟩
  obtain ⟨p, hpK, hp⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hKc u₀
  have hproj : ∀ w ∈ K, ⟪u₀ - p, w - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hKc hpK).mp hp
  -- `⟪u₀ - p, uₙ - p⟫ → ⟪u₀ - p, u₀ - p⟫`
  have ht : Tendsto (fun n => ⟪u n - p, u₀ - p⟫_ℝ) atTop (𝓝 ⟪u₀ - p, u₀ - p⟫_ℝ) := by
    have h1 := h.tendsto_inner (u₀ - p)
    have h2 : Tendsto (fun n => ⟪u n, u₀ - p⟫_ℝ - ⟪p, u₀ - p⟫_ℝ) atTop
        (𝓝 (⟪u₀, u₀ - p⟫_ℝ - ⟪p, u₀ - p⟫_ℝ)) := h1.sub tendsto_const_nhds
    simp_rw [← inner_sub_left] at h2
    exact h2
  have hle : ⟪u₀ - p, u₀ - p⟫_ℝ ≤ 0 :=
    le_of_tendsto' ht fun n => by rw [real_inner_comm]; exact hproj _ (hu n)
  have h0 : u₀ - p = 0 := by
    rw [real_inner_self_eq_norm_sq] at hle
    have : ‖u₀ - p‖ = 0 := by nlinarith [norm_nonneg (u₀ - p)]
    exact norm_eq_zero.mp this
  rw [sub_eq_zero.mp h0]
  exact hpK

end Hilbert
section Lp
variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p : ℝ≥0∞}
/-- The set of `L^p` functions with `‖w(t)‖ ≤ C` for a.e. `t`.
Reuse rationale: ported reference infrastructure (`PDE/Background/FunctionalAnalysis/WeakLimitClosedConvex.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def aeBoundedSet (μ : Measure α) (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] (C : ℝ) :
    Set (Lp E p μ) :=
  {w | ∀ᵐ t ∂μ, ‖w t‖ ≤ C}

/-- Reuse rationale: ported reference infrastructure (`PDE/Background/FunctionalAnalysis/WeakLimitClosedConvex.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem convex_aeBoundedSet [Fact (1 ≤ p)] (C : ℝ) : Convex ℝ (aeBoundedSet μ p E C) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  have h1 : (a • w₁ + b • w₂ : Lp E p μ) =ᵐ[μ] fun t => a • w₁ t + b • w₂ t := by
    filter_upwards [Lp.coeFn_add (a • w₁) (b • w₂), Lp.coeFn_smul a w₁, Lp.coeFn_smul b w₂]
      with t h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply]
  show ∀ᵐ t ∂μ, ‖(a • w₁ + b • w₂ : Lp E p μ) t‖ ≤ C
  filter_upwards [h1, hw₁, hw₂] with t ht ht₁ ht₂
  rw [ht]
  calc ‖a • w₁ t + b • w₂ t‖ ≤ ‖a • w₁ t‖ + ‖b • w₂ t‖ := norm_add_le _ _
    _ = a * ‖w₁ t‖ + b * ‖w₂ t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * C + b * C := add_le_add (mul_le_mul_of_nonneg_left ht₁ ha)
        (mul_le_mul_of_nonneg_left ht₂ hb)
    _ = C := by rw [← add_mul, hab, one_mul]

omit [NormedSpace ℝ E] in
/-- Reuse rationale: ported reference infrastructure (`PDE/Background/FunctionalAnalysis/WeakLimitClosedConvex.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem isClosed_aeBoundedSet [Fact (1 ≤ p)] (C : ℝ) :
    IsClosed (aeBoundedSet μ p E C) := by
  rw [← isSeqClosed_iff_isClosed]
  intro w wlim hw hlim
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hsn : Tendsto (fun n => eLpNorm (⇑(w n) - ⇑wlim) p μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' w wlim).mp hlim
  have hmeas : TendstoInMeasure μ (fun n => ⇑(w n)) atTop ⇑wlim :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 (fun n => Lp.aestronglyMeasurable (w n))
      (Lp.aestronglyMeasurable wlim) hsn
  obtain ⟨ns, -, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ t ∂μ, ∀ i, ‖w (ns i) t‖ ≤ C := ae_all_iff.mpr fun i => hw (ns i)
  show ∀ᵐ t ∂μ, ‖wlim t‖ ≤ C
  filter_upwards [hae, hall] with t ht hbd
  exact le_of_tendsto' ht.norm hbd

end Lp
section L2
variable {α H : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
/-- **Weak limits preserve a.e. bounds in `L²(μ; H)`**: if `uₖ ⇀ u` weakly and
`‖uₖ(t)‖ ≤ C` a.e. for every `k`, then `‖u(t)‖ ≤ C` a.e.
Reuse rationale: ported reference infrastructure (`PDE/Background/FunctionalAnalysis/WeakLimitClosedConvex.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem ae_norm_le_of_weakTendsto {u : ℕ → Lp H 2 μ} {ulim : Lp H 2 μ} (h : WeakTendsto u ulim)
    {C : ℝ} (hC : ∀ k, ∀ᵐ t ∂μ, ‖u k t‖ ≤ C) : ∀ᵐ t ∂μ, ‖ulim t‖ ≤ C :=
  mem_of_weakTendsto_of_isClosed_convex (K := aeBoundedSet μ 2 H C)
    (isClosed_aeBoundedSet (μ := μ) (p := 2) (E := H) C)
    (convex_aeBoundedSet (μ := μ) (p := 2) (E := H) C) (fun k => hC k) h

end L2
end WeakConv
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/WeakConvergenceBanach.lean`
open Filter Topology MeasureTheory Real
open scoped InnerProductSpace
namespace WeakConv
open _root_.Library.WeakConv
section NormedField
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X Y : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
end NormedField
section RealNormed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

end RealNormed
section L2Finite
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
end L2Finite
section Sine
end Sine
end WeakConv
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/LpWeakSequentialCompactness.lean`
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace WeakConv
open _root_.Library.WeakConv
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

end WeakConv
namespace LpDuality
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
end LpDuality
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/SpectralGalerkinLimit.lean`
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace WeakConv
open _root_.Library.WeakConv
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

end WeakConv
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}

section Form
variable (E : DirichletEigenbasisH1 a U hU) (ha : ∀ i j, Measurable (a i j)) {Λ : ℝ}
  (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
  (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x)
include hΛ hsym

end Form

namespace DirichletEigenbasisH1
open _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1
variable (E : DirichletEigenbasisH1 a U hU)

end DirichletEigenbasisH1

section Main
variable (E : DirichletEigenbasisH1 a U hU) (ha : ∀ i j, Measurable (a i j)) {Λ : ℝ}
  (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
  (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x)
include hΛ hsym

end Main

end Parabolic.ImprovedRegularity
end

section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}

end Parabolic.ImprovedRegularity
end

section
-- Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityH2Lift.lean` (selected declarations)
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section Lift
variable (R : Lp ℝ 2 (μU d U) →L[ℝ] H1U0 d U hU)
  (hreg : ∀ h : Lp ℝ 2 (μU d U), ∃ w₂ : Sobolev.H2H10 d U hU, Sobolev.H2H10.toH1U0 w₂ = R h)
end Lift
variable {m : ℕ} {Ω : Set (EN m)}

end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/W1pWeakCompactness.lean`
noncomputable section
open MeasureTheory Filter Topology WeakConv
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Sobolev
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Elliptic/DirichletDivergenceFormSmoothDomain.lean`
noncomputable section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Elliptic.DivForm
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)}
end Elliptic.DivForm
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

variable {m : ℕ} {Ω : Set (EN m)}

end Parabolic.ImprovedRegularity
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityH2Lift.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section Lift
variable (R : Lp ℝ 2 (μU d U) →L[ℝ] H1U0 d U hU)
  (hreg : ∀ h : Lp ℝ 2 (μU d U), ∃ w₂ : Sobolev.H2H10 d U hU, Sobolev.H2H10.toH1U0 w₂ = R h)
end Lift

variable {m : ℕ} {Ω : Set (EN m)}

end Parabolic.ImprovedRegularity
end

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable {m : ℕ} {Ω : Set (EN m)}

end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/WeakTimeDerivativeLimit.lean`
open MeasureTheory Filter Topology
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityDivergenceForm.lean`
open MeasureTheory Set Bornology
open scoped InnerProductSpace ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularitySmoothDomainsProof.lean`
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {T : ℝ}

section Empty
variable (hU0 : U = ∅)
include hU0
end Empty

end Parabolic.ImprovedRegularity
end


end Library

end GraduateBatchB1
