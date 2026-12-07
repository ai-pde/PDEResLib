import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic
import Mathlib.Topology.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sequences
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms

namespace GraduateBatchB1
open _root_.Library

/-!
# Divergence-form elliptic operators on `H¹₀(U)`: bilinear forms, Gårding, Lax–Milgram
# resolvent, Dirichlet eigenvalues and eigenbases, Galerkin method, heat decay, wave form

Adapted from the reference PDE snapshot (definitions concrete, with proofs where cheap):
`PDE/Methods/Galerkin/Parabolic/{ParabolicOperator,ParabolicFormProperties}.lean`,
`PDE/Equations/Elliptic/DivergenceForm/{WeakSolutions,LaxMilgramVariants,DirichletLinfCoefficients,
AdjointResolventLaxMilgram,EnergyEstimatesLinfCoefficients,FredholmResolventEstimate,
GardingSymmetrizedDrift}.lean`, `PDE/Equations/Elliptic/{GalerkinPoissonIntegralForm,
RayleighInfimumDomainEN}.lean`, `PDE/Regularity/Parabolic/{DirichletSpectralTheorem,
ImprovedRegularityDivergenceForm}.lean`, `PDE/Equations/Parabolic/HeatDecayRayleighC2.lean`,
`PDE/Equations/Hyperbolic/WaveDivergenceFormEnergySpace.lean`.

Encoding decisions (frozen): coefficients are plain functions `Fin d → Fin d → (Fin d → ℝ) → ℝ`
etc.; the general form `B[u,v] = ∫_U Σ aᵢⱼ ∂ᵢu ∂ⱼv + Σ bᵢ ∂ᵢu v + c u v` on `H¹₀(U)` is
`parabilinform P` for a measurable package `P : ParabolicCoeffs d` and, unbundled,
`Elliptic.driftForm a b c` (the same integral, `parabilinform_eq_driftForm`); the principal
part alone is `principalForm a`; continuous-bilinear-map versions (`bilinCLM`,
`principalFormCLM`, `waveFormCLM`) are what Lax–Milgram/Stone consume.
Porting note for provers: every sorry-bodied statement tagged `[tbnode: …]` cites the reference
declaration it adapts; that declaration has a complete proof in the cited file of the reference
snapshot (`../archon_harness/reference_data/source/PDE/…`).  Port it, copying the reference proof
and whatever reference dependencies it needs into `Contrib/B1/` under `namespace Library`.
-/

namespace Library
open _root_.Library

/-! ## Divergence-form elliptic theory: Gårding, Lax–Milgram, eigenbases, Galerkin, heat decay, wave form (B1 apparatus) -/

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/ParabolicFormProperties.lean`
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable (P : ParabolicCoeffs d)

end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/WeakSolutions.lean`
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/WeakSolutions.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp] lemma bilinCLM_apply (P : ParabolicCoeffs d) {M : ℝ} (hM : P.IsBounded M)
    (u v : H1U0 d U hU) :
    bilinCLM (hU := hU) P hM u v = parabilinform P u v := rfl

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/LaxMilgramVariants.lean`
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The operator `L + lam`: same coefficients with potential `c + lam`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/LaxMilgramVariants.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def _root_.GraduateBatchB1.Library.ParabolicCoeffs.shift (P : ParabolicCoeffs d) (lam : ℝ) :
    ParabolicCoeffs d where
  a := P.a
  b := P.b
  c := fun x => P.c x + lam
  aMeasurable := P.aMeasurable
  bMeasurable := P.bMeasurable
  cMeasurable := P.cMeasurable.add_const lam

end Elliptic
namespace Elliptic
open _root_.Library.Elliptic
end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/AdjointResolventLaxMilgram.lean`
open MeasureTheory Filter ParabolicCoeffs
open scoped InnerProductSpace
namespace Elliptic.Adjoint
open _root_.Library.Elliptic
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
/-- The shifted form `B_γ[u, φ] = B[u, φ] + γ ⟪ι u, ι φ⟫_L`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/AdjointResolventLaxMilgram.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def shiftedForm (B : H →L[ℝ] H →L[ℝ] ℝ) (ι : H →L[ℝ] L) (γ : ℝ) :
    H →L[ℝ] H →L[ℝ] ℝ :=
  B + γ • ((innerSL ℝ).bilinearComp ι ι : H →L[ℝ] H →L[ℝ] ℝ)

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The `L²` inclusion `H¹₀(U) →L L²(U)`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/AdjointResolventLaxMilgram.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def ιL2 : H1U0 d U hU →L[ℝ] Lp ℝ 2 (μU d U) :=
  WkpU.toLpCLM.comp (WkpU0 d 1 2 U hU).subtypeL

/-- Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/AdjointResolventLaxMilgram.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp] theorem ιL2_apply (u : H1U0 d U hU) : ιL2 (hU := hU) u = WkpU.toLp u.val := rfl


end Elliptic.Adjoint
end

section
-- Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/AdjointResolventLaxMilgram.lean` (selected declarations)
open MeasureTheory Filter ParabolicCoeffs
open scoped InnerProductSpace
namespace Elliptic.Adjoint
open _root_.Library.Elliptic
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic.Adjoint
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/CalculusMeasureTheory/EssentiallyBoundedRepresentative.lean`
open MeasureTheory
variable {X : Type*}
/-- Reuse rationale: ported reference infrastructure (`PDE/Background/CalculusMeasureTheory/EssentiallyBoundedRepresentative.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem boundedRep_ae_eq [MeasurableSpace X] {μ : Measure X} {a : X → ℝ} {Λ : ℝ}
    (h : ∀ᵐ x ∂μ, |a x| ≤ Λ) : boundedRep a Λ =ᵐ[μ] a := by
  filter_upwards [h] with x hx
  simp [boundedRep, hx]
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/EnergyEstimatesLinfCoefficients.lean`
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The `ParabolicCoeffs` package of `Lu = −Σᵢⱼ (aⁱʲ u_{xᵢ})_{xⱼ} + Σᵢ bⁱ u_{xᵢ} + c u` for `L∞`
data: entries `boundedRep (aⁱʲ) Λ`, drifts `boundedRep (bⁱ) Mb`, potential `boundedRep c Mc`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/EnergyEstimatesLinfCoefficients.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def linfCoeffs (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (b : Fin d → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℝ) → ℝ) (ha : ∀ i j, Measurable (a i j)) (hb : ∀ i, Measurable (b i))
    (hc : Measurable c) (Λ Mb Mc : ℝ) : ParabolicCoeffs d where
  a := fun i j => boundedRep (a i j) Λ
  b := fun i => boundedRep (b i) Mb
  c := boundedRep c Mc
  aMeasurable := fun i j => measurable_boundedRep (ha i j) Λ
  bMeasurable := fun i => measurable_boundedRep (hb i) Mb
  cMeasurable := measurable_boundedRep hc Mc

variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {b : Fin d → (Fin d → ℝ) → ℝ}
  {c : (Fin d → ℝ) → ℝ} {Λ Mb Mc : ℝ}


end Elliptic
end

section
-- Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/EnergyEstimatesLinfCoefficients.lean` (selected declarations)
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {b : Fin d → (Fin d → ℝ) → ℝ}
  {c : (Fin d → ℝ) → ℝ} {Λ Mb Mc : ℝ}

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/WeakSolutions.lean`
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Divergence-form elliptic coefficients: a coefficient matrix packaged as
`ParabolicCoeffs` with vanishing lower-order terms.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/WeakSolutions.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def IsSecondOrderOnly (P : ParabolicCoeffs d) : Prop :=
  (∀ i x, P.b i x = 0) ∧ (∀ x, P.c x = 0)

/-- For a second-order-only operator the bilinear form reduces to its
principal part.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/WeakSolutions.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
lemma parabilinform_of_secondOrderOnly (P : ParabolicCoeffs d)
    (h2 : IsSecondOrderOnly P) (u v : H1U0 d U hU) :
    parabilinform P u v
      = ∫ x, (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x) ∂(μU d U) := by
  unfold parabilinform
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [h2.1, h2.2]

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/CalculusMeasureTheory/EssentiallyBoundedRepresentative.lean`
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/DirichletLinfCoefficients.lean`
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/DirichletLinfCoefficients.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem dirichletCoeffs_isSecondOrderOnly (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (Λ : ℝ) :
    IsSecondOrderOnly (dirichletCoeffs a ha Λ) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {Λ : ℝ} (ha : ∀ i j, Measurable (a i j))
/-- A.e. on `Ω`, every entry of the package is the transposed entry of `a`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/DirichletLinfCoefficients.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem dirichletCoeffs_a_ae_eq (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ) :
    ∀ᵐ x ∂(μU d U), ∀ i j, (dirichletCoeffs a ha Λ).a i j x = a j i x := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  exact boundedRep_ae_eq (hΛ j i)

end Elliptic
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
-- Adapted from reference `PDE/Regularity/Parabolic/DirichletSpectralTheorem.lean` (selected declarations)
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
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Basis/RellichKondrachov.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Basis/SpectralEigenbasis.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityCoefficients.lean`
open MeasureTheory Set Bornology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Symmetry `B[u,v] = B[v,u]` for a.e.-symmetric coefficients.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/ImprovedRegularityCoefficients.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem principalForm_symm {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (h : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x) (u v : H1U0 d U hU) :
    principalForm a u v = principalForm a v u := by
  unfold principalForm
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hx j i]; ring

namespace IsSmoothSymmetricElliptic
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {lam Lam : ℝ}
end IsSmoothSymmetricElliptic
end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/CalculusMeasureTheory/EssentiallyBoundedRepresentative.lean`
section
open _root_.MeasureTheory
variable {X : Type*}
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/DirichletLinfCoefficients.lean`
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {Λ : ℝ} (ha : ∀ i j, Measurable (a i j))
/-- Each term `aᵢⱼ ∂ⱼu ∂ᵢv` of the source-form bilinear form is integrable on `Ω`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/DirichletLinfCoefficients.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem integrable_coeff_mul_partialU (ha : ∀ i j, Measurable (a i j))
    (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
    (i j : Fin d) (u v : H1U0 d U hU) :
    Integrable (fun x => a i j x * partialU j u x * partialU i v x) (μU d U) := by
  have h := coeff_integrable (boundedRep (a i j) Λ) (measurable_boundedRep (ha i j) Λ)
    (abs_boundedRep_le (a i j) Λ) (partialU j u) (partialU i v)
    (WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => j))
    (WkpU.weakDeriv_memLp v.val 1 (le_refl 1) (fun _ => i))
  refine h.congr ?_
  filter_upwards [boundedRep_ae_eq (hΛ i j)] with x hx
  rw [hx]

/-- The library bilinear form of the package is the source-form `B(u,v) = Σᵢⱼ ∫_Ω aᵢⱼ ∂ⱼu ∂ᵢv`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/DirichletLinfCoefficients.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem parabilinform_dirichletCoeffs (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
    (u v : H1U0 d U hU) :
    parabilinform (dirichletCoeffs a ha Λ) u v
      = ∑ i, ∑ j, ∫ x, a i j x * partialU j u x * partialU i v x ∂(μU d U) := by
  rw [parabilinform_of_secondOrderOnly _ (dirichletCoeffs_isSecondOrderOnly a ha Λ) u v]
  have hint := integrable_coeff_mul_partialU ha hΛ (u := u) (v := v)
  have h1 : ∫ x, (∑ i, ∑ j, (dirichletCoeffs a ha Λ).a i j x * partialU i u x * partialU j v x)
        ∂(μU d U)
      = ∫ x, (∑ i, ∑ j, a i j x * partialU j u x * partialU i v x) ∂(μU d U) := by
    refine integral_congr_ae ?_
    filter_upwards [dirichletCoeffs_a_ae_eq ha hΛ] with x hx
    simp_rw [hx]
    rw [Finset.sum_comm]
  rw [h1, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hint i j)

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/CompactSymmetricEigenbasis.lean`
open scoped InnerProductSpace
namespace CompactSymmetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end CompactSymmetric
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
/-- `principalFormCLM a u v = B[v, u]` (no symmetry needed; the package uses the transposed
index convention).
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletSpectralTheorem.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem principalFormCLM_apply (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ) (u v : H1U0 d U hU) :
    principalFormCLM (hU := hU) a ha Λ u v = principalForm a v u := by
  show parabilinform (dirichletCoeffs a ha Λ) u v = _
  rw [parabilinform_dirichletCoeffs ha hΛ u v]
  unfold principalForm
  have hint : ∀ i j, Integrable (fun x => a i j x * partialU i v x * partialU j u x) (μU d U) :=
    fun i j => (integrable_coeff_mul_partialU ha hΛ i j u v).congr
      (Eventually.of_forall fun x => by simp only; ring)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

/-- `principalFormCLM a u v = B[u, v]` for a.e.-symmetric coefficients.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletSpectralTheorem.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem principalFormCLM_apply_of_symm (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
    (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x) (u v : H1U0 d U hU) :
    principalFormCLM (hU := hU) a ha Λ u v = principalForm a u v := by
  rw [principalFormCLM_apply ha hΛ, principalForm_symm hsym]

/-- The symmetric form is symmetric as a bilinear map.
Reuse rationale: ported reference infrastructure (`PDE/Regularity/Parabolic/DirichletSpectralTheorem.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem principalFormCLM_symm (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
    (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x) (u v : H1U0 d U hU) :
    principalFormCLM (hU := hU) a ha Λ u v = principalFormCLM (hU := hU) a ha Λ v u := by
  rw [principalFormCLM_apply_of_symm ha hΛ hsym, principalFormCLM_apply_of_symm ha hΛ hsym,
    principalForm_symm hsym]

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
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
open Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Parabolic.ImprovedRegularity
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
/-- **Coefficient hypotheses** of Evans §7.1.3 (45) for the symmetric divergence-form operator:
`aⁱʲ` smooth on a neighbourhood of `Ū` (the extension reading of `C^∞(Ū)`), symmetric on `Ū`,
and uniformly elliptic with `λ|ξ|² ≤ aⁱʲ(x) ξᵢ ξⱼ ≤ Λ|ξ|²` on `Ū`, `0 < λ ≤ Λ`. -/
def IsSmoothSymmetricElliptic (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (U : Set (Fin d → ℝ))
    (lam Lam : ℝ) : Prop :=
  (∃ O : Set (Fin d → ℝ), IsOpen O ∧ closure U ⊆ O ∧ ∀ i j, ContDiffOn ℝ ∞ (a i j) O) ∧
  (∀ i j, ∀ x ∈ closure U, a i j x = a j i x) ∧
  0 < lam ∧ lam ≤ Lam ∧
  (∀ x ∈ closure U, ∀ ξ : Fin d → ℝ,
    lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j ∧
    ∑ i, ∑ j, a i j x * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2)

end Parabolic.ImprovedRegularity
end

section
-- Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityGlobalElliptic.lean` (selected declarations)
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+}
namespace IsSmoothSymmetricElliptic
variable {U : Set (Fin d → ℝ)} {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {lam Lam : ℝ}

end IsSmoothSymmetricElliptic
end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityCoefficients.lean`
open MeasureTheory Set Bornology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
namespace IsSmoothSymmetricElliptic
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {lam Lam : ℝ}

end IsSmoothSymmetricElliptic
end Parabolic.ImprovedRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityGlobalElliptic.lean`
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+}

namespace IsSmoothSymmetricElliptic
variable {U : Set (Fin d → ℝ)} {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {lam Lam : ℝ}

end IsSmoothSymmetricElliptic
end Parabolic.ImprovedRegularity
end

section
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+}
namespace IsSmoothSymmetricElliptic
variable {U : Set (Fin d → ℝ)} {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {lam Lam : ℝ}

end IsSmoothSymmetricElliptic
end Parabolic.ImprovedRegularity
end

section
-- Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityUniqueness.lean` (selected declarations)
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
-- [B1 prover port] Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityCoefficients.lean`
open MeasureTheory Set Bornology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

namespace IsSmoothSymmetricElliptic
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {lam Lam : ℝ}

end IsSmoothSymmetricElliptic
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
-- Adapted from reference `PDE/Equations/Elliptic/GalerkinPoissonIntegralForm.lean` (selected declarations)
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DirichletPrinciple.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- `|a(u,w)| ≤ d ‖u‖ ‖w‖` (Cauchy–Schwarz and `‖∂ᵢu‖_{L²} ≤ ‖u‖_{H¹}`).
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DirichletPrinciple.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem abs_dirichletForm_le (u w : WkpU d 1 2 U hU) :
    |dirichletForm u w| ≤ (Fintype.card (Fin d)) * ‖u‖ * ‖w‖ := by
  unfold dirichletForm
  calc |∑ i, ⟪gradComp u i, gradComp w i⟫_ℝ|
      ≤ ∑ i, |⟪gradComp u i, gradComp w i⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖gradComp u i‖ * ‖gradComp w i‖ :=
        Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _
    _ ≤ ∑ _i : Fin d, ‖u‖ * ‖w‖ := by
        apply Finset.sum_le_sum; intro i _
        exact mul_le_mul
          (WkpU.norm_derivtoLp_le u 1 le_rfl _)
          (WkpU.norm_derivtoLp_le w 1 le_rfl _)
          (norm_nonneg _) (norm_nonneg _)
    _ = ↑(Fintype.card (Fin d)) * ‖u‖ * ‖w‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/PoissonWeakSolution.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The Dirichlet form on the Hilbert space `H¹₀(U)`, as a continuous bilinear map.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/PoissonWeakSolution.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def dirichletFormCLM : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : H1U0 d U hU => dirichletForm u.val v.val)
      (fun u₁ u₂ v => dirichletForm_add_left u₁.val u₂.val v.val)
      (fun c u v => (dirichletForm_smul_left c u.val v.val).trans (smul_eq_mul c _).symm)
      (fun u v₁ v₂ => dirichletForm_add_right u.val v₁.val v₂.val)
      (fun c u v => (dirichletForm_smul_right u.val c v.val).trans (smul_eq_mul c _).symm))
    (Fintype.card (Fin d))
    (fun u v => by
      show ‖dirichletForm u.val v.val‖ ≤ (Fintype.card (Fin d)) * ‖u‖ * ‖v‖
      rw [Real.norm_eq_abs]
      exact abs_dirichletForm_le u.val v.val)

/-- Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/PoissonWeakSolution.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp] theorem dirichletFormCLM_apply (u v : H1U0 d U hU) :
    dirichletFormCLM (hU := hU) u v = dirichletForm u.val v.val := rfl

/-- Under the Poincaré inequality `‖u‖²_{L²} ≤ C_P E(u)`, the full `H¹` norm is controlled by the
Dirichlet energy: `‖u‖²_{H¹} ≤ (1 + C_P) E(u)`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/PoissonWeakSolution.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem norm_sq_le_dirichletEnergy_of_poincare {Cp : ℝ} (u : H1U0 d U hU)
    (hP : ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2) :
    ‖u‖ ^ 2 ≤ (1 + Cp) * dirichletEnergy u.val := by
  rw [H1_norm_sq_split u, ← dirichletEnergy_eq_sum_multiIndex] at *
  linarith

/-- **Weak solution of the Poisson–Dirichlet problem**: `u ∈ H¹₀(U)` with
`∫_U Du · Dv = ∫_U f v` for every `v ∈ H¹₀(U)`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/PoissonWeakSolution.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def IsWeakSolutionPoisson (f : Lp ℝ 2 (μU d U)) (u : H1U0 d U hU) : Prop :=
  ∀ v : H1U0 d U hU, dirichletForm u.val v.val = ⟪f, WkpU.toLp v.val⟫_ℝ

/-- Testing the weak formulation with `v = u`: `E(u) = ⟪f, u⟫_{L²}`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/PoissonWeakSolution.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem IsWeakSolutionPoisson.dirichletEnergy_eq {f : Lp ℝ 2 (μU d U)} {u : H1U0 d U hU}
    (hu : IsWeakSolutionPoisson f u) : dirichletEnergy u.val = ⟪f, WkpU.toLp u.val⟫_ℝ := by
  rw [← dirichletForm_self]; exact hu u

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/GalerkinPoisson.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- **Galerkin approximation of level `m`**: `uₘ = Σ_{k<m} dₘᵏ wₖ` and
`∫ Duₘ · Dwₖ = ∫ f wₖ` for `k < m`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/GalerkinPoisson.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
structure IsGalerkinApprox (f : Lp ℝ 2 (μU d U)) (w : ℕ → H1U0 d U hU) (m : ℕ)
    (um : H1U0 d U hU) : Prop where
  /-- There exists `dcoef : Fin m → ℝ` such that `um` expands as the sum `∑ k : Fin m, dcoef k • w
  k`. -/
  mem_span : ∃ dcoef : Fin m → ℝ, um = ∑ k : Fin m, dcoef k • w k
  /-- For every `k : Fin m`, `dirichletForm um.val (w k).val` equals `⟪f, WkpU.toLp (w k).val⟫_ℝ`.
  -/
  galerkin_eq : ∀ k : Fin m, dirichletForm um.val (w k).val = ⟪f, WkpU.toLp (w k).val⟫_ℝ

/-- `a(u, Σ cₖ vₖ) = Σ cₖ a(u, vₖ)`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/GalerkinPoisson.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem dirichletForm_sum_smul_right (u : H1U0 d U hU) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → H1U0 d U hU) :
    dirichletForm u.val (∑ k ∈ s, c k • v k).val = ∑ k ∈ s, c k * dirichletForm u.val (v k).val := by
  have h : ∀ x : H1U0 d U hU, dirichletForm u.val x.val = dirichletFormCLM (hU := hU) u x :=
    fun x => rfl
  simp only [h, map_sum, map_smul, smul_eq_mul]

/-- `⟪f, ι(Σ cₖ vₖ)⟫ = Σ cₖ ⟪f, ι vₖ⟫`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/GalerkinPoisson.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem inner_toLp_sum_smul (f : Lp ℝ 2 (μU d U)) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → H1U0 d U hU) :
    ⟪f, WkpU.toLp (∑ k ∈ s, c k • v k).val⟫_ℝ = ∑ k ∈ s, c k * ⟪f, WkpU.toLp (v k).val⟫_ℝ := by
  have h : ∀ x : H1U0 d U hU, ⟪f, WkpU.toLp x.val⟫_ℝ = L2ToHinvCLM f x := fun x => rfl
  simp only [h, map_sum, map_smul, smul_eq_mul]

/-- **Energy identity**: testing the Galerkin equations with `uₘ` itself, `∫|Duₘ|² = ∫ f uₘ`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/GalerkinPoisson.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem IsGalerkinApprox.dirichletEnergy_eq {f : Lp ℝ 2 (μU d U)} {w : ℕ → H1U0 d U hU} {m : ℕ}
    {um : H1U0 d U hU} (h : IsGalerkinApprox f w m um) :
    dirichletEnergy um.val = ⟪f, WkpU.toLp um.val⟫_ℝ := by
  obtain ⟨c, hc⟩ := h.mem_span
  calc dirichletEnergy um.val = dirichletForm um.val um.val := (dirichletForm_self _).symm
    _ = dirichletForm um.val (∑ k : Fin m, c k • w k).val := by rw [← hc]
    _ = ∑ k : Fin m, c k * dirichletForm um.val (w k).val :=
        dirichletForm_sum_smul_right um Finset.univ c (fun k => w k)
    _ = ∑ k : Fin m, c k * ⟪f, WkpU.toLp (w k).val⟫_ℝ :=
        Finset.sum_congr rfl fun k _ => by rw [h.galerkin_eq k]
    _ = ⟪f, WkpU.toLp (∑ k : Fin m, c k • w k).val⟫_ℝ :=
        (inner_toLp_sum_smul f Finset.univ c (fun k => w k)).symm
    _ = ⟪f, WkpU.toLp um.val⟫_ℝ := by rw [← hc]

/-- **Uniform energy bound**: under the Poincaré inequality with constant `C_P`,
`‖uₘ‖²_{H¹} ≤ (1 + C_P) C_P ‖f‖²`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/GalerkinPoisson.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem IsGalerkinApprox.norm_sq_le {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2)
    {f : Lp ℝ 2 (μU d U)} {w : ℕ → H1U0 d U hU} {m : ℕ} {um : H1U0 d U hU}
    (h : IsGalerkinApprox f w m um) :
    ‖um‖ ^ 2 ≤ (1 + Cp) * Cp * ‖f‖ ^ 2 := by
  set E := dirichletEnergy um.val with hE
  have hEnn : 0 ≤ E := dirichletEnergy_nonneg _
  have hP : ‖WkpU.toLp um.val‖ ^ 2 ≤ Cp * E := by
    have := hPoincare um
    rwa [← dirichletEnergy_eq_sum_multiIndex] at this
  have hH1 : ‖um‖ ^ 2 ≤ (1 + Cp) * E := norm_sq_le_dirichletEnergy_of_poincare um (hPoincare um)
  -- `E = ⟪f, uₘ⟫ ≤ ‖f‖ ‖uₘ‖_{L²}`, so `E² ≤ ‖f‖² C_P E`, hence `E ≤ C_P ‖f‖²`
  have hCS : E ≤ ‖f‖ * ‖WkpU.toLp um.val‖ := by
    rw [hE, h.dirichletEnergy_eq]; exact real_inner_le_norm _ _
  have hEsq : E ^ 2 ≤ ‖f‖ ^ 2 * (Cp * E) := by
    calc E ^ 2 ≤ (‖f‖ * ‖WkpU.toLp um.val‖) ^ 2 := pow_le_pow_left₀ hEnn hCS 2
      _ = ‖f‖ ^ 2 * ‖WkpU.toLp um.val‖ ^ 2 := by ring
      _ ≤ ‖f‖ ^ 2 * (Cp * E) := mul_le_mul_of_nonneg_left hP (sq_nonneg _)
  have hEle : E ≤ Cp * ‖f‖ ^ 2 := by
    rcases hEnn.lt_or_eq with hpos | hzero
    · have : E * E ≤ (Cp * ‖f‖ ^ 2) * E := by nlinarith [hEsq]
      exact le_of_mul_le_mul_right this hpos
    · rw [← hzero]; positivity
  calc ‖um‖ ^ 2 ≤ (1 + Cp) * E := hH1
    _ ≤ (1 + Cp) * (Cp * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hEle (by linarith)
    _ = (1 + Cp) * Cp * ‖f‖ ^ 2 := by ring

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/LaplacePotentialLaxMilgram.lean`
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/LaplaceResolventEstimate.lean`
open MeasureTheory
open scoped InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/PoissonDirichletPrincipleIntegralForm.lean`
open MeasureTheory
open scoped InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/GalerkinPoissonIntegralForm.lean`
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}


end Elliptic
end

section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}


end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/PoissonWeakSolution.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/GalerkinPoissonIntegralForm.lean`
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
-- Adapted from reference `PDE/Equations/Elliptic/RayleighInfimumDomainEN.lean` (selected declarations)
noncomputable section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone
namespace Elliptic
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)}

variable (hΩ : IsOpen Ω)
end Elliptic
end
end

section
-- Adapted from reference `PDE/Equations/Parabolic/HeatDecayRayleighC2.lean` (selected declarations)
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian
open GeneralizedDivergenceStandalone
namespace Parabolic
open _root_.Library.Parabolic
variable {m : ℕ} {Ω : Set (EN m)}
namespace IsDirichletHeatSolutionIcc
variable {O : Set (EN m)} {T : ℝ} {u : EN m → ℝ → ℝ}
end IsDirichletHeatSolutionIcc
/-- **`C²` solution of the homogeneous Dirichlet heat equation on `Ū × [0,∞)`**: `u` is jointly `C²`
on `O × [0,∞)` for an open neighbourhood `O` of `Ū` (the standard extension reading of
`u ∈ C²(Ū × [0,∞))`), satisfies `∂ₜu = Δu` in `U × (0,∞)` (Mathlib's Laplacian `Δ`) and `u = 0`
on `∂U × [0,∞)`. -/
structure IsC2DirichletHeatSolution (U : Set (EN m)) (u : EN m → ℝ → ℝ) : Prop where
  /-- `u ∈ C²(Ū × [0,∞))`: jointly `C²` on `O × [0,∞)`, `O ⊇ Ū` open. -/
  c2 : ∃ O : Set (EN m), IsOpen O ∧ closure U ⊆ O ∧
    ContDiffOn ℝ 2 (fun p : EN m × ℝ => u p.1 p.2) (O ×ˢ Ici 0)
  /-- `∂ₜu = Δu` in `U × (0,∞)`. -/
  heat : ∀ x ∈ U, ∀ t : ℝ, 0 < t → HasDerivAt (u x) (Δ (fun y => u y t) x) t
  /-- `u = 0` on `∂U × [0,∞)`. -/
  bc : ∀ x ∈ frontier U, ∀ t : ℝ, 0 ≤ t → u x t = 0

namespace IsC2DirichletHeatSolution
variable {U : Set (EN m)} {u : EN m → ℝ → ℝ}

end IsC2DirichletHeatSolution
end Parabolic
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`
noncomputable section
namespace GeneralizedDivergenceStandalone
open _root_.Library.GeneralizedDivergenceStandalone
section
variable (m : ℕ)
variable {m}
variable (f : EM m → ℝ) (U : Set (EM m))
variable {f U}
end
section
open MeasureTheory Measure Module Matrix
open scoped RealInnerProductSpace
variable {m : ℕ} (p : EM m) (c : ℝ)
end
section
open MeasureTheory Measure
open scoped ENNReal NNReal
variable {m : ℕ} (f : EM m → ℝ)
variable {f} {U Q : Set (EM m)} {zQ : EM m} {ε : ℝ}
end
section
open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal
variable {m : ℕ}
section Dyadic
variable {U : Set (EM m)} {σ : ℝ}
end Dyadic
end
section
open MeasureTheory Measure Set
variable {m : ℕ}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
variable {m : ℕ}
variable {Ω : Set (EN m)}
namespace CylinderChart
open _root_.Library.GeneralizedDivergenceStandalone.CylinderChart
end CylinderChart
section NormalTheory
variable (c : CylinderChart Ω) {z : (EM m)}
end NormalTheory
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology Manifold
variable {m : ℕ}
section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

end Generic

end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology
variable {m : ℕ}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology Manifold
variable {m : ℕ}
variable {Ω : Set (EN m)}

end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
variable {m : ℕ}
end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology
variable {m : ℕ}
variable {Ω : Set (EN m)}
/-- The divergence `div F = Σᵢ ⟨DF(eᵢ), eᵢ⟩` of a vector field, via the
standard orthonormal basis (basis-independent: it is the trace of
`DF`).
Reuse rationale: ported reference infrastructure (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def div (F : (EN m) → (EN m)) (x : (EN m)) : ℝ :=
  ∑ i, ⟪fderiv ℝ F x (stdOrthonormalBasis ℝ (EN m) i), stdOrthonormalBasis ℝ (EN m) i⟫

end
section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
variable {m : ℕ} {Ω : Set (EN m)}

variable {ν : EN m → EN m}
/-- The Laplacian `Δu = div (∇u)` — for `C²` functions this is the trace
of the Hessian, i.e. the classical `Σᵢ ∂²u/∂xᵢ²`.
Reuse rationale: ported reference infrastructure (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def laplacian (u : EN m → ℝ) (x : EN m) : ℝ :=
  div (fun y => gradient u y) x

end
end GeneralizedDivergenceStandalone
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/ODEMethods/GronwallInequalities.lean`
open Set
namespace Gronwall
/-- The integrating factor `g(τ) = E(τ) e^{−Cτ}` has derivative `(E' − C E) e^{−Cτ}`.
Reuse rationale: ported reference infrastructure (`PDE/Methods/ODEMethods/GronwallInequalities.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem hasDerivAt_mul_exp_neg {E : ℝ → ℝ} {E' C τ : ℝ} (hE : HasDerivAt E E' τ) :
    HasDerivAt (fun τ => E τ * Real.exp (-C * τ)) ((E' - C * E τ) * Real.exp (-C * τ)) τ := by
  have he : HasDerivAt (fun τ : ℝ => Real.exp (-C * τ)) (Real.exp (-C * τ) * -C) τ :=
    (Real.hasDerivAt_exp (-C * τ)).comp τ
      (((hasDerivAt_id' τ).const_mul (-C)).congr_deriv (mul_one _))
  have h : HasDerivAt (fun τ => E τ * Real.exp (-C * τ))
      (E' * Real.exp (-C * τ) + E τ * (Real.exp (-C * τ) * -C)) τ := hE.mul he
  exact h.congr_deriv (by ring)

end Gronwall
namespace Gronwall
end Gronwall
namespace Gronwall
end Gronwall
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Parabolic/DynamicBoundaryEnergy.lean`
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone
namespace Parabolic
open _root_.Library.Parabolic
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

namespace IsDynamicBCHeatSolution
variable {O : Set (EN m)} {a b : EN m → ℝ} {w wt : EN m → ℝ → ℝ}
end IsDynamicBCHeatSolution
end Parabolic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Parabolic/EnergyDecayFinite.lean`
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone
namespace Parabolic
open _root_.Library.Parabolic
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}
/-- A classical solution of the Dirichlet heat equation on `Ω × (0, T]`: time slices `C²`
on the open neighbourhood `O` of `closure Ω`, homogeneous Dirichlet condition, the heat
equation `u_t = Δu`, continuity of `u` on `closure Ω × [0, T]` and of the Laplacian slice
on `closure Ω × (0, T]`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Parabolic/EnergyDecayFinite.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
structure IsDirichletHeatSolutionIcc (Ω O : Set (EN m)) (T : ℝ) (u : EN m → ℝ → ℝ) : Prop where
  /-- For every `t ∈ Ioc 0 T`, the map `fun y => u y t` is twice continuously differentiable on
  `O`. -/
  slice : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun y => u y t) O
  /-- For every `x ∈ frontier Ω`, for every `t ∈ Ioc 0 T`, `u x t` vanishes. -/
  bc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc 0 T, u x t = 0
  /-- For every `x ∈ Ω`, for every `t ∈ Ioc 0 T`, the derivative of `u x` at `t` is `laplacian
  (fun y => u y t) x`. -/
  heat : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, HasDerivAt (u x) (laplacian (fun y => u y t) x) t
  /-- `(fun p : EN m × ℝ => u p.1 p.2)` is continuous on `closure Ω ×ˢ Icc 0 T`. -/
  cont : ContinuousOn (fun p : EN m × ℝ => u p.1 p.2) (closure Ω ×ˢ Icc 0 T)
  /-- `(fun p : EN m × ℝ => laplacian (fun y => u y p.2) p.1)` is continuous on `closure Ω ×ˢ Ioc
  0 T`. -/
  lap_cont : ContinuousOn (fun p : EN m × ℝ => laplacian (fun y => u y p.2) p.1)
    (closure Ω ×ˢ Ioc 0 T)

namespace IsDirichletHeatSolutionIcc
variable {O : Set (EN m)} {T : ℝ} {u : EN m → ℝ → ℝ}
end IsDirichletHeatSolutionIcc
end Parabolic
end

section
-- [B1 prover port] Adapted from reference `PDE/Basics/Heat/HeatKernelND.lean`
open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval
namespace Heat
/-- Reuse rationale: ported reference infrastructure (`PDE/Basics/Heat/HeatKernelND.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable (α t : ℝ)
/-- Reuse rationale: ported reference infrastructure (`PDE/Basics/Heat/HeatKernelND.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def div_field {n : ℕ} (F : E n → E n) (x : E n) : ℝ :=
  LinearMap.trace ℝ (E n) (fderiv ℝ F x)

/-- Reuse rationale: ported reference infrastructure (`PDE/Basics/Heat/HeatKernelND.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def laplacian {n : ℕ} (u : E n → ℝ) (x : E n) : ℝ :=
  div_field (gradient u) x

/-- Reuse rationale: ported reference infrastructure (`PDE/Basics/Heat/HeatKernelND.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def heatKND (α : ℝ) : ℝ := 4 * Real.pi * α

/-- Reuse rationale: ported reference infrastructure (`PDE/Basics/Heat/HeatKernelND.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp]
noncomputable def aND (α : ℝ) (t : ℝ) : ℝ := 1 / (4 * α * t)

/-- Reuse rationale: ported reference infrastructure (`PDE/Basics/Heat/HeatKernelND.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp]
noncomputable def cND (n : ℕ) (α : ℝ) (t : ℝ) : ℝ := 1 / (Real.sqrt ((heatKND α) * t))^n

section Derivatives
end Derivatives
end Heat
end

section
-- [B1 prover port] Adapted from reference `PDE/Basics/LaplacianBridge.lean`
open InnerProductSpace Laplacian
open scoped RealInnerProductSpace
open Heat
namespace Basics

namespace GeneralizedDivergenceStandalone

end GeneralizedDivergenceStandalone
end Basics
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Parabolic/SmoothDirichletHeatSolution.lean`
open MeasureTheory Set Bornology Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian
open GeneralizedDivergenceStandalone
namespace Parabolic
open _root_.Library.Parabolic
variable {m : ℕ}

/-- **Smooth solution of the homogeneous Dirichlet heat equation on `U × (0,T]`**: `u` is continuous
on `Ū × [0,T]`, jointly `C^∞` on `O × (0,T]` for an open neighbourhood `O` of `Ū`, satisfies
`∂ₜu = Δu` on `U × (0,T]` (one-sided in time at `t = T`) and `u = 0` on `∂U × [0,T]`.
Reuse rationale: ported reference infrastructure (`PDE/Equations/Parabolic/SmoothDirichletHeatSolution.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
structure IsSmoothDirichletHeatSolutionIcc (U : Set (EN m)) (T : ℝ) (u : EN m → ℝ → ℝ) : Prop where
  /-- `u ∈ C(Ū × [0,T])`. -/
  cont : ContinuousOn (fun p : EN m × ℝ => u p.1 p.2) (closure U ×ˢ Icc 0 T)
  /-- `u` is smooth on `(0,T] × Ū` (jointly `C^∞` on `O × (0,T]`, `O ⊇ Ū` open). -/
  smooth : ∃ O : Set (EN m), IsOpen O ∧ closure U ⊆ O ∧
    ContDiffOn ℝ ∞ (fun p : EN m × ℝ => u p.1 p.2) (O ×ˢ Ioc 0 T)
  /-- `∂ₜu = Δu` in `(0,T] × U` (Mathlib's `Δ`; one-sided in time at `t = T`). -/
  heat : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivWithinAt (u x) (Δ (fun y => u y t) x) (Ioc 0 T) t
  /-- `u = 0` on `[0,T] × ∂U`. -/
  bc : ∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, u x t = 0

namespace IsSmoothDirichletHeatSolutionIcc
variable {U : Set (EN m)} {T : ℝ} {u : EN m → ℝ → ℝ} {ν : EN m → EN m}

end IsSmoothDirichletHeatSolutionIcc
end Parabolic
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/CalculusMeasureTheory/JointRegularitySlices.lean`
open Set Filter Topology
namespace JointRegularity
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

end JointRegularity
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Parabolic/HeatEnergyConstancySmooth.lean`
open MeasureTheory Set Bornology Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian
open GeneralizedDivergenceStandalone
namespace Parabolic
open _root_.Library.Parabolic
variable {m : ℕ} {Ω O : Set (EN m)} {ν : EN m → EN m} {u : EN m → ℝ → ℝ}

end Parabolic
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
instance : IsFiniteMeasureOnCompacts (μU d univ) := by
  rw [μU_univ]; infer_instance

/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
instance : (μU d univ).IsAddHaarMeasure := by
  rw [μU_univ]; infer_instance

/-- The `i`-th partial derivative of a (differentiable) function on `ℝᵈ`.
Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def partialDeriv (i : Fin d) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ φ x (Pi.single i 1)

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/BoundedDomainSmoothElements.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- Reuse rationale: ported reference infrastructure (`PDE/FunctionSpaces/SobolevSpace/BoundedDomainSmoothElements.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem derivAlong_eq_partialDeriv (φ : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    derivAlong φ (fun _ => i) x = partialDeriv i φ x := by
  simp only [derivAlong, partialDeriv, iteratedFDeriv_one_apply, unitSeq]

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`
noncomputable section
open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
open _root_.Library.Sobolev
open _root_.Library.Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)}

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω)

end Sobolev.DomainEN
end
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/ZeroElement.lean`
open MeasureTheory ENNReal
variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/SmoothClassZeroBoundary.lean`
open MeasureTheory
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/RayleighQuotient.lean`
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/PoissonWeakSolution.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/FirstEigenvalue.lean`
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/PoincareClosedSubspace.lean`
open MeasureTheory ENNReal Filter Topology
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section Components
variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Components
end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/PoincareCompactEmbedding.lean`
open MeasureTheory ENNReal Filter Topology
open scoped InnerProductSpace
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DirichletPrincipleExplicit.lean`
open MeasureTheory
open scoped ContDiff ENNReal
section TestFunctions
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
end TestFunctions
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/L2OrthonormalCompleteSystem.lean`
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace L2System
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
/-- Reuse rationale: ported reference infrastructure (`PDE/Background/FunctionalAnalysis/L2OrthonormalCompleteSystem.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
theorem inner_toLp {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp [hfx, hgx, mul_comm]

variable {ι : Type*} {φ : ι → α → ℝ}
/-- A **complete orthonormal system** of functions in `L²(μ)`: each `φ i ∈ L²(μ)`,
`∫ φ i φ j dμ = δᵢⱼ`, and the only `g ∈ L²(μ)` orthogonal to every `φ i` is `g = 0` a.e.
Reuse rationale: ported reference infrastructure (`PDE/Background/FunctionalAnalysis/L2OrthonormalCompleteSystem.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
structure IsOrthonormalComplete (μ : Measure α) (φ : ι → α → ℝ) : Prop where
  /-- For every `i`, `φ i` belongs to $L^2$ with respect to `μ`. -/
  memLp : ∀ i, MemLp (φ i) 2 μ
  /-- For every `i`, `∫ x, φ i x * φ i x ∂μ` equals one. -/
  norm_sq : ∀ i, ∫ x, φ i x * φ i x ∂μ = 1
  /-- For every `i j`, if `i` differs from `j`, then `∫ x, φ i x * φ j x ∂μ` vanishes. -/
  orth : ∀ i j, i ≠ j → ∫ x, φ i x * φ j x ∂μ = 0
  /-- A real $L^2$ function orthogonal to every `φ i` vanishes almost everywhere. -/
  complete : ∀ g : α → ℝ, MemLp g 2 μ → (∀ i, ∫ x, g x * φ i x ∂μ = 0) → g =ᵐ[μ] 0

namespace IsOrthonormalComplete
variable (h : IsOrthonormalComplete μ φ)
end IsOrthonormalComplete
end L2System
namespace L2System
open scoped NNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*} {φ : ι → α → ℝ}
namespace IsOrthonormalComplete
variable (h : IsOrthonormalComplete μ φ)
end IsOrthonormalComplete
end L2System
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/RayleighFirstVariation.lean`
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/RayleighInfimumDomainEN.lean`
noncomputable section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone Sobolev.DomainEN
namespace Elliptic
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)}
variable (hΩ : IsOpen Ω)

end Elliptic
end
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Parabolic/HeatDecayRayleighInfimum.lean`
open MeasureTheory Set Bornology Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian
open GeneralizedDivergenceStandalone
namespace Parabolic
open _root_.Library.Parabolic
variable {m : ℕ} {U : Set (EN m)} {u : EN m → ℝ → ℝ}

namespace IsSmoothDirichletHeatSolution
end IsSmoothDirichletHeatSolution
end Parabolic
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/CalculusMeasureTheory/DistanceCutoff.lean`
open MeasureTheory Metric Set Filter Topology
open scoped Convolution ContDiff
namespace Cutoff
section Clamp
variable {E : Type*} [PseudoMetricSpace E]

end Clamp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Cutoff
namespace Cutoff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Cutoff
end

section
-- [B1 prover port] Adapted from reference `PDE/Basics/Laplace/GreenIdentityBoundaryVanishing.lean`
open MeasureTheory Set Bornology Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
open GeneralizedDivergenceStandalone
namespace Laplace
variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

end Laplace
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Parabolic/HeatDecayRayleighC2.lean`
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian
open GeneralizedDivergenceStandalone
namespace Parabolic
open _root_.Library.Parabolic
variable {m : ℕ} {Ω : Set (EN m)}

namespace IsDirichletHeatSolutionIcc
variable {O : Set (EN m)} {T : ℝ} {u : EN m → ℝ → ℝ}

end IsDirichletHeatSolutionIcc
namespace IsC2DirichletHeatSolution
variable {U : Set (EN m)} {u : EN m → ℝ → ℝ}


end IsC2DirichletHeatSolution
end Parabolic
end

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian
open GeneralizedDivergenceStandalone
namespace Parabolic
open _root_.Library.Parabolic
variable {m : ℕ} {Ω : Set (EN m)}
namespace IsC2DirichletHeatSolution
variable {U : Set (EN m)} {u : EN m → ℝ → ℝ}

end IsC2DirichletHeatSolution
end Parabolic
end

section
-- Adapted from reference `PDE/Equations/Hyperbolic/WaveDivergenceFormEnergySpace.lean` (selected declarations)
open MeasureTheory Set Bornology Filter
open scoped InnerProductSpace ENNReal ContDiff
namespace Hyperbolic.WaveDivergenceForm
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
open Classical in
/-- `a` on `closure U`, `0` outside. -/
noncomputable def truncClosure (U : Set (Fin d → ℝ)) (a : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => if x ∈ closure U then a x else 0

open Classical in
/-- `c` on `U`, `0` outside. -/
noncomputable def truncOpen (U : Set (Fin d → ℝ)) (c : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => if x ∈ U then c x else 0

/-- If `a` is continuous on `closure U`, then `truncClosure U a` is measurable. -/
theorem measurable_truncClosure {a : (Fin d → ℝ) → ℝ} (ha : ContinuousOn a (closure U)) :
    Measurable (truncClosure U a) := by
  classical
  have h := ContinuousOn.measurable_piecewise (g := (0 : (Fin d → ℝ) → ℝ)) ha continuousOn_const
    isClosed_closure.measurableSet
  convert h using 1
  funext x
  simp [truncClosure, Set.piecewise]

/-- If `U` is open and `c` is measurable, then `truncOpen U c` is measurable. -/
theorem measurable_truncOpen (hU : IsOpen U) {c : (Fin d → ℝ) → ℝ} (hc : Measurable c) :
    Measurable (truncOpen U c) := by
  classical
  have h : Measurable fun x => if x ∈ U then c x else (0 : ℝ) :=
    Measurable.ite hU.measurableSet hc measurable_const
  convert h using 1
  funext x
  by_cases hx : x ∈ U <;> simp [truncOpen, hx]

/-- The drift-free coefficients `(truncClosure U aⁱʲ, 0, truncOpen U c)` of
`Lu = −∂ⱼ(aⁱʲ ∂ᵢu) + c u`. -/
noncomputable def waveCoeffs (hU : IsOpen U) (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, ContinuousOn (a i j) (closure U)) (c : (Fin d → ℝ) → ℝ) (hc : Measurable c) :
    ParabolicCoeffs d :=
  Elliptic.driftFreeCoeffs (fun i j => truncClosure U (a i j))
    (fun i j => measurable_truncClosure (ha i j)) (truncOpen U c) (measurable_truncOpen hU hc)

variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {c : (Fin d → ℝ) → ℝ}
/-- The bounded bilinear form `b` on `H¹₀(U)` as a continuous bilinear map. -/
noncomputable abbrev waveFormCLM (ha : ∀ i j, ContinuousOn (a i j) (closure U)) (hc : Measurable c)
    {M : ℝ} (hM : (waveCoeffs hU a ha c hc).IsBounded M) :
    H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ :=
  Elliptic.bilinCLM (hU := hU) (waveCoeffs hU a ha c hc) hM


end Hyperbolic.WaveDivergenceForm
end

section
-- [B1 prover port] Adapted from reference `PDE/Methods/Galerkin/Parabolic/ParabolicOperator.lean`
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
namespace ParabolicCoeffs
open _root_.Library.ParabolicCoeffs
variable (P : ParabolicCoeffs d)
/-- Reuse rationale: ported reference infrastructure (`PDE/Methods/Galerkin/Parabolic/ParabolicOperator.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
def IsSymmetric : Prop := ∀ i j : Fin d, P.a i j = P.a j i


--Linf bound

end ParabolicCoeffs
variable (P : ParabolicCoeffs d)
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/LaxMilgramVariants.lean`
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
namespace Elliptic
open _root_.Library.Elliptic
end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Hyperbolic/WaveDivergenceFormEnergySpace.lean`
open MeasureTheory Set Bornology Filter
open scoped InnerProductSpace ENNReal ContDiff
namespace Hyperbolic.WaveDivergenceForm
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {c : (Fin d → ℝ) → ℝ}


end Hyperbolic.WaveDivergenceForm
end

section
open MeasureTheory Set Bornology Filter
open scoped InnerProductSpace ENNReal ContDiff
namespace Hyperbolic.WaveDivergenceForm
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {c : (Fin d → ℝ) → ℝ}


end Hyperbolic.WaveDivergenceForm
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/LaxMilgramVariants.lean`
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
namespace Elliptic
open _root_.Library.Elliptic
end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Hyperbolic/WaveDivergenceFormEnergySpace.lean`
open MeasureTheory Set Bornology Filter
open scoped InnerProductSpace ENNReal ContDiff
namespace Hyperbolic.WaveDivergenceForm
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {c : (Fin d → ℝ) → ℝ}


end Hyperbolic.WaveDivergenceForm
end

section
open MeasureTheory Set Bornology Filter
open scoped InnerProductSpace ENNReal ContDiff
namespace Hyperbolic.WaveDivergenceForm
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {c : (Fin d → ℝ) → ℝ}

end Hyperbolic.WaveDivergenceForm
end

section
/-! ## L8: Exit facts for the bilinear forms -/

open MeasureTheory Set Bornology

namespace Elliptic
open _root_.Library.Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The packaged form `parabilinform P` is the unbundled form `driftForm P.a P.b P.c`
(definitional; lets results stated for either encoding be combined). -/
theorem parabilinform_eq_driftForm (P : ParabolicCoeffs d) (u v : H1U0 d U hU) :
    parabilinform P u v = driftForm P.a P.b P.c u v := rfl

end Elliptic

namespace Hyperbolic.WaveDivergenceForm

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {c : (Fin d → ℝ) → ℝ}

end Hyperbolic.WaveDivergenceForm

end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/DriftCoercivity.lean`
open MeasureTheory Filter ParabolicCoeffs
open scoped InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/PoincareEnergyEstimates.lean`
open MeasureTheory Filter ParabolicCoeffs
open scoped InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The `i`-th weak partial derivative `v ↦ ∂ᵢv` as a continuous linear map
`H¹₀(U) →L L²(U)` (of norm at most `1`).
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/PoincareEnergyEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def gradCompCLM (i : Fin d) : H1U0 d U hU →L[ℝ] Lp ℝ 2 (μU d U) :=
  LinearMap.mkContinuous
    { toFun := fun v : H1U0 d U hU => gradComp v.val i
      map_add' := fun v w => gradComp_add v.val w.val i
      map_smul' := fun c v => gradComp_smul c v.val i }
    1 (fun v => by rw [one_mul]; exact WkpU.norm_derivtoLp_le v.val 1 le_rfl _)

/-- Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/DivergenceForm/PoincareEnergyEstimates.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
@[simp] theorem gradCompCLM_apply (i : Fin d) (v : H1U0 d U hU) :
    gradCompCLM (hU := hU) i v = gradComp v.val i := rfl

variable {lam Lam : ℝ}
end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/FunctionSpaces/SobolevSpace/GelfandTripleCompact.lean`
open MeasureTheory ENNReal Filter Topology Metric

end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/LaxMilgramVariants.lean`
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
namespace Elliptic
open _root_.Library.Elliptic
end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Background/FunctionalAnalysis/CompactOperatorCriterion.lean`
open Filter Topology
open scoped InnerProductSpace
namespace CompactOperator
variable {H E L : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

end CompactOperator
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/OperatorFormulation.lean`
open MeasureTheory Filter Topology ParabolicCoeffs
open scoped InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- **The principal operator** `A : H¹₀ ≃L H¹₀`, `(A u, v)_{H¹} = B(u,v)`, for a coercive bounded
form `B = parabilinform P` (Lax–Milgram).
Reuse rationale: ported reference infrastructure (`PDE/Equations/Elliptic/OperatorFormulation.lean`) needed by this batch's frozen results; a batch-specific dependency that stays in Contrib unless promotion review finds independent use. -/
noncomputable def principalOp (P : ParabolicCoeffs d) {M : ℝ} (hM : P.IsBounded M)
    (hcoer : IsCoercive (bilinCLM (hU := hU) P hM)) : H1U0 d U hU ≃L[ℝ] H1U0 d U hU :=
  hcoer.continuousLinearEquivOfBilin

end Elliptic
end

section
-- [B1 prover port] Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/FredholmResolventEstimate.lean`
open MeasureTheory Filter ParabolicCoeffs
open scoped InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end


end Library

end GraduateBatchB1
