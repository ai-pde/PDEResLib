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
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings

/-!
# Divergence-form bilinear forms on `H¹₀(U)`: core vocabulary

Coefficient packages `ParabolicCoeffs`, the bilinear form `parabilinform` and its bound and
linearity, the continuous-bilinear-map versions `bilinCLM`/`principalFormCLM`, the Lax–Milgram
resolvents `solOp`/`coerciveResolvent`, Dirichlet eigenbases and eigenvalues, and the unbundled
form `Elliptic.driftForm`. Weak subsolutions `Elliptic.IsWeakSubsolutionWkpU` (nonnegative
`C_c^∞(U)` tests) beside `IsWeakSolutionWkpU`, the weak identity with any representative of the
weak gradient (`isWeakSolutionWkpU_iff_of_weakDeriv_ae_eq`) or with the classical gradient of a
`C¹(U)` representative (`IsWeakSolutionWkpU.integral_fderiv_eq`,
`isWeakSubsolutionWkpU_of_flux_nonpos`), and `C²` weak solutions are classical
(`neg_sum_fderiv_flux_eq_zero_of_integral_eq_zero`).
-/

namespace Library

/-! ## L7: Divergence-form bilinear forms, resolvents, Dirichlet eigenvalues and eigenbases -/

section
-- Adapted from reference `PDE/Methods/Galerkin/Parabolic/ParabolicOperator.lean` (selected declarations)
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The measurable principal, first-order, and zeroth-order spatial coefficients of the parabolic
operator. -/
structure ParabolicCoeffs (d : ℕ+) where
  /-- The matrix of coefficients of the principal second-order part. -/
  a : Fin d → Fin d → (Fin d → ℝ) → ℝ
  /-- The vector of first-order coefficients. -/
  b : Fin d → (Fin d → ℝ) → ℝ
  /-- The zeroth-order potential coefficient. -/
  c : (Fin d → ℝ) → ℝ
  -- Coefficients are measurable (Evans assumes `L∞`); needed for the bilinear-form integrals
  -- to be honest (not Bochner junk) and to split/bound them.
  /-- For every `i j`, `a i j` is measurable. -/
  aMeasurable : ∀ i j, Measurable (a i j)
  /-- For every `i`, `b i` is measurable. -/
  bMeasurable : ∀ i, Measurable (b i)
  /-- `c` is measurable. -/
  cMeasurable : Measurable c

namespace ParabolicCoeffs
variable (P : ParabolicCoeffs d)
/-- All principal, first-order, and zeroth-order coefficients are bounded in absolute value by
`M`. -/
def IsBounded (M : ℝ) : Prop :=
  (∀ i j : Fin d, ∀ x, |P.a i j x| ≤ M) ∧
  (∀ i : Fin d, ∀ x, |P.b i x| ≤ M) ∧
  (∀ x, |P.c x| ≤ M)

end ParabolicCoeffs
/-- The integral bilinear form associated to the parabolic coefficients. -/
noncomputable def parabilinform
    (P : ParabolicCoeffs d) (u v : H1U0 d U hU) : ℝ :=
  ∫ x,
      (∑ i : Fin d, ∑ j : Fin d, P.a i j x * partialU i u x * partialU j v x)
    + (∑ i : Fin d, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)
    + P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x
    ∂(μU d U)


--proof structure that it is a Bilinear form

variable (P : ParabolicCoeffs d)
end

section
-- Adapted from reference `PDE/Methods/Galerkin/Parabolic/ParabolicFormProperties.lean` (selected declarations)
open MeasureTheory ENNReal Filter Topology NNReal
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable (P : ParabolicCoeffs d)
/--partial derivative of u in L2 norm bound by u in h1 norm -/
lemma partialU_derivtoLp_le {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : H1U0 d U hU) (i : Fin d) :
    ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) (fun _ => i)‖ ≤ ‖u‖ := by
  have hsq : ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) (fun _ => i)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [H1_norm_sq_split u]
    have hmem : ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) (fun _ => i)‖ ^ 2
        ≤ ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun s : Fin 1 → Fin d => ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2)
        (fun s _ => sq_nonneg _) (Finset.mem_univ (fun _ : Fin 1 => i))
    nlinarith [sq_nonneg ‖WkpU.toLp u.val‖, hmem]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- a,b,c parabolic coefficients bound in bilinear form -/
lemma coeff_integral_bound {d : ℕ+} {U : Set (Fin d → ℝ)}
    (a : (Fin d → ℝ) → ℝ) (ha : Measurable a) {M : ℝ} (hM : ∀ x, |a x| ≤ M)
    (f g : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (μU d U)) (hg : MemLp g 2 (μU d U)) :
    |∫ x, a x * f x * g x ∂(μU d U)| ≤ M * (‖hf.toLp f‖ * ‖hg.toLp g‖) := by
  have hfg : Integrable (fun x => f x * g x) (μU d U) := hf.integrable_mul hg
  have hafg : Integrable (fun x => a x * f x * g x) (μU d U) := by
    have h := Integrable.bdd_mul hfg ha.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs (a x)).le.trans (hM x))
    simpa [mul_assoc] using h
  have habs : Integrable (fun x => |f x| * |g x|) (μU d U) := by
    simpa [abs_mul] using hfg.abs
  have step1 : |∫ x, a x * f x * g x ∂(μU d U)| ≤ ∫ x, M * (|f x| * |g x|) ∂(μU d U) := by
    refine abs_integral_le_integral_abs.trans (integral_mono hafg.abs (habs.const_mul M) ?_)
    intro x
    show |a x * f x * g x| ≤ M * (|f x| * |g x|)
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [integral_const_mul] at step1
  have hf' : MemLp (fun x => |f x|) 2 (μU d U) := by simpa [Real.norm_eq_abs] using hf.norm
  have hg' : MemLp (fun x => |g x|) 2 (μU d U) := by simpa [Real.norm_eq_abs] using hg.norm
  have hcs : ∫ x, |f x| * |g x| ∂(μU d U) ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
    have hpos : 0 ≤ ∫ x, |f x| * |g x| ∂(μU d U) :=
      integral_nonneg fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hcs0 := integral_mul_le_L2 (fun x => |f x|) (fun x => |g x|) hf' hg'
    rw [abs_of_nonneg hpos] at hcs0
    have e1 : ‖hf'.toLp (fun x => |f x|)‖ = ‖hf.toLp f‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (hf'.toLp _)), ← Real.sqrt_sq (norm_nonneg (hf.toLp f)),
          norm_toLp_sq, norm_toLp_sq]
      simp only [abs_mul_abs_self]
    have e2 : ‖hg'.toLp (fun x => |g x|)‖ = ‖hg.toLp g‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (hg'.toLp _)), ← Real.sqrt_sq (norm_nonneg (hg.toLp g)),
          norm_toLp_sq, norm_toLp_sq]
      simp only [abs_mul_abs_self]
    rwa [e1, e2] at hcs0
  calc |∫ x, a x * f x * g x ∂(μU d U)|
      ≤ M * ∫ x, |f x| * |g x| ∂(μU d U) := step1
    _ ≤ M * (‖hf.toLp f‖ * ‖hg.toLp g‖) := by
        have hMnn : 0 ≤ M := (abs_nonneg (a 0)).trans (hM 0)
        gcongr

/-- Integrability of a single bilinear-form term `a·f·g` (bounded measurable `a`, `f g ∈ L²`). -/
lemma coeff_integrable {d : ℕ+} {U : Set (Fin d → ℝ)}
    (a : (Fin d → ℝ) → ℝ) (ha : Measurable a) {M : ℝ} (hM : ∀ x, |a x| ≤ M)
    (f g : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (μU d U)) (hg : MemLp g 2 (μU d U)) :
    Integrable (fun x => a x * f x * g x) (μU d U) := by
  have h := Integrable.bdd_mul (hf.integrable_mul hg) ha.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs (a x)).le.trans (hM x))
  simpa [mul_assoc] using h

/-- [tbnode: ref:82fb66721d6e59e31df3b826] **(B1) Bilinear-form boundedness** `b(u,v) < M(d^2+d+1)*uv norms .-/
lemma parabilinform_bound (M : ℝ) (hM : P.IsBounded M) (u v : H1U0 d U hU) :
    |parabilinform P u v| ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖u‖ * ‖v‖ := by
  obtain ⟨hMa, hMb, hMc⟩ := hM
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hMc 0)
  -- MemLp of the building functions
  have hpu : ∀ i, MemLp (partialU i u) 2 (μU d U) := fun i =>
    WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i)
  have hpv : ∀ j, MemLp (partialU j v) 2 (μU d U) := fun j =>
    WkpU.weakDeriv_memLp v.val 1 (le_refl 1) (fun _ => j)
  have huf : MemLp (fun x => (u : (Fin d → ℝ) → ℝ) x) 2 (μU d U) := WkpU.memLp u.val
  have hvf : MemLp (fun x => (v : (Fin d → ℝ) → ℝ) x) 2 (μU d U) := WkpU.memLp v.val
  -- per-term bounds, all ≤ M‖u‖‖v‖
  have key_a : ∀ i j, |∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U)|
      ≤ M * ‖u‖ * ‖v‖ := by
    intro i j
    refine (coeff_integral_bound (P.a i j) (P.aMeasurable i j) (hMa i j)
      (partialU i u) (partialU j v) (hpu i) (hpv j)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (partialU_derivtoLp_le u i) (partialU_derivtoLp_le v j)
        (norm_nonneg _) (norm_nonneg _)) hMnn
  have key_b : ∀ i, |∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
      ≤ M * ‖u‖ * ‖v‖ := by
    intro i
    refine (coeff_integral_bound (P.b i) (P.bMeasurable i) (hMb i)
      (partialU i u) (fun x => (v : (Fin d → ℝ) → ℝ) x) (hpu i) hvf).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (partialU_derivtoLp_le u i) (H1U0.l2_norm_le_norm v)
        (norm_nonneg _) (norm_nonneg _)) hMnn
  have key_c : |∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
      ≤ M * ‖u‖ * ‖v‖ := by
    refine (coeff_integral_bound P.c P.cMeasurable hMc
      (fun x => (u : (Fin d → ℝ) → ℝ) x) (fun x => (v : (Fin d → ℝ) → ℝ) x) huf hvf).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (H1U0.l2_norm_le_norm u) (H1U0.l2_norm_le_norm v)
        (norm_nonneg _) (norm_nonneg _)) hMnn
  -- integrability for the integral splits
  have hIa : ∀ i j, Integrable
      (fun x => P.a i j x * partialU i u x * partialU j v x) (μU d U) :=
    fun i j => coeff_integrable (P.a i j) (P.aMeasurable i j) (hMa i j) _ _ (hpu i) (hpv j)
  have hIaj : ∀ i, Integrable
      (fun x => ∑ j, P.a i j x * partialU i u x * partialU j v x) (μU d U) :=
    fun i => integrable_finsetSum _ (fun j _ => hIa i j)
  have hIA : Integrable
      (fun x => ∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => hIaj i)
  have hIb : ∀ i, Integrable
      (fun x => P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    fun i => coeff_integrable (P.b i) (P.bMeasurable i) (hMb i) _ _ (hpu i) hvf
  have hIB : Integrable
      (fun x => ∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => hIb i)
  have hIC : Integrable
      (fun x => P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    coeff_integrable P.c P.cMeasurable hMc _ _ huf hvf
  -- single-lambda integrability for the `A+B` group (so `integral_add` β-matches the goal)
  have hIAB : Integrable
      (fun x => (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x)
        + (∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)) (μU d U) := hIA.add hIB
  -- split the integral into the three groups
  have heq : parabilinform P u v
      = (∑ i, ∑ j, ∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U))
        + (∑ i, ∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U))
        + (∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)) := by
    unfold parabilinform
    rw [integral_add hIAB hIC, integral_add hIA hIB,
        integral_finsetSum Finset.univ (fun i _ => hIaj i),
        integral_finsetSum Finset.univ (fun i _ => hIb i),
        Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
          integral_finsetSum Finset.univ (fun j _ => hIa i j))]
  rw [heq]
  -- bound each group
  have bound_a :
      |∑ i, ∑ j, ∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U)|
        ≤ (d : ℝ) ^ 2 * (M * ‖u‖ * ‖v‖) := by
    have heval : (∑ _i : Fin d, ∑ _j : Fin d, M * ‖u‖ * ‖v‖)
        = (d : ℝ) ^ 2 * (M * ‖u‖ * ‖v‖) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    calc |∑ i, ∑ j, ∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U)|
        ≤ ∑ i, |∑ j, ∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U)| :=
          Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, M * ‖u‖ * ‖v‖ :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => key_a i j))
      _ = (d : ℝ) ^ 2 * (M * ‖u‖ * ‖v‖) := heval
  have bound_b :
      |∑ i, ∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
        ≤ (d : ℝ) * (M * ‖u‖ * ‖v‖) := by
    have heval : (∑ _i : Fin d, M * ‖u‖ * ‖v‖) = (d : ℝ) * (M * ‖u‖ * ‖v‖) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc |∑ i, ∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
        ≤ ∑ i, |∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, M * ‖u‖ * ‖v‖ := Finset.sum_le_sum (fun i _ => key_b i)
      _ = (d : ℝ) * (M * ‖u‖ * ‖v‖) := heval
  calc |(∑ i, ∑ j, ∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U))
          + (∑ i, ∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U))
          + (∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U))|
      ≤ |∑ i, ∑ j, ∫ x, P.a i j x * partialU i u x * partialU j v x ∂(μU d U)|
        + |∑ i, ∫ x, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)|
        + |∫ x, P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (d : ℝ) ^ 2 * (M * ‖u‖ * ‖v‖) + (d : ℝ) * (M * ‖u‖ * ‖v‖) + M * ‖u‖ * ‖v‖ :=
        add_le_add (add_le_add bound_a bound_b) key_c
    _ = M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖u‖ * ‖v‖ := by ring

/-- The full bilinear-form integrand is integrable  -/
lemma parabilinform_integrand_integrable {M : ℝ} (hP_bdd : P.IsBounded M) (u v : H1U0 d U hU) :
    Integrable (fun x => (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x)
      + (∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)
      + P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) := by
  obtain ⟨hMa, hMb, hMc⟩ := hP_bdd
  have hA : Integrable
      (fun x => ∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      coeff_integrable (P.a i j) (P.aMeasurable i j) (hMa i j) _ _
        (WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i))
        (WkpU.weakDeriv_memLp v.val 1 (le_refl 1) (fun _ => j))))
  have hB : Integrable
      (fun x => ∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    integrable_finsetSum _ (fun i _ => coeff_integrable (P.b i) (P.bMeasurable i) (hMb i) _ _
      (WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i)) (WkpU.memLp v.val))
  have hC : Integrable
      (fun x => P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) (μU d U) :=
    coeff_integrable P.c P.cMeasurable hMc _ _ (WkpU.memLp u.val) (WkpU.memLp v.val)
  exact (hA.add hB).add hC

/--Bilinear form is bilinear-/
lemma parabilinform_add_left {M : ℝ} (hP_bdd : P.IsBounded M) (u₁ u₂ v : H1U0 d U hU) :
    parabilinform P (u₁ + u₂) v = parabilinform P u₁ v + parabilinform P u₂ v := by
  have partialU_add : ∀ i, (fun x => partialU i (u₁ + u₂) x)
      =ᵐ[μU d U] fun x => partialU i u₁ x + partialU i u₂ x :=
    fun i => WkpU.weakDeriv_add u₁.val u₂.val 1 (le_refl 1) (fun _ => i)
  have hcoeFn_add : (fun x => ((u₁ + u₂ : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => (u₁ : (Fin d → ℝ) → ℝ) x + (u₂ : (Fin d → ℝ) → ℝ) x :=
    HkU.coeFn_add u₁.val u₂.val
  have hae : (fun x => (∑ i, ∑ j, P.a i j x * partialU i (u₁ + u₂) x * partialU j v x)
        + (∑ i, P.b i x * partialU i (u₁ + u₂) x * (v : (Fin d → ℝ) → ℝ) x)
        + P.c x * ((u₁ + u₂ : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x =>
        ((∑ i, ∑ j, P.a i j x * partialU i u₁ x * partialU j v x)
          + (∑ i, P.b i x * partialU i u₁ x * (v : (Fin d → ℝ) → ℝ) x)
          + P.c x * (u₁ : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x)
        + ((∑ i, ∑ j, P.a i j x * partialU i u₂ x * partialU j v x)
          + (∑ i, P.b i x * partialU i u₂ x * (v : (Fin d → ℝ) → ℝ) x)
          + P.c x * (u₂ : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) := by
    filter_upwards [ae_all_iff.2 partialU_add, hcoeFn_add] with x hx hxu
    simp only [hx, hxu, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  unfold parabilinform
  rw [integral_congr_ae hae,
      integral_add (parabilinform_integrand_integrable (P := P) hP_bdd u₁ v)
        (parabilinform_integrand_integrable (P := P) hP_bdd u₂ v)]

/-- `parabilinform P (k • u) v` equals `k * parabilinform P u v`. -/
lemma parabilinform_smul_left (k : ℝ) (u v : H1U0 d U hU) :
    parabilinform P (k • u) v = k * parabilinform P u v := by
  have partialU_smul : ∀ i, (fun x => partialU i (k • u) x)
      =ᵐ[μU d U] fun x => k • partialU i u x :=
    fun i => WkpU.weakDeriv_smul k u.val 1 (le_refl 1) (fun _ => i)
  have hcoeFn_smul : (fun x => ((k • u : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => k • (u : (Fin d → ℝ) → ℝ) x :=
    HkU.coeFn_smul k u.val
  have hae : (fun x => (∑ i, ∑ j, P.a i j x * partialU i (k • u) x * partialU j v x)
        + (∑ i, P.b i x * partialU i (k • u) x * (v : (Fin d → ℝ) → ℝ) x)
        + P.c x * ((k • u : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => k * ((∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x)
        + (∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)
        + P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) := by
    filter_upwards [ae_all_iff.2 partialU_smul, hcoeFn_smul] with x hx hxu
    simp only [hx, hxu, smul_eq_mul]
    simp_rw [show ∀ a b c : ℝ, a * (k * b) * c = k * (a * b * c) from fun a b c => by ring]
    simp only [← Finset.mul_sum]
    ring
  unfold parabilinform
  rw [integral_congr_ae hae, integral_const_mul]

/-- If `M` is bounded, then `parabilinform` preserves addition in the second argument. -/
lemma parabilinform_add_right {M : ℝ} (hP_bdd : P.IsBounded M) (u v₁ v₂ : H1U0 d U hU) :
    parabilinform P u (v₁ + v₂) = parabilinform P u v₁ + parabilinform P u v₂ := by
  have partialU_add : ∀ j, (fun x => partialU j (v₁ + v₂) x)
      =ᵐ[μU d U] fun x => partialU j v₁ x + partialU j v₂ x :=
    fun j => WkpU.weakDeriv_add v₁.val v₂.val 1 (le_refl 1) (fun _ => j)
  have hcoeFn_add : (fun x => ((v₁ + v₂ : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => (v₁ : (Fin d → ℝ) → ℝ) x + (v₂ : (Fin d → ℝ) → ℝ) x :=
    HkU.coeFn_add v₁.val v₂.val
  have hae : (fun x => (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j (v₁ + v₂) x)
        + (∑ i, P.b i x * partialU i u x * ((v₁ + v₂ : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
        + P.c x * (u : (Fin d → ℝ) → ℝ) x * ((v₁ + v₂ : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x =>
        ((∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v₁ x)
          + (∑ i, P.b i x * partialU i u x * (v₁ : (Fin d → ℝ) → ℝ) x)
          + P.c x * (u : (Fin d → ℝ) → ℝ) x * (v₁ : (Fin d → ℝ) → ℝ) x)
        + ((∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v₂ x)
          + (∑ i, P.b i x * partialU i u x * (v₂ : (Fin d → ℝ) → ℝ) x)
          + P.c x * (u : (Fin d → ℝ) → ℝ) x * (v₂ : (Fin d → ℝ) → ℝ) x) := by
    filter_upwards [ae_all_iff.2 partialU_add, hcoeFn_add] with x hx hxv
    simp only [hx, hxv, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  unfold parabilinform
  rw [integral_congr_ae hae,
      integral_add (parabilinform_integrand_integrable (P := P) hP_bdd u v₁)
        (parabilinform_integrand_integrable (P := P) hP_bdd u v₂)]

/-- `parabilinform P u (k • v)` equals `k * parabilinform P u v`. -/
lemma parabilinform_smul_right (k : ℝ) (u v : H1U0 d U hU) :
    parabilinform P u (k • v) = k * parabilinform P u v := by
  have partialU_smul : ∀ j, (fun x => partialU j (k • v) x)
      =ᵐ[μU d U] fun x => k • partialU j v x :=
    fun j => WkpU.weakDeriv_smul k v.val 1 (le_refl 1) (fun _ => j)
  have hcoeFn_smul : (fun x => ((k • v : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => k • (v : (Fin d → ℝ) → ℝ) x :=
    HkU.coeFn_smul k v.val
  have hae : (fun x => (∑ i, ∑ j, P.a i j x * partialU i u x * partialU j (k • v) x)
        + (∑ i, P.b i x * partialU i u x * ((k • v : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
        + P.c x * (u : (Fin d → ℝ) → ℝ) x * ((k • v : H1U0 d U hU) : (Fin d → ℝ) → ℝ) x)
      =ᵐ[μU d U] fun x => k * ((∑ i, ∑ j, P.a i j x * partialU i u x * partialU j v x)
        + (∑ i, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)
        + P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x) := by
    filter_upwards [ae_all_iff.2 partialU_smul, hcoeFn_smul] with x hx hxv
    simp only [hx, hxv, smul_eq_mul]
    simp_rw [show ∀ a b c : ℝ, a * b * (k * c) = k * (a * b * c) from fun a b c => by ring]
    simp only [← Finset.mul_sum]
    ring
  unfold parabilinform
  rw [integral_congr_ae hae, integral_const_mul]
end

section
-- Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/WeakSolutions.lean` (selected declarations)
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The bilinear form `B(u,v) = parabilinform P u v` packaged as a continuous
bilinear map `H¹₀ →L H¹₀ →L ℝ`, for Lax–Milgram. Bilinearity comes from
`parabilinform_add_left/right`, `parabilinform_smul_left/right`; continuity
from `parabilinform_bound`. -/
noncomputable def bilinCLM (P : ParabolicCoeffs d) {M : ℝ} (hM : P.IsBounded M) :
    H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (parabilinform P)
      (fun u₁ u₂ v => parabilinform_add_left P hM u₁ u₂ v)
      (fun k u v => (parabilinform_smul_left P k u v).trans (smul_eq_mul k _).symm)
      (fun u v₁ v₂ => parabilinform_add_right P hM u v₁ v₂)
      (fun k u v => (parabilinform_smul_right P k u v).trans (smul_eq_mul k _).symm))
    (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1))
    (fun u v => by
      show ‖parabilinform P u v‖ ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖u‖ * ‖v‖
      rw [Real.norm_eq_abs]
      exact parabilinform_bound P M hM u v)

end Elliptic
end

section
-- Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/LaxMilgramVariants.lean` (selected declarations)
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- Coefficients with principal part `a`, no drift, potential `c`:
`Lu = −Σ ∂ᵢ(aᵢⱼ ∂ⱼu) + c u`. -/
noncomputable def driftFreeCoeffs (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (c : (Fin d → ℝ) → ℝ) (hc : Measurable c) :
    ParabolicCoeffs d where
  a := a
  b _ _ := 0
  c := c
  aMeasurable := ha
  bMeasurable _ := measurable_const
  cMeasurable := hc

end Elliptic
namespace Elliptic
end Elliptic
end

section
-- Adapted from reference `PDE/Background/CalculusMeasureTheory/EssentiallyBoundedRepresentative.lean` (selected declarations)
section
variable {X : Type*}
/-- The everywhere-bounded representative of an essentially bounded function: `a x` where
`|a x| ≤ Λ`, and `0` elsewhere. -/
noncomputable def boundedRep (a : X → ℝ) (Λ : ℝ) : X → ℝ :=
  fun x => if |a x| ≤ Λ then a x else 0

/-- If `a` is measurable, then `boundedRep a Λ` is measurable. -/
theorem measurable_boundedRep [MeasurableSpace X] {a : X → ℝ} (ha : Measurable a) (Λ : ℝ) :
    Measurable (boundedRep a Λ) := by
  have habs : Measurable fun x => |a x| := by
    simpa only [Real.norm_eq_abs] using ha.norm
  exact Measurable.ite (measurableSet_le habs measurable_const) ha measurable_const

/-- The absolute value of `boundedRep a Λ x` is bounded above by `max Λ 0`. -/
theorem abs_boundedRep_le (a : X → ℝ) (Λ : ℝ) (x : X) : |boundedRep a Λ x| ≤ max Λ 0 := by
  unfold boundedRep
  split_ifs with h
  · exact h.trans (le_max_left _ _)
  · simp

end
end

section
-- Adapted from reference `PDE/FunctionSpaces/SobolevSpace/GelfandTriple.lean` (selected declarations)
open MeasureTheory ENNReal Filter Topology
/-- The bundled `L² → H⁻¹` inclusion has the same pointwise formula. -/
@[simp] lemma L2ToHinvCLM_apply {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (f : Lp ℝ 2 (μU d U)) (v : H1U0 d U hU) :
    (L2ToHinvCLM f) v = inner ℝ f (WkpU.toLp v.val) := rfl
end

section
-- Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/DirichletLinfCoefficients.lean` (selected declarations)
open MeasureTheory Filter ParabolicCoeffs
namespace Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The `ParabolicCoeffs` package of `Lu = −Σᵢⱼ ∂ᵢ(aᵢⱼ ∂ⱼu)`: the transposed matrix
(library convention `Σᵢⱼ aᵢⱼ ∂ᵢu ∂ⱼv`), each entry replaced by its everywhere-bounded
representative `boundedRep (a j i) Λ`, and no lower-order terms. -/
noncomputable def dirichletCoeffs (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (Λ : ℝ) : ParabolicCoeffs d where
  a := fun i j => boundedRep (a j i) Λ
  b := fun _ _ => 0
  c := fun _ => 0
  aMeasurable := fun i j => measurable_boundedRep (ha j i) Λ
  bMeasurable := fun _ => measurable_const
  cMeasurable := measurable_const

/-- The Dirichlet coefficient package has bounded coefficients under the principal and lower-order
bounds. -/
theorem dirichletCoeffs_isBounded (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (ha : ∀ i j, Measurable (a i j)) (Λ : ℝ) :
    (dirichletCoeffs a ha Λ).IsBounded (max Λ 0) :=
  ⟨fun i j x => abs_boundedRep_le (a j i) Λ x,
    fun _ _ => by simp [dirichletCoeffs], fun _ => by simp [dirichletCoeffs]⟩

variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {Λ : ℝ} (ha : ∀ i j, Measurable (a i j))
end Elliptic
end

section
-- Adapted from reference `PDE/Regularity/Parabolic/ImprovedRegularityDivergenceForm.lean` (selected declarations)
open MeasureTheory Set Bornology
open scoped InnerProductSpace ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The symmetric divergence-form bilinear form `B[u,v] = ∫_U Σᵢⱼ aⁱʲ(x) ∂ᵢu ∂ⱼv dx` on `H¹₀(U)`
(weak partial derivatives `partialU`). -/
noncomputable def principalForm (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (u v : H1U0 d U hU) : ℝ :=
  ∫ x, ∑ i, ∑ j, a i j x * partialU i u x * partialU j v x ∂(μU d U)

end Parabolic.ImprovedRegularity
end

section
-- Adapted from reference `PDE/Methods/Galerkin/Basis/EllipticInverse.lean` (selected declarations)
open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution
variable {d : ℕ+} {U : Set (Fin d → ℝ)}
/-- **The solution operator** `R : L²(U) →L H¹₀(U)`:
`R f := Riesz⁻¹ (v ↦ ⟪f, ι v⟫_{L²})` - the inverse Riesz isometry composed with the Gelfand
inclusion `L2ToHinvCLM : L² →L H⁻¹`.  Both factors are already proven linear and bounded, so
no `mkContinuous` block (and no heartbeat raise) is needed; this replaced an inline
construction that re-proved `L2ToHinvCLM`'s fields at a 2M budget - the CompLpTimeout
pattern taken to its conclusion (guide §17.2). -/
noncomputable def solOp {U : Set (Fin d → ℝ)} {hU : IsOpen U} :
    Lp ℝ 2 (μU d U) →L[ℝ] H1U0 d U hU :=
  ContinuousLinearMap.comp
    (HkU0_riesz.symm.toLinearIsometry.toContinuousLinearMap)
    (L2ToHinvCLM (d := d) (U := U) (hU := hU))
end

section
-- Adapted from reference `PDE/Regularity/Parabolic/DirichletSpectralTheorem.lean` (selected declarations)
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section FormCLM
variable (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (ha : ∀ i j, Measurable (a i j)) (Λ : ℝ)
/-- `B` as a continuous bilinear map `H¹₀ →L H¹₀ →L ℝ`, built from the `L∞`-coefficient
package `Elliptic.dirichletCoeffs`. -/
noncomputable def principalFormCLM : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ :=
  bilinCLM (dirichletCoeffs a ha Λ) (dirichletCoeffs_isBounded a ha Λ)

variable {a Λ}
end FormCLM
section Resolvent
variable {B : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ} (hB : IsCoercive B)

end Resolvent
section Eigenbasis
variable {B : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ}
end Eigenbasis
/-- **Dirichlet eigenbasis (weak form)** of the symmetric divergence-form operator
`Lv = −∂ⱼ(aⁱʲ ∂ᵢv)` on `U`: `φₖ ∈ H¹₀(U)` with `(φₖ)` orthonormal and complete in `L²(U)`,
dense in `H¹₀(U)`, eigenvalues `μₖ` positive with a uniform positive lower bound, and the weak
eigen-equation `B[φₖ, v] = μₖ (φₖ, v)_{L²}` for all `v ∈ H¹₀(U)` (i.e. `L φₖ = μₖ φₖ` weakly). -/
structure DirichletEigenbasisH1 (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (U : Set (Fin d → ℝ))
    (hU : IsOpen U) where
  /-- The Dirichlet eigenfunctions in the energy space. -/
  φ : ℕ → H1U0 d U hU
  /-- The eigenvalues corresponding to the indexed Dirichlet eigenfunctions. -/
  μ : ℕ → ℝ
  /-- The family `fun k => WkpU.toLp (φ k).val` is orthonormal over `ℝ`. -/
  orthonormal_L2 : Orthonormal ℝ (fun k => WkpU.toLp (φ k).val)
  /-- `(Submodule.span ℝ (Set.range fun k => WkpU.toLp (φ k).val)).topologicalClosure` equals `⊤`.
  -/
  dense_L2 : (Submodule.span ℝ (Set.range fun k => WkpU.toLp (φ k).val)).topologicalClosure = ⊤
  /-- `(Submodule.span ℝ (Set.range φ)).topologicalClosure` equals `⊤`. -/
  dense_H1 : (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤
  /-- For every `k`, `μ k` is positive. -/
  pos : ∀ k, 0 < μ k
  /-- There exists `β : ℝ` such that `β` is positive and for every `k`, `β` is bounded above by `μ
  k`. -/
  exists_lowerBound : ∃ β : ℝ, 0 < β ∧ ∀ k, β ≤ μ k
  /-- For every `k (v : H1U0 d U hU)`, `principalForm a (φ k) v` equals `μ k * ⟪WkpU.toLp (φ
  k).val, WkpU.toLp v.val⟫_ℝ`. -/
  weakEigen : ∀ k (v : H1U0 d U hU),
    principalForm a (φ k) v = μ k * ⟪WkpU.toLp (φ k).val, WkpU.toLp v.val⟫_ℝ

namespace DirichletEigenbasisH1
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} (E : DirichletEigenbasisH1 a U hU)
end DirichletEigenbasisH1
end Parabolic.ImprovedRegularity
end

section
-- Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/GardingSymmetrizedDrift.lean` (selected declarations)
open MeasureTheory Filter Topology ParabolicCoeffs
namespace Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- [tbnode: ref:f6c299687e02c642efaf501f] The bilinear form `B[u,v] = ∫_U Σᵢⱼ aᵢⱼ ∂ᵢu ∂ⱼv + ∫_U Σᵢ bᵢ ∂ᵢu v + ∫_U c u v` of the operator
`−div(A D·) + b·D + c` on `H¹₀(U)`, written as a single integral (the three summands are
integrable whenever the coefficients are bounded on `U`). -/
noncomputable def driftForm (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (b : Fin d → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℝ) → ℝ) (u v : H1U0 d U hU) : ℝ :=
  ∫ x, (∑ i, ∑ j, a i j x * partialU i u x * partialU j v x)
      + (∑ i, b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)
      + c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x ∂(μU d U)

end Elliptic
end

section
-- Adapted from reference `PDE/Equations/Elliptic/DivergenceForm/FredholmResolventEstimate.lean` (selected declarations)
open MeasureTheory Filter ParabolicCoeffs
open scoped InnerProductSpace
namespace Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

section
open MeasureTheory Set
open scoped ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}

end Elliptic

end

end Library

namespace Library

section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Elliptic

/-! ### Weak solutions in `H¹(U)` tested against `C_c^∞(U)` -/

/-! ### The drift form in source form -/

end Elliptic
end

end Library

namespace Library

/-! ### Weak subsolutions in `H¹(U)`; classical and weak solutions -/

section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end

end Library

namespace Library

/-! ### The weighted Caccioppoli toolkit under a.e. coefficient bounds -/

section
open MeasureTheory Set
open scoped ContDiff

namespace Elliptic

end Elliptic

end


section

open MeasureTheory Set

namespace Elliptic

end Elliptic

end

end Library
