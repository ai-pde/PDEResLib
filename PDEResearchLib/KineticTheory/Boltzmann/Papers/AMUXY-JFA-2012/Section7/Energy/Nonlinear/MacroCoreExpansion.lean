import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroComponentDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.CompactSchwartzApproximation
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.TensorTest
import PDEResearchLib.Toolkit.Calculus.MultiIndex.MultiIndexLeibniz

/-! # Separated smooth approximations of the macroscopic field

Separated (tensor) test functions `c(x) ψ(v)` with compact Schwartz factors. Mixed derivatives act
factorwise, `∂^α_β (c ⊗ ψ) = ∂^α c ⊗ ∂^β ψ`. Gaussian profiles can be approximated by compactly
supported Schwartz functions. These are the building blocks for approximating `P g` by core elements
in `MacroApproximation.lean`.

## Main definitions and results

* `smoothPhaseDerivatives_schwartzTensor`: the factorwise derivative formula.
* `compactPhaseTensor`: `c ⊗ ψ` as an element of the compact test core.
* `exists_compactVelocitySchwartz_tendsto`: compact Schwartz approximation of a velocity profile.

## Implementation notes

The phase test core consists of compactly supported smooth functions, while the Gaussian profiles
are only Schwartz. The approximation `exists_compactVelocitySchwartz_tendsto` replaces each profile
by compactly supported ones. The resulting tensors belong to the core (`compactPhaseTensor`).
-/

open Filter MeasureTheory Metric MultiIndex PDEResLib Set
open scoped ContDiff ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "S" => 𝓢(V, ℝ)
local notation "X" => smoothCollisionCore
local notation "e" => fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)

/-- The selected phase derivative differentiates each tensor factor with the corresponding part of
the multi-index: `∂^α_β (c ⊗ ψ) = ∂^α c ⊗ ∂^β ψ`. Each partial derivative of `c(x) ψ(v)` acts on
exactly one of the two factors. -/
theorem smoothPhaseDerivatives_schwartzTensor (c ψ : S) (a : A) (z : Phase) :
    smoothPhaseDerivatives (schwartzTensor c ψ) a z =
      schwartzTensor (schwartzVelocityDerivative (spatialPartIndex a) c)
        (schwartzVelocityDerivative (velocityPartIndex a) ψ) z := by
  obtain ⟨L, rfl⟩ := exists_phaseWordIndex_eq a
  induction L generalizing z with
  | nil =>
    change smoothPhaseDerivatives (schwartzTensor c ψ) 0 z =
      schwartzTensor (schwartzVelocityDerivative 0 c) (schwartzVelocityDerivative 0 ψ) z
    simp only [smoothPhaseDerivatives_zero, schwartzVelocityDerivative_zero]
  | cons j L ih =>
    let b := phaseWordIndex L
    let c' := schwartzVelocityDerivative (spatialPartIndex b) c
    let ψ' := schwartzVelocityDerivative (velocityPartIndex b) ψ
    have hEq : smoothPhaseDerivatives (schwartzTensor c ψ) b = schwartzTensor c' ψ' :=
      funext ih
    have hStep := fderiv_smoothPhaseDerivatives ((schwartzTensor c ψ).smooth ⊤) b j z
    rw [hEq, fderiv_schwartzTensor] at hStep
    have hj : phaseWordIndex (j :: L) = b + Pi.single j 1 := by
      simp only [phaseWordIndex, add_comm, b]
    rw [hj, ← hStep]
    cases j with
    | inl j =>
      have hx : spatialPartIndex (b + Pi.single (.inl j) 1) =
          spatialPartIndex b + Pi.single j 1 := by
        funext i
        simp [spatialPartIndex, Pi.single_apply]
      have hv : velocityPartIndex (b + Pi.single (.inl j) 1) = velocityPartIndex b := by
        funext i
        simp [velocityPartIndex]
      rw [hx, hv]
      change fderiv ℝ c' z.1 (e j) * ψ' z.2 + c' z.1 * fderiv ℝ ψ' z.2 0 =
        (schwartzVelocityDerivative (spatialPartIndex b + Pi.single j 1) c) z.1 * ψ' z.2
      simp only [map_zero, mul_zero, add_zero]
      rw [show (c' : V → ℝ) = multiDeriv (spatialPartIndex b) c from
        schwartzVelocityDerivative_apply _ _,
        congrFun (schwartzVelocityDerivative_apply (spatialPartIndex b + Pi.single j 1) c) z.1,
        multiDeriv_add_single (c.smooth ⊤)]
      rfl
    | inr j =>
      have hx : spatialPartIndex (b + Pi.single (.inr j) 1) = spatialPartIndex b := by
        funext i
        simp [spatialPartIndex]
      have hv : velocityPartIndex (b + Pi.single (.inr j) 1) =
          velocityPartIndex b + Pi.single j 1 := by
        funext i
        simp [velocityPartIndex, Pi.single_apply]
      rw [hx, hv]
      change fderiv ℝ c' z.1 0 * ψ' z.2 + c' z.1 * fderiv ℝ ψ' z.2 (e j) =
        c' z.1 * (schwartzVelocityDerivative (velocityPartIndex b + Pi.single j 1) ψ) z.2
      simp only [map_zero, zero_mul, zero_add]
      rw [show (ψ' : V → ℝ) = multiDeriv (velocityPartIndex b) ψ from
        schwartzVelocityDerivative_apply _ _,
        congrFun (schwartzVelocityDerivative_apply (velocityPartIndex b + Pi.single j 1) ψ) z.2,
        multiDeriv_add_single (ψ.smooth ⊤)]
      rfl

/-- A tensor `c(x) ψ(v)` of compact Schwartz factors, as an element of the compact phase core. -/
def compactPhaseTensor (c ψ : S) (hc : HasCompactSupport c) (hψ : HasCompactSupport ψ) : X :=
  ⟨schwartzTensor c ψ, (schwartzTensor c ψ).smooth ⊤, by
    refine HasCompactSupport.intro (hc.isCompact.prod hψ.isCompact) fun z hz => ?_
    by_contra h
    apply hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩⟩

/-- Every velocity Schwartz function is a limit in the Schwartz topology of compactly supported
ones. This is the same approximation as for phase tests, in the velocity variable. -/
theorem exists_compactVelocitySchwartz_tendsto (ψ : S) :
    ∃ v : ℕ → S, (∀ n, HasCompactSupport (v n)) ∧ Tendsto v atTop (𝓝 ψ) := by
  let χ : Besov.Cutoff V := Classical.choice inferInstance
  let F := SchwartzMap.postcompCLM Complex.ofRealCLM ψ
  let R := SchwartzMap.postcompCLM (E := V) Complex.reCLM
  let v (n : ℕ) := R (SchwartzMap.smulLeftCLM ℂ (χ.lowSchwartz n : V → ℂ) F)
  have hv (n : ℕ) (y : V) : v n y = χ.low n y * ψ y := by
    simp [v, R, F, SchwartzMap.smulLeftCLM_apply_apply (χ.lowSchwartz n).hasTemperateGrowth,
      Complex.mul_re]
  refine ⟨v, fun n => ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : V) (2 ^ (n + 1))) ?_
    intro y hy
    rw [hv, χ.low_eq_zero (le_of_lt (not_le.mp (mem_closedBall_zero_iff.not.mp hy))),
      zero_mul]
  · have hId : R F = ψ := by ext y; simp [R, F]
    rw [← hId]
    exact (R.continuous.tendsto F).comp (χ.tendsto_smulLeft_lowSchwartz F)

end KineticTheory.Boltzmann.AMUXY.JFA
