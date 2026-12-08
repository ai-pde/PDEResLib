import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».FunctionClasses
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.PhysicalEquation

/-! # The weak form of the physical Boltzmann equation (1.1) -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "Phase" => PhaseSpace 3 3

/-- A compactly supported `C¹` spacetime test with support separated from the final time. -/
structure PhysicalTest (T : ℝ) where
  /-- Its extension to negative time defines the test value at the initial time. -/
  toFun : ℝ × Phase → ℝ
  /-- Classical time and phase derivatives are continuous. -/
  smooth : ContDiff ℝ 1 toFun
  /-- The test has compact support. -/
  compact : HasCompactSupport toFun
  /-- The test vanishes near the right endpoint and thereafter. -/
  vanishesBeforeEnd : ∃ τ < T, ∀ t ≥ τ, ∀ z, toFun (t, z) = 0

/-- The free transport differential on tests. -/
def PhysicalTest.freeDerivative {T : ℝ} (φ : PhysicalTest T) (t : ℝ) (z : Phase) : ℝ :=
  fderiv ℝ φ.toFun (t, z) (1, 0) +
    ∑ j : Fin 3, z.2 j * fderiv ℝ φ.toFun (t, z) (0, phaseDirection (.inl j))

/-- The usual cutoff weak pairing, integrated in position. -/
def cutoffPhaseCollision (K : CollisionKernel 3) (ε : ℝ) (f h : Phase → ℝ) : ℝ :=
  ∫ x : Vel 3, Cutoff.weakCollision (K.angularTruncation ε)
    (fun v => f (x, v)) (fun v => f (x, v)) (fun v => h (x, v))

/-- Weak solution of (1.1) in physical coordinates. The quadratic pairing is evaluated
by its limit from angular cutoff. Proposition 2.9 will supply the continuous realization
of this limit in the solution classes. The tests allow the initial trace at time zero. -/
def IsWeakSolutionF (K : CollisionKernel 3) (T : ℝ) (f₀ : Phase → ℝ)
    (f : ℝ → Phase → ℝ) : Prop :=
  Measurable f₀ ∧ Measurable (fun y : ℝ × Phase => f y.1 y.2) ∧
    ∀ φ : PhysicalTest T,
      let ν := volume.restrict (Ioo 0 T)
      let S (t : ℝ) := ∫ z, f t z * φ.freeDerivative t z
      let I (z : Phase) := f₀ z * φ.toFun (0, z)
      let Q (ε t : ℝ) := cutoffPhaseCollision K ε (f t) (fun z => φ.toFun (t, z))
      Integrable S ν ∧ Integrable I ∧ (∀ ε > 0, Integrable (Q ε) ν) ∧
        Tendsto (fun ε => ∫ t, Q ε t ∂ν) (𝓝[>] 0) (𝓝 (-(∫ t, S t ∂ν) - ∫ z, I z))

/-- Regard the smooth tests in the perturbation theory as `C¹` physical tests. -/
def PhysicalTest.ofSmooth {T : ℝ} (φ : JFA.PhysicalPhaseTest T) : PhysicalTest T where
  toFun := φ.toFun
  smooth := φ.smooth.of_le (by simp)
  compact := φ.compact
  vanishesBeforeEnd := φ.vanishesBeforeEnd

private theorem contDiff_sqrtMaxwellian :
    ContDiff ℝ ∞ (fun v : Vel 3 => Real.sqrt (stdMaxwellian 3 v)) := by
  let q := stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)
  have hq : (q : Vel 3 → ℝ) = fun v => Real.sqrt (stdMaxwellian 3 v) := by
    funext v
    rw [Real.sqrt_eq_rpow, stdMaxwellianPowerRealSchwartz_apply]
  rw [← hq]
  exact q.smooth'

/-- Multiplying a smooth physical test by `√μ` gives the test for the perturbation equation. -/
def maxwellianLift {T : ℝ} (φ : JFA.PhysicalPhaseTest T) : JFA.PhysicalPhaseTest T where
  toFun y := Real.sqrt (stdMaxwellian 3 y.2.2) * φ.toFun y
  smooth := (contDiff_sqrtMaxwellian.comp (contDiff_snd.comp contDiff_snd)).mul φ.smooth
  compact := φ.compact.mul_left
  vanishesBeforeEnd := by
    obtain ⟨τ, hτ, hφ⟩ := φ.vanishesBeforeEnd
    exact ⟨τ, hτ, fun t ht z => by rw [hφ t ht z, mul_zero]⟩

/-- The Gaussian multiplier commutes with time differentiation and free transport. -/
theorem freeDerivative_maxwellianLift {T : ℝ} (φ : JFA.PhysicalPhaseTest T) (t : ℝ)
    (z : Phase) :
    (maxwellianLift φ).freeDerivative t z =
      Real.sqrt (stdMaxwellian 3 z.2) * (PhysicalTest.ofSmooth φ).freeDerivative t z := by
  let πv : ℝ × Phase →L[ℝ] Vel 3 :=
    (ContinuousLinearMap.snd ℝ (Vel 3) (Vel 3)).comp (ContinuousLinearMap.snd ℝ ℝ Phase)
  let q : Vel 3 → ℝ := fun v => Real.sqrt (stdMaxwellian 3 v)
  have hq : Differentiable ℝ q := contDiff_sqrtMaxwellian.differentiable (by simp)
  have hφ : Differentiable ℝ φ.toFun := φ.smooth.differentiable (by simp)
  have hp (w : ℝ × Phase) (hw : πv w = 0) :
      fderiv ℝ (maxwellianLift φ).toFun (t, z) w = q z.2 * fderiv ℝ φ.toFun (t, z) w := by
    change fderiv ℝ ((q ∘ πv) * φ.toFun) (t, z) w = _
    rw [fderiv_mul (hq.comp πv.differentiable).differentiableAt hφ.differentiableAt]
    rw [fderiv_comp _ hq.differentiableAt πv.differentiableAt, πv.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, hw, map_zero, smul_eq_mul, mul_zero, add_zero]
    rfl
  have hv (j : Fin 3) : πv (0, phaseDirection (.inl j)) = 0 := rfl
  change fderiv ℝ (maxwellianLift φ).toFun (t, z) (1, 0) +
      ∑ j : Fin 3, z.2 j * fderiv ℝ (maxwellianLift φ).toFun (t, z) (0, phaseDirection (.inl j)) =
    q z.2 * (fderiv ℝ φ.toFun (t, z) (1, 0) +
      ∑ j : Fin 3, z.2 j * fderiv ℝ φ.toFun (t, z) (0, phaseDirection (.inl j)))
  rw [hp (1, 0) rfl, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [hp _ (hv j)]; ring

/-- The integrated perturbative identity gives the physical weak identity on a smooth test
when its transport and initial terms agree after cancelling the stationary Maxwellian, and
its physical collision pairing is realized by the continuous perturbative forms.
The analytic identifications are the premises of this test-level implication. -/
theorem tendsto_cutoffPhaseCollision_of_perturbative_test
    {K : CollisionKernel 3} {T : ℝ} {g₀ : Phase → ℝ} {g : ℝ → Phase → ℝ}
    (hg : JFA.IsPhysicalWeakSolution K T g₀ g) (φ : JFA.PhysicalPhaseTest T)
    {free initial : ℝ}
    (hfree : free + initial =
      (∫ t in Ioo 0 T, ∫ z, g t z * (maxwellianLift φ).freeDerivative t z) +
        ∫ z, g₀ z * (maxwellianLift φ).toFun (0, z))
    (hcollision :
      Tendsto (fun ε => ∫ t in Ioo 0 T,
        cutoffPhaseCollision K ε
          (fun z => stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * g t z)
          (fun z => φ.toFun (t, z))) (𝓝[>] 0)
        (𝓝 (∫ t in Ioo 0 T,
          JFA.physicalPhaseCollision K (g t) (g t) (fun z => (maxwellianLift φ).toFun (t, z)) -
          JFA.physicalLinearizedPairing K (g t) (fun z => (maxwellianLift φ).toFun (t, z))))) :
    Tendsto (fun ε => ∫ t in Ioo 0 T,
      cutoffPhaseCollision K ε
        (fun z => stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * g t z)
        (fun z => φ.toFun (t, z))) (𝓝[>] 0) (𝓝 (-free - initial)) := by
  obtain ⟨hS, hL, hQ, he⟩ := hg.2.2 (maxwellianLift φ)
  let S (t : ℝ) := ∫ z, g t z * (maxwellianLift φ).freeDerivative t z
  let L (t : ℝ) := JFA.physicalLinearizedPairing K (g t)
    (fun z => (maxwellianLift φ).toFun (t, z))
  let Q (t : ℝ) := JFA.physicalPhaseCollision K (g t) (g t)
    (fun z => (maxwellianLift φ).toFun (t, z))
  change (∫ t in Ioo 0 T, -S t + L t - Q t) =
    ∫ z, g₀ z * (maxwellianLift φ).toFun (0, z) at he
  change free + initial = (∫ t in Ioo 0 T, S t) +
    ∫ z, g₀ z * (maxwellianLift φ).toFun (0, z) at hfree
  change Integrable S (volume.restrict (Ioo 0 T)) at hS
  change Integrable L (volume.restrict (Ioo 0 T)) at hL
  change Integrable Q (volume.restrict (Ioo 0 T)) at hQ
  have eTime : (∫ t in Ioo 0 T, -S t + L t - Q t) =
      -(∫ t in Ioo 0 T, S t) + (∫ t in Ioo 0 T, L t) - ∫ t in Ioo 0 T, Q t := by
    calc
      _ = (∫ t in Ioo 0 T, -S t + L t) - ∫ t in Ioo 0 T, Q t :=
        integral_sub (hS.neg.add hL) hQ
      _ = ((∫ t in Ioo 0 T, -S t) + ∫ t in Ioo 0 T, L t) - ∫ t in Ioo 0 T, Q t :=
        congrArg (fun a => a - ∫ t in Ioo 0 T, Q t) (integral_add hS.neg hL)
      _ = _ := by rw [integral_neg]
  rw [eTime] at he
  change Tendsto _ _ (𝓝 (∫ t in Ioo 0 T, Q t - L t)) at hcollision
  rw [integral_sub hQ hL] at hcollision
  have ht : (∫ t in Ioo 0 T, Q t) - (∫ t in Ioo 0 T, L t) = -free - initial := by
    linarith
  simpa only [ht] using hcollision

end KineticTheory.Boltzmann.AMUXY.ARMA
