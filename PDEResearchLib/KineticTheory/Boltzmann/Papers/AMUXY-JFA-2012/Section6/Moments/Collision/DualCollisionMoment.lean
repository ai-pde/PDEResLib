import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.QuadraticMomentEnergy
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.DualTests

/-!
# The quadratic source for the dual Gaussian tests of (6.3)

The macroscopic system (6.3) is obtained by testing (6.1) with the bi-orthogonal basis `{e*_k}` of
the thirteen functions (6.2). Each `e*_k` is a linear combination of the Gaussian moment tests, and
the source `h = (Γ(g, g), e*)` of (6.4) is linear in the test. This file defines the differentiated
quadratic source for the dual tests and proves the bound (6.6) for them.

## Main results

* `schwartzVelocityGraphLinear`: Schwartz profiles in the velocity dissipation graph.
* `IsPowerLawNonCutoff.differentiatedCollisionMoment_sum`: linearity in the test.
* `IsPowerLawNonCutoff.quadraticDualMomentCLM`: the dual quadratic source.
* `IsPowerLawNonCutoff.exists_enorm_quadraticDualMomentCLM_self_le`: the bound (6.6).
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))

/-- The linear inclusion of Schwartz velocity profiles into the dissipation graph. -/
def AMUXY.JFA.schwartzVelocityGraphLinear {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) : 𝓢(V, ℝ) →ₗ[ℝ] D K where
  toFun := hK.schwartzToVelocityDissipation
  map_add' p q := by
    apply velocityDissipation_ext_toL2
    change (p + q).toLp 2 volume = p.toLp 2 volume + q.toLp 2 volume
    exact (SchwartzMap.toLpCLM ℝ ℝ 2 volume).map_add _ _
  map_smul' c q := by
    apply velocityDissipation_ext_toL2
    change (c • q).toLp 2 volume = c • q.toLp 2 volume
    exact (SchwartzMap.toLpCLM ℝ ℝ 2 volume).map_smul _ _

/-- The fixed-test collision form is linear in the test. -/
private theorem AMUXY.JFA.fixedTestCollisionBilin_sum {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (u v : D K)
    (ψ : MacroMomentIdx → 𝓢(V, ℝ)) (c : MacroMomentIdx → ℝ) :
    hK.fixedTestCollisionBilin hγ (∑ i, c i • ψ i) u v =
      ∑ i, c i * hK.fixedTestCollisionBilin hγ (ψ i) u v := by
  let L := ((hK.globalCollisionForm hγ).curryMid (Fin.last 2)).toLinearMap
  let B := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => D K) ℝ ![u, v]).toLinearMap
  let P := B.comp (L.comp (schwartzVelocityGraphLinear hK))
  have h (φ : 𝓢(V, ℝ)) : P φ = hK.fixedTestCollisionBilin hγ φ u v := by
    rw [hK.fixedTestCollisionBilin_apply]
    change (hK.globalCollisionForm hγ).curryMid (Fin.last 2)
      (hK.schwartzToVelocityDissipation φ) ![u, v] = _
    rw [ContinuousMultilinearMap.curryMid_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  simp only [← h, map_sum, map_smul, smul_eq_mul]

/-- The spatial Leibniz collision moment is linear in the fixed velocity
test, so the polynomial estimates apply to the dual Gaussian tests. -/
theorem NonCutoff.IsPowerLawNonCutoff.differentiatedCollisionMoment_sum
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (u v : W K N)
    (a : A) (ψ : MacroMomentIdx → 𝓢(V, ℝ)) (c : MacroMomentIdx → ℝ) (x : V) :
    hK.differentiatedCollisionMoment hγ (∑ i, c i • ψ i) u v a x =
      ∑ i, c i * hK.differentiatedCollisionMoment hγ (ψ i) u v a x := by
  unfold IsPowerLawNonCutoff.differentiatedCollisionMoment
  simp only [fixedTestCollisionBilin_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ac_rfl

/-- The coefficients of the dual test `e*_i` in the basis of Gaussian moment tests. -/
private def AMUXY.JFA.dualCoefficient (i : MacroMomentIdx) : MacroMomentIdx → ℝ :=
  (exists_macroMomentDual_eq_sum i).choose

/-- The spatially differentiated nonlinear collision source tested against
one of the thirteen moment duals. -/
def NonCutoff.IsPowerLawNonCutoff.quadraticDualMomentCLM
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (a : Ix (derivativeOrders N 0)) (i : MacroMomentIdx) : W K N →L[ℝ] W K N →L[ℝ] Z :=
  ∑ j, dualCoefficient i j • hK.quadraticMomentCLM hsoft hγ hN a j

/-- The dual quadratic source agrees almost everywhere with the Leibniz collision moment against the
dual test. -/
theorem NonCutoff.IsPowerLawNonCutoff.quadraticDualMomentCLM_ae
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (a : Ix (derivativeOrders N 0)) (i : MacroMomentIdx) (u v : W K N) :
    ⇑(hK.quadraticDualMomentCLM hsoft hγ hN a i u v) =ᵐ[volume]
      hK.differentiatedCollisionMoment hγ (macroMomentDual i) u v a.val := by
  let c := dualCoefficient i
  let q (j : MacroMomentIdx) := hK.quadraticMomentCLM hsoft hγ hN a j u v
  have he : macroMomentDual i = ∑ j, c j • macroMomentSchwartz j :=
    (exists_macroMomentDual_eq_sum i).choose_spec
  have hEq : hK.quadraticDualMomentCLM hsoft hγ hN a i u v = ∑ j, c j • q j := by
    simp only [quadraticDualMomentCLM, sum_apply, smul_apply, c, q]
  rw [hEq, he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => c j • q j),
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (c j) (q j)),
    ae_all_iff.mpr (fun j => hK.quadraticMomentCLM_ae hsoft hγ hN a j u v)] with x hx hs hp
  have hR := hK.differentiatedCollisionMoment_sum hγ u v a.val macroMomentSchwartz c x
  rw [hx]
  simp only [Finset.sum_apply]
  refine Eq.trans ?_ hR.symm
  exact Finset.sum_congr rfl fun j _ => (hs j).trans (congrArg (c j * ·) (hp j))

/-- The bound (6.6) for each of the dual tests of the moment equations. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_quadraticDualMomentCLM_self_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) (i : MacroMomentIdx) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a : Ix (derivativeOrders N 0)),
      ‖hK.quadraticDualMomentCLM hsoft hγ hN a i u u‖ₑ ≤
        C * (‖u.toEnergy‖ₑ * (spatialMacroCoefficientGradient u +
          ‖(spatialMicroPart hK u).coordinates.snd‖ₑ)) := by
  choose C hC hBound using fun j => hK.exists_enorm_quadraticMomentCLM_self_le hsoft hγ hN j
  let M := ∑ j, ‖dualCoefficient i j‖ₑ * C j
  refine ⟨M, ENNReal.sum_ne_top.mpr fun j _ => ENNReal.mul_ne_top enorm_ne_top (hC j),
    fun u a => ?_⟩
  let T := ‖u.toEnergy‖ₑ * (spatialMacroCoefficientGradient u +
    ‖(spatialMicroPart hK u).coordinates.snd‖ₑ)
  unfold IsPowerLawNonCutoff.quadraticDualMomentCLM
  simp only [sum_apply, smul_apply]
  refine (enorm_sum_le _ _).trans ?_
  rw [show M * T = ∑ j, (‖dualCoefficient i j‖ₑ * C j) * T from Finset.sum_mul _ _ _]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  exact enorm_smul_le.trans (mul_le_mul' le_rfl (hBound j u a))

end KineticTheory.Boltzmann
