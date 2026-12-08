import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.QuadraticComponentEnergy

/-!
# The differentiated quadratic source and its bound in (6.6)

This file assembles the spatial Leibniz sum of the quadratic source as an `L²(ℝ³_x)`-valued bilinear
map on the spatial dissipation graph and proves the bound (6.6) of Lemma 6.2 (p. 991): `‖∂^α
h‖_{L²_x} ≲ ‖∇_x A‖_{H^{N−1}} ‖A‖_{H^{N−1}} + ‖A‖_{H^N} ‖g₂‖_{X^N} + ‖g₂‖_{H^N_x L²_v} ‖g₂‖_{X^N}`.

## Main results

* `IsPowerLawNonCutoff.quadraticMomentCLM`, `IsPowerLawNonCutoff.quadraticMomentCLM_ae`: the
  quadratic source.
* `IsPowerLawNonCutoff.exists_enorm_quadraticMomentCLM_self_le`: equation (6.6).
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))

/-- The spatial Leibniz sum with values in the spatial L² space. -/
def NonCutoff.IsPowerLawNonCutoff.quadraticMomentCLM
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (a : Ix (derivativeOrders N 0)) (i : MacroMomentIdx) :
    W K N →L[ℝ] W K N →L[ℝ] Z :=
  ∑ b : ↥(Finset.Iic a.val), (phaseLeibnizCoefficient a.val b.val : ℝ) •
    hK.quadraticMomentComponentCLM hsoft hγ hN
      ⟨b.val, (derivativeOrders N 0).downward_closed (Finset.mem_Iic.mp b.property) a.property⟩
      ⟨a.val - b.val, (derivativeOrders N 0).downward_closed tsub_le_self a.property⟩
      (by rw [add_comm, tsub_add_cancel_of_le (Finset.mem_Iic.mp b.property)]; exact a.property.1) i

/-- The quadratic source map agrees almost everywhere with the Leibniz collision moment. -/
theorem NonCutoff.IsPowerLawNonCutoff.quadraticMomentCLM_ae
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (a : Ix (derivativeOrders N 0)) (i : MacroMomentIdx) (u v : W K N) :
    ⇑(hK.quadraticMomentCLM hsoft hγ hN a i u v) =ᵐ[volume]
      hK.differentiatedCollisionMoment hγ (macroMomentSchwartz i) u v a.val := by
  let I := ↥(Finset.Iic a.val)
  let b₁ (b : I) : Ix (derivativeOrders N 0) :=
    ⟨b.val, (derivativeOrders N 0).downward_closed (Finset.mem_Iic.mp b.property) a.property⟩
  let b₂ (b : I) : Ix (derivativeOrders N 0) :=
    ⟨a.val - b.val, (derivativeOrders N 0).downward_closed tsub_le_self a.property⟩
  have hh (b : I) : (∑ j, ((b₁ b).val + (b₂ b).val) j) ≤ N := by
    change (∑ j, (b.val + (a.val - b.val)) j) ≤ N
    rw [add_comm, tsub_add_cancel_of_le (Finset.mem_Iic.mp b.property)]
    exact a.property.1
  let q (b : I) := hK.quadraticMomentComponentCLM hsoft hγ hN (b₁ b) (b₂ b) (hh b) i u v
  let c (b : I) : ℝ := phaseLeibnizCoefficient a.val b.val
  have hQ : hK.quadraticMomentCLM hsoft hγ hN a i u v = ∑ b, c b • q b := by
    simp only [quadraticMomentCLM, sum_apply, smul_apply, q, c, b₁, b₂]
    rfl
  rw [hQ]
  have he (b : I) := hK.quadraticMomentComponentCLM_ae hsoft hγ hN (b₁ b) (b₂ b) (hh b) i u v
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun b => c b • q b),
    ae_all_iff.mpr (fun b => Lp.coeFn_smul (c b) (q b)), ae_all_iff.mpr he] with x hx hS hB
  rw [hx]
  simp only [Finset.sum_apply]
  unfold IsPowerLawNonCutoff.differentiatedCollisionMoment
  conv_rhs => rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun b _ => by
    rw [hS b, Pi.smul_apply, smul_eq_mul]
    exact congrArg (c b * ·) (hB b)

/-- Equation (6.6) of Lemma 6.2 (p. 991) on the solution graph:
`‖∂^α h‖_{L²_x} ≲ ‖g‖_{H^N_x L²_v} (‖∇_x A‖_{H^{N−1}} + ‖g₂‖_{X^N})`, which is `≲ (E_N D_N)^{1/2}`.
The bound uses only the ordinary energy, the macroscopic gradient and the microscopic collision
norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_quadraticMomentCLM_self_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) (i : MacroMomentIdx) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a : Ix (derivativeOrders N 0)),
      ‖hK.quadraticMomentCLM hsoft hγ hN a i u u‖ₑ ≤
        C * (‖u.toEnergy‖ₑ * (spatialMacroCoefficientGradient u +
          ‖(spatialMicroPart hK u).coordinates.snd‖ₑ)) := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_enorm_quadraticMomentComponentCLM_self_le hsoft hγ hN i
  let c (a : Ix (derivativeOrders N 0)) :=
    ∑ b : ↥(Finset.Iic a.val), ‖(phaseLeibnizCoefficient a.val b.val : ℝ)‖ₑ
  let M := ∑ a : Ix (derivativeOrders N 0), c a
  have hM : M ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.sum_ne_top.mpr fun _ _ => enorm_ne_top
  refine ⟨M * C, ENNReal.mul_ne_top hM hC, fun u a => ?_⟩
  let T := ‖u.toEnergy‖ₑ * (spatialMacroCoefficientGradient u +
    ‖(spatialMicroPart hK u).coordinates.snd‖ₑ)
  unfold IsPowerLawNonCutoff.quadraticMomentCLM
  simp only [sum_apply, smul_apply]
  refine (enorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b : ↥(Finset.Iic a.val), ‖(phaseLeibnizCoefficient a.val b.val : ℝ)‖ₑ * (C * T) := by
      refine Finset.sum_le_sum fun b _ => ?_
      exact enorm_smul_le.trans (mul_le_mul' le_rfl (hBound u _ _ _))
    _ = c a * (C * T) := (Finset.sum_mul _ _ _).symm
    _ ≤ (M * C) * T := by
      rw [mul_assoc]
      exact mul_le_mul' (Finset.single_le_sum (f := c) (fun _ _ => bot_le) (Finset.mem_univ a))
        le_rfl

end KineticTheory.Boltzmann
