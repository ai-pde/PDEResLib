import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Moments.QuadraticSource
/-! # The differentiated quadratic sources for the hard-potential moment equations -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "Ix" => PhaseDerivativeIndex
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "W" => fun K n => PhaseDissipationSpace K (derivativeOrders n 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))
/-- The continuous collision moment for one term of the spatial Leibniz expansion. -/
private def hardQuadraticMomentComponentCLM {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    (a b : Ix (derivativeOrders N 0)) (hab : (∑ j, (a.val + b.val) j) ≤ N)
    (i : MacroMomentIdx) : W K N →L[ℝ] W K N →L[ℝ] Z :=
  (exists_hardMomentComponent hK hhard hN a b hab i).choose
private theorem hardQuadraticMomentComponentCLM_ae {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    (a b : Ix (derivativeOrders N 0)) (hab : (∑ j, (a.val + b.val) j) ≤ N)
    (i : MacroMomentIdx) (u v : W K N) :
    ⇑(hardQuadraticMomentComponentCLM hK hhard hN a b hab i u v) =ᵐ[volume]
      testedSpatialComponents (hK.fixedTestCollisionBilin (hhard.trilinear_range hK)
        (macroMomentSchwartz i)) u v a b :=
  (exists_hardMomentComponent hK hhard hN a b hab i).choose_spec u v
/-- The spatial Leibniz sum with values in the spatial L² space. -/
def hardQuadraticMomentCLM
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    (a : Ix (derivativeOrders N 0)) (i : MacroMomentIdx) :
    W K N →L[ℝ] W K N →L[ℝ] Z :=
  ∑ b : ↥(Finset.Iic a.val), (phaseLeibnizCoefficient a.val b.val : ℝ) •
    hardQuadraticMomentComponentCLM hK hhard hN
      ⟨b.val, (derivativeOrders N 0).downward_closed (Finset.mem_Iic.mp b.property) a.property⟩
      ⟨a.val - b.val, (derivativeOrders N 0).downward_closed tsub_le_self a.property⟩
      (by rw [add_comm, tsub_add_cancel_of_le (Finset.mem_Iic.mp b.property)]; exact a.property.1) i
/-- The quadratic source map agrees almost everywhere with the Leibniz collision moment. -/
theorem hardQuadraticMomentCLM_ae
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    (a : Ix (derivativeOrders N 0)) (i : MacroMomentIdx) (u v : W K N) :
    ⇑(hardQuadraticMomentCLM hK hhard hN a i u v) =ᵐ[volume]
      hK.differentiatedCollisionMoment (hhard.trilinear_range hK)
        (macroMomentSchwartz i) u v a.val := by
  let I := ↥(Finset.Iic a.val)
  let b₁ (b : I) : Ix (derivativeOrders N 0) :=
    ⟨b.val, (derivativeOrders N 0).downward_closed (Finset.mem_Iic.mp b.property) a.property⟩
  let b₂ (b : I) : Ix (derivativeOrders N 0) :=
    ⟨a.val - b.val, (derivativeOrders N 0).downward_closed tsub_le_self a.property⟩
  have hh (b : I) : (∑ j, ((b₁ b).val + (b₂ b).val) j) ≤ N := by
    change (∑ j, (b.val + (a.val - b.val)) j) ≤ N
    rw [add_comm, tsub_add_cancel_of_le (Finset.mem_Iic.mp b.property)]
    exact a.property.1
  let q (b : I) := hardQuadraticMomentComponentCLM hK hhard hN (b₁ b) (b₂ b) (hh b) i u v
  let c (b : I) : ℝ := phaseLeibnizCoefficient a.val b.val
  have hQ : hardQuadraticMomentCLM hK hhard hN a i u v = ∑ b, c b • q b := by
    simp only [hardQuadraticMomentCLM, sum_apply, smul_apply, q, c, b₁, b₂]
    rfl
  rw [hQ]
  have he (b : I) := hardQuadraticMomentComponentCLM_ae hK hhard hN (b₁ b) (b₂ b) (hh b) i u v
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
theorem exists_enorm_hardQuadraticMomentCLM_self_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N) (i : MacroMomentIdx) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a : Ix (derivativeOrders N 0)),
      ‖hardQuadraticMomentCLM hK hhard hN a i u u‖ₑ ≤
        C * (‖u.toEnergy‖ₑ * (spatialMacroCoefficientGradient u +
          ‖(spatialMicroPart hK u).coordinates.snd‖ₑ)) := by
  obtain ⟨C, hC, hBound⟩ := exists_hardMomentDiagonal_le hK hhard hN
  let c (a : Ix (derivativeOrders N 0)) :=
    ∑ b : ↥(Finset.Iic a.val), ‖(phaseLeibnizCoefficient a.val b.val : ℝ)‖ₑ
  let M := ∑ a : Ix (derivativeOrders N 0), c a
  have hM : M ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.sum_ne_top.mpr fun _ _ => enorm_ne_top
  refine ⟨M * C, ENNReal.mul_ne_top hM hC, fun u a => ?_⟩
  let T := ‖u.toEnergy‖ₑ * (spatialMacroCoefficientGradient u +
    ‖(spatialMicroPart hK u).coordinates.snd‖ₑ)
  unfold hardQuadraticMomentCLM
  simp only [sum_apply, smul_apply]
  refine (enorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b : ↥(Finset.Iic a.val), ‖(phaseLeibnizCoefficient a.val b.val : ℝ)‖ₑ * (C * T) := by
      refine Finset.sum_le_sum fun b _ => ?_
      let b₁ : Ix (derivativeOrders N 0) :=
        ⟨b.val, (derivativeOrders N 0).downward_closed (Finset.mem_Iic.mp b.property) a.property⟩
      let b₂ : Ix (derivativeOrders N 0) :=
        ⟨a.val - b.val, (derivativeOrders N 0).downward_closed tsub_le_self a.property⟩
      have hb : (∑ j, (b₁.val + b₂.val) j) ≤ N := by
        change (∑ j, (b.val + (a.val - b.val)) j) ≤ N
        rw [add_comm, tsub_add_cancel_of_le (Finset.mem_Iic.mp b.property)]
        exact a.property.1
      exact enorm_smul_le.trans (mul_le_mul' le_rfl (hBound b₁ b₂ hb i _
        (hardQuadraticMomentComponentCLM_ae hK hhard hN b₁ b₂ hb i) u))
    _ = c a * (C * T) := (Finset.sum_mul _ _ _).symm
    _ ≤ (M * C) * T := by
      rw [mul_assoc]
      exact mul_le_mul' (Finset.single_le_sum (f := c) (fun _ _ => bot_le) (Finset.mem_univ a))
        le_rfl
/-- The coefficients of the dual test `e*_i` in the basis of Gaussian moment tests. -/
private def dualMomentCoefficient (i : MacroMomentIdx) : MacroMomentIdx → ℝ :=
  (exists_macroMomentDual_eq_sum i).choose
/-- The spatially differentiated nonlinear collision source tested against
one of the thirteen moment duals. -/
def hardQuadraticDualMomentCLM
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    (a : Ix (derivativeOrders N 0)) (i : MacroMomentIdx) : W K N →L[ℝ] W K N →L[ℝ] Z :=
  ∑ j, dualMomentCoefficient i j • hardQuadraticMomentCLM hK hhard hN a j
/-- The dual quadratic source agrees almost everywhere with the Leibniz collision moment against the
dual test. -/
theorem hardQuadraticDualMomentCLM_ae
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    (a : Ix (derivativeOrders N 0)) (i : MacroMomentIdx) (u v : W K N) :
    ⇑(hardQuadraticDualMomentCLM hK hhard hN a i u v) =ᵐ[volume]
      hK.differentiatedCollisionMoment (hhard.trilinear_range hK)
        (macroMomentDual i) u v a.val := by
  let c := dualMomentCoefficient i
  let q (j : MacroMomentIdx) := hardQuadraticMomentCLM hK hhard hN a j u v
  have he : macroMomentDual i = ∑ j, c j • macroMomentSchwartz j :=
    (exists_macroMomentDual_eq_sum i).choose_spec
  have hEq : hardQuadraticDualMomentCLM hK hhard hN a i u v = ∑ j, c j • q j := by
    simp only [hardQuadraticDualMomentCLM, sum_apply, smul_apply, c, q]
  rw [hEq, he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => c j • q j),
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (c j) (q j)),
    ae_all_iff.mpr (fun j => hardQuadraticMomentCLM_ae hK hhard hN a j u v)] with x hx hs hp
  have hR := hK.differentiatedCollisionMoment_sum (hhard.trilinear_range hK) u v a.val
    macroMomentSchwartz c x
  rw [hx]
  simp only [Finset.sum_apply]
  refine Eq.trans ?_ hR.symm
  exact Finset.sum_congr rfl fun j _ => (hs j).trans (congrArg (c j * ·) (hp j))
/-- The bound (6.6) for each of the dual tests of the moment equations. -/
theorem exists_enorm_hardQuadraticDualMomentCLM_self_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N) (i : MacroMomentIdx) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a : Ix (derivativeOrders N 0)),
      ‖hardQuadraticDualMomentCLM hK hhard hN a i u u‖ₑ ≤
        C * (‖u.toEnergy‖ₑ * (spatialMacroCoefficientGradient u +
          ‖(spatialMicroPart hK u).coordinates.snd‖ₑ)) := by
  choose C hC hBound using fun j => exists_enorm_hardQuadraticMomentCLM_self_le hK hhard hN j
  let M := ∑ j, ‖dualMomentCoefficient i j‖ₑ * C j
  refine ⟨M, ENNReal.sum_ne_top.mpr fun j _ => ENNReal.mul_ne_top enorm_ne_top (hC j),
    fun u a => ?_⟩
  let T := ‖u.toEnergy‖ₑ * (spatialMacroCoefficientGradient u +
    ‖(spatialMicroPart hK u).coordinates.snd‖ₑ)
  unfold hardQuadraticDualMomentCLM
  simp only [sum_apply, smul_apply]
  refine (enorm_sum_le _ _).trans ?_
  rw [show M * T = ∑ j, (‖dualMomentCoefficient i j‖ₑ * C j) * T from Finset.sum_mul _ _ _]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  exact enorm_smul_le.trans (mul_le_mul' le_rfl (hBound j u a))
end KineticTheory.Boltzmann.AMUXY.AA
