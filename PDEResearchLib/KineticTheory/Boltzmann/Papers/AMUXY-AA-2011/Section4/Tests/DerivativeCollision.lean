import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Collision.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.ComponentEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.PhysicalDerivativeForms
/-! # Independent collision tests for differentiated equations in AA §4 -/
open MeasureTheory PDEResLib PDEResLib
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "I" => PhaseDerivativeIndex
local notation "S" => smoothCollisionCore
local notation "orders" => derivativeOrders
local notation "D" => smoothPhaseDerivatives
local notation "size" => fun (a : PhaseMultiIndex 3 3) => ∑ i, a i
local notation "N" => phaseCollisionNorm
local notation "G" => fixedDissipationCore
/-- The derivative of the collision form with an independent weighted test.
The same scalar form is used in the local fixed-weight iteration. -/
def fixedDerivativeCollisionCore {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} (a : I (orders n n)) (r : ℝ) :
    S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] ℝ :=
  let T := weightedDerivativePhysicalCore a r
  ((-1 : ℝ) ^ size a.val) • LinearMap.mk₂ ℝ
    (fun f g => (hK.smoothPhaseCollisionLinear [] f g).comp T)
    (fun _ _ _ => by simp only [map_add, LinearMap.add_apply, LinearMap.add_comp])
    (fun _ _ _ => by simp only [map_smul, LinearMap.smul_apply, LinearMap.smul_comp])
    (fun _ _ _ => by simp only [map_add, LinearMap.add_comp])
    (fun _ _ _ => by simp only [map_smul, LinearMap.smul_comp])
private theorem exists_fixedDerivativeCollisionCore_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ)
    {n : ℕ} (hn : 6 ≤ n) {ℓ r : ℝ} (hℓ : 3 / 2 + 2 * s + γ < ℓ) (hr : r ≤ ℓ)
    (a : I (orders n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g h : S,
      ‖fixedDerivativeCollisionCore hK a r f g h‖ ≤
        C * ‖(G hK n ℓ f).toEnergy‖ * N (G hK n ℓ g) * N (hK.smoothGraphLinear 0 0 0 h) := by
  obtain ⟨w, hw⟩ := exists_phaseWordIndex_eq a.val
  let q := phaseLeibnizTerms w ⟨0, 0, []⟩
  have hLen : size a.val = w.length := hw ▸ phaseOrder_wordIndex w
  have hOrder (j : Fin q.length) : size (q.get j).first + size (q.get j).second ≤ n := by
    have he := phaseLeibnizTerm_order_le w ⟨0, 0, []⟩ (List.get_mem q j)
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add] at he
    exact he.trans (hLen ▸ a.property.1)
  choose C hC hBound using fun j => exists_hardCollisionCoreTerm_le hK hhard hn hℓ
    (hOrder j) (q.get j).maxwellian
  obtain ⟨B, hB, hMul⟩ := hK.exists_sliceDissipation_mul_nonposWeight_le (r - ℓ)
    (sub_nonpos.mpr hr)
  let A := ∑ j, C j
  let J := B ^ (1 / 2 : ℝ)
  have hJ : J ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB
  have hA : A ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => hC j
  refine ⟨(A * J).toReal, ENNReal.toReal_nonneg, fun f g h => ?_⟩
  let H := smoothCollisionCoreWeight r h
  let h₀ := phaseBracketMul (r - ℓ) h
  let T (t : PhaseLeibnizTerm) :=
    phaseBackgroundPairing K (maxwellianDerivative t.maxwellian) (D f t.first) (D g t.second) H
  have hEq : fixedDerivativeCollisionCore hK a r f g h = ∑ j, T (q.get j) := by
    have he := hK.phaseLeibnizTerms_eq_tested w f.property.1 g.property.1 H.property.1
      f.property.2 g.property.2 H.property.2
    rw [hw] at he
    change (-1 : ℝ) ^ size a.val * phaseBackgroundPairing K (maxwellianDerivative []) f g
      (D H a.val) = _
    rw [hLen, ← he]
    exact (Fin.sum_univ_fun_getElem (l := q) (f := T)).symm
  have hNorm := plainCollisionGraph_norm_eq (hK.smoothGraphLinear 0 0 0 h)
    h.property.1.continuous.measurable (hK.smoothGraphLinear_spec 0 0 0 h).1
  have hTest : sliceDissipation K h₀ ^ (1 / 2 : ℝ) ≤
      J * ‖(hK.smoothGraphLinear 0 0 0 h).coordinates.snd‖ₑ := by
    have he := ENNReal.rpow_le_rpow (hMul h.property.1.continuous.measurable)
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← hNorm] at he
    exact he
  have hW : phaseBracketMul ℓ h₀ = (H : Phase → ℝ) := by
    funext z
    change bracket z.2 ^ ℓ * (bracket z.2 ^ (r - ℓ) * h.val z) = bracket z.2 ^ r * h.val z
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos _), show ℓ + (r - ℓ) = r by ring]
  have hT (j : Fin q.length) : ‖T (q.get j)‖ₑ ≤
      (C j * J) * ‖(G hK n ℓ f).toEnergy‖ₑ * ‖(G hK n ℓ g).coordinates.snd‖ₑ *
        ‖(hK.smoothGraphLinear 0 0 0 h).coordinates.snd‖ₑ := by
    have he := hBound j f g (contDiff_phaseBracketMul (r - ℓ) h.property.1)
      (hasCompactSupport_phaseBracketMul (r - ℓ) h.property.2)
    change ‖phaseBackgroundPairing K (maxwellianDerivative (q.get j).maxwellian)
      (D f (q.get j).first) (D g (q.get j).second) (phaseBracketMul ℓ h₀)‖ₑ ≤ _ at he
    rw [hW] at he
    exact (he.trans (mul_le_mul' le_rfl hTest)).trans_eq (by ac_rfl)
  have hE : ‖fixedDerivativeCollisionCore hK a r f g h‖ₑ ≤
      (A * J) * ‖(G hK n ℓ f).toEnergy‖ₑ * ‖(G hK n ℓ g).coordinates.snd‖ₑ *
        ‖(hK.smoothGraphLinear 0 0 0 h).coordinates.snd‖ₑ := by
    rw [hEq]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hT j).trans_eq ?_)
    simp only [A, Finset.sum_mul]
  simpa only [ENNReal.toReal_mul, toReal_enorm, phaseCollisionNorm] using
    ENNReal.toReal_mono (by finiteness) hE
/-- The differentiated collision equation admits an independent plain graph test at any
weight up to the energy weight. This supplies the collision work terms of (4.7) and (4.8). -/
theorem exists_fixedDerivativeCollisionForm {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ)
    {n : ℕ} (hn : 6 ≤ n) {ℓ r : ℝ} (hℓ : 3 / 2 + 2 * s + γ < ℓ) (hr : r ≤ ℓ)
    (a : I (orders n n)) :
    let X := FixedDissipation K n ℓ
    let P := PlainCollisionGraph K
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : X →L[ℝ] X →L[ℝ] P →L[ℝ] ℝ,
      (∀ u v w, ‖F u v w‖ ≤ C * ‖u.toEnergy‖ * N v * N w) ∧
      ∀ f g h : S, F (G hK n ℓ f) (G hK n ℓ g) (hK.smoothGraphLinear 0 0 0 h) =
        fixedDerivativeCollisionCore hK a r f g h := by
  intro X P
  obtain ⟨C, hC, h⟩ := exists_fixedDerivativeCollisionCore_le hK hhard hn hℓ hr a
  let L := G hK n ℓ
  let L₀ := hK.smoothGraphLinear 0 0 0
  have hd := denseRange_fixedDissipationCore hK n ℓ
  have hd₀ := denseRange_plainCollisionCore hK
  have hCoarse (f g h₀ : S) : ‖fixedDerivativeCollisionCore hK a r f g h₀‖ ≤
      C * ‖L f‖ * ‖L g‖ * ‖L₀ h₀‖ := by
    refine (h f g h₀).trans ?_
    exact mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left (L f).norm_toEnergy_le hC)
      (WithLp.norm_snd_le _ (L g).coordinates) (norm_nonneg _) (by positivity))
      (WithLp.norm_snd_le _ (L₀ h₀).coordinates) (norm_nonneg _) (by positivity)
  obtain ⟨F, _, hF⟩ := exists_extend_trilinear_of_bound (fixedDerivativeCollisionCore hK a r)
    L L L₀ hd hd hd₀ hC hCoarse
  refine ⟨C, hC, F, ?_, hF⟩
  let Q (t : X × X × P) := ‖F t.1 t.2.1 t.2.2‖ ≤ C * ‖t.1.toEnergy‖ * N t.2.1 * N t.2.2
  have hClosed : IsClosed {t | Q t} := by
    apply isClosed_le
    · exact (((F.continuous.comp continuous_fst).clm_apply
        (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)).norm
    · exact ((continuous_const.mul
        (PhaseDissipationSpace.toEnergy.continuous.comp continuous_fst).norm).mul
        (continuous_phaseCollisionNorm.comp (continuous_fst.comp continuous_snd))).mul
        (continuous_phaseCollisionNorm.comp (continuous_snd.comp continuous_snd))
  intro u v w
  exact (hd.prodMap (hd.prodMap hd₀)).induction_on (p := Q) (u, v, w) hClosed fun ⟨f, g, h₀⟩ => by
    change ‖F (L f) (L g) (L₀ h₀)‖ ≤ _
    rw [hF]
    exact h f g h₀
end KineticTheory.Boltzmann.AMUXY.AA
