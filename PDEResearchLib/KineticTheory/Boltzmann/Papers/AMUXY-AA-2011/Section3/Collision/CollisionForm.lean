import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Collision.CollisionCoreBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.WeightedCollisionExtension
/-! # The continuous nonlinear form in the fixed-weight energy -/
open MeasureTheory PDEResLib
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
/-- One differentiated energy coordinate with the derivatives transferred
to the test. This form on the smooth core uses no derivatives of the kernel. -/
def collisionFixedComponentCore {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (a : PhaseMultiIndex 3 3) (ℓ : ℝ) :
    S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] ℝ :=
  let T := (smoothCollisionCoreDerivative a).comp
    ((smoothCollisionCoreWeight (2 * ℓ)).comp (smoothCollisionCoreDerivative a))
  ((-1 : ℝ) ^ size a) • LinearMap.mk₂ ℝ
    (fun f g => (hK.smoothPhaseCollisionLinear [] f g).comp T)
    (fun _ _ _ => by simp only [map_add, LinearMap.add_apply, LinearMap.add_comp])
    (fun _ _ _ => by simp only [map_smul, LinearMap.smul_apply, LinearMap.smul_comp])
    (fun _ _ _ => by simp only [map_add, LinearMap.add_comp])
    (fun _ _ _ => by simp only [map_smul, LinearMap.smul_comp])
/-- Proposition 3.2 bounds the tested collision derivative on the core. -/
private theorem exists_collisionFixedComponentCore_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ)
    {n : ℕ} (hn : 6 ≤ n) {ℓ : ℝ} (hℓ : 3 / 2 + 2 * s + γ < ℓ) (a : I (orders n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g h : S,
      ‖collisionFixedComponentCore hK a.val ℓ f g h‖ ≤
        C * ‖(G hK n ℓ f).toEnergy‖ * N (G hK n ℓ g) * N (G hK n ℓ h) := by
  obtain ⟨w, hw⟩ := exists_phaseWordIndex_eq a.val
  let q := phaseLeibnizTerms w ⟨0, 0, []⟩
  have hLen : size a.val = w.length := hw ▸ phaseOrder_wordIndex w
  have hOrder (j : Fin q.length) : size (q.get j).first + size (q.get j).second ≤ n := by
    have he := phaseLeibnizTerm_order_le w ⟨0, 0, []⟩ (List.get_mem q j)
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add] at he
    exact he.trans (hLen ▸ a.property.1)
  choose C hC hBound using fun j => exists_hardCollisionCoreTerm_le hK hhard hn hℓ
    (hOrder j) (q.get j).maxwellian
  let A := ∑ j, C j
  have hA : A ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => hC j
  refine ⟨A.toReal, ENNReal.toReal_nonneg, fun f g h => ?_⟩
  let H := smoothCollisionCoreWeight (2 * ℓ) (smoothCollisionCoreDerivative a.val h)
  let h₀ := phaseBracketMul ℓ (D h a.val)
  let T (t : PhaseLeibnizTerm) :=
    phaseBackgroundPairing K (maxwellianDerivative t.maxwellian) (D f t.first) (D g t.second) H
  have hEq : collisionFixedComponentCore hK a.val ℓ f g h = ∑ j, T (q.get j) := by
    have he := hK.phaseLeibnizTerms_eq_tested w f.property.1 g.property.1 H.property.1
      f.property.2 g.property.2 H.property.2
    rw [hw] at he
    have hCore : collisionFixedComponentCore hK a.val ℓ f g h =
        (-1 : ℝ) ^ size a.val * phaseBackgroundPairing K (maxwellianDerivative []) f g
          (D H a.val) := rfl
    rw [hCore, hLen, ← he]
    exact (Fin.sum_univ_fun_getElem (l := q) (f := T)).symm
  have hT (j : Fin q.length) : ‖T (q.get j)‖ₑ ≤
      C j * ‖(G hK n ℓ f).toEnergy‖ₑ * ‖(G hK n ℓ g).coordinates.snd‖ₑ *
        ‖(G hK n ℓ h).coordinates.snd‖ₑ := by
    have he := hBound j f g (contDiff_phaseBracketMul ℓ
      (contDiff_smoothPhaseDerivatives h.property.1 a.val)) (hasCompactSupport_phaseBracketMul ℓ
        (hasCompactSupport_smoothPhaseDerivatives h.property.2 a.val))
    change ‖phaseBackgroundPairing K (maxwellianDerivative (q.get j).maxwellian)
      (D f (q.get j).first) (D g (q.get j).second) (phaseBracketMul ℓ h₀)‖ₑ ≤ _ at he
    rw [show phaseBracketMul ℓ h₀ = (H : Phase → ℝ) by
      unfold h₀ H
      rw [phaseBracketMul_twice]
      rfl] at he
    exact he.trans (mul_le_mul' le_rfl (fixedDissipationCore_slice_le hK h a))
  have hE : ‖collisionFixedComponentCore hK a.val ℓ f g h‖ₑ ≤
      A * ‖(G hK n ℓ f).toEnergy‖ₑ * ‖(G hK n ℓ g).coordinates.snd‖ₑ *
        ‖(G hK n ℓ h).coordinates.snd‖ₑ := by
    rw [hEq]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hT j).trans_eq ?_)
    simp only [A, Finset.sum_mul]
  simpa only [ENNReal.toReal_mul, toReal_enorm, phaseCollisionNorm] using
    ENNReal.toReal_mono (by finiteness) hE
/-- Extend one weighted nonlinear coordinate by density, retaining
the mixed energy and dissipation bound on the full graph. -/
theorem exists_fixedCollisionComponent {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ)
    {n : ℕ} (hn : 6 ≤ n) {ℓ : ℝ} (hℓ : 3 / 2 + 2 * s + γ < ℓ) (a : I (orders n n)) :
    let X := FixedDissipation K n ℓ
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ,
      (∀ u v w, ‖F u v w‖ ≤ C * ‖u.toEnergy‖ * N v * N w) ∧
      ∀ f g h : S, F (G hK n ℓ f) (G hK n ℓ g) (G hK n ℓ h) =
        collisionFixedComponentCore hK a.val ℓ f g h := by
  intro X
  obtain ⟨C, hC, h⟩ := exists_collisionFixedComponentCore_le hK hhard hn hℓ a
  let L := G hK n ℓ
  have hL := denseRange_fixedDissipationCore hK n ℓ
  have hCoarse (f g h₀ : S) : ‖collisionFixedComponentCore hK a.val ℓ f g h₀‖ ≤
      C * ‖L f‖ * ‖L g‖ * ‖L h₀‖ := by
    refine (h f g h₀).trans ?_
    exact mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left (L f).norm_toEnergy_le hC)
      (WithLp.norm_snd_le _ (L g).coordinates) (norm_nonneg _) (by positivity))
      (WithLp.norm_snd_le _ (L h₀).coordinates) (norm_nonneg _) (by positivity)
  obtain ⟨F, _, hF⟩ := exists_extend_trilinear_of_bound (collisionFixedComponentCore hK a.val ℓ)
    L L L hL hL hL hC hCoarse
  refine ⟨C, hC, F, ?_, hF⟩
  let Q (t : X × X × X) :=
    ‖F t.1 t.2.1 t.2.2‖ ≤ C * ‖t.1.toEnergy‖ * N t.2.1 * N t.2.2
  have hClosed : IsClosed {t | Q t} := by
    apply isClosed_le
    · exact (((F.continuous.comp continuous_fst).clm_apply
        (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)).norm
    · exact ((continuous_const.mul
        (PhaseDissipationSpace.toEnergy.continuous.comp continuous_fst).norm).mul
        (continuous_phaseCollisionNorm.comp (continuous_fst.comp continuous_snd))).mul
        (continuous_phaseCollisionNorm.comp (continuous_snd.comp continuous_snd))
  intro u v w
  exact (hL.prodMap (hL.prodMap hL)).induction_on (p := Q) (u, v, w) hClosed fun ⟨f, g, h₀⟩ => by
    change ‖F (L f) (L g) (L h₀)‖ ≤ _
    rw [hF]
    exact h f g h₀
end KineticTheory.Boltzmann.AMUXY.AA
