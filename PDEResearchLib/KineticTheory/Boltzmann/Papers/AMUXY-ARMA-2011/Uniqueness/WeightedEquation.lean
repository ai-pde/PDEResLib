import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CollisionLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».SharedWeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.WeightedSlices

/-! # The weighted weak equation before applying the spatial cutoff -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open WeakSolutions

local notation "Phase" => PhaseSpace 3 3
local notation "PTest" => PhaseTest 3

/-- A compact test multiplied by a smooth phase weight is still a compact test. -/
def weightPhaseTest {T : ℝ} (φ : PTest T) (W : Phase → ℝ) (hW : ContDiff ℝ ∞ W) :
    PTest T where
  toFun y := W y.2 * φ.toFun y
  smooth := (hW.comp contDiff_snd).mul φ.smooth
  compact := φ.compact.mul_left
  vanishesBeforeEnd := by
    obtain ⟨τ, hτ, h⟩ := φ.vanishesBeforeEnd
    exact ⟨τ, hτ, fun t ht z => by rw [h t ht z, mul_zero]⟩

/-- Only spatial differentiation contributes to free transport of a phase weight. -/
def transportWeight (W : Phase → ℝ) (z : Phase) : ℝ :=
  ∑ j : Fin 3, z.2 j * fderiv ℝ W z (phaseDirection (.inl j))

theorem freeDerivative_weightPhaseTest {T : ℝ} (φ : PTest T) (W : Phase → ℝ)
    (hW : ContDiff ℝ ∞ W) (t : ℝ) (z : Phase) :
    (weightPhaseTest φ W hW).freeDerivative t z =
      W z * φ.freeDerivative t z + transportWeight W z * φ.toFun (t, z) := by
  have hD := hW.differentiable (by simp)
  have hs : DifferentiableAt ℝ (Prod.snd : ℝ × Phase → Phase) (t, z) :=
    differentiable_snd.differentiableAt
  have hφ := φ.smooth.differentiable (by simp)
  have he (m : ℝ × Phase) :
      fderiv ℝ (weightPhaseTest φ W hW).toFun (t, z) m =
        fderiv ℝ W z m.2 * φ.toFun (t, z) + W z * fderiv ℝ φ.toFun (t, z) m := by
    change fderiv ℝ ((W ∘ Prod.snd) * φ.toFun) (t, z) m = _
    rw [fderiv_mul ((hD z).comp (t, z) hs) (hφ (t, z)),
      fderiv_comp (t, z) (hD z) hs, fderiv_snd]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, Function.comp_apply]
    change W z * fderiv ℝ φ.toFun (t, z) m + φ.toFun (t, z) * fderiv ℝ W z m.2 = _
    ring
  unfold PhaseTest.freeDerivative transportWeight
  simp only [he, map_zero, zero_mul, zero_add, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  have he₁ (j : Fin 3) :
      z.2 j * (fderiv ℝ W z) (phaseDirection (.inl j)) * φ.toFun (t, z) =
        (z.2 j * (fderiv ℝ W z) (phaseDirection (.inl j))) * φ.toFun (t, z) := rfl
  rw [add_comm (∑ j : Fin 3, z.2 j *
      ((fderiv ℝ W z) (phaseDirection (.inl j)) * φ.toFun (t, z))), ← add_assoc]
  congr 1
  · apply congrArg (W z * fderiv ℝ φ.toFun (t, z) (1, 0) + ·)
    exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- The evolution of the weighted unknown with its tested source and transport correction. -/
theorem hasPhaseWeakEquation_mul_weight {T : ℝ} {g₀ : Phase → ℝ} {g : ℝ → Phase → ℝ}
    {source : PTest T → ℝ} (hg : HasPhaseWeakEquation 3 T g₀ g source)
    {W : Phase → ℝ} (hW : ContDiff ℝ ∞ W)
    (hLoc : LocallyIntegrable (fun y : ℝ × Phase => g y.1 y.2)
      ((volume.restrict (Ioo 0 T)).prod volume)) :
    HasPhaseWeakEquation 3 T (fun z => W z * g₀ z) (fun t z => W z * g t z)
      (fun φ => source (weightPhaseTest φ W hW) +
        ∫ t in Ioo 0 T, ∫ z, g t z * (transportWeight W z * φ.toFun (t, z))) := by
  refine ⟨hW.continuous.measurable.mul hg.1, (hW.continuous.measurable.comp measurable_snd).mul
    hg.2.1, fun φ => ?_⟩
  let ν := volume.restrict (Ioo 0 T)
  let L (t : ℝ) := ∫ z, (W z * g t z) * φ.freeDerivative t z
  let R (t : ℝ) := ∫ z, g t z * (transportWeight W z * φ.toFun (t, z))
  have hTW : Continuous (transportWeight W) := by
    unfold transportWeight
    exact continuous_finsetSum _ fun j _ => (by fun_prop : Continuous fun z : Phase => z.2 j).mul
      ((hW.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hL : Integrable (fun y : ℝ × Phase => (W y.2 * g y.1 y.2) *
      φ.freeDerivative y.1 y.2) (ν.prod volume) := by
    have h := hLoc.integrable_smul_right_of_hasCompactSupport
      ((hW.continuous.comp continuous_snd).mul φ.continuous_freeDerivative)
      φ.hasCompactSupport_freeDerivative.mul_left
    exact h.congr (ae_of_all _ fun y => by
      simp only [smul_eq_mul, Function.comp_apply, Pi.mul_apply]
      ring)
  have hR : Integrable (fun y : ℝ × Phase =>
      g y.1 y.2 * (transportWeight W y.2 * φ.toFun y)) (ν.prod volume) :=
    hLoc.integrable_smul_right_of_hasCompactSupport
      ((hTW.comp continuous_snd).mul φ.smooth.continuous) φ.compact.mul_left
  have he : (fun t => ∫ z, g t z * (weightPhaseTest φ W hW).freeDerivative t z)
      =ᵐ[ν] fun t => L t + R t := by
    filter_upwards [hL.prod_right_ae, hR.prod_right_ae] with t htL htR
    rw [← integral_add htL htR]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp only; rw [freeDerivative_weightPhaseTest]; ring
  have hInitial : (∫ z, g₀ z * (weightPhaseTest φ W hW).toFun (0, z)) =
      ∫ z, (W z * g₀ z) * φ.toFun (0, z) := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by change g₀ z * (W z * φ.toFun (0, z)) = _; ring
  have heq := (hg.2.2 (weightPhaseTest φ W hW)).2
  rw [integral_congr_ae he, integral_add hL.integral_prod_left hR.integral_prod_left,
    hInitial] at heq
  exact ⟨hL.integral_prod_left, by
    change -(∫ t in Ioo 0 T, L t) = _ + (source (weightPhaseTest φ W hW) + ∫ t in Ioo 0 T, R t)
    linarith only [heq]⟩

/-- The difference of two tested weak equations has the difference of their tested sources. -/
theorem hasPhaseWeakEquation_sub {T : ℝ} {f₀ g₀ : Phase → ℝ} {f g : ℝ → Phase → ℝ}
    {Sf Sg : PTest T → ℝ} (hf : HasPhaseWeakEquation 3 T f₀ f Sf)
    (hg : HasPhaseWeakEquation 3 T g₀ g Sg)
    (hi₀f : LocallyIntegrable f₀ volume) (hi₀g : LocallyIntegrable g₀ volume)
    (hif : LocallyIntegrable (fun y : ℝ × Phase => f y.1 y.2)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hig : LocallyIntegrable (fun y : ℝ × Phase => g y.1 y.2)
      ((volume.restrict (Ioo 0 T)).prod volume)) :
    HasPhaseWeakEquation 3 T (f₀ - g₀) (fun t => f t - g t) (fun φ => Sf φ - Sg φ) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, fun φ => ?_⟩
  have htf := hif.integrable_smul_right_of_hasCompactSupport
    φ.continuous_freeDerivative φ.hasCompactSupport_freeDerivative
  have htg := hig.integrable_smul_right_of_hasCompactSupport
    φ.continuous_freeDerivative φ.hasCompactSupport_freeDerivative
  have he : (fun t => ∫ z, (f t - g t) z * φ.freeDerivative t z)
      =ᵐ[volume.restrict (Ioo 0 T)] fun t =>
        (∫ z, f t z * φ.freeDerivative t z) - (∫ z, g t z * φ.freeDerivative t z) := by
    filter_upwards [htf.prod_right_ae, htg.prod_right_ae] with t ht ht'
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub ht ht'
  let c : Phase → ℝ := fun z => φ.toFun (0, z)
  have hc : Continuous c := φ.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hcc : HasCompactSupport c := by
    apply φ.compact.comp_isClosedEmbedding
    refine ⟨isEmbedding_prodMkRight (0 : ℝ), ?_⟩
    rw [show range (Prod.mk (0 : ℝ) : Phase → ℝ × Phase) = {0} ×ˢ univ by
      simp [Set.singleton_prod]]
    exact isClosed_singleton.prod isClosed_univ
  have hfa := hi₀f.integrable_smul_right_of_hasCompactSupport hc hcc
  have hga := hi₀g.integrable_smul_right_of_hasCompactSupport hc hcc
  have hSf := (hf.2.2 φ).1
  have hSg := (hg.2.2 φ).1
  refine ⟨(hSf.sub hSg).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub hSf hSg]
  change -( (∫ t in Ioo 0 T, ∫ z, f t z * φ.freeDerivative t z) -
      (∫ t in Ioo 0 T, ∫ z, g t z * φ.freeDerivative t z)) =
    (∫ z, (f₀ z - g₀ z) * c z) + (Sf φ - Sg φ)
  simp only [sub_mul]
  simp only [smul_eq_mul] at hfa hga
  rw [integral_sub hfa hga]
  linarith only [(hf.2.2 φ).2, (hg.2.2 φ).2]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The transport correction in (4.16) is bounded relative to the phase weight. -/
theorem exists_norm_transportWeight_phaseVelocityWeight_le (α ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      ‖transportWeight (phaseVelocityWeight α ℓ) z‖ ≤ C * phaseVelocityWeight α ℓ z := by
  haveI : ContinuousSMul ℝ HilbertPhase := IsBoundedSMul.continuousSMul
  obtain ⟨A, hA, hb⟩ := exists_norm_iteratedFDeriv_spatialVelocityWeight_le α ℓ 1
  refine ⟨3 * A, by positivity, fun z => ?_⟩
  let W := spatialVelocityWeight α ℓ
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ (Vel 3) (Vel 3)).symm.toContinuousLinearMap
  have hWL : phaseVelocityWeight α ℓ = W ∘ L := rfl
  have hW : Differentiable ℝ W :=
    (((contDiff_bracket_rpow ℓ).comp (WithLp.sndL 2 ℝ (Vel 3) (Vel 3)).contDiff).mul
      (contDiff_bracket_rpow (-α))).differentiable (by simp)
  have hD : ‖fderiv ℝ W (L z)‖ ≤ A * bracket z.2 ^ (-1 : ℝ) * phaseVelocityWeight α ℓ z := by
    simpa only [norm_iteratedFDeriv_one, Nat.cast_one,
      show (L z).snd = z.2 from rfl,
      show spatialVelocityWeight α ℓ (L z) = phaseVelocityWeight α ℓ z from rfl]
      using hb (L z)
  have hcoord (j : Fin 3) : ‖L (phaseDirection (.inl j))‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1),
      show L (phaseDirection (.inl j)) =
        WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), (0 : Vel 3)) from rfl,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      PiLp.norm_single]
    norm_num
  have hterm (j : Fin 3) :
      ‖z.2 j * fderiv ℝ (phaseVelocityWeight α ℓ) z (phaseDirection (.inl j))‖ ≤
        A * phaseVelocityWeight α ℓ z := by
    rw [hWL, fderiv_comp z (hW (L z)) L.differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, norm_mul]
    have hd := ((fderiv ℝ W (L z)).le_opNorm (L (phaseDirection (.inl j)))).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hcoord j))
    have hv := (PiLp.norm_apply_le z.2 j).trans (norm_le_bracket z.2)
    refine (mul_le_mul hv (hd.trans hD) (norm_nonneg _)
      (bracket_pos _).le).trans_eq ?_
    rw [Real.rpow_neg_one]
    calc
      _ = A * (bracket z.2 * (bracket z.2)⁻¹) * phaseVelocityWeight α ℓ z := by ring
      _ = _ := by rw [mul_inv_cancel₀ (bracket_pos z.2).ne', mul_one]; rfl
  unfold transportWeight
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans_eq (by
    simp [mul_assoc]))

/-- The weighted difference of two Gaussian solutions has the two mixed collision
terms as a tested source, together with damping and the transport correction. -/
theorem hasPhaseWeakEquation_weighted_gaussian_sub
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : NonCutoff.IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T)
    {f₀ g₀ : Phase → ℝ} {f g : ℝ → Phase → ℝ}
    (hf : HasPhaseWeakEquation 3 T f₀ f (gaussianCollisionSource K ρ κ f))
    (hg : HasPhaseWeakEquation 3 T g₀ g (gaussianCollisionSource K ρ κ g))
    (hi₀f : LocallyIntegrable f₀ volume) (hi₀g : LocallyIntegrable g₀ volume)
    (hif : LocallyIntegrable (fun y : ℝ × Phase => f y.1 y.2)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hig : LocallyIntegrable (fun y : ℝ × Phase => g y.1 y.2)
      ((volume.restrict (Ioo 0 T)).prod volume))
    {M N : ℝ≥0∞} (hM : M ≠ ⊤) (hN : N ≠ ⊤)
    (hfg : ∀ᵐ p : ℝ × Vel 3 ∂(volume.restrict (Ioo 0 T)).prod volume,
      eLpNorm (fun v => f p.1 (p.2, v)) 2 volume ≤ M ∧
      eLpNorm (fun v => g p.1 (p.2, v)) 2 volume ≤ N)
    (W : Phase → ℝ) (hW : ContDiff ℝ ∞ W) :
    let d (t : ℝ) := f t - g t
    HasPhaseWeakEquation 3 T (fun z => W z * (f₀ - g₀) z) (fun t z => W z * d t z)
      (fun φ =>
        let ψ := weightPhaseTest φ W hW
        compactModifiedCollision K ρ κ (fun y => f y.1 y.2) (fun y => d y.1 y.2) ψ +
        compactModifiedCollision K ρ κ (fun y => d y.1 y.2) (fun y => g y.1 y.2) ψ +
        (∫ t in Ioo 0 T, ∫ z, d t z * (transportWeight W z * φ.toFun (t, z))) -
        ∫ t in Ioo 0 T, ∫ z, d t z * (κ * (1 + ‖z.2‖ ^ 2) * ψ.toFun (t, z))) := by
  intro d
  have hd := hasPhaseWeakEquation_sub hf hg hi₀f hi₀g hif hig
  have hweighted := hasPhaseWeakEquation_mul_weight hd hW
    (show LocallyIntegrable (fun y : ℝ × Phase => d y.1 y.2)
      ((volume.restrict (Ioo 0 T)).prod volume) from hif.sub hig)
  convert hweighted using 1
  funext φ
  let ψ := weightPhaseTest φ W hW
  let ν := volume.restrict (Ioo 0 T)
  let V (y : ℝ × Phase) := κ * (1 + ‖y.2.2‖ ^ 2) * ψ.toFun y
  have hV : Continuous V :=
    ((by fun_prop : Continuous fun y : ℝ × Phase => κ * (1 + ‖y.2.2‖ ^ 2))).mul
      ψ.smooth.continuous
  have hVc : HasCompactSupport V := ψ.compact.mul_left
  have hF : Integrable (fun y : ℝ × Phase => f y.1 y.2 * V y) (ν.prod volume) :=
    hif.integrable_smul_right_of_hasCompactSupport hV hVc
  have hG : Integrable (fun y : ℝ × Phase => g y.1 y.2 * V y) (ν.prod volume) :=
    hig.integrable_smul_right_of_hasCompactSupport hV hVc
  have hD : (fun t => ∫ z, d t z * V (t, z)) =ᵐ[ν]
      fun t => (∫ z, f t z * V (t, z)) - (∫ z, g t z * V (t, z)) := by
    filter_upwards [hF.prod_right_ae, hG.prod_right_ae] with t hft hgt
    simp only [d, Pi.sub_apply, sub_mul, integral_sub hft hgt]
  let C (a b : ℝ → Phase → ℝ) :=
    compactModifiedCollision K ρ κ (fun y => a y.1 y.2) (fun y => b y.1 y.2) ψ
  let D (a : ℝ → Phase → ℝ) := ∫ t, (∫ z, a t z * V (t, z)) ∂ν
  let R := ∫ t, (∫ z, d t z * (transportWeight W z * φ.toFun (t, z))) ∂ν
  have hc : C f f - C g g = C f d + C d g :=
    compactModifiedCollision_sub_self hK hκ hT ψ hf.2.1 hg.2.1 hM hN hfg
  have hD' : D d = D f - D g := by
    exact (integral_congr_ae hD).trans (integral_sub hF.integral_prod_left hG.integral_prod_left)
  change C f d + C d g + R - D d = (C f f - D f) - (C g g - D g) + R
  rw [← hc, hD']
  ring

end KineticTheory.Boltzmann.AMUXY.ARMA
