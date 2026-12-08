import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.FrozenEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.EnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SpatialEnergyWeight
import PDEResearchLib.KineticTheory.WeakSolutions.Weights

/-! # Spatial localization of a frozen transport equation in the collision graph -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff WeakSolutions

local notation "W" => PlainCollisionGraph
local notation "H" => PhaseL2 3 3
local notation "X" => smoothCollisionCore

theorem transportDeriv_eq_transportWeight {w : Phase → ℝ} (hw : Differentiable ℝ w) (z : Phase) :
    transportDeriv w z = transportWeight w z := by
  let I := ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)
  have he : (z.2, (0 : Vel 3)) = ∑ j : Fin 3, z.2 j • phaseDirection (.inl j) := by
    have hV : z.2 = ∑ j : Fin 3, z.2 j • EuclideanSpace.single j (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    change I z.2 = _
    calc
      _ = I (∑ j : Fin 3, z.2 j • EuclideanSpace.single j (1 : ℝ)) := congrArg I hV
      _ = _ := by simp only [map_sum, map_smul]; rfl
  rw [transportDeriv_eq_fderiv hw, he, transportWeight, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem phaseTransportCore_eq_transportDeriv (φ : X) (z : Phase) :
    (phaseTransportCore φ).1 z = transportDeriv φ.1 z := by
  rw [phaseTransportCore_apply, transportDeriv_eq_transportWeight
    (φ.2.1.differentiable (by simp)), transportWeight]
  apply Finset.sum_congr rfl
  intro j _
  have hd := fderiv_smoothPhaseDerivatives φ.2.1 0 (.inl j) z
  rw [smoothPhaseDerivatives_zero, zero_add] at hd
  rw [hd]

private theorem weightPhaseTest_separated_inv {T : ℝ} {w : Phase → ℝ}
    (hw : ContDiff ℝ ∞ w) (hwpos : ∀ z, 0 < w z)
    (φ : X) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0) :
    weightPhaseTest (separatedPhaseTest (phaseTestMul (hw.inv (fun z => (hwpos z).ne')) φ)
      η hη hηc hEnd) w hw = separatedPhaseTest φ η hη hηc hEnd := by
  unfold weightPhaseTest separatedPhaseTest
  congr 1
  funext y
  simp only [phaseTestMul_apply]
  change w y.2 * (η y.1 * ((w y.2)⁻¹ * φ.1 y.2)) = _
  rw [mul_left_comm (w y.2), ← mul_assoc (w y.2), mul_inv_cancel₀ (hwpos y.2).ne', one_mul]

/-- A compact tested frozen equation becomes the damped collision-graph
equation after applying the shared spatial weight theorem. -/
theorem isWeakSolution_of_frozen_collision_source
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {f₀ : Phase → ℝ} {b f : ℝ → Phase → ℝ}
    {w : Phase → ℝ} (hw : ContDiff ℝ ∞ w) (hwpos : ∀ z, 0 < w z)
    (hEq : HasPhaseWeakEquation 3 T f₀ f (fun φ =>
      compactModifiedCollision K ρ κ (fun y => b y.1 y.2) (fun y => f y.1 y.2) φ -
        ∫ t in Ioo 0 T, ∫ z, f t z * (κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z))))
    (hLoc : LocallyIntegrable (fun y : ℝ × Phase => f y.1 y.2)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hSlices : ∀ᵐ t ∂volume.restrict (Ioo 0 T), LocallyIntegrable (f t) volume)
    {u₀ : H} {u : ℝ → W K} {Q : ℝ → StrongDual ℝ (W K)} {D : ℝ → H}
    (hQ : MemLp Q 2 (volume.restrict (Ioo 0 T)))
    (hu₀ : (u₀ : Phase → ℝ) =ᵐ[volume] fun z => w z * f₀ z)
    (hu : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (plainFieldL2 K (u t) : Phase → ℝ) =ᵐ[volume] fun z => w z * f t z)
    (hD : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (D t : Phase → ℝ) =ᵐ[volume] fun z => -(κ * (1 + ‖z.2‖ ^ 2)) * w z * f t z)
    (hSource : ∀ (φ : X) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
      (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0),
      compactModifiedCollision K ρ κ (fun y => b y.1 y.2) (fun y => f y.1 y.2)
        (weightPhaseTest (separatedPhaseTest φ η hη hηc hEnd) w hw) =
        ∫ t in Ioo 0 T, Q t (hK.smoothGraphLinear 0 0 0 φ) * η t) :
    (collisionTransportEnergySpace hK).IsWeakSolution T
      (fun z => transportDeriv w z / w z - κ * (1 + ‖z.2‖ ^ 2)) Q u₀ u := by
  let ν := volume.restrict (Ioo 0 T)
  let E := collisionTransportEnergySpace hK
  let J := E.toGelfandTriple.j
  let m (z : Phase) := κ * (1 + ‖z.2‖ ^ 2)
  let i := phaseTestMul (hw.inv (fun z => (hwpos z).ne'))
  let work (t : ℝ) (φ : X) := Q t (E.ofTest (i φ)) - ∫ z, m z * f t z * φ.1 z
  have hTest : HasWeakTransportEquation T f₀ f work := by
    intro φ η hη hηc hEnd
    let ψ := separatedPhaseTest φ η hη hηc hEnd
    have h := (hEq.2.2 ψ).2
    have hColl := hSource (i φ) η hη hηc hEnd
    have he : weightPhaseTest (separatedPhaseTest (i φ) η hη hηc hEnd) w hw = ψ :=
      weightPhaseTest_separated_inv hw hwpos φ η hη hηc hEnd
    rw [he] at hColl
    have hI : (∫ z, f₀ z * ψ.toFun (0, z)) = η 0 * ∫ z, f₀ z * φ.1 z := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by dsimp [ψ, separatedPhaseTest]; ring)
    have hηd : Continuous (deriv η) := hη.continuous_deriv (by simp)
    have hηdc : HasCompactSupport (deriv η) := hηc.deriv
    let a (y : ℝ × Phase) := f y.1 y.2 * (deriv η y.1 * φ.1 y.2)
    let c (y : ℝ × Phase) := f y.1 y.2 * (η y.1 * transportDeriv φ.1 y.2)
    let d (y : ℝ × Phase) := f y.1 y.2 * (m y.2 * (η y.1 * φ.1 y.2))
    have ha : Integrable a (ν.prod volume) :=
      hLoc.integrable_smul_right_of_hasCompactSupport
        ((hηd.comp continuous_fst).mul (φ.2.1.continuous.comp continuous_snd))
        (HasCompactSupport.intro (hηdc.isCompact.prod φ.2.2.isCompact) fun y hy => by
          rcases not_and_or.mp (mt mem_prod.mpr hy) with ht | hz
          · simp [image_eq_zero_of_notMem_tsupport ht]
          · simp [image_eq_zero_of_notMem_tsupport hz])
    have hc : Integrable c (ν.prod volume) :=
      hLoc.integrable_smul_right_of_hasCompactSupport
        ((hη.continuous.comp continuous_fst).mul
          (φ.2.transportDeriv.1.continuous.comp continuous_snd))
        (HasCompactSupport.intro (hηc.isCompact.prod φ.2.transportDeriv.2.isCompact)
          fun y hy => by
            rcases not_and_or.mp (mt mem_prod.mpr hy) with ht | hz
            · simp [image_eq_zero_of_notMem_tsupport ht]
            · simp [image_eq_zero_of_notMem_tsupport hz])
    have hm : Continuous m := by unfold m; fun_prop
    have hd : Integrable d (ν.prod volume) :=
      hLoc.integrable_smul_right_of_hasCompactSupport
        ((hm.comp continuous_snd).mul ψ.smooth.continuous) ψ.compact.mul_left
    have hSplit : (fun t => ∫ z, f t z * ψ.freeDerivative t z)
        =ᵐ[ν] fun t => (∫ z, a (t, z)) + ∫ z, c (t, z) := by
      filter_upwards [ha.prod_right_ae, hc.prod_right_ae] with t hat hct
      rw [← integral_add hat hct]
      exact integral_congr_ae (ae_of_all _ fun z => by
        dsimp only [ψ, a, c]
        rw [freeDerivative_separatedPhaseTest (φ := φ) hη hηc hEnd t z]
        have hCore := phaseTransportCore_eq_transportDeriv φ z
        rw [hCore]
        ring)
    rw [hI, integral_congr_ae hSplit, integral_add ha.integral_prod_left hc.integral_prod_left] at h
    have eqA (t : ℝ) : (∫ z, a (t, z)) = (∫ z, f t z * φ.1 z) * deriv η t := by
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [a]; ring)
    have hη₂ : MemLp η 2 ν := (hη.continuous.memLp_of_hasCompactSupport hηc).restrict _
    have hq : IntegrableOn (fun t => Q t (E.ofTest (i φ)) * η t) (Ioo 0 T) :=
      ((ContinuousLinearMap.apply ℝ ℝ (E.ofTest (i φ))).comp_memLp' hQ).integrable_mul hη₂
    have hRight (t : ℝ) : (work t φ + ∫ z, f t z * transportDeriv φ.1 z) * η t =
        (Q t (E.ofTest (i φ)) * η t - ∫ z, d (t, z)) + ∫ z, c (t, z) := by
      have eqC : (∫ z, c (t, z)) = (∫ z, f t z * transportDeriv φ.1 z) * η t := by
        rw [← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [c]; ring)
      have eqD : (∫ z, d (t, z)) = (∫ z, m z * f t z * φ.1 z) * η t := by
        rw [← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [d]; ring)
      rw [eqC, eqD]
      dsimp only [work]
      ring
    change -(∫ t in Ioo 0 T, (∫ z, _)*_) = _
    simp_rw [← eqA, hRight]
    have hi : (∫ t in Ioo 0 T,
        ((Q t (E.ofTest (i φ)) * η t - ∫ z, d (t, z)) + ∫ z, c (t, z))) =
        ((∫ t in Ioo 0 T, Q t (E.ofTest (i φ)) * η t) -
          ∫ t in Ioo 0 T, ∫ z, d (t, z)) + ∫ t in Ioo 0 T, ∫ z, c (t, z) := calc
      _ = _ := integral_add (hq.sub hd.integral_prod_left) hc.integral_prod_left
      _ = _ := congrArg (fun x => x + ∫ t in Ioo 0 T, ∫ z, c (t, z))
        (integral_sub hq hd.integral_prod_left)
    rw [hi]
    change -(∫ t in Ioo 0 T, ∫ z, a (t, z)) = _
    change -( (∫ t in Ioo 0 T, ∫ z, a (t, z)) + ∫ t in Ioo 0 T, ∫ z, c (t, z)) =
      η 0 * (∫ z, f₀ z * φ.1 z) + (_ - ∫ t in Ioo 0 T, ∫ z, d (t, z)) at h
    change _ = ∫ t in Ioo 0 T, Q t (E.ofTest (i φ)) * η t at hColl
    rw [hColl] at h
    exact by linarith only [h]
  have hS : ∀ᵐ t ∂ν, ∀ φ, work t (phaseTestMul hw φ) = (Q t + J (D t)) (E.ofTest φ) := by
    filter_upwards [hD] with t ht
    intro φ
    have hInv : i (phaseTestMul hw φ) = φ := by
      apply Subtype.ext
      funext z
      simp only [i, phaseTestMul_apply]
      change (w z)⁻¹ * (w z * φ.1 z) = _
      rw [← mul_assoc, inv_mul_cancel₀ (hwpos z).ne', one_mul]
    rw [show work t (phaseTestMul hw φ) = Q t (E.ofTest (i (phaseTestMul hw φ))) -
        ∫ z, m z * f t z * (phaseTestMul hw φ).1 z from rfl, hInv, add_apply,
      GelfandTriple.j_apply, E.toGelfandTriple_ι, E.toL2_ofTest, inner_phaseTestL2]
    have he : (∫ z, D t z * φ.1 z) = -(∫ z, m z * f t z * (phaseTestMul hw φ).1 z) := by
      rw [← integral_neg]
      exact integral_congr_ae (ht.mono fun z hz => by
        dsimp only
        rw [phaseTestMul_apply, hz]
        dsimp only [m]
        ring)
    rw [he, sub_eq_add_neg]
  have hWeighted := E.isWeakSolution_of_mul_weight hTest hSlices hw hwpos hu₀ hu hS
  refine hWeighted.congr_ae Filter.EventuallyEq.rfl (Eventually.of_forall fun _ =>
    Filter.EventuallyEq.rfl) ?_
  filter_upwards [hu, hD] with t ht hd
  intro φ
  rw [add_apply, GelfandTriple.j_apply, E.toGelfandTriple_ι, E.toL2_ofTest, inner_phaseTestL2]
  have hP := integrable_mul_phaseTest (D t) φ
  have hTr : Integrable (fun z => (transportDeriv w z / w z) * E.toL2 (u t) z * φ.1 z) volume :=
    ((Lp.memLp (E.toL2 (u t))).integrable_mul
      (memLp_phaseTest (phaseTestMul (contDiff_transportDeriv hw |>.div hw
        (fun z => (hwpos z).ne')) φ) 2)).congr (ae_of_all _ fun z => by
          rw [Pi.mul_apply, phaseTestMul_apply, Pi.div_apply]
          ring)
  rw [add_assoc, ← integral_add hP hTr]
  congr 1
  apply integral_congr_ae
  exact (ht.and hd).mono fun z hz => by
    rcases hz with ⟨hu, hd⟩
    change E.toL2 (u t) z = _ at hu
    dsimp only
    rw [hd, hu]
    ring

end KineticTheory.Boltzmann.AMUXY.ARMA
