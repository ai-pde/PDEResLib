import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Moments.SpatialMomentBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Energy.HardCollisionNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.MacroCollisionMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.DualCollisionMoment
/-! # The spatial collision source of the hard-potential moment system -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "W" => fun K n => PhaseDissipationSpace K (I n 0)
  (fun _ => ContinuousWeight.bracketRpow V 0)
-- Part I uses the same pointwise application on L². Its constructor is private.
private def testedLpLinear {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ)
    (U : E →L[ℝ] Lp F 2 (volume : Measure V))
    (V' : G →L[ℝ] Lp F 2 (volume : Measure V))
    (hm : ∀ u v, MemLp (fun x => B (U u x) (V' v x)) 2 volume) :
    E →ₗ[ℝ] G →ₗ[ℝ] Z := by
  let Q (u : E) (v : G) : Z := (hm u v).toLp _
  have hF (u : E) (v : G) :
      ⇑(Q u v) =ᵐ[volume] fun x => B (U u x) (V' v x) := (hm u v).coeFn_toLp
  have hadd {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
      (L : M →L[ℝ] Lp F 2 (volume : Measure V)) (u v : M) :
      ⇑(L (u + v)) =ᵐ[volume] fun x => L u x + L v x := by
    have he : L (u + v) = L u + L v := map_add _ _ _
    exact (EventuallyEq.of_eq (congrArg (fun a : Lp F 2 volume => ⇑a) he)).trans
      (Lp.coeFn_add _ _)
  have hsmul {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
      (L : M →L[ℝ] Lp F 2 (volume : Measure V)) (c : ℝ) (u : M) :
      ⇑(L (c • u)) =ᵐ[volume] fun x => c • L u x := by
    have he : L (c • u) = c • L u := map_smul _ _ _
    exact (EventuallyEq.of_eq (congrArg (fun a : Lp F 2 volume => ⇑a) he)).trans
      (Lp.coeFn_smul _ _)
  refine LinearMap.mk₂ ℝ Q ?_ ?_ ?_ ?_
  · intro u v w
    apply Lp.ext
    filter_upwards [hF (u + v) w, hF u w, hF v w, hadd U u v,
      Lp.coeFn_add (Q u w) (Q v w)] with x hx hu hv hAdd hSum
    change Q (u + v) w x = (Q u w + Q v w) x
    rw [hx, hSum, Pi.add_apply, hu, hv, hAdd, map_add, add_apply]
  · intro c u v
    apply Lp.ext
    filter_upwards [hF (c • u) v, hF u v, hsmul U c u,
      Lp.coeFn_smul c (Q u v)] with x hx hu hc hSmul
    change Q (c • u) v x = (c • Q u v) x
    rw [hx, hSmul, Pi.smul_apply, hu, hc, map_smul, smul_apply]
  · intro u v w
    apply Lp.ext
    filter_upwards [hF u (v + w), hF u v, hF u w, hadd V' v w,
      Lp.coeFn_add (Q u v) (Q u w)] with x hx hv hw hAdd hSum
    change Q u (v + w) x = (Q u v + Q u w) x
    rw [hx, hSum, Pi.add_apply, hv, hw, hAdd, map_add]
  · intro c u v
    apply Lp.ext
    filter_upwards [hF u (c • v), hF u v, hsmul V' c v,
      Lp.coeFn_smul c (Q u v)] with x hx hv hc hSmul
    change Q u (c • v) x = (c • Q u v) x
    rw [hx, hSmul, Pi.smul_apply, hv, hc, map_smul]
/-- One differentiated collision moment as a continuous bilinear map into spatial L². -/
theorem exists_hardMomentComponent {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {n : ℕ} (hn : 3 ≤ n)
    (a b : Ix (I n 0)) (hab : (∑ j, (a.val + b.val) j) ≤ n) (i : MacroMomentIdx) :
    let B := hK.fixedTestCollisionBilin (hhard.trilinear_range hK) (macroMomentSchwartz i)
    ∃ Q : W K n →L[ℝ] W K n →L[ℝ] Z, ∀ u v,
      ⇑(Q u v) =ᵐ[volume] testedSpatialComponents B u v a b := by
  intro B
  obtain ⟨C, hC, hBound⟩ := exists_hardSpatialMomentComponent_le hK hhard
  let U := spatialVelocitySectionCLM (K := K) a
  let V' := spatialVelocitySectionCLM (K := K) b
  have he (u v : W K n) :
      (fun x => B (U u x) (V' v x)) =ᵐ[volume] testedSpatialComponents B u v a b := by
    filter_upwards [spatialVelocitySectionCLM_ae u a, spatialVelocitySectionCLM_ae v b] with x hx hy
    exact congrArg₂ (fun f g => B f g) hx hy
  have hm (u v : W K n) : MemLp (fun x => B (U u x) (V' v x)) 2 volume :=
    (hBound hn u v a b hab i).1.ae_eq (he u v).symm
  let q := testedLpLinear B U V' hm
  have hq (u v : W K n) : ⇑(q u v) =ᵐ[volume] testedSpatialComponents B u v a b :=
    (hm u v).coeFn_toLp.trans (he u v)
  have hN (u v : W K n) : ‖q u v‖ ≤ C.toReal * ‖u‖ * ‖v‖ := by
    have h := (hBound hn u v a b hab i).2
    rw [← eLpNorm_congr_ae (hq u v), ← Lp.enorm_def] at h
    have hr := ENNReal.toReal_mono (by finiteness) h
    simp only [ENNReal.toReal_mul, toReal_enorm] at hr
    refine hr.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left u.norm_toEnergy_le ENNReal.toReal_nonneg)
      v.norm_toEnergy_le (norm_nonneg _) (by positivity)
  exact ⟨q.mkContinuous₂ C.toReal hN, hq⟩
/-- The hard graph moment of a quadratic input has the macroscopic gradient and microscopic
dissipation on the right of (4.4). The ordinary velocity estimate removes the need to use a
weighted energy norm in this bound. -/
theorem exists_hardMomentDiagonal_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a b : Ix (I n 0)) (_hab : (∑ j, (a.val + b.val) j) ≤ n)
      (i : MacroMomentIdx) (Q : W K n →L[ℝ] W K n →L[ℝ] Z),
      (∀ u v, ⇑(Q u v) =ᵐ[volume] testedSpatialComponents
        (hK.fixedTestCollisionBilin (hhard.trilinear_range hK) (macroMomentSchwartz i)) u v a b) →
      ∀ u, ‖Q u u‖ₑ ≤ C * (‖u.toEnergy‖ₑ * (spatialMacroCoefficientGradient u +
        ‖(spatialMicroPart hK u).coordinates.snd‖ₑ)) := by
  obtain ⟨C, hC, hBound⟩ := exists_hardSpatialMomentComponent_le hK hhard
  obtain ⟨A, hA, hMacro⟩ := exists_hardMacroCollisionMoment_le hK hhard hn
  obtain ⟨P, hP, hProj⟩ := hK.exists_norm_spatialMacroPart_le (N := n)
  obtain ⟨D, hD, hDiss⟩ := exists_hardEnergyNorm_le_collisionNorm hK hhard
  let C' := C * ENNReal.ofReal (1 + P) * ENNReal.ofReal D
  refine ⟨A + (C' + C' + C'), by dsimp only [C']; finiteness, fun a b hab i Q hQ u => ?_⟩
  let p : W K n := spatialMacroPart hK u
  let m : W K n := spatialMicroPart hK u
  let E := ‖u.toEnergy‖ₑ
  let S := ‖m.coordinates.snd‖ₑ
  let G := spatialMacroCoefficientGradient u
  have hSplit : p + m = u := by
    change p + (u - p) = u
    abel
  have hp : ‖p.toEnergy‖ ≤ P * ‖u.toEnergy‖ := p.norm_toEnergy_le.trans (hProj u)
  have hp' : ‖p.toEnergy‖ₑ ≤ ENNReal.ofReal (1 + P) * E := by
    change ‖p.toEnergy‖ₑ ≤ ENNReal.ofReal (1 + P) * ‖u.toEnergy‖ₑ
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hp.trans (mul_le_mul_of_nonneg_right (by linarith)
      (norm_nonneg _)))
  have hm : ‖m.toEnergy‖ₑ ≤ ENNReal.ofReal (1 + P) * E := by
    change ‖m.toEnergy‖ₑ ≤ ENNReal.ofReal (1 + P) * ‖u.toEnergy‖ₑ
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change ‖PhaseDissipationSpace.toEnergy (u - p)‖ ≤ _
    rw [map_sub, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add_right hp _)
  have hd : ‖m.toEnergy‖ₑ ≤ ENNReal.ofReal D * S := by
    change ‖m.toEnergy‖ₑ ≤ ENNReal.ofReal D * ‖m.coordinates.snd‖ₑ
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hD]
    exact ENNReal.ofReal_le_ofReal (hDiss m)
  have hNorm (x y : W K n) : ‖Q x y‖ₑ ≤ C * (‖x.toEnergy‖ₑ * ‖y.toEnergy‖ₑ) := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (hQ x y)]
    exact (hBound hn x y a b hab i).2
  have hpp : ‖Q p p‖ₑ ≤ A * (E * G) := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (hQ p p)]
    exact (hMacro u a b hab i).2
  have hpm := (hNorm p m).trans ((mul_le_mul' le_rfl (mul_le_mul' hp' hd)).trans_eq
    (show _ = C' * (E * S) by unfold C'; ac_rfl))
  have hmp := (hNorm m p).trans ((mul_le_mul' le_rfl (mul_le_mul' hd hp')).trans_eq
    (show _ = C' * (E * S) by unfold C'; ac_rfl))
  have hmm := (hNorm m m).trans ((mul_le_mul' le_rfl (mul_le_mul' hm hd)).trans_eq
    (show _ = C' * (E * S) by unfold C'; ac_rfl))
  have he : Q u u = Q p p + Q p m + Q m p + Q m m := by
    rw [← hSplit]
    simp only [map_add, add_apply]
    abel
  rw [he]
  calc
    _ ≤ A * (E * G) + C' * (E * S) + C' * (E * S) + C' * (E * S) :=
      enorm_add_le_of_le (enorm_add_le_of_le (enorm_add_le_of_le hpp hpm) hmp) hmm
    _ = A * (E * G) + (C' + C' + C') * (E * S) := by ring
    _ ≤ (A + (C' + C' + C')) * (E * G) + (A + (C' + C' + C')) * (E * S) :=
      add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
    _ = _ := by rw [← mul_add, ← mul_add E]
end KineticTheory.Boltzmann.AMUXY.AA
