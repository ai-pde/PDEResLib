import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.QuadraticMacroMoment

/-!
# The differentiated Gaussian collision moment as a spatial L² map

The term `∂^α h` of Lemma 6.2 is a sum over the spatial Leibniz rule of collision moments of spatial
derivatives of `g`. This file packages each term as a bounded bilinear map from the spatial
dissipation graph into `L²(ℝ³_x)`, which is the form in which the moment equations are integrated in
time.

## Main results

* `IsPowerLawNonCutoff.quadraticMomentComponentCLM`: the `L²`-valued bilinear map of one Leibniz
  term.
* `IsPowerLawNonCutoff.quadraticMomentComponentCLM_ae`: its pointwise values.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))

/-- An `L²` bound by `C ‖u‖_H ‖v‖_D` gives an operator-norm bound `C ‖u‖ ‖v‖` on the graph. -/
private theorem norm_testedComponent_le {K : CollisionKernel 3} {N : ℕ}
    (u v : W K N) {q : V → ℝ} (hq : MemLp q 2 volume) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : eLpNorm q 2 volume ≤ C * (‖u.toEnergy‖ₑ * ‖v.coordinates.snd‖ₑ)) :
    ‖hq.toLp q‖ ≤ C.toReal * ‖u‖ * ‖v‖ := by
  rw [← eLpNorm_congr_ae hq.coeFn_toLp, ← Lp.enorm_def] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hC
    (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)) h
  simp only [toReal_enorm, ENNReal.toReal_mul] at h'
  rw [mul_assoc]
  exact h'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul u.norm_toEnergy_le (WithLp.norm_snd_le _ v.coordinates)
      (norm_nonneg _) (norm_nonneg _)) ENNReal.toReal_nonneg)

/-- The bilinear map `(u, v) ↦ [x ↦ B(U u x, V v x)]` into `L²(ℝ³_x)`, given that the values are
square integrable. -/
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

/-- The graph moment of the sections of two spatial components agrees almost everywhere with the
tested spatial components. -/
private theorem collisionMomentGraphLp_ae {K : CollisionKernel 3} {N : ℕ}
    (B : D K →L[ℝ] D K →L[ℝ] ℝ) (a b : Ix (derivativeOrders N 0)) (u v : W K N) :
    (fun x => B (spatialVelocitySectionCLM a u x) (spatialVelocitySectionCLM b v x)) =ᵐ[volume]
      testedSpatialComponents B u v a b := by
  filter_upwards [spatialVelocitySectionCLM_ae u a, spatialVelocitySectionCLM_ae v b]
    with x hx hy
  exact congrArg₂ (fun f g : D K => B f g) hx hy

/-- The L²-valued bilinear map for one term of the Leibniz sum. -/
def _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.quadraticMomentComponentCLM
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (a b : Ix (derivativeOrders N 0)) (hab : (∑ j, (a.val + b.val) j) ≤ N)
    (i : MacroMomentIdx) : W K N →L[ℝ] W K N →L[ℝ] Z := by
  let C := (hK.exists_fixedTestCollisionBilin_spatialComponents_le hsoft hγ hN).choose
  have hC := (hK.exists_fixedTestCollisionBilin_spatialComponents_le hsoft hγ hN).choose_spec
  let B := hK.fixedTestCollisionBilin hγ (macroMomentSchwartz i)
  let U := spatialVelocitySectionCLM (K := K) a
  let V' := spatialVelocitySectionCLM (K := K) b
  have hm (u v : W K N) : MemLp (fun x => B (U u x) (V' v x)) 2 volume :=
    ((hC.2 u v a b hab i).1 : MemLp (testedSpatialComponents B u v a b) 2 volume).ae_eq
      (collisionMomentGraphLp_ae B a b u v).symm
  refine (testedLpLinear B U V' hm).mkContinuous₂ C.toReal fun u v => ?_
  apply norm_testedComponent_le u v (hm u v) hC.1
  exact (eLpNorm_congr_ae (collisionMomentGraphLp_ae B a b u v)).trans_le
    (hC.2 u v a b hab i).2.1

/-- The bilinear map of one Leibniz term agrees almost everywhere with the tested spatial
components. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.quadraticMomentComponentCLM_ae
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (a b : Ix (derivativeOrders N 0)) (hab : (∑ j, (a.val + b.val) j) ≤ N)
    (i : MacroMomentIdx) (u v : W K N) :
    ⇑(hK.quadraticMomentComponentCLM hsoft hγ hN a b hab i u v) =ᵐ[volume]
      testedSpatialComponents (hK.fixedTestCollisionBilin hγ (macroMomentSchwartz i)) u v a b := by
  let B := hK.fixedTestCollisionBilin hγ (macroMomentSchwartz i)
  have he := collisionMomentGraphLp_ae B a b u v
  have hm : MemLp (testedSpatialComponents B u v a b) 2 volume :=
    ((hK.exists_fixedTestCollisionBilin_spatialComponents_le hsoft hγ hN).choose_spec.2
      u v a b hab i).1
  have hM := hm.ae_eq he.symm
  change ⇑(hM.toLp _) =ᵐ[volume] testedSpatialComponents B u v a b
  exact hM.coeFn_toLp.trans he

end KineticTheory.Boltzmann.AMUXY.JFA
