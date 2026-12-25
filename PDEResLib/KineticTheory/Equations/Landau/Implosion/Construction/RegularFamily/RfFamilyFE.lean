import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.RegularFamily.RfFamilyCoef
import PDEResLib.KineticTheory.Equations.Landau.Implosion.Construction.Background
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Regular families: `F_E` of a regular family is a macro family

The content of `rf_FE_family` (`Reformulation.lean`): for a rotation-invariant regular family `G`,
`s ↦ F_E(G(s))` is a macro family with locally uniform bounds (`rf_FE_family_of`, assembled in
`AugmentedDt.lean`).
`F_E(G(s)) = Σᵢ cᵢ(s) wᵢ` (`rf_FE_family_eq`) with the coefficients of `RfFamilyCoef.lean`;
radial symmetry by the change of variables `V = RW` (`rf_FE_rot`).
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion

/-- **`F_E` of a rotation-invariant function is radial**: `F_E(g)(RX) = (R Ũ(X), P̃(X), B̃(X))`
(change of variables `V = RW`; `M₁`, `|V̊|` invariant, `V̊(RX, RW) = R V̊(X, W)`). -/
theorem rf_FE_rot (B' : Background) {g : PhaseFn} (hg : IsRotInvariant g) (s : ℝ) :
    IsRadialMacro (B'.FE s g) := by
  intro R X
  have hM1 : ∀ W, B'.M1 s (R X) (R W) = B'.M1 s X W := by
    intro W
    rw [B'.M1_eq_mu, B'.M1_eq_mu, Cs_rot, Vring_rot, mu_eq_gauss]
    simp [gauss]
  have hint : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Vel 3 → E),
      ∫ V, F V = ∫ W, F (R W) := fun F =>
    ((R.measurePreserving).integral_comp R.toHomeomorph.measurableEmbedding F).symm
  simp only [Background.FE]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    rw [hint]
    simp only [hM1, hg R, Vring_rot]
    have e : ∀ W, (√(B'.M1 s X W) * g X W) • R (B'.Vring s X W) =
        R.toContinuousLinearEquiv ((√(B'.M1 s X W) * g X W) • B'.Vring s X W) := fun W => by
      rw [map_smul]; rfl
    simp_rw [e]
    exact ContinuousLinearEquiv.integral_comp_comm _ _
  · simp only
    rw [hint]
    simp only [hM1, hg R, Vring_rot, LinearIsometryEquiv.norm_map]
  · simp only
    rw [hint]
    simp only [hM1, hg R, Vring_rot, LinearIsometryEquiv.norm_map]

/-- The `F_E` family of a regular family: smooth slices and the uniform majorant. -/
theorem rf_FE_maj (B : Background) {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G)
    (T : ℝ) : (∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (B.FE σ (G σ))) ∧
      RfMaj η T (fun σ => B.FE σ (G σ)) := by
  have e : (fun σ => B.FE σ (G σ)) = fun σ X =>
      ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (rfW i)) (rfCoef B G i σ X) := by
    funext σ X
    rw [rf_FE_family_eq B hG σ X]
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  have hc := fun i => rf_coef_maj B hG i T
  have hsm : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞
      (fun X => (ContinuousLinearMap.toSpanSingleton ℝ (rfW i)) (rfCoef B G i σ X)) :=
    fun i _ σ hσ => (ContinuousLinearMap.toSpanSingleton ℝ (rfW i)).contDiff.comp
      ((hc i).1 σ hσ)
  refine ⟨fun σ hσ => ?_, ?_⟩
  · rw [show B.FE σ (G σ) = _ from congrFun e σ]
    exact ContDiff.sum fun i hi => hsm i hi σ hσ
  · rw [e]
    exact RfMaj.sum Finset.univ (fun i _ => (hc i).2.clm (hc i).1 _) hsm

/-- `∂_s F_E(G(s)) = Σᵢ ∂_s cᵢ(s) wᵢ`. -/
theorem rf_dtW_FE_eq (B : Background) {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G)
    (σ : ℝ) (X : Vel 3) :
    dtW (fun s => B.FE s (G s)) σ X =
      ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (rfW i))
        (deriv (fun τ => rfCoef B G i τ X) σ) := by
  have hd : ∀ i, HasDerivAt (fun τ => rfCoef B G i τ X)
      (deriv (fun τ => rfCoef B G i τ X) σ) σ := fun i =>
    (rf_hasDerivAt_coef B hG i σ X).differentiableAt.hasDerivAt
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hd i).smul_const (rfW i)
  have e : (fun τ => B.FE τ (G τ) X) = fun τ => ∑ i, rfCoef B G i τ X • rfW i :=
    funext fun τ => rf_FE_family_eq B hG τ X
  show deriv (fun τ => B.FE τ (G τ) X) σ = _
  rw [e, hsum.deriv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- The time derivative of the `F_E` family: smooth slices and the uniform majorant. -/
theorem rf_dtFE_maj (B : Background) {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G)
    (T : ℝ) : RfMaj η T (dtW fun s => B.FE s (G s)) := by
  have e : dtW (fun s => B.FE s (G s)) = fun σ X =>
      ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (rfW i))
        (deriv (fun τ => rfCoef B G i τ X) σ) :=
    funext fun σ => funext fun X => rf_dtW_FE_eq B hG σ X
  have hc := fun i => rf_dcoef_maj B hG i T
  have hsm : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞
      (fun X => (ContinuousLinearMap.toSpanSingleton ℝ (rfW i))
        (deriv (fun τ => rfCoef B G i τ X) σ)) :=
    fun i _ σ hσ => (ContinuousLinearMap.toSpanSingleton ℝ (rfW i)).contDiff.comp
      ((hc i).1 σ hσ)
  rw [e]
  exact RfMaj.sum Finset.univ (fun i _ => (hc i).2.clm (hc i).1 _) hsm

-- `rf_FE_family_of` moved to `AugmentedDt.lean` (it uses `aug_FE_dt_regular_of`).

end KineticTheory.Landau.Implosion

end
