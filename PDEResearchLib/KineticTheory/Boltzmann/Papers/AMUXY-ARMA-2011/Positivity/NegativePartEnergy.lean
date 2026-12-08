import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.SignPartConvergence
import PDEResearchLib.KineticTheory.WeakSolutions.Renormalization.SignParts
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Positivity.Stampacchia
import PDEResearchLib.Toolkit.ODE.GronwallIntegral

/-! # The negative-part inequality for the kinetic weak equation -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
local notation "H" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))

/-- The collision graph realizes the derivative of the squared negative part. -/
def collisionRenormalizedNegativePart {K : CollisionKernel 3} {s γ : ℝ}
    (hK : NonCutoff.IsPowerLawNonCutoff K s γ) :
    (collisionTransportEnergySpace hK).RenormalizedDerivative
      KineticTheory.RenormalizingFunction.negPartSq :=
  TransportEnergySpace.RenormalizedDerivative.ofNegPart
    (E := collisionTransportEnergySpace hK) (plainCollisionNegPart K)

/-- The kinetic weak equation admits the squared pivot negative part as a subgradient test. -/
theorem ae_negativePartEnergy_le (E : TransportEnergySpace d W) (N : NegPart E.toL2)
    {T : ℝ} {u₀ : H} {u : ℝ → W} {F : ℝ → StrongDual ℝ W} (hT : 0 < T)
    (hEq : E.IsWeakSolution T 0 F u₀ u)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖E.toL2 (u t) ⊓ 0‖ ^ 2 ≤ ‖u₀ ⊓ 0‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (N.negPart (u τ)) :=
  hEq.ae_norm_inf_zero_sq_le E (TransportEnergySpace.RenormalizedDerivative.ofNegPart N) hT hu hF

/-- Apply integral Gronwall to the work in the negative-part inequality. -/
theorem ae_nonneg_of_negativePartWork {T : ℝ} {f : ℝ → H} {q k : ℝ → ℝ}
    (hT : 0 < T) (hq : IntegrableOn q (Ioo 0 T)) (hk : IntegrableOn k (Ioo 0 T))
    (hk₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ k t)
    (hb : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t ⊓ 0‖ ^ 2 ≤ 2 * ∫ τ in 0..t, q τ)
    (hWork : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 2 * q t ≤ k t * ‖f t ⊓ 0‖ ^ 2) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ f t := by
  let e (t : ℝ) := 2 * ∫ τ in 0..t, q τ
  have hi (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo 0 T)) : IntervalIntegrable f volume 0 T := by
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioo]
  have hq' := hi q hq
  have hk' := hi k hk
  have hqi : IntegrableOn q (uIcc 0 T) := by
    rwa [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioo]
  have hec : ContinuousOn e (uIcc 0 T) :=
    continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval hqi)
  have hke := hk'.mul_continuousOn hec
  have heq : ∀ t ∈ Icc 0 T, e t ≤ ∫ τ in 0..t, k τ * e τ := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right ht.2
    dsimp only [e]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict ht.1
      ((hq'.mono_set hsub).const_mul 2) (hke.mono_set hsub) ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) ?_
    filter_upwards [hb, hWork, hk₀] with τ hτ hqτ hkτ
    exact hqτ.trans (mul_le_mul_of_nonneg_left hτ hkτ)
  rw [restrict_Ioo_eq_restrict_Icc] at hk₀
  filter_upwards [hb, ae_restrict_mem measurableSet_Ioo] with t ht hti
  apply (L2.norm_inf_zero_eq_zero_iff _).mp
  have hz := nonpos_of_le_integral_mul hk' hk₀ hke heq (Ioo_subset_Icc_self hti)
  change ‖f t ⊓ 0‖ ^ 2 ≤ e t at ht
  exact le_antisymm (by nlinarith only [ht, hz, sq_nonneg ‖f t ⊓ 0‖]) (norm_nonneg _)

/-- A nonnegative initial value and a bound on the negative-part source preserve sign. -/
theorem ae_nonneg_of_negativePartSource (E : TransportEnergySpace d W) (N : NegPart E.toL2)
    {T : ℝ} {u₀ : H} {u : ℝ → W} {F : ℝ → StrongDual ℝ W} (hT : 0 < T)
    (hEq : E.IsWeakSolution T 0 F u₀ u) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) (h₀ : 0 ≤ u₀) {k : ℝ → ℝ}
    (hk : IntegrableOn k (Ioo 0 T)) (hk₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ k t)
    (hWork : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      2 * F t (N.negPart (u t)) ≤ k t * ‖E.toL2 (u t) ⊓ 0‖ ^ 2) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ E.toL2 (u t) := by
  have hNeg := hu.of_le_mul (N.continuous_negPart.comp_aestronglyMeasurable hu.1)
    (Eventually.of_forall fun t => N.norm_negPart_le (u t))
  have hq := GelfandTriple.integrable_dual_apply hNeg hF
  have hb := ae_negativePartEnergy_le E N hT hEq hu hF
  simp only [inf_eq_right.mpr h₀, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hb
  exact ae_nonneg_of_negativePartWork hT hq hk hk₀ hb hWork

end KineticTheory.Boltzmann.AMUXY.ARMA
