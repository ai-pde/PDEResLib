import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.NegativePartEnergy

/-! # The sign consequence of shared renormalization with a phase potential -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "W" => PlainCollisionGraph
local notation "H" => PhaseL2 3 3
local notation "V" => Vel 3

/-- A bound on the sum of collision and potential work propagates the
nonnegative sign in the weighted pivot. -/
theorem ae_nonneg_of_renormalized_collision_work
    {K : CollisionKernel 3} {s γ T C : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hT : 0 < T) (hC : 0 ≤ C) {u₀ : H} (h₀ : 0 ≤ u₀)
    {u : ℝ → W K} {Q : ℝ → StrongDual ℝ (W K)} {f : ℝ → Phase → ℝ}
    {c : Phase → ℝ} (hc : Continuous c) {m : V → ℝ} (hm : Continuous m)
    (hcm : ∀ z, |c z| ≤ m z.2)
    (h : (collisionTransportEnergySpace hK).IsWeakSolution T c Q u₀ u)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hQ : MemLp Q 2 (volume.restrict (Ioo 0 T)))
    (hf : Measurable (fun y : ℝ × Phase => f y.1 y.2))
    (hRep : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (plainFieldL2 K (u t) : Phase → ℝ) =ᵐ[volume] f t)
    (hMom : Integrable (fun y : ℝ × Phase => m y.2.2 * f y.1 y.2 ^ 2)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hWork : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Q t (plainNegativePart (u t)) + (∫ z, c z * min (f t z) 0 ^ 2) ≤
        C * ‖plainFieldL2 K (u t) ⊓ 0‖ ^ 2) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ plainFieldL2 K (u t) := by
  let ν := volume.restrict (Ioo 0 T)
  let E := collisionTransportEnergySpace hK
  have hD : ∀ᵐ t ∂ν, Integrable (fun z => m z.2 * E.toL2 (u t) z ^ 2) volume := by
    filter_upwards [hRep, hMom.prod_right_ae] with t hRep ht
    exact ht.congr (hRep.mono fun z hz => by change _ = m z.2 * plainFieldL2 K (u t) z ^ 2; rw [hz])
  have hDi : IntegrableOn (fun t => ∫ z, m z.2 * E.toL2 (u t) z ^ 2) (Ioo 0 T) :=
    hMom.integral_prod_left.congr (hRep.mono fun t ht =>
      integral_congr_ae (ht.mono fun z hz => by
        change m z.2 * f t z ^ 2 = m z.2 * plainFieldL2 K (u t) z ^ 2
        rw [hz]))
  let B (y : ℝ × Phase) := c y.2 * min (f y.1 y.2) 0 ^ 2
  have hBi : Integrable B (ν.prod volume) := by
    refine hMom.mono' ((hc.measurable.comp measurable_snd).mul
      ((hf.min measurable_const).pow_const 2)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    change ‖c y.2 * min (f y.1 y.2) 0 ^ 2‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (c y.2), Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total (f y.1 y.2) 0 with he | he
    · rw [min_eq_left he]
      exact mul_le_mul_of_nonneg_right (hcm _) (sq_nonneg _)
    · rw [min_eq_right he, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact mul_nonneg ((abs_nonneg _).trans (hcm _)) (sq_nonneg _)
  let q (t : ℝ) := Q t (plainNegativePart (u t))
  let d (t : ℝ) := ∫ z, B (t, z)
  have hdi : IntegrableOn d (Ioo 0 T) := hBi.integral_prod_left
  have hNeg : MemLp (fun t => plainNegativePart (u t)) 2 ν := hu.of_le
    (continuous_plainNegativePart.comp_aestronglyMeasurable hu.1)
    (ae_of_all _ fun t => norm_plainNegativePart_le _)
  have hqi : IntegrableOn q (Ioo 0 T) := GelfandTriple.integrable_dual_apply hNeg hQ
  have hRenorm := h.ae_norm_inf_zero_sq_le_of_damping E hc.aestronglyMeasurable hm hcm
    (collisionRenormalizedNegativePart hK) hT hu hQ hD hDi
  have hdi' : ∀ᵐ t ∂ν, (∫ z, c z * min (E.toL2 (u t) z) 0 ^ 2) = d t :=
    hRep.mono fun t ht => integral_congr_ae (ht.mono fun z hz => by
      change c z * min (plainFieldL2 K (u t) z) 0 ^ 2 = c z * min (f t z) 0 ^ 2
      rw [hz])
  have hBound : ∀ᵐ t ∂ν, ‖E.toL2 (u t) ⊓ 0‖ ^ 2 ≤ 2 * ∫ τ in 0..t, q τ + d τ := by
    filter_upwards [hRenorm, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hsub : Ioc (0 : ℝ) t ⊆ Ioo 0 T := Ioc_subset_Ioo_right htI.2
    have hq' := (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2 (hqi.mono_set hsub)
    have hd' := (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2 (hdi.mono_set hsub)
    have he : (∫ τ in 0..t, ∫ z, c z * min (E.toL2 (u τ) z) 0 ^ 2) = ∫ τ in 0..t, d τ := by
      rw [intervalIntegral.integral_of_le htI.1.le, intervalIntegral.integral_of_le htI.1.le]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hdi')
    change ‖E.toL2 (u t) ⊓ 0‖ ^ 2 ≤ ‖u₀ ⊓ 0‖ ^ 2 +
      2 * (∫ τ in 0..t, q τ) + 2 * ∫ τ in 0..t, ∫ z, c z * min (E.toL2 (u τ) z) 0 ^ 2 at ht
    rw [he, inf_eq_right.mpr h₀, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, ← mul_add,
      ← intervalIntegral.integral_add hq' hd'] at ht
    exact ht
  apply ae_nonneg_of_negativePartWork (k := fun _ => 2 * C) hT (hqi.add hdi)
    (integrableOn_const (by simp [Real.volume_Ioo])) (ae_of_all _ fun _ => by positivity) hBound
  filter_upwards [hWork] with t ht
  change 2 * (q t + d t) ≤ 2 * C * ‖E.toL2 (u t) ⊓ 0‖ ^ 2
  change q t + d t ≤ C * ‖E.toL2 (u t) ⊓ 0‖ ^ 2 at ht
  linarith only [ht]

end KineticTheory.Boltzmann.AMUXY.ARMA
