import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.CollisionSign
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.EnergySpace
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Positivity.Stampacchia

/-! # Negative parts in the plain collision graph -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

theorem sliceDissipation_negativePart_le (K : CollisionKernel 3)
    {f : Phase → ℝ} (hf : Measurable f) :
    sliceDissipation K (fun z => min (f z) 0) ≤ sliceDissipation K f := by
  apply lintegral_mono
  intro x
  have h : Measurable (fun v : Vel 3 => f (x, v)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  exact (le_add_of_nonneg_left bot_le).trans (nonIsotropicEnergy_signParts_add_le K h)

private theorem exists_plainNegativePart {K : CollisionKernel 3} (u : PlainCollisionGraph K) :
    ∃ v : PlainCollisionGraph K,
      v.toEnergy.representative =ᵐ[volume] fun z => min (u.toEnergy.representative z) 0 := by
  have hm := measurable_plainRepresentative u
  have h₂ : MemLp u.toEnergy.representative 2 volume := by
    rw [← plainFieldL2_representative u]
    exact Lp.memLp _
  have hD : sliceDissipation K u.toEnergy.representative ≠ ⊤ := by
    rw [sliceDissipation_plainRepresentative]
    finiteness
  obtain ⟨v, hv, _⟩ := exists_plainCollisionGraph (K := K) (hm.min measurable_const)
    (h₂.inf MemLp.zero) (ne_top_of_le_ne_top hD (sliceDissipation_negativePart_le K hm))
  exact ⟨v, hv⟩

/-- The collision graph representative of the pointwise negative part. -/
def plainNegativePart {K : CollisionKernel 3} (u : PlainCollisionGraph K) : PlainCollisionGraph K :=
  (exists_plainNegativePart u).choose

theorem plainNegativePart_representative {K : CollisionKernel 3} (u : PlainCollisionGraph K) :
    (plainNegativePart u).toEnergy.representative =ᵐ[volume] fun z =>
      min (u.toEnergy.representative z) 0 :=
  (exists_plainNegativePart u).choose_spec

theorem plainFieldL2_plainNegativePart {K : CollisionKernel 3} (u : PlainCollisionGraph K) :
    plainFieldL2 K (plainNegativePart u) = plainFieldL2 K u ⊓ 0 := by
  apply Lp.ext
  rw [plainFieldL2_representative]
  refine (plainNegativePart_representative u).trans ?_
  filter_upwards [Lp.coeFn_inf (plainFieldL2 K u) 0, Lp.coeFn_zero ℝ 2 (volume : Measure Phase)]
    with z hz h₀
  rw [hz, Pi.inf_apply, h₀, plainFieldL2_representative, Pi.zero_apply]

theorem norm_plainNegativePart_le {K : CollisionKernel 3} (u : PlainCollisionGraph K) :
    ‖plainNegativePart u‖ ≤ ‖u‖ := by
  have hPivot : ‖plainFieldL2 K (plainNegativePart u)‖ ≤ ‖plainFieldL2 K u‖ := by
    rw [plainFieldL2_plainNegativePart]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_inf (plainFieldL2 K u) 0, Lp.coeFn_zero ℝ 2 (volume : Measure Phase)]
      with z hz h₀
    rw [hz, Pi.inf_apply, h₀]
    change ‖min (plainFieldL2 K u z) 0‖ ≤ _
    rcases le_total (plainFieldL2 K u z) 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, norm_zero]
      exact norm_nonneg _
  have hm := measurable_plainRepresentative u
  have hD := ENNReal.rpow_le_rpow (sliceDissipation_negativePart_le K hm)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← plainCollisionGraph_norm_eq _ (hm.min measurable_const)
      (plainNegativePart_representative u),
    ← plainCollisionGraph_norm_eq u hm EventuallyEq.rfl] at hD
  have hC := ENNReal.toReal_mono (by finiteness) hD
  simp only [toReal_enorm] at hC
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [plainGraph_norm_sq, plainGraph_norm_sq]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hPivot 2)
    (pow_le_pow_left₀ (norm_nonneg _) hC 2)

end KineticTheory.Boltzmann.AMUXY.ARMA
