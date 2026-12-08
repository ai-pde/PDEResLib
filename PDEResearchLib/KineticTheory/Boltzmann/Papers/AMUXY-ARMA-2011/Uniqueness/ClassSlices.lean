import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SliceDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SliceCommutator

/-! # Common almost-everywhere slices for the uniqueness estimates -/

open MeasureTheory Set Filter PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3
local notation "Phase" => PhaseSpace 3 3

/-- The uniform `L²ᵥ` bound and the time-dependent higher bound on one
common full-measure set. For `Ẽ`, the higher majorant may be constant. -/
def HasGaussianVelocitySlices (T a ρ : ℝ) (F : ℝ → Phase → ℝ) : Prop :=
  Measurable (fun y : ℝ × Phase => F y.1 y.2) ∧
    ∃ (M : ℝ) (b : ℝ → ℝ), MemLp b 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        VelocitySobolevBound 0 (gaussianWeightedSlice ρ (F t) x) M ∧
        VelocitySobolevBound a (gaussianWeightedSlice ρ (F t) x) (b t)

theorem Etilde.hasGaussianVelocitySlices {T a : ℝ} {F : ℝ → Phase → ℝ}
    (hF : Etilde T a F) (ha : 0 ≤ a) :
    ∃ ρ > 0, HasGaussianVelocitySlices T a ρ F := by
  obtain ⟨hm, _, ρ, hρ, M, hM⟩ := hF
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  exact ⟨ρ, hρ, hm, M, fun _ => M, memLp_const _, hM.mono fun _ ht =>
    ht.mono fun _ hx => ⟨hx.mono_order ha, hx⟩⟩

theorem Btilde.hasGaussianVelocitySlices {T a : ℝ} {F : ℝ → Phase → ℝ}
    (hF : Btilde T a F) :
    ∃ ρ > 0, HasGaussianVelocitySlices T a ρ F := by
  obtain ⟨hm, _, ρ, hρ, M, b, hb, hS⟩ := hF
  exact ⟨ρ, hρ, hm, M, b, hb, hS⟩

/-- Match the slice witnesses of two solutions while preserving their separate time bounds. -/
theorem HasGaussianVelocitySlices.ae_pair {T a b ρ σ : ℝ} {F G : ℝ → Phase → ℝ}
    (hF : HasGaussianVelocitySlices T a ρ F) (hG : HasGaussianVelocitySlices T b σ G) :
    ∃ (M N : ℝ) (A B : ℝ → ℝ), MemLp A 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp B 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ Icc 0 T ∧ Measurable (F t) ∧ Measurable (G t) ∧
        ∀ᵐ x : V,
          (VelocitySobolevBound 0 (gaussianWeightedSlice ρ (F t) x) M ∧
            VelocitySobolevBound a (gaussianWeightedSlice ρ (F t) x) (A t)) ∧
          (VelocitySobolevBound 0 (gaussianWeightedSlice σ (G t) x) N ∧
            VelocitySobolevBound b (gaussianWeightedSlice σ (G t) x) (B t)) := by
  obtain ⟨hmF, M, A, hA, hSA⟩ := hF
  obtain ⟨hmG, N, B, hB, hSB⟩ := hG
  refine ⟨M, N, A, B, hA, hB, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hSA, hSB] with t ht hAt hBt
  exact ⟨Ioo_subset_Icc_self ht, hmF.comp (measurable_const.prodMk measurable_id),
    hmG.comp (measurable_const.prodMk measurable_id), hAt.and hBt⟩

/-- Almost-everywhere Gaussian diagonal estimate for either weak-solution class. -/
theorem HasGaussianVelocitySlices.ae_diagonal
    {K : CollisionKernel 3} {s γ ρ κ T s' ρ₀ : ℝ} (hK : NonCutoff.IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hr : ρ < ρ₀) (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') {F H : ℝ → Phase → ℝ} {a : ℝ}
    (hF : HasGaussianVelocitySlices T a ρ₀ F) (hH : HasGaussianVelocitySlices T s ρ₀ H)
    (hF₀ : ∀ᵐ z ∂(volume.restrict (Ioo 0 T)).prod (volume : Measure Phase), 0 ≤ F z.1 z.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      SliceDiagonalEstimate K s γ ρ κ t s' C (gaussianWeightedSlice (ρ - κ * t) (F t) x)
        (gaussianWeightedSlice (ρ - κ * t) (H t) x) := by
  obtain ⟨C, hC, hb⟩ := exists_modified_diagonal_le_gaussianSlices_testSobolev
    hK hγ hκ hT₀ hT hr hs' hss' hs'₃ hβ'
  obtain ⟨M, N, A, B, hA, hB, hPair⟩ := hF.ae_pair hH
  refine ⟨C, hC, ?_⟩
  filter_upwards [hPair, Measure.ae_ae_of_ae_prod hF₀] with t ht hPos
  filter_upwards [ht.2.2.2, Measure.ae_ae_of_ae_prod hPos] with x hx hPos'
  apply hb t ht.1 x ht.2.1 ht.2.2.1 hx.1.1 hx.2.2
  filter_upwards [hPos'] with v hv
  exact mul_nonneg (Real.exp_nonneg _) hv

/-- Almost-everywhere evaluation of the weight commutator on compatible class slices. -/
theorem HasGaussianVelocitySlices.ae_commutator
    {K : CollisionKernel 3} {s γ ρ κ T s' ρ₀ : ℝ} (hK : NonCutoff.IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hr : ρ < ρ₀) (hs' : max (2 * s - 1) 0 < s') (hss' : s' < s)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') (α ℓ : ℝ) (hα : 3 / 2 < α) (hℓ : 0 ≤ ℓ)
    {F G H : ℝ → Phase → ℝ} (hF : HasGaussianVelocitySlices T s ρ₀ F)
    (hG : HasGaussianVelocitySlices T s ρ₀ G) (hH : HasGaussianVelocitySlices T s ρ₀ H) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      let f := gaussianWeightedSlice (ρ - κ * t) (F t) x
      let g := gaussianWeightedSlice (ρ - κ * t) (G t) x
      let h := gaussianWeightedSlice (ρ - κ * t) (H t) x
      let W (v : V) := spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))
      SliceCommutatorEstimate K s γ ρ κ t s' C f g h (fun v => W v * g v) (fun v => W v * h v) := by
  obtain ⟨C, hC, hb⟩ := exists_modified_commutator_le_gaussianSlices
    hK hγ hκ hT₀ hT hr hs' hss' hβ' α ℓ hα hℓ
  obtain ⟨_, _, _, _, _, _, hFG⟩ := hF.ae_pair hG
  obtain ⟨_, _, _, _, _, _, hFH⟩ := hF.ae_pair hH
  refine ⟨C, hC, ?_⟩
  filter_upwards [hFG, hFH] with t ht ht'
  filter_upwards [ht.2.2.2, ht'.2.2.2] with x hx hx'
  exact hb t ht.1 x ht.2.1 ht'.2.2.1 hx.1.2 hx.2.2 hx'.2.2

end KineticTheory.Boltzmann.AMUXY.ARMA
