import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.PolynomialSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianSliceUniform
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.ClassOperations

/-! # Physical Gaussian bounds from the polynomial bounds in (4.3) -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3

/-- A Gaussian with a positive margin supplies the fixed exponential weight
used in the physical solution classes. -/
theorem exists_gaussianBound_of_polynomialSlice {a w σ ρ κ T : ℝ}
    (_ha : 0 ≤ a) (hw : 0 ≤ w) (hκ : 0 ≤ κ) (hσ : σ < ρ - κ * T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ {f : Phase → ℝ} {x : V} {M : ℝ},
      WeightedVelocitySobolevBound a w (fun v => f (x, v)) M →
      VelocitySobolevBound a (gaussianWeightedSlice σ
        (fun z => muKappa ρ κ t z.2 * f z) x) (C * M) := by
  let L := velocitySobolevInclusion (a := a) le_rfl hw
  obtain ⟨C, hC, hLift⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (ρ₀ := 0) (ρ₁ := σ - ρ) (ρ₂ := σ - (ρ - κ * T))
    (a := a) le_rfl (sub_neg.mpr hσ) 0
  refine ⟨C * ‖L‖, mul_nonneg hC (norm_nonneg L), ?_⟩
  intro t ht f x M hf
  have ht' : σ - (ρ - κ * t) ∈ Icc (σ - ρ) (σ - (ρ - κ * T)) :=
    ⟨sub_le_sub_left (sub_le_self _ (mul_nonneg hκ ht.1)) _,
      sub_le_sub_left (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) ρ) _⟩
  obtain ⟨u, U, hu, hU, hN⟩ := hf.mono (a := a) le_rfl hw
  have hu' : (u : V → ℝ) =ᵐ[volume] gaussianWeightedSlice 0 f x := by
    exact hu.trans (ae_of_all _ fun v => by simp [gaussianWeightedSlice])
  have hf' := velocitySobolevBound_of_repr_zero hu' U hU hN
  obtain ⟨v, V₀, hv, hV, hV₀⟩ := hLift _ ht' hf'
  have he (v : V) : gaussianWeightedSlice (σ - (ρ - κ * t)) f x v =
      gaussianWeightedSlice σ (fun z => muKappa ρ κ t z.2 * f z) x v := by
    simp only [gaussianWeightedSlice, muKappa, bracket_sq, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  exact velocitySobolevBound_of_repr_zero (hv.trans (ae_of_all _ he)) V₀ hV
    (hV₀.trans_eq (mul_assoc _ _ _).symm)

theorem HasPolynomialVelocitySlices.hasGaussianVelocitySlices_physical
    {T a w σ ρ κ : ℝ} {F : ℝ → Phase → ℝ} (hF : HasPolynomialVelocitySlices T a w F)
    (ha : 0 ≤ a) (hw : 0 ≤ w) (hκ : 0 ≤ κ) (hσ : σ < ρ - κ * T) :
    HasGaussianVelocitySlices T a σ (fun t z => muKappa ρ κ t z.2 * F t z) := by
  obtain ⟨hm, M, B, hB, hS⟩ := hF
  have hμ (t : ℝ) (z : Phase) : gaussianGauge (-ρ) (-κ) (t, z) = muKappa ρ κ t z.2 := by
    unfold gaussianGauge muKappa
    congr 1
    ring
  have hμm : Measurable (fun y : ℝ × Phase => muKappa ρ κ y.1 y.2.2) := by
    rw [← show gaussianGauge (-ρ) (-κ) = _ from funext fun y => hμ y.1 y.2]
    exact (contDiff_gaussianGauge (-ρ) (-κ)).continuous.measurable
  obtain ⟨C, _, hC⟩ := exists_gaussianBound_of_polynomialSlice ha hw hκ hσ
  obtain ⟨C₀, _, hC₀⟩ := exists_gaussianBound_of_polynomialSlice (a := 0) le_rfl hw hκ hσ
  refine ⟨hμm.mul hm, C₀ * M, C • B, hB.const_smul C, ?_⟩
  filter_upwards [hS, ae_restrict_mem measurableSet_Ioo] with t ht ht'
  have htI := Ioo_subset_Icc_self ht'
  exact ht.mono fun x hx => ⟨hC₀ t htI hx.1, hC t htI hx.2⟩

end KineticTheory.Boltzmann.AMUXY.ARMA
