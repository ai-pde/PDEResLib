import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CrossEstimate
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianSliceUniform
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.UniquenessWeights

/-! # The cross term in the nonnegative Gaussian energy estimate -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

private theorem norm_eq_sqrt_velocityEnergy {p : ℝ} {z : L²} {f : V → ℝ}
    (hz : (z : V → ℝ) =ᵐ[volume] (fun v => bracket v ^ p * f v)) :
    ‖z‖ = √(weightedVelocityEnergy (2 * p) f).toReal := by
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, show 2 * p / 2 = p by ring,
    ← eLpNorm_congr_ae hz, ← Lp.enorm_def, ENNReal.toReal_pow, toReal_enorm,
    Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 800000 in
/-- The B3 term with order 2s on the second input is absorbed by an arbitrarily
small share of the quadratic damping, with an L² remainder. -/
theorem exists_crossCollision_le_gaussianSlices_of_order_two
    {K : CollisionKernel 3} {s γ ρ κ T ρ₀ α ℓ w z M ε : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) (hρ : ρ < ρ₀)
    (hα : 0 ≤ α) (hθ : α - ℓ < 1) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 T, ∀ (x : V) (d : VelocityDissipationSpace K)
      {f g i : Phase → ℝ} {N P : ℝ},
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ f x) N →
      VelocitySobolevBound (2 * s) (gaussianWeightedSlice ρ₀ g x) M →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ i x) P →
      let f₀ := gaussianWeightedSlice (ρ - κ * t) f x
      let g₀ := gaussianWeightedSlice (ρ - κ * t) g x
      let i₀ := gaussianWeightedSlice (ρ - κ * t) i x
      (d.toL2 : V → ℝ) =ᵐ[volume] (fun v => phaseVelocityWeight α ℓ (x, v) * f₀ v) →
      (∀ v, i₀ v = phaseVelocityWeight α ℓ (x, v) ^ 2 * f₀ v) →
      weightedVelocityEnergy 2 d.toL2 ≠ ⊤ →
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ),
        (∀ a b k : S, Γ (a.toLp 2) (jH s w b) (jH s z k) = modifiedWeakCollision K ρ κ t a b k) →
        ∀ {u : L²} {X : Hᵣ s w} {Y : Hᵣ s z},
          (u : V → ℝ) =ᵐ[volume] f₀ →
          (weightedSobolevToL2 hK.s_pos.le X.1 : V → ℂ) =ᵐ[volume]
            (fun v => ((bracket v ^ w * g₀ v : ℝ) : ℂ)) →
          (weightedSobolevToL2 hK.s_pos.le Y.1 : V → ℂ) =ᵐ[volume]
            (fun v => ((bracket v ^ z * i₀ v : ℝ) : ℂ)) →
          Γ u X Y ≤ A * (weightedVelocityEnergy 0 d.toL2).toReal +
            ε * (weightedVelocityEnergy 2 d.toL2).toReal := by
  let w' := ℓ + max (γ + 2 * s) 0
  have hs := hK.s_pos.le
  obtain ⟨B, hB, hΛ⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T,
      ∃ Λ : L² →L[ℝ] Hᵣ (2 * s) w' →L[ℝ] Hᵣ 0 (-ℓ) →L[ℝ] ℝ,
        (∀ f g h, ‖Λ f g h‖ ≤ B * ‖f‖ * ‖g‖ * ‖h‖) ∧
        ∀ f g h : S, Λ (f.toLp 2) (jH (2 * s) w' g) (jH 0 (-ℓ) h) =
          modifiedWeakCollision K ρ κ t f g h := by
    have h := exists_uniform_modifiedWeakCollision_extension (ℓ := ℓ) hK hγ hκ hT₀ hT hs le_rfl
    dsimp only at h
    rwa [← two_mul s, sub_self s] at h
  obtain ⟨C, hC, hlift⟩ := @exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (2 * s) (2 * s) ρ₀ (ρ - κ * T) ρ le_rfl hρ w'
  obtain ⟨A, hA, habs⟩ := exists_crossMoment_le_damping hθ hε one_pos (B * (C * max M 0))
  refine ⟨A + 1, by positivity, ?_⟩
  intro t ht x d f g i N P hf hg hi f₀ g₀ i₀ hd hi₀ hE₂ Γ hΓ u X Y hu hX hY
  obtain ⟨Λ, hΛn, hΛS⟩ := hΛ t ht
  have ht' : ρ - κ * t ∈ Icc (ρ - κ * T) ρ :=
    ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) _, sub_le_self _ (mul_nonneg hκ ht.1)⟩
  obtain ⟨v, U, hv, hU, hUN⟩ := hlift _ ht' hg
  obtain ⟨_, _, hiLift⟩ := exists_weightedVelocitySobolev_of_gaussianSlice
    (ρ := ρ - κ * t) (b := s) hs (ht'.2.trans_lt hρ) (-ℓ)
  obtain ⟨y, Z, hy, hZ, _⟩ := hiLift hi
  have hZv := weightedRepresentation_of_distribution le_rfl hy hZ
  have hW : (d.toL2 : V → ℝ) =ᵐ[volume] (fun v => phaseVelocityWeight α ℓ (x, v) * u v) :=
    hd.trans (hu.symm.mono fun v hv' => by simp [hv'])
  have hZZ : (weightedSobolevToL2 le_rfl Z.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (-ℓ) * (phaseVelocityWeight α ℓ (x, v) * d.toL2 v) : ℝ) : ℂ)) := by
    filter_upwards [hZv, hd] with v hv hd'
    rw [hv]
    change ((bracket v ^ (-ℓ) * i₀ v : ℝ) : ℂ) = _
    rw [hi₀, hd', pow_two, mul_assoc]
  let p := α - ℓ
  have hshift : MemLp (fun v => bracket v ^ p * d.toL2 v) 2 volume := by
    refine ⟨((continuous_bracket_rpow p).measurable.mul d.measurable_toL2).aestronglyMeasurable, ?_⟩
    have he : weightedVelocityEnergy (2 * p) d.toL2 ≠ ⊤ :=
      ne_top_of_le_ne_top hE₂ (velocityEnergy_mono (by dsimp [p]; linarith) _)
    rw [weightedVelocityEnergy_eq_eLpNorm_sq, show 2 * p / 2 = p by ring] at he
    exact lt_top_iff_ne_top.mpr (fun he' => he (by rw [he']; simp))
  let r := hshift.toLp _
  have hr := hshift.coeFn_toLp
  have heq := eq_modifiedCollision_of_compatible_gaussianSlices (ht'.2.trans_lt hρ) hs
    (by positivity : 0 ≤ 2 * s) hs le_rfl (by linarith : s ≤ 2 * s) le_rfl le_rfl hs
    (hf.mono_order hs) hg hi Γ Λ hΓ hΛS hu hX
    (weightedRepresentation_of_distribution (by positivity) hv hU) hY hZv
  have hE₀ : weightedVelocityEnergy 0 d.toL2 ≠ ⊤ := by
    rw [weightedVelocityEnergy_eq_eLpNorm_sq]
    simpa only [zero_div, Real.rpow_zero, one_mul] using
      (ENNReal.pow_ne_top (n := 2) (Lp.memLp d.toL2).eLpNorm_ne_top)
  have hNorm : ‖d.toL2‖ ^ 2 = (weightedVelocityEnergy 0 d.toL2).toReal := by
    rw [weightedVelocityEnergy_eq_eLpNorm_sq]
    simp only [zero_div, Real.rpow_zero, one_mul, ENNReal.toReal_pow, ← Lp.enorm_def, toReal_enorm]
  have h := habs d.measurable_toL2 hE₂ hE₀ ‖d.toL2‖
  rw [heq]
  refine (le_abs_self _).trans ((norm_crossCollision_le_of_order_zero_test
    hα x d u U Z hW hZZ (z := r) hr Λ hB hΛn).trans ?_)
  have hM : ‖U‖ ≤ C * max M 0 := hUN.trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hC)
  calc
    _ ≤ B * (C * max M 0) * √(weightedVelocityEnergy (2 * p) d.toL2).toReal * ‖d.toL2‖ := by
      rw [norm_eq_sqrt_velocityEnergy hr, mul_right_comm B (C * max M 0)]
      gcongr
    _ ≤ _ := by rw [hNorm, one_mul] at h; linarith

end KineticTheory.Boltzmann.AMUXY.ARMA
