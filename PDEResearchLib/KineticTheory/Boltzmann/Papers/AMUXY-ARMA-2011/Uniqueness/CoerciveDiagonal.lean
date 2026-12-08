import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.RawCompactDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.UniquenessWeights
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.VelocitySpace

/-! # Transfer of raw coercivity to the modified compact diagonal -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- Young's inequality with a prescribed coefficient of the first quadratic term. -/
theorem mul_sqrt_sqrt_le {D E ε : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hε : 0 < ε) (M : ℝ) :
    M * √D * √E ≤ ε * D + M ^ 2 / (4 * ε) * E := by
  have hP : 0 < 4 * ε := by positivity
  apply le_of_mul_le_mul_left _ hP
  rw [mul_add, show (4 * ε) * (M ^ 2 / (4 * ε) * E) = M ^ 2 * E by
    field_simp]
  have hh := sq_nonneg (2 * ε * √D - M * √E)
  simp only [sub_sq, mul_pow, Real.sq_sqrt hD, Real.sq_sqrt hE] at hh
  nlinarith only [hh]

/-- A product of the velocity pivot norm and graph norm spends an arbitrary share of dissipation. -/
theorem phaseCross_le_graphEnergy {K : CollisionKernel 3} {ε A q : ℝ} (hε : 0 < ε)
    (d : VelocityDissipationSpace K) (hq : q ≤ A * ‖d.toL2‖ * ‖d‖) :
    q ≤ ε * (nonIsotropicEnergy K d.toL2).toReal +
      (ε + A ^ 2 / (4 * ε)) * (weightedVelocityEnergy 0 d.toL2).toReal := by
  have hD : (nonIsotropicEnergy K d.toL2).toReal = ‖d.1.snd‖ ^ 2 := by
    have he := congrArg ENNReal.toReal d.collisionRoot_eq
    rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, toReal_enorm] at he
    rw [← he, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hE : (weightedVelocityEnergy 0 d.toL2).toReal = ‖d.toL2‖ ^ 2 := by
    rw [weightedVelocityEnergy_eq_eLpNorm_sq]
    simp only [zero_div, Real.rpow_zero, one_mul, ← Lp.enorm_def, ENNReal.toReal_pow, toReal_enorm]
  have hN : ‖d‖ ^ 2 = ‖d.toL2‖ ^ 2 + ‖d.1.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 d.1
  have h := mul_sqrt_sqrt_le (D := ‖d‖ ^ 2) (E := ‖d.toL2‖ ^ 2)
    (sq_nonneg _) (sq_nonneg _) hε A
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), hN] at h
  rw [hD, hE]
  nlinarith only [hq, h]

/-- With ℓ at least α, the weighted difference controls its spatially decaying pivot norm. -/
theorem spatialDecay_mul_pivotNorm_le {K : CollisionKernel 3} {α ℓ : ℝ}
    (hα : 0 ≤ α) (hℓ : α ≤ ℓ) (x : V) (u : L²) (d : VelocityDissipationSpace K)
    (hd : (d.toL2 : V → ℝ) =ᵐ[volume] (fun v => phaseVelocityWeight α ℓ (x, v) * u v)) :
    bracket x ^ (-α) * ‖u‖ ≤ ‖d.toL2‖ := by
  have h := spatialDecay_mul_eLpNorm_le_weightedDifference α ℓ hα x (u : V → ℝ)
  have he : (fun v => bracket v ^ (α - ℓ) * d.toL2 v) =ᵐ[volume]
      (fun v => bracket v ^ (α - ℓ) * (phaseVelocityWeight α ℓ (x, v) * u v)) :=
    hd.mono fun v hv => congrArg (bracket v ^ (α - ℓ) * ·) hv
  have he' := eLpNorm_congr_ae (p := 2) he
  rw [← Lp.enorm_def, ← he'] at h
  have hle : eLpNorm (fun v => bracket v ^ (α - ℓ) * d.toL2 v) 2 volume ≤ ‖d.toL2‖ₑ := by
    rw [Lp.enorm_def]
    apply eLpNorm_mono
    intro v
    rw [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := v) (sub_nonpos.mpr hℓ))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (bracket_rpow_nonneg _ _),
    toReal_enorm] using ENNReal.toReal_mono (by finiteness : ‖d.toL2‖ₑ ≠ ⊤) (h.trans hle)

/-- The cross collision term with order s on the second input is absorbed by
the dissipation. Its remainder is quadratic in that input's Sobolev bound. -/
theorem crossCollision_le_graphEnergy {K : CollisionKernel 3} {α ℓ ε A q : ℝ}
    (hα : 0 ≤ α) (hℓ : α ≤ ℓ) (hε : 0 < ε) (hA : 0 ≤ A)
    (x : V) (u : L²) (d : VelocityDissipationSpace K)
    (hd : (d.toL2 : V → ℝ) =ᵐ[volume] (fun v => phaseVelocityWeight α ℓ (x, v) * u v))
    (hq : q ≤ A * bracket x ^ (-α) * ‖u‖ * ‖d‖) :
    q ≤ ε * (nonIsotropicEnergy K d.toL2).toReal +
      (ε + A ^ 2 / (4 * ε)) * (weightedVelocityEnergy 0 d.toL2).toReal := by
  have hwt := spatialDecay_mul_pivotNorm_le hα hℓ x u d hd
  have hq' : q ≤ A * ‖d.toL2‖ * ‖d‖ :=
    hq.trans (by rw [mul_assoc A]; gcongr)
  exact phaseCross_le_graphEnergy hε d hq'

/-- Convert the leading term of the weight commutator to a prescribed share of
the non-isotropic energy and a velocity-moment remainder. -/
theorem commutator_le_graphEnergy {ε : ℝ} {C L N : ℝ≥0∞}
    (hε : 0 < ε) (hC : C ≠ ⊤) (hL : L ≠ ⊤) (hN : N ≠ ⊤) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {q q₀ : ℝ} {D F U J E E₁ E₂ : ℝ≥0∞},
      U ≠ ⊤ → J ≠ ⊤ → E ≠ ⊤ → E₁ ≤ E → E₂ ≤ E →
      F ≤ N → D ≤ L * J →
      ‖q - q₀‖ₑ ≤
        C * D ^ (1 / 2 : ℝ) * F ^ (1 / 2 : ℝ) * E₁ ^ (1 / 2 : ℝ) +
        C * U * E₂ ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) →
      q - q₀ ≤ ε * J.toReal + (A + C.toReal * U.toReal) * E.toReal := by
  let τ := ε / (L.toReal + 1)
  have hτ : 0 < τ := div_pos hε (by positivity)
  refine ⟨C.toReal ^ 2 * N.toReal / (4 * τ), by positivity, ?_⟩
  intro q q₀ D F U J E E₁ E₂ hU hS hE h₁ h₂ hF hD hq
  have hFfin := ne_top_of_le_ne_top hN hF
  have hDfin := ne_top_of_le_ne_top (by finiteness) hD
  have hR := sub_le_sqrt_of_commutator_moments hC hDfin hFfin hU hE h₁ h₂ hq
  have hYoung := mul_sqrt_sqrt_le (D := D.toReal) (E := E.toReal)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hτ (C.toReal * √F.toReal)
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg] at hYoung
  have hD' : D.toReal ≤ L.toReal * J.toReal := by
    simpa only [ENNReal.toReal_mul] using ENNReal.toReal_mono (by finiteness : L * J ≠ ⊤) hD
  have hτ' : τ * L.toReal ≤ ε := by
    dsimp only [τ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hDS : τ * D.toReal ≤ ε * J.toReal := calc
    _ ≤ τ * (L.toReal * J.toReal) := mul_le_mul_of_nonneg_left hD' hτ.le
    _ = (τ * L.toReal) * J.toReal := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hτ' ENNReal.toReal_nonneg
  have hEF : C.toReal ^ 2 * F.toReal / (4 * τ) * E.toReal ≤
      C.toReal ^ 2 * N.toReal / (4 * τ) * E.toReal := by
    gcongr
  nlinarith only [hR, hYoung, hDS, hEF]

set_option maxHeartbeats 400000 in
/-- Strong raw coercivity on a compact velocity test supplies the corresponding
modified diagonal upper bound. The comparison spends a prescribed part of the
non-isotropic energy. -/
theorem exists_modifiedDiagonal_le_of_rawCompactCoercivity
    {K : CollisionKernel 3} {s γ ρ κ T w z M ε : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 T, ∀ (ψ : S), HasCompactSupport (ψ : V → ℝ) →
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ),
        (∀ f g h : S, Γ (f.toLp 2) (jH s w g) (jH s z h) =
          modifiedWeakCollision K ρ κ t f g h) →
        ∀ {f : V → ℝ}, Measurable f → ∀ (u : L²), (u : V → ℝ) =ᵐ[volume] f →
        ‖u‖ ≤ M → ∀ {c C q : ℝ},
        Tendsto (fun η => Cutoff.weakCollision (K.angularTruncation η)
          (fun v => muKappa ρ κ t v * f v) ψ ψ) (𝓝[>] 0) (𝓝 q) →
        let D := (nonIsotropicEnergy K ψ).toReal
        let E := (weightedVelocityEnergy (max (γ + 2 * s) 0) ψ).toReal
        c * D - C * E ≤ -q →
        Γ u (jH s w ψ) (jH s z ψ) ≤ -(c - ε) * D + (C + A) * E := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  obtain ⟨B, C₀, hB, hC₀, h⟩ := exists_modifiedDiagonal_sub_rawCompact_le
    (w := w) (z := z) hK hβ hκ hT₀ hT
  let N := max M 0
  refine ⟨(B * N) ^ 2 / (4 * ε) + C₀ * N, by dsimp [N]; positivity, ?_⟩
  intro t ht ψ hψ Γ hΓ f hf u hu hN c C q hq D E hcoer
  obtain ⟨L, hL⟩ := exists_rawCompactDiagonal hK hγ hκ hT₀ hT ht ψ hψ
  have he : L u = q := tendsto_nhds_unique (hL hf hu) hq
  have hE : (weightedVelocityEnergy (γ + 2 * s) ψ).toReal ≤ E :=
    ENNReal.toReal_mono (weightedVelocityEnergy_ne_top_ofSchwartz _ _)
      (velocityEnergy_mono (le_max_left _ _) ψ)
  have hN' : ‖u‖ ≤ N := hN.trans (le_max_left _ _)
  have hr := h t ht ψ Γ hΓ L hL u
  rw [he] at hr
  have hBN := mul_le_mul_of_nonneg_left hN' hB
  have hCN := mul_le_mul_of_nonneg_left hN' hC₀
  have hBE := Real.sqrt_le_sqrt hE
  have hcomp : Γ u (jH s w ψ) (jH s z ψ) - q ≤
      B * N * √D * √E + C₀ * N * E := by
    refine (le_abs_self _).trans (hr.trans (add_le_add ?_ ?_))
    · exact mul_le_mul (mul_le_mul_of_nonneg_right hBN (Real.sqrt_nonneg _)) hBE
        (Real.sqrt_nonneg _) (by dsimp [N]; positivity)
    · exact mul_le_mul hCN hE ENNReal.toReal_nonneg (by dsimp [N]; positivity)
  have hy := mul_sqrt_sqrt_le (D := D) (E := E)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hε (B * N)
  nlinarith only [hcoer, hcomp, hy]

/-- Compact velocity tests converge in the weighted spaces, collision form, and moment. -/
theorem exists_approximation_of_compact_family
    {K : CollisionKernel 3} {s γ r p : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hD : s + γ / 2 ≤ r) (hE : p / 2 ≤ r)
    {ι : Type*} (F : ι → S) (hF : DenseRange (fun i => jH s r (F i)))
    {g : V → ℝ} (hg : Measurable g) {u : L²} (hu : (u : V → ℝ) =ᵐ[volume] g)
    (U : Hᵣ s r)
    (hU : U.1.toDistribution =
      ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : TemperedDistribution V ℂ)) :
    ∃ j : ℕ → ι,
      (∀ {b : ℝ} (hb : b ≤ r) {Y : Hᵣ s b}, Y.1.toDistribution = U.1.toDistribution →
        Tendsto (fun n => jH s b (F (j n))) atTop (𝓝 Y)) ∧
      nonIsotropicEnergy K g ≠ ⊤ ∧
      Tendsto (fun n => nonIsotropicEnergy K ((F (j n) : V → ℝ) - g)) atTop (𝓝 0) ∧
      Tendsto (fun n => (weightedVelocityEnergy p (F (j n))).toReal) atTop
        (𝓝 (weightedVelocityEnergy p g).toReal) := by
  obtain ⟨f, hf, hl⟩ := mem_closure_iff_seq_limit.mp (hF U)
  choose j hj using hf
  have hl' := hl.congr fun n => (hj n).symm
  have lower {b : ℝ} (hb : b ≤ r) {Y : Hᵣ s b}
      (hY : Y.1.toDistribution = U.1.toDistribution) :
      Tendsto (fun n => jH s b (F (j n))) atTop (𝓝 Y) := by
    let L := velocitySobolevInclusion (a := s) le_rfl hb
    have he : L U = Y := Subtype.ext (WeightedBesselPotentialSpace.toDistribution_injective
      ((toDistribution_velocitySobolevInclusion le_rfl hb U).trans hY.symm))
    have h := (L.continuous.tendsto U).comp hl'
    rw [he] at h
    exact h.congr fun n => velocitySobolevInclusion_ofRealSchwartz le_rfl hb (F (j n))
  let Y := velocitySobolevInclusion (a := s) le_rfl hD U
  let E := velocitySobolevInclusion (a := s) le_rfl hE U
  have hY := toDistribution_velocitySobolevInclusion le_rfl hD U
  have hE' := toDistribution_velocitySobolevInclusion le_rfl hE U
  obtain ⟨B, hB, hbound⟩ := hK.exists_nonIsotropicEnergy_le_weightedSobolev
  have hRep : (weightedSobolevToL2 hK.s_pos.le Y.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (s + γ / 2) * g v : ℝ) : ℂ)) :=
    (weightedSobolevToL2_ae_of_real_repr hK.s_pos.le (hY.trans hU)).trans
      (hu.mono fun v hv => by simp only [hv])
  have hFin : nonIsotropicEnergy K g ≠ ⊤ := ne_top_of_le_ne_top (by finiteness)
    (hbound hg Y hRep)
  have hStrong := tendsto_nonIsotropicEnergy_schwartz_sub hK hg hu (hY.trans hU) (lower hD hY)
  have hM := tendsto_weightedVelocityEnergy_schwartz_toReal hK.s_pos.le
    hu (hE'.trans hU) (lower hE hE')
  exact ⟨j, lower, hFin, hStrong, hM⟩

/-- A modified diagonal bound on a dense family of compact velocity tests
extends to a real weighted Sobolev representative. -/
theorem modifiedDiagonal_le_of_compact_family
    {K : CollisionKernel 3} {s γ w z r c C p : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hw : w ≤ r) (hz : z ≤ r) (hD : s + γ / 2 ≤ r) (hE : p / 2 ≤ r)
    {ι : Type*} (F : ι → S) (hF : DenseRange (fun i => jH s r (F i)))
    (A : Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ)
    (hA : ∀ i, A (jH s w (F i)) (jH s z (F i)) ≤
      -c * (nonIsotropicEnergy K (F i)).toReal +
        C * (weightedVelocityEnergy p (F i)).toReal)
    {g : V → ℝ} (hg : Measurable g) {u : L²} (hu : (u : V → ℝ) =ᵐ[volume] g)
    (U : Hᵣ s r) (W : Hᵣ s w) (Z : Hᵣ s z)
    (hU : U.1.toDistribution =
      ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : TemperedDistribution V ℂ))
    (hW : W.1.toDistribution = U.1.toDistribution)
    (hZ : Z.1.toDistribution = U.1.toDistribution) :
    A W Z ≤ -c * (nonIsotropicEnergy K g).toReal +
      C * (weightedVelocityEnergy p g).toReal := by
  obtain ⟨j, lower, hFin, hStrong, hM⟩ :=
    exists_approximation_of_compact_family hK hD hE F hF hg hu U hU
  obtain ⟨B', hB', hbound'⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hFin' (n : ℕ) : nonIsotropicEnergy K (F (j n)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (hbound' _)
  have hStrong' : Tendsto
      (fun n => nonIsotropicEnergy K (F (j n) - g) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      hStrong.ennrpow_const (1 / 2 : ℝ)
  have hN := tendsto_nonIsotropicEnergy_of_formCore K
    (fun n => (F (j n)).continuous.measurable) hg hFin' hFin hStrong'
  have hAc : Continuous (fun y : Hᵣ s w × Hᵣ s z => A y.1 y.2) :=
    (A.continuous.comp continuous_fst).clm_apply continuous_snd
  have hA' := (hAc.tendsto (W, Z)).comp ((lower hw hW).prodMk_nhds (lower hz hZ))
  have hReal : Tendsto ENNReal.toReal (𝓝 (nonIsotropicEnergy K g))
      (𝓝 (nonIsotropicEnergy K g).toReal) := ENNReal.continuousAt_toReal hFin
  have hR := (hReal.comp hN).const_mul (-c)
  exact le_of_tendsto_of_tendsto' hA' (hR.add (hM.const_mul C)) fun n => hA (j n)

end KineticTheory.Boltzmann.AMUXY.ARMA
