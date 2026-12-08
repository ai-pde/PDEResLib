import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.RawCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SliceDiagonal

/-! # Transfer of the nonnegative Sobolev-coercivity bound -/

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

set_option maxHeartbeats 800000 in
/-- The two compact diagonals use the same background difference energy. -/
theorem exists_compactDiagonal_bounds_of_nonnegative
    {K : CollisionKernel 3} {s γ ρ κ T a w : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) (ha : 0 < a) (has : a < s) (ha₃ : a < 3 / 4)
    (haβ : -(3 / 2 : ℝ) < γ + 2 * a) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ ψ : S,
      ∀ Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s 0 →L[ℝ] ℝ,
      (∀ f g h : S, Γ (f.toLp 2) (jH s w g) (jH s 0 h) =
        modifiedWeakCollision K ρ κ t f g h) →
      ∀ L : L² →L[ℝ] ℝ,
      (∀ {f : V → ℝ}, Measurable f → ∀ {u : L²}, (u : V → ℝ) =ᵐ[volume] f →
        Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε)
          (fun v => muKappa ρ κ t v * f v) ψ ψ) (𝓝[>] 0) (𝓝 (L u))) →
      ∀ u : L², (0 ≤ᵐ[volume] (u : V → ℝ)) →
        let D := (collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |u v|) ψ).toReal
        let E := (weightedVelocityEnergy (γ + 2 * s) ψ).toReal
        let q := Γ u (jH s w ψ) (jH s 0 ψ)
        q - L u ≤ A * √D * √‖u‖ * √E + B * ‖u‖ * E ∧
        q ≤ -(1 / 4 : ℝ) * D + C * ‖u‖ * (‖jH a (γ / 2) ψ‖ ^ 2 + E) := by
  obtain ⟨A, B, hA, hB, hdiff⟩ :=
    exists_enorm_modifiedWeakCollision_sub_raw_weighted_le hK hβ hκ hT₀ hT 0
  obtain ⟨C, hC, hdiag⟩ := exists_modified_diagonal_le_of_strong_approximation_testSobolev
    hK hκ hT₀ hT ha has ha₃ haβ
  obtain ⟨P, hP, hform⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  obtain ⟨M, hM, hbg⟩ := exists_modified_background_differenceEnergy_le hK hβ hκ hT
  refine ⟨A.toReal, B.toReal, C, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, hC, ?_⟩
  intro t ht ψ Γ hΓ L hL u hpos D E q
  let i := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)
  have hi : DenseRange i := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨v, hv, hvL⟩ := mem_closure_iff_seq_limit.mp (hi u)
  choose F hF using hv
  have hl : Tendsto (fun n => i (F n)) atTop (𝓝 u) := hvL.congr fun n => (hF n).symm
  have hsub : Tendsto (fun n => eLpNorm ((F n : V → ℝ) - (u : V → ℝ)) 2 volume)
      atTop (𝓝 0) := by
    refine (tendsto_iff_enorm_sub_tendsto_zero.mp hl).congr fun n => ?_
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (((F n).coeFn_toLp 2 volume).sub .rfl))
  have hm : Measurable (u : V → ℝ) := (Lp.stronglyMeasurable u).measurable
  have hψ := ne_top_of_le_ne_top (by finiteness) (hform ψ)
  have hE := weightedVelocityEnergy_ne_top_ofSchwartz (γ + 2 * s) ψ
  have hh : Tendsto (fun _ : ℕ => nonIsotropicEnergy K ((ψ : V → ℝ) - ψ)) atTop (𝓝 0) := by
    simpa [nonIsotropicEnergy] using (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := atTop))
  have hnorm : (eLpNorm (u : V → ℝ) 2 volume).toReal = ‖u‖ := by rw [← Lp.enorm_def, toReal_enorm]
  obtain ⟨hD, _, hN⟩ := tendsto_modified_diagonal_components hK hβ hκ hT ht.2
    hm ψ.continuous.measurable (Lp.memLp u) hpos hψ (H := fun _ => ψ) hsub hh
  rw [hnorm] at hN
  have hΓc : Continuous (fun v : L² => Γ v (jH s w ψ) (jH s 0 ψ)) :=
    (Γ.continuous.clm_apply continuous_const).clm_apply continuous_const
  have hΓl := ((hΓc.tendsto u).comp hl).congr fun n => hΓ (F n) ψ ψ
  refine ⟨?_, ?_⟩
  · have hlim := ((hD.sqrt.const_mul A.toReal).mul hN.sqrt).mul_const (√E)
    apply le_of_tendsto_of_tendsto' (hΓl.sub ((L.continuous.tendsto u).comp hl))
      (hlim.add ((hN.const_mul B.toReal).mul_const E))
    intro n
    have hρt := hT.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) ρ)
    change _ - L ((F n).toLp 2 volume) ≤ _
    rw [rawCompactDiagonal_eq_schwartz hK hρt hL]
    have h := hdiff t ht (F n) ψ ψ
    have hzero : weightedSchwartzCLM 0 ψ = ψ := by ext x; simp [weightedSchwartzCLM_apply]
    simp only [hzero, mul_zero, sub_zero, add_zero] at h
    rw [mul_assoc (B * _), rpow_half_mul_self] at h
    have hNfin := ((F n).memLp 2 (volume : Measure V)).eLpNorm_ne_top
    have he := ne_top_of_le_ne_top (by finiteness) (hbg t ht.2 (F n) ψ)
    have hb := ENNReal.toReal_mono (by finiteness) h
    have hBfin := ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hNfin) hE
    rw [ENNReal.toReal_add (by finiteness) hBfin] at hb
    simpa only [Function.comp_apply, toReal_enorm, ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] using
      (le_abs_self _).trans hb
  · have h := hdiag t ht hm ψ.continuous.measurable (Lp.memLp u) hpos hψ F (fun _ => ψ)
        q E (‖jH a (γ / 2) ψ‖ ^ 2) hsub hh hΓl tendsto_const_nhds tendsto_const_nhds
    rw [hnorm] at h
    apply h.trans
    split_ifs
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (sq_nonneg _)) (mul_nonneg hC (norm_nonneg _)))
    · rfl

private theorem exists_schwartz_sobolev_interpolation {a s w ε : ℝ}
    (ha : 0 ≤ a) (has : a < s) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : S,
      ‖jH a w ψ‖ ^ 2 ≤ ε * ‖jH s w ψ‖ ^ 2 + C * (weightedVelocityEnergy (2 * w) ψ).toReal := by
  let R := ε⁻¹ ^ (2 * (s - a))⁻¹
  have hR : 0 < R := by dsimp [R]; positivity
  have he : (R ^ (2 * (s - a)))⁻¹ = ε := by
    dsimp only [R]
    rw [Real.rpow_inv_rpow (by positivity) (by linarith), inv_inv]
  refine ⟨R ^ (2 * (a - 0)), by positivity, fun ψ => ?_⟩
  let f := SchwartzMap.smulLeftCLM ℂ (bracketWeight w)
    (ψ.postcompCLM Complex.ofRealCLM)
  let U (b : ℝ) : BesselPotentialSpace V ℂ b 2 := BesselPotentialSpace.ofSchwartz f
  have hU (b : ℝ) : ‖jH b w ψ‖ = ‖U b‖ := by
    change ‖((jH b w ψ).1).toBessel‖ = ‖U b‖
    exact congrArg norm (WeightedBesselPotentialSpace.toBessel_ofSchwartz _)
  have hZ : ‖U 0‖ ^ 2 = (weightedVelocityEnergy (2 * w) ψ).toReal := by
    rw [← toReal_enorm, ← ENNReal.toReal_pow, weightedVelocityEnergy_eq_eLpNorm_sq]
    change (‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace V ℂ 0 2)‖ₑ ^ 2).toReal = _
    rw [BesselPotentialSpace.enorm_ofSchwartz_zero,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2
    apply eLpNorm_congr_norm_ae
    exact ae_of_all _ fun v => by simp [f, bracketWeight_eq, SchwartzMap.smulLeftCLM_apply_apply
      (hasTemperateGrowth_bracketWeight _), norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
  have h := BesselPotentialSpace.norm_inclusion_sq_le_interp (F := ℂ) ha has.le hR (U s)
  simp only [U, BesselPotentialSpace.inclusion_ofSchwartz] at h
  rw [hU, hU, add_comm, ← hZ, ← he]
  exact h

private theorem sobolevModifiedDiagonal_le_of_compact_family
    {K : CollisionKernel 3} {s γ ρ κ T t w c R : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (hκ : 0 ≤ κ) (hρT : 0 < ρ - κ * T) (ht : t ∈ Icc 0 T)
    (hw₀ : 0 ≤ w) (hDw : s + γ / 2 ≤ w)
    {ι : Type*} (ψ : ι → S) (hψ : DenseRange (fun i => jH s w (ψ i)))
    (f : L²) (Λ : Hᵣ s w →L[ℝ] Hᵣ s 0 →L[ℝ] ℝ)
    (hCompact : ∀ i, let d := (collisionDifferenceEnergyWith K
        (fun v => muKappa ρ κ t v * |f v|) (ψ i)).toReal
      Λ (jH s w (ψ i)) (jH s 0 (ψ i)) ≤
        -(1 / 16 : ℝ) * d - (c / 4) * ‖jH s (γ / 2) (ψ i)‖ ^ 2 +
          R * (weightedVelocityEnergy w (ψ i)).toReal)
    (u : L²) (U : Hᵣ s w) (Z : Hᵣ s 0) (Y : Hᵣ s (γ / 2))
    (hU : U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) :
      TemperedDistribution V ℂ))
    (hZ : Z.1.toDistribution = U.1.toDistribution) (hY : Y.1.toDistribution = U.1.toDistribution) :
    let D := (collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) u).toReal
    Λ U Z ≤ -(1 / 16 : ℝ) * D - (c / 4) * ‖Y‖ ^ 2 + R * (weightedVelocityEnergy w u).toReal := by
  intro D
  have hfM : Measurable (f : V → ℝ) := (Lp.stronglyMeasurable f).measurable
  have huM : Measurable (u : V → ℝ) := (Lp.stronglyMeasurable u).measurable
  obtain ⟨j, lower, hFin, hStrong, hE⟩ := exists_approximation_of_compact_family hK hDw
    (p := w) (by linarith) ψ hψ huM EventuallyEq.rfl U hU
  obtain ⟨L, hL, hDb⟩ := exists_modified_background_differenceEnergy_le_of_memLp hK hβ hκ hρT
  have hDr := tendsto_modified_differenceEnergy_root hK hβ hκ hρT ht.2 hfM huM
    (fun _ => hfM) (fun n => (ψ (j n)).continuous.measurable) (Lp.memLp f)
    (fun _ => Lp.memLp f) hFin (by simp : Tendsto (fun _ : ℕ => eLpNorm
      ((f : V → ℝ) - (f : V → ℝ)) 2 volume) atTop (𝓝 0)) hStrong
  have hDf := ne_top_of_le_ne_top (by finiteness) (hDb t ht.2 (Lp.memLp f) huM hFin)
  have hD := (ENNReal.tendsto_toReal hDf).comp
    (by simpa only [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      using hDr.ennrpow_const 2)
  have hPair := ((Λ.continuous.comp continuous_fst).clm_apply continuous_snd).tendsto (U, Z)
  have hΓl := hPair.comp ((lower le_rfl rfl).prodMk_nhds (lower hw₀ hZ))
  exact le_of_tendsto_of_tendsto' hΓl
    (((hD.const_mul (-(1 / 16 : ℝ))).sub
      (((lower (show γ / 2 ≤ w by linarith [hK.s_pos]) hY).norm.pow 2).const_mul (c / 4))).add
      (hE.const_mul R)) fun n => hCompact (j n)

set_option maxHeartbeats 1600000 in
/-- Coercivity (4.1) retains both the Sobolev and background dissipation terms.
The background norm is uniformly bounded on the Gaussian slices. -/
theorem HasRawCoercivityOnCompactTests.exists_sobolevModifiedDiagonal_le
    {K : CollisionKernel 3} {s γ T ρ κ ρ₀ w a : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hT : 0 ≤ T) (hκ : 0 ≤ κ)
    (hρT : 0 < ρ - κ * T) (hρ : ρ ≤ ρ₀)
    (hw : w = max (γ + 2 * s) 0) (ha : 0 < a) (has : a < s) (ha₃ : a < 3 / 4)
    (haβ : -(3 / 2 : ℝ) < γ + 2 * a) {F : ℝ → Phase → ℝ}
    (hF : HasGaussianVelocitySlices T s ρ₀ F)
    (h : HasRawCoercivityOnCompactTests K γ s T F (fun ψ => ‖jH s (γ / 2) ψ‖ ^ 2))
    (hpos : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V, ∀ᵐ v : V, 0 ≤ F t (x, v)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s 0 →L[ℝ] ℝ),
      (∀ f g h : S, Γ (f.toLp 2) (jH s w g) (jH s 0 h) =
        modifiedWeakCollision K ρ κ t f g h) →
      ∀ f : L², (f : V → ℝ) =ᵐ[volume] gaussianWeightedSlice (ρ - κ * t) (F t) x →
      ∀ (u : L²) (U : Hᵣ s w) (Z : Hᵣ s 0) (Y : Hᵣ s (γ / 2)),
        U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) :
          TemperedDistribution V ℂ) →
        Z.1.toDistribution = U.1.toDistribution → Y.1.toDistribution = U.1.toDistribution →
        let D := (collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) u).toReal
        Γ f U Z ≤ -(1 / 16 : ℝ) * D - c * ‖Y‖ ^ 2 + C * (weightedVelocityEnergy w u).toReal := by
  classical
  have hw₀ : 0 ≤ w := hw.symm ▸ le_max_right _ _
  have hDw : s + γ / 2 ≤ w := by
    rw [hw]
    linarith [le_max_left (γ + 2 * s) 0, le_max_right (γ + 2 * s) 0]
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith
  obtain ⟨ι, hι, ψ, hψc, hψ⟩ := exists_countable_dense_compactVelocitySobolev s w
  letI := hι
  obtain ⟨c, C, hc, hC, hQ⟩ := h.ae_countable hK hγ hT hκ hρT hρ hF ψ hψc
  obtain ⟨N, fL, hN, _, hFL⟩ := hF.exists_source_L2Field hκ hρ
  obtain ⟨A, B, P, hA, hB, hP, hb⟩ := exists_compactDiagonal_bounds_of_nonnegative (w := w)
    hK hβ hκ hT hρT ha has ha₃ haβ
  let ε := c / (2 * (P * N + 1))
  have hε : 0 < ε := div_pos hc (by positivity)
  obtain ⟨J, hJ, hInterp⟩ := exists_schwartz_sobolev_interpolation (w := γ / 2) ha.le has hε
  let R := C + B * N + 2 * A ^ 2 * N + P * N * (J + 1)
  refine ⟨c / 4, R, by positivity, by dsimp [R]; positivity, ?_⟩
  filter_upwards [hQ, hFL, hpos, ae_restrict_mem measurableSet_Ioo] with t ht hFt hpt hti
  filter_upwards [ht, hFt, hpt] with x hx hFx hpx
  intro Γ hΓ f hf u U Z Y hU hZ hY D
  have hti' := Ioo_subset_Icc_self hti
  have hfN : ‖f‖ ≤ N := (Lp.ext (hf.trans hFx.1.symm)) ▸ hFx.2
  have hf₀ : 0 ≤ᵐ[volume] (f : V → ℝ) := by
    filter_upwards [hf, hpx] with v hv hp
    rw [hv, gaussianWeightedSlice]
    positivity
  have hPhys (v : V) : muKappa ρ κ t v * gaussianWeightedSlice (ρ - κ * t) (F t) x v =
      F t (x, v) := (congrArg (muKappa ρ κ t v * ·)
        (gaussianProfile_eq_gaussianWeightedSlice ρ κ F t x v).symm).trans
          (muKappa_mul_gaussianProfile ρ κ F t (x, v))
  have hCompact (i : ι) :
      let d := (collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) (ψ i)).toReal
      Γ f (jH s w (ψ i)) (jH s 0 (ψ i)) ≤
        -(1 / 16 : ℝ) * d - (c / 4) * ‖jH s (γ / 2) (ψ i)‖ ^ 2 +
          R * (weightedVelocityEnergy w (ψ i)).toReal := by
    intro d
    obtain ⟨L, hL⟩ := exists_rawCompactDiagonal hK hγ hκ hT hρT hti' (ψ i) (hψc i)
    obtain ⟨q, hq, hr⟩ := hx i
    have he : L f = q := tendsto_nhds_unique
      (by simpa only [hPhys] using hL (measurable_rawBackgroundSlice hF.1 (ρ - κ * t) t x) hf) hq
    obtain ⟨h1, h2⟩ := hb t hti' (ψ i) Γ hΓ L hL f hf₀
    rw [he] at h1
    let e := (weightedVelocityEnergy w (ψ i)).toReal
    have he' (p : ℝ) (hp : p ≤ w) : (weightedVelocityEnergy p (ψ i)).toReal ≤ e :=
      ENNReal.toReal_mono (weightedVelocityEnergy_ne_top_ofSchwartz _ _)
        (velocityEnergy_mono hp (ψ i))
    have hβw : γ + 2 * s ≤ w := hw.symm ▸ le_max_left _ _
    have h1' : Γ f (jH s w (ψ i)) (jH s 0 (ψ i)) - q ≤
        A * √d * √N * √e + B * N * e := h1.trans (by gcongr <;> exact he' _ hβw)
    have hy := mul_sqrt_sqrt_le (D := d) (E := e) ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg (by norm_num : 0 < (1 / 8 : ℝ)) (A * √N)
    rw [mul_pow, Real.sq_sqrt hN] at hy
    have hI := hInterp (ψ i)
    rw [show 2 * (γ / 2) = γ by ring] at hI
    have hI' : ‖jH a (γ / 2) (ψ i)‖ ^ 2 + (weightedVelocityEnergy (γ + 2 * s) (ψ i)).toReal ≤
        ε * ‖jH s (γ / 2) (ψ i)‖ ^ 2 + (J + 1) * e := calc
      _ ≤ (ε * ‖jH s (γ / 2) (ψ i)‖ ^ 2 + J * e) + e :=
        add_le_add (hI.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (he' _ (by linarith [hK.s_pos])) hJ))) (he' _ hβw)
      _ = _ := by ring
    have h2' := h2.trans (add_le_add le_rfl (mul_le_mul
      (mul_le_mul_of_nonneg_left hfN hP) hI' (by positivity) (by positivity)))
    change _ ≤ -(1 / 4 : ℝ) * d + _ at h2'
    have hε' : P * N * ε ≤ c / 2 := by
      dsimp only [ε]
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
    have hY' := mul_le_mul_of_nonneg_right hε' (sq_nonneg ‖jH s (γ / 2) (ψ i)‖)
    have hR : 0 ≤ R * e := by dsimp only [R, e]; positivity
    rw [← hw] at hr
    dsimp only [e, R] at *
    ring_nf at h1' h2' hr hy hY' hR ⊢
    linarith only [h1', h2', hr, hy, hY', hR]
  exact sobolevModifiedDiagonal_le_of_compact_family hK hβ hκ hρT hti' hw₀ hDw ψ hψ f
    (Γ f) hCompact u U Z Y hU hZ hY

end KineticTheory.Boltzmann.AMUXY.ARMA
