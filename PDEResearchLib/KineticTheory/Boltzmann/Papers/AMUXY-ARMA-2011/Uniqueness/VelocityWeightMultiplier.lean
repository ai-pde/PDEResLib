import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.WeightedSlices
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Multiplier
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Basic

/-! # Bounds for the spatial weight acting on fractional velocity Sobolev slices -/

open MeasureTheory PDEResLib Set TemperedDistribution Filter TopologicalSpace
open scoped ContDiff ENNReal NNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3
local notation "H" => BesselPotentialSpace V ℂ

/-- A common supremum and Lipschitz bound gives a common fractional Bessel multiplier bound. -/
theorem exists_enorm_sq_bessel_mul_le {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (L M : ℝ≥0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {χ : V → ℂ}, LipschitzWith L χ → (∀ v, ‖χ v‖ ≤ M) →
      ∀ U : H s 2, let u := BesselPotentialSpace.toL2 ℂ hs.le U
      ∃ (hm : MemLp (fun v => χ v * u v) 2 volume) (B : H s 2),
        B.toDistribution = (hm.toLp _ : 𝓢'(V, ℂ)) ∧ ‖B‖ₑ ^ 2 ≤ C * ‖U‖ₑ ^ 2 := by
  let c := fracFourierConst (Module.finrank ℝ V) s
  have hc₀ : c ≠ 0 := (fracFourierConst_pos Module.finrank_pos.ne' s).ne'
  have hc : c ≠ ⊤ := fracFourierConst_ne_top _ hs hs₁
  let A := ENNReal.ofReal (L ^ s * (2 * M : ℝ) ^ (1 - s)) *
    eLpNorm (fracLipKernel 2 s 1 1 : V → ℝ) 2 volume
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (eLpNorm_fracLipKernel_lt_top volume (by norm_num) (by norm_num) hs hs₁
      (by norm_num) (by norm_num)).ne
  let D : ℝ≥0∞ := M * c ^ (1 / 2 : ℝ) + A
  have hD : D ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc), hA⟩
  let C : ℝ≥0∞ := ENNReal.ofReal (2 ^ s) * ((M : ℝ≥0∞) ^ 2 + D ^ 2 / c)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
    ⟨by finiteness, (ENNReal.div_lt_top (ENNReal.pow_ne_top hD) hc₀).ne⟩)
  refine ⟨C, hC, ?_⟩
  intro χ hχ hχM U u
  let f (v : V) := χ v * u v
  have hpt : ∀ᵐ v ∂volume, ‖f v‖ₑ ≤ (M : ℝ≥0∞) * ‖u v‖ₑ := ae_of_all _ fun v => by
    rw [show f v = χ v * u v from rfl, enorm_mul]
    have h : ‖χ v‖₊ ≤ M := hχM v
    exact mul_le_mul_left (ENNReal.coe_le_coe.mpr h) _
  have hm : MemLp f 2 volume := (Lp.memLp u).of_enorm_le_mul
    (hχ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) hpt
  have hLp : eLpNorm u 2 volume ≤ ‖U‖ₑ := by
    rw [← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (BesselPotentialSpace.norm_toL2_le hs.le U)
  have hLp' : eLpNorm f 2 volume ≤ (M : ℝ≥0∞) * ‖U‖ₑ :=
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' hpt 2).trans (mul_le_mul_right hLp _)
  have hfrac : fracDiffENorm volume univ 2 s u ≤ c ^ (1 / 2 : ℝ) * ‖U‖ₑ := by
    have h := homogeneousWspENorm_two_eq_of_mem_Ioo ⟨hs, hs₁⟩ (Lp.memLp u)
    rw [homogeneousWspENorm_of_mem_Ioo ⟨hs, hs₁⟩, Opens.coe_top,
      Lp.toLp_coeFn, BesselPotentialSpace.coe_toL2] at h
    rw [h]
    exact mul_le_mul_right (U.homogeneousSobolevENorm_le_enorm hs.le le_rfl) _
  have hfrac' : fracDiffENorm volume univ 2 s f ≤ D * ‖U‖ₑ := by
    have h := fracDiffENorm_smul_le_of_lipschitzWith (μ := (volume : Measure V))
      (p := 2) (by norm_num) (by norm_num) hs.le univ hχ hχM
      (by simpa only [Measure.restrict_univ] using Lp.aestronglyMeasurable u)
    simp only [smul_eq_mul, Measure.restrict_univ] at h
    exact h.trans ((add_le_add (mul_le_mul_right hfrac _) (mul_le_mul_right hLp A)).trans_eq
      (by simp [D, A, add_mul, mul_assoc]))
  let v : 𝓢'(V, ℂ) := hm.toLp f
  have hv₀ : homogeneousSobolevENorm 0 v ≤ (M : ℝ≥0∞) * ‖U‖ₑ := by
    rw [homogeneousSobolevENorm_zero_lp, Lp.enorm_def, eLpNorm_congr_ae hm.coeFn_toLp]
    exact hLp'
  have hvs : homogeneousSobolevENorm s v ^ 2 ≤ D ^ 2 * ‖U‖ₑ ^ 2 / c := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc₀) (Or.inl hc), mul_comm _ c,
      ← fracDiffENorm_two_sq_eq hm, ← mul_pow]
    exact pow_le_pow_left' hfrac' 2
  have hv : MemSobolev s 2 v := by
    refine (memSobolev_two_iff_homogeneousSobolevENorm hs.le).2 ⟨hv₀.trans_lt (by finiteness), ?_⟩
    refine (ENNReal.pow_lt_top_iff.mp ?_).resolve_right (by decide : (2 : ℕ) ≠ 0)
    exact hvs.trans_lt (ENNReal.div_lt_top (by finiteness) hc₀)
  let B := BesselPotentialSpace.ofMemSobolev hv
  refine ⟨hm, B, rfl, (B.enorm_sq_le hs.le).trans ?_⟩
  simp only [B, BesselPotentialSpace.toDistribution_ofMemSobolev]
  refine (mul_le_mul_right (add_le_add (pow_le_pow_left' hv₀ 2) hvs) _).trans_eq ?_
  dsimp only [C]
  rw [mul_pow, div_eq_mul_inv, mul_right_comm (D ^ 2), ← div_eq_mul_inv, ← add_mul, mul_assoc]

/-- The normalized spatial factor is bounded and Lipschitz in velocity, uniformly in position. -/
theorem exists_lipschitz_normalized_spatialWeight (α : ℝ) (hα : 0 ≤ α) :
    ∃ L : ℝ≥0, ∀ x : V,
      let χ (v : V) := bracket x ^ α * spatialWeight (-α) (WithLp.toLp 2 (x, v))
      LipschitzWith L χ ∧ ∀ v, ‖χ v‖ ≤ 1 := by
  obtain ⟨C, hC, hD⟩ := exists_norm_iteratedFDeriv_spatialVelocityWeight_le α 0 1
  refine ⟨⟨C, hC⟩, fun x => ?_⟩
  let c := bracket x ^ α
  let E := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toContinuousLinearMap
  let J : V →L[ℝ] HilbertPhase := E.comp (ContinuousLinearMap.inr ℝ V V)
  let y (v : V) := WithLp.toLp 2 (x, v)
  let W := spatialVelocityWeight α 0
  have hW : W = spatialWeight (-α) := by
    funext z
    simp [W, spatialVelocityWeight]
  have hW' : Differentiable ℝ W := by
    rw [hW]
    exact (contDiff_bracket_rpow (-α)).differentiable (by simp)
  have hJ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun v => by
    change ‖WithLp.toLp 2 ((0 : V), v)‖ ≤ 1 * ‖v‖
    rw [one_mul, WithLp.prod_norm_eq_of_L2]
    simp
  have hy (v : V) : HasFDerivAt y J v := by
    have he : y = fun w : V => WithLp.toLp 2 (x, (0 : V)) + J w := by
      funext w
      apply WithLp.ofLp_injective
      change (x, w) = (x, 0) + (0, w)
      simp
    rw [he]
    exact J.hasFDerivAt.const_add _
  have hb (v : V) : c * W (y v) ≤ 1 := by
    have h := phaseVelocityWeight_le α 0 hα (x, v)
    simp only [phaseVelocityWeight, Real.rpow_zero, mul_one] at h
    exact (mul_le_mul_of_nonneg_left h (bracket_rpow_nonneg _ _)).trans_eq
      (by rw [← Real.rpow_add (bracket_pos x), add_neg_cancel, Real.rpow_zero])
  have hW₀ (v : V) : 0 ≤ W (y v) := (phaseVelocityWeight_pos α 0 (x, v)).le
  change LipschitzWith ⟨C, hC⟩ (fun v => c * spatialWeight (-α) (y v)) ∧ _
  rw [← hW]
  refine ⟨lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun v => ?_) (fun v => ?_), fun v => ?_⟩
  · exact ((hW' (y v)).comp v (hy v).differentiableAt).const_mul c
  · have hd := (((hW' (y v)).hasFDerivAt.comp v (hy v)).const_mul c).fderiv
    change ‖fderiv ℝ (fun v => c * W (y v)) v‖ ≤ C
    change ‖fderiv ℝ (fun r => c * (W ∘ y) r) v‖ ≤ C
    rw [hd, norm_smul, Real.norm_of_nonneg (bracket_rpow_nonneg x α)]
    calc
      _ ≤ c * (‖fderiv ℝ W (y v)‖ * ‖J‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
          (bracket_rpow_nonneg x α)
      _ ≤ c * (C * W (y v)) := by
        have h := hD (y v)
        rw [norm_iteratedFDeriv_one, Nat.cast_one] at h
        have hbr : bracket v ^ (-(1 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) (by norm_num)
        have hh : ‖fderiv ℝ W (y v)‖ ≤ C * W (y v) := h.trans (by
          change C * bracket v ^ (-(1 : ℝ)) * W (y v) ≤ C * W (y v)
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hbr hC).trans_eq (mul_one C)) (hW₀ v))
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right (norm_nonneg _) hJ).trans hh) (bracket_rpow_nonneg x α)
      _ ≤ C := by
        rw [mul_left_comm]
        exact mul_le_of_le_one_right hC (hb v)
  · change ‖c * W (y v)‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg (bracket_rpow_nonneg _ _) (hW₀ v))]
    exact hb v

/-- Multiplication by the full phase weight gains spatial decay and shifts the polynomial
velocity weight in the Bessel norm. -/
theorem exists_weightedSobolev_mul_phaseVelocityWeight
    {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (α : ℝ) (hα : 0 ≤ α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (w ℓ : ℝ) (x : V) {g : V → ℝ}
      (U : WeightedBesselPotentialSpace.realSubmodule V s (w + ℓ)),
      (JFA.weightedSobolevToL2 hs.le U.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ (w + ℓ) * g v : ℝ) : ℂ)) →
      ∃ B : WeightedBesselPotentialSpace.realSubmodule V s w,
        (JFA.weightedSobolevToL2 hs.le B.1 : V → ℂ) =ᵐ[volume]
          (fun v => ((bracket v ^ w * (phaseVelocityWeight α ℓ (x, v) * g v) : ℝ) : ℂ)) ∧
        ‖B‖ₑ ^ 2 ≤ C * ENNReal.ofReal (bracket x ^ (-α)) ^ 2 * ‖U‖ₑ ^ 2 := by
  obtain ⟨L, hL⟩ := exists_lipschitz_normalized_spatialWeight α hα
  obtain ⟨C, hC, h⟩ := exists_enorm_sq_bessel_mul_le hs hs₁ L 1
  refine ⟨C, hC, ?_⟩
  intro w ℓ x g U hU
  let r := bracket x ^ (-α)
  let χ (v : V) : ℝ := bracket x ^ α * spatialWeight (-α) (WithLp.toLp 2 (x, v))
  let U' := WeightedBesselPotentialSpace.toBessel U.1
  let u := BesselPotentialSpace.toL2 ℂ hs.le U'
  have hi : LipschitzWith 1 (Complex.ofReal : ℝ → ℂ) :=
    Complex.isometry_ofReal.lipschitz
  have hχ : LipschitzWith L (fun v => (χ v : ℂ)) := by
    simpa only [one_mul, Function.comp_def, χ] using hi.comp (hL x).1
  obtain ⟨hm, B, hB, hN⟩ := h hχ
    (fun v => by rw [Complex.norm_real]; exact (hL x).2 v) U'
  have hBu : (BesselPotentialSpace.toL2 ℂ hs.le B : V → ℂ) =ᵐ[volume]
      fun v => (χ v : ℂ) * u v := by
    rw [(BesselPotentialSpace.toL2_eq_iff hs.le).mpr hB]
    exact hm.coeFn_toLp
  have hBr : B.toDistribution.IsReal := by
    rw [hB, TemperedDistribution.isReal_lp_iff]
    filter_upwards [hm.coeFn_toLp, hU] with v hv hu
    change hm.toLp _ v = (χ v : ℂ) * u v at hv
    change u v = _ at hu
    simp [hv, hu]
  let B' := WeightedBesselPotentialSpace.ofBessel (ℓ := w) B
  have hBr' : B'.toDistribution.IsReal := by
    rw [WeightedBesselPotentialSpace.toDistribution_ofBessel]
    intro φ
    simp only [TemperedDistribution.smulLeftCLM_apply_apply]
    rw [← hBr (SchwartzMap.smulLeftCLM ℂ (bracketWeight (-w)) φ)]
    congr 1
    ext v
    simp [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight (-w)),
      bracketWeight, smul_eq_mul]
  let R : WeightedBesselPotentialSpace.realSubmodule V s w := ⟨B', hBr'⟩
  refine ⟨r • R, ?_, ?_⟩
  · change (JFA.weightedSobolevToL2 hs.le ((r : ℂ) • B') : V → ℂ) =ᵐ[volume] _
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (r : ℂ) (JFA.weightedSobolevToL2 hs.le B'), hBu, hU]
      with v hsmul hv hu
    change u v = _ at hu
    change ((BesselPotentialSpace.toL2 ℂ hs.le) B) v = _ at hv
    have he : JFA.weightedSobolevToL2 hs.le B' = BesselPotentialSpace.toL2 ℂ hs.le B := by
      unfold JFA.weightedSobolevToL2
      rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, WeightedBesselPotentialSpace.toBesselₗᵢ_apply,
        WeightedBesselPotentialSpace.toBessel_ofBessel]
    rw [← he] at hv
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hv, hu]
    simp only [← Complex.ofReal_mul, Complex.ofReal_inj, χ, phaseVelocityWeight,
      spatialVelocityWeight]
    rw [← mul_assoc r, ← mul_assoc r, ← Real.rpow_add (bracket_pos x), neg_add_cancel,
      Real.rpow_zero, one_mul, Real.rpow_add (bracket_pos v)]
    rw [show (WithLp.toLp 2 (x, v)).snd = v from rfl]
    ring
  · rw [enorm_smul, mul_pow, Real.enorm_of_nonneg (bracket_rpow_nonneg x _)]
    have hnorm : ‖R‖ₑ = ‖B‖ₑ := by
      change ‖B'‖ₑ = _
      rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.toBessel_ofBessel]
    rw [hnorm]
    calc
      _ ≤ (ENNReal.ofReal r) ^ 2 * (C * ‖U'‖ₑ ^ 2) := mul_le_mul_right hN _
      _ = _ := by
        rw [← mul_assoc, mul_comm ((ENNReal.ofReal r) ^ 2)]
        rfl

/-- A weighted Sobolev element whose weighted representative is real lies in the real space. -/
private theorem isReal_of_weightedSobolevToL2 {a w : ℝ} (ha : 0 ≤ a)
    (U : WeightedBesselPotentialSpace V ℂ a w 2)
    (hU : ∀ᵐ v ∂volume, ((JFA.weightedSobolevToL2 ha U) v).im = 0) :
    U.toDistribution.IsReal := by
  rw [← WeightedBesselPotentialSpace.ofBessel_toBessel U,
    WeightedBesselPotentialSpace.toDistribution_ofBessel]
  have hR : (WeightedBesselPotentialSpace.toBessel U).toDistribution.IsReal := by
    rw [← BesselPotentialSpace.coe_toL2 ha, TemperedDistribution.isReal_lp_iff]
    exact hU
  intro φ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply]
  rw [← hR (SchwartzMap.smulLeftCLM ℂ (bracketWeight (-w)) φ)]
  congr 1
  ext v
  simp [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight (-w)),
    bracketWeight, smul_eq_mul]

/-- A weighted test in the collision graph has the velocity norm needed in (4.9).
The bound gains the spatial decay of the weight. -/
theorem exists_weightedSobolev_test_of_collisionEnergy
    {K : CollisionKernel 3} {s γ : ℝ} (hK : NonCutoff.IsPowerLawNonCutoff K s γ)
    (α ℓ : ℝ) (hα : 0 ≤ α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (x : V) {g : V → ℝ}, Measurable g →
      nonIsotropicEnergy K g ≠ ⊤ →
      ∃ U : WeightedBesselPotentialSpace.realSubmodule V s (γ / 2 - ℓ),
        (JFA.weightedSobolevToL2 hK.s_pos.le U.1 : V → ℂ) =ᵐ[volume]
          (fun v => ((bracket v ^ (γ / 2 - ℓ) *
            (phaseVelocityWeight α ℓ (x, v) * g v) : ℝ) : ℂ)) ∧
        ‖U‖ₑ ^ 2 ≤ C * ENNReal.ofReal (bracket x ^ (-α)) ^ 2 * nonIsotropicEnergy K g := by
  obtain ⟨A, hA, h⟩ := hK.exists_weightedSobolev_of_nonIsotropicEnergy
  obtain ⟨B, hB, h'⟩ := exists_weightedSobolev_mul_phaseVelocityWeight hK.s_pos hK.s_lt_one α hα
  refine ⟨B * A, by finiteness, fun x g hg hE => ?_⟩
  obtain ⟨U, hu, hb⟩ := h hg hE
  have hr : U.toDistribution.IsReal :=
    isReal_of_weightedSobolevToL2 hK.s_pos.le U (hu.mono fun v hv => by simp [hv])
  let w := γ / 2 - ℓ
  have he : w + ℓ = γ / 2 := sub_add_cancel _ _
  have hR : ∃ R : WeightedBesselPotentialSpace.realSubmodule V s (w + ℓ),
      (JFA.weightedSobolevToL2 hK.s_pos.le R.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ (w + ℓ) * g v : ℝ) : ℂ)) ∧ ‖R‖ₑ = ‖U‖ₑ := by
    rw [he]
    exact ⟨⟨U, hr⟩, hu, rfl⟩
  obtain ⟨R, hRu, hRn⟩ := hR
  obtain ⟨Z, hZ, hN⟩ := h' w ℓ x R hRu
  refine ⟨Z, hZ, hN.trans ?_⟩
  rw [hRn]
  calc
    _ ≤ B * ENNReal.ofReal (bracket x ^ (-α)) ^ 2 * (A * nonIsotropicEnergy K g) :=
      mul_le_mul_right (le_self_add.trans hb) _
    _ = _ := by ac_rfl

end KineticTheory.Boltzmann.AMUXY.ARMA
