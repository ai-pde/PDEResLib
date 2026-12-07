import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.TorusEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeightInterpolation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.SpatialDerivativeProduct

/-! # Spatial supremum estimates for the weighted jet -/

open MeasureTheory PDEResLib
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}

/-- The velocity weight of the undifferentiated jet component. -/
local notation "w₀" => derivativeWeight m₀ k none
/-- The velocity weight at second derivative order. -/
local notation "w₂" => (k - 2 * (m₀ : ℝ))
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace (Vel 3) ℂ s w₂ 2`.
-/
local notation "V₂" => WeightedBesselPotentialSpace (Vel 3) ℂ s w₂ 2

/-- The jet component included at the common velocity weight. -/
private def commonComponent (f : WeightedJet s m₀ k) (a : SpatialDerivative) : PhaseL2 s w₂ :=
  (WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)).compLpL 2 volume
    (f.component a)

/-- `UnitAddTorus.mFourierCoeff (⇑(commonComponent f b)) n` equals
`WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k b) (phaseFourierCoeff s
(derivativeWeight m₀ k b) n (f.component b))`. -/
private theorem coeff_commonComponent_eq (f : WeightedJet s m₀ k)
    (b : SpatialDerivative) (n : Fin 3 → ℤ) :
      UnitAddTorus.mFourierCoeff (⇑(commonComponent f b)) n =
        WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k b)
        (phaseFourierCoeff s (derivativeWeight m₀ k b) n (f.component b)) := by
  let L : _ →L[ℂ] V₂ := WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k b)
  rw [phaseFourierCoeff_eq]
  unfold UnitAddTorus.mFourierCoeff
  change (∫ x, _ • ((L.compLpL 2 volume) (f.component b)) x) =
    L (∫ x, _ • f.component b x)
  have hi : Integrable (fun x : Position => UnitAddTorus.mFourier (-n) x •
      f.component b x) := by
    have hf : Integrable (⇑(f.component b)) (volume : Measure Position) :=
      (Lp.memLp (f.component b)).integrable (by norm_num)
    apply hf.norm.mono'
    · exact ((UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.smul
        hf.aestronglyMeasurable)
    · exact ae_of_all _ fun x => by
        have h := ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier (-n)) x
        rw [UnitAddTorus.mFourier_norm] at h
        simpa only [norm_smul] using
          mul_le_of_le_one_left (norm_nonneg (f.component b x)) h
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL (f.component b)] with x hx
  rw [hx, map_smul]

/-- `UnitAddTorus.mFourierCoeff (⇑(commonComponent f a)) n` equals `a.symbol n •
UnitAddTorus.mFourierCoeff (⇑(commonComponent f none)) n`. -/
private theorem coeff_commonComponent (f : WeightedJet s m₀ k) (a : SpatialDerivative)
    (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(commonComponent f a)) n =
      a.symbol n • UnitAddTorus.mFourierCoeff (⇑(commonComponent f none)) n := by
  rw [coeff_commonComponent_eq, coeff_commonComponent_eq]
  apply WeightedBesselPotentialSpace.toDistribution_injective
  simpa only [WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight] using
      f.toDistribution_phaseFourierCoeff_component a n

/-- The spatial derivative index for twice differentiating in coordinate `i`. -/
private def pureSecond (i : Fin 3) : SpatialDerivative := some (.inr ⟨(i, i), le_rfl⟩)

/-- If `1 ≤ R` and `1 ≤ R * (2 * Real.pi) ^ 4`, then `TorusSobolev.bracket n ^ (4 : ℝ)` is bounded
above by `4 * R * (1 + ∑ i, ‖(pureSecond i).symbol n‖ ^ 2)`. -/
private theorem bracket_four_le (n : Fin 3 → ℤ) {R : ℝ} (hR : 1 ≤ R)
    (hRπ : 1 ≤ R * (2 * Real.pi) ^ 4) :
    TorusSobolev.bracket n ^ (4 : ℝ) ≤ 4 * R * (1 + ∑ i, ‖(pureSecond i).symbol n‖ ^ 2) := by
  have hs (i : Fin 3) : ‖(pureSecond i).symbol n‖ ^ 2 = (2 * Real.pi) ^ 4 * (n i : ℝ) ^ 4 := by
    simp [pureSecond, SpatialDerivative.symbol, Complex.norm_I, Complex.norm_intCast,
      Real.norm_of_nonneg Real.pi_pos.le]
    ring_nf
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  have hh (i : Fin 3) : (n i : ℝ) ^ 4 ≤ R * ‖(pureSecond i).symbol n‖ ^ 2 := by
    rw [hs, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hRπ
  calc
    _ ≤ 4 * (1 + ∑ i : Fin 3, (n i : ℝ) ^ 4) := by
      rw [show TorusSobolev.bracket n ^ (4 : ℝ) = (TorusSobolev.bracket n ^ (2 : ℕ)) ^ 2 by
        rw [← pow_mul]
        exact Real.rpow_natCast _ 4]
      rw [TorusSobolev.bracket_sq, TorusSobolev.normSq]
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg ((n 0 : ℝ) ^ 2 - 1), sq_nonneg ((n 1 : ℝ) ^ 2 - 1),
        sq_nonneg ((n 2 : ℝ) ^ 2 - 1), sq_nonneg ((n 0 : ℝ) ^ 2 - (n 1 : ℝ) ^ 2),
        sq_nonneg ((n 0 : ℝ) ^ 2 - (n 2 : ℝ) ^ 2),
        sq_nonneg ((n 1 : ℝ) ^ 2 - (n 2 : ℝ) ^ 2)]
    _ ≤ 4 * (R + ∑ i : Fin 3, R * ‖(pureSecond i).symbol n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hR (Finset.sum_le_sum fun i _ => hh i)) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The zeroth component of the jet is continuous in the spatial variable at the
velocity weight assigned to the second derivatives, with a bound by the jet norm. -/
theorem WeightedJet.exists_continuousMap_commonWeight :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : WeightedJet s m₀ k,
      ∃ u : C(Position, V₂),
        (fun x => WeightedBesselPotentialSpace.inclusionWeight ℂ
          (commonWeight_le m₀ k none) (f.component none x)) =ᵐ[volume] u ∧
        ‖u‖ ≤ C * ‖f‖ := by
  let L (a : SpatialDerivative) : _ →L[ℂ] V₂ :=
    WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)
  let M := ∑ a : SpatialDerivative, ‖L a‖
  let B := TorusSobolev.sobolevConst (Fin 3) 2
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let R := max 1 ((2 * Real.pi) ^ 4)⁻¹
  have hR : 1 ≤ R := le_max_left _ _
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hπ : 0 < (2 * Real.pi) ^ 4 := by positivity
  have hRπ : 1 ≤ R * (2 * Real.pi) ^ 4 :=
    (inv_mul_cancel₀ hπ.ne').symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hπ.le)
  refine ⟨B * (4 * Real.sqrt R * M), by positivity, fun f => ?_⟩
  let c (a : SpatialDerivative) (n : Fin 3 → ℤ) :=
    UnitAddTorus.mFourierCoeff (⇑(commonComponent f a)) n
  let A (n : Fin 3 → ℤ) := TorusSobolev.bracket n ^ (2 * (2 : ℝ)) * ‖c none n‖ ^ 2
  let S (n : Fin 3 → ℤ) := ‖c none n‖ ^ 2 + ∑ i, ‖c (pureSecond i) n‖ ^ 2
  have hS : HasSum S (‖commonComponent f none‖ ^ 2 +
      ∑ i, ‖commonComponent f (pureSecond i)‖ ^ 2) :=
    (UnitAddTorus.hasSum_sq_norm_mFourierCoeff (commonComponent f none)).add
      (hasSum_sum fun i _ => UnitAddTorus.hasSum_sq_norm_mFourierCoeff
        (commonComponent f (pureSecond i)))
  have hAS (n : Fin 3 → ℤ) : A n ≤ 4 * R * S n := by
    have hi (i : Fin 3) :
        ‖c (pureSecond i) n‖ ^ 2 = ‖(pureSecond i).symbol n‖ ^ 2 * ‖c none n‖ ^ 2 := by
      simp only [c, coeff_commonComponent f (pureSecond i) n, norm_smul, mul_pow]
    dsimp only [A, S]
    simp only [hi, ← Finset.sum_mul]
    rw [show (2 : ℝ) * 2 = 4 by norm_num]
    refine (mul_le_mul_of_nonneg_right (bracket_four_le n hR hRπ) (sq_nonneg _)).trans_eq ?_
    ring
  have hA : Summable A :=
    (hS.mul_left (4 * R)).summable.of_nonneg_of_le
      (fun n => mul_nonneg (Real.rpow_nonneg (TorusSobolev.bracket_pos n).le _) (sq_nonneg _))
      hAS
  obtain ⟨u, hu, hn⟩ := exists_continuousMap_of_summable_spatialSobolev
    (s := 2) (by norm_num) (commonComponent f none) hA
  refine ⟨u, ((L none).coeFn_compLpL (f.component none)).symm.trans hu, ?_⟩
  have hc (a : SpatialDerivative) : ‖commonComponent f a‖ ≤ M * ‖f‖ := by
    have ha : ‖f.component a‖ ≤ ‖f‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [f.norm_sq_eq]
      exact Finset.single_le_sum (f := fun b => ‖f.component b‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    exact ((L a).norm_compLp_le _).trans (mul_le_mul
      (Finset.single_le_sum (f := fun b => ‖L b‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ a)) ha (norm_nonneg _) hM)
  have hE : ∑' n, A n ≤ (4 * Real.sqrt R * M * ‖f‖) ^ 2 := by
    refine (hA.tsum_le_tsum hAS (hS.mul_left (4 * R)).summable).trans ?_
    rw [(hS.mul_left (4 * R)).tsum_eq, Fin.sum_univ_three]
    have hsq (a : SpatialDerivative) := pow_le_pow_left₀ (norm_nonneg _) (hc a) 2
    have h := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hsq none) (hsq (pureSecond 0)))
        (add_le_add (hsq (pureSecond 1)) (hsq (pureSecond 2)))) (by positivity : 0 ≤ 4 * R)
    rw [show (4 * Real.sqrt R * M * ‖f‖) ^ 2 = 16 * R * (M * ‖f‖) ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hR₀]
      ring]
    convert h using 1 <;> ring
  have he : Real.sqrt (∑' n, A n) ≤ 4 * Real.sqrt R * M * ‖f‖ := by
    rw [← Real.sqrt_sq (show 0 ≤ 4 * Real.sqrt R * M * ‖f‖ by positivity)]
    exact Real.sqrt_le_sqrt hE
  exact hn.trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (by ring))


/-- Assume `0 ≤ θ`, `θ ≤ 1`, `0 < q`, `0 ≤ x`, `0 ≤ y`, `0 ≤ u`, and `u ≤ D * x ^ θ * y ^ (1 -
θ)`. Then `q ^ (2 * (2 - 2 * θ)) * u ^ 2` is bounded above by `D ^ 2 * (x ^ 2 + q ^ (4 : ℝ) * y ^
2)`. -/
private theorem interpolated_square_le {θ q x y u D : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hq : 0 < q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hreal : u ≤ D * x ^ θ * y ^ (1 - θ)) :
    q ^ (2 * (2 - 2 * θ)) * u ^ 2 ≤
      D ^ 2 * (x ^ 2 + q ^ (4 : ℝ) * y ^ 2) := by
  have hgeom : (x ^ 2) ^ θ * (q ^ (4 : ℝ) * y ^ 2) ^ (1 - θ) ≤
      x ^ 2 + q ^ (4 : ℝ) * y ^ 2 := by
    have he := PDEResLib.rpow_mul_rpow_le_add
      (ENNReal.ofReal (q ^ (4 : ℝ) * y ^ 2)) (ENNReal.ofReal (x ^ 2)) hθ₀ hθ₁
    have hpos : 0 ≤ q ^ (4 : ℝ) * y ^ 2 := by positivity
    rw [← ENNReal.ofReal_add hpos (sq_nonneg x)] at he
    have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [mul_comm, add_comm] at he'
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ q ^ (4 : ℝ) * y ^ 2),
      ENNReal.toReal_ofReal (sq_nonneg x),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ x ^ 2 + q ^ (4 : ℝ) * y ^ 2)] using he'
  calc
    _ ≤ q ^ (2 * (2 - 2 * θ)) * (D * x ^ θ * y ^ (1 - θ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hreal 2) (by positivity)
    _ = D ^ 2 * ((x ^ 2) ^ θ * (q ^ (4 : ℝ) * y ^ 2) ^ (1 - θ)) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg y)]
      have hsq (a : ℝ) (ha : 0 ≤ a) (r : ℝ) : (a ^ r) ^ (2 : ℕ) = (a ^ 2) ^ r := by
        rw [← Real.rpow_two (a ^ r), ← Real.rpow_two a,
          ← Real.rpow_mul ha, ← Real.rpow_mul ha, mul_comm r 2]
      rw [mul_pow, mul_pow, hsq x hx, hsq y hy, ← Real.rpow_mul hq.le,
        show 2 * (2 - 2 * θ) = 4 * (1 - θ) by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Trading the fraction θ of the two spatial derivatives for velocity
weight leaves 2 − 2θ spatial derivatives. The estimate is on the completed
weighted jet and bounds its profile on every finite set of modes. -/
theorem WeightedJet.exists_sum_sq_interpolated_coeff_le {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    let w := θ * w₀ + (1 - θ) * w₂
    let hw : w ≤ w₀ := by
      dsimp [w]
      nlinarith [mul_nonneg (sub_nonneg.mpr hθ₁.le)
        (sub_nonneg.mpr (commonWeight_le m₀ k none))]
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : WeightedJet s m₀ k) (S : Finset (Fin 3 → ℤ)),
      (∑ n ∈ S, TorusSobolev.bracket n ^ (2 * (2 - 2 * θ)) *
        ‖WeightedBesselPotentialSpace.inclusionWeight ℂ hw
          (phaseFourierCoeff s w₀ n (f.component none))‖ ^ 2) ≤ C * ‖f‖ ^ 2 := by
  intro w hw
  have hw₂ : w₂ ≤ w₀ := commonWeight_le m₀ k none
  obtain ⟨D, hD, hI⟩ :=
    exists_enorm_inclusionWeight_interpolate s w₀ w₂ hw₂ hθ₀ hθ₁
  let L (a : SpatialDerivative) : _ →L[ℂ] V₂ :=
    WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)
  let R := max 1 ((2 * Real.pi) ^ 4)⁻¹
  let B := 4 * R * (‖L none‖ ^ 2 + ∑ i : Fin 3, ‖L (pureSecond i)‖ ^ 2)
  have hR : 1 ≤ R := le_max_left _ _
  have hπ : 0 < (2 * Real.pi) ^ 4 := by positivity
  have hRπ : 1 ≤ R * (2 * Real.pi) ^ 4 :=
    (inv_mul_cancel₀ hπ.ne').symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hπ.le)
  have hB : 0 ≤ B := by
    have hR₀ : 0 ≤ R := zero_le_one.trans hR
    have hsum : 0 ≤ ∑ i : Fin 3, ‖L (pureSecond i)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold B
    positivity
  refine ⟨D.toReal ^ 2 * (1 + B), by positivity, fun f S => ?_⟩
  let c (n : Fin 3 → ℤ) := phaseFourierCoeff s w₀ n (f.component none)
  let c₂ (a : SpatialDerivative) (n : Fin 3 → ℤ) :=
    UnitAddTorus.mFourierCoeff (⇑(commonComponent f a)) n
  have hc₂ (n : Fin 3 → ℤ) :
      c₂ none n = WeightedBesselPotentialSpace.inclusionWeight ℂ hw₂ (c n) :=
    coeff_commonComponent_eq f none n
  have hpoint (n : Fin 3 → ℤ) :
      TorusSobolev.bracket n ^ (2 * (2 - 2 * θ)) *
        ‖WeightedBesselPotentialSpace.inclusionWeight ℂ hw (c n)‖ ^ 2 ≤
        D.toReal ^ 2 * (‖c n‖ ^ 2 +
          TorusSobolev.bracket n ^ (4 : ℝ) * ‖c₂ none n‖ ^ 2) := by
    let q := TorusSobolev.bracket n
    let x := ‖c n‖
    let y := ‖c₂ none n‖
    have hq : 0 < q := TorusSobolev.bracket_pos n
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    have hfin : D * ‖c n‖ₑ ^ θ *
        ‖WeightedBesselPotentialSpace.inclusionWeight ℂ hw₂ (c n)‖ₑ ^ (1 - θ) ≠ ⊤ := by
      finiteness
    have hreal := ENNReal.toReal_mono hfin (hI (c n))
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm, ← hc₂] at hreal
    exact interpolated_square_le hθ₀ hθ₁.le hq hx hy (norm_nonneg _) hreal
  have componentSq (a : SpatialDerivative) : ‖f.component a‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [f.norm_sq_eq]
    exact Finset.single_le_sum (f := fun i : SpatialDerivative => ‖f.component i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hsum₁ : (∑ n ∈ S, ‖c n‖ ^ 2) ≤ ‖f‖ ^ 2 := by
    have hs₁ : HasSum (fun n => ‖c n‖ ^ 2) (‖f.component none‖ ^ 2) := by
      simpa only [c, phaseFourierCoeff_eq] using
        UnitAddTorus.hasSum_sq_norm_mFourierCoeff (f.component none)
    exact ((hs₁.summable.sum_le_tsum S fun n _ => sq_nonneg _).trans_eq hs₁.tsum_eq).trans
      (componentSq none)
  have hcBound (a : SpatialDerivative) :
      (∑ n ∈ S, ‖c₂ a n‖ ^ 2) ≤ ‖L a‖ ^ 2 * ‖f‖ ^ 2 := by
    have hp := UnitAddTorus.hasSum_sq_norm_mFourierCoeff (commonComponent f a)
    refine ((hp.summable.sum_le_tsum S fun n _ => sq_nonneg _).trans_eq hp.tsum_eq).trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact ((L a).norm_compLp_le (f.component a)).trans
      (mul_le_mul_of_nonneg_left (le_of_sq_le_sq (componentSq a) (norm_nonneg _)) (norm_nonneg _))
  have hsum₂ : (∑ n ∈ S, TorusSobolev.bracket n ^ (4 : ℝ) * ‖c₂ none n‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by
    have hp (n : Fin 3 → ℤ) :
        TorusSobolev.bracket n ^ (4 : ℝ) * ‖c₂ none n‖ ^ 2 ≤
          4 * R * (‖c₂ none n‖ ^ 2 + ∑ i, ‖c₂ (pureSecond i) n‖ ^ 2) := by
      have h := mul_le_mul_of_nonneg_right (bracket_four_le n hR hRπ) (sq_nonneg ‖c₂ none n‖)
      have hsym (i : Fin 3) :
          ‖c₂ (pureSecond i) n‖ ^ 2 = ‖(pureSecond i).symbol n‖ ^ 2 * ‖c₂ none n‖ ^ 2 := by
        change ‖UnitAddTorus.mFourierCoeff (⇑(commonComponent f (pureSecond i))) n‖ ^ 2 = _
        rw [coeff_commonComponent, norm_smul, mul_pow]
      simp only [hsym, ← Finset.sum_mul]
      rw [mul_assoc, add_mul, one_mul] at h
      exact h
    refine (Finset.sum_le_sum fun n _ => hp n).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm (s := S)]
    apply (mul_le_mul_of_nonneg_left (add_le_add (hcBound none)
      (Finset.sum_le_sum fun i _ => hcBound (pureSecond i))) (by linarith : 0 ≤ 4 * R)).trans_eq
    unfold B
    rw [← Finset.sum_mul]
    ring
  refine (Finset.sum_le_sum fun n _ => hpoint n).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add hsum₁ hsum₂) (sq_nonneg _)).trans_eq (by ring)


set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The Fourier profile of a spatial derivative at an interpolated velocity
weight. Relative to the profile of the original function, the derivative
cost is its order in the spatial Sobolev exponent. -/
theorem WeightedJet.exists_sum_sq_interpolated_derivative_coeff_le {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (a : SpatialDerivative)
    :
    let w := θ * w₀ + (1 - θ) * w₂
    let hw : w ≤ w₀ := by
      dsimp [w]
      nlinarith [mul_nonneg (sub_nonneg.mpr hθ₁.le)
        (sub_nonneg.mpr (commonWeight_le m₀ k none))]
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : WeightedJet s m₀ k) (S : Finset (Fin 3 → ℤ)),
      (∑ n ∈ S, TorusSobolev.bracket n ^ (2 * (2 - 2 * θ - a.order)) *
        ‖a.symbol n • WeightedBesselPotentialSpace.inclusionWeight ℂ hw
          (phaseFourierCoeff s w₀ n (f.component none))‖ ^ 2) ≤ C * ‖f‖ ^ 2 := by
  intro w hw
  obtain ⟨D, hD, hbound⟩ :=
    WeightedJet.exists_sum_sq_interpolated_coeff_le (s := s) (m₀ := m₀) (k := k) hθ₀ hθ₁
  let P := (2 * Real.pi) ^ a.order
  refine ⟨P ^ 2 * D, by positivity, fun f S => ?_⟩
  let u (n : Fin 3 → ℤ) :=
    WeightedBesselPotentialSpace.inclusionWeight ℂ hw (phaseFourierCoeff s w₀ n (f.component none))
  have hp (n : Fin 3 → ℤ) :
      TorusSobolev.bracket n ^ (2 * (2 - 2 * θ - a.order)) * ‖a.symbol n • u n‖ ^ 2 ≤
        P ^ 2 * (TorusSobolev.bracket n ^ (2 * (2 - 2 * θ)) * ‖u n‖ ^ 2) := by
    let q := TorusSobolev.bracket n
    have hq : 0 < q := TorusSobolev.bracket_pos n
    have hn : ‖a.symbol n‖ ≤ P * q ^ a.order := by
      simpa only [P, q, mul_pow] using a.norm_symbol_le n
    have he : (q ^ a.order) ^ 2 = q ^ (2 * (a.order : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [norm_smul, mul_pow]
    calc
      _ ≤ q ^ (2 * (2 - 2 * θ - a.order)) * ((P * q ^ a.order) ^ 2 * ‖u n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg _))
          (Real.rpow_nonneg hq.le _)
      _ = _ := by
        rw [mul_pow, he]
        have hm : q ^ (2 * (2 - 2 * θ - a.order)) * q ^ (2 * (a.order : ℝ)) =
            q ^ (2 * (2 - 2 * θ)) := by
          rw [← Real.rpow_add hq]
          congr 1
          ring
        rw [← hm]
        ring
  refine (Finset.sum_le_sum fun n _ => hp n).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hbound f S) (sq_nonneg _)).trans_eq (by ring)

end KineticTheory.Boltzmann.AMSY
