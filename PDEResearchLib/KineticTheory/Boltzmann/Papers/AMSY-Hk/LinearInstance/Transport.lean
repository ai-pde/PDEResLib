import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.EnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.GraphCoefficients
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedVelocityForms

/-! # The bounded spatial transport form in the forward trial space -/

open Filter MeasureTheory PDEResLib FourierMultiplierL2
open scoped NNReal ENNReal InnerProductSpace RealInnerProductSpace SchwartzMap
open scoped PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal ProjectedSpace

/-- Ordered coordinate pairs indexing distinct second-order partial derivatives in dimension
three. -/
private abbrev SecondIndex := {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace (Vel 3) ℂ s p 2`.
-/
local notation "H[" s "," p "]" => WeightedBesselPotentialSpace (Vel 3) ℂ s p 2
/-- The space of square-integrable functions `Lp ℂ 2 (volume : Measure (Vel 3))`. -/
local notation "L" => Lp ℂ 2 (volume : Measure (Vel 3))
/-- The space of square-integrable functions `Lp L 2 (volume : Measure Position)`. -/
local notation "P" => Lp L 2 (volume : Measure Position)
/-- The real weighted jet space `WeightedJet.realSubmodule 0 m k`. -/
local notation "Y[" m "," k "]" => WeightedJet.realSubmodule 0 m k

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The divided velocity coordinate multiplier applied to the viscous velocity component. -/
private def forwardVelocityCoord (p w : ℝ) (h : 1 ≤ p - w) (i : Fin 3) :
    H[1, p] →L[ℂ] L :=
  (mulL2CLM (dividedVelocityCoordinate h i)).comp (viscousVelocityL2 p)

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The weighted velocity energy representation in unweighted $L^2$. -/
private def forwardVelocityEnergy (w : ℝ) : H[0, w] →L[ℂ] L :=
  let A := (BesselPotentialSpace.besselLpₗᵢ (Vel 3) ℂ 0 2).toContinuousLinearEquiv
  let B := (WeightedBesselPotentialSpace.toBesselₗᵢ (Vel 3) ℂ 0 w 2).toContinuousLinearEquiv
  A.toContinuousLinearMap.comp B.toContinuousLinearMap

/-- The continuous inclusion lowering both the derivative order and the velocity weight. -/
private def forwardLowerVelocity (p w : ℝ) (h : w ≤ p) : H[1, p] →L[ℂ] H[0, w] :=
  (WeightedBesselPotentialSpace.inclusionWeight ℂ h).comp
    (WeightedBesselPotentialSpace.inclusion ℂ (by norm_num))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `forwardVelocityEnergy w (WeightedBesselPotentialSpace.ofSchwartz φ)` equals
`(SchwartzMap.smulLeftCLM ℂ (bracketWeight w) φ).toLp 2`. -/
private theorem forwardVelocityEnergy_schwartz (w : ℝ) (φ : 𝓢(Vel 3, ℂ)) :
    forwardVelocityEnergy w (WeightedBesselPotentialSpace.ofSchwartz φ) =
      (SchwartzMap.smulLeftCLM ℂ (bracketWeight w) φ).toLp 2 := by
  apply injective_lp_toTemperedDistribution
  change (BesselPotentialSpace.besselLp
    (WeightedBesselPotentialSpace.toBessel
      (WeightedBesselPotentialSpace.ofSchwartz φ : H[0, w])) : 𝓢'(Vel 3, ℂ)) = _
  rw [← BesselPotentialSpace.toDistribution_eq_besselLp_of_zero,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    BesselPotentialSpace.toDistribution_ofSchwartz]
  exact (Lp.toTemperedDistribution_toLp_eq _).symm

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `1 ≤ p - w`, then `forwardVelocityCoord p w h i (WeightedBesselPotentialSpace.ofSchwartz
φ)` equals `forwardVelocityEnergy w (WeightedBesselPotentialSpace.ofSchwartz
(FourierSchwartz.coordMul i 0 φ))`. -/
private theorem forwardVelocityCoord_schwartz {p w : ℝ} (h : 1 ≤ p - w) (i : Fin 3)
    (φ : 𝓢(Vel 3, ℂ)) :
    forwardVelocityCoord p w h i (WeightedBesselPotentialSpace.ofSchwartz φ) =
      forwardVelocityEnergy w (WeightedBesselPotentialSpace.ofSchwartz
        (FourierSchwartz.coordMul i 0 φ)) := by
  let ψ := SchwartzMap.smulLeftCLM ℂ (bracketWeight p) φ
  let χ := SchwartzMap.smulLeftCLM ℂ (bracketWeight w) (FourierSchwartz.coordMul i 0 φ)
  let m := dividedVelocityCoordinate h i
  have hA : forwardVelocityCoord p w h i (WeightedBesselPotentialSpace.ofSchwartz φ) =
      mulL2 m (ψ.toLp 2) := congrArg (mulL2 m) (viscousVelocityL2_ofSchwartz p φ)
  have hB := forwardVelocityEnergy_schwartz w (FourierSchwartz.coordMul i 0 φ)
  rw [hA, hB]
  change mulL2 m (ψ.toLp 2) = χ.toLp 2
  apply Lp.ext
  filter_upwards [coeFn_mulL2 m (ψ.toLp 2), ψ.coeFn_toLp 2 (μ := volume),
    χ.coeFn_toLp 2 (μ := volume)] with v hv hp hw
  rw [hv, hp, hw, show m.m v = ((v i / bracket v ^ (p - w) : ℝ) : ℂ) from rfl]
  simp only [ψ, χ, smulLeftCLM_bracketWeight_apply, Complex.real_smul,
    FourierSchwartz.coordMul_apply, WithLp.ofLp_zero, Pi.zero_apply, sub_zero]
  have he : v i / bracket v ^ (p - w) * bracket v ^ p = bracket v ^ w * v i := by
    rw [div_mul_eq_mul_div, mul_comm (bracket v ^ w), mul_div_assoc,
      ← Real.rpow_sub (bracket_pos _)]
    rw [show p - (p - w) = w by ring]
  rw [← mul_assoc, ← Complex.ofReal_mul, he, Complex.ofReal_mul]
  ring

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `⟪forwardVelocityEnergy w (WeightedBesselPotentialSpace.ofSchwartz φ), forwardVelocityEnergy w
g⟫_ℂ` equals `g.toDistribution (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w))
(SchwartzMap.conjCLM φ))`. -/
private theorem forwardVelocityEnergy_inner_schwartz (w : ℝ) (φ : 𝓢(Vel 3, ℂ))
    (g : H[0, w]) :
    ⟪forwardVelocityEnergy w (WeightedBesselPotentialSpace.ofSchwartz φ),
      forwardVelocityEnergy w g⟫_ℂ =
      g.toDistribution (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w))
        (SchwartzMap.conjCLM φ)) := by
  rw [two_mul, ← inner_weighted_ofSchwartz_left]
  rfl

/-- `(star ((a : ℂ) * ((b : ℂ) * z)) * ((c : ℂ) * z)).im` vanishes. -/
private theorem forward_real_multipliers_im (a b c : ℝ) (z : ℂ) :
    (star ((a : ℂ) * ((b : ℂ) * z)) * ((c : ℂ) * z)).im = 0 := by
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.conj_im, Complex.conj_re]
  ring

/-- If `∀ᵐ v ∂μ, x v = (a v : ℂ) * ((b v : ℂ) * z v)` and `∀ᵐ v ∂μ, y v = (c v : ℂ) * z v`, then
`(⟪x, y⟫_ℂ).im` vanishes. -/
private theorem forward_inner_im_eq_zero_of_ae {E : Type*} [MeasurableSpace E]
    {μ : Measure E} (x y : Lp ℂ 2 μ) {a b c : E → ℝ} {z : E → ℂ}
    (hx : ∀ᵐ v ∂μ, x v = (a v : ℂ) * ((b v : ℂ) * z v))
    (hy : ∀ᵐ v ∂μ, y v = (c v : ℂ) * z v) : (⟪x, y⟫_ℂ).im = 0 := by
  rw [L2.inner_def]
  have hc := (integral_im (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) x y)).symm
  refine hc.trans (integral_eq_zero_of_ae ?_)
  filter_upwards [hx, hy] with v hv hw
  rw [RCLike.inner_apply, hv, hw]
  change (((c v : ℂ) * z v) * star ((a v : ℂ) * ((b v : ℂ) * z v))).im = 0
  rw [mul_comm]
  exact forward_real_multipliers_im (a v) (b v) (c v) (z v)

set_option maxHeartbeats 525000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `w ≤ p`, then `forwardLowerVelocity p w hwp (WeightedBesselPotentialSpace.ofSchwartz φ)`
equals `WeightedBesselPotentialSpace.ofSchwartz φ`. -/
private theorem forwardLowerVelocity_ofSchwartz {p w : ℝ} (hwp : w ≤ p) (φ : 𝓢(Vel 3, ℂ)) :
    forwardLowerVelocity p w hwp (WeightedBesselPotentialSpace.ofSchwartz φ) =
      WeightedBesselPotentialSpace.ofSchwartz φ := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  change (WeightedBesselPotentialSpace.inclusionWeight ℂ hwp
      (WeightedBesselPotentialSpace.inclusion ℂ (by norm_num : (0 : ℝ) ≤ 1)
        (WeightedBesselPotentialSpace.ofSchwartz φ : H[1, p]))).toDistribution = _
  rw [WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
    WeightedBesselPotentialSpace.toDistribution_inclusion,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz]

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The pairing of the velocity-coordinate multiplier and the energy representative has zero
imaginary part on Schwartz data. -/
private theorem forwardVelocityCoord_inner_im_eq_zero_schwartz {p w : ℝ} (h : 1 ≤ p - w)
    (i : Fin 3) (φ : 𝓢(Vel 3, ℂ)) :
    let f : H[1, p] := WeightedBesselPotentialSpace.ofSchwartz φ
    (⟪forwardVelocityCoord p w h i f,
      forwardVelocityEnergy w (forwardLowerVelocity p w (by linarith) f)⟫_ℂ).im = 0 := by
  intro f
  let hwp : w ≤ p := by linarith
  let j (r : ℝ) := SchwartzMap.smulLeftCLM ℂ (bracketWeight r) φ
  let m := dividedVelocityCoordinate h i
  have hA : forwardVelocityCoord p w h i f = mulL2 m ((j p).toLp 2) :=
    congrArg (mulL2 m) (viscousVelocityL2_ofSchwartz p φ)
  have hB : forwardVelocityEnergy w (forwardLowerVelocity p w hwp f) = (j w).toLp 2 :=
    (congrArg (forwardVelocityEnergy w) (forwardLowerVelocity_ofSchwartz hwp φ)).trans
      (forwardVelocityEnergy_schwartz w φ)
  have he : (⟪forwardVelocityCoord p w h i f,
      forwardVelocityEnergy w (forwardLowerVelocity p w hwp f)⟫_ℂ).im =
      (⟪mulL2 m ((j p).toLp 2), (j w).toLp 2⟫_ℂ).im :=
    congrArg₂ (fun x y : L => (⟪x, y⟫_ℂ).im) hA hB
  refine he.trans (forward_inner_im_eq_zero_of_ae _ _ (μ := volume)
    (a := fun v => v i / bracket v ^ (p - w)) (b := fun v => bracket v ^ p)
    (c := fun v => bracket v ^ w) (z := φ) ?_ ?_)
  · filter_upwards [coeFn_mulL2 m ((j p).toLp 2), (j p).coeFn_toLp 2 (μ := volume)] with v hv hp
    exact hv.trans (by rw [hp, smulLeftCLM_bracketWeight_apply, Complex.real_smul]; rfl)
  · filter_upwards [(j w).coeFn_toLp 2 (μ := volume)] with v hw
    exact hw.trans (by rw [smulLeftCLM_bracketWeight_apply, Complex.real_smul])

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The pairing of the velocity-coordinate multiplier with the corresponding energy representative
has zero imaginary part. -/
private theorem forwardVelocityCoord_inner_im_eq_zero {p w : ℝ} (h : 1 ≤ p - w) (i : Fin 3)
    (f : H[1, p]) :
    (⟪forwardVelocityCoord p w h i f,
        forwardVelocityEnergy w (forwardLowerVelocity p w (by linarith) f)⟫_ℂ).im = 0 := by
  let hwp : w ≤ p := by linarith
  let A := forwardVelocityCoord p w h i
  let B := (forwardVelocityEnergy w).comp (forwardLowerVelocity p w hwp)
  have hc : IsClosed {f : H[1, p] | (⟪A f, B f⟫_ℂ).im = 0} :=
    isClosed_eq (Complex.continuous_im.comp (A.continuous.inner B.continuous)) continuous_const
  refine (WeightedBesselPotentialSpace.denseRange_ofSchwartz (E := Vel 3) (F := ℂ)
    (m := 1) (ℓ := p) (p := 2) (by norm_num)).induction_on f hc fun φ => ?_
  exact forwardVelocityCoord_inner_im_eq_zero_schwartz h i φ


/-- `UnitAddTorus.mFourierCoeff (⇑(A.compLpL 2 volume f)) n` equals `A (UnitAddTorus.mFourierCoeff
(⇑f) n)`. -/
private theorem forward_fourierCoeff_compLp {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : D →L[ℂ] E) (f : Lp D 2 (volume : Measure Position)) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(A.compLpL 2 volume f)) n =
      A (UnitAddTorus.mFourierCoeff (⇑f) n) := by
  unfold UnitAddTorus.mFourierCoeff
  have hi := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hj : Integrable (fun x : Position => UnitAddTorus.mFourier (-n) x • f x) := by
    refine hi.norm.mono' ((UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.smul
      hi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have h := ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier (-n)) x
    rw [UnitAddTorus.mFourier_norm] at h
    exact (norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) h)
  rw [← A.integral_comp_comm hj]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLpL f] with x hx
  rw [hx, map_smul]

/-- If `∀ n : Fin 3 → ℤ, (⟪UnitAddTorus.mFourierCoeff (⇑f) n, UnitAddTorus.mFourierCoeff (⇑g)
n⟫_ℂ).re = 0`, then `⟪f, g⟫_ℝ` vanishes. -/
private theorem forward_phase_pairing_eq_zero_of_modes (f g : P)
    (h : ∀ n : Fin 3 → ℤ,
      (⟪UnitAddTorus.mFourierCoeff (⇑f) n, UnitAddTorus.mFourierCoeff (⇑g) n⟫_ℂ).re = 0) :
    ⟪f, g⟫_ℝ = 0 := by
  let U := (UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3) (H := L)).linearIsometryEquiv
  have hre : ⟪f, g⟫_ℝ = (⟪f, g⟫_ℂ).re := by
    rw [L2.inner_def, L2.inner_def]
    have hEq : ∀ᵐ t ∂(volume : Measure Position),
        ⟪f t, g t⟫_ℝ = (⟪f t, g t⟫_ℂ).re := ae_of_all _ fun t => by
      rw [L2.inner_def, L2.inner_def]
      exact integral_re (L2.integrable_inner (𝕜 := ℂ) (f t) (g t))
    exact (integral_congr_ae hEq).trans (integral_re (L2.integrable_inner (𝕜 := ℂ) f g))
  rw [hre, ← U.inner_map_map]
  have hi := (lp.hasSum_inner (U f) (U g)).mapL Complex.reCLM
  have hi' : HasSum (fun n : Fin 3 → ℤ => (⟪U f n, U g n⟫_ℂ).re) (⟪U f, U g⟫_ℂ).re := hi
  have hz (n : Fin 3 → ℤ) : (⟪U f n, U g n⟫_ℂ).re = 0 :=
    (congrArg Complex.re (congrArg₂ (inner ℂ)
      (UnitAddTorus.isHilbertSum_mFourierModeLp_linearIsometryEquiv_apply f n)
      (UnitAddTorus.isHilbertSum_mFourierModeLp_linearIsometryEquiv_apply g n))).trans (h n)
  exact hi'.tsum_eq.symm.trans (by simp only [hz, tsum_zero])

set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `∀ n ∉ D, UnitAddTorus.mFourierCoeff (⇑f) n = 0`, then `⟪f, g⟫_ℝ` expands as the sum `∑ n ∈
D, (⟪UnitAddTorus.mFourierCoeff (⇑f) n, UnitAddTorus.mFourierCoeff (⇑g) n⟫_ℂ).re`. -/
private theorem forward_phase_pairing_eq_sum_of_modes (f g : P) (D : Finset (Fin 3 → ℤ))
    (hf : ∀ n ∉ D, UnitAddTorus.mFourierCoeff (⇑f) n = 0) :
    ⟪f, g⟫_ℝ = ∑ n ∈ D,
      (⟪UnitAddTorus.mFourierCoeff (⇑f) n, UnitAddTorus.mFourierCoeff (⇑g) n⟫_ℂ).re := by
  let U := (UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3) (H := L)).linearIsometryEquiv
  have hre : ⟪f, g⟫_ℝ = (⟪f, g⟫_ℂ).re := by
    rw [L2.inner_def, L2.inner_def]
    have hEq : ∀ᵐ t ∂(volume : Measure Position),
        ⟪f t, g t⟫_ℝ = (⟪f t, g t⟫_ℂ).re := ae_of_all _ fun t => by
      rw [L2.inner_def, L2.inner_def]
      exact integral_re (L2.integrable_inner (𝕜 := ℂ) (f t) (g t))
    exact (integral_congr_ae hEq).trans (integral_re (L2.integrable_inner (𝕜 := ℂ) f g))
  rw [hre, ← U.inner_map_map]
  have hi := (lp.hasSum_inner (U f) (U g)).mapL Complex.reCLM
  have hi' : HasSum (fun n : Fin 3 → ℤ => (⟪U f n, U g n⟫_ℂ).re) (⟪U f, U g⟫_ℂ).re := hi
  have hval (n : Fin 3 → ℤ) :
      (⟪U f n, U g n⟫_ℂ).re =
        (⟪UnitAddTorus.mFourierCoeff (⇑f) n, UnitAddTorus.mFourierCoeff (⇑g) n⟫_ℂ).re :=
    congrArg Complex.re (congrArg₂ (inner ℂ)
      (UnitAddTorus.isHilbertSum_mFourierModeLp_linearIsometryEquiv_apply f n)
      (UnitAddTorus.isHilbertSum_mFourierModeLp_linearIsometryEquiv_apply g n))
  rw [← hi'.tsum_eq, tsum_eq_sum (s := D)]
  · exact Finset.sum_congr rfl fun n _ => hval n
  · intro n hn
    rw [hval, hf n hn, inner_zero_left, Complex.zero_re]

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The selected viscous jet component of a real forward trial vector. -/
private def forwardViscousComponent {m₀ : ℝ≥0} {k : ℝ} (a : SpatialDerivative) :
    ForwardTrialSpace m₀ k →L[ℝ] PhaseL2 1 (derivativeWeight m₀ (k + 3 * m₀) a) :=
  ((WeightedJet.component (s := 1) (m₀ := m₀) (k := k + 3 * m₀) a).restrictScalars ℝ).comp
    ((WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)).subtypeL.comp (forwardTrialToViscous m₀ k))

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The extra spatial derivative of a second-order component of the forward trial vector. -/
private def forwardExtraSpatialComponent {m₀ : ℝ≥0} {k : ℝ} (a : SecondIndex) (i : Fin 3) :
    ForwardTrialSpace m₀ k →L[ℝ] PhaseL2 1 (k + 3 * m₀ - m₀ * 2) :=
  let tail := WithLp.sndL 2 ℂ (WeightedJet 1 m₀ (k + 3 * m₀)) (ForwardSpatialDerivatives m₀ k)
  let C := (PiLp.proj 2 (𝕜 := ℂ) (fun _ : SecondIndex × Fin 3 =>
    PhaseL2 1 (k + 3 * m₀ - m₀ * 2)) (a, i)).comp tail
  { toFun := fun u => C u.val
    map_add' := fun u v => C.map_add u.val v.val
    map_smul' := fun r u => C.map_smul (r : ℂ) u.val
    cont := C.continuous.comp continuous_subtype_val }

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The test jet component in the common phase energy space. -/
private def forwardTestComponent {m₀ : ℝ≥0} {k : ℝ} (a : SpatialDerivative) :
    Y[m₀, k] →L[ℝ] P :=
  let A := (forwardVelocityEnergy (derivativeWeight m₀ k a)).compLpL 2 volume
  let B := A.comp (WeightedJet.component (s := 0) (m₀ := m₀) (k := k) a)
  { toFun := fun f => B f.val
    map_add' := fun f g => B.map_add f.val g.val
    map_smul' := fun r f => B.map_smul (r : ℂ) f.val
    cont := B.continuous.comp continuous_subtype_val }

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The transported trial component indexed by a spatial derivative and a coordinate direction. -/
private def forwardTransportComponent {m₀ : ℝ≥0} {k : ℝ} (hm : 1 ≤ 2 * (m₀ : ℝ))
    (a : Option SecondIndex) (i : Fin 3) : ForwardTrialSpace m₀ k →L[ℝ] P :=
  match a with
  | none =>
    let w := derivativeWeight m₀ k none
    let p := derivativeWeight m₀ (k + 3 * m₀) (some (.inl i))
    let C := (forwardVelocityCoord p w (by
      simp only [p, w, derivativeWeight, SpatialDerivative.order, Nat.cast_one, Nat.cast_zero,
        mul_one, mul_zero, sub_zero]
      linarith) i).compLpL 2 volume
    (C.restrictScalars ℝ).comp (forwardViscousComponent (some (.inl i)))
  | some a =>
    let w := derivativeWeight m₀ k (some (.inr a))
    let p := k + 3 * m₀ - m₀ * 2
    let C := (forwardVelocityCoord p w (by
      simp only [p, w, derivativeWeight, SpatialDerivative.order, Nat.cast_ofNat]
      have h := NNReal.coe_nonneg m₀
      linarith) i).compLpL 2 volume
    (C.restrictScalars ℝ).comp (forwardExtraSpatialComponent a i)

set_option maxHeartbeats 725000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The real phase pairing of a transported trial component with the corresponding test component.
-/
private def forwardTransportPair {m₀ : ℝ≥0} {k : ℝ} (hm : 1 ≤ 2 * (m₀ : ℝ))
    (a : Option SecondIndex) (i : Fin 3) :
    ForwardTrialSpace m₀ k →L[ℝ] Y[m₀, k] →L[ℝ] ℝ :=
  let A : ForwardTrialSpace m₀ k →L[ℝ] P := forwardTransportComponent hm a i
  let B : Y[m₀, k] →L[ℝ] P := forwardTestComponent (a.map Sum.inr)
  let C : (P →L[ℝ] ℝ) →L[ℝ] Y[m₀, k] →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ Y[m₀, k] P ℝ).flip B
  C.comp ((innerSL ℝ).comp A)

/-- Pullback of the test argument of a continuous bilinear pairing along `A`. -/
private def forwardPairingPrecomposeTest {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (Q : X →L[ℝ] Y →L[ℝ] ℝ) (A : Z →L[ℝ] Y) :
    X →L[ℝ] Z →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ Z Y ℝ).flip A).comp Q

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Pair transport against the zeroth and second components of the real energy pivot.
The weight gap controls multiplication by velocity in each component. -/
def forwardTransportForm {m₀ : ℝ≥0} {k : ℝ} (hm : 1 ≤ 2 * (m₀ : ℝ)) :
    ForwardTrialSpace m₀ k →L[ℝ] forwardEnergySubmodule 0 m₀ k →L[ℝ] ℝ :=
  let E := (realForwardEnergyEquiv 0 m₀ k).symm.toContinuousLinearMap
  forwardPairingPrecomposeTest
    (∑ a : Option SecondIndex, ∑ i : Fin 3, forwardTransportPair hm a i) E

set_option maxHeartbeats 530000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `a.symbol n • SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * derivativeWeight m₀ k a))
(SchwartzMap.conjCLM (FourierSchwartz.coordMul i 0 ((SpatialDerivative.symbol (some (.inl i)) n •
a.symbol n • φ))))` equals `(-2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) •
FourierSchwartz.coordMul i 0 (adjointComponentTest m₀ k a n φ)`. -/
private theorem forward_transport_component_test (m₀ : ℝ≥0) (k : ℝ)
    (a : SpatialDerivative) (i : Fin 3) (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)) :
    a.symbol n • SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * derivativeWeight m₀ k a))
      (SchwartzMap.conjCLM (FourierSchwartz.coordMul i 0
        ((SpatialDerivative.symbol (some (.inl i)) n • a.symbol n • φ)))) =
    (-2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) •
      FourierSchwartz.coordMul i 0 (adjointComponentTest m₀ k a n φ) := by
  ext v
  simp only [adjointComponentTest, smul_apply, smul_eq_mul, smulLeftCLM_bracketWeight_apply,
    Complex.real_smul, SchwartzMap.conjCLM_apply, FourierSchwartz.coordMul_apply,
    WithLp.ofLp_zero, Pi.zero_apply, sub_zero, SpatialDerivative.symbol,
    map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_ofNat]
  ring

set_option maxHeartbeats 785000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The forward transport pairing against finite Schwartz modes equals the sum of Fourier moments
with the coordinate transport multiplier. -/
private theorem forward_transport_pair_eq_moments {k p : ℝ} {m₀ : ℝ≥0}
    (g : WeightedJet 0 m₀ k) (a : SpatialDerivative) (i : Fin 3)
    (h : 1 ≤ p - derivativeWeight m₀ k a) (x : PhaseL2 1 p)
    (D : Finset (Fin 3 → ℤ)) (φ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ))
    (hφ : ∀ n ∉ D, φ n = 0)
    (hx : ∀ n, phaseFourierCoeff 1 p n x = WeightedBesselPotentialSpace.ofSchwartz
      (SpatialDerivative.symbol (some (.inl i)) n • a.symbol n • φ n)) :
    let w := derivativeWeight m₀ k a
    ⟪(forwardVelocityCoord p w h i).compLpL 2 volume x,
      (forwardVelocityEnergy w).compLpL 2 volume (g.component a)⟫_ℝ =
      ∑ n ∈ D, (g.moment n ((-2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) •
        FourierSchwartz.coordMul i 0 (adjointComponentTest m₀ k a n (φ n)))).re := by
  intro w
  let A := (forwardVelocityCoord p w h i).compLpL 2 volume x
  let B := (forwardVelocityEnergy w).compLpL 2 volume (g.component a)
  have hA (n : Fin 3 → ℤ) : UnitAddTorus.mFourierCoeff (⇑A) n =
      forwardVelocityCoord p w h i (WeightedBesselPotentialSpace.ofSchwartz
        (SpatialDerivative.symbol (some (.inl i)) n • a.symbol n • φ n)) := by
    dsimp only [A]
    rw [forward_fourierCoeff_compLp, ← phaseFourierCoeff_eq, hx]
  have hB (n : Fin 3 → ℤ) : UnitAddTorus.mFourierCoeff (⇑B) n =
      forwardVelocityEnergy w (phaseFourierCoeff 0 w n (g.component a)) := by
    dsimp only [B]
    rw [forward_fourierCoeff_compLp, ← phaseFourierCoeff_eq]
  have hA₀ (n : Fin 3 → ℤ) (hn : n ∉ D) : UnitAddTorus.mFourierCoeff (⇑A) n = 0 := by
    have hzero : (WeightedBesselPotentialSpace.ofSchwartz (0 : 𝓢(Vel 3, ℂ)) : H[1, p]) = 0 := by
      apply WeightedBesselPotentialSpace.toDistribution_injective
      rw [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
        WeightedBesselPotentialSpace.toDistribution_zero, map_zero]
    rw [hA, hφ n hn, smul_zero, smul_zero, hzero, map_zero]
  refine (forward_phase_pairing_eq_sum_of_modes A B D hA₀).trans ?_
  apply Finset.sum_congr rfl
  intro n _
  rw [hA, hB, forwardVelocityCoord_schwartz, forwardVelocityEnergy_inner_schwartz,
    g.toDistribution_phaseFourierCoeff_component]
  let U := (phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (g.component none)).toDistribution
  change (a.symbol n * U _).re = (U _).re
  rw [← smul_eq_mul, ← map_smul, forward_transport_component_test]

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- In a single Fourier mode the coordinate transport term has zero real energy pairing. -/
private theorem forward_one_transport_mode_re_zero {p w : ℝ} (h : 1 ≤ p - w)
    (i : Fin 3) (n : Fin 3 → ℤ) (f : H[1, p]) :
    (⟪forwardVelocityCoord p w h i (SpatialDerivative.symbol (some (.inl i)) n • f),
        forwardVelocityEnergy w (forwardLowerVelocity p w (by linarith) f)⟫_ℂ).re = 0 := by
  have hi := forwardVelocityCoord_inner_im_eq_zero h i f
  rw [map_smul, inner_smul_left, SpatialDerivative.symbol]
  simp [Complex.mul_re, Complex.mul_im, hi]

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `derivativeWeight m₀ k a ≤ p` and `(phaseFourierCoeff 0 (derivativeWeight m₀ k a) n
(g.component a)).toDistribution` equals `f.toDistribution`. Then `phaseFourierCoeff 0
(derivativeWeight m₀ k a) n (g.component a)` equals `forwardLowerVelocity p (derivativeWeight m₀ k
a) hw f`. -/
private theorem forward_lowered_coeff_eq {k p : ℝ} {m₀ : ℝ≥0}
    (g : WeightedJet 0 m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ)
    (hw : derivativeWeight m₀ k a ≤ p) (f : H[1, p])
    (hd : (phaseFourierCoeff 0 (derivativeWeight m₀ k a) n
      (g.component a)).toDistribution = f.toDistribution) :
    phaseFourierCoeff 0 (derivativeWeight m₀ k a) n (g.component a) =
      forwardLowerVelocity p (derivativeWeight m₀ k a) hw f := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  refine hd.trans (Eq.symm ?_)
  change (WeightedBesselPotentialSpace.inclusionWeight ℂ hw
      (WeightedBesselPotentialSpace.inclusion ℂ (by norm_num : (0 : ℝ) ≤ 1) f)).toDistribution = _
  rw [WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
    WeightedBesselPotentialSpace.toDistribution_inclusion]

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Vanishing of the coordinate pairings at each Fourier mode gives zero real transport pairing in
phase space. -/
private theorem forward_transport_pair_zero_of_coefficients {p w : ℝ} (h : 1 ≤ p - w)
    (i : Fin 3) (x : PhaseL2 1 p) (y : PhaseL2 0 w)
    (f : (Fin 3 → ℤ) → H[1, p])
    (hx : ∀ n, phaseFourierCoeff 1 p n x = SpatialDerivative.symbol (some (.inl i)) n • f n)
    (hy : ∀ n, phaseFourierCoeff 0 w n y = forwardLowerVelocity p w (by linarith) (f n)) :
    ⟪(forwardVelocityCoord p w h i).compLpL 2 volume x,
      (forwardVelocityEnergy w).compLpL 2 volume y⟫_ℝ = 0 := by
  refine forward_phase_pairing_eq_zero_of_modes _ _ fun n => ?_
  rw [forward_fourierCoeff_compLp, forward_fourierCoeff_compLp, ← phaseFourierCoeff_eq,
    ← phaseFourierCoeff_eq, hx, hy]
  exact forward_one_transport_mode_re_zero h i n (f n)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The forward transport pairing vanishes on the diagonal for the compatible trial and test
representatives. -/
private theorem forwardTransportPair_self_eq_zero {m₀ : ℝ≥0} {k : ℝ}
    (hm : 1 ≤ 2 * (m₀ : ℝ)) (a : Option SecondIndex) (i : Fin 3) (u : ForwardTrialSpace m₀ k) :
    let hs : (0 : ℝ) ≤ 1 := by norm_num
    let hk : k ≤ k + 3 * (m₀ : ℝ) := le_add_of_nonneg_right (by positivity)
    let z := forwardRealInclusion (m₀ := m₀) hs hk (forwardTrialToViscous m₀ k u)
    forwardTransportPair hm a i u z = 0 := by
  intro hs hk z
  let f := (forwardTrialToViscous m₀ k u).val
  let g := z.val
  cases a with
  | none =>
    let a : SpatialDerivative := some (.inl i)
    let p := derivativeWeight m₀ (k + 3 * m₀) a
    let w := derivativeWeight m₀ k none
    let hgap : 1 ≤ p - w := by
      simp only [p, w, a, derivativeWeight, SpatialDerivative.order, Nat.cast_one,
        Nat.cast_zero, mul_zero, sub_zero, mul_one]
      linarith
    let hpp : p ≤ derivativeWeight m₀ (k + 3 * m₀) none := by
      simp only [p, a, derivativeWeight, SpatialDerivative.order, Nat.cast_one,
        Nat.cast_zero, mul_zero, sub_zero, mul_one]
      exact sub_le_self _ m₀.property
    let I : H[1, derivativeWeight m₀ (k + 3 * m₀) none] →L[ℂ] H[1, p] :=
      WeightedBesselPotentialSpace.inclusionWeight ℂ hpp
    let F (n : Fin 3 → ℤ) := I (phaseFourierCoeff 1 _ n (f.component none))
    have hx (n : Fin 3 → ℤ) : phaseFourierCoeff 1 p n (f.component a) =
        a.symbol n • F n := by
      apply WeightedBesselPotentialSpace.toDistribution_injective
      rw [WeightedBesselPotentialSpace.toDistribution_smul]
      have he := f.toDistribution_phaseFourierCoeff_component a n
      exact he.trans (congrArg (a.symbol n • ·)
        (WeightedBesselPotentialSpace.toDistribution_inclusionWeight hpp _).symm)
    have hy (n : Fin 3 → ℤ) : phaseFourierCoeff 0 w n (g.component none) =
        forwardLowerVelocity p w (by linarith) (F n) := by
      apply forward_lowered_coeff_eq
      have hg := f.toDistribution_coeff_inclusion hs hk none n
      exact hg.trans (WeightedBesselPotentialSpace.toDistribution_inclusionWeight hpp _).symm
    exact forward_transport_pair_zero_of_coefficients hgap i (f.component a) (g.component none)
      F hx hy
  | some a =>
    let b : SpatialDerivative := some (.inr a)
    let p := derivativeWeight m₀ (k + 3 * m₀) b
    let w := derivativeWeight m₀ k b
    let hgap : 1 ≤ p - w := by
      simp only [p, w, b, derivativeWeight, SpatialDerivative.order, Nat.cast_ofNat]
      have h := NNReal.coe_nonneg m₀
      linarith
    let F (n : Fin 3 → ℤ) := phaseFourierCoeff 1 p n (f.component b)
    have hx (n : Fin 3 → ℤ) := forwardTrial_spatial_coeff u a i n
    have hy (n : Fin 3 → ℤ) : phaseFourierCoeff 0 w n (g.component b) =
        forwardLowerVelocity p w (by linarith) (F n) :=
      forward_lowered_coeff_eq g b n (by linarith) (F n)
        (f.toDistribution_coeff_inclusion hs hk b n)
    exact forward_transport_pair_zero_of_coefficients hgap i ((WithLp.ofLp u.val).2 (a, i))
      (g.component b) F hx hy

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `1 ≤ 2 * (m₀ : ℝ)`, then `forwardTransportForm hm u z` expands as the sum `∑ a : Option
SecondIndex, ∑ i : Fin 3, forwardTransportPair hm a i u ((realForwardEnergyEquiv 0 m₀ k).symm z)`.
-/
private theorem forwardTransportForm_apply {m₀ : ℝ≥0} {k : ℝ} (hm : 1 ≤ 2 * (m₀ : ℝ))
    (u : ForwardTrialSpace m₀ k) (z : forwardEnergySubmodule 0 m₀ k) :
    forwardTransportForm hm u z = ∑ a : Option SecondIndex, ∑ i : Fin 3,
      forwardTransportPair hm a i u ((realForwardEnergyEquiv 0 m₀ k).symm z) := by
  change (∑ a : Option SecondIndex, ∑ i : Fin 3, forwardTransportPair hm a i) u
    ((realForwardEnergyEquiv 0 m₀ k).symm z) = _
  simp only [sum_apply]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The bounded forward transport form has zero diagonal. Its Fourier multiplier
is imaginary in each component, including the two-derivative spatial tests. -/
theorem forwardTransportForm_diagonal {s γ k : ℝ} {m₀ : ℝ≥0} (hm : 1 ≤ 2 * (m₀ : ℝ))
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (u : ForwardTrialSpace m₀ k) :
    forwardTransportForm hm u
      (forwardDissipationToEnergy m₀ k hs hγ (forwardTrialToDissipation m₀ k hs₁ hγ₁ u)) = 0 := by
  let f := forwardTrialToViscous m₀ k u
  let h₁ : k ≤ k + γ / 2 := le_add_of_nonneg_right (by positivity)
  let h₂ : k + γ / 2 ≤ k + 3 * (m₀ : ℝ) := add_le_add (le_refl k) hγ₁
  let z := forwardRealInclusion (hs.trans hs₁) (h₁.trans h₂) f
  let E := realForwardEnergyEquiv 0 m₀ k
  have he : forwardRealInclusion hs h₁ (forwardRealInclusion hs₁ h₂ f) = z :=
    Subtype.ext (WeightedJet.inclusion_comp_apply hs hs₁ h₁ h₂ f.val)
  have hE : forwardDissipationToEnergy m₀ k hs hγ (forwardTrialToDissipation m₀ k hs₁ hγ₁ u) =
      E z := congrArg E he
  have hSum := forwardTransportForm_apply hm u (E z)
  have hz : E.symm (E z) = z := E.symm_apply_apply z
  have h₀ : ∀ (a : Option SecondIndex) (i : Fin 3), forwardTransportPair hm a i u z = 0 :=
    fun a i => forwardTransportPair_self_eq_zero hm a i u
  have hSum' := congrArg (fun y => ∑ a : Option SecondIndex, ∑ i : Fin 3,
    forwardTransportPair hm a i u y) hz
  exact (congrArg (forwardTransportForm hm u) hE).trans
    (hSum.trans (hSum'.trans (by simp only [h₀, Finset.sum_const_zero])))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The forward transport pairing on a finite test is the sum of the real transport moments over
spatial modes and coordinate directions. -/
private theorem forwardTransportPair_eq_moments {m₀ : ℝ≥0} {k : ℝ}
    (hm : 1 ≤ 2 * (m₀ : ℝ)) (a : Option SecondIndex) (i : Fin 3)
    (u : ForwardTrialSpace m₀ k) (g : Y[m₀, k]) (D : Finset (Fin 3 → ℤ))
    (φ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ))
    (hφ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k u).val φ)
    (hD : ∀ n ∉ D, φ n = 0) :
    forwardTransportPair hm a i u g = ∑ n ∈ D,
      (g.val.moment n ((-2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) •
        FourierSchwartz.coordMul i 0 (adjointComponentTest m₀ k (a.map Sum.inr) n (φ n)))).re := by
  let f := (forwardTrialToViscous m₀ k u).val
  have htop (n : Fin 3 → ℤ) :
      phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) none) n (f.component none) =
        WeightedBesselPotentialSpace.ofSchwartz (φ n) :=
    WeightedBesselPotentialSpace.toDistribution_injective
      ((hφ n).trans (WeightedBesselPotentialSpace.toDistribution_ofSchwartz _).symm)
  cases a with
  | none =>
    let b : SpatialDerivative := some (.inl i)
    let p := derivativeWeight m₀ (k + 3 * m₀) b
    let hgap : 1 ≤ p - derivativeWeight m₀ k none := by
      simp only [p, b, derivativeWeight, SpatialDerivative.order, Nat.cast_one,
        Nat.cast_zero, mul_zero, sub_zero, mul_one]
      linarith
    have hx (n : Fin 3 → ℤ) : phaseFourierCoeff 1 p n (f.component b) =
        WeightedBesselPotentialSpace.ofSchwartz (b.symbol n •
          SpatialDerivative.symbol none n • φ n) := by
      rw [SpatialDerivative.symbol, one_smul]
      exact phaseFourierCoeff_ofSchwartz_derivative f b n (φ n) (htop n)
    exact forward_transport_pair_eq_moments g.val none i hgap (f.component b) D φ hD hx
  | some a =>
    let b : SpatialDerivative := some (.inr a)
    let p := derivativeWeight m₀ (k + 3 * m₀) b
    let hgap : 1 ≤ p - derivativeWeight m₀ k b := by
      simp only [p, b, derivativeWeight, SpatialDerivative.order, Nat.cast_ofNat]
      linarith [m₀.property]
    have hx (n : Fin 3 → ℤ) :
        phaseFourierCoeff 1 p n ((WithLp.ofLp u.val).2 (a, i)) =
          WeightedBesselPotentialSpace.ofSchwartz
            (SpatialDerivative.symbol (some (.inl i)) n • b.symbol n • φ n) := by
      have h := phaseFourierCoeff_ofSchwartz_derivative f b n (φ n) (htop n)
      dsimp only [p, b]
      rw [forwardTrial_spatial_coeff u a i n, h]
      apply WeightedBesselPotentialSpace.toDistribution_injective
      rw [WeightedBesselPotentialSpace.toDistribution_smul,
        WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
        WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
      simp only [map_smul, b]
    exact forward_transport_pair_eq_moments g.val b i hgap ((WithLp.ofLp u.val).2 (a, i))
      D φ hD hx

set_option maxHeartbeats 925000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Testing the forward transport form gives the physical moment with the
transport transposed to the smooth velocity test. -/
theorem forwardTransportForm_eq_moments {s γ k : ℝ} {m₀ : ℝ≥0}
    (hm : 1 ≤ 2 * (m₀ : ℝ)) (hs : 0 ≤ s) (hγ : 0 ≤ γ)
    (u : WeightedJet.realSubmodule s m₀ (k + γ / 2)) (v : ForwardTrialSpace m₀ k)
    (D : Finset (Fin 3 → ℤ)) (φ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ))
    (hφ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val φ)
    (hD : ∀ n ∉ D, φ n = 0) :
    let g := (forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith) u).val
    forwardTransportForm hm v (forwardDissipationToEnergy m₀ k hs hγ u) =
      ∑ n ∈ D, (g.moment n (transportTest n (weightedAdjointModeTest m₀ k n (φ n)))).re := by
  intro g
  let g₀ := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith) u
  let E := realForwardEnergyEquiv 0 m₀ k
  change forwardTransportForm hm v (E g₀) = _
  rw [forwardTransportForm_apply, E.symm_apply_apply]
  simp only [forwardTransportPair_eq_moments hm _ _ v g₀ D φ hφ hD]
  simp_rw [Finset.sum_comm (t := D)]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  change _ = (g₀.val.moment n (transportTest n (weightedAdjointModeTest m₀ k n (φ n)))).re
  let M := (phaseFourierCoeff 0 (derivativeWeight m₀ k none) n
    (g₀.val.component none)).toDistribution
  change _ = (M (transportTest n (weightedAdjointModeTest m₀ k n (φ n)))).re
  rw [Fintype.sum_option, Finset.sum_comm (s := (Finset.univ : Finset SecondIndex))]
  simp only [transportTest, weightedAdjointModeTest, FourierSchwartz.coordMul, map_sum, map_add,
    smul_add, Finset.smul_sum, Complex.add_re, Complex.re_sum, Finset.sum_add_distrib,
    Option.map_none, Option.map_some]
  rfl

end KineticTheory.Boltzmann.AMSY
