import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseTransport

/-! # Identification of the phase-space energy tests with physical moments -/

open Filter MeasureTheory PDEResLib
open scoped InnerProductSpace NNReal ENNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)
/-- Volume measure on the position space. -/
local notation "ν" => (volume : Measure Position)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

/-- If `0 ≤ s` and `w ≤ r`, then for almost every `x : Position` with respect to `ν`, for almost
every `v : V` with respect to `volume`, `(phaseSignGelfandBetween ν hs hr).ι (phaseEnergyTest s r
n c φ) x v` equals `(c * UnitAddTorus.mFourier n x).re * (bracket v ^ w * φ v)`. -/
theorem ae_phaseSignGelfand_phaseEnergyTest {s w r : ℝ} (hs : 0 ≤ s) (hr : w ≤ r)
    (n : Λ) (c : ℂ) (φ : S) :
    ∀ᵐ x : Position ∂ν, ∀ᵐ v : V ∂volume,
      (phaseSignGelfandBetween ν hs hr).ι (phaseEnergyTest s r n c φ) x v =
        (c * UnitAddTorus.mFourier n x).re * (bracket v ^ w * φ v) := by
  let I := realVelocityInclusion (s := s) le_rfl hr
  let P := velocitySignPivot s w hs
  let A := P.comp I
  let U := phaseEnergyTest s r n c φ
  filter_upwards [A.coeFn_compLpL U, ae_phaseEnergyTest s r n c φ] with x h₁ h₂
  change ∀ᵐ v ∂volume, (A.compLpL 2 ν U x) v = _
  rw [h₁, h₂, map_smul]
  have hA : A (J s r φ) = P (J s w φ) := congrArg P (realVelocityInclusion_of_schwartz _ _ φ)
  rw [hA]
  filter_upwards [Lp.coeFn_smul (c * UnitAddTorus.mFourier n x).re (P (J s w φ)),
    ae_velocitySignPivot_of_schwartz hs φ] with v h₃ h₄
  rw [h₃, Pi.smul_apply, smul_eq_mul, h₄]

set_option maxHeartbeats 620000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `(fun x : Position => UnitAddTorus.mFourier (-n) x * ∫ v, ψ v * velocityRepresentative
(f.component a x) v)` is integrable. -/
private theorem integrable_spatial_test_moment {m₀ : ℝ≥0} {k : ℝ} (f : WeightedJet 0 m₀ k)
    (a : SpatialDerivative) (n : Λ) (ψ : 𝓢(V, ℂ)) :
    Integrable (fun x : Position => UnitAddTorus.mFourier (-n) x *
      ∫ v, ψ v * velocityRepresentative (f.component a x) v) := by
  let u := f.testComponent a ψ
  have hu : Integrable (u : Position → ℂ) := (Lp.memLp u).integrable one_le_two
  have hφ : MemLp (UnitAddTorus.mFourier (-n)) ⊤ ν := memLp_top_of_bound
    (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => ((UnitAddTorus.mFourier (-n)).norm_coe_le_norm x).trans
      UnitAddTorus.mFourier_norm.le)
  refine (hu.mul_of_top_right hφ).congr ?_
  filter_upwards [f.coeFn_testComponent a ψ] with x hx
  rw [Pi.mul_apply, show u x = _ from hx, toDistribution_apply_eq_integral_velocityRepresentative]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Pairing with a phase energy test extracts the real part of the selected Fourier component
moment with its conjugate amplitude. -/
private theorem inner_phaseEnergyTest_eq_componentMoment {m₀ : ℝ≥0} {s k w r : ℝ}
    (hs : 0 ≤ s) (hr : w ≤ r)
    (f : WeightedJet 0 m₀ k) (hf : f.IsReal) (a : SpatialDerivative)
    (U : Lp L 2 ν) (q : V → ℝ)
    (hU : ∀ᵐ x : Position ∂ν, ∀ᵐ v : V ∂volume,
      U x v = bracket v ^ w * (q v * (velocityRepresentative (f.component a x) v).re))
    (n : Λ) (c : ℂ) (φ : S) (ψ : 𝓢(V, ℂ))
    (hφ : ∀ v, ψ v = ((bracket v ^ w * (bracket v ^ w * φ v) * q v : ℝ) : ℂ)) :
    ⟪U, (phaseSignGelfandBetween ν hs hr).ι (phaseEnergyTest s r n c φ)⟫_ℝ =
      ((star c) * UnitAddTorus.mFourierCoeff (⇑(f.testComponent a ψ)) n).re := by
  let Z := (phaseSignGelfandBetween ν hs hr).ι (phaseEnergyTest s r n c φ)
  have hInt := (integrable_spatial_test_moment f a n ψ).const_mul (star c)
  have hCoeff : UnitAddTorus.mFourierCoeff (⇑(f.testComponent a ψ)) n =
      ∫ x : Position, UnitAddTorus.mFourier (-n) x *
        ∫ v, ψ v * velocityRepresentative (f.component a x) v := by
    unfold UnitAddTorus.mFourierCoeff
    apply integral_congr_ae
    filter_upwards [f.coeFn_testComponent a ψ] with x hx
    rw [smul_eq_mul, hx, toDistribution_apply_eq_integral_velocityRepresentative]
  change ⟪U, Z⟫_ℝ = _
  rw [L2.inner_def, hCoeff, ← integral_const_mul,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hInt]
  apply integral_congr_ae
  filter_upwards [hU,
    ae_phaseSignGelfand_phaseEnergyTest hs hr n c φ, hf a] with x hu hz hf'
  have him := ae_velocityRepresentative_im_eq_zero (f.component a x) hf'
  let kₓ := (c * UnitAddTorus.mFourier n x).re
  have hkₓ : ((star c) * UnitAddTorus.mFourier (-n) x).re = kₓ := by
    rw [UnitAddTorus.mFourier_neg]
    change ((starRingEnd ℂ) c * (starRingEnd ℂ) (UnitAddTorus.mFourier n x)).re = kₓ
    rw [← map_mul, Complex.conj_re]
  have hv : (fun v => ψ v * velocityRepresentative (f.component a x) v) =ᵐ[volume]
      fun v => Complex.ofReal (bracket v ^ w * (bracket v ^ w * φ v) *
        (velocityRepresentative (f.component a x) v).re * q v) := by
    filter_upwards [him] with v hh
    have he : velocityRepresentative (f.component a x) v =
        ((velocityRepresentative (f.component a x) v).re : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using hh)
    rw [hφ, he, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    ring
  rw [L2.inner_def, ← mul_assoc, integral_congr_ae hv, integral_complex_ofReal, Complex.reCLM_apply,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hkₓ]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu, hz] with v huv hzv
  rw [RCLike.inner_apply]
  change Z x v * U x v = _
  change U x v = _ at huv
  change Z x v = _ at hzv
  rw [huv, hzv]
  unfold kₓ
  ring

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The lower energy tested with a real Fourier–Schwartz product is the
real part of the original weighted Fourier moment. -/
theorem lowerRealPhasePivot_inner_test {m₀ : ℝ≥0} {s k w r : ℝ} (hs : 0 ≤ s) (hr : w ≤ r)
    (hw : w ≤ derivativeWeight m₀ k none) (f : WeightedJet 0 m₀ k) (hf : f.IsReal)
    (n : Λ) (c : ℂ) (φ : S) :
    ⟪lowerRealPhasePivot hw f, (phaseSignGelfandBetween ν hs hr).ι
      (phaseEnergyTest s r n c φ)⟫_ℝ =
      ((star c) * f.moment n (cS (weightedSchwartzCLM w (weightedSchwartzCLM w φ)))).re := by
  let ψ := cS (weightedSchwartzCLM w (weightedSchwartzCLM w φ))
  have hφ (v : V) : ψ v = ((bracket v ^ w * (bracket v ^ w * φ v) * 1 : ℝ) : ℂ) := by
    simp only [ψ, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, weightedSchwartzCLM_apply,
      mul_one]
  have hU : ∀ᵐ x : Position ∂ν, ∀ᵐ v : V ∂volume,
      lowerRealPhasePivot hw f x v =
        bracket v ^ w * (1 * (velocityRepresentative (f.component none x) v).re) := by
    simpa only [one_mul, WeightedJet.perturbation] using ae_lowerRealPhasePivot hw f hf
  have he := inner_phaseEnergyTest_eq_componentMoment (s := s) (w := w) (r := r)
    hs hr f hf none (lowerRealPhasePivot hw f) (fun _ => 1) hU n c φ ψ hφ
  have hm : UnitAddTorus.mFourierCoeff (⇑(f.testComponent none ψ)) n = f.moment n ψ :=
    coefficient_testComponent f none n ψ
  exact he.trans (congrArg (fun z : ℂ => (star c * z).re) hm)

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The physical transport term and the transport transposed to a smooth
Fourier test have opposite signs in the energy identity. -/
theorem phaseTransport_inner_test {m₀ : ℝ≥0} {s k w r : ℝ} (hs : 0 ≤ s) (hr : w ≤ r)
    (h : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i)))
    (f : WeightedJet 0 m₀ k) (hf : f.IsReal) (n : Λ) (c : ℂ) (φ : S) :
    ⟪phaseTransport m₀ k w h f, (phaseSignGelfandBetween ν hs hr).ι
      (phaseEnergyTest s r n c φ)⟫_ℝ =
      -((star c) * f.moment n
        (transportTest n (cS (weightedSchwartzCLM w (weightedSchwartzCLM w φ))))).re := by
  let ψ := cS (weightedSchwartzCLM w (weightedSchwartzCLM w φ))
  let U (i : Fin 3) := (realVelocityCoordinateL2 w i).compLpL 2 ν
    (lowerRealPhaseComponent (some (.inl i)) (h i) f)
  let Z := (phaseSignGelfandBetween ν hs hr).ι (phaseEnergyTest s r n c φ)
  have hpair (i : Fin 3) :
      ⟪U i, Z⟫_ℝ =
        ((star c) * (2 * Real.pi * Complex.I * (n i : ℂ) *
          f.moment n (FourierSchwartz.coordMul i 0 ψ))).re := by
    let ψᵢ := FourierSchwartz.coordMul i 0 ψ
    have hφ (v : V) : ψᵢ v = ((bracket v ^ w * (bracket v ^ w * φ v) * v i : ℝ) : ℂ) := by
      simp only [ψᵢ, FourierSchwartz.coordMul_apply, WithLp.ofLp_zero, Pi.zero_apply, sub_zero, ψ,
        SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, weightedSchwartzCLM_apply,
        Complex.ofReal_mul]
      ring
    have he := inner_phaseEnergyTest_eq_componentMoment hs hr f hf (some (.inl i)) (U i)
      (fun v => v i) (ae_phaseTransport_coordinate hf i (h i)) n c φ ψᵢ hφ
    rw [f.mFourierCoeff_testComponent, coefficient_testComponent] at he
    simpa only [SpatialDerivative.symbol, WeightedJet.moment] using he
  change ⟪phaseTransport m₀ k w h f, Z⟫_ℝ = -((star c) * f.moment n (transportTest n ψ)).re
  rw [show phaseTransport m₀ k w h f = ∑ i, U i by
    simp only [phaseTransport, sum_apply, ContinuousLinearMap.comp_apply, U],
    sum_inner]
  simp only [hpair, transportTest, WeightedJet.moment, map_sum, map_smul,
    smul_eq_mul, Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.neg_re]
  congr 1
  ring

end KineticTheory.Boltzmann.AMSY
