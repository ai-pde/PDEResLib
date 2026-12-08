import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.PhaseCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PhaseSobolevProduct
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.NonNegativity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollisionJetExtension

/-! # The mixed collision forcing for the polynomial summand -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The linear embedding of real Schwartz tests into a weighted Bessel potential space. -/
local notation "N" => WeightedBesselPotentialSpace.ofRealSchwartzₗ
/-- Multiplication of Schwartz functions by a bracket weight as a continuous linear map. -/
local notation "W" => weightedSchwartzCLM

/-- `W a (W b h)` equals `W (a + b) h`. -/
private theorem weightedSchwartz_sum_exponent (a b : ℝ) (h : S) :
    W a (W b h) = W (a + b) h := by
  ext v
  rw [weightedSchwartzCLM_apply, weightedSchwartzCLM_apply, weightedSchwartzCLM_apply,
    Real.rpow_add (bracket_pos v), mul_assoc]

set_option synthInstance.maxHeartbeats 150000 in
/-- The norm of `N s b (W d h)` equals the norm of `N s (b + d) h`. -/
private theorem norm_weightedSchwartz_shift_real (s b d : ℝ) (h : S) :
    ‖N s b (W d h)‖ = ‖N s (b + d) h‖ := by
  rw [WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ,
    WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ]
  rw [← (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s b 2).norm_map,
    ← (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s (b + d) 2).norm_map]
  change ‖WeightedBesselPotentialSpace.toBessel
    (WeightedBesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM (W d h)) :
      WeightedBesselPotentialSpace V ℂ s b 2)‖ =
      ‖WeightedBesselPotentialSpace.toBessel
        (WeightedBesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM h) :
          WeightedBesselPotentialSpace V ℂ s (b + d) 2)‖
  rw [WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  congr 2
  ext v
  simp only [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
    SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, bracketWeight_eq, smul_eq_mul,
    weightedSchwartzCLM_apply, Complex.ofReal_mul]
  rw [Real.rpow_add (bracket_pos v), Complex.ofReal_mul, mul_assoc]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The viscous source of (S1) accepts the polynomial energy in the first
slot. A downward shift of the velocity weight in the existing mixed
estimate places the compensating weight in the test slot. -/
theorem exists_real_polynomialSource_schwartz_bound {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w - γ / 2) :
    ∃ C ≥ (0 : ℝ), ∀ f g h : S,
      ‖weakCollision K f g ((W w (W w h)).postcompCLM Complex.ofRealCLM)‖ ≤
        C * ‖N 0 w f‖ * ‖N s (w + 2 * s) g‖ * ‖N s (w + γ) h‖ := by
  let b := w - γ / 2
  have hb : b + γ / 2 = w := by dsimp only [b]; ring
  obtain ⟨Q⟩ := exists_weightedCollision_real_weightedL2_extension hK hfwd hk hkin
    hs₀ hs hγ hγ₁ hw
  let X := ↥(WeightedBesselPotentialSpace.realSubmodule V 0 (b + γ / 2))
  let Y := ↥(WeightedBesselPotentialSpace.realSubmodule V s (b + γ / 2 + 2 * s))
  let Z := ↥(WeightedBesselPotentialSpace.realSubmodule V s (b + γ / 2))
  let A := Z →L[ℝ] ℂ
  letI : NormedAddCommGroup A := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ A := ContinuousLinearMap.toNormedSpace
  let B₀ := Y →L[ℝ] A
  letI : NormedAddCommGroup B₀ := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ B₀ := ContinuousLinearMap.toNormedSpace
  let L : X →L[ℝ] B₀ := Q.pairing
  refine ⟨‖L‖, norm_nonneg L, fun f g h => ?_⟩
  have he : W b (W b (W γ h)) = W w (W w h) := by
    rw [weightedSchwartz_sum_exponent b b, weightedSchwartz_sum_exponent (b + b) γ,
      weightedSchwartz_sum_exponent w w, show b + b + γ = w + w by dsimp only [b]; ring]
  let F := N 0 (b + γ / 2) f
  let G := N s (b + γ / 2 + 2 * s) g
  let V₀ := N s (b + γ / 2) (W γ h)
  have hh : ‖L F G V₀‖ ≤ ‖L‖ * ‖F‖ * ‖G‖ * ‖V₀‖ := by
    calc
      _ ≤ ‖L F G‖ * ‖V₀‖ := (L F G).le_opNorm V₀
      _ ≤ (‖L F‖ * ‖G‖) * ‖V₀‖ :=
        mul_le_mul_of_nonneg_right ((L F).le_opNorm G) (norm_nonneg V₀)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (L.le_opNorm F) (norm_nonneg G)) (norm_nonneg V₀)
  dsimp only [L, F, G, V₀] at hh
  rw [Q.agrees, he, norm_weightedSchwartz_shift_real] at hh
  have h₁ := congrArg (fun x : ℝ => ‖N 0 x f‖) hb
  have h₂ := congrArg (fun x : ℝ => ‖N s (x + 2 * s) g‖) hb
  have h₃ := congrArg (fun x : ℝ => ‖N s (x + γ) h‖) hb
  rw [h₁, h₂, h₃] at hh
  exact hh


set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real velocity pairing for (S1) extends to the polynomial energy
in the first slot and Sobolev order (s) in the two other slots. -/
theorem exists_real_polynomialSource_extension {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w - γ / 2) :
    ∃ Q : WeightedBesselPotentialSpace.realSubmodule V 0 w →L[ℝ]
        WeightedBesselPotentialSpace.realSubmodule V s (w + 2 * s) →L[ℝ]
        WeightedBesselPotentialSpace.realSubmodule V s (w + γ) →L[ℝ] ℂ,
      ∀ f g h : S, Q (N 0 w f) (N s (w + 2 * s) g) (N s (w + γ) h) =
        weakCollision K f g ((W w (W w h)).postcompCLM Complex.ofRealCLM) := by
  have hw₀ : 0 ≤ w := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨C, hC, hNorm⟩ :=
    exists_real_polynomialSource_schwartz_bound hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  obtain ⟨P, hP⟩ := exists_weighted_schwartzCollision_trilinear hK hfwd hs₀ hs hγ hw₀ hkin
  have hB (f g h : S) : ‖P f g h‖ ≤ C * ‖N 0 w f‖ * ‖N s (w + 2 * s) g‖ * ‖N s (w + γ) h‖ :=
    (congrArg norm (hP f g h)).symm ▸ hNorm f g h
  let hd := WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (E := V)
  obtain ⟨Q, _, hQ⟩ := exists_extend_trilinear_of_bound P (N 0 w) (N s (w + 2 * s)) (N s (w + γ))
    (hd 0 w) (hd s (w + 2 * s)) (hd s (w + γ)) hC hB
  exact ⟨Q, fun f g h => (hQ f g h).trans (hP f g h)⟩


/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- Complex Schwartz functions on `V`. -/
local notation "Sℂ" => 𝓢(V, ℂ)
/-- Local notation for `‖(WeightedBesselPotentialSpace.ofSchwartz f : H s k 2)‖`. -/
local notation "Nℂ[" s "," k "," f "]" => ‖(WeightedBesselPotentialSpace.ofSchwartz f : H s k 2)‖

/-- The real part of the Schwartz test for index zero and its imaginary part otherwise. -/
private def polynomialSource_realComponent (i : Fin 2) (f : Sℂ) : S :=
  if i = 0 then SchwartzMap.postcompCLM Complex.reCLM f
  else SchwartzMap.postcompCLM Complex.imCLM f

/-- The norm of `N s w (polynomialSource_realComponent i f)` is bounded above by `Nℂ[s,w,f]`. -/
private theorem norm_polynomialSource_realComponent_le (s w : ℝ) (f : Sℂ) (i : Fin 2) :
    ‖N s w (polynomialSource_realComponent i f)‖ ≤ Nℂ[s,w,f] := by
  rw [WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ]
  by_cases h : i = 0
  · simpa only [polynomialSource_realComponent, if_pos h] using
      (norm_ofSchwartz_real_imag_le s w f).1
  · simpa only [polynomialSource_realComponent, if_neg h] using
      (norm_ofSchwartz_real_imag_le s w f).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The mixed source bound for the complex Fourier coefficients of (S1). -/
theorem exists_norm_polynomialSource_fourier_le {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w - γ / 2) :
    ∃ C ≥ (0 : ℝ), ∀ f g h : Sℂ, ‖weightedCollisionFourierTest K w f g h‖ ≤
      C * Nℂ[0,w,f] * Nℂ[s,w + 2 * s,g] * Nℂ[s,w + γ,h] := by
  obtain ⟨C, hC, hB⟩ := exists_real_polynomialSource_schwartz_bound
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  refine ⟨8 * C, by positivity, fun f g h => ?_⟩
  let A := C * Nℂ[0,w,f] * Nℂ[s,w + 2 * s,g] * Nℂ[s,w + γ,h]
  let F := polynomialSource_realComponent
  let J (i j l : Fin 2) := (Complex.I ^ (i.val + j.val) * (-Complex.I) ^ l.val) *
    weakCollision K (F i f) (F j g) ((W w (W w (F l h))).postcompCLM Complex.ofRealCLM)
  have hJ (i j l : Fin 2) : ‖J i j l‖ ≤ A := by
    dsimp only [J]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_I,
      one_pow, one_pow, one_mul, one_mul]
    refine (hB (F i f) (F j g) (F l h)).trans ?_
    unfold A F
    gcongr
    · exact norm_polynomialSource_realComponent_le 0 w f i
    · exact norm_polynomialSource_realComponent_le s (w + 2 * s) g j
    · exact norm_polynomialSource_realComponent_le s (w + γ) h l
  change ‖∑ i, ∑ j, ∑ l, J i j l‖ ≤ _
  calc
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, A :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hJ i j l)))
    _ = _ := by simp only [Fin.sum_univ_two, A]; ring


/-- The real-linear inclusion of complex Schwartz functions into the weighted velocity Sobolev
space. -/
private def polynomialSourceSchwartzLinear (s w : ℝ) : Sℂ →ₗ[ℝ] H s w 2 where
  toFun := WeightedBesselPotentialSpace.ofSchwartz
  map_add' x y := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simp only [WeightedBesselPotentialSpace.toDistribution_add,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_add]
  map_smul' r x := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simp only [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      RCLike.real_smul_eq_coe_smul (K := ℂ), WeightedBesselPotentialSpace.toDistribution_smul,
      RingHom.id_apply, map_smul]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The velocity source form used for the spatial Fourier sum of (S1). -/
theorem exists_polynomialSource_fourier_extension {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w - γ / 2) :
    ∃ Q : H 0 w 2 →L[ℝ] H s (w + 2 * s) 2 →L[ℝ] H s (w + γ) 2 →L[ℝ] ℂ,
      ∀ f g h : Sℂ, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w f g h := by
  have hw₀ : 0 ≤ w := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨C, hC, hBound⟩ := exists_norm_polynomialSource_fourier_le
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  obtain ⟨P, hP⟩ := exists_weightedCollisionFourierTest_trilinear hK hfwd hs₀ hs hγ hw₀ hkin
  let L := polynomialSourceSchwartzLinear
  have hL (s w : ℝ) : DenseRange (L s w) :=
    WeightedBesselPotentialSpace.denseRange_ofSchwartz ENNReal.ofNat_ne_top
  have h (f g h : Sℂ) :
      ‖P f g h‖ ≤ C * ‖L 0 w f‖ * ‖L s (w + 2 * s) g‖ * ‖L s (w + γ) h‖ :=
    (congrArg norm (hP f g h)).symm ▸ hBound f g h
  obtain ⟨Q, _, hQ⟩ := exists_extend_trilinear_of_bound P (L 0 w) (L s (w + 2 * s)) (L s (w + γ))
    (hL 0 w) (hL s (w + 2 * s)) (hL s (w + γ)) hC h
  exact ⟨Q, fun f g h => (hQ f g h).trans (hP f g h)⟩


/-- The partner Fourier coefficient at the weight required by the polynomial source form. -/
private def polynomialSource_partnerCoeff {m₀ : ℝ≥0} {s w : ℝ}
    (g : WeightedJet s m₀ (w + 2 * m₀)) (n : Fin 3 → ℤ) : H s w 2 :=
  let h : interpolatedJetWeight m₀ (w + 2 * m₀) 0 = w := by
    rw [interpolatedJetWeight_eq]
    ring
  h ▸ g.interpolatedDerivativeCoeff (θ := 0) (by norm_num) none n

/-- If `w = z`, then the norm of `(h ▸ v : H s z 2)` equals the norm of `v`. -/
private theorem norm_polynomialSource_cast {s w z : ℝ} (h : w = z) (v : H s w 2) :
    ‖(h ▸ v : H s z 2)‖ = ‖v‖ := by
  subst z
  rfl

/-- The norm of the polynomial source partner coefficient equals that of the zeroth interpolated
coefficient at the same mode. -/
private theorem norm_polynomialSource_partnerCoeff {m₀ : ℝ≥0} {s w : ℝ}
    (g : WeightedJet s m₀ (w + 2 * m₀)) (n : Fin 3 → ℤ) :
    ‖polynomialSource_partnerCoeff g n‖ =
      ‖g.interpolatedDerivativeCoeff (θ := 0) (by norm_num) none n‖ := by
  unfold polynomialSource_partnerCoeff
  exact norm_polynomialSource_cast _ _

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The top derivative of the frozen factor in (S1) uses its phase-space
L² norm. The undifferentiated Gaussian factor supplies the spatial
regularity needed to sum the collision modes. -/
theorem exists_polynomialSource_topFourier_sum_le {m₀ : ℝ≥0} {s γ w C : ℝ}
    (Q : H 0 w 2 →L[ℝ] H s (w + 2 * s) 2 →L[ℝ] H s (w + γ) 2 →L[ℝ] ℂ)
    (hC : 0 ≤ C) (hQ : ∀ f g h, ‖Q f g h‖ ≤ C * ‖f‖ * ‖g‖ * ‖h‖) :
    ∃ D ≥ (0 : ℝ), ∀ (f : PhaseL2 0 w) (g : WeightedJet s m₀ (w + 2 * s + 2 * m₀))
      (h : PhaseL2 s (w + γ)),
      let A (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) := Q (phaseFourierCoeff 0 w p.1 f)
        (polynomialSource_partnerCoeff g p.2) (phaseFourierCoeff s (w + γ) (p.1 + p.2) h)
      Summable A ∧ ‖∑' p, A p‖ ≤ D * ‖f‖ * ‖g‖ * ‖h‖ := by
  obtain ⟨D, hD, hSum⟩ := exists_tsum_top_contraction_profiles_le
    (m₀ := m₀) (s₁ := 0) (s₂ := s) (s₃ := s) (w₁ := w)
    (k₂ := w + 2 * s + 2 * m₀) (w₃ := w + γ) (θ := 0) le_rfl (by norm_num)
  refine ⟨C * D, mul_nonneg hC hD, fun f g h => ?_⟩
  intro A
  let P (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) := ‖phaseFourierCoeff 0 w p.1 f‖ *
    ‖g.interpolatedDerivativeCoeff (θ := 0) (by norm_num) none p.2‖ *
    ‖phaseFourierCoeff s (w + γ) (p.1 + p.2) h‖
  have hp : Summable P ∧ ∑' p, P p ≤ D * ‖f‖ * ‖g‖ * ‖h‖ := hSum f g h
  have hA (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : ‖A p‖ ≤ C * P p := by
    have hb := hQ (phaseFourierCoeff 0 w p.1 f) (polynomialSource_partnerCoeff g p.2)
      (phaseFourierCoeff s (w + γ) (p.1 + p.2) h)
    refine hb.trans_eq ?_
    rw [norm_polynomialSource_partnerCoeff]
    dsimp only [P]
    ring
  have hAn : Summable (fun p => ‖A p‖) :=
    (hp.1.mul_left C).of_nonneg_of_le (fun p => norm_nonneg _) hA
  refine ⟨hAn.of_norm, (norm_tsum_le_tsum_norm hAn).trans ?_⟩
  calc
    _ ≤ ∑' p, C * P p := hAn.tsum_le_tsum hA (hp.1.mul_left C)
    _ = C * ∑' p, P p := tsum_mul_left
    _ ≤ C * (D * ‖f‖ * ‖g‖ * ‖h‖) := mul_le_mul_of_nonneg_left hp.2 hC
    _ = _ := by ring


set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The top derivative hitting the polynomial factor gives a bounded
Fourier test functional on the viscous phase, after velocity inclusion. -/
theorem exists_polynomialSource_topFourier_functional {m₀ : ℝ≥0} {s γ w C : ℝ}
    (Q : H 0 w 2 →L[ℝ] H s (w + 2 * s) 2 →L[ℝ] H s (w + γ) 2 →L[ℝ] ℂ)
    (hC : 0 ≤ C) (hQ : ∀ f g h, ‖Q f g h‖ ≤ C * ‖f‖ * ‖g‖ * ‖h‖) :
    ∃ D ≥ (0 : ℝ), ∀ (f : PhaseL2 0 w) (g : WeightedJet s m₀ (w + 2 * s + 2 * m₀)),
      ∃ P : PhaseL2 s (w + γ) →L[ℝ] ℂ, ‖P‖ ≤ D * ‖f‖ * ‖g‖ ∧
        ∀ h, P h = ∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ), Q (phaseFourierCoeff 0 w p.1 f)
          (polynomialSource_partnerCoeff g p.2) (phaseFourierCoeff s (w + γ) (p.1 + p.2) h) := by
  obtain ⟨D, hD, hB⟩ := exists_polynomialSource_topFourier_sum_le (m₀ := m₀) Q hC hQ
  refine ⟨D, hD, fun f g => ?_⟩
  let V₀ := PhaseL2 s (w + γ)
  let M := (Fin 3 → ℤ) × (Fin 3 → ℤ)
  let A (p : M) : V₀ →L[ℝ] ℂ :=
    (Q (phaseFourierCoeff 0 w p.1 f) (polynomialSource_partnerCoeff g p.2)).comp
      ((phaseFourierCoeff s (w + γ) (p.1 + p.2)).restrictScalars ℝ)
  have hSum (h : V₀) : Summable (fun p => A p h) := (hB f g h).1
  let L : V₀ →ₗ[ℝ] ℂ :=
    { toFun := fun h => ∑' p, A p h
      map_add' := fun x y => by
        change (∑' p, A p (x + y)) = (∑' p, A p x) + ∑' p, A p y
        simp only [map_add]
        exact (hSum x).tsum_add (hSum y)
      map_smul' := fun r x => by
        change (∑' p, A p (r • x)) = r • ∑' p, A p x
        simp only [map_smul]
        exact Summable.tsum_const_smul r (hSum x) }
  let P := L.mkContinuous (D * ‖f‖ * ‖g‖) (fun h => (hB f g h).2)
  have hn : 0 ≤ D * ‖f‖ * ‖g‖ := mul_nonneg (mul_nonneg hD (norm_nonneg _)) (norm_nonneg _)
  exact ⟨P, L.mkContinuous_norm_le hn _, fun _ => rfl⟩


end KineticTheory.Boltzmann.AMSY
