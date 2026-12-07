import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.SpatialFormComponents
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.VelocityBackground
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointCollisionMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.RealAdjointModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.GraphCoefficients

/-! # Testing the bounded forward phase form in velocity -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V s w`. -/
local notation "R[" s "," w "]" => WeightedBesselPotentialSpace.realSubmodule V s w
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "ofS" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

/-- If `∀ v, (φ v).im = 0`, then `cS (SchwartzMap.postcompCLM Complex.reCLM φ)` equals `φ`. -/
private theorem ofReal_re_schwartz {φ : 𝓢(V, ℂ)} (hφ : ∀ v, (φ v).im = 0) :
    cS (SchwartzMap.postcompCLM Complex.reCLM φ) = φ := by
  ext v
  change ((φ v).re : ℂ) = φ v
  apply Complex.ext
  · exact Complex.ofReal_re _
  · exact (Complex.ofReal_im _).trans (hφ v).symm

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The Fourier-Schwartz test remains a real Schwartz function at almost every spatial point
after the continuous velocity inclusions. -/
theorem ae_forwardSquareComponent_ofSchwartz {s t k b : ℝ} {m₀ : ℝ≥0} (hst : t ≤ s)
    (a : SpatialDerivative) (hb : b ≤ derivativeWeight m₀ k a)
    (u : WeightedJet.realSubmodule s m₀ k) {F : (Fin 3 → ℤ) → 𝓢(V, ℂ)}
    (A : Finset (Fin 3 → ℤ)) (hF : HasSchwartzTopCoeffs u.val F) (hA : ∀ n ∉ A, F n = 0) :
    let ψ (x : Position) := finiteSchwartzField A (fun n => a.symbol n • F n) x
    ∀ᵐ x ∂μ, forwardSquareComponent hst a hb u x =
      ofS t b (SchwartzMap.postcompCLM Complex.reCLM (ψ x)) := by
  intro ψ
  filter_upwards [ae_forwardSquareComponent_distribution hst a hb u,
    u.val.ae_component_finiteSchwartzField a A hF hA,
    u.val.ae_real_finiteSchwartzField u.property a A hF hA] with x hx hu hψ
  apply Subtype.ext
  apply WeightedBesselPotentialSpace.toDistribution_injective
  have hψ' : cS (SchwartzMap.postcompCLM Complex.reCLM (ψ x)) = ψ x := ofReal_re_schwartz hψ
  change _ = (WeightedBesselPotentialSpace.ofSchwartz
    (cS (SchwartzMap.postcompCLM Complex.reCLM (ψ x))) :
      WeightedBesselPotentialSpace V ℂ t b 2).toDistribution
  rw [hψ', hx, hu, WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `t ≤ s`, `b ≤ k - 2 * (m₀ : ℝ)`, `F` represents the top spatial Fourier coefficients of
`u.val` by Schwartz functions, and `∀ n ∉ A, F n = 0`. Then for almost every `x` with respect to
`μ`, `forwardBoundedComponent hst hb u x` equals `ofS t b (SchwartzMap.postcompCLM Complex.reCLM
(finiteSchwartzField A F x))`. -/
theorem ae_forwardBoundedComponent_ofSchwartz {s t k b : ℝ} {m₀ : ℝ≥0} (hst : t ≤ s)
    (hb : b ≤ k - 2 * (m₀ : ℝ)) (u : WeightedJet.realSubmodule s m₀ k)
    {F : (Fin 3 → ℤ) → 𝓢(V, ℂ)} (A : Finset (Fin 3 → ℤ))
    (hF : HasSchwartzTopCoeffs u.val F) (hA : ∀ n ∉ A, F n = 0) :
    ∀ᵐ x ∂μ, forwardBoundedComponent hst hb u x =
      ofS t b (SchwartzMap.postcompCLM Complex.reCLM (finiteSchwartzField A F x)) := by
  filter_upwards [ae_forwardBoundedComponent_distribution hst hb u,
    u.val.ae_component_finiteSchwartzField none A hF hA,
    u.val.ae_real_finiteSchwartzField u.property none A hF hA] with x hx hu hψ
  simp only [SpatialDerivative.symbol, one_smul] at hu hψ
  apply Subtype.ext
  apply WeightedBesselPotentialSpace.toDistribution_injective
  change _ = (WeightedBesselPotentialSpace.ofSchwartz
    (cS (SchwartzMap.postcompCLM Complex.reCLM (finiteSchwartzField A F x))) :
      WeightedBesselPotentialSpace V ℂ t b 2).toDistribution
  rw [ofReal_re_schwartz hψ, hx, hu, WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz]

/-- The complex-linear inclusion of Schwartz velocity tests into the weighted Sobolev space. -/
private def forwardOfComplexSchwartz (s w : ℝ) :
    𝓢(V, ℂ) →ₗ[ℂ] WeightedBesselPotentialSpace V ℂ s w 2 where
  toFun := WeightedBesselPotentialSpace.ofSchwartz
  map_add' f g := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simp only [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      WeightedBesselPotentialSpace.toDistribution_add, map_add]
  map_smul' c φ := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simp only [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      WeightedBesselPotentialSpace.toDistribution_smul, map_smul]
    rfl

/-- `phaseFourierCoeff s w j (UnitAddTorus.mFourierModeLp n u)` equals `if n = j then u else 0`.
-/
private theorem forward_fourierCoeff_mode {s w : ℝ} (n j : Fin 3 → ℤ)
    (u : WeightedBesselPotentialSpace V ℂ s w 2) :
    phaseFourierCoeff s w j (UnitAddTorus.mFourierModeLp n u) = if n = j then u else 0 := by
  classical
  let E := UnitAddTorus.isHilbertSum_mFourierModeLp (d := Fin 3)
    (H := WeightedBesselPotentialSpace V ℂ s w 2)
  rw [← E.linearIsometryEquiv_symm_apply_single u]
  change E.linearIsometryEquiv (E.linearIsometryEquiv.symm (lp.single 2 n u)) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp only [lp.single_apply, Pi.single_apply, eq_comm]

/-- `(⇑(∑ n ∈ A, UnitAddTorus.mFourierModeLp n (c n))) =ᵐ[μ] fun x : Position => ∑ n` belongs to
`A, UnitAddTorus.mFourier n x • c n`. -/
private theorem ae_forward_fourierModeSum {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → E) :
    (⇑(∑ n ∈ A, UnitAddTorus.mFourierModeLp n (c n))) =ᵐ[μ]
      fun x : Position => ∑ n ∈ A, UnitAddTorus.mFourier n x • c n := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert n A hn ih =>
    rw [Finset.sum_insert hn]
    let L := ContinuousLinearMap.toSpanSingleton ℂ (c n)
    have h : (⇑(UnitAddTorus.mFourierModeLp n (c n))) =ᵐ[μ]
        fun x : Position => UnitAddTorus.mFourier n x • c n := by
      rw [UnitAddTorus.mFourierModeLp_apply]
      filter_upwards [L.coeFn_compLp (UnitAddTorus.mFourierLp 2 n),
        UnitAddTorus.coeFn_mFourierLp 2 n] with x hx hy
      change (L.compLp (UnitAddTorus.mFourierLp 2 n)) x = _
      rw [hx, hy]
      rfl
    filter_upwards [Lp.coeFn_add (UnitAddTorus.mFourierModeLp n (c n))
      (∑ j ∈ A, UnitAddTorus.mFourierModeLp j (c j)), h, ih] with x hx hn' hA
    rw [hx, Pi.add_apply, hn', hA, Finset.sum_insert hn]

set_option maxHeartbeats 675000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `∀ n, phaseFourierCoeff s w n u = forwardOfComplexSchwartz s w (φ n)` and `∀ n ∉ A, φ n =
0`, then the underlying function of `u` agrees with the map `fun x => forwardOfComplexSchwartz s w
(finiteSchwartzField A φ x)` almost everywhere with respect to `μ`. -/
private theorem ae_forward_phase_ofSchwartz {s w : ℝ} (u : PhaseL2 s w)
    (A : Finset (Fin 3 → ℤ)) (φ : (Fin 3 → ℤ) → 𝓢(V, ℂ))
    (h : ∀ n, phaseFourierCoeff s w n u = forwardOfComplexSchwartz s w (φ n))
    (hφ : ∀ n ∉ A, φ n = 0) :
    (⇑u) =ᵐ[μ] fun x => forwardOfComplexSchwartz s w (finiteSchwartzField A φ x) := by
  classical
  let J := forwardOfComplexSchwartz s w
  have hu : u = ∑ n ∈ A, UnitAddTorus.mFourierModeLp n (J (φ n)) := by
    apply phaseFourierCoeff_injective s w
    funext n
    change phaseFourierCoeff s w n u = phaseFourierCoeff s w n _
    rw [h, map_sum]
    simp only [forward_fourierCoeff_mode, Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [hφ n hn, map_zero]
  rw [hu]
  refine (ae_forward_fourierModeSum A (fun n => J (φ n))).trans (ae_of_all _ fun x => ?_)
  change (∑ n ∈ A, UnitAddTorus.mFourier n x • J (φ n)) =
    J (∑ n ∈ A, UnitAddTorus.mFourier n x • φ n)
  simp only [map_sum, map_smul]

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The extra spatial derivative is real on the real trial graph. -/
theorem ae_forwardThirdDerivative_real {m₀ : ℝ≥0} {k : ℝ}
    (u : ForwardTrialSpace m₀ k) (a : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) (i : Fin 3) :
    ∀ᵐ x : Position ∂volume, (((WithLp.ofLp u.val).2 (a, i)) x).toDistribution.IsReal := by
  let w := k + 3 * m₀ - m₀ * 2
  let h : PhaseL2 1 w := (WithLp.ofLp u.val).2 (a, i)
  let f := forwardTrialToViscous m₀ k u
  apply phaseConjugation_eq_self_iff.mp
  change phaseConjugation 1 w h = h
  apply phaseFourierCoeff_injective 1 w
  funext n
  change phaseFourierCoeff 1 w n (phaseConjugation 1 w h) = phaseFourierCoeff 1 w n h
  rw [phaseFourierCoeff_phaseConjugation]
  have he (l : Fin 3 → ℤ) : phaseFourierCoeff 1 w l h =
      SpatialDerivative.symbol (some (.inl i)) l •
        phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) (some (.inr a))) l
          (f.val.component (some (.inr a))) :=
    forwardTrial_spatial_coeff u a i l
  rw [he (-n), he n, spatialDerivative_symbol_neg,
    WeightedJet.phaseFourierCoeff_neg_of_isReal f.property (some (.inr a)) n]
  let c := SpatialDerivative.symbol (some (.inl i)) n
  let p : WeightedBesselPotentialSpace V ℂ 1 w 2 :=
    phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) (some (.inr a))) n
      (f.val.component (some (.inr a)))
  change (weightedConjugation V 1 w 2) ((starRingEnd ℂ) c • weightedConjugation V 1 w 2 p) =
    c • p
  rw [map_smulₛₗ, Complex.conj_conj, weightedConjugation_weightedConjugation]

set_option maxHeartbeats 875000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The third spatial derivative of a smooth trial field has the expected
finite Schwartz representation in the real velocity test space. -/
theorem ae_forwardThirdCollisionTest_ofSchwartz {m₀ : ℝ≥0} {k : ℝ}
    (u : ForwardTrialSpace m₀ k) (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) (i : Fin 3)
    (A : Finset (Fin 3 → ℤ)) (φ : (Fin 3 → ℤ) → 𝓢(V, ℂ))
    (hφ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k u).val φ)
    (hA : ∀ n ∉ A, φ n = 0) :
    let w := k + 3 * m₀ - m₀ * 2
    let a : SpatialDerivative := some (.inr ij)
    let b : SpatialDerivative := some (.inl i)
    let ψ (x : Position) := finiteSchwartzField A (fun n => (b.symbol n * a.symbol n) • φ n) x
    ∀ᵐ x ∂μ, (forwardThirdCollisionTest ij i u x =
      ofS 1 w (SchwartzMap.postcompCLM Complex.reCLM (ψ x))) ∧ ∀ v, (ψ x v).im = 0 := by
  intro w a b ψ
  let H := (WithLp.ofLp u.val).2 (ij, i)
  let f := (forwardTrialToViscous m₀ k u).val
  let χ (n : Fin 3 → ℤ) := (b.symbol n * a.symbol n) • φ n
  have hχ (n : Fin 3 → ℤ) :
      phaseFourierCoeff 1 w n H = forwardOfComplexSchwartz 1 w (χ n) := by
    have he : phaseFourierCoeff 1 w n H = b.symbol n •
        phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) a) n (f.component a) :=
      forwardTrial_spatial_coeff u ij i n
    apply WeightedBesselPotentialSpace.toDistribution_injective
    refine (congrArg WeightedBesselPotentialSpace.toDistribution he).trans ?_
    let z := phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) a) n (f.component a)
    change (b.symbol n • z).toDistribution =
      (WeightedBesselPotentialSpace.ofSchwartz (χ n) :
        WeightedBesselPotentialSpace V ℂ 1 w 2).toDistribution
    have hz : z.toDistribution = a.symbol n •
        SchwartzMap.toTemperedDistributionCLM V ℂ volume (φ n) :=
      (f.toDistribution_phaseFourierCoeff_component a n).trans
        (congrArg (a.symbol n • ·) (hφ n))
    rw [WeightedBesselPotentialSpace.toDistribution_smul, hz,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
    simp only [χ, map_smul, smul_smul]
  have hχ₀ (n : Fin 3 → ℤ) (hn : n ∉ A) : χ n = 0 := by
    dsimp only [χ]
    rw [hA n hn, smul_zero]
  have hH := ae_forward_phase_ofSchwartz H A χ hχ hχ₀
  let P := projectRealVelocity 1 w
  filter_upwards [P.coeFn_compLpL H, hH, ae_forwardThirdDerivative_real u ij i] with x hx he hr
  have hR : ((ψ x : 𝓢'(V, ℂ))).IsReal := by
    have hdist := congrArg WeightedBesselPotentialSpace.toDistribution he
    exact (hdist.trans (WeightedBesselPotentialSpace.toDistribution_ofSchwartz _)) ▸ hr
  have hψ : ∀ v, (ψ x v).im = 0 :=
    (TemperedDistribution.isReal_toTemperedDistribution_iff (ψ x).hasTemperateGrowth).mp hR
  refine ⟨?_, hψ⟩
  change (P.compLpL 2 μ H) x = _
  rw [hx]
  apply Subtype.ext
  rw [projectRealVelocity_val_of_isReal hr, he]
  change (WeightedBesselPotentialSpace.ofSchwartz (ψ x) :
    WeightedBesselPotentialSpace V ℂ 1 w 2) =
    WeightedBesselPotentialSpace.ofSchwartz (cS (SchwartzMap.postcompCLM Complex.reCLM (ψ x)))
  rw [ofReal_re_schwartz hψ]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The integrated forward pairing with a Schwartz velocity test gives
the spatial integral of the physical weak velocity form. -/
theorem integrate_forwardVelocityCollision_eq {K : CollisionKernel 3}
    {s γ w b d p : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hb : 9 / 2 < b) (hd : 9 / 2 < d)
    (Q : R[0, b] →L[ℝ] R[s, d] →L[ℝ] R[1, p] →L[ℝ] ℂ)
    (hQ : ∀ g u φ : S, Q (ofS 0 b g) (ofS s d u) (ofS 1 p φ) =
      weakCollision K g u (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (cS φ)))
    (F : Lp R[0, b] ⊤ μ) (U : Lp R[s, d] 2 μ) (J : Lp R[1, p] 2 μ) (ψ : Position → S)
    (hJ : ∀ᵐ x ∂μ, J x = ofS 1 p (ψ x)) :
    let I : WeightedBesselPotentialSpace V ℂ s d 2 →L[ℂ]
      WeightedBesselPotentialSpace V ℂ 0 d 2 := WeightedBesselPotentialSpace.inclusion ℂ hs₀
    integrateVelocityForm μ Q F U J =
      (∫ x, weakCollision K (fun v => (velocityRepresentative (F x).val v).re)
        (fun v => (velocityRepresentative (I (U x).val) v).re)
        (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (cS (ψ x))) ∂μ).re := by
  intro I
  refine (integrateVelocityForm_apply μ Q F U J).trans (congrArg Complex.re ?_)
  apply integral_congr_ae
  filter_upwards [hJ] with x hx
  rw [hx]
  exact forwardVelocityCollision_eq_weakCollision hK hk hs₀ hs hγ hγ₁ hkin
    hb hd Q hQ (ψ x) (F x) (U x)

/-- `SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (cS φ)` equals `cS (weightedSchwartzCLM w
(weightedSchwartzCLM w φ))`. -/
private theorem forward_squared_weight_test (w : ℝ) (φ : S) :
    SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (cS φ) =
      cS (weightedSchwartzCLM w (weightedSchwartzCLM w φ)) := by
  ext v
  rw [smulLeftCLM_bracketWeight_apply, Complex.real_smul]
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, weightedSchwartzCLM_apply,
    Complex.ofReal_mul]
  rw [show 2 * w = w + w by ring, Real.rpow_add (bracket_pos v), Complex.ofReal_mul, mul_assoc]

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- On finite Fourier fields the spatial integral of the forward weak collision form is a sum over
interacting modes whose frequencies add to a test frequency. -/
private theorem integral_forward_weak_finite {K : CollisionKernel 3} {s γ w : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (A B₀ D : Finset (Fin 3 → ℤ)) (f g h : (Fin 3 → ℤ) → 𝓢(V, ℂ)) (I : Position → ℂ)
    (hI : ∀ᵐ x ∂μ, let R T φ := (finiteSchwartzField T φ x).postcompCLM Complex.reCLM
      I x = weakCollision K (R A f) (R B₀ g)
        (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (cS (R D h))))
    (hReal : ∀ᵐ x ∂μ, (∀ v, (finiteSchwartzField A f x v).im = 0) ∧
      (∀ v, (finiteSchwartzField B₀ g x v).im = 0) ∧
      (∀ v, (finiteSchwartzField D h x v).im = 0)) :
    (∫ x, I x ∂μ) =
      ∑ n ∈ A, ∑ m ∈ B₀ with n + m ∈ D,
        weightedCollisionFourierTest K w (f n) (g m) (h (n + m)) := by
  refine (integral_congr_ae ?_).trans (integral_weightedCollisionFourierTest_finiteSchwartzField
    hK hfwd hs₀ hs hγ hw hkin A B₀ D f g h)
  filter_upwards [hI, hReal] with x hx hreal
  rw [hx, forward_squared_weight_test, ← weightedCollisionFourierTest_ofReal
    hK hfwd hs₀ hs hγ hw hkin]
  rw [ofReal_re_schwartz hreal.1, ofReal_re_schwartz hreal.2.1, ofReal_re_schwartz hreal.2.2]

set_option maxHeartbeats 925000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Evaluate one integrated component on three finite Schwartz fields.
Only the velocity test needs to be smooth in the continuous form identity. -/
theorem integrate_forwardVelocityCollision_finite_modes {K : CollisionKernel 3}
    {s γ w b d p : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : R[0, b] →L[ℝ] R[s, d] →L[ℝ] R[1, p] →L[ℝ] ℂ)
    (hQ : ∀ g u φ : S, Q (ofS 0 b g) (ofS s d u) (ofS 1 p φ) =
      weakCollision K g u (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (cS φ)))
    (F : Lp R[0, b] ⊤ μ) (U : Lp R[s, d] 2 μ) (J : Lp R[1, p] 2 μ)
    (A B₀ D : Finset (Fin 3 → ℤ)) (f g h : (Fin 3 → ℤ) → 𝓢(V, ℂ)) :
    let fR (x : Position) := (finiteSchwartzField A f x).postcompCLM Complex.reCLM
    let gR (x : Position) := (finiteSchwartzField B₀ g x).postcompCLM Complex.reCLM
    let hR (x : Position) := (finiteSchwartzField D h x).postcompCLM Complex.reCLM
    (∀ᵐ x ∂μ, F x = ofS 0 b (fR x)) → (∀ᵐ x ∂μ, U x = ofS s d (gR x)) →
    (∀ᵐ x ∂μ, J x = ofS 1 p (hR x)) →
    (∀ᵐ x ∂μ, (∀ v, (finiteSchwartzField A f x v).im = 0) ∧
      (∀ v, (finiteSchwartzField B₀ g x v).im = 0) ∧
      (∀ v, (finiteSchwartzField D h x v).im = 0)) →
    integrateVelocityForm μ Q F U J =
      (∑ n ∈ A, ∑ m ∈ B₀ with n + m ∈ D,
        weightedCollisionFourierTest K w (f n) (g m) (h (n + m))).re :=
  by
    intro fR gR hR hF hU hJ hReal
    refine (integrateVelocityForm_apply μ Q F U J).trans (congrArg Complex.re ?_)
    refine integral_forward_weak_finite hK hfwd hs₀ hs hγ hw hkin A B₀ D f g h _ ?_ hReal
    filter_upwards [hF, hU, hJ] with x hf hg hh
    rw [hf, hg, hh]
    exact hQ (fR x) (gR x) (hR x)

section FlippedForm

variable {F G H : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `integrateVelocityForm μ Q.flip g f h` equals `(∫ x, Q (f x) (g x) (h x) ∂μ).re`. -/
private theorem integrate_flipped_velocity_form
    (Q : F →L[ℝ] G →L[ℝ] H →L[ℝ] ℂ)
    (f : Lp F 2 μ) (g : Lp G ⊤ μ) (h : Lp H 2 μ) :
    integrateVelocityForm μ Q.flip g f h =
      (∫ x, Q (f x) (g x) (h x) ∂μ).re :=
  integrateVelocityForm_apply μ Q.flip g f h

end FlippedForm

set_option maxHeartbeats 925000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Evaluate the finite component with the spatially bounded partner in the second slot. -/
theorem integrate_forwardVelocityCollision_flip_finite_modes {K : CollisionKernel 3}
    {s γ w b d p : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : R[0, b] →L[ℝ] R[s, d] →L[ℝ] R[1, p] →L[ℝ] ℂ)
    (hQ : ∀ g u φ : S, Q (ofS 0 b g) (ofS s d u) (ofS 1 p φ) =
      weakCollision K g u (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (cS φ)))
    (F : Lp R[0, b] 2 μ) (U : Lp R[s, d] ⊤ μ) (J : Lp R[1, p] 2 μ)
    (A B₀ D : Finset (Fin 3 → ℤ)) (f g h : (Fin 3 → ℤ) → 𝓢(V, ℂ)) :
    let fR (x : Position) := (finiteSchwartzField A f x).postcompCLM Complex.reCLM
    let gR (x : Position) := (finiteSchwartzField B₀ g x).postcompCLM Complex.reCLM
    let hR (x : Position) := (finiteSchwartzField D h x).postcompCLM Complex.reCLM
    (∀ᵐ x ∂μ, F x = ofS 0 b (fR x)) → (∀ᵐ x ∂μ, U x = ofS s d (gR x)) →
    (∀ᵐ x ∂μ, J x = ofS 1 p (hR x)) →
    (∀ᵐ x ∂μ, (∀ v, (finiteSchwartzField A f x v).im = 0) ∧
      (∀ v, (finiteSchwartzField B₀ g x v).im = 0) ∧
      (∀ v, (finiteSchwartzField D h x v).im = 0)) →
    integrateVelocityForm μ Q.flip U F J =
      (∑ n ∈ A, ∑ m ∈ B₀ with n + m ∈ D,
        weightedCollisionFourierTest K w (f n) (g m) (h (n + m))).re :=
  by
    intro fR gR hR hF hU hJ hReal
    refine (integrate_flipped_velocity_form Q F U J).trans (congrArg Complex.re ?_)
    refine integral_forward_weak_finite hK hfwd hs₀ hs hγ hw hkin A B₀ D f g h _ ?_ hReal
    filter_upwards [hF, hU, hJ] with x hf hg hh
    exact (congrArg₂ (fun (f' : R[0, b]) (u' : R[s, d]) => Q f' u' (J x)) hf hg).trans
      ((congrArg (Q (ofS 0 b (fR x)) (ofS s d (gR x))) hh).trans
        (hQ (fR x) (gR x) (hR x)))

set_option maxHeartbeats 925000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The mixed velocity pairing on finite real Fourier–Schwartz fields is the
zeroth weighted collision convolution. -/
theorem integral_realWeightedCollision_finite_modes {K : CollisionKernel 3}
    {s γ k : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hk : 0 ≤ k)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (Q : RealWeightedCollisionForm K s γ k)
    (F : Lp R[0, k + γ / 2] 2 μ) (G : Lp R[s, k + γ / 2 + 2 * s] ⊤ μ)
    (H : Lp R[s, k + γ / 2] 2 μ)
    (A C D : Finset (Fin 3 → ℤ)) (f g h : (Fin 3 → ℤ) → 𝓢(V, ℂ)) :
    let fR (x : Position) := (finiteSchwartzField A f x).postcompCLM Complex.reCLM
    let gR (x : Position) := (finiteSchwartzField C g x).postcompCLM Complex.reCLM
    let hR (x : Position) := (finiteSchwartzField D h x).postcompCLM Complex.reCLM
    (∀ᵐ x ∂μ, F x = ofS 0 (k + γ / 2) (fR x)) →
    (∀ᵐ x ∂μ, G x = ofS s (k + γ / 2 + 2 * s) (gR x)) →
    (∀ᵐ x ∂μ, H x = ofS s (k + γ / 2) (hR x)) →
    (∀ᵐ x ∂μ, (∀ v, (finiteSchwartzField A f x v).im = 0) ∧
      (∀ v, (finiteSchwartzField C g x v).im = 0) ∧
      (∀ v, (finiteSchwartzField D h x v).im = 0)) →
    (∫ x, Q.pairing (F x) (G x) (H x) ∂μ) =
      ∑ n ∈ A, ∑ m ∈ C with n + m ∈ D,
        weightedCollisionFourierTest K k (f n) (g m) (h (n + m)) := by
  intro fR gR hR hF hG hH hReal
  refine integral_forward_weak_finite hK hfwd hs₀ hs hγ hk hkin A C D f g h _ ?_ hReal
  filter_upwards [hF, hG, hH] with x hf hg hh
  calc
    Q.pairing (F x) (G x) (H x) =
        Q.pairing (ofS 0 (k + γ / 2) (fR x)) (ofS s (k + γ / 2 + 2 * s) (gR x))
          (ofS s (k + γ / 2) (hR x)) := by rw [hf, hg, hh]
    _ = _ := (Q.agrees (fR x) (gR x) (hR x)).trans
      (congrArg (fun z : 𝓢(V, ℂ) => weakCollision K (fR x) (gR x) z)
        (forward_squared_weight_test k (hR x)).symm)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The physical weighted adjoint component agrees with the finite Fourier convolution. -/
theorem sum_adjointComponent_collisionMoment_finite_modes {K : CollisionKernel 3}
    {s γ r k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hr : 9 / 2 < r) (a : SpatialDerivative) (hw : 0 ≤ derivativeWeight m₀ k a)
    (hkin : ∀ v ≥ 0, K.kin v = v ^ γ)
    (p q : PhaseL2 0 r) (A C D : Finset (Fin 3 → ℤ))
    (F G J : (Fin 3 → ℤ) → 𝓢(V, ℂ))
    (hp : ∀ᵐ x ∂μ, (p x).toDistribution = (finiteSchwartzField A F x : 𝓢'(V, ℂ)))
    (hq : ∀ᵐ x ∂μ, (q x).toDistribution = (finiteSchwartzField C G x : 𝓢'(V, ℂ))) :
    (∀ᵐ x ∂μ, (∀ v, (finiteSchwartzField A F x v).im = 0) ∧
      (∀ v, (finiteSchwartzField C G x v).im = 0)) →
    (∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k a n (J n))
        (fun x v => (velocityRepresentative (p x) v).re)
        (fun x v => (velocityRepresentative (q x) v).re)) =
      ∑ n ∈ A, ∑ m ∈ C with n + m ∈ D, (‖a.symbol (n + m)‖ ^ 2 : ℝ) *
        weightedCollisionFourierTest K (derivativeWeight m₀ k a) (F n) (G m) (J (n + m)) := by
  intro hReal
  let J' n := ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • J n
  rw [sum_collisionMoment_eq_integral_weakCollision hK hk hs hγ.le hγ₁ hkin hr]
  refine (integral_congr_ae (g := fun x => weightedCollisionFourierTest K
    (derivativeWeight m₀ k a) (finiteSchwartzField A F x) (finiteSchwartzField C G x)
    (finiteSchwartzField D J' x)) ?_).trans ?_
  · obtain ⟨L, hL⟩ := exists_weighted_velocity_moment r hr
    filter_upwards [hp, hq, hReal] with x hpx hqx hreal
    let f := finiteSchwartzField A F x
    let g := finiteSchwartzField C G x
    let j := finiteSchwartzField D J' x
    have he (v : WeightedBesselPotentialSpace V ℂ 0 r 2) (φ : 𝓢(V, ℂ))
        (hφ : v.toDistribution = (φ : 𝓢'(V, ℂ))) :
        (fun z => (velocityRepresentative v z).re) =ᵐ[volume] φ.postcompCLM Complex.reCLM := by
      let u : WeightedBesselPotentialSpace V ℂ 0 r 2 := WeightedBesselPotentialSpace.ofSchwartz φ
      have hv : v = u := WeightedBesselPotentialSpace.toDistribution_injective
        (hφ.trans (WeightedBesselPotentialSpace.toDistribution_ofSchwartz φ).symm)
      rw [hv]
      exact (velocityRepresentative_ofSchwartz (w := r) φ).mono fun _ hz => congrArg Complex.re hz
    let fR := f.postcompCLM Complex.reCLM
    let gR := g.postcompCLM Complex.reCLM
    rw [sum_modulated_adjointComponentTest, show
      (∑ n ∈ D, UnitAddTorus.mFourier n x • ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • J n) = j
      from rfl]
    rw [← ofReal_re_schwartz hreal.1, ← ofReal_re_schwartz hreal.2,
      weightedCollisionFourierTest_real_inputs hK hfwd hs₀ hs hγ hw hkin]
    let w := derivativeWeight m₀ k a
    let wTest (u : S) := cS (weightedSchwartzCLM w (weightedSchwartzCLM w u))
    have hj : SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (SchwartzMap.conjCLM j) =
        wTest (j.postcompCLM Complex.reCLM) -
          Complex.I • wTest (j.postcompCLM Complex.imCLM) := by
      simp only [wTest, ← forward_squared_weight_test, ← map_smul, ← map_sub]
      congr 1
      ext v
      apply Complex.ext <;> simp [SchwartzMap.postcompCLM_apply]
    let L' := weakCollisionSchwartzTestₗ hK hk hs hγ.le hγ₁ hkin
      (memLp_moment_schwartz fR) (memLp_moment_schwartz gR)
    have hL' (φ : 𝓢(V, ℂ)) : L' φ = weakCollision K fR gR φ := rfl
    refine (weakCollision_congr_weighted_moments hK hk hs hγ.le hγ₁ hkin
      (he (p x) f hpx) (he (q x) g hqx)
      ((Lp.memLp (L (p x))).ae_eq (hL (p x)))
      ((Lp.memLp (L (q x))).ae_eq (hL (q x))) _).trans ?_
    change weakCollision K fR gR _ = weakCollision K fR gR _ - _ * weakCollision K fR gR _
    simp only [← hL']
    change L' (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (SchwartzMap.conjCLM j)) =
      L' (wTest (j.postcompCLM Complex.reCLM)) -
        Complex.I * L' (wTest (j.postcompCLM Complex.imCLM))
    rw [hj, map_sub, map_smul, smul_eq_mul]
  · refine (integral_weightedCollisionFourierTest_finiteSchwartzField
      hK hfwd hs₀ hs hγ hw hkin A C D F G J').trans ?_
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro m _
    have h := weightedCollisionFourierTest_smul hK hfwd hs₀ hs hγ hw hkin 1 1
      ((‖a.symbol (n + m)‖ ^ 2 : ℝ) : ℂ) (F n) (G m) (J (n + m))
    simpa only [one_smul, one_mul, Complex.conj_ofReal, J'] using h

end KineticTheory.Boltzmann.AMSY
