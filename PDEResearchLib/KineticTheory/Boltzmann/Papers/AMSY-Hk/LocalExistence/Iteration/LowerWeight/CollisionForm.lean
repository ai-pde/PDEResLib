import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.FrozenCollisionTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionExtension
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.LowerWeight.TestCore
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.LowerWeight.CollisionForms
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.LowerWeight.DensityProfiles

/-! # The continuous phase-space collision form on the separated test core -/

section

/-! ## Evaluating the lower-weight collision form on smooth tests -/

open Filter MeasureTheory PDEResLib
open scoped NNReal ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "H" => WeightedBesselPotentialSpace V ℂ
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

private theorem velocityProfile_of_realSchwartz {σ w : ℝ} (hσ : 0 ≤ σ) (g : S) :
    let I : H σ w 2 →L[ℂ] H 0 w 2 := WeightedBesselPotentialSpace.inclusion ℂ hσ
    (fun v => (velocityRepresentative (I (J σ w g)) v).re) =ᵐ[volume] g := by
  intro I
  have hI : I (J σ w g) = WeightedBesselPotentialSpace.ofSchwartz (cS g) := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_inclusion]
    exact (WeightedBesselPotentialSpace.toDistribution_ofSchwartz _).trans
      (WeightedBesselPotentialSpace.toDistribution_ofSchwartz _).symm
  rw [hI]
  filter_upwards [velocityRepresentative_ofSchwartz (w := w) (cS g)] with v hv
  rw [hv]
  rfl

/-- A Schwartz test in the continuous collision form gives the paper's
weak pairing on both rough velocity slots. The identity follows by density
in the two weighted norms. -/
theorem realWeightedCollisionForm_eq_weakCollision_test {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (Q : RealWeightedCollisionForm K s γ w) (h : S) :
    let d := w + γ / 2
    let e := d + 2 * s
    let I : H s e 2 →L[ℂ] H 0 e 2 := WeightedBesselPotentialSpace.inclusion ℂ hs₀
    ∀ (G : Hᵣ 0 d) (U : Hᵣ s e), Q.pairing G U (J s d h) =
      weakCollision K (fun v => (velocityRepresentative G.val v).re)
        (fun v => (velocityRepresentative (I U.val) v).re)
        (cS (weightedSchwartzCLM w (weightedSchwartzCLM w h))) := by
  intro d e I G U
  let φ := cS (weightedSchwartzCLM w (weightedSchwartzCLM w h))
  obtain ⟨A, hA⟩ := exists_weighted_velocity_moment d (by dsimp [d]; linarith)
  obtain ⟨D, hD⟩ := exists_weighted_velocity_moment e (by dsimp [e, d]; linarith)
  obtain ⟨R, hR⟩ := exists_bilinear_weakCollision_fixed_test hK hk hs hγ hγ₁ hkin φ
  let P (F : Hᵣ 0 d) (f : Hᵣ s e) := R (A F.val) (D (I f.val))
  have hP (F : Hᵣ 0 d) (f : Hᵣ s e) :
      P F f = weakCollision K (fun v => (velocityRepresentative F.val v).re)
        (fun v => (velocityRepresentative (I f.val) v).re) φ := by
    let F₀ (v : V) := (velocityRepresentative F.val v).re
    let f₀ (v : V) := (velocityRepresentative (I f.val) v).re
    have hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F₀ v) 1 volume :=
      (Lp.memLp (A F.val)).ae_eq (hA F.val)
    have hf : MemLp (fun v => bracket v ^ (3 : ℕ) * f₀ v) 1 volume :=
      (Lp.memLp (D (I f.val))).ae_eq (hD (I f.val))
    have hFe : A F.val = hF.toLp _ := Lp.ext ((hA F.val).trans hF.coeFn_toLp.symm)
    have hfe : D (I f.val) = hf.toLp _ := Lp.ext ((hD (I f.val)).trans hf.coeFn_toLp.symm)
    change R (A F.val) (D (I f.val)) = weakCollision K F₀ f₀ φ
    rw [hFe, hfe]
    exact hR hF hf
  have hcore (g f : S) : P (J 0 d g) (J s e f) = weakCollision K g f φ := by
    rw [hP]
    symm
    have hg : (fun v => (velocityRepresentative ((J 0 d g).val) v).re) =ᵐ[volume] g := by
      filter_upwards [velocityRepresentative_ofSchwartz (w := d) (cS g)] with v hv
      change (velocityRepresentative (WeightedBesselPotentialSpace.ofSchwartz (cS g)) v).re = _
      rw [hv]
      rfl
    exact weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin
      hg.symm
      (velocityProfile_of_realSchwartz (w := e) hs₀ f).symm
      (memLp_moment_schwartz g) (memLp_moment_schwartz f) φ
  rw [← hP]
  refine (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (E := V) 0 d).induction_on G
    (isClosed_eq ((Q.pairing.continuous.clm_apply continuous_const).clm_apply continuous_const)
      (R.continuous.clm_apply continuous_const |>.comp
        (A.continuous.comp continuous_subtype_val))) fun g => ?_
  refine (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (E := V) s e).induction_on U
    (isClosed_eq ((Q.pairing (J 0 d g)).continuous.clm_apply continuous_const)
      ((R (A (J 0 d g).val)).continuous.comp
        (D.continuous.comp (I.continuous.comp continuous_subtype_val)))) fun f => ?_
  exact (Q.agrees g f h).trans (hcore g f).symm

end KineticTheory.Boltzmann.AMSY
end

end

open Filter MeasureTheory PDEResLib
open scoped NNReal ENNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
/-- Volume measure on the position space. -/
local notation "ν" => (volume : Measure Position)

/-- Identifying the separated collision test uses continuity in its
two inputs at a fixed Schwartz velocity test. -/
theorem phaseCollision_eq_collisionMoment_test {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (Q : RealWeightedCollisionForm K s γ w) :
    let d := w + γ / 2
    let e := d + 2 * s
    let I : H s e 2 →L[ℂ] H 0 e 2 := WeightedBesselPotentialSpace.inclusion ℂ hs₀
    ∀ (G : Lp (Hᵣ 0 d) ⊤ ν) (U : Lp (Hᵣ s e) 2 ν)
      (n : Λ) (c : ℂ) (φ : S),
      let F (x : Position) (v : V) := (velocityRepresentative (G x).val v).re
      let f (x : Position) (v : V) := (velocityRepresentative (I (U x).val) v).re
      let ψ := cS (weightedSchwartzCLM w (weightedSchwartzCLM w φ))
      integrateVelocityForm ν Q.pairing G U (phaseEnergyTest s d n c φ) =
        ((star c) * collisionMoment K n ψ F f).re := by
  intro d e I G U n c φ F f ψ
  let h := weightedSchwartzCLM w (weightedSchwartzCLM w φ)
  let C (x : Position) := weakCollision K (F x) (f x) ψ
  have hC (x : Position) : Q.pairing (G x) (U x) (J s d φ) = C x :=
    realWeightedCollisionForm_eq_weakCollision_test hK hk hs₀ hs hγ hγ₁ hkin hw Q φ (G x) (U x)
  have hConst : ∀ᵐ x ∂ν, (phaseEnergyTest s d 0 1 φ) x = J s d φ := by
    filter_upwards [ae_phaseEnergyTest s d 0 1 φ] with x hx
    simpa only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_mul, Complex.one_re,
      one_smul] using hx
  have hCi : Integrable C ν :=
    (integrable_velocityForm ν Q.pairing G U (phaseEnergyTest s d 0 1 φ)).congr
      (hConst.mono fun x hx => (congrArg (Q.pairing (G x) (U x)) hx).trans (hC x))
  have hmode : MemLp (UnitAddTorus.mFourier (-n)) ⊤ ν := memLp_top_of_bound
    (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => ((UnitAddTorus.mFourier (-n)).norm_coe_le_norm x).trans
      UnitAddTorus.mFourier_norm.le)
  have hInt : Integrable (fun x => star c * (UnitAddTorus.mFourier (-n) x * C x)) ν :=
    (hCi.mul_of_top_left hmode |>.const_mul (star c)).congr (ae_of_all _ fun x => by
      change star c * (C x * UnitAddTorus.mFourier (-n) x) = _
      rw [mul_comm (C x)])
  refine (integrateVelocityForm_eq_integral_re ν Q.pairing G U _).trans ?_
  refine (integral_congr_ae ?_).trans ((integral_re hInt).trans
    (congrArg Complex.re (integral_const_mul (star c) _)))
  filter_upwards [ae_phaseEnergyTest s d n c φ] with x hx
  change _ = (star c * (UnitAddTorus.mFourier (-n) x * C x)).re
  rw [hx, map_smul, hC, Complex.real_smul, ← mul_assoc]
  have hRe : (star c * UnitAddTorus.mFourier (-n) x).re =
      (c * UnitAddTorus.mFourier n x).re := by
    rw [UnitAddTorus.mFourier_neg]
    change ((starRingEnd ℂ) c * (starRingEnd ℂ) (UnitAddTorus.mFourier n x)).re = _
    rw [← map_mul, Complex.conj_re]
  have him : (C x).im = 0 := by
    change (weakCollision K (F x) (f x) (cS h)).im = 0
    rw [show (cS h : V → ℂ) = fun v => Complex.ofReal (h v) from rfl,
      weakCollision_ofReal_schwartz_test _ _ _ _ h.differentiable, Complex.ofReal_im]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, sub_zero]
  exact congrArg (· * (C x).re) hRe.symm

private theorem weakCollision_eq_of_velocity_distributions {K : CollisionKernel 3}
    {s γ d e a b : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hd : 9 / 2 < d) (he : 9 / 2 < e) (g : H 0 d 2) (u : H 0 e 2)
    (g' : H 0 a 2) (u' : H 0 b 2)
    (hg : g.toDistribution = g'.toDistribution) (hu : u.toDistribution = u'.toDistribution)
    (φ : 𝓢(V, ℂ)) :
    weakCollision K (fun v => (velocityRepresentative g v).re)
      (fun v => (velocityRepresentative u v).re) φ =
    weakCollision K (fun v => (velocityRepresentative g' v).re)
      (fun v => (velocityRepresentative u' v).re) φ := by
  obtain ⟨A, hA⟩ := exists_weighted_velocity_moment d hd
  obtain ⟨C, hC⟩ := exists_weighted_velocity_moment e he
  have hEg := (velocityRepresentative_congr g g' hg).mono fun _ hx => congrArg Complex.re hx
  have hEf := (velocityRepresentative_congr u u' hu).mono fun _ hx => congrArg Complex.re hx
  exact weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin hEg hEf
    ((Lp.memLp (A g)).ae_eq (hA g)) ((Lp.memLp (C u)).ae_eq (hC u)) φ

/-- The order-zero representatives of the weighted solution fields give
the same tested collision as their lower-weight continuous forms. -/
theorem phaseCollision_eq_tested_moment {K : CollisionKernel 3}
    {s γ w k l : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (Q : RealWeightedCollisionForm K s γ w) (g f : PhaseSobolev 0 m₀ k)
    (hg : g.IsReal) {u : PhaseSobolev s m₀ l} (hu : u.IsReal) (hfu : f.SameFunction u) :
    let d := w + γ / 2
    let e := d + 2 * s
    ∀ (h₁ : d ≤ k - 2 * (m₀ : ℝ)) (h₂ : e ≤ derivativeWeight m₀ l none)
      (n : Λ) (c : ℂ) (φ : S),
      let ψ := cS (weightedSchwartzCLM w (weightedSchwartzCLM w φ))
      integrateVelocityForm ν Q.pairing (lowerBackgroundComponent h₁ g)
        (lowerPhaseEnergyComponent h₂ u) (phaseEnergyTest s d n c φ) =
        ((star c) * collisionMoment K n ψ g.perturbation f.perturbation).re := by
  intro d e h₁ h₂ n c φ ψ
  let G := lowerBackgroundComponent h₁ g
  let U := lowerPhaseEnergyComponent h₂ u
  let I : H s e 2 →L[ℂ] H 0 e 2 := WeightedBesselPotentialSpace.inclusion ℂ hs₀
  let g₁ (x : Position) (v : V) := (velocityRepresentative (G x).val v).re
  let u₁ (x : Position) (v : V) := (velocityRepresentative (I (U x).val) v).re
  have hcore : integrateVelocityForm ν Q.pairing G U (phaseEnergyTest s d n c φ) =
      ((star c) * collisionMoment K n ψ g₁ u₁).re :=
    phaseCollision_eq_collisionMoment_test hK hk hs₀ hs hγ hγ₁ hkin hw Q G U n c φ
  have hd : 9 / 2 < d := hw.trans_le (le_add_of_nonneg_right (div_nonneg hγ (by norm_num)))
  have he' : 9 / 2 < e := hd.trans_le (le_add_of_nonneg_right (mul_nonneg (by norm_num) hs₀))
  have hEq : collisionMoment K n ψ g₁ u₁ = collisionMoment K n ψ g.perturbation f.perturbation := by
    unfold collisionMoment
    apply integral_congr_ae
    filter_upwards [ae_lowerBackgroundComponent h₁ hg, ae_lowerRealPhaseComponent none h₂ hu,
      hfu.ae_derivative_toDistribution_eq none] with x hg' hu' hf'
    have he : (I (U x).val).toDistribution = (f.derivative none x).toDistribution := by
      rw [WeightedBesselPotentialSpace.toDistribution_inclusion]
      exact hu'.trans hf'.symm
    exact congrArg (UnitAddTorus.mFourier (-n) x * ·) <|
      weakCollision_eq_of_velocity_distributions hK hk hs hγ hγ₁ hkin hd he'
        (G x).val (I (U x).val) (g.derivative none x) (f.derivative none x) hg' he ψ
  exact hcore.trans (congrArg (fun z : ℂ => ((star c) * z).re) hEq)

end KineticTheory.Boltzmann.AMSY
