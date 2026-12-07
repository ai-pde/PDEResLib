import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointCollisionMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTopProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.MaxwellianSourceBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.VelocityDissipation
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # The Maxwellian source evaluated on smooth adjoint modes -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap ComplexConjugate PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)

/-- A scalar Fourier symbol can be transferred between the Schwartz arguments of the adjoint
collision form with the prescribed conjugation. -/
private theorem adjoint_collision_transfer_symbol {K : CollisionKernel 3}
    {s γ σ w d e : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H σ e 2 →L[ℝ] H σ d 2 →L[ℝ] ℂ)
    (hQ : ∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
      (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w f g h)
    (F : H σ d 2) (f h : S) (c : ℂ) :
    Q F (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz ((‖c‖ ^ 2 : ℝ) • h)) =
      Q (c • F) (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz (c • h)) := by
  let R := (Q.flip (WeightedBesselPotentialSpace.ofSchwartz f)).flip
    (WeightedBesselPotentialSpace.ofSchwartz h)
  obtain ⟨L, hL⟩ := exists_complexLinear_adjoint_collision_firstSlot hK hfwd hs₀ hs hγ hw hkin
    f h R (fun z => hQ z f h)
  have hsmul : R (c • F) = c * R F := by simp only [← hL, map_smul, smul_eq_mul]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),
    show (WeightedBesselPotentialSpace.ofSchwartz f : H σ e 2) =
      WeightedBesselPotentialSpace.ofSchwartz ((1 : ℂ) • f) by rw [one_smul]]
  rw [adjoint_collision_shift_smooth_slots hK hfwd hs₀ hs hγ hw hkin Q hQ f h 1 _ F,
    adjoint_collision_shift_smooth_slots hK hfwd hs₀ hs hγ hw hkin Q hQ f h 1 c (c • F)]
  simp only [one_mul]
  change conj (((‖c‖ ^ 2 : ℝ) : ℂ)) * R F = conj c * R (c • F)
  rw [Complex.conj_ofReal, hsmul, ← mul_assoc, mul_comm (conj c) c,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The squared spatial symbol in the physical source test distributes
between the perturbation and the test in the continuous velocity pairing. -/
theorem integral_adjoint_source_eq_fourier {K : CollisionKernel 3}
    {s γ σ w d e : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H σ e 2 →L[ℝ] H σ d 2 →L[ℝ] ℂ)
    (hQ : ∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
      (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w f g h)
    (F : PhaseL2 σ d) (f : S) (D : Finset Λ) (P : Λ → S) (a : SpatialDerivative) :
    (∫ x : Position, Q (F x) (WeightedBesselPotentialSpace.ofSchwartz f)
      (WeightedBesselPotentialSpace.ofSchwartz
        (finiteSchwartzField D (fun n => ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n) x))) =
      ∑ n ∈ D, Q (a.symbol n • phaseFourierCoeff σ d n F)
        (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz (a.symbol n • P n)) := by
  have hf (x : Position) : finiteSchwartzField ({0} : Finset Λ) (fun _ => f) x = f := by
    simp [finiteSchwartzField, UnitAddTorus.mFourier_zero]
  have h := integral_adjoint_collision_finite_tests hK hfwd hs₀ hs hγ hw hkin
    Q hQ F ({0} : Finset Λ) D (fun _ => f) (fun n => ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n)
  simp only [hf, Finset.sum_singleton, sub_zero] at h
  rw [h]
  exact Finset.sum_congr rfl fun n _ => adjoint_collision_transfer_symbol hK hfwd hs₀ hs hγ hw
    hkin Q hQ (phaseFourierCoeff σ d n F) f (P n) (a.symbol n)

/-- If `0 ≤ M` and `∀ f h, ‖Q f h‖ ≤ M * (‖f‖ * ‖h‖)`, then `‖∑ n` belongs to `D, Q
(phaseFourierCoeff σ d n F) (phaseFourierCoeff σ d n U)‖ ≤ M * ‖F‖ * ‖U‖`. -/
private theorem norm_sum_collision_modes_le {σ d : ℝ} (D : Finset Λ)
    (Q : H σ d 2 → H σ d 2 → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ f h, ‖Q f h‖ ≤ M * (‖f‖ * ‖h‖)) (F U : PhaseL2 σ d) :
    ‖∑ n ∈ D, Q (phaseFourierCoeff σ d n F) (phaseFourierCoeff σ d n U)‖ ≤ M * ‖F‖ * ‖U‖ := by
  let a (n : Λ) := ‖phaseFourierCoeff σ d n F‖
  let b (n : Λ) := ‖phaseFourierCoeff σ d n U‖
  have hsumF : (∑ n ∈ D, a n ^ 2) ≤ ‖F‖ ^ 2 := by
    have h : HasSum (fun n => a n ^ 2) (‖F‖ ^ 2) := by
      simpa only [a, phaseFourierCoeff_eq] using UnitAddTorus.hasSum_sq_norm_mFourierCoeff F
    exact (h.summable.sum_le_tsum D (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq
  have hsumU : (∑ n ∈ D, b n ^ 2) ≤ ‖U‖ ^ 2 := by
    have h : HasSum (fun n => b n ^ 2) (‖U‖ ^ 2) := by
      simpa only [b, phaseFourierCoeff_eq] using UnitAddTorus.hasSum_sq_norm_mFourierCoeff U
    exact (h.summable.sum_le_tsum D (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq
  have hC : (∑ n ∈ D, a n * b n) ≤ ‖F‖ * ‖U‖ := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt D a b
    exact h.trans (mul_le_mul
      ((Real.sqrt_le_sqrt hsumF).trans_eq (Real.sqrt_sq (norm_nonneg F)))
      ((Real.sqrt_le_sqrt hsumU).trans_eq (Real.sqrt_sq (norm_nonneg U)))
      (Real.sqrt_nonneg _) (norm_nonneg _))
  calc
    _ ≤ ∑ n ∈ D, ‖Q (phaseFourierCoeff σ d n F) (phaseFourierCoeff σ d n U)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ D, M * (a n * b n) := Finset.sum_le_sum fun _ _ => hQ _ _
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc M]
      exact mul_le_mul_of_nonneg_left hC hM

/-- `derivativeWeight m₀ k a` is bounded above by `derivativeWeight m₀ k none`. -/
private theorem derivativeWeight_le_top (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative) :
    derivativeWeight m₀ k a ≤ derivativeWeight m₀ k none := by
  simp only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
  exact sub_le_self _ (mul_nonneg m₀.property (Nat.cast_nonneg _))

/-- The source jet component included in the phase space with the derivative-dependent weight. -/
private def adjointSourcePhase {σ k : ℝ} {m₀ : ℝ≥0} (G : WeightedJet σ m₀ k)
    (a : SpatialDerivative) : PhaseL2 σ (derivativeWeight m₀ k a) :=
  (WeightedBesselPotentialSpace.inclusionWeight ℂ (derivativeWeight_le_top m₀ k a)).compLpL
    2 volume (G.component none)

/-- For almost every `x : Position` with respect to `volume`, `((adjointSourcePhase G a)
x).toDistribution` equals `(G.component none x).toDistribution`. -/
private theorem ae_adjointSourcePhase_toDistribution {σ k : ℝ} {m₀ : ℝ≥0}
    (G : WeightedJet σ m₀ k) (a : SpatialDerivative) :
    ∀ᵐ x : Position ∂volume, ((adjointSourcePhase G a) x).toDistribution =
      (G.component none x).toDistribution := by
  let J := WeightedBesselPotentialSpace.inclusionWeight (E := V) (m := σ)
    ℂ (derivativeWeight_le_top m₀ k a)
  filter_upwards [J.coeFn_compLpL (G.component none)] with x hx
  change ((J.compLpL 2 volume (G.component none)) x).toDistribution = _
  rw [hx, WeightedBesselPotentialSpace.toDistribution_inclusionWeight]

/-- `a.symbol n • phaseFourierCoeff σ (derivativeWeight m₀ k a) n (adjointSourcePhase G a)` equals
`phaseFourierCoeff σ (derivativeWeight m₀ k a) n (G.component a)`. -/
private theorem phaseFourierCoeff_adjointSourcePhase {σ k : ℝ} {m₀ : ℝ≥0}
    (G : WeightedJet σ m₀ k) (a : SpatialDerivative) (n : Λ) :
    a.symbol n • phaseFourierCoeff σ (derivativeWeight m₀ k a) n (adjointSourcePhase G a) =
      phaseFourierCoeff σ (derivativeWeight m₀ k a) n (G.component a) := by
  unfold adjointSourcePhase
  rw [phaseFourierCoeff_compLp]
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight]
  exact (G.toDistribution_phaseFourierCoeff_component a n).symm

/-- For almost every `x : Position` with respect to `volume`, the map `fun v =>
(velocityRepresentative (maxwellianPhase w x) v).re` agrees with `stdMaxwellian 3` almost
everywhere with respect to `volume`. -/
private theorem ae_maxwellianPhase_representative {w : ℝ} :
    ∀ᵐ x : Position ∂volume,
      (fun v => (velocityRepresentative (maxwellianPhase w x) v).re) =ᵐ[volume]
        stdMaxwellian 3 := by
  let m := (stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM
  let u : H 0 w 2 := WeightedBesselPotentialSpace.ofSchwartz m
  filter_upwards [(memLp_const u : MemLp (fun _ : Position => u) 2 volume).coeFn_toLp] with x hx
  change maxwellianPhase w x = u at hx
  rw [hx]
  exact (velocityRepresentative_ofSchwartz m).mono fun v hv => by
    change (velocityRepresentative (WeightedBesselPotentialSpace.ofSchwartz m : H 0 w 2) v).re = _
    rw [hv]
    simp [m, SchwartzMap.postcompCLM_apply, stdMaxwellianPowerRealSchwartz_apply]

/-- For almost every `x : Position` with respect to `volume`, `(maxwellianPhase w
x).toDistribution` equals `((stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM
Complex.ofRealCLM : 𝓢'(V, ℂ))`. -/
private theorem ae_maxwellianPhase_toDistribution {w : ℝ} :
    ∀ᵐ x : Position ∂volume, (maxwellianPhase w x).toDistribution =
      ((stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM : 𝓢'(V, ℂ)) := by
  let m := (stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM
  let u : H 0 w 2 := WeightedBesselPotentialSpace.ofSchwartz m
  filter_upwards [(memLp_const u : MemLp (fun _ : Position => u) 2 volume).coeFn_toLp] with x hx
  change maxwellianPhase w x = u at hx
  rw [hx, WeightedBesselPotentialSpace.toDistribution_ofSchwartz]


/-- The collision moment of the phase representative against the Maxwellian agrees with its
velocity-slice formulation. -/
theorem collisionMoment_eq_Maxwellian_of_phase {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (g : PhaseL2 0 w) (n : Λ) (φ : S) :
    collisionMoment K n φ (fun x v => (velocityRepresentative (g x) v).re)
      (fun x v => (velocityRepresentative (maxwellianPhase w x) v).re) =
      collisionMoment K n φ (fun x v => (velocityRepresentative (g x) v).re)
        (fun _ => stdMaxwellian 3) := by
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w hw
  apply integral_congr_ae
  filter_upwards [ae_maxwellianPhase_representative (w := w)] with x hx
  exact congrArg (UnitAddTorus.mFourier (-n) x * ·)
    (weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin Filter.EventuallyEq.rfl hx
      ((Lp.memLp (J (g x))).ae_eq (hJ (g x)))
      ((Lp.memLp (J (maxwellianPhase w x))).ae_eq (hJ (maxwellianPhase w x))) φ)

/-- The finite-mode adjoint source pairing splits into the sum of its differentiated collision
components. -/
private theorem sum_adjoint_source_eq_modes {K : CollisionKernel 3} {s γ k e : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (a : SpatialDerivative)
    (hr : 9 / 2 < derivativeWeight m₀ k none)
    (hw₀ : 0 ≤ derivativeWeight m₀ k a)
    (hd₀ : 9 / 2 < derivativeWeight m₀ (k + γ / 2) a) :
    let d := derivativeWeight m₀ (k + γ / 2) a
    let μ := (stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM
    ∀ (Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ),
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K (derivativeWeight m₀ k a) f g h) →
      ∀ (g : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2)),
        g.SameTopCoeffs G → G.IsReal → ∀ (D : Finset Λ) (P : Λ → S),
          HasSchwartzTopCoeffs U P →
          (∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k a n (P n)) g.perturbation
            (fun _ => stdMaxwellian 3)) =
          ∑ n ∈ D, Q (phaseFourierCoeff s d n (G.component a))
            (WeightedBesselPotentialSpace.ofSchwartz μ)
            (phaseFourierCoeff s d n (U.component a)) := by
  intro d μ Q' hQ' g G U hg hG D P hP
  let r := derivativeWeight m₀ k none
  let F := adjointSourcePhase G a
  have hF := (ae_adjointSourcePhase_toDistribution G a).mp
    ((hG none).mono fun _ hx he => he.symm ▸ hx)
  have hp : ∀ᵐ x : Position ∂volume,
      (g.component none x).toDistribution = (F x).toDistribution := by
    filter_upwards [hg.ae_component_toDistribution_eq none,
      ae_adjointSourcePhase_toDistribution G a] with x hx hy
    exact hx.trans hy.symm
  have hμ : ∀ x : Position, ∀ v, (μ v).im = 0 := by
    intro _ v
    simp [μ, SchwartzMap.postcompCLM_apply]
  have he := sum_adjointComponent_collisionMoment_eq_of_schwartz_second hK hfwd hk
    hs₀ hs hγ hγ₁ hs₀.le hr hd₀ hw₀ hkin Q' hQ' (g.component none) (maxwellianPhase r) F
    a rfl D P (fun _ => μ) hF hp ae_maxwellianPhase_toDistribution (ae_of_all _ hμ)
  have hleft : (∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k a n (P n))
      g.perturbation (fun _ => stdMaxwellian 3)) =
      ∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k a n (P n))
        g.perturbation (fun x v => (velocityRepresentative (maxwellianPhase r x) v).re) :=
    Finset.sum_congr rfl fun n _ =>
      (collisionMoment_eq_Maxwellian_of_phase hK hk hs hγ.le hγ₁ hkin hr
        (g.component none) n _).symm
  refine hleft.trans (he.trans ?_)
  rw [integral_adjoint_source_eq_fourier hK hfwd hs₀ hs hγ hw₀ hkin Q' hQ' F μ D P a]
  simp_rw [show ∀ n, a.symbol n • phaseFourierCoeff s d n F =
      phaseFourierCoeff s d n (G.component a) from phaseFourierCoeff_adjointSourcePhase G a,
    ← show ∀ n, phaseFourierCoeff s d n (U.component a) =
      WeightedBesselPotentialSpace.ofSchwartz (a.symbol n • P n) from fun n =>
        phaseFourierCoeff_ofSchwartz_derivative U a n (P n) (by
          apply WeightedBesselPotentialSpace.toDistribution_injective
          rw [WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
          exact hP n)]

/-- `(∑ n ∈ D, ‖phaseFourierCoeff s w n u‖ * ‖phaseFourierCoeff t z n v‖)` is bounded above by
`‖u‖ * ‖v‖`. -/
private theorem sum_norm_phase_modes_mul_le {s t w z : ℝ} (D : Finset Λ)
    (u : PhaseL2 s w) (v : PhaseL2 t z) :
    (∑ n ∈ D, ‖phaseFourierCoeff s w n u‖ * ‖phaseFourierCoeff t z n v‖) ≤
      ‖u‖ * ‖v‖ := by
  let f (n : Λ) := ‖phaseFourierCoeff s w n u‖
  let g (n : Λ) := ‖phaseFourierCoeff t z n v‖
  have hsum {q z : ℝ} (h : PhaseL2 q z) :
      (∑ n ∈ D, ‖phaseFourierCoeff q z n h‖ ^ 2) ≤ ‖h‖ ^ 2 := by
    have he := UnitAddTorus.hasSum_sq_norm_mFourierCoeff h
    simpa only [← phaseFourierCoeff_eq] using
      (he.summable.sum_le_tsum D (fun _ _ => sq_nonneg _)).trans_eq he.tsum_eq
  refine (Real.sum_mul_le_sqrt_mul_sqrt D f g).trans ?_
  exact mul_le_mul
    ((Real.sqrt_le_sqrt (hsum u)).trans_eq (Real.sqrt_sq (norm_nonneg u)))
    ((Real.sqrt_le_sqrt (hsum v)).trans_eq (Real.sqrt_sq (norm_nonneg v)))
    (Real.sqrt_nonneg _) (norm_nonneg _)

/-- Assume `0 ≤ s`, `k ≤ k'`, and `derivativeWeight m₀ k a ≤ derivativeWeight m₀ k' a`. Then
`spatialCollisionWeakInclusion hs hw (phaseFourierCoeff s _ n (f.component a))` equals
`phaseFourierCoeff 0 _ n ((WeightedJet.inclusion hs hk f).component a)`. -/
private theorem sourceMode_inclusion_eq {s k k' : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hk : k ≤ k') (f : WeightedJet s m₀ k') (a : SpatialDerivative) (n : Λ)
    (hw : derivativeWeight m₀ k a ≤ derivativeWeight m₀ k' a) :
    spatialCollisionWeakInclusion hs hw (phaseFourierCoeff s _ n (f.component a)) =
      phaseFourierCoeff 0 _ n ((WeightedJet.inclusion hs hk f).component a) := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [toDistribution_spatialCollisionWeakInclusion, WeightedJet.toDistribution_coeff_inclusion]

/-- If `a = b`, then the norm of `(WeightedBesselPotentialSpace.ofSchwartz φ : H 0 a 2)` equals
the norm of `(WeightedBesselPotentialSpace.ofSchwartz φ : H 0 b 2)`. -/
private theorem norm_velocity_core_congr_weight {a b : ℝ} (h : a = b) (φ : S) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz φ : H 0 a 2)‖ =
      ‖(WeightedBesselPotentialSpace.ofSchwartz φ : H 0 b 2)‖ := by
  subst b
  rfl

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Each forward source component can be bounded by small multiples of the two dissipative
energies and a multiple of the background energy. -/
private theorem exists_forward_source_component_le {K : CollisionKernel 3} {s γ k α : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (a : SpatialDerivative)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < derivativeWeight m₀ k a)
    (hweight : (24 : ℝ) ≤ derivativeWeight m₀ k a - (3 + γ) / 2)
    (hα : 0 < α) (hαeq : α = angularCosineLoss K 2 / 32) :
    let I := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀.le le_rfl
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2)),
      g.SameTopCoeffs G → G.IsReal → ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P →
        (∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k a n (P n)) g.perturbation
          (fun _ => stdMaxwellian 3)).re ≤
          α / 2 * ‖(I U).component a‖ ^ 2 +
            α / 256 * ‖(I G).component a‖ ^ 2 + A * ‖g.component a‖ ^ 2 := by
  intro I
  let w := derivativeWeight m₀ k a
  let d := derivativeWeight m₀ (k + γ / 2) a
  let e := w + γ / 2 + 2 * s
  let μ := (stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM
  let M : H s e 2 := WeightedBesselPotentialSpace.ofSchwartz μ
  have hd : d = w + γ / 2 := by unfold d w derivativeWeight; ring
  have hw₀ : 0 ≤ w := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hd₀ : 9 / 2 < d := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hr : 9 / 2 < derivativeWeight m₀ k none := by
    linarith [le_max_left (4 + γ) (3 + γ + 2 * s), derivativeWeight_le_top m₀ k a]
  have hw' : 9 / 2 + γ / 2 + 2 * s < w := by linarith [le_max_right (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨C, hC, hB⟩ := exists_norm_Maxwellian_mode_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw'
  obtain ⟨Q, hQ⟩ : ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      ∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h := by
    rw [hd]
    obtain ⟨_, _, Q, _, hQ⟩ := exists_weightedCollisionFourierTest_extension
      hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
    exact ⟨Q, hQ⟩
  let ρ := 4 * (partnerAngularMoment K γ w).toReal
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hρsmall : ρ ≤ α / 16 := by
    have hp := partnerAngularMoment_le_geometric_angularCosineLoss hK hfwd hs₀.le hs 11
      (show (2 : ℝ) * (11 : ℕ) + 2 ≤ w - (3 + γ) / 2 by norm_num; exact hweight)
    norm_num at hp
    unfold ρ
    linarith
  have hwd : w ≤ d := by linarith
  have hLow : k ≤ k + γ / 2 := le_add_of_nonneg_right (by positivity)
  let I₀ := WeightedJet.inclusion (m₀ := m₀) hs₀.le hLow
  have hA := maxwellian_mode_bound_of_core (γ := γ) (C := C) hs₀.le hwd Q hQ (fun f h => by
    rw [norm_velocity_core_congr_weight hd f, norm_velocity_core_congr_weight hd h]
    exact hB f h)
  refine ⟨C ^ 2 / α, by positivity, fun g G U hg hG D P hP => ?_⟩
  have hI₀ : I₀ G = g := by
    apply WeightedJet.component_none_injective 0 m₀ k
    apply phaseFourierCoeff_injective 0 (derivativeWeight m₀ k none)
    funext n
    apply WeightedBesselPotentialSpace.toDistribution_injective
    exact (WeightedJet.toDistribution_coeff_inclusion hs₀.le hLow G none n).trans (hg n).symm
  rw [sum_adjoint_source_eq_modes hK hfwd hk hkin hs₀ hs hγ hγ₁ a hr hw₀ hd₀
    Q hQ g G U hg hG D P hP]
  let G₁ := (I G).component a
  let U₁ := (I U).component a
  let G₀ := g.component a
  have hpt (n : Λ) :
      (Q (phaseFourierCoeff s d n (G.component a)) M
        (phaseFourierCoeff s d n (U.component a))).re ≤
        (ρ * ‖phaseFourierCoeff 0 d n G₁‖ + C * ‖phaseFourierCoeff 0 w n G₀‖) *
        ‖phaseFourierCoeff 0 d n U₁‖ := by
    have hb := hA (phaseFourierCoeff s d n (G.component a))
      (phaseFourierCoeff s d n (U.component a))
    rw [sourceMode_inclusion_eq hs₀.le le_rfl G a n le_rfl,
      sourceMode_inclusion_eq hs₀.le hLow G a n hwd,
      sourceMode_inclusion_eq hs₀.le le_rfl U a n le_rfl, hI₀] at hb
    exact (Complex.re_le_norm _).trans hb
  simp only [Complex.re_sum]
  refine (Finset.sum_le_sum fun n _ => hpt n).trans ?_
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (sum_norm_phase_modes_mul_le D G₁ U₁) hρ)
    (mul_le_mul_of_nonneg_left (sum_norm_phase_modes_mul_le D G₀ U₁) hC)).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  exact frozen_Maxwellian_source_le_of_angular_loss hα (norm_nonneg _) (norm_nonneg _) hρsmall

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The Maxwellian source in (7.11) uses only half of the order-zero
loss and has a small coefficient on the frozen dissipation. -/
theorem exists_forward_source_modes_le {K : CollisionKernel 3} {s γ k α : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2)
    (hα : 0 < α) (hαeq : α = angularCosineLoss K 2 / 32) :
    let I := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀.le le_rfl
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2)),
      g.SameTopCoeffs G → G.IsReal → ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P →
        (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (P n)) g.perturbation
          (fun _ => stdMaxwellian 3)).re ≤
          α / 2 * (I U).energy + α / 256 * (I G).energy + A * g.energy := by
  intro I
  have hW (a : SpatialDerivative) := hw.trans_le (commonWeight_le m₀ k a)
  have hW' (a : SpatialDerivative) : 24 ≤ derivativeWeight m₀ k a - (3 + γ) / 2 :=
    hweight.trans (sub_le_sub_right (commonWeight_le m₀ k a) _)
  choose A hA hB using fun a => exists_forward_source_component_le hK hfwd hk hkin
    hs₀ hs hγ hγ₁ a (hW a) (hW' a) hα hαeq
  let R := {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}
  let a₂ (i : R) : SpatialDerivative := some (.inr i)
  let C := A none + ∑ i : R, A (a₂ i)
  have hC : 0 ≤ C := add_nonneg (hA none) (Finset.sum_nonneg fun _ _ => hA _)
  refine ⟨C, hC, fun g G U hg hG D P hP => ?_⟩
  have hr : 9 / 2 < derivativeWeight m₀ k none := by
    linarith [hW none, le_max_left (4 + γ) (3 + γ + 2 * s)]
  let L (a : SpatialDerivative) := ∑ n ∈ D, collisionMoment K n
    (adjointComponentTest m₀ k a n (P n)) g.perturbation (fun _ => stdMaxwellian 3)
  have he := sum_collisionMoment_weightedAdjointModeTest (m₀ := m₀) (k := k)
    hK hk hs hγ.le hγ₁ hkin hr (g.component none) (maxwellianPhase _) D P
  simp_rw [collisionMoment_eq_Maxwellian_of_phase hK hk hs hγ.le hγ₁ hkin hr (g.component none)]
    at he
  change (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
    g.perturbation (fun _ => stdMaxwellian 3)) = L none + ∑ i : R, L (a₂ i) at he
  have he' := congrArg Complex.re he
  rw [Complex.add_re, Complex.re_sum (s := (Finset.univ : Finset R))] at he'
  rw [he']
  have hb (a : SpatialDerivative) (ha : A a ≤ C) :
      (L a).re ≤ α / 2 * ‖(I U).component a‖ ^ 2 +
        α / 256 * ‖(I G).component a‖ ^ 2 + C * ‖g.component a‖ ^ 2 :=
    (hB a g G U hg hG D P hP).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (sq_nonneg _)))
  have h₀ := hb none (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hA (a₂ i)))
  have h₂ := Finset.sum_le_sum (s := (Finset.univ : Finset R)) fun i _ =>
    hb (a₂ i) (((Finset.single_le_sum (f := fun i : R => A (a₂ i))
      (fun j _ => hA (a₂ j)) (Finset.mem_univ i))).trans (le_add_of_nonneg_left (hA none)))
  refine (add_le_add h₀ h₂).trans_eq ?_
  simp only [WeightedJet.energy, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, a₂]
  ring

/-- A uniform constant bounds the adjoint source component by the product of the corresponding
jet-component norms. -/
private theorem exists_adjoint_source_component_le {K : CollisionKernel 3} {s γ k : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (a : SpatialDerivative)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < derivativeWeight m₀ k a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2)),
      g.SameTopCoeffs G → G.IsReal →
      ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P →
        ‖∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k a n (P n)) g.perturbation
          (fun _ => stdMaxwellian 3)‖ ≤ A * ‖G.component a‖ * ‖U.component a‖ := by
  let w := derivativeWeight m₀ k a
  let r := derivativeWeight m₀ k none
  let d := derivativeWeight m₀ (k + γ / 2) a
  let e := w + γ / 2 + 2 * s
  have hd : d = w + γ / 2 := by unfold d w derivativeWeight; ring
  have hr : 9 / 2 < r := by
    have hw' := derivativeWeight_le_top m₀ k a
    linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hw₀ : 0 ≤ w := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hd₀ : 9 / 2 < d := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  let μ := (stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM
  let M : H s e 2 := WeightedBesselPotentialSpace.ofSchwartz μ
  obtain ⟨A, hA, Q', hQb, hQ'⟩ := (show ∃ A : ℝ, 0 ≤ A ∧
      ∃ Q' : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
        (∀ f h, ‖Q' f M h‖ ≤ A * (‖f‖ * ‖h‖)) ∧
        ∀ f g h : S, Q' (WeightedBesselPotentialSpace.ofSchwartz f)
          (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
            weightedCollisionFourierTest K w f g h by
    rw [hd]
    obtain ⟨A, hA, Q, hQb, hQ⟩ := exists_weightedCollisionFourierTest_extension
      hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
    let Y : H s (w + γ / 2) 2 →L[ℂ] H 0 w 2 := spatialCollisionWeakInclusion hs₀.le
      (by linarith)
    let Y' : H s e 2 →L[ℂ] H 0 w 2 := spatialCollisionWeakInclusion hs₀.le
      (by dsimp [e]; linarith)
    let D' : H s e 2 →L[ℂ] H s (w + γ / 2) 2 := spatialCollisionWeakInclusion le_rfl
      (by dsimp [e]; linarith)
    let B := A * (‖Y‖ * (‖D' M‖ + ‖M‖) + ‖Y' M‖)
    refine ⟨B, by unfold B; positivity, Q, ?_, hQ⟩
    intro f h
    have hb := hQb f M h
    change ‖Q f M h‖ ≤ A * (‖Y f‖ * (‖D' M‖ + ‖M‖) + ‖f‖ * ‖Y' M‖) * ‖h‖ at hb
    calc
      _ ≤ A * ((‖Y‖ * ‖f‖) * (‖D' M‖ + ‖M‖) + ‖f‖ * ‖Y' M‖) * ‖h‖ :=
        hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_right (Y.le_opNorm f)
            (add_nonneg (norm_nonneg _) (norm_nonneg _))) _) hA) (norm_nonneg h))
      _ = _ := by unfold B; ring)
  refine ⟨A, hA, ?_⟩
  intro g G U hg hG D P hP
  rw [sum_adjoint_source_eq_modes hK hfwd hk hkin hs₀ hs hγ hγ₁ a hr hw₀ hd₀
    Q' hQ' g G U hg hG D P hP]
  exact norm_sum_collision_modes_le D (fun f h => Q' f M h) hA hQb
    (G.component a) (U.component a)


/-- The source term in the duality data is bounded by the dissipation norm of
the frozen perturbation and the same norm of the smooth adjoint test. -/
theorem exists_adjoint_source_modes_le {K : CollisionKernel 3} {s γ k : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2)),
      g.SameTopCoeffs G → G.IsReal →
      ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P →
        ‖∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (P n)) g.perturbation
          (fun _ => stdMaxwellian 3)‖ ≤ A * ‖G.val‖ * ‖U.val‖ := by
  have hW (a : SpatialDerivative) :
      3 / 2 + max (4 + γ) (3 + γ + 2 * s) < derivativeWeight m₀ k a :=
    hw.trans_le (commonWeight_le m₀ k a)
  choose A hA hB using fun a => exists_adjoint_source_component_le hK hfwd hk hkin
    hs₀ hs hγ hγ₁ a (hW a)
  let R := {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}
  let a₂ (i : R) : SpatialDerivative := some (.inr i)
  let C := A none + ∑ i : R, A (a₂ i)
  have hC : 0 ≤ C := add_nonneg (hA none) (Finset.sum_nonneg fun _ _ => hA _)
  refine ⟨C, hC, ?_⟩
  intro g G U hg hG D P hP
  have hr : 9 / 2 < derivativeWeight m₀ k none := by
    linarith [hW none, le_max_left (4 + γ) (3 + γ + 2 * s)]
  let L (a : SpatialDerivative) := ∑ n ∈ D, collisionMoment K n
    (adjointComponentTest m₀ k a n (P n)) g.perturbation (fun _ => stdMaxwellian 3)
  have he := sum_collisionMoment_weightedAdjointModeTest (m₀ := m₀) (k := k)
    hK hk hs hγ.le hγ₁ hkin hr (g.component none) (maxwellianPhase _) D P
  simp_rw [collisionMoment_eq_Maxwellian_of_phase hK hk hs hγ.le hγ₁ hkin hr (g.component none)]
    at he
  change (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
    g.perturbation (fun _ => stdMaxwellian 3)) = L none + ∑ i : R, L (a₂ i) at he
  rw [he]
  have hb (a : SpatialDerivative) : ‖L a‖ ≤ A a * ‖G.val‖ * ‖U.val‖ :=
    (hB a g G U hg hG D P hP).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (G.norm_component_le a) (hA a))
        (U.norm_component_le a) (norm_nonneg _) (mul_nonneg (hA a) (norm_nonneg _)))
  calc
    _ ≤ ‖L none‖ + ‖∑ i : R, L (a₂ i)‖ := norm_add_le _ _
    _ ≤ A none * ‖G.val‖ * ‖U.val‖ + ∑ i : R, A (a₂ i) * ‖G.val‖ * ‖U.val‖ :=
      add_le_add (hb none) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb (a₂ i)))
    _ = _ := by unfold C; rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]


end KineticTheory.Boltzmann.AMSY
