import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.LowerTrace
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.LowerWeight.EnergyMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Inclusions
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.Uniqueness
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.NonNegativity.SignedTransport
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Uniqueness

/-! # The lower-weight forms for framework uniqueness -/

open MeasureTheory PDEResLib Set
open scoped SchwartzMap NNReal ENNReal InnerProductSpace RealInnerProductSpace
  PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff


/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
local notation "U[" s "," m "," k "]" => RealPhaseSobolev s m k
local notation "LowerPivot" => Lp (Lp ℝ 2 (volume : Measure (Vel 3))) 2 μ

/-- The lower-weight test space of framework uniqueness: square-integrable spatial fields of
real velocity distributions of order `s` at weight `d`. Its instances are declared once, by
name, below. -/
abbrev ForwardLowerTrialSpace (s d : ℝ) :=
  Lp (WeightedBesselPotentialSpace.realSubmodule (Vel 3) s d) 2 (volume : Measure Position)

instance ForwardLowerTrialSpace.instNormedAddCommGroup (s d : ℝ) :
    NormedAddCommGroup (ForwardLowerTrialSpace s d) :=
  Lp.instNormedAddCommGroup

instance ForwardLowerTrialSpace.instNormedSpace (s d : ℝ) :
    NormedSpace ℝ (ForwardLowerTrialSpace s d) :=
  Lp.instNormedSpace

local notation "V[" s "," d "]" => ForwardLowerTrialSpace s d

/-- The inclusion into the lower test space uses just the zeroth phase component.
The weighted derivatives are determined by that component, so it is injective. -/
def forwardLowerInclusion {s k d : ℝ} {m₀ : ℝ≥0}
    (hd : d ≤ derivativeWeight m₀ k none) : U[s, m₀, k] →L[ℝ] V[s, d] :=
  (lowerPhaseEnergyComponent hd).comp (RealPhaseSobolev.toComplexL s m₀ k)

theorem forwardLowerInclusion_injective {s k d : ℝ} {m₀ : ℝ≥0}
    (hd : d ≤ derivativeWeight m₀ k none) :
    Function.Injective (forwardLowerInclusion (s := s) hd) := by
  intro u v he
  apply RealPhaseSobolev.ext
  apply PhaseSobolev.derivative_none_injective s m₀ k
  apply Lp.ext
  have h₁ := ae_lowerRealPhaseComponent none hd u.isReal_toComplex
  have h₂ := ae_lowerRealPhaseComponent none hd v.isReal_toComplex
  have h₃ : lowerRealPhaseComponent none hd u.toComplex = lowerRealPhaseComponent none hd
      v.toComplex := he
  filter_upwards [h₁, h₂, ae_of_all μ (fun x => congrArg (fun f : V[s, d] => f x) h₃)]
    with x hu hv hx
  exact WeightedBesselPotentialSpace.toDistribution_injective
    (hu.symm.trans ((congrArg (fun f => f.val.toDistribution) hx).trans hv))

/-- Lower-weight transport in the test slot convention of `WeakerTriple`. -/
def forwardLowerSkew {s γ w k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i))) :
    V[s, w + γ / 2] →L[ℝ] U[s, m₀, k + γ / 2] →L[ℝ] ℝ :=
  let H := phaseSignGelfandBetween μ hs (show w ≤ w + γ / 2 by linarith)
  let E := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  let L := (phaseTransport m₀ k w htr).comp ((RealPhaseSobolev.toComplexL 0 m₀ k).comp E)
  let A := (ContinuousLinearMap.compL ℝ U[s, m₀, k + γ / 2] LowerPivot ℝ).flip L
  Neg.neg (A.comp ((innerSL ℝ).comp H.ι))

/-- The lower transport form on a separated test gives the same transposed
transport moment as the physical equation. -/
theorem forwardLowerSkew_eq_moment {s γ w k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i)))
    (u : U[s, m₀, k + γ / 2]) (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ)) :
    let E := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let χ := (weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM Complex.ofRealCLM
    forwardLowerSkew hs hγ htr (phaseEnergyTest s (w + γ / 2) n c φ) u =
      (star c * (E u).toComplex.moment n (transportTest n χ)).re := by
  intro E χ
  let H := phaseSignGelfandBetween μ hs (show w ≤ w + γ / 2 by linarith)
  let z := H.ι (phaseEnergyTest s (w + γ / 2) n c φ)
  let f := E u
  let v := phaseTransport m₀ k w htr f.toComplex
  change -⟪z, v⟫_ℝ = _
  rw [real_inner_comm v z]
  have hf := phaseTransport_inner_test hs (show w ≤ w + γ / 2 by linarith)
    htr f.toComplex f.isReal_toComplex n c φ
  exact (congrArg (- ·) hf).trans (neg_neg _)

/-- At the lower pivot the spatial transport form is still exactly skew. -/
theorem forwardLowerSkew_diagonal {s γ w k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ)
    (hd : w + γ / 2 ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i)))
    (u : U[s, m₀, k + γ / 2]) :
    forwardLowerSkew hs hγ htr (forwardLowerInclusion hd u) u = 0 := by
  let hwd : w ≤ w + γ / 2 := by linarith
  let hkl : k ≤ k + γ / 2 := by linarith
  let H := phaseSignGelfandBetween μ hs hwd
  let p := forwardRealInclusion hs hkl u
  have hp : p.toComplex.SameFunction u.toComplex := fun n =>
    PhaseSobolev.toDistribution_coeff_inclusion hs hkl u.toComplex none n
  have hEq : H.ι (forwardLowerInclusion hd u) = lowerRealPhasePivot hw p.toComplex :=
    phaseSignGelfand_lowerPhaseEnergyComponent hs hwd hw hd p.isReal_toComplex u.isReal_toComplex hp
  change -⟪H.ι (forwardLowerInclusion hd u), phaseTransport m₀ k w htr p.toComplex⟫_ℝ = 0
  rw [hEq, real_inner_comm]
  exact neg_eq_zero.mpr (phaseTransport_inner_pivot_eq_zero hw htr p.toComplex p.isReal_toComplex)

/-- The lower-order collision pairing pulled back along the maps in the forward formulation. -/
private def forwardLowerCollisionLinear {X F G H W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : F →L[ℝ] G →L[ℝ] H →L[ℝ] ℝ) (L : X →L[ℝ] F) (J : W →L[ℝ] G) :
    X →L[ℝ] W →L[ℝ] H →L[ℝ] ℝ :=
  let A := (ContinuousLinearMap.compL ℝ W G (H →L[ℝ] ℝ)).flip J
  A.comp (C.comp L)

private def lowerCollisionBackgroundMap {K : CollisionKernel 3} {s γ w k : ℝ} {m₀ : ℝ≥0}
    (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none) :
    PhaseSobolev 0 m₀ k →L[ℝ] U[s, m₀, k + γ / 2] →L[ℝ] V[s, w + γ / 2] →L[ℝ] ℝ :=
  forwardLowerCollisionLinear (integrateVelocityForm μ Q.pairing)
    (lowerBackgroundComponent (s := 0) hd) (forwardLowerInclusion (s := s) he)

private def lowerCollisionRestoredMap {K : CollisionKernel 3} {s γ w k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀)
    (R : ℕ) (M : ℝ) :
    U[s, m₀, k + γ / 2] →L[ℝ] V[s, w + γ / 2] →L[ℝ] ℝ :=
  let E := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  let P := (RealPhaseSobolev.toComplexL 0 m₀ k).comp E
  (polynomialLowerCorrection hs hγ Q hd he hw hk R M).comp P

/-- The lower form of the frozen collision, restored Maxwellian collision and cutoff. -/
def forwardLowerCollision {K : CollisionKernel 3} {s γ w k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀)
    (R : ℕ) (M : ℝ) (g : PhaseSobolev 0 m₀ k) :
    U[s, m₀, k + γ / 2] →L[ℝ] V[s, w + γ / 2] →L[ℝ] ℝ :=
  -(lowerCollisionBackgroundMap Q hd he (g + maxwellianState 0 m₀ k)) -
    lowerCollisionRestoredMap hs hγ Q hd he hw hk R M

/-- Test the lower Gårding form against the corresponding physical collision
and cutoff moments. -/
theorem forwardLowerCollision_eq_moment {K : CollisionKernel 3} {s γ w k M : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hKmeas : Measurable K.kin)
    (hs : 0 ≤ s) (hs₁ : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw₀ : 9 / 2 < w)
    (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀)
    (R : ℕ) (g : PhaseSobolev 0 m₀ k) (hg : g.IsReal) (u : U[s, m₀, k + γ / 2])
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ)) :
    let E := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let p := (E u).toComplex
    let χ := (weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM Complex.ofRealCLM
    forwardLowerCollision hs hγ Q hd he hw hk R M g u
        (phaseEnergyTest s (w + γ / 2) n c φ) =
      -(star c * collisionMoment K n χ g.density p.perturbation).re +
        (star c * polynomialPhaseCorrection K R M n χ (p.derivative none)).re := by
  intro E p χ
  let x := phaseEnergyTest s (w + γ / 2) n c φ
  let C := integrateVelocityForm μ Q.pairing
  let G := lowerBackgroundComponent (s := 0) hd
  let J := lowerPhaseEnergyComponent (s := s) he
  let P := polynomialLowerCorrection hs hγ Q hd he hw hk R M
  have hSame : p.SameFunction u.toComplex := fun i =>
    PhaseSobolev.toDistribution_coeff_inclusion hs (show k ≤ k + γ / 2 by linarith) u.toComplex
        none i
  have hC := frozen_lowerCollision_eq_test hK hKmeas hs hs₁ hγ hγ₁ hkin hw₀
    Q hd he g p u.toComplex hg u.isReal_toComplex hSame n c φ
  have hP := polynomialLowerCorrection_eq_test hK hKmeas hs hs₁ hγ hγ₁ hkin hw₀
    Q hd he hw hk R M p (E u).isReal_toComplex n c φ
  change -C (G (g + maxwellianState 0 m₀ k)) (J u.toComplex) x - P p x = _
  exact (congrArg₂ (fun a b : ℝ => -a - b) hC hP).trans (by rw [sub_neg_eq_add])

/-- The lower Gårding form represents the negative of the two physical collision
moments plus the cutoff moment. -/
theorem forwardLowerCollision_eq_physical_moment {K : CollisionKernel 3}
    {s γ w k M : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hKmeas : Measurable K.kin)
    (hs : 0 ≤ s) (hs₁ : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw₀ : 9 / 2 < w)
    (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀)
    (R : ℕ) (g : PhaseSobolev 0 m₀ k) (hg : g.IsReal) (u : U[s, m₀, k + γ / 2])
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ)) :
    let E := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let p := (E u).toComplex
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk p)
    let χ := (weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM Complex.ofRealCLM
    forwardLowerCollision hs hγ Q hd he hw hk R M g u
        (phaseEnergyTest s (w + γ / 2) n c φ) =
      (star c * ((M : ℂ) * z.moment n χ -
        (collisionMoment K n χ g.density p.perturbation +
          collisionMoment K n χ p.perturbation (fun _ => stdMaxwellian 3)))).re := by
  intro E p z χ
  let r := derivativeWeight m₀ k none
  have hz : z.moment n χ = phaseMomentCLM r n χ
      ((weightedVelocityCutoff R r).compLpL 2 volume (p.derivative none)) :=
    congrArg (phaseMomentCLM r n χ) (gaussianSpatialEmbedding_cutoff_derivative R hk p none)
  have h := forwardLowerCollision_eq_moment (M := M) hK hKmeas hs hs₁ hγ hγ₁ hkin hw₀
    Q hd he hw hk R g hg u n c φ
  dsimp only at h
  refine h.trans ?_
  rw [polynomialPhaseCorrection, ← hz]
  change -(star c * collisionMoment K n χ g.density p.perturbation).re +
      (star c * ((M : ℂ) * z.moment n χ -
        collisionMoment K n χ p.perturbation (fun _ => stdMaxwellian 3))).re = _
  simp only [mul_sub, mul_add, Complex.add_re, Complex.sub_re]
  ring

/-- If `g` belongs to $L^\infty$ with respect to `ν`, then the map `fun t => -A (g t + x) - B`
belongs to $L^\infty$ with respect to `ν`. -/
private theorem memLp_affine_lower_form {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (A : X →L[ℝ] Y) (B : Y) (x : X)
    {g : ℝ → X} (hg : MemLp g ⊤ ν) :
    MemLp (fun t => -A (g t + x) - B) ⊤ ν :=
  ((A.comp_memLp' (hg.add (memLp_const x))).neg).sub (memLp_const B)

theorem memLp_forwardLowerCollision {K : CollisionKernel 3} {s γ w k : ℝ} {m₀ : ℝ≥0}
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀)
    (R : ℕ) (M : ℝ) {g : ℝ → PhaseSobolev 0 m₀ k} (hg : MemLp g ⊤ ν) :
    MemLp (fun t => forwardLowerCollision hs hγ Q hd he hw hk R M (g t)) ⊤ ν := by
  let X := PhaseSobolev 0 m₀ k
  let Y := U[s, m₀, k + γ / 2] →L[ℝ] V[s, w + γ / 2] →L[ℝ] ℝ
  let A : X →L[ℝ] Y := lowerCollisionBackgroundMap Q hd he
  let B : Y := lowerCollisionRestoredMap hs hγ Q hd he hw hk R M
  letI : NormedAddCommGroup Y := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ Y := ContinuousLinearMap.toNormedSpace
  have h := memLp_affine_lower_form A B (maxwellianState 0 m₀ k) hg
  refine MemLp.ae_eq ?_ h
  exact ae_of_all ν fun _ => rfl

end KineticTheory.Boltzmann.AMSY
