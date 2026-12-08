import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeCollisionForm
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeSchwartzApprox
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeEnergyPivot
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Collision.CollisionPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.EnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.GraphCore
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.CollisionEnergyBound
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.MaxwellianSourceModes

/-! # The forward collision diagonal on the physical smooth tests -/

section

/-! ## The forward collision energy (7.11) on finitely many spatial modes -/

open MeasureTheory PDEResLib Set
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "Λ" => (Fin 3 → ℤ)
local notation "S" => 𝓢(Vel 3, ℂ)
local notation "J[" s "," m "," k "]" => PhaseSobolev s m k
local notation "V[" m "," k "]" => PhaseSobolev 1 m (k + 3 * m)

set_option synthInstance.maxHeartbeats 160000 in
theorem PhaseSobolev.continuous_energy (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Continuous (fun u : PhaseSobolev s m₀ k => u.energy) := by
  simp only [← norm_sq_weightedEnergyEmbedding]
  exact (weightedEnergyEmbedding s m₀ k).continuous.norm.pow 2

end KineticTheory.Boltzmann.AMSY
end

end

open PDEResLib MeasureTheory Set
open scoped NNReal ENNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
local notation "W[" s "," γ "," m "," k "]" => RealPhaseSobolev s m (k + γ / 2)

/-- Assume `0 ≤ z`, `0 ≤ d`, `0 ≤ α`, `0 ≤ A`, `g ≤ δ`, `x + α * d + β * e ≤ A * (1 + g + (1 + G)
^ 2) * z`, and `y ≤ α / 2 * d + α / 256 * d + B * z`. Then `(x + y) + α / 4 * d + β * e` is
bounded above by `(A * (3 + δ) + B + 2 * A * G ^ 2) * z`. -/
private theorem add_forward_collision_diagonals {x y z d e g G α β A B δ : ℝ}
    (hz : 0 ≤ z) (hd : 0 ≤ d) (hα : 0 ≤ α) (hA : 0 ≤ A) (hg : g ≤ δ)
    (hx : x + α * d + β * e ≤ A * (1 + g + (1 + G) ^ 2) * z)
    (hy : y ≤ α / 2 * d + α / 256 * d + B * z) :
    (x + y) + α / 4 * d + β * e ≤ (A * (3 + δ) + B + 2 * A * G ^ 2) * z := by
  have h₁ : 1 + g + (1 + G) ^ 2 ≤ 3 + δ + 2 * G ^ 2 := by
    nlinarith [sq_nonneg (G - 1)]
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hA) hz
  have h₃ := mul_nonneg hα hd
  nlinarith only [hx, hy, h₂, h₃]

/-- The frozen collision diagonal and the restored Maxwellian bound combine on
the forward trial space, with a constant independent of the smooth test's support. -/
theorem exists_forward_collision_diagonal_on_core
    {K : CollisionKernel 3} {s γ k α β δ A : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hα : 0 < α) (hαeq : α = angularCosineLoss K 2 / 32)
    (hA : 0 ≤ A) (hEnergy : CollisionEnergyDissipationBound K hs₀.le γ k δ α β A m₀)
    (Q : ForwardPolynomialCollision K s γ k m₀ hs₀.le hγ.le) :
    let I := forwardRealInclusion (m₀ := m₀) hs₀.le (show k ≤ k + γ / 2 by linarith)
    let J := PhaseSobolev.inclusion (s := 0) (t := s) (m₀ := m₀) (k := k + γ / 2)
      (l := k + γ / 2) hs₀.le le_rfl
    let U := forwardTrialToDissipation m₀ k hs.le hm
    let E := forwardDissipationToEnergy m₀ k hs₀.le hγ.le
    ∃ D, ∀ (g : W[s, γ, m₀, k]) (v : ForwardTrialSpace m₀ k) (A₀ : Finset Modes) (ψ : Modes → S),
      (I g).toComplex.HasNonnegativeDensity → ‖(I g).toComplex‖ ≤ δ →
      HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ → (∀ n ∉ A₀, ψ n = 0) →
      let u := U v
      (Q.background g + Q.maxwellian) u v + α / 4 * (J u.toComplex).energy + β * u.toComplex.energy
          ≤
        (D + 2 * A * ‖g.toComplex‖ ^ 2) * ‖E u‖ ^ 2 := by
  intro I J U E
  have hS := @exists_forward_source_modes_le K s γ k α B m₀
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hweight hα hαeq
  dsimp only at hS
  obtain ⟨D₀, _, hS⟩ := hS
  refine ⟨A * (3 + δ) + D₀, ?_⟩
  intro G v A₀ ψ hPos hSmall hψ hψ₀ u
  let g := (I G).toComplex
  let f := (I u).toComplex
  have hIG : g.SameFunction G.toComplex := fun n =>
    PhaseSobolev.toDistribution_coeff_inclusion hs₀.le (show k ≤ k + γ / 2 by linarith) G.toComplex
        none n
  have hIu : f.SameFunction u.toComplex := fun n =>
    PhaseSobolev.toDistribution_coeff_inclusion hs₀.le (show k ≤ k + γ / 2 by linarith) u.toComplex
        none n
  have hψ' : HasSchwartzTopCoeffs u.toComplex ψ :=
    hasSchwartzTopCoeffs_inclusion hs.le (add_le_add (le_refl k) hm) hψ
  have h₁ := hEnergy g f G.toComplex u.toComplex hIG hIu G.isReal_toComplex u.isReal_toComplex hPos
      hSmall A₀ ψ hψ' hψ₀
  have h₂ := hS f u.toComplex u.toComplex hIu u.isReal_toComplex A₀ ψ hψ'
  have h₃ := Q.eq_moments G u v A₀ ψ hψ hψ₀
  dsimp only at h₃
  have hq : (Q.background G + Q.maxwellian) u v =
      (∑ n ∈ A₀, (collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        g.density f.perturbation).re) +
      (∑ n ∈ A₀, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        f.perturbation (fun _ => stdMaxwellian 3)).re := by
    simpa only [add_apply, Complex.add_re,
      Finset.sum_add_distrib, Complex.re_sum] using h₃
  have hE : ‖E u‖ ^ 2 = f.energy := norm_sq_realForwardEnergyEquiv (I u)
  have h := add_forward_collision_diagonals (adjoint_energy_nonneg f)
    (adjoint_energy_nonneg (J u.toComplex)) hα.le hA hSmall h₁ h₂
  exact (congrArg (fun x => x + α / 4 * (J u.toComplex).energy + β * u.toComplex.energy)
      hq).le.trans
    (h.trans_eq (congrArg (fun x => (A * (3 + δ) + D₀ + 2 * A * ‖G.toComplex‖ ^ 2) * x) hE.symm))

/-- Assume `core` is dense, `e` is continuous, `d` is continuous, and `∀ v ∈ core, A (I v) v + a *
e (I v) + b * d (I v) ≤ C * ‖L (I v)‖ ^ 2`. Then for every `v`, `A (I v) v + a * e (I v) + b * d
(I v)` is bounded above by `C * ‖L (I v)‖ ^ 2`. -/
private theorem collision_diagonal_of_dense {V W H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {core : Set V} (hS : Dense core)
    (I : V →L[ℝ] W) (L : W →L[ℝ] H) (A : W →L[ℝ] V →L[ℝ] ℝ)
    {e d : W → ℝ} (he : Continuous e) (hd : Continuous d) {a b C : ℝ}
    (hc : ∀ v ∈ core, A (I v) v + a * e (I v) + b * d (I v) ≤ C * ‖L (I v)‖ ^ 2) :
    ∀ v, A (I v) v + a * e (I v) + b * d (I v) ≤ C * ‖L (I v)‖ ^ 2 := by
  have hA := (A.continuous.comp I.continuous).clm_apply continuous_id
  have hleft := (hA.add ((he.comp I.continuous).const_mul a)).add
    ((hd.comp I.continuous).const_mul b)
  have hright := ((L.continuous.comp I.continuous).norm.pow 2).const_mul C
  exact fun v => closure_minimal hc (isClosed_le hleft hright) (hS v)

/-- The collision diagonal bound on the trial space before cutoff absorption. -/
def ForwardCollisionDiagonalBound {K : CollisionKernel 3} {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (Q : ForwardPolynomialCollision K s γ k m₀ hs₀ hγ) (α β δ A D : ℝ) : Prop :=
  let I := forwardRealInclusion (m₀ := m₀) hs₀ (show k ≤ k + γ / 2 by linarith)
  let J := PhaseSobolev.inclusion (s := 0) (t := s) (m₀ := m₀) (k := k + γ / 2)
    (l := k + γ / 2) hs₀ le_rfl
  let U := forwardTrialToDissipation m₀ k hs₁ hm
  let E := forwardDissipationToEnergy m₀ k hs₀ hγ
  ∀ (g : W[s, γ, m₀, k]) (v : ForwardTrialSpace m₀ k),
    (I g).toComplex.HasNonnegativeDensity → ‖(I g).toComplex‖ ≤ δ →
    let u := U v
    Q.background g u v + Q.maxwellian u v + α / 4 * (J u.toComplex).energy + β * u.toComplex.energy
        ≤
      (D + 2 * A * ‖g.toComplex‖ ^ 2) * ‖E u‖ ^ 2

/-- Extend the forward collision diagonal from the smooth form core by continuity. -/
theorem exists_forward_collision_diagonal
    {K : CollisionKernel 3} {s γ k α β δ A : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hα : 0 < α) (hαeq : α = angularCosineLoss K 2 / 32)
    (hA : 0 ≤ A) (hEnergy : CollisionEnergyDissipationBound K hs₀.le γ k δ α β A m₀)
    (Q : ForwardPolynomialCollision K s γ k m₀ hs₀.le hγ.le) :
    ∃ D, ForwardCollisionDiagonalBound hs₀.le hs.le hγ.le hm Q α β δ A D := by
  have h := @exists_forward_collision_diagonal_on_core K s γ k α β δ A B m₀
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hweight hm hα hαeq hA hEnergy Q
  dsimp only at h
  obtain ⟨D, hD⟩ := h
  refine ⟨D, ?_⟩
  intro g v hPos hSmall
  let J := PhaseSobolev.inclusion (s := 0) (t := s) (m₀ := m₀) (k := k + γ / 2)
    (l := k + γ / 2) hs₀.le le_rfl
  let U := forwardTrialToDissipation m₀ k hs.le hm
  let E := forwardDissipationToEnergy m₀ k hs₀.le hγ.le
  let Qg := Q.background g + Q.maxwellian
  let q (u : W[s, γ, m₀, k]) := (J u.toComplex).energy
  let r (u : W[s, γ, m₀, k]) := u.toComplex.energy
  have hq : Continuous q := (PhaseSobolev.continuous_energy 0 m₀ (k + γ / 2)).comp
    (J.continuous.comp continuous_subtype_val)
  have hr : Continuous r := (PhaseSobolev.continuous_energy s m₀ (k + γ / 2)).comp
    continuous_subtype_val
  have h := collision_diagonal_of_dense (dense_forwardTrial_schwartz m₀ k) U E Qg hq hr
    (fun w ⟨A₀, ψ, hψ, hψ₀⟩ => hD g w A₀ ψ hPos hSmall hψ hψ₀) v
  exact h

end KineticTheory.Boltzmann.AMSY
