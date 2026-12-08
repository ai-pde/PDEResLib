import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».SharedWeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CollisionLimit

/-! # The weak equation with a frozen first collision input -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open WeakSolutions

local notation "V" => Vel 3
local notation "Phase" => PhaseSpace 3 3

/-- The spatial integral of the bilinear cutoff collision pairing. -/
def frozenCutoffPhaseCollision (K : CollisionKernel 3) (ε : ℝ)
    (f g h : Phase → ℝ) : ℝ :=
  ∫ x : V, Cutoff.weakCollision (K.angularTruncation ε)
    (fun v => f (x, v)) (fun v => g (x, v)) (fun v => h (x, v))

/-- The compact physical weak formulation of the frozen iteration (5.2). -/
def IsWeakFrozenSolutionF (K : CollisionKernel 3) (T : ℝ) (g₀ : Phase → ℝ)
    (f g : ℝ → Phase → ℝ) : Prop :=
  Measurable g₀ ∧ Measurable (fun y : ℝ × Phase => f y.1 y.2) ∧
    Measurable (fun y : ℝ × Phase => g y.1 y.2) ∧
    ∀ φ : PhysicalTest T,
      let ν := volume.restrict (Ioo 0 T)
      let S (t : ℝ) := ∫ z, g t z * φ.freeDerivative t z
      let I (z : Phase) := g₀ z * φ.toFun (0, z)
      let Q (ε t : ℝ) := frozenCutoffPhaseCollision K ε (f t) (g t) (fun z => φ.toFun (t, z))
      Integrable S ν ∧ Integrable I ∧ (∀ ε > 0, Integrable (Q ε) ν) ∧
        Tendsto (fun ε => ∫ t, Q ε t ∂ν) (𝓝[>] 0) (𝓝 (-(∫ t, S t ∂ν) - ∫ z, I z))

private theorem frozenCutoffPhaseCollision_mulGaussianGauge {T : ℝ} (φ : PhysicalTest T)
    (K : CollisionKernel 3) (ρ κ ε t : ℝ) (F G : ℝ → Phase → ℝ) :
    frozenCutoffPhaseCollision K ε (F t) (G t)
        (fun z => (φ.mulGaussianGauge ρ κ).toFun (t, z)) =
      modifiedCutoffPhaseCollision K ε ρ κ t (gaussianProfile ρ κ F t)
        (gaussianProfile ρ κ G t) (fun z => φ.toFun (t, z)) := by
  unfold frozenCutoffPhaseCollision modifiedCutoffPhaseCollision modifiedCutoffWeakCollision
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hF : (fun v => muKappa ρ κ t v * gaussianProfile ρ κ F t (x, v)) =
      fun v => F t (x, v) := funext fun v => muKappa_mul_gaussianProfile ρ κ F t (x, v)
  have hG : (fun v => muKappa ρ κ t v * gaussianProfile ρ κ G t (x, v)) =
      fun v => G t (x, v) := funext fun v => muKappa_mul_gaussianProfile ρ κ G t (x, v)
  have he : (fun v => (φ.mulGaussianGauge ρ κ).toFun (t, (x, v))) =
      fun v => (muKappa ρ κ t v)⁻¹ * φ.toFun (t, (x, v)) := by
    funext v
    change gaussianGauge ρ κ (t, (x, v)) * φ.toFun (t, (x, v)) = _
    rw [muKappa, Real.exp_neg, inv_inv]
    rfl
  dsimp only
  rw [hF, hG, he]

/-- Gaussian conjugation of (5.2), as a compact tested equation with damping. -/
theorem IsWeakFrozenSolutionF.hasGaussianPhaseWeakEquation
    {K : CollisionKernel 3} {T ρ κ : ℝ} {g₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ}
    (h : IsWeakFrozenSolutionF K T g₀ F G)
    (hLoc : LocallyIntegrable (fun y : ℝ × Phase => gaussianProfile ρ κ G y.1 y.2)
      ((volume.restrict (Ioo 0 T)).prod volume)) :
    HasPhaseWeakEquation 3 T (fun z => gaussianGauge ρ κ (0, z) * g₀ z)
      (gaussianProfile ρ κ G) (fun φ =>
        compactModifiedCollision K ρ κ (fun y => gaussianProfile ρ κ F y.1 y.2)
          (fun y => gaussianProfile ρ κ G y.1 y.2) φ -
          ∫ t in Ioo 0 T, ∫ z, gaussianProfile ρ κ G t z *
            (κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z))) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 T)
  let g := gaussianProfile ρ κ G
  let g₀' (z : Phase) := gaussianGauge ρ κ (0, z) * g₀ z
  have hm := (contDiff_gaussianGauge ρ κ).continuous.measurable
  refine ⟨(hm.comp (measurable_const.prodMk measurable_id)).mul h.1,
    hm.mul h.2.2.1, fun φ => ?_⟩
  let ψ := sharedPhysicalTest φ
  obtain ⟨_, _, _, hQ⟩ := h.2.2.2 (ψ.mulGaussianGauge ρ κ)
  let S (t : ℝ) := ∫ z, g t z * φ.freeDerivative t z
  let D (t : ℝ) := ∫ z, g t z * (κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z))
  have hS : Integrable (fun y : ℝ × Phase => g y.1 y.2 * φ.freeDerivative y.1 y.2)
      (ν.prod volume) :=
    hLoc.integrable_smul_right_of_hasCompactSupport φ.continuous_freeDerivative
      φ.hasCompactSupport_freeDerivative
  have hD : Integrable (fun y : ℝ × Phase => g y.1 y.2 *
      (κ * (1 + ‖y.2.2‖ ^ 2) * φ.toFun y)) (ν.prod volume) :=
    hLoc.integrable_smul_right_of_hasCompactSupport
      ((by fun_prop : Continuous fun y : ℝ × Phase => κ * (1 + ‖y.2.2‖ ^ 2)).mul
        φ.smooth.continuous) φ.compact.mul_left
  have hSD : (fun t => ∫ z, G t z * (ψ.mulGaussianGauge ρ κ).freeDerivative t z)
      =ᵐ[ν] fun t => S t - D t := by
    filter_upwards [hS.prod_right_ae, hD.prod_right_ae] with t htS htD
    rw [← integral_sub htS htD]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only
      rw [freeDerivative_mulGaussianGauge]
      change G t z * (gaussianGauge ρ κ (t, z) *
        (φ.freeDerivative t z - κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z))) = _
      dsimp only [g, gaussianProfile]
      ring
  have hI : (∫ z, g₀ z * (ψ.mulGaussianGauge ρ κ).toFun (0, z)) =
      ∫ z, g₀' z * φ.toFun (0, z) := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change g₀ z * (gaussianGauge ρ κ (0, z) * φ.toFun (0, z)) = _
      dsimp only [g₀']
      ring
  refine ⟨hS.integral_prod_left, ?_⟩
  have he := hQ.limUnder_eq
  simp only [frozenCutoffPhaseCollision_mulGaussianGauge] at he
  rw [integral_congr_ae hSD, integral_sub hS.integral_prod_left hD.integral_prod_left, hI] at he
  change -(∫ t, S t ∂ν) = (∫ z, g₀' z * φ.toFun (0, z)) + (_ - ∫ t, D t ∂ν)
  rw [show compactModifiedCollision K ρ κ (fun y => gaussianProfile ρ κ F y.1 y.2)
      (fun y => g y.1 y.2) φ = _ from he]
  ring

end KineticTheory.Boltzmann.AMUXY.ARMA
