import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Mollification.ConvolutionAction
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Mollification.ConvolutionDerivative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.VelocityRegularization

/-! # Position mollification and velocity truncation for transport testing

The regularization `A = (position mollifier) ∘ (velocity cutoff)` used to prove the component energy
identity (`Energy/Transport/Forms/ComponentEnergy.lean`). It acts consistently on the order-zero
collision graph, on the pivot `L²(ℝ⁶)` and on the compact test core. Transport composed with it is a
bounded operator `T = ∑ᵢ (∂ᵢ η) * (vᵢ χ_n ·)`. This operator is skew-adjoint, commutes with `A`, and
has zero diagonal `⟨T u, A u⟩ = 0`. On compact tests it is the transport of the regularized test.

## Main definitions and results

* `transportRegularization`, `transportRegularizationL2`, `transportRegularizationCore`.
* `regularizedTransportL2`, `inner_regularizedTransportL2`, `inner_regularizedTransportL2_diagonal`,
  `regularizedTransportL2_smoothGraphLinear`.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "H" => PhaseL2 3 3
local notation "W" => PlainCollisionGraph
local notation "X" => smoothCollisionCore
local notation "J" => plainFieldL2
local notation "e" => fun i : Fin 3 => (EuclideanSpace.single i 1 : V)

/-! ### The regularization on the graph, the pivot and the test core -/

/-- The regularization `(position mollifier) ∘ (velocity cutoff)` on the order-zero collision graph.
-/
def transportRegularization {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (n : ℕ) (b : ContDiffBump (0 : V)) : W K →L[ℝ] W K :=
  (positionMollifier K b).comp (plainVelocityCutoff hK n)

/-- The same regularization on the phase pivot. -/
def transportRegularizationL2 (n : ℕ) (b : ContDiffBump (0 : V)) : H →L[ℝ] H :=
  (positionConvolutionL2 (b.normed volume) b.integrable_normed).comp (phaseVelocityCutoffL2 n)

/-- The same regularization on compact tests. -/
def transportRegularizationCore (n : ℕ) (b : ContDiffBump (0 : V)) (φ : X) : X :=
  compactPositionConvolution (b.normed volume) b.integrable_normed b.hasCompactSupport_normed
    (compactVelocityCutoff n φ)

/-- The graph regularization maps embedded compact tests to embedded regularized tests. -/
theorem transportRegularization_smoothGraphLinear {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (n : ℕ) (b : ContDiffBump (0 : V)) (φ : X) :
    transportRegularization hK n b (hK.smoothGraphLinear 0 0 0 φ) =
      hK.smoothGraphLinear 0 0 0 (transportRegularizationCore n b φ) := by
  change positionConvolution K (b.normed volume) b.integrable_normed
    (plainVelocityCutoff hK n (hK.smoothGraphLinear 0 0 0 φ)) = _
  rw [plainVelocityCutoff_smoothGraphLinear, positionConvolution_smoothGraphLinear hK
    b.integrable_normed b.hasCompactSupport_normed]
  rfl

/-- The `L²` coordinate of the graph regularization is the pivot regularization of the coordinate.
-/
theorem plainFieldL2_transportRegularization {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (n : ℕ) (b : ContDiffBump (0 : V)) (u : W K) :
    J K (transportRegularization hK n b u) = transportRegularizationL2 n b (J K u) := by
  change J K (positionConvolution K (b.normed volume) b.integrable_normed
    (plainVelocityCutoff hK n u)) = _
  rw [plainFieldL2_positionConvolution b.integrable_normed,
    plainFieldL2_plainVelocityCutoff hK n u]
  rfl

/-- The pivot regularization is self-adjoint, for a symmetric bump. -/
theorem inner_transportRegularizationL2 (n : ℕ) (b : ContDiffBump (0 : V)) (u v : H) :
    ⟪transportRegularizationL2 n b u, v⟫ = ⟪u, transportRegularizationL2 n b v⟫ := by
  let C := positionConvolutionL2 (b.normed volume) b.integrable_normed
  let M := phaseVelocityCutoffL2 n
  change ⟪C (M u), v⟫ = ⟪u, C (M v)⟫
  rw [inner_positionConvolutionL2_even b.integrable_normed b.normed_neg,
    inner_phaseVelocityCutoffL2, map_positionConvolutionL2 b.integrable_normed M
      (phaseVelocityCutoffL2_shift n) v]

/-! ### The regularized transport -/

/-- Convolution in position with the derivative `∂ᵢ η` of the normalized bump. -/
private def derivativeConvolutionL2 (b : ContDiffBump (0 : V)) (i : Fin 3) : H →L[ℝ] H :=
  positionConvolutionL2 (fun y => fderiv ℝ (b.normed volume) y (e i))
    (integrable_positionKernelDeriv b.contDiff_normed b.hasCompactSupport_normed (e i))

/-- Free transport composed with the position and velocity regularization, `∑ᵢ (∂ᵢ η) * (vᵢ χ_n ·)`,
is a bounded operator on the pivot. -/
def regularizedTransportL2 (n : ℕ) (b : ContDiffBump (0 : V)) : H →L[ℝ] H :=
  ∑ i : Fin 3, (derivativeConvolutionL2 b i).comp (phaseVelocityTransportL2 n i)

/-- The regularized transport is skew-adjoint on the pivot. -/
theorem inner_regularizedTransportL2 (n : ℕ) (b : ContDiffBump (0 : V)) (u v : H) :
    ⟪regularizedTransportL2 n b u, v⟫ = -⟪u, regularizedTransportL2 n b v⟫ := by
  simp only [regularizedTransportL2, sum_apply, sum_inner, inner_sum,
    ← Finset.sum_neg_distrib, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let M := phaseVelocityTransportL2 n i
  have hOdd := fderiv_positionKernel_neg
    ((b.contDiff_normed (μ := (volume : Measure V)) (n := 1)).differentiable one_ne_zero)
    b.normed_neg
  simp only [derivativeConvolutionL2]
  rw [inner_positionConvolutionL2_odd _ (fun y => hOdd y (e i)),
    inner_phaseVelocityTransportL2,
    map_positionConvolutionL2 _ M (phaseVelocityTransportL2_shift n i)]

/-- The regularized transport commutes with the regularization. -/
theorem regularizedTransportL2_comm (n : ℕ) (b : ContDiffBump (0 : V)) (u : H) :
    regularizedTransportL2 n b (transportRegularizationL2 n b u) =
      transportRegularizationL2 n b (regularizedTransportL2 n b u) := by
  let C := positionConvolutionL2 (b.normed volume) b.integrable_normed
  let P := phaseVelocityCutoffL2 n
  change regularizedTransportL2 n b (C (P u)) = C (P (regularizedTransportL2 n b u))
  simp only [regularizedTransportL2, sum_apply, map_sum,
    ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let M := phaseVelocityTransportL2 n i
  change derivativeConvolutionL2 b i (M (C (P u))) = C (P (derivativeConvolutionL2 b i (M u)))
  rw [map_positionConvolutionL2 b.integrable_normed M (phaseVelocityTransportL2_shift n i),
    phaseVelocityTransportL2_cutoff_comm]
  simp only [derivativeConvolutionL2]
  rw [positionConvolutionL2_comm _ b.integrable_normed,
    map_positionConvolutionL2 _ P (phaseVelocityCutoffL2_shift n)]

/-- Free transport makes zero contribution to the regularized energy: `⟨T u, A u⟩ = 0`. `T` is
skew-adjoint and commutes with the self-adjoint `A`, so
`⟨T u, A u⟩ = -⟨u, T A u⟩ = -⟨u, A T u⟩ = -⟨A u, T u⟩`. -/
theorem inner_regularizedTransportL2_diagonal (n : ℕ) (b : ContDiffBump (0 : V)) (u : H) :
    ⟪regularizedTransportL2 n b u, transportRegularizationL2 n b u⟫ = 0 := by
  have h := inner_regularizedTransportL2 n b u (transportRegularizationL2 n b u)
  rw [regularizedTransportL2_comm,
    ← inner_transportRegularizationL2 n b u (regularizedTransportL2 n b u)] at h
  have hc := real_inner_comm (regularizedTransportL2 n b u) (transportRegularizationL2 n b u)
  rw [hc] at h
  linarith only [h]

/-- On an embedded compact test, convolution with `∂ᵢ η` is the pointwise convolution integral. -/
private theorem derivativeConvolutionL2_smoothGraphLinear_ae
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (b : ContDiffBump (0 : V)) (i : Fin 3) (φ : X) :
    (derivativeConvolutionL2 b i (J K (hK.smoothGraphLinear 0 0 0 φ)) : Phase → ℝ) =ᵐ[volume]
      fun z => ∫ y, fderiv ℝ (b.normed volume) y (e i) * φ.val (shiftPosition y z) := by
  let d (y : V) := fderiv ℝ (b.normed volume) y (e i)
  have hd : Integrable d volume :=
    integrable_positionKernelDeriv b.contDiff_normed b.hasCompactSupport_normed (e i)
  have hc : HasCompactSupport d :=
    (b.hasCompactSupport_normed (μ := (volume : Measure V)).fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : V →L[ℝ] ℝ => L (e i)) rfl
  let ψ := compactPositionConvolution d hd hc φ
  change (positionConvolutionL2 d hd (J K (hK.smoothGraphLinear 0 0 0 φ)) : Phase → ℝ)
    =ᵐ[volume] ψ.val
  rw [← plainFieldL2_positionConvolution hd, positionConvolution_smoothGraphLinear hK hd hc]
  rw [plainFieldL2_representative]
  exact (hK.smoothGraphLinear_spec 0 0 0 ψ).1

/-- The bounded transport operator acts on the pivot value of a compact test by differentiating the
regularized test. It combines `phaseTransportCore_compactPositionConvolution` with the commutation
of the velocity cutoff and the transport coefficient. -/
theorem regularizedTransportL2_smoothGraphLinear
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (n : ℕ) (b : ContDiffBump (0 : V)) (φ : X) :
    regularizedTransportL2 n b (J K (hK.smoothGraphLinear 0 0 0 φ)) =
      J K (hK.smoothGraphLinear 0 0 0
        (phaseTransportCore (transportRegularizationCore n b φ))) := by
  let ψ := compactVelocityCutoff n φ
  let G := hK.smoothGraphLinear 0 0 0
  let C := transportRegularizationCore n b φ
  have he (i : Fin 3) :
      (phaseVelocityTransportL2 n i (derivativeConvolutionL2 b i (J K (G φ))) : Phase → ℝ)
        =ᵐ[volume] fun z => z.2 i * ∫ y, fderiv ℝ (b.normed volume) y (e i) *
          ψ.val (shiftPosition y z) := by
    filter_upwards [phaseVelocityTransportL2_ae n i (derivativeConvolutionL2 b i (J K (G φ))),
      derivativeConvolutionL2_smoothGraphLinear_ae hK b i φ] with z hz hz'
    rw [hz, hz', mul_assoc]
    apply congrArg (z.2 i * ·)
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by
      change _ = _ * (velocityCutoff n (shiftPosition y z) * φ.val (shiftPosition y z))
      rw [show velocityCutoff n (shiftPosition y z) = velocityCutoff n z from rfl]
      ring)
  have hComm (i : Fin 3) :
      derivativeConvolutionL2 b i (phaseVelocityTransportL2 n i (J K (G φ))) =
        phaseVelocityTransportL2 n i (derivativeConvolutionL2 b i (J K (G φ))) :=
    (map_positionConvolutionL2 _ (phaseVelocityTransportL2 n i)
      (phaseVelocityTransportL2_shift n i) (J K (G φ))).symm
  apply Lp.ext
  change (∑ i : Fin 3, derivativeConvolutionL2 b i ∘L phaseVelocityTransportL2 n i)
    (J K (G φ)) =ᵐ[volume] J K (G (phaseTransportCore C))
  simp only [sum_apply, ContinuousLinearMap.comp_apply, hComm]
  have hRep : J K (G (phaseTransportCore C)) =ᵐ[volume] (phaseTransportCore C).val :=
    (plainFieldL2_representative _).eventuallyEq.trans (hK.smoothGraphLinear_spec 0 0 0 _).1
  have hs := Lp.coeFn_finsetSum (μ := (volume : Measure Phase)) Finset.univ
    (fun i : Fin 3 => phaseVelocityTransportL2 n i (derivativeConvolutionL2 b i (J K (G φ))))
  filter_upwards [hs, ae_all_iff.2 he, hRep] with z hz hz' hp
  rw [hp, hz]
  simp only [Finset.sum_apply, hz']
  exact (phaseTransportCore_compactPositionConvolution _ b.integrable_normed b.contDiff_normed
    b.hasCompactSupport_normed ψ z).symm

end KineticTheory.Boltzmann.AMUXY.JFA
