import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.EnergyLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.VelocityMultiplier
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.ComponentPairings
import PDEResearchLib.Toolkit.PDE.WeakSolutions.TestedWeakForm

/-! # Energy testing with transport-regularized compact tests

Connects the weak component equation, which is only tested on compact functions, with the abstract
limit theorem of `EnergyLimit.lean`. Let `A_k` be bounded self-adjoint regularizations of the
order-zero collision graph `B⁰`. Suppose they map compact tests to compact tests and commute with
transport up to a skew term `S_k` with zero diagonal. Then the regularized solutions `A_k u` lie in
the Toolkit's `MemW` class. Their energy identities pass to the limit.

## Main definitions and results

* `plainCollisionTriple`: the Gelfand triple `B⁰ ⊂ L²(ℝ⁶) ⊂ (B⁰)'`.
* `componentEnergy_eq_of_testRegularization`: the energy identity from abstract regularizations.

## Proof outline

For each `k`, the regularized curve `t ↦ A_k u(t)` satisfies the weak equation tested on the span of
the compact tests, with derivative `F ∘ A_k - S_k u`. The span is dense in `B⁰`, so the Toolkit
gives `MemW` regularity (`hw`) and identifies the initial trace with `AH_k u₀`. Then
`energy_eq_of_regularized_memW` passes to the limit `k → ∞`. The term `S_k` drops out because
`⟨S_k w, A_k w⟩ = 0`.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "W" => PlainCollisionGraph
local notation "H" => PhaseL2 3 3
local notation "J" => plainFieldL2

/-- The Gelfand triple of the order-zero collision graph, with ordinary phase `L²` as the pivot. -/
def plainCollisionTriple {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    GelfandTriple (W K) H where
  ι := J K
  injective := plainFieldL2_injective K
  denseRange := by
    let L : 𝓢(Phase, ℝ) →L[ℝ] H := SchwartzMap.toLpCLM ℝ ℝ 2 volume
    have hL : DenseRange L := SchwartzMap.denseRange_toLpCLM (by norm_num)
    apply (hL.comp denseRange_compactCoreSchwartz L.continuous).mono
    rintro _ ⟨φ, rfl⟩
    exact ⟨hK.smoothGraphLinear 0 0 0 φ, plainFieldL2_smoothGraphLinear_zero hK φ⟩

/-- Apply the Toolkit energy identity to the regularizations of a component equation. The hypotheses
describe the operators and their exact actions on compact tests, so the scalar identity is the only
input about the solution. -/
theorem componentEnergy_eq_of_testRegularization
    {K : CollisionKernel 3} {s γ T : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hT : 0 < T) (u₀ : H) {u : ℝ → W K} {F : ℝ → StrongDual ℝ (W K)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hEq : ∀ φ : X, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, T ≤ t → η t = 0) →
      let L := hK.smoothGraphLinear 0 0 0;
      -(∫ t in Ioo 0 T, ⟪J K (u t), J K (L φ)⟫ * deriv η t) =
        η 0 * ⟪u₀, J K (L φ)⟫ + ∫ t in Ioo 0 T,
          (F t (L φ) + ⟪J K (u t), J K (L (phaseTransportCore φ))⟫) * η t)
    (A : ℕ → W K →L[ℝ] W K) (AH : ℕ → H →L[ℝ] H)
    (S : ℕ → W K →L[ℝ] H) (Ac : ℕ → X → X)
    (hAc : ∀ k φ, A k (hK.smoothGraphLinear 0 0 0 φ) = hK.smoothGraphLinear 0 0 0 (Ac k φ))
    (hAdj : ∀ k w z, ⟪J K (A k w), J K z⟫ = ⟪J K w, J K (A k z)⟫)
    (hInitAdj : ∀ k φ, ⟪AH k u₀, J K (hK.smoothGraphLinear 0 0 0 φ)⟫ =
      ⟪u₀, J K (A k (hK.smoothGraphLinear 0 0 0 φ))⟫)
    (hTransport : ∀ k w φ, ⟪J K w, J K (hK.smoothGraphLinear 0 0 0
      (phaseTransportCore (Ac k φ)))⟫ = -⟪S k w, J K (hK.smoothGraphLinear 0 0 0 φ)⟫)
    (hSkew : ∀ k w, ⟪S k w, J K (A k w)⟫ = 0)
    {C : ℝ} (hBound : ∀ k w, ‖A k (A k w)‖ ≤ C * ‖w‖)
    (hAA : ∀ w, Tendsto (fun k => A k (A k w)) atTop (𝓝 w))
    (hA : ∀ w, Tendsto (fun k => A k w) atTop (𝓝 w))
    (hAH : Tendsto (fun k => AH k u₀) atTop (𝓝 u₀)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖J K (u t)‖ ^ 2 =
      ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ) := by
  let G := plainCollisionTriple hK
  let L := hK.smoothGraphLinear 0 0 0
  let dt (k : ℕ) (t : ℝ) := (F t).comp (A k) - G.j (S k (u t))
  have hL := hK.denseRange_smoothGraphLinear hsoft 0 (ρ := 0) (by norm_num) 0
  have hDense : Dense (Submodule.span ℝ (range L) : Set (W K)) := hL.mono Submodule.subset_span
  have hTest (k : ℕ) : ∀ v ∈ range L, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η →
      (∀ t, T ≤ t → η t = 0) →
      -(∫ t in Ioo 0 T, G.jι (A k (u t)) v * deriv η t) =
        η 0 * ⟪AH k u₀, G.ι v⟫ + ∫ t in Ioo 0 T, dt k t v * η t := by
    rintro v ⟨φ, rfl⟩ η hη hEnd
    have h := hEq (Ac k φ) η hη hEnd
    dsimp only at h
    simp_rw [← hAc k φ] at h
    rw [← hInitAdj k φ] at h
    have h₁ (t : ℝ) : ⟪J K (u t), J K (A k (L φ))⟫ =
        ⟪J K (A k (u t)), J K (L φ)⟫ := (hAdj k (u t) (L φ)).symm
    have h₂ (t : ℝ) := hTransport k (u t) φ
    have hSource (t : ℝ) : dt k t (L φ) =
        F t (A k (L φ)) + ⟪J K (u t), J K (L (phaseTransportCore (Ac k φ)))⟫ := by
      change F t (A k (L φ)) - ⟪S k (u t), J K (L φ)⟫ = _
      exact congrArg (F t (A k (L φ)) + ·) (h₂ t).symm
    change -(∫ t in Ioo 0 T, ⟪J K (A k (u t)), J K (L φ)⟫ * deriv η t) =
      η 0 * ⟪AH k u₀, J K (L φ)⟫ + ∫ t in Ioo 0 T, dt k t (L φ) * η t
    have hLeft : (∫ t in Ioo 0 T, ⟪J K (A k (u t)), J K (L φ)⟫ * deriv η t) =
        ∫ t in Ioo 0 T, ⟪J K (u t), J K (A k (L φ))⟫ * deriv η t :=
      integral_congr_ae (ae_of_all _ fun t => congrArg (· * deriv η t) (h₁ t).symm)
    rw [hLeft]
    simp_rw [hSource]
    exact h
  have hdt (k : ℕ) : MemLp (dt k) 2 (volume.restrict (Ioo 0 T)) :=
    (((ContinuousLinearMap.compL ℝ (W K) (W K) ℝ).flip (A k)).comp_memLp' hF).sub
      ((G.j.comp (S k)).comp_memLp' hu)
  have hw (k : ℕ) : G.MemW 0 T 2 2 (fun t => A k (u t)) (dt k) :=
    G.memW_of_forall_weak_initial hT hDense one_le_two one_le_two ((A k).comp_memLp' hu)
      (hdt k) (AH k u₀) (hTest k)
  have h0 (k : ℕ) : G.continuousRep 0 T (fun t => A k (u t)) 0 = AH k u₀ :=
    (hw k).continuousRep_left_eq_of_forall_weak_initial hT hDense (AH k u₀) (hTest k)
  exact energy_eq_of_regularized_memW G hT A A AH (fun k => G.j.comp (S k)) u₀
    hBound hAA hA hAH (fun k w => hSkew k w) hu hF hw h0

end KineticTheory.Boltzmann.AMUXY.JFA
