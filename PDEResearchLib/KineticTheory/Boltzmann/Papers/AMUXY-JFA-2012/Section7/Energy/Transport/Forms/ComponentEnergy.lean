import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.TestedEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Mollification.TransportRegularization
import PDEResearchLib.Toolkit.FunctionalAnalysis.Operators.StrongConvergence

/-! # Phase energy balance for a differentiated transport equation

This file proves the integrated form of `(1/2) d/dt ‖h‖² = F(h)` for one weighted component `h`.
Suppose `h(t)` lies in the order-zero collision graph `B⁰` and solves `∂ₜh + v·∇ₓh = F` weakly
against compact tests, with a source `F ∈ L²_t (B⁰)'`. Then `‖h(t)‖² = ‖h(0)‖² + 2 ∫₀ᵗ F(h)`. This
is the energy identity behind (6.12) (p. 1001). Formally one tests the equation with `h` itself,
which is not a compact test, and the transport term vanishes on the diagonal.

## Main result

* `componentEnergy_eq`.

The proof applies `componentEnergy_eq_of_testRegularization` (`TestedEnergy.lean`) with the
regularization `A_k = (velocity cutoff) ∘ (spatial mollifier)` of `TransportRegularization.lean`.
Both factors commute with transport up to a skew term, and converge strongly to the identity.

## Implementation notes

The regularizations are indexed by `n` (velocity cutoff `χ_n`) and by a sequence of bumps whose
support shrinks to zero (position mollifier). The hypotheses of `TestedEnergy.lean` are supplied by
`TransportRegularization.lean` and the strong convergence lemmas of `VelocityMultiplier.lean` and
`SpatialMollifier.lean`.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "X" => smoothCollisionCore
local notation "W" => PlainCollisionGraph
local notation "H" => PhaseL2 3 3
local notation "J" => plainFieldL2

/-- If a collision graph component solves the weak transport equation with a square-integrable graph
dual source, its phase energy obeys the integrated balance obtained by testing with the component
itself: `‖h(t)‖² = ‖h(0)‖² + 2 ∫₀ᵗ F(h)`. -/
theorem componentEnergy_eq {K : CollisionKernel 3} {s γ T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (hT : 0 < T) (u₀ : H)
    {u : ℝ → W K} {F : ℝ → StrongDual ℝ (W K)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hEq : ∀ φ : X, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, T ≤ t → η t = 0) →
      let L := hK.smoothGraphLinear 0 0 0;
      -(∫ t in Ioo 0 T, ⟪J K (u t), J K (L φ)⟫ * deriv η t) =
        η 0 * ⟪u₀, J K (L φ)⟫ + ∫ t in Ioo 0 T,
          (F t (L φ) + ⟪J K (u t), J K (L (phaseTransportCore φ))⟫) * η t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖J K (u t)‖ ^ 2 =
      ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ) := by
  let b (n : ℕ) := bumpOfRadius V (1 / ((n : ℝ) + 1))
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => (bumpOfRadius_rOut (by positivity)).symm
  let A (n : ℕ) := transportRegularization hK n (b n)
  let AH (n : ℕ) := transportRegularizationL2 n (b n)
  let S (n : ℕ) := (regularizedTransportL2 n (b n)).comp (J K)
  let Ac (n : ℕ) := transportRegularizationCore n (b n)
  obtain ⟨C, hC⟩ := exists_norm_plainVelocityCutoff_le hK
  have hC₀ := (norm_nonneg _).trans (hC 0)
  have hBound (n : ℕ) (w : W K) : ‖A n w‖ ≤ C * ‖w‖ :=
    (norm_positionMollifier_le (b n) (plainVelocityCutoff hK n w)).trans
      ((plainVelocityCutoff hK n).le_of_opNorm_le (hC n) w)
  have hA (w : W K) : Tendsto (fun n => A n w) atTop (𝓝 w) :=
    ContinuousLinearMap.tendsto_apply_apply_of_norm_le (T' := ContinuousLinearMap.id ℝ (W K))
      (fun n => (positionMollifier K (b n)).opNorm_le_bound zero_le_one
        (fun v => by simpa only [one_mul] using norm_positionMollifier_le (b n) v))
      (tendsto_plainVelocityCutoff hK w) (tendsto_positionMollifier w hb)
  have hAH : Tendsto (fun n => AH n u₀) atTop (𝓝 u₀) :=
    ContinuousLinearMap.tendsto_apply_apply_of_norm_le (T' := ContinuousLinearMap.id ℝ H)
      (fun n => (positionConvolutionL2 ((b n).normed volume)
        (b n).integrable_normed).opNorm_le_bound zero_le_one
          (fun v => by simpa only [one_mul] using norm_positionMollifierL2_le (b n) v))
      (tendsto_phaseVelocityCutoffL2 u₀) (tendsto_positionMollifierL2 u₀ hb)
  have hAA (w : W K) : Tendsto (fun n => A n (A n w)) atTop (𝓝 w) :=
    ContinuousLinearMap.tendsto_apply_apply_of_norm_le (T' := ContinuousLinearMap.id ℝ (W K))
      (fun n => (A n).opNorm_le_bound hC₀ (hBound n)) (hA w) (hA w)
  refine componentEnergy_eq_of_testRegularization hK hsoft hT u₀ hu hF hEq
    A AH S Ac (fun n => transportRegularization_smoothGraphLinear hK n (b n))
    ?_ ?_ ?_ ?_ (C := C * C) ?_ hAA hA hAH
  · intro n w z
    simpa only [A, plainFieldL2_transportRegularization] using
      inner_transportRegularizationL2 n (b n) (J K w) (J K z)
  · intro n φ
    simpa only [A, AH, plainFieldL2_transportRegularization] using
      inner_transportRegularizationL2 n (b n) u₀ (J K (hK.smoothGraphLinear 0 0 0 φ))
  · intro n w φ
    dsimp only [Ac, S, ContinuousLinearMap.comp_apply]
    rw [← regularizedTransportL2_smoothGraphLinear hK]
    have he := inner_regularizedTransportL2 n (b n) (J K w)
      (J K (hK.smoothGraphLinear 0 0 0 φ))
    simpa only [neg_neg] using (congrArg Neg.neg he).symm
  · intro n w
    simpa only [A, S, ContinuousLinearMap.comp_apply, plainFieldL2_transportRegularization] using
      inner_regularizedTransportL2_diagonal n (b n) (J K w)
  · intro n w
    rw [mul_assoc]
    exact (hBound n _).trans (mul_le_mul_of_nonneg_left (hBound n w) hC₀)

end KineticTheory.Boltzmann.AMUXY.JFA
