import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.ComponentPairings
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.SpatialRestriction.TracePairings

/-! # The differentiated equation tested on one collision component

Applying `W̃^{ℓ-|β|} ∂^α_β` to (1.3) gives the equation displayed before (6.12) on p. 1001. This
file proves its weak form for the modified local solution, tested with `η(t) φ(z)` for a smooth time
cutoff `η` and a compact phase test `φ`. All collision terms act on the independent test, and the
transport commutator appears explicitly as `componentTransportCommutator`.

## Main result

* `IsPowerLawNonCutoff.modifiedSolution_componentTest`.

The proof tests the framework equation with the weighted Riesz lift of `∂^α_β(W̃^{ℓ-|β|} φ)`. It
identifies each term through `TracePairings.lean`, `PhysicalDerivativeForms.lean` and
`ComponentPairings.lean`, then multiplies by `(-1)^{|a|}`.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "P" => PlainCollisionGraph
local notation "W" => MixedDerivativeGraph
local notation "Ix" => PhaseDerivativeIndex
local notation "pw" => modifiedWeightExponent
local notation "H" => fun n p =>
  PhaseSobolevSpace (derivativeOrders n n) (ContinuousWeight.bracketRpow (Vel 3) ∘ p)

/-- Scalar bookkeeping for the source terms: multiplying `a - d + e - b` by `c` and using the three
given products. -/
private theorem componentSource_eq {c a b d e A B E : ℝ}
    (ha : c * a = A) (hb : c * (b + d) = B) (he : c * e = E) :
    c * (a - d + e - b) = A - B + E := by
  rw [← ha, ← hb, ← he]
  ring

/-- A scalar weak time equation `-∫ x η' = η(0) x₀ + ∫ f η` stays true after multiplying `x`, `x₀`
and `f` by a constant `c`. -/
private theorem scale_componentTest {T c x₀ : ℝ} {η x f : ℝ → ℝ}
    (h : -(∫ t in Ioo 0 T, x t * deriv η t) =
      η 0 * x₀ + ∫ t in Ioo 0 T, f t * η t) :
    -(∫ t in Ioo 0 T, (c * x t) * deriv η t) =
      η 0 * (c * x₀) + ∫ t in Ioo 0 T, (c * f t) * η t := by
  have he := congrArg (c * ·) h
  rw [mul_neg, mul_add, ← integral_const_mul, ← integral_const_mul] at he
  simpa only [mul_assoc, mul_left_comm] using he

/-- The weighted derivative `g_a` of a solution satisfies the scalar weak time equation on every
fixed compact phase test `φ`. All collision terms act on the independent test and the transport
commutator is explicit. The term `(g_a, v·∇ₓφ)` is the transport of the test. The proof tests the
framework equation with the weighted Riesz lift of `(-1)^{|a|} ∂^a(⟨v⟩^{2p(a)} φ)` times `η`. It
then rewrites each term with `modifiedComponentPairing_eq`, `modifiedComponentTransport_eq` and the
identities of `PhysicalDerivativeForms.lean`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.modifiedSolution_componentTest
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 3 ≤ n) (hℓ : (n : ℝ) ≤ ℓ)
    (Q : LinearEvolutionData (RegularizedTestSpace n n (pw s γ ℓ)) (W K n |2 * s + γ| ℓ)
      (H n (pw s γ ℓ))) {T c R : ℝ}
    (A B : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ] ℝ)
    (Γ : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ]
      W K n |2 * s + γ| ℓ →L[ℝ] ℝ)
    (hQ : FrozenIterationData (isTransportWeight_modified s γ ℓ) T c R A Γ 0 Q)
    (hA : ∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      A (L f) (L h) = ∑ a : Ix (derivativeOrders n n),
        FixedCollisionInput.first.energyComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hB : ∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      B (L f) (L h) = ∑ a : Ix (derivativeOrders n n),
        FixedCollisionInput.second.energyComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hΓ : ∀ f g h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      Γ (L f) (L g) (L h) = phaseBackgroundPairing K (maxwellianDerivative []) f g
        (phaseEnergyTestAdjointCore (derivativeOrders n n) (pw s γ ℓ) h))
    (a : Ix (derivativeOrders n n))
    (Aₐ Bₐ : W K n |2 * s + γ| ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (Γₐ : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hAₐ : ∀ f h : X, Aₐ (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
      (hK.smoothGraphLinear 0 0 0 h) =
        FixedCollisionInput.first.derivativeComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hBₐ : ∀ f h : X, Bₐ (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
      (hK.smoothGraphLinear 0 0 0 h) =
        FixedCollisionInput.second.derivativeComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hΓₐ : ∀ f g h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      Γₐ (L f) (L g) (hK.smoothGraphLinear 0 0 0 h) = (-1 : ℝ) ^ (∑ i, a.val i) *
        phaseBackgroundPairing K (maxwellianDerivative []) f g
          (weightedDerivativePhysicalCore a (pw s γ ℓ a.val) h))
    {u₀ : H n (pw s γ ℓ)} {u : ℝ → W K n |2 * s + γ| ℓ}
    (hu : MemLp u 2 Q.μ) (hF : MemLp (fun t => Γ (u t) (u t) - B (u t)) 2 Q.μ)
    (hSol : Q.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - B (u t)) u)
    (φ : X) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hEnd : ∀ t, Q.T ≤ t → η t = 0) :
    let L₀ := hK.smoothGraphLinear 0 0 0
    let g (t : ℝ) := (u t).toEnergy.components a
    let F (t : ℝ) := Γₐ (u t) (u t) - Aₐ (u t) - Bₐ (u t) -
      componentTransportCommutator hK a (u t);
    -(∫ t in Ioo 0 Q.T, ⟪g t, plainFieldL2 K (L₀ φ)⟫ * deriv η t) =
      η 0 * ⟪u₀.components a, plainFieldL2 K (L₀ φ)⟫ + ∫ t in Ioo 0 Q.T,
        (F t (L₀ φ) + ⟪g t, plainFieldL2 K (L₀ (phaseTransportCore φ))⟫) * η t := by
  intro L₀ g F
  let c := (-1 : ℝ) ^ (∑ i, a.val i)
  let ψ := weightedDerivativePhysicalCore a (pw s γ ℓ a.val) φ
  let v := weightedRieszLiftLinear (N := n) (M := n) (antitone_modifiedWeightExponent s γ ℓ) ψ
  let f (t : ℝ) := Γ (u t) (u t) - B (u t)
  have hj : (PhaseDissipationSpace.toEnergy : W K n |2 * s + γ| ℓ →L[ℝ] H n (pw s γ ℓ))
      ∘L Q.incVW = regularizedToEnergy n n (pw s γ ℓ) :=
    hQ.inc_eq.symm ▸ hQ.test_eq
  have hIn (x : H n (pw s γ ℓ)) :
      ⟪x.components a, plainFieldL2 K (L₀ φ)⟫ = c * Q.gelfand.j x v := by
    rw [plainFieldL2_smoothGraphLinear_zero hK φ, modifiedComponentPairing_eq hℓ]
    exact congrArg (c * ·) (modifiedTracePairing Q hQ.test_eq x ψ).symm
  have hT (t : ℝ) :
      c * Q.skewForm v (Q.incWH (u t)) =
        ⟪g t, plainFieldL2 K (L₀ (phaseTransportCore φ))⟫ -
          componentTransportCommutator hK a (u t) (L₀ φ) := by
    rw [hQ.inc_eq, modifiedTransportTracePairing Q hQ.test_eq hQ.skew_eq,
      plainFieldL2_smoothGraphLinear_zero hK (phaseTransportCore φ)]
    have he := congrArg DFunLike.coe (compactCoreSchwartz_phaseTransportCore ψ)
    exact (congrArg (c * ·) (integral_congr_ae (ae_of_all _ fun z =>
      congrArg ((u t).toEnergy.representative z * ·) (congrFun he.symm z)))).trans
      (modifiedComponentTransport_eq hK hℓ a (u t) φ)
  have hG (t : ℝ) : c * Γ (u t) (u t) (Q.incVW v) = Γₐ (u t) (u t) (L₀ φ) := by
    have hm := measurable_modifiedEnergyRepresentative (u t).toEnergy
    have hg := hK.modifiedCollision_eq_physical_of_ae hsoft hγ hn hℓ Q.incVW hj Γ hΓ
      (u t) (u t) ψ hm hm EventuallyEq.rfl EventuallyEq.rfl
    change Γ (u t) (u t) (Q.incVW v) = _ at hg
    rw [hg, hK.modifiedCollisionDerivative_eq_physical hsoft hγ hn hℓ a Γₐ hΓₐ]
    rfl
  have hL (t : ℝ) : c * (A (u t) (Q.incVW v) + B (u t) (Q.incVW v)) =
      Aₐ (u t) (L₀ φ) + Bₐ (u t) (L₀ φ) := by
    have hm := measurable_modifiedEnergyRepresentative (u t).toEnergy
    have h₁ := hK.modifiedLinearized_eq_physical_of_ae hsoft hγ hℓ Q.incVW hj .first A hA
      (u t) ψ hm EventuallyEq.rfl
    have h₂ := hK.modifiedLinearized_eq_physical_of_ae hsoft hγ hℓ Q.incVW hj .second B hB
      (u t) ψ hm EventuallyEq.rfl
    change A (u t) (Q.incVW v) = _ at h₁
    change B (u t) (Q.incVW v) = _ at h₂
    rw [h₁, h₂, hK.modifiedLinearizedDerivative_eq_physical hsoft hγ hℓ a .first Aₐ hAₐ,
      hK.modifiedLinearizedDerivative_eq_physical hsoft hγ hℓ a .second Bₐ hBₐ]
    change c * (_ + _) = -c * (physicalPhaseCollision K _ _ ψ.val) +
      -c * (physicalPhaseCollision K _ _ ψ.val)
    simp only [mul_add, mul_neg, neg_mul]
    rfl
  have hD (t : ℝ) :
      c * Q.weakSolutionDeriv f u t v =
        F t (L₀ φ) + ⟪g t, plainFieldL2 K (L₀ (phaseTransportCore φ))⟫ := by
    have he := hQ.form_eq t (u t) v
    change _ = A (u t) (Q.incVW v) - Γ 0 (u t) (Q.incVW v) at he
    rw [map_zero, zero_apply, zero_apply, sub_zero] at he
    calc
      _ = c * (Γ (u t) (u t) (Q.incVW v) - B (u t) (Q.incVW v) +
          Q.skewForm v (Q.incWH (u t)) - A (u t) (Q.incVW v)) :=
        congrArg (fun z => c * (Γ (u t) (u t) (Q.incVW v) - B (u t) (Q.incVW v) +
          Q.skewForm v (Q.incWH (u t)) - z)) he
      _ = _ := by
        refine (componentSource_eq (hG t) (hL t) (hT t)).trans ?_
        simp only [F, sub_apply]
        abel
  have hTrace (t : ℝ) : ⟪g t, plainFieldL2 K (L₀ φ)⟫ =
      c * Q.gelfand.j (Q.incWH (u t)) v := by
    rw [hQ.inc_eq]
    exact hIn (u t).toEnergy
  simp_rw [hTrace, hIn u₀, ← hD]
  exact scale_componentTest (c := c) (Q.weakSolution_tensor_test hF hu hSol hη hEnd v)

end KineticTheory.Boltzmann.AMUXY.JFA
