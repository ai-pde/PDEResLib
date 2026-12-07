import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.GraphCore
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.MixedCoreBound

/-! # The dissipation-dual extension of the mixed forward form -/

open MeasureTheory PDEResLib Set
open scoped NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped ProjectedSpace

/-- The real weighted jet space `WeightedJet.realSubmodule s m w`. -/
local notation "Y[" s "," m "," w "]" => WeightedJet.realSubmodule s m w
/-- The forward trial space `ForwardTrialSpace m k`. -/
local notation "V[" m "," k "]" => ForwardTrialSpace m k
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

/-- Assume `I` has dense range, `D` is dense, `0 ≤ C`, and `ForwardMixedCoreBound Q I D L R C`.
Then there exists `G : E →L[ℝ] F →L[ℝ] StrongDual ℝ W` such that `(∀ f g v, G f g (I v) = Q f g
v)` and for every `f g`, the norm of `G f g` is bounded above by `C * (‖L f‖ * ‖g‖ + ‖f‖ * ‖R
g‖)`. -/
private theorem exists_forwardMixedForce_norm_of_core {E F V W E₀ F₀ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (Q : E →L[ℝ] F →L[ℝ] V →L[ℝ] ℝ) (I : V →L[ℝ] W) (hI : DenseRange I)
    {D : Set V} (hD : Dense D) (L : E →L[ℝ] E₀) (R : F →L[ℝ] F₀)
    {C : ℝ} (hC : 0 ≤ C) (hQ : ForwardMixedCoreBound Q I D L R C) :
    ∃ G : E →L[ℝ] F →L[ℝ] StrongDual ℝ W,
      (∀ f g v, G f g (I v) = Q f g v) ∧
      ∀ f g, ‖G f g‖ ≤ C * (‖L f‖ * ‖g‖ + ‖f‖ * ‖R g‖) := by
  obtain ⟨G, hG, hB⟩ := exists_forwardMixedForce_of_core Q I hI hD L R hC hQ
  refine ⟨G, hG, fun f g => ?_⟩
  have hpos : 0 ≤ C * (‖L f‖ * ‖g‖ + ‖f‖ * ‖R g‖) := by positivity
  exact (G f g).opNorm_le_bound hpos (fun u => by
    simpa only [Real.norm_eq_abs] using hB f g u)

set_option maxHeartbeats 980000 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
/-- Extend a forward mixed form to the dissipation dual and retain its
physical value on every finite Fourier–Schwartz trial test. -/
theorem exists_forwardMixedForce_of_trial_bound {s γ k e l C : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ 1) (hγ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (Q : Y[s, m₀, k + γ / 2] →L[ℝ] Y[s, m₀, e] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (L : Y[s, m₀, k + γ / 2] →L[ℝ] Y[0, m₀, k]) (R : Y[s, m₀, e] →L[ℝ] Y[0, m₀, l])
    (hC : 0 ≤ C) :
    let I := forwardTrialToDissipation m₀ k hs hγ
    let D : Set V[m₀, k] := {v | ∃ A : Finset Modes, ∃ ψ : Modes → S,
      HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ ∧ ∀ n ∉ A, ψ n = 0}
    ForwardMixedCoreBound Q I D L R C →
    ∃ G : Y[s, m₀, k + γ / 2] →L[ℝ] Y[s, m₀, e] →L[ℝ]
      StrongDual ℝ Y[s, m₀, k + γ / 2],
      (∀ f g v, G f g (I v) = Q f g v) ∧
      ∀ f g, ‖G f g‖ ≤ C * (‖L f‖ * ‖g‖ + ‖f‖ * ‖R g‖) := by
  intro I D hQ
  let J := forwardRealInclusion (m₀ := m₀) hs (add_le_add (le_refl k) hγ)
  have hI : DenseRange I := (denseRange_forwardRealInclusion hs (add_le_add (le_refl k) hγ)).comp
    (denseRange_forwardTrialToViscous m₀ k) J.continuous
  have hD : Dense D := dense_forwardTrial_schwartz m₀ k
  let W := Y[s, m₀, k + γ / 2]
  let ext := @exists_forwardMixedForce_norm_of_core W Y[s, m₀, e] V[m₀, k] W Y[0, m₀, k] Y[0, m₀, l]
    (forwardTrialNorm m₀ k) (forwardTrialScalar m₀ k)
    (ProjectedSpace.instProjectedRealNorm s m₀ (k + γ / 2))
    (ProjectedSpace.instProjectedRealScalar s m₀ (k + γ / 2))
    (ProjectedSpace.instProjectedRealNorm s m₀ (k + γ / 2))
    (ProjectedSpace.instProjectedRealScalar s m₀ (k + γ / 2))
    (ProjectedSpace.instProjectedRealNorm s m₀ e) (ProjectedSpace.instProjectedRealScalar s m₀ e)
    (ProjectedSpace.instProjectedRealNorm 0 m₀ k) (ProjectedSpace.instProjectedRealScalar 0 m₀ k)
    (ProjectedSpace.instProjectedRealNorm 0 m₀ l) (ProjectedSpace.instProjectedRealScalar 0 m₀ l)
  let forms := @ext Q I hI
  let extension := @forms D hD L R C hC
  exact extension hQ

end KineticTheory.Boltzmann.AMSY
