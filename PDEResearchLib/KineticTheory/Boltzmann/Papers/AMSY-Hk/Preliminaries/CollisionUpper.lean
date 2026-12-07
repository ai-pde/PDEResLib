import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Extension

/-! # The part of AMSY Proposition 2.2 used in the local proof -/

open MeasureTheory PDEResLib
open scoped SchwartzMap NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule (Vel 3)`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule (Vel 3)
/-- Real Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℝ)

/-- AMSY Proposition 2.2 for the orders used in §§3 and 7. The pairing is extended
from real Schwartz functions using He's weighted trilinear estimate. The local proof uses
the choices `(m, σ) = (γ / 2, s), (0, 0), (0, -s)` and applies the same estimate to
the modified angular kernel in the commutator. -/
theorem exists_weakCollision_weighted_extension
    {K : CollisionKernel 3} {s γ m σ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hfwd : NonCutoff.IsForwardSupported K)
    (hs : 0 < s) (hs' : s < 1) (hγ : 0 < γ) (hm : 0 ≤ m)
    (hσ₁ : -s ≤ σ) (hσ₂ : σ ≤ s)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    let u := max (m - γ / 2) 0 + γ + 2 * s
    ∃ B : ℝ, 0 ≤ B ∧
      ∃ Q : weightedLpIntersection (Vel 3) volume u 0 →L[ℝ]
          Hᵣ (s + σ) (γ / 2 + 2 * s + m) →L[ℝ] Hᵣ (s - σ) (γ / 2 - m) →L[ℝ] ℂ,
        (∀ g f h, ‖Q g f h‖ ≤ B * ‖g‖ * ‖f‖ * ‖h‖) ∧
        ∀ g f h : S,
          Q (weightedSchwartzToIntersection u 0 g)
            (WeightedBesselPotentialSpace.ofRealSchwartzₗ (s + σ) (γ / 2 + 2 * s + m) f)
            (WeightedBesselPotentialSpace.ofRealSchwartzₗ (s - σ) (γ / 2 - m) h) =
            weakCollision K g f (SchwartzMap.postcompCLM Complex.ofRealCLM h) := by
  let w₁ := γ / 2 + 2 * s + m
  let w₂ := γ / 2 - m
  have h₁ : 0 ≤ w₁ := by dsimp [w₁]; linarith
  have hβ : 0 < γ + 2 * s := by linarith
  have he : -w₂ = m - γ / 2 := by dsimp [w₂]; ring
  have hu : max (γ + 2 * s + max (-w₁) 0 + max (-w₂) 0) 0 =
      max (m - γ / 2) 0 + γ + 2 * s := by
    rw [max_eq_right (neg_nonpos.mpr h₁), add_zero, he, max_eq_left (by positivity)]
    ring
  have ht := h.exists_weakCollision_weighted_extension hfwd hs hs' (by linarith)
    (a := s + σ) (b := s - σ) (by linarith) (by linarith) (by ring) hkin
    (w₁ := w₁) (w₂ := w₂) (δ := 1) zero_lt_one (by dsimp [w₁, w₂]; ring)
  let P (u v : ℝ) : Prop :=
    ∃ B : ℝ, 0 ≤ B ∧
      ∃ Q : weightedLpIntersection (Vel 3) volume u v →L[ℝ]
          Hᵣ (s + σ) w₁ →L[ℝ] Hᵣ (s - σ) w₂ →L[ℝ] ℂ,
        (∀ g f h, ‖Q g f h‖ ≤ B * ‖g‖ * ‖f‖ * ‖h‖) ∧
        ∀ g f h : S,
          Q (weightedSchwartzToIntersection u v g)
            (WeightedBesselPotentialSpace.ofRealSchwartzₗ (s + σ) w₁ f)
            (WeightedBesselPotentialSpace.ofRealSchwartzₗ (s - σ) w₂ h) =
            weakCollision K g f (SchwartzMap.postcompCLM Complex.ofRealCLM h)
  let β := γ + 2 * s
  have hP : P
      (max (β + max (-w₁) 0 + max (-w₂) 0)
        (if 0 < β then 0 else if β = 0 then 1 else -β)) (max (-β) 0) := ht
  have hp : 0 < β := hβ
  rw [if_pos hp, show max (-β) 0 = 0 from max_eq_right (neg_nonpos.mpr hp.le), hu] at hP
  exact hP

end KineticTheory.Boltzmann.AMSY
