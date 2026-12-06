import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ProfileRecord
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ProfileLowerTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ProfileMixedSource

/-! # One choice of constants for the three framework hypotheses

The cutoff comes from the forward record, the rate from the microscopic decay rate, the
Gaussian constants from the Volterra estimates at that cutoff and rate, and the radius last:
it lies below the record and lower uniqueness radii and absorbs the mixed force. -/

open MeasureTheory Set
open scoped NNReal

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The mixed source, the forward record and the identification hold with common constants
at every sufficiently large weight. -/
theorem exists_framework_hypotheses {K : CollisionKernel 3} {s γ a c C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hm₀ : max (4 * s) 1 < (m₀ : ℝ)) :
    AllLargeWeights fun k => ∃ P : FrameworkProfileConstants,
      FrameworkMixedSource K (k := k) (m₀ := m₀) hs₀.le hγ.le P ∧
      FrameworkForwardRecord K (k := k) (m₀ := m₀) hs₀.le hγ.le P ∧
      FrameworkProfileIdentification K (k := k) (m₀ := m₀) hs₀.le hγ.le P := by
  refine ⟨34 + 2 * m₀, fun k hk₁ => ?_⟩
  have hm₁ : 1 < (m₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm₀
  have hms : 4 * s < (m₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm₀
  have hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ) := by
    have : max (4 + γ) (3 + γ + 2 * s) < 10 := max_lt (by linarith) (by linarith)
    linarith
  have hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2 := by linarith
  obtain ⟨δR, R, M, Kp, hδR, _, hKp, hRec⟩ := exists_frameworkForwardRecord_constants hK hfwd hk
    hkin hs₀ hs hγ hγ₁ ha hc hC hang hm₁ hms hw hweight
  obtain ⟨κ, hκ, hMix⟩ := exists_frameworkMixedSource_constants hK hfwd hk hkin hs₀ hs hγ hγ₁
    ha hc (fun θ hθ => (hang θ hθ).1) hm₁ hms hk₁ R M
  obtain ⟨δI, hδI, hIdent⟩ := exists_frameworkProfileIdentification_radius hK hfwd hk hkin hs₀
    hs hγ hγ₁ ha hc hC hang hk₁
  have hr : 0 < min 1 (κ / 2) := lt_min one_pos (by linarith)
  have hr₁ : min 1 (κ / 2) ≤ 1 := min_le_left _ _
  have hrκ : min 1 (κ / 2) < κ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨gE, gD, gS, C₀, cB, hgE, hgD, hgS, _, _, hMixP⟩ := hMix _ hr hrκ
  set σ : ℝ := min (1 / 4) (1 / (4 * Kp * (gE + 1))) with hσdef
  have hσ : 0 < σ := lt_min (by norm_num) (by positivity)
  set D : ℝ := Kp * (2 * C₀ ^ 2) * max 1 (cB ^ 2) + 1 with hDdef
  have hM₁ : 0 ≤ max 1 (cB ^ 2) := zero_le_one.trans (le_max_left _ _)
  have hD : 0 < D := by positivity
  set ρ : ℝ := min (min δR δI) (min 1 (σ / D)) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hδR hδI) (lt_min one_pos (div_pos hσ hD))
  have hρR : ρ ≤ δR := (min_le_left _ _).trans (min_le_left _ _)
  have hρI : ρ ≤ δI := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₁ : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρσ : ρ ≤ σ / D := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨P, hPrad, hPrate, hPgE, hPgD, hPgS, hPR, hPM, hRatio, hSmallLow, hRecP⟩ :=
    hRec hρ hρR hr hr₁ hgE hgD hgS
  have hSmall : P.pivot * P.growth / P.coercivity * (2 * C₀ ^ 2 * P.radius ^ 2) *
      max 1 (cB ^ 2) ≤ P.small := by
    rw [hPrad]
    have hρ2 : ρ ^ 2 ≤ σ / D := by nlinarith
    have hX : 0 ≤ 2 * C₀ ^ 2 * ρ ^ 2 * max 1 (cB ^ 2) := by positivity
    calc P.pivot * P.growth / P.coercivity * (2 * C₀ ^ 2 * ρ ^ 2) * max 1 (cB ^ 2)
        = P.pivot * P.growth / P.coercivity * (2 * C₀ ^ 2 * ρ ^ 2 * max 1 (cB ^ 2)) := by ring
      _ ≤ Kp * (2 * C₀ ^ 2 * ρ ^ 2 * max 1 (cB ^ 2)) := mul_le_mul_of_nonneg_right hRatio hX
      _ = Kp * (2 * C₀ ^ 2) * max 1 (cB ^ 2) * ρ ^ 2 := by ring
      _ ≤ D * ρ ^ 2 := mul_le_mul_of_nonneg_right (by rw [hDdef]; linarith) (sq_nonneg _)
      _ ≤ D * (σ / D) := mul_le_mul_of_nonneg_left hρ2 hD.le
      _ = σ := by field_simp
      _ ≤ P.small := hSmallLow
  exact ⟨P, hMixP P hPrate hPgE hPgD hPgS hPR hPM hSmall, hRecP, hIdent P (hPrad ▸ hρI)⟩

end KineticTheory.Boltzmann.AMSY
