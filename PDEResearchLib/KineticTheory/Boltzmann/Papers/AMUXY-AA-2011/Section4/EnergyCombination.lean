import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.EnergyComparison
/-! # Combining the three integrated estimates of AA Section 4 -/
open PDEResLib
namespace KineticTheory.Boltzmann.AMUXY.AA
/-- Combine the integrated forms of (4.5), (4.7), and (4.10), before absorbing
the nonlinear remainder by smallness. Here `G` is the integrated macroscopic gradient,
`U` the unweighted spatial microscopic dissipation, and `D` the weighted microscopic dissipation. -/
theorem exists_hardEnergyCombination {a b d r A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hr : 0 < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ σ κ C' : ℝ, 1 ≤ σ ∧ 0 < κ ∧ 0 ≤ C' ∧
      ∀ {m e w G U D R : ℝ}, 0 ≤ G → 0 ≤ U → 0 ≤ D → 0 ≤ R →
        m + a * G ≤ A * (U + R) →
        e + b * U ≤ B * R →
        w + d * D ≤ C * U + (r * a / 2) * G + C * R →
        σ * e + r * m + w + κ * (G + D) ≤ C' * R := by
  let σ := 1 + (r * A + C) / b
  let κ := min (r * a / 2) d
  let C' := σ * B + r * A + C
  have hσ : 1 ≤ σ := le_add_of_nonneg_right (by positivity)
  have hκ : 0 < κ := lt_min (by positivity) hd
  have hσb : σ * b = b + r * A + C := by
    unfold σ
    rw [add_mul, div_mul_cancel₀ _ hb.ne', one_mul]
    ring
  refine ⟨σ, κ, C', hσ, hκ, by unfold C'; positivity, fun hG hU hD _ hm he hw => ?_⟩
  have hg := mul_le_mul_of_nonneg_right (min_le_left (r * a / 2) d) hG
  have hd' := mul_le_mul_of_nonneg_right (min_le_right (r * a / 2) d) hD
  have he' := mul_le_mul_of_nonneg_left he (zero_le_one.trans hσ)
  have hm' := mul_le_mul_of_nonneg_left hm hr.le
  rw [mul_add σ, ← mul_assoc, hσb] at he'
  rw [mul_add r, ← mul_assoc] at hm'
  have hBU := mul_nonneg hb.le hU
  unfold C'
  nlinarith only [hg, hd', he', hm', hw, hBU]
end KineticTheory.Boltzmann.AMUXY.AA
