import PDEResLib.EllipticRegularity.Parabolic.Energy.Setting

/-!
# Rescaling the gradient bound of a parabolic energy setting

The parabolic De Giorgi classes are normalized: the time slices and the gradient enter the energy
inequality with the same coefficient. For an equation with ellipticity constant `lam` the gradient
has the coefficient `lam`, and the pair `(u, √lam |∇u|)` is normalized. This file gives the energy
setting whose admissible pairs are `(u, κ g)`.

## Main definitions

* `ParabolicEnergySetting.scaleGrad P κ hκ`: the setting with admissible pairs `(u, κ g)`.

## References

* E. DiBenedetto, *Degenerate Parabolic Equations*, Springer, 1993, Chapter II.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {Y : Type*} [MeasurableSpace Y] {μY : Measure Y} [SFinite μY]

/-- The parabolic energy setting whose admissible pairs are `(u, κ g)` for the admissible pairs
`(u, g)` of `P`. The spatial balls are the same. -/
def ParabolicEnergySetting.scaleGrad (P : ParabolicEnergySetting Y μY) (κ : ℝ) (hκ : 0 < κ) :
    ParabolicEnergySetting Y μY where
  spatial := P.spatial
  nu := P.nu
  one_le_nu := P.one_le_nu
  adm z r := {ug | ∃ g, (ug.1, g) ∈ P.adm z r ∧ ug.2 = fun y ↦ κ * g y}
  adm_restrict z r z' r' hr' h := fun _ ⟨g, hg, e⟩ ↦ ⟨g, P.adm_restrict z r z' r' hr' h hg, e⟩
  adm_affine := by
    rintro z r ⟨u, _⟩ ⟨g, hg, rfl⟩ a b ha
    exact ⟨_, P.adm_affine z r (u, g) hg a b ha, funext fun y ↦ by ring⟩
  adm_neg := by
    rintro z r ⟨u, _⟩ ⟨g, hg, rfl⟩
    exact ⟨g, P.adm_neg z r (u, g) hg, rfl⟩
  measurable_fst := by
    rintro z r ⟨u, _⟩ ⟨g, hg, rfl⟩
    exact P.measurable_fst z r (u, g) hg
  measurable_snd := by
    rintro z r ⟨u, _⟩ ⟨g, hg, rfl⟩
    exact (P.measurable_snd z r _ hg).const_mul κ
  snd_nonneg := by
    rintro z r ⟨u, _⟩ ⟨g, hg, rfl⟩ y
    exact mul_nonneg hκ.le (P.snd_nonneg z r _ hg y)
  lintegral_lt_top := by
    rintro z r ⟨u, _⟩ ⟨g, hg, rfl⟩
    exact P.lintegral_lt_top z r (u, g) hg
  sobolevConst θ := P.sobolevConst θ * max 1 (κ ^ 2)⁻¹
  sobolev := by
    rintro z r hr θ hθ hθ1 ⟨u, _⟩ ⟨g, hg, rfl⟩ ρ hρ hρr k
    refine (P.sobolev z r hr θ hθ hθ1 _ hg ρ hρ hρr k).trans ?_
    have hc : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 (κ ^ 2)⁻¹) := by
      rw [ENNReal.one_le_ofReal]
      exact le_max_left _ _
    have hg2 : ∀ s : Set (ℝ × Y), ∫⁻ y in s, ENNReal.ofReal (g y ^ 2) ∂(volume.prod μY) ≤
        ENNReal.ofReal (max 1 (κ ^ 2)⁻¹) *
          ∫⁻ y in s, ENNReal.ofReal ((κ * g y) ^ 2) ∂(volume.prod μY) := fun s ↦ by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc g y ^ 2 = (κ ^ 2)⁻¹ * (κ * g y) ^ 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    rw [ENNReal.ofReal_mul' (by positivity), mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [mul_add, mul_add]
    refine add_le_add (add_le_add ?_ (le_mul_of_one_le_left zero_le hc))
      (le_mul_of_one_le_left zero_le hc)
    rw [mul_left_comm]
    exact mul_le_mul_right (hg2 _) _
  isoConst := P.isoConst * κ⁻¹
  isoperimetric := by
    rintro z r hr ⟨u, _⟩ ⟨g, hg, rfl⟩
    filter_upwards [P.isoperimetric z r hr _ hg] with s hs k h hkh hne
    refine (hs k h hkh hne).trans_eq ?_
    simp only [ENNReal.ofReal_mul hκ.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      show P.isoConst * κ⁻¹ * r = P.isoConst * r * κ⁻¹ by ring,
      ENNReal.ofReal_mul' (by positivity : 0 ≤ κ⁻¹)]
    have : ENNReal.ofReal κ⁻¹ * ENNReal.ofReal κ = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one]
    have key (a m c c' J : ℝ≥0∞) (hc : c * c' = 1) : a * m * J = a * c * m * c' * J := by
      calc a * m * J = a * m * (c * c') * J := by rw [hc, mul_one]
        _ = _ := by ring
    exact key _ _ _ _ _ this

end EllipticRegularity
