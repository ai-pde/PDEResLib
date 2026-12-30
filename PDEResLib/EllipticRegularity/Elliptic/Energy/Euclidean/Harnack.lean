import PDEResLib.EllipticRegularity.Elliptic.Energy.Euclidean.LocalMaximum
import PDEResLib.EllipticRegularity.Elliptic.Energy.Euclidean.WeakHarnack
import PDEResLib.EllipticRegularity.Elliptic.Energy.Positivity

/-!
# The Harnack inequality in the De Giorgi classes

Nonnegative functions in the De Giorgi classes of a ball of `ℝᵈ` satisfy the Harnack inequality, up
to the size `K R^β` of the source term.

## Main results

* `exists_weakHarnack_of_neg_mem_dgPlusClassSource`: the **weak Harnack inequality** for `v ≥ 0`
  with `−v` in the one-sided class.
* `exists_harnack_of_mem_dgClassSource`: the **Harnack inequality** for nonnegative functions in the
  two-sided class.

## Implementation notes

The weak Harnack inequality follows from the expansion of positivity. It gives an average of `v^ε`
for a small `ε`, and the local maximum principle with the exponent `ε` closes the argument.

## References

* E. DiBenedetto, N. S. Trudinger, *Harnack inequalities for quasi-minima of variational integrals*,
  Ann. Inst. H. Poincaré Anal. Non Linéaire, 1984.
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ+}

/-- **The weak Harnack inequality in the De Giorgi classes**: if `v ≥ 0` on `B_R(x)` and `−v` is in
the one-sided De Giorgi class of `B_R(x)`, then `(⨍_{B_{σR}} v^ε)^{1/ε} ≤ C (v + K R^β)` almost
everywhere on `B_{σR}(x)`. -/
theorem exists_weakHarnack_of_neg_mem_dgPlusClassSource {p γ τ σ : ℝ} (hp : 1 < p) (hγ : 0 ≤ γ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτd : τ < p / d) (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ ∀ K β : ℝ, 0 ≤ K → 0 ≤ β →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
      (fun y ↦ -v y) ∈ dgPlusClassSource (euclideanEnergy d p hp) γ K β τ x R →
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ v y) →
      ∀ᵐ y ∂volume.restrict (ball x (σ * R)),
        (⨍⁻ y' in ball x (σ * R), ENNReal.ofReal (v y' ^ ε) ∂volume) ^ (1 / ε) ≤
          ENNReal.ofReal (C * (v y + K * R ^ β)) := by
  obtain ⟨θ, h₀, hθ, hθ1, hh₀, hexp⟩ := exists_expansion_positivity_dgPlusClassSource
    (euclideanEnergy d p hp) hγ (positivityFraction_pos (d := d)) hτ hτ1 hτd
  obtain ⟨ε, C, hε, hε1, hC, h⟩ := exists_weakHarnack_of_expandsPositivity (d := d) hθ hθ1 hσ hσ1
  refine ⟨ε, C * (1 + 1 / h₀), hε, hε1, by positivity, fun K β hK hβ x R hR v hv hv0 ↦ ?_⟩
  have hKR : 0 ≤ K * R ^ β := by positivity
  obtain ⟨g, hadm, -⟩ := id hv
  have hvm : AEMeasurable v (volume.restrict (ball x R)) := by
    have h1 : AEMeasurable (fun y ↦ -v y) (volume.restrict (ball x R)) :=
      (euclideanEnergy d p hp).aemeasurable_fst x R _ hadm
    exact h1.neg.congr (ae_of_all _ fun y ↦ neg_neg (v y))
  have hP : ExpandsPositivity (ball x R) v (K * R ^ β / h₀) (positivityFraction d) θ := by
    intro z r hr hsub t ht hNt hmeas
    have hrR := radius_le_of_ball_subset hR hsub
    refine hexp K β hK hβ z r hr v (dgPlusClassSource_restrict hr hsub hv)
      (ae_restrict_of_ae_restrict_of_subset hsub hv0) t ht ?_ hmeas
    calc K * r ^ β ≤ K * R ^ β := by gcongr
      _ ≤ h₀ * t := by rwa [div_le_iff₀' hh₀] at hNt
  have hσR : ball x (σ * R) ⊆ ball x R := ball_subset_ball (by nlinarith)
  filter_upwards [h x R hR v _ (by positivity) hvm hv0 hP,
    ae_restrict_of_ae_restrict_of_subset hσR hv0] with y hy hy0
  refine hy.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h1 : 0 ≤ 1 / h₀ * v y := by positivity
  calc v y + K * R ^ β / h₀ = v y + 1 / h₀ * (K * R ^ β) := by ring
    _ ≤ _ := by linarith

/-- **The Harnack inequality in the De Giorgi classes**: a nonnegative function `u` in the De Giorgi
class of `B_R(x)` satisfies `u(y') ≤ C (u(y) + K R^β)` for almost all `y`, `y'` in `B_{σR}(x)`. -/
theorem exists_harnack_of_mem_dgClassSource {p γ τ σ : ℝ} (hp : 1 < p) (hγ : 0 ≤ γ) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hτd : τ < p / d) (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ K β : ℝ, 0 ≤ K → 0 ≤ β → ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      ∀ u ∈ dgClassSource (euclideanEnergy d p hp) γ K β τ x R,
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ u y) →
      ∀ᵐ y ∂volume.restrict (ball x (σ * R)), ∀ᵐ y' ∂volume.restrict (ball x (σ * R)),
        u y' ≤ C * (u y + K * R ^ β) := by
  set σ' := (1 + σ) / 2 with hσ'
  have hσ'0 : 0 < σ' := by positivity
  have hσ'1 : σ' < 1 := by linarith
  obtain ⟨ε, C₁, hε, hε1, hC₁, hweak⟩ :=
    exists_weakHarnack_of_neg_mem_dgPlusClassSource (d := d) hp hγ hτ hτ1 hτd hσ'0 hσ'1
  obtain ⟨C₂, hC₂, hmax⟩ := exists_ae_le_rpow_of_mem_dgPlusClassSource (d := d) hp hγ hτ hτ1 hτd hε
    (hε1.trans_lt hp)
  set δ := (1 - σ) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  set c := ((σ' / δ) ^ (d : ℕ)) ^ (1 / ε)
  have hc : 0 < c := by positivity
  refine ⟨C₂ * (c * C₁ + 1), by positivity, fun K β hK hβ x R hR u hu hu0 ↦ ?_⟩
  have hKR : 0 ≤ K * R ^ β := by positivity
  have hsub' : ball x (σ' * R) ⊆ ball x R := ball_subset_ball (by nlinarith)
  have hsub : ball x (σ * R) ⊆ ball x (σ' * R) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (hweak K β hK hβ x R hR u (neg_mem_dgPlusClassSource hu) hu0),
    ae_restrict_of_ae_restrict_of_subset (hsub.trans hsub') hu0] with y hy hy0
  set T := C₁ * (u y + K * R ^ β)
  have hT : 0 ≤ T := by positivity
  have hδR : 0 < δ * R := by positivity
  refine ae_restrict_of_forall_ball measurableSet_ball fun z hz ↦
    ⟨δ * R / 2, by positivity, ?_⟩
  have hzsub : ball z (δ * R) ⊆ ball x (σ' * R) := by
    refine ball_subset_ball' ?_
    have h1 := mem_ball.1 hz
    have h2 : σ' * R = δ * R + σ * R := by
      rw [hσ', hδ]
      ring
    linarith
  have hav : (⨍⁻ y' in ball z (δ * R), ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume) ^ (1 / ε) ≤
      ENNReal.ofReal (c * T) := by
    have h1 : ∫⁻ y' in ball z (δ * R), ENNReal.ofReal (max (u y') 0 ^ ε) ≤
        ∫⁻ y' in ball x (σ' * R), ENNReal.ofReal (u y' ^ ε) := by
      refine (lintegral_mono_set hzsub).trans_eq (lintegral_congr_ae ?_)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' hu0] with y' hy'
      rw [max_eq_left hy']
    have h2 : ⨍⁻ y' in ball z (δ * R), ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume ≤
        ENNReal.ofReal ((σ' / δ) ^ (d : ℕ)) *
          ⨍⁻ y' in ball x (σ' * R), ENNReal.ofReal (u y' ^ ε) ∂volume := by
      have hω := volume_real_ball_pos d
      have h3 : volume (ball x (σ' * R)) =
          ENNReal.ofReal ((σ' / δ) ^ (d : ℕ)) * volume (ball z (δ * R)) := by
        rw [volume_ball_eq x (by positivity), volume_ball_eq z hδR,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← mul_assoc, ← mul_pow]
        congr 2
        field_simp
      have h4 : ENNReal.ofReal ((σ' / δ) ^ (d : ℕ)) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (by positivity)).ne'
      rw [setLAverage_eq, setLAverage_eq, h3, ← mul_div_assoc,
        ENNReal.mul_div_mul_left _ _ h4 ENNReal.ofReal_ne_top]
      exact ENNReal.div_le_div_right h1 _
    calc _ ≤ (ENNReal.ofReal ((σ' / δ) ^ (d : ℕ)) *
          ⨍⁻ y' in ball x (σ' * R), ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) := by gcongr
      _ = ENNReal.ofReal c *
          (⨍⁻ y' in ball x (σ' * R), ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal T := by gcongr
      _ = _ := (ENNReal.ofReal_mul hc.le).symm
  refine (hmax K β hK hβ z (δ * R) hδR u (dgPlusClassSource_restrict hδR (hzsub.trans hsub')
    (dgClassSource_subset_dgPlusClassSource hu))).mono fun y' hy' ↦ hy'.trans ?_
  rw [mul_assoc C₂]
  refine mul_le_mul_of_nonneg_left ?_ hC₂.le
  have h5 : K * (δ * R) ^ β ≤ K * R ^ β := by
    gcongr
    nlinarith
  calc _ ≤ c * T + K * R ^ β :=
        add_le_add (ENNReal.toReal_le_of_le_ofReal (by positivity) hav) h5
    _ ≤ (c * C₁ + 1) * (u y + K * R ^ β) := by
        rw [add_mul, one_mul, mul_assoc]
        linarith

end EllipticRegularity
