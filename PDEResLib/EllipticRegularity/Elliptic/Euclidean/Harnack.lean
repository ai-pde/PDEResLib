import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.ReverseHolder
import PDEResLib.EllipticRegularity.Elliptic.Euclidean.LocalMaximum
import PDEResLib.EllipticRegularity.Elliptic.Euclidean.WeakHarnack
import PDEResLib.EllipticRegularity.Elliptic.Energy.Positivity

/-!
# The Harnack inequality in the De Giorgi classes

Nonnegative functions in the De Giorgi classes of a ball of `ℝᵈ` satisfy the Harnack inequality, up
to the size `K R^β` of the source term.

## Main results

* `exists_weakHarnack_of_neg_mem_dgPlusClassSource`: the **weak Harnack inequality** for `v ≥ 0`
  with `−v` in the one-sided class.
* `exists_harnack_of_weakHarnack`: the weak Harnack inequality and the local maximum principle imply
  the Harnack inequality.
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

/-- **From the weak Harnack inequality to the Harnack inequality**: let `u ≥ 0` on `B_R(x)` satisfy
the weak Harnack inequality on `B_{σ'R}(x)`, `σ' = (1 + σ)/2`, and the local maximum principle on
all balls in `B_R(x)`, both with the exponent `ε` and the error `N`. Then `u(y') ≤ C (u(y) + N)` for
almost all `y`, `y'` in `B_{σR}(x)`. -/
theorem exists_harnack_of_weakHarnack (d : ℕ+) {ε σ C₁ C₂ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hσ1 : σ < 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (R N : ℝ), 0 < R → 0 ≤ N →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ u y) →
      (∀ᵐ y ∂volume.restrict (ball x ((1 + σ) / 2 * R)),
        (⨍⁻ y' in ball x ((1 + σ) / 2 * R), ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) ≤
          ENNReal.ofReal (C₁ * (u y + N))) →
      (∀ z r, 0 < r → ball z r ⊆ ball x R → ∀ᵐ y ∂volume.restrict (ball z (r / 2)),
        u y ≤ C₂ * (((⨍⁻ y' in ball z r, ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume) ^
          (1 / ε)).toReal + N)) →
      ∀ᵐ y ∂volume.restrict (ball x (σ * R)), ∀ᵐ y' ∂volume.restrict (ball x (σ * R)),
        u y' ≤ C * (u y + N) := by
  set δ := (1 - σ) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  set c := (((1 + σ) / 2 / δ) ^ (d : ℕ)) ^ (1 / ε)
  have hc : 0 < c := by positivity
  refine ⟨C₂ * (c * C₁ + 1), by positivity, fun x R N hR hN u hu0 hweak hmax ↦ ?_⟩
  have hsub' : ball x ((1 + σ) / 2 * R) ⊆ ball x R := ball_subset_ball (by nlinarith)
  have hsub : ball x (σ * R) ⊆ ball x ((1 + σ) / 2 * R) := ball_subset_ball (by nlinarith)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hweak,
    ae_restrict_of_ae_restrict_of_subset (hsub.trans hsub') hu0] with y hy hy0
  have hδR : 0 < δ * R := by positivity
  refine ae_restrict_of_forall_ball measurableSet_ball fun z hz ↦ ⟨δ * R / 2, by positivity, ?_⟩
  have hδσ : (1 + σ) / 2 * R = δ * R + σ * R := by rw [hδ]; ring
  have hzsub : ball z (δ * R) ⊆ ball x ((1 + σ) / 2 * R) :=
    ball_subset_ball' (by linarith [mem_ball.1 hz])
  have hav : (⨍⁻ y' in ball z (δ * R), ENNReal.ofReal (max (u y') 0 ^ ε) ∂volume) ^ (1 / ε) ≤
      ENNReal.ofReal (c * (C₁ * (u y + N))) := by
    have h0 := (ae_restrict_iff' measurableSet_ball).1
      (ae_restrict_of_ae_restrict_of_subset (hzsub.trans hsub') hu0)
    have h1 := setLAverage_ball_le_of_subset hδR (by positivity) hzsub
      fun y' ↦ ENNReal.ofReal (u y' ^ ε)
    rw [mul_div_mul_right _ _ hR.ne'] at h1
    rw [setLAverage_congr_fun_ae measurableSet_ball
      (h0.mono fun y' hy' hz' ↦ by rw [max_eq_left (hy' hz')])]
    refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ENNReal.ofReal_mul hc.le]
    gcongr
  refine (hmax z (δ * R) hδR (hzsub.trans hsub')).mono fun y' hy' ↦ hy'.trans ?_
  have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hav
  rw [mul_assoc C₂]
  gcongr
  linarith [mul_nonneg (mul_nonneg hc.le hC₁.le) hN, mul_nonneg hc.le hN]

/-- **The Harnack inequality in the De Giorgi classes**: a nonnegative function `u` in the De Giorgi
class of `B_R(x)` satisfies `u(y') ≤ C (u(y) + K R^β)` for almost all `y`, `y'` in `B_{σR}(x)`. -/
theorem exists_harnack_of_mem_dgClassSource {p γ τ σ : ℝ} (hp : 1 < p) (hγ : 0 ≤ γ) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hτd : τ < p / d) (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ K β : ℝ, 0 ≤ K → 0 ≤ β → ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      ∀ u ∈ dgClassSource (euclideanEnergy d p hp) γ K β τ x R,
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ u y) →
      ∀ᵐ y ∂volume.restrict (ball x (σ * R)), ∀ᵐ y' ∂volume.restrict (ball x (σ * R)),
        u y' ≤ C * (u y + K * R ^ β) := by
  obtain ⟨ε, C₁, hε, hε1, hC₁, hweak⟩ := exists_weakHarnack_of_neg_mem_dgPlusClassSource (d := d) hp
    hγ hτ hτ1 hτd (by positivity : 0 < (1 + σ) / 2) (by linarith)
  obtain ⟨C₂, hC₂, hmax⟩ := exists_ae_le_rpow_of_mem_dgPlusClassSource (d := d) hp hγ hτ hτ1 hτd hε
    (hε1.trans_lt hp)
  obtain ⟨C, hC, h⟩ := exists_harnack_of_weakHarnack d hε hσ hσ1 hC₁ hC₂
  refine ⟨C, hC, fun K β hK hβ x R hR u hu hu0 ↦ h x R (K * R ^ β) hR (by positivity) u hu0
    (hweak K β hK hβ x R hR u (neg_mem_dgPlusClassSource hu) hu0) fun z r hr hsub ↦ ?_⟩
  filter_upwards [hmax K β hK hβ z r hr u
    (dgPlusClassSource_restrict hr hsub (dgClassSource_subset_dgPlusClassSource hu))] with y hy
  have := radius_le_of_ball_subset hR hsub
  exact hy.trans (by gcongr)

end EllipticRegularity
