import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Class
import PDEResLib.EllipticRegularity.Elliptic.Energy.Euclidean

/-!
# Local boundedness and oscillation decay for weak solutions

The theorems of De Giorgi for the equation `−∇·(A ∇u) + b·∇u = 0` with bounded measurable
coefficients.

## Main results

* `exists_ae_le_of_isWeakSubsolution`: **local boundedness** from above of weak subsolutions.
* `exists_ae_abs_le_of_isWeakSolution`: local boundedness of weak solutions.
* `exists_oscillation_decay_of_isWeakSolution`: the oscillation of a weak solution on balls of
  radius `r` decays like `r^α`.

## Implementation notes

The constants depend only on the dimension, on the ellipticity constants, and on a bound `κ` of
`B R`, where `B` bounds the drift and `R` is the radius of the ball.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino, 1957.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace Set Metric
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-- A ball contained in another ball has a smaller radius. -/
theorem radius_le_of_ball_subset {d : ℕ+} {z z' : EuclideanSpace ℝ (Fin d)} {r r' : ℝ}
    (hr' : 0 < r') (h : ball z r ⊆ ball z' r') : r ≤ r' := by
  refine le_of_forall_lt_imp_le_of_dense fun s hs ↦ ?_
  rcases le_or_gt s 0 with hs0 | hs0
  · exact hs0.trans hr'.le
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    have : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
    inferInstance
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) hs0.le
  have h1 := h (show z + v ∈ ball z r by simpa [hv] using hs)
  have h2 := h (show z - v ∈ ball z r by simpa [mem_ball, dist_eq_norm, hv] using hs)
  rw [mem_ball, dist_eq_norm] at h1 h2
  have h3 : ‖(2 : ℝ) • v‖ ≤ ‖z + v - z'‖ + ‖z - v - z'‖ := by
    refine le_of_eq_of_le ?_ (norm_sub_le _ _)
    congr 1
    module
  rw [norm_smul, Real.norm_of_nonneg zero_le_two, hv] at h3
  linarith

variable {d : ℕ+}

/-- **Local boundedness of weak subsolutions**: if `−∇·(A ∇u) + b·∇u ≤ 0` in `Ω` and
`B_R(x₀) ⊆ Ω`, then `u ≤ k + C (⨍_{B_R} (u − k)₊²)^{1/2}` a.e. in `B_{R/2}(x₀)`, for every `k`. -/
theorem exists_ae_le_of_isWeakSubsolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSubsolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ → ∀ k : ℝ,
        ∀ᵐ y ∂volume.restrict (ball x₀ (R / 2)),
          u y ≤ k + C * ((⨍⁻ y' in ball x₀ R,
            ENNReal.ofReal (max (u y' - k) 0 ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal := by
  obtain ⟨C₀, hC₀⟩ := exists_memDeGiorgiPlus_of_isWeakSubsolution d
  obtain ⟨C, hC, hbd⟩ := ae_le_add_of_memDeGiorgiPlus d one_lt_two
    (deGiorgiConst_nonneg (C₀ := C₀) (Lam := Lam) (κ := κ) hlam)
  refine ⟨C, hC, fun Ω A b u B h hA hb hB hB0 x₀ R hR hΩ hκ ↦ ?_⟩
  have hU : (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤ Ω := hΩ
  refine hbd x₀ R hR u (by simpa using h.1.mono_set hU) (hC₀ _ A b u lam Lam B κ (h.mono hU)
    (hA.mono hU) (hb.mono_measure (Measure.restrict_mono hU le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hU hB) hB0 fun x r hr ↦ ?_)
  exact (mul_le_mul_of_nonneg_left (radius_le_of_ball_subset hR hr) hB0).trans hκ

/-- Weak solutions are in the De Giorgi class of every ball `B_R(x₀) ⊆ Ω` with `B R ≤ κ`. -/
private theorem exists_memDeGiorgi_ball (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
        MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal 2) 1 u ∧
          MemDeGiorgi 2 γ ⟨ball x₀ R, isOpen_ball⟩ u := by
  obtain ⟨C₀, hC₀⟩ := exists_memDeGiorgi_of_isWeakSolution d
  refine ⟨_, deGiorgiConst_nonneg (C₀ := C₀) (Lam := Lam) (κ := κ) hlam,
    fun Ω A b u B h hA hb hB hB0 x₀ R hR hΩ hκ ↦ ?_⟩
  have hU : (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤ Ω := hΩ
  refine ⟨by simpa using h.1.mono_set hU, hC₀ _ A b u lam Lam B κ (h.mono hU) (hA.mono hU)
    (hb.mono_measure (Measure.restrict_mono hU le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hU hB) hB0 fun x r hr ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (radius_le_of_ball_subset hR hr) hB0).trans hκ

/-- **Local boundedness of weak solutions**: if `−∇·(A ∇u) + b·∇u = 0` in `Ω` and `B_R(x₀) ⊆ Ω`,
then `|u| ≤ C (⨍_{B_R} |u|²)^{1/2}` a.e. in `B_{R/2}(x₀)`. -/
theorem exists_ae_abs_le_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω → B * R ≤ κ →
        ∀ᵐ y ∂volume.restrict (ball x₀ (R / 2)),
          |u y| ≤ C * ((⨍⁻ y' in ball x₀ R,
            ENNReal.ofReal (|u y'| ^ (2 : ℝ)) ∂volume) ^ (1 / (2 : ℝ))).toReal := by
  obtain ⟨γ, hγ, hDG⟩ := exists_memDeGiorgi_ball d hlam Lam κ
  obtain ⟨C, hC, hbd⟩ := ae_abs_le_of_memDeGiorgi d one_lt_two hγ
  refine ⟨C, hC, fun Ω A b u B h hA hb hB hB0 x₀ R hR hΩ hκ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hDG Ω A b u B h hA hb hB hB0 x₀ R hR hΩ hκ
  exact hbd x₀ R hR u h1 h2

/-- **Oscillation decay for weak solutions**: if `−∇·(A ∇u) + b·∇u = 0` in `Ω`, `B_{2s}(z) ⊆ Ω` and
`|u| ≤ M` in `B_s(z)`, then on every ball `B_r(z)` with `r ≤ s/2` the solution is within
`C (r/s)^α M` of a constant. -/
theorem exists_oscillation_decay_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (B : ℝ), IsWeakSolution Ω A b 0 0 u → IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) → 0 ≤ B →
      ∀ (z : EuclideanSpace ℝ (Fin d)) (s : ℝ), 0 < s → ball z (2 * s) ⊆ Ω → B * (2 * s) ≤ κ →
      ∀ M : ℝ, (∀ᵐ y ∂volume.restrict (ball z s), |u y| ≤ M) → ∀ r, 0 < r → r ≤ s / 2 →
        ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (ball z r), |u y - c| ≤ C * (r / s) ^ α * M := by
  obtain ⟨γ, hγ, hDG⟩ := exists_memDeGiorgi_ball d hlam Lam κ
  obtain ⟨α, C, hα, hC, hdec⟩ := exists_holder_deGiorgi d one_lt_two hγ
  refine ⟨α, C, hα, hC, fun Ω A b u B h hA hb hB hB0 z s hs hΩ hκ M hM r hr hrs ↦ ?_⟩
  have hmem : u ∈ deGiorgiClass 2 γ z s :=
    hDG Ω A b u B h hA hb hB hB0 z (2 * s) (by positivity) hΩ hκ
  have hv := (isScaleInvariantClass_deGiorgiClass one_le_two).rescale z s hs u hmem
  have hM' := (ae_restrict_cyl_iff (G := euclidean d) (z := z) hs one_pos
    (P := fun y ↦ |u y| ≤ M)).1 (by rw [mul_one]; exact hM)
  obtain ⟨c, hc⟩ := hdec _ hv M hM' 0 (mem_ball_self (by norm_num)) (r / s) (by positivity)
    (by rw [div_le_iff₀ hs]; linarith)
  refine ⟨c, ?_⟩
  have := (ae_restrict_cyl_iff (G := euclidean d) (z := z) hs (div_pos hr hs)
    (P := fun y ↦ |u y - c| ≤ C * (r / s) ^ α * M)).2 hc
  rwa [mul_div_cancel₀ _ hs.ne'] at this

end EllipticRegularity
