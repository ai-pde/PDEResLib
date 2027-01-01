import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.LocalMaximum

/-!
# The Harnack inequality for the parabolic nonlocal equation

Let `u` be a weak solution of `∂ₜu + L_{K(t)} u = f` with `|f| ≤ N` which is nonnegative in
`[t₀, t₀ + S R^{2s}] × B_R(x₀)`. For `t ∈ [t₀ + R^{2s}/2, t₀ + R^{2s}]` and
`t' ∈ [t₀ + τ R^{2s}, t₀ + S R^{2s}]` with `τ > 1`,

  `u(t, x) ≤ C (u(t', x') + ∫_{t₀}^{t'} m(−u(σ)) dσ + N (t' − t₀))` for `x, x' ∈ B_{R/2}(x₀)`,
 where `m` is the far mass. Outside the ball `u` may be negative, and only the integral in time of
the far mass is used. The proof combines the local maximum principle and the weak Harnack
inequality, whose common quantity is the integral in time of the total mass of `u`.

## References

* M. Strömqvist, *Harnack's inequality for parabolic nonlocal equations*, Ann. Inst. H. Poincaré
  Anal. Non Linéaire 36 (2019).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal Interval

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The parabolic nonlocal Harnack inequality.** -/
theorem exists_parabolicNonlocal_harnack (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) {lam Lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 ≤ A) (hLam : 0 ≤ Lam) (R₀ : ℝ) {τ S : ℝ} (hτ : 1 < τ) (hS : τ ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ → E → E → ℝ) (x₀ : E) (t₀ R N : ℝ) (Ω : Set E) (f u : ℝ → E → ℝ),
      IsParabolicNonlocalKernel s lam Lam A K → 0 < R → R ≤ R₀ → ball x₀ R ⊆ Ω → 0 ≤ N →
      IsParabolicNonlocalSol s (Icc t₀ (t₀ + R ^ (2 * s) * S)) Ω K f u →
      (∀ t ∈ Icc t₀ (t₀ + R ^ (2 * s) * S), ∀ᵐ x : E, x ∈ Ω → |f t x| ≤ N) →
      (∀ t ∈ Icc t₀ (t₀ + R ^ (2 * s) * S), ∀ᵐ x ∂volume.restrict (ball x₀ R), 0 ≤ u t x) →
      ∀ t ∈ Icc (t₀ + R ^ (2 * s) / 2) (t₀ + R ^ (2 * s)),
      ∀ t' ∈ Icc (t₀ + R ^ (2 * s) * τ) (t₀ + R ^ (2 * s) * S),
        ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)), ∀ᵐ x' ∂volume.restrict (ball x₀ (R / 2)),
          u t x ≤ C * (u t' x' + (∫ σ in t₀..t', farMass s x₀ R fun y ↦ -u σ y) +
            N * (t' - t₀)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_le_integral_totalMass (d := d) hd hs hs1 hlam hA hLam R₀
  obtain ⟨C₂, hC₂, h2⟩ := exists_weakHarnack (d := d) hd hs hs1 hlam hA hLam R₀ one_pos hτ hS
  refine ⟨C₁ * (C₂ + 1), by positivity,
    fun K x₀ t₀ R N Ω f u hK hR hRR hΩ hN hu hf hu0 t ht t' ht' ↦ ?_⟩
  have hl : 0 < R ^ (2 * s) := by positivity
  have hsup := hu.super.of_neg_le hN fun t ht ↦ (hf t ht).mono fun x hx hxΩ ↦ (abs_le.1 (hx hxΩ)).1
  have hsub := hu.sub.of_le hN fun t ht ↦ (hf t ht).mono fun x hx hxΩ ↦ (abs_le.1 (hx hxΩ)).2
  have e : t₀ + R ^ (2 * s) - R ^ (2 * s) = t₀ := add_sub_cancel_right _ _
  have hI : Icc (t₀ + R ^ (2 * s) - R ^ (2 * s)) (t₀ + R ^ (2 * s)) ⊆
      Icc t₀ (t₀ + R ^ (2 * s) * S) :=
    Icc_subset_Icc e.ge (by nlinarith)
  have h3 := h1 K x₀ (t₀ + R ^ (2 * s)) R N Ω u hK hR hRR hΩ hN (hsub.mono hI Subset.rfl) t
    ⟨by linarith [ht.1], ht.2⟩
  have h4 := h2 K x₀ t₀ R N Ω u hK hR hRR hΩ hN hsup hu0 t' ht'
  rw [e] at h3
  rw [mul_one] at h4
  have ht0 : t₀ + R ^ (2 * s) ≤ t' := by nlinarith [ht'.1]
  have hsub2 : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have h5 := ae_restrict_of_ae_restrict_of_subset hsub2 (hu0 t' ⟨by linarith, ht'.2⟩)
  filter_upwards [h3] with x hx
  filter_upwards [h4, h5] with x' hx' hu'
  have h6 : N * R ^ (2 * s) ≤ N * (t' - t₀) := mul_le_mul_of_nonneg_left (by linarith) hN
  have h7 : 0 ≤ ∫ σ in t₀..t', farMass s x₀ R fun y ↦ -u σ y :=
    intervalIntegral.integral_nonneg (by linarith) fun σ _ ↦ farMass_nonneg _ _ _ _
  calc u t x ≤ C₁ * ((∫ σ in t₀..t₀ + R ^ (2 * s), totalMass s x₀ R (u σ)) + N * R ^ (2 * s)) := hx
    _ ≤ C₁ * (C₂ * (u t' x' + (∫ σ in t₀..t', farMass s x₀ R fun y ↦ -u σ y) + N * (t' - t₀)) +
          (u t' x' + (∫ σ in t₀..t', farMass s x₀ R fun y ↦ -u σ y) + N * (t' - t₀))) := by
        gcongr
        linarith
    _ = _ := by ring

end EllipticRegularity
