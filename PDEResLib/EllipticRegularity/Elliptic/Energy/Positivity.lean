import PDEResLib.EllipticRegularity.Elliptic.Energy.Oscillation

/-!
# Expansion of positivity for abstract De Giorgi classes

If a nonnegative function `v` such that `−v` satisfies the Caccioppoli inequalities is at least `t`
on a fixed fraction of a ball, then it is at least `θ t` almost everywhere on the ball of half the
radius.

## Main results

* `exists_expansion_positivity_dgPlusClassSource`: **expansion of positivity** in an energy setting,
  on balls where the source term is small compared with `t`.

## Implementation notes

This is De Giorgi's second lemma for the function `1 − v / t`, which is at most one because `v ≥ 0`.

## References

* E. DiBenedetto, U. Gianazza, V. Vespri, *Harnack's Inequality for Degenerate and Singular
  Parabolic Equations*, Springer, 2012.
-/

open MeasureTheory

noncomputable section

namespace EllipticRegularity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (E : EnergySetting X μ)

/-- **Expansion of positivity**: let `v ≥ 0` on `B(z, r)`, with `−v` in the one-sided class.
If `v ≥ t` on a fraction `μ₀` of `B(z, r/2)` and the source term satisfies `K r^β ≤ h₀ t`, then
`v ≥ θ t` on `B(z, r/4)`. -/
theorem exists_expansion_positivity_dgPlusClassSource {γ μ₀ τ : ℝ} (hγ : 0 ≤ γ) (hμ₀ : 0 < μ₀)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτν : τ < E.p / E.nu) :
    ∃ θ h₀ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < h₀ ∧ ∀ K β : ℝ, 0 ≤ K → 0 ≤ β → ∀ z r, 0 < r → ∀ v : X → ℝ,
      (fun y ↦ -v y) ∈ dgPlusClassSource E γ K β τ z r →
      (∀ᵐ y ∂μ.restrict (E.ball z r), 0 ≤ v y) → ∀ t : ℝ, 0 < t → K * r ^ β ≤ h₀ * t →
      ENNReal.ofReal μ₀ * μ (E.ball z (r / 2)) ≤ μ {y | y ∈ E.ball z (r / 2) ∧ t ≤ v y} →
      ∀ᵐ y ∂μ.restrict (E.ball z (r / 4)), θ * t ≤ v y := by
  obtain ⟨θ, h₀, hθ, hθ1, hh₀, h⟩ := measureToPointwise_dgPlusClassSource E hγ hμ₀ hτ hτ1 hτν
  refine ⟨θ, h₀, hθ, hθ1, hh₀, fun K β hK hβ z r hr v hv hv0 t ht hKt hμ ↦ ?_⟩
  have hle : t⁻¹ * K * r ^ β ≤ h₀ := by
    rw [mul_assoc, inv_mul_le_iff₀ ht, mul_comm t]
    exact hKt
  have hset : {y | y ∈ E.ball z (r / 2) ∧ t ≤ v y} =
      {y | y ∈ E.ball z (r / 2) ∧ t⁻¹ * -v y + 1 ≤ 0} := by
    ext y
    refine and_congr_right fun _ ↦ ?_
    rw [mul_neg, neg_add_le_iff_le_add, add_zero, ← div_eq_inv_mul, one_le_div ht]
  have key := h β hβ z r hr (fun y ↦ t⁻¹ * -v y + 1)
    ⟨t⁻¹ * K, by positivity, hle, dgPlusClassSource_affine hK hv (by positivity) 1⟩
    (hv0.mono fun y hy ↦ by
      have : 0 ≤ t⁻¹ * v y := by positivity
      linarith) (hμ.trans_eq (congrArg μ hset))
  filter_upwards [key] with y hy
  have h1 : θ ≤ t⁻¹ * v y := by linarith
  rwa [← div_eq_inv_mul, le_div_iff₀ ht] at h1

end EllipticRegularity
