import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.ChangeOfVariables
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.HolderTwoBound
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.DifferenceQuotients

/-!
# Parabolic equations on the flat side of a boundary chart

A chart at a boundary point of `Ω` maps the lateral boundary `ℝ × ∂Ω` near this point to a
hyperplane. Parabolic equations in non-divergence form are transformed into equations of the same
form, where the matrix and the drift at the time `t` are those of the elliptic operator with the
coefficients at the time `t`. The bounds of the new coefficients depend only on the chart and on the
bounds of the coefficients.

## Main definitions

* `slice g t`: the function `x ↦ g (t, x)`.

## Main results

* `IsClassicalSolution.comp_invFun`: solutions on the flat side of a chart.
* `BoundaryChart.exists_parabolic_coeff_bounds`: the bounds of the coefficients on the flat side.
-/

open Set Metric
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-- The function `x ↦ g (t, x)` at the time `t`. -/
def slice {E G : Type*} (g : ℝ × E → G) (t : ℝ) (x : E) : G := g (t, x)

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {α : ℝ} {Ω : Set (𝔼 d)} {x₀ : 𝔼 d} (Φ : BoundaryChart α Ω x₀)
  {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d} {c f u : ℝ × (𝔼 d) → ℝ}

/-- **Classical solutions on the flat side of a chart.** -/
theorem IsClassicalSolution.comp_invFun (hΩ : IsOpen Ω) {J : Set ℝ} (hJ : IsOpen J) {r : ℝ}
    (hr : r ≤ Φ.radius) (h : IsClassicalSolution (J ×ˢ (Φ.nbhd r ∩ Ω)) A b c f u) :
    IsClassicalSolution (J ×ˢ (Φ.flatBall r ∩ Φ.halfSpace))
      (fun z ↦ Φ.matrix (slice A z.1) z.2) (fun z ↦ Φ.drift (slice A z.1) (slice b z.1) z.2)
      (fun z ↦ c (z.1, Φ.invFun z.2)) (fun z ↦ f (z.1, Φ.invFun z.2))
      fun z ↦ u (z.1, Φ.invFun z.2) := by
  have hopen : IsOpen (J ×ˢ (Φ.nbhd r ∩ Ω)) := hJ.prod ((Φ.isOpen_nbhd r).inter hΩ)
  have hmaps := Φ.mapsTo_invFun hr
  have hw := h.isC21On.comp_space hopen (Φ.isOpen_flat r) Φ.contDiff_invFun.contDiffOn
    (J := J) fun z hz ↦ ⟨hz.1, hmaps hz.2⟩
  refine ⟨hw, fun z hz ↦ ?_⟩
  have hy' := Φ.right_inv z.2
  have hwy : ContDiffAt ℝ 2 (slice u z.1 ∘ Φ.invFun) (Φ.toFun (Φ.invFun z.2)) := by
    rw [hy']
    exact hw.contDiffAt_slice (hJ.prod (Φ.isOpen_flat r)) hz
  have h1 := operator_comp hwy Φ.contDiff_toFun.contDiffAt (slice A z.1) (slice b z.1)
  rw [Φ.comp_invFun_comp_toFun, hy'] at h1
  have h2 := h.equation (z.1, Φ.invFun z.2) ⟨hz.1, hmaps hz.2⟩
  exact h2.trans (congrArg (fun s ↦ s + c (z.1, Φ.invFun z.2) * u (z.1, Φ.invFun z.2) +
    f (z.1, Φ.invFun z.2)) h1)

/-- **The bounds of the coefficients on the flat side** depend only on the chart and on the bounds
of the coefficients. -/
theorem _root_.EllipticRegularity.BoundaryChart.exists_parabolic_coeff_bounds (hα : 0 < α)
    (hα1 : α ≤ 1) {lam : ℝ} (hlam : 0 < lam) (M : ℝ) :
    ∃ lam' M', 0 < lam' ∧ ∀ (J : Set ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (b : ℝ × (𝔼 d) → 𝔼 d) (c : ℝ × (𝔼 d) → ℝ),
      (∀ z ∈ J ×ˢ (Φ.nbhd Φ.radius ∩ Ω), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) →
      (∀ z ∈ J ×ˢ (Φ.nbhd Φ.radius ∩ Ω), ∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) →
      ParabolicHolderBound α M A (J ×ˢ (Φ.nbhd Φ.radius ∩ Ω)) →
      ParabolicHolderBound α M b (J ×ˢ (Φ.nbhd Φ.radius ∩ Ω)) →
      ParabolicHolderBound α M c (J ×ˢ (Φ.nbhd Φ.radius ∩ Ω)) →
      (∀ z ∈ J ×ˢ (Φ.flatBall Φ.radius ∩ Φ.halfSpace), ∀ ξ,
        lam' * ‖ξ‖ ^ 2 ≤ inner ℝ (Φ.matrix (slice A z.1) z.2 ξ) ξ) ∧
      (∀ z ∈ J ×ˢ (Φ.flatBall Φ.radius ∩ Φ.halfSpace), ∀ ξ η,
        inner ℝ (Φ.matrix (slice A z.1) z.2 ξ) η = inner ℝ ξ (Φ.matrix (slice A z.1) z.2 η)) ∧
      ParabolicHolderBound α M' (fun z ↦ Φ.matrix (slice A z.1) z.2)
        (J ×ˢ (Φ.flatBall Φ.radius ∩ Φ.halfSpace)) ∧
      ParabolicHolderBound α M' (fun z ↦ Φ.drift (slice A z.1) (slice b z.1) z.2)
        (J ×ˢ (Φ.flatBall Φ.radius ∩ Φ.halfSpace)) ∧
      ParabolicHolderBound α M' (fun z ↦ c (z.1, Φ.invFun z.2))
        (J ×ˢ (Φ.flatBall Φ.radius ∩ Φ.halfSpace)) := by
  obtain ⟨M₁, L, hM₁, hL, hΦ, -, hΨL⟩ := Φ.exists_bounds_inter hα hα1
  obtain ⟨lam', hlam', hlow'⟩ := Φ.exists_matrix_lower hα hα1 hlam
  obtain ⟨M', hM'⟩ := exists_holderBound_push (X := ParabolicSpace (𝔼 d)) (𝔼 d) α
    ((1 + L ^ α) * M₁) ((1 + (1 + L) ^ α) * M)
  have hmaps := Φ.mapsTo_invFun le_rfl
  exact ⟨lam', M', hlam', fun J A b c hlow hsym hA hb hc ↦
    ⟨fun z hz ↦ hlow' _ z.2 hz.2 (hlow (z.1, Φ.invFun z.2) ⟨hz.1, hmaps hz.2⟩),
      fun z hz ↦ Φ.inner_matrix_comm (hsym (z.1, Φ.invFun z.2) ⟨hz.1, hmaps hz.2⟩),
      hM' _ _ _ _ _ _ ((hΦ.one.comp_of_lipschitz hα.le hmaps hL hΨL).comp_snd hα.le J)
        ((hΦ.two.comp_of_lipschitz hα.le hmaps hL hΨL).comp_snd hα.le J)
        (ParabolicHolderBound.comp_space hA hα.le hmaps hL hΨL)
        (ParabolicHolderBound.comp_space hb hα.le hmaps hL hΨL)
        (ParabolicHolderBound.comp_space hc hα.le hmaps hL hΨL)⟩⟩

end EllipticRegularity.Parabolic
