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
  obtain ⟨lam', M'', hlam', hco⟩ := Φ.exists_coeff_bounds hα hα1 hlam M
  obtain ⟨M₁, L, hM₁, hL, hΦ, hΨ, -, hΨL⟩ := Φ.exists_bounds hα hα1 Φ.radius
  have hmaps := Φ.mapsTo_invFun le_rfl
  have hL' : ∀ x ∈ Φ.flatBall Φ.radius ∩ Φ.halfSpace, ∀ y ∈ Φ.flatBall Φ.radius ∩ Φ.halfSpace,
      dist (Φ.invFun x) (Φ.invFun y) ≤ L * dist x y := fun x hx y hy ↦ hΨL x hx.1 y hy.1
  set B := Φ.flatBall Φ.radius ∩ Φ.halfSpace with hB
  set K := 1 + L ^ α with hK
  have hK0 : 0 ≤ K := by positivity
  set K' := 1 + (1 + L) ^ α with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have e1 := (hΦ.one.mono (inter_subset_left (t := Ω)) le_rfl).comp_of_lipschitz hα.le hmaps hL hL'
  have e2 := (hΦ.two.mono (inter_subset_left (t := Ω)) le_rfl).comp_of_lipschitz hα.le hmaps hL hL'
  have e3 : HolderBound α (K * M₁) (fun y ↦ ContinuousLinearMap.adjoint
      (fderiv ℝ Φ.toFun (Φ.invFun y))) B := by
    refine ⟨e1.nonneg, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact e1.norm_le x hx
    · rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact e1.norm_sub_le x hx y hy
  set e := stdOrthonormalBasis ℝ (𝔼 d) with he
  set C₁ := 2 * (K * M₁ * (2 * (K' * M * (K * M₁)))) with hC₁
  set C₂ := 2 * (K * M₁ * (K' * M)) + ∑ i, 2 * (K * M₁ * ‖e i‖ * (K' * M * ‖e i‖)) with hC₂
  refine ⟨lam', |C₁| + |C₂| + |K' * M|, hlam', fun J A b c hlow hsym hA hb hc ↦ ?_⟩
  have a1 := ParabolicHolderBound.comp_space hA hα.le hmaps hL hL'
  have a2 := ParabolicHolderBound.comp_space hb hα.le hmaps hL hL'
  have a3 := ParabolicHolderBound.comp_space hc hα.le hmaps hL hL'
  have hsl : ∀ t ∈ J, _ := fun t ht ↦ hco (slice A t) (slice b t) (slice c t)
    (fun x hx ↦ hlow (t, x) ⟨ht, hx⟩) (fun x hx ↦ hsym (t, x) ⟨ht, hx⟩)
    ((ParabolicHolderBound.slice hA t).mono (fun x hx ↦ ⟨ht, hx⟩) le_rfl)
    ((ParabolicHolderBound.slice hb t).mono (fun x hx ↦ ⟨ht, hx⟩) le_rfl)
    ((ParabolicHolderBound.slice hc t).mono (fun x hx ↦ ⟨ht, hx⟩) le_rfl)
  have p1 := e1.comp_snd hα.le J
  refine ⟨fun z hz ↦ (hsl z.1 hz.1).1 z.2 hz.2, fun z hz ↦ (hsl z.1 hz.1).2.1 z.2 hz.2, ?_, ?_, ?_⟩
  · refine HolderBound.mono (X := ParabolicSpace (𝔼 d)) (HolderBound.comp_clm
      (X := ParabolicSpace (𝔼 d)) p1 (HolderBound.comp_clm (X := ParabolicSpace (𝔼 d)) a1
        (e3.comp_snd hα.le J))) Subset.rfl ?_
    linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg (K' * M)]
  · refine HolderBound.mono (X := ParabolicSpace (𝔼 d)) (HolderBound.add
      (X := ParabolicSpace (𝔼 d)) (HolderBound.clm_apply (X := ParabolicSpace (𝔼 d)) p1 a2)
      (HolderBound.sum (X := ParabolicSpace (𝔼 d)) Finset.univ fun i _ ↦
        HolderBound.clm_apply (X := ParabolicSpace (𝔼 d))
          ((e2.clm_apply_const (e i)).comp_snd hα.le J)
          (HolderBound.clm_apply_const (X := ParabolicSpace (𝔼 d)) a1 (e i)))) Subset.rfl ?_
    linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg (K' * M)]
  · refine HolderBound.mono (X := ParabolicSpace (𝔼 d)) a3 Subset.rfl ?_
    linarith [le_abs_self (K' * M), abs_nonneg C₁, abs_nonneg C₂]

end EllipticRegularity.Parabolic
