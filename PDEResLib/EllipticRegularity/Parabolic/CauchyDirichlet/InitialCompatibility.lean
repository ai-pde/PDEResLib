import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.ExteriorCone
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.InitialVelocity

/-!
# Functions with zero parabolic boundary values and a given initial velocity

Let `Ω` be a bounded open set with a boundary of class `C^{2,α}`, and let `φ ∈ C^α(Ω)` vanish at the
boundary. There is a function in `C^{2+α,1+α/2}((0, ∞) × Ω)` with zero initial and lateral boundary
values such that `∂ₜw` tends to `φ` at the initial time. With a partition of unity, `w` is a sum of
averages whose kernels are supported in the directions of exterior cones, so that they vanish at the
lateral boundary. The function reduces data for the Cauchy–Dirichlet problem which are compatible at
`{0} × ∂Ω` to data which vanish at the initial time.

## Main definitions

* `HasInitialVelocity α Ω φ w`: the function `w` has these properties.

## Main results

* `exists_hasInitialVelocity`: existence.
-/

open Set Filter Metric MeasureTheory Bornology
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α N : ℝ} {Ω : Set E}
  {φ ψ : E → ℝ} {w v : ℝ × E → ℝ}

/-- The function `w` belongs to `C^{2+α,1+α/2}((0, ∞) × Ω)`, has zero initial and lateral boundary
values, and has the **initial velocity** `φ`. -/
structure HasInitialVelocity (α : ℝ) (Ω : Set E) (φ : E → ℝ) (w : ℝ × E → ℝ) : Prop where
  /-- The function is of class `C^{2,1}`. -/
  isC21On : IsC21On w (Ioi 0 ×ˢ Ω)
  /-- The derivatives are bounded and Hölder continuous. -/
  exists_bound : ∃ K, ParabolicHolderTwoBound α K w (Ioi 0 ×ˢ Ω)
  /-- The lateral boundary values. -/
  tendsto_lateral : ∀ t > 0, ∀ x ∈ frontier Ω, Tendsto (fun x ↦ w (t, x)) (𝓝[Ω] x) (𝓝 0)
  /-- The initial values. -/
  tendsto_zero : ∀ x ∈ Ω, Tendsto w (𝓝[Ioi 0 ×ˢ Ω] (0, x)) (𝓝 0)
  /-- The initial values of the spatial differential. -/
  tendsto_spaceFDeriv : ∀ x ∈ Ω, Tendsto (spaceFDeriv w) (𝓝[Ioi 0 ×ˢ Ω] (0, x)) (𝓝 0)
  /-- The initial values of the second spatial differential. -/
  tendsto_spaceFDeriv_two : ∀ x ∈ Ω,
    Tendsto (spaceFDeriv (spaceFDeriv w)) (𝓝[Ioi 0 ×ˢ Ω] (0, x)) (𝓝 0)
  /-- The initial values of the time derivative. -/
  tendsto_timeDeriv : ∀ x ∈ Ω, Tendsto (timeDeriv w) (𝓝[Ioi 0 ×ˢ Ω] (0, x)) (𝓝 (φ x))

/-- Sums. -/
theorem HasInitialVelocity.add (hw : HasInitialVelocity α Ω φ w)
    (hv : HasInitialVelocity α Ω ψ v) (hΩ : IsOpen Ω) :
    HasInitialVelocity α Ω (fun x ↦ φ x + ψ x) fun z ↦ w z + v z := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ω) := isOpen_Ioi.prod hΩ
  obtain ⟨K, hK⟩ := hw.exists_bound
  obtain ⟨L, hL⟩ := hv.exists_bound
  have h0 := hw.isC21On.add_smul hopen hv.isC21On 1
  have hB := hK.add_smul hopen hw.isC21On hv.isC21On hL 1
  simp only [one_smul] at h0 hB
  obtain ⟨h1, h2, h3, h4⟩ := h0
  have hmem : ∀ x, ∀ᶠ z in 𝓝[Ioi 0 ×ˢ Ω] ((0 : ℝ), x), z ∈ Ioi 0 ×ˢ Ω := fun x ↦
    eventually_mem_nhdsWithin
  refine ⟨h1, ⟨_, hB⟩, fun t ht x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · simpa using (hw.tendsto_lateral t ht x hx).add (hv.tendsto_lateral t ht x hx)
  · simpa using (hw.tendsto_zero x hx).add (hv.tendsto_zero x hx)
  · have h5 := (hw.tendsto_spaceFDeriv x hx).add (hv.tendsto_spaceFDeriv x hx)
    rw [add_zero] at h5
    exact h5.congr' ((hmem x).mono fun z hz ↦ (h3 hz).symm)
  · have h5 := (hw.tendsto_spaceFDeriv_two x hx).add (hv.tendsto_spaceFDeriv_two x hx)
    rw [add_zero] at h5
    exact h5.congr' ((hmem x).mono fun z hz ↦ (h4 hz).symm)
  · have h5 := (hw.tendsto_timeDeriv x hx).add (hv.tendsto_timeDeriv x hx)
    exact h5.congr' ((hmem x).mono fun z hz ↦ (h2 hz).symm)

/-- The zero function. -/
theorem hasInitialVelocity_zero (hΩ : IsOpen Ω) :
    HasInitialVelocity α Ω (fun _ ↦ 0) fun _ : ℝ × E ↦ (0 : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := derivatives_zero (E := E) (F := ℝ)
  refine ⟨contDiffOn_const.isC21On (isOpen_Ioi.prod hΩ), ⟨0, parabolicHolderTwoBound_zero _⟩,
    fun _ _ _ _ ↦ tendsto_const_nhds, fun _ _ ↦ tendsto_const_nhds, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
    fun _ _ ↦ ?_⟩
  · rw [h2]
    exact tendsto_const_nhds
  · rw [h3]
    exact tendsto_const_nhds
  · rw [h1]
    exact tendsto_const_nhds

/-- Only the values of the velocity in `Ω` are relevant. -/
theorem HasInitialVelocity.congr (hw : HasInitialVelocity α Ω φ w) (h : EqOn ψ φ Ω) :
    HasInitialVelocity α Ω ψ w :=
  { hw with tendsto_timeDeriv := fun x hx ↦ by rw [h hx]; exact hw.tendsto_timeDeriv x hx }

variable [FiniteDimensional ℝ E]

/-- **The local construction.** Let `Ω` have an exterior cone at the points near `x₀`. If `φ` is
Hölder continuous on the whole space and vanishes outside of `Ω` and of a small ball around `x₀`,
then there is a function with the initial velocity `φ`. -/
theorem exists_hasInitialVelocity_of_cone (hΩ : IsOpen Ω) (hα : 0 < α) (hα1 : α ≤ 1)
    (hφ : HolderBound α N φ univ) {x₀ e : E} {δ : ℝ} (hδ : 0 < δ)
    (hcone : ∀ x ∈ ball x₀ δ, x ∉ Ω → ∀ y ∈ ball e δ, ∀ s ∈ Ico 0 δ, x - s • y ∉ Ω)
    (h0 : ∀ x ∉ Ω, φ x = 0) (h1 : ∀ x ∉ ball x₀ (δ / 2), φ x = 0) :
    ∃ w, HasInitialVelocity α Ω φ w := by
  borelize E
  -- the kernel
  let β : ContDiffBump e := ⟨δ / 2, δ, by positivity, by linarith⟩
  set ρ : E → ℝ := β.normed volume with hρ
  have hρ2 : ContDiff ℝ 2 ρ := β.contDiff_normed
  have hρc : HasCompactSupport ρ := β.hasCompactSupport_normed
  have hρs : ∀ y, ρ y ≠ 0 → y ∈ ball e δ := fun y hy ↦ by
    have h2 : y ∈ Function.support ρ := hy
    rwa [hρ, β.support_normed_eq] at h2
  -- the scale
  set r := min δ (δ / (2 * (‖e‖ + δ))) with hr
  have hr0 : 0 < r := by positivity
  have hrδ : r * (‖e‖ + δ) ≤ δ / 2 := by
    calc r * (‖e‖ + δ) ≤ δ / (2 * (‖e‖ + δ)) * (‖e‖ + δ) := by
          gcongr
          exact min_le_right _ _
      _ = _ := by field_simp
  have ha : 0 < r ^ 2 := by positivity
  have hsub : ∀ x : E, 𝓝[Ioi 0 ×ˢ Ω] ((0 : ℝ), x) ≤ 𝓝[Ioi 0 ×ˢ univ] (0, x) := fun x ↦
    nhdsWithin_mono _ (prod_mono Subset.rfl (subset_univ _))
  have hsub' : Ioi (0 : ℝ) ×ˢ Ω ⊆ Ioi 0 ×ˢ univ := prod_mono Subset.rfl (subset_univ _)
  obtain ⟨hC, K, hK⟩ := exists_parabolicHolderTwoBound_velocityLift ha hρ2 hρc hφ hα hα1
  have hlim := tendsto_velocityLift ha hρ2 hρc β.integral_normed hφ hα hα1
  refine ⟨velocityLift (r ^ 2) ρ φ, hC.mono hsub', ⟨K, hK.mono hsub' le_rfl⟩, fun t ht x hx ↦ ?_,
    fun x _ ↦ (hlim x).1.mono_left (hsub x), fun x _ ↦ (hlim x).2.1.mono_left (hsub x),
    fun x _ ↦ (hlim x).2.2.1.mono_left (hsub x), fun x _ ↦ (hlim x).2.2.2.mono_left (hsub x)⟩
  -- the lateral boundary values
  have hxΩ : x ∉ Ω := by
    rw [hΩ.frontier_eq] at hx
    exact hx.2
  have hval : velocityLift (r ^ 2) ρ φ (t, x) = 0 := by
    set s := √(boundedClock (r ^ 2) t) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsr : s < r := (Real.sqrt_lt' hr0).2 (boundedClock_lt ha t)
    have h2 : scaledAverage ρ φ s x = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
      by_cases hy : ρ y = 0
      · simp [hy]
      have hyb := hρs y hy
      have h3 : φ (x - s • y) = 0 := by
        by_cases hxb : x ∈ ball x₀ δ
        · exact h0 _ (hcone x hxb hxΩ y hyb s ⟨hs0, hsr.trans_le (min_le_left _ _)⟩)
        · refine h1 _ fun hmem ↦ hxb ?_
          have h4 : ‖y‖ ≤ ‖e‖ + δ := by
            have h5 := norm_sub_norm_le y e
            rw [← dist_eq_norm] at h5
            linarith [mem_ball.1 hyb]
          have h5 : dist x (x - s • y) ≤ δ / 2 := by
            rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hs0]
            exact (mul_le_mul hsr.le h4 (norm_nonneg _) hr0.le).trans hrδ
          have h6 := dist_triangle x (x - s • y) x₀
          rw [mem_ball] at hmem ⊢
          linarith
      simp [h3]
    change boundedClock (r ^ 2) t • scaledAverage ρ φ s x = 0
    rw [h2, smul_zero]
  have h3 : ContinuousAt (fun x ↦ velocityLift (r ^ 2) ρ φ (t, x)) x :=
    (hC.differentiableAt_space (t, x) ⟨ht, mem_univ _⟩).continuousAt
  have h4 : Tendsto (fun x ↦ velocityLift (r ^ 2) ρ φ (t, x)) (𝓝 x) (𝓝 0) := by
    rw [← hval]
    exact h3
  exact h4.mono_left nhdsWithin_le_nhds

/-- **Existence of functions with a given initial velocity** which vanishes at the boundary. -/
theorem exists_hasInitialVelocity (hΩ : IsOpen Ω) (hΩb : IsBounded Ω) (hα : 0 < α) (hα1 : α ≤ 1)
    (hbd : HasHolderBoundary 2 α Ω) (hφ : HolderBound α N φ Ω)
    (h0 : ∀ x ∈ frontier Ω, Tendsto φ (𝓝[Ω] x) (𝓝 0)) : ∃ w, HasInitialVelocity α Ω φ w := by
  classical
  have hcone : ∀ x : closure Ω, _ := fun x ↦ hbd.exists_exterior_cone hα hα1 hΩ x.2
  choose e δ hδ hc using hcone
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  -- the partition of unity
  let β : ∀ x : closure Ω, ContDiffBump (x : E) := fun x ↦
    ⟨δ x / 4, δ x / 2, by have := hδ x; positivity, by have := hδ x; linarith⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x : closure Ω ↦ ball (x : E) (δ x / 4))
    (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.2
      ⟨⟨x, hx⟩, mem_ball_self (by have := hδ ⟨x, hx⟩; positivity)⟩
  have hβ : ∀ x, ∃ M, HolderBound α M (β x) Ω := fun x ↦ by
    have h1 : ContDiffHolderOn 2 α (β x) univ :=
      (β x).contDiff.contDiffOn.contDiffHolderOn isOpen_univ hα1
    obtain ⟨M, hM⟩ := h1.exists_holderTwoBound hα hα1 hΩb
    exact ⟨M, hM.zero⟩
  choose M hM using hβ
  set s : E → ℝ := fun y ↦ ∑ x ∈ T, β x y with hs
  have hs1 : ∀ y ∈ Ω, 1 ≤ s y := fun y hy ↦ by
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hT (subset_closure hy))
    rw [← (β x).one_of_mem_closedBall (ball_subset_closedBall hxy)]
    exact Finset.single_le_sum (fun i _ ↦ (β i).nonneg) hx
  have hsH := (HolderBound.sum T fun x _ ↦ hM x).inv one_pos hs1
  -- the parts of the velocity
  set ψ : closure Ω → E → ℝ := fun x ↦ Ω.indicator fun y ↦ φ y * (β x y * (s y)⁻¹) with hψ
  have hψH : ∀ x, ∃ L, HolderBound α L (ψ x) univ := fun x ↦ by
    obtain ⟨B, h1⟩ : ∃ B, HolderBound α B (fun y ↦ β x y * (s y)⁻¹) Ω :=
      ⟨_, (hM x).bilin (ContinuousLinearMap.mul ℝ ℝ) hsH⟩
    refine ⟨_, HolderBound.indicator_of_tendsto_zero
      (hφ.bilin (ContinuousLinearMap.mul ℝ ℝ) h1) hα fun y hy ↦ ?_⟩
    have h2 : Tendsto (fun z ↦ ‖φ z‖ * B) (𝓝[Ω] y) (𝓝 0) := by
      simpa using (h0 y hy).norm.mul_const B
    exact squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun z hz ↦
      (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h1.norm_le z hz) (norm_nonneg _))) h2
  choose L hL using hψH
  have hw : ∀ x, ∃ w, HasInitialVelocity α Ω (ψ x) w := fun x ↦
    exists_hasInitialVelocity_of_cone hΩ hα hα1 (hL x) (hδ x) (hc x)
      (fun y hy ↦ indicator_of_notMem hy _) fun y hy ↦ by
        have h1 : β x y = 0 := (β x).zero_of_le_dist (not_lt.1 hy)
        by_cases hyΩ : y ∈ Ω
        · simp [hψ, hyΩ, h1]
        · exact indicator_of_notMem hyΩ _
  choose w hw using hw
  have hsum : ∀ T' : Finset (closure Ω), HasInitialVelocity α Ω (fun y ↦ ∑ x ∈ T', ψ x y)
      fun z ↦ ∑ x ∈ T', w x z := fun T' ↦ by
    induction T' using Finset.induction_on with
    | empty => simpa using hasInitialVelocity_zero hΩ
    | insert x T' hx ih =>
      simp only [Finset.sum_insert hx]
      exact (hw x).add ih hΩ
  refine ⟨_, (hsum T).congr fun y hy ↦ ?_⟩
  have h1 : s y ≠ 0 := (one_pos.trans_le (hs1 y hy)).ne'
  simp only [hψ, indicator_of_mem hy]
  rw [← Finset.mul_sum, ← Finset.sum_mul, mul_inv_cancel₀ h1, mul_one]

end EllipticRegularity.Parabolic
