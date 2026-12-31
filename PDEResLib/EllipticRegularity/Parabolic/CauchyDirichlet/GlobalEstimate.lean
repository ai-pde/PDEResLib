import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.GlobalEstimate
import PDEResLib.EllipticRegularity.Parabolic.Boundary.FlatHessianEstimate
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.ChangeOfVariables

/-!
# The Schauder estimate up to the lateral boundary

Let `Ω` be a bounded open set with a boundary of class `C^{2,α}`, and let `J` be an open set of
times which contains with `t` all earlier times. A classical solution of
`∂ₜu = tr(A D²u) + b·∇u + c u + f` in `J × Ω` with zero boundary values at `J × ∂Ω` is bounded in
`C^{2+α,1+α/2}(J × Ω)` by the maximum of `|u|` and the `C^α` norm of `f`. There is no initial time
in this formulation. Solutions of the Cauchy problem with the initial values zero are extended by
zero to negative times.

## Main results

* `exists_parabolicHolderTwoBound_halfSpace`: the estimate at a flat lateral boundary.
* `BoundaryChart.exists_parabolicHolderTwoBound`: the estimate near a boundary point.
* `exists_parabolicHolderTwoBound_of_isClassicalSolution`: the **global estimate**.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter IV.
-/

open TopologicalSpace Set Metric Filter Bornology
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+} {α lam : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- Small powers of the parabolic distance. -/
private theorem dist_le_rpow {q : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    q ≤ q ^ α := by
  conv_lhs => rw [← Real.rpow_one q]
  exact Real.rpow_le_rpow_of_exponent_ge' h0 h1 hα hα1

/-- **From bounds of the derivatives to Hölder bounds of `u` and `Du`** in `Q_{R/8}(z₀) ∩ H`. -/
theorem holderBound_zero_one_of_bounds {U : Set (ℝ × 𝔼 d)} {z₀ : ℝ × 𝔼 d} {R Q N a : ℝ}
    {ℓ : (𝔼 d) →L[ℝ] ℝ} {u : ℝ × (𝔼 d) → ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 < R) (hR1 : R ≤ 1)
    (hU : IsOpen U) (hℓ : ℓ ≠ 0) (hu : IsC21On u U) (hN : 0 ≤ N) (hQ : 0 ≤ Q)
    (hsub : cylinder z₀ (R / 2) ∩ halfSpace (spaceForm ℓ) a ⊆ U)
    (h0 : ∀ y ∈ cylinder z₀ (R / 2) ∩ halfSpace (spaceForm ℓ) a, |u y| ≤ N)
    (h1 : ∀ y ∈ cylinder z₀ (R / 2) ∩ halfSpace (spaceForm ℓ) a, ‖spaceFDeriv u y‖ ≤ Q)
    (h2 : ∀ y ∈ cylinder z₀ (R / 2) ∩ halfSpace (spaceForm ℓ) a,
      ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ Q)
    (h3 : ∀ y ∈ cylinder z₀ (R / 2) ∩ halfSpace (spaceForm ℓ) a, |timeDeriv u y| ≤ Q) :
    ParabolicHolderBound α (N + 13 * Q) u (cylinder z₀ (R / 8) ∩ halfSpace (spaceForm ℓ) a) ∧
      ParabolicHolderBound α (N + 13 * Q) (spaceFDeriv u)
        (cylinder z₀ (R / 8) ∩ halfSpace (spaceForm ℓ) a) := by
  set H : Set (ℝ × 𝔼 d) := ((halfSpace (spaceForm ℓ) a : Opens (ℝ × 𝔼 d)) :
    Set (ℝ × 𝔼 d)) with hH
  have hs : cylinder z₀ (R / 8) ∩ H ⊆ cylinder z₀ (R / 2) ∩ H :=
    inter_subset_inter_left _ (cylinder_subset_cylinder z₀ (by positivity) (by linarith))
  have hd : ∀ y ∈ cylinder z₀ (R / 8) ∩ H, ∀ z ∈ cylinder z₀ (R / 8) ∩ H,
      parabolicDist y z ≤ R / 4 := fun y hy z hz ↦ by
    have e1 := parabolicDist_le_of_mem_closedCylinder (by positivity)
      (cylinder_subset_closedCylinder z₀ (R / 8) hy.1)
    have e2 := parabolicDist_le_of_mem_closedCylinder (by positivity)
      (cylinder_subset_closedCylinder z₀ (R / 8) hz.1)
    have e3 := parabolicDist_triangle y z₀ z
    rw [parabolicDist_comm z₀ z] at e3
    linarith
  have hq : ∀ y ∈ cylinder z₀ (R / 8) ∩ H, ∀ z ∈ cylinder z₀ (R / 8) ∩ H,
      parabolicDist y z ≤ parabolicDist y z ^ α := fun y hy z hz ↦
    dist_le_rpow hα hα1 (parabolicDist_nonneg y z) (by linarith [hd y hy z hz])
  refine ⟨⟨by positivity, fun y hy ↦ (h0 y (hs hy)).trans (by linarith), fun y hy z hz ↦ ?_⟩,
    ⟨by positivity, fun y hy ↦ (h1 y (hs hy)).trans (by linarith), fun y hy z hz ↦ ?_⟩⟩
  · have e0 := parabolicDist_nonneg y z
    have e1 : |u y - u z| ≤ Q * |y.1 - z.1| + Q * dist y.2 z.2 := by
      have e := cylinder_inter_halfSpace z₀ (R / 2) ℓ a
      have hy' := hs hy
      have hz' := hs hz
      rw [e] at hsub h1 h3 hy' hz'
      exact hu.norm_sub_le (convex_Ioc _ _) ((convex_ball _ _).inter
        (convex_halfSpace_gt ℓ.toLinearMap.isLinear a)) hsub h1 h3 hy' hz'
    have e2 : |y.1 - z.1| ≤ parabolicDist y z := by
      refine (abs_sub_le_sq_parabolicDist y z).trans ?_
      nlinarith [hd y hy z hz]
    have e3 : dist y.2 z.2 ≤ parabolicDist y z := le_max_right _ _
    calc |u y - u z| ≤ Q * parabolicDist y z + Q * parabolicDist y z := e1.trans (by gcongr)
      _ = 2 * Q * parabolicDist y z := by ring
      _ ≤ (N + 13 * Q) * parabolicDist y z ^ α := by
          have := hq y hy z hz
          gcongr
          linarith
  · have key : ∀ y ∈ cylinder z₀ (R / 8) ∩ H, ∀ z ∈ cylinder z₀ (R / 8) ∩ H, y.1 ≤ z.1 →
        ‖spaceFDeriv u y - spaceFDeriv u z‖ ≤ (N + 13 * Q) * parabolicDist y z ^ α := by
      intro y hy z hz hyz
      have e0 := parabolicDist_nonneg y z
      have hr := hd y hy z hz
      have hV : closedCylinder z (parabolicDist y z) ∩ H ⊆ cylinder z₀ (R / 2) ∩ H :=
        fun w hw ↦ by
          refine ⟨⟨⟨?_, hw.1.1.2.trans hz.1.1.2⟩, mem_ball.2 ?_⟩, hw.2⟩
          · nlinarith [hw.1.1.1, hz.1.1.1]
          · linarith [dist_triangle w.2 z.2 z₀.2, mem_closedBall.1 hw.1.2, mem_ball.1 hz.1.2]
      have e1 := hu.norm_spaceFDeriv_sub_le_halfSpace hU hℓ e0 hz.2 (hV.trans hsub)
        (fun w hw ↦ h2 w (hV hw)) (fun w hw ↦ h3 w (hV hw))
        ⟨mem_closedCylinder_of_parabolicDist_le hyz le_rfl, hy.2⟩
      refine e1.trans (mul_le_mul (by linarith) (hq y hy z hz) e0 (by positivity))
    rcases le_total y.1 z.1 with h | h
    · exact key y hy z hz h
    · rw [norm_sub_rev, dist_comm]
      exact key z hz y hy h

/-- **The estimate in `C^{2+α,1+α/2}` at a flat lateral boundary** with constants which are uniform
in the coefficients. If the half-space contains `B_R(x₀)`, then this is the interior estimate. -/
theorem exists_parabolicHolderTwoBound_halfSpace (d : ℕ+) (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (M : ℝ) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (ℓ : (𝔼 d) →L[ℝ] ℝ) (a : ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ) (N K : ℝ),
      IsOpen U → cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a ⊆ U → ℓ ≠ 0 →
      (∀ z ∈ U, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) →
      (∀ z ∈ U, ∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) →
      ParabolicHolderBound α M A U → ParabolicHolderBound α M b U → ParabolicHolderBound α M c U →
      IsClassicalSolution U A b c f u → (∀ z ∈ U, ‖spaceFDeriv (spaceFDeriv u) z‖ ≤ K) →
      (∀ t ∈ Ioo (z₀.1 - R ^ 2) z₀.1, ∀ x ∈ ball z₀.2 R, ℓ x = a →
        Tendsto (fun x ↦ u (t, x)) (𝓝[halfSpace ℓ a] x) (𝓝 0)) →
      ParabolicHolderBound α N f U → (∀ z ∈ U, |u z| ≤ N) →
      ParabolicHolderTwoBound α (C * N) u (cylinder z₀ (R / 8) ∩ halfSpace (spaceForm ℓ) a) := by
  have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
  have hR21 : R ^ 2 ≤ R := by nlinarith
  obtain ⟨C, hC, h⟩ := exists_hessian_holder_estimate_halfSpace d hα hα1 hlam M (abs_nonneg M)
  set C₁ := 2 * C / R ^ 2 * (1 + (1 / R) ^ α) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨1 + 26 * C / R ^ 2 + C₁, by positivity,
    fun U z₀ ℓ a A b c f u N K hU hsub hℓ hlow hsym hA hb hc hu hK hu0 hf huN ↦ ?_⟩
  have hN := hf.nonneg
  have hM : |M| = M := abs_of_nonneg hA.nonneg
  obtain ⟨h1, h2⟩ := h U z₀ R N N K a ℓ A b c f u hU hsub hR hℓ hN hN
    (hM.symm ▸ isSchauderCoeff_of_holderBound hα.le hR hR1 (fun z hz ↦ hlow z (hsub hz))
      (HolderBound.mono (X := ParabolicSpace (𝔼 d)) hA hsub le_rfl)
      (HolderBound.mono (X := ParabolicSpace (𝔼 d)) hb hsub le_rfl)
      (HolderBound.mono (X := ParabolicSpace (𝔼 d)) hc hsub le_rfl))
    (fun z hz ↦ hsym z (hsub hz)) hu.isC21On (fun z hz ↦ hK z (hsub hz))
    (fun z hz ↦ hu.equation z (hsub hz))
    (fun y hy ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans (hf.norm_le y (hsub hy)))
    (fun y hy z hz ↦ (mul_le_of_le_one_left (abs_nonneg _) hR2).trans
      ((hf.norm_sub_le y (hsub hy) z (hsub hz)).trans
        (mul_parabolicDist_rpow_le hN hα.le hR hR1 y z)))
    (fun y hy ↦ huN y (hsub hy)) hu0
  set H : Set (ℝ × 𝔼 d) := ((halfSpace (spaceForm ℓ) a : Opens (ℝ × 𝔼 d)) :
    Set (ℝ × 𝔼 d)) with hH
  have hs2 : cylinder z₀ (R / 2) ∩ H ⊆ U := (inter_subset_inter_left _
    (cylinder_subset_cylinder z₀ (by positivity) (by linarith))).trans hsub
  have hs8 : cylinder z₀ (R / 8) ∩ H ⊆ cylinder z₀ (R / 2) ∩ H :=
    inter_subset_inter_left _ (cylinder_subset_cylinder z₀ (by positivity) (by linarith))
  set Q := 2 * C * N / R ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hR0 : 0 < R ^ 2 := by positivity
  have hP : C * (N + N) = 2 * C * N := by ring
  rw [hP] at h1
  obtain ⟨g0, g1⟩ := holderBound_zero_one_of_bounds hα.le hα1.le hR hR1 hU hℓ hu.isC21On hN hQ0 hs2
    (fun y hy ↦ huN y (hs2 hy))
    (fun y hy ↦ (le_div_iff₀' hR0).2 ((mul_le_mul_of_nonneg_right hR21 (norm_nonneg _)).trans
      (h1 y hy).1))
    (fun y hy ↦ (le_div_iff₀' hR0).2 (h1 y hy).2.1)
    fun y hy ↦ (le_div_iff₀' hR0).2 (h1 y hy).2.2
  have g2 := parabolicHolderBound_of_scaled (α := α) hC.le hN hR (fun y hy ↦ hP ▸ (h1 y hy).2.1)
    fun y hy z hz ↦ (h2 y hy z hz).1
  have g3 := parabolicHolderBound_of_scaled (α := α) (g := timeDeriv u) hC.le hN hR
    (fun y hy ↦ hP ▸ (h1 y hy).2.2)
    fun y hy z hz ↦ (h2 y hy z hz).2
  have e1 : N + 13 * Q ≤ (1 + 26 * C / R ^ 2 + C₁) * N := by
    have : 0 ≤ C₁ * N := by positivity
    have e : (1 + 26 * C / R ^ 2 + C₁) * N = N + 13 * Q + C₁ * N := by rw [hQ]; ring
    linarith
  have e2 : C₁ * N ≤ (1 + 26 * C / R ^ 2 + C₁) * N := by
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  exact ⟨HolderBound.mono (X := ParabolicSpace (𝔼 d)) g0 Subset.rfl e1,
    HolderBound.mono (X := ParabolicSpace (𝔼 d)) g1 Subset.rfl e1,
    HolderBound.mono (X := ParabolicSpace (𝔼 d)) g2 hs8 e2,
    HolderBound.mono (X := ParabolicSpace (𝔼 d)) g3 hs8 e2⟩

/-- The estimate near a point of the lateral boundary, on the flat side of a chart. -/
theorem _root_.EllipticRegularity.BoundaryChart.exists_parabolicHolderTwoBound_comp_invFun
    {Ω : Set (𝔼 d)} {x₀ : 𝔼 d} (Φ : BoundaryChart α Ω x₀) (hΩ : IsOpen Ω) (hα : 0 < α)
    (hα1 : α < 1) (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (J : Set ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d)
      (c f u : ℝ × (𝔼 d) → ℝ) (N K : ℝ), IsOpen J → IsLowerSet J →
      (∀ z ∈ J ×ˢ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) →
      (∀ z ∈ J ×ˢ Ω, ∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) →
      ParabolicHolderBound α M A (J ×ˢ Ω) → ParabolicHolderBound α M b (J ×ˢ Ω) →
      ParabolicHolderBound α M c (J ×ˢ Ω) → IsClassicalSolution (J ×ˢ Ω) A b c f u →
      ParabolicHolderTwoBound α K u (J ×ˢ Ω) →
      (∀ t ∈ J, ∀ x ∈ frontier Ω, Tendsto (fun x ↦ u (t, x)) (𝓝[Ω] x) (𝓝 0)) →
      ParabolicHolderBound α N f (J ×ˢ Ω) → (∀ z ∈ J ×ˢ Ω, |u z| ≤ N) →
      ∀ t ∈ J, ParabolicHolderTwoBound α (C * N) (fun z ↦ u (z.1, Φ.invFun z.2))
        (Ioc (t - (Φ.radius / 8) ^ 2) t ×ˢ (Φ.flatBall (Φ.radius / 8) ∩ Φ.halfSpace)) := by
  obtain ⟨lam', M', hlam', hco⟩ := Φ.exists_parabolic_coeff_bounds hα hα1.le hlam M
  obtain ⟨C₁, hC₁, h1⟩ :=
    exists_parabolicHolderTwoBound_halfSpace d hα hα1 hlam' M' Φ.radius_pos Φ.radius_le_one
  have hr := Φ.radius_pos
  obtain ⟨M₁, L, -, hL, -, hΨ, -, hΨL⟩ := Φ.exists_bounds hα hα1.le Φ.radius
  have hmaps := Φ.mapsTo_invFun le_rfl
  have hΨL' : ∀ x ∈ Φ.flatBall Φ.radius ∩ Φ.halfSpace, ∀ y ∈ Φ.flatBall Φ.radius ∩ Φ.halfSpace,
      dist (Φ.invFun x) (Φ.invFun y) ≤ L * dist x y := fun x hx y hy ↦ hΨL x hx.1 y hy.1
  obtain ⟨C₃, -, h3⟩ := exists_parabolicHolderTwoBound_comp (F := ℝ) hα.le
    (Φ.isOpen_flat Φ.radius) ((Φ.isOpen_nbhd Φ.radius).inter hΩ) hmaps Φ.contDiff_invFun.contDiffOn
    (hΨ.mono inter_subset_left le_rfl) hL hΨL'
  set K' := 1 + (1 + L) ^ α with hK'
  have hK'1 : 1 ≤ K' := le_add_of_nonneg_right (by positivity)
  refine ⟨C₁ * K', by positivity,
    fun J A b c f u N K hJ hJl hlow hsym hA hb hc hu hK hu0 hf huN t ht ↦ ?_⟩
  have hN := hf.nonneg
  have hs : J ×ˢ (Φ.nbhd Φ.radius ∩ Ω) ⊆ J ×ˢ Ω := prod_mono Subset.rfl inter_subset_right
  obtain ⟨g1, g2, g3, g4, g5⟩ := hco J A b c (fun z hz ↦ hlow z (hs hz))
    (fun z hz ↦ hsym z (hs hz)) (HolderBound.mono (X := ParabolicSpace (𝔼 d)) hA hs le_rfl)
    (HolderBound.mono (X := ParabolicSpace (𝔼 d)) hb hs le_rfl)
    (HolderBound.mono (X := ParabolicSpace (𝔼 d)) hc hs le_rfl)
  have hw := (hu.mono hs).comp_invFun Φ hΩ hJ le_rfl
  have h4 := h3 J J u K hJ Subset.rfl (hu.isC21On.mono hs) (hK.mono hs le_rfl)
  have h5 := ParabolicHolderBound.comp_space
    (HolderBound.mono (X := ParabolicSpace (𝔼 d)) hf hs le_rfl) hα.le hmaps hL hΨL'
  have hflat : ∀ s, cylinder (t, Φ.toFun x₀) s ∩ halfSpace (spaceForm Φ.form)
      (Φ.form (Φ.toFun x₀)) = Ioc (t - s ^ 2) t ×ˢ (Φ.flatBall s ∩ Φ.halfSpace) := fun _ ↦
    cylinder_inter_halfSpace (t, Φ.toFun x₀) _ Φ.form _
  have hJt : ∀ s : ℝ, Ioc (t - s ^ 2) t ⊆ J := fun s x hx ↦ hJl hx.2 ht
  have h6 := h1 (J ×ˢ (Φ.flatBall Φ.radius ∩ Φ.halfSpace)) (t, Φ.toFun x₀) Φ.form
    (Φ.form (Φ.toFun x₀)) _ _ _ _ _ (K' * N) (C₃ * K) (hJ.prod (Φ.isOpen_flat _))
    ((hflat _).subset.trans (prod_mono (hJt _) Subset.rfl)) Φ.form_ne_zero g1 g2 g3 g4 g5 hw
    (fun z hz ↦ h4.two.norm_le z hz)
    (fun s hs' y hy hyc ↦ Φ.tendsto_comp_invFun hΩ (hu0 s (hJt _ ⟨hs'.1, hs'.2.le⟩)) hy hyc) h5
    fun z hz ↦ (huN (z.1, Φ.invFun z.2) ⟨hz.1, (hmaps hz.2).2⟩).trans
      (le_mul_of_one_le_left hN hK'1)
  rw [hflat] at h6
  exact h6.mono Subset.rfl (mul_assoc _ _ _).ge

/-- **The estimate in `C^{2+α,1+α/2}` near a point of the lateral boundary.** -/
theorem _root_.EllipticRegularity.BoundaryChart.exists_parabolicHolderTwoBound {Ω : Set (𝔼 d)}
    {x₀ : 𝔼 d} (Φ : BoundaryChart α Ω x₀) (hΩ : IsOpen Ω) (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (J : Set ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d)
      (c f u : ℝ × (𝔼 d) → ℝ) (N K : ℝ), IsOpen J → IsLowerSet J →
      (∀ z ∈ J ×ˢ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) →
      (∀ z ∈ J ×ˢ Ω, ∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) →
      ParabolicHolderBound α M A (J ×ˢ Ω) → ParabolicHolderBound α M b (J ×ˢ Ω) →
      ParabolicHolderBound α M c (J ×ˢ Ω) → IsClassicalSolution (J ×ˢ Ω) A b c f u →
      ParabolicHolderTwoBound α K u (J ×ˢ Ω) →
      (∀ t ∈ J, ∀ x ∈ frontier Ω, Tendsto (fun x ↦ u (t, x)) (𝓝[Ω] x) (𝓝 0)) →
      ParabolicHolderBound α N f (J ×ˢ Ω) → (∀ z ∈ J ×ˢ Ω, |u z| ≤ N) →
      ∀ t ∈ J, ParabolicHolderTwoBound α (C * N) u
        (Ioc (t - (Φ.radius / 8) ^ 2) t ×ˢ (Φ.nbhd (Φ.radius / 8) ∩ Ω)) := by
  obtain ⟨C₁, hC₁, h1⟩ := Φ.exists_parabolicHolderTwoBound_comp_invFun hΩ hα hα1 hlam M
  have h8 : Φ.radius / 8 ≤ Φ.radius := by linarith [Φ.radius_pos]
  obtain ⟨M₁, L, -, hL, hΦ, -, hΦL, -⟩ := Φ.exists_bounds hα hα1.le (Φ.radius / 8)
  obtain ⟨C₂, hC₂, h2⟩ := exists_parabolicHolderTwoBound_comp (F := ℝ) hα.le
    ((Φ.isOpen_nbhd (Φ.radius / 8)).inter hΩ) (Φ.isOpen_flat _) (Φ.mapsTo_toFun h8)
    Φ.contDiff_toFun.contDiffOn (hΦ.mono inter_subset_left le_rfl) hL
    fun x hx y hy ↦ hΦL x hx.1 y hy.1
  refine ⟨C₂ * C₁, by positivity,
    fun J A b c f u N K hJ hJl hlow hsym hA hb hc hu hK hu0 hf huN t ht ↦ ?_⟩
  have h3 := h1 J A b c f u N K hJ hJl hlow hsym hA hb hc hu hK hu0 hf huN t ht
  have h4 : IsC21On (fun z ↦ u (z.1, Φ.invFun z.2))
      (J ×ˢ (Φ.flatBall (Φ.radius / 8) ∩ Φ.halfSpace)) :=
    hu.isC21On.comp_space (hJ.prod hΩ) (Φ.isOpen_flat _) Φ.contDiff_invFun.contDiffOn
      fun z hz ↦ ⟨hz.1, (Φ.mapsTo_invFun h8 hz.2).2⟩
  have hI : Ioc (t - (Φ.radius / 8) ^ 2) t ⊆ J := fun s hs ↦ hJl hs.2 ht
  have h5 := h2 _ J _ _ hJ hI h4 h3
  have h6 : (fun z : ℝ × 𝔼 d ↦ u (z.1, Φ.invFun (Φ.toFun z.2))) = u := funext fun z ↦ by
    rw [Φ.left_inv]
  rw [h6] at h5
  exact h5.mono Subset.rfl (mul_assoc _ _ _).ge

/-- There are linear forms which are not zero. -/
private theorem exists_form_ne_zero (d : ℕ+) : ∃ ℓ : (𝔼 d) →L[ℝ] ℝ, ℓ ≠ 0 := by
  refine ⟨EuclideanSpace.proj ⟨0, d.pos⟩, fun h ↦ ?_⟩
  have h1 := congrArg (fun L : (𝔼 d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single ⟨0, d.pos⟩ 1)) h
  simp at h1

/-- **The global Schauder estimate for parabolic equations.** Let `Ω` be a bounded open set with a
boundary of class `C^{2,α}`, `α ∈ (0, 1)`, and let `J` be an open set of times which contains with
`t` all earlier times. Let `u ∈ C^{2+α,1+α/2}(J × Ω)` solve `∂ₜu = tr(A D²u) + b·∇u + c u + f` with
zero boundary values. If `A` is symmetric and elliptic and the coefficients are bounded in `C^α` by
`M`, then the norm of `u` in `C^{2+α,1+α/2}` is bounded by the norm of `f` in `C^α` and the supremum
of `|u|`. The constant depends only on `Ω`, `α`, the ellipticity constant and `M`. -/
theorem exists_parabolicHolderTwoBound_of_isClassicalSolution {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω)
    (hΩb : IsBounded Ω) (hα : 0 < α) (hα1 : α < 1) (hbd : HasHolderBoundary 2 α Ω)
    (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (J : Set ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d)
      (c f u : ℝ × (𝔼 d) → ℝ) (N K : ℝ), IsOpen J → IsLowerSet J →
      (∀ z ∈ J ×ˢ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) →
      (∀ z ∈ J ×ˢ Ω, ∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) →
      ParabolicHolderBound α M A (J ×ˢ Ω) → ParabolicHolderBound α M b (J ×ˢ Ω) →
      ParabolicHolderBound α M c (J ×ˢ Ω) → IsClassicalSolution (J ×ˢ Ω) A b c f u →
      ParabolicHolderTwoBound α K u (J ×ˢ Ω) →
      (∀ t ∈ J, ∀ x ∈ frontier Ω, Tendsto (fun x ↦ u (t, x)) (𝓝[Ω] x) (𝓝 0)) →
      ParabolicHolderBound α N f (J ×ˢ Ω) → (∀ z ∈ J ×ˢ Ω, |u z| ≤ N) →
      ParabolicHolderTwoBound α (C * N) u (J ×ˢ Ω) := by
  have hloc : ∀ x ∈ closure Ω, ∃ V ∈ 𝓝 x, ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, ∀ (J : Set ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d)
      (c f u : ℝ × (𝔼 d) → ℝ) (N K : ℝ), IsOpen J → IsLowerSet J →
      (∀ z ∈ J ×ˢ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) →
      (∀ z ∈ J ×ˢ Ω, ∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) →
      ParabolicHolderBound α M A (J ×ˢ Ω) → ParabolicHolderBound α M b (J ×ˢ Ω) →
      ParabolicHolderBound α M c (J ×ˢ Ω) → IsClassicalSolution (J ×ˢ Ω) A b c f u →
      ParabolicHolderTwoBound α K u (J ×ˢ Ω) →
      (∀ t ∈ J, ∀ x ∈ frontier Ω, Tendsto (fun x ↦ u (t, x)) (𝓝[Ω] x) (𝓝 0)) →
      ParabolicHolderBound α N f (J ×ˢ Ω) → (∀ z ∈ J ×ˢ Ω, |u z| ≤ N) →
      ∀ t ∈ J, ParabolicHolderTwoBound α (C * N) u (Ioc (t - ρ) t ×ˢ (V ∩ Ω)) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
      set R := min r 1 with hRdef
      have hR : 0 < R := lt_min hr one_pos
      have hs : ball x R ⊆ Ω := (ball_subset_ball (min_le_left _ _)).trans hrΩ
      obtain ⟨ℓ, hℓ⟩ := exists_form_ne_zero d
      obtain ⟨C, -, hC⟩ :=
        exists_parabolicHolderTwoBound_halfSpace d hα hα1 hlam M hR (min_le_right r 1)
      have hhalf : ∀ y ∈ ball x R, ℓ x - (‖ℓ‖ * R + 1) < ℓ y := fun y hy ↦ by
        have h1 : ℓ x - ℓ y ≤ ‖ℓ‖ * R := by
          rw [← map_sub]
          refine (le_abs_self _).trans ((ℓ.le_opNorm _).trans ?_)
          gcongr
          rw [← dist_eq_norm, dist_comm]
          exact (mem_ball.1 hy).le
        linarith
      refine ⟨ball x (R / 8), ball_mem_nhds _ (by positivity), (R / 8) ^ 2, by positivity, C,
        fun J A b c f u N K hJ hJl hlow hsym hA hb hc hu hK _ hf huN t ht ↦ ?_⟩
      have h2 := hC (J ×ˢ Ω) (t, x) ℓ (ℓ x - (‖ℓ‖ * R + 1)) A b c f u N K (hJ.prod hΩ)
        (fun z hz ↦ ⟨hJl hz.1.1.2 ht, hs hz.1.2⟩) hℓ hlow hsym hA hb hc hu
        (fun z hz ↦ hK.two.norm_le z hz) (fun s _ y hy hyc ↦ absurd hyc (hhalf y hy).ne') hf huN
      exact h2.mono (fun z hz ↦ ⟨⟨hz.1, hz.2.1⟩, hhalf _ (ball_subset_ball (by linarith) hz.2.1)⟩)
        le_rfl
    · have hxf : x ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨hx, hxΩ⟩
      obtain ⟨Φ⟩ := hbd.nonempty_boundaryChart hα hα1.le hΩ hxf
      obtain ⟨C, -, hC⟩ := Φ.exists_parabolicHolderTwoBound hΩ hα hα1 hlam M
      have hr := Φ.radius_pos
      exact ⟨_, Φ.nbhd_mem_nhds (by positivity), (Φ.radius / 8) ^ 2, by positivity, C, hC⟩
  choose! V hV ρ hρ C hC using hloc
  obtain ⟨C₀, hC₀, h⟩ := exists_parabolicHolderTwoBound_of_cover (E := 𝔼 d) (F := ℝ)
    hΩb.isCompact_closure subset_closure hα.le hV hρ C
  exact ⟨C₀, hC₀, fun J A b c f u N K hJ hJl hlow hsym hA hb hc hu hK hu0 hf huN ↦
    h J u N hf.nonneg fun x hx ↦
      hC x hx J A b c f u N K hJ hJl hlow hsym hA hb hc hu hK hu0 hf huN⟩

end EllipticRegularity.Parabolic
