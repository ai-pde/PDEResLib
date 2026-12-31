import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.Existence

/-!
# Lipschitz bounds for the Dirichlet problem with bounded data

Let `A₀` be a constant elliptic matrix. The gradient at the center of a ball `B_R` of a function `w`
of class `C²` is bounded by the maximum of `|w|/R` and of `R |tr(A₀ D²w)|`. In a bounded open set
`Ω` with a boundary of class `C^{2,α}`, solutions of `tr(A₀ D²w) + c₀ w = f`, `c₀ ≤ 0`, with zero
boundary values are bounded by a multiple of the distance to the boundary, by comparison with the
solution for `f = −1`. Hence they are Lipschitz continuous with a constant which depends only on the
maximum of `|f|`.

## Main results

* `exists_gradient_bound`: the interior bound of the gradient.
* `exists_abs_le_mul_infDist`: the bound by the distance to the boundary.
* `exists_lipschitz_bound`: the global Lipschitz bound.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Sections 3.4 and 14.1.
-/

open Metric Set Filter Bornology TopologicalSpace MeasureTheory
open scoped Topology NNReal ENNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+} {α lam : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The size of bounded data in the `C^{1,α}` estimate. -/
private theorem holderDataNorm_le_of_bound (q : ℝ≥0) (hq : 1 < q) :
    ∃ C, 0 ≤ C ∧ ∀ (x₀ : 𝔼 d) (R G : ℝ) (f : (𝔼 d) → ℝ), 0 < R → 0 ≤ G →
      AEStronglyMeasurable f (volume.restrict (ball x₀ R)) → (∀ x ∈ ball x₀ R, |f x| ≤ G) →
        holderDataNorm α 0 f q x₀ R ≤ C * (R ^ 2 * G) := by
  set v := volume.real (ball (0 : 𝔼 d) 1) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq
  refine ⟨v ^ (q : ℝ)⁻¹, by positivity, fun x₀ R G f hR hG hfm hf ↦ ?_⟩
  have h1 : eLpNorm f q (volume.restrict (ball x₀ R)) ≤
      volume (ball x₀ R) ^ (q : ℝ)⁻¹ * ENNReal.ofReal G := by
    have h2 := eLpNorm_le_of_ae_bound (p := (q : ℝ≥0∞)) (μ := volume.restrict (ball x₀ R)) (f := f)
      (C := G) hfm ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hf))
    simpa using h2
  have h2 : volume (ball x₀ R) = ENNReal.ofReal (R ^ (d : ℕ) * v) := by
    rw [Measure.addHaar_ball volume x₀ hR.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (by positivity), hv, Measure.real,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have h3 : (eLpNorm f q (volume.restrict (ball x₀ R))).toReal ≤
      (R ^ (d : ℕ) * v) ^ (q : ℝ)⁻¹ * G := by
    rw [h2, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have h4 : R ^ (2 - (d : ℝ) / q) * (R ^ (d : ℕ)) ^ (q : ℝ)⁻¹ = R ^ 2 := by
    rw [← Real.rpow_natCast R d, ← Real.rpow_mul hR.le, ← Real.rpow_add hR, ← div_eq_mul_inv,
      sub_add_cancel, Real.rpow_two]
  rw [holderDataNorm, zero_mul, zero_add]
  calc _ ≤ R ^ (2 - (d : ℝ) / q) * ((R ^ (d : ℕ) * v) ^ (q : ℝ)⁻¹ * G) := by gcongr
    _ = R ^ (2 - (d : ℝ) / q) * (R ^ (d : ℕ)) ^ (q : ℝ)⁻¹ * (v ^ (q : ℝ)⁻¹ * G) := by
        rw [Real.mul_rpow (by positivity) hv0]
        ring
    _ = _ := by rw [h4]; ring

/-- **The interior bound of the gradient** for a constant elliptic matrix `A₀`: if `|w| ≤ S` and
`|tr(A₀ D²w)| ≤ G` in `B_R(x₀)`, then `R |∇w(x₀)| ≤ C (S + R² G)`. -/
theorem exists_gradient_bound (d : ℕ+) (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C, 0 < C ∧ ∀ (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) (x₀ : 𝔼 d) (R S G : ℝ) (w : (𝔼 d) → ℝ),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) → ‖A₀‖ ≤ Lam → 0 < R →
      ContDiffOn ℝ 2 w (ball x₀ R) → (∀ x ∈ ball x₀ R, |w x| ≤ S) →
      (∀ x ∈ ball x₀ R, |hessianTrace A₀ (fderiv ℝ (fderiv ℝ w) x)| ≤ G) →
      R * ‖fderiv ℝ w x₀‖ ≤ C * (S + R ^ 2 * G) := by
  obtain ⟨q, hq, hαq⟩ := exists_exponent_le (α := ((1 / 2 : ℝ≥0) : ℝ)) d (by norm_num)
  obtain ⟨C₁, hC₁, h⟩ := exists_contDiffOn_of_isWeakSolution_of_holder d (α := 1 / 2)
    (by norm_num) (by norm_num) hq hαq hlam Lam 0
  obtain ⟨C₂, hC₂, h2⟩ := holderDataNorm_le_of_bound (d := d) (α := ((1 / 2 : ℝ≥0) : ℝ)) q hq
  refine ⟨2 * C₁ * (1 + C₂), by positivity, fun A₀ x₀ R S G w hlow hup hR hw hS hG ↦ ?_⟩
  have hx₀ : x₀ ∈ ball x₀ R := mem_ball_self hR
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS x₀ hx₀)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG x₀ hx₀)
  have hR2 : 0 < R / 2 := by positivity
  have hs : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hsc : closedBall x₀ (R / 2) ⊆ ball x₀ R := closedBall_subset_ball (by linarith)
  set f : (𝔼 d) → ℝ := fun x ↦ -hessianTrace A₀ (fderiv ℝ (fderiv ℝ w) x) with hf
  have hw1 : ContDiffOn ℝ 1 w (ball x₀ (R / 2)) := (hw.mono hs).of_le (by norm_num)
  have hfc : ContinuousOn f (ball x₀ (R / 2)) :=
    ((continuousOn_hessianTrace A₀ isOpen_ball hw).mono hs).neg
  obtain ⟨K, hK⟩ := (isCompact_closedBall x₀ (R / 2)).exists_bound_of_continuousOn
    ((hw.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hsc)
  -- the equation in divergence form
  have hcl : IsClassicalSolution (ball x₀ (R / 2)) (fun _ ↦ A₀) 0 0
      (fun x ↦ hessianTrace A₀ (fderiv ℝ (fderiv ℝ w) x)) w :=
    ⟨hw.mono hs, fun x _ ↦ by simp⟩
  have hdiv : ∀ x, matrixDiv (fun _ : 𝔼 d ↦ A₀) x = 0 := fun x ↦ by
    simp [matrixDiv]
  have hweak := hcl.isWeakNegDiv (Ω := ⟨ball x₀ (R / 2), isOpen_ball⟩) contDiffOn_const
  have hsol : IsWeakSolution ⟨ball x₀ (R / 2), isOpen_ball⟩ (fun _ ↦ A₀) 0 f 0 w := by
    refine isWeakSolution_of_isWeakNegDiv_drift hw1 (memWkp_ball_of_bound hw1
      (fun x hx ↦ hS x (hs hx)) fun x hx ↦ hK x (ball_subset_closedBall hx)) continuousOn_const
      continuousOn_const hfc continuousOn_const ?_
    have h3 := hweak.congr_right (k := fun x ↦ f x - fderiv ℝ w x ((0 : (𝔼 d) → 𝔼 d) x))
      fun x _ ↦ by simp [hdiv, hf]
    simpa using h3
  have hell : IsEllipticCoeff ⟨ball x₀ (R / 2), isOpen_ball⟩ lam Lam fun _ ↦ A₀ :=
    ⟨hlam, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ hlow, ae_of_all _ fun _ ↦ hup⟩
  have hfm : AEStronglyMeasurable f (volume.restrict (ball x₀ (R / 2))) :=
    hfc.aestronglyMeasurable measurableSet_ball
  have hfG : ∀ x ∈ ball x₀ (R / 2), |f x| ≤ G := fun x hx ↦ by
    rw [hf, abs_neg]
    exact hG x (hs hx)
  have : IsFiniteMeasure (volume.restrict (ball x₀ (R / 2))) := ⟨by simp [measure_ball_lt_top]⟩
  obtain ⟨v, hwv, hv, h1, -⟩ := h x₀ (R / 2) (fun _ ↦ A₀) 0 0 f w 0 0 0 hR2 hsol hell
    (fun _ _ _ _ ↦ by simp) (by simp) aestronglyMeasurable_zero
    (ae_of_all _ fun x ↦ by simp) le_rfl (by simp)
    (MemLp.of_bound hfm G ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hfG)))
    (fun _ _ _ _ ↦ by simp)
  have hs4 : ball x₀ (R / 2 / 2) ⊆ ball x₀ (R / 2) := ball_subset_ball (by linarith)
  have hx₄ : x₀ ∈ ball x₀ (R / 2 / 2) := mem_ball_self (by positivity)
  have heq : EqOn v w (ball x₀ (R / 2 / 2)) := Measure.eqOn_open_of_ae_eq (μ := volume) hwv.symm
    isOpen_ball hv.continuousOn (hw1.continuousOn.mono hs4)
  have h3 := h1 x₀ hx₄
  rw [(heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx₄)).fderiv_eq] at h3
  have h4 := h2 x₀ (R / 2) G f hR2 hG0 hfm hfG
  have h5 := sqrt_average_sq_le hS0 fun x hx ↦ hS x (hs hx)
  have h6 : C₂ * ((R / 2) ^ 2 * G) ≤ C₂ * (R ^ 2 * G) := by
    gcongr
    linarith
  have h7 : R / 2 * ‖fderiv ℝ w x₀‖ ≤ C₁ * ((1 + C₂) * (S + R ^ 2 * G)) := by
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
    have h8 : 0 ≤ C₂ * S := by positivity
    have h9 : 0 ≤ R ^ 2 * G := by positivity
    rw [NNReal.coe_zero]
    linarith
  linarith

/-- Bounded open sets in a space of positive dimension have a nonempty complement. -/
theorem compl_nonempty_of_isBounded {Ω : Set (𝔼 d)} (hb : IsBounded Ω) : Ωᶜ.Nonempty := by
  have : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
  exact nonempty_compl.2 fun h ↦ NormedSpace.unbounded_univ ℝ (𝔼 d) (h ▸ hb)

/-- Functions with a bounded differential and zero boundary values are bounded by a multiple of the
distance to the complement. -/
theorem abs_le_mul_infDist_of_norm_fderiv_le {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {ψ : (𝔼 d) → ℝ} {K : ℝ} (hd : ∀ x ∈ Ω, DifferentiableAt ℝ ψ x)
    (hK : ∀ x ∈ Ω, ‖fderiv ℝ ψ x‖ ≤ K) (h0 : ∀ x ∈ frontier Ω, Tendsto ψ (𝓝[Ω] x) (𝓝 0))
    {x : 𝔼 d} (hx : x ∈ Ω) : |ψ x| ≤ K * infDist x Ωᶜ := by
  obtain ⟨y, hy, hxy⟩ := hΩ.isClosed_compl.exists_infDist_eq_dist (compl_nonempty_of_isBounded hb) x
  set δ := infDist x Ωᶜ with hδ
  have hball : ball x δ ⊆ Ω := ball_infDist_compl_subset
  have hδ0 : 0 < δ := (hΩ.isClosed_compl.notMem_iff_infDist_pos
    (compl_nonempty_of_isBounded hb)).1 fun h ↦ h hx
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x hx)
  -- the segment to the nearest boundary point
  set p : ℝ → 𝔼 d := fun t ↦ x + t • (y - x) with hp
  have hpc : Continuous p := by fun_prop
  have hdist : ∀ t, 0 ≤ t → dist (p t) x = t * δ := fun t ht ↦ by
    rw [hxy, dist_comm x y, dist_eq_norm, dist_eq_norm, hp, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht]
  have hpt : ∀ t ∈ Ico (0 : ℝ) 1, p t ∈ ball x δ := fun t ht ↦ by
    rw [mem_ball, hdist t ht.1]
    nlinarith [ht.2]
  have hp1 : Tendsto p (𝓝[Ico 0 1] 1) (𝓝[Ω] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht ↦ hball (hpt t ht)⟩
    have h1 : p 1 = y := by simp [hp]
    exact h1 ▸ (hpc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hne : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  have hyf : y ∈ frontier Ω := by
    rw [hΩ.frontier_eq]
    refine ⟨mem_closure_iff_nhdsWithin_neBot.2 (hp1.neBot), hy⟩
  have h2 := ((tendsto_const_nhds (x := ψ x)).sub ((h0 y hyf).comp hp1)).abs
  rw [sub_zero] at h2
  refine le_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
  have h3 := (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz ↦ hd z (hball hz)) (fun z hz ↦ hK z (hball hz)) (hpt t ht) (mem_ball_self hδ0)
  refine h3.trans ?_
  rw [← dist_eq_norm, dist_comm, hdist t ht.1]
  gcongr
  exact mul_le_of_le_one_left hδ0.le ht.2.le

section Global

variable {Ω : Opens (𝔼 d)} {A₀ : (𝔼 d) →L[ℝ] 𝔼 d}

/-- **Comparison** with a solution `ψ` for the right side `−1`. -/
theorem IsClassicalSolution.le_mul_of_neg_le (hΩb : IsBounded (Ω : Set (𝔼 d))) (hlam : 0 < lam)
    (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ) {c₀ S : ℝ} (hc₀ : c₀ ≤ 0) {ψ f w : (𝔼 d) → ℝ}
    (hψ : IsClassicalSolution Ω (fun _ ↦ A₀) 0 (fun _ ↦ c₀) (fun _ ↦ -1) ψ)
    (hψ0 : ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto ψ (𝓝[Ω] x) (𝓝 0))
    (hw : IsClassicalSolution Ω (fun _ ↦ A₀) 0 (fun _ ↦ c₀) f w) (hf : ∀ x ∈ Ω, -S ≤ f x)
    (hw0 : ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto w (𝓝[Ω] x) (𝓝 0)) {x : 𝔼 d} (hx : x ∈ Ω) :
    w x ≤ S * ψ x := by
  have : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
  obtain ⟨C, -, hmax⟩ := exists_le_of_neg_le_operator Ω.isOpen hΩb hlam 0
  have e1 : ContDiffOn ℝ 2 (fun x ↦ (-S) • ψ x) (Ω : Set (𝔼 d)) := hψ.contDiffOn.const_smul (-S)
  have hop : ∀ y ∈ Ω, -(0 : ℝ) ≤ ellipticOperator (fun _ ↦ A₀) 0 (fun _ ↦ c₀)
      (fun x ↦ w x + (-S) • ψ x) y := fun y hy ↦ by
    have h3 : ellipticOperator (fun _ ↦ A₀) 0 (fun _ ↦ c₀) w y = f y := hw.equation y hy
    have h4 : ellipticOperator (fun _ ↦ A₀) 0 (fun _ ↦ c₀) ψ y = -1 := hψ.equation y hy
    rw [ellipticOperator_add Ω.isOpen hw.contDiffOn e1 hy, ellipticOperator_smul, h3, h4,
      smul_eq_mul]
    linarith [hf y hy]
  have hb0 : ∀ y ∈ frontier (Ω : Set (𝔼 d)), ∀ ε > 0,
      ∀ᶠ z in 𝓝[Ω] y, w z + (-S) • ψ z < ε := fun y hy ε hε ↦ by
    have h2 := (hw0 y hy).add ((hψ0 y hy).const_smul (-S))
    rw [smul_zero, add_zero] at h2
    exact h2.eventually_lt_const hε
  have h1 := hmax (fun _ ↦ A₀) 0 (fun _ ↦ c₀) _ 0 le_rfl (fun _ _ ↦ hlow) (fun _ _ ↦ by simp)
    (fun _ _ ↦ hc₀) (hw.contDiffOn.add e1) hop hb0 x hx
  rw [mul_zero, smul_eq_mul] at h1
  linarith

/-- Multiples of classical solutions. -/
theorem IsClassicalSolution.const_smul {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d}
    {c f w : (𝔼 d) → ℝ} {U : Set (𝔼 d)} (hw : IsClassicalSolution U A b c f w) (k : ℝ) :
    IsClassicalSolution U A b c (fun x ↦ k • f x) fun x ↦ k • w x :=
  ⟨hw.contDiffOn.const_smul k, fun y hy ↦
    (ellipticOperator_smul k w y).trans (congrArg (fun s ↦ k • s) (hw.equation y hy))⟩

/-- **The bound by the distance to the boundary.** Solutions of `tr(A₀ D²w) + c₀ w = f` with
`c₀ ≤ 0`, `|f| ≤ S` and zero boundary values satisfy `|w(x)| ≤ C S dist(x, Ωᶜ)`. -/
theorem exists_abs_le_mul_infDist (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α) (hα1 : α < 1)
    (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) (hlam : 0 < lam)
    (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ)
    (hsym : ∀ ξ η, inner ℝ (A₀ ξ) η = inner ℝ ξ (A₀ η)) {c₀ : ℝ} (hc₀ : c₀ ≤ 0) :
    ∃ C, 0 ≤ C ∧ ∀ (f w : (𝔼 d) → ℝ) (S : ℝ), 0 ≤ S →
      IsClassicalSolution Ω (fun _ ↦ A₀) 0 (fun _ ↦ c₀) f w → (∀ x ∈ Ω, |f x| ≤ S) →
      (∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto w (𝓝[Ω] x) (𝓝 0)) →
      ∀ x ∈ Ω, |w x| ≤ C * S * infDist x (Ω : Set (𝔼 d))ᶜ := by
  have : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
  have hM : ∀ r : ℝ, r ≤ ‖A₀‖ + |c₀| + 1 → ∀ {G : Type} [NormedAddCommGroup G] (v : G), ‖v‖ ≤ r →
      HolderBound α (‖A₀‖ + |c₀| + 1) (fun _ : 𝔼 d ↦ v) (Ω : Set (𝔼 d)) := fun r hr _ _ v hv ↦
    (holderBound_const v).mono Subset.rfl (hv.trans hr)
  obtain ⟨ψ, hψ, ⟨K, hK⟩, hψ0⟩ := exists_isClassicalSolution_of_zero_boundary hΩb hα hα1 hbd hlam
    (A := fun _ ↦ A₀) (b := 0) (c := fun _ ↦ c₀) (f := fun _ ↦ -1) (fun _ _ ↦ hlow)
    (fun _ _ ↦ hsym) (hM ‖A₀‖ (by linarith [abs_nonneg c₀]) A₀ le_rfl)
    (hM 0 (by positivity) (0 : 𝔼 d) norm_zero.le)
    (hM |c₀| (by linarith [norm_nonneg A₀]) c₀ le_rfl) (fun _ _ ↦ hc₀)
    (hM 1 (by linarith [norm_nonneg A₀, abs_nonneg c₀]) (-1 : ℝ) (by simp))
  refine ⟨K, hK.zero.nonneg, fun f w S hS hw hf hw0 x hx ↦ ?_⟩
  have h1 := IsClassicalSolution.le_mul_of_neg_le hΩb hlam hlow hc₀ hψ hψ0 hw
    (fun y hy ↦ (abs_le.1 (hf y hy)).1) hw0 hx
  have h2 := IsClassicalSolution.le_mul_of_neg_le (S := S) hΩb hlam hlow hc₀ hψ hψ0
    (hw.const_smul (-1)) (fun y hy ↦ by rw [smul_eq_mul]; linarith [(abs_le.1 (hf y hy)).2])
    (fun y hy ↦ by simpa using (hw0 y hy).const_smul (-1 : ℝ)) hx
  have h3 : |ψ x| ≤ K * infDist x (Ω : Set (𝔼 d))ᶜ :=
    abs_le_mul_infDist_of_norm_fderiv_le Ω.isOpen hΩb
      (fun y hy ↦ (hψ.contDiffOn.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt two_ne_zero)
      (fun y hy ↦ hK.one.norm_le y hy) hψ0 hx
  rw [smul_eq_mul] at h2
  calc |w x| ≤ S * ψ x := abs_le.2 ⟨by linarith, h1⟩
    _ ≤ S * (K * infDist x (Ω : Set (𝔼 d))ᶜ) := by
        gcongr
        exact (le_abs_self _).trans h3
    _ = _ := by ring

/-- **The global Lipschitz bound for bounded data.** Solutions of `tr(A₀ D²w) + c₀ w = f` in `Ω`
with `c₀ ≤ 0`, `|f| ≤ S` and zero boundary values are Lipschitz continuous with the constant `C S`.
-/
theorem exists_lipschitz_bound (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α) (hα1 : α < 1)
    (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) (hlam : 0 < lam)
    (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ)
    (hsym : ∀ ξ η, inner ℝ (A₀ ξ) η = inner ℝ ξ (A₀ η)) {c₀ : ℝ} (hc₀ : c₀ ≤ 0) :
    ∃ C, 0 ≤ C ∧ ∀ (f w : (𝔼 d) → ℝ) (S : ℝ), 0 ≤ S →
      IsClassicalSolution Ω (fun _ ↦ A₀) 0 (fun _ ↦ c₀) f w → (∀ x ∈ Ω, |f x| ≤ S) →
      (∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto w (𝓝[Ω] x) (𝓝 0)) →
      ∀ x ∈ Ω, ∀ y ∈ Ω, |w x - w y| ≤ C * S * dist x y := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_le_mul_infDist hΩb hα hα1 hbd hlam hlow hsym hc₀
  obtain ⟨C₂, hC₂, h2⟩ := exists_gradient_bound d hlam ‖A₀‖
  have hne := compl_nonempty_of_isBounded hΩb
  obtain ⟨D, hD⟩ := hΩb.exists_norm_le
  obtain ⟨p, hp⟩ := hne
  -- the distance to the complement is bounded
  set D' := |D| + ‖p‖ with hD'
  have hδD : ∀ x ∈ Ω, infDist x (Ω : Set (𝔼 d))ᶜ ≤ D' := fun x hx ↦ by
    refine (infDist_le_dist_of_mem hp).trans ?_
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add ((hD x hx).trans (le_abs_self D)) le_rfl)
  have hD'0 : 0 ≤ D' := by positivity
  set C₃ := C₂ * (2 * C₁ + D' * (1 + |c₀| * (2 * C₁ * D'))) with hC₃
  refine ⟨C₃ + 2 * C₁, by positivity, fun f w S hS hw hf hw0 ↦ ?_⟩
  have hw1 := h1 f w S hS hw hf hw0
  have hgrad : ∀ x ∈ Ω, ‖fderiv ℝ w x‖ ≤ C₃ * S := fun x hx ↦ by
    set δ := infDist x (Ω : Set (𝔼 d))ᶜ with hδ
    have hδ0 : 0 < δ := (Ω.isOpen.isClosed_compl.notMem_iff_infDist_pos ⟨p, hp⟩).1 fun h ↦ h hx
    have hball : ball x δ ⊆ Ω := ball_infDist_compl_subset
    have hw2 : ∀ y ∈ ball x δ, |w y| ≤ 2 * C₁ * S * δ := fun y hy ↦ by
      have h3 : infDist y (Ω : Set (𝔼 d))ᶜ ≤ δ + dist y x := infDist_le_infDist_add_dist
      calc |w y| ≤ C₁ * S * infDist y (Ω : Set (𝔼 d))ᶜ := hw1 y (hball hy)
        _ ≤ C₁ * S * (δ + δ) := by
            gcongr
            exact h3.trans (by gcongr; exact (mem_ball.1 hy).le)
        _ = _ := by ring
    have h3 := h2 A₀ x δ (2 * C₁ * S * δ) (S + |c₀| * (2 * C₁ * S * δ)) w hlow le_rfl hδ0
      (hw.contDiffOn.mono hball) hw2 fun y hy ↦ by
        have h4 := hw.equation y (hball hy)
        simp only [Pi.zero_apply, map_zero, add_zero] at h4
        rw [eq_sub_of_add_eq h4]
        refine (abs_sub _ _).trans (add_le_add (hf y (hball hy)) ?_)
        rw [abs_mul]
        gcongr
        exact hw2 y hy
    have h5 : δ * ‖fderiv ℝ w x‖ ≤
        δ * (C₂ * (2 * C₁ + δ * (1 + |c₀| * (2 * C₁ * δ))) * S) := h3.trans_eq (by ring)
    refine (le_of_mul_le_mul_left h5 hδ0).trans ?_
    have h6 : δ ≤ D' := hδD x hx
    rw [hC₃]
    gcongr
  have key : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < infDist x (Ω : Set (𝔼 d))ᶜ →
      |w x - w y| ≤ (C₃ + 2 * C₁) * S * dist x y := fun x hx y hy hxy ↦ by
    have hball : ball x (infDist x (Ω : Set (𝔼 d))ᶜ) ⊆ Ω := ball_infDist_compl_subset
    have h3 := (convex_ball x _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := w)
      (fun z hz ↦ (hw.contDiffOn.contDiffAt (Ω.isOpen.mem_nhds (hball hz))).differentiableAt
        two_ne_zero) (fun z hz ↦ hgrad z (hball hz)) (mem_ball.2 (by rwa [dist_comm]))
      (mem_ball_self (dist_nonneg.trans_lt hxy))
    refine h3.trans ?_
    rw [← dist_eq_norm]
    gcongr
    linarith
  intro x hx y hy
  rcases lt_or_ge (dist x y) (infDist x (Ω : Set (𝔼 d))ᶜ) with h3 | h3
  · exact key x hx y hy h3
  rcases lt_or_ge (dist y x) (infDist y (Ω : Set (𝔼 d))ᶜ) with h4 | h4
  · rw [abs_sub_comm, dist_comm]
    exact key y hy x hx h4
  · rw [dist_comm] at h4
    calc |w x - w y| ≤ |w x| + |w y| := abs_sub _ _
      _ ≤ C₁ * S * infDist x (Ω : Set (𝔼 d))ᶜ + C₁ * S * infDist y (Ω : Set (𝔼 d))ᶜ :=
          add_le_add (hw1 x hx) (hw1 y hy)
      _ ≤ C₁ * S * dist x y + C₁ * S * dist x y := by gcongr
      _ = 2 * C₁ * S * dist x y := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

end Global

end EllipticRegularity
