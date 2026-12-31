import PDEResLib.EllipticRegularity.Elliptic.Boundary.BoundaryValues
import PDEResLib.EllipticRegularity.Elliptic.Boundary.FlatHessianEstimate
import PDEResLib.EllipticRegularity.Elliptic.Schauder.DivergenceFormRegularity

/-!
# `C^{2,α}` regularity up to a flat boundary in divergence form

Let `u ∈ C^{1,α}` solve `−∇·(A ∇u − F) = g` in `B_R(x₀) ∩ H`, where `H` is a half-space, with zero
boundary values on `B_R(x₀) ∩ ∂H`. If `A` is symmetric, `A` and `F` are in `C^{1,α}`, and `g` is in
`C^α`, up to the boundary, then `u` is in `C^{2,α}` up to the flat part of the boundary.

The difference quotients in the directions of the hyperplane have zero boundary values and solve
equations of the same type, so that their gradients are bounded in `C^α`. This gives all second
derivatives except the one in the normal direction, which is determined by the equation.

## Main results

* `exists_fderiv_holderBound_halfSpace`: the estimate for the gradient of solutions with fixed
  coefficients.
* `exists_tangential_holderBound`: the second derivatives with one direction in the hyperplane.
* `exists_holderBound_of_tangential`: the remaining second derivative, by the trace.
* `IsWeakNegDiv.exists_hessian_holderBound_halfSpace`: the **`C^{2,α}` regularity**.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {x₀ : 𝔼 d} {ℓ : (𝔼 d) →L[ℝ] ℝ} {c α lam M R : ℝ} {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d}
  {F : (𝔼 d) → 𝔼 d} {g u : (𝔼 d) → ℝ}

/-- **The estimate up to a flat boundary in the form used for difference quotients.** With fixed
coefficients on `B_R(x₀) ∩ H`, the `C^α` norm of the differential on `B_{R/2}(x₀) ∩ H` is bounded by
the maximum of the solution and the `C^α` norm of the field `P` on the right side, for solutions
with zero boundary values. -/
theorem exists_fderiv_holderBound_halfSpace (hℓ : ℓ ≠ 0) (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hR : 0 < R) (hR1 : R ≤ 1)
    (hlow : ∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hsym : ∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η))
    (hA : HolderBound α M A (ball x₀ R ∩ halfSpace ℓ c)) :
    ∃ C, 0 ≤ C ∧ ∀ (P : (𝔼 d) → 𝔼 d) (w : (𝔼 d) → ℝ) (N N' : ℝ),
      IsWeakNegDiv (⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c)
        (fun x ↦ A x (dualVector _ (fderiv ℝ w x)) - P x) 0 →
      ContDiffOn ℝ 1 w (ball x₀ R ∩ halfSpace ℓ c) →
      HolderBound α N P (ball x₀ R ∩ halfSpace ℓ c) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, |w x| ≤ N) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, ‖fderiv ℝ w x‖ ≤ N') →
      (∀ y ∈ ball x₀ R, ℓ y = c → Tendsto w (𝓝[halfSpace ℓ c] y) (𝓝 0)) →
      HolderBound α (C * N) (fderiv ℝ w) (ball x₀ (R / 2) ∩ halfSpace ℓ c) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact absurd (Subsingleton.elim ℓ 0) hℓ
    · exact hd
  obtain ⟨d, rfl⟩ : ∃ d' : ℕ+, (d' : ℕ) = d := ⟨⟨d, hd⟩, rfl⟩
  lift α to ℝ≥0 using hα.le
  obtain ⟨q, hq, hαq⟩ := exists_exponent_le d hα1
  obtain ⟨C, hC, h⟩ := exists_contDiffOn_halfSpace_of_isWeakSolution d
    (by exact_mod_cast hα) (by exact_mod_cast hα1) hq hαq hlam M (M * R ^ (α : ℝ))
  refine ⟨2 * C / R * (1 + (1 / R) ^ (α : ℝ)), by positivity,
    fun P w N N' hw hw1 hP hwN hwN' hw0 ↦ ?_⟩
  set H : Set (𝔼 d) := ((halfSpace ℓ c : Opens (𝔼 d)) : Set (𝔼 d)) with hH
  have hopen : IsOpen (ball x₀ R ∩ H) := isOpen_ball.inter (halfSpace ℓ c).isOpen
  have hM := hA.nonneg
  have hN := hP.nonneg
  have hAc : ContinuousOn A (ball x₀ R ∩ H) :=
    hA.holderOnWith.continuousOn (by exact_mod_cast hα)
  have hPc : ContinuousOn P (ball x₀ R ∩ H) :=
    hP.holderOnWith.continuousOn (by exact_mod_cast hα)
  have hw0' := memWkp_indicator_of_tendsto_zero (V := ⟨ball x₀ R, isOpen_ball⟩) (convex_ball x₀ R)
    measure_ball_lt_top.ne (fun x hx ↦ (hw1.contDiffAt (hopen.mem_nhds hx)).differentiableAt
      one_ne_zero) hwN hwN' hw0
  have hwm : MemWkp volume (⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c) 2 1 w := by
    refine (hw0'.mono_set (Ω' := ⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c)
      inter_subset_left).congr_ae ?_
    exact (ae_restrict_iff' hopen.measurableSet).2 (ae_of_all _ fun x hx ↦ indicator_of_mem hx.2 w)
  have hsol := isWeakSolution_of_isWeakNegDiv (Ω := ⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c)
    hw1 hwm hAc hPc hw
  have hell : IsEllipticCoeff (⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c) lam M A :=
    ⟨hlam, hAc.aestronglyMeasurable hopen.measurableSet,
      (ae_restrict_iff' hopen.measurableSet).2 (ae_of_all _ hlow),
      (ae_restrict_iff' hopen.measurableSet).2 (ae_of_all _ hA.norm_le)⟩
  obtain ⟨v, hwv, hv, h1, h2⟩ := h x₀ R ℓ c A 0 P 0 w M.toNNReal N.toNNReal 0 hR hℓ hsol hw0' hell
    hsym hA.holderOnWith (by rw [Real.coe_toNNReal _ hM]) aestronglyMeasurable_zero
    (ae_of_all _ fun x ↦ by simp) le_rfl
    (by simpa using mul_nonneg hM (by positivity)) MemLp.zero hP.holderOnWith _ rfl
  have hs : ball x₀ (R / 2) ∩ H ⊆ ball x₀ R ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball (half_le_self hR.le))
  have hopen' : IsOpen (ball x₀ (R / 2) ∩ H) := isOpen_ball.inter (halfSpace ℓ c).isOpen
  -- the representative is the function itself
  have heq : EqOn v w (ball x₀ (R / 2) ∩ H) := Measure.eqOn_open_of_ae_eq (μ := volume) hwv.symm
    hopen' hv.continuousOn (hw1.continuousOn.mono hs)
  have hD : ∀ x ∈ ball x₀ (R / 2) ∩ H, fderiv ℝ v x = fderiv ℝ w x := fun x hx ↦
    (heq.eventuallyEq_of_mem (hopen'.mem_nhds hx)).fderiv_eq
  have hdata : (eLpNorm w 2 (((euclidean d).avgMeasure x₀ R).restrict H)).toReal +
      ((N.toNNReal : ℝ) * R ^ (1 + (α : ℝ)) + R ^ (2 - (d : ℝ) / q) *
        (eLpNorm (0 : (𝔼 d) → ℝ) q (volume.restrict (ball x₀ R ∩ H))).toReal) ≤ 2 * N := by
    have h3 : R ^ (1 + (α : ℝ)) ≤ 1 := Real.rpow_le_one hR.le hR1 (by positivity)
    have h4 := ENNReal.toReal_le_of_le_ofReal hN
      (eLpNorm_avgMeasure_restrict_le (halfSpace ℓ c) hR hw1.continuousOn hwN)
    rw [Real.coe_toNNReal _ hN, eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero]
    linarith [mul_le_of_le_one_right hN h3]
  have hK : 2 * C / R * N ≤ 2 * C / R * (1 + (1 / R) ^ (α : ℝ)) * N := by
    gcongr
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  refine ⟨by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · refine le_trans ?_ hK
    have h3 := (h1 x hx).trans (mul_le_mul_of_nonneg_left hdata hC.le)
    rw [hD x hx] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    linarith
  · have h3 := (h2 x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdata hC.le) (by positivity))
    rw [hD x hx, hD y hy, div_eq_mul_one_div (dist x y),
      Real.mul_rpow dist_nonneg (by positivity)] at h3
    have h4 : ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤
        2 * C / R * (1 / R) ^ (α : ℝ) * N * dist x y ^ (α : ℝ) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hR]
      linarith
    refine h4.trans ?_
    gcongr
    linarith

/-- **The tangential second derivatives.** For a solution of class `C²` in the interior and in
`C^{1,α}` up to the boundary, with zero boundary values, the second derivatives `∂_v ∇u` with `v` in
the hyperplane are Hölder continuous up to the flat boundary. -/
theorem exists_tangential_holderBound (hℓ : ℓ ≠ 0) (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (hR : 0 < R) (hR1 : R ≤ 1)
    (h : IsWeakNegDiv (⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c)
      (fun x ↦ A x (dualVector _ (fderiv ℝ u x)) - F x) g)
    (hlow : ∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hsym : ∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η))
    (hA : HolderBound α M A (ball x₀ R ∩ halfSpace ℓ c))
    (hA1 : ContDiffOn ℝ 1 A (ball x₀ R ∩ halfSpace ℓ c)) {N₁ N₂ N₃ N₄ : ℝ}
    (hA2 : HolderBound α N₁ (fderiv ℝ A) (ball x₀ R ∩ halfSpace ℓ c))
    (hF1 : ContDiffOn ℝ 1 F (ball x₀ R ∩ halfSpace ℓ c))
    (hF2 : HolderBound α N₂ (fderiv ℝ F) (ball x₀ R ∩ halfSpace ℓ c))
    (hg : HolderBound α N₄ g (ball x₀ R ∩ halfSpace ℓ c))
    (hu : ContDiffOn ℝ 2 u (ball x₀ R ∩ halfSpace ℓ c))
    (hu1 : HolderBound α N₃ (fderiv ℝ u) (ball x₀ R ∩ halfSpace ℓ c))
    (hu0 : ∀ y ∈ ball x₀ R, ℓ y = c → Tendsto u (𝓝[halfSpace ℓ c] y) (𝓝 0))
    {v : 𝔼 d} (hv : ℓ v = 0) :
    ∃ N, HolderBound α N (fun x ↦ fderiv ℝ (fderiv ℝ u) x v)
      (ball x₀ (R / 4) ∩ halfSpace ℓ c) := by
  set H : Set (𝔼 d) := ((halfSpace ℓ c : Opens (𝔼 d)) : Set (𝔼 d)) with hH
  set Ω : Opens (𝔼 d) := ⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c with hΩ
  have hU : IsOpen (ball x₀ R ∩ H) := isOpen_ball.inter (halfSpace ℓ c).isOpen
  have hgc : ContinuousOn g (ball x₀ R ∩ H) := fun x hx ↦
    ((hg.locHolderOn hU).continuousAt hα hx).continuousWithinAt
  have hu' : ContDiffOn ℝ 1 u (ball x₀ R ∩ H) := hu.of_le one_le_two
  have hdiff : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : (𝔼 d) → G},
      ContDiffOn ℝ 1 k (ball x₀ R ∩ H) → ∀ x ∈ ball x₀ R ∩ H, DifferentiableAt ℝ k x :=
    fun hk x hx ↦ (hk.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hTR : ball x₀ (R / 2) ∩ H ⊆ ball x₀ R ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball (half_le_self hR.le))
  -- the steps of the difference quotients
  set δ := R / (2 * (‖v‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδv : δ * ‖v‖ ≤ R / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg v]
  set a : ℕ → ℝ := fun n ↦ δ * (1 / ((n : ℝ) + 1)) with ha
  have ha1 : ∀ n, a n ≠ 0 := fun n ↦ by positivity
  have haδ : ∀ n, |a n| ≤ δ := fun n ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hδ0.le (div_le_one_of_le₀ (by simp) (by positivity))
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have hball : ∀ n, ∀ x ∈ ball x₀ (R / 2), ∀ t ∈ Icc (0 : ℝ) 1, x + t • a n • v ∈ ball x₀ R := by
    intro n x hx t ht
    have h1 : ‖t • a n • v‖ ≤ δ * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * (|a n| * ‖v‖) ≤ 1 * (δ * ‖v‖) := by
            gcongr
            exacts [ht.2, haδ n]
        _ = _ := one_mul _
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x + t • a n • v - x₀‖ = ‖(x - x₀) + t • a n • v‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖t • a n • v‖ := norm_add_le _ _
      _ < R := by linarith
  have hℓv : ∀ (x : 𝔼 d) (s : ℝ), ℓ (x + s • v) = ℓ x := fun x s ↦ by simp [hv]
  have hseg : ∀ n, ∀ x ∈ ball x₀ (R / 2) ∩ H, ∀ t ∈ Icc (0 : ℝ) 1,
      x + t • a n • v ∈ ball x₀ R ∩ H := fun n x hx t ht ↦ ⟨hball n x hx.1 t ht, by
    change c < ℓ (x + t • a n • v)
    rw [smul_smul, hℓv]
    exact hx.2⟩
  have hend : ∀ n, ∀ x ∈ ball x₀ (R / 2) ∩ H, x + a n • v ∈ ball x₀ R ∩ H := fun n x hx ↦ by
    simpa using hseg n x hx 1 (by simp)
  -- the uniform estimate
  have hG := hu1.clm_comp (dualVector (𝔼 d) : ((𝔼 d) →L[ℝ] ℝ) →L[ℝ] 𝔼 d)
  set K : ℝ := N₂ * ‖v‖ + 2 * (‖ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] 𝔼 d)‖ * (N₁ * ‖v‖) *
    (‖(dualVector (𝔼 d) : ((𝔼 d) →L[ℝ] ℝ) →L[ℝ] 𝔼 d)‖ * N₃)) +
      ‖ContinuousLinearMap.toSpanSingleton ℝ v‖ * N₄
  have hP : ∀ n, HolderBound α K (fun x ↦ PDEResLib.diffQuot (a n) v F x -
      PDEResLib.diffQuot (a n) v A x (dualVector _ (fderiv ℝ u (x + a n • v))) -
        segmentAverage (a n • v) g x • v) (ball x₀ (R / 2) ∩ H) := fun n ↦
    ((hF2.diffQuot (ha1 n) (hdiff hF1) (hseg n)).sub
      (HolderBound.bilin (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] 𝔼 d))
        (hA2.diffQuot (ha1 n) (hdiff hA1) (hseg n)) (hG.comp_add _ (hend n)))).sub
      ((hg.segmentAverage hgc (hseg n)).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ v))
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_holderBound_halfSpace hℓ hα hα1 hlam (half_pos hR)
    ((half_le_self hR.le).trans hR1) (fun x hx ↦ hlow x (hTR hx)) (fun x hx ↦ hsym x (hTR hx))
    (hA.mono hTR le_rfl)
  have hw1 : ∀ n, ContDiffOn ℝ 1 (PDEResLib.diffQuot (a n) v u) (ball x₀ (R / 2) ∩ H) := fun n ↦
    contDiffOn_diffQuot hu' hTR (hend n)
  have hfd : ∀ n, ∀ x ∈ ball x₀ (R / 2) ∩ H, fderiv ℝ (PDEResLib.diffQuot (a n) v u) x =
      PDEResLib.diffQuot (a n) v (fderiv ℝ u) x := fun n x hx ↦
    fderiv_diffQuot (hdiff hu' _ (hend n x hx)) (hdiff hu' _ (hTR hx))
  have hest : ∀ n, HolderBound α (C * max K (N₃ * ‖v‖))
      (fderiv ℝ (PDEResLib.diffQuot (a n) v u)) (ball x₀ (R / 2 / 2) ∩ H) := fun n ↦
    hC _ _ _ (|a n|⁻¹ * (N₃ + N₃)) (h.diffQuot_flux
      (T := ⟨ball x₀ (R / 2), isOpen_ball⟩ ⊓ halfSpace ℓ c) hu'
      hA1.continuousOn hF1.continuousOn hgc (ha1 n) (hseg n))
      (hw1 n) ((hP n).mono subset_rfl (le_max_left _ _))
      (fun x hx ↦ ((hu1.diffQuot (ha1 n) (hdiff hu') (hseg n)).norm_le x hx).trans
        (le_max_right _ _)) (fun x hx ↦ by
        rw [hfd n x hx, PDEResLib.diffQuot, norm_smul, norm_inv, Real.norm_eq_abs]
        gcongr
        exact (norm_sub_le _ _).trans
          (add_le_add (hu1.norm_le _ (hend n x hx)) (hu1.norm_le _ (hTR hx)))) fun y hy hyc ↦ by
        have h1 : Tendsto (fun x ↦ x + a n • v) (𝓝[H] y) (𝓝[H] (y + a n • v)) :=
          tendsto_nhdsWithin_iff.2 ⟨((continuous_add_const _).tendsto y).mono_left
            nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun x hx ↦ by
              change c < ℓ (x + a n • v)
              rw [hℓv]
              exact hx⟩
        have h2 := (hu0 (y + a n • v) (by simpa using hball n y hy 1 (by simp))
          ((hℓv _ _).trans hyc)).comp h1
        have h3 := (h2.sub (hu0 y (ball_subset_ball (half_le_self hR.le) hy) hyc)).const_smul
          (a n)⁻¹
        rwa [sub_zero, smul_zero] at h3
  have hRR : ball x₀ (R / 4) ∩ H ⊆ ball x₀ (R / 2 / 2) ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  refine ⟨_, HolderBound.of_tendsto (l := atTop)
    (fun n ↦ (hest n).mono hRR le_rfl) fun x hx ↦ ?_⟩
  -- the limit
  have hx2 : x ∈ ball x₀ (R / 2) ∩ H := ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩
  have h2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.contDiffAt (hU.mem_nhds (hTR hx2))).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  simp only [hfd _ x hx2]
  have h3 := (h2.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨ha0, .of_forall ha1⟩)
  exact h3

/-! ### The normal second derivative -/

/-- **Recovering a bilinear form from its trace.** Let `B(x)` be symmetric bilinear forms such that
`B(x) v` has a Hölder bound for all `v` with `ℓ v = 0`. If the elliptic matrix `A` and the trace
`tr(A B)` have Hölder bounds, then `B` has a Hölder bound. -/
theorem exists_holderBound_of_tangential {S : Set (𝔼 d)} (hℓ : ℓ ≠ 0) (hlam : 0 < lam)
    {B : (𝔼 d) → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} (hB : ∀ x ∈ S, ∀ v w, B x v w = B x w v)
    (hlow : ∀ x ∈ S, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) (hA : HolderBound α M A S) {N : ℝ}
    (htr : HolderBound α N (fun x ↦ hessianTrace (A x) (B x)) S)
    (htan : ∀ v, ℓ v = 0 → ∃ N, HolderBound α N (fun x ↦ B x v) S) :
    ∃ N, HolderBound α N B S := by
  set n := (InnerProductSpace.toDual ℝ (𝔼 d)).symm ℓ with hn
  have hℓn : ∀ x, ℓ x = inner ℝ n x := fun x ↦ (InnerProductSpace.toDual_symm_apply).symm
  have hn0 : n ≠ 0 := by simpa [hn] using hℓ
  set m := ‖n‖ ^ 2 with hm
  have hm0 : 0 < m := by positivity
  have hℓnn : ℓ n = m := by rw [hℓn, real_inner_self_eq_norm_sq]
  set e := stdOrthonormalBasis ℝ (𝔼 d) with he
  -- the projection to the hyperplane
  set P : (𝔼 d) → 𝔼 d := fun v ↦ v - (ℓ v / m) • n with hP
  have hPℓ : ∀ v, ℓ (P v) = 0 := fun v ↦ by
    simp only [hP, map_sub, map_smul, hℓnn, smul_eq_mul]
    field_simp
    ring
  have hPv : ∀ v, v = P v + (ℓ v / m) • n := fun v ↦ by simp [hP]
  choose NT hNT using fun v ↦ htan (P v) (hPℓ v)
  have hap : ∀ v w, HolderBound α _ (fun x ↦ B x (P v) w) S := fun v w ↦
    (hNT v).clm_comp (ContinuousLinearMap.apply ℝ ℝ w)
  have hAv : ∀ v, HolderBound α _ (fun x ↦ A x v) S := fun v ↦
    hA.clm_comp (ContinuousLinearMap.apply ℝ (𝔼 d) v)
  -- the value at the normal vector
  have hq := (hAv n).clm_comp ℓ
  have hqm : ∀ x ∈ S, lam * m ≤ ℓ (A x n) := fun x hx ↦ by
    rw [hℓn, real_inner_comm]
    exact hlow x hx n
  have key : ∀ x ∈ S, B x n n = (ℓ (A x n))⁻¹ * (m * (m * (hessianTrace (A x) (B x) -
      ∑ i, B x (P (e i)) (A x (e i))) - ∑ j, inner ℝ (e j) (A x n) * B x (P (e j)) n)) := by
    intro x hx
    have hq0 : ℓ (A x n) ≠ 0 := ((by positivity : 0 < lam * m).trans_le (hqm x hx)).ne'
    have h1 : ∑ i, ℓ (e i) • A x (e i) = A x n := by
      conv_rhs => rw [← e.sum_repr' n]
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hℓn, real_inner_comm]
    have h2 : hessianTrace (A x) (B x) = ∑ i, B x (P (e i)) (A x (e i)) +
        m⁻¹ * B x n (A x n) := by
      rw [hessianTrace, ← h1, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h6 := congrArg (fun z ↦ B x z (A x (e i))) (hPv (e i))
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h6
      rw [← he, h6, map_smul, smul_eq_mul]
      ring
    have h3 : B x n (A x n) = ∑ j, inner ℝ (e j) (A x n) * B x (P (e j)) n +
        ℓ (A x n) / m * B x n n := by
      have h4 : A x n = ∑ j, inner ℝ (e j) (A x n) • P (e j) + (ℓ (A x n) / m) • n := by
        have h5 : ∑ j, inner ℝ (e j) (A x n) • P (e j) = P (A x n) := by
          conv_rhs => rw [← e.sum_repr' (A x n)]
          simp only [hP, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_div,
            Finset.sum_smul, smul_smul, smul_eq_mul, mul_div_assoc]
        rw [h5]
        exact hPv _
      conv_lhs => rw [h4]
      simp only [hB x hx n, map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply,
        smul_eq_mul]
    rw [h2, h3]
    field_simp
    ring
  have hnn : ∃ N, HolderBound α N (fun x ↦ B x n n) S := by
    have h1 := HolderBound.sum Finset.univ fun i _ ↦ HolderBound.bilin
      (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] ℝ)) (hNT (e i)) (hAv (e i))
    have h2 := HolderBound.sum Finset.univ fun j _ ↦ HolderBound.bilin
      (ContinuousLinearMap.mul ℝ ℝ) ((hAv n).clm_comp (innerSL ℝ (e j))) (hap (e j) n)
    have h3 := (((htr.sub h1).clm_comp (ContinuousLinearMap.mul ℝ ℝ m)).sub h2).clm_comp
      (ContinuousLinearMap.mul ℝ ℝ m)
    exact ⟨_, (HolderBound.bilin (ContinuousLinearMap.mul ℝ ℝ)
      (hq.inv (by positivity : 0 < lam * m) hqm) h3).congr fun x hx ↦ key x hx⟩
  obtain ⟨N₀, hnn⟩ := hnn
  refine exists_holderBound_of_clm_apply fun v ↦ exists_holderBound_of_clm_apply fun w ↦ ?_
  refine ⟨_, ((hap v w).add (((hap w n).add (hnn.clm_comp
    (ContinuousLinearMap.mul ℝ ℝ (ℓ w / m)))).clm_comp
      (ContinuousLinearMap.mul ℝ ℝ (ℓ v / m)))).congr fun x hx ↦ ?_⟩
  change B x v w = B x (P v) w + ℓ v / m * (B x (P w) n + ℓ w / m * B x n n)
  have h1 : B x n w = B x (P w) n + ℓ w / m * B x n n := by
    conv_lhs => rw [hPv w]
    rw [map_add, map_smul, smul_eq_mul, hB x hx n (P w)]
  conv_lhs => rw [hPv v]
  rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1]

/-- **`C^{2,α}` regularity up to a flat boundary.** Let `u ∈ C¹` solve `−∇·(A ∇u − F) = g` in
`B_R(x₀) ∩ H` and tend to zero at the points of `B_R(x₀) ∩ ∂H`. If `A` is elliptic and symmetric and
`∇u`, `A`, `∇A`, `∇F` and `g` have Hölder bounds in `B_R(x₀) ∩ H`, then `u` is of class `C²`, and
`D²u` has a Hölder bound in `B_{R/4}(x₀) ∩ H`. -/
theorem IsWeakNegDiv.exists_hessian_holderBound_halfSpace (hℓ : ℓ ≠ 0) (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hR : 0 < R) (hR1 : R ≤ 1)
    (h : IsWeakNegDiv (⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c)
      (fun x ↦ A x (dualVector _ (fderiv ℝ u x)) - F x) g)
    (hlow : ∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hsym : ∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η))
    (hA : HolderBound α M A (ball x₀ R ∩ halfSpace ℓ c))
    (hA1 : ContDiffOn ℝ 1 A (ball x₀ R ∩ halfSpace ℓ c)) {N₁ N₂ N₃ N₄ : ℝ}
    (hA2 : HolderBound α N₁ (fderiv ℝ A) (ball x₀ R ∩ halfSpace ℓ c))
    (hF1 : ContDiffOn ℝ 1 F (ball x₀ R ∩ halfSpace ℓ c))
    (hF2 : HolderBound α N₂ (fderiv ℝ F) (ball x₀ R ∩ halfSpace ℓ c))
    (hg : HolderBound α N₄ g (ball x₀ R ∩ halfSpace ℓ c))
    (hu : ContDiffOn ℝ 1 u (ball x₀ R ∩ halfSpace ℓ c))
    (hu1 : HolderBound α N₃ (fderiv ℝ u) (ball x₀ R ∩ halfSpace ℓ c))
    (hu0 : ∀ y ∈ ball x₀ R, ℓ y = c → Tendsto u (𝓝[halfSpace ℓ c] y) (𝓝 0)) :
    ContDiffOn ℝ 2 u (ball x₀ R ∩ halfSpace ℓ c) ∧
      ∃ N, HolderBound α N (fderiv ℝ (fderiv ℝ u)) (ball x₀ (R / 4) ∩ halfSpace ℓ c) := by
  set Ω : Opens (𝔼 d) := ⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c with hΩ
  have hU : IsOpen (ball x₀ R ∩ halfSpace ℓ c) := isOpen_ball.inter (halfSpace ℓ c).isOpen
  have hgc : ContinuousOn g (ball x₀ R ∩ halfSpace ℓ c) := fun x hx ↦
    ((hg.locHolderOn hU).continuousAt hα hx).continuousWithinAt
  have hu2 : ContDiffOn ℝ 2 u (ball x₀ R ∩ halfSpace ℓ c) :=
    (h.contDiffHolderOn_two hα hα1 (fun x hx ↦ ⟨lam, hlam, hlow x hx⟩)
      ((contDiffHolderOn_one_iff hU hα).2 ⟨hu, hu1.locHolderOn hU⟩)
      ((contDiffHolderOn_one_iff hU hα).2 ⟨hA1, hA2.locHolderOn hU⟩)
      ((contDiffHolderOn_one_iff hU hα).2 ⟨hF1, hF2.locHolderOn hU⟩) (hg.locHolderOn hU)).1
  refine ⟨hu2, ?_⟩
  have hS : ball x₀ (R / 4) ∩ (halfSpace ℓ c : Set (𝔼 d)) ⊆ ball x₀ R ∩ halfSpace ℓ c :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  -- the trace
  have hcl := IsWeakNegDiv.isClassicalSolution (b := 0) (f := g) (Ω := Ω)
    (by simpa using h) hu2 hA1 hF1 continuousOn_const hgc
  set e := stdOrthonormalBasis ℝ (𝔼 d) with he
  have h1 := HolderBound.sum Finset.univ fun i _ ↦
    (hF2.clm_comp (ContinuousLinearMap.apply ℝ (𝔼 d) (e i))).clm_comp (innerSL ℝ (e i))
  have h2 := (HolderBound.sum Finset.univ fun i _ ↦
    (hA2.clm_comp (ContinuousLinearMap.apply ℝ _ (e i))).clm_comp
      (ContinuousLinearMap.compL ℝ (𝔼 d) (𝔼 d) ℝ (innerSL ℝ (e i)))).clm_comp
        (dualVector (𝔼 d) : ((𝔼 d) →L[ℝ] ℝ) →L[ℝ] 𝔼 d)
  have h3 := (h1.sub hg).sub (HolderBound.bilin (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] ℝ)) hu1 h2)
  have htr := h3.congr (g := fun x ↦ hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x)) fun x hx ↦ by
    have h4 := hcl.equation x hx
    simp only [Pi.zero_apply, sub_zero, zero_mul, add_zero] at h4
    exact eq_sub_of_add_eq h4
  refine exists_holderBound_of_tangential hℓ hlam (fun x hx ↦
    (hu2.contDiffAt (hU.mem_nhds (hS hx))).isSymmSndFDerivAt (by simp)) (fun x hx ↦ hlow x (hS hx))
    (hA.mono hS le_rfl) (htr.mono hS le_rfl) fun v hv ↦ ?_
  exact exists_tangential_holderBound hℓ hα hα1 hlam hR hR1 h hlow hsym hA hA1 hA2 hF1 hF2 hg hu2
    hu1 hu0 hv

end EllipticRegularity
