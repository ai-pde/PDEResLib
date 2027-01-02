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

/-- If there is a linear form `ℓ ≠ 0` on the space, then the dimension is positive. -/
theorem exists_pnat_eq_of_ne_zero (hℓ : ℓ ≠ 0) : ∃ d' : ℕ+, (d' : ℕ) = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd (Subsingleton.elim ℓ 0) hℓ
  · exact ⟨⟨d, hd⟩, rfl⟩

/-- **The gradient estimate up to a flat boundary for functions of class `C¹`.** Let
`−∇·(A ∇w − P) + b·∇w = f` in `B_R(x₀) ∩ H`, and let the extension of `w` by zero be in `H¹`. With
fixed `A` and a fixed bound of `b`, the `C^α` norm of `∇w` on `B_{R/2}(x₀) ∩ H` is bounded by the
`L²` average of `w`, the `C^α` norm of `P` and the maximum of `f`. -/
theorem exists_fderiv_holderBound_halfSpace_of_drift {d : ℕ+} {x₀ : 𝔼 d} {ℓ : (𝔼 d) →L[ℝ] ℝ}
    {c α lam M R B : ℝ} {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} (hℓ : ℓ ≠ 0) (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hR : 0 < R) (hB : 0 ≤ B)
    (hlow : ∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hsym : ∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η))
    (hA : HolderBound α M A (ball x₀ R ∩ halfSpace ℓ c)) :
    ∃ C, 0 ≤ C ∧ ∀ (b P : (𝔼 d) → 𝔼 d) (f w : (𝔼 d) → ℝ) (N : ℝ),
      IsWeakNegDiv (⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c)
        (fun x ↦ A x (dualVector _ (fderiv ℝ w x)) - P x) (fun x ↦ f x - fderiv ℝ w x (b x)) →
      ContDiffOn ℝ 1 w (ball x₀ R ∩ halfSpace ℓ c) →
      ContinuousOn b (ball x₀ R ∩ halfSpace ℓ c) → (∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, ‖b x‖ ≤ B) →
      ContinuousOn f (ball x₀ R ∩ halfSpace ℓ c) → (∀ x ∈ ball x₀ R ∩ halfSpace ℓ c, |f x| ≤ N) →
      HolderBound α N P (ball x₀ R ∩ halfSpace ℓ c) →
      MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 1 ((halfSpace ℓ c : Set (𝔼 d)).indicator w) →
      HolderBound α (C * ((eLpNorm w 2 (((euclidean d).avgMeasure x₀ R).restrict
        (halfSpace ℓ c))).toReal + N)) (fderiv ℝ w) (ball x₀ (R / 2) ∩ halfSpace ℓ c) := by
  have hAc := hA.continuousOn hα
  lift α to ℝ≥0 using hα.le
  obtain ⟨q, hq, hαq⟩ := exists_exponent_le d hα1
  obtain ⟨C, hC, h⟩ := exists_contDiffOn_halfSpace_of_isWeakSolution d (by exact_mod_cast hα)
    (by exact_mod_cast hα1) hq hαq hlam M (M * R ^ (α : ℝ) + B * R)
  set H : Set (𝔼 d) := ((halfSpace ℓ c : Opens (𝔼 d)) : Set (𝔼 d))
  have hopen : IsOpen (ball x₀ R ∩ H) := isOpen_ball.inter (halfSpace ℓ c).isOpen
  have hM := hA.nonneg
  have hfin : volume (ball x₀ R ∩ H) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball x₀ R ∩ H)) := isFiniteMeasure_restrict.2 hfin
  set V := (volume.restrict (ball x₀ R ∩ H) univ ^ (q : ℝ≥0∞).toReal⁻¹).toReal
  refine ⟨C * (1 + R ^ (1 + (α : ℝ)) + R ^ (2 - (d : ℝ) / q) * V) / R * (1 + (1 / R) ^ (α : ℝ)),
    by positivity, fun b P f w N hw hw1 hbc hb hfc hf hP hw0 ↦ ?_⟩
  have hN := hP.nonneg
  have hwm : MemWkp volume (⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c) 2 1 w :=
    (hw0.mono_set (Ω' := ⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c) inter_subset_left).congr_ae
      (ae_restrict_of_forall_mem hopen.measurableSet fun x hx ↦ indicator_of_mem hx.2 w)
  have hell : IsEllipticCoeff (⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c) lam M A :=
    ⟨hlam, hAc.aestronglyMeasurable hopen.measurableSet,
      ae_restrict_of_forall_mem hopen.measurableSet hlow,
      ae_restrict_of_forall_mem hopen.measurableSet hA.norm_le⟩
  have hfm := hfc.aestronglyMeasurable (μ := volume) hopen.measurableSet
  have hfb := ae_restrict_of_forall_mem (μ := volume) hopen.measurableSet hf
  obtain ⟨v, hwv, hv, h1, h2⟩ := h x₀ R ℓ c A b P f w M.toNNReal N.toNNReal B hR hℓ
    (isWeakSolution_of_isWeakNegDiv_drift (Ω := ⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ c) hw1 hwm
      hAc hbc hfc (hP.continuousOn hα) hw) hw0 hell hsym hA.holderOnWith
    (by rw [Real.coe_toNNReal _ hM]; exact le_add_of_nonneg_right (by positivity))
    (hbc.aestronglyMeasurable hopen.measurableSet)
    (ae_restrict_of_forall_mem hopen.measurableSet hb) hB (le_add_of_nonneg_left (by positivity))
    (MemLp.of_bound hfm N hfb) hP.holderOnWith _ rfl
  have hopen' : IsOpen (ball x₀ (R / 2) ∩ H) := isOpen_ball.inter (halfSpace ℓ c).isOpen
  -- the representative is the function itself
  have heq : EqOn v w (ball x₀ (R / 2) ∩ H) := Measure.eqOn_open_of_ae_eq (μ := volume) hwv.symm
    hopen' hv.continuousOn (hw1.continuousOn.mono
      (inter_subset_inter_left _ (ball_subset_ball (half_le_self hR.le))))
  have hD : ∀ x ∈ ball x₀ (R / 2) ∩ H, fderiv ℝ v x = fderiv ℝ w x := fun x hx ↦
    (heq.eventuallyEq_of_mem (hopen'.mem_nhds hx)).fderiv_eq
  set E := (eLpNorm w 2 (((euclidean d).avgMeasure x₀ R).restrict H)).toReal
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hfq : (eLpNorm f q (volume.restrict (ball x₀ R ∩ H))).toReal ≤ V * N := by
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (measure_ne_top _ _)) ENNReal.ofReal_ne_top) (eLpNorm_le_of_ae_bound hfm hfb)).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN]
  have hdata : C * (E + ((N.toNNReal : ℝ) * R ^ (1 + (α : ℝ)) + R ^ (2 - (d : ℝ) / q) *
      (eLpNorm f q (volume.restrict (ball x₀ R ∩ H))).toReal)) ≤
        C * (1 + R ^ (1 + (α : ℝ)) + R ^ (2 - (d : ℝ) / q) * V) * (E + N) := by
    have h3 : 0 ≤ N + (R ^ (1 + (α : ℝ)) + R ^ (2 - (d : ℝ) / q) * V) * E := by positivity
    rw [Real.coe_toNNReal _ hN, mul_assoc]
    gcongr
    linarith [mul_le_mul_of_nonneg_left hfq (by positivity : 0 ≤ R ^ (2 - (d : ℝ) / q))]
  rw [mul_right_comm, div_mul_eq_mul_div]
  refine holderBound_of_norm_sub_le_div_rpow (by positivity) hR (fun x hx ↦ ?_) fun x hx y hy ↦ ?_
  · rw [← hD x hx, le_div_iff₀' hR]
    exact (h1 x hx).trans hdata
  · rw [← hD x hx, ← hD y hy, div_mul_eq_mul_div, le_div_iff₀' hR]
    exact (h2 x hx y hy).trans (mul_le_mul_of_nonneg_right hdata (by positivity))

/-- **The estimate up to a flat boundary in the form used for difference quotients.** With fixed
coefficients on `B_R(x₀) ∩ H`, the `C^α` norm of the differential on `B_{R/2}(x₀) ∩ H` is bounded by
the maximum of the solution and the `C^α` norm of the field `P` on the right side, for solutions
with zero boundary values. -/
theorem exists_fderiv_holderBound_halfSpace (hℓ : ℓ ≠ 0) (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hR : 0 < R) (_hR1 : R ≤ 1)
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
  obtain ⟨d, rfl⟩ := exists_pnat_eq_of_ne_zero hℓ
  obtain ⟨C, hC, h⟩ := exists_fderiv_holderBound_halfSpace_of_drift hℓ hα hα1 hlam hR le_rfl hlow
    hsym hA
  refine ⟨2 * C, by positivity, fun P w N N' hw hw1 hP hwN hwN' hw0 ↦ ?_⟩
  have hopen : IsOpen (ball x₀ R ∩ (halfSpace ℓ c : Set (𝔼 d))) :=
    isOpen_ball.inter (halfSpace ℓ c).isOpen
  have hN := hP.nonneg
  refine (h 0 P 0 w N (by convert hw using 2; simp) hw1
    continuousOn_const (by simp) continuousOn_const (by simp [hN]) hP
    (memWkp_indicator_of_tendsto_zero (V := ⟨ball x₀ R, isOpen_ball⟩)
      (convex_ball x₀ R) measure_ball_lt_top.ne (fun x hx ↦
        (hw1.contDiffAt (hopen.mem_nhds hx)).differentiableAt one_ne_zero) hwN hwN' hw0)).mono
          subset_rfl ?_
  rw [mul_comm 2 C, mul_assoc]
  gcongr
  linarith [ENNReal.toReal_le_of_le_ofReal hN
    (eLpNorm_avgMeasure_restrict_le (halfSpace ℓ c) hR hw1.continuousOn hwN)]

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
  have hU : IsOpen (ball x₀ R ∩ H) := isOpen_ball.inter (halfSpace ℓ c).isOpen
  have hgc := hg.continuousOn hα
  have hu' : ContDiffOn ℝ 1 u (ball x₀ R ∩ H) := hu.of_le one_le_two
  have hdiff : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : (𝔼 d) → G},
      ContDiffOn ℝ 1 k (ball x₀ R ∩ H) → ∀ x ∈ ball x₀ R ∩ H, DifferentiableAt ℝ k x :=
    fun hk x hx ↦ (hk.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hR2 : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (half_le_self hR.le)
  have hTR : ball x₀ (R / 2) ∩ H ⊆ ball x₀ R ∩ H := inter_subset_inter_left _ hR2
  have hℓv : ∀ (x : 𝔼 d) (s : ℝ), ℓ (x + s • v) = ℓ x := fun x s ↦ by simp [hv]
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_holderBound_halfSpace hℓ hα hα1 hlam (half_pos hR)
    ((half_le_self hR.le).trans hR1) (fun x hx ↦ hlow x (hTR hx)) (fun x hx ↦ hsym x (hTR hx))
    (hA.mono hTR le_rfl)
  have hRR : ball x₀ (R / 4) ∩ H ⊆ ball x₀ (R / 2 / 2) ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  obtain ⟨K, hK⟩ := exists_holderBound_diffQuot_flux_data (T := ball x₀ (R / 2) ∩ H) (v := v)
    (hdiff hA1) hA2 (hdiff hF1) hF2 hu1 hgc hg
  refine ⟨C * max K (N₃ * ‖v‖), holderBound_fderiv_apply_of_diffQuot (fun x hx ↦
    (differentiableAt_and_fderiv_of_contDiffOn hu hU
      ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩).2) ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_segment_subset_ball hR x₀ v)] with t ht hball
  have hseg : ∀ x ∈ ball x₀ (R / 2) ∩ H, ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • v ∈ ball x₀ R ∩ H :=
    fun x hx s hs ↦ ⟨hball x hx.1 s hs, by
      change c < ℓ (x + s • t • v)
      rw [smul_smul, hℓv]
      exact hx.2⟩
  have hend : ∀ x ∈ ball x₀ (R / 2) ∩ H, x + t • v ∈ ball x₀ R ∩ H := fun x hx ↦ by
    simpa using hseg x hx 1 (by simp)
  refine ((hC _ _ _ (|t|⁻¹ * (N₃ + N₃)) (h.diffQuot_flux
    (T := ⟨ball x₀ (R / 2), isOpen_ball⟩ ⊓ halfSpace ℓ c) hu' hA1.continuousOn hF1.continuousOn hgc
    ht hseg) (contDiffOn_diffQuot hu' hTR hend) ((hK t ht hseg).mono subset_rfl (le_max_left _ _))
    (fun x hx ↦ ((hu1.diffQuot ht (hdiff hu') hseg).norm_le x hx).trans (le_max_right _ _))
    (fun x hx ↦ norm_fderiv_diffQuot_le (hdiff hu') hu1.norm_le (hTR hx) (hend x hx))
    fun y hy hyc ↦ ?_).mono hRR le_rfl).congr fun x hx ↦ ?_
  · -- the boundary values of the difference quotients
    have h1 : Tendsto (fun x ↦ x + t • v) (𝓝[H] y) (𝓝[H] (y + t • v)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_add_const _).tendsto y).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun x hx ↦ by
          change c < ℓ (x + t • v)
          rw [hℓv]
          exact hx⟩
    have h2 := (((hu0 (y + t • v) (by simpa using hball y hy 1 (by simp))
      ((hℓv _ _).trans hyc)).comp h1).sub (hu0 y (hR2 hy) hyc)).const_smul t⁻¹
    rwa [sub_zero, smul_zero] at h2
  · have hx2 := (inter_subset_inter_left H (ball_subset_ball (by linarith)) :
      ball x₀ (R / 4) ∩ H ⊆ ball x₀ (R / 2) ∩ H) hx
    exact (fderiv_diffQuot (hdiff hu' _ (hend x hx2)) (hdiff hu' _ (hTR hx2))).symm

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
  set n := dualVector (𝔼 d) ℓ with hn
  have hℓn : ∀ x, ℓ x = inner ℝ n x := fun x ↦ (InnerProductSpace.toDual_symm_apply).symm
  have hn0 : n ≠ 0 := by simpa [hn, dualVector_apply] using hℓ
  set m := ‖n‖ ^ 2
  have hm0 : 0 < m := by positivity
  have hℓnn : ℓ n = m := by rw [hℓn, real_inner_self_eq_norm_sq]
  -- the part `D(x)` of `B(x)` with the first argument projected to the hyperplane
  set P : (𝔼 d) →L[ℝ] 𝔼 d := ContinuousLinearMap.id ℝ (𝔼 d) - m⁻¹ • ℓ.smulRight n with hP
  have hPℓ : ∀ v, ℓ (P v) = 0 := fun v ↦ by
    simp only [hP, sub_apply, smul_apply, map_sub, map_smul, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, hℓnn, smul_eq_mul]
    field_simp
    ring
  have hBD : ∀ x v, B x v = (B x).comp P v + (m⁻¹ * ℓ v) • B x n := fun x v ↦ by
    simp [hP, smul_smul]
  obtain ⟨N₁, hD⟩ : ∃ N, HolderBound α N (fun x ↦ (B x).comp P) S :=
    exists_holderBound_of_clm_apply fun v ↦ htan (P v) (hPℓ v)
  have hqm : ∀ x ∈ S, lam * m ≤ ℓ (A x n) := fun x hx ↦ by
    rw [hℓn, real_inner_comm]
    exact hlow x hx n
  -- the value at the normal vector
  have key : ∀ x ∈ S, B x n n = (ℓ (A x n))⁻¹ * (m * (m * (hessianTrace (A x) (B x) -
      hessianTrace (A x) ((B x).comp P)) - (B x).comp P (A x n) n)) := fun x hx ↦ by
    have hq0 : ℓ (A x n) ≠ 0 := ((by positivity : 0 < lam * m).trans_le (hqm x hx)).ne'
    have h1 : B x n (A x n) = ∑ i, ℓ (stdOrthonormalBasis ℝ (𝔼 d) i) *
        B x n (A x (stdOrthonormalBasis ℝ (𝔼 d) i)) :=
      apply_dualVector_eq_sum ((B x n).comp (A x)) ℓ
    have h2 : hessianTrace (A x) (B x) = hessianTrace (A x) ((B x).comp P) +
        m⁻¹ * B x n (A x n) := by
      rw [hessianTrace, hessianTrace, h1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [hBD]
      rw [add_apply, smul_apply, smul_eq_mul, mul_assoc]
    have h3 : B x n (A x n) = (B x).comp P (A x n) n + m⁻¹ * ℓ (A x n) * B x n n := by
      rw [hB x hx n, hBD x (A x n), add_apply, smul_apply, smul_eq_mul]
    rw [h2, h3]
    field_simp
    ring
  have hAn := hA.clm_comp (ContinuousLinearMap.apply ℝ (𝔼 d) n)
  have hnn := (HolderBound.bilin (ContinuousLinearMap.mul ℝ ℝ)
    ((hAn.clm_comp ℓ).inv (by positivity : 0 < lam * m) hqm)
    ((((htr.sub (HolderBound.hessianTrace hA hD)).const_smul m).sub
      ((hD.clm_apply hAn).clm_comp (ContinuousLinearMap.apply ℝ ℝ n))).const_smul m)).congr
        fun x hx ↦ key x hx
  refine exists_holderBound_of_clm_apply fun v ↦ exists_holderBound_of_clm_apply fun w ↦ ?_
  have hDa := fun v w ↦ (hD.clm_comp (ContinuousLinearMap.apply ℝ _ v)).clm_comp
    (ContinuousLinearMap.apply ℝ ℝ w)
  refine ⟨_, ((hDa v w).add (((hDa w n).add (hnn.const_smul (m⁻¹ * ℓ w))).const_smul
    (m⁻¹ * ℓ v))).congr fun x hx ↦ ?_⟩
  change B x v w = (B x).comp P v w + m⁻¹ * ℓ v * ((B x).comp P w n + m⁻¹ * ℓ w * B x n n)
  rw [hBD x v, add_apply, smul_apply, smul_eq_mul, hB x hx n w, hBD x w, add_apply, smul_apply,
    smul_eq_mul]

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
    (by simpa using h) hu2 hA1 hF1 continuousOn_const (hg.continuousOn hα)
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
