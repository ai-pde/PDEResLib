import PDEResLib.EllipticRegularity.Elliptic.Boundary.FlatRegularity
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderTwoBound

/-!
# Classical solutions with weak boundary values at a flat boundary

A classical solution of `tr(A D²w) + b·∇w = f` in `B_R(x₀) ∩ H` whose extension by zero is in
`H¹(B_R(x₀))` is of class `C^{2,α}` up to the flat part of the boundary, if `A` is of class
`C^{1,α}` and `b` and `f` are of class `C^α`. No bound of `w` or of its derivatives is assumed.

## Main results

* `IsClassicalSolution.isWeakNegDiv`: from non-divergence form to divergence form.
* `IsClassicalSolution.exists_fderiv_holderBound_halfSpace`: the regularity in `C^{1,α}`.
* `IsClassicalSolution.exists_holderTwoBound_halfSpace`: the regularity in `C^{2,α}`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 6.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {x₀ : 𝔼 d} {ℓ : (𝔼 d) →L[ℝ] ℝ} {a α lam M N₁ N₂ R : ℝ} {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d}
  {b : (𝔼 d) → 𝔼 d} {f w : (𝔼 d) → ℝ}

/-- The Hölder bound of the divergence of a matrix. -/
theorem exists_holderBound_matrixDiv {S : Set (𝔼 d)} (hA : HolderBound α M (fderiv ℝ A) S) :
    ∃ N, HolderBound α N (matrixDiv A) S := by
  set e := stdOrthonormalBasis ℝ (𝔼 d) with he
  exact ⟨_, (HolderBound.sum Finset.univ fun i _ ↦
    (hA.clm_comp (ContinuousLinearMap.apply ℝ _ (e i))).clm_comp
      (ContinuousLinearMap.compL ℝ (𝔼 d) (𝔼 d) ℝ (innerSL ℝ (e i)))).clm_comp
        (dualVector (𝔼 d) : ((𝔼 d) →L[ℝ] ℝ) →L[ℝ] 𝔼 d)⟩

/-- **From non-divergence form to divergence form**, for matrices of class `C¹`. -/
theorem IsClassicalSolution.isWeakNegDiv {Ω : Opens (𝔼 d)} (h : IsClassicalSolution Ω A b 0 f w)
    (hA : ContDiffOn ℝ 1 A Ω) : IsWeakNegDiv Ω (fun x ↦ A x (dualVector _ (fderiv ℝ w x)))
      (fun x ↦ -f x - fderiv ℝ w x (matrixDiv A x - b x)) := by
  have hP : ContDiffOn ℝ 1 (fun x ↦ A x (dualVector _ (fderiv ℝ w x))) Ω :=
    hA.clm_apply ((dualVector _).contDiff.comp_contDiffOn
      (h.contDiffOn.fderiv_of_isOpen Ω.isOpen (by norm_num)))
  refine (isWeakNegDiv_of_contDiffOn hP).congr_right fun x hx ↦ ?_
  have hn := Ω.isOpen.mem_nhds hx
  have h1 := h.equation x hx
  simp only [Pi.zero_apply, zero_mul, add_zero] at h1
  change -vectorDiv (fun x ↦ A x (dualVector _ (fderiv ℝ w x))) x = _
  rw [vectorDiv_flux ((hA.contDiffAt hn).differentiableAt one_ne_zero)
    (h.contDiffOn.contDiffAt hn), map_sub]
  linarith

/-- **`C^{1,α}` regularity up to a flat boundary** of classical solutions whose extension by zero is
in `H¹`. -/
theorem IsClassicalSolution.exists_fderiv_holderBound_halfSpace (hℓ : ℓ ≠ 0) (hα : 0 < α)
    (hα1 : α < 1) (hlam : 0 < lam) (hR : 0 < R)
    (h : IsClassicalSolution (ball x₀ R ∩ halfSpace ℓ a) A b 0 f w)
    (hlow : ∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hsym : ∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η))
    (hA : HolderBound α M A (ball x₀ R ∩ halfSpace ℓ a))
    (hA1 : ContDiffOn ℝ 1 A (ball x₀ R ∩ halfSpace ℓ a))
    (hA2 : HolderBound α N₁ (fderiv ℝ A) (ball x₀ R ∩ halfSpace ℓ a))
    (hb : HolderBound α M b (ball x₀ R ∩ halfSpace ℓ a))
    (hf : HolderBound α N₂ f (ball x₀ R ∩ halfSpace ℓ a))
    (hw : MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 1 ((halfSpace ℓ a : Set (𝔼 d)).indicator w)) :
    ∃ N, HolderBound α N (fderiv ℝ w) (ball x₀ (R / 2) ∩ halfSpace ℓ a) := by
  obtain ⟨d, rfl⟩ := exists_pnat_eq_of_ne_zero hℓ
  obtain ⟨N₃, hdiv⟩ := exists_holderBound_matrixDiv hA2
  have hdr := hdiv.sub hb
  obtain ⟨C, -, hC⟩ := exists_fderiv_holderBound_halfSpace_of_drift hℓ hα hα1 hlam hR hdr.nonneg
    hlow hsym hA
  exact ⟨_, hC _ 0 (fun x ↦ -f x) w N₂ (by
    simpa using h.isWeakNegDiv (Ω := ⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ a) hA1)
    (h.contDiffOn.of_le one_le_two) (hdr.continuousOn hα) hdr.norm_le (hf.continuousOn hα).neg
    (fun x hx ↦ (abs_neg (f x)).trans_le (hf.norm_le x hx))
    ⟨hf.nonneg, by simp [hf.nonneg], fun x _ y _ ↦ by
      simpa using mul_nonneg hf.nonneg (by positivity)⟩ hw⟩

/-- **`C^{2,α}` regularity up to a flat boundary** of classical solutions whose extension by zero is
in `H¹`. The functions tend to zero at the flat part of the boundary. -/
theorem IsClassicalSolution.exists_holderTwoBound_halfSpace (hℓ : ℓ ≠ 0) (hα : 0 < α)
    (hα1 : α < 1) (hlam : 0 < lam) (hR : 0 < R) (hR1 : R ≤ 1)
    (h : IsClassicalSolution (ball x₀ R ∩ halfSpace ℓ a) A b 0 f w)
    (hlow : ∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hsym : ∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η))
    (hA : HolderBound α M A (ball x₀ R ∩ halfSpace ℓ a))
    (hA1 : ContDiffOn ℝ 1 A (ball x₀ R ∩ halfSpace ℓ a))
    (hA2 : HolderBound α N₁ (fderiv ℝ A) (ball x₀ R ∩ halfSpace ℓ a))
    (hb : HolderBound α M b (ball x₀ R ∩ halfSpace ℓ a))
    (hf : HolderBound α N₂ f (ball x₀ R ∩ halfSpace ℓ a))
    (hw : MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 1 ((halfSpace ℓ a : Set (𝔼 d)).indicator w)) :
    (∀ y ∈ ball x₀ (R / 2), ℓ y = a → Tendsto w (𝓝[halfSpace ℓ a] y) (𝓝 0)) ∧
      ∃ N, HolderTwoBound α N w (ball x₀ (R / 8) ∩ halfSpace ℓ a) := by
  obtain ⟨N₃, h1⟩ :=
    h.exists_fderiv_holderBound_halfSpace hℓ hα hα1 hlam hR hlow hsym hA hA1 hA2 hb hf hw
  obtain ⟨N₄, hdiv⟩ := exists_holderBound_matrixDiv hA2
  set H : Set (𝔼 d) := ((halfSpace ℓ a : Opens (𝔼 d)) : Set (𝔼 d))
  have hN₃ := h1.nonneg
  have hs : ball x₀ (R / 2) ∩ H ⊆ ball x₀ R ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball (half_le_self hR.le))
  have hs' : ball x₀ (R / 8) ∩ H ⊆ ball x₀ (R / 2) ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hopen : IsOpen (ball x₀ (R / 2) ∩ H) := isOpen_ball.inter (halfSpace ℓ a).isOpen
  have hconv : Convex ℝ (ball x₀ (R / 2) ∩ H) :=
    (convex_ball x₀ _).inter (convex_halfSpace_gt ℓ.isLinear a)
  have hdist : ∀ x ∈ ball x₀ (R / 2) ∩ H, ∀ y ∈ ball x₀ (R / 2) ∩ H, dist x y ≤ 1 :=
    fun x hx y hy ↦ by
      linarith [dist_triangle_right x y x₀, mem_ball.1 hx.1, mem_ball.1 hy.1]
  have h' := h.mono hs
  have hw2 : ContDiffOn ℝ 2 w (ball x₀ (R / 2) ∩ H) := h'.contDiffOn
  have hdiff : ∀ x ∈ ball x₀ (R / 2) ∩ H, DifferentiableAt ℝ w x := fun x hx ↦
    (differentiableAt_and_fderiv_of_contDiffOn hw2 hopen hx).1
  -- the function is bounded
  obtain ⟨P, hP0, hP⟩ : ∃ P, 0 ≤ P ∧ ∀ x ∈ ball x₀ (R / 2) ∩ H, |w x| ≤ P := by
    rcases (ball x₀ (R / 2) ∩ H).eq_empty_or_nonempty with he | ⟨z, hz⟩
    · exact ⟨0, le_rfl, fun x hx ↦ by simp [he] at hx⟩
    refine ⟨|w z| + N₃, by positivity, fun x hx ↦ ?_⟩
    have h2 := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff h1.norm_le hz hx
    rw [Real.norm_eq_abs, ← dist_eq_norm] at h2
    linarith [abs_sub_abs_le_abs_sub (w x) (w z), mul_le_of_le_one_right hN₃ (hdist x hx z hz)]
  obtain ⟨Q, h3⟩ : ∃ Q, HolderBound α Q w (ball x₀ (R / 8) ∩ H) :=
    ⟨_, (holderBound_of_norm_fderiv_le hconv zero_le_one hdist hα hα1.le (add_nonneg hP0 hN₃) hdiff
      (fun x hx ↦ (hP x hx).trans (by linarith))
      fun x hx ↦ (h1.norm_le x hx).trans (by linarith)).mono hs' le_rfl⟩
  -- zero boundary values
  have hw0 : ∀ y ∈ ball x₀ (R / 2), ℓ y = a → Tendsto w (𝓝[H] y) (𝓝 0) := by
    refine fun y hy hya ↦ tendsto_zero_of_memWkp_indicator (V := ⟨ball x₀ (R / 2), isOpen_ball⟩)
      (S := P) (K := N₃) hℓ hw2.continuousOn (ae_restrict_of_forall_mem hopen.measurableSet hP) ?_
      (hw.mono_set (Ω' := ⟨ball x₀ (R / 2), isOpen_ball⟩)
        (ball_subset_ball (half_le_self hR.le))) hy hya
    filter_upwards [(hasWeakFDeriv_of_contDiffOn (μ := volume)
      (Ω := ⟨ball x₀ (R / 2), isOpen_ball⟩ ⊓ halfSpace ℓ a)
      (hw2.of_le one_le_two)).weakFDeriv_ae_eq, ae_restrict_mem hopen.measurableSet] with x hx hxm
    rw [hx]
    exact h1.norm_le x hxm
  have hnd := h'.isWeakNegDiv (Ω := ⟨ball x₀ (R / 2), isOpen_ball⟩ ⊓ halfSpace ℓ a) (hA1.mono hs)
  obtain ⟨-, N₅, h2⟩ := IsWeakNegDiv.exists_hessian_holderBound_halfSpace (F := fun _ ↦ 0) hℓ hα hα1
    hlam (half_pos hR) (by linarith) (by simpa using hnd) (fun x hx ↦ hlow x (hs hx))
    (fun x hx ↦ hsym x (hs hx)) (hA.mono hs le_rfl) (hA1.mono hs) (hA2.mono hs le_rfl)
    contDiffOn_const (N₂ := 0) ⟨le_rfl, fun x _ ↦ by simp, fun x _ y _ ↦ by simp⟩
    ((hf.mono hs le_rfl).neg.sub (h1.clm_apply ((hdiv.sub hb).mono hs le_rfl)))
    (hw2.of_le one_le_two) h1 hw0
  rw [show R / 2 / 4 = R / 8 by ring] at h2
  have hQ0 := h3.nonneg
  have hN₅ := h2.nonneg
  exact ⟨hw0, Q + N₃ + N₅, h3.mono Subset.rfl (by linarith), h1.mono hs' (by linarith),
    h2.mono Subset.rfl (by linarith)⟩

end EllipticRegularity
