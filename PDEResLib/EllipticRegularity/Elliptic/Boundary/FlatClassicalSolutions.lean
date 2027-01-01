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
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact absurd (Subsingleton.elim ℓ 0) hℓ
    · exact hd
  obtain ⟨d, rfl⟩ : ∃ d' : ℕ+, (d' : ℕ) = d := ⟨⟨d, hd⟩, rfl⟩
  lift α to ℝ≥0 using hα.le
  obtain ⟨q, hq, hαq⟩ := exists_exponent_le d hα1
  obtain ⟨N₃, hdiv⟩ := exists_holderBound_matrixDiv hA2
  have hdr := hdiv.sub hb
  set B := N₃ + M with hB
  have hB0 : 0 ≤ B := hdr.nonneg
  have hM := hA.nonneg
  obtain ⟨C, hC, hest⟩ := exists_contDiffOn_halfSpace_of_isWeakSolution d
    (by exact_mod_cast hα) (by exact_mod_cast hα1) hq hαq hlam M (M * R ^ (α : ℝ) + B * R)
  set H : Set (𝔼 d) := ((halfSpace ℓ a : Opens (𝔼 d)) : Set (𝔼 d)) with hH
  have hopen : IsOpen (ball x₀ R ∩ H) := isOpen_ball.inter (halfSpace ℓ a).isOpen
  have hα' : (0 : ℝ≥0) < α := by exact_mod_cast hα
  have hAc : ContinuousOn A (ball x₀ R ∩ H) := hA.holderOnWith.continuousOn hα'
  have hdc : ContinuousOn (fun x ↦ matrixDiv A x - b x) (ball x₀ R ∩ H) :=
    hdr.holderOnWith.continuousOn hα'
  have hfc : ContinuousOn f (ball x₀ R ∩ H) := hf.holderOnWith.continuousOn hα'
  have hw1 : ContDiffOn ℝ 1 w (ball x₀ R ∩ H) := h.contDiffOn.of_le one_le_two
  have hwm : MemWkp volume (⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ a) 2 1 w := by
    refine (hw.mono_set (Ω' := ⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ a)
      inter_subset_left).congr_ae ?_
    exact (ae_restrict_iff' hopen.measurableSet).2 (ae_of_all _ fun x hx ↦ indicator_of_mem hx.2 w)
  have hnd := h.isWeakNegDiv (Ω := ⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ a) hA1
  have hsol := isWeakSolution_of_isWeakNegDiv_drift (F := 0) (f := fun x ↦ -f x)
    (Ω := ⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ a) hw1 hwm hAc hdc hfc.neg continuousOn_const
    (by simpa using hnd)
  have hell : IsEllipticCoeff (⟨ball x₀ R, isOpen_ball⟩ ⊓ halfSpace ℓ a) lam M A :=
    ⟨hlam, hAc.aestronglyMeasurable hopen.measurableSet,
      (ae_restrict_iff' hopen.measurableSet).2 (ae_of_all _ hlow),
      (ae_restrict_iff' hopen.measurableSet).2 (ae_of_all _ hA.norm_le)⟩
  have hfin : IsFiniteMeasure (volume.restrict (ball x₀ R ∩ H)) :=
    isFiniteMeasure_restrict.2 ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hfq : MemLp (fun x ↦ -f x) q (volume.restrict (ball x₀ R ∩ H)) :=
    MemLp.of_bound (hfc.neg.aestronglyMeasurable hopen.measurableSet) N₂
      ((ae_restrict_iff' hopen.measurableSet).2 (ae_of_all _ fun x hx ↦ by
        rw [norm_neg]; exact hf.norm_le x hx))
  obtain ⟨v, hwv, hv, h1, h2⟩ := hest x₀ R ℓ a A (fun x ↦ matrixDiv A x - b x) 0 (fun x ↦ -f x) w
    M.toNNReal 0 B hR hℓ hsol hw hell hsym hA.holderOnWith
    (by rw [Real.coe_toNNReal _ hM]; exact le_add_of_nonneg_right (by positivity))
    (hdc.aestronglyMeasurable hopen.measurableSet)
    ((ae_restrict_iff' hopen.measurableSet).2 (ae_of_all _ hdr.norm_le)) hB0
    (le_add_of_nonneg_left (by positivity)) hfq (fun x _ y _ ↦ by simp) _ rfl
  set P := C * ((eLpNorm w 2 (((euclidean d).avgMeasure x₀ R).restrict H)).toReal +
    (((0 : ℝ≥0) : ℝ) * R ^ (1 + (α : ℝ)) + R ^ (2 - (d : ℝ) / q) *
      (eLpNorm (fun x ↦ -f x) q (volume.restrict (ball x₀ R ∩ H))).toReal)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hs : ball x₀ (R / 2) ∩ H ⊆ ball x₀ R ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball (half_le_self hR.le))
  have hopen' : IsOpen (ball x₀ (R / 2) ∩ H) := isOpen_ball.inter (halfSpace ℓ a).isOpen
  have heq : EqOn v w (ball x₀ (R / 2) ∩ H) := Measure.eqOn_open_of_ae_eq (μ := volume) hwv.symm
    hopen' hv.continuousOn (hw1.continuousOn.mono hs)
  have hD : ∀ x ∈ ball x₀ (R / 2) ∩ H, fderiv ℝ v x = fderiv ℝ w x := fun x hx ↦
    (heq.eventuallyEq_of_mem (hopen'.mem_nhds hx)).fderiv_eq
  have hq0 : 0 ≤ (1 / R) ^ (α : ℝ) := by positivity
  refine ⟨P / R + P / R * (1 / R) ^ (α : ℝ), by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h3 := h1 x hx
    rw [hD x hx, ← le_div_iff₀' hR] at h3
    exact h3.trans (le_add_of_nonneg_right (by positivity))
  · have h3 := h2 x hx y hy
    rw [hD x hx, hD y hy, div_eq_mul_one_div (dist x y),
      Real.mul_rpow dist_nonneg (by positivity), ← le_div_iff₀' hR] at h3
    refine h3.trans ?_
    have h4 : 0 ≤ P / R * dist x y ^ (α : ℝ) := by positivity
    calc P * (dist x y ^ (α : ℝ) * (1 / R) ^ (α : ℝ)) / R =
          P / R * (1 / R) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by ring
      _ ≤ (P / R + P / R * (1 / R) ^ (α : ℝ)) * dist x y ^ (α : ℝ) := by linarith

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
  set H : Set (𝔼 d) := ((halfSpace ℓ a : Opens (𝔼 d)) : Set (𝔼 d)) with hH
  have hN₃ := h1.nonneg
  have hs : ball x₀ (R / 2) ∩ H ⊆ ball x₀ R ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball (half_le_self hR.le))
  have hs' : ball x₀ (R / 8) ∩ H ⊆ ball x₀ (R / 2) ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hopen : IsOpen (ball x₀ (R / 2) ∩ H) := isOpen_ball.inter (halfSpace ℓ a).isOpen
  have hconv : ∀ r, Convex ℝ (ball x₀ r ∩ H) := fun r ↦
    (convex_ball x₀ r).inter (convex_halfSpace_gt ℓ.isLinear a)
  have h' := h.mono hs
  have hw2 : ContDiffOn ℝ 2 w (ball x₀ (R / 2) ∩ H) := h'.contDiffOn
  have hdiff : ∀ x ∈ ball x₀ (R / 2) ∩ H, DifferentiableAt ℝ w x ∧
      DifferentiableAt ℝ (fderiv ℝ w) x := fun x hx ↦ by
    have h4 := hw2.contDiffAt (hopen.mem_nhds hx)
    exact ⟨h4.differentiableAt two_ne_zero,
      (h4.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero⟩
  -- the function is bounded
  obtain ⟨P, hP0, hP⟩ : ∃ P, 0 ≤ P ∧ ∀ x ∈ ball x₀ (R / 2) ∩ H, |w x| ≤ P := by
    rcases (ball x₀ (R / 2) ∩ H).eq_empty_or_nonempty with he | ⟨z, hz⟩
    · exact ⟨0, le_rfl, fun x hx ↦ by simp [he] at hx⟩
    refine ⟨|w z| + N₃ * 1, by positivity, fun x hx ↦ ?_⟩
    have h2 := (hconv _).norm_image_sub_le_of_norm_fderiv_le (fun y hy ↦ (hdiff y hy).1)
      h1.norm_le hz hx
    have h3 : ‖x - z‖ ≤ 1 := by
      have h4 := dist_triangle_right x z x₀
      have h5 := mem_ball.1 hx.1
      have h6 := mem_ball.1 hz.1
      rw [← dist_eq_norm]
      linarith
    have h4 : w x = w z + (w x - w z) := by ring
    rw [h4]
    refine (abs_add_le _ _).trans (add_le_add le_rfl (h2.trans ?_))
    gcongr
  -- zero boundary values
  have hw0 : ∀ y ∈ ball x₀ (R / 2), ℓ y = a → Tendsto w (𝓝[H] y) (𝓝 0) := by
    refine fun y hy hya ↦ tendsto_zero_of_memWkp_indicator (V := ⟨ball x₀ (R / 2), isOpen_ball⟩)
      (S := P) (K := N₃) hℓ hw2.continuousOn
      ((ae_restrict_iff' hopen.measurableSet).2 (ae_of_all _ hP)) ?_
      (hw.mono_set (Ω' := ⟨ball x₀ (R / 2), isOpen_ball⟩)
        (ball_subset_ball (half_le_self hR.le))) hy hya
    have h2 := (hasWeakFDeriv_of_contDiffOn (μ := volume)
      (Ω := ⟨ball x₀ (R / 2), isOpen_ball⟩ ⊓ halfSpace ℓ a)
      (hw2.of_le one_le_two)).weakFDeriv_ae_eq
    filter_upwards [h2, ae_restrict_mem hopen.measurableSet] with x hx hxm
    rw [hx]
    exact h1.norm_le x hxm
  refine ⟨hw0, ?_⟩
  have hnd := h'.isWeakNegDiv (Ω := ⟨ball x₀ (R / 2), isOpen_ball⟩ ⊓ halfSpace ℓ a) (hA1.mono hs)
  have hg := ((hf.mono hs le_rfl).clm_comp (-ContinuousLinearMap.id ℝ ℝ)).sub
    (h1.clm_apply ((hdiv.sub hb).mono hs le_rfl))
  obtain ⟨-, N₅, h2⟩ := IsWeakNegDiv.exists_hessian_holderBound_halfSpace (F := fun _ ↦ 0) hℓ hα hα1
    hlam (half_pos hR) (by linarith) (by simpa using hnd) (fun x hx ↦ hlow x (hs hx))
    (fun x hx ↦ hsym x (hs hx)) (hA.mono hs le_rfl) (hA1.mono hs) (hA2.mono hs le_rfl)
    contDiffOn_const (N₂ := 0) ⟨le_rfl, fun x _ ↦ by simp, fun x _ y _ ↦ by simp⟩ hg
    (hw2.of_le one_le_two) h1 hw0
  rw [show R / 2 / 4 = R / 8 by ring] at h2
  have h3 : HolderBound α ((1 + (1 : ℝ) ^ (1 - α)) * (P + N₃)) w (ball x₀ (R / 8) ∩ H) := by
    refine holderBound_of_norm_fderiv_le (hconv _) zero_le_one (fun x hx y hy ↦ ?_) hα hα1.le
      (by positivity) (fun x hx ↦ (hdiff x (hs' hx)).1)
      (fun x hx ↦ (hP x (hs' hx)).trans (by linarith))
      fun x hx ↦ (h1.norm_le x (hs' hx)).trans (by linarith)
    have h4 := dist_triangle_right x y x₀
    have h5 := mem_ball.1 hx.1
    have h6 := mem_ball.1 hy.1
    linarith
  set Q := (1 + (1 : ℝ) ^ (1 - α)) * (P + N₃) with hQ
  have hQ0 := h3.nonneg
  have hN₅ := h2.nonneg
  exact ⟨Q + N₃ + N₅, h3.mono Subset.rfl (by linarith), h1.mono hs' (by linarith),
    h2.mono Subset.rfl (by linarith)⟩

end EllipticRegularity
