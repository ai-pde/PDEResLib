import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBound

/-!
# The Banach space of bounded Hölder functions

The functions `f : X → F` on a pseudometric space with a bound `HolderBound α M f univ` form a
normed space, whose norm is the smallest `M`. It is complete if `F` is.

## Main definitions

* `HolderFunctions α X F`: the space of bounded functions which are Hölder with the exponent `α`.

## Main results

* `HolderFunctions.holderBound`: a function has the bound given by its norm.
* `HolderFunctions.norm_le_iff`: the norm is the smallest bound.
* `HolderFunctions.instCompleteSpace`: completeness.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace PDEResLib

variable {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

/-- The subspace of functions with a Hölder bound. -/
def holderSubmodule (α : ℝ) (X F : Type*) [PseudoMetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] : Submodule ℝ (X → F) where
  carrier := {f | ∃ M, HolderBound α M f univ}
  add_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ ↦ ⟨_, hf.add hg⟩
  zero_mem' := ⟨_, holderBound_const 0⟩
  smul_mem' := fun c _ ⟨_, hf⟩ ↦ ⟨_, hf.clm_comp (c • ContinuousLinearMap.id ℝ F)⟩

/-- The space of **bounded Hölder functions** `X → F` with the exponent `α`. -/
def HolderFunctions (α : ℝ) (X F : Type*) [PseudoMetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] : Type _ := holderSubmodule α X F

namespace HolderFunctions

/-- The additive group of bounded Hölder functions. -/
instance : AddCommGroup (HolderFunctions α X F) :=
  inferInstanceAs (AddCommGroup (holderSubmodule α X F))

/-- The vector space of bounded Hölder functions. -/
instance : Module ℝ (HolderFunctions α X F) := inferInstanceAs (Module ℝ (holderSubmodule α X F))

/-- Bounded Hölder functions are functions. -/
instance : CoeFun (HolderFunctions α X F) fun _ ↦ X → F := ⟨fun f ↦ f.1⟩

/-- The function with a given Hölder bound. -/
def mk (f : X → F) {M : ℝ} (hf : HolderBound α M f univ) : HolderFunctions α X F := ⟨f, M, hf⟩

/-- The values of a function which is given by a bound. -/
@[simp]
theorem mk_apply (f : X → F) {M : ℝ} (hf : HolderBound α M f univ) (x : X) : mk f hf x = f x := rfl

/-- Two bounded Hölder functions with the same values are equal. -/
@[ext]
theorem ext {f g : HolderFunctions α X F} (h : ∀ x, f x = g x) : f = g := Subtype.ext (funext h)

/-- The values of a sum. -/
@[simp]
theorem add_apply (f g : HolderFunctions α X F) (x : X) : (f + g) x = f x + g x := rfl

/-- The values of a difference. -/
@[simp]
theorem sub_apply (f g : HolderFunctions α X F) (x : X) : (f - g) x = f x - g x := rfl

/-- The values of a multiple. -/
@[simp]
theorem smul_apply (c : ℝ) (f : HolderFunctions α X F) (x : X) : (c • f) x = c • f x := rfl

/-- The norm is the smallest bound. -/
instance : Norm (HolderFunctions α X F) := ⟨fun f ↦ sInf {M | HolderBound α M f univ}⟩

/-- The norm is at most every bound. -/
theorem norm_le {f : HolderFunctions α X F} {M : ℝ} (hf : HolderBound α M f univ) : ‖f‖ ≤ M :=
  csInf_le ⟨0, fun _ h ↦ h.nonneg⟩ hf

/-- A function has the bound given by its norm. -/
theorem holderBound (f : HolderFunctions α X F) : HolderBound α ‖f‖ f univ := by
  have hne : {M | HolderBound α M f univ}.Nonempty := f.2
  refine ⟨le_csInf hne fun _ h ↦ h.nonneg, fun x hx ↦ le_csInf hne fun _ h ↦ h.norm_le x hx,
    fun x hx y hy ↦ ?_⟩
  have h0 : 0 ≤ dist x y ^ α := by positivity
  rcases h0.eq_or_lt with h1 | h1
  · obtain ⟨M, hM⟩ := hne
    have h2 := hM.norm_sub_le x hx y hy
    rw [← h1, mul_zero] at h2 ⊢
    exact h2
  · rw [← div_le_iff₀ h1]
    exact le_csInf hne fun _ h ↦ (div_le_iff₀ h1).2 (h.norm_sub_le x hx y hy)

/-- The norm is at most `M` if and only if `M` is a bound. -/
theorem norm_le_iff {f : HolderFunctions α X F} {M : ℝ} : ‖f‖ ≤ M ↔ HolderBound α M f univ :=
  ⟨fun h ↦ f.holderBound.mono Subset.rfl h, norm_le⟩

/-- The norm satisfies the axioms. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (HolderFunctions α X F) where
  norm_nonneg f := f.holderBound.nonneg
  norm_smul c f := by
    have h1 : ∀ (c : ℝ) (f : HolderFunctions α X F), ‖c • f‖ ≤ ‖c‖ * ‖f‖ := fun c f ↦ by
      have hf := f.holderBound
      have h0 := hf.nonneg
      refine norm_le ⟨by positivity, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
      · rw [smul_apply, norm_smul]
        gcongr
        exact hf.norm_le x hx
      · rw [smul_apply, smul_apply, ← smul_sub, norm_smul, mul_assoc]
        gcongr
        exact hf.norm_sub_le x hx y hy
    refine le_antisymm (h1 c f) ?_
    rcases eq_or_ne c 0 with rfl | hc
    · rw [norm_zero, zero_mul]
      exact (0 • f : HolderFunctions α X F).holderBound.nonneg
    · have h2 := h1 c⁻¹ (c • f)
      rw [inv_smul_smul₀ hc, norm_inv] at h2
      rwa [← le_inv_mul_iff₀ (norm_pos_iff.2 hc)]
  norm_triangle f g := norm_le (f.holderBound.add g.holderBound)
  norm_eq_zero_iff f := by
    refine ⟨fun h ↦ ext fun x ↦ ?_, fun h ↦ ?_⟩
    · have h1 := f.holderBound.norm_le x (mem_univ x)
      rw [h] at h1
      exact norm_le_zero_iff.1 h1
    · refine le_antisymm (norm_le ⟨le_rfl, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩) f.holderBound.nonneg
      · rw [h]; exact norm_zero.le
      · rw [h, zero_mul]; exact (norm_sub_rev _ _).trans_le (by simp [show ∀ z : X,
          (0 : HolderFunctions α X F) z = 0 from fun _ ↦ rfl])

/-- The normed group of bounded Hölder functions. -/
instance : NormedAddCommGroup (HolderFunctions α X F) := NormedAddCommGroup.ofCore normedSpaceCore

/-- The normed space of bounded Hölder functions. -/
instance : NormedSpace ℝ (HolderFunctions α X F) := NormedSpace.ofCore normedSpaceCore

/-- The values are bounded by the norm. -/
theorem norm_apply_le (f : HolderFunctions α X F) (x : X) : ‖f x‖ ≤ ‖f‖ :=
  f.holderBound.norm_le x (mem_univ x)

/-- **Completeness** of the space of bounded Hölder functions. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (HolderFunctions α X F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h1 : ∀ x, CauchySeq fun n ↦ u n x := fun x ↦ by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hu ε hε
    refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ (hN n hn)⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_apply_le (u n - u N) x
  choose v hv using fun x ↦ cauchySeq_tendsto_of_complete (h1 x)
  have h2 : ∀ ε > 0, ∃ N, ∀ n ≥ N, HolderBound α ε (fun x ↦ u n x - v x) univ := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun n hn ↦ HolderBound.of_tendsto (l := atTop)
      (k := fun m x ↦ u n x - u (max m N) x) (fun m ↦ ?_) fun x _ ↦ ?_⟩
    · have h3 := (hN n hn (max m N) (le_max_right _ _)).le
      rw [dist_eq_norm] at h3
      exact norm_le_iff.1 h3
    · exact ((hv x).comp (tendsto_atTop_mono (fun m ↦ le_max_left m N) tendsto_id)).const_sub _
  obtain ⟨N, hN⟩ := h2 1 one_pos
  have h3 : HolderBound α (‖u N‖ + 1) v univ :=
    ((u N).holderBound.sub (hN N le_rfl)).congr fun x _ ↦ (sub_sub_cancel _ _).symm
  refine ⟨mk v h3, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N', hN'⟩ := h2 (ε / 2) (half_pos hε)
  refine ⟨N', fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  exact (norm_le (hN' n hn)).trans_lt (half_lt_self hε)

end HolderFunctions

end PDEResLib
