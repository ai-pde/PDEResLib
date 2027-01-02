import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.GlobalEstimate
import PDEResLib.EllipticRegularity.Parabolic.CauchyDirichlet.HolderTwoBound
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.DifferenceQuotients
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderExtension

/-!
# Functions of time as factors, and extension in time

Products with functions of time preserve the class `C^{2,1}` and the bounds in `C^{2+α,1+α/2}`.
Hölder functions on `(0, T) × B` extend to Hölder functions for all times. The extensions are
constant in time outside of `(0, T)`.

## Main results

* `IsC21On.time_smul`, `ParabolicHolderTwoBound.time_smul`: products with functions of time.
* `ParabolicHolderBound.exists_extension_time`: the extension to all times.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-- The function `e^{-a}` is Lipschitz continuous for `a ≥ 0`. -/
theorem abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  simpa using (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := 1)
    (f := fun a ↦ Real.exp (-a)) (fun r _ ↦ ((hasDerivAt_neg r).exp).hasDerivWithinAt)
    (fun r hr ↦ by simpa using hr) hb ha

section Factors

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {α P K L : ℝ} {p p' : ℝ → ℝ} {u : ℝ × E → F} {U : Set (ℝ × E)} {J : Set ℝ}
  {B : Set E}

omit [NormedSpace ℝ E] in
/-- Bounded Lipschitz functions of time are Hölder functions in space-time. -/
theorem parabolicHolderBound_comp_fst (hα : 0 ≤ α) (hα1 : α ≤ 1) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (h0 : ∀ t ∈ J, |p t| ≤ P) (h1 : ∀ t ∈ J, ∀ s ∈ J, |p t - p s| ≤ L * |t - s|) (B : Set E) :
    ParabolicHolderBound α (2 * P + L) (fun z : ℝ × E ↦ p z.1) (J ×ˢ B) := by
  refine ⟨by positivity, fun z hz ↦ (h0 z.1 hz.1).trans (by linarith), fun y hy z hz ↦ ?_⟩
  refine le_add_mul_rpow_of_le hα hα1 (by positivity) hL (parabolicDist_nonneg y z)
    ((abs_sub _ _).trans (by linarith [h0 _ hy.1, h0 _ hz.1])) fun hq ↦
      (h1 _ hy.1 _ hz.1).trans (mul_le_mul_of_nonneg_left ?_ hL)
  exact (abs_sub_le_sq_parabolicDist y z).trans
    (pow_le_of_le_one (parabolicDist_nonneg y z) hq two_ne_zero)

omit [NormedSpace ℝ E] in
/-- The Hölder bound of the product with a real function. -/
theorem ParabolicHolderBound.smul {g : ℝ × E → ℝ} (hg : ParabolicHolderBound α P g U)
    (hu : ParabolicHolderBound α K u U) :
    ParabolicHolderBound α (2 * (P * K)) (fun z ↦ g z • u z) U :=
  HolderBound.bilin_of_opNorm_le_one (X := ParabolicSpace E)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le hg hu

/-- The spatial differential of the product with a function of time. -/
theorem spaceFDeriv_time_smul (p : ℝ → ℝ) (u : ℝ × E → F) :
    (spaceFDeriv fun z : ℝ × E ↦ p z.1 • u z) = fun z ↦ p z.1 • spaceFDeriv u z :=
  funext fun z ↦ congrFun (fderiv_const_smul_fun (p z.1) fun y ↦ u (z.1, y)) z.2

/-- The derivatives of the product with a function of time. -/
theorem derivatives_time_smul (hu : IsC21On u U)
    (hp : ∀ z ∈ U, HasDerivAt p (p' z.1) z.1) :
    EqOn (timeDeriv fun z ↦ p z.1 • u z) (fun z ↦ p z.1 • timeDeriv u z + p' z.1 • u z) U ∧
      (spaceFDeriv fun z : ℝ × E ↦ p z.1 • u z) = (fun z ↦ p z.1 • spaceFDeriv u z) ∧
      (spaceFDeriv (spaceFDeriv fun z : ℝ × E ↦ p z.1 • u z)) =
        fun z ↦ p z.1 • spaceFDeriv (spaceFDeriv u) z := by
  refine ⟨fun z hz ↦ ?_, spaceFDeriv_time_smul p u, by
    rw [spaceFDeriv_time_smul p u, spaceFDeriv_time_smul p (spaceFDeriv u)]⟩
  exact ((hp z hz).smul (hu.differentiableAt_time z hz).hasDerivAt).deriv

/-- **Products with functions of time** preserve the class `C^{2,1}`. -/
theorem IsC21On.time_smul (hu : IsC21On u U)
    (hp : ∀ z ∈ U, HasDerivAt p (p' z.1) z.1) (hp' : ContinuousOn (fun z : ℝ × E ↦ p' z.1) U) :
    IsC21On (fun z ↦ p z.1 • u z) U := by
  obtain ⟨h1, h2, h3⟩ := derivatives_time_smul hu hp
  have hpc : ContinuousOn (fun z : ℝ × E ↦ p z.1) U := fun z hz ↦
    ((hp z hz).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  exact
    { differentiableAt_time := fun z hz ↦
        ((hp z hz).smul (hu.differentiableAt_time z hz).hasDerivAt).differentiableAt
      differentiableAt_space := fun z hz ↦ (hu.differentiableAt_space z hz).const_smul (p z.1)
      differentiableAt_spaceFDeriv := fun z hz ↦ by
        rw [h2]
        exact (hu.differentiableAt_spaceFDeriv z hz).const_smul (p z.1)
      continuousOn := hpc.smul hu.continuousOn
      continuousOn_timeDeriv := ((hpc.smul hu.continuousOn_timeDeriv).add
        (hp'.smul hu.continuousOn)).congr h1
      continuousOn_spaceFDeriv := by
        rw [h2]
        exact hpc.smul hu.continuousOn_spaceFDeriv
      continuousOn_spaceFDeriv_two := by
        rw [h3]
        exact hpc.smul hu.continuousOn_spaceFDeriv_two }

/-- **The bounds in `C^{2+α,1+α/2}` of products with functions of time.** -/
theorem ParabolicHolderTwoBound.time_smul (hu : IsC21On u U)
    (h : ParabolicHolderTwoBound α K u U) (hp : ∀ z ∈ U, HasDerivAt p (p' z.1) z.1)
    (hpb : ParabolicHolderBound α P (fun z : ℝ × E ↦ p z.1) U)
    (hpb' : ParabolicHolderBound α P (fun z : ℝ × E ↦ p' z.1) U) :
    ParabolicHolderTwoBound α (4 * (P * K)) (fun z ↦ p z.1 • u z) U := by
  obtain ⟨h1, h2, h3⟩ := derivatives_time_smul hu hp
  have h4 : 0 ≤ P * K := mul_nonneg hpb.nonneg h.zero.nonneg
  have h5 : 2 * (P * K) ≤ 4 * (P * K) := by linarith
  refine ⟨(hpb.smul h.zero).mono Subset.rfl h5, ?_, ?_, ?_⟩
  · exact h2 ▸ (hpb.smul h.one).mono Subset.rfl h5
  · exact h3 ▸ (hpb.smul h.two).mono Subset.rfl h5
  · exact (((hpb.smul h.time).add (hpb'.smul h.zero)).mono Subset.rfl (by linarith)).congr h1

end Factors

/-! ### Extension in time -/

section Extension

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {α M T : ℝ} {f : ℝ × E → F}
  {B : Set E}

/-- The points of `[0, T] × closure B` are limits of points of `(0, T) × B`. -/
theorem mem_closure_Ioo_prod {E : Type*} [TopologicalSpace E] {T : ℝ} {B : Set E} (hT : 0 < T)
    {z : ℝ × E} (h : z.1 ∈ Icc 0 T) (h' : z.2 ∈ closure B) : z ∈ closure (Ioo 0 T ×ˢ B) := by
  rw [closure_prod_eq, closure_Ioo hT.ne]
  exact ⟨h, h'⟩

/-- The projection to a time interval does not increase the parabolic distance. -/
theorem parabolicDist_projIcc_le (hT : 0 ≤ T) (y z : ℝ × E) :
    parabolicDist ((projIcc 0 T hT y.1 : ℝ), y.2) ((projIcc 0 T hT z.1 : ℝ), z.2) ≤
      parabolicDist y z :=
  max_le_max (Real.sqrt_le_sqrt (abs_projIcc_sub_projIcc hT)) le_rfl

/-- **Extension of Hölder functions on `(0, T) × B` to all times**, with the same bound. The values
of the extension are limits of values of the function, and the values for `t ≤ 0` are the initial
values. -/
theorem ParabolicHolderBound.exists_extension_time [CompleteSpace F] (hT : 0 < T) (hα : 0 < α)
    (hf : ParabolicHolderBound α M f (Ioo 0 T ×ˢ B)) :
    ∃ g : ℝ × E → F, EqOn g f (Ioo 0 T ×ˢ B) ∧ ParabolicHolderBound α M g (univ ×ˢ B) ∧
      (∀ z ∈ univ ×ˢ B, g z ∈ closure (f '' (Ioo 0 T ×ˢ B))) ∧
      ∀ t ≤ 0, ∀ x ∈ B, Tendsto f (𝓝[Ioo 0 T ×ˢ B] (0, x)) (𝓝 (g (t, x))) := by
  obtain ⟨g, h1, h2, h3⟩ := hf.exists_extension_closure hα
  set π : ℝ × E → ℝ × E := fun z ↦ ((projIcc 0 T hT.le z.1 : ℝ), z.2) with hπ
  have h4 : ∀ z ∈ univ ×ˢ B, π z ∈ closure (Ioo 0 T ×ˢ B) := fun z hz ↦
    mem_closure_Ioo_prod hT (projIcc 0 T hT.le z.1).2 (subset_closure hz.2)
  have h5 : ∀ z ∈ Ioo 0 T ×ˢ B, π z = z := fun z hz ↦ by
    rw [hπ]
    simp only [projIcc_of_mem hT.le (Ioo_subset_Icc_self hz.1)]
  refine ⟨fun z ↦ g (π z), fun z hz ↦ ?_, ⟨h2.nonneg, fun z hz ↦ h2.norm_le (π z) (h4 z hz),
    fun y hy z hz ↦ ?_⟩, fun z hz ↦ ?_, fun t ht x hx ↦ ?_⟩
  · simp only [h5 z hz]
    exact h1 hz
  · refine (h2.norm_sub_le (π y) (h4 y hy) (π z) (h4 z hz)).trans ?_
    have h6 : parabolicDist (π y) (π z) ^ α ≤ parabolicDist y z ^ α :=
      Real.rpow_le_rpow (parabolicDist_nonneg _ _) (parabolicDist_projIcc_le hT.le y z) hα.le
    exact mul_le_mul_of_nonneg_left h6 h2.nonneg
  · have hne : (𝓝[Ioo 0 T ×ˢ B] (π z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (h4 z hz)
    have h6 : Tendsto f (𝓝[Ioo 0 T ×ˢ B] (π z)) (𝓝 (g (π z))) := h3 (π z) (h4 z hz)
    exact mem_closure_of_tendsto h6
      (eventually_mem_nhdsWithin.mono fun y hy ↦ mem_image_of_mem f hy)
  · have h6 : π (t, x) = (0, x) := by
      rw [hπ]
      simp only [projIcc_of_le_left hT.le ht]
    have h7 := h3 (π (t, x)) (h4 (t, x) ⟨mem_univ _, hx⟩)
    simp only [h6] at h7 ⊢
    exact h7

end Extension

end EllipticRegularity.Parabolic
