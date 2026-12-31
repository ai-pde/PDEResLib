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
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := by gcongr
  have h2 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, ← Real.exp_add, mul_one]
    congr 2
    ring
  have h3 := Real.one_sub_le_exp_neg (b - a)
  have h4 : Real.exp (-a) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h5 : Real.exp (-(b - a)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  rw [abs_of_nonneg (sub_nonneg.2 h1), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab), h2]
  calc _ ≤ 1 * (1 - Real.exp (-(b - a))) := by
        gcongr
    _ ≤ _ := by linarith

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
  change |p y.1 - p z.1| ≤ (2 * P + L) * parabolicDist y z ^ α
  have h2 := abs_sub_le_sq_parabolicDist y z
  have h3 := parabolicDist_nonneg y z
  set q := parabolicDist y z
  rcases le_total q 1 with hq | hq
  · have h4 : q ^ 2 ≤ q ^ α := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' h3 hq hα (by push_cast; linarith)
    calc _ ≤ L * |y.1 - z.1| := h1 _ hy.1 _ hz.1
      _ ≤ L * q ^ α := by
          gcongr
          exact h2.trans h4
      _ ≤ _ := by
          gcongr
          linarith
  · have h4 : 1 ≤ q ^ α := Real.one_le_rpow hq hα
    calc _ ≤ |p y.1| + |p z.1| := abs_sub _ _
      _ ≤ P + P := add_le_add (h0 _ hy.1) (h0 _ hz.1)
      _ ≤ (2 * P + L) * 1 := by linarith
      _ ≤ _ := by gcongr

omit [NormedSpace ℝ E] in
/-- The Hölder bound of the product with a real function. -/
theorem ParabolicHolderBound.smul {g : ℝ × E → ℝ} (hg : ParabolicHolderBound α P g U)
    (hu : ParabolicHolderBound α K u U) :
    ParabolicHolderBound α (2 * (P * K)) (fun z ↦ g z • u z) U := by
  have h1 := HolderBound.bilin (X := ParabolicSpace E) (ContinuousLinearMap.lsmul ℝ ℝ) hg hu
  have h2 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have h3 : 0 ≤ P * K := mul_nonneg (HolderBound.nonneg (X := ParabolicSpace E) hg)
    (HolderBound.nonneg (X := ParabolicSpace E) hu)
  refine HolderBound.mono (X := ParabolicSpace E) h1 Subset.rfl ?_
  rw [mul_assoc ‖_‖]
  nlinarith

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
  have h4 : 0 ≤ P * K := mul_nonneg (HolderBound.nonneg (X := ParabolicSpace E) hpb)
    (HolderBound.nonneg (X := ParabolicSpace E) h.zero)
  have h5 : 2 * (P * K) ≤ 4 * (P * K) := by linarith
  refine ⟨HolderBound.mono (X := ParabolicSpace E) (hpb.smul h.zero) Subset.rfl h5, ?_, ?_, ?_⟩
  · rw [h2]
    exact HolderBound.mono (X := ParabolicSpace E) (hpb.smul h.one) Subset.rfl h5
  · rw [h3]
    exact HolderBound.mono (X := ParabolicSpace E) (hpb.smul h.two) Subset.rfl h5
  · exact HolderBound.congr (X := ParabolicSpace E) (HolderBound.mono (X := ParabolicSpace E)
      (HolderBound.add (X := ParabolicSpace E) (hpb.smul h.time) (hpb'.smul h.zero)) Subset.rfl
      (by linarith)) h1

end Factors

/-! ### Extension in time -/

section Extension

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {α M T : ℝ} {f : ℝ × E → F}
  {B : Set E}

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
  obtain ⟨g, h1, h2, h3⟩ := HolderBound.exists_extension_closure (X := ParabolicSpace E) hf hα
  set π : ℝ × E → ℝ × E := fun z ↦ ((projIcc 0 T hT.le z.1 : ℝ), z.2) with hπ
  have h4 : ∀ z ∈ univ ×ˢ B, π z ∈ closure (Ioo 0 T ×ˢ B) := fun z hz ↦ by
    rw [closure_prod_eq, closure_Ioo hT.ne]
    exact ⟨(projIcc 0 T hT.le z.1).2, subset_closure hz.2⟩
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
