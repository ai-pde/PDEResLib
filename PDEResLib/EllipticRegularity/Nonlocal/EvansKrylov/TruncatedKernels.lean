import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.PointwiseSolutions
import PDEResLib.EllipticRegularity.Nonlocal.Schauder.LinearViscosity

/-!
# Kernels which are regular near the origin

The kernels `k_i` of a concave nonlocal operator are replaced near the origin by the kernel
`(2 − σ) λ |y|^{−d−σ}` of the fractional Laplacian. The operators then differ from each other only
by integrals over large jumps, which can be moved to the right-hand side: a viscosity solution of
the new concave equation is a viscosity solution of the fractional Laplace equation with a Hölder
continuous right-hand side.

## Main results

* `truncatedKernel`: the kernels.
* `isNonlocalViscSol_of_truncatedKernel`: the linear equation.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), Lemma 2.1 (the modified kernels).
* J. Serra, *C^{σ+α} regularity for concave nonlocal fully nonlinear elliptic equations with rough
  kernels*, Calc. Var. Partial Differential Equations 54 (2015), §4.
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} {σ lam Lam F A B α ε : ℝ} {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  {v : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- **The kernel `k`, replaced in `B_ε` by the kernel of the fractional Laplacian.** -/
def truncatedKernel (σ lam ε : ℝ) (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖y‖ < ε then (2 - σ) * lam * nlKernel d σ y else k y

/-- The kernels which are regular near the origin belong to the same class. -/
theorem IsJumpKernel.truncatedKernel {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k) (hσ : σ ≤ 2)
    (hlL : lam ≤ Lam) (ε : ℝ) : IsJumpKernel σ lam Lam (truncatedKernel σ lam ε k) where
  measurable := Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    ((measurable_nlKernel σ).const_mul _) hk.measurable
  lower y := by
    unfold EllipticRegularity.truncatedKernel
    split_ifs
    exacts [le_rfl, hk.lower y]
  upper y := by
    unfold EllipticRegularity.truncatedKernel
    split_ifs
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlL (by linarith))
        (nlKernel_nonneg σ y)
    · exact hk.upper y

/-- The part of the kernel which belongs to large jumps. -/
def farKernel (σ lam ε : ℝ) (k : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  if ‖y‖ < ε then 0 else k y - (2 - σ) * lam * nlKernel d σ y

/-- The far part of the kernel is measurable. -/
theorem IsJumpKernel.measurable_farKernel {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k) (ε : ℝ) :
    Measurable (farKernel σ lam ε k) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_const
    (hk.measurable.sub ((measurable_nlKernel σ).const_mul _))

/-- The bounds of the far part of the kernel. -/
theorem IsJumpKernel.abs_farKernel_le {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k) (hσ : σ ≤ 2)
    (hl : 0 ≤ lam) (ε : ℝ) (y : E) :
    |farKernel σ lam ε k y| ≤ (2 - σ) * Lam * (ball (0 : E) ε)ᶜ.indicator (nlKernel d σ) y := by
  unfold farKernel
  split_ifs with h
  · rw [indicator_of_notMem (by simpa using h)]
    simp
  · rw [indicator_of_mem (by simpa using h), abs_of_nonneg (sub_nonneg.2 (hk.lower y))]
    have : 0 ≤ (2 - σ) * lam * nlKernel d σ y :=
      mul_nonneg (mul_nonneg (by linarith) hl) (nlKernel_nonneg σ y)
    linarith [hk.upper y]

/-- The total mass of the far parts of the kernels, up to the factor `(2 − σ) Λ`. -/
def farKernelMass (d : ℕ) (σ ε : ℝ) : ℝ :=
  ∫ y in (ball (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ, nlKernel d σ y

/-- Bounded functions are integrable against the far parts of the kernels. -/
theorem IsJumpKernel.integrable_mul_farKernel {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k)
    (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ ≤ 2) (hl : 0 ≤ lam) (hε : 0 < ε) {h : E → ℝ}
    (hm : AEStronglyMeasurable h volume) (hh : ∀ y, |h y| ≤ B) :
    (Integrable fun y ↦ h y * farKernel σ lam ε k y) ∧
      |∫ y, h y * farKernel σ lam ε k y| ≤ (2 - σ) * Lam * farKernelMass d σ ε * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hh 0)
  have h1 : Integrable ((ball (0 : E) ε)ᶜ.indicator (nlKernel d σ)) :=
    (integrable_indicator_iff measurableSet_ball.compl).2
      (integrableOn_nlKernel_of_subset_compl_ball hd hσ0 hε subset_rfl)
  have h2 := (h1.const_mul ((2 - σ) * Lam)).const_mul B
  have h3 : ∀ y, ‖h y * farKernel σ lam ε k y‖ ≤
      B * ((2 - σ) * Lam * (ball (0 : E) ε)ᶜ.indicator (nlKernel d σ) y) := fun y ↦ by
    rw [norm_mul]
    exact mul_le_mul (hh y) (hk.abs_farKernel_le hσ hl ε y) (norm_nonneg _) hB
  refine ⟨h2.mono' (hm.mul (hk.measurable_farKernel ε).aestronglyMeasurable) (.of_forall h3),
    (norm_integral_le_of_norm_le h2 (.of_forall h3)).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_const_mul, integral_indicator measurableSet_ball.compl,
    farKernelMass]
  ring

/-- **The right-hand side of the linear equation**: the large jumps and the functions `f_i`. -/
def farSource (σ lam ε : ℝ) (k f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -⨅ i, ((∫ y, secondDiff v x y * farKernel σ lam ε (k i) y) + f i x)

/-- **The right-hand side is Hölder continuous**, with the exponent of the function `v`. -/
theorem abs_farSource_sub_le [Nonempty ι] (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ ≤ 2) (hl : 0 ≤ lam)
    (hε : 0 < ε) (hk : ∀ i, IsJumpKernel σ lam Lam (k i)) (hv : Continuous v)
    (hvA : ∀ x, |v x| ≤ A) (hvB : ∀ x y, |v x - v y| ≤ B * ‖x - y‖ ^ α) {x x' : E}
    (hf : ∀ i, |f i x - f i x'| ≤ F * ‖x - x'‖ ^ α) :
    |farSource σ lam ε k f v x - farSource σ lam ε k f v x'| ≤
      ((2 - σ) * Lam * farKernelMass d σ ε * (4 * B) + F) * ‖x - x'‖ ^ α := by
  unfold farSource
  rw [neg_sub_neg, abs_sub_comm]
  refine abs_iInf_sub_iInf_le fun i ↦ ?_
  have hm := fun x ↦ aestronglyMeasurable_secondDiff hv.aestronglyMeasurable x
  have h1 := ((hk i).integrable_mul_farKernel hd hσ0 hσ hl hε (hm x)
    (abs_secondDiff_le_four_mul hvA x)).1
  have h2 := ((hk i).integrable_mul_farKernel hd hσ0 hσ hl hε (hm x')
    (abs_secondDiff_le_four_mul hvA x')).1
  have h3 : ∀ y, |secondDiff v x y - secondDiff v x' y| ≤ 4 * B * ‖x - x'‖ ^ α := fun y ↦ by
    have g1 := hvB (x + y) (x' + y)
    have g2 := hvB (x - y) (x' - y)
    have g3 := hvB x x'
    rw [add_sub_add_right_eq_sub] at g1
    rw [sub_sub_sub_cancel_right] at g2
    rw [abs_le] at g1 g2 g3 ⊢
    simp only [secondDiff]
    constructor <;> linarith
  have h4 := ((hk i).integrable_mul_farKernel hd hσ0 hσ hl hε ((hm x).sub (hm x')) h3).2
  have h5 : ∫ y, (secondDiff v x y - secondDiff v x' y) * farKernel σ lam ε (k i) y =
      (∫ y, secondDiff v x y * farKernel σ lam ε (k i) y) -
        ∫ y, secondDiff v x' y * farKernel σ lam ε (k i) y := by
    rw [← integral_sub h1 h2]
    simp only [sub_mul]
  simp only [Pi.sub_apply, h5] at h4
  have h6 := hf i
  rw [abs_le] at h4 h6 ⊢
  constructor <;> linarith

open Classical in
/-- **The value of the truncated concave operator** at a function which agrees with `v` away from a
small ball around `x`. -/
private theorem concaveNonlocal_truncatedKernel [Nonempty ι] (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hε : 0 < ε) (hk : ∀ i, IsJumpKernel σ lam Lam (k i)) (hv : Continuous v)
    (hvA : ∀ x, |v x| ≤ A) {x : E} (hb : BddBelow (range fun i ↦ f i x)) {T : E → ℝ}
    (hT : IsNonlocalAdmissible σ T x)
    (hTv : ∀ y : E, ε ≤ ‖y‖ → secondDiff T x y = secondDiff v x y) :
    concaveNonlocal (fun i ↦ truncatedKernel σ lam ε (k i)) f T x =
      nonlocalPucciPlus σ lam lam T x - farSource σ lam ε k f v x := by
  have hTi := hT.integrable hd hσ0 hσ
  have hf := fun i ↦ (hk i).integrable_mul_farKernel hd hσ0 hσ.le hl hε
    (aestronglyMeasurable_secondDiff hv.aestronglyMeasurable x) (abs_secondDiff_le_four_mul hvA x)
  have h1 : ∀ i, ∫ y, secondDiff T x y * truncatedKernel σ lam ε (k i) y =
      nonlocalPucciPlus σ lam lam T x + ∫ y, secondDiff v x y * farKernel σ lam ε (k i) y :=
    fun i ↦ by
      rw [nonlocalPucciPlus_eq, ← integral_const_mul, ← integral_add ?_ (hf i).1]
      · refine integral_congr_ae (.of_forall fun y ↦ ?_)
        have g1 : pucciPlusFn lam lam (secondDiff T x y) = lam * secondDiff T x y := by
          rw [pucciPlusFn, ← mul_sub]
          congr 1
          exact max_zero_sub_eq_self _
        simp only [g1, truncatedKernel, farKernel]
        split_ifs with h
        · ring
        · rw [hTv y (not_lt.1 h)]
          ring
      · refine (hTi.const_mul ((2 - σ) * lam)).congr (.of_forall fun y ↦ ?_)
        have g1 : pucciPlusFn lam lam (secondDiff T x y) = lam * secondDiff T x y := by
          rw [pucciPlusFn, ← mul_sub]
          congr 1
          exact max_zero_sub_eq_self _
        simp only [g1]
        ring
  have hbdd : BddBelow (range fun i ↦
      (∫ y, secondDiff v x y * farKernel σ lam ε (k i) y) + f i x) := by
    obtain ⟨b, hb⟩ := hb
    refine ⟨-((2 - σ) * Lam * farKernelMass d σ ε * (4 * A)) + b, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact add_le_add (abs_le.1 (hf i).2).1 (hb (mem_range_self i))
  simp only [concaveNonlocal, h1, farSource, sub_neg_eq_add, add_assoc]
  exact (OrderIso.addLeft (nonlocalPucciPlus σ lam lam T x)).map_ciInf hbdd |>.symm

/-- **The linear equation for the truncated problem**: viscosity solutions of the concave equation
with the kernels `truncatedKernel` solve the fractional Laplace equation. -/
theorem isNonlocalViscSol_of_truncatedKernel [Nonempty ι] (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hε : 0 < ε) (hk : ∀ i, IsJumpKernel σ lam Lam (k i)) (hv : Continuous v)
    (hvA : ∀ x, |v x| ≤ A) (hb : ∀ x ∈ Ω, BddBelow (range fun i ↦ f i x))
    (hsol : IsNonlocalViscSol σ (concaveNonlocal (fun i ↦ truncatedKernel σ lam ε (k i)) f)
      (fun _ ↦ 0) Ω v) :
    IsNonlocalViscSol σ (nonlocalPucciPlus σ lam lam) (farSource σ lam ε k f v) Ω v := by
  classical
  have hvw := hsol.1.1
  -- the test functions in small neighbourhoods
  have key : ∀ x ∈ Ω, ∀ N : Set E, IsOpen N → x ∈ N → N ⊆ ball x ε → ∀ φ : E → ℝ,
      ContDiffOn ℝ 2 φ N → (∃ M, ∀ y ∈ N, |φ y| ≤ M) → φ x = v x →
      concaveNonlocal (fun i ↦ truncatedKernel σ lam ε (k i)) f (N.piecewise φ v) x =
        nonlocalPucciPlus σ lam lam (N.piecewise φ v) x - farSource σ lam ε k f v x := by
    intro x hx N hN hxN hNε φ hφ hM hφx
    refine concaveNonlocal_truncatedKernel hd hσ0 hσ hl hε hk hv hvA (hb x hx)
      (isNonlocalAdmissible_piecewise hσ0 hvw hN hxN hφ hM) fun y hy ↦ ?_
    have m1 : x + y ∉ N := fun h ↦ by
      have := hNε h
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left] at this
      linarith
    have m2 : x - y ∉ N := fun h ↦ by
      have := hNε h
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] at this
      linarith
    simp only [secondDiff, piecewise_eq_of_notMem _ _ _ m1, piecewise_eq_of_notMem _ _ _ m2,
      piecewise_eq_of_mem _ _ _ hxN, hφx]
  have hell := isNonlocalElliptic_nonlocalPucciPlus (d := d) hd hσ0 hσ hl le_rfl Ω
  have hmono : ∀ x ∈ Ω, ∀ T T' : E → ℝ, IsNonlocalAdmissible σ T x → IsNonlocalAdmissible σ T' x →
      (∀ y, T y ≤ T' y) → T x = T' x →
      nonlocalPucciPlus σ lam lam T x ≤ nonlocalPucciPlus σ lam lam T' x := by
    intro x hx T T' hT hT' hle hxx
    have h1 := hell x hx T T' hT hT'
    have h2 := nonlocalPucciPlus_le_of_secondDiff_le (S := ∅) (m := 0) hd hσ0 hσ hl le_rfl
      (hT.sub hT') .empty integrableOn_empty (fun y ↦ by
        simp only [secondDiff]
        linarith [hle (x + y), hle (x - y)]) (by simp)
    rw [setIntegral_empty, mul_zero, neg_zero] at h2
    linarith
  refine ⟨⟨hvw, hsol.1.2.1, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦ ?_⟩,
    ⟨hvw, hsol.2.2.1, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦ ?_⟩⟩
  all_goals
    obtain ⟨N', hN', hxN', hN'N, hN'ε⟩ :
        ∃ N' : Set E, IsOpen N' ∧ x ∈ N' ∧ N' ⊆ N ∧ N' ⊆ ball x ε :=
      ⟨N ∩ ball x ε, hN.inter isOpen_ball, ⟨hxN, mem_ball_self hε⟩, inter_subset_left,
        inter_subset_right⟩
    have hφ' := hφ.mono hN'N
    have hM' : ∃ M, ∀ y ∈ N', |φ y| ≤ M := hM.imp fun M h y hy ↦ h y (hN'N hy)
    have hT := isNonlocalAdmissible_piecewise hσ0 hvw hN hxN hφ hM
    have hT' := isNonlocalAdmissible_piecewise hσ0 hvw hN' hxN' hφ' hM'
    have h1 := key x hx N' hN' hxN' hN'ε φ hφ' hM' hφx
    have hxx : N'.piecewise φ v x = N.piecewise φ v x := by simp [hxN, hxN']
  · have h2 := hsol.1.2.2 x hx N' hN' hxN' (hN'N.trans hNΩ) φ hφ' hM' hφx fun y hy ↦ hle y (hN'N hy)
    have h3 := hmono x hx _ _ hT' hT (fun y ↦ by
      by_cases hy' : y ∈ N'
      · simp [hy', hN'N hy']
      · by_cases hy : y ∈ N
        · simpa [hy, hy'] using hle y hy
        · simp [hy, hy']) hxx
    linarith
  · have h2 := hsol.2.2.2 x hx N' hN' hxN' (hN'N.trans hNΩ) φ hφ' hM' hφx fun y hy ↦ hle y (hN'N hy)
    have h3 := hmono x hx _ _ hT hT' (fun y ↦ by
      by_cases hy' : y ∈ N'
      · simp [hy', hN'N hy']
      · by_cases hy : y ∈ N
        · simpa [hy, hy'] using hle y hy
        · simp [hy, hy']) hxx.symm
    linarith

end EllipticRegularity
