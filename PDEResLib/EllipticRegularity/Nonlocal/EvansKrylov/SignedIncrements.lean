import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.IncrementSize

/-!
# The positive and negative parts of the increments

For a solution `u` of a concave nonlocal equation, the integrals of the positive and of the negative
part of `δ(u, x, y) − δ(u, x', y)` against the kernel are comparable, up to the increments of the
functions `f_a`. The integral of the positive part over a set of displacements is the supremum over
its subsets `D` of the increments of the averages `u_D`.

## Main definitions

* `annulus`: the displacements `ρ ≤ |y| < r`.
* `signedIncrement`: the integral of the positive part over a set of displacements, against a
  weight.
* `modelWeight`: the weight `(2 − σ) |y|^{−d−σ}`.

## Main results

* `IsPointwiseConcaveSol.signedIncrement_le`: the two parts are comparable.
* `jumpAverage_sub_le_signedIncrement`, `exists_signedIncrement_le_jumpAverage_sub`,
  `jumpAverage_sub_add_compl`: the relation with the averages.
* `incrementSize_eq_add`: the size of the increment is the sum of the two parts.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), §9.
* J. Serra, *C^{σ+α} regularity for concave nonlocal fully nonlinear elliptic equations with rough
  kernels*, Calc. Var. Partial Differential Equations 54 (2015), §2.
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} {σ lam Lam F ρ r c : ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
  {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  {u : EuclideanSpace ℝ (Fin d) → ℝ} {Ω D s : Set (EuclideanSpace ℝ (Fin d))}
  {x x' : EuclideanSpace ℝ (Fin d)}

/-- The displacements `y` with `ρ ≤ |y| < r`. -/
def annulus (d : ℕ) (ρ r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := (ball 0 ρ)ᶜ ∩ ball 0 r

/-- Annuli are measurable. -/
theorem measurableSet_annulus (ρ r : ℝ) : MeasurableSet (annulus d ρ r) :=
  measurableSet_ball.compl.inter measurableSet_ball

/-- The integral `∫_s (δ(u, x, y) − δ(u, x', y))⁺ w(y) dy` of the positive part of the increment of
the second differences against a weight. -/
def signedIncrement (w : EuclideanSpace ℝ (Fin d) → ℝ) (s : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in s, max (secondDiff u x y - secondDiff u x' y) 0 * w y

/-- The weight `(2 − σ) |y|^{−d−σ}`. -/
def modelWeight (d : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ := (2 - σ) * nlKernel d σ y

/-- The model weight is a weight of order `σ`. -/
theorem isJumpWeight_modelWeight (hσ : σ ≤ 2) : IsJumpWeight σ (2 - σ) (modelWeight d σ) where
  measurable := (measurable_nlKernel σ).const_mul _
  nonneg y := mul_nonneg (by linarith) (nlKernel_nonneg σ y)
  le _ := le_rfl

/-- The positive parts of the increments are integrable against the kernel. -/
theorem integrable_posPart_secondDiff_sub (hu : Continuous u)
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y) :
    Integrable fun y ↦ max (secondDiff u x y - secondDiff u x' y) 0 * nlKernel d σ y := by
  refine (integrable_abs_secondDiff_sub hx hx').mono' ?_ (.of_forall fun y ↦ ?_)
  · have h := fun x ↦ (continuous_secondDiff hu).comp (Continuous.prodMk_right x)
    exact ((((h x).sub (h x')).max continuous_const).measurable.mul
      (measurable_nlKernel σ)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (nlKernel_nonneg σ y))]
    exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (nlKernel_nonneg σ y)

/-- The positive parts of the increments are integrable against weights. -/
theorem IsJumpWeight.integrable_posPart (hw : IsJumpWeight σ c w) (hu : Continuous u)
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y) :
    Integrable fun y ↦ max (secondDiff u x y - secondDiff u x' y) 0 * w y := by
  have h := fun x ↦ (continuous_secondDiff hu).comp (Continuous.prodMk_right x)
  exact hw.integrable_mul (integrable_posPart_secondDiff_sub hu hx hx')
    (((h x).sub (h x')).max continuous_const).aestronglyMeasurable

/-- The integrals of the positive part are nonnegative. -/
theorem signedIncrement_nonneg (hw : IsJumpWeight σ c w) (s : Set E) (u : E → ℝ) (x x' : E) :
    0 ≤ signedIncrement w s u x x' :=
  integral_nonneg fun y ↦ mul_nonneg (le_max_right _ _) (hw.nonneg y)

/-- The integral of the absolute value is the sum of the integrals of the two parts. -/
theorem setIntegral_abs_eq_signedIncrement_add (hσ : σ ≤ 2) (hu : Continuous u)
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y) (s : Set E) :
    (2 - σ) * ∫ y in s, |secondDiff u x y - secondDiff u x' y| * nlKernel d σ y =
      signedIncrement (modelWeight d σ) s u x x' + signedIncrement (modelWeight d σ) s u x' x := by
  have hw := isJumpWeight_modelWeight (d := d) hσ
  rw [signedIncrement, signedIncrement, ← integral_const_mul,
    ← integral_add (hw.integrable_posPart hu hx hx').integrableOn
      (hw.integrable_posPart hu hx' hx).integrableOn]
  congr 1
  funext y
  rw [← add_mul, modelWeight, mul_left_comm]
  congr 1
  rcases le_total (secondDiff u x y) (secondDiff u x' y) with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- Splitting an integral over a ball into a smaller ball and an annulus. -/
theorem setIntegral_ball_eq_add_annulus {h : E → ℝ} (hh : Integrable h) (hρr : ρ ≤ r) :
    ∫ y in ball (0 : E) r, h y = (∫ y in ball (0 : E) ρ, h y) + ∫ y in annulus d ρ r, h y := by
  have hU : ball (0 : E) ρ ∪ annulus d ρ r = ball 0 r := by
    ext y
    simp only [annulus, mem_union, mem_inter_iff, mem_compl_iff]
    refine ⟨fun h1 ↦ h1.elim (fun h2 ↦ ball_subset_ball hρr h2) fun h2 ↦ h2.2, fun h1 ↦ ?_⟩
    by_cases h2 : y ∈ ball (0 : E) ρ
    · exact Or.inl h2
    · exact Or.inr ⟨h2, h1⟩
  have hdisj : Disjoint (ball (0 : E) ρ) (annulus d ρ r) :=
    Set.disjoint_left.2 fun y hy hy' ↦ (show y ∉ ball (0 : E) ρ from hy'.1) hy
  rw [← setIntegral_union hdisj (measurableSet_annulus ρ r) hh.integrableOn hh.integrableOn, hU]

/-- Splitting the integral of the positive part into small and large displacements. -/
theorem signedIncrement_univ_eq (hw : IsJumpWeight σ c w) (hu : Continuous u)
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y) (r : ℝ) :
    signedIncrement w univ u x x' =
      signedIncrement w (ball 0 r) u x x' + signedIncrement w (ball 0 r)ᶜ u x x' := by
  simp only [signedIncrement, setIntegral_univ]
  exact (integral_add_compl measurableSet_ball (hw.integrable_posPart hu hx hx')).symm

/-- The size of the increment is the sum of the integrals of the two parts. -/
theorem incrementSize_eq_add (hσ : σ ≤ 2) (hu : Continuous u)
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y) :
    incrementSize σ u x x' = signedIncrement (modelWeight d σ) univ u x x' +
      signedIncrement (modelWeight d σ) univ u x' x := by
  rw [← setIntegral_abs_eq_signedIncrement_add hσ hu hx hx', setIntegral_univ, incrementSize]

/-- **The two parts are comparable** for solutions of concave nonlocal equations:
`λ ∫ (δ(u, x, ·) − δ(u, x', ·))⁺ ≤ Λ ∫ (δ(u, x, ·) − δ(u, x', ·))⁻ + sup_a |f_a(x) − f_a(x')|`. -/
theorem IsPointwiseConcaveSol.signedIncrement_le (hσ : σ ≤ 2) (hl : 0 ≤ lam) (hlL : lam ≤ Lam)
    (hk : ∀ a, IsJumpKernel σ lam Lam (k a)) (hsol : IsPointwiseConcaveSol σ k f Ω u)
    (hu : Continuous u) (hx : x ∈ Ω) (hx' : x' ∈ Ω) {b : ℝ} (hf : ∀ a, |f a x - f a x'| ≤ b) :
    lam * signedIncrement (modelWeight d σ) univ u x x' ≤
      Lam * signedIncrement (modelWeight d σ) univ u x' x + b := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨a, ha⟩ := hsol.exists_le x hx ε hε
  have ha' := hsol.nonneg x' hx' a
  have h1 := hsol.integrable x hx
  have h2 := hsol.integrable x' hx'
  have hm := fun x ↦ aestronglyMeasurable_secondDiff (d := d) hu.aestronglyMeasurable x
  have hik := fun x hx ↦ integrable_mul_of_abs_le_kernel (hsol.integrable x hx) (hm x)
    (hk a).measurable ((hk a).abs_le hσ hl)
  have hG : Integrable fun y ↦ (secondDiff u x' y - secondDiff u x y) * nlKernel d σ y :=
    (h2.sub h1).congr (.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
  have hGk : Integrable fun y ↦ (secondDiff u x' y - secondDiff u x y) * k a y :=
    ((hik x' hx').sub (hik x hx)).congr (.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
  have h3 := integral_mul_le_pucciPlusFn hl hlL hG ((hm x').sub (hm x)) hGk (hk a).lower
    (hk a).upper
  have h4 : ∫ y, (secondDiff u x' y - secondDiff u x y) * k a y =
      (∫ y, secondDiff u x' y * k a y) - ∫ y, secondDiff u x y * k a y := by
    rw [← integral_sub (hik x' hx') (hik x hx)]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  have h5 : (2 - σ) * ∫ y, pucciPlusFn lam Lam (secondDiff u x' y - secondDiff u x y) *
      nlKernel d σ y = Lam * signedIncrement (modelWeight d σ) univ u x' x -
        lam * signedIncrement (modelWeight d σ) univ u x x' := by
    have h7 := integral_sub ((integrable_posPart_secondDiff_sub hu h2 h1).const_mul Lam)
      ((integrable_posPart_secondDiff_sub hu h1 h2).const_mul lam)
    rw [integral_const_mul, integral_const_mul] at h7
    simp only [signedIncrement, setIntegral_univ, modelWeight, mul_left_comm _ (2 - σ),
      integral_const_mul]
    rw [← mul_sub, ← h7]
    congr 2
    funext y
    rw [pucciPlusFn, neg_sub]
    ring
  have h6 := abs_le.1 (hf a)
  rw [h4, h5] at h3
  linarith [h6.1, h6.2]

/-- The increments of the averages are integrals of the increments. -/
theorem jumpAverage_sub (hw : IsJumpWeight σ c w) (hu : Continuous u)
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y) (D : Set E) :
    Integrable (fun y ↦ (secondDiff u x y - secondDiff u x' y) * w y) ∧
      jumpAverage w D u x - jumpAverage w D u x' =
        ∫ y in D, (secondDiff u x y - secondDiff u x' y) * w y := by
  have hm := fun x ↦ aestronglyMeasurable_secondDiff (d := d) hu.aestronglyMeasurable x
  have h1 := hw.integrable_mul hx (hm x)
  have h2 := hw.integrable_mul hx' (hm x')
  refine ⟨(h1.sub h2).congr (.of_forall fun y ↦ by simp only [Pi.sub_apply, sub_mul]), ?_⟩
  rw [jumpAverage, jumpAverage, ← integral_sub h1.integrableOn h2.integrableOn]
  simp only [sub_mul]

/-- **Increments of averages** are at most the integral of the positive part. -/
theorem jumpAverage_sub_le_signedIncrement (hw : IsJumpWeight σ c w) (hu : Continuous u)
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y) (hDs : D ⊆ s) :
    jumpAverage w D u x - jumpAverage w D u x' ≤ signedIncrement w s u x x' := by
  have hp := hw.integrable_posPart hu hx hx'
  rw [(jumpAverage_sub hw hu hx hx' _).2]
  refine (integral_mono (jumpAverage_sub hw hu hx hx' D).1.integrableOn hp.integrableOn
    fun y ↦ ?_).trans (setIntegral_mono_set hp.integrableOn (.of_forall fun y ↦
      mul_nonneg (le_max_right _ _) (hw.nonneg y)) (.of_forall hDs))
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.nonneg y)

/-- **The integral of the positive part is attained** by the average over the displacements where
the increment is positive. -/
theorem exists_signedIncrement_le_jumpAverage_sub (hw : IsJumpWeight σ c w) (hu : Continuous u)
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y) (hs : MeasurableSet s) :
    ∃ D ⊆ s, MeasurableSet D ∧
      signedIncrement w s u x x' ≤ jumpAverage w D u x - jumpAverage w D u x' := by
  have h := fun x ↦ (continuous_secondDiff hu).comp (Continuous.prodMk_right x)
  set B : Set E := {y | 0 < secondDiff u x y - secondDiff u x' y}
  have hB : MeasurableSet B := measurableSet_lt measurable_const ((h x).sub (h x')).measurable
  refine ⟨s ∩ B, inter_subset_left, hs.inter hB, le_of_eq ?_⟩
  rw [(jumpAverage_sub hw hu hx hx' _).2, signedIncrement, ← setIntegral_indicator hB]
  congr 1
  funext y
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy, max_eq_left (le_of_lt hy)]
  · rw [indicator_of_notMem hy, max_eq_right (not_lt.1 hy), zero_mul]

/-- The averages over `D` and over its complement in `s` add up to the difference of the two
parts. -/
theorem jumpAverage_sub_add_compl (hw : IsJumpWeight σ c w) (hu : Continuous u)
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y) (hDs : D ⊆ s)
    (hD : MeasurableSet D) :
    (jumpAverage w (s \ D) u x - jumpAverage w (s \ D) u x') +
      (jumpAverage w D u x - jumpAverage w D u x') =
        signedIncrement w s u x x' - signedIncrement w s u x' x := by
  have hi := (jumpAverage_sub hw hu hx hx' D).1
  have h1 := hw.integrable_posPart hu hx hx'
  have h2 := hw.integrable_posPart hu hx' hx
  have h3 := setIntegral_union (disjoint_sdiff_left (s := D) (t := s)) hD
    hi.integrableOn hi.integrableOn
  rw [sdiff_union_of_subset hDs] at h3
  rw [(jumpAverage_sub hw hu hx hx' _).2, (jumpAverage_sub hw hu hx hx' _).2, ← h3,
    signedIncrement, signedIncrement, ← integral_sub h1.integrableOn h2.integrableOn]
  congr 1
  funext y
  rw [← sub_mul]
  congr 1
  rcases le_total (secondDiff u x y) (secondDiff u x' y) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

end EllipticRegularity
