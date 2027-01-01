import PDEResLib.EllipticRegularity.Nonlocal.Schauder.LinearEstimate

/-!
# Averages of second differences and concave nonlocal equations

Pointwise solutions of `inf_a (∫ δ(u, x, y) k_a(y) dy + f_a(x)) = 0`, and the averages
`∫_D δ(u, x, y) w(y) dy` of their second differences over sets `D` of displacements away from the
origin, for weights `0 ≤ w ≤ c |y|^{−d−σ}`. The equation is concave in `u`, so these averages are
subsolutions of the extremal inequality `𝓜⁺ ≥ −C F`, where `F` bounds the second differences of the
functions `f_a`.

## Main definitions

* `IsJumpKernel`: kernels comparable to `(2 − σ) |y|^{−d−σ}`, without regularity.
* `IsPointwiseConcaveSol`: pointwise solutions, the integrals converging absolutely.
* `IsJumpWeight`: weights `0 ≤ w ≤ c |y|^{−d−σ}`.
* `jumpAverage`: the average of the second differences over a set of displacements.

## Main results

* `integral_secondDiff_jumpAverage`: the operators commute with the averages.
* `IsPointwiseConcaveSol.le_nonlocalPucciPlus_jumpAverage`: the averages are subsolutions.
* `IsPointwiseConcaveSol.isNonlocalPucciSub_jumpAverage`: the same in the viscosity sense.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), §3 (averages of subsolutions).
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} {σ lam Lam F ρ A S c : ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
  {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω D : Set (EuclideanSpace ℝ (Fin d))}

/-- **Kernels of translation invariant operators of order `σ`**: measurable, and comparable to
`(2 − σ) |y|^{−d−σ}`. -/
structure IsJumpKernel (σ lam Lam : ℝ) (k : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Measurability. -/
  measurable : Measurable k
  /-- The lower bound. -/
  lower : ∀ y, (2 - σ) * lam * nlKernel d σ y ≤ k y
  /-- The upper bound. -/
  upper : ∀ y, k y ≤ (2 - σ) * Lam * nlKernel d σ y

/-- Jump kernels are bounded by the model kernel. -/
theorem IsJumpKernel.abs_le {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k) (hσ : σ ≤ 2)
    (hl : 0 ≤ lam) (y : E) : |k y| ≤ (2 - σ) * Lam * nlKernel d σ y := by
  have h1 : 0 ≤ (2 - σ) * lam * nlKernel d σ y :=
    mul_nonneg (mul_nonneg (by linarith) hl) (nlKernel_nonneg σ y)
  rw [abs_of_nonneg (h1.trans (hk.lower y))]
  exact hk.upper y

/-- **Pointwise solutions of the concave equation** `inf_a (∫ δ(u, x, y) k_a(y) dy + f_a(x)) = 0`
in `Ω`: the integrals converge absolutely. -/
structure IsPointwiseConcaveSol (σ : ℝ) (k f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Absolute convergence. -/
  integrable : ∀ x ∈ Ω, Integrable fun y ↦ secondDiff u x y * nlKernel d σ y
  /-- Every operator is nonnegative. -/
  nonneg : ∀ x ∈ Ω, ∀ a, 0 ≤ (∫ y, secondDiff u x y * k a y) + f a x
  /-- The infimum is zero. -/
  exists_le : ∀ x ∈ Ω, ∀ ε : ℝ, 0 < ε → ∃ a, (∫ y, secondDiff u x y * k a y) + f a x ≤ ε

/-- **Weights of averages of second differences**: measurable, nonnegative, and at most
`c |y|^{−d−σ}`. -/
structure IsJumpWeight (σ c : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Measurability. -/
  measurable : Measurable w
  /-- Nonnegativity. -/
  nonneg : ∀ y, 0 ≤ w y
  /-- The upper bound. -/
  le : ∀ y, w y ≤ c * nlKernel d σ y

/-- Functions which are integrable against the kernel are integrable against the weights. -/
theorem IsJumpWeight.integrable_mul (hw : IsJumpWeight σ c w) {g : E → ℝ}
    (hg : Integrable fun y ↦ g y * nlKernel d σ y) (hgm : AEStronglyMeasurable g volume) :
    Integrable fun y ↦ g y * w y :=
  integrable_mul_of_abs_le_kernel hg hgm hw.measurable fun y ↦ by
    rw [abs_of_nonneg (hw.nonneg y)]
    exact hw.le y

/-- The average `∫_D δ(u, x, y) w(y) dy` of the second differences over a set `D` of
displacements. -/
def jumpAverage (w : EuclideanSpace ℝ (Fin d) → ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in D, secondDiff u x y * w y

/-- The kernel is integrable on sets of displacements away from the origin. -/
theorem integrableOn_nlKernel_of_subset_compl_ball (hd : 0 < d) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hD : D ⊆ (ball 0 ρ)ᶜ) : IntegrableOn (nlKernel d σ) D :=
  (integrableOn_compl_ball_kernel hd hσ hρ).mono_set hD

/-- The weights are integrable on sets of displacements away from the origin. -/
theorem IsJumpWeight.integrableOn (hw : IsJumpWeight σ c w) (hd : 0 < d) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hD : D ⊆ (ball 0 ρ)ᶜ) : IntegrableOn w D :=
  ((integrableOn_nlKernel_of_subset_compl_ball hd hσ hρ hD).const_mul c).mono'
    hw.measurable.aestronglyMeasurable (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hw.nonneg y)]
      exact hw.le y)

/-- Second differences of a bounded function are bounded. -/
theorem abs_secondDiff_le_four_mul (hu : ∀ x, |u x| ≤ A) (x y : E) :
    |secondDiff u x y| ≤ 4 * A := by
  have h1 := abs_le.1 (hu (x + y))
  have h2 := abs_le.1 (hu (x - y))
  have h3 := abs_le.1 (hu x)
  rw [secondDiff, abs_le]
  constructor <;> linarith

/-- Second differences of continuous functions are jointly continuous. -/
theorem continuous_secondDiff (hu : Continuous u) :
    Continuous fun p : E × E ↦ secondDiff u p.1 p.2 := by
  unfold secondDiff
  fun_prop

/-- The integrals defining the averages converge. -/
theorem integrableOn_secondDiff_mul (hw : IsJumpWeight σ c w) (hd : 0 < d) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hD : D ⊆ (ball 0 ρ)ᶜ) (hu : Continuous u) (huA : ∀ x, |u x| ≤ A) (x : E) :
    IntegrableOn (fun y ↦ secondDiff u x y * w y) D := by
  refine ((hw.integrableOn hd hσ hρ hD).const_mul (4 * A)).mono'
    (((continuous_secondDiff hu).comp (Continuous.prodMk_right x)).measurable.mul
      hw.measurable).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg y)]
  exact mul_le_mul_of_nonneg_right (abs_secondDiff_le_four_mul huA x y) (hw.nonneg y)

/-- The averages of a bounded function are bounded. -/
theorem abs_jumpAverage_le (hw : IsJumpWeight σ c w) (hd : 0 < d) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hD : D ⊆ (ball 0 ρ)ᶜ) (huA : ∀ x, |u x| ≤ A) (x : E) :
    |jumpAverage w D u x| ≤ 4 * A * ∫ y in D, w y := by
  rw [jumpAverage, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hw.integrableOn hd hσ hρ hD).const_mul _)
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg y)]
  exact mul_le_mul_of_nonneg_right (abs_secondDiff_le_four_mul huA x y) (hw.nonneg y)

/-- The averages of a bounded continuous function are continuous. -/
theorem continuous_jumpAverage (hw : IsJumpWeight σ c w) (hd : 0 < d) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hD : D ⊆ (ball 0 ρ)ᶜ) (hu : Continuous u) (huA : ∀ x, |u x| ≤ A) :
    Continuous (jumpAverage w D u) := by
  refine continuous_of_dominated (bound := fun y ↦ 4 * A * w y)
    (fun x ↦ (integrableOn_secondDiff_mul hw hd hσ hρ hD hu huA x).aestronglyMeasurable)
    (fun x ↦ .of_forall fun y ↦ ?_) ((hw.integrableOn hd hσ hρ hD).const_mul _)
    (.of_forall fun y ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg y)]
    exact mul_le_mul_of_nonneg_right (abs_secondDiff_le_four_mul huA x y) (hw.nonneg y)
  · exact ((continuous_secondDiff hu).comp (Continuous.prodMk_left y)).mul continuous_const

/-- **The second differences of the averages** are averages of second differences. -/
theorem secondDiff_jumpAverage (hw : IsJumpWeight σ c w) (hd : 0 < d) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hD : D ⊆ (ball 0 ρ)ᶜ) (hu : Continuous u) (huA : ∀ x, |u x| ≤ A) (x z : E) :
    secondDiff (jumpAverage w D u) x z = ∫ y in D,
      (secondDiff u (x + y) z + secondDiff u (x - y) z - 2 * secondDiff u x z) * w y := by
  have h := fun x ↦ integrableOn_secondDiff_mul (u := u) hw hd hσ hρ hD hu huA x
  have h4 := integral_sub ((h (x + z)).add (h (x - z))) ((h x).const_mul 2)
  simp only [Pi.add_apply] at h4
  rw [secondDiff, jumpAverage, jumpAverage, jumpAverage, ← integral_add (h _) (h _),
    ← integral_const_mul, ← h4]
  congr 1
  funext y
  simp only [secondDiff]
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel,
    show x - z + y = x + y - z by abel, show x - z - y = x - y - z by abel]
  ring

/-- Exchange of the integrals over the displacements in `D` and over the jumps. -/
private theorem integral_setIntegral_mul_swap (hw : IsJumpWeight σ c w) {g : E → E → ℝ}
    {k : E → ℝ} {B : ℝ} (hg : Measurable fun p : E × E ↦ g p.2 p.1) (hk : Measurable k)
    (hDm : MeasurableSet D) (hK : IntegrableOn w D) (hgi : ∀ y ∈ D, Integrable fun z ↦ g y z * k z)
    (hB : ∀ y ∈ D, ∫ z, |g y z * k z| ≤ B) :
    Integrable (fun z ↦ (∫ y in D, g y z * w y) * k z) ∧
      ∫ z, (∫ y in D, g y z * w y) * k z =
        ∫ y in D, (∫ z, g y z * k z) * w y ∧
      IntegrableOn (fun y ↦ (∫ z, g y z * k z) * w y) D := by
  have hΦm : AEStronglyMeasurable (fun p : E × E ↦ g p.2 p.1 * k p.1 * w p.2)
      (volume.prod (volume.restrict D)) :=
    ((hg.mul (hk.comp measurable_fst)).mul
      (hw.measurable.comp measurable_snd)).aestronglyMeasurable
  have hΦ : Integrable (fun p : E × E ↦ g p.2 p.1 * k p.1 * w p.2)
      (volume.prod (volume.restrict D)) := by
    refine (integrable_prod_iff' hΦm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hDm] with y hy
      exact (hgi y hy).mul_const _
    · have hm : AEStronglyMeasurable (fun y ↦ ∫ z, ‖g y z * k z * w y‖)
          (volume.restrict D) := hΦm.prod_swap.norm.integral_prod_right'
      refine Integrable.mono' (g := fun y ↦ B * w y) (hK.const_mul B) hm ?_
      filter_upwards [ae_restrict_mem hDm] with y hy
      have h1 : ∀ z, ‖g y z * k z * w y‖ = |g y z * k z| * w y := fun z ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hw.nonneg y)]
      have h2 : ∫ z, ‖g y z * k z * w y‖ = (∫ z, |g y z * k z|) * w y := by
        simp only [h1]; exact integral_mul_const _ _
      rw [h2, Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
        (hw.nonneg y))]
      exact mul_le_mul_of_nonneg_right (hB y hy) (hw.nonneg y)
  have hpt : ∀ z, (∫ y in D, g y z * w y) * k z =
      ∫ y in D, g y z * k z * w y := fun z ↦ by
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  simp only [hpt]
  refine ⟨hΦ.integral_prod_left, ?_, hΦ.integral_prod_right.congr
    (.of_forall fun y ↦ integral_mul_const (w y) fun z ↦ g y z * k z)⟩
  rw [integral_integral_swap (f := fun z y ↦ g y z * k z * w y) hΦ]
  exact integral_congr_ae (.of_forall fun y ↦ integral_mul_const _ _)

/-- **Nonlocal operators commute with averages.** Let the integrals `∫ |δ(u, ·, z)| |z|^{−d−σ} dz`
be at most `S` at `x` and at `x ± y` for `y ∈ D`. Then the second differences of the average at `x`
are integrable against the kernel, and `∫ δ(u_D, x, z) k(z) dz` is the average over `D` of the
second differences of `∫ δ(u, ·, z) k(z) dz`. -/
theorem integral_secondDiff_jumpAverage (hw : IsJumpWeight σ c w) (hd : 0 < d) (hσ : 0 < σ)
    (hρ : 0 < ρ) (hD : D ⊆ (ball 0 ρ)ᶜ) (hDm : MeasurableSet D) (hu : Continuous u)
    (huA : ∀ x, |u x| ≤ A) {Ω : Set E}
    (hi : ∀ x ∈ Ω, Integrable fun z ↦ secondDiff u x z * nlKernel d σ z)
    (hS : ∀ x ∈ Ω, ∫ z, |secondDiff u x z| * nlKernel d σ z ≤ S) {x : E} (hx : x ∈ Ω)
    (hxD : ∀ y ∈ D, x + y ∈ Ω ∧ x - y ∈ Ω) {k : E → ℝ} (hk : Measurable k) {C : ℝ} (hC : 0 ≤ C)
    (hkc : ∀ y, |k y| ≤ C * nlKernel d σ y) :
    Integrable (fun z ↦ secondDiff (jumpAverage w D u) x z * k z) ∧
      ∫ z, secondDiff (jumpAverage w D u) x z * k z = ∫ y in D,
        ((∫ z, secondDiff u (x + y) z * k z) + (∫ z, secondDiff u (x - y) z * k z) -
          2 * ∫ z, secondDiff u x z * k z) * w y ∧
      IntegrableOn (fun y ↦ ((∫ z, secondDiff u (x + y) z * k z) +
        (∫ z, secondDiff u (x - y) z * k z) - 2 * ∫ z, secondDiff u x z * k z) *
          w y) D := by
  have hK := hw.integrableOn hd hσ hρ hD
  have hik : ∀ x ∈ Ω, Integrable fun z ↦ secondDiff u x z * k z := fun x hx ↦
    integrable_mul_of_abs_le_kernel (hi x hx)
      (aestronglyMeasurable_secondDiff hu.aestronglyMeasurable x) hk hkc
  have hSk : ∀ x ∈ Ω, ∫ z, |secondDiff u x z * k z| ≤ C * S := fun x hx ↦ by
    calc ∫ z, |secondDiff u x z * k z| ≤ ∫ z, C * (|secondDiff u x z| * nlKernel d σ z) := by
          refine integral_mono (hik x hx).abs ((((hi x hx).abs).congr (.of_forall fun z ↦ by
            simp only [abs_mul, abs_of_nonneg (nlKernel_nonneg σ z)])).const_mul C) fun z ↦ ?_
          simp only [abs_mul]
          calc _ ≤ |secondDiff u x z| * (C * nlKernel d σ z) := by gcongr; exact hkc z
            _ = _ := by ring
      _ ≤ C * S := by rw [integral_const_mul]; gcongr; exact hS x hx
  have hsplit : ∀ y z, (secondDiff u (x + y) z + secondDiff u (x - y) z - 2 * secondDiff u x z) *
      k z = secondDiff u (x + y) z * k z + secondDiff u (x - y) z * k z -
        2 * (secondDiff u x z * k z) := fun y z ↦ by ring
  have hint : ∀ y ∈ D, ∫ z, (secondDiff u (x + y) z + secondDiff u (x - y) z -
      2 * secondDiff u x z) * k z = (∫ z, secondDiff u (x + y) z * k z) +
        (∫ z, secondDiff u (x - y) z * k z) - 2 * ∫ z, secondDiff u x z * k z := fun y hy ↦ by
    have h1 := hik _ (hxD y hy).1
    have h2 := hik _ (hxD y hy).2
    have h4 := integral_sub (h1.add h2) ((hik x hx).const_mul 2)
    simp only [Pi.add_apply] at h4
    simp only [hsplit]
    rw [h4, integral_add h1 h2, integral_const_mul]
  have hgm : Measurable fun p : E × E ↦ secondDiff u (x + p.2) p.1 + secondDiff u (x - p.2) p.1 -
      2 * secondDiff u x p.1 := by
    have hc2 := continuous_secondDiff hu
    exact ((hc2.comp ((continuous_const.add continuous_snd).prodMk continuous_fst)).add
      (hc2.comp ((continuous_const.sub continuous_snd).prodMk continuous_fst))).sub
        (continuous_const.mul (hc2.comp (continuous_const.prodMk continuous_fst))) |>.measurable
  obtain ⟨h1, h2, h3⟩ := integral_setIntegral_mul_swap hw (B := 4 * (C * S))
    (g := fun y z ↦ secondDiff u (x + y) z + secondDiff u (x - y) z - 2 * secondDiff u x z)
    hgm hk hDm hK (fun y hy ↦ by
      simp only [hsplit]
      exact ((hik _ (hxD y hy).1).add (hik _ (hxD y hy).2)).sub ((hik x hx).const_mul 2))
    (fun y hy ↦ by
      have h1 := (hik _ (hxD y hy).1).abs
      have h2 := (hik _ (hxD y hy).2).abs
      have h3 := (hik x hx).abs.const_mul 2
      have h4 := integral_add (h1.add h2) h3
      simp only [Pi.add_apply] at h4
      calc _ ≤ ∫ z, |secondDiff u (x + y) z * k z| + |secondDiff u (x - y) z * k z| +
            2 * |secondDiff u x z * k z| := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
              ((h1.add h2).add h3) (.of_forall fun z ↦ ?_)
            simp only [hsplit]
            refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
            rw [abs_mul 2, abs_two]
        _ ≤ 4 * (C * S) := by
            rw [h4, integral_add h1 h2, integral_const_mul]
            linarith [hSk _ (hxD y hy).1, hSk _ (hxD y hy).2, hSk x hx])
  have hpt : ∀ z, secondDiff (jumpAverage w D u) x z * k z = (∫ y in D,
      (secondDiff u (x + y) z + secondDiff u (x - y) z - 2 * secondDiff u x z) *
        w y) * k z := fun z ↦ by
    rw [secondDiff_jumpAverage hw hd hσ hρ hD hu huA]
  simp only [hpt]
  refine ⟨h1, ?_, h3.congr_fun (fun y hy ↦ by simp only [hint y hy]) hDm⟩
  rw [h2]
  exact setIntegral_congr_fun hDm fun y hy ↦ by simp only [hint y hy]

/-- **The averages are subsolutions.** Let `δ(f_a, x, y) ≤ F |y|²`, and let the size of the second
differences of the solution `u` be bounded in `Ω`. Then `𝓜⁺ u_D(x) ≥ −F ∫_D |y|² w(y) dy` at points
`x` with `x`, `x ± y ∈ Ω` for `y ∈ D`. -/
theorem IsPointwiseConcaveSol.le_nonlocalPucciPlus_jumpAverage (hw : IsJumpWeight σ c w)
    (hd : 0 < d) (hσ : 0 < σ) (hσ2 : σ < 2) (hl : 0 ≤ lam) (hlL : lam ≤ Lam)
    (hk : ∀ a, IsJumpKernel σ lam Lam (k a)) (hsol : IsPointwiseConcaveSol σ k f Ω u)
    (hu : Continuous u) (huA : ∀ x, |u x| ≤ A)
    (hS : ∀ x ∈ Ω, ∫ z, |secondDiff u x z| * nlKernel d σ z ≤ S) (hρ : 0 < ρ)
    (hD : D ⊆ (ball 0 ρ)ᶜ) (hDm : MeasurableSet D)
    (hD2 : IntegrableOn (fun y : E ↦ ‖y‖ ^ 2 * w y) D) {x : E} (hx : x ∈ Ω)
    (hxD : ∀ y ∈ D, x + y ∈ Ω ∧ x - y ∈ Ω)
    (hf : ∀ a, ∀ y ∈ D, secondDiff (f a) x y ≤ F * ‖y‖ ^ 2) :
    -(F * ∫ y in D, ‖y‖ ^ 2 * w y) ≤ nonlocalPucciPlus σ lam Lam (jumpAverage w D u) x := by
  have hK := hw.integrableOn hd hσ hρ hD
  have h2 : 0 < 2 - σ := by linarith
  have hKi := (integral_secondDiff_jumpAverage hw hd hσ hρ hD hDm hu huA hsol.integrable hS hx hxD
    (measurable_nlKernel σ) zero_le_one fun y ↦ by
      rw [one_mul, abs_of_nonneg (nlKernel_nonneg σ y)]).1
  have hm := aestronglyMeasurable_secondDiff
    (continuous_jumpAverage hw hd hσ hρ hD hu huA).aestronglyMeasurable x
  -- the inequality with an error `ε`
  have key : ∀ ε : ℝ, 0 < ε → -(F * ∫ y in D, ‖y‖ ^ 2 * w y) - 2 * ε * ∫ y in D, w y ≤
      nonlocalPucciPlus σ lam Lam (jumpAverage w D u) x := fun ε hε ↦ by
    obtain ⟨a, ha⟩ := hsol.exists_le x hx ε hε
    have hka := (hk a).abs_le hσ2.le hl
    obtain ⟨hint, heq, hLi⟩ := integral_secondDiff_jumpAverage hw hd hσ hρ hD hDm hu huA
      hsol.integrable hS hx hxD (hk a).measurable (mul_nonneg h2.le (hl.trans hlL)) hka
    refine le_trans ?_ (integral_mul_le_pucciPlusFn hl hlL hKi hm hint (hk a).lower (hk a).upper)
    rw [heq]
    have hlow : ∀ y ∈ D, (-(F * ‖y‖ ^ 2) - 2 * ε) * w y ≤
        ((∫ z, secondDiff u (x + y) z * k a z) + (∫ z, secondDiff u (x - y) z * k a z) -
          2 * ∫ z, secondDiff u x z * k a z) * w y := fun y hy ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (hw.nonneg y)
      have h3 := hsol.nonneg _ (hxD y hy).1 a
      have h4 := hsol.nonneg _ (hxD y hy).2 a
      have h5 := hf a y hy
      rw [secondDiff] at h5
      linarith
    have h6 := setIntegral_mono_on (((hD2.const_mul F).neg.sub (hK.const_mul (2 * ε))).congr
      (.of_forall fun y ↦ by simp only [Pi.sub_apply, Pi.neg_apply]; ring)) hLi hDm hlow
    refine le_trans (le_of_eq ?_) h6
    have h7 := integral_sub (hD2.const_mul F).neg (hK.const_mul (2 * ε))
    simp only [Pi.neg_apply] at h7
    rw [← integral_const_mul, ← integral_neg, ← integral_const_mul, ← h7]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hKn : 0 ≤ ∫ y in D, w y := integral_nonneg fun y ↦ hw.nonneg y
  have h8 := key (δ / (2 * (∫ y in D, w y) + 1)) (by positivity)
  have h9 : 2 * (δ / (2 * (∫ y in D, w y) + 1)) * ∫ y in D, w y ≤ δ := by
    rw [show 2 * (δ / (2 * (∫ y in D, w y) + 1)) * ∫ y in D, w y =
      δ * ((2 * ∫ y in D, w y) / (2 * (∫ y in D, w y) + 1)) by ring]
    refine mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).2 (by linarith))
  linarith

/-- **The averages are viscosity subsolutions** of `𝓜⁺ ≥ −F ∫_D |y|² w(y) dy` in open sets `Ω'` with
`Ω' ± D ⊆ Ω`. -/
theorem IsPointwiseConcaveSol.isNonlocalPucciSub_jumpAverage (hw : IsJumpWeight σ c w)
    (hd : 0 < d) (hσ : 0 < σ) (hσ2 : σ < 2) (hl : 0 ≤ lam) (hlL : lam ≤ Lam)
    (hk : ∀ a, IsJumpKernel σ lam Lam (k a)) (hsol : IsPointwiseConcaveSol σ k f Ω u)
    (hu : Continuous u) (huA : ∀ x, |u x| ≤ A)
    (hS : ∀ x ∈ Ω, ∫ z, |secondDiff u x z| * nlKernel d σ z ≤ S) (hρ : 0 < ρ)
    (hD : D ⊆ (ball 0 ρ)ᶜ) (hDm : MeasurableSet D)
    (hD2 : IntegrableOn (fun y : E ↦ ‖y‖ ^ 2 * w y) D) {Ω' : Set E} (hΩ' : Ω' ⊆ Ω)
    (hxD : ∀ x ∈ Ω', ∀ y ∈ D, x + y ∈ Ω ∧ x - y ∈ Ω)
    (hf : ∀ a, ∀ x ∈ Ω', ∀ y ∈ D, secondDiff (f a) x y ≤ F * ‖y‖ ^ 2) :
    IsNonlocalPucciSub σ lam Lam (fun _ ↦ -(F * ∫ y in D, ‖y‖ ^ 2 * w y)) Ω'
      (jumpAverage w D u) := by
  have hc := continuous_jumpAverage hw hd hσ hρ hD hu huA
  refine isNonlocalPucciSub_of_integrable hd hσ hσ2 hl hlL
    ((integrableWeighted_const hσ _).mono hc.aestronglyMeasurable fun y ↦
      (abs_jumpAverage_le hw hd hσ hρ hD huA y).trans (le_abs_self _)) hc.continuousOn
    (fun x hx ↦ ?_) fun x hx ↦ hsol.le_nonlocalPucciPlus_jumpAverage hw hd hσ hσ2 hl hlL hk hu huA
      hS hρ hD hDm hD2 (hΩ' hx) (hxD x hx) fun a ↦ hf a x hx
  exact (integral_secondDiff_jumpAverage hw hd hσ hρ hD hDm hu huA hsol.integrable hS (hΩ' hx)
    (hxD x hx) (measurable_nlKernel σ) zero_le_one fun y ↦ by
      rw [one_mul, abs_of_nonneg (nlKernel_nonneg σ y)]).1

end EllipticRegularity
