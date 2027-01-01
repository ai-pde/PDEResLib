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

/-- Jump kernels are nonnegative. -/
theorem IsJumpKernel.nonneg {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k) (hσ : σ ≤ 2)
    (hl : 0 ≤ lam) (y : E) : 0 ≤ k y :=
  (mul_nonneg (mul_nonneg (by linarith) hl) (nlKernel_nonneg σ y)).trans (hk.lower y)

/-- Jump kernels are bounded by the model kernel. -/
theorem IsJumpKernel.abs_le {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k) (hσ : σ ≤ 2)
    (hl : 0 ≤ lam) (y : E) : |k y| ≤ (2 - σ) * Lam * nlKernel d σ y :=
  (abs_of_nonneg (hk.nonneg hσ hl y)).trans_le (hk.upper y)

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

/-- Pointwise solutions in a set are pointwise solutions in every subset. -/
theorem IsPointwiseConcaveSol.mono {σ : ℝ} {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPointwiseConcaveSol σ k f Ω u) (hΩ : Ω' ⊆ Ω) : IsPointwiseConcaveSol σ k f Ω' u :=
  ⟨fun x hx ↦ hu.integrable x (hΩ hx), fun x hx ↦ hu.nonneg x (hΩ hx),
    fun x hx ↦ hu.exists_le x (hΩ hx)⟩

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
  integrable_mul_of_abs_le_kernel hg hgm hw.measurable fun y ↦
    (abs_of_nonneg (hw.nonneg y)).trans_le (hw.le y)

/-- Products with the kernel keep the integrability under absolute values. -/
theorem integrable_abs_mul_nlKernel {g : E → ℝ} (hg : Integrable fun y ↦ g y * nlKernel d σ y) :
    Integrable fun y ↦ |g y| * nlKernel d σ y :=
  hg.abs.congr (.of_forall fun y ↦ by simp only [abs_mul, abs_of_nonneg (nlKernel_nonneg σ y)])

/-- The integral of `|g k|` is at most `c ∫ |g(y)| |y|^{−d−σ} dy`, if `|k(y)| ≤ c |y|^{−d−σ}`. -/
theorem integral_abs_mul_le_of_abs_le_kernel {g k : E → ℝ}
    (hg : Integrable fun y ↦ g y * nlKernel d σ y) (hkc : ∀ y, |k y| ≤ c * nlKernel d σ y) :
    ∫ y, |g y * k y| ≤ c * ∫ y, |g y| * nlKernel d σ y := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
    ((integrable_abs_mul_nlKernel hg).const_mul c) (.of_forall fun y ↦ ?_)
  simp only [abs_mul, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (hkc y) (abs_nonneg _)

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
    hw.measurable.aestronglyMeasurable (.of_forall fun y ↦
      (Real.norm_of_nonneg (hw.nonneg y)).trans_le (hw.le y))

/-- Powers of numbers `1/a`, `a ≥ 1`, are bounded uniformly for orders `σ ≤ 2`. -/
theorem one_div_rpow_neg_le {a : ℝ} (ha : 1 ≤ a) (hσ : σ ≤ 2) : (1 / a) ^ (-σ) ≤ a ^ 2 := by
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  rw [one_div, Real.inv_rpow ha0, ← Real.rpow_neg ha0, neg_neg, ← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le ha hσ

/-- Second differences of a bounded function, multiplied by a weight, are bounded by the weight. -/
private theorem IsJumpWeight.norm_secondDiff_mul_le (hw : IsJumpWeight σ c w)
    (huA : ∀ x, |u x| ≤ A) (x y : E) : ‖secondDiff u x y * w y‖ ≤ 4 * A * w y := by
  rw [norm_mul, Real.norm_of_nonneg (hw.nonneg y)]
  exact mul_le_mul_of_nonneg_right (abs_secondDiff_le_four_mul huA x y) (hw.nonneg y)

/-- The increments of the second differences of a Hölder continuous function. -/
theorem abs_secondDiff_sub_secondDiff_le {α : ℝ} (huA : ∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α)
    (x x' y : E) : |secondDiff u x y - secondDiff u x' y| ≤ 4 * A * ‖x - x'‖ ^ α := by
  have h1 := huA (x + y) (x' + y)
  have h2 := huA (x - y) (x' - y)
  have h3 := huA x x'
  rw [add_sub_add_right_eq_sub] at h1
  rw [sub_sub_sub_cancel_right] at h2
  rw [abs_le] at h1 h2 h3 ⊢
  simp only [secondDiff]
  constructor <;> linarith

/-- Second differences of continuous functions are jointly continuous. -/
theorem continuous_secondDiff (hu : Continuous u) :
    Continuous fun p : E × E ↦ secondDiff u p.1 p.2 := by
  unfold secondDiff
  fun_prop

/-- The integrals defining the averages converge. -/
theorem integrableOn_secondDiff_mul (hw : IsJumpWeight σ c w) (hd : 0 < d) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hD : D ⊆ (ball 0 ρ)ᶜ) (hu : Continuous u) (huA : ∀ x, |u x| ≤ A) (x : E) :
    IntegrableOn (fun y ↦ secondDiff u x y * w y) D :=
  ((hw.integrableOn hd hσ hρ hD).const_mul (4 * A)).mono'
    (((continuous_secondDiff hu).comp (Continuous.prodMk_right x)).measurable.mul
      hw.measurable).aestronglyMeasurable (.of_forall (hw.norm_secondDiff_mul_le huA x))

/-- The averages of a bounded function are bounded. -/
theorem abs_jumpAverage_le (hw : IsJumpWeight σ c w) (hd : 0 < d) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hD : D ⊆ (ball 0 ρ)ᶜ) (huA : ∀ x, |u x| ≤ A) (x : E) :
    |jumpAverage w D u x| ≤ 4 * A * ∫ y in D, w y := by
  rw [jumpAverage, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((hw.integrableOn hd hσ hρ hD).const_mul _)
    (.of_forall (hw.norm_secondDiff_mul_le huA x))

/-- The averages of a bounded continuous function are continuous. -/
theorem continuous_jumpAverage (hw : IsJumpWeight σ c w) (hd : 0 < d) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hD : D ⊆ (ball 0 ρ)ᶜ) (hu : Continuous u) (huA : ∀ x, |u x| ≤ A) :
    Continuous (jumpAverage w D u) :=
  continuous_of_dominated (bound := fun y ↦ 4 * A * w y)
    (fun x ↦ (integrableOn_secondDiff_mul hw hd hσ hρ hD hu huA x).aestronglyMeasurable)
    (fun x ↦ .of_forall (hw.norm_secondDiff_mul_le huA x))
    ((hw.integrableOn hd hσ hρ hD).const_mul _) (.of_forall fun y ↦
      ((continuous_secondDiff hu).comp (Continuous.prodMk_left y)).mul continuous_const)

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
    refine (integrable_prod_iff' hΦm).2 ⟨?_, (hK.const_mul B).mono'
      hΦm.prod_swap.norm.integral_prod_right' ?_⟩ <;>
    filter_upwards [ae_restrict_mem hDm] with y hy
    · exact (hgi y hy).mul_const _
    · simp only [norm_mul _ (w _), Real.norm_of_nonneg (hw.nonneg _)]
      rw [integral_mul_const, Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ ↦
        norm_nonneg _) (hw.nonneg y))]
      exact mul_le_mul_of_nonneg_right (hB y hy) (hw.nonneg y)
  have hpt (z : E) : (∫ y in D, g y z * w y) * k z = ∫ y in D, g y z * k z * w y := by
    simp only [← integral_mul_const, mul_right_comm]
  simp only [hpt, ← integral_mul_const]
  exact ⟨hΦ.integral_prod_left, integral_integral_swap (f := fun z y ↦ g y z * k z * w y) hΦ,
    hΦ.integral_prod_right⟩

/-- Integrability, the integral and the integral of the absolute value of `(f + g − 2 h) k`. -/
private theorem integrable_and_integral_add_sub_two_mul {f g h k : E → ℝ}
    (hf : Integrable fun z ↦ f z * k z) (hg : Integrable fun z ↦ g z * k z)
    (hh : Integrable fun z ↦ h z * k z) :
    Integrable (fun z ↦ (f z + g z - 2 * h z) * k z) ∧
      ∫ z, (f z + g z - 2 * h z) * k z =
        (∫ z, f z * k z) + (∫ z, g z * k z) - 2 * ∫ z, h z * k z ∧
      ∫ z, |(f z + g z - 2 * h z) * k z| ≤
        (∫ z, |f z * k z|) + (∫ z, |g z * k z|) + 2 * ∫ z, |h z * k z| := by
  have e : (fun z ↦ (f z + g z - 2 * h z) * k z) =
      fun z ↦ f z * k z + g z * k z - 2 * (h z * k z) := by
    funext z
    ring
  refine ⟨e ▸ (hf.add hg).sub (hh.const_mul 2), ?_, ?_⟩
  · rw [e]
    exact (integral_sub (hf.add hg) (hh.const_mul 2)).trans
      (congrArg₂ _ (integral_add hf hg) (integral_const_mul _ _))
  · refine (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
      ((hf.abs.add hg.abs).add (hh.abs.const_mul 2)) (.of_forall fun z ↦ ?_)).trans_eq
        ((integral_add (hf.abs.add hg.abs) (hh.abs.const_mul 2)).trans
          (congrArg₂ _ (integral_add hf.abs hg.abs) (integral_const_mul _ _)))
    refine (congrArg abs (congrFun e z)).trans_le
      ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_))
    rw [abs_mul 2, abs_two]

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
  have hik (x : E) (hx : x ∈ Ω) : Integrable fun z ↦ secondDiff u x z * k z :=
    integrable_mul_of_abs_le_kernel (hi x hx)
      (aestronglyMeasurable_secondDiff hu.aestronglyMeasurable x) hk hkc
  have hSk (x : E) (hx : x ∈ Ω) : ∫ z, |secondDiff u x z * k z| ≤ C * S :=
    (integral_abs_mul_le_of_abs_le_kernel (hi x hx) hkc).trans
      (mul_le_mul_of_nonneg_left (hS x hx) hC)
  have h (y : E) (hy : y ∈ D) := integrable_and_integral_add_sub_two_mul (hik _ (hxD y hy).1)
    (hik _ (hxD y hy).2) (hik x hx)
  have hgm : Measurable fun p : E × E ↦ secondDiff u (x + p.2) p.1 + secondDiff u (x - p.2) p.1 -
      2 * secondDiff u x p.1 := by
    simp only [secondDiff]
    fun_prop
  obtain ⟨h1, h2, h3⟩ := integral_setIntegral_mul_swap hw (B := 4 * (C * S))
    (g := fun y z ↦ secondDiff u (x + y) z + secondDiff u (x - y) z - 2 * secondDiff u x z)
    hgm hk hDm (hw.integrableOn hd hσ hρ hD) (fun y hy ↦ (h y hy).1) fun y hy ↦
      (h y hy).2.2.trans (by linarith [hSk _ (hxD y hy).1, hSk _ (hxD y hy).2, hSk x hx])
  simp only [secondDiff_jumpAverage hw hd hσ hρ hD hu huA]
  exact ⟨h1, h2.trans (setIntegral_congr_fun hDm fun y hy ↦ congrArg (· * w y) (h y hy).2.1),
    h3.congr_fun (fun y hy ↦ congrArg (· * w y) (h y hy).2.1) hDm⟩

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
  have hKi := (integral_secondDiff_jumpAverage hw hd hσ hρ hD hDm hu huA hsol.integrable hS hx hxD
    (measurable_nlKernel σ) zero_le_one fun y ↦ by
      rw [one_mul, abs_of_nonneg (nlKernel_nonneg σ y)]).1
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_mul_lt hδ (2 * ∫ y in D, w y)
  obtain ⟨a, ha⟩ := hsol.exists_le x hx ε hε
  obtain ⟨hint, heq, hLi⟩ := integral_secondDiff_jumpAverage hw hd hσ hρ hD hDm hu huA
    hsol.integrable hS hx hxD (hk a).measurable (mul_nonneg (by linarith) (hl.trans hlL))
    ((hk a).abs_le hσ2.le hl)
  have h1 := integral_mul_le_pucciPlusFn hl hlL hKi (aestronglyMeasurable_secondDiff
    (continuous_jumpAverage hw hd hσ hρ hD hu huA).aestronglyMeasurable x) hint (hk a).lower
    (hk a).upper
  have i1 := hD2.const_mul (-F)
  have i2 := hK.const_mul (2 * ε)
  have h2 := (integral_sub i1 i2).symm.trans_le
    (setIntegral_mono_on (i1.sub i2) hLi hDm fun y hy ↦ by
      have h3 := hsol.nonneg _ (hxD y hy).1 a
      have h4 := hsol.nonneg _ (hxD y hy).2 a
      have h5 := hf a y hy
      rw [secondDiff] at h5
      exact le_trans (b := (-F * ‖y‖ ^ 2 - 2 * ε) * w y)
        (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (by linarith) (hw.nonneg y)))
  rw [← heq, integral_const_mul, integral_const_mul] at h2
  rw [nonlocalPucciPlus_eq]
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
