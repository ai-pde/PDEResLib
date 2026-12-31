import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.KrylovSafonov

/-!
# Elliptic nonlocal operators and their viscosity solutions

A nonlocal operator `I` of order `σ ∈ (0, 2)` is elliptic with respect to the kernels between
`(2 − σ) λ |y|^{−d−σ}` and `(2 − σ) Λ |y|^{−d−σ}` if `I v − I w ≤ 𝓜⁺_σ (v − w)` at every point near
which `v` and `w` are `C²`. This covers linear operators
`∫ (v(x + y) + v(x − y) − 2 v(x)) K(x, y) dy` with no regularity of `K` in `x`, and the inf-sup
operators of Bellman and Isaacs type.

## Main definitions

* `IsNonlocalAdmissible σ v x`: `v` is `C²` near `x` and integrable against `(1 + |y|)^{−d−σ}`.
* `IsNonlocalElliptic σ lam Lam Ω I`: ellipticity of `I` at the points of `Ω`.
* `linearNonlocal K`: the linear operator with kernel `K(x, y)`.
* `IsNonlocalViscSub`, `IsNonlocalViscSuper`, `IsNonlocalViscSol`: viscosity solutions of `I u = f`.

## Main results

* `isNonlocalElliptic_linearNonlocal`, `IsNonlocalElliptic.iSup`, `IsNonlocalElliptic.iInf`: linear
  operators are elliptic, and so are suprema and infima of elliptic operators.
* `IsNonlocalViscSub.isNonlocalPucciSub`, `IsNonlocalViscSuper.isNonlocalPucciSuper`: viscosity
  solutions satisfy the extremal inequalities.
* `isNonlocalViscSub_of_contDiffOn`, `IsNonlocalViscSub.le_of_contDiffOn`: for `C²` functions
  viscosity and classical inequalities agree.
* `exists_harnack_of_isNonlocalElliptic`, `exists_holder_of_isNonlocalElliptic`: the Harnack
  inequality and the interior Hölder estimate for `I u = f`, uniform for `σ ∈ [σ₀, 2)`.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009), §§2–4.
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Admissible functions -/

/-- Functions at which a nonlocal operator of order `σ` can be evaluated at `x`: `C²` near `x`, and
integrable against `(1 + |y|)^{−d−σ}`. -/
structure IsNonlocalAdmissible (σ : ℝ) (v : E → ℝ) (x : E) : Prop where
  /-- Integrability at infinity. -/
  weighted : IntegrableWeighted σ v
  /-- Regularity near the point. -/
  contDiff : ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ ContDiffOn ℝ 2 v N

/-- The zero function is admissible. -/
theorem isNonlocalAdmissible_zero {σ : ℝ} (hσ : 0 < σ) (x : E) :
    IsNonlocalAdmissible σ (0 : E → ℝ) x :=
  ⟨integrableWeighted_const hσ 0, univ, isOpen_univ, mem_univ x, contDiffOn_const⟩

/-- Admissible functions are stable under negation. -/
theorem IsNonlocalAdmissible.neg {σ : ℝ} {v : E → ℝ} {x : E} (h : IsNonlocalAdmissible σ v x) :
    IsNonlocalAdmissible σ (fun y ↦ -v y) x := by
  obtain ⟨N, hN, hx, hv⟩ := h.contDiff
  exact ⟨h.weighted.neg, N, hN, hx, hv.neg⟩

/-- Differences of admissible functions are admissible. -/
theorem IsNonlocalAdmissible.sub {σ : ℝ} {v w : E → ℝ} {x : E} (hv : IsNonlocalAdmissible σ v x)
    (hw : IsNonlocalAdmissible σ w x) : IsNonlocalAdmissible σ (fun y ↦ v y - w y) x := by
  obtain ⟨N, hN, hx, hv'⟩ := hv.contDiff
  obtain ⟨N', hN', hx', hw'⟩ := hw.contDiff
  refine ⟨?_, N ∩ N', hN.inter hN', ⟨hx, hx'⟩,
    (hv'.mono inter_subset_left).sub (hw'.mono inter_subset_right)⟩
  simpa only [sub_eq_add_neg] using hv.weighted.add hw.weighted.neg

open Classical in
/-- **Test configurations are admissible**: `φ` on `N` and `u` outside, for `φ` bounded and `C²` on
the open set `N ∋ x`. -/
theorem isNonlocalAdmissible_piecewise {σ : ℝ} (hσ : 0 < σ) {u φ : E → ℝ} {N : Set E} {x : E}
    (hu : IntegrableWeighted σ u) (hN : IsOpen N) (hx : x ∈ N) (hφ : ContDiffOn ℝ 2 φ N)
    (hM : ∃ M, ∀ y ∈ N, |φ y| ≤ M) : IsNonlocalAdmissible σ (N.piecewise φ u) x := by
  obtain ⟨M, hM⟩ := hM
  refine ⟨?_, N, hN, hx, hφ.congr fun y hy ↦ piecewise_eq_of_mem _ _ _ hy⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have habs : IntegrableWeighted σ fun y ↦ |u y| := by
    refine hu.integrable.norm.congr (.of_forall fun y ↦ ?_)
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (weight_pos σ y).le]
  refine (habs.add (integrableWeighted_const hσ M)).mono
    (aestronglyMeasurable_piecewise hN.measurableSet hφ.continuousOn hu.aestronglyMeasurable)
    fun y ↦ ?_
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (u y)) hM0)]
  by_cases hy : y ∈ N
  · rw [piecewise_eq_of_mem _ _ _ hy]
    linarith [hM y hy, abs_nonneg (u y)]
  · rw [piecewise_eq_of_notMem _ _ _ hy]
    linarith

/-- **Absolute convergence at admissible functions**: `δ(v, x, ·) |·|^{−d−σ}` is integrable. -/
theorem IsNonlocalAdmissible.integrable (hd : 0 < d) {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ < 2) {v : E → ℝ}
    {x : E} (h : IsNonlocalAdmissible σ v x) :
    Integrable fun y ↦ secondDiff v x y * nlKernel d σ y := by
  obtain ⟨N, hN, hx, hv⟩ := h.contDiff
  obtain ⟨C, η, hC, hη, hle⟩ := exists_abs_secondDiff_le hN hx hv
  refine integrable_kernel_of_bounds hd hσ
    (aestronglyMeasurable_secondDiff h.weighted.aestronglyMeasurable x) hC hle (fun y _ ↦ ?_)
    (h.weighted.integrableOn_compl_ball_bound hσ0 x hη (2 * |v x|))
  rw [secondDiff]
  refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
  rw [abs_mul, abs_two]

/-- Continuous functions with linear growth of an integrable function are integrable against the
kernel. -/
theorem integrable_comp_mul_kernel {σ : ℝ} {g : E → ℝ} (hg : Integrable fun y ↦ g y * nlKernel d σ
    y)
    (hgm : AEStronglyMeasurable g volume) {m : ℝ → ℝ} {L : ℝ} (hm : Continuous m)
    (hmL : ∀ t, |m t| ≤ L * |t|) : Integrable fun y ↦ m (g y) * nlKernel d σ y := by
  refine (hg.norm.const_mul L).mono' ((hm.comp_aestronglyMeasurable hgm).mul
    (measurable_nlKernel σ).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hmL _) (norm_nonneg _)

/-- Continuous functions of the second difference with linear growth are integrable against the
kernel. -/
theorem IsNonlocalAdmissible.integrable_comp (hd : 0 < d) {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ < 2)
    {v : E → ℝ} {x : E} (h : IsNonlocalAdmissible σ v x) {m : ℝ → ℝ} {L : ℝ} (hm : Continuous m)
    (hmL : ∀ t, |m t| ≤ L * |t|) :
    Integrable fun y ↦ m (secondDiff v x y) * nlKernel d σ y :=
  integrable_comp_mul_kernel (h.integrable hd hσ0 hσ)
    (aestronglyMeasurable_secondDiff h.weighted.aestronglyMeasurable x) hm hmL

/-- The operator `𝓜⁻` is nonnegative at a minimum point of value zero. -/
theorem nonlocalPucciMinus_nonneg {σ lam Lam : ℝ} (hl : 0 ≤ lam) (hσ : σ ≤ 2) {v : E → ℝ} {x : E}
    (hx : v x = 0) (hv : ∀ y, 0 ≤ v y) : 0 ≤ nonlocalPucciMinus σ lam Lam v x := by
  rw [nonlocalPucciMinus_eq]
  refine mul_nonneg (by linarith) (integral_nonneg fun y ↦ mul_nonneg ?_ (nlKernel_nonneg σ y))
  have : 0 ≤ secondDiff v x y := by
    rw [secondDiff, hx]
    linarith [hv (x + y), hv (x - y)]
  rw [pucciMinusFn_of_nonneg this]
  exact mul_nonneg hl this

/-! ### Elliptic operators -/

/-- **Elliptic nonlocal operators** of order `σ` on `Ω`: `I v(x) − I w(x) ≤ 𝓜⁺_σ (v − w)(x)` for
`x ∈ Ω` and all `v`, `w` admissible at `x`. -/
def IsNonlocalElliptic (σ lam Lam : ℝ) (Ω : Set E) (I : (E → ℝ) → E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ v w : E → ℝ, IsNonlocalAdmissible σ v x → IsNonlocalAdmissible σ w x →
    I v x - I w x ≤ nonlocalPucciPlus σ lam Lam (fun y ↦ v y - w y) x

variable {σ lam Lam : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The lower inequality `𝓜⁻_σ (v − w) ≤ I v − I w` for elliptic operators. -/
theorem IsNonlocalElliptic.le_sub (h : IsNonlocalElliptic σ lam Lam Ω I) {x : E} (hx : x ∈ Ω)
    {v w : E → ℝ} (hv : IsNonlocalAdmissible σ v x) (hw : IsNonlocalAdmissible σ w x) :
    nonlocalPucciMinus σ lam Lam (fun y ↦ v y - w y) x ≤ I v x - I w x := by
  have h1 := h x hx w v hw hv
  have h2 := nonlocalPucciPlus_neg σ lam Lam (fun y ↦ v y - w y) x
  simp only [neg_sub] at h2
  linarith

/-- The linear operator `∫ (v(x + y) + v(x − y) − 2 v(x)) K(x, y) dy`. Only the part of `K` which is
even in `y` matters. -/
def linearNonlocal (K : E → E → ℝ) (v : E → ℝ) (x : E) : ℝ :=
  ∫ y, secondDiff v x y * K x y

/-- Functions which are integrable against `|y|^{−d−σ}` are integrable against the kernels bounded
by a multiple of it. -/
theorem integrable_mul_of_abs_le_kernel {g k : E → ℝ} {c : ℝ}
    (hg : Integrable fun y ↦ g y * nlKernel d σ y) (hgm : AEStronglyMeasurable g volume)
    (hk : Measurable k) (hkc : ∀ y, |k y| ≤ c * nlKernel d σ y) :
    Integrable fun y ↦ g y * k y := by
  refine (hg.norm.const_mul c).mono' (hgm.mul hk.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (nlKernel_nonneg σ y), Real.norm_eq_abs (k y)]
  have := mul_le_mul_of_nonneg_left (hkc y) (norm_nonneg (g y))
  linarith

/-- The integral against a kernel between `(2 − σ) λ |y|^{−d−σ}` and `(2 − σ) Λ |y|^{−d−σ}` is at
most the extremal integral. -/
theorem integral_mul_le_pucciPlusFn (hl : 0 ≤ lam) (hlL : lam ≤ Lam) {g k : E → ℝ}
    (hg : Integrable fun y ↦ g y * nlKernel d σ y) (hgm : AEStronglyMeasurable g volume)
    (hgk : Integrable fun y ↦ g y * k y) (hlower : ∀ y, (2 - σ) * lam * nlKernel d σ y ≤ k y)
    (hupper : ∀ y, k y ≤ (2 - σ) * Lam * nlKernel d σ y) :
    ∫ y, g y * k y ≤ (2 - σ) * ∫ y, pucciPlusFn lam Lam (g y) * nlKernel d σ y := by
  rw [← integral_const_mul]
  refine integral_mono hgk ((integrable_comp_mul_kernel hg hgm pucciPlusFn_continuous
    (abs_pucciPlusFn_le hl hlL)).const_mul _) fun y ↦ ?_
  dsimp only
  rcases le_total 0 (g y) with ht | ht
  · rw [pucciPlusFn_of_nonneg ht]
    have := mul_le_mul_of_nonneg_left (hupper y) ht
    linarith
  · have h1 : pucciPlusFn lam Lam (g y) = lam * g y := by
      rw [pucciPlusFn, max_eq_right ht, max_eq_left (by linarith)]
      ring
    rw [h1]
    have := mul_le_mul_of_nonpos_left (hlower y) ht
    linarith

/-- **Linear operators are elliptic**, for kernels measurable in `y` and with no regularity in
`x`. -/
theorem isNonlocalElliptic_linearNonlocal (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) {K : E → E → ℝ} (hK : ∀ x ∈ Ω, Measurable (K x))
    (hlower : ∀ x ∈ Ω, ∀ y, (2 - σ) * lam * nlKernel d σ y ≤ K x y)
    (hupper : ∀ x ∈ Ω, ∀ y, K x y ≤ (2 - σ) * Lam * nlKernel d σ y) :
    IsNonlocalElliptic σ lam Lam Ω (linearNonlocal K) := by
  intro x hx v w hv hw
  have hσ2 : 0 < 2 - σ := by linarith
  have hK0 : ∀ y, 0 ≤ K x y := fun y ↦
    (mul_nonneg (mul_nonneg hσ2.le hl) (nlKernel_nonneg σ y)).trans (hlower x hx y)
  have hint {v : E → ℝ} (hv : IsNonlocalAdmissible σ v x) :
      Integrable fun y ↦ secondDiff v x y * K x y :=
    integrable_mul_of_abs_le_kernel (hv.integrable hd hσ0 hσ)
      (aestronglyMeasurable_secondDiff hv.weighted.aestronglyMeasurable x) (hK x hx)
      fun y ↦ by rw [abs_of_nonneg (hK0 y)]; exact hupper x hx y
  have hvw := hv.sub hw
  have e : ∀ y, secondDiff v x y * K x y - secondDiff w x y * K x y =
      secondDiff (fun y ↦ v y - w y) x y * K x y := fun y ↦ by
    simp only [secondDiff]
    ring
  rw [linearNonlocal, linearNonlocal, ← integral_sub (hint hv) (hint hw), nonlocalPucciPlus_eq]
  simp only [e]
  exact integral_mul_le_pucciPlusFn hl hlL (hvw.integrable hd hσ0 hσ)
    (aestronglyMeasurable_secondDiff hvw.weighted.aestronglyMeasurable x) (hint hvw)
    (hlower x hx) (hupper x hx)

/-- An elliptic operator plus a function of `x` is elliptic. -/
theorem IsNonlocalElliptic.add_fun (h : IsNonlocalElliptic σ lam Lam Ω I) (g : E → ℝ) :
    IsNonlocalElliptic σ lam Lam Ω fun v x ↦ I v x + g x := fun x hx v w hv hw ↦ by
  simpa only [add_sub_add_right_eq_sub] using h x hx v w hv hw

/-- The operator `v ↦ −I(−v)` is elliptic. -/
theorem IsNonlocalElliptic.neg (h : IsNonlocalElliptic σ lam Lam Ω I) :
    IsNonlocalElliptic σ lam Lam Ω fun v x ↦ -I (fun y ↦ -v y) x := fun x hx v w hv hw ↦ by
  have h1 := h x hx _ _ hw.neg hv.neg
  simp only [sub_neg_eq_add, neg_add_eq_sub] at h1
  linarith

/-- **Suprema of elliptic operators are elliptic**, if they are bounded above at the function `0`
(Bellman operators). -/
theorem IsNonlocalElliptic.iSup {ι : Type*} [Nonempty ι] (hσ0 : 0 < σ)
    {J : ι → (E → ℝ) → E → ℝ} (h : ∀ i, IsNonlocalElliptic σ lam Lam Ω (J i))
    (hb : ∀ x ∈ Ω, BddAbove (range fun i ↦ J i 0 x)) :
    IsNonlocalElliptic σ lam Lam Ω fun v x ↦ ⨆ i, J i v x := by
  intro x hx v w hv hw
  have hbw : BddAbove (range fun i ↦ J i w x) := by
    obtain ⟨B, hB⟩ := hb x hx
    refine ⟨B + nonlocalPucciPlus σ lam Lam (fun y ↦ w y - (0 : E → ℝ) y) x, ?_⟩
    rintro _ ⟨i, rfl⟩
    linarith [h i x hx w 0 hw (isNonlocalAdmissible_zero hσ0 x), hB (mem_range_self i)]
  rw [sub_le_iff_le_add]
  exact ciSup_le fun i ↦ by linarith [h i x hx v w hv hw, le_ciSup hbw i]

/-- **Infima of elliptic operators are elliptic**, if they are bounded below at the function `0`.
With `IsNonlocalElliptic.iSup` this covers the inf-sup operators of Isaacs type. -/
theorem IsNonlocalElliptic.iInf {ι : Type*} [Nonempty ι] (hσ0 : 0 < σ)
    {J : ι → (E → ℝ) → E → ℝ} (h : ∀ i, IsNonlocalElliptic σ lam Lam Ω (J i))
    (hb : ∀ x ∈ Ω, BddBelow (range fun i ↦ J i 0 x)) :
    IsNonlocalElliptic σ lam Lam Ω fun v x ↦ ⨅ i, J i v x := by
  have h1 := (IsNonlocalElliptic.iSup hσ0 (fun i ↦ (h i).neg) fun x hx ↦ by
    obtain ⟨B, hB⟩ := hb x hx
    refine ⟨-B, ?_⟩
    rintro _ ⟨i, rfl⟩
    have := hB (mem_range_self i)
    simp only [Pi.zero_apply, neg_zero]
    exact neg_le_neg this).neg
  have e : (fun v x ↦ ⨅ i, J i v x) =
      fun (v : E → ℝ) x ↦ -⨆ i, -J i (fun y ↦ - -v y) x := by
    funext v x
    simp only [neg_neg]
    rw [_root_.iInf, _root_.iSup, Real.sInf_def, ← image_neg_eq_neg, ← range_comp]
    rfl
  rw [e]
  exact h1

/-! ### Viscosity solutions -/

open Classical in
/-- **Viscosity subsolutions** `I u ≥ f` in `Ω`. -/
def IsNonlocalViscSub (σ : ℝ) (I : (E → ℝ) → E → ℝ) (f : E → ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  IntegrableWeighted σ u ∧ ContinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ N : Set E, IsOpen N → x ∈ N → N ⊆ Ω → ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ N →
      (∃ M, ∀ y ∈ N, |φ y| ≤ M) → φ x = u x → (∀ y ∈ N, u y ≤ φ y) → f x ≤ I (N.piecewise φ u) x

open Classical in
/-- **Viscosity supersolutions** `I u ≤ f` in `Ω`. -/
def IsNonlocalViscSuper (σ : ℝ) (I : (E → ℝ) → E → ℝ) (f : E → ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  IntegrableWeighted σ u ∧ ContinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ N : Set E, IsOpen N → x ∈ N → N ⊆ Ω → ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ N →
      (∃ M, ∀ y ∈ N, |φ y| ≤ M) → φ x = u x → (∀ y ∈ N, φ y ≤ u y) → I (N.piecewise φ u) x ≤ f x

/-- **Viscosity solutions** of `I u = f` in `Ω`. -/
def IsNonlocalViscSol (σ : ℝ) (I : (E → ℝ) → E → ℝ) (f : E → ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  IsNonlocalViscSub σ I f Ω u ∧ IsNonlocalViscSuper σ I f Ω u

/-- **Viscosity subsolutions satisfy the upper extremal inequality** `𝓜⁺_σ u ≥ f − I 0`. -/
theorem IsNonlocalViscSub.isNonlocalPucciSub (hσ0 : 0 < σ) (hI : IsNonlocalElliptic σ lam Lam Ω I)
    (h : IsNonlocalViscSub σ I f Ω u) :
    IsNonlocalPucciSub σ lam Lam (fun x ↦ f x - I 0 x) Ω u := by
  refine ⟨h.1, h.2.1, fun x hx N hN hxN hNΩ φ hφ hM hφx hφu ↦ ?_⟩
  have h1 := h.2.2 x hx N hN hxN hNΩ φ hφ hM hφx hφu
  have h2 := hI x hx _ 0 (isNonlocalAdmissible_piecewise hσ0 h.1 hN hxN hφ hM)
    (isNonlocalAdmissible_zero hσ0 x)
  simp only [Pi.zero_apply, sub_zero] at h2
  linarith

/-- **Viscosity supersolutions satisfy the lower extremal inequality** `𝓜⁻_σ u ≤ f − I 0`. -/
theorem IsNonlocalViscSuper.isNonlocalPucciSuper (hσ0 : 0 < σ)
    (hI : IsNonlocalElliptic σ lam Lam Ω I) (h : IsNonlocalViscSuper σ I f Ω u) :
    IsNonlocalPucciSuper σ lam Lam (fun x ↦ f x - I 0 x) Ω u := by
  refine ⟨h.1, h.2.1, fun x hx N hN hxN hNΩ φ hφ hM hφx hφu ↦ ?_⟩
  have h1 := h.2.2 x hx N hN hxN hNΩ φ hφ hM hφx hφu
  have h2 := hI.le_sub hx (isNonlocalAdmissible_piecewise hσ0 h.1 hN hxN hφ hM)
    (isNonlocalAdmissible_zero hσ0 x)
  simp only [Pi.zero_apply, sub_zero] at h2
  linarith

/-- **Classical subsolutions are viscosity subsolutions**. -/
theorem isNonlocalViscSub_of_contDiffOn (hσ0 : 0 < σ) (hσ : σ ≤ 2) (hl : 0 ≤ lam)
    (hI : IsNonlocalElliptic σ lam Lam Ω I) (hΩ : IsOpen Ω) (hu : IntegrableWeighted σ u)
    (hu2 : ContDiffOn ℝ 2 u Ω) (h : ∀ x ∈ Ω, f x ≤ I u x) : IsNonlocalViscSub σ I f Ω u := by
  classical
  refine ⟨hu, hu2.continuousOn, fun x hx N hN hxN hNΩ φ hφ hM hφx hφu ↦ ?_⟩
  have h1 := hI.le_sub hx (isNonlocalAdmissible_piecewise hσ0 hu hN hxN hφ hM)
    ⟨hu, Ω, hΩ, hx, hu2⟩
  have h2 : 0 ≤ nonlocalPucciMinus σ lam Lam (fun y ↦ N.piecewise φ u y - u y) x := by
    refine nonlocalPucciMinus_nonneg hl hσ (by simp [hxN, hφx]) fun y ↦ ?_
    by_cases hy : y ∈ N
    · simpa [hy] using hφu y hy
    · simp [hy]
  have h3 := h x hx
  convert h3.trans (sub_nonneg.1 (h2.trans h1))

/-- **Classical supersolutions are viscosity supersolutions**. -/
theorem isNonlocalViscSuper_of_contDiffOn (hσ0 : 0 < σ) (hσ : σ ≤ 2) (hl : 0 ≤ lam)
    (hI : IsNonlocalElliptic σ lam Lam Ω I) (hΩ : IsOpen Ω) (hu : IntegrableWeighted σ u)
    (hu2 : ContDiffOn ℝ 2 u Ω) (h : ∀ x ∈ Ω, I u x ≤ f x) : IsNonlocalViscSuper σ I f Ω u := by
  classical
  refine ⟨hu, hu2.continuousOn, fun x hx N hN hxN hNΩ φ hφ hM hφx hφu ↦ ?_⟩
  have h1 := hI.le_sub hx ⟨hu, Ω, hΩ, hx, hu2⟩
    (isNonlocalAdmissible_piecewise hσ0 hu hN hxN hφ hM)
  have h2 : 0 ≤ nonlocalPucciMinus σ lam Lam (fun y ↦ u y - N.piecewise φ u y) x := by
    refine nonlocalPucciMinus_nonneg hl hσ (by simp [hxN, hφx]) fun y ↦ ?_
    by_cases hy : y ∈ N
    · simpa [hy] using hφu y hy
    · simp [hy]
  have h3 := h x hx
  convert (sub_nonneg.1 (h2.trans h1)).trans h3

/-- A viscosity subsolution satisfies the inequality pointwise where it is `C²`. -/
theorem IsNonlocalViscSub.le_of_contDiffOn (h : IsNonlocalViscSub σ I f Ω u) {N : Set E}
    (hN : IsOpen N) (hNΩ : N ⊆ Ω) (hu : ContDiffOn ℝ 2 u N) {x : E} (hx : x ∈ N) :
    f x ≤ I u x := by
  obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds hx)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (hu.continuousOn.mono hrN)
  have hsub : ball x r ⊆ N := ball_subset_closedBall.trans hrN
  have := h.2.2 x (hNΩ hx) (ball x r) isOpen_ball (mem_ball_self hr) (hsub.trans hNΩ) u
    (hu.mono hsub) ⟨M, fun y hy ↦ hM y (ball_subset_closedBall hy)⟩ rfl fun y _ ↦ le_rfl
  rwa [Set.piecewise_same] at this

/-- A viscosity supersolution satisfies the inequality pointwise where it is `C²`. -/
theorem IsNonlocalViscSuper.le_of_contDiffOn (h : IsNonlocalViscSuper σ I f Ω u) {N : Set E}
    (hN : IsOpen N) (hNΩ : N ⊆ Ω) (hu : ContDiffOn ℝ 2 u N) {x : E} (hx : x ∈ N) :
    I u x ≤ f x := by
  obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds hx)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (hu.continuousOn.mono hrN)
  have hsub : ball x r ⊆ N := ball_subset_closedBall.trans hrN
  have := h.2.2 x (hNΩ hx) (ball x r) isOpen_ball (mem_ball_self hr) (hsub.trans hNΩ) u
    (hu.mono hsub) ⟨M, fun y hy ↦ hM y (ball_subset_closedBall hy)⟩ rfl fun y _ ↦ le_rfl
  rwa [Set.piecewise_same] at this

/-! ### Regularity -/

/-- **The Harnack inequality for elliptic nonlocal equations** `I u = f` in `B_1` with
`|f − I 0| ≤ C₀`, for `u ≥ 0` on `ℝᵈ`. The constant is uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_harnack_of_isNonlocalElliptic (hd : 0 < d) {σ₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (I : (E → ℝ) → E → ℝ) (f u : E → ℝ) (C₀ : ℝ),
      0 ≤ C₀ → IsNonlocalElliptic σ lam Lam (ball 0 1) I → IsNonlocalViscSol σ I f (ball 0 1) u →
      (∀ x ∈ ball (0 : E) 1, |f x - I 0 x| ≤ C₀) → (∀ x, 0 ≤ u x) →
      ∀ x ∈ ball (0 : E) (1 / 2), u x ≤ C * (u 0 + C₀) := by
  obtain ⟨C, hC, h⟩ := exists_apply_le_mul_apply_add_of_isNonlocalPucci (d := d) hd hl hlL hσ₀
  refine ⟨C, hC, fun σ hσ1 hσ2 I f u C₀ hC₀ hI hu hf hu0 ↦ ?_⟩
  have hσ0 := hσ₀.trans_le hσ1
  exact h σ hσ1 hσ2 C₀ u hC₀
    ((hu.1.isNonlocalPucciSub hσ0 hI).mono subset_rfl fun x hx ↦ (abs_le.1 (hf x hx)).1)
    ((hu.2.isNonlocalPucciSuper hσ0 hI).mono subset_rfl fun x hx ↦ (abs_le.1 (hf x hx)).2) hu0

/-- **The interior Hölder estimate for elliptic nonlocal equations** `I u = f` in `B_1` with
`|f − I 0| ≤ C₀` and `|u| ≤ M` on `ℝᵈ`. The exponent and the constant are uniform for
`σ ∈ [σ₀, 2)`. -/
theorem exists_holder_of_isNonlocalElliptic (hd : 0 < d) {σ₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (I : (E → ℝ) → E → ℝ) (f u : E → ℝ) (C₀ M : ℝ), 0 ≤ C₀ →
      IsNonlocalElliptic σ lam Lam (ball 0 1) I → IsNonlocalViscSol σ I f (ball 0 1) u →
      (∀ x ∈ ball (0 : E) 1, |f x - I 0 x| ≤ C₀) → (∀ x, |u x| ≤ M) →
      ∀ x ∈ ball (0 : E) (1 / 2), ∀ y ∈ ball (0 : E) (1 / 2),
        |u x - u y| ≤ C * dist x y ^ α * (M + C₀) := by
  obtain ⟨α, C, hα, hC, h⟩ := holder_isNonlocalPucci (d := d) hd hl hlL hσ₀
  refine ⟨α, C, hα, hC, fun σ hσ1 hσ2 I f u C₀ M hC₀ hI hu hf huM ↦ ?_⟩
  have hσ0 := hσ₀.trans_le hσ1
  exact h σ hσ1 hσ2 C₀ M u hC₀
    ((hu.1.isNonlocalPucciSub hσ0 hI).mono subset_rfl fun x hx ↦ (abs_le.1 (hf x hx)).1)
    ((hu.2.isNonlocalPucciSuper hσ0 hI).mono subset_rfl fun x hx ↦ (abs_le.1 (hf x hx)).2) huM

end EllipticRegularity
