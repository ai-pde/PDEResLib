import PDEResLib.EllipticRegularity.Nonlocal.Boundary.HalfLine
import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Semicontinuous
import PDEResLib.Toolkit.MeasureTheory.Integrals.PolarCoordinates

/-!
# Homogeneous kernels and powers of the distance to a hyperplane
 For kernels `k` which are homogeneous of degree `−d−2s` and comparable to `(2 − 2s) |y|^{−d−2s}`,
the function `ℓ₊^s`, `ℓ(z) = ρ + ⟨e, z − x⟩`, is a solution of the equation `∫ δ(v, x, y) k(y) dy =
0` where it is positive, and `ℓ₊^β` with `β > s` is a strict subsolution. The class contains the
fractional Laplacian; the kernels may be discontinuous and anisotropic on the unit sphere.

## Main results

* `IsStableKernel`: the class of kernels.
* `IsStableKernel.integral_halfSpace_eq_zero`: the equation for `ℓ₊^s`.
* `exists_le_integral_halfSpace`: `∫ δ(ℓ₊^β, x, y) k(y) dy ≥ c ρ^{β−2s}` for `β > s`.
* `integrable_min_rpow_mul_nlKernel`: integrability of `min(|y|^p, |y|^q) |y|^{−d−σ}`, `q < σ < p`.

## References

* X. Ros-Oton, J. Serra, *Regularity theory for general stable operators*, J. Differential Equations
  260 (2016).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ s β lam Lam : ℝ} {k : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Homogeneous kernels** of order `σ`: measurable functions `k` with `k(t y) = t^{−d−σ} k(y)` for
`t > 0`, between `(2 − σ) λ |y|^{−d−σ}` and `(2 − σ) Λ |y|^{−d−σ}`. -/
structure IsStableKernel (σ lam Lam : ℝ) (k : E → ℝ) : Prop where
  /-- Measurability. -/
  measurable : Measurable k
  /-- Homogeneity. -/
  map_smul : ∀ (t : ℝ) (y : E), 0 < t → k (t • y) = t ^ (-((d : ℝ) + σ)) * k y
  /-- The lower bound. -/
  lower : ∀ y, (2 - σ) * lam * nlKernel d σ y ≤ k y
  /-- The upper bound. -/
  upper : ∀ y, k y ≤ (2 - σ) * Lam * nlKernel d σ y

/-- Homogeneous kernels are nonnegative. -/
theorem IsStableKernel.nonneg (hk : IsStableKernel σ lam Lam k) (hσ : σ ≤ 2) (hl : 0 ≤ lam) (y : E)
    :
    0 ≤ k y :=
  (mul_nonneg (mul_nonneg (by linarith) hl) (nlKernel_nonneg σ y)).trans (hk.lower y)

/-- The bound of the absolute value. -/
theorem IsStableKernel.abs_le (hk : IsStableKernel σ lam Lam k) (hσ : σ ≤ 2) (hl : 0 ≤ lam) (y : E)
    :
    |k y| ≤ (2 - σ) * Lam * nlKernel d σ y := by
  rw [abs_of_nonneg (hk.nonneg hσ hl y)]
  exact hk.upper y

/-- The operators with homogeneous kernels are elliptic. -/
theorem IsStableKernel.isNonlocalElliptic (hk : IsStableKernel σ lam Lam k) (hd : 0 < d)
    (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (Ω : Set E) :
    IsNonlocalElliptic σ lam Lam Ω (linearNonlocal fun _ ↦ k) :=
  isNonlocalElliptic_linearNonlocal hd hσ0 hσ hl hlL (fun _ _ ↦ hk.measurable)
    (fun _ _ ↦ hk.lower) fun _ _ ↦ hk.upper

/-! ### Integrable bounds -/

/-- The function `min(|y|^p, |y|^q)` is integrable against `|y|^{−d−σ}` for `q < σ < p`. -/
theorem integrable_min_rpow_mul_nlKernel (hd : 0 < d) {p q : ℝ} (hq : q < σ) (hp : σ < p) :
    Integrable fun y : E ↦ min (‖y‖ ^ p) (‖y‖ ^ q) * nlKernel d σ y := by
  have hm : Measurable fun y : E ↦ min (‖y‖ ^ p) (‖y‖ ^ q) * nlKernel d σ y :=
    ((measurable_norm.pow_const p).min (measurable_norm.pow_const q)).mul (measurable_nlKernel σ)
  have hle (y : E) (hy : y ≠ 0) : ‖min (‖y‖ ^ p) (‖y‖ ^ q) * nlKernel d σ y‖ ≤
      min (‖y‖ ^ (p - σ - d)) (‖y‖ ^ (-((d : ℝ) + (σ - q)))) := by
    have hy0 := norm_pos_iff.2 hy
    have hk := nlKernel_nonneg (d := d) σ y
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hk), min_mul_of_nonneg _ _ hk, nlKernel,
      ← Real.rpow_add hy0, ← Real.rpow_add hy0]
    ring_nf
    rfl
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) 1)]
  refine IntegrableOn.union ?_ ?_
  · exact (integrableOn_ball_rpow (d := d) hd (b := p - σ) (r := 1) (by linarith) one_pos).mono'
      hm.aestronglyMeasurable (ae_restrict_of_ae ((ae_ne_zero hd).mono fun y hy ↦
        (hle y hy).trans (min_le_left _ _)))
  · exact (integrableOn_compl_ball_rpow (d := d) hd (b := σ - q) (r := 1) (by linarith)
      one_pos).mono' hm.aestronglyMeasurable (ae_restrict_of_ae ((ae_ne_zero hd).mono fun y hy ↦
        (hle y hy).trans (min_le_right _ _)))

/-- Functions bounded by `C min(|y|^p, |y|^q)` are integrable against homogeneous kernels. -/
theorem IsStableKernel.integrable_mul_of_le (hk : IsStableKernel σ lam Lam k) (hd : 0 < d)
    (hσ : σ ≤ 2) (hl : 0 ≤ lam) {p q C : ℝ} (hq : q < σ) (hp : σ < p) {g : E → ℝ}
    (hgm : AEStronglyMeasurable g volume) (hg : ∀ y, |g y| ≤ C * min (‖y‖ ^ p) (‖y‖ ^ q)) :
    Integrable (fun y ↦ g y * k y) ∧ Integrable fun y ↦ g y * nlKernel d σ y := by
  have h1 : Integrable fun y ↦ g y * nlKernel d σ y := by
    refine ((integrable_min_rpow_mul_nlKernel hd hq hp).const_mul C).mono'
      (hgm.mul (measurable_nlKernel σ).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (nlKernel_nonneg σ y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hg y) (nlKernel_nonneg σ y)
  exact ⟨integrable_mul_of_abs_le_kernel h1 hgm hk.measurable (hk.abs_le hσ hl), h1⟩

/-- The bound of the integrand for functions bounded by `C min(|y|^p, |y|^q)`. -/
theorem IsStableKernel.norm_mul_le_of_le (hk : IsStableKernel σ lam Lam k) (hσ : σ ≤ 2)
    (hl : 0 ≤ lam) {p q C : ℝ} (hC : 0 ≤ C) {g : E → ℝ} {y : E}
    (hg : |g y| ≤ C * min (‖y‖ ^ p) (‖y‖ ^ q)) :
    ‖g y * k y‖ ≤ C * ((2 - σ) * Lam) * (min (‖y‖ ^ p) (‖y‖ ^ q) * nlKernel d σ y) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (mul_le_mul hg (hk.abs_le hσ hl y) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The bound of the integral of functions bounded by `C min(|y|^p, |y|^q)` against homogeneous
kernels. -/
theorem IsStableKernel.abs_integral_mul_le (hk : IsStableKernel σ lam Lam k) (hd : 0 < d)
    (hσ : σ ≤ 2) (hl : 0 ≤ lam) {p q C : ℝ} (hq : q < σ) (hp : σ < p) (hC : 0 ≤ C) {g : E → ℝ}
    (hg : ∀ y, |g y| ≤ C * min (‖y‖ ^ p) (‖y‖ ^ q)) :
    |∫ y, g y * k y| ≤ C * ((2 - σ) * Lam) *
      ∫ y : E, min (‖y‖ ^ p) (‖y‖ ^ q) * nlKernel d σ y := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_min_rpow_mul_nlKernel hd hq hp).const_mul _)
    (ae_of_all _ fun y ↦ hk.norm_mul_le_of_le hσ hl hC (hg y))

/-! ### Second differences of powers of an affine function -/

/-- The second difference of `(ρ + ⟨e, z − x⟩)₊^β` at `x`. -/
def halfSpaceDiff (β ρ : ℝ) (e y : E) : ℝ :=
  max (ρ + inner ℝ e y) 0 ^ β + max (ρ - inner ℝ e y) 0 ^ β - 2 * ρ ^ β

/-- The second difference in terms of the function on the half line. -/
theorem halfSpaceDiff_eq {ρ : ℝ} (hρ : 0 < ρ) (β : ℝ) (e y : E) :
    halfSpaceDiff β ρ e y = ρ ^ β * halfLineDiff β (|inner ℝ e y| / ρ) := by
  have key (t : ℝ) (ht : 0 ≤ t) : max (ρ + t) 0 ^ β + max (ρ - t) 0 ^ β - 2 * ρ ^ β =
      ρ ^ β * halfLineDiff β (t / ρ) := by
    have e1 : max (ρ + t) 0 = ρ * (1 + t / ρ) := by
      rw [max_eq_left (by linarith)]
      field_simp
    have e2 : max (ρ - t) 0 = ρ * max (1 - t / ρ) 0 := by
      rw [mul_max_of_nonneg _ _ hρ.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hρ.ne']
    rw [e1, e2, Real.mul_rpow hρ.le (by positivity), Real.mul_rpow hρ.le (le_max_right _ _),
      halfLineDiff]
    ring
  rcases le_total 0 (inner ℝ e y) with h | h
  · rw [halfSpaceDiff, key _ h, abs_of_nonneg h]
  · rw [halfSpaceDiff, abs_of_nonpos h, ← key _ (neg_nonneg.2 h), sub_neg_eq_add,
      ← sub_eq_add_neg, add_comm (max (ρ + _) 0 ^ β)]

/-- The bound of the second difference, for `ρ ≤ 1` and `‖e‖ ≤ 1`. -/
theorem abs_halfSpaceDiff_le (hβ : 0 ≤ β) (hβ1 : β ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {e : E}
    (he : ‖e‖ ≤ 1) (y : E) :
    |halfSpaceDiff β ρ e y| ≤ 16 * ρ ^ (-2 : ℝ) * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ β) := by
  have ht : |inner ℝ e y| ≤ ‖y‖ :=
    (abs_real_inner_le_norm e y).trans (mul_le_of_le_one_left (norm_nonneg y) he)
  have hb (r : ℝ) (hr : 0 ≤ r) (hr2 : r ≤ 2) :
      (|inner ℝ e y| / ρ) ^ r ≤ ρ ^ (-2 : ℝ) * ‖y‖ ^ r := by
    rw [Real.div_rpow (abs_nonneg _) hρ.le, div_eq_inv_mul, ← Real.rpow_neg hρ.le]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)) (by gcongr)
      (by positivity) (by positivity)
  rw [halfSpaceDiff_eq hρ, abs_mul, abs_of_nonneg (by positivity), mul_assoc,
    mul_min_of_nonneg _ _ (by positivity : 0 ≤ ρ ^ (-2 : ℝ))]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one hρ.le hρ1 hβ)).trans
    ((abs_halfLineDiff_le_min hβ hβ1 (by positivity)).trans ?_)
  gcongr
  · exact hb 2 (by norm_num) le_rfl
  · exact hb β hβ (by linarith)

/-- The second difference is measurable. -/
theorem measurable_halfSpaceDiff (β ρ : ℝ) (e : E) : Measurable (halfSpaceDiff β ρ e) := by
  unfold halfSpaceDiff
  fun_prop

/-- The second differences of `ℓ₊^β` are integrable against homogeneous kernels of order `2 s`, for
`β < 2 s`. -/
theorem IsStableKernel.integrable_halfSpaceDiff (hk : IsStableKernel (2 * s) lam Lam k)
    (hd : 0 < d) (hs1 : s < 1) (hl : 0 ≤ lam) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hβs : β < 2 * s) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {e : E} (he : ‖e‖ ≤ 1) :
    Integrable fun y ↦ halfSpaceDiff β ρ e y * k y :=
  (hk.integrable_mul_of_le hd (by linarith) hl (p := 2) (q := β) hβs (by linarith)
    (measurable_halfSpaceDiff β ρ e).aestronglyMeasurable
    (abs_halfSpaceDiff_le hβ hβ1 hρ hρ1 he)).1

/-- **The function `ℓ₊^s` is a solution** for all homogeneous kernels of order `2 s`. -/
theorem IsStableKernel.integral_halfSpace_eq_zero (hk : IsStableKernel (2 * s) lam Lam k)
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 ≤ lam) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {e : E} (he : ‖e‖ ≤ 1) : ∫ y, halfSpaceDiff s ρ e y * k y = 0 := by
  have := nontrivial_euclidean hd
  rw [integral_eq_integral_toSphere_integral_Ioi volume
    (hk.integrable_halfSpaceDiff hd hs1 hl hs.le hs1.le (by linarith) hρ hρ1 he)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.zero_apply]
  set c : ℝ := |inner ℝ e (ω : E)| / ρ with hc
  have hpt (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : r ^ (Module.finrank ℝ E - 1) •
      (halfSpaceDiff s ρ e (r • (ω : E)) * k (r • (ω : E))) =
        ρ ^ s * k ω * (halfLineDiff s (c * r) * r ^ (-1 - 2 * s)) := by
    have hr0 : 0 < r := hr
    rw [halfSpaceDiff_eq hρ, hk.map_smul r _ hr0, inner_smul_right, abs_mul, abs_of_pos hr0,
      finrank_euclideanSpace_fin, smul_eq_mul, mul_comm r, mul_div_right_comm, ← hc,
      show -1 - 2 * s = ((d - 1 : ℕ) : ℝ) + -((d : ℝ) + 2 * s) by
        rw [Nat.cast_sub hd]; push_cast; ring, Real.rpow_add hr0, Real.rpow_natCast]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  rcases (by positivity : 0 ≤ c).eq_or_lt with h0 | hcpos
  · have : halfLineDiff s 0 = 0 := by norm_num [halfLineDiff]
    simp [← h0, this]
  · have h2 := integral_comp_mul_left_Ioi (fun t ↦ halfLineDiff s t * t ^ (-1 - 2 * s)) 0 hcpos
    rw [mul_zero, integral_halfLine_eq_zero hs hs1, smul_zero] at h2
    have h3 (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : halfLineDiff s (c * r) * r ^ (-1 - 2 * s) =
        (c ^ (-1 - 2 * s))⁻¹ * (halfLineDiff s (c * r) * (c * r) ^ (-1 - 2 * s)) := by
      have : c ^ (-1 - 2 * s) ≠ 0 := by positivity
      rw [Real.mul_rpow hcpos.le (mem_Ioi.1 hr).le]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi h3, integral_const_mul, h2, mul_zero, mul_zero]

/-- **Convexity in the exponent**: for `0 < s ≤ β`, the second differences of `t₊^β` at `1` are at
least `β/s` times those of `t₊^s`, with a gain for `t ≥ 1`. -/
theorem le_halfLineDiff (hs : 0 < s) (hβ : s ≤ β) {t : ℝ} (ht : 0 ≤ t) :
    β / s * halfLineDiff s t + (β / s - 1) * (Ici (1 : ℝ)).indicator (fun _ ↦ 1) t ≤
      halfLineDiff β t := by
  have key (a : ℝ) (ha : 0 ≤ a) : 1 + β / s * (a ^ s - 1) ≤ a ^ β := by
    have h1 := one_add_mul_self_le_rpow_one_add (s := a ^ s - 1)
      (by linarith [Real.rpow_nonneg ha s]) ((one_le_div hs).2 hβ)
    rwa [add_sub_cancel, ← Real.rpow_mul ha, mul_div_cancel₀ _ hs.ne'] at h1
  have h1 := key (1 + t) (by linarith)
  rw [halfLineDiff, halfLineDiff]
  by_cases h : 1 ≤ t
  · rw [indicator_of_mem (mem_Ici.2 h), max_eq_right (by linarith), Real.zero_rpow hs.ne',
      Real.zero_rpow (hs.trans_le hβ).ne']
    linarith
  · rw [indicator_of_notMem (by simpa using h)]
    linarith [key (max (1 - t) 0) (le_max_right _ _)]

/-- The pointwise form of the convexity in the exponent, for second differences of powers of affine
functions: the gain is on the set `|⟨e, y⟩| ≥ ρ`. -/
theorem IsStableKernel.le_halfSpaceDiff_mul (hk : IsStableKernel (2 * s) lam Lam k) (hs : 0 < s)
    (hs1 : s < 1) (hl : 0 ≤ lam) (hβ : s ≤ β) {ρ : ℝ} (hρ : 0 < ρ) {e : E} {B : Set E}
    (hB : ∀ y ∈ B, ρ ≤ |inner ℝ e y|) (y : E) :
    β / s * ρ ^ (β - s) * (halfSpaceDiff s ρ e y * k y) +
      (β / s - 1) * ρ ^ β * ((2 - 2 * s) * lam) * B.indicator (nlKernel d (2 * s)) y ≤
        halfSpaceDiff β ρ e y * k y := by
  have hk0 := hk.nonneg (by linarith) hl y
  have hr : 0 ≤ β / s - 1 := sub_nonneg.2 ((one_le_div hs).2 hβ)
  have hρβ : ρ ^ β = ρ ^ (β - s) * ρ ^ s := by rw [← Real.rpow_add hρ, sub_add_cancel]
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_halfLineDiff hs hβ (t := |inner ℝ e y| / ρ) (by positivity))
      (by positivity : 0 ≤ ρ ^ β)) hk0
  have h3 : (2 - 2 * s) * lam * B.indicator (nlKernel d (2 * s)) y ≤
      (Ici (1 : ℝ)).indicator (fun _ ↦ 1) (|inner ℝ e y| / ρ) * k y := by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, indicator_of_mem (mem_Ici.2 ((one_le_div hρ).2 (hB y hy))), one_mul]
      exact hk.lower y
    · rw [indicator_of_notMem hy, mul_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) hk0
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hr (by positivity : 0 ≤ ρ ^ β))
  rw [halfSpaceDiff_eq hρ, halfSpaceDiff_eq hρ]
  refine le_trans ?_ h2
  rw [show β / s * ρ ^ (β - s) * (ρ ^ s * halfLineDiff s (|inner ℝ e y| / ρ) * k y) =
    β / s * ρ ^ β * halfLineDiff s (|inner ℝ e y| / ρ) * k y by rw [hρβ]; ring]
  linarith

/-- **The function `ℓ₊^β` is a strict subsolution** for `β > s`:
`∫ δ(ℓ₊^β, x, y) k(y) dy ≥ c ρ^{β−2s}` for all homogeneous kernels of order `2 s`. -/
theorem exists_le_integral_halfSpace (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hβ : s < β) (hβ1 : β ≤ 1) (hβs : β < 2 * s) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : E → ℝ) (ρ : ℝ) (e : E), IsStableKernel (2 * s) lam Lam k → 0 < ρ →
      ρ ≤ 1 → ‖e‖ = 1 → c * ρ ^ (β - 2 * s) ≤ ∫ y, halfSpaceDiff β ρ e y * k y := by
  have := nontrivial_euclidean hd
  have hr : 0 < β / s - 1 := sub_pos.2 ((one_lt_div hs).2 hβ)
  have hω : 0 < volume.real (ball (0 : E) 1) := volume_real_ball_pos d
  have h2s : 0 < 2 - 2 * s := by linarith
  refine ⟨(β / s - 1) * ((2 - 2 * s) * lam * ((3 : ℝ) ^ (-((d : ℝ) + 2 * s)) *
    volume.real (ball (0 : E) 1))), by positivity, fun k ρ e hk hρ hρ1 he ↦ ?_⟩
  have i1 := hk.integrable_halfSpaceDiff hd hs1 hl.le hs.le hs1.le (by linarith) hρ hρ1 he.le
  have i2 := hk.integrable_halfSpaceDiff hd hs1 hl.le (hs.le.trans hβ.le) hβ1 hβs hρ hρ1 he.le
  set B : Set E := ball ((2 * ρ) • e) ρ with hB
  have hn : ‖(2 * ρ) • e‖ = 2 * ρ := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
  have hB1 (y : E) (hy : y ∈ B) : ρ ≤ ‖y‖ := by
    linarith [norm_sub_norm_le ((2 * ρ) • e) y, mem_ball_iff_norm'.1 hy]
  have hB2 (y : E) (hy : y ∈ B) : ‖y‖ ≤ 3 * ρ := by
    linarith [norm_sub_norm_le y ((2 * ρ) • e), mem_ball_iff_norm.1 hy]
  have hB3 (y : E) (hy : y ∈ B) : ρ ≤ |inner ℝ e y| := by
    have h1 := real_inner_le_norm e ((2 * ρ) • e - y)
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he] at h1
    linarith [le_abs_self (inner ℝ e y), mem_ball_iff_norm'.1 hy]
  have i3 : Integrable fun y ↦ (β / s - 1) * ρ ^ β * ((2 - 2 * s) * lam) *
      B.indicator (nlKernel d (2 * s)) y :=
    ((integrable_indicator_iff measurableSet_ball).2
      (integrableOn_nlKernel_of_subset hd (by linarith) hρ hB1)).const_mul _
  have h5 := integral_mono ((i1.const_mul (β / s * ρ ^ (β - s))).add i3) i2
    (hk.le_halfSpaceDiff_mul hs hs1 hl.le hβ.le hρ hB3)
  simp only [Pi.add_apply] at h5
  rw [integral_add (i1.const_mul _) i3, integral_const_mul, integral_const_mul,
    hk.integral_halfSpace_eq_zero hd hs hs1 hl.le hρ hρ1 he.le, mul_zero, zero_add,
    integral_indicator measurableSet_ball] at h5
  refine le_trans ?_ h5
  have h6 := le_setIntegral_ball_nlKernel hd (by linarith : 0 < 2 * s) hρ hB1 hB2
  rw [Measure.real, volume_ball_eq _ hρ, ENNReal.toReal_ofReal (by positivity)] at h6
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h6
    (by positivity : 0 ≤ (β / s - 1) * ρ ^ β * ((2 - 2 * s) * lam)))
  rw [Real.mul_rpow (by norm_num) hρ.le,
    show β - 2 * s = β + (-((d : ℝ) + 2 * s) + d) by ring, Real.rpow_add hρ, Real.rpow_add hρ,
    Real.rpow_natCast]
  ring

end EllipticRegularity
