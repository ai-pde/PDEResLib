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
  have hpow : ∀ (r : ℝ) (y : E), y ≠ 0 → ‖y‖ ^ r * nlKernel d σ y = ‖y‖ ^ (r - σ - d) :=
    fun r y hy ↦ by
      rw [nlKernel, ← Real.rpow_add (norm_pos_iff.2 hy)]
      congr 1
      ring
  have hne : ∀ᵐ y : E, y ≠ 0 := by
    have := nontrivial_euclidean hd
    exact compl_mem_ae_iff.2 (measure_singleton 0)
  have hn : ∀ y : E, ‖min (‖y‖ ^ p) (‖y‖ ^ q) * nlKernel d σ y‖ =
      min (‖y‖ ^ p) (‖y‖ ^ q) * nlKernel d σ y := fun y ↦
    Real.norm_of_nonneg (mul_nonneg (by positivity) (nlKernel_nonneg σ y))
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_ball_rpow (d := d) hd (b := p - σ) (r := 1) (by linarith)
      one_pos).mono'
      hm.aestronglyMeasurable (ae_restrict_of_ae (hne.mono fun y hy ↦ ?_))
    rw [hn, ← hpow p y hy]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (nlKernel_nonneg σ y)
  · refine (integrableOn_compl_ball_rpow (d := d) hd (b := σ - q) (r := 1) (by linarith)
      one_pos).mono' hm.aestronglyMeasurable (ae_restrict_of_ae (hne.mono fun y hy ↦ ?_))
    rw [hn, show -((d : ℝ) + (σ - q)) = q - σ - d by ring, ← hpow q y hy]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (nlKernel_nonneg σ y)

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

/-! ### Second differences of powers of an affine function -/

/-- The second difference of `(ρ + ⟨e, z − x⟩)₊^β` at `x`. -/
def halfSpaceDiff (β ρ : ℝ) (e y : E) : ℝ :=
  max (ρ + inner ℝ e y) 0 ^ β + max (ρ - inner ℝ e y) 0 ^ β - 2 * ρ ^ β

/-- The second difference in terms of the function on the half line. -/
theorem halfSpaceDiff_eq {ρ : ℝ} (hρ : 0 < ρ) (β : ℝ) (e y : E) :
    halfSpaceDiff β ρ e y = ρ ^ β * halfLineDiff β (|inner ℝ e y| / ρ) := by
  have key : ∀ t : ℝ, 0 ≤ t → max (ρ + t) 0 ^ β + max (ρ - t) 0 ^ β - 2 * ρ ^ β =
      ρ ^ β * halfLineDiff β (t / ρ) := fun t ht ↦ by
    have e1 : max (ρ + t) 0 = ρ * (1 + t / ρ) := by
      rw [max_eq_left (by linarith)]
      field_simp
    have e2 : max (ρ - t) 0 = ρ * max (1 - t / ρ) 0 := by
      rw [mul_max_of_nonneg _ _ hρ.le, mul_zero]
      congr 1
      field_simp
    rw [e1, e2, Real.mul_rpow hρ.le (by positivity), Real.mul_rpow hρ.le (le_max_right _ _),
      halfLineDiff]
    ring
  rcases le_total 0 (inner ℝ e y) with h | h
  · rw [halfSpaceDiff, key _ h, abs_of_nonneg h]
  · rw [halfSpaceDiff, abs_of_nonpos h, ← key _ (neg_nonneg.2 h), sub_neg_eq_add,
      ← sub_eq_add_neg]
    ring

/-- The bound `|(1 + t)^β + (1 − t)₊^β − 2| ≤ 16 min(t², t^β)`. -/
theorem abs_halfLineDiff_le_min (hβ : 0 ≤ β) (hβ1 : β ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |halfLineDiff β t| ≤ 16 * min (t ^ (2 : ℝ)) (t ^ β) := by
  rw [Real.rpow_two, mul_min_of_nonneg _ _ (by norm_num)]
  rcases le_or_gt t (1 / 2) with h | h
  · have h1 := abs_halfLineDiff_le hβ hβ1 (t := t) (by rwa [abs_of_nonneg ht])
    refine le_min (by nlinarith [sq_nonneg t]) (h1.trans ?_)
    rcases ht.eq_or_lt with rfl | ht0
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    have h2 : t ^ (2 : ℝ) ≤ t ^ β :=
      Real.rpow_le_rpow_of_exponent_ge ht0 (by linarith) (by linarith)
    rw [Real.rpow_two] at h2
    nlinarith [sq_nonneg t]
  · have ht0 : 0 < t := by linarith
    have h2 : (1 + t) ^ β ≤ 1 + t ^ β := by
      have := Real.rpow_add_le_add_rpow (p := β) zero_le_one ht hβ hβ1
      rwa [Real.one_rpow] at this
    have h3 : max (1 - t) 0 ^ β ≤ 1 :=
      Real.rpow_le_one (le_max_right _ _) (max_le (by linarith) zero_le_one) hβ
    have h4 : 0 ≤ max (1 - t) 0 ^ β := Real.rpow_nonneg (le_max_right _ _) _
    have h5 : 1 ≤ (1 + t) ^ β := Real.one_le_rpow (by linarith) hβ
    have h6 : 1 / 2 ≤ t ^ β := by
      have a1 : ((1 : ℝ) / 2) ^ (1 : ℝ) ≤ (1 / 2) ^ β :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ1
      rw [Real.rpow_one] at a1
      exact a1.trans (Real.rpow_le_rpow (by norm_num) h.le hβ)
    have h7 : |halfLineDiff β t| ≤ max 1 (t ^ β) := by
      rw [halfLineDiff, abs_le]
      constructor
      · linarith [le_max_left 1 (t ^ β)]
      · linarith [le_max_right 1 (t ^ β)]
    refine le_min (h7.trans (max_le (by nlinarith) ?_)) (h7.trans (max_le (by linarith)
      (by linarith)))
    rcases le_total t 1 with h8 | h8
    · exact (Real.rpow_le_one ht h8 hβ).trans (by nlinarith)
    · have := Real.rpow_le_rpow_of_exponent_le h8 (by linarith : β ≤ 2)
      rw [Real.rpow_two] at this
      nlinarith [sq_nonneg t]

/-- The bound of the second difference, for `ρ ≤ 1` and `‖e‖ ≤ 1`. -/
theorem abs_halfSpaceDiff_le (hβ : 0 ≤ β) (hβ1 : β ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {e : E}
    (he : ‖e‖ ≤ 1) (y : E) :
    |halfSpaceDiff β ρ e y| ≤ 16 * ρ ^ (-2 : ℝ) * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ β) := by
  have ht : |inner ℝ e y| ≤ ‖y‖ :=
    (abs_real_inner_le_norm e y).trans (mul_le_of_le_one_left (norm_nonneg y) he)
  have ht' : |inner ℝ e y| / ρ ≤ ‖y‖ / ρ := by gcongr
  have h0 : 0 ≤ |inner ℝ e y| / ρ := by positivity
  have h1 := abs_halfLineDiff_le_min hβ hβ1 h0
  have h2 : ρ ^ β ≤ 1 := Real.rpow_le_one hρ.le hρ1 hβ
  have hb : ∀ r : ℝ, 0 ≤ r → r ≤ 2 →
      (|inner ℝ e y| / ρ) ^ r ≤ ρ ^ (-2 : ℝ) * ‖y‖ ^ r := fun r hr hr2 ↦ by
    refine (Real.rpow_le_rpow h0 ht' hr).trans ?_
    rw [Real.div_rpow (norm_nonneg y) hρ.le, div_eq_mul_inv, ← Real.rpow_neg hρ.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
      (by positivity)
  rw [halfSpaceDiff_eq hρ, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (abs_nonneg _) h2).trans (h1.trans ?_)
  rw [mul_assoc, mul_min_of_nonneg _ _ (by positivity : 0 ≤ ρ ^ (-2 : ℝ))]
  exact mul_le_mul_of_nonneg_left (min_le_min (hb 2 (by norm_num) le_rfl) (hb β hβ (by linarith)))
    (by norm_num)

/-- The second difference is measurable. -/
theorem measurable_halfSpaceDiff (β ρ : ℝ) (e : E) : Measurable (halfSpaceDiff β ρ e) := by
  unfold halfSpaceDiff
  fun_prop

/-- **The function `ℓ₊^s` is a solution** for all homogeneous kernels of order `2 s`. -/
theorem IsStableKernel.integral_halfSpace_eq_zero (hk : IsStableKernel (2 * s) lam Lam k)
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 ≤ lam) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {e : E} (he : ‖e‖ ≤ 1) : ∫ y, halfSpaceDiff s ρ e y * k y = 0 := by
  have := nontrivial_euclidean hd
  have hint := (hk.integrable_mul_of_le hd (by linarith) hl (p := 2) (q := s) (by linarith)
    (by linarith) (measurable_halfSpaceDiff s ρ e).aestronglyMeasurable
    (abs_halfSpaceDiff_le hs.le hs1.le hρ hρ1 he)).1
  rw [integral_eq_integral_toSphere_integral_Ioi volume hint]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.zero_apply]
  set c : ℝ := |inner ℝ e (ω : E)| / ρ with hc
  have hpt : ∀ r ∈ Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) •
      (halfSpaceDiff s ρ e (r • (ω : E)) * k (r • (ω : E))) =
        ρ ^ s * k ω * (halfLineDiff s (c * r) * r ^ (-1 - 2 * s)) := fun r hr ↦ by
    have hr0 : 0 < r := hr
    rw [halfSpaceDiff_eq hρ, hk.map_smul r _ hr0, inner_smul_right, abs_mul, abs_of_pos hr0,
      finrank_euclideanSpace_fin, smul_eq_mul, show r * |inner ℝ e (ω : E)| / ρ = c * r by
        rw [hc]; ring]
    have h1 : r ^ (d - 1) * r ^ (-((d : ℝ) + 2 * s)) = r ^ (-1 - 2 * s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0, Nat.cast_sub hd]
      congr 1
      push_cast
      ring
    rw [← h1]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  have hc0 : 0 ≤ c := by positivity
  rcases hc0.eq_or_lt with h0 | hcpos
  · rw [← h0]
    simp only [zero_mul]
    have : halfLineDiff s 0 = 0 := by
      rw [halfLineDiff, add_zero, sub_zero, max_eq_left zero_le_one, Real.one_rpow]
      norm_num
    rw [this]
    simp
  · have h2 := integral_comp_mul_left_Ioi (fun t ↦ halfLineDiff s t * t ^ (-1 - 2 * s)) 0 hcpos
    rw [mul_zero, integral_halfLine_eq_zero hs hs1, smul_zero] at h2
    have h3 : ∀ r ∈ Ioi (0 : ℝ), halfLineDiff s (c * r) * r ^ (-1 - 2 * s) =
        (c ^ (-1 - 2 * s))⁻¹ * (halfLineDiff s (c * r) * (c * r) ^ (-1 - 2 * s)) := fun r hr ↦ by
      have hr0 : 0 < r := hr
      have : c ^ (-1 - 2 * s) ≠ 0 := by positivity
      rw [Real.mul_rpow hcpos.le hr0.le]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi h3, integral_const_mul, h2, mul_zero, mul_zero]

/-- **Convexity in the exponent**: for `0 < s ≤ β`, the second differences of `t₊^β` at `1` are at
least `β/s` times those of `t₊^s`, with a gain for `t ≥ 1`. -/
theorem le_halfLineDiff (hs : 0 < s) (hβ : s ≤ β) {t : ℝ} (ht : 0 ≤ t) :
    β / s * halfLineDiff s t + (β / s - 1) * (Ici (1 : ℝ)).indicator (fun _ ↦ 1) t ≤
      halfLineDiff β t := by
  have hβ0 : 0 < β := hs.trans_le hβ
  have hr : 1 ≤ β / s := (one_le_div hs).2 hβ
  have key : ∀ a : ℝ, 0 ≤ a → 1 + β / s * (a ^ s - 1) ≤ a ^ β := fun a ha ↦ by
    have h1 := one_add_mul_self_le_rpow_one_add (s := a ^ s - 1)
      (by linarith [Real.rpow_nonneg ha s]) hr
    rwa [add_sub_cancel, ← Real.rpow_mul ha, mul_div_cancel₀ _ hs.ne'] at h1
  have h1 := key (1 + t) (by linarith)
  rw [halfLineDiff, halfLineDiff]
  by_cases h : 1 ≤ t
  · rw [indicator_of_mem (mem_Ici.2 h), max_eq_right (by linarith), Real.zero_rpow hs.ne',
      Real.zero_rpow hβ0.ne']
    linarith
  · rw [indicator_of_notMem (by simpa using h)]
    linarith [key (max (1 - t) 0) (le_max_right _ _)]

/-- **The function `ℓ₊^β` is a strict subsolution** for `β > s`:
`∫ δ(ℓ₊^β, x, y) k(y) dy ≥ c ρ^{β−2s}` for all homogeneous kernels of order `2 s`. -/
theorem exists_le_integral_halfSpace (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hβ : s < β) (hβ1 : β ≤ 1) (hβs : β < 2 * s) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : E → ℝ) (ρ : ℝ) (e : E), IsStableKernel (2 * s) lam Lam k → 0 < ρ →
      ρ ≤ 1 → ‖e‖ = 1 → c * ρ ^ (β - 2 * s) ≤ ∫ y, halfSpaceDiff β ρ e y * k y := by
  have := nontrivial_euclidean hd
  have hr : 0 < β / s - 1 := by
    rw [sub_pos, one_lt_div hs]
    exact hβ
  have hω : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨(β / s - 1) * ((2 - 2 * s) * lam * ((3 : ℝ) ^ (-((d : ℝ) + 2 * s)) *
    volume.real (ball (0 : E) 1))), mul_pos hr (mul_pos (mul_pos (by linarith) hl) (by positivity)),
    fun k ρ e hk hρ hρ1 he ↦ ?_⟩
  have i1 := (hk.integrable_mul_of_le hd (by linarith) hl.le (p := 2) (q := s) (by linarith)
    (by linarith) (measurable_halfSpaceDiff s ρ e).aestronglyMeasurable
    (abs_halfSpaceDiff_le hs.le hs1.le hρ hρ1 he.le)).1
  have i2 := (hk.integrable_mul_of_le hd (by linarith) hl.le (p := 2) (q := β) (by linarith)
    (by linarith) (measurable_halfSpaceDiff β ρ e).aestronglyMeasurable
    (abs_halfSpaceDiff_le (hs.le.trans hβ.le) hβ1 hρ hρ1 he.le)).1
  set B : Set E := ball ((2 * ρ) • e) ρ with hB
  have hn : ‖(2 * ρ) • e‖ = 2 * ρ := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by
    linarith)]
  have hB1 : ∀ y ∈ B, ρ ≤ ‖y‖ := fun y hy ↦ by
    rw [hB, mem_ball, dist_eq_norm, norm_sub_rev] at hy
    linarith [norm_sub_norm_le ((2 * ρ) • e) y]
  have hB2 : ∀ y ∈ B, ‖y‖ ≤ 3 * ρ := fun y hy ↦ by
    rw [hB, mem_ball, dist_eq_norm] at hy
    linarith [norm_sub_norm_le y ((2 * ρ) • e)]
  have hB3 : ∀ y ∈ B, 1 ≤ |inner ℝ e y| / ρ := fun y hy ↦ by
    rw [one_le_div hρ]
    rw [hB, mem_ball, dist_eq_norm] at hy
    have h1 : inner ℝ e y = 2 * ρ + inner ℝ e (y - (2 * ρ) • e) := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring
    have h2 := (abs_real_inner_le_norm e (y - (2 * ρ) • e)).trans_eq (by rw [he, one_mul])
    refine le_trans ?_ (le_abs_self _)
    rw [h1]
    linarith [(abs_le.1 h2).1]
  have iB : IntegrableOn (nlKernel d (2 * s)) B :=
    integrableOn_nlKernel_of_subset hd (by linarith) hρ hB1
  have i3 : Integrable fun y ↦ (β / s - 1) * ρ ^ β * ((2 - 2 * s) * lam) *
      B.indicator (nlKernel d (2 * s)) y :=
    ((integrable_indicator_iff measurableSet_ball).2 iB).const_mul _
  have hle : ∀ y, β / s * ρ ^ (β - s) * (halfSpaceDiff s ρ e y * k y) +
      (β / s - 1) * ρ ^ β * ((2 - 2 * s) * lam) * B.indicator (nlKernel d (2 * s)) y ≤
        halfSpaceDiff β ρ e y * k y := fun y ↦ by
    have hk0 := hk.nonneg (by linarith) hl.le y
    have h1 := le_halfLineDiff hs hβ.le (t := |inner ℝ e y| / ρ) (by positivity)
    have hρβ : ρ ^ (β - s) * ρ ^ s = ρ ^ β := by rw [← Real.rpow_add hρ, sub_add_cancel]
    have hρβ0 : 0 < ρ ^ β := by positivity
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hρβ0.le) hk0
    rw [halfSpaceDiff_eq hρ, halfSpaceDiff_eq hρ]
    refine le_trans ?_ h2
    have h3 : B.indicator (nlKernel d (2 * s)) y * ((2 - 2 * s) * lam) ≤
        (Ici (1 : ℝ)).indicator (fun _ ↦ 1) (|inner ℝ e y| / ρ) * k y := by
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy, indicator_of_mem (mem_Ici.2 (hB3 y hy)), one_mul, mul_comm]
        exact hk.lower y
      · rw [indicator_of_notMem hy, zero_mul]
        exact mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) hk0
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos hr hρβ0).le
    calc _ = β / s * (ρ ^ (β - s) * ρ ^ s) * halfLineDiff s (|inner ℝ e y| / ρ) * k y +
          (β / s - 1) * ρ ^ β * (B.indicator (nlKernel d (2 * s)) y * ((2 - 2 * s) * lam)) := by
          ring
      _ ≤ β / s * (ρ ^ (β - s) * ρ ^ s) * halfLineDiff s (|inner ℝ e y| / ρ) * k y +
          (β / s - 1) * ρ ^ β *
            ((Ici (1 : ℝ)).indicator (fun _ ↦ 1) (|inner ℝ e y| / ρ) * k y) := by linarith
      _ = _ := by rw [hρβ]; ring
  have h5 := integral_mono ((i1.const_mul (β / s * ρ ^ (β - s))).add i3) i2 hle
  simp only [Pi.add_apply] at h5
  rw [integral_add (i1.const_mul _) i3, integral_const_mul, integral_const_mul,
    hk.integral_halfSpace_eq_zero hd hs hs1 hl.le hρ hρ1 he.le, mul_zero, zero_add,
    integral_indicator measurableSet_ball] at h5
  refine le_trans ?_ h5
  have h6 := le_setIntegral_ball_nlKernel hd (by linarith : 0 < 2 * s) hρ hB1 hB2
  have h7 : volume.real (ball (0 : E) ρ) = ρ ^ d * volume.real (ball (0 : E) 1) := by
    rw [Measure.real, Measure.addHaar_ball_of_pos _ _ hρ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, Measure.real]
  have h8 : (3 * ρ) ^ (-((d : ℝ) + 2 * s)) * (ρ ^ d * volume.real (ball (0 : E) 1)) =
      ρ ^ (-(2 * s)) * ((3 : ℝ) ^ (-((d : ℝ) + 2 * s)) * volume.real (ball (0 : E) 1)) := by
    rw [Real.mul_rpow (by norm_num) hρ.le, ← Real.rpow_natCast,
      show ρ ^ (-(2 * s)) = ρ ^ (-((d : ℝ) + 2 * s)) * ρ ^ (d : ℝ) by
        rw [← Real.rpow_add hρ]; congr 1; ring]
    ring
  rw [h7, h8] at h6
  have h9 : ρ ^ (β - 2 * s) = ρ ^ β * ρ ^ (-(2 * s)) := by
    rw [← Real.rpow_add hρ]
    congr 1
  have h10 := mul_le_mul_of_nonneg_left h6 (mul_pos (mul_pos hr (by positivity : 0 < ρ ^ β))
    (mul_pos (by linarith : 0 < 2 - 2 * s) hl)).le
  refine le_trans (le_of_eq ?_) h10
  rw [h9]
  ring

end EllipticRegularity
