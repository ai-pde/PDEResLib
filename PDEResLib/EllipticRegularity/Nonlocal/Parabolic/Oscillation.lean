import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.Positivity

/-!
# Decay of the oscillation for parabolic fractional De Giorgi classes
 The class `pfdgClass s μ H N t₀ x₀ R` consists of the functions `u` for which `u − N t` and `−u − N
t` are in the upper parabolic class on the cylinder `[t₀ − R^{2s}, t₀] × B_R(x₀)`. The number `N` is
a bound of the right-hand side of the equation.

If `|u| ≤ M` on the cylinder, `Tail(u(t); x₀, R) ≤ M` for almost every `t` and `N R^{2s} ≤ M`, then
for `r ≤ R/2` there is a constant `c` with

  `|u − c| ≤ C (r/R)^α M` on `[t₀ − r^{2s}, t₀] × B_r(x₀)`.

The bounds hold at every time, for almost every point. The iteration is done at a fixed centre, so
that all `0 < s < 1` can be treated in the same way.

## References

* L. Caffarelli, C. H. Chan, A. Vasseur, *Regularity theory for parabolic nonlinear integral
  operators*, J. Amer. Math. Soc. 24 (2011).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s μ H : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The parabolic fractional De Giorgi class** on the cylinder `[t₀ − R^{2s}, t₀] × B_R(x₀)`, for
equations with right-hand sides bounded by `N`: the functions `u − N t` and `−u − N t` are in the
upper class. -/
def pfdgClass (s μ H N t₀ : ℝ) (x₀ : E) (R : ℝ) : Set (ℝ → E → ℝ) :=
  {u | Measurable (Function.uncurry u) ∧
    MemPFDGPlus s μ H (Icc (t₀ - R ^ (2 * s)) t₀) (ball x₀ R) (fun t x ↦ u t x - N * t) ∧
      MemPFDGPlus s μ H (Icc (t₀ - R ^ (2 * s)) t₀) (ball x₀ R) fun t x ↦ -u t x - N * t}

/-- The class is stable under `u ↦ −u`. -/
theorem neg_mem_pfdgClass {N t₀ R : ℝ} {x₀ : E} {u : ℝ → E → ℝ}
    (h : u ∈ pfdgClass s μ H N t₀ x₀ R) : (fun t x ↦ -u t x) ∈ pfdgClass s μ H N t₀ x₀ R :=
  ⟨h.1.neg, h.2.2, by simpa only [neg_neg] using h.2.1⟩

/-- Increasing affine maps multiply the bound of the right-hand side. -/
theorem affine_mem_pfdgClass {N t₀ R : ℝ} {x₀ : E} {u : ℝ → E → ℝ}
    (h : u ∈ pfdgClass s μ H N t₀ x₀ R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun t x ↦ a * u t x + b) ∈ pfdgClass s μ H (a * N) t₀ x₀ R := by
  exact ⟨(h.1.const_mul a).add_const b, (h.2.1.affine ha b).congr fun t x ↦ by ring,
    (h.2.2.affine ha (-b)).congr fun t x ↦ by ring⟩

/-- Restriction to a smaller cylinder with the same centre. -/
theorem pfdgClass_mono (hs : 0 < s) {N t₀ r R : ℝ} {x₀ : E} (hr : 0 ≤ r) (hrR : r ≤ R) :
    pfdgClass s μ H N t₀ x₀ R ⊆ pfdgClass s μ H N t₀ x₀ r := fun _ h ↦
  ⟨h.1, h.2.1.mono (Icc_sub_rpow_subset hs hr hrR t₀) (ball_subset_ball hrR),
    h.2.2.mono (Icc_sub_rpow_subset hs hr hrR t₀) (ball_subset_ball hrR)⟩

/-- The change of variables in time maps the unit time interval into `[t₀ − R^{2s}, t₀]`. -/
private theorem add_rpow_mul_mem_Icc {t₀ R τ : ℝ} (hR : 0 < R)
    (hτ : τ ∈ Icc (0 - (1 : ℝ) ^ (2 * s)) 0) :
    t₀ + R ^ (2 * s) * τ ∈ Icc (t₀ - R ^ (2 * s)) t₀ := by
  have hl : 0 < R ^ (2 * s) := by positivity
  rw [Real.one_rpow, zero_sub] at hτ
  exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩

/-- **Rescaling to the unit cylinder**. -/
theorem comp_affine_mem_pfdgClass {N t₀ R : ℝ} {x₀ : E} (hR : 0 < R) {u : ℝ → E → ℝ}
    (h : u ∈ pfdgClass s μ H N t₀ x₀ R) :
    (fun τ y ↦ u (t₀ + R ^ (2 * s) * τ) (x₀ + R • y)) ∈
      pfdgClass s μ H (N * R ^ (2 * s)) 0 (0 : E) 1 := by
  have hB : ∀ y ∈ ball (0 : E) 1, x₀ + R • y ∈ ball x₀ R := fun y hy ↦ by
    simpa only [mul_one] using add_smul_mem_ball hR x₀ hy
  have hI := fun τ ↦ add_rpow_mul_mem_Icc (s := s) (t₀ := t₀) (τ := τ) hR
  have hum := h.1
  exact ⟨by fun_prop,
    ((h.2.1.comp_affine hR t₀ x₀ hI hB).affine one_pos (N * t₀)).congr fun t x ↦ by ring,
    ((h.2.2.comp_affine hR t₀ x₀ hI hB).affine one_pos (N * t₀)).congr fun t x ↦ by ring⟩

/-- **Change of variables on cylinders** for properties which hold at every time for almost every
point. -/
theorem forall_ae_cylinder_iff {t₀ R ρ : ℝ} {x₀ : E} (hR : 0 < R) (hρ : 0 < ρ)
    {P : ℝ → E → Prop} :
    (∀ t ∈ Icc (t₀ - (R * ρ) ^ (2 * s)) t₀, ∀ᵐ x ∂volume.restrict (ball x₀ (R * ρ)), P t x) ↔
      ∀ τ ∈ Icc (0 - ρ ^ (2 * s)) 0, ∀ᵐ y ∂volume.restrict (ball (0 : E) ρ),
        P (t₀ + R ^ (2 * s) * τ) (x₀ + R • y) := by
  have h1 : Icc (t₀ - (R * ρ) ^ (2 * s)) t₀ =
      (fun τ ↦ t₀ + R ^ (2 * s) * τ) '' Icc (0 - ρ ^ (2 * s)) 0 := by
    rw [image_time_affine_Icc (by positivity), Real.mul_rpow hR.le hρ.le]
    ring_nf
  rw [h1, forall_mem_image]
  exact forall₂_congr fun τ _ ↦ ae_restrict_cyl_iff (G := euclidean d) hR hρ

/-- The tails under rescaling to the unit cylinder. -/
theorem ae_fractionalTail_comp_affine_le {t₀ R ρ : ℝ} {x₀ : E} (hR : 0 < R) (hρ : 0 ≤ ρ)
    {f : ℝ → E → ℝ} {T : ℝ≥0∞}
    (h : ∀ᵐ t ∂volume.restrict (Icc (t₀ - R ^ (2 * s)) t₀),
      fractionalTail d s (f t) x₀ (R * ρ) ≤ T) :
    ∀ᵐ τ ∂volume.restrict (Icc (0 - (1 : ℝ) ^ (2 * s)) 0),
      fractionalTail d s (fun y ↦ f (t₀ + R ^ (2 * s) * τ) (x₀ + R • y)) 0 ρ ≤ T := by
  filter_upwards [ae_restrict_comp_affine t₀ (by positivity : 0 < R ^ (2 * s)) measurableSet_Icc
    measurableSet_Icc (fun τ ↦ add_rpow_mul_mem_Icc hR) h] with τ h2
  have h1 := fractionalTail_comp_affine (s := s) (f (t₀ + R ^ (2 * s) * τ)) x₀ 0 hR hρ
  rw [smul_zero, add_zero] at h1
  exact h1.trans_le h2

/-- **The dichotomy at unit scale**: if `|w| ≤ 1` on `[−1, 0] × B_1` and the tails of `(±w − 1)₊`
are small, then `w ≤ 1 − θ` or `−w ≤ 1 − θ` on `[−2^{−2s}, 0] × B_{1/2}`, if the bound `N` of the
right-hand side is at most `θ`. -/
theorem exists_dichotomy_pfdgClass (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hμ : 0 < μ)
    (hH : 0 ≤ H) :
    ∃ θ ε₀ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < ε₀ ∧ ∀ N, 0 ≤ N → N ≤ θ → ∀ w ∈ pfdgClass s μ H N 0 (0 : E) 1,
      (∀ t ∈ Icc (0 - (1 : ℝ) ^ (2 * s)) 0, ∀ᵐ y ∂volume.restrict (ball (0 : E) 1),
        w t y ≤ 1 ∧ -w t y ≤ 1) →
      (∀ᵐ t ∂volume.restrict (Icc (0 - (1 : ℝ) ^ (2 * s)) 0),
        fractionalTail d s (fun y ↦ max (w t y - 1) 0) 0 1 ≤ ENNReal.ofReal ε₀) →
      (∀ᵐ t ∂volume.restrict (Icc (0 - (1 : ℝ) ^ (2 * s)) 0),
        fractionalTail d s (fun y ↦ max (-w t y - 1) 0) 0 1 ≤ ENNReal.ofReal ε₀) →
      (∀ t ∈ Icc (0 - (1 / 2 : ℝ) ^ (2 * s)) 0, ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)),
        w t y ≤ 1 - θ) ∨
      ∀ t ∈ Icc (0 - (1 / 2 : ℝ) ^ (2 * s)) 0, ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)),
        -w t y ≤ 1 - θ := by
  have hq : (1 / 2 : ℝ) ^ (2 * s) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hq0 : 0 < (1 / 2 : ℝ) ^ (2 * s) := by positivity
  obtain ⟨θ, ε₀, hθ, hθ1, hε₀, h⟩ := exists_decay_of_memPFDGPlus (d := d) hd hs hs1 hμ hH
    (μ₀ := 1 / 2) (τ₀ := 1 - (1 / 2) ^ (2 * s)) (S := 1) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  -- the bound for one sign, from information at the initial time
  have key : ∀ N, 0 ≤ N → N ≤ θ / 2 → ∀ w ∈ pfdgClass s μ H N 0 (0 : E) 1,
      (∀ t ∈ Icc (0 - (1 : ℝ) ^ (2 * s)) 0, ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), w t y ≤ 1) →
      (∀ᵐ t ∂volume.restrict (Icc (0 - (1 : ℝ) ^ (2 * s)) 0),
        fractionalTail d s (fun y ↦ max (w t y - 1) 0) 0 1 ≤ ENNReal.ofReal ε₀) →
      ENNReal.ofReal (1 / 2) * volume (ball (0 : E) 1) ≤
        volume {y | y ∈ ball (0 : E) 1 ∧ w (-1) y ≤ 0} →
      ∀ t ∈ Icc (0 - (1 / 2 : ℝ) ^ (2 * s)) 0, ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)),
        w t y ≤ 1 - θ / 2 := by
    intro N hN hNθ w hw h1 htail hmeas t ht
    obtain ⟨hwm, hw', -⟩ := hw
    rw [Real.one_rpow, zero_sub] at h1 htail hw'
    have hI : ∀ τ ∈ Icc (0 : ℝ) 1, -1 + τ ∈ Icc (-1 : ℝ) 0 := fun τ hτ ↦
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h2 := h (fun τ x ↦ w (-1 + τ) x - N * τ) (by fun_prop)
      (((hw'.comp_add_time (-1) hI).affine one_pos (-N)).congr fun τ x ↦ by ring)
      (fun τ hτ ↦ (h1 _ (hI τ hτ)).mono fun y hy ↦ by nlinarith [mul_nonneg hN hτ.1])
      (by
        filter_upwards [ae_restrict_comp_affine (-1) one_pos measurableSet_Icc measurableSet_Icc
          (by simpa only [one_mul] using hI) htail, ae_restrict_mem measurableSet_Icc] with τ h3 h4
        rw [one_mul] at h3
        exact (fractionalTail_mono (fun y ↦ abs_le_abs_of_nonneg (le_max_right _ _)
          (max_le_max (by nlinarith [mul_nonneg hN h4.1]) le_rfl)) _ _).trans h3)
      (by simpa only [add_zero, mul_zero, sub_zero] using hmeas) (t + 1)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    filter_upwards [h2] with y hy
    rw [add_comm t 1, neg_add_cancel_left] at hy
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hN]
  refine ⟨θ / 2, ε₀, by positivity, by linarith, hε₀, fun N hN hNθ w hw h1 ht1 ht2 ↦ ?_⟩
  exact (le_measure_nonpos_or_le_measure_neg_nonpos volume le_rfl (ball (0 : E) 1) (w (-1))).imp
    (key N hN hNθ w hw (fun t ht ↦ (h1 t ht).mono fun _ h ↦ h.1) ht1)
    (key N hN hNθ _ (neg_mem_pfdgClass hw) (fun t ht ↦ (h1 t ht).mono fun _ h ↦ h.2) ht2)

/-- **One step of the decay of the oscillation**: if `a ≤ u ≤ b` on the cylinder of radius `r` and
the tails of the normalized excesses are small, then on the cylinder of radius `r/2` the function
lies in a subinterval of length `ω'`, for any `ω' ∈ [(1 − θ/2)(b − a), b − a]`. -/
private theorem oscillation_step {θ ε₀ N t₀ r a b ω ω' : ℝ} {x₀ : E}
    (hdich : ∀ N, 0 ≤ N → N ≤ θ → ∀ w ∈ pfdgClass s μ H N 0 (0 : E) 1,
      (∀ t ∈ Icc (0 - (1 : ℝ) ^ (2 * s)) 0, ∀ᵐ y ∂volume.restrict (ball (0 : E) 1),
        w t y ≤ 1 ∧ -w t y ≤ 1) →
      (∀ᵐ t ∂volume.restrict (Icc (0 - (1 : ℝ) ^ (2 * s)) 0),
        fractionalTail d s (fun y ↦ max (w t y - 1) 0) 0 1 ≤ ENNReal.ofReal ε₀) →
      (∀ᵐ t ∂volume.restrict (Icc (0 - (1 : ℝ) ^ (2 * s)) 0),
        fractionalTail d s (fun y ↦ max (-w t y - 1) 0) 0 1 ≤ ENNReal.ofReal ε₀) →
      (∀ t ∈ Icc (0 - (1 / 2 : ℝ) ^ (2 * s)) 0, ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)),
        w t y ≤ 1 - θ) ∨
      ∀ t ∈ Icc (0 - (1 / 2 : ℝ) ^ (2 * s)) 0, ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)),
        -w t y ≤ 1 - θ)
    (hs : 0 < s) (hr : 0 < r) {u : ℝ → E → ℝ} (hu : u ∈ pfdgClass s μ H N t₀ x₀ r)
    (hω : 0 < ω) (hN : 0 ≤ N) (hNθ : 2 / ω * N * r ^ (2 * s) ≤ θ)
    (hab : b - a = ω) (hω' : (1 - θ / 2) * ω ≤ ω') (hω'' : ω' ≤ ω)
    (h : ∀ t ∈ Icc (t₀ - r ^ (2 * s)) t₀, ∀ᵐ y ∂volume.restrict (ball x₀ r),
      a ≤ u t y ∧ u t y ≤ b)
    (ht1 : ∀ᵐ t ∂volume.restrict (Icc (t₀ - r ^ (2 * s)) t₀),
      fractionalTail d s (fun y ↦ max (2 * (u t y - b) / ω) 0) x₀ r ≤ ENNReal.ofReal ε₀)
    (ht2 : ∀ᵐ t ∂volume.restrict (Icc (t₀ - r ^ (2 * s)) t₀),
      fractionalTail d s (fun y ↦ max (2 * (-u t y - -a) / ω) 0) x₀ r ≤ ENNReal.ofReal ε₀) :
    ∃ a', a ≤ a' ∧ a' + ω' ≤ b ∧ ∀ t ∈ Icc (t₀ - (r / 2) ^ (2 * s)) t₀,
      ∀ᵐ y ∂volume.restrict (ball x₀ (r / 2)), a' ≤ u t y ∧ u t y ≤ a' + ω' := by
  have h' : ∀ t ∈ Icc (t₀ - (r / 2) ^ (2 * s)) t₀, ∀ᵐ y ∂volume.restrict (ball x₀ (r / 2)),
      a ≤ u t y ∧ u t y ≤ b := fun t ht ↦
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith))
      (h t (Icc_sub_rpow_subset hs (by positivity) (by linarith) t₀ ht))
  set v : ℝ → E → ℝ := fun t y ↦ 2 / ω * u t y + -(a + b) / ω with hvdef
  have hv : v ∈ pfdgClass s μ H (2 / ω * N) t₀ x₀ r := affine_mem_pfdgClass hu (by positivity) _
  have hvs : ∀ t y, v t y * ω = 2 * u t y - (a + b) := fun t y ↦ by
    simp only [hvdef]
    field_simp
    ring
  have hv1 : ∀ t ∈ Icc (t₀ - (r * 1) ^ (2 * s)) t₀, ∀ᵐ y ∂volume.restrict (ball x₀ (r * 1)),
      v t y ≤ 1 ∧ -v t y ≤ 1 := by
    rw [mul_one]
    intro t ht
    filter_upwards [h t ht] with y hy
    have := hvs t y
    constructor <;> nlinarith
  have e1 (t : ℝ) (y : E) : 2 * (u t y - b) / ω = v t y - 1 := by
    rw [div_eq_iff hω.ne']
    linarith [hvs t y]
  have e2 (t : ℝ) (y : E) : 2 * (-u t y - -a) / ω = -v t y - 1 := by
    rw [div_eq_iff hω.ne']
    linarith [hvs t y]
  simp only [e1] at ht1
  simp only [e2] at ht2
  have ht1' := ae_fractionalTail_comp_affine_le (ρ := 1) (f := fun t y ↦ max (v t y - 1) 0) hr
    zero_le_one (by simpa only [mul_one] using ht1)
  have ht2' := ae_fractionalTail_comp_affine_le (ρ := 1) (f := fun t y ↦ max (-v t y - 1) 0) hr
    zero_le_one (by simpa only [mul_one] using ht2)
  rcases hdich _ (by positivity) hNθ _ (comp_affine_mem_pfdgClass hr hv)
    ((forall_ae_cylinder_iff (P := fun t y ↦ v t y ≤ 1 ∧ -v t y ≤ 1) hr one_pos).1 hv1) ht1' ht2'
    with hw | hw
  · replace hw := (forall_ae_cylinder_iff (P := fun t y ↦ v t y ≤ 1 - θ) hr one_half_pos).2 hw
    rw [mul_one_div] at hw
    refine ⟨a, le_rfl, by linarith, fun t ht ↦ ?_⟩
    filter_upwards [h' t ht, hw t ht] with y hy hwy
    have := hvs t y
    exact ⟨hy.1, by nlinarith⟩
  · replace hw := (forall_ae_cylinder_iff (P := fun t y ↦ -v t y ≤ 1 - θ) hr one_half_pos).2 hw
    rw [mul_one_div] at hw
    refine ⟨b - ω', by linarith, by linarith, fun t ht ↦ ?_⟩
    filter_upwards [h' t ht, hw t ht] with y hy hwy
    have := hvs t y
    exact ⟨by nlinarith, by linarith [hy.2]⟩

/-- **Choice of the dyadic scale**: for `r ≤ 1/2` there is `k` with `r ≤ 2^{−(k+1)}` and
`η^k ≤ (4r)^α`, `α = log_{1/2} η`. -/
private theorem exists_pow_le_rpow_logb {r η : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) (hη0 : 0 < η)
    (hη1 : η < 1) : ∃ k : ℕ, r ≤ (1 / 2) ^ (k + 1) ∧
      η ^ k ≤ 4 ^ Real.logb (1 / 2) η * r ^ Real.logb (1 / 2) η := by
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (by positivity : 0 < 2 * r) (by linarith)
    one_half_pos one_half_lt_one
  rw [pow_succ] at hk1
  refine ⟨k, by rw [pow_succ]; linarith, ?_⟩
  rw [← Real.mul_rpow (by norm_num) hr.le]
  nth_rw 1 [← Real.rpow_logb (b := 1 / 2) one_half_pos (by norm_num) hη0]
  rw [Real.rpow_pow_comm one_half_pos.le]
  exact Real.rpow_le_rpow (by positivity) (by linarith)
    (Real.logb_pos_of_base_lt_one one_half_pos one_half_lt_one hη0 hη1).le

/-- The constants of the iteration for equations with right-hand side: the constant `K` of
`exists_tail_constants` can be taken so large that `(2/K) 2^{−σk} λ^k ≤ θ`. -/
private theorem exists_tail_constants_rhs {σ C ε₀ θ : ℝ} (hσ : 0 < σ) (hC : 0 < C) (hε₀ : 0 < ε₀)
    (hθ : 0 < θ) :
    ∃ lam K : ℝ, 1 < lam ∧ (1 - θ / 2) * lam ≤ 1 ∧ 2 ≤ K ∧
      (∀ k : ℕ, 2 / K * ((2 : ℝ) ^ (-(σ * k)) * lam ^ k) ≤ θ) ∧ ∀ k : ℕ,
      C * ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(σ * j)) * (2 * (lam ^ (j + 1) - 1)) +
        6 * C ^ 2 * (2 : ℝ) ^ (-(σ * k)) * lam ^ k / K ≤ ε₀ := by
  obtain ⟨lam, K₀, hlam, hθlam, hK₀, hsmall⟩ := exists_tail_constants hσ hC hε₀ hθ
  have hlam0 : 0 < lam := by linarith
  set D := 2 * ε₀ / (6 * C ^ 2) * K₀ with hD
  have hK : K₀ ≤ max K₀ (D / θ) := le_max_left _ _
  refine ⟨lam, max K₀ (D / θ), hlam, hθlam, hK₀.trans hK, fun k ↦ ?_,
    fun k ↦ le_trans (by gcongr) (hsmall k)⟩
  have h1 : 0 ≤ C * ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(σ * j)) * (2 * (lam ^ (j + 1) - 1)) :=
    mul_nonneg hC.le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
      (mul_nonneg two_pos.le (sub_nonneg.2 (one_le_pow₀ hlam.le))))
  have h2 : 6 * C ^ 2 * (2 : ℝ) ^ (-(σ * k)) * lam ^ k / K₀ ≤ ε₀ := by linarith [hsmall k]
  rw [div_le_iff₀ (by linarith)] at h2
  have h3 : 2 * ((2 : ℝ) ^ (-(σ * k)) * lam ^ k) ≤ D := by
    rw [hD, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  exact h3.trans ((div_le_iff₀' hθ).1 (le_max_right _ _))

/-- **Decay of the oscillation at unit scale**: if `|u| ≤ M` on `[−1, 0] × B_1`, the tails of `u(t)`
are at most `M` and `N ≤ M`, then for `r ≤ 1/2` the function `u` is within `C r^α M` of a constant
on `[−r^{2s}, 0] × B_r`. -/
private theorem exists_unit_osc_decay (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hμ : 0 < μ)
    (hH : 0 ≤ H) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ N M : ℝ, 0 ≤ N → N ≤ M → 0 < M → ∀ u ∈ pfdgClass s μ H N 0 (0 : E)
      1,
      (∀ t ∈ Icc (0 - (1 : ℝ) ^ (2 * s)) 0, ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), |u t y| ≤ M) →
      (∀ᵐ t ∂volume.restrict (Icc (0 - (1 : ℝ) ^ (2 * s)) 0),
        fractionalTail d s (u t) 0 1 ≤ ENNReal.ofReal M) → ∀ r, 0 < r → r ≤ 1 / 2 →
      ∃ c : ℝ, ∀ t ∈ Icc (0 - r ^ (2 * s)) 0, ∀ᵐ y ∂volume.restrict (ball (0 : E) r),
        |u t y - c| ≤ C * r ^ α * M := by
  obtain ⟨T, hTσ, hTdef⟩ := exists_fractionalTail d hs
  obtain ⟨θ, ε₀, hθ, hθ1, hε₀, hdich⟩ := exists_dichotomy_pfdgClass (d := d) hd hs hs1 hμ hH
  obtain ⟨lam, K, hlam, hθlam, hK, hgeom, hsmall⟩ :=
    exists_tail_constants_rhs T.σ_pos T.C_pos hε₀ hθ
  rw [hTσ] at hgeom
  have hlam0 : 0 < lam := by linarith
  have h0 : (0 : E) ∈ (euclidean d).cyl (euclidean d).origin (1 / 2) :=
    mem_ball_self (by norm_num)
  -- the cylinders of radius `2^{−(i+1)}`
  have hrad : ∀ i : ℕ, (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := fun i ↦
    pow_le_one₀ (by norm_num) (by norm_num)
  have htime1 (i : ℕ) := Icc_sub_rpow_subset hs (by positivity) (hrad i) 0
  have hη0 : 0 < lam⁻¹ := inv_pos.2 hlam0
  have hη1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  refine ⟨Real.logb (1 / 2) lam⁻¹, K * 4 ^ Real.logb (1 / 2) lam⁻¹,
    Real.logb_pos_of_base_lt_one one_half_pos one_half_lt_one hη0 hη1, by positivity,
    fun N M hN hNM hM0 u hu hM hT r hr hr2 ↦ ?_⟩
  have hiter := exists_nested_bounds (a₀ := -(K * M / 2)) (b₀ := K * M / 2)
    (P := fun i a b ↦ b - a = K * M / lam ^ i ∧ ∀ t ∈ Icc (0 - ((1 / 2 : ℝ) ^ (i + 1)) ^ (2 * s)) 0,
      ∀ᵐ y ∂volume.restrict (ball (0 : E) ((1 / 2) ^ (i + 1))), a ≤ u t y ∧ u t y ≤ b)
    ⟨by ring, fun t ht ↦ by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (hrad 0))
        (hM t (htime1 0 ht))] with y hy
      obtain ⟨h1, h2⟩ := abs_le.1 hy
      constructor <;> nlinarith⟩ fun k a b ha hb _ _ h ↦ by
    obtain ⟨hab, hk⟩ := h k le_rfl
    have htime {i : ℕ} (hi : i ≤ k) := Icc_sub_rpow_subset hs (by positivity)
      (pow_le_pow_of_le_one (one_half_pos (α := ℝ)).le one_half_lt_one.le
        (Nat.add_le_add_right hi 1)) 0
    set ω := K * M / lam ^ k with hω_def
    have hω : 0 < ω := by positivity
    have h00 : (0 : ℝ) ∈ Icc (0 - ((1 / 2 : ℝ) ^ (k + 1)) ^ (2 * s)) 0 :=
      ⟨sub_nonpos.2 (by positivity), le_rfl⟩
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := exists_of_ae_restrict_cyl (G := euclidean d) (z := 0)
      (r := (1 / 2) ^ (k + 1)) (by positivity) ((hk 0 h00).and
        (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (hrad k)) (hM 0 (htime1 k h00))))
    obtain ⟨hy4, hy5⟩ := abs_le.1 hy3
    -- the tails of the two excesses
    have htails : ∀ᵐ t ∂volume.restrict (Icc (0 - ((1 / 2 : ℝ) ^ (k + 1)) ^ (2 * s)) 0),
        T.tail (fun y ↦ max (2 * (u t y - b k) / ω) 0) 0 ((1 / 2) ^ (k + 1)) ≤
            ENNReal.ofReal ε₀ ∧
          T.tail (fun y ↦ max (2 * (-u t y - -a k) / ω) 0) 0 ((1 / 2) ^ (k + 1)) ≤
            ENNReal.ofReal ε₀ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (htime1 k) hT,
        ae_restrict_mem measurableSet_Icc] with t h1 h2
      rw [← hTdef] at h1
      refine ⟨(T.tail_excess_le (K := K) (k := k) hM0 (by linarith) hlam.le
        (hM t (htime1 k h2)) h1 h0 (β := b)
        (fun i hi ↦ ((h i hi).2 t (htime hi h2)).mono fun _ hy ↦ hy.2)
        (fun i hi ↦ by linarith [(h i hi).1, ha hi]) (by linarith)).trans
          (ENNReal.ofReal_le_ofReal (hsmall k)), (T.tail_excess_le (u := fun y ↦ -u t y)
        (K := K) (k := k) hM0 (by linarith) hlam.le
        ((hM t (htime1 k h2)).mono fun y hy ↦ by rwa [abs_neg])
        ((T.mono _ _ _ _ fun y ↦ (abs_neg _).le).trans h1) h0 (β := fun i ↦ -a i)
        (fun i hi ↦ ((h i hi).2 t (htime hi h2)).mono fun _ hy ↦ neg_le_neg hy.1)
        (fun i hi ↦ by linarith [(h i hi).1, hb hi]) (by linarith)).trans
          (ENNReal.ofReal_le_ofReal (hsmall k))⟩
    rw [hTdef] at htails
    have hω' : K * M / lam ^ (k + 1) = ω / lam := by rw [pow_succ, div_div]
    obtain ⟨a', ha', ha'b, hnew⟩ := oscillation_step hdich hs (r := (1 / 2) ^ (k + 1))
      (by positivity) (pfdgClass_mono hs (by positivity) (hrad k) hu) hω hN
      (by
        have h5 : ((1 / 2 : ℝ) ^ (k + 1)) ^ (2 * s) ≤ 2 ^ (-(2 * s * k)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
            Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          push_cast
          linarith
        calc 2 / ω * N * ((1 / 2 : ℝ) ^ (k + 1)) ^ (2 * s)
            ≤ 2 / ω * M * 2 ^ (-(2 * s * k)) := by gcongr
          _ = 2 / K * (2 ^ (-(2 * s * k)) * lam ^ k) := by
              rw [hω_def]
              field_simp
          _ ≤ θ := hgeom k) hab
      (ω' := K * M / lam ^ (k + 1)) (by rw [hω', le_div_iff₀ hlam0]; nlinarith)
      (by rw [hω']; exact div_le_self hω.le hlam.le) hk (htails.mono fun _ h ↦ h.1)
      (htails.mono fun _ h ↦ h.2)
    rw [← mul_one_div ((1 / 2 : ℝ) ^ (k + 1)), ← pow_succ] at hnew
    exact ⟨a', a' + K * M / lam ^ (k + 1), ha', ha'b, by ring, hnew⟩
  obtain ⟨k, hrk, hηk⟩ := exists_pow_le_rpow_logb hr hr2 hη0 hη1
  obtain ⟨a, b, -, -, -, -, h⟩ := hiter k
  obtain ⟨hba, hk⟩ := h k le_rfl
  rw [div_eq_mul_inv, ← inv_pow] at hba
  have h1 := mul_le_mul_of_nonneg_left hηk (by positivity : 0 ≤ K * M)
  have h2 : 0 ≤ K * M * lam⁻¹ ^ k := by positivity
  refine ⟨(a k + b k) / 2, fun t ht ↦ ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrk)
    (hk t (Icc_sub_rpow_subset hs hr.le hrk 0 ht))] with y hy
  exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- **Decay of the oscillation for parabolic fractional De Giorgi classes**: if `|u| ≤ M` on `[t₀ −
R^{2s}, t₀] × B_R(x₀)`, the tails of `u(t)` are at most `M` and `N R^{2s} ≤ M`, then for `r ≤ R/2`
the function `u` is within `C (r/R)^α M` of a constant on `[t₀ − r^{2s}, t₀] × B_r(x₀)`. -/
theorem exists_osc_decay_of_mem_pfdgClass (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hμ : 0 < μ)
    (hH : 0 ≤ H) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (t₀ : ℝ) (x₀ : E) (R N M : ℝ), 0 < R → 0 ≤ N →
      N * R ^ (2 * s) ≤ M → ∀ u ∈ pfdgClass s μ H N t₀ x₀ R,
      (∀ t ∈ Icc (t₀ - R ^ (2 * s)) t₀, ∀ᵐ y ∂volume.restrict (ball x₀ R), |u t y| ≤ M) →
      (∀ᵐ t ∂volume.restrict (Icc (t₀ - R ^ (2 * s)) t₀),
        fractionalTail d s (u t) x₀ R ≤ ENNReal.ofReal M) → ∀ r, 0 < r → r ≤ R / 2 →
      ∃ c : ℝ, ∀ t ∈ Icc (t₀ - r ^ (2 * s)) t₀, ∀ᵐ y ∂volume.restrict (ball x₀ r),
        |u t y - c| ≤ C * (r / R) ^ α * M := by
  obtain ⟨α, C, hα, hC, h⟩ := exists_unit_osc_decay (d := d) hd hs hs1 hμ hH
  refine ⟨α, C, hα, hC, fun t₀ x₀ R N M hR hN hNM u hu hM hT r hr hrR ↦ ?_⟩
  have hM0 : 0 ≤ M :=
    nonneg_of_ae_abs_le_euclideanBall hR (hM t₀ ⟨sub_le_self _ (by positivity), le_rfl⟩)
  rcases hM0.eq_or_lt with rfl | hM0
  · refine ⟨0, fun t ht ↦ ?_⟩
    simpa only [sub_zero, mul_zero] using ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by linarith)) (hM t (Icc_sub_rpow_subset hs hr.le (by linarith) t₀ ht))
  obtain ⟨c, hc⟩ := h _ M (by positivity) hNM hM0 _ (comp_affine_mem_pfdgClass hR hu)
    ((forall_ae_cylinder_iff (P := fun t y ↦ |u t y| ≤ M) hR one_pos).1 (by simpa using hM))
    (ae_fractionalTail_comp_affine_le hR zero_le_one (by simpa using hT)) (r / R) (by positivity)
    (by rw [div_le_iff₀ hR]; linarith)
  have h2 := (forall_ae_cylinder_iff (P := fun t y ↦ |u t y - c| ≤ C * (r / R) ^ α * M) hR
    (by positivity : 0 < r / R)).2 hc
  rw [mul_div_cancel₀ _ hR.ne'] at h2
  exact ⟨c, h2⟩

end EllipticRegularity
