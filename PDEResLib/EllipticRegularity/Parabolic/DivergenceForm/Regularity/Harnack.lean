import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Expansion
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Holder

/-!
# The Harnack inequality for parabolic equations

A nonnegative weak solution of `∂ₜu − ∇·(A ∇u) + b·∇u = 0` is bounded on a cylinder by a multiple of
its values at later times. The waiting time is necessary.

## Main definitions

* `SolutionsHarnack`: the statement of the Harnack inequality.

## Main results

* `exists_solutionsHarnack`: the **parabolic Harnack inequality** for weak solutions that are
  locally bounded and bounded below from the past.

## Implementation notes

Let `u` be continuous and let `δ(z)` be the parabolic distance of `z` to the parabolic boundary of a
cylinder. At a maximum point `z*` of `δ^β u`, the function `u` is at most `2^β u(z*)` on the
cylinder of radius `δ(z*)/2` around `z*`. The oscillation decay gives `u ≥ u(z*)/2` on a cylinder of
comparable radius. If `β` is the exponent of the expansion of positivity, the lower bound at later
times on the large scale is a multiple of `δ(z*)^β u(z*)`, hence of `u` on the smaller cylinder.

## References

* J. Moser, *A Harnack inequality for parabolic differential equations*, Communications on Pure and
  Applied Mathematics 17 (1964), 101–134.
* E. DiBenedetto, U. Gianazza, V. Vespri, *Harnack's Inequality for Degenerate and Singular
  Parabolic Equations*, Springer, 2012.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- A bound that holds a.e. on a backward cylinder holds at its center for continuous functions. -/
theorem le_of_ae_le_cylinder {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : Continuous v)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} {r a : ℝ} (hr : 0 < r)
    (h : ∀ᵐ y ∂volume.restrict (cylinder z r), v y ≤ a) : v z ≤ a := by
  by_contra! hlt
  have hO : IsOpen ({y | a < v y} ∩ Ioo (z.1 - r ^ 2) z.1 ×ˢ ball z.2 r) :=
    (isOpen_lt continuous_const hv).inter (isOpen_Ioo.prod isOpen_ball)
  have hne : ({y | a < v y} ∩ Ioo (z.1 - r ^ 2) z.1 ×ˢ ball z.2 r).Nonempty := by
    have hc : ContinuousAt (fun s : ℝ ↦ v (z.1 - s, z.2)) 0 := by fun_prop
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), a < v (z.1 - s, z.2) :=
      (hc.eventually (lt_mem_nhds (by simpa using hlt))).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT (pow_pos hr 2))).exists
    exact ⟨(z.1 - s, z.2), h2, ⟨by simpa using h3.2, by simpa using h3.1⟩, mem_ball_self hr⟩
  have h0 : ∀ᵐ y, y ∉ {y | a < v y} ∩ Ioo (z.1 - r ^ 2) z.1 ×ˢ ball z.2 r := by
    filter_upwards [(ae_restrict_iff' (measurableSet_cylinder _ _)).1 h] with y hy hyO
    exact absurd (hy ⟨Ioo_subset_Ioc_self hyO.2.1, hyO.2.2⟩) (not_le.2 hyO.1)
  exact (hO.measure_pos volume hne).ne' (measure_eq_zero_iff_ae_notMem.2 h0)

/-- The parabolic distance to the parabolic boundary of the cylinder `Q_r(z)`. -/
private def boundaryDist (z : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (y : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  min √(y.1 - (z.1 - r ^ 2)) (r - dist y.2 z.2)

/-- **Choice of the point**: a point `w` of the closed cylinder where `δ^β v` is maximal, `δ` being
the distance to the parabolic boundary. -/
private theorem exists_max_point {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : Continuous v)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (β : ℕ) :
    ∃ w, w.1 ∈ Icc (z.1 - r ^ 2) z.1 ∧ dist w.2 z.2 ≤ r ∧
      ∀ y, y.1 ∈ Icc (z.1 - r ^ 2) z.1 → dist y.2 z.2 ≤ r →
        boundaryDist z r y ^ β * v y ≤ boundaryDist z r w ^ β * v w := by
  have hK : IsCompact (Icc (z.1 - r ^ 2) z.1 ×ˢ closedBall z.2 r) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : Continuous fun y ↦ boundaryDist z r y ^ β * v y := by
    unfold boundaryDist
    fun_prop
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn
    ⟨z, ⟨by linarith [pow_pos hr 2], le_rfl⟩, mem_closedBall_self hr.le⟩ hc.continuousOn
  exact ⟨w, hw.1, hw.2, fun y h1 h2 ↦ hmax (show y ∈ _ from ⟨h1, h2⟩)⟩

/-- The distance to the parabolic boundary is at least `D/2` on the cylinder of radius `D/2` around
a point where it is `D`. -/
private theorem half_le_boundaryDist {z w y : ℝ × EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hD : 0 < boundaryDist z r w) (hy : y ∈ cylinder w (boundaryDist z r w / 2)) :
    boundaryDist z r w / 2 ≤ boundaryDist z r y := by
  set D := boundaryDist z r w
  have h1 : D ≤ √(w.1 - (z.1 - r ^ 2)) := min_le_left _ _
  have h2 : D ≤ r - dist w.2 z.2 := min_le_right _ _
  have h3 : D ^ 2 ≤ w.1 - (z.1 - r ^ 2) := by
    have h4 : 0 < w.1 - (z.1 - r ^ 2) := Real.sqrt_pos.1 (hD.trans_le h1)
    exact (pow_le_pow_left₀ hD.le h1 2).trans_eq (Real.sq_sqrt h4.le)
  obtain ⟨⟨h5, -⟩, h6⟩ := hy
  rw [mem_ball] at h6
  refine le_min (Real.le_sqrt_of_sq_le ?_) ?_
  · nlinarith
  · linarith [dist_triangle y.2 w.2 z.2]

/-- A radius for which the oscillation decay beats a given constant. -/
private theorem exists_small_radius {α : ℝ} (hα : 0 < α) {K c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ K * ε ^ α ≤ c := by
  have h : Tendsto (fun ε : ℝ ↦ K * ε ^ α) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_rpow_const hα.le).tendsto 0).const_mul K
    rw [Real.zero_rpow hα.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h1, h2⟩ := ((h.eventually (Iic_mem_nhds hc)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  exact ⟨ε, h2.1, h2.2.le, h1⟩

/-- The scale `2r = 2ᴺ ρ'` with `ρ/2 ≤ ρ' ≤ ρ` and `N ≥ 1`. -/
private theorem exists_dyadic_radius {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 2 * r) :
    ∃ (N : ℕ) (ρ' : ℝ), 0 < ρ' ∧ ρ' ≤ ρ ∧ 2 ^ N * ρ' = 2 * r ∧ (2 : ℝ) ^ N ≤ 4 * r / ρ := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near ((one_le_div hρ).2 hr) (one_lt_two (α := ℝ))
  have hr0 : 0 < 2 * r := hρ.trans_le hr
  refine ⟨n + 1, 2 * r / 2 ^ (n + 1), by positivity, ?_, by field_simp, ?_⟩
  · rw [div_lt_iff₀ hρ] at h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  · calc (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
      _ ≤ 2 * (2 * r / ρ) := by gcongr
      _ = _ := by ring

/-- **The lower bound at later times**: if `u ≥ m` on `Q_ρ(w)`, `ρ ≤ r/4`, then
`u ≥ (ρ/4r)^β m` on the cylinder `(t₀ + 40 r², t₀ + 60 r²] × B_r(x₀)`, for all `w = (s, x)` with
`t₀ − r² ≤ s ≤ t₀` and `|x − x₀| ≤ r`. -/
private theorem lower_bound_later {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {β : ℕ}
    {w z : ℝ × EuclideanSpace ℝ (Fin d)} {r ρ m : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r / 4)
    (hm : 0 < m) (hw : w.1 ∈ Icc (z.1 - r ^ 2) z.1) (hwx : dist w.2 z.2 ≤ r)
    (h : ∀ ρ' c : ℝ, 0 < ρ' → ρ' ≤ ρ → 32 / 3 ≤ c → c ≤ 21 → ∀ n : ℕ, 2 ^ n * ρ' = 2 * r →
      w.1 + c * (4 ^ n - 1) * ρ' ^ 2 ≤ z.1 + 60 * r ^ 2 →
      ∀ᵐ y ∂volume.restrict (cylinder (w.1 + c * (4 ^ n - 1) * ρ' ^ 2, w.2) (2 * r)),
        ((1 / 2) ^ β) ^ n * m ≤ u y) :
    ∀ᵐ y ∂volume.restrict (Ioc (z.1 + 40 * r ^ 2) (z.1 + 60 * r ^ 2) ×ˢ ball z.2 r),
      (ρ / (4 * r)) ^ β * m ≤ u y := by
  obtain ⟨N, ρ', hρ', hρρ', hN, hN2⟩ := exists_dyadic_radius hρ (by linarith : ρ ≤ 2 * r)
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hX : (4 ^ N - 1) * ρ' ^ 2 = 4 * r ^ 2 - ρ' ^ 2 := by
    have : (4 : ℝ) ^ N * ρ' ^ 2 = (2 ^ N * ρ') ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul]
      norm_num
    rw [sub_mul, this, hN]
    ring
  have hρ2 : ρ' ^ 2 ≤ r ^ 2 / 16 := by
    calc ρ' ^ 2 ≤ (r / 4) ^ 2 := pow_le_pow_left₀ hρ'.le (hρρ'.trans hρr) 2
      _ = _ := by ring
  have hX0 : 0 < (4 ^ N - 1) * ρ' ^ 2 := by rw [hX]; linarith
  have hρ2' : 0 < ρ' ^ 2 := pow_pos hρ' 2
  have hbound : (ρ / (4 * r)) ^ β * m ≤ ((1 / 2) ^ β) ^ N * m := by
    refine mul_le_mul_of_nonneg_right ?_ hm.le
    rw [← pow_mul, mul_comm β N, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ β
    rw [one_div, inv_pow, ← inv_div]
    exact inv_anti₀ (by positivity) hN2
  -- the bound on the cylinder with top time `T`
  have hT (T : ℝ) (h1 : z.1 + 44 * r ^ 2 ≤ T) (h2 : T ≤ z.1 + 60 * r ^ 2) :
      ∀ᵐ y ∂volume.restrict (cylinder (T, w.2) (2 * r)), ((1 / 2) ^ β) ^ N * m ≤ u y := by
    have e : (T - w.1) / ((4 ^ N - 1) * ρ' ^ 2) * (4 ^ N - 1) * ρ' ^ 2 = T - w.1 := by
      rw [mul_assoc, div_mul_cancel₀ _ hX0.ne']
    have := h ρ' ((T - w.1) / ((4 ^ N - 1) * ρ' ^ 2)) hρ' hρρ'
      (by rw [le_div_iff₀ hX0, hX]; linarith [hw.2])
      (by rw [div_le_iff₀ hX0, hX]; linarith [hw.1]) N hN
    rw [e, add_sub_cancel] at this
    exact this h2
  have hall : ∀ᵐ y, ∀ j : ℕ, j ≤ 4 → y ∈ cylinder (z.1 + (44 + 4 * j) * r ^ 2, w.2) (2 * r) →
      ((1 / 2) ^ β) ^ N * m ≤ u y := by
    refine ae_all_iff.2 fun j ↦ ?_
    by_cases hj : j ≤ 4
    · have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
      have := hT (z.1 + (44 + 4 * j) * r ^ 2) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
        (by nlinarith)
      filter_upwards [(ae_restrict_iff' (measurableSet_cylinder _ _)).1 this] with y hy _ using hy
    · exact .of_forall fun y h ↦ absurd h hj
  refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_ball)).2 ?_
  filter_upwards [hall] with y hy ⟨⟨h1, h2⟩, h3⟩
  have hyx : y.2 ∈ ball w.2 (2 * r) := by
    rw [mem_ball] at h3 ⊢
    linarith [dist_triangle y.2 z.2 w.2, dist_comm w.2 z.2]
  have hcyl (j : ℕ) (h4 : z.1 + (40 + 4 * j) * r ^ 2 < y.1)
      (h5 : y.1 ≤ z.1 + (44 + 4 * j) * r ^ 2) :
      y ∈ cylinder (z.1 + (44 + 4 * j) * r ^ 2, w.2) (2 * r) :=
    ⟨⟨by dsimp only; linarith, h5⟩, hyx⟩
  refine hbound.trans ?_
  rcases le_or_gt y.1 (z.1 + 44 * r ^ 2) with h4 | h4
  · exact hy 0 (by norm_num) (hcyl 0 (by simpa using h1) (by simpa using h4))
  rcases le_or_gt y.1 (z.1 + 48 * r ^ 2) with h5 | h5
  · exact hy 1 (by norm_num) (hcyl 1 (by norm_num; exact h4) (by norm_num; exact h5))
  rcases le_or_gt y.1 (z.1 + 52 * r ^ 2) with h6 | h6
  · exact hy 2 (by norm_num) (hcyl 2 (by norm_num; exact h5) (by norm_num; exact h6))
  rcases le_or_gt y.1 (z.1 + 56 * r ^ 2) with h7 | h7
  · exact hy 3 (by norm_num) (hcyl 3 (by norm_num; exact h6) (by norm_num; exact h7))
  · exact hy 4 le_rfl (hcyl 4 (by norm_num; exact h7) (by norm_num; exact h2))

/-- The final comparison of constants. -/
private theorem const_bound {β : ℕ} {ε D r a v U : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hv : (r / 2) ^ β * v ≤ D ^ β * a) (hU : (ε * (D / 2) / (4 * r)) ^ β * (a / 2) ≤ U) :
    v ≤ 2 * (16 / ε) ^ β * U := by
  have h1 : 0 < (r / 2) ^ β := by positivity
  have h2 : 0 ≤ 2 * (16 / ε) ^ β * (r / 2) ^ β := by positivity
  have h3 := mul_le_mul_of_nonneg_left hU h2
  have h4 : 2 * (16 / ε) ^ β * (r / 2) ^ β * ((ε * (D / 2) / (4 * r)) ^ β * (a / 2)) =
      D ^ β * a := by
    have : (16 / ε) ^ β * (r / 2) ^ β * (ε * (D / 2) / (4 * r)) ^ β = D ^ β := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp
      ring
    linear_combination a * this
  rw [h4] at h3
  refine le_of_mul_le_mul_left (hv.trans (h3.trans_eq ?_)) h1
  ring

/-- The bound of `v` on the cylinder of radius `D/2` around the maximum point `w`. -/
private theorem le_near_max_point {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {β : ℕ}
    {z w : ℝ × EuclideanSpace ℝ (Fin d)} {r : ℝ} (hD : 0 < boundaryDist z r w) (hw : w.1 ≤ z.1)
    (hv : 0 < v w)
    (hmax : ∀ y, y.1 ∈ Icc (z.1 - r ^ 2) z.1 → dist y.2 z.2 ≤ r →
      boundaryDist z r y ^ β * v y ≤ boundaryDist z r w ^ β * v w)
    {y : ℝ × EuclideanSpace ℝ (Fin d)} (hy : y ∈ cylinder w (boundaryDist z r w / 2)) :
    y ∈ cylinder z r ∧ v y ≤ 2 ^ β * v w := by
  have h1 := half_le_boundaryDist hD hy
  have h2 : 0 < y.1 - (z.1 - r ^ 2) :=
    Real.sqrt_pos.1 ((half_pos hD).trans_le (h1.trans (min_le_left _ _)))
  have h3 : 0 < r - dist y.2 z.2 := (half_pos hD).trans_le (h1.trans (min_le_right _ _))
  have h4 : y.1 ≤ z.1 := hy.1.2.trans hw
  refine ⟨⟨⟨by linarith, h4⟩, by rw [mem_ball]; linarith⟩, ?_⟩
  rcases le_or_gt (v y) 0 with h5 | h5
  · exact h5.trans (by positivity)
  have h6 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos hD).le h1 β) h5.le).trans
    (hmax y ⟨by linarith, h4⟩ (by linarith))
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h6
  refine le_of_mul_le_mul_left (h6.trans_eq ?_) (pow_pos hD β)
  ring

/-- The lower bound `v(w)/2` near the maximum point, from the oscillation bound. -/
private theorem half_le_of_oscillation {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : Continuous v) {w : ℝ × EuclideanSpace ℝ (Fin d)} {ρ c η : ℝ} (hρ : 0 < ρ)
    (hη : η ≤ 1 / 4 * v w) (huv : ∀ᵐ y ∂volume.restrict (cylinder w ρ), u y = v y)
    (hc : ∀ᵐ y ∂volume.restrict (cylinder w ρ), |u y - c| ≤ η) :
    ∀ᵐ y ∂volume.restrict (cylinder w ρ), v w / 2 ≤ u y := by
  have h1 : v w ≤ c + η := le_of_ae_le_cylinder hv hρ (by
    filter_upwards [huv, hc] with y h2 h3
    rw [← h2]
    linarith [(abs_le.1 h3).2])
  filter_upwards [hc] with y h3
  linarith [(abs_le.1 h3).1]

/-- The lower bound `v(w)/2` on a small cylinder around the maximum point `w`, from an oscillation
bound on the cylinder of radius `D/2`. -/
private theorem half_le_near_max_point {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hvc : Continuous v) {β : ℕ} {z w : ℝ × EuclideanSpace ℝ (Fin d)} {r ε α C D : ℝ}
    (hr : 0 < r) (hDw : boundaryDist z r w = D) (hD : 0 < D) (hw : w.1 ≤ z.1) (hvw : 0 < v w)
    (hmax : ∀ y, y.1 ∈ Icc (z.1 - r ^ 2) z.1 → dist y.2 z.2 ≤ r →
      boundaryDist z r y ^ β * v y ≤ boundaryDist z r w ^ β * v w)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hεC : C * 2 ^ β * ε ^ α ≤ 1 / 4)
    (huv : ∀ᵐ y ∂volume.restrict (cylinder z (2 * r)), u y = v y)
    (hu0 : ∀ᵐ y ∂volume.restrict (cylinder w (D / 2)), 0 ≤ u y)
    (hosc : (∀ᵐ y ∂volume.restrict (cylinder w (D / 2)), |u y| ≤ 2 ^ β * v w) →
      ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (cylinder w (ε * (D / 2))),
        |u y - c| ≤ C * (ε * (D / 2) / (D / 2)) ^ α * (2 ^ β * v w)) :
    ∀ᵐ y ∂volume.restrict (cylinder w (ε * (D / 2))), v w / 2 ≤ u y := by
  subst hDw
  set D := boundaryDist z r w
  have hnear : ∀ y ∈ cylinder w (D / 2), y ∈ cylinder z r ∧ v y ≤ 2 ^ β * v w :=
    fun y hy ↦ le_near_max_point hD hw hvw hmax hy
  have huvD : ∀ᵐ y ∂volume.restrict (cylinder w (D / 2)), u y = v y :=
    ae_restrict_of_ae_restrict_of_subset (fun y hy ↦
      cylinder_subset_cylinder z hr.le (by linarith) (hnear y hy).1) huv
  have hεD0 : 0 < ε * (D / 2) := by positivity
  obtain ⟨c, hc⟩ := hosc (by
    filter_upwards [huvD, ae_restrict_mem (measurableSet_cylinder _ _), hu0] with y h2 h3 h4
    rw [abs_of_nonneg h4, h2]
    exact (hnear y h3).2)
  rw [mul_div_cancel_right₀ _ (half_pos hD).ne'] at hc
  refine half_le_of_oscillation hvc hεD0 ?_ (ae_restrict_of_ae_restrict_of_subset
    (cylinder_subset_cylinder w hεD0.le (by nlinarith)) huvD) hc
  calc C * ε ^ α * (2 ^ β * v w) = C * 2 ^ β * ε ^ α * v w := by ring
    _ ≤ 1 / 4 * v w := by gcongr

/-- The bound of `v` on `Q_{r/2}(z)` by the maximum of `δ^β v`. -/
private theorem past_bound {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {β : ℕ}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} {r M : ℝ} (hr : 0 < r)
    (hmax : ∀ y, y.1 ∈ Icc (z.1 - r ^ 2) z.1 → dist y.2 z.2 ≤ r →
      boundaryDist z r y ^ β * v y ≤ M)
    {y : ℝ × EuclideanSpace ℝ (Fin d)} (hy : y ∈ cylinder z (r / 2)) :
    (r / 2) ^ β * v y ≤ M ∨ v y ≤ 0 := by
  obtain ⟨⟨h2, h3⟩, h4⟩ := hy
  rw [mem_ball] at h4
  refine (le_or_gt (v y) 0).symm.imp (fun hy ↦ ?_) id
  have h5 : r / 2 ≤ boundaryDist z r y :=
    le_min (Real.le_sqrt_of_sq_le (by nlinarith)) (by linarith)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h5 β) hy.le).trans
    (hmax y ⟨by nlinarith, h3⟩ (by linarith))

/-- A nonnegative function on the domain is nonnegative on the later cylinder. -/
private theorem nonneg_later {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {T₀ T₁ r : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {z : ℝ × EuclideanSpace ℝ (Fin d)} (hr : 0 < r)
    (h0 : T₀ ≤ z.1 - 4 * r ^ 2) (h1 : z.1 + 60 * r ^ 2 ≤ T₁) (hΩ : ball z.2 (8 * r) ⊆ Ω)
    (hu : ∀ᵐ y ∂volume.restrict (timeCylinder T₀ T₁ Ω), 0 ≤ u y) :
    ∀ᵐ y ∂volume.restrict (Ioc (z.1 + 40 * r ^ 2) (z.1 + 60 * r ^ 2) ×ˢ ball z.2 r),
      0 ≤ u y := by
  have h2 := ae_mono (restrict_cylinder_le (z := (z.1 + 60 * r ^ 2, z.2)) (R := 8 * r)
    (by dsimp only; linarith) h1 hΩ) hu
  refine ae_restrict_of_ae_restrict_of_subset ?_ h2
  rintro y ⟨⟨h3, h4⟩, h5⟩
  exact ⟨⟨by dsimp only; nlinarith, h4⟩, ball_subset_ball (by linarith) h5⟩

/-- **The parabolic Harnack inequality** with the constant `C`: let `u ≥ 0` be a weak solution of
`∂ₜu − ∇·(A ∇u) + b·∇u = 0` on `(T₀, T₁) × Ω`. If `(t₀ − 64 r², t₀ + 60 r²) × B_{9r}(x₀)` is
contained in the domain, then `u(y) ≤ C u(w)` for almost all `y ∈ (t₀ − r²/4, t₀] × B_{r/2}(x₀)` and
`w ∈ (t₀ + 40 r², t₀ + 60 r²] × B_r(x₀)`. -/
def SolutionsHarnack (d : ℕ+) (lam Lam κ C : ℝ) : Prop :=
  ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
    IsWeakSolution T₀ T₁ Ω A b 0 0 u Du →
    IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
    (∀ᵐ y ∂volume.restrict (timeCylinder T₀ T₁ Ω), 0 ≤ u y) →
    ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → T₀ ≤ z.1 - 64 * r ^ 2 →
    z.1 + 60 * r ^ 2 ≤ T₁ → ball z.2 (9 * r) ⊆ Ω → B * r ≤ κ →
      ∀ᵐ y ∂volume.restrict (cylinder z (r / 2)),
        ∀ᵐ w ∂volume.restrict (Ioc (z.1 + 40 * r ^ 2) (z.1 + 60 * r ^ 2) ×ˢ ball z.2 r),
          u y ≤ C * u w

/-- **The Harnack inequality from local boundedness and the lower bound from the past.** -/
theorem exists_solutionsHarnack {lam Lam κ C₁ : ℝ} (hC₁ : 0 < C₁)
    (hbd : SolutionsLocallyBounded d lam Lam (8 * κ) C₁)
    (hlow : ∀ μ₀ : ℝ, 0 < μ₀ →
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ SolutionsBoundedBelow d lam Lam (8 * κ) μ₀ θ) :
    ∃ C : ℝ, 0 < C ∧ SolutionsHarnack d lam Lam κ C := by
  obtain ⟨θ₁, hθ₁, hθ₁1, hlow₁⟩ := hlow (1 / 2) (by norm_num)
  obtain ⟨θ₂, hθ₂, -, hlow₂⟩ := hlow (32 * 4 ^ (d : ℕ))⁻¹ (by positivity)
  obtain ⟨α, C₂, hα, hC₂, hosc⟩ := hlow₁.exists_oscillationDecay hθ₁ hθ₁1
  obtain ⟨α₁, _, hα₁, -, -, hhol⟩ := exists_solutionsHolder hC₁ hbd hα hC₂ hosc
  obtain ⟨β, hβ, hexp⟩ := hlow₂.exists_expansion_of_positivity hθ₂
  obtain ⟨ε, hε, hε1, hεC⟩ := exists_small_radius hα (K := C₂ * 2 ^ β) (c := 1 / 4)
    (by norm_num)
  refine ⟨2 * (16 / ε) ^ β, by positivity,
    fun T₀ T₁ Ω A b u Du B hu hA hu0 z r hr h0 h1 hΩ hκ ↦ ?_⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hB := hA.bound_nonneg
  have hκ8 : B * (8 * r) ≤ 8 * κ := by linarith
  obtain ⟨v, huv, hvh⟩ := hhol T₀ T₁ Ω A b u Du B hu hA z (8 * r) (by positivity)
    (by linarith) (by linarith) ((ball_subset_ball (by linarith)).trans hΩ) hκ8
  have hvc : Continuous v := continuous_of_le_parabolicDist hα₁ hvh
  rw [show 8 * r / 4 = 2 * r by ring] at huv
  obtain ⟨w, hw1, hw2, hmax⟩ := exists_max_point hvc z hr β
  have hpast : ∀ y ∈ cylinder z (r / 2),
      (r / 2) ^ β * v y ≤ boundaryDist z r w ^ β * v w ∨ v y ≤ 0 :=
    fun y hy ↦ past_bound hr hmax hy
  have hlater := nonneg_later hr (by linarith) h1 ((ball_subset_ball (by linarith)).trans hΩ) hu0
  have huv' : ∀ᵐ y ∂volume.restrict (cylinder z (r / 2)), u y = v y :=
    ae_restrict_of_ae_restrict_of_subset
      (cylinder_subset_cylinder z (by positivity) (by linarith)) huv
  set D := boundaryDist z r w with hDdef
  by_cases ha : 0 < D ^ β * v w
  swap
  · filter_upwards [huv', ae_restrict_mem (measurableSet_cylinder _ _)] with y hy hyc
    have hy0 : v y ≤ 0 := (hpast y hyc).elim
      (fun h ↦ nonpos_of_mul_nonpos_right (h.trans (not_lt.1 ha)) (by positivity)) id
    filter_upwards [hlater] with y' hy'
    rw [hy]
    exact hy0.trans (by positivity)
  have hD0 : 0 ≤ D := le_min (Real.sqrt_nonneg _) (by linarith)
  have hD : 0 < D := hD0.lt_of_ne fun h ↦ by simp [← h, hβ.ne'] at ha
  have hDr : D ≤ r := (min_le_right _ _).trans (by linarith [dist_nonneg (x := w.2) (y := z.2)])
  have hvw : 0 < v w := pos_of_mul_pos_right ha (by positivity)
  have hDsq : (D / 2) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hball {s : ℝ} (hs : s ≤ 8 * r) : ball w.2 s ⊆ Ω :=
    (ball_subset_ball' (by linarith)).trans hΩ
  have hT₀ : T₀ ≤ w.1 - (D / 2) ^ 2 := by linarith [hw1.1]
  have hwT : w.1 ≤ T₁ := by linarith [hw1.2]
  have hεD : ε * (D / 2) ≤ D / 2 / 2 := by nlinarith
  have hεD0 : 0 < ε * (D / 2) := by positivity
  have hhalf := half_le_near_max_point (u := u) hvc hr hDdef.symm hD hw1.2 hvw hmax hε hε1 hεC huv
    (ae_mono (restrict_cylinder_le hT₀ hwT (hball (by linarith))) hu0) fun hbdd ↦
      hosc T₀ T₁ Ω A b u Du B hu hA w (D / 2) (half_pos hD) hT₀ hwT (hball (by linarith))
        ((mul_le_mul_of_nonneg_left (by linarith) hB).trans hκ8) (2 ^ β * v w) hbdd w
        ⟨⟨by linarith [pow_pos (half_pos (half_pos hD)) 2], le_rfl⟩,
          mem_ball_self (by positivity)⟩ (ε * (D / 2)) hεD0 hεD
  have hlow := lower_bound_later (u := u) (β := β) hr hεD0 (by linarith) (half_pos hvw) hw1 hw2
    fun ρ' c' hρ' hρρ' hc1 hc2 n hn hT ↦ by
      have := hexp T₀ T₁ Ω A b u Du B hu hA hu0 w.2 w.1 ρ' (v w / 2) c' hρ' (half_pos hvw) hc1 hc2
        n (by rw [hn]; linarith [hw1.1]) (hT.trans h1) (by rw [hn]; exact hball (by linarith))
        (by rw [hn]; linarith) (ae_restrict_of_ae_restrict_of_subset
          (cylinder_subset_cylinder w hρ'.le hρρ') hhalf)
      rwa [hn] at this
  filter_upwards [huv', ae_restrict_mem (measurableSet_cylinder _ _)] with y hy hyc
  filter_upwards [hlow, hlater] with y' h2 h3
  rw [hy]
  rcases hpast y hyc with h4 | h4
  · exact const_bound hε hr h4 h2
  · exact h4.trans (by positivity)

end EllipticRegularity.Parabolic
