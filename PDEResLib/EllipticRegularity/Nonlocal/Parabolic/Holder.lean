import PDEResLib.EllipticRegularity.Nonlocal.Equation.HolderData
import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.Oscillation

/-!
# Hölder continuity for parabolic fractional De Giorgi classes

The distance is `|x − x'| + |t − t'|^{1/(2s)}`. A function whose oscillation on the cylinders
`[t − r^{2s}, t] × B_r(x)` is of order `r^α` has a Hölder continuous representative, which agrees
with it almost everywhere at every time (`exists_holder_of_cylinder_osc`). With the decay of the
oscillation this gives the Hölder continuity of the functions of the class `pfdgClass`
(`exists_holder_of_mem_pfdgClass`).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s μ H : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Two constants which are close to the same function on a ball are close to each other. -/
private theorem abs_sub_le_of_ae {f : E → ℝ} {x : E} {r c c' A A' : ℝ} (hr : 0 < r)
    (h : ∀ᵐ y ∂volume.restrict (ball x r), |f y - c| ≤ A)
    (h' : ∀ᵐ y ∂volume.restrict (ball x r), |f y - c'| ≤ A') : |c - c'| ≤ A + A' := by
  obtain ⟨y, hy, hy'⟩ := exists_of_ae_restrict_cyl (G := euclidean d) (z := x) hr (h.and h')
  rw [abs_sub_comm] at hy
  calc |c - c'| ≤ |c - f y| + |f y - c'| := abs_sub_le _ _ _
    _ ≤ A + A' := add_le_add hy hy'

/-- **Hölder representatives from the oscillation on cylinders**: if for all `t ∈ J`, `x ∈ U` and `r
≤ ρ` the function `u` is within `K r^α` of a constant on `[t − r^{2s}, t] × B_r(x)`, then there is a
function `v` which agrees with `u(t)` almost everywhere on `U` for every `t ∈ J`, is bounded by the
same constants as `u`, and satisfies `|v(t, x) − v(t', x')| ≤ 6 K (2δ)^α` at the distance `δ ≤ ρ/2`.
-/
theorem exists_holder_of_cylinder_osc (hs : 0 < s) {J : Set ℝ} {U : Set E} (hU : IsOpen U)
    {u : ℝ → E → ℝ} {K α ρ : ℝ} (hK : 0 ≤ K) (hα : 0 < α) (hρ : 0 < ρ)
    (h : ∀ t ∈ J, ∀ x ∈ U, ∀ r, 0 < r → r ≤ ρ → ∃ c : ℝ, ∀ τ ∈ Icc (t - r ^ (2 * s)) t,
      ∀ᵐ y ∂volume.restrict (ball x r), |u τ y - c| ≤ K * r ^ α) :
    ∃ v : ℝ → E → ℝ, (∀ t ∈ J, ∀ᵐ x ∂volume.restrict U, u t x = v t x) ∧
      (∀ t ∈ J, ∀ M : ℝ, (∀ᵐ x ∂volume.restrict U, |u t x| ≤ M) → ∀ x ∈ U, |v t x| ≤ M) ∧
      ∀ t ∈ J, ∀ x ∈ U, ∀ t' ∈ J, ∀ x' ∈ U, ∀ δ, 0 < δ → 2 * δ ≤ ρ → dist x x' ≤ δ →
        |t - t'| ≤ δ ^ (2 * s) → |v t x - v t' x'| ≤ 6 * K * (2 * δ) ^ α := by
  choose! c hc using h
  have hself : ∀ (t r : ℝ), 0 < r → t ∈ Icc (t - r ^ (2 * s)) t := fun t r hr ↦
    ⟨sub_le_self _ (by positivity), le_rfl⟩
  have hc0 : ∀ t ∈ J, ∀ x ∈ U, ∀ r, 0 < r → r ≤ ρ →
      ∀ᵐ y ∂volume.restrict (ball x r), |u t y - c t x r| ≤ K * r ^ α := fun t ht x hx r hr hrρ ↦
    hc t ht x hx r hr hrρ t (hself t r hr)
  -- the constants for different radii
  have hcc : ∀ t ∈ J, ∀ x ∈ U, ∀ r, 0 < r → r ≤ ρ → ∀ r', 0 < r' → r' ≤ r →
      |c t x r' - c t x r| ≤ 2 * K * r ^ α := fun t ht x hx r hr hrρ r' hr' hrr ↦ by
    have h1 := abs_sub_le_of_ae hr' (hc0 t ht x hx r' hr' (hrr.trans hrρ))
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrr) (hc0 t ht x hx r hr hrρ))
    have h2 : K * r' ^ α ≤ K * r ^ α := by gcongr
    linarith
  -- the limits
  have hrn : ∀ n : ℕ, 0 < ρ * (1 / 2) ^ n := fun n ↦ by positivity
  have hrn' : ∀ n : ℕ, ρ * (1 / 2) ^ n ≤ ρ := fun n ↦
    mul_le_of_le_one_right hρ.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hr0 : Tendsto (fun n : ℕ ↦ ρ * (1 / 2) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ρ
  have hpow : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 α (.inr hα.le)).tendsto
    rwa [Real.zero_rpow hα.ne'] at this
  have hlim : ∀ t ∈ J, ∀ x ∈ U, ∃ l, Tendsto (fun n : ℕ ↦ c t x (ρ * (1 / 2) ^ n)) atTop (𝓝 l) := by
    intro t ht x hx
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0'
      (fun n ↦ 2 * K * (ρ * (1 / 2) ^ n) ^ α) (fun n m hnm ↦ ?_) ?_)
    · rw [dist_comm, Real.dist_eq]
      refine hcc t ht x hx _ (hrn n) (hrn' n) _ (hrn m) ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm) hρ.le
    · simpa using (hpow.comp hr0).const_mul (2 * K)
  choose! v hv using hlim
  have hvc : ∀ t ∈ J, ∀ x ∈ U, ∀ r, 0 < r → r ≤ ρ → |v t x - c t x r| ≤ 2 * K * r ^ α := by
    intro t ht x hx r hr hrρ
    refine le_of_tendsto ((hv t ht x hx).sub_const (c t x r)).abs ?_
    filter_upwards [hr0.eventually_lt_const hr] with n hn
    exact hcc t ht x hx r hr hrρ _ (hrn n) hn.le
  -- the Hölder bound
  have hhol : ∀ t ∈ J, ∀ x ∈ U, ∀ t' ∈ J, ∀ x' ∈ U, ∀ δ, 0 < δ → 2 * δ ≤ ρ → dist x x' ≤ δ →
      t' ≤ t → t - t' ≤ δ ^ (2 * s) → |v t x - v t' x'| ≤ 6 * K * (2 * δ) ^ α := by
    intro t ht x hx t' ht' x' hx' δ hδ hδρ hxx htt htδ
    have h1 := hvc t ht x hx (2 * δ) (by positivity) hδρ
    have h2 := hvc t' ht' x' hx' δ hδ (by linarith)
    have hmem : t' ∈ Icc (t - (2 * δ) ^ (2 * s)) t := by
      have : δ ^ (2 * s) ≤ (2 * δ) ^ (2 * s) := by gcongr; linarith
      exact ⟨by linarith, htt⟩
    have h3 := abs_sub_le_of_ae hδ
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by rw [dist_comm]; linarith))
        (hc t ht x hx (2 * δ) (by positivity) hδρ t' hmem))
      (hc0 t' ht' x' hx' δ hδ (by linarith))
    have h4 : K * δ ^ α ≤ K * (2 * δ) ^ α := by gcongr; linarith
    have h5 : |v t x - v t' x'| ≤ |v t x - c t x (2 * δ)| + |c t x (2 * δ) - c t' x' δ| +
        |c t' x' δ - v t' x'| :=
      (abs_sub_le _ (c t' x' δ) _).trans (add_le_add_left (abs_sub_le _ _ _) _)
    rw [abs_sub_comm (c t' x' δ)] at h5
    linarith
  refine ⟨v, fun t ht ↦ ?_, fun t ht M hM x hx ↦ ?_, fun t ht x hx t' ht' x' hx' δ hδ hδρ hxx htt ↦
    ?_⟩
  · -- agreement almost everywhere, with a countable family of balls
    have hall : ∀ᵐ y : E, ∀ (n : ℕ) (q : ℚ), denseSeq E n ∈ U → 0 < (q : ℝ) → (q : ℝ) ≤ ρ →
        y ∈ ball (denseSeq E n) q → |u t y - c t (denseSeq E n) q| ≤ K * (q : ℝ) ^ α := by
      refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun q ↦ ?_
      by_cases hq : denseSeq E n ∈ U ∧ 0 < (q : ℝ) ∧ (q : ℝ) ≤ ρ
      · filter_upwards [(ae_restrict_iff' measurableSet_ball).1
          (hc0 t ht _ hq.1 q hq.2.1 hq.2.2)] with y hy _ _ _ using hy
      · exact ae_of_all _ fun y h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hq
    filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hU.measurableSet] with y hy hyU
    have key : ∀ q : ℚ, 0 < (q : ℝ) → 2 * (q : ℝ) ≤ ρ → |u t y - v t y| ≤ 9 * K * (2 * q) ^ α := by
      intro q hq hqρ
      obtain ⟨n, hzU, hzy⟩ := (denseRange_denseSeq E).exists_mem_open
        (hU.inter (isOpen_ball (x := y) (ε := q))) ⟨y, hyU, mem_ball_self hq⟩
      have h1 := hy n q hzU hq (by linarith) (by rw [mem_ball, dist_comm]; exact hzy)
      have h2 := hvc t ht _ hzU q hq (by linarith)
      have h3 := hhol t ht _ hzU t ht y hyU q hq hqρ (le_of_lt hzy) le_rfl
        (by rw [sub_self]; positivity)
      have h4 : K * (q : ℝ) ^ α ≤ K * (2 * q) ^ α := by gcongr; linarith
      have h5 : |u t y - v t y| ≤ |u t y - c t (denseSeq E n) q| +
          |c t (denseSeq E n) q - v t (denseSeq E n)| + |v t (denseSeq E n) - v t y| :=
        (abs_sub_le _ (v t (denseSeq E n)) _).trans (add_le_add_left (abs_sub_le _ _ _) _)
      rw [abs_sub_comm (c t _ _)] at h5
      linarith
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_))
    have h1 : Tendsto (fun r : ℝ ↦ 9 * K * (2 * r) ^ α) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using (hpow.comp h2).const_mul (9 * K)
    obtain ⟨η, hη, hη'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
      ((h1.eventually_lt_const hε).and (Ioo_mem_nhdsGT (half_pos hρ)))
    obtain ⟨q, hq0, hqη⟩ := exists_rat_btwn (show (0 : ℝ) < η from hη)
    obtain ⟨h3, h4⟩ := hη' ⟨hq0, hqη⟩
    rw [zero_add]
    exact (key q hq0 (by linarith [h4.2])).trans (le_of_lt h3)
  · -- the bound
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
    have h1 : Tendsto (fun r : ℝ ↦ M + 3 * K * r ^ α) (𝓝[>] 0) (𝓝 (M + 3 * K * 0)) :=
      ((hpow.mono_left nhdsWithin_le_nhds).const_mul (3 * K)).const_add M
    rw [mul_zero, add_zero] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hR hρ)] with r hr
    have hrR := hr.2.le.trans (min_le_left _ _)
    have hrρ := hr.2.le.trans (min_le_right _ _)
    obtain ⟨y, hy1, hy2⟩ := exists_of_ae_restrict_cyl (G := euclidean d) (z := x) hr.1
      ((hc0 t ht x hx r hr.1 hrρ).and (ae_restrict_of_ae_restrict_of_subset
        ((ball_subset_ball hrR).trans hRU) hM))
    have h2 := hvc t ht x hx r hr.1 hrρ
    obtain ⟨a1, a2⟩ := abs_le.1 hy1
    obtain ⟨b1, b2⟩ := abs_le.1 hy2
    obtain ⟨c1, c2⟩ := abs_le.1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rcases le_total t' t with h1 | h1
    · exact hhol t ht x hx t' ht' x' hx' δ hδ hδρ hxx h1
        (by rwa [abs_of_nonneg (by linarith)] at htt)
    · rw [abs_sub_comm]
      exact hhol t' ht' x' hx' t ht x hx δ hδ hδρ (by rwa [dist_comm]) h1
        (by rwa [abs_of_nonpos (by linarith), neg_sub] at htt)

/-- The parabolic class on a cylinder with another centre. -/
theorem mem_pfdgClass_of_subset {N t₀ t R r : ℝ} {x₀ x : E} {u : ℝ → E → ℝ}
    (h : u ∈ pfdgClass s μ H N t₀ x₀ R)
    (hI : Icc (t - r ^ (2 * s)) t ⊆ Icc (t₀ - R ^ (2 * s)) t₀) (hx : ball x r ⊆ ball x₀ R) :
    u ∈ pfdgClass s μ H N t x r :=
  ⟨h.1, h.2.1.mono hI hx, h.2.2.mono hI hx⟩

/-- **Hölder continuity for parabolic fractional De Giorgi classes**: if `|u| ≤ M` on `[t₀ − R^{2s},
t₀] × B_R(x₀)`, the tails of `u(t)` are at most `M` and `N R^{2s} ≤ M`, then `u` agrees almost
everywhere at every time with a function `v` which satisfies `|v(t, x) − v(t', x')| ≤ C ((|x − x'| +
|t − t'|^{1/(2s)})/R)^α M` for `x, x' ∈ B_{R/2}(x₀)` and all times whose backward cylinder of radius
`R/2` is contained in the given one. -/
theorem exists_holder_of_mem_pfdgClass (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hμ : 0 < μ)
    (hH : 0 ≤ H) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (t₀ : ℝ) (x₀ : E) (R N M : ℝ), 0 < R → 0 ≤ N →
      N * R ^ (2 * s) ≤ M → ∀ u ∈ pfdgClass s μ H N t₀ x₀ R,
      (∀ t ∈ Icc (t₀ - R ^ (2 * s)) t₀, ∀ᵐ y ∂volume.restrict (ball x₀ R), |u t y| ≤ M) →
      (∀ᵐ t ∂volume.restrict (Icc (t₀ - R ^ (2 * s)) t₀),
        fractionalTail d s (u t) x₀ R ≤ ENNReal.ofReal M) →
      ∃ v : ℝ → E → ℝ,
        (∀ t ∈ Icc (t₀ - R ^ (2 * s) + (R / 2) ^ (2 * s)) t₀,
          (∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)), u t x = v t x) ∧
            ∀ x ∈ ball x₀ (R / 2), |v t x| ≤ M) ∧
        ∀ t ∈ Icc (t₀ - R ^ (2 * s) + (R / 2) ^ (2 * s)) t₀, ∀ x ∈ ball x₀ (R / 2),
          ∀ t' ∈ Icc (t₀ - R ^ (2 * s) + (R / 2) ^ (2 * s)) t₀, ∀ x' ∈ ball x₀ (R / 2),
            |v t x - v t' x'| ≤ C * ((dist x x' + |t - t'| ^ (1 / (2 * s))) / R) ^ α * M := by
  obtain ⟨α, C, hα, hC, hosc⟩ := exists_osc_decay_of_mem_pfdgClass (d := d) hd hs hs1 hμ hH
  obtain ⟨D, hD, hrec⟩ := exists_fractionalTail_recenter_le d hs
  refine ⟨α, 6 * (C * (2 * D + 1)) * 4 ^ α + 2 * 8 ^ α, hα, by positivity,
    fun t₀ x₀ R N M hR hN hNM u hu hM hT ↦ ?_⟩
  have hM0 : 0 ≤ M :=
    nonneg_of_ae_abs_le_euclideanBall hR (hM t₀ ⟨sub_le_self _ (by positivity), le_rfl⟩)
  have hR2 : 0 < R / 2 := by positivity
  set J := Icc (t₀ - R ^ (2 * s) + (R / 2) ^ (2 * s)) t₀
  have hJ : ∀ t ∈ J, Icc (t - (R / 2) ^ (2 * s)) t ⊆ Icc (t₀ - R ^ (2 * s)) t₀ := fun t ht ↦
    Icc_subset_Icc (by linarith [ht.1]) ht.2
  have hball : ∀ x ∈ ball x₀ (R / 2), ball x (R / 2) ⊆ ball x₀ R := fun x hx ↦
    ball_subset_ball' (by linarith [mem_ball.1 hx])
  -- the oscillation on the small cylinders
  have hK : ∀ t ∈ J, ∀ x ∈ ball x₀ (R / 2), ∀ r, 0 < r → r ≤ R / 4 → ∃ c : ℝ,
      ∀ τ ∈ Icc (t - r ^ (2 * s)) t, ∀ᵐ y ∂volume.restrict (ball x r),
        |u τ y - c| ≤ C * (2 * D + 1) * M * (2 / R) ^ α * r ^ α := by
    intro t ht x hx r hr hrR
    obtain ⟨c, hc⟩ := hosc t x (R / 2) N ((2 * D + 1) * M) hR2 hN
      (by
        have h1 : N * (R / 2) ^ (2 * s) ≤ N * R ^ (2 * s) := by gcongr; linarith
        have h2 : 0 ≤ 2 * D * M := by positivity
        linarith) u (mem_pfdgClass_of_subset hu (hJ t ht) (hball x hx))
      (fun τ hτ ↦ (ae_restrict_of_ae_restrict_of_subset (hball x hx) (hM τ (hJ t ht hτ))).mono
        fun y hy ↦ hy.trans (by nlinarith))
      (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (hJ t ht) hT,
          ae_restrict_mem measurableSet_Icc] with τ h1 h2
        refine (hrec (u τ) x₀ x R M M hR hx hM0 hM0 (hM τ (hJ t ht h2)) h1).trans
          (ENNReal.ofReal_le_ofReal (by nlinarith))) r hr (by linarith)
    refine ⟨c, fun τ hτ ↦ (hc τ hτ).mono fun y hy ↦ hy.trans (le_of_eq ?_)⟩
    rw [show r / (R / 2) = 2 / R * r by field_simp, Real.mul_rpow (by positivity) hr.le]
    ring
  obtain ⟨v, hv1, hv2, hv3⟩ := exists_holder_of_cylinder_osc hs isOpen_ball (by positivity) hα
    (by positivity) hK
  have hvM : ∀ t ∈ J, ∀ x ∈ ball x₀ (R / 2), |v t x| ≤ M := fun t ht x hx ↦
    hv2 t ht M (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith))
      (hM t (hJ t ht ⟨sub_le_self _ (by positivity), le_rfl⟩))) x hx
  refine ⟨v, fun t ht ↦ ⟨hv1 t ht, hvM t ht⟩, fun t ht x hx t' ht' x' hx' ↦ ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = dist x x' + |t - t'| ^ (1 / (2 * s)) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ |t - t'| ^ (1 / (2 * s)) := by positivity
  rw [← hδ]
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  rcases hδ0.eq_or_lt with h0 | hδ0
  · have h1 : dist x x' = 0 := by linarith [dist_nonneg (x := x) (y := x')]
    have h2 : |t - t'| ^ (1 / (2 * s)) = 0 := by linarith [dist_nonneg (x := x) (y := x')]
    rw [Real.rpow_eq_zero (abs_nonneg _) (by positivity), abs_eq_zero, sub_eq_zero] at h2
    rw [dist_eq_zero.1 h1, h2, sub_self, abs_zero]
    positivity
  have h1 : 0 ≤ (δ / R) ^ α := by positivity
  rcases le_or_gt (2 * δ) (R / 4) with hδR | hδR
  · refine (hv3 t ht x hx t' ht' x' hx' δ hδ0 hδR (by linarith) ?_).trans ?_
    · calc |t - t'| = (|t - t'| ^ (1 / (2 * s))) ^ (2 * s) := by
            rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel (by positivity), Real.rpow_one]
        _ ≤ δ ^ (2 * s) := by
            refine Real.rpow_le_rpow hτ0 ?_ (by positivity)
            linarith [dist_nonneg (x := x) (y := x')]
    · have e : (2 / R) ^ α * (2 * δ) ^ α = 4 ^ α * (δ / R) ^ α := by
        rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by norm_num)
          (by positivity)]
        congr 1
        ring
      calc 6 * (C * (2 * D + 1) * M * (2 / R) ^ α) * (2 * δ) ^ α
          = 6 * (C * (2 * D + 1)) * 4 ^ α * (δ / R) ^ α * M := by
            linear_combination 6 * (C * (2 * D + 1) * M) * e
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h2 : 1 ≤ 8 ^ α * (δ / R) ^ α := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.one_le_rpow ?_ hα.le
      rw [← mul_div_assoc, le_div_iff₀ hR]
      linarith
    calc |v t x - v t' x'| ≤ |v t x| + |v t' x'| := abs_sub _ _
      _ ≤ 2 * M := by linarith [hvM t ht x hx, hvM t' ht' x' hx']
      _ ≤ 2 * M * (8 ^ α * (δ / R) ^ α) := le_mul_of_one_le_right (by positivity) h2
      _ = 2 * 8 ^ α * (δ / R) ^ α * M := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

end EllipticRegularity
