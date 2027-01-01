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

/-- **Continuous representatives from the oscillation on balls**: if `f` is within `K r^α` of a
constant on `B_r(x)` for all `x ∈ U` and `r ≤ ρ`, then `f` agrees almost everywhere on `U` with a
function which is continuous on `U`. The exceptional set is found with a countable family of
balls. -/
private theorem exists_continuousOn_of_ball_osc {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    {K α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (h : ∀ x ∈ U, ∀ r, 0 < r → r ≤ ρ →
      ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (ball x r), |f y - c| ≤ K * r ^ α) :
    ∃ v : E → ℝ, ContinuousOn v U ∧ ∀ᵐ x ∂volume.restrict U, f x = v x := by
  choose! c hc using h
  have hall : ∀ᵐ y : E, ∀ (n : ℕ) (q : ℚ), denseSeq E n ∈ U → 0 < (q : ℝ) → (q : ℝ) ≤ ρ →
      y ∈ ball (denseSeq E n) q → |f y - c (denseSeq E n) q| ≤ K * (q : ℝ) ^ α := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun q ↦ ?_
    simp only [Filter.eventually_imp_distrib_left]
    exact fun h1 h2 h3 ↦ (ae_restrict_iff' measurableSet_ball).1 (hc _ h1 q h2 h3)
  have hcl := (Measure.dense_of_ae hall).open_subset_closure_inter hU
  set S := U ∩ {y | ∀ (n : ℕ) (q : ℚ), denseSeq E n ∈ U → 0 < (q : ℝ) → (q : ℝ) ≤ ρ →
    y ∈ ball (denseSeq E n) q → |f y - c (denseSeq E n) q| ≤ K * (q : ℝ) ^ α}
  have hlim : ∀ x ∈ U, ∃ l, Tendsto f (𝓝[S] x) (𝓝 l) := fun x hx ↦ by
    have := mem_closure_iff_nhdsWithin_neBot.1 (hcl hx)
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨this.map f, fun ε hε ↦ ?_⟩)
    obtain ⟨η, hη, hηρ, hηε⟩ := exists_mul_rpow_le_of_pos hα |K| (by positivity : 0 < ε / 3) hρ
    obtain ⟨q, hq0, hqη⟩ := exists_rat_btwn hη
    obtain ⟨n, hnU, hnx⟩ := (denseRange_denseSeq E).exists_mem_open
      (hU.inter (isOpen_ball (x := x) (ε := q))) ⟨x, hx, mem_ball_self hq0⟩
    refine ⟨f '' (S ∩ ball (denseSeq E n) q), image_mem_map (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_comm.1 hnx)))), ?_⟩
    have hq : K * (q : ℝ) ^ α ≤ |K| * η ^ α := by gcongr; exact le_abs_self K
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    have h1 := hy.1.2 n q hnU hq0 (hqη.le.trans hηρ.le) hy.2
    have h2 := hz.1.2 n q hnU hq0 (hqη.le.trans hηρ.le) hz.2
    rw [Real.dist_eq, abs_lt]
    rw [abs_le] at h1 h2
    constructor <;> linarith
  refine ⟨extendFrom S f, continuousOn_extendFrom hcl hlim, ?_⟩
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hU.measurableSet] with y hy hyU
  obtain ⟨l, hl⟩ := hlim y hyU
  rw [extendFrom_eq (hcl hyU) hl]
  exact tendsto_nhds_unique (tendsto_pure_nhds f y) (hl.mono_left (pure_le_nhdsWithin ⟨hyU, hy⟩))

/-- A bound which holds almost everywhere on the open set `V` holds at every point of `U ∩ V` for
the representative which is continuous on `U`. -/
private theorem abs_sub_le_of_ae_restrict {f v : E → ℝ} {U V : Set E} (hU : IsOpen U)
    (hV : IsOpen V) (hv : ContinuousOn v U) (hfv : ∀ᵐ y ∂volume.restrict U, f y = v y) {c A : ℝ}
    (h : ∀ᵐ y ∂volume.restrict V, |f y - c| ≤ A) {x : E} (hx : x ∈ U ∩ V) : |v x - c| ≤ A := by
  have h1 := (Measure.dense_of_ae (((ae_restrict_iff' hV.measurableSet).1 h).and
    ((ae_restrict_iff' hU.measurableSet).1 hfv))).open_subset_closure_inter (hU.inter hV) hx
  rw [mem_closure_iff_nhdsWithin_neBot] at h1
  have h2 : Tendsto (fun y ↦ |v y - c|) (𝓝[U ∩ V ∩ {y | (y ∈ V → |f y - c| ≤ A) ∧
      (y ∈ U → f y = v y)}] x) (𝓝 |v x - c|) :=
    (((hv x hx.1).mono (inter_subset_left.trans inter_subset_left)).sub_const c).abs
  refine le_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun y hy ↦ ?_)
  rw [← hy.2.2 hy.1.1]
  exact hy.2.1 hy.1.2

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
  have hself : ∀ (t r : ℝ), 0 < r → t ∈ Icc (t - r ^ (2 * s)) t := fun t r hr ↦
    ⟨sub_le_self _ (by positivity), le_rfl⟩
  choose! v hvc hv using fun t ht ↦ exists_continuousOn_of_ball_osc (f := u t) hU hα hρ
    fun x hx r hr hrρ ↦ (h t ht x hx r hr hrρ).imp fun c hc ↦ hc t (hself t r hr)
  -- both points are in the cylinder of radius `2 δ` whose vertex is the later point
  have hhol : ∀ t ∈ J, ∀ x ∈ U, ∀ t' ∈ J, ∀ x' ∈ U, ∀ δ, 0 < δ → 2 * δ ≤ ρ → dist x x' ≤ δ →
      t' ≤ t → t - t' ≤ δ ^ (2 * s) → |v t x - v t' x'| ≤ 6 * K * (2 * δ) ^ α := by
    intro t ht x hx t' ht' x' hx' δ hδ hδρ hxx htt htδ
    obtain ⟨c, hc⟩ := h t ht x hx (2 * δ) (by positivity) hδρ
    have h1 := abs_sub_le_of_ae_restrict hU isOpen_ball (hvc t ht) (hv t ht)
      (hc t (hself t _ (by positivity))) ⟨hx, mem_ball_self (by positivity)⟩
    have h2 : δ ^ (2 * s) ≤ (2 * δ) ^ (2 * s) := by gcongr; linarith
    have h3 := abs_sub_le_of_ae_restrict hU isOpen_ball (hvc t' ht') (hv t' ht')
      (hc t' ⟨by linarith, htt⟩) ⟨hx', mem_ball'.2 (by linarith)⟩
    have h4 : 0 ≤ K * (2 * δ) ^ α := by positivity
    rw [abs_le] at h1 h3 ⊢
    constructor <;> linarith
  refine ⟨v, hv, fun t ht M hM x hx ↦ ?_, fun t ht x hx t' ht' x' hx' δ hδ hδρ hxx htt ↦ ?_⟩
  · simpa only [sub_zero] using abs_sub_le_of_ae_restrict (c := 0) hU hU (hvc t ht) (hv t ht)
      (by simpa only [sub_zero] using hM) ⟨hx, hx⟩
  · rcases le_total t' t with h1 | h1
    · exact hhol t ht x hx t' ht' x' hx' δ hδ hδρ hxx h1 ((le_abs_self _).trans htt)
    · rw [abs_sub_comm]
      exact hhol t' ht' x' hx' t ht x hx δ hδ hδρ (by rwa [dist_comm]) h1
        ((le_abs_self _).trans (by rwa [abs_sub_comm]))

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
  have hx0 : 0 ≤ dist x x' := dist_nonneg
  have hτ0 : 0 ≤ |t - t'| ^ (1 / (2 * s)) := by positivity
  set δ := dist x x' + |t - t'| ^ (1 / (2 * s)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  rcases hδ0.eq_or_lt with h0 | hδ0
  · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg hx0 hτ0).1 (hδ.symm.trans h0.symm)
    rw [Real.rpow_eq_zero (abs_nonneg _) (by positivity), abs_eq_zero, sub_eq_zero] at h2
    rw [dist_eq_zero.1 h1, h2, sub_self, abs_zero]
    positivity
  have h1 : 0 ≤ (δ / R) ^ α * M := by positivity
  rcases le_or_gt (2 * δ) (R / 4) with hδR | hδR
  · refine (hv3 t ht x hx t' ht' x' hx' δ hδ0 hδR (by linarith) ?_).trans ?_
    · rw [← Real.rpow_inv_le_iff_of_pos (abs_nonneg _) hδ0.le (by positivity), ← one_div]
      linarith
    · have e : (2 / R) ^ α * (2 * δ) ^ α = 4 ^ α * (δ / R) ^ α := by
        rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by norm_num)
          (by positivity)]
        ring_nf
      linear_combination 6 * (C * (2 * D + 1) * M) * e + 2 * 8 ^ α * h1
  · have h2 : 1 ≤ 8 ^ α * (δ / R) ^ α := by
      rw [← Real.mul_rpow (by norm_num) (by positivity), ← mul_div_assoc]
      exact Real.one_le_rpow ((one_le_div hR).2 (by linarith)) hα.le
    have h3 := abs_sub (v t x) (v t' x')
    have h4 : 0 ≤ 6 * (C * (2 * D + 1)) * 4 ^ α * ((δ / R) ^ α * M) := by positivity
    linarith [hvM t ht x hx, hvM t' ht' x' hx', mul_le_mul_of_nonneg_right h2 hM0]

end EllipticRegularity
