import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.NonlocalABP
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Harnack
import PDEResLib.EllipticRegularity.Foundations.Covering.Euclidean

/-!
# The point estimate and the `L^ε` lemma for nonlocal supersolutions

Caffarelli–Silvestre (CPAM 2009), Lemma 9.1–Theorem 9.4, uniformly in `σ ∈ [σ₀, 2)`:

* `cube_measure_estimate` — the basic measure estimate on the unit cube `Q₀ = [0, 1)ᵈ`, rescaled
  from `abp_measure_estimate`;
* `dyadicPointEstimate_of_super` — the dyadic point estimate for `max(u, 1)` (by translation and
  dilation of the basic measure estimate);
* `measure_gt_le_unit` — the `L^ε` lemma on `Q₀` (the dyadic engine `measure_gt_le_rpow`);
* `lEps_isNonlocalPucciSuper` — the scaled form on balls: for `u ≥ 0` with `𝓜⁻ u ≤ C₀` in
  `B_{K r}(x₀)`, `|{u > t} ∩ B_r(x₀)| ≤ C r^d ((u(x₀) + C₀ r^σ)/t)^ε`.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009), §9.
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The unit cube -/

/-- The centre `(1/2, …, 1/2)` of the unit cube. -/
def cubeCenter (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 1 / 2

/-- `0 ∈ Q₀`. -/
theorem zero_mem_top : (0 : E) ∈ dyadicCube 0 0 := fun i ↦ by
  simp [dyadicInterval]

/-- The centre lies in `Q₀`. -/
theorem cubeCenter_mem_top : cubeCenter d ∈ dyadicCube 0 0 := fun i ↦ by
  simp only [dyadicInterval, cubeCenter, pow_zero, div_one, Pi.zero_apply, Int.cast_zero,
    zero_add, mem_Ico]
  norm_num

/-- `diam Q₀ ≤ d`. -/
theorem norm_sub_le_of_mem_top {x y : E} (hx : x ∈ dyadicCube 0 0) (hy : y ∈ dyadicCube 0 0) :
    ‖x - y‖ ≤ d := by
  rw [dyadicCube_eq_set] at hx hy
  simpa using DyadicCube.norm_sub_le_of_mem hx hy

/-- Points of `Q₀` have norm `≤ d`. -/
theorem norm_le_of_mem_top {x : E} (hx : x ∈ dyadicCube 0 0) : ‖x‖ ≤ d := by
  simpa using norm_sub_le_of_mem_top hx zero_mem_top

/-- The centre has norm `≤ d`. -/
theorem norm_cubeCenter_le : ‖cubeCenter d‖ ≤ d := norm_le_of_mem_top cubeCenter_mem_top

/-- `B_{1/2}(centre) ⊆ Q₀`. -/
theorem ball_cubeCenter_subset_top : ball (cubeCenter d) (1 / 2) ⊆ dyadicCube 0 0 := by
  intro y hy i
  rw [mem_ball, dist_eq_norm] at hy
  have h := (PiLp.norm_apply_le (y - cubeCenter d) i).trans_lt hy
  simp only [PiLp.sub_apply, cubeCenter, Real.norm_eq_abs, abs_lt] at h
  simp only [dyadicInterval, pow_zero, div_one, Pi.zero_apply, Int.cast_zero, zero_add, mem_Ico]
  constructor <;> linarith [h.1, h.2]

/-- `|Q₀| = 1`. -/
theorem volume_top : volume (dyadicCube 0 0 : Set E) = 1 := by
  rw [dyadicCube_eq_set, DyadicCube.volume_set]
  simp

/-! ### The basic measure estimate on the unit cube -/

variable (d) in
/-- **Basic measure estimate on the unit cube**: if `u ≥ 0`, `𝓜⁻ u ≤ ε₁` in `B_{22d}` and
`u ≤ 1` somewhere in `B_{4d}`, then `u ≤ M` on a fraction `μ` of `Q₀ = [0, 1)ᵈ`. -/
theorem cube_measure_estimate (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ ε₁ μ M : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 ∧ 0 < μ ∧ μ < 1 ∧ 1 < M ∧ ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ u : E → ℝ, (∀ x, 0 ≤ u x) →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₁) (ball 0 (22 * d)) u →
      (∃ x ∈ ball (0 : E) (4 * d), u x ≤ 1) →
      ENNReal.ofReal μ ≤ volume {y | y ∈ dyadicCube 0 0 ∧ u y ≤ M} := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 10 * d := ⟨_, rfl⟩
  have hL0 : 0 < L := by linarith
  obtain ⟨ε₀, c, M, hε₀, hc, h⟩ := abp_measure_estimate d hd hl hlL hσ₀
    (ρ₁ := 1 / (4 * L)) (by positivity) (one_div_le_one_div_of_le (by norm_num) (by linarith))
  refine ⟨min (ε₀ / L ^ 2) 1, min (L ^ d * c) (1 / 2), max M 2, by positivity, min_le_right _ _,
    by positivity, (min_le_right _ _).trans_lt (by norm_num),
    lt_of_lt_of_le one_lt_two (le_max_right _ _), fun σ hσ hσ2 u hu0 hu ⟨x, hx, hux⟩ ↦ ?_⟩
  set p := cubeCenter d
  have hp : ‖p‖ ≤ d := norm_cubeCenter_le
  have hsub : ball p (L * 2) ⊆ ball (0 : E) (22 * d) := ball_subset_ball' (by
    rw [dist_zero_right]; linarith)
  have hLσ : L ^ σ ≤ L ^ 2 := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hσ2.le
  -- the measure estimate for the rescaled function `z ↦ u(p + L z)`
  have key := h σ hσ hσ2 (fun z ↦ u (p + L • z)) (fun z ↦ hu0 _)
    (((hu.mono hsub fun _ _ ↦ le_rfl).comp_affine (hσ₀.le.trans hσ) hL0).mono subset_rfl
      fun z _ ↦ (mul_le_mul hLσ (min_le_left _ _) (by positivity) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
    ⟨L⁻¹ • (x - p), by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hL0]
      linarith [norm_sub_le x p, mem_ball_zero_iff.1 hx],
      by simpa only [smul_inv_smul₀ hL0.ne', add_sub_cancel] using hux⟩
  calc ENNReal.ofReal (min (L ^ d * c) (1 / 2)) ≤ ENNReal.ofReal (L ^ d * c) :=
        ENNReal.ofReal_le_ofReal (min_le_left _ _)
    _ = ENNReal.ofReal (L ^ d) * ENNReal.ofReal c := ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (L ^ d) * volume ((fun z ↦ p + L • z) ⁻¹'
          {y | y ∈ dyadicCube 0 0 ∧ u y ≤ max M 2}) := by
        refine mul_le_mul' le_rfl (key.trans (measure_mono fun z ⟨hz1, hz2⟩ ↦
          ⟨ball_cubeCenter_subset_top ?_, hz2.trans (le_max_left _ _)⟩))
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hL0.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz1) hL0).trans_eq
          (by field_simp; norm_num)
    _ = _ := (volume_eq_preimage_affine p hL0 _).symm

/-! ### The dyadic point estimate -/

/-- The lower corner of `dyadicCube k m`. -/
def dyadicCorner (k : ℕ) (m : Fin d → ℤ) : E := WithLp.toLp 2 fun i ↦ (m i : ℝ) / 2 ^ k

/-- `dyadicCube k m` is the image of `Q₀` under `z ↦ c + 2^{−k} z`. -/
theorem preimage_dyadicCube (k : ℕ) (m : Fin d → ℤ) :
    (fun z : E ↦ dyadicCorner k m + (1 / 2 ^ k : ℝ) • z) ⁻¹' dyadicCube k m = dyadicCube 0 0 := by
  have h2 : (0 : ℝ) < 1 / 2 ^ k := by positivity
  ext z
  simp only [mem_preimage, dyadicCube, mem_ofPred_eq, dyadicInterval, mem_Ico]
  refine forall_congr' fun i ↦ ?_
  simp only [dyadicCorner, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pow_zero, div_one,
    Pi.zero_apply, Int.cast_zero, zero_add]
  rw [add_div, add_lt_add_iff_left, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left h2,
    mul_lt_iff_lt_one_right h2]

/-- The corner lies in its cube. -/
theorem dyadicCorner_mem (k : ℕ) (m : Fin d → ℤ) : dyadicCorner k m ∈ dyadicCube k m := by
  have := preimage_dyadicCube k m ▸ (zero_mem_top (d := d))
  simpa using this

/-- `Q₀ ⊆ B_{23d}`. -/
theorem top_subset_ball (hd : 0 < d) : (dyadicCube 0 0 : Set E) ⊆ ball 0 (23 * d) := fun y hy ↦ by
  rw [mem_ball_zero_iff]
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith [norm_le_of_mem_top hy]

/-- Points of the parent of `dyadicCube (k+1) m` are within `2d 2^{−(k+1)}` of its corner. -/
theorem norm_sub_dyadicCorner_le {k : ℕ} {m : Fin d → ℤ} {x : E}
    (hx : x ∈ (euclideanUnitCube d).parent (dyadicCube (k + 1) m)) :
    ‖x - dyadicCorner (k + 1) m‖ ≤ 2 * d * (1 / 2 ^ (k + 1)) := by
  have hc : dyadicCorner (k + 1) m ∈ (⟨-((k + 1 : ℕ) : ℤ), m⟩ : DyadicCube d).set := by
    rw [← dyadicCube_eq_set]; exact dyadicCorner_mem _ _
  change x ∈ dyadicParent (dyadicCube (k + 1) m) at hx
  rw [dyadicCube_eq_set, dyadicParent_set] at hx
  have h := DyadicCube.norm_sub_le_of_mem hx (DyadicCube.set_subset_parent _ hc)
  refine h.trans (le_of_eq ?_)
  rw [DyadicCube.parent_j, zpow_add_one₀ two_ne_zero, zpow_neg, zpow_natCast]
  field_simp

open Classical in
/-- **The dyadic point estimate** for `v = max(u, 1)` (modified outside `B_{23d}` to be
measurable), from the basic measure estimate on the unit cube. -/
theorem dyadicPointEstimate_of_super (hd : 0 < d) {σ lam Lam ε₁ μ M : ℝ} (hσ0 : 0 ≤ σ)
    (hM : 1 < M) (hε₁ : 0 ≤ ε₁)
    (hU1 : ∀ u : E → ℝ, (∀ x, 0 ≤ u x) →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₁) (ball 0 (22 * d)) u →
      (∃ x ∈ ball (0 : E) (4 * d), u x ≤ 1) →
      ENNReal.ofReal μ ≤ volume {y | y ∈ dyadicCube 0 0 ∧ u y ≤ M})
    {u : E → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (hu : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₁) (ball 0 (23 * d)) u) :
    DyadicPointEstimatePointwise (euclideanUnitCube d)
      ((ball (0 : E) (23 * d)).piecewise (fun y ↦ max (u y) 1) (fun _ ↦ 1)) M μ := by
  set v := (ball (0 : E) (23 * d)).piecewise (fun y ↦ max (u y) 1) (fun _ ↦ 1)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hv1 (y : E) : 1 ≤ v y := by
    by_cases hy : y ∈ ball (0 : E) (23 * d) <;> simp only [v, hy, piecewise_eq_of_mem,
      not_false_eq_true, piecewise_eq_of_notMem, le_max_right, le_refl]
  have hvtop (y : E) (hy : y ∈ dyadicCube 0 0) : v y = max (u y) 1 :=
    piecewise_eq_of_mem _ _ _ (top_subset_ball hd hy)
  intro k Q hQ t ht ⟨x, hxP, hvx⟩
  have hQtop := DyadicSystem.subset_top _ hQ
  have hux : u x ≤ t := by
    rw [hvtop x (DyadicSystem.subset_top _ ((euclideanUnitCube d).parent_mem k _ hQ) hxP)] at hvx
    exact (le_max_left _ _).trans hvx
  obtain ⟨m, hm, rfl⟩ := hQ
  set s : ℝ := 1 / 2 ^ (k + 1) with hs_def
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two k.succ_ne_zero)
  set c := dyadicCorner (k + 1) m
  have hc : ‖c‖ ≤ d := norm_le_of_mem_top (hQtop (dyadicCorner_mem _ _))
  have ht1 : 1 ≤ t := (hv1 x).trans hvx
  have ht0 : 0 < t := by linarith
  have hxc := norm_sub_dyadicCorner_le hxP
  -- the measure estimate for the rescaled function `z ↦ u(c + s z)/t`
  have key := hU1 (fun z ↦ t⁻¹ * u (c + s • z)) (fun z ↦ mul_nonneg (by positivity) (hu0 _))
    (hu.const_mul_comp_affine hσ0 hs (inv_pos.2 ht0)
      (ball_subset_ball' (by rw [dist_zero_right]; nlinarith))
      ((mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ ht1)).trans
        (mul_le_of_le_one_left hε₁ (Real.rpow_le_one hs.le (by linarith) hσ0))))
    ⟨s⁻¹ • (x - c), by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hs]
      nlinarith, by
      rwa [smul_inv_smul₀ hs.ne', add_sub_cancel, inv_mul_le_one₀ ht0]⟩
  have hpre : {z | z ∈ dyadicCube 0 0 ∧ t⁻¹ * u (c + s • z) ≤ M} =
      (fun z ↦ c + s • z) ⁻¹' {y | y ∈ dyadicCube (k + 1) m ∧ u y ≤ M * t} := by
    ext z
    rw [← preimage_dyadicCube (k + 1) m]
    simp only [mem_ofPred_eq, mem_preimage, inv_mul_le_iff₀ ht0, mul_comm t M]
    rfl
  calc ENNReal.ofReal μ * volume (dyadicCube (k + 1) m : Set E)
      = ENNReal.ofReal (s ^ d) * ENNReal.ofReal μ := by
        rw [volume_eq_preimage_affine c hs, preimage_dyadicCube, volume_top, mul_one, mul_comm]
    _ ≤ volume {y | y ∈ dyadicCube (k + 1) m ∧ u y ≤ M * t} := by
        rw [volume_eq_preimage_affine c hs, ← hpre]; gcongr
    _ ≤ volume {y | y ∈ dyadicCube (k + 1) m ∧ v y ≤ M * t} := by
        refine measure_mono fun y ⟨hy, huy⟩ ↦ ⟨hy, ?_⟩
        rw [hvtop y (hQtop hy)]
        exact max_le huy (by nlinarith)

/-! ### The `L^ε` lemma -/

variable (d) in
/-- **The `L^ε` lemma on the unit cube** (CS Lemma 9.2). -/
theorem measure_gt_le_unit (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ ε₁ ε C : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 ∧ 0 < ε ∧ 0 < C ∧ ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ u : E → ℝ, (∀ x, 0 ≤ u x) →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₁) (ball 0 (23 * d)) u →
      (∃ x ∈ ball (0 : E) (4 * d), u x ≤ 1) →
      ∀ t : ℝ, 0 < t → volume {y | y ∈ dyadicCube 0 0 ∧ t < u y} ≤ ENNReal.ofReal (C * t ^
          (-ε)) := by
  classical
  obtain ⟨ε₁, μ, M, hε₁, hε₁1, hμ, hμ1, hM, hU1⟩ := cube_measure_estimate d hd hl hlL hσ₀
  obtain ⟨ε, C, hε, hC, hLε⟩ := measure_gt_le_rpow (X := E) (μ := volume) hM hμ hμ1
  refine ⟨ε₁, ε, C, hε₁, hε₁1, hε, hC, fun σ hσ hσ2 u hu0 hu hx t ht ↦ ?_⟩
  set v := (ball (0 : E) (23 * d)).piecewise (fun y ↦ max (u y) 1) (fun _ ↦ 1)
  have hvtop (y : E) (hy : y ∈ dyadicCube 0 0) : v y = max (u y) 1 :=
    piecewise_eq_of_mem _ _ _ (top_subset_ball hd hy)
  have hvm : Measurable v :=
    ContinuousOn.measurable_piecewise ((continuous_id.max continuous_const).comp_continuousOn
      hu.2.1) continuousOn_const measurableSet_ball
  have hpt := dyadicPointEstimate_of_super hd (hσ₀.le.trans hσ) hM hε₁.le (hU1 σ hσ hσ2) hu0 hu
  have htop : ENNReal.ofReal μ * volume (dyadicCube 0 0 : Set E) ≤
      volume {y | y ∈ (dyadicCube 0 0 : Set E) ∧ v y ≤ M} := by
    rw [volume_top, mul_one]
    refine (hU1 σ hσ hσ2 u hu0 (hu.mono (ball_subset_ball (by gcongr; norm_num)) fun _ _ ↦ le_rfl)
      hx).trans (measure_mono fun y ⟨hy, huy⟩ ↦ ⟨hy, ?_⟩)
    rw [hvtop y hy]; exact max_le huy hM.le
  have := hLε (euclideanUnitCube d) v hvm hpt.toDyadicPointEstimate htop t ht
  change volume {y | y ∈ (dyadicCube 0 0 : Set E) ∧ t < v y} ≤
    ENNReal.ofReal (C * t ^ (-ε)) * volume (dyadicCube 0 0 : Set E) at this
  rw [volume_top, mul_one] at this
  refine le_trans (measure_mono ?_) this
  exact fun y ⟨hy, hty⟩ ↦ ⟨hy, by rw [hvtop y hy]; exact hty.trans_le (le_max_left _ _)⟩

variable (d) in
/-- **The `L^ε` lemma, scaled** (CS Theorem 9.4): for `u ≥ 0` with `𝓜⁻ u ≤ C₀` in `B_{K r}(x₀)`,
`u(x₀) ≤ η` and `C₀ r^σ ≤ η`, `|{u > t} ∩ B_r(x₀)| ≤ C r^d (η/t)^ε`. -/
theorem lEps_isNonlocalPucciSuper (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ ε C K : ℝ, 0 < ε ∧ 0 < C ∧ 1 ≤ K ∧ ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ (x₀ : E) (r C₀ η : ℝ) (u : E → ℝ), 0 < r → 0 ≤ C₀ → 0 < η →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ C₀) (ball x₀ (K * r)) u → (∀ x, 0 ≤ u x) →
      u x₀ ≤ η → C₀ * r ^ σ ≤ η →
      ∀ t : ℝ, 0 < t →
        volume {y | y ∈ ball x₀ r ∧ t < u y} ≤ ENNReal.ofReal (C * r ^ d * (η / t) ^ ε) := by
  obtain ⟨ε₁, ε, C, hε₁, hε₁1, hε, hC, hLε⟩ := measure_gt_le_unit d hd hl hlL hσ₀
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨ε, 2 ^ d * C * (4 / ε₁) ^ ε, 48 * d, hε, by positivity, by linarith,
    fun σ hσ hσ2 x₀ r C₀ η u hr hC₀ hη hu hu0 hux hC₀r t ht ↦ ?_⟩
  have hp : ‖cubeCenter d‖ ≤ d := norm_cubeCenter_le
  set p := cubeCenter d
  set a : E := x₀ - (2 * r) • p
  have h2r : 0 < 2 * r := by positivity
  have hsub : ball a (2 * r * (23 * d)) ⊆ ball x₀ (48 * d * r) := ball_subset_ball' (by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg h2r.le]
    nlinarith)
  have hrhs : ε₁ / (4 * η) * ((2 * r) ^ σ * C₀) ≤ ε₁ := by
    have h2σ : (2 : ℝ) ^ σ ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hσ2.le).trans_eq (by norm_num)
    calc ε₁ / (4 * η) * ((2 * r) ^ σ * C₀) = ε₁ / (4 * η) * (2 ^ σ * (C₀ * r ^ σ)) := by
          rw [Real.mul_rpow two_pos.le hr.le]; ring
      _ ≤ ε₁ / (4 * η) * (4 * η) := by gcongr
      _ = ε₁ := div_mul_cancel₀ _ (by positivity)
  -- the unit-cube lemma for the rescaled function `z ↦ ε₁/(4η) u(a + 2r z)`
  have key := hLε σ hσ hσ2 (fun z ↦ ε₁ / (4 * η) * u (a + (2 * r) • z))
    (fun z ↦ mul_nonneg (by positivity) (hu0 _))
    (hu.const_mul_comp_affine (hσ₀.le.trans hσ) h2r (by positivity) hsub hrhs)
    ⟨p, by rw [mem_ball_zero_iff]; linarith, by
      simp only [a, sub_add_cancel]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith [hu0 x₀]⟩ (t * ε₁ / (4 * η)) (by positivity)
  calc volume {y | y ∈ ball x₀ r ∧ t < u y}
      = ENNReal.ofReal ((2 * r) ^ d) *
          volume ((fun z ↦ a + (2 * r) • z) ⁻¹' {y | y ∈ ball x₀ r ∧ t < u y}) :=
        volume_eq_preimage_affine a h2r _
    _ ≤ ENNReal.ofReal ((2 * r) ^ d) * ENNReal.ofReal (C * (t * ε₁ / (4 * η)) ^ (-ε)) := by
        refine mul_le_mul' le_rfl ((measure_mono ?_).trans key)
        rintro z ⟨hz1, hz2⟩
        refine ⟨ball_cubeCenter_subset_top ?_, ?_⟩
        · rw [mem_ball_iff_norm] at hz1 ⊢
          have : a + (2 * r) • z - x₀ = (2 * r) • (z - p) := by simp only [a, smul_sub]; abel
          rw [this, norm_smul, Real.norm_of_nonneg h2r.le] at hz1
          nlinarith
        · rw [mul_comm (ε₁ / (4 * η)), mul_div_assoc]
          exact mul_lt_mul_of_pos_right hz2 (by positivity)
    _ = ENNReal.ofReal (2 ^ d * C * (4 / ε₁) ^ ε * r ^ d * (η / t) ^ ε) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (by positivity),
          ← Real.inv_rpow (by positivity), mul_pow,
          show (t * ε₁ / (4 * η))⁻¹ = 4 / ε₁ * (η / t) by field_simp,
          Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring

end EllipticRegularity
