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
  set L : ℝ := 10 * d with hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨ε₀, c, M, hε₀, hc, h⟩ := abp_measure_estimate d hd hl hlL hσ₀
    (ρ₁ := 1 / (4 * L)) (by positivity) (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  refine ⟨min (ε₀ / L ^ 2) 1, min (L ^ d * c) (1 / 2), max M 2, by positivity, min_le_right _ _,
    by positivity, (min_le_right _ _).trans_lt (by norm_num),
    lt_of_lt_of_le one_lt_two (le_max_right _ _), fun σ hσ hσ2 u hu0 hu hx ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  set p := cubeCenter d
  -- the rescaled function `ũ(z) = u(p + L z)`
  set ũ : E → ℝ := fun z ↦ u (p + L • z)
  have hsub : ball p (L * 2) ⊆ ball (0 : E) (22 * d) := ball_subset_ball' (by
    rw [dist_zero_right]; linarith [norm_cubeCenter_le (d := d)])
  have hũ : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₀) (ball 0 2) ũ := by
    refine ((hu.mono hsub fun _ _ ↦ le_rfl).comp_affine hσ0.le hL0).mono subset_rfl
      fun z _ ↦ ?_
    have hLσ : L ^ σ ≤ L ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 hσ2.le
      rwa [Real.rpow_two] at this
    calc L ^ σ * min (ε₀ / L ^ 2) 1 ≤ L ^ 2 * (ε₀ / L ^ 2) :=
          mul_le_mul hLσ (min_le_left _ _) (by positivity) (by positivity)
      _ = ε₀ := by field_simp
  obtain ⟨x, hx, hux⟩ := hx
  have hz : L⁻¹ • (x - p) ∈ ball (0 : E) (1 / 2) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hL0]
    rw [mem_ball_zero_iff] at hx
    linarith [norm_sub_le x p, norm_cubeCenter_le (d := d)]
  have hũx : ũ (L⁻¹ • (x - p)) ≤ 1 := by
    simp only [ũ, smul_inv_smul₀ hL0.ne', add_sub_cancel]; exact hux
  have key := h σ hσ hσ2 ũ (fun z ↦ hu0 _) hũ ⟨_, hz, hũx⟩
  -- transport back to the cube
  have hpre : {z | z ∈ ball (0 : E) (2 * (1 / (4 * L))) ∧ ũ z ≤ M} ⊆
      (fun z ↦ p + L • z) ⁻¹' {y | y ∈ dyadicCube 0 0 ∧ u y ≤ max M 2} := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨ball_cubeCenter_subset_top ?_, hz2.trans (le_max_left _ _)⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hL0.le]
    rw [mem_ball_zero_iff] at hz1
    calc L * ‖z‖ < L * (2 * (1 / (4 * L))) := mul_lt_mul_of_pos_left hz1 hL0
      _ = 1 / 2 := by field_simp; ring
  calc ENNReal.ofReal (min (L ^ d * c) (1 / 2)) ≤ ENNReal.ofReal (L ^ d * c) :=
        ENNReal.ofReal_le_ofReal (min_le_left _ _)
    _ = ENNReal.ofReal (L ^ d) * ENNReal.ofReal c := ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (L ^ d) * volume ((fun z ↦ p + L • z) ⁻¹'
          {y | y ∈ dyadicCube 0 0 ∧ u y ≤ max M 2}) := by
        gcongr; exact key.trans (measure_mono hpre)
    _ = _ := (volume_eq_preimage_affine p hL0 _).symm

/-! ### The dyadic point estimate -/

/-- The lower corner of `dyadicCube k m`. -/
def dyadicCorner (k : ℕ) (m : Fin d → ℤ) : E := WithLp.toLp 2 fun i ↦ (m i : ℝ) / 2 ^ k

/-- `dyadicCube k m` is the image of `Q₀` under `z ↦ c + 2^{−k} z`. -/
theorem preimage_dyadicCube (k : ℕ) (m : Fin d → ℤ) :
    (fun z : E ↦ dyadicCorner k m + (1 / 2 ^ k : ℝ) • z) ⁻¹' dyadicCube k m = dyadicCube 0 0 := by
  ext z
  simp only [mem_preimage, dyadicCube, mem_ofPred_eq, dyadicInterval, mem_Ico]
  refine forall_congr' fun i ↦ ?_
  simp only [dyadicCorner, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pow_zero, div_one,
    Pi.zero_apply, Int.cast_zero, zero_add]
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  constructor
  · rintro ⟨h1, h3⟩
    constructor
    · have : 0 ≤ 1 / 2 ^ k * z i := by linarith
      exact nonneg_of_mul_nonneg_right (by linarith) (by positivity : (0 : ℝ) < 1 / 2 ^ k)
    · rw [add_div, add_lt_add_iff_left, one_div, inv_mul_lt_iff₀ h2, ← one_div,
        mul_one_div_cancel h2.ne'] at h3
      exact h3
  · rintro ⟨h1, h3⟩
    constructor
    · have : 0 ≤ 1 / 2 ^ k * z i := by positivity
      linarith
    · rw [add_div, add_lt_add_iff_left, one_div, inv_mul_lt_iff₀ h2, ← one_div,
        mul_one_div_cancel h2.ne']
      exact h3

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
  have hv1 : ∀ y, 1 ≤ v y := fun y ↦ by
    by_cases hy : y ∈ ball (0 : E) (23 * d)
    · simp only [v, piecewise_eq_of_mem _ _ _ hy]; exact le_max_right _ _
    · simp only [v, piecewise_eq_of_notMem _ _ _ hy]; rfl
  have hvtop : ∀ y ∈ (dyadicCube 0 0 : Set E), v y = max (u y) 1 := fun y hy ↦ by
    simp only [v, piecewise_eq_of_mem _ _ _ (top_subset_ball hd hy)]
  intro k Q hQ t ht ⟨x, hxP, hvx⟩
  have hQ' := hQ
  obtain ⟨m, hm, rfl⟩ := hQ
  set s : ℝ := 1 / 2 ^ (k + 1) with hs_def
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := by
    rw [hs_def, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, pow_succ]
    nlinarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2)]
  set c := dyadicCorner (k + 1) m
  have ht1 : 1 ≤ t := (hv1 x).trans hvx
  have hxtop : x ∈ (dyadicCube 0 0 : Set E) :=
    DyadicSystem.subset_top _ ((euclideanUnitCube d).parent_mem k _ hQ') hxP
  have hux : u x ≤ t := by rw [hvtop x hxtop] at hvx; exact (le_max_left _ _).trans hvx
  have hQtop : (dyadicCube (k + 1) m : Set E) ⊆ dyadicCube 0 0 :=
    DyadicSystem.subset_top _ hQ'
  have hctop : c ∈ (dyadicCube 0 0 : Set E) := hQtop (dyadicCorner_mem _ _)
  have hxc := norm_sub_dyadicCorner_le hxP
  -- the rescaled function `ũ(z) = u(c + s z)/t`
  set ũ : E → ℝ := fun z ↦ t⁻¹ * u (c + s • z)
  have hsub : ball c (s * (22 * d)) ⊆ ball (0 : E) (23 * d) := ball_subset_ball' (by
    rw [dist_zero_right]
    have := norm_le_of_mem_top hctop
    nlinarith)
  have hũ : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₁) (ball 0 (22 * d)) ũ := by
    refine (((hu.mono hsub fun _ _ ↦ le_rfl).comp_affine hσ0 hs).const_mul
      (inv_pos.2 (by linarith))).mono subset_rfl fun z _ ↦ ?_
    have hsσ : s ^ σ ≤ 1 := Real.rpow_le_one hs.le (by linarith) hσ0
    have htinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    calc t⁻¹ * (s ^ σ * ε₁) ≤ 1 * (1 * ε₁) := by gcongr
      _ = ε₁ := by ring
  have hz : s⁻¹ • (x - c) ∈ ball (0 : E) (4 * d) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hs]
    nlinarith
  have hũz : ũ (s⁻¹ • (x - c)) ≤ 1 := by
    simp only [ũ, smul_inv_smul₀ hs.ne', add_sub_cancel]
    rw [inv_mul_le_one₀ (by linarith)]; exact hux
  have key := hU1 ũ (fun z ↦ mul_nonneg (by positivity) (hu0 _)) hũ ⟨_, hz, hũz⟩
  have hpre : {z | z ∈ dyadicCube 0 0 ∧ ũ z ≤ M} =
      (fun z ↦ c + s • z) ⁻¹' {y | y ∈ dyadicCube (k + 1) m ∧ u y ≤ M * t} := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, ũ]
    rw [← preimage_dyadicCube (k + 1) m]
    simp only [mem_preimage]
    rw [inv_mul_le_iff₀ (by linarith), mul_comm t M]
  have hvolQ : volume (dyadicCube (k + 1) m : Set E) = ENNReal.ofReal (s ^ d) := by
    rw [volume_eq_preimage_affine c hs, preimage_dyadicCube, volume_top, mul_one]
  calc ENNReal.ofReal μ * volume (dyadicCube (k + 1) m : Set E)
      ≤ volume {z | z ∈ dyadicCube 0 0 ∧ ũ z ≤ M} * ENNReal.ofReal (s ^ d) := by
        rw [hvolQ]; gcongr
    _ = volume {y | y ∈ dyadicCube (k + 1) m ∧ u y ≤ M * t} := by
        rw [hpre, mul_comm, ← volume_eq_preimage_affine c hs]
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
  have hσ0 : 0 < σ₀ := hσ₀
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set v := (ball (0 : E) (23 * d)).piecewise (fun y ↦ max (u y) 1) (fun _ ↦ 1)
  have hvtop : ∀ y ∈ (dyadicCube 0 0 : Set E), v y = max (u y) 1 := fun y hy ↦ by
    simp only [v, piecewise_eq_of_mem _ _ _ (top_subset_ball hd hy)]
  have hvm : Measurable v :=
    ContinuousOn.measurable_piecewise ((continuous_id.max continuous_const).comp_continuousOn
      hu.2.1) continuousOn_const measurableSet_ball
  have hU1σ := hU1 σ hσ hσ2
  have hpt := dyadicPointEstimate_of_super hd (hσ₀.trans_le hσ).le hM hε₁.le hU1σ hu0 hu
  have hsub : ball (0 : E) (22 * d) ⊆ ball 0 (23 * d) := ball_subset_ball (by linarith)
  have htop : ENNReal.ofReal μ * volume (euclideanUnitCube d).top ≤
      volume {y | y ∈ (euclideanUnitCube d).top ∧ v y ≤ M} := by
    change ENNReal.ofReal μ * volume (dyadicCube 0 0 : Set E) ≤
      volume {y | y ∈ (dyadicCube 0 0 : Set E) ∧ v y ≤ M}
    rw [volume_top, mul_one]
    refine (hU1σ u hu0 (hu.mono hsub fun _ _ ↦ le_rfl) hx).trans
      (measure_mono fun y ⟨hy, huy⟩ ↦ ⟨hy, ?_⟩)
    rw [hvtop y hy]; exact max_le huy hM.le
  have := hLε (euclideanUnitCube d) v hvm hpt.toDyadicPointEstimate htop t ht
  change volume {y | y ∈ (dyadicCube 0 0 : Set E) ∧ t < v y} ≤
    ENNReal.ofReal (C * t ^ (-ε)) * volume (dyadicCube 0 0 : Set E) at this
  rw [volume_top, mul_one] at this
  have hsub' : {y | y ∈ (dyadicCube 0 0 : Set E) ∧ t < u y} ⊆
      {y | y ∈ (dyadicCube 0 0 : Set E) ∧ t < v y} := fun y ⟨hy, hty⟩ ↦
    ⟨hy, by rw [hvtop y hy]; exact hty.trans_le (le_max_left _ _)⟩
  exact (measure_mono hsub').trans this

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
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  set p := cubeCenter d
  set a : E := x₀ - (2 * r) • p
  have h2r : 0 < 2 * r := by positivity
  set ũ : E → ℝ := fun z ↦ ε₁ / (4 * η) * u (a + (2 * r) • z)
  have hsub : ball a (2 * r * (23 * d)) ⊆ ball x₀ (48 * d * r) := ball_subset_ball' (by
    have : dist a x₀ = 2 * r * ‖p‖ := by
      simp only [a, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg h2r.le]
    rw [this]
    nlinarith [norm_cubeCenter_le (d := d)])
  have hũ : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₁) (ball 0 (23 * d)) ũ := by
    refine (((hu.mono hsub fun _ _ ↦ le_rfl).comp_affine hσ0.le h2r).const_mul
      (by positivity : 0 < ε₁ / (4 * η))).mono subset_rfl fun z _ ↦ ?_
    have h2σ : (2 * r) ^ σ ≤ 4 * r ^ σ := by
      rw [Real.mul_rpow (by norm_num) hr.le]
      have : (2 : ℝ) ^ σ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ2.le
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [h4] at this
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hr.le _)
    calc ε₁ / (4 * η) * ((2 * r) ^ σ * C₀) ≤ ε₁ / (4 * η) * (4 * r ^ σ * C₀) := by gcongr
      _ = ε₁ * (C₀ * r ^ σ) / η := by field_simp
      _ ≤ ε₁ * η / η := by gcongr
      _ = ε₁ := by field_simp
  have hp : p ∈ ball (0 : E) (4 * d) := by
    rw [mem_ball_zero_iff]; linarith [norm_cubeCenter_le (d := d)]
  have hũp : ũ p ≤ 1 := by
    simp only [ũ, a, sub_add_cancel]
    calc ε₁ / (4 * η) * u x₀ ≤ ε₁ / (4 * η) * η := by gcongr
      _ = ε₁ / 4 := by field_simp
      _ ≤ 1 := by linarith
  have key := hLε σ hσ hσ2 ũ (fun z ↦ mul_nonneg (by positivity) (hu0 _)) hũ ⟨p, hp, hũp⟩
    (t * ε₁ / (4 * η)) (by positivity)
  have hpre : (fun z ↦ a + (2 * r) • z) ⁻¹' {y | y ∈ ball x₀ r ∧ t < u y} ⊆
      {z | z ∈ dyadicCube 0 0 ∧ t * ε₁ / (4 * η) < ũ z} := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨ball_cubeCenter_subset_top ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm] at hz1 ⊢
      have : a + (2 * r) • z - x₀ = (2 * r) • (z - p) := by
        simp only [a, smul_sub]; abel
      rw [this, norm_smul, Real.norm_of_nonneg h2r.le] at hz1
      nlinarith
    · simp only [ũ]
      rw [mul_comm (ε₁ / (4 * η)), mul_div_assoc]
      exact mul_lt_mul_of_pos_right hz2 (by positivity)
  calc volume {y | y ∈ ball x₀ r ∧ t < u y}
      = ENNReal.ofReal ((2 * r) ^ d) *
          volume ((fun z ↦ a + (2 * r) • z) ⁻¹' {y | y ∈ ball x₀ r ∧ t < u y}) :=
        volume_eq_preimage_affine a h2r _
    _ ≤ ENNReal.ofReal ((2 * r) ^ d) * ENNReal.ofReal (C * (t * ε₁ / (4 * η)) ^ (-ε)) := by
        gcongr; exact (measure_mono hpre).trans key
    _ = ENNReal.ofReal (2 ^ d * C * (4 / ε₁) ^ ε * r ^ d * (η / t) ^ ε) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), mul_pow,
          show (t * ε₁ / (4 * η))⁻¹ = 4 / ε₁ * (η / t) by field_simp,
          Real.mul_rpow (by positivity) (by positivity)]
        ring

end EllipticRegularity
