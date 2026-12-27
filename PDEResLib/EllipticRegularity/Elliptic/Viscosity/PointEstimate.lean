import PDEResLib.EllipticRegularity.Elliptic.Viscosity.MeasureEstimate
import PDEResLib.EllipticRegularity.Harnack
import PDEResLib.EllipticRegularity.Covering.Euclidean

/-!
# The dyadic point estimate and the `L^ε` lemma for supersolutions

* `dyadicPointEstimate_of_isPucciSuper` — the basic measure estimate
  (`measure_estimate_isPucciSuper`), applied on each dyadic cube `Q` of `[0, 1)ᵈ` at the scale of
  `Q`, gives the **dyadic point estimate** (`DyadicPointEstimatePointwise`) for a nonnegative supersolution `v` that is bounded below on the
  cube and whose right-hand side is small compared with that bound; and, if `v ≤ 1` somewhere near
  the cube, `|{v ≤ M} ∩ [0, 1)ᵈ| ≥ μ₀` (the starting point of the measure decay);
* `lintegral_rpow_le_of_isPucciSuper` — the **`L^ε` estimate** at unit scale: for `u ∈ S̄(λ, Λ, f)`
  in `B_1`, `u ≥ 0`, `u ≤ 1` somewhere in `B_{1/4}` and `‖f‖_{L^d(B_1)} ≤ ε₁`,
  `∫_{B_{1/4}} u^ε ≤ C |B_{1/4}|` (Caffarelli–Cabré, Lemma 4.6). The ball `B_{1/4}` is covered by
  the dyadic cubes of side `2^{−(d+4)}` that meet it; on each, the rescaled function satisfies the
  dyadic point estimate, so `measure_gt_le_rpow` (`Abstract/Harnack.lean`) gives the decay of
  `|{u > t} ∩ Q|`; summing over the cubes and the layer-cake formula give the bound.
-/

open MeasureTheory Metric PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Dyadic cubes: membership, center, diameter, volume -/

/-- Membership in a dyadic cube is given coordinatewise by half-open intervals of length `(2 ^ k :
ℝ)⁻¹`. -/
theorem mem_dyadicCube_iff {k : ℕ} {m : Fin d → ℤ} {x : E} :
    x ∈ dyadicCube k m ↔ ∀ i, (m i : ℝ) / 2 ^ k ≤ x i ∧ x i < ((m i : ℝ) + 1) / 2 ^ k := by
  simp [dyadicCube, dyadicInterval]

/-- A point belongs to the top Euclidean dyadic cube exactly when each coordinate lies in `Ico 0
1`. -/
theorem mem_euclideanUnitCube_top_iff {y : E} :
    y ∈ (euclideanUnitCube d).top ↔ ∀ i, 0 ≤ y i ∧ y i < 1 := by
  simp [euclideanUnitCube, dyadicCube, dyadicInterval]

/-- The center `((mᵢ + 1/2) 2⁻ᵏ)ᵢ` of `dyadicCube k m`. -/
def dyadicCenter (k : ℕ) (m : Fin d → ℤ) : E := WithLp.toLp 2 fun i => ((m i : ℝ) + 1 / 2) / 2 ^ k

/-- The ball of radius half the side around the center lies in the cube. -/
theorem ball_dyadicCenter_subset (k : ℕ) (m : Fin d → ℤ) :
    ball (dyadicCenter k m) ((2 ^ k)⁻¹ / 2) ⊆ dyadicCube k m := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  rw [mem_dyadicCube_iff]
  intro i
  have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - dyadicCenter k m) i).trans_lt hy
  rw [abs_lt] at h
  simp only [PiLp.sub_apply, dyadicCenter] at h
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  constructor
  · rw [div_le_iff₀ hk]
    have := h.1
    field_simp at this ⊢
    linarith
  · rw [lt_div_iff₀ hk]
    have := h.2
    field_simp at this ⊢
    linarith

/-- The center of a dyadic cube lies in the cube. -/
theorem dyadicCenter_mem (k : ℕ) (m : Fin d → ℤ) : dyadicCenter k m ∈ dyadicCube k m :=
  ball_dyadicCenter_subset k m (mem_ball_self (by positivity))

/-- Points of `dyadicCube k m` are at distance at most `d 2⁻ᵏ`. -/
theorem norm_sub_le_of_mem_dyadicCube {k : ℕ} {m : Fin d → ℤ} {x y : E}
    (hx : x ∈ dyadicCube k m) (hy : y ∈ dyadicCube k m) : ‖x - y‖ ≤ d * (2 ^ k)⁻¹ := by
  rw [dyadicCube_eq_set] at hx hy
  simpa [zpow_neg, zpow_natCast] using DyadicCube.norm_sub_le_of_mem hx hy

/-- The volume of a dyadic cube of generation `k` is its side length raised to the dimension. -/
theorem volume_dyadicCube (k : ℕ) (m : Fin d → ℤ) :
    volume (dyadicCube k m) = ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ d) := by
  rw [dyadicCube_eq_set, DyadicCube.volume_set, ENNReal.ofReal_pow (by positivity)]
  simp [zpow_neg, zpow_natCast]

/-! ### The dyadic point estimate -/

/-- The center of the unit cube. -/
abbrev unitCenter (d : ℕ) : EuclideanSpace ℝ (Fin d) := dyadicCenter 0 0

/-- **Dyadic point estimate** for a nonnegative supersolution `v` in `Ω ⊇ B̄_{1/(2r)}(Q₀)`
(`Q₀ = [0, 1)ᵈ`) with `v ≥ a` on `Q₀` and `‖f‖_{L^d(Ω)} ≤ 2rε₀ a`; also for any `v'` that agrees
with `v` on `Q₀`. If moreover `v ≤ 1` somewhere in `B_{θ/(2r)}` around the center of `Q₀` and
`a ≤ 1`, then `|{v' ≤ M} ∩ Q₀| ≥ μ₀ |Q₀|`. -/
theorem dyadicPointEstimate_of_isPucciSuper (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    {θ r : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) (hr : 0 < r) (hθr : 4 * d * r < θ) :
    ∃ M μ₀ ε₀ : ℝ, 1 < M ∧ 0 < μ₀ ∧ μ₀ < 1 ∧ 0 < ε₀ ∧ ∀ (Ω : Set E) (v f : E → ℝ) (a : ℝ),
      IsPucciSuper lam Lam f Ω v → ContinuousOn f Ω → (∀ x ∈ Ω, 0 ≤ v x) →
      (∀ y ∈ (euclideanUnitCube d).top, closedBall y (1 / (2 * r)) ⊆ Ω) → 0 < a →
      (∀ y ∈ (euclideanUnitCube d).top, a ≤ v y) →
      ENNReal.ofReal (1 / (2 * r)) * eLpNormWithoutMeasurability f d (volume.restrict Ω) ≤ ENNReal.ofReal (ε₀ * a) →
      ∀ v' : E → ℝ, (∀ y ∈ (euclideanUnitCube d).top, v' y = v y) →
      DyadicPointEstimatePointwise (euclideanUnitCube d) v' M μ₀ ∧
      ((∃ y ∈ ball (unitCenter d) (θ / (2 * r)), v y ≤ 1) → a ≤ 1 →
        ENNReal.ofReal μ₀ * volume (euclideanUnitCube d).top ≤
          volume {y | y ∈ (euclideanUnitCube d).top ∧ v' y ≤ M}) := by
  obtain ⟨M, ε₀, c, hM, hε₀, hc, hest⟩ := measure_estimate_isPucciSuper hd hl hlL hθ0 hθ hr
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set μ₀ := min (c / (2 * r) ^ d) (1 / 2) with hμ₀
  have hμ₀0 : 0 < μ₀ := lt_min (by positivity) (by norm_num)
  refine ⟨M, μ₀, ε₀, hM, hμ₀0, (min_le_right _ _).trans_lt (by norm_num), hε₀,
    fun Ω v f a hv hfc hv0 hΩ ha hva hf v' hv' => ⟨?_, ?_⟩⟩
  · -- the estimate on a cube `Q` of generation `k + 1`, applied at the scale `ρ = s / (2r)`
    rintro k Q hQ t ht ⟨x, hxP, hxt⟩
    have hP := (euclideanUnitCube d).parent_mem k Q hQ
    have hQP := (euclideanUnitCube d).subset_parent k Q hQ
    have hQtop := (euclideanUnitCube d).subset_top hQ
    have hxtop := (euclideanUnitCube d).subset_top hP hxP
    obtain ⟨m, -, rfl⟩ := hQ
    obtain ⟨m', -, hP'⟩ := hP
    set s : ℝ := ((2 : ℝ) ^ (k + 1))⁻¹ with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hsk : ((2 : ℝ) ^ k)⁻¹ = 2 * s := by rw [hs, pow_succ]; field_simp
    set cQ := dyadicCenter (k + 1) m
    set ρ := s / (2 * r) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hxc : ‖x - cQ‖ ≤ d * (2 * s) := by
      rw [← hsk]
      rw [hP'] at hxP hQP
      exact norm_sub_le_of_mem_dyadicCube hxP (hQP (dyadicCenter_mem _ _))
    have hvx : v x ≤ t := hv' x hxtop ▸ hxt
    have hta : a ≤ t := (hva x hxtop).trans hvx
    have hf' : ENNReal.ofReal ρ * eLpNormWithoutMeasurability f d (volume.restrict Ω) ≤ ENNReal.ofReal (ε₀ * t) :=
      calc ENNReal.ofReal ρ * eLpNormWithoutMeasurability f d (volume.restrict Ω)
          ≤ ENNReal.ofReal (1 / (2 * r)) * eLpNormWithoutMeasurability f d (volume.restrict Ω) := by
            gcongr; exact div_le_div_of_nonneg_right hs1 (by positivity)
        _ ≤ ENNReal.ofReal (ε₀ * a) := hf
        _ ≤ ENNReal.ofReal (ε₀ * t) := by gcongr
    have key := hest Ω v f cQ ρ t hρ0 ht hv hfc hv0
      ((closedBall_subset_closedBall (div_le_div_of_nonneg_right hs1 (by positivity))).trans
        (hΩ cQ (hQtop (dyadicCenter_mem _ _))))
      ⟨x, by
        rw [mem_ball, dist_eq_norm]
        refine hxc.trans_lt ?_
        rw [hρ, mul_div_assoc', lt_div_iff₀ (by positivity)]
        nlinarith, hvx⟩ hf'
    calc ENNReal.ofReal μ₀ * volume (dyadicCube (k + 1) m)
        ≤ ENNReal.ofReal (c * ρ ^ d) := by
          rw [volume_dyadicCube, ← ENNReal.ofReal_mul hμ₀0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hρ, div_pow]
          calc μ₀ * s ^ d ≤ c / (2 * r) ^ d * s ^ d :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
            _ = _ := by ring
      _ ≤ _ := key
      _ ≤ _ := measure_mono fun y ⟨hy, hyv⟩ => by
          have hyQ : y ∈ dyadicCube (k + 1) m := ball_dyadicCenter_subset (k + 1) m
            (by rwa [show r * ρ = s / 2 by rw [hρ]; field_simp] at hy)
          exact ⟨hyQ, (hv' y (hQtop hyQ)).symm ▸ hyv⟩
  · rintro ⟨y, hy, hy1⟩ ha1
    have hc₀ : unitCenter d ∈ (euclideanUnitCube d).top := dyadicCenter_mem 0 0
    have key := hest Ω v f (unitCenter d) (1 / (2 * r)) 1 (by positivity) one_pos hv hfc hv0
      (hΩ _ hc₀) ⟨y, by rwa [mul_one_div], hy1⟩
      (hf.trans (by gcongr))
    calc ENNReal.ofReal μ₀ * volume (euclideanUnitCube d).top
        ≤ ENNReal.ofReal (c * (1 / (2 * r)) ^ d) := by
          rw [show (euclideanUnitCube d).top = dyadicCube 0 0 from rfl, volume_dyadicCube]
          simp only [pow_zero, inv_one, one_pow, ENNReal.ofReal_one, mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_pow, one_pow, ← div_eq_mul_one_div]
          exact min_le_left _ _
      _ ≤ _ := key
      _ ≤ _ := measure_mono fun y' ⟨hy', hyv⟩ => by
          have hyQ : y' ∈ (euclideanUnitCube d).top := ball_dyadicCenter_subset 0 0
            (by rwa [show r * (1 / (2 * r)) = ((2 : ℝ) ^ 0)⁻¹ / 2 by field_simp] at hy')
          exact ⟨hyQ, (hv' y' hyQ).symm ▸ by simpa using hyv⟩

/-! ### The `L^ε` estimate -/

/-- The affine map `y ↦ a + 2^{−N} y` with `a = 2^{−N} m` sends `[0, 1)ᵈ` onto `dyadicCube N m`. -/
theorem mem_top_iff_affine_mem_dyadicCube (N : ℕ) (m : Fin d → ℤ) (y : E) :
    y ∈ (euclideanUnitCube d).top ↔
      (WithLp.toLp 2 (fun i => (m i : ℝ) / 2 ^ N) : E) + ((2 : ℝ) ^ N)⁻¹ • y ∈ dyadicCube N m := by
  rw [mem_euclideanUnitCube_top_iff, mem_dyadicCube_iff]
  refine forall_congr' fun i => ?_
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show ((m i : ℝ) + 1) / 2 ^ N = (m i : ℝ) / 2 ^ N + (2 ^ N)⁻¹ * 1 by ring,
    le_add_iff_nonneg_right, add_lt_add_iff_left, mul_lt_mul_iff_right₀ (inv_pos.2 hN),
    mul_nonneg_iff_of_pos_left (inv_pos.2 hN)]

/-- `d ≤ 2ᵈ`, so `d 2^{−(d+4)} ≤ 1/16`. -/
theorem natCast_mul_inv_two_pow_le (d : ℕ) : (d : ℝ) * ((2 : ℝ) ^ (d + 4))⁻¹ ≤ 1 / 16 := by
  have h : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [pow_add, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  norm_num
  linarith

/-- **The `L^ε` estimate** for supersolutions at unit scale (Caffarelli–Cabré, Lemma 4.6). -/
theorem lintegral_rpow_le_of_isPucciSuper (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ ε C ε₁ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < ε₁ ∧ ∀ u f : E → ℝ,
      IsPucciSuper lam Lam f (ball 0 1) u → ContinuousOn f (ball 0 1) →
      (∀ x ∈ ball (0 : E) 1, 0 ≤ u x) → ∀ x ∈ ball (0 : E) (1 / 4), u x ≤ 1 →
      eLpNorm f d (volume.restrict (ball (0 : E) 1)) ≤ ENNReal.ofReal ε₁ →
      ∫⁻ y in ball (0 : E) (1 / 4), ENNReal.ofReal (u y ^ ε) ≤
        ENNReal.ofReal C * volume (ball (0 : E) (1 / 4)) := by
  -- cubes of side `σ = 2^{−N}`, `N = d + 4`; the estimate on `Q₀` at the ratio `r = 8σ/11`
  set N := d + 4
  set σ : ℝ := ((2 : ℝ) ^ N)⁻¹ with hσ
  have hσ0 : 0 < σ := by positivity
  have hdσ : d * σ ≤ 1 / 16 := natCast_mul_inv_two_pow_le d
  set r : ℝ := 8 * σ / 11 with hr
  have hr0 : 0 < r := by positivity
  have hσr : σ / (2 * r) = 11 / 16 := by rw [hr]; field_simp; norm_num
  have hθr : 4 * d * r < 7 / 8 := by rw [hr]; nlinarith
  obtain ⟨M, μ₀, ε₀, hM, hμ₀, hμ₀1, hε₀, hpt⟩ := dyadicPointEstimate_of_isPucciSuper hd hl hlL
    (θ := 7 / 8) (by norm_num) (by norm_num) hr0 hθr
  obtain ⟨ε, C₁, hε, hC₁, hLε⟩ := measure_gt_le_rpow (X := E) (μ := volume) hM hμ₀ hμ₀1
  obtain ⟨C', hC', hlayer⟩ :=
    setLIntegral_rpow_le_of_measure_gt_le (X := E) (μ := volume) hε (C := C₁ * 4 ^ d)
      (by positivity)
  refine ⟨ε / 2, 2 ^ (ε / 2) * C', ε₀, by positivity, by positivity, hε₀,
    fun u f hu hfc hu0 x hx hux hf => ?_⟩
  -- `ũ = (u + 1)/2 ≥ 1/2`, extended by `0` outside `B_1` to a measurable `U`
  set ũ : E → ℝ := fun y => 1 / 2 * u y + 1 / 2 with hũdef
  have hũ : IsPucciSuper lam Lam (fun y => 1 / 2 * f y) (ball 0 1) ũ :=
    hu.affine hl hlL (by norm_num) (1 / 2)
  classical
  set U : E → ℝ := (ball (0 : E) 1).piecewise ũ 0 with hUdef
  have hUm : Measurable U := hũ.1.measurable_piecewise continuousOn_const measurableSet_ball
  have hU : ∀ y ∈ ball (0 : E) 1, U y = ũ y := fun y hy => Set.piecewise_eq_of_mem _ _ _ hy
  -- the cubes meeting `B_{1/4}`
  set S := {m : Fin d → ℤ | (dyadicCube N m ∩ ball (0 : E) (1 / 4)).Nonempty}
  have hnear : ∀ m ∈ S, ∀ y ∈ dyadicCube N m, ‖y‖ < 1 / 4 + d * σ := by
    rintro m ⟨p, hpQ, hp⟩ y hy
    rw [mem_ball_zero_iff] at hp
    calc ‖y‖ ≤ ‖y - p‖ + ‖p‖ := norm_le_norm_sub_add y p
      _ < d * σ + 1 / 4 := add_lt_add_of_le_of_lt (norm_sub_le_of_mem_dyadicCube hy hpQ) hp
      _ = _ := add_comm _ _
  -- the distribution of `U` on each cube
  have hcube : ∀ m ∈ S, ∀ t : ℝ, 0 < t → volume {y | y ∈ dyadicCube N m ∧ t < U y} ≤
      ENNReal.ofReal (C₁ * t ^ (-ε)) * volume (dyadicCube N m) := by
    intro m hm t ht
    set a : E := WithLp.toLp 2 fun i => (m i : ℝ) / 2 ^ N
    set T : E → E := fun y => a + σ • y with hT
    have hTQ := mem_top_iff_affine_mem_dyadicCube (d := d) N m
    have hTn : ∀ y y', ‖T y' - T y‖ = σ * ‖y' - y‖ := fun y y' => by
      rw [hT, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hσ0.le]
    have hTtop : ∀ y ∈ (euclideanUnitCube d).top, ‖T y‖ < 1 / 4 + d * σ := fun y hy =>
      hnear m hm _ ((hTQ y).1 hy)
    have hΩ : ∀ y ∈ (euclideanUnitCube d).top, closedBall y (1 / (2 * r)) ⊆ T ⁻¹' ball 0 1 := by
      intro y hy y' hy'
      rw [mem_closedBall, dist_eq_norm] at hy'
      rw [Set.mem_preimage, mem_ball_zero_iff]
      have h1 : σ * ‖y' - y‖ ≤ 11 / 16 := by
        rw [← hσr]
        exact (mul_le_mul_of_nonneg_left hy' hσ0.le).trans_eq (by ring)
      calc ‖T y'‖ ≤ ‖T y' - T y‖ + ‖T y‖ := norm_le_norm_sub_add _ _
        _ < 1 := by rw [hTn]; linarith [hTtop y hy]
    have hTU : ∀ y ∈ (euclideanUnitCube d).top, U (T y) = ũ (T y) := fun y hy =>
      hU _ (hΩ y hy (mem_closedBall_self (by positivity)))
    have hv := hũ.comp_affine a hσ0
    have hfT : ENNReal.ofReal (1 / (2 * r)) *
        eLpNormWithoutMeasurability (fun x => σ ^ 2 * (1 / 2 * f (a + σ • x))) d
        (volume.restrict ((fun x => a + σ • x) ⁻¹' ball 0 1)) ≤ ENNReal.ofReal (ε₀ * (1 / 2)) := by
      rw [show (fun x => σ ^ 2 * (1 / 2 * f (a + σ • x))) =
          (σ ^ 2 * (1 / 2)) • fun x => f (a + σ • x)
          by funext x; simp [mul_assoc],
        eLpNormWithoutMeasurability_const_smul, eLpNorm_comp_affine hd a hσ0,
        eLpNormWithoutMeasurability_eq (hfc.aestronglyMeasurable measurableSet_ball), Real.enorm_of_nonneg (by positivity),
        ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      calc _ ≤ ENNReal.ofReal (1 / (2 * r) * (σ ^ 2 * (1 / 2)) * σ⁻¹) * ENNReal.ofReal ε₀ := by
            gcongr
        _ = ENNReal.ofReal (11 / 32 * ε₀) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [hr]; field_simp; norm_num
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    obtain ⟨hpte, htop⟩ := hpt (T ⁻¹' ball 0 1) (fun y => ũ (T y))
      (fun y => σ ^ 2 * (1 / 2 * f (T y))) (1 / 2) hv
      (continuousOn_const.mul (continuousOn_const.mul
        (hfc.comp (by fun_prop : Continuous T).continuousOn fun _ h => h)))
      (fun y hy => by have := hu0 _ hy; simp only [hũdef]; positivity) hΩ (by norm_num)
      (fun y hy => by
        have := hu0 _ (hΩ y hy (mem_closedBall_self (by positivity)))
        simp only [hũdef]; linarith)
      hfT (fun y => U (T y)) hTU
    -- `x` pulled back lies near the center of `Q₀`
    have hxy : T (σ⁻¹ • (x - a)) = x := by simp [hT, smul_smul, hσ0.ne']
    have hstart := htop ⟨σ⁻¹ • (x - a), by
      rw [mem_ball, dist_eq_norm]
      have hc := hTtop _ (dyadicCenter_mem 0 0)
      have h1 : σ * ‖σ⁻¹ • (x - a) - unitCenter d‖ < σ * (7 / 8 / (2 * r)) := by
        rw [← hTn, hxy, mul_div_assoc', mul_comm σ, mul_div_assoc, hσr]
        calc ‖x - T (unitCenter d)‖ ≤ ‖x‖ + ‖T (unitCenter d)‖ := norm_sub_le _ _
          _ < 1 / 4 + (1 / 4 + d * σ) := add_lt_add (mem_ball_zero_iff.1 hx) hc
          _ ≤ 7 / 8 * (11 / 16) := by linarith
      exact lt_of_mul_lt_mul_left h1 hσ0.le, by
        show ũ (T _) ≤ 1
        rw [hxy]; simp only [hũdef]; linarith⟩ (by norm_num)
    have hmeas := hLε (euclideanUnitCube d) (fun y => U (T y)) (hUm.comp (by fun_prop))
      hpte.toDyadicPointEstimate hstart t ht
    have hpre : {y | y ∈ (euclideanUnitCube d).top ∧ t < U (T y)} =
        T ⁻¹' {y | y ∈ dyadicCube N m ∧ t < U y} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_preimage, hTQ y]
      rfl
    rw [hpre, volume_preimage_affine a hσ0,
      show (euclideanUnitCube d).top = dyadicCube 0 0 from rfl, volume_dyadicCube] at hmeas
    simp only [pow_zero, inv_one, one_pow, ENNReal.ofReal_one, mul_one] at hmeas
    rw [volume_dyadicCube, ← hσ]
    calc volume {y | y ∈ dyadicCube N m ∧ t < U y}
        = ENNReal.ofReal (σ ^ d) * (ENNReal.ofReal (σ ^ (-(d : ℝ))) *
            volume {y | y ∈ dyadicCube N m ∧ t < U y}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hσ0.le,
            Real.rpow_natCast, mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (σ ^ d) * ENNReal.ofReal (C₁ * t ^ (-ε)) := by gcongr
      _ = _ := mul_comm _ _
  -- sum over the cubes
  have hdist : ∀ t : ℝ, 0 < t → volume {y | y ∈ ball (0 : E) (1 / 4) ∧ t < U y} ≤
      ENNReal.ofReal (C₁ * 4 ^ d * t ^ (-ε)) * volume (ball (0 : E) (1 / 4)) := by
    intro t ht
    have hcover : {y | y ∈ ball (0 : E) (1 / 4) ∧ t < U y} ⊆
        ⋃ m : S, {y | y ∈ dyadicCube N m.1 ∧ t < U y} := by
      rintro y ⟨hy, hyt⟩
      set m := (DyadicCube.cubeAt (-(N : ℤ)) y).m
      have hym : y ∈ dyadicCube N m := by
        rw [dyadicCube_eq_set]
        exact (show (⟨-(N : ℤ), m⟩ : DyadicCube d) = DyadicCube.cubeAt (-(N : ℤ)) y from
          DyadicCube.ext (by simp) rfl) ▸ DyadicCube.mem_cubeAt _ y
      exact Set.mem_iUnion.2 ⟨⟨m, y, hym, hy⟩, hym, hyt⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun m : S => dyadicCube N m.1) := by
      intro m m' hne
      refine Set.disjoint_left.2 fun y h1 h2 => hne (Subtype.ext ?_)
      dsimp only at h1 h2
      rw [dyadicCube_eq_set] at h1 h2
      exact congrArg DyadicCube.m (DyadicCube.eq_of_mem_of_mem (Q := ⟨-(N : ℤ), m.1⟩)
        (Q' := ⟨-(N : ℤ), m'.1⟩) rfl h1 h2)
    have hunion : (⋃ m : S, dyadicCube N m.1) ⊆ ball (0 : E) 1 := by
      refine Set.iUnion_subset fun m y hy => ?_
      rw [mem_ball_zero_iff]
      linarith [hnear m m.2 y hy]
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hball :
        volume (ball (0 : E) 1) = ENNReal.ofReal (4 ^ d) * volume (ball (0 : E) (1 / 4)) := by
      rw [Measure.addHaar_ball volume 0 (by norm_num : (0 : ℝ) ≤ 1 / 4), finrank_euclideanSpace_fin,
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      norm_num
    calc volume {y | y ∈ ball (0 : E) (1 / 4) ∧ t < U y}
        ≤ ∑' m : S, volume {y | y ∈ dyadicCube N m.1 ∧ t < U y} :=
          (measure_mono hcover).trans (measure_iUnion_le _)
      _ ≤ ∑' m : S, ENNReal.ofReal (C₁ * t ^ (-ε)) * volume (dyadicCube N m.1) :=
          ENNReal.tsum_le_tsum fun m => hcube m m.2 t ht
      _ = ENNReal.ofReal (C₁ * t ^ (-ε)) * volume (⋃ m : S, dyadicCube N m.1) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion hdisj fun m => by
            rw [dyadicCube_eq_set]; exact DyadicCube.measurableSet_set _]
      _ ≤ ENNReal.ofReal (C₁ * t ^ (-ε)) * volume (ball (0 : E) 1) := by gcongr
      _ = _ := by
          rw [hball, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  have hlay := hlayer (ball 0 (1 / 4)) U measurableSet_ball hUm
    (fun y hy => by
      have hy1 : y ∈ ball (0 : E) 1 := ball_subset_ball (by norm_num) hy
      rw [hU y hy1]; have := hu0 y hy1; simp only [hũdef]; positivity) hdist
  -- compare `u ≤ 2U`
  calc ∫⁻ y in ball (0 : E) (1 / 4), ENNReal.ofReal (u y ^ (ε / 2))
      ≤ ∫⁻ y in ball (0 : E) (1 / 4),
          ENNReal.ofReal (2 ^ (ε / 2)) * ENNReal.ofReal (U y ^ (ε / 2)) := by
        refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
        have hy1 : y ∈ ball (0 : E) 1 := ball_subset_ball (by norm_num) hy
        have h0 := hu0 y hy1
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num)
          (by rw [hU y hy1]; simp only [hũdef]; positivity)]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow h0 ?_ (by positivity))
        rw [hU y hy1]; simp only [hũdef]; linarith
    _ = ENNReal.ofReal (2 ^ (ε / 2)) *
          ∫⁻ y in ball (0 : E) (1 / 4), ENNReal.ofReal (U y ^ (ε / 2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 ^ (ε / 2)) * (ENNReal.ofReal C' * volume (ball (0 : E) (1 / 4))) := by
        gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end EllipticRegularity
