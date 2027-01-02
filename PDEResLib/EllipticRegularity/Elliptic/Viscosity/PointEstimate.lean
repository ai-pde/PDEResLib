import PDEResLib.EllipticRegularity.Elliptic.Viscosity.MeasureEstimate
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Harnack
import PDEResLib.EllipticRegularity.Foundations.Covering.Euclidean

/-!
# The dyadic point estimate and the `L^ε` lemma for supersolutions

* `dyadicPointEstimate_of_isPucciSuper` — the basic measure estimate
  (`measure_estimate_isPucciSuper`), applied on each dyadic cube `Q` of `[0, 1)ᵈ` at the scale of
  `Q`, gives the **dyadic point estimate** (`DyadicPointEstimatePointwise`) for a nonnegative
  supersolution `v` that is bounded below on the cube and whose right-hand side is small compared
  with that bound; and, if `v ≤ 1` somewhere near the cube, `|{v ≤ M} ∩ [0, 1)ᵈ| ≥ μ₀` (the starting
  point of the measure decay);
* `lintegral_rpow_le_of_isPucciSuper` — the **`L^ε` estimate** at unit scale: for `u ∈ S̄(λ, Λ, f)`
  in `B_1`, `u ≥ 0`, `u ≤ 1` somewhere in `B_{1/4}` and `‖f‖_{L^d(B_1)} ≤ ε₁`,
  `∫_{B_{1/4}} u^ε ≤ C |B_{1/4}|` (Caffarelli–Cabré, Lemma 4.6). The ball `B_{1/4}` is covered by
  the dyadic cubes of side `2^{−(d+4)}` that meet it; on each, the rescaled function satisfies the
  dyadic point estimate, so `measure_gt_le_rpow` (`Foundations/Mechanisms/Harnack.lean`) gives the
  decay of `|{u > t} ∩ Q|`; summing over the cubes and the layer-cake formula give the bound.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 4.
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The dyadic point estimate -/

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
      ENNReal.ofReal (1 / (2 * r)) * eLpNorm f d (volume.restrict Ω) ≤ ENNReal.ofReal (ε₀ * a) →
      ∀ v' : E → ℝ, (∀ y ∈ (euclideanUnitCube d).top, v' y = v y) →
      DyadicPointEstimatePointwise (euclideanUnitCube d) v' M μ₀ ∧
      ((∃ y ∈ ball (unitCenter d) (θ / (2 * r)), v y ≤ 1) → a ≤ 1 →
        ENNReal.ofReal μ₀ * volume (euclideanUnitCube d).top ≤
          volume {y | y ∈ (euclideanUnitCube d).top ∧ v' y ≤ M}) := by
  obtain ⟨M, ε₀, c, hM, hε₀, hc, hest⟩ := measure_estimate_isPucciSuper hd hl hlL hθ0 hθ hr
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set μ₀ := min (c / (2 * r) ^ d) (1 / 2)
  have hμ₀0 : 0 < μ₀ := by positivity
  refine ⟨M, μ₀, ε₀, hM, hμ₀0, (min_le_right _ _).trans_lt (by norm_num), hε₀,
    fun Ω v f a hv hfc hv0 hΩ ha hva hf v' hv' ↦ ?_⟩
  -- the estimate on a cube `Q` of side `s`, applied at the scale `ρ = s / (2r)`
  have key : ∀ (k : ℕ) (m : Fin d → ℤ) (t : ℝ), dyadicCube k m ⊆ (euclideanUnitCube d).top →
      0 < t → a ≤ t → (∃ x ∈ ball (dyadicCenter k m) (θ * (((2 : ℝ) ^ k)⁻¹ / (2 * r))), v x ≤ t) →
      ENNReal.ofReal μ₀ * volume (dyadicCube k m) ≤
        volume {y | y ∈ dyadicCube k m ∧ v' y ≤ M * t} := by
    intro k m t hQ ht hat hx
    set s : ℝ := ((2 : ℝ) ^ k)⁻¹ with hs
    have hs0 : 0 < s := by positivity
    have hsr : s / (2 * r) ≤ 1 / (2 * r) := by
      gcongr
      exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have h1 := hest Ω v f (dyadicCenter k m) (s / (2 * r)) t (by positivity) ht hv hfc hv0
      ((closedBall_subset_closedBall hsr).trans (hΩ _ (hQ (dyadicCenter_mem _ _)))) hx
      (le_trans (by gcongr) (hf.trans (by gcongr)))
    rw [volume_dyadicCube, ← ENNReal.ofReal_mul hμ₀0.le]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h1.trans (measure_mono fun y ⟨hy, hyv⟩ ↦ ?_))
    · calc μ₀ * s ^ d ≤ c / (2 * r) ^ d * s ^ d := by gcongr; exact min_le_left _ _
        _ = _ := by rw [div_pow]; ring
    · have hyQ := ball_dyadicCenter_subset k m
        (by rwa [show r * (s / (2 * r)) = s / 2 by field_simp] at hy)
      exact ⟨hyQ, (hv' y (hQ hyQ)).trans_le hyv⟩
  refine ⟨?_, fun hy ha1 ↦ ?_⟩
  · rintro k Q hQ t ht ⟨x, hxP, hxt⟩
    have hxtop := (euclideanUnitCube d).subset_top ((euclideanUnitCube d).parent_mem k Q hQ) hxP
    have hvx : v x ≤ t := (hv' x hxtop).symm.trans_le hxt
    obtain ⟨m, rfl, hm⟩ := exists_eq_dyadicCube_of_mem_parent hQ hxP
    refine key (k + 1) m t ((euclideanUnitCube d).subset_top hQ) ht ((hva x hxtop).trans hvx)
      ⟨x, ?_, hvx⟩
    have hs : 0 < ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
    rw [mem_ball_iff_norm, mul_div_assoc', lt_div_iff₀ (by positivity)]
    nlinarith
  · have h := key 0 0 1 subset_rfl one_pos ha1 (by simpa [div_eq_mul_inv] using hy)
    rw [mul_one] at h
    exact h

/-! ### The `L^ε` estimate -/

/-- The affine map `y ↦ a + 2^{−N} y` with `a = 2^{−N} m` sends `[0, 1)ᵈ` onto `dyadicCube N m`. -/
theorem mem_top_iff_affine_mem_dyadicCube (N : ℕ) (m : Fin d → ℤ) (y : E) :
    y ∈ (euclideanUnitCube d).top ↔
      (WithLp.toLp 2 (fun i ↦ (m i : ℝ) / 2 ^ N) : E) + ((2 : ℝ) ^ N)⁻¹ • y ∈ dyadicCube N m := by
  rw [mem_euclideanUnitCube_top_iff, mem_dyadicCube_iff]
  refine forall_congr' fun i ↦ ?_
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

/-- **The distribution function on small cubes.** Let `u ∈ S̄(λ, Λ, f)` in `B_1` with `u ≥ 1/2`,
`u ≤ 1` somewhere in `B_{1/4}` and `‖f‖_{L^d(B_1)} ≤ ε₁`. Then `|{u > t} ∩ Q| ≤ C t^{−ε} |Q|` for
every dyadic cube `Q` of side `2^{−(d+4)}` which meets `B_{1/4}`. -/
private theorem volume_gt_dyadicCube_le (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ ε C ε₁ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < ε₁ ∧ ∀ u f U : E → ℝ,
      IsPucciSuper lam Lam f (ball 0 1) u → ContinuousOn f (ball 0 1) →
      (∀ x ∈ ball (0 : E) 1, 1 / 2 ≤ u x) → (∃ x ∈ ball (0 : E) (1 / 4), u x ≤ 1) →
      eLpNorm f d (volume.restrict (ball (0 : E) 1)) ≤ ENNReal.ofReal ε₁ →
      Measurable U → (∀ y ∈ ball (0 : E) 1, U y = u y) → ∀ m : Fin d → ℤ,
      (dyadicCube (d + 4) m ∩ ball (0 : E) (1 / 4)).Nonempty → ∀ t : ℝ, 0 < t →
      volume {y | y ∈ dyadicCube (d + 4) m ∧ t < U y} ≤
        ENNReal.ofReal (C * t ^ (-ε)) * volume (dyadicCube (d + 4) m) := by
  -- cubes of side `σ = 2^{−N}`, `N = d + 4`; the estimate on `Q₀` at the ratio `r = 8σ/11`
  have hdσ := natCast_mul_inv_two_pow_le d
  set σ : ℝ := ((2 : ℝ) ^ (d + 4))⁻¹ with hσ
  have hσ0 : 0 < σ := by positivity
  obtain ⟨r, hr0, hσr⟩ : ∃ r : ℝ, 0 < r ∧ σ / (2 * r) = 11 / 16 :=
    ⟨8 * σ / 11, by positivity, by field_simp; norm_num⟩
  have hrσ : r = 8 * σ / 11 := by field_simp at hσr; linarith
  obtain ⟨M, μ₀, ε₀, hM, hμ₀, hμ₀1, hε₀, hpt⟩ := dyadicPointEstimate_of_isPucciSuper hd hl hlL
    (θ := 7 / 8) (by norm_num) (by norm_num) hr0 (by rw [hrσ]; nlinarith)
  obtain ⟨ε, C, hε, hC, hLε⟩ := measure_gt_le_rpow (X := E) (μ := volume) hM hμ₀ hμ₀1
  refine ⟨ε, C, ε₀ / 2, hε, hC, by positivity,
    fun u f U hu hfc hu0 ⟨x, hx, hux⟩ hf hUm hU m ⟨p, hpQ, hp⟩ t ht ↦ ?_⟩
  set a : E := WithLp.toLp 2 fun i ↦ (m i : ℝ) / 2 ^ (d + 4)
  set T : E → E := fun y ↦ a + σ • y with hT
  have hTc : Continuous T := by fun_prop
  have hTQ := mem_top_iff_affine_mem_dyadicCube (d := d) (d + 4) m
  have hTn (y y' : E) : ‖T y' - T y‖ = σ * ‖y' - y‖ := norm_add_smul_sub_add_smul a hσ0.le y' y
  have hTtop : ∀ y ∈ (euclideanUnitCube d).top, ‖T y‖ < 5 / 16 := fun y hy ↦ by
    linarith [norm_le_norm_sub_add (T y) p, mem_ball_zero_iff.1 hp,
      norm_sub_le_of_mem_dyadicCube ((hTQ y).1 hy) hpQ]
  have hΩ : ∀ y ∈ (euclideanUnitCube d).top, closedBall y (1 / (2 * r)) ⊆ T ⁻¹' ball 0 1 := by
    intro y hy y' hy'
    have h1 : σ * ‖y' - y‖ ≤ σ * (1 / (2 * r)) := by gcongr; exact mem_closedBall_iff_norm.1 hy'
    rw [mul_one_div, hσr, ← hTn] at h1
    rw [Set.mem_preimage, mem_ball_zero_iff]
    linarith [norm_le_norm_sub_add (T y') (T y), hTtop y hy]
  have hTB : ∀ y ∈ (euclideanUnitCube d).top, T y ∈ ball (0 : E) 1 := fun y hy ↦
    hΩ y hy (mem_closedBall_self (by positivity))
  obtain ⟨hpte, htop⟩ := hpt _ _ _ (1 / 2) (hu.comp_affine a hσ0)
    (continuousOn_const.mul (hfc.comp hTc.continuousOn fun _ h ↦ h))
    (fun y hy ↦ le_trans (by norm_num) (hu0 _ hy)) hΩ (by norm_num) (fun y hy ↦ hu0 _ (hTB y hy))
    (by
      rw [eLpNorm_sq_mul_comp_affine hd a hσ0 (hfc.aestronglyMeasurable measurableSet_ball),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div, hσr]
      refine (mul_le_mul_right hf _).trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)) (fun y ↦ U (T y)) fun y hy ↦ hU _ (hTB y hy)
  -- `x` pulled back lies near the center of `Q₀`
  have hxy : T (σ⁻¹ • (x - a)) = x := by simp [hT, smul_smul, hσ0.ne']
  have hmeas := hLε (euclideanUnitCube d) (fun y ↦ U (T y)) (hUm.comp hTc.measurable)
    hpte.toDyadicPointEstimate (htop ⟨σ⁻¹ • (x - a), by
      rw [mem_ball_iff_norm, ← mul_lt_mul_iff_right₀ hσ0, ← hTn, hxy, mul_div_assoc', mul_comm σ,
        mul_div_assoc, hσr]
      linarith [norm_sub_le x (T (unitCenter d)), hTtop _ (dyadicCenter_mem 0 0),
        mem_ball_zero_iff.1 hx], hux.trans_eq' (congrArg u hxy.symm)⟩ (by norm_num)) t ht
  have hpre : T ⁻¹' dyadicCube (d + 4) m = (euclideanUnitCube d).top :=
    Set.ext fun y ↦ (hTQ y).symm
  rw [volume_eq_preimage_affine a hσ0, volume_eq_preimage_affine a hσ0 (dyadicCube _ m), hpre,
    mul_left_comm]
  refine mul_le_mul_right ?_ _
  refine (measure_mono ?_).trans hmeas
  exact fun y hy ↦ ⟨hpre.le hy.1, hy.2⟩

/-- **Summation over cubes.** A bound `|{u > t} ∩ Q| ≤ A |Q|` for all dyadic cubes `Q` of side
`2^{−(d+4)}` which meet `B_{1/4}` gives `|{u > t} ∩ B_{1/4}| ≤ 4ᵈ A |B_{1/4}|`. -/
private theorem volume_gt_ball_le {U : E → ℝ} {t : ℝ} {A : ENNReal}
    (h : ∀ m : Fin d → ℤ, (dyadicCube (d + 4) m ∩ ball (0 : E) (1 / 4)).Nonempty →
      volume {y | y ∈ dyadicCube (d + 4) m ∧ t < U y} ≤ A * volume (dyadicCube (d + 4) m)) :
    volume {y | y ∈ ball (0 : E) (1 / 4) ∧ t < U y} ≤
      A * (ENNReal.ofReal (4 ^ d) * volume (ball (0 : E) (1 / 4))) := by
  set S := {m : Fin d → ℤ | (dyadicCube (d + 4) m ∩ ball (0 : E) (1 / 4)).Nonempty}
  have hcube : ∀ m : Fin d → ℤ, dyadicCube (d + 4) m = (⟨-(d + 4 : ℕ), m⟩ : DyadicCube d).set :=
    fun m ↦ dyadicCube_eq_set _ _
  have hcover : {y | y ∈ ball (0 : E) (1 / 4) ∧ t < U y} ⊆
      ⋃ m : S, {y | y ∈ dyadicCube (d + 4) m.val ∧ t < U y} := by
    rintro y ⟨hy, hyt⟩
    have hym : y ∈ dyadicCube (d + 4) (DyadicCube.cubeAt (-(d + 4 : ℕ)) y).m :=
      (hcube _).ge (DyadicCube.mem_cubeAt _ y)
    exact Set.mem_iUnion.2 ⟨⟨_, y, hym, hy⟩, hym, hyt⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun m : S ↦ dyadicCube (d + 4) m.val) :=
    fun m m' hne ↦ Set.disjoint_left.2 fun y h1 h2 ↦ hne (Subtype.ext
      (congrArg DyadicCube.m (DyadicCube.eq_of_mem_of_mem (Q := ⟨-(d + 4 : ℕ), m.val⟩)
        (Q' := ⟨-(d + 4 : ℕ), m'.val⟩) rfl ((hcube m.val).le h1) ((hcube m'.val).le h2))))
  have hunion : (⋃ m : S, dyadicCube (d + 4) m.val) ⊆ ball (0 : E) 1 := by
    refine Set.iUnion_subset fun ⟨m, p, hpQ, hp⟩ y hy ↦ mem_ball_zero_iff.2 ?_
    linarith [norm_le_norm_sub_add y p, mem_ball_zero_iff.1 hp, natCast_mul_inv_two_pow_le d,
      norm_sub_le_of_mem_dyadicCube hy hpQ]
  calc _ ≤ ∑' m : S, A * volume (dyadicCube (d + 4) m.val) :=
        (measure_mono hcover).trans ((measure_iUnion_le _).trans
          (tsum_le_tsum fun m ↦ h m m.property))
    _ = A * volume (⋃ m : S, dyadicCube (d + 4) m.val) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdisj fun m ↦ measurableSet_dyadicCube _ _]
    _ ≤ A * volume (ball (0 : E) 1) := by gcongr
    _ = _ := by
        have h4 := preimage_affine_ball_zero (0 : E) (by norm_num : (0 : ℝ) < 4) (1 / 4)
        rw [mul_one_div_cancel (by norm_num)] at h4
        rw [volume_eq_preimage_affine 0 (by norm_num : (0 : ℝ) < 4) (ball 0 1), h4]

/-- **The `L^ε` estimate** for supersolutions at unit scale (Caffarelli–Cabré, Lemma 4.6). -/
theorem lintegral_rpow_le_of_isPucciSuper (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ ε C ε₁ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < ε₁ ∧ ∀ u f : E → ℝ,
      IsPucciSuper lam Lam f (ball 0 1) u → ContinuousOn f (ball 0 1) →
      (∀ x ∈ ball (0 : E) 1, 0 ≤ u x) → ∀ x ∈ ball (0 : E) (1 / 4), u x ≤ 1 →
      eLpNorm f d (volume.restrict (ball (0 : E) 1)) ≤ ENNReal.ofReal ε₁ →
      ∫⁻ y in ball (0 : E) (1 / 4), ENNReal.ofReal (u y ^ ε) ≤
        ENNReal.ofReal C * volume (ball (0 : E) (1 / 4)) := by
  obtain ⟨ε, C, ε₁, hε, hC, hε₁, hcube⟩ := volume_gt_dyadicCube_le hd hl hlL
  obtain ⟨C', hC', hlayer⟩ :=
    setLIntegral_rpow_le_of_measure_gt_le (X := E) (μ := volume) hε (C := C * 4 ^ d)
      (by positivity)
  refine ⟨ε / 2, 2 ^ (ε / 2) * C', ε₁, by positivity, by positivity, hε₁,
    fun u f hu hfc hu0 x hx hux hf ↦ ?_⟩
  have hB : ball (0 : E) (1 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  -- `v = (u + 1)/2 ≥ 1/2`, extended by `0` outside `B_1` to a measurable `U`
  have hv := hu.affine hl hlL (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / 2)
  classical
  set U : E → ℝ := (ball (0 : E) 1).piecewise (fun y ↦ 1 / 2 * u y + 1 / 2) 0
  have hUm : Measurable U := hv.1.measurable_piecewise continuousOn_const measurableSet_ball
  have hU : ∀ y ∈ ball (0 : E) 1, U y = 1 / 2 * u y + 1 / 2 := fun y hy ↦
    Set.piecewise_eq_of_mem _ _ _ hy
  have hf' : eLpNorm (fun y ↦ 1 / 2 * f y) d (volume.restrict (ball (0 : E) 1)) ≤
      ENNReal.ofReal ε₁ := by
    change eLpNorm ((1 / 2 : ℝ) • f) _ _ ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by norm_num)]
    exact (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (by norm_num))).trans hf
  have hlay := hlayer (ball 0 (1 / 4)) U measurableSet_ball hUm
    (fun y hy ↦ by rw [hU y (hB hy)]; linarith [hu0 y (hB hy)]) fun t ht ↦ by
      refine (volume_gt_ball_le fun m hm ↦ hcube _ _ U hv (continuousOn_const.mul hfc)
        (fun y hy ↦ by linarith [hu0 y hy]) ⟨x, hx, by linarith⟩ hf' hUm hU m hm t ht).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_right_comm]
  -- compare `u ≤ 2U`
  calc ∫⁻ y in ball (0 : E) (1 / 4), ENNReal.ofReal (u y ^ (ε / 2))
      ≤ ∫⁻ y in ball (0 : E) (1 / 4),
          ENNReal.ofReal (2 ^ (ε / 2)) * ENNReal.ofReal (U y ^ (ε / 2)) := by
        refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
        have h0 := hu0 y (hB hy)
        rw [hU y (hB hy), ← ENNReal.ofReal_mul (by positivity),
          ← Real.mul_rpow two_pos.le (by positivity)]
        gcongr
        linarith
    _ ≤ ENNReal.ofReal (2 ^ (ε / 2)) * (ENNReal.ofReal C' * volume (ball (0 : E) (1 / 4))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end EllipticRegularity
