import PDEResLib.EllipticRegularity.Nonlocal.Energy.Harnack
import PDEResLib.EllipticRegularity.Nonlocal.Energy.Holder

/-!
# Decay of the oscillation for perturbations of fractional De Giorgi classes

A function which is close, on every small ball, to a function of the fractional De Giorgi class has
oscillation decaying like a power of the radius. The oscillation is measured together with the tail.

## Main definitions

* `TailOscLe s u z r M`: `u` is within `M` of a constant `c` on `B_r(z)`, and `Tail(u − c; z, r)` is
  at most `M`.

## Main results

* `exists_tailOscLe_decay`: decay of the oscillation with tail for the De Giorgi class.
* `exists_osc_decay_of_forall_exists_mem_fdgClass`: **decay for perturbations**: if on every ball
  `B_r(z)` the function is within `G (r/R)^γ` of the class, its oscillation decays like a power
  of `r`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s H : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The oscillation with tail** of `u` on `B_r(z)` is at most `M`: for a constant `c`,
`|u − c| ≤ M` a.e. on `B_r(z)` and `Tail(u − c; z, r) ≤ M`. -/
def TailOscLe (s : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (r M : ℝ) : Prop :=
  ∃ c : ℝ, (∀ᵐ y ∂volume.restrict (ball z r), |u y - c| ≤ M) ∧
    fractionalTail d s (fun y ↦ u y - c) z r ≤ ENNReal.ofReal M

variable {u v : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin d)} {r M : ℝ}

/-- The bound may be increased. -/
theorem TailOscLe.mono {M' : ℝ} (h : TailOscLe s u z r M) (hM : M ≤ M') : TailOscLe s u z r M' := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, h1.mono fun y hy ↦ hy.trans hM, h2.trans (ENNReal.ofReal_le_ofReal hM)⟩

/-- **Perturbations**: changing `u` by at most `m` changes the bound by a multiple of `m`. -/
theorem exists_tailOscLe_of_ae_abs_sub_le (d : ℕ) (hs : 0 < s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u v : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d))
      (r M m : ℝ), 0 < r → 0 ≤ M → 0 ≤ m → TailOscLe s v z r M → (∀ᵐ y, |u y - v y| ≤ m) →
      TailOscLe s u z r (M + C * m) := by
  obtain ⟨T, -, hT⟩ := exists_fractionalTail d hs
  have hTC := T.C_pos
  refine ⟨1 + T.C, by linarith, fun u v z r M m hr hM hm ⟨c, h1, h2⟩ huv ↦ ⟨c, ?_, ?_⟩⟩
  · filter_upwards [h1, ae_restrict_of_ae huv] with y hy hy'
    have h3 : |u y - c| ≤ |u y - v y| + |v y - c| := abs_sub_le _ _ _
    have h4 : 0 ≤ T.C * m := by positivity
    linarith
  · refine (fractionalTail_mono_ae (v := fun y ↦ |v y - c| + m) (huv.mono fun y hy ↦ ?_)
      z r).trans ?_
    · rw [abs_of_nonneg (by positivity : 0 ≤ |v y - c| + m)]
      linarith [abs_sub_le (u y) (v y) c]
    · rw [← hT] at h2 ⊢
      refine (T.tail_le_of_abs_le zero_le_one hm (u := fun y ↦ v y - c) (fun y ↦ ?_) z hr).trans ?_
      · rw [abs_of_nonneg (by positivity : 0 ≤ |v y - c| + m), one_mul]
      · rw [ENNReal.ofReal_one, one_mul]
        refine (add_le_add h2 le_rfl).trans ?_
        rw [← ENNReal.ofReal_add hM (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Decay of the oscillation with tail** for the fractional De Giorgi class. -/
theorem exists_tailOscLe_decay (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hH : 0 ≤ H) :
    ∃ α C : ℝ, 0 < α ∧ 1 ≤ C ∧ ∀ (z : E) (r M : ℝ), 0 < r → ∀ v ∈ fdgClass (d := d) s H z r,
      TailOscLe s v z r M → ∀ k : ℕ,
        TailOscLe s v z ((1 / 2) ^ k * r) (C * ((1 / 2) ^ k) ^ α * M) := by
  obtain ⟨T, hTσ, hT⟩ := exists_fractionalTail d hs
  have hTC := T.C_pos
  obtain ⟨α₀, C₀, hα₀, hC₀, H₀⟩ := exists_holder_representative_of_abs_le (d := d) hd hs hs1 hH
  set α := min α₀ s
  have hα : 0 < α := lt_min hα₀ hs
  have hαs : α ≤ s := min_le_right _ _
  set D := 2 + C₀ with hD
  -- the geometric sum
  set q : ℝ := 2 ^ (-s) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq2 : 0 < 1 - q := by linarith
  set C₁ := T.C * (D * 4 ^ α * (1 - q)⁻¹) + T.C * (1 + T.C * (1 + C₀))
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨α, D * 2 ^ α + C₁, hα, ?_, fun z r M hr v hv ⟨c, hc1, hc2⟩ k ↦ ?_⟩
  · have : 1 ≤ (2 : ℝ) ^ α := Real.one_le_rpow one_le_two hα.le
    nlinarith
  have hM : 0 ≤ M := nonneg_of_ae_abs_le_euclideanBall hr hc1
  set w : E → ℝ := fun y ↦ 1 * v y + -c
  have hw : w ∈ fdgClass (d := d) s H z r :=
    (isScaleInvariantClass_fdgClass d).affine z r v hv 1 _ zero_le_one
  have hwe : ∀ y, w y = v y - c := fun y ↦ by simp only [w]; ring
  obtain ⟨g, hwg, hg⟩ := H₀ z r hr w hw M (hc1.mono fun y hy ↦ by rwa [hwe])
    (by rwa [show w = fun y ↦ v y - c from funext hwe])
  have hzr : z ∈ ball z (r / 2) := mem_ball_self (by positivity)
  -- closeness to `g z` on all concentric balls
  have hsmall : ∀ ρ, 0 < ρ → ρ ≤ r / 2 → ∀ᵐ y ∂volume.restrict (ball z ρ),
      |w y - g z| ≤ C₀ * (ρ / r) ^ α * M := fun ρ hρ hρr ↦ by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρr) hwg,
      ae_restrict_mem measurableSet_ball] with y hy hyb
    rw [hy]
    refine (hg y (ball_subset_ball hρr hyb) z hzr).trans ?_
    have h1 : (dist y z / r) ^ α₀ ≤ (ρ / r) ^ α := by
      calc (dist y z / r) ^ α₀ ≤ (ρ / r) ^ α₀ := by
            gcongr
            exact (mem_ball.1 hyb).le
        _ ≤ (ρ / r) ^ α := Real.rpow_le_rpow_of_exponent_ge (by positivity)
            ((div_le_one hr).2 (by linarith)) (min_le_left _ _)
    gcongr
  have hgz : |g z| ≤ (1 + C₀) * M := by
    have : (ae (volume.restrict (ball z (r / 2)))).NeBot :=
      ae_neBot.2 (by simpa [Measure.restrict_eq_zero] using
        (measure_ball_pos volume z (by positivity : 0 < r / 2)).ne')
    obtain ⟨y, hy1, hy2⟩ := ((hsmall (r / 2) (by positivity) le_rfl).and
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hc1)).exists
    have h1 : (r / 2 / r) ^ α ≤ 1 := Real.rpow_le_one (by positivity)
      ((div_le_one hr).2 (by linarith)) hα.le
    have h2 : C₀ * (r / 2 / r) ^ α * M ≤ C₀ * M := by
      refine mul_le_mul_of_nonneg_right ?_ hM
      exact mul_le_of_le_one_right hC₀.le h1
    rw [← hwe] at hy2
    have h3 : |g z| ≤ |w y| + |w y - g z| := by
      have := abs_sub (w y) (w y - g z)
      rwa [sub_sub_cancel] at this
    linarith
  have hall : ∀ ρ, 0 < ρ → ρ ≤ r → ∀ᵐ y ∂volume.restrict (ball z ρ),
      |w y - g z| ≤ D * (2 * (ρ / r)) ^ α * M := fun ρ hρ hρr ↦ by
    rcases le_total ρ (r / 2) with h | h
    · refine (hsmall ρ hρ h).mono fun y hy ↦ hy.trans ?_
      gcongr
      · rw [hD]
        linarith
      · have : 0 < ρ / r := by positivity
        linarith
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρr) hc1] with y hy
      rw [← hwe] at hy
      have h1 : 1 ≤ (2 * (ρ / r)) ^ α := by
        refine Real.one_le_rpow ?_ hα.le
        rw [← mul_div_assoc, one_le_div hr]
        linarith
      have h2 : D * 1 * M ≤ D * (2 * (ρ / r)) ^ α * M := by gcongr
      have h3 := abs_sub (w y) (g z)
      rw [hD] at h2 ⊢
      linarith
  set p : ℝ := (1 / 2) ^ k with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2p : 2 ^ k * p = 1 := by rw [hp, ← mul_pow]; norm_num
  have hpα : 0 < p ^ α := by positivity
  have e : ∀ y, v y - (c + g z) = w y - g z := fun y ↦ by rw [hwe]; ring
  refine ⟨c + g z, ?_, ?_⟩
  · refine (hall (p * r) (by positivity) (mul_le_of_le_one_left hr.le hp1)).mono fun y hy ↦ ?_
    rw [e]
    refine hy.trans ?_
    rw [mul_div_cancel_right₀ _ hr.ne', Real.mul_rpow two_pos.le hp0.le]
    have : 0 ≤ C₁ * p ^ α * M := by positivity
    linarith
  · simp only [e]
    have hdec := T.decomp (fun y ↦ w y - g z) z (p * r) k
      (fun j ↦ D * (2 * (2 ^ (j + 1) * p)) ^ α * M) (by positivity) fun j hj ↦ by
        have h1 : (2 : ℝ) ^ (j + 1) * p ≤ 1 := by
          rw [← h2p]
          gcongr
          · exact one_le_two
          · exact hj
        have h2 := hall (2 ^ (j + 1) * (p * r)) (by positivity) (by
          rw [← mul_assoc]
          exact mul_le_of_le_one_left hr.le h1)
        have h3 : 2 ^ (j + 1) * (p * r) / r = 2 ^ (j + 1) * p := by field_simp
        rwa [h3] at h2
    rw [← mul_assoc, h2p, one_mul, hTσ, hT] at hdec
    refine hdec.trans ?_
    have hrem : fractionalTail d s (fun y ↦ w y - g z) z r ≤
        ENNReal.ofReal ((1 + T.C * (1 + C₀)) * M) := by
      rw [← hT] at hc2 ⊢
      refine (T.tail_le_of_abs_le (c₁ := 1) (c₂ := (1 + C₀) * M) zero_le_one (by positivity)
        (u := fun y ↦ v y - c) (fun y ↦ ?_) z hr).trans ?_
      · rw [one_mul, ← hwe]
        exact (abs_sub _ _).trans (by linarith)
      · rw [ENNReal.ofReal_one, one_mul]
        refine (add_le_add hc2 le_rfl).trans ?_
        rw [← ENNReal.ofReal_add hM (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hsum : ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(2 * s * j)) *
        (D * (2 * (2 ^ (j + 1) * p)) ^ α * M) ≤ D * 4 ^ α * (1 - q)⁻¹ * p ^ α * M := by
      have h1 : ∀ j ∈ Finset.range k, (2 : ℝ) ^ (-(2 * s * j)) *
          (D * (2 * (2 ^ (j + 1) * p)) ^ α * M) ≤ D * 4 ^ α * p ^ α * M * q ^ j := fun j _ ↦ by
        have h2 : (2 * (2 ^ (j + 1) * p)) ^ α = 4 ^ α * p ^ α * 2 ^ (α * j) := by
          rw [show 2 * (2 ^ (j + 1) * p) = 4 * p * 2 ^ j by ring,
            Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hp0.le,
            ← Real.rpow_natCast_mul two_pos.le, mul_comm (j : ℝ)]
        have h3 : (2 : ℝ) ^ (-(2 * s * j)) * 2 ^ (α * j) ≤ q ^ j := by
          rw [← Real.rpow_add two_pos, hq, ← Real.rpow_mul_natCast two_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have := mul_le_mul_of_nonneg_right hαs (Nat.cast_nonneg (α := ℝ) j)
          linarith
        calc _ = D * 4 ^ α * p ^ α * M * (2 ^ (-(2 * s * j)) * 2 ^ (α * j)) := by rw [h2]; ring
          _ ≤ _ := by gcongr
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      have h2 : ∑ j ∈ Finset.range k, q ^ j ≤ (1 - q)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hq0.le hq1]
        exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ fun j _ ↦ by positivity
      calc _ ≤ D * 4 ^ α * p ^ α * M * (1 - q)⁻¹ := by gcongr
        _ = _ := by ring
    have hpow : (2 : ℝ) ^ (-(2 * s * k)) ≤ p ^ α := by
      rw [hp, one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast_mul two_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have := mul_le_mul_of_nonneg_right (by linarith : α ≤ 2 * s) (Nat.cast_nonneg (α := ℝ) k)
      linarith
    refine (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum hTC.le))
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hTC.le))
        hrem)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : 0 ≤ D * 2 ^ α * p ^ α * M := by positivity
    simp only [C₁]
    linarith

/-- **Decay of the oscillation for perturbations** of the fractional De Giorgi class: if for every
`r ≤ R` there is a function of the class on `B_r(z)` within `G (r/R)^γ` of `u`, then `u` is within
`C (ρ/R)^β (M + G)` of a constant on `B_ρ(z)`, where `M` bounds the oscillation with tail on
`B_R(z)`. -/
theorem exists_osc_decay_of_forall_exists_mem_fdgClass (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hH : 0 ≤ H) {γ : ℝ} (hγ : 0 < γ) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ (u : E → ℝ) (z : E) (R M G : ℝ), 0 < R → 0 ≤ M → 0 ≤ G →
      TailOscLe s u z R M →
      (∀ r, 0 < r → r ≤ R → ∃ v ∈ fdgClass (d := d) s H z r,
        ∀ᵐ y, |u y - v y| ≤ G * (r / R) ^ γ) →
      ∀ ρ, 0 < ρ → ρ ≤ R → ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (ball z ρ),
        |u y - c| ≤ C * (ρ / R) ^ β * (M + G) := by
  obtain ⟨α, C₀, hα, hC₀, hdec⟩ := exists_tailOscLe_decay (d := d) hd hs hs1 hH
  obtain ⟨C₁, hC₁, hpert⟩ := exists_tailOscLe_of_ae_abs_sub_le d hs
  set β := min (α / 2) γ
  have hβ : 0 < β := lt_min (by positivity) hγ
  -- the ratio `q = 2^{−k}` with `C₀ q^α ≤ q^β / 2`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, C₀ * ((1 / 2 : ℝ) ^ (α / 2)) ^ k ≤ 1 / 2 := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (α / 2))
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))).const_mul C₀
    rw [mul_zero] at h1
    exact (h1.eventually (ge_mem_nhds one_half_pos)).exists
  have hk0 : k ≠ 0 := fun h ↦ by
    rw [h, pow_zero, mul_one] at hk
    linarith
  set q : ℝ := (1 / 2) ^ k
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk0
  have hqβ : C₀ * q ^ α ≤ 1 / 2 * q ^ β := by
    have h1 : q ^ α = ((1 / 2 : ℝ) ^ (α / 2)) ^ k * q ^ (α / 2) := by
      have h2 : ((1 / 2 : ℝ) ^ (α / 2)) ^ k = q ^ (α / 2) := by
        rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num)]
      rw [h2, ← Real.rpow_add hq0, add_halves]
    have h3 : q ^ (α / 2) ≤ q ^ β :=
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (min_le_left _ _)
    calc C₀ * q ^ α = C₀ * ((1 / 2 : ℝ) ^ (α / 2)) ^ k * q ^ (α / 2) := by rw [h1]; ring
      _ ≤ 1 / 2 * q ^ β := by gcongr
  have hqb : 0 < q ^ β := by positivity
  set C₂ := 1 + 4 * C₁ * (q ^ β)⁻¹
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨β, (q ^ β)⁻¹ * C₂, hβ, by positivity, fun u z R M G hR hM hG hosc happ ρ hρ hρR ↦ ?_⟩
  have key : ∀ j : ℕ, TailOscLe s u z (q ^ j * R) ((q ^ β) ^ j * (C₂ * (M + G))) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, one_mul, one_mul]
      refine hosc.mono ?_
      have : 0 ≤ 4 * C₁ * (q ^ β)⁻¹ * (M + G) := by positivity
      simp only [C₂]
      linarith
    | succ j ih =>
      have hj : q ^ j ≤ 1 := pow_le_one₀ hq0.le hq1.le
      obtain ⟨v, hv, huv⟩ := happ (q ^ j * R) (by positivity) (mul_le_of_le_one_left hR.le hj)
      rw [mul_div_cancel_right₀ _ hR.ne'] at huv
      set m := G * (q ^ j) ^ γ
      have hm : 0 ≤ m := by positivity
      have hm' : m ≤ (q ^ β) ^ j * G := by
        have h1 : (q ^ j) ^ γ ≤ (q ^ β) ^ j := by
          rw [← Real.rpow_mul_natCast hq0.le, mul_comm β, Real.rpow_natCast_mul hq0.le]
          exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hj (min_le_right _ _)
        calc m ≤ G * (q ^ β) ^ j := mul_le_mul_of_nonneg_left h1 hG
          _ = _ := mul_comm _ _
      set N := (q ^ β) ^ j * (C₂ * (M + G))
      have hN : 0 ≤ N := by positivity
      have h1 := hpert v u z _ N m (by positivity) hN hm ih
        (huv.mono fun y hy ↦ by rwa [abs_sub_comm])
      have h2 := hdec z _ _ (by positivity) v hv h1 k
      have h3 := hpert u v z _ _ m (by positivity) (by positivity) hm h2 huv
      rw [show (1 / 2) ^ k * (q ^ j * R) = q ^ (j + 1) * R by rw [pow_succ]; ring] at h3
      refine h3.mono ?_
      have h4 : C₀ * q ^ α * (N + C₁ * m) ≤ 1 / 2 * q ^ β * (N + C₁ * m) := by gcongr
      have h5 : q ^ β ≤ 1 := Real.rpow_le_one hq0.le hq1.le hβ.le
      have h6 : q ^ β * (C₁ * m) ≤ C₁ * m := mul_le_of_le_one_left (by positivity) h5
      have h7 : 2 * C₁ * m ≤ 1 / 2 * q ^ β * N := by
        calc 2 * C₁ * m ≤ 2 * C₁ * ((q ^ β) ^ j * G) := by gcongr
          _ = 1 / 2 * q ^ β * ((q ^ β) ^ j * (4 * C₁ * (q ^ β)⁻¹ * G)) := by
              field_simp
              ring
          _ ≤ 1 / 2 * q ^ β * N := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
                (by positivity)
              have h8 : 0 ≤ 4 * C₁ * (q ^ β)⁻¹ * M := by positivity
              simp only [C₂]
              linarith
      have h9 : 1 / 2 * q ^ β * (N + C₁ * m) = 1 / 2 * q ^ β * N + 1 / 2 * (q ^ β * (C₁ * m)) := by
        ring
      have h10 : 0 ≤ C₁ * m := by positivity
      calc C₀ * q ^ α * (N + C₁ * m) + C₁ * m ≤ q ^ β * N := by linarith
        _ = _ := by simp only [N]; rw [pow_succ]; ring
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one (div_pos hρ hR) ((div_le_one hR).2 hρR)
    hq0 hq1
  obtain ⟨c, hc, -⟩ := key j
  refine ⟨c, (ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball ((div_le_iff₀ hR).1 hj2)) hc).mono fun y hy ↦ hy.trans ?_⟩
  have h1 : (q ^ β) ^ (j + 1) ≤ (ρ / R) ^ β := by
    rw [← Real.rpow_mul_natCast hq0.le, mul_comm β, Real.rpow_natCast_mul hq0.le]
    exact Real.rpow_le_rpow (by positivity) hj1.le hβ.le
  calc (q ^ β) ^ j * (C₂ * (M + G)) = (q ^ β)⁻¹ * C₂ * (q ^ β) ^ (j + 1) * (M + G) := by
        rw [pow_succ]
        field_simp
    _ ≤ _ := by gcongr

end EllipticRegularity
