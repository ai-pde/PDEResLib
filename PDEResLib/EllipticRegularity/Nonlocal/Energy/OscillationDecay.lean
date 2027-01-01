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
    linarith [abs_sub_le (u y) (v y) c, mul_nonneg hTC.le hm]
  · exact (fractionalTail_le_ofReal_add hT hm hM
      (huv.mono fun y hy ↦ by linarith [abs_sub_le (u y) (v y) c]) z hr h2).trans
      (ENNReal.ofReal_le_ofReal (by linarith))

/-- The geometric sum in the dyadic decomposition of the tail on `B_{2^{−k} r}`. -/
private theorem sum_rpow_mul_le {α s D M : ℝ} (hα : α ≤ s) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {p : ℝ} (hp : 0 < p) (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(2 * s * j)) * (D * (2 * (2 ^ (j + 1) * p)) ^ α * M) ≤
      D * 4 ^ α * (1 - 2 ^ (-s))⁻¹ * p ^ α * M := by
  have hq1 : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1 : ∀ j ∈ Finset.range k, (2 : ℝ) ^ (-(2 * s * j)) *
      (D * (2 * (2 ^ (j + 1) * p)) ^ α * M) ≤ D * 4 ^ α * p ^ α * M * (2 ^ (-s)) ^ j := fun j _ ↦ by
    have h3 : (2 : ℝ) ^ (-(2 * s * j)) * 2 ^ (α * j) ≤ (2 ^ (-s)) ^ j := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_mul_natCast two_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      linarith [mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (α := ℝ) j)]
    calc _ = D * 4 ^ α * p ^ α * M * (2 ^ (-(2 * s * j)) * 2 ^ (α * j)) := by
          rw [show 2 * (2 ^ (j + 1) * p) = 4 * p * 2 ^ j by ring,
            Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hp.le,
            ← Real.rpow_natCast_mul two_pos.le, mul_comm (j : ℝ)]
          ring
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (-s)) ^ j ≤ (1 - 2 ^ (-s))⁻¹ := by
    rw [← tsum_geometric_of_lt_one (by positivity) hq1]
    exact (summable_geometric_of_lt_one (by positivity) hq1).sum_le_tsum _ fun j _ ↦ by positivity
  calc _ ≤ D * 4 ^ α * p ^ α * M * (1 - 2 ^ (-s))⁻¹ := by gcongr
    _ = _ := by ring

/-- **Closeness to the value at the centre** on all balls `B_ρ(z)`, `ρ ≤ r`, for a function bounded
by `M` on `B_r(z)` with a Hölder continuous representative `g` on `B_{r/2}(z)`. -/
private theorem ae_abs_sub_le_of_holder {w g : E → ℝ} {z : E} {r M α α₀ C₀ : ℝ} (hr : 0 < r)
    (hM : 0 ≤ M) (hC₀ : 0 < C₀) (hα : 0 < α) (hα₀ : α ≤ α₀)
    (hw : ∀ᵐ y ∂volume.restrict (ball z r), |w y| ≤ M)
    (hwg : w =ᵐ[volume.restrict (ball z (r / 2))] g)
    (hg : ∀ x ∈ ball z (r / 2), ∀ y ∈ ball z (r / 2),
      |g x - g y| ≤ C₀ * (dist x y / r) ^ α₀ * M) :
    |g z| ≤ (1 + C₀) * M ∧ ∀ ρ, 0 < ρ → ρ ≤ r → ∀ᵐ y ∂volume.restrict (ball z ρ),
      |w y - g z| ≤ (2 + C₀) * (2 * (ρ / r)) ^ α * M := by
  have hr2 : 0 < r / 2 := by positivity
  have hsmall : ∀ ρ, 0 < ρ → ρ ≤ r / 2 → ∀ᵐ y ∂volume.restrict (ball z ρ),
      |w y - g z| ≤ C₀ * (ρ / r) ^ α * M := fun ρ hρ hρr ↦ by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρr) hwg,
      ae_restrict_mem measurableSet_ball] with y hy hyb
    rw [hy]
    refine (hg y (ball_subset_ball hρr hyb) z (mem_ball_self hr2)).trans ?_
    gcongr
    calc (dist y z / r) ^ α₀ ≤ (ρ / r) ^ α₀ := by
          have := (mem_ball.1 hyb).le
          have := hα.le.trans hα₀
          gcongr
      _ ≤ (ρ / r) ^ α := Real.rpow_le_rpow_of_exponent_ge (by positivity)
          ((div_le_one hr).2 (by linarith)) hα₀
  have hgz : |g z| ≤ (1 + C₀) * M := by
    refine nonneg_of_ae_abs_le_euclideanBall (v := 0) (z := z) hr2 ?_ |> sub_nonneg.1
    filter_upwards [hsmall (r / 2) hr2 le_rfl,
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hw] with y hy1 hy2
    have h1 : (r / 2 / r) ^ α ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hr).2 (by linarith)) hα.le
    have h2 : C₀ * (r / 2 / r) ^ α * M ≤ C₀ * M :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₀.le h1) hM
    have h3 := abs_sub (w y) (w y - g z)
    rw [sub_sub_cancel] at h3
    rw [Pi.zero_apply, abs_zero]
    linarith
  refine ⟨hgz, fun ρ hρ hρr ↦ ?_⟩
  have h0 : 0 < ρ / r := by positivity
  rcases le_total ρ (r / 2) with h | h
  · refine (hsmall ρ hρ h).mono fun y hy ↦ hy.trans ?_
    gcongr <;> linarith
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρr) hw] with y hy
    have h1 : 1 ≤ (2 * (ρ / r)) ^ α := by
      refine Real.one_le_rpow ?_ hα.le
      rw [← mul_div_assoc, one_le_div hr]
      linarith
    have h2 : (2 + C₀) * 1 * M ≤ (2 + C₀) * (2 * (ρ / r)) ^ α * M := by gcongr
    linarith [abs_sub (w y) (g z)]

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
  have hq : 0 < 1 - (2 : ℝ) ^ (-s) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  set C₁ := T.C * (D * 4 ^ α * (1 - 2 ^ (-s))⁻¹) + T.C * (1 + (1 + C₀) * T.C) with hC₁def
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨α, D * 2 ^ α + C₁, hα, ?_, fun z r M hr v hv ⟨c, hc1, hc2⟩ k ↦ ?_⟩
  · have : 1 ≤ (2 : ℝ) ^ α := Real.one_le_rpow one_le_two hα.le
    nlinarith
  have hM : 0 ≤ M := nonneg_of_ae_abs_le_euclideanBall hr hc1
  have hw : (fun y ↦ v y - c) ∈ fdgClass (d := d) s H z r := by
    simpa only [one_mul, ← sub_eq_add_neg] using
      (isScaleInvariantClass_fdgClass d).affine z r v hv 1 (-c) zero_le_one
  obtain ⟨g, hwg, hg⟩ := H₀ z r hr _ hw M hc1 hc2
  obtain ⟨hgz, hall⟩ := ae_abs_sub_le_of_holder hr hM hC₀ hα (min_le_left _ _) hc1 hwg hg
  set p : ℝ := (1 / 2) ^ k with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2p : 2 ^ k * p = 1 := by rw [hp, ← mul_pow]; norm_num
  have hpα : 0 < p ^ α := by positivity
  refine ⟨c + g z, ?_, ?_⟩ <;> simp only [← sub_sub]
  · refine (hall (p * r) (by positivity) (mul_le_of_le_one_left hr.le hp1)).mono fun y hy ↦
      hy.trans ?_
    rw [mul_div_cancel_right₀ _ hr.ne', Real.mul_rpow two_pos.le hp0.le]
    have : 0 ≤ C₁ * p ^ α * M := by positivity
    linarith
  · have hdec := T.decomp (fun y ↦ v y - c - g z) z (p * r) k
      (fun j ↦ D * (2 * (2 ^ (j + 1) * p)) ^ α * M) (by positivity) fun j hj ↦ by
        have h1 : (2 : ℝ) ^ (j + 1) * p ≤ 1 := by
          rw [← h2p]
          gcongr
          exacts [one_le_two, hj]
        have h2 := hall (2 ^ (j + 1) * (p * r)) (by positivity) (by
          rw [← mul_assoc]
          exact mul_le_of_le_one_left hr.le h1)
        rwa [show 2 ^ (j + 1) * (p * r) / r = 2 ^ (j + 1) * p by field_simp] at h2
    rw [← mul_assoc, h2p, one_mul, hTσ, hT] at hdec
    have hrem := fractionalTail_le_ofReal_add hT (c := (1 + C₀) * M) (by positivity) hM
      (f := fun y ↦ v y - c - g z) (.of_forall fun y ↦ (abs_sub _ _).trans (by gcongr)) z hr hc2
    have hsum := sum_rpow_mul_le hαs hs (by positivity : 0 ≤ D) hM hp0 k
    have hpow : (2 : ℝ) ^ (-(2 * s * k)) ≤ p ^ α := by
      rw [hp, one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast_mul two_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      linarith [mul_le_mul_of_nonneg_right (by linarith : α ≤ 2 * s) (Nat.cast_nonneg (α := ℝ) k)]
    refine hdec.trans ((add_le_add
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum hTC.le))
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hTC.le))
        hrem)).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : 0 ≤ D * 2 ^ α * p ^ α * M := by positivity
    rw [hC₁def]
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
  obtain ⟨θ, hθ, hθ1, hθC⟩ := exists_mul_rpow_le_of_pos (half_pos hα) C₀ one_half_pos one_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hθ one_half_lt_one
  set q : ℝ := (1 / 2) ^ k with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := hk.trans hθ1
  have hqβ : C₀ * q ^ α ≤ 1 / 2 * q ^ β := by
    calc C₀ * q ^ α = C₀ * q ^ (α / 2) * q ^ (α / 2) := by
          rw [mul_assoc, ← Real.rpow_add hq0, add_halves]
      _ ≤ 1 / 2 * q ^ β := mul_le_mul (hθC.trans' (by gcongr))
          (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (min_le_left _ _)) (by positivity)
            (by positivity)
  have hqb : 0 < q ^ β := by positivity
  have hqpow (j : ℕ) : (q ^ j) ^ β = (q ^ β) ^ j := by
    rw [← Real.rpow_natCast_mul hq0.le, mul_comm, Real.rpow_mul_natCast hq0.le]
  set C₂ := 1 + 4 * C₁ * (q ^ β)⁻¹ with hC₂def
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨β, (q ^ β)⁻¹ * C₂, hβ, by positivity, fun u z R M G hR hM hG hosc happ ρ hρ hρR ↦ ?_⟩
  have key : ∀ j : ℕ, TailOscLe s u z (q ^ j * R) ((q ^ β) ^ j * (C₂ * (M + G))) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, one_mul, one_mul]
      refine hosc.mono ?_
      have : 0 ≤ 4 * C₁ * (q ^ β)⁻¹ * (M + G) := by positivity
      rw [hC₂def]
      linarith
    | succ j ih =>
      have hj : q ^ j ≤ 1 := pow_le_one₀ hq0.le hq1.le
      obtain ⟨v, hv, huv⟩ := happ (q ^ j * R) (by positivity) (mul_le_of_le_one_left hR.le hj)
      rw [mul_div_cancel_right₀ _ hR.ne'] at huv
      have hm' : G * (q ^ j) ^ γ ≤ G * (q ^ β) ^ j := by
        rw [← hqpow]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (by positivity) hj (min_le_right _ _)) hG
      set m := G * (q ^ j) ^ γ
      have hm : 0 ≤ m := by positivity
      set N := (q ^ β) ^ j * (C₂ * (M + G)) with hN
      have h1 := hpert v u z _ N m (by positivity) (by positivity) hm ih
        (huv.mono fun y hy ↦ by rwa [abs_sub_comm])
      have h3 := hpert u v z _ _ m (by positivity) (by positivity) hm
        (hdec z _ _ (by positivity) v hv h1 k) huv
      rw [show (1 / 2) ^ k * (q ^ j * R) = q ^ (j + 1) * R by rw [pow_succ]; ring, ← hq] at h3
      refine h3.mono ?_
      have h4 : C₀ * q ^ α * (N + C₁ * m) ≤ 1 / 2 * q ^ β * (N + C₁ * m) := by gcongr
      have h6 : q ^ β * (C₁ * m) ≤ C₁ * m :=
        mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hq0.le hq1.le hβ.le)
      have h5 : 0 ≤ C₁ * m := by positivity
      have h7 : 2 * C₁ * m ≤ 1 / 2 * q ^ β * N := by
        have h8 : 0 ≤ (q ^ β) ^ j * (q ^ β * (M + G) + 4 * C₁ * M) := by positivity
        have h9 : q ^ β * N = (q ^ β) ^ j * (q ^ β * (M + G) + 4 * C₁ * (M + G)) := by
          rw [hN, hC₂def]
          field_simp
        have h10 := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ C₁)
        linarith
      calc C₀ * q ^ α * (N + C₁ * m) + C₁ * m ≤ q ^ β * N := by linarith
        _ = _ := by rw [hN, pow_succ]; ring
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one (div_pos hρ hR) ((div_le_one hR).2 hρR)
    hq0 hq1
  obtain ⟨c, hc, -⟩ := key j
  refine ⟨c, (ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball ((div_le_iff₀ hR).1 hj2)) hc).mono fun y hy ↦ hy.trans ?_⟩
  have h1 : (q ^ β) ^ (j + 1) ≤ (ρ / R) ^ β := by
    rw [← hqpow]
    gcongr
  calc (q ^ β) ^ j * (C₂ * (M + G)) = (q ^ β)⁻¹ * C₂ * (q ^ β) ^ (j + 1) * (M + G) := by
        rw [pow_succ]
        field_simp
    _ ≤ _ := by gcongr

end EllipticRegularity
