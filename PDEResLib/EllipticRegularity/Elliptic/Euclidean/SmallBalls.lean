import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine

/-!
# Weak Harnack inequalities: from small balls to large balls

A weak Harnack inequality on balls that are small compared to their distance to the boundary of
`B_R` gives the inequality on `B_{σR}` for every `σ < 1`, by a covering with small balls and chains
that connect them.

## Main results

* `exists_weakHarnack_of_small_balls`: the weak Harnack inequality on `B_{σR}` from the estimates on
  small balls.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **A chain of balls**: suppose that, for centers `p` in a convex set `W` and levels `T ≥ N`, a
lower bound `v ≥ T` on `B_ρ(p)` gives `v ≥ θ T` on `B_ρ(p')` for `|p − p'| ≤ ρ`. Then `v ≥ T` on
`B_ρ(z)` gives `v ≥ θⁿ T` on `B_ρ(z')` for `z, z' ∈ W` with `|z − z'| ≤ n ρ`. -/
private theorem ae_le_of_chain {W : Set E} {v : E → ℝ} {N θ ρ T : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hW : Convex ℝ W) (hstep : ∀ p ∈ W, ∀ p' T, dist p' p ≤ ρ → 0 < T → N ≤ T →
      (∀ᵐ y ∂volume.restrict (ball p ρ), T ≤ v y) →
      ∀ᵐ y ∂volume.restrict (ball p' ρ), θ * T ≤ v y)
    {z z' : E} (hz : z ∈ W) (hz' : z' ∈ W)
    {n : ℕ} (hn : 0 < n) (hzz : dist z' z ≤ n * ρ) (hT : 0 < T) (hN : N ≤ θ ^ n * T)
    (hv : ∀ᵐ y ∂volume.restrict (ball z ρ), T ≤ v y) :
    ∀ᵐ y ∂volume.restrict (ball z' ρ), θ ^ n * T ≤ v y := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set p : ℕ → E := fun i ↦ z + ((i : ℝ) / n) • (z' - z) with hp
  have hpW {i : ℕ} (hi : i ≤ n) : p i ∈ W := by
    have hi' : (i : ℝ) / n ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hi)
    exact hW.add_smul_sub_mem hz hz' ⟨by positivity, hi'⟩
  have key (i : ℕ) (hi : i ≤ n) : ∀ᵐ y ∂volume.restrict (ball (p i) ρ), θ ^ i * T ≤ v y := by
    induction i with
    | zero => simpa [hp] using hv
    | succ i ih =>
      have hdist : dist (p (i + 1)) (p i) ≤ ρ := by
        have h1 : p (i + 1) - p i = (1 / (n : ℝ)) • (z' - z) := by
          simp only [hp, add_sub_add_left_eq_sub, ← sub_smul]
          congr 1
          push_cast
          ring
        rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
          one_div_mul_eq_div, div_le_iff₀ hn', mul_comm]
        exact hzz
      have := hstep _ (hpW (by omega : i ≤ n)) _ (θ ^ i * T) hdist (by positivity)
        (hN.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ.le hθ1 (by omega)) hT.le))
        (ih (by omega))
      rwa [← mul_assoc, ← pow_succ'] at this
  have := key n le_rfl
  rwa [show p n = z' by simp [hp, hn'.ne']] at this

/-- A bound `J ≤ C t^ε` for all levels `t ≥ N` such that `v ≤ t` on a part of positive measure of
`S` gives `J ≤ C (v + N)^ε` almost everywhere on `S`. -/
private theorem ae_le_of_forall_level {S : Set E} (hS : MeasurableSet S) {v : E → ℝ} {N C ε : ℝ}
    {J : ENNReal} (hN : 0 ≤ N) (hε : 0 < ε) (hv : ∀ᵐ y ∂volume.restrict S, 0 ≤ v y)
    (h : ∀ t, 0 < t → N ≤ t → 0 < volume {y | y ∈ S ∧ v y ≤ t} → J ≤ ENNReal.ofReal (C * t ^ ε)) :
    ∀ᵐ y ∂volume.restrict S, J ≤ ENNReal.ofReal (C * (v y + N) ^ ε) := by
  have hq (q : ℚ) : ∀ᵐ y ∂volume.restrict S, 0 < (q : ℝ) → N ≤ q →
      ¬J ≤ ENNReal.ofReal (C * (q : ℝ) ^ ε) → (q : ℝ) < v y := by
    by_cases hc : 0 < (q : ℝ) ∧ N ≤ q ∧ ¬J ≤ ENNReal.ofReal (C * (q : ℝ) ^ ε)
    · have h0 : volume {y | y ∈ S ∧ v y ≤ q} = 0 := by
        by_contra hne
        exact hc.2.2 (h q hc.1 hc.2.1 (pos_iff_ne_zero.2 hne))
      rw [ae_restrict_iff' hS]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy hyS _ _ _
      exact not_le.1 fun hle ↦ hy ⟨hyS, hle⟩
    · exact ae_of_all _ fun y h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hc
  filter_upwards [ae_all_iff.2 hq, hv] with y hy hy0
  by_contra hcon
  rw [not_le] at hcon
  have hcont : ContinuousAt (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ ε)) (v y + N) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_rpow_const hε.le))).continuousAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_lt_const hcon)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (v y + N) hδ)
  have h1 := hy q (by linarith) (by linarith) (not_le.2 (hδ' (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith)))
  linarith

variable (d) in
/-- **From small balls to large balls**: let `v ≥ 0` on `B_R(x)`, and suppose that for the balls
with `B_{Λρ}(z) ⊆ B_R(x)` and the levels `t ≥ N`
* if `v ≤ t` on a part of positive measure of `B_ρ(z)`, then `⨍_{B_ρ(z)} v^ε ≤ C₁ t^ε`;
* if `v ≥ t` on `B_ρ(z)`, then `v ≥ θ t` on `B_ρ(z')` for `|z − z'| ≤ ρ`.

Then `(⨍_{B_{σR}(x)} v^ε)^{1/ε} ≤ C (v(y) + N)` for almost every `y ∈ B_{σR}(x)`, for `σ < 1`. -/
theorem exists_weakHarnack_of_small_balls {ε C₁ Λ θ σ : ℝ} (hε : 0 < ε) (hC₁ : 0 < C₁) (hΛ : 0 < Λ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ), 0 ≤ N →
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ v y) →
      (∀ z ρ, 0 < ρ → ball z (Λ * ρ) ⊆ ball x R → ∀ t, 0 < t → N ≤ t →
        0 < volume {y | y ∈ ball z ρ ∧ v y ≤ t} → ∫⁻ y in ball z ρ, ENNReal.ofReal (v y ^ ε) ≤
          ENNReal.ofReal (C₁ * t ^ ε) * volume (ball z ρ)) →
      (∀ p p' ρ, 0 < ρ → ball p (Λ * ρ) ⊆ ball x R → ∀ T, dist p' p ≤ ρ → 0 < T → N ≤ T →
        (∀ᵐ y ∂volume.restrict (ball p ρ), T ≤ v y) →
        ∀ᵐ y ∂volume.restrict (ball p' ρ), θ * T ≤ v y) →
      ∀ᵐ y ∂volume.restrict (ball x (σ * R)),
        (⨍⁻ y' in ball x (σ * R), ENNReal.ofReal (v y' ^ ε) ∂volume) ^ (1 / ε) ≤
          ENNReal.ofReal (C * (v y + N)) := by
  have hω := volume_real_ball_pos d
  have h1σ : 0 < 1 - σ := sub_pos.2 hσ1
  -- a finite cover at unit scale
  set δ := (1 - σ) / Λ with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨F, hF, hFc⟩ := (isCompact_closedBall (0 : E) σ).elim_nhds_subcover (fun c ↦ ball c δ)
    fun c _ ↦ ball_mem_nhds c hδ0
  -- the length of the chains
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * σ / δ)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast this
  rw [div_lt_iff₀ hδ0] at hn
  set A := (F.card + 1 : ℝ) * (C₁ * (2 / θ ^ n) ^ ε * (δ / σ) ^ d) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A ^ (1 / ε), by positivity, fun x R hR v N hN hv0 hball hstep ↦ ?_⟩
  set ρ := δ * R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hΛρ : Λ * ρ = (1 - σ) * R := by
    rw [hρ, hδ]
    field_simp
  have hσR : 0 < σ * R := by positivity
  -- the balls of the cover
  have hWU {p : E} (hp : p ∈ closedBall x (σ * R)) : ball p (Λ * ρ) ⊆ ball x R := by
    refine ball_subset_ball' ?_
    rw [hΛρ]
    linarith [mem_closedBall.1 hp]
  have hcW {c : E} (hc : c ∈ F) : x + R • c ∈ closedBall x (σ * R) := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 (hF c hc)) hR.le
  have hcover : ball x (σ * R) ⊆ ⋃ c ∈ F, ball (x + R • c) ρ := by
    intro y hy
    have hy' : R⁻¹ • (y - x) ∈ closedBall (0 : E) σ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hR, mul_comm, ← dist_eq_norm]
      exact (mem_ball.1 hy).le
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hFc hy')
    refine mem_iUnion₂.2 ⟨c, hc, ?_⟩
    rw [← preimage_affine_ball x c hR δ, mem_preimage] at hyc
    rw [hρ, mul_comm δ]
    simpa [smul_smul, hR.ne'] using hyc
  -- the bound for the levels `t` with `v ≤ t` on a part of positive measure
  have hlevel (t : ℝ) (ht : 0 < t) (hNt : N ≤ t)
      (hpos : 0 < volume {y | y ∈ ball x (σ * R) ∧ v y ≤ t}) :
      (⨍⁻ y' in ball x (σ * R), ENNReal.ofReal (v y' ^ ε) ∂volume) ≤
        ENNReal.ofReal (A * t ^ ε) := by
    obtain ⟨c₀, hc₀, hpos₀⟩ : ∃ c ∈ F, 0 < volume {y | y ∈ ball (x + R • c) ρ ∧ v y ≤ t} := by
      by_contra hcon
      push Not at hcon
      refine hpos.ne' (measure_mono_null (t := ⋃ c ∈ F, {y | y ∈ ball (x + R • c) ρ ∧ v y ≤ t})
        (fun y hy ↦ ?_) ((measure_biUnion_null_iff F.countable_toSet).2 fun c hc ↦
          nonpos_iff_eq_zero.1 (hcon c hc)))
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hcover hy.1)
      exact mem_iUnion₂.2 ⟨c, hc, hyc, hy.2⟩
    set T := 2 / θ ^ n * t with hT
    have hθn : 0 < θ ^ n := by positivity
    have hT0 : 0 < T := by positivity
    have hθT : θ ^ n * T = 2 * t := by
      rw [hT]
      field_simp
    have htT : t ≤ T := by
      have : θ ^ n * T ≤ 1 * T := mul_le_mul_of_nonneg_right (pow_le_one₀ hθ.le hθ1) hT0.le
      linarith
    have hsmall {c : E} (hc : c ∈ F) : ∫⁻ y in ball (x + R • c) ρ, ENNReal.ofReal (v y ^ ε) ≤
        ENNReal.ofReal (C₁ * T ^ ε) * volume (ball (x + R • c) ρ) := by
      have hsub := hWU (hcW hc)
      refine hball (x + R • c) ρ hρ0 hsub T hT0 (hNt.trans htT) ?_
      by_contra hne
      -- otherwise `v > T` on this ball, and the chain gives `v ≥ 2t` on the other one
      have h0 : volume {y | y ∈ ball (x + R • c) ρ ∧ v y ≤ T} = 0 :=
        nonpos_iff_eq_zero.1 (not_lt.1 hne)
      have h1 : ∀ᵐ y ∂volume.restrict (ball (x + R • c) ρ), T ≤ v y := by
        rw [ae_restrict_iff' measurableSet_ball]
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy hyb
        exact (not_le.1 fun hle ↦ hy ⟨hyb, hle⟩).le
      have h2 := ae_le_of_chain hθ hθ1 (convex_closedBall x (σ * R))
        (fun p hp p' ↦ hstep p p' ρ hρ0 (hWU hp)) (hcW hc) (hcW hc₀) hn0 (by
          refine (dist_triangle_right _ _ x).trans ((add_le_add (hcW hc₀) (hcW hc)).trans ?_)
          rw [hρ]
          nlinarith) hT0 (by linarith) h1
      refine hpos₀.ne' (measure_mono_null (fun y hy ↦ ?_)
        (ae_iff.1 ((ae_restrict_iff' measurableSet_ball).1 h2)))
      intro hy'
      have := hy' hy.1
      rw [hθT] at this
      linarith [hy.2]
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul ?_
    calc ∫⁻ y in ball x (σ * R), ENNReal.ofReal (v y ^ ε)
        ≤ ∑ c ∈ F, ∫⁻ y in ball (x + R • c) ρ, ENNReal.ofReal (v y ^ ε) := by
          refine (lintegral_mono_set (hcover.trans_eq (biUnion_eq_iUnion _ _))).trans
            ((lintegral_iUnion_le _ _).trans_eq ?_)
          rw [tsum_fintype]
          exact Finset.sum_coe_sort F fun c ↦
            ∫⁻ y in ball (x + R • c) ρ, ENNReal.ofReal (v y ^ ε)
      _ ≤ ∑ _c ∈ F, ENNReal.ofReal (C₁ * T ^ ε * (ρ ^ d * volume.real (ball (0 : E) 1))) := by
          refine Finset.sum_le_sum fun c hc ↦ (hsmall hc).trans_eq ?_
          rw [volume_ball_eq _ hρ0, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (F.card * (C₁ * T ^ ε * (ρ ^ d * volume.real (ball (0 : E) 1)))) := by
          rw [Finset.sum_const, nsmul_eq_mul,
            ENNReal.ofReal_mul (p := (F.card : ℝ)) (by positivity), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          rw [volume_ball_eq _ hσR, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ρ ^ d = (δ / σ) ^ d * (σ * R) ^ d := by
            rw [← mul_pow, hρ]
            congr 1
            field_simp
          have h2 : T ^ ε = (2 / θ ^ n) ^ ε * t ^ ε := Real.mul_rpow (by positivity) ht.le
          rw [h1, h2, hA]
          have h3 : 0 ≤ C₁ * ((2 / θ ^ n) ^ ε * t ^ ε) * ((δ / σ) ^ d * (σ * R) ^ d *
            volume.real (ball (0 : E) 1)) := by positivity
          linarith
  have hsub : ball x (σ * R) ⊆ ball x R := ball_subset_ball (by nlinarith)
  have hv0' := ae_restrict_of_ae_restrict_of_subset hsub hv0
  filter_upwards [ae_le_of_forall_level measurableSet_ball hN hε hv0' hlevel, hv0'] with y hy hy0
  refine (ENNReal.rpow_le_rpow hy (by positivity)).trans_eq ?_
  have hs : 0 ≤ v y + N := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hA0.le (by positivity), ← Real.rpow_mul hs, mul_one_div_cancel hε.ne',
    Real.rpow_one]

end EllipticRegularity
