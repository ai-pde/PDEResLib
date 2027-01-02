import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine
import Mathlib.Analysis.Normed.Affine.AddTorsor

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
    {n : ℕ} (hzz : dist z z' ≤ n * ρ) (hT : 0 < T) (hN : N ≤ θ ^ n * T)
    (hv : ∀ᵐ y ∂volume.restrict (ball z ρ), T ≤ v y) :
    ∀ᵐ y ∂volume.restrict (ball z' ρ), θ ^ n * T ≤ v y := by
  induction n generalizing z T with
  | zero =>
    obtain rfl : z = z' := dist_le_zero.1 (by simpa using hzz)
    simpa using hv
  | succ n ih =>
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hc : 1 / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    push_cast at hzz
    have h1 : dist (AffineMap.lineMap z z' (1 / ((n : ℝ) + 1))) z ≤ ρ := by
      rw [dist_lineMap_left, Real.norm_of_nonneg hc.1, one_div_mul_eq_div, div_le_iff₀ hn]
      linarith
    have h2 : dist (AffineMap.lineMap z z' (1 / ((n : ℝ) + 1))) z' ≤ n * ρ := by
      rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.2 hc.2), one_sub_div hn.ne',
        add_sub_cancel_right, div_mul_eq_mul_div, div_le_iff₀ hn]
      linarith [mul_le_mul_of_nonneg_left hzz n.cast_nonneg]
    have h3 := ih (hW.lineMap_mem hz hz' hc) h2 (by positivity)
      (by rwa [← mul_assoc, ← pow_succ]) (hstep z hz _ T h1 hT (hN.trans
        (mul_le_of_le_one_left hT.le (pow_le_one₀ hθ.le hθ1))) hv)
    rwa [← mul_assoc, ← pow_succ] at h3

/-- The chain of balls for upper levels: if `v ≤ t` on a part of positive measure of `B_ρ(z')`, then
`v ≤ 2 t / θⁿ` on a part of positive measure of `B_ρ(z)`. -/
private theorem volume_pos_of_chain {W : Set E} {v : E → ℝ} {N θ ρ t : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hW : Convex ℝ W) (hstep : ∀ p ∈ W, ∀ p' T, dist p' p ≤ ρ → 0 < T → N ≤ T →
      (∀ᵐ y ∂volume.restrict (ball p ρ), T ≤ v y) →
      ∀ᵐ y ∂volume.restrict (ball p' ρ), θ * T ≤ v y)
    {z z' : E} (hz : z ∈ W) (hz' : z' ∈ W) {n : ℕ} (hzz : dist z z' ≤ n * ρ) (ht : 0 < t)
    (hN : N ≤ t) (hpos : 0 < volume {y | y ∈ ball z' ρ ∧ v y ≤ t}) :
    0 < volume {y | y ∈ ball z ρ ∧ v y ≤ 2 / θ ^ n * t} := by
  have hθT : θ ^ n * (2 / θ ^ n * t) = 2 * t := by field_simp
  by_contra hne
  have h1 : ∀ᵐ y ∂volume.restrict (ball z ρ), 2 / θ ^ n * t ≤ v y := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (not_lt.1 hne))]
      with y hy hyb
    exact (not_le.1 fun hle ↦ hy ⟨hyb, hle⟩).le
  have h2 := ae_le_of_chain hθ hθ1 hW hstep hz hz' hzz (by positivity) (by linarith) h1
  rw [hθT] at h2
  refine hpos.ne' (measure_mono_null (fun y hy ↦ fun hy' ↦ ?_)
    (ae_iff.1 ((ae_restrict_iff' measurableSet_ball).1 h2)))
  linarith [hy' hy.1, hy.2]

/-- **A finite cover at every scale**: for `δ > 0` there are finitely many points `c` with `|c| ≤ σ`
such that `B_{σR}(x)` is covered by the balls `B_{δR}(x + R c)`, for all `x` and `R > 0`. -/
theorem exists_finset_ball_subset_biUnion (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset E, (∀ c ∈ F, ‖c‖ ≤ σ) ∧ ∀ (x : E) (R : ℝ), 0 < R →
      ball x (σ * R) ⊆ ⋃ c ∈ F, ball (x + R • c) (R * δ) := by
  obtain ⟨F, hF, hFc⟩ := (isCompact_closedBall (0 : E) σ).elim_nhds_subcover (fun c ↦ ball c δ)
    fun c _ ↦ ball_mem_nhds c hδ
  refine ⟨F, fun c hc ↦ mem_closedBall_zero_iff.1 (hF c hc), fun x R hR y hy ↦ ?_⟩
  have hT (c : E) (s : ℝ) : y ∈ ball (x + R • c) (R * s) ↔ R⁻¹ • (y - x) ∈ ball c s := by
    rw [← preimage_affine_ball x c hR s, mem_preimage, smul_inv_smul₀ hR.ne', add_sub_cancel]
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hFc (ball_subset_closedBall ((hT 0 σ).1
    (by rwa [smul_zero, add_zero, mul_comm]))))
  exact mem_iUnion₂.2 ⟨c, hc, (hT c δ).2 hyc⟩

/-- A bound `J ≤ C t^ε` for all levels `t ≥ N` such that `v ≤ t` on a part of positive measure of
`S` gives `J ≤ C (v + N)^ε` almost everywhere on `S`. -/
private theorem ae_le_of_forall_level {S : Set E} (hS : MeasurableSet S) {v : E → ℝ} {N C ε : ℝ}
    {J : ENNReal} (hN : 0 ≤ N) (hε : 0 < ε) (hv : ∀ᵐ y ∂volume.restrict S, 0 ≤ v y)
    (h : ∀ t, 0 < t → N ≤ t → 0 < volume {y | y ∈ S ∧ v y ≤ t} → J ≤ ENNReal.ofReal (C * t ^ ε)) :
    ∀ᵐ y ∂volume.restrict S, J ≤ ENNReal.ofReal (C * (v y + N) ^ ε) := by
  have hq (q : ℚ) : ∀ᵐ y ∂volume.restrict S, 0 < (q : ℝ) → N ≤ q → v y ≤ q →
      J ≤ ENNReal.ofReal (C * (q : ℝ) ^ ε) := by
    rcases eq_or_ne (volume {y | y ∈ S ∧ v y ≤ q}) 0 with h0 | h0
    · rw [ae_restrict_iff' hS]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy hyS _ _ hle
      exact absurd ⟨hyS, hle⟩ hy
    · exact ae_of_all _ fun y h1 h2 _ ↦ h q h1 h2 (pos_iff_ne_zero.2 h0)
  filter_upwards [ae_all_iff.2 hq, hv] with y hy hy0
  -- rational numbers decreasing to `v y + N`
  obtain ⟨q, -, hlt, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto (v y + N)
  exact ge_of_tendsto' (ENNReal.tendsto_ofReal
    ((hlim.rpow_const (Or.inr hε.le)).const_mul C)) fun n ↦
      hy (q n) (by linarith [hlt n]) (by linarith [hlt n]) (by linarith [hlt n])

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
  set δ := (1 - σ) / Λ with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨F, hF, hFc⟩ := exists_finset_ball_subset_biUnion (d := d) σ hδ0
  -- the length of the chains
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * σ / δ)
  rw [div_lt_iff₀ hδ0] at hn
  set A := (F.card + 1 : ℝ) * (C₁ * (2 / θ ^ n) ^ ε * (δ / σ) ^ d) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A ^ (1 / ε), by positivity, fun x R hR v N hN hv0 hball hstep ↦ ?_⟩
  set ρ := R * δ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hσR : 0 < σ * R := by positivity
  -- the balls of the cover
  have hWU {p : E} (hp : p ∈ closedBall x (σ * R)) : ball p (Λ * ρ) ⊆ ball x R := by
    refine ball_subset_ball' ?_
    rw [show Λ * ρ = (1 - σ) * R by rw [hρ, hδ]; field_simp]
    linarith [mem_closedBall.1 hp]
  have hcW {c : E} (hc : c ∈ F) : x + R • c ∈ closedBall x (σ * R) := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hF c hc) hR.le
  have hcover := hFc x R hR
  -- the bound for the levels `t` with `v ≤ t` on a part of positive measure
  have hlevel (t : ℝ) (ht : 0 < t) (hNt : N ≤ t)
      (hpos : 0 < volume {y | y ∈ ball x (σ * R) ∧ v y ≤ t}) :
      (⨍⁻ y' in ball x (σ * R), ENNReal.ofReal (v y' ^ ε) ∂volume) ≤
        ENNReal.ofReal (A * t ^ ε) := by
    obtain ⟨c₀, hc₀, hpos₀⟩ : ∃ c ∈ F, 0 < volume {y | y ∈ ball (x + R • c) ρ ∧ v y ≤ t} := by
      by_contra! hcon
      refine hpos.ne' (measure_mono_null (t := ⋃ c ∈ F, {y | y ∈ ball (x + R • c) ρ ∧ v y ≤ t})
        (fun y hy ↦ ?_) ((measure_biUnion_null_iff F.countable_toSet).2 fun c hc ↦
          nonpos_iff_eq_zero.1 (hcon c hc)))
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hcover hy.1)
      exact mem_iUnion₂.2 ⟨c, hc, hyc, hy.2⟩
    set T := 2 / θ ^ n * t
    have htT : t ≤ T := le_mul_of_one_le_left ht.le
      ((one_le_div (by positivity)).2 ((pow_le_one₀ hθ.le hθ1).trans one_le_two))
    have hsmall (c : E) (hc : c ∈ F) : ∫⁻ y in ball (x + R • c) ρ, ENNReal.ofReal (v y ^ ε) ≤
        ENNReal.ofReal (C₁ * T ^ ε * (ρ ^ d * volume.real (ball (0 : E) 1))) := by
      refine (hball (x + R • c) ρ hρ0 (hWU (hcW hc)) T (by positivity) (hNt.trans htT)
        (volume_pos_of_chain hθ hθ1 (convex_closedBall x (σ * R))
          (fun p hp p' ↦ hstep p p' ρ hρ0 (hWU hp)) (hcW hc) (hcW hc₀) ?_ ht hNt hpos₀)).trans_eq
        (by rw [volume_ball_eq _ hρ0, ← ENNReal.ofReal_mul (by positivity)])
      refine (dist_triangle_right _ _ x).trans ((add_le_add (hcW hc) (hcW hc₀)).trans ?_)
      linarith [mul_le_mul_of_nonneg_left hn.le hR.le]
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul ?_
    calc ∫⁻ y in ball x (σ * R), ENNReal.ofReal (v y ^ ε)
        ≤ ∑ c ∈ F, ∫⁻ y in ball (x + R • c) ρ, ENNReal.ofReal (v y ^ ε) := by
          refine (lintegral_mono_set (hcover.trans_eq (biUnion_eq_iUnion _ _))).trans
            ((lintegral_iUnion_le _ _).trans_eq ?_)
          rw [tsum_fintype]
          exact Finset.sum_coe_sort F fun c ↦
            ∫⁻ y in ball (x + R • c) ρ, ENNReal.ofReal (v y ^ ε)
      _ ≤ ENNReal.ofReal (F.card * (C₁ * T ^ ε * (ρ ^ d * volume.real (ball (0 : E) 1)))) := by
          refine (Finset.sum_le_card_nsmul F _ _ hsmall).trans_eq ?_
          rw [nsmul_eq_mul, ENNReal.ofReal_mul (p := (F.card : ℝ)) (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal
            ((F.card + 1) * (C₁ * T ^ ε * (ρ ^ d * volume.real (ball (0 : E) 1)))) := by
          gcongr
          linarith
      _ = _ := by
          rw [volume_ball_eq _ hσR, ← ENNReal.ofReal_mul (by positivity), hA,
            Real.mul_rpow (by positivity) ht.le, hρ]
          congr 1
          simp only [mul_pow, div_pow]
          field_simp
  have hv0' := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (mul_le_of_le_one_left hR.le hσ1.le)) hv0
  filter_upwards [ae_le_of_forall_level measurableSet_ball hN hε hv0' hlevel, hv0'] with y hy hy0
  refine (ENNReal.rpow_le_rpow hy (by positivity)).trans_eq ?_
  have hs : 0 ≤ v y + N := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hA0.le (by positivity), ← Real.rpow_mul hs, mul_one_div_cancel hε.ne',
    Real.rpow_one]

end EllipticRegularity
