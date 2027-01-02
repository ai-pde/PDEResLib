import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.KrylovSafonov

/-!
# Improvement of the upper bound for a pair of subsolutions

Let `w` and `w'` be subsolutions of the extremal inequality with small right-hand side in `B_1`,
both at most `1` there and with slow growth outside. Suppose that `w'(0) = 0`, and that `w'` is
negative, below a fixed level, at every point where `w` is close to `1`. Then `w ≤ 1 − θ` near `0`.

In the nonlocal Evans–Krylov theorem `w` and `w'` are the integrals of the increments of the second
differences of the solution over a set of displacements and over its complement.

## Main results

* `not_nonneg_of_volume_le`: a subsolution bounded by `1` which is at most `−κ` at most points of a
  small ball is negative at the centre.
* `exists_pair_decay`: the improvement for the pair.
* `exists_family_decay`: the iteration, for a family of subsolutions indexed by sets which is
  closed under complements; the supremum `P` of the family decays like a power of the radius.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), §9.
* J. Serra, *C^{σ+α} regularity for concave nonlocal fully nonlinear elliptic equations with rough
  kernels*, Calc. Var. Partial Differential Equations 54 (2015), §2.
-/

open MeasureTheory Metric Set
open scoped Pointwise

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {lam Lam : ℝ}

/-- Small powers of a positive number are close to one. -/
private theorem exists_le_rpow_of_lt_one {μ a β : ℝ} (hμ : 0 < μ) (ha : a < 1) (hβ : 0 < β) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ β ∧ a ≤ μ ^ γ := by
  obtain ⟨γ, h1, h2⟩ := (((tendsto_const_rpow_nhdsGT_zero hμ).eventually (lt_mem_nhds ha)).and
    (Ioc_mem_nhdsGT hβ)).exists
  exact ⟨γ, h2.1, h2.2, h1.le⟩

/-- **Growth from the bounds at the scales `μ^i R`, `i ≤ j`**: if `P ≤ Q μ^{γ i}` in the ball of
radius `μ^i R` and `P ≤ Q (|x − x₀|/R)^γ` outside the ball of radius `R`, then
`P ≤ Q (|x − x₀|/(μ R))^γ` outside the ball of radius `μ^j R`. -/
private theorem le_mul_rpow_of_scales {P : E → ℝ} {x₀ x : E} {μ γ R Q : ℝ} {j : ℕ} (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hγ : 0 ≤ γ) (hR : 0 < R) (hQ : 0 ≤ Q)
    (hPg : ∀ x, R ≤ dist x x₀ → P x ≤ Q * (dist x x₀ / R) ^ γ)
    (hj : ∀ i ≤ j, ∀ x ∈ ball x₀ (μ ^ i * R), P x ≤ Q * (μ ^ γ) ^ i)
    (hx : μ ^ j * R ≤ dist x x₀) : P x ≤ Q * (dist x x₀ / (μ * R)) ^ γ := by
  rcases le_or_gt R (dist x x₀) with h1 | h1
  · refine (hPg x h1).trans ?_
    gcongr
    exact mul_le_of_le_one_left hR.le hμ1
  -- the last index `i` with `x` in the ball of radius `μ^i R`
  obtain ⟨i, hij, hi, hi'⟩ : ∃ i ≤ j, dist x x₀ < μ ^ i * R ∧ μ ^ (i + 1) * R ≤ dist x x₀ := by
    by_contra! hcon
    have (i : ℕ) : i ≤ j → dist x x₀ < μ ^ i * R := by
      induction i with
      | zero => intro _; simpa using h1
      | succ i IH => exact fun hi ↦ hcon i (by omega) (IH (by omega))
    exact (this j le_rfl).not_ge hx
  refine (hj i hij x hi).trans ?_
  rw [Real.rpow_pow_comm hμ.le]
  gcongr
  rw [le_div_iff₀ (by positivity), ← mul_assoc, ← pow_succ]
  exact hi'

/-- If at most half of a ball of radius `ρ ≤ r s` belongs to `B`, and the dilates by `r` of the
points of `B_s` outside `A` belong to `B`, then `A` contains at least half of `B_s`. -/
private theorem half_volume_le_of_smul_mem {r s ρ : ℝ} {A B : Set E} (hr : 0 < r)
    (hAB : ∀ z ∈ ball (0 : E) s, z ∉ A → r • z ∈ B) (hρ : ρ ≤ r * s)
    (hB : volume B ≤ ENNReal.ofReal (1 / 2) * volume (ball (0 : E) ρ)) :
    ENNReal.ofReal (1 / 2) * volume (ball (0 : E) s) ≤ volume A := by
  have h1 : volume (ball (0 : E) s \ A) ≤ ENNReal.ofReal (1 / 2) * volume (ball (0 : E) s) := by
    refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (r ^ d))
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 ?_
    calc _ ≤ ENNReal.ofReal (r ^ d) * volume ((fun z : E ↦ 0 + r • z) ⁻¹' B) := by
          gcongr
          exact fun z hz ↦ by simpa using hAB z hz.1 hz.2
      _ ≤ ENNReal.ofReal (1 / 2) * volume (ball (0 : E) (r * s)) := by
          rw [← volume_eq_preimage_affine 0 hr]
          exact hB.trans (by gcongr)
      _ = _ := by rw [volume_eq_preimage_affine 0 hr, preimage_affine_ball_zero 0 hr, mul_left_comm]
  refine (ENNReal.add_le_add_iff_left (a := ENNReal.ofReal (1 / 2) * volume (ball (0 : E) s))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)).1 ?_
  calc _ = volume (ball (0 : E) s) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num), add_halves,
          ENNReal.ofReal_one, one_mul]
    _ ≤ volume (ball (0 : E) s \ A ∪ A) := measure_mono (by
        rw [sdiff_union_self]; exact subset_union_left)
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add_left h1 _)

/-- The normalization of a subsolution at the scale `r = N^{−j}` has the growth which is needed for
the next step of the iteration. -/
private theorem neg_growth_le_rescaled {w : E → ℝ} {N κ α : ℝ} {j : ℕ} (hN : 1 < N) (hκ : 0 < κ)
    (hα : 0 < α) (hwg : ∀ x : E, 1 ≤ ‖x‖ → w x ≤ ‖x‖ ^ α)
    (hj : ∀ i ≤ j, ∀ y ∈ ball (0 : E) ((1 / N) ^ i), w y + κ ≤ (1 + κ) * (N ^ (-α)) ^ i) {z : E}
    (hz : 1 ≤ ‖z‖) : -(2 * ((N * ‖z‖) ^ α - 1)) ≤
      ((1 + κ) * (N ^ (-α)) ^ j)⁻¹ * (-w ((1 / N) ^ j • z) + ((1 + κ) * (N ^ (-α)) ^ j - κ)) := by
  have hN0 : 0 < N := by linarith
  have hq : (1 / N) ^ α = N ^ (-α) := by rw [one_div, Real.inv_rpow hN0.le, Real.rpow_neg hN0.le]
  have hr : 0 < (1 / N) ^ j := by positivity
  have hnorm : ‖(1 / N) ^ j • z‖ = (1 / N) ^ j * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  have h1 := le_mul_rpow_of_scales (P := fun y ↦ w y + κ) (x₀ := 0) (x := (1 / N) ^ j • z)
    (μ := 1 / N) (γ := α) (R := 1) (Q := 1 + κ) (j := j) (by positivity)
    ((div_le_one hN0).2 hN.le) hα.le one_pos (by positivity)
    (fun x hx ↦ by
      rw [dist_zero_right] at hx ⊢
      rw [div_one]
      linarith [hwg x hx, mul_le_mul_of_nonneg_left (Real.one_le_rpow hx hα.le) hκ.le])
    (fun i hi x hx ↦ by
      rw [mul_one] at hx
      rw [hq]
      exact hj i hi x hx)
    (by rw [dist_zero_right, hnorm, mul_one]; exact le_mul_of_one_le_right hr.le hz)
  have h2 : (1 / N) ^ j * ‖z‖ / (1 / N * 1) = (1 / N) ^ j * (N * ‖z‖) := by field_simp
  rw [dist_zero_right, hnorm, h2, Real.mul_rpow hr.le (by positivity), ← Real.rpow_pow_comm
    (by positivity), hq, ← mul_assoc] at h1
  have h3 := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hN.le hz) hα.le
  rw [le_inv_mul_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (1 + κ) * (N ^ (-α)) ^ j)]

/-- **Subsolutions which are negative at most points of a small ball.** There are a radius `ρ` and
constants `e`, `β` such that a function `w` with `𝓜⁺ w ≥ −e` in `B_1`, `w ≤ 1` in `B_1`,
`w ≤ |x|^β` outside, and `w ≤ −κ` in `B_1` except on a set of measure at most `|B_ρ|/2`, is negative
at `0`. The constants are uniform for `σ ∈ [σ₀, 2)`. -/
theorem not_nonneg_of_volume_le (hd : 0 < d) {σ₀ κ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) (hκ : 0 < κ) :
    ∃ ρ e β : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < e ∧ 0 < β ∧ ∀ σ, σ₀ ≤ σ → σ < 2 → ∀ w : E → ℝ,
      IsNonlocalPucciSub σ lam Lam (fun _ ↦ -e) (ball 0 1) w →
      (∀ x ∈ ball (0 : E) 1, w x ≤ 1) → (∀ x : E, 1 ≤ ‖x‖ → w x ≤ ‖x‖ ^ β) →
      volume {x | x ∈ ball (0 : E) 1 ∧ -κ < w x} ≤
        ENNReal.ofReal (1 / 2) * volume (ball (0 : E) ρ) → w 0 < 0 := by
  obtain ⟨N, θ, ε₂, α₀, hN, hθ, hθ1, hε₂, hα₀, -, hdec⟩ :=
    exists_le_of_half_volume_le_of_isNonlocalPucciSuper_of_growth d hd hl hlL hσ₀
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hinv1 : (1 : ℝ) / N ≤ 1 := (div_le_one hN0).2 hN1.le
  obtain ⟨α, hα, hαα₀, hqθ⟩ := exists_le_rpow_of_lt_one (μ := 1 / N) (a := 1 - θ) (by positivity)
    (by linarith) hα₀
  rw [one_div, Real.inv_rpow hN0.le, ← Real.rpow_neg hN0.le] at hqθ
  have hgr {w : E → ℝ} {j : ℕ} := neg_growth_le_rescaled (w := w) (j := j) hN1 hκ hα
  have hq1 : (N : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith)
  have hq0 : 0 < (N : ℝ) ^ (-α) := by positivity
  generalize (N : ℝ) ^ (-α) = q at hqθ hgr hq1 hq0
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < κ / (1 + κ) by positivity) hq1
  refine ⟨(1 / (N : ℝ)) ^ J, ε₂ * q ^ J, α, by positivity, pow_le_one₀ (by positivity) hinv1,
    by positivity, hα, fun σ hσ hσ2 w hw hw1 hwg hvol ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  -- the iteration
  have key (j : ℕ) (hj : j ≤ J) :
      ∀ y ∈ ball (0 : E) ((1 / (N : ℝ)) ^ j), w y + κ ≤ (1 + κ) * q ^ j := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j with _ | j
      · intro y hy
        simpa [add_comm] using hw1 y (by simpa using hy)
      intro y hy
      have ih' (i : ℕ) (hi : i ≤ j) := ih i (by omega) (by omega)
      have hgrow (z : E) (hz : 1 ≤ ‖z‖) := hgr hwg ih' hz
      have hr : 0 < (1 / (N : ℝ)) ^ j := by positivity
      have hr1 : (1 / (N : ℝ)) ^ j ≤ 1 := pow_le_one₀ (by positivity) hinv1
      rw [pow_succ] at hy
      have hρ : (1 / (N : ℝ)) ^ J ≤ (1 / (N : ℝ)) ^ j * (1 / N) := by
        rw [← pow_succ]
        exact pow_le_pow_of_le_one (by positivity) hinv1 hj
      have hlast := ih' j le_rfl
      generalize (1 / (N : ℝ)) ^ j = r at hgrow hr hr1 hy hρ hlast
      have hb : 0 < (1 + κ) * q ^ j := by positivity
      have hbJ : q ^ J ≤ (1 + κ) * q ^ j :=
        (pow_le_pow_of_le_one hq0.le hq1.le (by omega)).trans
          (le_mul_of_one_le_left (by positivity) (by linarith))
      rw [pow_succ, ← mul_assoc]
      generalize (1 + κ) * q ^ j = b at hgrow hb hbJ hlast
      have hmem (z : E) (hz : z ∈ ball (0 : E) 1) : r • z ∈ ball (0 : E) r := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_lt_of_lt_one_right hr hz
      -- the normalized supersolution
      have hsup : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₂) (ball 0 1)
          (fun z ↦ b⁻¹ * (-w (r • z) + (b - κ))) := by
        refine ((hw.neg.mono subset_rfl (g := fun _ ↦ ε₂ * q ^ J) fun _ _ ↦ by simp).rescale hσ0 hr
          hr1 (b - κ) (inv_pos.2 hb)).mono subset_rfl fun _ _ ↦ ?_
        calc b⁻¹ * (r ^ σ * (ε₂ * q ^ J)) ≤ b⁻¹ * (1 * (ε₂ * b)) := by
              gcongr
              exact Real.rpow_le_one hr.le hr1 hσ0.le
          _ = ε₂ := by field_simp
      have hhalf := half_volume_le_of_smul_mem (s := 1 / N)
        (A := {z | z ∈ ball (0 : E) (1 / N) ∧ 1 ≤ b⁻¹ * (-w (r • z) + (b - κ))})
        (B := {x | x ∈ ball (0 : E) 1 ∧ -κ < w x}) hr
        (fun z hz hzA ↦ ⟨ball_subset_ball hr1 (hmem z (ball_subset_ball hinv1 hz)), by
          by_contra! hcon
          exact hzA ⟨hz, by rw [le_inv_mul_iff₀ hb]; linarith⟩⟩) hρ hvol
      have hfin := hdec α hα hαα₀ σ hσ hσ2 _ hsup (fun z hz ↦ mul_nonneg (by positivity)
        (by linarith [hlast _ (hmem z hz)])) hgrow hhalf (r⁻¹ • y)
          (by simpa using inv_smul_sub_mem_ball hr hy)
      rw [smul_inv_smul₀ hr.ne', le_inv_mul_iff₀ hb] at hfin
      linarith [mul_le_mul_of_nonneg_left hqθ hb.le]
  have h0 := key J le_rfl 0 (mem_ball_self (by positivity))
  rw [lt_div_iff₀ (by positivity)] at hJ
  linarith

/-- **Subsolutions close to their upper bound at one point** are close to it at most points: there
is a radius `R` such that for all `e₀`, `ν > 0` there are `η`, `β` with the following property. If
`𝓜⁺ w ≥ −η/2` and `w ≤ 1` in `B_1`, `w ≤ |x|^β` outside, and `w(x) > 1 − η` at a point of `B_R`,
then `w ≥ 1 − e₀` in `B_R` except on a set of measure at most `ν`. The constants are uniform for
`σ ∈ [σ₀, 2)`. -/
theorem exists_volume_lt_le (hd : 0 < d) {σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 8 ∧ ∀ e₀ ν : ℝ, 0 < e₀ → 0 < ν →
      ∃ η β : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < β ∧ ∀ σ, σ₀ ≤ σ → σ < 2 → ∀ w : E → ℝ,
        IsNonlocalPucciSub σ lam Lam (fun _ ↦ -(η / 2)) (ball 0 1) w →
        (∀ x ∈ ball (0 : E) 1, w x ≤ 1) → (∀ x : E, 1 ≤ ‖x‖ → w x ≤ ‖x‖ ^ β) →
        ∀ x ∈ ball (0 : E) R, 1 - η < w x →
          volume {y | y ∈ ball (0 : E) R ∧ w y < 1 - e₀} ≤ ENNReal.ofReal ν := by
  obtain ⟨ε, C, K, hε, hC, hK, hLε⟩ := lEps_isNonlocalPucciSuper_of_tail d hd hl hlL hσ₀
  have hK0 : 0 < K := by linarith
  have hKR' : K * (2 * (1 / (8 * K))) ≤ 1 / 4 := by field_simp; norm_num
  have hRpos : 0 < 1 / (8 * K) := by positivity
  have hR1' : 1 / (8 * K) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨1 / (8 * K), hRpos, hR1', fun e₀ ν he₀ hν ↦ ?_⟩
  generalize 1 / (8 * K) = R at hKR' hRpos hR1'
  obtain ⟨t, ht0, ht1, hην⟩ := exists_mul_rpow_le_of_pos hε (C * (2 * R) ^ d) hν
    (by positivity : 0 < 1 / 2 / e₀)
  obtain ⟨η, rfl⟩ : ∃ η, t = η / e₀ := ⟨t * e₀, (mul_div_cancel_right₀ t he₀.ne').symm⟩
  have hη : 0 < η := by simpa [he₀] using ht0
  have hη1 : η ≤ 1 / 2 := ((div_lt_div_iff_of_pos_right he₀).1 ht1).le
  obtain ⟨β, hβ, -, htail⟩ := tail_le_of_growth (d := d) hd (σ₀ := σ₀) (Lam := Lam) (N := 2)
    (ε₂ := η / 2) hσ₀ (hl.le.trans hlL) (by norm_num) (by positivity)
  refine ⟨η, β, hη, hη1, hβ, fun σ hσ hσ2 w hw hw1 hwg x hx hwx ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hv : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ η / 2) (ball 0 (1 / 2)) (fun z ↦ -w z + 1) :=
    (hw.neg.add_const hσ0 1).mono (ball_subset_ball (by norm_num)) fun _ _ ↦ by simp
  have hv0 (y : E) (hy : y ∈ ball (0 : E) 1) : 0 ≤ -w y + 1 := by linarith [hw1 y hy]
  have ht := htail β hβ le_rfl σ hσ hσ2 (fun z ↦ -w z + 1) hv0 fun y hy ↦ by
    have h2 : ‖y‖ ^ β ≤ (2 * ‖y‖) ^ β :=
      Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
    linarith [hwg y hy, Real.one_le_rpow (by linarith : 1 ≤ 2 * ‖y‖) hβ.le]
  have hxR : ‖x‖ < R := mem_ball_zero_iff.1 hx
  have hsub : ball x (K * (2 * R)) ⊆ ball (0 : E) (1 / 2) := ball_subset_ball' (by
    rw [dist_zero_right]; linarith)
  have hbad := hLε σ hσ hσ2 x (2 * R) (η / 2) (η / 2) η _ (by positivity) (by positivity)
    (by positivity) hη (hv.mono hsub fun _ _ ↦ le_rfl)
    (fun y hy ↦ hv0 y (ball_subset_ball (by norm_num) (hsub hy))) (fun y hy ↦ ht y (hsub hy))
    (by linarith) (by
      rw [add_halves]
      exact mul_le_of_le_one_right hη.le (Real.rpow_le_one (by positivity) (by linarith) hσ0.le))
    e₀ he₀
  refine (measure_mono fun y hy ↦ ?_).trans (hbad.trans (ENNReal.ofReal_le_ofReal hην))
  exact ⟨mem_ball_iff_norm.2 ((norm_sub_le _ _).trans_lt (by
    linarith [mem_ball_zero_iff.1 hy.1])), by linarith [hy.2]⟩

/-- **Improvement for a pair of subsolutions.** For `κ`, `e₀ > 0` there are `μ`, `θ`, `e`, `β` such
that the following holds. Let `𝓜⁺ w ≥ −e` and `𝓜⁺ w' ≥ −e` in `B_1`, both functions at most `1` in
`B_1` and at most `|x|^β` outside. If `w'(0) ≥ 0`, and `w' ≤ −κ` at every point of `B_1` where
`w ≥ 1 − e₀`, then `w ≤ 1 − θ` in `B_μ`. The constants are uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_pair_decay (hd : 0 < d) {σ₀ κ e₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) (hκ : 0 < κ) (he₀ : 0 < e₀) :
    ∃ μ θ e β : ℝ, 0 < μ ∧ μ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < e ∧ 0 < β ∧ ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ w w' : E → ℝ, IsNonlocalPucciSub σ lam Lam (fun _ ↦ -e) (ball 0 1) w →
      IsNonlocalPucciSub σ lam Lam (fun _ ↦ -e) (ball 0 1) w' →
      (∀ x ∈ ball (0 : E) 1, w x ≤ 1) → (∀ x ∈ ball (0 : E) 1, w' x ≤ 1) →
      (∀ x : E, 1 ≤ ‖x‖ → w x ≤ ‖x‖ ^ β) → (∀ x : E, 1 ≤ ‖x‖ → w' x ≤ ‖x‖ ^ β) → 0 ≤ w' 0 →
      (∀ x ∈ ball (0 : E) 1, 1 - e₀ ≤ w x → w' x ≤ -κ) →
      ∀ x ∈ ball (0 : E) μ, w x ≤ 1 - θ := by
  obtain ⟨ρ, e₁, β₁, hρ, hρ1, he₁, hβ₁, hneg⟩ := not_nonneg_of_volume_le (d := d) hd hl hlL hσ₀ hκ
  obtain ⟨R, hR, hR1, hmeas⟩ := exists_volume_lt_le (d := d) hd hl hlL hσ₀
  have hV := volume_real_ball_pos d
  obtain ⟨η, β₂, hη, hη1, hβ₂, hbad⟩ := hmeas e₀
    (R ^ d * (1 / 2 * (ρ ^ d * volume.real (ball (0 : E) 1)))) he₀ (by positivity)
  have hβ : 0 < min β₁ β₂ := lt_min hβ₁ hβ₂
  refine ⟨R, η, min e₁ (η / 2), min β₁ β₂, hR, by linarith, hη, by linarith, by positivity, hβ,
    fun σ hσ hσ2 w w' hw hw' hw1 hw'1 hwg hw'g h0 hrel x hx ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  by_contra hcon
  have hb := hbad σ hσ hσ2 w (hw.mono subset_rfl fun _ _ ↦ neg_le_neg (min_le_right _ _)) hw1
    (fun y hy ↦ (hwg y hy).trans (Real.rpow_le_rpow_of_exponent_le hy (min_le_right _ _)))
    x hx (not_le.1 hcon)
  -- the rescaled second function
  have hs := (hw'.mono (ball_subset_ball (by linarith : R * 1 ≤ 1))
    (g := fun _ ↦ -e₁) fun _ _ ↦ neg_le_neg (min_le_left _ _)).comp_affine hσ0.le hR (a := 0)
  simp only [zero_add] at hs
  have hRσ : R ^ σ ≤ 1 := Real.rpow_le_one hR.le (by linarith) hσ0.le
  have hnorm : ∀ z : E, ‖R • z‖ = R * ‖z‖ := fun z ↦ by
    rw [norm_smul, Real.norm_of_nonneg hR.le]
  have hRle : ∀ z : E, ‖R • z‖ ≤ ‖z‖ := fun z ↦ by
    rw [hnorm]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  refine absurd (hneg σ hσ hσ2 (fun z ↦ w' (R • z)) (hs.mono subset_rfl fun _ _ ↦ by nlinarith)
    (fun z hz ↦ hw'1 _ (mem_ball_zero_iff.2 ((hRle z).trans_lt (mem_ball_zero_iff.1 hz))))
    (fun z hz ↦ ?_) ?_) (by simpa using h0)
  · rcases lt_or_ge ‖R • z‖ 1 with h1 | h1
    · exact (hw'1 _ (mem_ball_zero_iff.2 h1)).trans (Real.one_le_rpow hz hβ₁.le)
    · calc w' (R • z) ≤ ‖R • z‖ ^ min β₁ β₂ := hw'g _ h1
        _ ≤ ‖z‖ ^ min β₁ β₂ := Real.rpow_le_rpow (norm_nonneg _) (hRle z) hβ.le
        _ ≤ ‖z‖ ^ β₁ := Real.rpow_le_rpow_of_exponent_le hz (min_le_left _ _)
  · refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (R ^ d))
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 ?_
    rw [volume_ball_eq _ hρ, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ hb
    rw [volume_eq_preimage_affine 0 hR {y | y ∈ ball (0 : E) R ∧ w y < 1 - e₀}]
    gcongr
    rintro z ⟨hz, hzκ⟩
    have hzR : ‖R • z‖ < R := by
      rw [hnorm]; exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hz)
    rw [mem_preimage, zero_add]
    exact ⟨mem_ball_zero_iff.2 hzR, not_le.1 fun h1 ↦
      hzκ.not_ge (hrel _ (mem_ball_zero_iff.2 (by linarith)) h1)⟩

/-- **Iterated improvement for a family of subsolutions.** There are `μ ∈ (0, 1)`, `ᾱ > 0` and
`e > 0` with the following property. Let `W_i` be subsolutions `𝓜⁺ W_i ≥ −B` in `B_R(x₀)` which
vanish at `x₀`, with `W_i ≤ P`, such that `P(x)` is attained by one of them at every point `x` of
`B_R(x₀)`, and such that every `W_i` has a partner `W_{i'}` with
`W_{i'} ≤ (P − W_i) − κ P + H` in `B_R(x₀)`. If `P ≤ Q` in `B_R(x₀)`, `P ≤ Q (|x − x₀|/R)^ᾱ`
outside, and `R^σ B` and `H` are at most `e Q μ^{ᾱ K}`, then `P ≤ Q μ^{ᾱ j}` in the ball of radius
`μ^j R` for `j ≤ K`. The constants are uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_family_decay (hd : 0 < d) {σ₀ κ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ μ γ e : ℝ, 0 < μ ∧ μ < 1 ∧ 0 < γ ∧ 0 < e ∧ ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ {I : Type*} (W : I → E → ℝ) (c : I → I) (P : E → ℝ) (x₀ : E) (R Q B H : ℝ) (K : ℕ),
      0 < R → 0 < Q → 0 ≤ B →
      (∀ i, IsNonlocalPucciSub σ lam Lam (fun _ ↦ -B) (ball x₀ R) (W i)) →
      (∀ i, W i x₀ = 0) → (∀ i x, W i x ≤ P x) →
      (∀ x ∈ ball x₀ R, ∃ i, P x ≤ W i x) →
      (∀ i, ∀ x ∈ ball x₀ R, W (c i) x ≤ P x - W i x - κ * P x + H) →
      (∀ x ∈ ball x₀ R, P x ≤ Q) → (∀ x, R ≤ dist x x₀ → P x ≤ Q * (dist x x₀ / R) ^ γ) →
      R ^ σ * B ≤ e * (Q * (μ ^ γ) ^ K) → H ≤ e * (Q * (μ ^ γ) ^ K) →
      ∀ j ≤ K, ∀ x ∈ ball x₀ (μ ^ j * R), P x ≤ Q * (μ ^ γ) ^ j := by
  obtain ⟨μ, θ, e, β, hμ, hμ1, hθ, hθ1, he, hβ, hpair⟩ := exists_pair_decay (d := d) hd hl hlL hσ₀
    (κ := κ / 4) (e₀ := κ / 4) (by positivity) (by positivity)
  -- the exponent
  obtain ⟨γ, hγ, hγβ, hqθ⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ β ∧ 1 - θ ≤ μ ^ γ * μ ^ γ := by
    obtain ⟨γ, hγ, hγβ, h⟩ := exists_le_rpow_of_lt_one hμ (by linarith : 1 - θ < 1) hβ
    exact ⟨γ / 2, by positivity, by linarith, by rwa [← Real.rpow_add hμ, add_halves]⟩
  have hq0 : 0 < μ ^ γ := Real.rpow_pos_of_pos hμ _
  have hq1 : μ ^ γ < 1 := Real.rpow_lt_one hμ.le hμ1 hγ
  refine ⟨μ, γ, min e (κ / 4), hμ, hμ1, hγ, by positivity, ?_⟩
  intro σ hσ hσ2 I W c P x₀ R Q B H K hR hQ hB hW hW0 hWP hatt hpart hPQ hPg hBe hHe j
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hscale {j : ℕ} {x : E} := le_mul_rpow_of_scales (j := j) (x := x) hμ hμ1.le hγ.le hR
    hQ.le hPg
  have hpow (j : ℕ) : (μ ^ j) ^ γ = (μ ^ γ) ^ j := (Real.rpow_pow_comm hμ.le γ j).symm
  generalize hq : μ ^ γ = q at *
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj x hx
    rcases j with _ | j
    · simpa using hPQ x (by simpa using hx)
    have ih' (i : ℕ) (hi : i ≤ j) := ih i (by omega) (by omega)
    have hμj : 0 < μ ^ j := pow_pos hμ j
    set r : ℝ := μ ^ j * R with hr_def
    have hr : 0 < r := by positivity
    have hrR : r ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ hμ.le hμ1.le)
    set M : ℝ := Q * q ^ j / q with hM_def
    have hM : 0 < M := by positivity
    have hMK : Q * q ^ K ≤ M := by
      rw [hM_def, le_div_iff₀ hq0, mul_assoc, ← pow_succ]
      gcongr ?_ * ?_
      exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have hdist (z : E) : dist (x₀ + r • z) x₀ = r * ‖z‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have hmem (z : E) (hz : z ∈ ball (0 : E) 1) : x₀ + r • z ∈ ball x₀ r := by
      rw [mem_ball, hdist]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)
    have hPM (z : E) (hz : z ∈ ball (0 : E) 1) : P (x₀ + r • z) ≤ M :=
      (ih' j le_rfl _ (hmem z hz)).trans ((le_div_iff₀ hq0).2
        (mul_le_of_le_one_right (by positivity) hq1.le))
    -- the growth of `P`
    have hgrow (z : E) (hz : 1 ≤ ‖z‖) : P (x₀ + r • z) ≤ M * ‖z‖ ^ γ := by
      refine (hscale ih' (by rw [hdist]; exact le_mul_of_one_le_right hr.le hz)).trans_eq ?_
      rw [hdist, show r * ‖z‖ / (μ * R) = μ ^ j * ‖z‖ / μ by rw [hr_def]; field_simp,
        Real.div_rpow (by positivity) hμ.le, Real.mul_rpow hμj.le (norm_nonneg z), hpow, hq, hM_def]
      ring
    -- the normalized functions
    obtain ⟨i₀, hi₀⟩ := hatt x (ball_subset_ball (mul_le_of_le_one_left hR.le
      (pow_le_one₀ hμ.le hμ1.le)) hx)
    have hsub (i : I) : IsNonlocalPucciSub σ lam Lam (fun _ ↦ -e) (ball 0 1)
        (fun z ↦ M⁻¹ * W i (x₀ + r • z)) := by
      refine (hW i).const_mul_comp_affine hσ0.le hr (inv_pos.2 hM)
        (by rw [mul_one]; exact ball_subset_ball hrR) ?_
      rw [inv_mul_le_iff₀ hM, mul_comm M]
      calc r ^ σ * B ≤ R ^ σ * B := by gcongr
        _ ≤ min e (κ / 4) * (Q * q ^ K) := hBe
        _ ≤ e * M := by gcongr; exact min_le_left _ _
    have hle1 (i : I) (z : E) (hz : z ∈ ball (0 : E) 1) : M⁻¹ * W i (x₀ + r • z) ≤ 1 := by
      rw [inv_mul_le_iff₀ hM, mul_one]
      exact (hWP i _).trans (hPM z hz)
    have hleg (i : I) (z : E) (hz : 1 ≤ ‖z‖) : M⁻¹ * W i (x₀ + r • z) ≤ ‖z‖ ^ β := by
      rw [inv_mul_le_iff₀ hM]
      refine (hWP i _).trans ((hgrow z hz).trans ?_)
      gcongr
    have hfin := hpair σ hσ hσ2 _ _ (hsub i₀) (hsub (c i₀)) (hle1 i₀) (hle1 (c i₀)) (hleg i₀)
      (hleg (c i₀)) (by simp [hW0]) (fun z hz hzw ↦ by
        have h1 := hpart i₀ _ (ball_subset_ball hrR (hmem z hz))
        have h3 := hWP i₀ (x₀ + r • z)
        have h4 : H ≤ κ / 4 * M := hHe.trans (by gcongr; exact min_le_right _ _)
        rw [le_inv_mul_iff₀ hM] at hzw
        rw [inv_mul_le_iff₀ hM]
        nlinarith [hPM z hz, mul_le_mul_of_nonneg_left (hzw.trans h3) hκ.le, mul_pos hκ hM,
          mul_le_mul_of_nonneg_right hκ1 (mul_pos hκ hM).le]) (r⁻¹ • (x - x₀))
        (inv_smul_sub_mem_ball hr (by rwa [hr_def, mul_right_comm, ← pow_succ]))
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel, inv_mul_le_iff₀ hM] at hfin
    calc P x ≤ M * (1 - θ) := hi₀.trans hfin
      _ ≤ M * (q * q) := by gcongr
      _ = Q * q ^ (j + 1) := by rw [hM_def, pow_succ]; field_simp

end EllipticRegularity
