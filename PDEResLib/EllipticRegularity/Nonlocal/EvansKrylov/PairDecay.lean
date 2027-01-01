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
  obtain ⟨N, θ, ε₂, α₀, hN, hθ, hθ1, hε₂, hα₀, hα₀σ, hdec⟩ :=
    exists_le_of_half_volume_le_of_isNonlocalPucciSuper_of_growth d hd hl hlL hσ₀
  have hN1 : (1 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hθ2 : 0 < 1 - θ := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  set α₁ : ℝ := Real.log (1 / (1 - θ)) / Real.log N
  have hα₁ : 0 < α₁ := div_pos (Real.log_pos (by rw [lt_div_iff₀ hθ2]; linarith)) hlogN
  set α := min α₀ α₁
  have hα : 0 < α := lt_min hα₀ hα₁
  set q : ℝ := (N : ℝ) ^ (-α) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hN0 _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith)
  have hqθ : 1 - θ ≤ q := by
    rw [hq, Real.rpow_def_of_pos hN0, ← Real.exp_log hθ2]
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_right (min_le_right α₀ α₁) hlogN.le
    rw [div_mul_cancel₀ _ hlogN.ne', one_div, Real.log_inv] at h2
    linarith
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < κ / (1 + κ) by positivity) hq1
  refine ⟨(1 / (N : ℝ)) ^ J, ε₂ * q ^ J, α, by positivity,
    pow_le_one₀ (by positivity) (by rw [div_le_one hN0]; exact hN1.le), by positivity, hα,
    fun σ hσ hσ2 w hw hw1 hwg hvol ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hinv1 : (1 : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; exact hN1.le
  -- the iteration
  have key : ∀ j ≤ J, ∀ i ≤ j, ∀ y ∈ ball (0 : E) ((1 / (N : ℝ)) ^ i),
      w y + κ ≤ (1 + κ) * q ^ i := by
    intro j
    induction j with
    | zero =>
      intro _ i hi y hy
      obtain rfl : i = 0 := by omega
      have := hw1 y (by simpa using hy)
      simpa [add_comm] using this
    | succ j ih =>
      intro hj i hi y hy
      have ih' := ih (by omega)
      rcases Nat.lt_or_ge i (j + 1) with hij | hij
      · exact ih' i (by omega) y hy
      obtain rfl : i = j + 1 := le_antisymm hi hij
      set r : ℝ := (1 / (N : ℝ)) ^ j with hr_def
      have hr : 0 < r := by positivity
      have hr1 : r ≤ 1 := pow_le_one₀ (by positivity) hinv1
      set b : ℝ := (1 + κ) * q ^ j with hb_def
      have hb : 0 < b := by positivity
      have hbJ : q ^ J ≤ b := by
        have h1 : q ^ J ≤ q ^ j := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
        have h2 : 0 < q ^ j := pow_pos hq0 _
        rw [hb_def]; nlinarith
      -- the growth of `w`
      have hgr : ∀ z : E, r ≤ ‖z‖ → w z + κ ≤ (1 + κ) * ((N : ℝ) * ‖z‖) ^ α := by
        intro z hz
        have hz0 : 0 < ‖z‖ := hr.trans_le hz
        rcases le_or_gt 1 ‖z‖ with h1 | h1
        · have h2 := hwg z h1
          have h3 : ‖z‖ ^ α ≤ ((N : ℝ) * ‖z‖) ^ α :=
            Real.rpow_le_rpow hz0.le (le_mul_of_one_le_left hz0.le hN1.le) hα.le
          have h4 : 1 ≤ ((N : ℝ) * ‖z‖) ^ α := (Real.one_le_rpow h1 hα.le).trans h3
          nlinarith
        · -- the last index `i` with `z ∈ B_{N^{-i}}`
          have hex : ∃ i, i ≤ j ∧ ‖z‖ < (1 / (N : ℝ)) ^ i ∧ (1 / (N : ℝ)) ^ (i + 1) ≤ ‖z‖ := by
            by_contra hcon
            push Not at hcon
            have : ∀ i ≤ j, ‖z‖ < (1 / (N : ℝ)) ^ i := by
              intro i
              induction i with
              | zero => intro _; simpa using h1
              | succ i IH => intro hi; exact hcon i (by omega) (IH (by omega))
            exact absurd (this j le_rfl) (not_lt.2 hz)
          obtain ⟨i, hij, hzi, hzi'⟩ := hex
          refine (ih' i hij z (by rwa [mem_ball_zero_iff])).trans ?_
          have h2 : q ^ i ≤ ((N : ℝ) * ‖z‖) ^ α := by
            rw [hq, rpow_neg_pow hN0.le, Real.rpow_neg (by positivity),
              ← Real.inv_rpow (by positivity)]
            refine Real.rpow_le_rpow (by positivity) ?_ hα.le
            calc ((N : ℝ) ^ i)⁻¹ = N * (1 / (N : ℝ)) ^ (i + 1) := by
                  rw [one_div, inv_pow, pow_succ]; field_simp
              _ ≤ N * ‖z‖ := by gcongr
          gcongr
      -- the normalized supersolution
      have hsup : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₂) (ball 0 1)
          (fun z ↦ b⁻¹ * (-w (r • z) + (b - κ))) := by
        have h1 := (hw.neg.mono subset_rfl (g := fun _ ↦ ε₂ * q ^ J)
          fun _ _ ↦ by simp).rescale hσ0 hr hr1 (b - κ) (inv_pos.2 hb)
        refine h1.mono subset_rfl fun _ _ ↦ ?_
        have h2 : r ^ σ ≤ 1 := Real.rpow_le_one hr.le hr1 hσ0.le
        calc b⁻¹ * (r ^ σ * (ε₂ * q ^ J)) ≤ b⁻¹ * (1 * (ε₂ * b)) := by gcongr
          _ = ε₂ := by field_simp
      have hmem : ∀ z ∈ ball (0 : E) 1, r • z ∈ ball (0 : E) r := fun z hz ↦ by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_lt_of_lt_one_right hr hz
      have hpos : ∀ z ∈ ball (0 : E) 1, 0 ≤ b⁻¹ * (-w (r • z) + (b - κ)) := fun z hz ↦ by
        have := ih' j le_rfl _ (hmem z hz)
        exact mul_nonneg (by positivity) (by linarith)
      have hgrow : ∀ z : E, 1 ≤ ‖z‖ → -(2 * (((N : ℝ) * ‖z‖) ^ α - 1)) ≤
          b⁻¹ * (-w (r • z) + (b - κ)) := fun z hz ↦ by
        have hrz : ‖r • z‖ = r * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
        have h1 := hgr (r • z) (by rw [hrz]; exact le_mul_of_one_le_right hr.le hz)
        have h2 : (1 + κ) * ((N : ℝ) * ‖r • z‖) ^ α = b * ((N : ℝ) * ‖z‖) ^ α := by
          rw [hrz, show (N : ℝ) * (r * ‖z‖) = r * (N * ‖z‖) by ring,
            Real.mul_rpow hr.le (by positivity), hb_def, hq, rpow_neg_pow hN0.le,
            Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), hr_def, one_div,
            inv_pow]
          ring
        rw [h2] at h1
        have h3 : 1 ≤ ((N : ℝ) * ‖z‖) ^ α :=
          Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hN1.le hz) hα.le
        have h4 : b⁻¹ * (b - b * ((N : ℝ) * ‖z‖) ^ α) ≤ b⁻¹ * (-w (r • z) + (b - κ)) := by
          gcongr; linarith
        have h5 : b⁻¹ * (b - b * ((N : ℝ) * ‖z‖) ^ α) = 1 - ((N : ℝ) * ‖z‖) ^ α := by
          field_simp
        linarith
      -- the good set
      have hhalf : ENNReal.ofReal (1 / 2) * volume (ball (0 : E) (1 / N)) ≤
          volume {z | z ∈ ball (0 : E) (1 / N) ∧ 1 ≤ b⁻¹ * (-w (r • z) + (b - κ))} := by
        set A : Set E := {z | z ∈ ball (0 : E) (1 / N) ∧ 1 ≤ b⁻¹ * (-w (r • z) + (b - κ))}
        set B : Set E := {x | x ∈ ball (0 : E) 1 ∧ -κ < w x}
        have hsubB : r • (ball (0 : E) (1 / N) \ A) ⊆ B := by
          rintro _ ⟨z, ⟨hz, hzA⟩, rfl⟩
          have hz1 : z ∈ ball (0 : E) 1 := ball_subset_ball hinv1 hz
          refine ⟨ball_subset_ball hr1 (hmem z hz1), ?_⟩
          by_contra hcon
          rw [not_lt] at hcon
          refine hzA ⟨hz, ?_⟩
          rw [le_inv_mul_iff₀ hb]
          linarith
        have hrJ : r • ball (0 : E) (1 / N) = ball 0 ((1 / (N : ℝ)) ^ (j + 1)) := by
          rw [smul_ball hr.ne', smul_zero, Real.norm_of_nonneg hr.le, pow_succ]
        have hc0 : ENNReal.ofReal |r ^ Module.finrank ℝ E| ≠ 0 := by
          rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
        have h1 : volume (ball (0 : E) (1 / N) \ A) ≤
            ENNReal.ofReal (1 / 2) * volume (ball (0 : E) (1 / N)) := by
          refine (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).1 ?_
          rw [← Measure.addHaar_smul, mul_left_comm, ← Measure.addHaar_smul, hrJ]
          refine (measure_mono hsubB).trans (hvol.trans ?_)
          exact mul_le_mul_right (measure_mono (ball_subset_ball
            (pow_le_pow_of_le_one (by positivity) hinv1 hj))) _
        have h2 : volume (ball (0 : E) (1 / N)) ≤ volume A + volume (ball (0 : E) (1 / N) \ A) :=
          (measure_mono fun z hz ↦ by
            by_cases h : z ∈ A
            · exact Or.inl h
            · exact Or.inr ⟨hz, h⟩).trans (measure_union_le _ _)
        have hfin : ENNReal.ofReal (1 / 2) * volume (ball (0 : E) (1 / N)) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
        refine (ENNReal.add_le_add_iff_right hfin).1 ?_
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
        exact h2.trans (by gcongr)
      have hfin := hdec α hα (min_le_left _ _) σ hσ hσ2 _ hsup hpos hgrow hhalf (r⁻¹ • y) (by
        rw [mem_ball_zero_iff] at hy ⊢
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr]
        rwa [pow_succ, ← hr_def] at hy)
      rw [smul_inv_smul₀ hr.ne', le_inv_mul_iff₀ hb] at hfin
      have : b * (1 - θ) ≤ b * q := by gcongr
      calc w y + κ ≤ b * (1 - θ) := by linarith
        _ ≤ b * q := this
        _ = (1 + κ) * q ^ (j + 1) := by rw [hb_def, pow_succ]; ring
  have h0 := key J le_rfl J le_rfl 0 (mem_ball_self (by positivity))
  rw [lt_div_iff₀ (by positivity)] at hJ
  linarith

/-- A power of a small number is small. -/
private theorem exists_small_mul_rpow_le {C e₀ ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ C * (η / e₀) ^ ε ≤ b := by
  have hlim : Filter.Tendsto (fun η : ℝ ↦ C * (η / e₀) ^ ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : ContinuousAt (fun η : ℝ ↦ C * (η / e₀) ^ ε) 0 :=
      continuousAt_const.mul ((continuousAt_id.div_const _).rpow_const (Or.inr hε.le))
    have h2 := h1.tendsto
    simp only [zero_div, Real.zero_rpow hε.ne', mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨η, h4, h5, h6⟩ := ((hlim.eventually (ge_mem_nhds hb)).and
    ((eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds
      (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))).exists
  exact ⟨η, h5, h6, h4⟩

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
  obtain ⟨ε, C, K, hε, hC, hK, hLε⟩ := lEps_isNonlocalPucciSuper d hd hl hlL hσ₀
  have hK0 : 0 < K := by linarith
  refine ⟨1 / (8 * K), by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
  have hKR' : K * (2 * (1 / (8 * K))) ≤ 1 / 4 := by field_simp; norm_num
  have hRpos : 0 < 1 / (8 * K) := by positivity
  have hR1' : 1 / (8 * K) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  generalize 1 / (8 * K) = R at hKR' hRpos hR1'
  intro e₀ ν he₀ hν
  obtain ⟨η, hη, hη1, hην⟩ := exists_small_mul_rpow_le (C := C * (2 * R) ^ d) (e₀ := e₀) hε hν
  obtain ⟨β, hβ, -, htail⟩ := tail_le_of_growth (d := d) hd (σ₀ := σ₀) (Lam := Lam) (N := 2)
    (ε₂ := η / 2) hσ₀ (hl.le.trans hlL) (by norm_num) (by positivity)
  refine ⟨η, β, hη, hη1, hβ, fun σ hσ hσ2 w hw hw1 hwg x hx hwx ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hv : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ η / 2) (ball 0 (1 / 2)) (fun z ↦ -w z + 1) :=
    (hw.neg.add_const hσ0 1).mono (ball_subset_ball (by norm_num)) fun _ _ ↦ by simp
  have hv0 : ∀ y ∈ ball (0 : E) 1, 0 ≤ -w y + 1 := fun y hy ↦ by linarith [hw1 y hy]
  have hvg : ∀ y : E, 1 ≤ ‖y‖ → -(2 * ((2 * ‖y‖) ^ β - 1)) ≤ -w y + 1 := fun y hy ↦ by
    have h1 := hwg y hy
    have h2 : ‖y‖ ^ β ≤ (2 * ‖y‖) ^ β :=
      Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
    have h3 : 1 ≤ (2 * ‖y‖) ^ β := Real.one_le_rpow (by linarith) hβ.le
    linarith
  have ht := htail β hβ le_rfl σ hσ hσ2 (fun z ↦ -w z + 1) hv0 hvg
  have hvp := IsNonlocalPucciSuper.max_zero hd hσ0 hσ2 hl hlL (T := η / 2) hv
    (U := ball (0 : E) 1) (ball_subset_ball (by norm_num)) hv0 (half_pos hη).le (half_pos hη).le ht
  have hxR : ‖x‖ < R := mem_ball_zero_iff.1 hx
  have hsub : ball x (K * (2 * R)) ⊆ ball (0 : E) (1 / 2) := ball_subset_ball' (by
    rw [dist_zero_right]; linarith)
  have hbad := hLε σ hσ hσ2 x (2 * R) η η _ (by positivity) hη.le hη
    (hvp.mono hsub fun _ _ ↦ (add_halves η).le)
    (fun _ ↦ le_max_right _ _) (max_le (by linarith) hη.le)
    (mul_le_of_le_one_right hη.le (Real.rpow_le_one (by positivity) (by linarith) hσ0.le)) e₀ he₀
  refine (measure_mono fun y hy ↦ ?_).trans (hbad.trans (ENNReal.ofReal_le_ofReal hην))
  refine ⟨?_, lt_max_of_lt_left (by linarith [hy.2])⟩
  have hyR : ‖y‖ < R := mem_ball_zero_iff.1 hy.1
  rw [mem_ball, dist_eq_norm]
  exact (norm_sub_le _ _).trans_lt (by linarith)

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
  have hV : 0 < (volume (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨η, β₂, hη, hη1, hβ₂, hbad⟩ := hmeas e₀
    (R ^ d * (1 / 2 * (ρ ^ d * (volume (ball (0 : E) 1)).toReal))) he₀ (by positivity)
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
  · have hRd : ENNReal.ofReal |R ^ Module.finrank ℝ E| ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    refine (ENNReal.mul_le_mul_iff_right hRd ENNReal.ofReal_ne_top).1 ?_
    rw [← Measure.addHaar_smul]
    have hsub : R • {z : E | z ∈ ball (0 : E) 1 ∧ -κ < w' (R • z)} ⊆
        {y | y ∈ ball (0 : E) R ∧ w y < 1 - e₀} := by
      rintro _ ⟨z, ⟨hz, hzκ⟩, rfl⟩
      have hzR : ‖R • z‖ < R := by
        rw [hnorm]; exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hz)
      refine ⟨mem_ball_zero_iff.2 hzR, ?_⟩
      by_contra h1
      exact absurd hzκ (not_lt.2 (hrel (R • z) (mem_ball_zero_iff.2 (by linarith)) (not_lt.1 h1)))
    refine (measure_mono hsub).trans (hb.trans (le_of_eq ?_))
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [Measure.addHaar_ball _ _ hρ.le, finrank_euclideanSpace_fin, abs_of_pos (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]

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
  have hlogμ : Real.log μ < 0 := Real.log_neg hμ hμ1
  have hlogθ : Real.log (1 - θ) < 0 := Real.log_neg (by linarith) (by linarith)
  set γ : ℝ := min β (Real.log (1 - θ) / (2 * Real.log μ)) with hγ_def
  have hγ : 0 < γ := lt_min hβ (div_pos_of_neg_of_neg hlogθ (by linarith))
  have hqθ : 1 - θ ≤ μ ^ γ * μ ^ γ := by
    rw [← Real.rpow_add hμ, Real.rpow_def_of_pos hμ, ← Real.exp_log (by linarith : 0 < 1 - θ)]
    refine Real.exp_le_exp.2 ?_
    have h1 : γ ≤ Real.log (1 - θ) / (2 * Real.log μ) := min_le_right _ _
    rw [le_div_iff_of_neg (by linarith)] at h1
    linarith
  have hq0 : 0 < μ ^ γ := Real.rpow_pos_of_pos hμ _
  have hq1 : μ ^ γ < 1 := Real.rpow_lt_one hμ.le hμ1 hγ
  refine ⟨μ, γ, min e (κ / 4), hμ, hμ1, hγ, by positivity, ?_⟩
  intro σ hσ hσ2 I W c P x₀ R Q B H K hR hQ hB hW hW0 hWP hatt hpart hPQ hPg hBe hHe j
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  generalize hq : μ ^ γ = q at *
  suffices h : ∀ j ≤ K, ∀ i ≤ j, ∀ x ∈ ball x₀ (μ ^ i * R), P x ≤ Q * q ^ i from
    fun hj ↦ h j hj j le_rfl
  clear j
  intro j
  induction j with
  | zero =>
    intro _ i hi x hx
    obtain rfl : i = 0 := by omega
    simpa using hPQ x (by simpa using hx)
  | succ j ih =>
    intro hj i hi x hx
    have ih' := ih (by omega)
    rcases Nat.lt_or_ge i (j + 1) with hij | hij
    · exact ih' i (by omega) x hx
    obtain rfl : i = j + 1 := le_antisymm hi hij
    have hμj : 0 < μ ^ j := pow_pos hμ j
    have hμj1 : μ ^ j ≤ 1 := pow_le_one₀ hμ.le hμ1.le
    set r : ℝ := μ ^ j * R with hr_def
    have hr : 0 < r := by positivity
    have hrR : r ≤ R := mul_le_of_le_one_left hR.le hμj1
    set M : ℝ := Q * q ^ j / q with hM_def
    have hM : 0 < M := by positivity
    have hMK : Q * q ^ K ≤ M := by
      rw [hM_def, le_div_iff₀ hq0, mul_assoc, ← pow_succ]
      gcongr ?_ * ?_
      exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have hMj : Q * q ^ j ≤ M := by
      rw [hM_def, le_div_iff₀ hq0]; exact mul_le_of_le_one_right (by positivity) hq1.le
    have hball : ball x₀ r ⊆ ball x₀ R := ball_subset_ball hrR
    have hdist : ∀ z : E, dist (x₀ + r • z) x₀ = r * ‖z‖ := fun z ↦ by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have hmem : ∀ z ∈ ball (0 : E) 1, x₀ + r • z ∈ ball x₀ r := fun z hz ↦ by
      rw [mem_ball, hdist]; exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)
    -- the growth of `P`
    have hgrow : ∀ z : E, 1 ≤ ‖z‖ → P (x₀ + r • z) ≤ M * ‖z‖ ^ γ := fun z hz ↦ by
      have hz0 : 0 < ‖z‖ := by linarith
      rcases le_or_gt R (r * ‖z‖) with h1 | h1
      · refine (hPg _ (by rwa [hdist])).trans ?_
        have h2 : r * ‖z‖ / R = μ ^ j * ‖z‖ := by rw [hr_def]; field_simp
        have h3 : (μ ^ j) ^ γ = q ^ j := by
          rw [← hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hμ.le,
            ← Real.rpow_mul hμ.le, mul_comm]
        rw [hdist, h2, Real.mul_rpow hμj.le hz0.le, h3, ← mul_assoc]
        gcongr
      · have hex : ∃ i, i ≤ j ∧ r * ‖z‖ < μ ^ i * R ∧ μ ^ (i + 1) * R ≤ r * ‖z‖ := by
          by_contra hcon
          push Not at hcon
          have : ∀ i ≤ j, r * ‖z‖ < μ ^ i * R := by
            intro i
            induction i with
            | zero => intro _; simpa using h1
            | succ i IH => intro hi; exact hcon i (by omega) (IH (by omega))
          have h2 := this j le_rfl
          rw [← hr_def] at h2
          exact absurd h2 (not_lt.2 (le_mul_of_one_le_right hr.le hz))
        obtain ⟨i, hij', hzi, hzi'⟩ := hex
        refine (ih' i hij' _ (by rwa [mem_ball, hdist])).trans ?_
        have h2 : μ ^ (i + 1) ≤ μ ^ j * ‖z‖ := by
          refine le_of_mul_le_mul_right (hzi'.trans (le_of_eq ?_)) hR
          rw [hr_def]; ring
        have h3 : ∀ n : ℕ, (μ ^ n) ^ γ = q ^ n := fun n ↦ by
          rw [← hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hμ.le,
            ← Real.rpow_mul hμ.le, mul_comm]
        have h4 := Real.rpow_le_rpow (by positivity) h2 hγ.le
        rw [Real.mul_rpow hμj.le hz0.le, h3, h3] at h4
        rw [hM_def, div_mul_eq_mul_div, le_div_iff₀ hq0, mul_assoc, ← pow_succ, mul_assoc]
        gcongr
    -- the normalized functions
    obtain ⟨i₀, hi₀⟩ := hatt x (hball (ball_subset_ball (by
      rw [hr_def, pow_succ]; nlinarith [mul_pos hμj hR]) hx))
    have hsub : ∀ i, IsNonlocalPucciSub σ lam Lam (fun _ ↦ -e) (ball 0 1)
        (fun z ↦ M⁻¹ * W i (x₀ + r • z)) := fun i ↦ by
      have h1 := (((hW i).mono (Ω' := ball x₀ (r * 1)) (by rwa [mul_one])
        (g := fun _ ↦ -B) fun _ _ ↦ le_rfl).comp_affine hσ0.le hr).const_mul (inv_pos.2 hM)
      refine h1.mono subset_rfl fun _ _ ↦ ?_
      have h2 : r ^ σ * B ≤ e * M := calc
        r ^ σ * B ≤ R ^ σ * B := by gcongr
        _ ≤ min e (κ / 4) * (Q * q ^ K) := hBe
        _ ≤ e * M := by gcongr; exact min_le_left _ _
      have h3 : M⁻¹ * (r ^ σ * B) ≤ e := by rwa [inv_mul_le_iff₀ hM, mul_comm M]
      linarith
    have hle1 : ∀ i, ∀ z ∈ ball (0 : E) 1, M⁻¹ * W i (x₀ + r • z) ≤ 1 := fun i z hz ↦ by
      rw [inv_mul_le_iff₀ hM, mul_one]
      exact (hWP i _).trans ((ih' j le_rfl _ (hmem z hz)).trans hMj)
    have hleg : ∀ i, ∀ z : E, 1 ≤ ‖z‖ → M⁻¹ * W i (x₀ + r • z) ≤ ‖z‖ ^ β := fun i z hz ↦ by
      rw [inv_mul_le_iff₀ hM]
      refine (hWP i _).trans ((hgrow z hz).trans ?_)
      gcongr
      exact min_le_left _ _
    have hfin := hpair σ hσ hσ2 _ _ (hsub i₀) (hsub (c i₀)) (hle1 i₀) (hle1 (c i₀)) (hleg i₀)
      (hleg (c i₀)) (by simp [hW0]) (fun z hz hzw ↦ by
        have h1 := hpart i₀ _ (hball (hmem z hz))
        have h2 := (ih' j le_rfl _ (hmem z hz)).trans hMj
        have h3 := hWP i₀ (x₀ + r • z)
        have h4 : H ≤ κ / 4 * M := hHe.trans (by gcongr; exact min_le_right _ _)
        rw [le_inv_mul_iff₀ hM] at hzw
        rw [inv_mul_le_iff₀ hM]
        nlinarith [mul_le_mul_of_nonneg_left (hzw.trans h3) hκ.le, mul_pos hκ hM,
          mul_le_mul_of_nonneg_right hκ1 (mul_pos hκ hM).le]) (r⁻¹ • (x - x₀)) (by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr,
          ← dist_eq_norm]
        have h1 := mem_ball.1 hx
        rw [pow_succ] at h1
        rw [hr_def]; linarith)
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel, inv_mul_le_iff₀ hM] at hfin
    calc P x ≤ W i₀ x := hi₀
      _ ≤ M * (1 - θ) := hfin
      _ ≤ M * (q * q) := by gcongr
      _ = Q * q ^ (j + 1) := by rw [hM_def, pow_succ]; field_simp

end EllipticRegularity
