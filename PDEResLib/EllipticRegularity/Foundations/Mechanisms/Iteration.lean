import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Regularity.DivergenceForm.DeGiorgiIterationLemma

/-!
# Numeric iteration lemmas of regularity theory

Lemmas about real sequences and functions of a radius, with no geometry and no equation. They are
the iterations behind every De Giorgi / Moser / Krylov–Safonov argument.

* `tendsto_zero_of_recurrence` — **fast geometric convergence**: `Y_{n+1} ≤ C bⁿ Y_n^{1+ε}` with
  `Y₀ ≤ C^{−1/ε} b^{−1/ε²}` forces `Y_n → 0` (pde_ai's `DeGiorgi.tendsto_zero_of_le_mul_rpow`);
* `exists_eq_zero_of_level_radius` — **De Giorgi's level–radius lemma**: a family `U(k, ρ)`,
  nonincreasing in the level `k` and nondecreasing in the radius `ρ`, with
  `U(h, ρ) ≤ C (r − ρ)^{−γ} (h − k)^{−β} U(k, r)^{1+ε}` for `k < h`, `R/2 ≤ ρ < r ≤ R`, vanishes at
  level `k₀ + d` on radius `R/2`, where `d = C' R^{−γ/β} U(k₀, R)^{ε/β}`
  (`exists_eq_zero_of_level_radius_of_le`: any larger `d`, using only levels in `[k₀, k₀ + d]`);
* `exists_le_rpow_of_le_mul_add` — **oscillation iteration**: `ω(θr) ≤ η ω(r) + K r^β` on `(0, R]`
  gives `ω(r) ≤ C (r/R)^α (ω(R) + K R^β)`;
* `le_of_le_mul_add` — **absorption over radii**: `f(s) ≤ ϑ f(t) + A (t − s)^{−γ} + B` for
  `ρ₀ ≤ s < t ≤ R₀` with `ϑ < 1` and `f` bounded gives `f(ρ₀) ≤ C (A (R₀ − ρ₀)^{−γ} + B)`;
* `exists_mul_rpow_le_mul_rpow` — **choice of a small parameter**: `C θ^β ≤ ε θ^γ` for `γ < β`.
* `le_rpow_of_forall_pow` — **power bound from geometric scales**: bounds at the scales `θ^k`.

Helpers: `le_pow_mul_of_le_mul_add` (the geometric-scale induction `ω(θᵏR) ≤ λᵏ(ω(R) + cKR^β)`) and
`le_pow_mul_add_sum_of_le_mul_succ_add` (unrolling `a_n ≤ ϑ a_{n+1} + c_n`).
-/

open Filter Topology

noncomputable section

namespace EllipticRegularity

/-- **Choice of a small parameter**: if `γ < β`, then `C θ^β ≤ ε θ^γ` for some `θ` in `(0, r)`. -/
theorem exists_mul_rpow_le_mul_rpow {β γ : ℝ} (hγβ : γ < β) (C : ℝ) {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) : ∃ θ : ℝ, 0 < θ ∧ θ < r ∧ C * θ ^ β ≤ ε * θ ^ γ := by
  have h1 : Tendsto (fun θ : ℝ ↦ C * θ ^ (β - γ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| Continuous.tendsto'
      (continuous_const.mul (Real.continuous_rpow_const (sub_pos.2 hγβ).le)) _ _
      (by simp [Real.zero_rpow (sub_pos.2 hγβ).ne'])
  obtain ⟨θ, h2, h3, h4⟩ :=
    ((h1.eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT hr)).exists
  refine ⟨θ, h3, h4, ?_⟩
  rw [show β = (β - γ) + γ by ring, Real.rpow_add h3, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2.le (Real.rpow_nonneg h3.le _)

/-- **Choice of a small parameter**: if `0 < α`, then `C θ^α ≤ ε` for some `θ` in `(0, r)`. -/
theorem exists_mul_rpow_le_of_pos {α : ℝ} (hα : 0 < α) (C : ℝ) {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) : ∃ θ : ℝ, 0 < θ ∧ θ < r ∧ C * θ ^ α ≤ ε := by
  simpa using exists_mul_rpow_le_mul_rpow hα C hε hr

/-- **Power bound from geometric scales**: if `F ≤ C (θ^k)^β` for all `k` with `ρ ≤ θ^k`, then
`F ≤ C θ^{−β} ρ^β`. -/
theorem le_rpow_of_forall_pow {θ β C ρ F : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hβ : 0 < β) (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h : ∀ k : ℕ, ρ ≤ θ ^ k → F ≤ C * (θ ^ k) ^ β) :
    F ≤ C * (θ ^ β)⁻¹ * ρ ^ β := by
  rcases hρ.eq_or_lt with rfl | hρ0
  · have h1 : Tendsto (fun k : ℕ ↦ C * (θ ^ k) ^ β) atTop (𝓝 0) := by
      simp only [← Real.rpow_pow_comm hθ.le]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one hθ.le hθ1 hβ)).const_mul C
    exact (ge_of_tendsto' h1 fun k ↦ h k (by positivity)).trans (by positivity)
  · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hρ0 hρ1 hθ hθ1
    refine (h k hk2).trans ?_
    rw [mul_assoc]
    gcongr
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), ← Real.mul_rpow (by positivity) hθ.le,
      ← pow_succ]
    gcongr

/-- **Near and far points**: if a quantity `T ≤ 2 B` satisfies a Hölder bound when the distance `D`
is at most `s R`, then it satisfies a Hölder bound for all distances. -/
theorem le_mul_rpow_of_near {α R s D T A B : ℝ} (hα : 0 ≤ α) (hR : 0 < R) (hs : 0 < s) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hT : T ≤ 2 * B) (h : D ≤ s * R → T ≤ A * (D / R) ^ α) :
    T ≤ (A + 2 * B * (1 / s) ^ α) * (D / R) ^ α := by
  have h1 : 0 ≤ 2 * B * (1 / s) ^ α := by positivity
  rcases le_or_gt D (s * R) with hn | hf
  · refine (h hn).trans ?_
    gcongr
    exact le_add_of_nonneg_right h1
  · have h2 : 1 ≤ (1 / s) ^ α * (D / R) ^ α := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.one_le_rpow ?_ hα
      rw [div_mul_div_comm, one_le_div (by positivity)]
      linarith
    calc T ≤ 2 * B * 1 := by linarith
      _ ≤ 2 * B * ((1 / s) ^ α * (D / R) ^ α) := by gcongr
      _ = 2 * B * (1 / s) ^ α * (D / R) ^ α := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left hA

/-- **Fast geometric convergence.** A nonnegative sequence satisfying
$Y_{n+1} \le C b^n Y_n^{1+\varepsilon}$ tends to zero if
$Y_0 \le C^{-1/\varepsilon} b^{-1/\varepsilon^2}$, where $C>0$, $b>1$, and $\varepsilon>0$.
For the geometric upper bound at each step, see `DeGiorgi.tendsto_zero_of_le_mul_rpow`. -/
theorem tendsto_zero_of_recurrence {C b ε : ℝ} (hC : 0 < C) (hb : 1 < b) (hε : 0 < ε) {Y : ℕ → ℝ}
    (hY0 : ∀ n, 0 ≤ Y n) (hrec : ∀ n, Y (n + 1) ≤ C * b ^ n * Y n ^ (1 + ε))
    (hinit : Y 0 ≤ C ^ (-1 / ε) * b ^ (-1 / ε ^ 2)) : Tendsto Y atTop (𝓝 0) :=
  (DeGiorgi.tendsto_zero_of_le_mul_rpow hC hb hε hY0 hrec hinit).2

/-- **De Giorgi's level–radius lemma on a bounded range of levels.** The conclusion of
`exists_eq_zero_of_level_radius` holds at the level $k_0+d$ for every $d>0$ with
$d\ge C'R^{-\gamma/\beta}U(k_0,R)^{\varepsilon/\beta}$, and the recurrence is only needed for levels
$k_0\le k<h\le k_0+d$. -/
theorem exists_eq_zero_of_level_radius_of_le {C γ β ε : ℝ} (hC : 0 < C) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (U : ℝ → ℝ → ℝ) (k₀ R d : ℝ), 0 < R → 0 < d →
      (∀ k ρ, 0 ≤ U k ρ) → (∀ ρ, Antitone fun k ↦ U k ρ) → (∀ k, Monotone (U k)) →
      (∀ k h ρ r, k₀ ≤ k → k < h → h ≤ k₀ + d → R / 2 ≤ ρ → ρ < r → r ≤ R →
        U h ρ ≤ C * (r - ρ) ^ (-γ) * (h - k) ^ (-β) * U k r ^ (1 + ε)) →
      C' * R ^ (-γ / β) * U k₀ R ^ (ε / β) ≤ d → U (k₀ + d) (R / 2) = 0 := by
  -- growth factor `b = 2^{γ+β}` and `C' = A^{1/β}` with `A = C 4^γ 2^β b^{1/ε}`
  set b : ℝ := (1 / 2 : ℝ) ^ (-(γ + β)) with hb_def
  have hb : 1 < b := Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num)
    (by linarith)
  have hb0 : 0 < b := by linarith
  set A : ℝ := C * (1 / 4 : ℝ) ^ (-γ) * (1 / 2 : ℝ) ^ (-β) * b ^ (1 / ε) with hA_def
  have hA : 0 < A := by positivity
  refine ⟨A ^ (1 / β), by positivity, ?_⟩
  intro U k₀ R d hR hd hU0 hUk hUρ hrec hd'
  set U₀ := U k₀ R with hU₀
  rcases (hU0 k₀ R).eq_or_lt with h0 | hpos
  · -- `U(k₀, R) = 0`: `U(k₀ + d, R/2) ≤ U(k₀, R) = 0`
    exact le_antisymm (((hUk _ (by linarith : k₀ ≤ k₀ + d)).trans
      (hUρ k₀ (by linarith : R / 2 ≤ R))).trans h0.symm.le) (hU0 _ _)
  rw [← hU₀] at hpos
  have hdβ : A * R ^ (-γ) * U₀ ^ ε ≤ d ^ β := by
    refine le_of_eq_of_le ?_ (Real.rpow_le_rpow (by positivity) hd' hβ.le)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA.le,
      ← Real.rpow_mul hR.le, ← Real.rpow_mul hpos.le, div_mul_cancel₀ _ hβ.ne',
      div_mul_cancel₀ _ hβ.ne', div_mul_cancel₀ _ hβ.ne', Real.rpow_one]
  -- levels `k_n = k₀ + d (1 − 2⁻ⁿ)`, radii `ρ_n = (R/2)(1 + 2⁻ⁿ)`, and `Y_n = U(k_n, ρ_n)`
  set k : ℕ → ℝ := fun n ↦ k₀ + d * (1 - (1 / 2 : ℝ) ^ n) with hk
  set ρ : ℕ → ℝ := fun n ↦ R / 2 * (1 + (1 / 2 : ℝ) ^ n) with hρ
  set Y : ℕ → ℝ := fun n ↦ U (k n) (ρ n) with hY
  set C₀ := (b ^ (1 / ε) * U₀ ^ ε)⁻¹ with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  have hYrec : ∀ n, Y (n + 1) ≤ C₀ * b ^ n * Y n ^ (1 + ε) := fun n ↦ by
    have ht0 : 0 < (1 / 2 : ℝ) ^ n := by positivity
    have ht1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ht2 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by ring
    have hρd : ρ n - ρ (n + 1) = R / 4 * (1 / 2 : ℝ) ^ n := by simp only [hρ]; ring
    have hkd : k (n + 1) - k n = d / 2 * (1 / 2 : ℝ) ^ n := by simp only [hk]; ring
    have := hrec (k n) (k (n + 1)) (ρ (n + 1)) (ρ n)
      (by simp only [hk]; nlinarith) (by nlinarith) (by simp only [hk, ht2]; nlinarith)
      (by simp only [hρ, ht2]; nlinarith) (by nlinarith) (by simp only [hρ]; nlinarith)
    rw [hρd, hkd] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hU0 _ _) _))
    -- `C (R/4 · t)^{−γ} (d/2 · t)^{−β} ≤ C₀ bⁿ` with `t = 2⁻ⁿ`
    have hbn : ((1 / 2 : ℝ) ^ n) ^ (-γ) * ((1 / 2 : ℝ) ^ n) ^ (-β) = b ^ n := by
      rw [← Real.rpow_add ht0, hb_def, ← Real.rpow_pow_comm (by norm_num), neg_add]
    have hR4 : (R / 4) ^ (-γ) = R ^ (-γ) * (1 / 4 : ℝ) ^ (-γ) := by
      rw [div_eq_mul_one_div R 4, Real.mul_rpow hR.le (by norm_num)]
    have hd2 : (d / 2) ^ (-β) ≤ (A * R ^ (-γ) * U₀ ^ ε)⁻¹ * (1 / 2 : ℝ) ^ (-β) := by
      rw [div_eq_mul_one_div d 2, Real.mul_rpow hd.le (by norm_num), Real.rpow_neg hd.le]
      gcongr
    rw [Real.mul_rpow (by positivity) ht0.le, Real.mul_rpow (by positivity) ht0.le, ← hbn, hR4]
    calc C * (R ^ (-γ) * (1 / 4 : ℝ) ^ (-γ) * ((1 / 2 : ℝ) ^ n) ^ (-γ)) *
          ((d / 2) ^ (-β) * ((1 / 2 : ℝ) ^ n) ^ (-β))
        ≤ C * (R ^ (-γ) * (1 / 4 : ℝ) ^ (-γ) * ((1 / 2 : ℝ) ^ n) ^ (-γ)) *
          ((A * R ^ (-γ) * U₀ ^ ε)⁻¹ * (1 / 2 : ℝ) ^ (-β) * ((1 / 2 : ℝ) ^ n) ^ (-β)) := by
          gcongr
      _ = C₀ * (((1 / 2 : ℝ) ^ n) ^ (-γ) * ((1 / 2 : ℝ) ^ n) ^ (-β)) := ?_
    rw [hC₀, hA_def]
    have : 0 < R ^ (-γ) := by positivity
    have : 0 < (1 / 4 : ℝ) ^ (-γ) := by positivity
    have : 0 < (1 / 2 : ℝ) ^ (-β) := by positivity
    have : 0 < U₀ ^ ε := by positivity
    have : 0 < b ^ (1 / ε) := by positivity
    field_simp
  have hinit : Y 0 ≤ C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2) := by
    refine le_of_eq ?_
    have hY0 : Y 0 = U₀ := by
      simp only [hY, hk, hρ, pow_zero, sub_self, mul_zero, add_zero]
      congr 1; ring
    rw [hY0, hC₀, neg_div, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hb0.le,
      ← Real.rpow_mul hpos.le, mul_one_div_cancel hε.ne', Real.rpow_one, neg_div,
      Real.rpow_neg hb0.le, show 1 / ε * (1 / ε) = 1 / ε ^ 2 by ring]
    field_simp
  have hlim := tendsto_zero_of_recurrence hC₀0 hb hε (fun n ↦ hU0 _ _) hYrec hinit
  -- `U(k₀ + d, R/2) ≤ Y_n → 0`
  have hle : ∀ n, U (k₀ + d) (R / 2) ≤ Y n := fun n ↦ by
    have ht0 : 0 < (1 / 2 : ℝ) ^ n := by positivity
    calc U (k₀ + d) (R / 2) ≤ U (k₀ + d) (ρ n) := hUρ _ (by simp only [hρ]; nlinarith)
      _ ≤ Y n := hUk _ (by simp only [hk]; nlinarith)
  exact le_antisymm (ge_of_tendsto' hlim hle) (hU0 _ _)

/-- **De Giorgi's level–radius lemma.** Let $U(k,r)\ge 0$ be nonincreasing in the
level and nondecreasing in the radius. Fix $R,C,\beta,\varepsilon>0$ and $\gamma\ge 0$.
Suppose that for $k<h$ and $R/2\le\rho<r\le R$,
$$U(h,\rho)\le C(r-\rho)^{-\gamma}(h-k)^{-\beta}U(k,r)^{1+\varepsilon}.$$
Then $U(k_0+d,R/2)=0$ for $d=C'R^{-\gamma/\beta}U(k_0,R)^{\varepsilon/\beta}$,
where $C'$ depends only on $C,\gamma,\beta,\varepsilon$. -/
theorem exists_eq_zero_of_level_radius {C γ β ε : ℝ} (hC : 0 < C) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (U : ℝ → ℝ → ℝ) (k₀ R : ℝ), 0 < R →
      (∀ k ρ, 0 ≤ U k ρ) → (∀ ρ, Antitone fun k ↦ U k ρ) → (∀ k, Monotone (U k)) →
      (∀ k h ρ r, k < h → R / 2 ≤ ρ → ρ < r → r ≤ R →
        U h ρ ≤ C * (r - ρ) ^ (-γ) * (h - k) ^ (-β) * U k r ^ (1 + ε)) →
      U (k₀ + C' * R ^ (-γ / β) * U k₀ R ^ (ε / β)) (R / 2) = 0 := by
  obtain ⟨C', hC', h⟩ := exists_eq_zero_of_level_radius_of_le hC hγ hβ hε
  refine ⟨C', hC', fun U k₀ R hR hU0 hUk hUρ hrec ↦ ?_⟩
  rcases (hU0 k₀ R).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by positivity), mul_zero, add_zero]
    exact le_antisymm ((hUρ k₀ (by linarith : R / 2 ≤ R)).trans h0.symm.le) (hU0 _ _)
  · exact h U k₀ R _ hR (by positivity) hU0 hUk hUρ
      (fun k h ρ r _ hkh _ hρ hρr hr ↦ hrec k h ρ r hkh hρ hρr hr) le_rfl

/-- One step of the oscillation iteration: with `θ^β ≤ λ` and `c (λ − η) = 1`,
`ω(θᵏR) ≤ λᵏ (ω(R) + c K R^β)` for every `k`. -/
theorem le_pow_mul_of_le_mul_add {θ η β lam c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη0 : 0 ≤ η)
    (hηl : η ≤ lam) (hθl : θ ^ β ≤ lam) (hc : c * (lam - η) = 1) {ω : ℝ → ℝ} {R K : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (hωR : 0 ≤ ω R)
    (hdec : ∀ r, 0 < r → r ≤ R → ω (θ * r) ≤ η * ω r + K * r ^ β) (k : ℕ) :
    ω (θ ^ k * R) ≤ lam ^ k * (ω R + c * K * R ^ β) := by
  induction k with
  | zero =>
    have hc0 : 0 ≤ c := by nlinarith
    simp only [pow_zero, one_mul]
    nlinarith [mul_nonneg (mul_nonneg hc0 hK) (Real.rpow_nonneg hR.le β)]
  | succ k ih =>
    have hθk : θ ^ k ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    have hl0 : 0 ≤ lam := (Real.rpow_nonneg hθ0.le β).trans hθl
    have hstep := hdec (θ ^ k * R) (by positivity) (by nlinarith)
    have hpow : (θ ^ k * R) ^ β ≤ lam ^ k * R ^ β := by
      rw [Real.mul_rpow (by positivity) hR.le, ← Real.rpow_pow_comm hθ0.le]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hθl k) (by positivity)
    have hlk : 0 ≤ lam ^ k := pow_nonneg hl0 k
    have hRβ : 0 ≤ R ^ β := Real.rpow_nonneg hR.le β
    rw [pow_succ, mul_comm (θ ^ k) θ, mul_assoc]
    calc ω (θ * (θ ^ k * R)) ≤ η * ω (θ ^ k * R) + K * (θ ^ k * R) ^ β := hstep
      _ ≤ η * (lam ^ k * (ω R + c * K * R ^ β)) + K * (lam ^ k * R ^ β) := by gcongr
      _ = lam ^ k * (η * ω R + (c * η + 1) * K * R ^ β) := by ring
      _ ≤ lam ^ k * (lam * ω R + c * lam * K * R ^ β) := by
        rw [show c * η + 1 = c * lam by linarith]
        gcongr
      _ = lam ^ k * lam * (ω R + c * K * R ^ β) := by ring

/-- **Oscillation iteration**: decay by a fixed factor at each geometric scale, up to a power error,
gives power decay. -/
theorem exists_le_rpow_of_le_mul_add {θ η β : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη0 : 0 ≤ η)
    (hη1 : η < 1) (hβ : 0 < β) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (ω : ℝ → ℝ) (R K : ℝ), 0 < R → 0 ≤ K →
      (∀ r, 0 < r → r ≤ R → 0 ≤ ω r) → MonotoneOn ω (Set.Ioc 0 R) →
      (∀ r, 0 < r → r ≤ R → ω (θ * r) ≤ η * ω r + K * r ^ β) →
      ∀ r, 0 < r → r ≤ R → ω r ≤ C * (r / R) ^ α * (ω R + K * R ^ β) := by
  -- the rate `λ = max (θ^β) ((1+η)/2) ∈ (η, 1)` and `α = log_θ λ`, so that `θ^α = λ`
  set lam := max (θ ^ β) ((1 + η) / 2) with hlam
  have hθβ : θ ^ β < 1 := Real.rpow_lt_one hθ0.le hθ1 hβ
  have hl1 : lam < 1 := max_lt hθβ (by linarith)
  have hηl : η < lam := lt_max_of_lt_right (by linarith)
  have hl0 : 0 < lam := lt_of_le_of_lt hη0 hηl
  set c := (lam - η)⁻¹ with hc
  have hc1 : 1 ≤ c := one_le_inv₀ (by linarith) |>.mpr (by linarith)
  have hcl : c * (lam - η) = 1 := inv_mul_cancel₀ (by linarith)
  have hα : θ ^ Real.logb θ lam = lam := Real.rpow_logb hθ0 hθ1.ne hl0
  refine ⟨Real.logb θ lam, c / lam, (Real.logb_pos_iff_of_base_lt_one hθ0 hθ1 hl0).2 hl1,
    by positivity, ?_⟩
  intro ω R K hR hK hω0 hmono hdec r hr hrR
  have hωR := hω0 R hR le_rfl
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hR)
    ((div_le_one hR).2 hrR) hθ0 hθ1
  have hkR : r ≤ θ ^ k * R := (div_le_iff₀ hR).1 hk2
  have hθk : θ ^ k ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
  -- `ω r ≤ ω (θᵏ R) ≤ λᵏ c (ω R + K R^β)` and `λ^{k+1} ≤ (r/R)^α`
  have h1 : ω r ≤ ω (θ ^ k * R) :=
    hmono ⟨hr, hrR⟩ ⟨by positivity, by nlinarith⟩ hkR
  have h2 := le_pow_mul_of_le_mul_add hθ0 hθ1 hη0 hηl.le (le_max_left _ _) hcl hR hK hωR hdec k
  have h3 : lam ^ (k + 1) ≤ (r / R) ^ Real.logb θ lam := by
    rw [show lam ^ (k + 1) = (θ ^ (k + 1)) ^ Real.logb θ lam by
      rw [← Real.rpow_pow_comm hθ0.le, hα]]
    exact Real.rpow_le_rpow (by positivity) hk1.le
      ((Real.logb_pos_iff_of_base_lt_one hθ0 hθ1 hl0).2 hl1).le
  have hS : 0 ≤ ω R + K * R ^ β := by positivity
  have h4 : ω R + c * K * R ^ β ≤ c * (ω R + K * R ^ β) := by
    nlinarith [Real.rpow_nonneg hR.le β]
  calc ω r ≤ lam ^ k * (ω R + c * K * R ^ β) := h1.trans h2
    _ ≤ lam ^ k * (c * (ω R + K * R ^ β)) := by gcongr
    _ = c / lam * lam ^ (k + 1) * (ω R + K * R ^ β) := by field_simp; ring
    _ ≤ c / lam * (r / R) ^ Real.logb θ lam * (ω R + K * R ^ β) := by gcongr

/-- `sup S ≤ c + inf S` when `s − s' ≤ c` for all `s, s' ∈ S`. -/
theorem csSup_le_add_csInf {S : Set ℝ} (hne : S.Nonempty) {c : ℝ}
    (h : ∀ s ∈ S, ∀ s' ∈ S, s - s' ≤ c) : sSup S ≤ c + sInf S := by
  have : sSup S - c ≤ sInf S := le_csInf hne fun s' hs' ↦ by
    have := csSup_le hne fun s hs ↦ (show s ≤ c + s' by linarith [h s hs s' hs'])
    linarith
  linarith

/-- **Oscillation decay gives Hölder decay.** Let `Q r`, `0 < r ≤ R`, be an increasing family of
sets. If bounds `a ≤ u ≤ b` on `Q r` always give the bound `η (b − a) + K r^β` for the oscillation
of `u` on `Q (θ r)`, then the oscillation on `Q r` is at most `C (r / R)^α (N + K R^β)`, where `N`
bounds the oscillation on `Q R`. -/
theorem exists_sub_le_rpow_of_oscillation_decay {θ η β : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hβ : 0 < β) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ {X : Type*} (u : X → ℝ) (Q : ℝ → Set X) (R K N : ℝ), 0 < R →
      0 ≤ K → MonotoneOn Q (Set.Ioc 0 R) → (∀ r ∈ Set.Ioc 0 R, (Q r).Nonempty) →
      (∀ x ∈ Q R, ∀ y ∈ Q R, u x - u y ≤ N) →
      (∀ r ∈ Set.Ioc 0 R, ∀ a b : ℝ, (∀ x ∈ Q r, a ≤ u x ∧ u x ≤ b) →
        ∀ x ∈ Q (θ * r), ∀ y ∈ Q (θ * r), u x - u y ≤ η * (b - a) + K * r ^ β) →
      ∀ r ∈ Set.Ioc 0 R, ∀ x ∈ Q r, ∀ y ∈ Q r, u x - u y ≤ C * (r / R) ^ α * (N + K * R ^ β) := by
  obtain ⟨α, C, hα, hC, hiter⟩ := exists_le_rpow_of_le_mul_add hθ0 hθ1 hη0 hη1 hβ
  refine ⟨α, C, hα, hC, fun {X} u Q R K N hR hK hQ hne hN hdec r hr x hx y hy ↦ ?_⟩
  have hRR : R ∈ Set.Ioc 0 R := ⟨hR, le_rfl⟩
  obtain ⟨x₀, hx₀⟩ := hne R hRR
  have hab : ∀ s ∈ Set.Ioc 0 R, BddAbove (u '' Q s) := fun s hs ↦ ⟨u x₀ + N, by
    rintro _ ⟨z, hz, rfl⟩
    linarith [hN z (hQ hs hRR hs.2 hz) x₀ hx₀]⟩
  have hbe : ∀ s ∈ Set.Ioc 0 R, BddBelow (u '' Q s) := fun s hs ↦ ⟨u x₀ - N, by
    rintro _ ⟨z, hz, rfl⟩
    linarith [hN x₀ hx₀ z (hQ hs hRR hs.2 hz)]⟩
  have hne' : ∀ s ∈ Set.Ioc 0 R, (u '' Q s).Nonempty := fun s hs ↦ (hne s hs).image u
  set ω : ℝ → ℝ := fun s ↦ sSup (u '' Q s) - sInf (u '' Q s) with hω
  have hωN : ω R ≤ N := by
    have := csSup_le_add_csInf (hne' R hRR) (c := N) (by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
      exact hN z hz w hw)
    simp only [hω]
    linarith
  have h1 := hiter ω R K hR hK
    (fun s hs hsR ↦ sub_nonneg.2 (csInf_le_csSup (hne' s ⟨hs, hsR⟩) (hbe s ⟨hs, hsR⟩)
      (hab s ⟨hs, hsR⟩)))
    (fun s hs t ht hst ↦ by
      have hsub : u '' Q s ⊆ u '' Q t := Set.image_mono (hQ hs ht hst)
      exact sub_le_sub (csSup_le_csSup (hab t ht) (hne' s hs) hsub)
        (csInf_le_csInf (hbe t ht) (hne' s hs) hsub))
    (fun s hs hsR ↦ by
      have hs' : θ * s ∈ Set.Ioc 0 R :=
        ⟨by positivity, (mul_le_of_le_one_left hs.le hθ1.le).trans hsR⟩
      have := csSup_le_add_csInf (hne' (θ * s) hs') (c := η * ω s + K * s ^ β) (by
        rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
        exact hdec s ⟨hs, hsR⟩ _ _ (fun q hq ↦ ⟨csInf_le (hbe s ⟨hs, hsR⟩) ⟨q, hq, rfl⟩,
          le_csSup (hab s ⟨hs, hsR⟩) ⟨q, hq, rfl⟩⟩) z hz w hw)
      change sSup _ - sInf _ ≤ _
      linarith) r hr.1 hr.2
  have h2 : u x - u y ≤ ω r :=
    sub_le_sub (le_csSup (hab r hr) ⟨x, hx, rfl⟩) (csInf_le (hbe r hr) ⟨y, hy, rfl⟩)
  have hrR : 0 ≤ r / R := div_nonneg hr.1.le hR.le
  exact h2.trans (h1.trans (by gcongr))

/-- Unrolling `a n ≤ ϑ a(n+1) + c n`: `a 0 ≤ ϑᵏ a k + Σ_{i<k} ϑⁱ c i`. -/
theorem le_pow_mul_add_sum_of_le_mul_succ_add {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {a c : ℕ → ℝ}
    (h : ∀ n, a n ≤ ϑ * a (n + 1) + c n) (k : ℕ) :
    a 0 ≤ ϑ ^ k * a k + ∑ i ∈ Finset.range k, ϑ ^ i * c i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_left (h k) (pow_nonneg hϑ k)
    have h2 : ϑ ^ k * (ϑ * a (k + 1) + c k) = ϑ ^ (k + 1) * a (k + 1) + ϑ ^ k * c k := by ring
    rw [Finset.sum_range_succ]
    linarith

/-- **Absorption over radii.** -/
theorem le_of_le_mul_add {ϑ γ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (ρ₀ R₀ A B : ℝ), ρ₀ < R₀ → 0 ≤ A → 0 ≤ B →
      (∀ s ∈ Set.Icc ρ₀ R₀, 0 ≤ f s) → BddAbove (f '' Set.Icc ρ₀ R₀) →
      (∀ s t, ρ₀ ≤ s → s < t → t ≤ R₀ → f s ≤ ϑ * f t + A * (t - s) ^ (-γ) + B) →
      f ρ₀ ≤ C * (A * (R₀ - ρ₀) ^ (-γ) + B) := by
  -- the ratio `τ = q^{1/γ}` with `q = (1+ϑ)/2 ∈ (ϑ, 1)`, so that `τ^{-γ} = q⁻¹` and `ϑ/q < 1`
  set q := (1 + ϑ) / 2 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by linarith
  have hϑq : ϑ / q < 1 := (div_lt_one hq0).2 (by linarith)
  set τ := q ^ (1 / γ) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
  have hτγ : τ ^ (-γ) = q⁻¹ := by
    rw [hτ, ← Real.rpow_mul hq0.le, show 1 / γ * -γ = -1 by field_simp, Real.rpow_neg_one]
  set c₁ := (1 - τ) ^ (-γ) / (1 - ϑ / q)
  set c₂ := 1 / (1 - ϑ)
  have hc₁ : 0 < c₁ := div_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
  have hc₂ : 0 < c₂ := div_pos one_pos (by linarith)
  refine ⟨c₁ + c₂, by positivity, ?_⟩
  intro f ρ₀ R₀ A B hρR hA hB hf0 hbdd hrec
  obtain ⟨M, hM⟩ := hbdd
  set L := R₀ - ρ₀ with hL
  have hL0 : 0 < L := by linarith
  -- radii `t_i = ρ₀ + (1 − τⁱ) L`, with `t_{i+1} − t_i = (1 − τ) τⁱ L`
  set t : ℕ → ℝ := fun i ↦ ρ₀ + (1 - τ ^ i) * L with ht
  have hti : ∀ i, t i ∈ Set.Icc ρ₀ R₀ := fun i ↦ by
    have := pow_le_one₀ hτ0.le hτ1.le (n := i)
    have := pow_nonneg hτ0.le i
    constructor <;> simp only [ht] <;> nlinarith
  have hstep : ∀ i, f (t i) ≤ ϑ * f (t (i + 1)) +
      (A * (1 - τ) ^ (-γ) * L ^ (-γ) * (q⁻¹) ^ i + B) := fun i ↦ by
    have hd : t (i + 1) - t i = (1 - τ) * τ ^ i * L := by simp only [ht]; ring
    have hpos : 0 < (1 - τ) * τ ^ i * L := mul_pos (mul_pos (by linarith) (pow_pos hτ0 i)) hL0
    have := hrec (t i) (t (i + 1)) (hti i).1 (by linarith) (hti _).2
    rw [hd, Real.mul_rpow (by positivity) hL0.le, Real.mul_rpow (by linarith) (by positivity),
      ← Real.rpow_pow_comm hτ0.le, hτγ] at this
    linarith
  have hunroll := le_pow_mul_add_sum_of_le_mul_succ_add hϑ0 hstep
  -- the geometric sums are bounded independently of `k`
  have hsum : ∀ k, ∑ i ∈ Finset.range k,
      ϑ ^ i * (A * (1 - τ) ^ (-γ) * L ^ (-γ) * (q⁻¹) ^ i + B) ≤
        c₁ * (A * L ^ (-γ)) + c₂ * B := fun k ↦ by
    have hg : ∀ x : ℝ, 0 ≤ x → x < 1 → ∑ i ∈ Finset.range k, x ^ i ≤ 1 / (1 - x) := fun x h0 h1 ↦ by
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) h0 h1
      rwa [← Finset.range_eq_Ico, pow_zero] at this
    have e : ∑ i ∈ Finset.range k, ϑ ^ i * (A * (1 - τ) ^ (-γ) * L ^ (-γ) * (q⁻¹) ^ i + B) =
        A * (1 - τ) ^ (-γ) * L ^ (-γ) * ∑ i ∈ Finset.range k, (ϑ / q) ^ i +
          B * ∑ i ∈ Finset.range k, ϑ ^ i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow, div_eq_mul_inv, inv_pow]; ring
    have h1 := hg _ (by positivity) hϑq
    have h2 := hg _ hϑ0 hϑ1
    rw [e]
    have hA' : 0 ≤ A * (1 - τ) ^ (-γ) * L ^ (-γ) := by
      have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 1 - τ) (-γ); positivity
    calc _ ≤ A * (1 - τ) ^ (-γ) * L ^ (-γ) * (1 / (1 - ϑ / q)) + B * (1 / (1 - ϑ)) := by gcongr
      _ = _ := by simp only [c₁, c₂]; ring
  -- let `k → ∞`: `ϑᵏ f(t_k) ≤ ϑᵏ M → 0`
  have hbound : ∀ k, f ρ₀ ≤ ϑ ^ k * M + (c₁ * (A * L ^ (-γ)) + c₂ * B) := fun k ↦ by
    have h0 : t 0 = ρ₀ := by simp [ht]
    have := hunroll k
    rw [h0] at this
    have hfk : f (t k) ≤ M := hM ⟨t k, hti k, rfl⟩
    nlinarith [pow_nonneg hϑ0 k, hsum k]
  have hlim : Tendsto (fun k : ℕ ↦ ϑ ^ k * M + (c₁ * (A * L ^ (-γ)) + c₂ * B)) atTop
      (𝓝 (0 * M + (c₁ * (A * L ^ (-γ)) + c₂ * B))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hϑ0 hϑ1).mul_const M).add_const _
  have hfin := ge_of_tendsto' hlim hbound
  have hAL : 0 ≤ A * L ^ (-γ) := mul_nonneg hA (Real.rpow_nonneg hL0.le _)
  nlinarith

end EllipticRegularity
