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
* `le_rpow_of_forall_pow` — **power bound from geometric scales**: bounds at the scales `θ^k`;
* `exists_nested_bounds` — **iterating the improvement of two-sided bounds**.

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

/-- **From geometric levels to all levels.** If `φ ≤ A` and `φ(t) ≤ C rᵏ A` for `t ≥ Mᵏ`, where
`r < 1 < M`, then `φ(t) ≤ (C/r) t^{−ε} A` with `M^{−ε} = r`. -/
theorem exists_le_rpow_neg_of_pow_le {M r C : ℝ} (hM : 1 < M) (hr : 0 < r) (hr1 : r < 1)
    (hC : 1 ≤ C) : ∃ ε : ℝ, 0 < ε ∧ ∀ (φ : ℝ → ENNReal) (A : ENNReal), (∀ t, φ t ≤ A) →
      (∀ (k : ℕ) t, M ^ k ≤ t → φ t ≤ ENNReal.ofReal (C * r ^ k) * A) →
      ∀ t, 0 < t → φ t ≤ ENNReal.ofReal (C / r * t ^ (-ε)) * A := by
  have hε : Real.logb M r < 0 := Real.logb_neg hM hr hr1
  refine ⟨-Real.logb M r, by linarith, fun φ A hA h t ht ↦ ?_⟩
  rw [neg_neg]
  rcases le_or_gt t 1 with ht1 | ht1
  · refine (hA t).trans (le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.2 ?_))
    exact one_le_mul_of_one_le_of_one_le ((one_le_div hr).2 (hr1.le.trans hC))
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 hε.le)
  · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ht1.le hM
    refine (h k t hk1).trans ?_
    gcongr ENNReal.ofReal ?_ * A
    calc C * r ^ k = C / r * r ^ (k + 1) := by rw [pow_succ]; field_simp
      _ = C / r * (M ^ (k + 1)) ^ Real.logb M r := by
        rw [← Real.rpow_pow_comm (by linarith), Real.rpow_logb (by linarith) hM.ne' hr]
      _ ≤ _ := by gcongr C / r * ?_; exact Real.rpow_le_rpow_of_nonpos ht hk2.le hε.le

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
  set b : ℝ := 2 ^ (γ + β) with hb_def
  have hb : 1 < b := Real.one_lt_rpow one_lt_two (by linarith)
  obtain ⟨δ, hδ, hconv⟩ := DeGiorgi.exists_delta_tendsto_zero one_pos hb hε
  set A : ℝ := C * 4 ^ γ * 2 ^ β * (δ ^ ε)⁻¹ with hA_def
  have hA : 0 < A := by positivity
  refine ⟨A ^ (1 / β), by positivity, fun U k₀ R d hR hd hU0 hUk hUρ hrec hd' ↦ ?_⟩
  -- levels `k_n = k₀ + d (1 − 2⁻ⁿ)`, radii `ρ_n = (R/2)(1 + 2⁻ⁿ)`, and `Y_n = U(k_n, ρ_n)`
  set t : ℕ → ℝ := fun n ↦ (1 / 2) ^ n with ht
  have ht0 (n) : 0 < t n := by positivity
  have ht1 (n) : t n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht2 (n) : t (n + 1) = t n / 2 := by simp only [ht]; ring
  set Y : ℕ → ℝ := fun n ↦ U (k₀ + d * (1 - t n)) (R / 2 * (1 + t n)) with hY
  have hle (n) : U (k₀ + d) (R / 2) ≤ Y n :=
    (hUρ _ (by nlinarith [ht0 n])).trans (hUk _ (by nlinarith [ht0 n]))
  have hY0 : Y 0 = U k₀ R := by simp [hY, ht]; ring_nf
  refine le_antisymm ?_ (hU0 _ _)
  rcases (hU0 k₀ R).eq_or_lt with h0 | hpos
  · exact (hle 0).trans (hY0.trans h0.symm).le
  set U₀ := U k₀ R
  have hdβ : A * R ^ (-γ) * U₀ ^ ε ≤ d ^ β := by
    convert Real.rpow_le_rpow (by positivity) hd' hβ.le using 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA.le,
      ← Real.rpow_mul hR.le, ← Real.rpow_mul hpos.le, div_mul_cancel₀ _ hβ.ne',
      div_mul_cancel₀ _ hβ.ne', div_mul_cancel₀ _ hβ.ne', Real.rpow_one]
  -- the normalized sequence `δ Y_n / U₀` satisfies the recurrence with the constant `1`
  have hlim := hconv (fun n ↦ δ / U₀ * Y n) (fun n ↦ mul_nonneg (by positivity) (hU0 _ _))
    (fun n ↦ ?_) (by rw [hY0, div_mul_cancel₀ _ hpos.ne'])
  · refine ge_of_tendsto' (by simpa using hlim.const_mul (U₀ / δ)) fun n ↦ (hle n).trans_eq ?_
    field_simp
  have h := hrec (k₀ + d * (1 - t n)) (k₀ + d * (1 - t (n + 1))) (R / 2 * (1 + t (n + 1)))
    (R / 2 * (1 + t n)) (by nlinarith [ht1 n]) (by nlinarith [ht0 n, ht2 n])
    (by nlinarith [ht0 (n + 1)]) (by nlinarith [ht0 (n + 1)]) (by nlinarith [ht0 n, ht2 n])
    (by nlinarith [ht1 n])
  rw [show R / 2 * (1 + t n) - R / 2 * (1 + t (n + 1)) = R * t n / 4 by rw [ht2]; ring,
    show k₀ + d * (1 - t (n + 1)) - (k₀ + d * (1 - t n)) = d * t n / 2 by rw [ht2]; ring] at h
  have hbn : (t n) ^ (-γ) * (t n) ^ (-β) = b ^ n := by
    rw [← Real.rpow_add (ht0 n), hb_def, ht, ← Real.rpow_pow_comm (by norm_num), one_div,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    ring_nf
  have hc : C * (R * t n / 4) ^ (-γ) * (d * t n / 2) ^ (-β) ≤ b ^ n * (δ / U₀) ^ ε := by
    have : 0 < t n := ht0 n
    rw [Real.div_rpow (by positivity) (by norm_num), Real.div_rpow (by positivity) (by norm_num),
      Real.mul_rpow hR.le this.le, Real.mul_rpow hd.le this.le, Real.div_rpow hδ.le hpos.le, ← hbn,
      Real.rpow_neg (x := 4) (by norm_num), Real.rpow_neg (x := 2) (by norm_num),
      Real.rpow_neg hd.le, div_inv_eq_mul, div_inv_eq_mul]
    calc _ = A * R ^ (-γ) * U₀ ^ ε *
          ((d ^ β)⁻¹ * (t n ^ (-γ) * t n ^ (-β)) * (δ ^ ε / U₀ ^ ε)) := by
          rw [hA_def]; field_simp
      _ ≤ d ^ β * ((d ^ β)⁻¹ * (t n ^ (-γ) * t n ^ (-β)) * (δ ^ ε / U₀ ^ ε)) := by gcongr
      _ = _ := by field_simp
  calc δ / U₀ * Y (n + 1) ≤ δ / U₀ * (b ^ n * (δ / U₀) ^ ε * Y n ^ (1 + ε)) := by
        gcongr
        exact h.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (hU0 _ _) _))
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (hU0 _ _), Real.rpow_add (div_pos hδ hpos) 1 ε,
          Real.rpow_one]
        ring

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
  set lam := max (θ ^ β) ((1 + η) / 2)
  have hl1 : lam < 1 := max_lt (Real.rpow_lt_one hθ0.le hθ1 hβ) (by linarith)
  have hηl : η < lam := lt_max_of_lt_right (by linarith)
  have hl0 : 0 < lam := hη0.trans_lt hηl
  set c := (lam - η)⁻¹
  have hc1 : 1 ≤ c := (one_le_inv₀ (by linarith)).2 (by linarith)
  have hα0 : 0 < Real.logb θ lam := Real.logb_pos_of_base_lt_one hθ0 hθ1 hl0 hl1
  have hα : θ ^ Real.logb θ lam = lam := Real.rpow_logb hθ0 hθ1.ne hl0
  refine ⟨Real.logb θ lam, c / lam, hα0, by positivity,
    fun ω R K hR hK hω0 hmono hdec r hr hrR ↦ ?_⟩
  have hωR := hω0 R hR le_rfl
  have h := le_rpow_of_forall_pow (C := c * (ω R + K * R ^ β)) (F := ω r) hθ0 hθ1 hα0
    (by positivity) (by positivity) ((div_le_one hR).2 hrR) fun k hk ↦ ?_
  · rw [hα] at h
    exact h.trans_eq (by ring)
  rw [← Real.rpow_pow_comm hθ0.le, hα]
  calc ω r ≤ ω (θ ^ k * R) := hmono ⟨hr, hrR⟩ ⟨by positivity,
        mul_le_of_le_one_left hR.le (pow_le_one₀ hθ0.le hθ1.le)⟩ ((div_le_iff₀ hR).1 hk)
    _ ≤ lam ^ k * (ω R + c * K * R ^ β) := le_pow_mul_of_le_mul_add hθ0 hθ1 hη0 hηl.le
        (le_max_left _ _) (inv_mul_cancel₀ (by linarith)) hR hK hωR hdec k
    _ ≤ lam ^ k * (c * ω R + c * K * R ^ β) := by
        gcongr
        exact le_mul_of_one_le_left hωR hc1
    _ = _ := by ring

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
  have hosc {c : ℝ} {s : Set X} (h : ∀ x ∈ s, ∀ y ∈ s, u x - u y ≤ c) :
      ∀ a ∈ u '' s, ∀ b ∈ u '' s, dist a b ≤ c := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact abs_sub_le_iff.2 ⟨h x hx y hy, h y hy x hx⟩
  have hb (s) (hs : s ∈ Set.Ioc 0 R) : Bornology.IsBounded (u '' Q s) :=
    (Metric.isBounded_iff.2 ⟨N, hosc hN⟩).subset (Set.image_mono (hQ hs hRR hs.2))
  have h1 := hiter (fun s ↦ Metric.diam (u '' Q s)) R K hR hK (fun _ _ _ ↦ Metric.diam_nonneg)
    (fun s hs t ht hst ↦ Metric.diam_mono (Set.image_mono (hQ hs ht hst)) (hb t ht))
    (fun s hs hsR ↦ ?_) r hr.1 hr.2
  · have hrR : 0 ≤ r / R := div_nonneg hr.1.le hR.le
    obtain ⟨x₀, hx₀⟩ := hne R hRR
    calc u x - u y ≤ Metric.diam (u '' Q r) :=
          (le_abs_self _).trans (Metric.dist_le_diam_of_mem (hb r hr) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
      _ ≤ _ := h1
      _ ≤ _ := by
        gcongr
        exact Metric.diam_le_of_forall_dist_le (by simpa using hN x₀ hx₀ x₀ hx₀) (hosc hN)
  · have hbs := hb s ⟨hs, hsR⟩
    refine Metric.diam_le_of_forall_dist_le
      (add_nonneg (mul_nonneg hη0 Metric.diam_nonneg) (by positivity)) (hosc ?_)
    rw [Real.diam_eq hbs]
    exact hdec s ⟨hs, hsR⟩ _ _ fun q hq ↦
      ⟨csInf_le hbs.bddBelow ⟨q, hq, rfl⟩, le_csSup hbs.bddAbove ⟨q, hq, rfl⟩⟩

/-- **Oscillation decay gives a Hölder estimate for two points.** Let `|u| ≤ M` on `Q R`, and let
the oscillation of `u` decay on the increasing family `Q r`, `0 < r ≤ R`, as in
`exists_sub_le_rpow_of_oscillation_decay`. If `x ∈ Q r` for all `r` and `y ∈ Q r` for `r > D`, then
`|u x - u y| ≤ C (D / R)^α (M + K R^β)`. -/
theorem exists_abs_sub_le_rpow_of_oscillation_decay {θ η β : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hβ : 0 < β) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ {X : Type*} (u : X → ℝ) (Q : ℝ → Set X) (R K M D : ℝ) (x y : X),
      0 < R → 0 ≤ K → 0 ≤ D → MonotoneOn Q (Set.Ioc 0 R) → (∀ z ∈ Q R, |u z| ≤ M) → |u y| ≤ M →
      (∀ r ∈ Set.Ioc 0 R, x ∈ Q r) → (∀ r ∈ Set.Ioc 0 R, D < r → y ∈ Q r) →
      (∀ r ∈ Set.Ioc 0 R, ∀ a b : ℝ, (∀ x ∈ Q r, a ≤ u x ∧ u x ≤ b) →
        ∀ x ∈ Q (θ * r), ∀ y ∈ Q (θ * r), u x - u y ≤ η * (b - a) + K * r ^ β) →
      |u x - u y| ≤ C * (D / R) ^ α * (M + K * R ^ β) := by
  obtain ⟨α, C, hα, hC, hiter⟩ := exists_sub_le_rpow_of_oscillation_decay hθ0 hθ1 hη0 hη1 hβ
  refine ⟨α, 2 * (C + 1), hα, by positivity,
    fun {X} u Q R K M D x y hR hK hD hQ hM hy hxQ hyQ hdec ↦ ?_⟩
  have hx := hM x (hxQ R ⟨hR, le_rfl⟩)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hy
  have hKR : 0 ≤ K * R ^ β := by positivity
  rcases le_or_gt R D with h | h
  · have h1 : 1 ≤ (D / R) ^ α := Real.one_le_rpow ((one_le_div hR).2 h) hα.le
    calc |u x - u y| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
      _ ≤ 2 * (C + 1) * 1 * (M + K * R ^ β) := by nlinarith [mul_nonneg hC.le hM0]
      _ ≤ _ := by gcongr
  · have hc : Continuous fun r ↦ C * (r / R) ^ α * (2 * M + K * R ^ β) := by
      fun_prop (disch := positivity)
    have h1 : |u x - u y| ≤ C * (D / R) ^ α * (2 * M + K * R ^ β) := by
      refine ge_of_tendsto ((hc.tendsto D).mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioc_mem_nhdsGT h) fun r hr ↦ ?_)
      have hr' : r ∈ Set.Ioc 0 R := ⟨hD.trans_lt hr.1, hr.2⟩
      have h2 := hiter u Q R K (2 * M) hR hK hQ (fun r hr ↦ ⟨x, hxQ r hr⟩)
        (fun z hz w hw ↦ by linarith [abs_le.1 (hM z hz), abs_le.1 (hM w hw)]) hdec r hr'
      exact abs_sub_le_iff.2 ⟨h2 x (hxQ r hr') y (hyQ r hr' hr.1),
        h2 y (hyQ r hr' hr.1) x (hxQ r hr')⟩
    refine h1.trans ?_
    have h2 : 0 ≤ (D / R) ^ α := by positivity
    calc _ ≤ (C + 1) * (D / R) ^ α * (2 * (M + K * R ^ β)) := by gcongr <;> linarith
      _ = _ := by ring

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
  -- the ratio `τ = q^{1/γ}` with `q = (1+ϑ)/2 ∈ (ϑ, 1)`, so that `ϑ τ^{-γ} = ϑ/q < 1`
  set q := (1 + ϑ) / 2 with hq
  have hq0 : 0 < q := by positivity
  have hϑq : 0 < 1 - ϑ / q := sub_pos.2 ((div_lt_one hq0).2 (by linarith))
  set τ := q ^ γ⁻¹
  have hτ0 : 0 < τ := by positivity
  have hτ1 : 0 < 1 - τ := sub_pos.2 (Real.rpow_lt_one hq0.le (by linarith) (by positivity))
  have hτγ : τ ^ γ = q := Real.rpow_inv_rpow hq0.le hγ.ne'
  set D := (1 - τ) ^ (-γ) + 1
  have hD0 : 0 < (1 - τ) ^ (-γ) := by positivity
  refine ⟨D / (1 - ϑ / q), by positivity, ?_⟩
  rintro f ρ₀ R₀ A B hρR hA hB hf0 ⟨M, hM⟩ hrec
  have hL : 0 < R₀ - ρ₀ := sub_pos.2 hρR
  -- the supremum of `f` with the weight `(R₀ − s)^γ`
  set w : ℝ → ℝ := fun s ↦ (R₀ - s) ^ γ * f s with hw
  have hmono {s} (hs : s ∈ Set.Ico ρ₀ R₀) : (R₀ - s) ^ γ ≤ (R₀ - ρ₀) ^ γ :=
    Real.rpow_le_rpow (sub_pos.2 hs.2).le (by linarith [hs.1]) hγ.le
  have hbdd : BddAbove (w '' Set.Ico ρ₀ R₀) := ⟨(R₀ - ρ₀) ^ γ * M, by
    rintro _ ⟨s, hs, rfl⟩
    exact mul_le_mul (hmono hs) (hM ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩)
      (hf0 s (Set.Ico_subset_Icc_self hs)) (by positivity)⟩
  have hρ₀ := Set.mem_image_of_mem w (Set.left_mem_Ico.2 hρR)
  set Φ := sSup (w '' Set.Ico ρ₀ R₀)
  have hΦ : Φ ≤ ϑ / q * Φ + D * (A + B * (R₀ - ρ₀) ^ γ) := by
    refine csSup_le ⟨_, hρ₀⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hd : 0 < R₀ - s := sub_pos.2 hs.2
    have h1 := hrec s (R₀ - τ * (R₀ - s)) hs.1 (by nlinarith) (by nlinarith)
    have h2 : w (R₀ - τ * (R₀ - s)) ≤ Φ :=
      le_csSup hbdd ⟨_, ⟨by nlinarith [hs.1], by nlinarith⟩, rfl⟩
    simp only [hw, sub_sub_cancel, Real.mul_rpow hτ0.le hd.le, hτγ] at h2
    rw [show R₀ - τ * (R₀ - s) - s = (1 - τ) * (R₀ - s) by ring, Real.mul_rpow hτ1.le hd.le,
      Real.rpow_neg hd.le] at h1
    have h3 : 0 ≤ (R₀ - ρ₀) ^ γ := by positivity
    calc w s ≤ (R₀ - s) ^ γ * (ϑ * f (R₀ - τ * (R₀ - s)) +
            A * ((1 - τ) ^ (-γ) * ((R₀ - s) ^ γ)⁻¹) + B) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ϑ / q * (q * (R₀ - s) ^ γ * f (R₀ - τ * (R₀ - s))) + (1 - τ) ^ (-γ) * A +
            B * (R₀ - s) ^ γ := by field_simp
      _ ≤ ϑ / q * Φ + (1 - τ) ^ (-γ) * A + B * (R₀ - ρ₀) ^ γ :=
          add_le_add (by gcongr) (mul_le_mul_of_nonneg_left (hmono hs) hB)
      _ ≤ _ := by nlinarith [mul_nonneg hD0.le (mul_nonneg hB h3)]
  have h1 : (R₀ - ρ₀) ^ γ * f ρ₀ ≤ D * (A + B * (R₀ - ρ₀) ^ γ) / (1 - ϑ / q) :=
    (le_csSup hbdd hρ₀).trans ((le_div_iff₀ hϑq).2 (by linarith))
  rw [Real.rpow_neg hL.le]
  refine le_of_mul_le_mul_left (h1.trans_eq ?_) (by positivity : 0 < (R₀ - ρ₀) ^ γ)
  field_simp

/-- **Absorption for bounds**: let `P σ m` state that `m` is an upper bound at the radius `σ`. If a
bound `m` at the radius `σ'` gives the bound `ϑ m + A (σ' − σ)^{−γ} + B` at the smaller radius `σ`,
then `C (A (R₀ − ρ₀)^{−γ} + B)` is a bound at the radius `ρ₀`. This is `le_of_le_mul_add` for the
least bounds. -/
theorem exists_bound_of_absorption {ϑ γ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℝ → ℝ → Prop) (ρ₀ R₀ A B M : ℝ), ρ₀ < R₀ → 0 ≤ A → 0 ≤ B → 0 ≤ M →
      (∀ σ ∈ Set.Icc ρ₀ R₀, P σ M) → (∀ σ m, (∀ η, 0 < η → ∃ m' ≤ m + η, P σ m') → P σ m) →
      (∀ σ σ', ρ₀ ≤ σ → σ < σ' → σ' ≤ R₀ → ∀ m, 0 ≤ m → P σ' m →
        P σ (ϑ * m + A * (σ' - σ) ^ (-γ) + B)) → P ρ₀ (C * (A * (R₀ - ρ₀) ^ (-γ) + B)) := by
  obtain ⟨C, hC, h⟩ := le_of_le_mul_add hϑ0 hϑ1 hγ
  refine ⟨C, hC, fun P ρ₀ R₀ A B M hρ hA hB hM0 hM hcl hrec ↦ ?_⟩
  set S : ℝ → Set ℝ := fun σ ↦ {m | 0 ≤ m ∧ P σ m}
  have hS (σ : ℝ) : BddBelow (S σ) := ⟨0, fun m hm ↦ hm.1⟩
  have hinf : ∀ σ ∈ Set.Icc ρ₀ R₀, 0 ≤ sInf (S σ) ∧ P σ (sInf (S σ)) := fun σ hσ ↦
    ⟨Real.sInf_nonneg fun m hm ↦ hm.1, hcl _ _ fun η hη ↦ by
      obtain ⟨m, hm, hmη⟩ := exists_lt_of_csInf_lt (s := S σ) ⟨M, hM0, hM σ hσ⟩
        (lt_add_of_pos_right _ hη)
      exact ⟨m, hmη.le, hm.2⟩⟩
  have hfin := h (fun σ ↦ sInf (S σ)) ρ₀ R₀ A B hρ hA hB (fun σ hσ ↦ (hinf σ hσ).1)
    ⟨M, by rintro _ ⟨σ, hσ, rfl⟩; exact csInf_le (hS σ) ⟨hM0, hM σ hσ⟩⟩ fun σ σ' h1 h2 h3 ↦ by
      obtain ⟨h4, h5⟩ := hinf σ' ⟨h1.trans h2.le, h3⟩
      have := sub_pos.2 h2
      exact csInf_le (hS σ) ⟨by positivity, hrec σ σ' h1 h2 h3 _ h4 h5⟩
  exact hcl _ _ fun η hη ↦ ⟨_, by linarith, (hinf ρ₀ (Set.left_mem_Icc.2 hρ.le)).2⟩

/-- Young's inequality in the form `C M^{1−l} X^l ≤ M/2 + b X`. -/
theorem exists_mul_rpow_mul_rpow_le {C l : ℝ} (hC : 0 < C) (hl : 0 < l) (hl1 : l < 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ M X : ℝ, 0 ≤ M → 0 ≤ X →
      C * (M ^ (1 - l) * X ^ l) ≤ 1 / 2 * M + b * X := by
  have h2 : (0 : ℝ) < 2 ^ (1 - l) := by positivity
  refine ⟨(C * 2 ^ (1 - l)) ^ l⁻¹, by positivity, fun M X hM hX ↦ ?_⟩
  set b := (C * 2 ^ (1 - l)) ^ l⁻¹
  have hb : b ^ l = C * 2 ^ (1 - l) := Real.rpow_inv_rpow (by positivity) hl.ne'
  have hX' : 0 ≤ b * X := by positivity
  calc C * (M ^ (1 - l) * X ^ l) = (M / 2) ^ (1 - l) * (b * X) ^ l := by
        rw [Real.div_rpow hM zero_le_two, Real.mul_rpow (by positivity) hX, hb]
        field_simp
    _ ≤ (1 - l) * (M / 2) + l * (b * X) := Real.geom_mean_le_arith_mean2_weighted
        (by linarith) hl.le (by positivity) hX' (by ring)
    _ ≤ _ := by
        linarith [mul_nonneg hl.le hM, mul_nonneg (sub_nonneg.2 hl1.le) hX']

/-- Extending monotone sequences after the index `k`. -/
theorem extend_seq {m M : ℕ → ℝ} (hm : Monotone m) (hM : Antitone M) {k : ℕ} {a b : ℝ}
    (ha : m k ≤ a) (hb : b ≤ M k) :
    Monotone (fun i ↦ if i ≤ k then m i else a) ∧ Antitone
        (fun i ↦ if i ≤ k then M i else b) := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> dsimp only <;> split_ifs with h1 h2 h2
  · exact hm hij
  · exact (hm h1).trans ha
  · exact absurd (hij.trans h2) h1
  · exact le_rfl
  · exact hM hij
  · exact absurd (hij.trans ‹_›) ‹_›
  · exact hb.trans (hM ‹_›)
  · exact le_rfl

/-- **Iterating the improvement of two-sided bounds.** Let `a₀ ≤ b₀` have property `P 0`, and
suppose that bounds `m i`, `M i` with `P i` for `i ≤ n`, increasing and decreasing in `i`, always
admit better bounds `a`, `b` with `P (n + 1)`. Then there are such sequences of every length. -/
theorem exists_nested_bounds {P : ℕ → ℝ → ℝ → Prop} {a₀ b₀ : ℝ} (h0 : P 0 a₀ b₀)
    (hstep : ∀ (n : ℕ) (m M : ℕ → ℝ), Monotone m → Antitone M → m 0 = a₀ → M 0 = b₀ →
      (∀ i ≤ n, P i (m i) (M i)) → ∃ a b, m n ≤ a ∧ b ≤ M n ∧ P (n + 1) a b) (n : ℕ) :
    ∃ m M : ℕ → ℝ, Monotone m ∧ Antitone M ∧ m 0 = a₀ ∧ M 0 = b₀ ∧ ∀ i ≤ n, P i (m i) (M i) := by
  induction n with
  | zero =>
    exact ⟨fun _ ↦ a₀, fun _ ↦ b₀, monotone_const, antitone_const, rfl, rfl, fun i hi ↦
      Nat.le_zero.1 hi ▸ h0⟩
  | succ n ih =>
    obtain ⟨m, M, hm, hM, hm0, hM0, h⟩ := ih
    obtain ⟨a, b, ha, hb, hab⟩ := hstep n m M hm hM hm0 hM0 h
    obtain ⟨h1, h2⟩ := extend_seq hm hM ha hb
    refine ⟨_, _, h1, h2, by simpa using hm0, by simpa using hM0, fun i hi ↦ ?_⟩
    rcases Nat.le_or_eq_of_le_succ hi with hin | rfl
    · simpa [hin] using h i hin
    · simpa using hab

end EllipticRegularity
