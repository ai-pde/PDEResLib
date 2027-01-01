import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.Tail

/-!
# The barrier function

Caffarelli–Silvestre (CPAM 2009), Lemma 8.1 and Corollaries 8.2–8.3 (the paper's §8): for
`σ₀ ∈ (0, 2)` and a radius `ρ₁ ∈ (0, 1/2)`, a continuous `Φ ≥ 0`, vanishing outside `B_1`, `C²` in
`B_1`, with `Φ ≥ 2` on `B_{1/2}`, `𝓜⁻_σ Φ ≥ −C` in `B_1` and `𝓜⁻_σ Φ ≥ 0` in `B_1 ∖ B_{ρ₁}`,
uniformly in `σ ∈ [σ₀, 2)` (`exists_barrier`).

The profile is the smooth `f(z) = (|z|² + ε)^{−q}` (`barrierFn`), `q ∈ ℕ`. `barrier_key`: for `q`
large and `ε` small, `𝓜⁻ f(e) ≥ 0` at unit vectors, uniformly in `σ`:

* near `y = 0`, `(a + b)^{−q} + (a − b)^{−q} ≥ a^{−q}(2 + q(q − 1)(b/a)²)`
  (`inv_pow_add_inv_pow_ge`) and the symmetry `∫_{B_r} ⟪e, y⟫² K = (1/d) ∫_{B_r} |y|² K`
  (`integral_inner_sq_kernel`, by reflections) give a contribution `≳ q r^{2−σ}`, dominant as
  `σ → 2`;
* near `y = −e`, the singularity of `f` (non-integrable as `ε → 0` since `2q ≥ d`,
  `integral_barrierFn_ge`) gives `≳ (2 − σ) ∫_{B_{1/2}} f`, dominant for `σ` away from `2`;
* elsewhere `δ ≥ −2 f(e)`.

Scaling (`barrierFn_smul`) extends positivity to `|x| ≥ 1`, and `Φ = c (f(x/ρ₁) − f(e/ρ₁))⁺`.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009), §8.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Elementary inequalities -/

/-- `(1 + u)^q + (1 − u)^q ≥ 2 + q(q − 1) u²` (and `u((1 + u)^q − (1 − u)^q) ≥ 2q u²`). -/
theorem sum_pow_ge (q : ℕ) (u : ℝ) :
    2 + q * (q - 1) * u ^ 2 ≤ (1 + u) ^ q + (1 - u) ^ q ∧
      2 * q * u ^ 2 ≤ u * ((1 + u) ^ q - (1 - u) ^ q) := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    obtain ⟨h1, h2⟩ := ih
    have hS : (1 + u) ^ (q + 1) + (1 - u) ^ (q + 1) =
        (1 + u) ^ q + (1 - u) ^ q + u * ((1 + u) ^ q - (1 - u) ^ q) := by ring
    have hD : u * ((1 + u) ^ (q + 1) - (1 - u) ^ (q + 1)) =
        u * ((1 + u) ^ q - (1 - u) ^ q) + u ^ 2 * ((1 + u) ^ q + (1 - u) ^ q) := by ring
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have h3 : 2 ≤ (1 + u) ^ q + (1 - u) ^ q := by
      have : 0 ≤ (q : ℝ) * (q - 1) * u ^ 2 ∨ q = 0 := by
        rcases Nat.eq_zero_or_pos q with h | h
        · exact Or.inr h
        · left; have : (1 : ℝ) ≤ q := by exact_mod_cast h
          positivity
      rcases this with h | h
      · linarith
      · subst h; norm_num
    push_cast
    constructor
    · rw [hS]; nlinarith
    · rw [hD]; nlinarith

/-- `(A + b)^{−q} + (A − b)^{−q} ≥ A^{−q} (2 + q(q − 1)(b/A)²)` for `|b| < A`. -/
theorem inv_pow_add_inv_pow_ge (q : ℕ) {A b : ℝ} (hA : 0 < A) (hb : |b| < A) :
    ((A ^ q)⁻¹) * (2 + q * (q - 1) * (b / A) ^ 2) ≤ ((A + b) ^ q)⁻¹ + ((A - b) ^ q)⁻¹ := by
  set u := b / A with hu
  have hu1 : |u| < 1 := by rw [hu, abs_div, abs_of_pos hA, div_lt_one hA]; exact hb
  have h1 : 0 < 1 + u := by linarith [neg_abs_le u]
  have h2 : 0 < 1 - u := by linarith [le_abs_self u]
  have hAb : A + b = A * (1 + u) := by rw [hu]; field_simp
  have hAb' : A - b = A * (1 - u) := by rw [hu]; field_simp
  rw [hAb, hAb', mul_pow, mul_pow, mul_inv, mul_inv, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have key := (sum_pow_ge q u).1
  have hprod : ((1 + u) ^ q)⁻¹ + ((1 - u) ^ q)⁻¹ =
      ((1 + u) ^ q + (1 - u) ^ q) / ((1 - u ^ 2) ^ q) := by
    rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by ring, mul_pow]
    field_simp
    ring
  have hu2 : u ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one u).2 hu1
  have hpos2 : 0 < 1 - u ^ 2 := by linarith
  rw [hprod, le_div_iff₀ (pow_pos hpos2 q)]
  have hle : (1 - u ^ 2) ^ q ≤ 1 := pow_le_one₀ hpos2.le (by nlinarith)
  have hpos : 0 ≤ (1 + u) ^ q + (1 - u) ^ q := by positivity
  calc (2 + q * (q - 1) * u ^ 2) * (1 - u ^ 2) ^ q ≤ ((1 + u) ^ q + (1 - u) ^ q) * 1 := by
        apply mul_le_mul key hle (by positivity) hpos
    _ = _ := mul_one _

/-- Bernoulli: `(A₀ + t)^{−q} ≥ A₀^{−q} (1 − q t/A₀)` for `t ≥ 0`. -/
theorem inv_pow_add_ge (q : ℕ) {A₀ t : ℝ} (hA₀ : 0 < A₀) (ht : 0 ≤ t) :
    (A₀ ^ q)⁻¹ * (1 - q * (t / A₀)) ≤ ((A₀ + t) ^ q)⁻¹ := by
  set s := t / A₀ with hs
  have hs0 : 0 ≤ s := by positivity
  have hA : A₀ + t = A₀ * (1 + s) := by rw [hs]; field_simp
  rw [hA, mul_pow, mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_or_gt 1 (q * s) with h | h
  · have : 1 - q * s ≤ 0 := by linarith
    exact this.trans (by positivity)
  · have h1 : 1 - s ≤ (1 + s)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; nlinarith
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simp
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hs1 : s ≤ 1 := by nlinarith
    rw [← inv_pow]
    calc 1 - q * s = 1 + q * (-s) := by ring
      _ ≤ (1 + -s) ^ q := one_add_mul_le_pow (by linarith) q
      _ = (1 - s) ^ q := by ring
      _ ≤ ((1 + s)⁻¹) ^ q := pow_le_pow_left₀ (by linarith) h1 q

/-! ### The profile `f(z) = (|z|² + ε)^{−q}` -/

/-- The profile `(|z|² + ε)^{−q}`. -/
def barrierFn (q : ℕ) (ε : ℝ) (z : E) : ℝ := ((‖z‖ ^ 2 + ε) ^ q)⁻¹

/-- `f ≥ 0`. -/
theorem barrierFn_nonneg {q : ℕ} {ε : ℝ} (hε : 0 < ε) (z : E) : 0 ≤ barrierFn q ε z := by
  unfold barrierFn; positivity

/-- `f ≤ ε^{−q}`. -/
theorem barrierFn_le {q : ℕ} {ε : ℝ} (hε : 0 < ε) (z : E) : barrierFn q ε z ≤ (ε ^ q)⁻¹ := by
  unfold barrierFn
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le (by nlinarith [sq_nonneg ‖z‖]) q)

/-- `f` is radially decreasing. -/
theorem barrierFn_anti {q : ℕ} {ε : ℝ} (hε : 0 < ε) {z w : E} (h : ‖z‖ ≤ ‖w‖) :
    barrierFn q ε w ≤ barrierFn q ε z := by
  unfold barrierFn
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (by nlinarith [norm_nonneg z]) q)

/-- `f` is smooth. -/
theorem contDiff_barrierFn (q : ℕ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (barrierFn (d := d) q ε) :=
  (((contDiff_norm_sq ℝ).add contDiff_const).pow q).inv fun z ↦ by positivity

/-- `f(x ± y) = (A ± b)^{−q}` with `A = |x|² + |y|² + ε`, `b = 2⟪x, y⟫`, and `|b| < A`. -/
theorem barrierFn_add_sub (q : ℕ) {ε : ℝ} (hε : 0 < ε) (x y : E) :
    barrierFn q ε (x + y) = (((‖x‖ ^ 2 + ε + ‖y‖ ^ 2) + 2 * ⟪x, y⟫) ^ q)⁻¹ ∧
      barrierFn q ε (x - y) = (((‖x‖ ^ 2 + ε + ‖y‖ ^ 2) - 2 * ⟪x, y⟫) ^ q)⁻¹ ∧
      |2 * ⟪x, y⟫| < ‖x‖ ^ 2 + ε + ‖y‖ ^ 2 := by
  refine ⟨by rw [barrierFn, norm_add_sq_real]; ring_nf,
    by rw [barrierFn, norm_sub_sq_real]; ring_nf,
    ?_⟩
  have h1 : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  rw [abs_mul, abs_two]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- **Global lower bound**: `δ(f, x, y) ≥ −2q ε^{−q−1} |y|²`. -/
theorem secondDiff_barrierFn_ge (q : ℕ) {ε : ℝ} (hε : 0 < ε) (x y : E) :
    -(2 * q * ((ε ^ q)⁻¹ * ε⁻¹) * ‖y‖ ^ 2) ≤ secondDiff (barrierFn q ε) x y := by
  obtain ⟨h1, h2, hb⟩ := barrierFn_add_sub q hε x y
  set A₀ := ‖x‖ ^ 2 + ε
  have hA₀ : ε ≤ A₀ := by simp only [A₀]; nlinarith [sq_nonneg ‖x‖]
  have hA₀p : 0 < A₀ := hε.trans_le hA₀
  set A := A₀ + ‖y‖ ^ 2
  have hA : 0 < A := by positivity
  have hpair := inv_pow_add_inv_pow_ge q hA hb
  have hq2 : (0 : ℝ) ≤ q * (q - 1) * (2 * ⟪x, y⟫ / A) ^ 2 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ q := by exact_mod_cast h
      positivity
  have hA2 : 2 * (A ^ q)⁻¹ ≤ ((A + 2 * ⟪x, y⟫) ^ q)⁻¹ + ((A - 2 * ⟪x, y⟫) ^ q)⁻¹ := by
    nlinarith [inv_pos.2 (pow_pos hA q)]
  have hbern := inv_pow_add_ge q hA₀p (sq_nonneg ‖y‖)
  have hfx : barrierFn q ε x = (A₀ ^ q)⁻¹ := rfl
  have hinvA₀ : (A₀ ^ q)⁻¹ ≤ (ε ^ q)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le hA₀ q)
  have hdiv : ‖y‖ ^ 2 / A₀ ≤ ε⁻¹ * ‖y‖ ^ 2 := by
    rw [div_eq_inv_mul]; gcongr
  simp only [secondDiff, h1, h2, hfx]
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h3 : (A₀ ^ q)⁻¹ * (q * (‖y‖ ^ 2 / A₀)) ≤ (ε ^ q)⁻¹ * (q * (ε⁻¹ * ‖y‖ ^ 2)) := by
    gcongr
  nlinarith

/-- **Lower bound at a unit vector**: for `ε ≤ 1` and `|y|² ≤ 1/(2(q+2))`,
`δ(f, e, y) ≥ (1+ε)^{−q} q ((q − 1)⟪e, y⟫²/2 − 2|y|²)`. -/
theorem secondDiff_barrierFn_unit (q : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {e : E}
    (he : ‖e‖ = 1) {y : E} (hy : ‖y‖ ^ 2 ≤ 1 / (2 * (q + 2))) :
    ((1 + ε) ^ q)⁻¹ * (q * ((q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * ‖y‖ ^ 2)) ≤
      secondDiff (barrierFn q ε) e y := by
  obtain ⟨h1, h2, hb⟩ := barrierFn_add_sub q hε e y
  rw [he, one_pow] at h1 h2 hb
  set A₀ := 1 + ε with hA₀_def
  have hA₀1 : 1 ≤ A₀ := by linarith
  have hA₀2 : A₀ ≤ 2 := by linarith
  have hA₀p : 0 < A₀ := by linarith
  set t := ‖y‖ ^ 2 with ht_def
  have ht : 0 ≤ t := sq_nonneg _
  set A := A₀ + t
  have hA : 0 < A := by positivity
  set b := 2 * ⟪e, y⟫
  have hpair := inv_pow_add_inv_pow_ge q hA hb
  have hfx : barrierFn q ε e = (A₀ ^ q)⁻¹ := by
    simp only [barrierFn, he, one_pow, hA₀_def]
  simp only [secondDiff, h1, h2, hfx]
  -- `A^{−q} ≥ A₀^{−q}(1 − q t)`
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hb1 := inv_pow_add_ge q hA₀p ht
  have hb1' : (A₀ ^ q)⁻¹ * (1 - q * t) ≤ (A ^ q)⁻¹ := by
    refine le_trans ?_ hb1
    gcongr
    · exact div_le_self ht hA₀1
  -- `A^{−q} (b/A)² ≥ A₀^{−q} b²/8`
  have hb2 := inv_pow_add_ge (q + 2) hA₀p ht
  have hqt : ((q + 2 : ℕ) : ℝ) * (t / A₀) ≤ 1 / 2 := by
    have h1 : t / A₀ ≤ t := div_le_self ht hA₀1
    have h2 : t * (2 * (q + 2)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hy
    push_cast
    nlinarith
  have hAq2 : (A₀ ^ q)⁻¹ / 8 ≤ (A ^ (q + 2))⁻¹ := by
    have : (A₀ ^ (q + 2))⁻¹ * (1 / 2) ≤ (A ^ (q + 2))⁻¹ :=
      le_trans (by gcongr; linarith) hb2
    refine le_trans ?_ this
    rw [pow_add, mul_inv]
    have hsq : (1 : ℝ) / 4 ≤ (A₀ ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
    have : 0 ≤ (A₀ ^ q)⁻¹ := by positivity
    nlinarith
  have hbA : (A ^ q)⁻¹ * (b / A) ^ 2 = b ^ 2 * (A ^ (q + 2))⁻¹ := by
    rw [pow_add]; field_simp
  have hqq : (0 : ℝ) ≤ q * (q - 1) := by
    rcases Nat.eq_zero_or_pos q with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ q := by exact_mod_cast h
      positivity
  have hmain : (A ^ q)⁻¹ * (2 + q * (q - 1) * (b / A) ^ 2) ≥
      2 * ((A₀ ^ q)⁻¹ * (1 - q * t)) + q * (q - 1) * (b ^ 2 * ((A₀ ^ q)⁻¹ / 8)) := by
    have e1 : (A ^ q)⁻¹ * (2 + q * (q - 1) * (b / A) ^ 2) =
        2 * (A ^ q)⁻¹ + q * (q - 1) * ((A ^ q)⁻¹ * (b / A) ^ 2) := by ring
    rw [e1, hbA]
    have : b ^ 2 * ((A₀ ^ q)⁻¹ / 8) ≤ b ^ 2 * (A ^ (q + 2))⁻¹ :=
      mul_le_mul_of_nonneg_left hAq2 (sq_nonneg b)
    nlinarith [mul_le_mul_of_nonneg_left this hqq]
  have hb2' : b ^ 2 = 4 * ⟪e, y⟫ ^ 2 := by simp only [b]; ring
  rw [hb2'] at hmain
  nlinarith

/-! ### The symmetric second moment -/

/-- Integrals of `⟪e, y⟫² |y|^{−d−σ}` over balls are invariant under linear isometries. -/
theorem integral_inner_sq_isometry (σ r : ℝ) (T : E ≃ₗᵢ[ℝ] E) (e : E) :
    ∫ y in ball (0 : E) r, ⟪T e, y⟫ ^ 2 * nlKernel d σ y =
      ∫ y in ball (0 : E) r, ⟪e, y⟫ ^ 2 * nlKernel d σ y := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding]
  congr 1
  funext z
  have hb : T z ∈ ball (0 : E) r ↔ z ∈ ball (0 : E) r := by
    simp only [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  by_cases hz : z ∈ ball (0 : E) r
  · rw [indicator_of_mem (hb.2 hz), indicator_of_mem hz, T.inner_map_map]
    simp [nlKernel]
  · rw [indicator_of_notMem (fun h ↦ hz (hb.1 h)), indicator_of_notMem hz]

/-- **Symmetry**: `∫_{B_r} ⟪e, y⟫² |y|^{−d−σ} dy = (1/d) ∫_{B_r} |y|² |y|^{−d−σ} dy` for
`|e| = 1`. -/
theorem integral_inner_sq_kernel (hd : 0 < d) {σ r : ℝ} (hσ : σ < 2) (hr : 0 < r) {e : E}
    (he : ‖e‖ = 1) :
    ∫ y in ball (0 : E) r, ⟪e, y⟫ ^ 2 * nlKernel d σ y =
      (1 / d) * ∫ y in ball (0 : E) r, ‖y‖ ^ 2 * nlKernel d σ y := by
  classical
  have hJ : ∀ i : Fin d, ∫ y in ball (0 : E) r, ⟪e, y⟫ ^ 2 * nlKernel d σ y =
      ∫ y in ball (0 : E) r, (y i) ^ 2 * nlKernel d σ y := fun i ↦ by
    have hn : ‖EuclideanSpace.single i (1 : ℝ)‖ = ‖e‖ := by rw [he]; simp
    have := integral_inner_sq_isometry σ r ((ℝ ∙ (EuclideanSpace.single i (1 : ℝ) - e))ᗮ.reflection)
      (EuclideanSpace.single i (1 : ℝ))
    rw [Submodule.reflection_sub hn] at this
    rw [this]
    congr 1; funext y
    rw [EuclideanSpace.inner_single_left]; simp
  have hint : ∀ i : Fin d, IntegrableOn (fun y : E ↦ (y i) ^ 2 * nlKernel d σ y) (ball 0 r) :=
    fun i ↦ (integrableOn_ball_kernel_sq hd hσ hr).mono' (by
      have : Continuous fun y : E ↦ (y i) ^ 2 := by fun_prop
      exact (this.aestronglyMeasurable.mul (measurable_nlKernel σ).aestronglyMeasurable).restrict)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (nlKernel_nonneg σ y)]
        refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ y)
        have := PiLp.norm_apply_le y i
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (y i), sq_abs (y i)])
  have hsum : ∫ y in ball (0 : E) r, ‖y‖ ^ 2 * nlKernel d σ y =
      ∑ i : Fin d, ∫ y in ball (0 : E) r, (y i) ^ 2 * nlKernel d σ y := by
    rw [← integral_finsetSum _ fun i _ ↦ hint i]
    congr 1; funext y
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  rw [hsum, Finset.sum_congr rfl fun i _ ↦ (hJ i).symm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-! ### The singular part -/

/-- **The singularity at the origin**: `∫_{B_{1/2}} (|z|² + ε)^{−q} dz ≥ K |B_1| / 2^{q+1}` if
`2q ≥ d` and `ε ≤ 4^{−K}`. -/
theorem integral_barrierFn_ge (hd : 0 < d) {q : ℕ} (hq : d ≤ 2 * q) {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (hεK : ε ≤ (1 / 4) ^ K) :
    IntegrableOn (barrierFn (d := d) q ε) (ball 0 (1 / 2)) ∧
    K * (volume.real (ball (0 : E) 1) / 2 ^ (q + 1)) ≤
      ∫ z in ball (0 : E) (1 / 2), barrierFn q ε z := by
  set ω := volume.real (ball (0 : E) 1)
  have hω : 0 < ω := volume_real_ball_pos d
  have hint : IntegrableOn (barrierFn (d := d) q ε) (ball 0 (1 / 2)) :=
    (integrableOn_const measure_ball_lt_top.ne (C := (ε ^ q)⁻¹)).mono'
      ((contDiff_barrierFn q hε).continuous.aestronglyMeasurable.restrict)
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (barrierFn_nonneg hε z)]; exact barrierFn_le hε z)
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z ↦ barrierFn_nonneg hε z)
    hint.aestronglyMeasurable]
  have hring : ∀ j < K, ENNReal.ofReal (ω / 2 ^ (q + 1)) ≤
      ∫⁻ z in dyRing d (1 / 2) j, ENNReal.ofReal (barrierFn q ε z) := by
    intro j hj
    set rj : ℝ := 1 / 2 / 2 ^ j
    have hrj : 0 < rj := by positivity
    have hrj1 : rj ≤ 1 := by
      simp only [rj]; rw [div_le_one (by positivity)]
      linarith [one_le_pow₀ (n := j) (by norm_num : (1 : ℝ) ≤ 2)]
    have hεr : ε ≤ rj ^ 2 := by
      have e : rj ^ 2 = (1 / 4) ^ (j + 1) := by
        simp only [rj]
        rw [div_div, ← pow_succ', one_div, inv_pow, ← pow_mul,
          show (1 : ℝ) / 4 = (2 ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul, mul_comm]
      rw [e]
      exact hεK.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
    set m : ℝ := ((2 * rj ^ 2) ^ q)⁻¹
    have hm : ∀ z ∈ dyRing d (1 / 2) j, m ≤ barrierFn q ε z := fun z hz ↦ by
      have hz1 : ‖z‖ < rj := hz.2
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ q)
      nlinarith [norm_nonneg z]
    have hvol := volume_dyRing_ge hd (by norm_num : (0 : ℝ) < 1 / 2) j (d := d)
    calc ENNReal.ofReal (ω / 2 ^ (q + 1)) ≤ ENNReal.ofReal m * ENNReal.ofReal (ω * rj ^ d / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : rj ^ (2 * q) ≤ rj ^ d := pow_le_pow_of_le_one hrj.le hrj1 hq
          simp only [m]
          rw [mul_pow, ← pow_mul, pow_succ]
          rw [show (2 : ℝ) ^ q * rj ^ (2 * q) = rj ^ (2 * q) * 2 ^ q by ring]
          have : 0 < rj ^ (2 * q) := by positivity
          rw [div_le_iff₀ (by positivity)]
          field_simp
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) q]
      _ ≤ ENNReal.ofReal m * volume (dyRing d (1 / 2) j) := by gcongr
      _ = ∫⁻ z in dyRing d (1 / 2) j, ENNReal.ofReal m := (setLIntegral_const _ _).symm
      _ ≤ _ := lintegral_mono_ae ((ae_restrict_iff' (measurableSet_dyRing _ _)).2
          (.of_forall fun z hz ↦ ENNReal.ofReal_le_ofReal (hm z hz)))
  have hsub : dyAnnulus d (1 / 2) K ⊆ ball (0 : E) (1 / 2) := fun z hz ↦ mem_ball_zero_iff.2 hz.2
  have hlow : ENNReal.ofReal (K * (ω / 2 ^ (q + 1))) ≤
      ∫⁻ z in ball (0 : E) (1 / 2), ENNReal.ofReal (barrierFn q ε z) := by
    refine le_trans ?_ (lintegral_mono_set hsub)
    rw [lintegral_dyAnnulus (by norm_num), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
    calc (K : ℝ≥0∞) * ENNReal.ofReal (ω / 2 ^ (q + 1)) =
          ∑ j ∈ Finset.range K, ENNReal.ofReal (ω / 2 ^ (q + 1)) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hring j (Finset.mem_range.1 hj)
  have hfin : ∫⁻ z in ball (0 : E) (1 / 2), ENNReal.ofReal (barrierFn q ε z) ≠ ⊤ :=
    (hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ barrierFn_nonneg hε z)).1
      hint.hasFiniteIntegral |>.ne
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hlow

/-! ### Positivity of `𝓜⁻ f` away from the origin (CS Lemma 8.1, Corollary 8.2) -/

/-- Arithmetic for `σ` near `2`: the second-order part dominates the far part. -/
theorem barrier_case_near {A q Lam D r σ σ₀ τ Rσ : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ Lam) (hD : 0 ≤ D)
    (hσ0 : 0 < σ) (hσ : σ₀ ≤ σ) (hσ₀ : 0 ≤ σ₀) (hr : 0 < r) (hr1 : r ≤ 1) (hq : 0 ≤ q)
    (hτ : τ = q * r ^ 4 * σ₀ / 2) (hsmall : 2 - σ ≤ τ) (hRσ : 0 ≤ Rσ) :
    2 * Lam * A * (2 - σ) * (D * Rσ / σ) ≤ A * q * Lam * (D * (r ^ 2 * Rσ)) := by
  have h3 : 2 * (2 - σ) / σ ≤ q * r ^ 2 := by
    rw [div_le_iff₀ hσ0]
    have h4 : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hr.le hr1 (by norm_num)
    have h5 : 2 * (2 - σ) ≤ q * r ^ 4 * σ₀ := by rw [hτ] at hsmall; linarith
    have h6 : q * r ^ 4 * σ₀ ≤ q * r ^ 2 * σ := by
      have := mul_le_mul h4 hσ hσ₀ (by positivity)
      nlinarith
    linarith
  have hpos : 0 ≤ Lam * A * (D * Rσ) := by positivity
  calc 2 * Lam * A * (2 - σ) * (D * Rσ / σ) = (2 * (2 - σ) / σ) * (Lam * A * (D * Rσ)) := by
        field_simp
    _ ≤ (q * r ^ 2) * (Lam * A * (D * Rσ)) := mul_le_mul_of_nonneg_right h3 hpos
    _ = A * q * Lam * (D * (r ^ 2 * Rσ)) := by ring

/-- Arithmetic for `σ` away from `2`: the singular part dominates the far part. -/
theorem barrier_case_far {A Lam D r σ σ₀ τ Rσ Y : ℝ} (hA1 : A ≤ 1) (hL : 0 ≤ Lam)
    (hD : 0 ≤ D) (hσ0 : 0 < σ) (hσ : σ₀ ≤ σ) (hσ₀ : 0 < σ₀) (hσ2 : σ < 2) (hr : 0 < r)
    (hRσ : Rσ ≤ (r ^ 2)⁻¹) (hRσ0 : 0 ≤ Rσ) (hlarge : τ ≤ 2 - σ)
    (hY : 4 * Lam * D / (σ₀ * r ^ 2) ≤ τ * Y) (hY0 : 0 ≤ Y) :
    2 * Lam * A * (2 - σ) * (D * Rσ / σ) ≤ (2 - σ) * Y := by
  have h2 : 2 - σ ≤ 2 := by linarith
  have h3 : 1 / σ ≤ 1 / σ₀ := one_div_le_one_div_of_le hσ₀ hσ
  calc 2 * Lam * A * (2 - σ) * (D * Rσ / σ) = 2 * Lam * A * (2 - σ) * D * Rσ * (1 / σ) := by ring
    _ ≤ 2 * Lam * 1 * 2 * D * (r ^ 2)⁻¹ * (1 / σ₀) := by
        gcongr
    _ = 4 * Lam * D / (σ₀ * r ^ 2) := by field_simp; ring
    _ ≤ τ * Y := hY
    _ ≤ (2 - σ) * Y := mul_le_mul_of_nonneg_right hlarge hY0

/-- Pointwise lower bound of `F` by the near part `P1`, the part `P2` around `-e` and the far part
`P3` (step in the proof of `barrier_key`). -/
private theorem barrier_key_step (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hL : 0 < Lam) {q : ℕ} (hq_def : q = ⌈6 * d * Lam / lam⌉₊ + d + 1) (hq0 : (1 : ℝ) ≤ q) {r : ℝ}
    (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hr2 : r ^ 2 ≤ 1 / (2 * (q + 2))) (σ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {e : E} (he : ‖e‖ = 1) {f : E → ℝ} {A : ℝ} (hA_def : A = ((1 + ε) ^ q)⁻¹)
    (hunit : ∀ y : E, ‖y‖ ^ 2 ≤ 1 / (2 * (q + 2)) → A * (q * ((q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * ‖y‖ ^
    2)) ≤ secondDiff f e y) {F : E → ℝ}
    (hF_def : F = fun y ↦ pucciMinusFn lam Lam (secondDiff f e y) * nlKernel d σ y) {P1 : E → ℝ}
    (hP1_def : P1 = fun y ↦ A * q * (lam * (q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * Lam * ‖y‖ ^ 2) * nlKernel
    d σ y) {P2 : E → ℝ} (hP2_def : P2 = fun y ↦ lam * f (e + y) * nlKernel d σ y) {P3 : E → ℝ}
    (hP3_def : P3 = fun y ↦ 2 * Lam * A * nlKernel d σ y) {y : E} (hy : y ∈ ball 0 r) :
    (ball 0 r).indicator P1 y + (ball (-e) (1 / 2)).indicator P2 y - (ball 0 r)ᶜ.indicator P3 y ≤ F
    y := by
  subst hP3_def hP2_def hP1_def hF_def hA_def hq_def
  set q : ℕ := ⌈6 * d * Lam / lam⌉₊ + d + 1 with hq_def
  set A : ℝ := ((1 + ε) ^ q)⁻¹ with hA_def
  set F : E → ℝ := fun y ↦ pucciMinusFn lam Lam (secondDiff f e y) * nlKernel d σ y with hF_def
  set P1 : E → ℝ := fun y ↦
    A * q * (lam * (q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * Lam * ‖y‖ ^ 2) * nlKernel d
      σ y with hP1_def
  set P2 : E → ℝ := fun y ↦ lam * f (e + y) * nlKernel d σ y with hP2_def
  set P3 : E → ℝ := fun y ↦ 2 * Lam * A * nlKernel d σ y with hP3_def
  have hy2 : y ∉ ball (-e) (1 / 2) := by
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add, not_lt]
    rw [mem_ball_zero_iff] at hy
    have := norm_sub_norm_le e (-y)
    rw [sub_neg_eq_add, norm_neg, he, add_comm] at this
    linarith
  rw [indicator_of_mem hy, indicator_of_notMem hy2,
    indicator_of_notMem (show y ∉ (ball (0 : E) r)ᶜ from not_not.2 hy), add_zero, sub_zero]
  have hy' : ‖y‖ ^ 2 ≤ 1 / (2 * (q + 2)) := by
    rw [mem_ball_zero_iff] at hy
    exact (pow_le_pow_left₀ (norm_nonneg y) hy.le 2).trans hr2
  have h1 := hunit y hy'
  have hAq : 0 ≤ A * q := by positivity
  have h2 := pucciMinusFn_mono hl.le hL.le h1
  rw [show A * (q * ((q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * ‖y‖ ^ 2)) =
    (A * q) * ((q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * ‖y‖ ^ 2) by ring,
    pucciMinusFn_mul hAq] at h2
  have h3 := le_pucciMinusFn_sub hlL (a := (q - 1) * ⟪e, y⟫ ^ 2 / 2) (b := 2 * ‖y‖ ^ 2)
    (by have : (0 : ℝ) ≤ q - 1 := by linarith
        positivity) (by positivity)
  have h4 : A * q * (lam * (q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * Lam * ‖y‖ ^ 2) ≤
      pucciMinusFn lam Lam (secondDiff f e y) := by
    refine le_trans ?_ h2
    rw [show lam * (q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * Lam * ‖y‖ ^ 2 =
      lam * ((q - 1) * ⟪e, y⟫ ^ 2 / 2) - Lam * (2 * ‖y‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left h3 hAq
  exact mul_le_mul_of_nonneg_right h4 (nlKernel_nonneg σ y)

/-- The integral of the lower bound splits into the integrals over the three regions (step in the
proof of `barrier_key`). -/
private theorem barrier_key_hLeq {r : ℝ} {e : E}
    {P1 P2 P3 : E → ℝ} (hP1 : IntegrableOn P1 (ball (0 : E) r))
    (hP2 : IntegrableOn P2 (ball (-e) (1 / 2))) (hP3 : IntegrableOn P3 (ball (0 : E) r)ᶜ) : ∫ y,
    ((ball (0 : E) r).indicator P1 y + (ball (-e) (1 / 2)).indicator P2 y - (ball (0 : E)
    r)ᶜ.indicator P3 y) = (∫ y in ball (0 : E) r, P1 y) + (∫ y in ball (-e) (1 / 2), P2 y) - ∫ y in
    (ball (0 : E) r)ᶜ, P3 y := by
  have e1 := integral_sub ((hP1.integrable_indicator measurableSet_ball).add
    (hP2.integrable_indicator measurableSet_ball))
    (hP3.integrable_indicator measurableSet_ball.compl)
  have e2 := integral_add (hP1.integrable_indicator measurableSet_ball)
    (hP2.integrable_indicator measurableSet_ball)
  simp only [Pi.add_apply] at e1
  rw [e1, e2, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball,
    integral_indicator measurableSet_ball.compl]

/-- Lower bound of the near part, the integral of `P1` over the ball of radius `r` (step in the
proof of `barrier_key`). -/
private theorem barrier_key_hI1 (hd : 0 < d) {lam Lam ω : ℝ}
    (hω_def : ω = volume.real (ball (0 : E) 1)) (hω : 0 < ω) {q : ℕ}
    (hq_def : q = ⌈6 * d * Lam / lam⌉₊ + d + 1) (hkey : 3 * Lam ≤ lam * (q - 1) / (2 * d))
    (hq1n : 1 ≤ q) {r : ℝ} (hr : 0 < r) {σ : ℝ} (hσ2 : σ < 2) (ε : ℝ) {e : E} (he : ‖e‖ = 1) {A : ℝ}
    (hA_def : A = ((1 + ε) ^ q)⁻¹) (hA : 0 < A) {P1 : E → ℝ}
    (hP1_def : P1 = fun y ↦ A * q * (lam * (q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * Lam * ‖y‖ ^ 2) * nlKernel
    d σ y) (hJ2 : IntegrableOn (fun y ↦ ‖y‖ ^ 2 * nlKernel d σ y) (ball 0 r) volume)
    (hJ1 : IntegrableOn (fun y : E ↦ ⟪e, y⟫ ^ 2 * nlKernel d σ y) (ball 0 r)) :
    A * q * Lam * (d * ω * r ^ (2 - σ)) ≤ (2 - σ) * ∫ y in ball (0 : E) r, P1 y := by
  subst hP1_def hA_def hq_def hω_def
  set ω : ℝ := volume.real (ball (0 : E) 1) with hω_def
  set q : ℕ := ⌈6 * d * Lam / lam⌉₊ + d + 1 with hq_def
  set A : ℝ := ((1 + ε) ^ q)⁻¹ with hA_def
  set P1 : E → ℝ := fun y ↦
    A * q * (lam * (q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * Lam * ‖y‖ ^ 2) * nlKernel d
      σ y with hP1_def
  have e1 : ∫ y in ball (0 : E) r, P1 y = A * q * lam * (q - 1) / 2 *
      (∫ y in ball (0 : E) r, ⟪e, y⟫ ^ 2 * nlKernel d σ y) -
      2 * A * q * Lam * ∫ y in ball (0 : E) r, ‖y‖ ^ 2 * nlKernel d σ y := by
    have h := integral_sub (hJ1.const_mul (A * q * lam * (q - 1) / 2))
      (hJ2.const_mul (2 * A * q * Lam))
    rw [integral_const_mul, integral_const_mul] at h
    rw [← h]
    congr 1; funext y; simp only [P1]; ring
  rw [e1, integral_inner_sq_kernel hd hσ2 hr he]
  have k1 := integral_ball_kernel_sq hd hσ2 hr (d := d)
  rw [← hω_def] at k1
  set J := ∫ y in ball (0 : E) r, ‖y‖ ^ 2 * nlKernel d σ y
  have hJ : 0 ≤ (2 - σ) * J := by rw [k1]; positivity
  have e2 : (2 - σ) * (A * q * lam * (q - 1) / 2 * (1 / d * J) - 2 * A * q * Lam * J) =
      A * q * (lam * (q - 1) / (2 * d) - 2 * Lam) * ((2 - σ) * J) := by
    field_simp
  rw [e2, k1]
  have hX : 0 ≤ A * q * (d * ω * r ^ (2 - σ)) :=
    mul_nonneg (mul_nonneg hA.le (Nat.cast_nonneg q))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hω.le) (Real.rpow_nonneg hr.le _))
  have h5 : Lam ≤ lam * (q - 1) / (2 * d) - 2 * Lam := by linarith only [hkey]
  have h6 := mul_le_mul_of_nonneg_left h5 hX
  calc A * q * Lam * (d * ω * r ^ (2 - σ)) = A * q * (d * ω * r ^ (2 - σ)) * Lam := by ring
    _ ≤ A * q * (d * ω * r ^ (2 - σ)) * (lam * (q - 1) / (2 * d) - 2 * Lam) := h6
    _ = _ := by ring

/-- Lower bound of the integral of `P2` over the ball around `-e` (step in the proof of
`barrier_key`). -/
private theorem barrier_key_hI2 {lam : ℝ} (Lam : ℝ) {σ₀ : ℝ} (hl : 0 < lam) (hσ₀ : 0 < σ₀)
    (hd1 : (1 : ℝ) ≤ d) {ω : ℝ} (hω_def : ω = volume.real (ball (0 : E) 1)) {q : ℕ}
    (hq_def : q = ⌈6 * d * Lam / lam⌉₊ + d + 1) {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) {c₃ : ℝ}
    (hc₃_def : c₃ = (3 / 2) ^ (-((d : ℝ) + 2))) (hc₃ : 0 < c₃) {Istar : ℝ} {K : ℕ}
    (hK : Istar ≤ K * (ω / 2 ^ (q + 1))) {σ : ℝ} (hσ : σ₀ ≤ σ) (hσ2 : σ < 2) {e : E} (he : ‖e‖ = 1)
    {f : E → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hfint : IntegrableOn f (ball 0 (1 / 2)) volume)
    (hflow : (↑K : ℝ) * (ω / 2 ^ (q + 1)) ≤ ∫ z in ball 0 (1 / 2), f z) {P2 : E → ℝ}
    (hP2_def : P2 = fun y ↦ lam * f (e + y) * nlKernel d σ y)
    (hsub12 : ball (-e) (1 / 2) ⊆ (ball (0 : E) (1 / 2))ᶜ)
    (hP2 : IntegrableOn P2 (ball (-e) (1 / 2))) : lam * c₃ * Istar ≤ ∫ y in ball (-e) (1 / 2), P2 y
    := by
  subst hP2_def hq_def hω_def
  set ω : ℝ := volume.real (ball (0 : E) 1) with hω_def
  set q : ℕ := ⌈6 * d * Lam / lam⌉₊ + d + 1 with hq_def
  set P2 : E → ℝ := fun y ↦ lam * f (e + y) * nlKernel d σ y with hP2_def
  have hb : ∀ y : E, e + y ∈ ball (0 : E) (1 / 2) ↔ y ∈ ball (-e) (1 / 2) := fun y ↦ by
    simp only [mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero, add_comm]
  have hind : ∀ y : E, (ball (-e) (1 / 2)).indicator (fun y ↦ f (e + y)) y =
      (ball (0 : E) (1 / 2)).indicator f (e + y) := fun y ↦ by
    by_cases hy : y ∈ ball (-e) (1 / 2)
    · rw [indicator_of_mem hy, indicator_of_mem ((hb y).2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h ↦ hy ((hb y).1 h))]
  have htrans : ∫ y in ball (-e) (1 / 2), f (e + y) = ∫ z in ball (0 : E) (1 / 2), f z := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self ((ball (0 : E) (1 / 2)).indicator f) e]
    exact congrArg _ (funext hind)
  have hfint' : IntegrableOn (fun y ↦ f (e + y)) (ball (-e) (1 / 2)) := by
    have := (hfint.integrable_indicator measurableSet_ball).comp_add_left e
    rw [← integrable_indicator_iff measurableSet_ball]
    exact this.congr (.of_forall fun y ↦ (hind y).symm)
  calc lam * c₃ * Istar ≤ lam * c₃ * (K * (ω / 2 ^ (q + 1))) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ lam * c₃ * ∫ z in ball (0 : E) (1 / 2), f z :=
        mul_le_mul_of_nonneg_left hflow (by positivity)
    _ = ∫ y in ball (-e) (1 / 2), lam * c₃ * f (e + y) := by
        rw [integral_const_mul, htrans]
    _ ≤ ∫ y in ball (-e) (1 / 2), P2 y := by
        refine setIntegral_mono_on (hfint'.const_mul _) hP2 measurableSet_ball fun y hy ↦ ?_
        simp only [P2]
        rw [mul_right_comm]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hl.le (hf0 _))
        have hy1 : 1 / 2 ≤ ‖y‖ := by simpa using hsub12 hy
        have hy2 : ‖y‖ ≤ 3 / 2 := by
          rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hy
          have := norm_sub_le (y + e) e
          rw [add_sub_cancel_right, he] at this
          linarith
        simp only [hc₃_def, nlKernel]
        calc (3 / 2 : ℝ) ^ (-((d : ℝ) + 2)) ≤ (3 / 2) ^ (-((d : ℝ) + σ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ ≤ ‖y‖ ^ (-((d : ℝ) + σ)) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) hy2 (by linarith)

/-- The far part `I3` is controlled by the near part `I1` or by `I2` (step in the proof of
`barrier_key`). -/
private theorem barrier_key_hcase {Lam σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hL : 0 ≤ Lam) {ω : ℝ} {q : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {τ : ℝ}
    (hτ_def : τ = (↑q : ℝ) * r ^ 4 * σ₀ / 2) {σ : ℝ} (hσ : σ₀ ≤ σ) (hσ2 : σ < 2)
    (hσ0 : 0 < σ) {A : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ 1) (hr2σ : r ^ (2 - σ) = r ^ 2 * r ^ (-σ))
    (hrσ : r ^ (-σ) ≤ (r ^ 2)⁻¹) (hrσ0 : 0 ≤ r ^ (-σ)) {I1 : ℝ}
    (hI1 : A * (↑q : ℝ) * Lam * ((↑d : ℝ) * ω * r ^ (2 - σ)) ≤ (2 - σ) * I1) {I2 : ℝ}
    (hI2' : 0 ≤ I2) (hY : 4 * Lam * ((↑d : ℝ) * ω) / (σ₀ * r ^ 2) ≤ τ * I2) {I3 : ℝ}
    (hI3 : (2 - σ) * I3 = 2 * Lam * A * (2 - σ) * ((↑d : ℝ) * ω * r ^ (-σ) / σ))
    (hdω : 0 ≤ (↑d : ℝ) * ω) : (2 - σ) * I3 ≤ (2 - σ) * I1 ∨ (2 - σ) * I3 ≤ (2 - σ) * I2 := by
  rw [hI3]
  rcases le_or_gt (2 - σ) τ with hsmall | hlarge
  · left
    have := barrier_case_near hA hL hdω hσ0 hσ hσ₀.le hr hr1 (by positivity : (0 : ℝ) ≤ q)
      hτ_def hsmall hrσ0
    rw [hr2σ] at hI1
    have e : 2 * Lam * A * (2 - σ) * (↑d * ω * r ^ (-σ) / σ) =
        2 * Lam * A * (2 - σ) * (↑d * ω * r ^ (-σ) / σ) := rfl
    calc 2 * Lam * A * (2 - σ) * (↑d * ω * r ^ (-σ) / σ)
        = 2 * Lam * A * (2 - σ) * ((d * ω) * r ^ (-σ) / σ) := by ring
      _ ≤ A * q * Lam * ((d * ω) * (r ^ 2 * r ^ (-σ))) := this
      _ = A * q * Lam * (d * ω * (r ^ 2 * r ^ (-σ))) := by ring
      _ ≤ (2 - σ) * I1 := hI1
  · right
    have := barrier_case_far hA1 hL hdω hσ0 hσ hσ₀ hσ2 hr hrσ hrσ0 hlarge.le hY hI2'
    calc 2 * Lam * A * (2 - σ) * (↑d * ω * r ^ (-σ) / σ)
        = 2 * Lam * A * (2 - σ) * ((d * ω) * r ^ (-σ) / σ) := by ring
      _ ≤ (2 - σ) * I2 := this

variable (d) in
/-- **The key estimate**: for `q` large and `ε` small, `𝓜⁻_σ f(e) ≥ 0` at every unit vector `e`,
uniformly in `σ ∈ [σ₀, 2)`. Near `y = 0` the second-order expansion of `f` gives a positive
contribution `≳ q r^{2−σ}` (dominant as `σ → 2`); near `y = −e` the singularity of `f` (non
integrable as `ε → 0`, since `2q ≥ d`) gives a contribution `≳ (2 − σ) ∫_{B_{1/2}} f` (dominant for
`σ` away from `2`); elsewhere `δ ≥ −2 f(e)`. -/
theorem barrier_key (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ (q : ℕ) (ε₁ : ℝ), 1 ≤ q ∧ 0 < ε₁ ∧ ε₁ ≤ 1 ∧ ∀ σ, σ₀ ≤ σ → σ < 2 → ∀ ε, 0 < ε → ε ≤ ε₁ →
      ∀ e : E, ‖e‖ = 1 → 0 ≤ nonlocalPucciMinus σ lam Lam (barrierFn q ε) e := by
  have hL : 0 < Lam := hl.trans_le hlL
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set ω := volume.real (ball (0 : E) 1) with hω_def
  have hω : 0 < ω := volume_real_ball_pos d
  set q : ℕ := ⌈6 * d * Lam / lam⌉₊ + d + 1 with hq_def
  have hq1 : 6 * d * Lam / lam ≤ (q : ℝ) - 1 := by
    rw [hq_def]; push_cast; linarith [Nat.le_ceil (6 * d * Lam / lam)]
  have hdq : d ≤ q := Nat.le_succ_of_le (Nat.le_add_left d _)
  have hqd : d ≤ 2 * q := hdq.trans (Nat.le_mul_of_pos_left q two_pos)
  have hd0 : (0 : ℝ) < d := by linarith
  have hkey : 3 * Lam ≤ lam * (q - 1) / (2 * d) := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hq1 hl.le
    have e : lam * (6 * d * Lam / lam) = 6 * d * Lam := by field_simp
    linarith
  have hq1n : 1 ≤ q := Nat.le_add_left 1 _
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq1n
  set r : ℝ := 1 / (2 * (q + 2)) with hr_def
  have hr : 0 < r := by positivity
  have hr4 : r ≤ 1 / 4 := by
    rw [hr_def, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hr1 : r ≤ 1 := by linarith
  have hr2 : r ^ 2 ≤ 1 / (2 * (q + 2)) := by
    calc r ^ 2 ≤ r * 1 := by rw [sq]; gcongr
      _ = 1 / (2 * (q + 2)) := by rw [mul_one]
  set τ : ℝ := q * r ^ 4 * σ₀ / 2 with hτ_def
  have hτ : 0 < τ := by positivity
  set c₃ : ℝ := (3 / 2) ^ (-((d : ℝ) + 2)) with hc₃_def
  have hc₃ : 0 < c₃ := by positivity
  set Istar : ℝ := 4 * Lam * d * ω / (τ * lam * c₃ * σ₀ * r ^ 2) with hIstar_def
  set K : ℕ := ⌈Istar / (ω / 2 ^ (q + 1))⌉₊ with hK_def
  have hK : Istar ≤ K * (ω / 2 ^ (q + 1)) := by
    have := Nat.le_ceil (Istar / (ω / 2 ^ (q + 1)))
    rw [← hK_def, div_le_iff₀ (by positivity)] at this; exact this
  have hIstar : 0 < Istar := by positivity
  have hτIstar : τ * (lam * c₃ * Istar) = 4 * Lam * (d * ω) / (σ₀ * r ^ 2) := by
    rw [hIstar_def]; field_simp
  clear_value K Istar c₃ τ r
  refine ⟨q, (1 / 4) ^ K, hq1n, by positivity, pow_le_one₀ (by norm_num) (by norm_num), ?_⟩
  intro σ hσ hσ2 ε hε hεK e he
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have h2σ : 0 < 2 - σ := by linarith
  have hε1 : ε ≤ 1 := hεK.trans (pow_le_one₀ (by norm_num) (by norm_num))
  set f := barrierFn (d := d) q ε with hf_def
  set A : ℝ := ((1 + ε) ^ q)⁻¹ with hA_def
  have hA : 0 < A := by positivity
  have hA1 : A ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hfe : f e = A := by simp only [f, barrierFn, he, one_pow, hA_def]
  have hf0 : ∀ z, 0 ≤ f z := barrierFn_nonneg hε
  have hfB : ∀ z, f z ≤ (ε ^ q)⁻¹ := barrierFn_le hε
  have hfcd : ContDiff ℝ 2 f := contDiff_barrierFn q hε
  have hfc : Continuous f := hfcd.continuous
  have hunit : ∀ y : E, ‖y‖ ^ 2 ≤ 1 / (2 * (q + 2)) →
      A * (q * ((q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * ‖y‖ ^ 2)) ≤ secondDiff f e y :=
    fun y hy ↦ secondDiff_barrierFn_unit q hε hε1 he hy
  obtain ⟨hfint, hflow⟩ := integral_barrierFn_ge hd hqd hε hεK (d := d)
  rw [← hf_def] at hfint hflow
  rw [← hω_def] at hflow
  clear_value f
  -- the integrand is integrable
  set F : E → ℝ := fun y ↦ pucciMinusFn lam Lam (secondDiff f e y) * nlKernel d σ y with hF_def
  have hfw : IntegrableWeighted σ f :=
    (integrableWeighted_const hσ0 (ε ^ q)⁻¹).mono hfc.aestronglyMeasurable fun z ↦ by
      rw [abs_of_nonneg (hf0 z)]; exact (hfB z).trans (le_abs_self _)
  have hFint : Integrable F := by
    classical
    have h1 := integrable_testFn hd hσ0 hσ2 hL.le (abs_pucciMinusFn_le hl.le hlL)
      pucciMinusFn_continuous hfw (x := e) one_pos hfcd.contDiffOn
      (M := (ε ^ q)⁻¹) (fun z _ ↦ by rw [abs_of_nonneg (hf0 z)]; exact hfB z)
    rwa [Set.piecewise_same] at h1
  -- the lower bound
  set P1 : E → ℝ := fun y ↦ A * q * (lam * (q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * Lam * ‖y‖ ^ 2) *
    nlKernel d σ y with hP1_def
  set P2 : E → ℝ := fun y ↦ lam * f (e + y) * nlKernel d σ y with hP2_def
  set P3 : E → ℝ := fun y ↦ 2 * Lam * A * nlKernel d σ y with hP3_def
  have hδ : ∀ y, secondDiff f e y = (f (e + y) + f (e - y)) - 2 * A := fun y ↦ by
    simp only [secondDiff, hfe]
  have hm_far : ∀ y, (lam * f (e + y) - 2 * Lam * A) * nlKernel d σ y ≤ F y := fun y ↦ by
    have h1 := le_pucciMinusFn_sub hlL (add_nonneg (hf0 (e + y)) (hf0 (e - y)))
      (by positivity : (0 : ℝ) ≤ 2 * A)
    rw [← hδ] at h1
    refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ y)
    linarith [mul_nonneg hl.le (hf0 (e - y))]
  have hLF : ∀ y, (ball (0 : E) r).indicator P1 y + (ball (-e) (1 / 2)).indicator P2 y -
      (ball (0 : E) r)ᶜ.indicator P3 y ≤ F y := fun y ↦ by
    by_cases hy : y ∈ ball (0 : E) r
    · exact barrier_key_step hd hl hlL hL rfl hq0 hr hr4 hr2 σ hε he rfl hunit rfl rfl rfl rfl hy (q
        := q) (A := A) (F := F) (P1 := P1) (P2 := P2) (P3 := P3)
    · rw [indicator_of_notMem hy, indicator_of_mem (show y ∈ (ball (0 : E) r)ᶜ from hy), zero_add]
      by_cases hy2 : y ∈ ball (-e) (1 / 2)
      · rw [indicator_of_mem hy2]
        have := hm_far y
        simp only [P2, P3] at this ⊢
        linarith
      · rw [indicator_of_notMem hy2]
        have := hm_far y
        have h0 : 0 ≤ lam * f (e + y) * nlKernel d σ y :=
          mul_nonneg (mul_nonneg hl.le (hf0 _)) (nlKernel_nonneg σ y)
        simp only [P3] at this ⊢
        linarith
  -- integrability of the three pieces
  have hJ2 := integrableOn_ball_kernel_sq hd hσ2 hr (d := d)
  have hJ1 : IntegrableOn (fun y : E ↦ ⟪e, y⟫ ^ 2 * nlKernel d σ y) (ball 0 r) :=
    hJ2.mono' ((((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable.mul
      (measurable_nlKernel σ).aestronglyMeasurable).restrict) (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (nlKernel_nonneg σ y)]
        refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ y)
        have := abs_real_inner_le_norm e y
        rw [he, one_mul] at this
        exact sq_le_sq.2 (by rwa [abs_norm]))
  have hP1 : IntegrableOn P1 (ball (0 : E) r) := by
    have := (hJ1.const_mul (A * q * lam * (q - 1) / 2)).sub (hJ2.const_mul (2 * A * q * Lam))
    refine MeasureTheory.IntegrableOn.congr_fun this (fun y _ ↦ ?_) measurableSet_ball
    simp only [P1, Pi.sub_apply]; ring
  have hk12 := integrableOn_compl_ball_kernel hd hσ0 (by norm_num : (0 : ℝ) < 1 / 2) (d := d)
  have hsub12 : ball (-e) (1 / 2) ⊆ (ball (0 : E) (1 / 2))ᶜ := fun y hy ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hy
    have := norm_sub_norm_le e (-y)
    rw [sub_neg_eq_add, norm_neg, he, add_comm] at this
    linarith
  have hP2 : IntegrableOn P2 (ball (-e) (1 / 2)) :=
    ((hk12.mono_set hsub12).const_mul (lam * (ε ^ q)⁻¹)).mono'
      (((continuous_const.mul (hfc.comp
          (continuous_const.add continuous_id))).aestronglyMeasurable.mul
        (measurable_nlKernel σ).aestronglyMeasurable).restrict) (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hl.le (hf0 _))
          (nlKernel_nonneg σ y))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfB _) hl.le)
          (nlKernel_nonneg σ y))
  have hP3 : IntegrableOn P3 (ball (0 : E) r)ᶜ :=
    (integrableOn_compl_ball_kernel hd hσ0 hr).const_mul (2 * Lam * A)
  have hLint : Integrable (fun y ↦ (ball (0 : E) r).indicator P1 y +
      (ball (-e) (1 / 2)).indicator P2 y - (ball (0 : E) r)ᶜ.indicator P3 y) :=
    ((hP1.integrable_indicator measurableSet_ball).add
      (hP2.integrable_indicator measurableSet_ball)).sub
      (hP3.integrable_indicator measurableSet_ball.compl)
  have hLeq : ∫ y, ((ball (0 : E) r).indicator P1 y + (ball (-e) (1 / 2)).indicator P2 y - (ball (0
      : E) r)ᶜ.indicator P3 y) = (∫ y in ball (0 : E) r, P1 y) + (∫ y in ball (-e) (1 / 2), P2 y) -
      ∫ y in (ball (0 : E) r)ᶜ, P3 y := barrier_key_hLeq hP1 hP2 hP3
  -- the three integrals
  have hI1 : A * q * Lam * (d * ω * r ^ (2 - σ)) ≤ (2 - σ) * ∫ y in ball (0 : E) r, P1 y :=
      barrier_key_hI1 hd hω_def hω rfl hkey hq1n hr hσ2 ε he rfl hA rfl hJ2 hJ1 (q := q) (A := A)
      (P1 := P1)
  have hI3 : (2 - σ) * ∫ y in (ball (0 : E) r)ᶜ, P3 y =
      2 * Lam * A * (2 - σ) * (d * ω * r ^ (-σ) / σ) := by
    simp only [P3]
    rw [integral_const_mul, integral_compl_ball_kernel hd hσ0 hr, ← hω_def]; ring
  have hI2 : lam * c₃ * Istar ≤ ∫ y in ball (-e) (1 / 2), P2 y := barrier_key_hI2 Lam hl hσ₀ hd1 rfl
      rfl hr hr4 hc₃_def hc₃ hK hσ hσ2 he hf0 hfint hflow rfl hsub12 hP2 (ω := ω) (q := q) (P2 :=
      P2)
  -- conclusion
  rw [nonlocalPucciMinus_eq]
  have hmono := integral_mono hLint hFint hLF
  rw [hLeq] at hmono
  have hr2σ : r ^ (2 - σ) = r ^ 2 * r ^ (-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_two]
  have hrσ : r ^ (-σ) ≤ (r ^ 2)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_neg hr.le]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_le_neg hσ2.le)
  have hrσ0 : 0 ≤ r ^ (-σ) := Real.rpow_nonneg hr.le _
  have hI2' : 0 ≤ ∫ y in ball (-e) (1 / 2), P2 y := le_trans (by positivity) hI2
  have hY : 4 * Lam * (d * ω) / (σ₀ * r ^ 2) ≤ τ * ∫ y in ball (-e) (1 / 2), P2 y := by
    rw [← hτIstar]; exact mul_le_mul_of_nonneg_left hI2 hτ.le
  set I1 := ∫ y in ball (0 : E) r, P1 y
  set I2 := ∫ y in ball (-e) (1 / 2), P2 y
  set I3 := ∫ y in (ball (0 : E) r)ᶜ, P3 y
  set G := ∫ y, F y
  clear_value I1 I2 I3 G
  have hT1 : 0 ≤ (2 - σ) * I1 := le_trans (by positivity) hI1
  have hdω : (0 : ℝ) ≤ d * ω := by positivity
  have hcase : (2 - σ) * I3 ≤ (2 - σ) * I1 ∨ (2 - σ) * I3 ≤ (2 - σ) * I2 := barrier_key_hcase
      hσ₀ hL.le hr hr1 hτ_def hσ hσ2 hσ0 hA.le hA1 hr2σ hrσ hrσ0 hI1 hI2' hY hI3 hdω
  have hsum : (2 - σ) * (I1 + I2 - I3) ≤ (2 - σ) * G :=
    mul_le_mul_of_nonneg_left hmono h2σ.le
  have hT2 : 0 ≤ (2 - σ) * I2 := mul_nonneg h2σ.le hI2'
  rcases hcase with h | h <;> linarith

/-! ### Scaling and the lower bound -/

/-- `f_ε(s z) = s^{−2q} f_{ε/s²}(z)`. -/
theorem barrierFn_smul (q : ℕ) {ε s : ℝ} (hs : 0 < s) (z : E) :
    barrierFn q ε (s • z) = ((s ^ 2) ^ q)⁻¹ * barrierFn q (ε / s ^ 2) z := by
  simp only [barrierFn, norm_smul, Real.norm_of_nonneg hs.le]
  rw [← mul_inv, ← mul_pow]
  congr 2
  field_simp

/-- `𝓜⁻ f_ε ≥ 0` outside `B_1` (from `barrier_key` by scaling). -/
theorem nonlocalPucciMinus_barrierFn_nonneg {σ lam Lam ε ε₁ : ℝ} {q : ℕ} (hε : 0 < ε)
    (hεε₁ : ε ≤ ε₁)
    (hkey : ∀ ε', 0 < ε' → ε' ≤ ε₁ → ∀ e : E, ‖e‖ = 1 →
      0 ≤ nonlocalPucciMinus σ lam Lam (barrierFn q ε') e)
    {w : E} (hw : 1 ≤ ‖w‖) : 0 ≤ nonlocalPucciMinus σ lam Lam (barrierFn q ε) w := by
  set s := ‖w‖ with hs_def
  have hs : 0 < s := by linarith
  set e : E := s⁻¹ • w
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    rw [← hs_def, inv_mul_cancel₀ hs.ne']
  have hse : (0 : E) + s • e = w := by simp only [e, zero_add, smul_inv_smul₀ hs.ne']
  have h1 := nonlocalPucciMinus_comp_affine σ lam Lam (barrierFn q ε) 0 hs e
  rw [hse] at h1
  have h2 : (fun z : E ↦ barrierFn q ε (0 + s • z)) =
      fun z ↦ ((s ^ 2) ^ q)⁻¹ * barrierFn q (ε / s ^ 2) z := by
    funext z; rw [zero_add, barrierFn_smul q hs]
  rw [h2, nonlocalPucciMinus_const_mul _ _ _ _ (by positivity)] at h1
  have h3 := hkey (ε / s ^ 2) (by positivity)
    ((div_le_self hε.le (one_le_pow₀ hw)).trans hεε₁) e he
  have h4 : 0 ≤ s ^ σ * nonlocalPucciMinus σ lam Lam (barrierFn q ε) w := by
    rw [← h1]; exact mul_nonneg (by positivity) h3
  rw [mul_comm] at h4
  exact nonneg_of_mul_nonneg_left h4 (Real.rpow_pos_of_pos hs σ)

/-- **Uniform lower bound**: `𝓜⁻ f_ε ≥ −Λ κ d |B_1| (32 + 4/σ₀)` everywhere, with
`κ = max (q ε^{−q−1}/16) ε^{−q}`. -/
theorem nonlocalPucciMinus_barrierFn_ge (hd : 0 < d) {σ₀ σ lam Lam ε : ℝ} {q : ℕ}
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (hσ2 : σ < 2) (hl : 0 < lam) (hlL : lam ≤ Lam) (hε : 0 < ε)
    (w : E) :
    -(Lam * max (2 * q * ((ε ^ q)⁻¹ * ε⁻¹) / 32) ((ε ^ q)⁻¹) *
      (d * volume.real (ball (0 : E) 1) * (32 + 4 / σ₀))) ≤
      nonlocalPucciMinus σ lam Lam (barrierFn q ε) w := by
  classical
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hL : 0 < Lam := hl.trans_le hlL
  have h2σ : 0 < 2 - σ := by linarith
  set f := barrierFn (d := d) q ε
  set κ := max (2 * q * ((ε ^ q)⁻¹ * ε⁻¹) / 32) ((ε ^ q)⁻¹)
  have hκ : 0 ≤ κ := le_max_of_le_right (by positivity)
  have hf0 : ∀ z, 0 ≤ f z := barrierFn_nonneg hε
  have hfB : ∀ z, f z ≤ (ε ^ q)⁻¹ := barrierFn_le hε
  have hfc : Continuous f := (contDiff_barrierFn q hε).continuous
  have hfw : IntegrableWeighted σ f :=
    (integrableWeighted_const hσ0 (ε ^ q)⁻¹).mono hfc.aestronglyMeasurable fun z ↦ by
      rw [abs_of_nonneg (hf0 z)]; exact (hfB z).trans (le_abs_self _)
  have hFint : Integrable (fun y ↦ pucciMinusFn lam Lam (secondDiff f w y) * nlKernel d σ y) := by
    have h1 := integrable_testFn hd hσ0 hσ2 hL.le (abs_pucciMinusFn_le hl.le hlL)
      pucciMinusFn_continuous hfw (x := w) one_pos (contDiff_barrierFn q hε).contDiffOn
      (M := (ε ^ q)⁻¹) (fun z _ ↦ by rw [abs_of_nonneg (hf0 z)]; exact hfB z)
    rwa [Set.piecewise_same] at h1
  obtain ⟨hβint, hβ⟩ := integral_tailBound_le hd hσ₀ hσ hσ2 (d := d)
  set β : E → ℝ := fun y ↦ (ball (0 : E) 1).indicator (fun y ↦ 32 * ‖y‖ ^ 2) y * nlKernel d σ y +
    (ball (0 : E) 1)ᶜ.indicator (fun _ ↦ (2 : ℝ)) y * nlKernel d σ y
  have hneg : ∀ t : ℝ, 0 ≤ t → pucciMinusFn lam Lam (-t) = -(Lam * t) := fun t ht ↦ by
    rw [pucciMinusFn_neg, pucciPlusFn_of_nonneg ht]
  have hpt : ∀ y, -(Lam * κ * β y) ≤ pucciMinusFn lam Lam (secondDiff f w y) * nlKernel d σ y := by
    intro y
    have hk := nlKernel_nonneg σ y
    have hδ1 := secondDiff_barrierFn_ge q hε w y
    have hδ2 : -(2 * (ε ^ q)⁻¹) ≤ secondDiff f w y := by
      simp only [secondDiff]; linarith [hf0 (w + y), hf0 (w - y), hfB w]
    by_cases hy : y ∈ ball (0 : E) 1
    · have hb : β y = 32 * ‖y‖ ^ 2 * nlKernel d σ y := by
        simp only [β, indicator_of_mem hy,
          indicator_of_notMem (show y ∉ (ball (0 : E) 1)ᶜ from not_not.2 hy), zero_mul, add_zero]
      have hδ : -(κ * (32 * ‖y‖ ^ 2)) ≤ secondDiff f w y := by
        refine le_trans ?_ hδ1
        have : 2 * q * ((ε ^ q)⁻¹ * ε⁻¹) ≤ 32 * κ := by
          have := le_max_left (2 * q * ((ε ^ q)⁻¹ * ε⁻¹) / 32) ((ε ^ q)⁻¹); linarith
        nlinarith [sq_nonneg ‖y‖]
      have := pucciMinusFn_mono hl.le hL.le hδ
      rw [hneg _ (by positivity)] at this
      rw [hb]
      nlinarith
    · have hb : β y = 2 * nlKernel d σ y := by
        simp only [β, indicator_of_notMem hy, indicator_of_mem (show y ∈ (ball (0 : E) 1)ᶜ from hy),
          zero_mul, zero_add]
      have hδ : -(κ * 2) ≤ secondDiff f w y := by
        refine le_trans ?_ hδ2
        have := le_max_right (2 * q * ((ε ^ q)⁻¹ * ε⁻¹) / 32) ((ε ^ q)⁻¹); linarith
      have := pucciMinusFn_mono hl.le hL.le hδ
      rw [hneg _ (by positivity)] at this
      rw [hb]
      nlinarith
  have hmono := integral_mono (hβint.const_mul (Lam * κ)).neg hFint hpt
  have e : ∫ x, (-fun x ↦ Lam * κ * β x) x = -(Lam * κ * ∫ y, β y) := by
    rw [show (fun x ↦ (-fun x ↦ Lam * κ * β x) x) = fun x ↦ -(Lam * κ * β x) from rfl,
      integral_neg, integral_const_mul]
  rw [e] at hmono
  rw [nonlocalPucciMinus_eq]
  have h1 := mul_le_mul_of_nonneg_left hmono h2σ.le
  have h2 : (2 - σ) * (Lam * κ * ∫ y, β y) ≤ Lam * κ *
      (d * volume.real (ball (0 : E) 1) * (32 + 4 / σ₀)) := by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hβ (by positivity)
  nlinarith

/-- **Comparison at a touching point**: if `W ≤ V` with equality at `x` (and the integrands are
integrable), then `𝓜⁻ W(x) ≤ 𝓜⁻ V(x)`. -/
theorem nonlocalPucciMinus_le_of_touch {σ lam Lam : ℝ} (hσ2 : σ ≤ 2) (hl : 0 ≤ lam)
    (hL : 0 ≤ Lam) {V W : E → ℝ} {x : E} (hVW : ∀ z, W z ≤ V z) (hx : V x = W x)
    (hV : Integrable fun y ↦ pucciMinusFn lam Lam (secondDiff V x y) * nlKernel d σ y)
    (hW : Integrable fun y ↦ pucciMinusFn lam Lam (secondDiff W x y) * nlKernel d σ y) :
    nonlocalPucciMinus σ lam Lam W x ≤ nonlocalPucciMinus σ lam Lam V x := by
  rw [nonlocalPucciMinus_eq, nonlocalPucciMinus_eq]
  refine mul_le_mul_of_nonneg_left (integral_mono hW hV fun y ↦ ?_) (by linarith)
  refine mul_le_mul_of_nonneg_right (pucciMinusFn_mono hl hL ?_) (nlKernel_nonneg σ y)
  simp only [secondDiff, hx]
  linarith [hVW (x + y), hVW (x - y)]

variable (d) in
/-- **The barrier** (CS Corollary 8.3). -/
theorem exists_barrier (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁' : ρ₁ < 1 / 2) :
    ∃ (Φ Ψ : E → ℝ) (CΦ B : ℝ), 0 ≤ CΦ ∧ Continuous Φ ∧ ContDiff ℝ 2 Ψ ∧
      (∀ x, 0 ≤ Φ x ∧ Φ x ≤ B) ∧ (∀ x : E, 1 ≤ ‖x‖ → Φ x = 0) ∧
      (∀ x ∈ ball (0 : E) 1, Φ x = Ψ x) ∧ (∀ x ∈ ball (0 : E) (1 / 2), 2 ≤ Φ x) ∧
      ∀ σ, σ₀ ≤ σ → σ < 2 → ∀ x ∈ ball (0 : E) 1,
        -CΦ ≤ nonlocalPucciMinus σ lam Lam Φ x ∧
            (ρ₁ ≤ ‖x‖ → 0 ≤ nonlocalPucciMinus σ lam Lam Φ x) := by
  classical
  obtain ⟨q, ε, hq1, hε, hε1, hkey⟩ := barrier_key d hd hl hlL hσ₀
  have hL : 0 < Lam := hl.trans_le hlL
  set f := barrierFn (d := d) q ε with hf_def
  have hf0 : ∀ z, 0 ≤ f z := barrierFn_nonneg hε
  have hfB : ∀ z, f z ≤ (ε ^ q)⁻¹ := barrierFn_le hε
  set R : ℝ := 1 / ρ₁ with hR_def
  have hR : 2 < R := by rw [hR_def, lt_div_iff₀ hρ₁]; linarith
  have hfR : ∀ x : E, f (R • x) = ((R ^ 2 * ‖x‖ ^ 2 + ε) ^ q)⁻¹ := fun x ↦ by
    simp only [f, barrierFn, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R)]; ring_nf
  set F₁ : ℝ := ((R ^ 2 + ε) ^ q)⁻¹
  set Fh : ℝ := ((R ^ 2 / 4 + ε) ^ q)⁻¹
  have hq0 : q ≠ 0 := by omega
  have hFh : F₁ < Fh := inv_strictAnti₀ (by positivity)
    (pow_lt_pow_left₀ (by nlinarith) (by positivity) hq0)
  have hF₁ : 0 ≤ F₁ := by positivity
  set c : ℝ := 2 / (Fh - F₁) with hc_def
  have hc : 0 < c := div_pos two_pos (by linarith)
  set Ψ : E → ℝ := fun x ↦ c * (f (R • x) - F₁) with hΨ_def
  set Φ : E → ℝ := fun x ↦ max (Ψ x) 0 with hΦ_def
  set κ := max (2 * q * ((ε ^ q)⁻¹ * ε⁻¹) / 32) ((ε ^ q)⁻¹)
  have hκ : 0 ≤ κ := le_max_of_le_right (by positivity)
  set C' : ℝ := Lam * κ * (d * volume.real (ball (0 : E) 1) * (32 + 4 / σ₀))
  have hC' : 0 ≤ C' := by have := volume_real_ball_pos d; positivity
  have hfcd : ContDiff ℝ 2 f := contDiff_barrierFn q hε
  have hΨcd : ContDiff ℝ 2 Ψ :=
    contDiff_const.mul ((hfcd.comp (contDiff_id.const_smul R)).sub contDiff_const)
  have hΨc : Continuous Ψ := hΨcd.continuous
  have hΦc : Continuous Φ := hΨc.max continuous_const
  have hΨle : ∀ x, Ψ x ≤ c * (ε ^ q)⁻¹ := fun x ↦ by
    simp only [Ψ]; nlinarith [hfB (R • x)]
  have hΨge : ∀ x, -(c * F₁) ≤ Ψ x := fun x ↦ by
    simp only [Ψ]; nlinarith [hf0 (R • x)]
  have hfar : ∀ x : E, 1 ≤ ‖x‖ → Ψ x ≤ 0 := fun x hx ↦ by
    simp only [Ψ]
    refine mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.2 ?_)
    rw [hfR]
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ 2 := one_le_pow₀ hx
    have h2 : R ^ 2 * 1 ≤ R ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) q)
  have hin : ∀ x ∈ ball (0 : E) 1, 0 ≤ Ψ x := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx
    simp only [Ψ]
    refine mul_nonneg hc.le (sub_nonneg.2 ?_)
    rw [hfR]
    have h1 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx.le
    have h2 : R ^ 2 * ‖x‖ ^ 2 ≤ R ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) q)
  have hΦΨ : ∀ x ∈ ball (0 : E) 1, Φ x = Ψ x := fun x hx ↦ max_eq_left (hin x hx)
  have hΦ0 : 0 ≤ (ε ^ q)⁻¹ := by positivity
  refine ⟨Φ, Ψ, c * (R ^ 2 * C'), c * (ε ^ q)⁻¹, by positivity, hΦc, hΨcd,
    fun x ↦ ⟨le_max_right _ _, max_le (hΨle x) (by positivity)⟩,
    fun x hx ↦ max_eq_right (hfar x hx), hΦΨ, fun x hx ↦ ?_, ?_⟩
  · -- `Φ ≥ 2` on `B_{1/2}`
    rw [hΦΨ x (ball_subset_ball (by norm_num) hx)]
    rw [mem_ball_zero_iff] at hx
    have h1 : Fh ≤ f (R • x) := by
      rw [hfR]
      have h3 : ‖x‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg x]
      have h4 : R ^ 2 * ‖x‖ ^ 2 ≤ R ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left h3 (sq_nonneg R)
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) q)
    have hne : Fh - F₁ ≠ 0 := by linarith
    simp only [Ψ]
    calc (2 : ℝ) = c * (Fh - F₁) := by rw [hc_def, div_mul_cancel₀ _ hne]
      _ ≤ c * (f (R • x) - F₁) := by gcongr
  · intro σ hσ hσ2 x hx
    have hσ0 : 0 < σ := hσ₀.trans_le hσ
    -- integrability of the two integrands
    have hΦw : IntegrableWeighted σ Φ :=
      (integrableWeighted_const hσ0 (c * (ε ^ q)⁻¹)).mono hΦc.aestronglyMeasurable fun z ↦ by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact (max_le (hΨle z) (by positivity)).trans (le_abs_self _)
    have hΨw : IntegrableWeighted σ Ψ :=
      (integrableWeighted_const hσ0 (c * (ε ^ q)⁻¹ + c * F₁)).mono hΨc.aestronglyMeasurable
        fun z ↦ by
          refine le_trans ?_ (le_abs_self _)
          rw [abs_le]; constructor <;> nlinarith [hΨle z, hΨge z]
    rw [mem_ball_zero_iff] at hx
    have hη : 0 < 1 - ‖x‖ := by linarith
    have hball : ball x (1 - ‖x‖) ⊆ ball (0 : E) 1 := ball_subset_ball' (by
      rw [dist_zero_right]; linarith)
    obtain ⟨MΨ, hMΨ⟩ := (isCompact_closedBall x (1 - ‖x‖)).exists_bound_of_continuousOn
      hΨc.continuousOn
    have hIΦ : Integrable fun y ↦ pucciMinusFn lam Lam (secondDiff Φ x y) * nlKernel d σ y := by
      have h1 := integrable_testFn hd hσ0 hσ2 hL.le (abs_pucciMinusFn_le hl.le hlL)
        pucciMinusFn_continuous hΦw hη hΨcd.contDiffOn (M := MΨ) (fun z hz ↦ by
          rw [← Real.norm_eq_abs]; exact hMΨ z (ball_subset_closedBall hz))
      have h2 : (ball x (1 - ‖x‖)).piecewise Ψ Φ = Φ := by
        funext z
        by_cases hz : z ∈ ball x (1 - ‖x‖)
        · rw [piecewise_eq_of_mem _ _ _ hz, hΦΨ z (hball hz)]
        · rw [piecewise_eq_of_notMem _ _ _ hz]
      rwa [h2] at h1
    have hIΨ : Integrable fun y ↦ pucciMinusFn lam Lam (secondDiff Ψ x y) * nlKernel d σ y := by
      have h1 := integrable_testFn hd hσ0 hσ2 hL.le (abs_pucciMinusFn_le hl.le hlL)
        pucciMinusFn_continuous hΨw hη hΨcd.contDiffOn (M := MΨ) (fun z hz ↦ by
          rw [← Real.norm_eq_abs]; exact hMΨ z (ball_subset_closedBall hz))
      rwa [Set.piecewise_same] at h1
    have hcmp := nonlocalPucciMinus_le_of_touch hσ2.le hl.le hL.le (fun z ↦ le_max_left (Ψ z) 0)
      (hΦΨ x (mem_ball_zero_iff.2 (by linarith))) hIΦ hIΨ
    -- `𝓜⁻ Ψ(x) = c R^σ 𝓜⁻ f(R x)`
    have hΨeq : nonlocalPucciMinus σ lam Lam Ψ x =
        c * (R ^ σ * nonlocalPucciMinus σ lam Lam f (R • x)) := by
      have h1 : nonlocalPucciMinus σ lam Lam Ψ x =
          c * nonlocalPucciMinus σ lam Lam (fun z ↦ f (0 + R • z)) x := by
        rw [nonlocalPucciMinus_eq, nonlocalPucciMinus_eq]
        have : ∀ y, secondDiff Ψ x y = c * secondDiff (fun z ↦ f (0 + R • z)) x y := fun y ↦ by
          simp only [secondDiff, Ψ, zero_add]; ring
        simp_rw [this, pucciMinusFn_mul hc.le, mul_assoc, integral_const_mul]
        ring
      rw [h1, nonlocalPucciMinus_comp_affine _ _ _ _ _ (by linarith : (0 : ℝ) < R), zero_add]
    have hRσ : R ^ σ ≤ R ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ R) hσ2.le
      rwa [Real.rpow_two] at this
    have hRσ0 : 0 < R ^ σ := Real.rpow_pos_of_pos (by linarith) σ
    constructor
    · have hlow := nonlocalPucciMinus_barrierFn_ge hd hσ₀ hσ hσ2 hl hlL hε (R • x) (q := q)
      have h1 : -(c * (R ^ 2 * C')) ≤ c * (R ^ σ * nonlocalPucciMinus σ lam Lam f (R • x)) := by
        have h2 : -(R ^ 2 * C') ≤ R ^ σ * nonlocalPucciMinus σ lam Lam f (R • x) := by
          have h3 : R ^ σ * -C' ≤ R ^ σ * nonlocalPucciMinus σ lam Lam f (R • x) :=
            mul_le_mul_of_nonneg_left hlow hRσ0.le
          nlinarith
        nlinarith
      rw [← hΨeq] at h1
      linarith
    · intro hxρ
      have hRx : 1 ≤ ‖R • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hR_def, one_div, inv_mul_eq_div,
          le_div_iff₀ hρ₁]
        linarith
      have h0 := nonlocalPucciMinus_barrierFn_nonneg hε le_rfl
        (fun ε' hε' hε'1 e he ↦ hkey σ hσ hσ2 ε' hε' hε'1 e he) hRx
      have : 0 ≤ nonlocalPucciMinus σ lam Lam Ψ x := by rw [hΨeq]; positivity
      linarith

end EllipticRegularity
