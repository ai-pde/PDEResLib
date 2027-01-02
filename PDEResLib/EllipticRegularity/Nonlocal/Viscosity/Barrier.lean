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

/-- `q(q − 1) ≥ 0` for natural numbers, in `ℝ`. -/
private theorem natCast_mul_sub_one_nonneg (q : ℕ) : (0 : ℝ) ≤ q * (q - 1) := by
  rcases q with _ | q
  · simp
  · rw [Nat.cast_succ, add_sub_cancel_right]; positivity

/-- `1 − v ≤ (1 + v)⁻¹` for `v > −1`. -/
private theorem one_sub_le_inv_one_add {v : ℝ} (hv : -1 < v) : 1 - v ≤ (1 + v)⁻¹ := by
  rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg v]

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
      linarith [mul_nonneg (natCast_mul_sub_one_nonneg q) hu2]
    push_cast
    constructor
    · rw [hS]; nlinarith
    · rw [hD]; nlinarith

/-- `(A + b)^{−q} + (A − b)^{−q} ≥ A^{−q} (2 + q(q − 1)(b/A)²)` for `|b| < A`. -/
theorem inv_pow_add_inv_pow_ge (q : ℕ) {A b : ℝ} (hA : 0 < A) (hb : |b| < A) :
    ((A ^ q)⁻¹) * (2 + q * (q - 1) * (b / A) ^ 2) ≤ ((A + b) ^ q)⁻¹ + ((A - b) ^ q)⁻¹ := by
  set u := b / A with hu
  have hu1 : |u| < 1 := by rwa [hu, abs_div, abs_of_pos hA, div_lt_one hA]
  obtain ⟨h1, h2⟩ := abs_lt.1 hu1
  rw [show A + b = A * (1 + u) by rw [hu]; field_simp,
    show A - b = A * (1 + -u) by rw [hu]; field_simp; ring, mul_pow, mul_pow, mul_inv, mul_inv,
    ← mul_add, ← inv_pow (1 + u), ← inv_pow (1 + -u)]
  refine mul_le_mul_of_nonneg_left ((sum_pow_ge q u).1.trans ?_) (by positivity)
  rw [add_comm ((1 + u) ^ q)]
  have h3 := one_sub_le_inv_one_add (v := -u) (by linarith)
  rw [sub_neg_eq_add] at h3
  exact add_le_add (pow_le_pow_left₀ (by linarith) (one_sub_le_inv_one_add h1) q)
    (pow_le_pow_left₀ (by linarith) h3 q)

/-- Bernoulli: `(A₀ + t)^{−q} ≥ A₀^{−q} (1 − q t/A₀)` for `t ≥ 0`. -/
theorem inv_pow_add_ge (q : ℕ) {A₀ t : ℝ} (hA₀ : 0 < A₀) (ht : 0 ≤ t) :
    (A₀ ^ q)⁻¹ * (1 - q * (t / A₀)) ≤ ((A₀ + t) ^ q)⁻¹ := by
  set s := t / A₀ with hs
  have hs0 : 0 ≤ s := by positivity
  rw [show A₀ + t = A₀ * (1 + s) by rw [hs]; field_simp, mul_pow, mul_inv, ← inv_pow (1 + s)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (one_add_mul_sub_le_pow (by linarith [inv_pos.2 (by positivity : 0 < 1 + s)]) q))
    (by positivity)
  nlinarith [one_sub_le_inv_one_add (by linarith : -1 < s), (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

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

/-- `f` is weighted-integrable (`σ > 0`). -/
theorem integrableWeighted_barrierFn (q : ℕ) {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    IntegrableWeighted σ (barrierFn (d := d) q ε) :=
  integrableWeighted_of_bounded hσ (contDiff_barrierFn q hε).continuous.aestronglyMeasurable
    fun z ↦ (abs_of_nonneg (barrierFn_nonneg hε z)).trans_le (barrierFn_le hε z)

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
  have hA₀ : ε ≤ A₀ := le_add_of_nonneg_left (sq_nonneg _)
  have hA₀p : 0 < A₀ := hε.trans_le hA₀
  set A := A₀ + ‖y‖ ^ 2
  have hA : 0 < A := by positivity
  have hpair := inv_pow_add_inv_pow_ge q hA hb
  have hbern := inv_pow_add_ge q hA₀p (sq_nonneg ‖y‖)
  have hq2 : 0 ≤ (A ^ q)⁻¹ * (q * (q - 1) * (2 * ⟪x, y⟫ / A) ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg (natCast_mul_sub_one_nonneg q) (sq_nonneg _))
  have h3 : (A₀ ^ q)⁻¹ * (q * (‖y‖ ^ 2 / A₀)) ≤ (ε ^ q)⁻¹ * (q * (‖y‖ ^ 2 / ε)) := by gcongr
  rw [secondDiff, h1, h2, show barrierFn q ε x = (A₀ ^ q)⁻¹ from rfl]
  rw [div_eq_mul_inv _ ε] at h3
  linarith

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
  have hA₀p : 0 < A₀ := by linarith
  set t := ‖y‖ ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  set A := A₀ + t
  have hA : 0 < A := by positivity
  set b := 2 * ⟪e, y⟫ with hb_def
  set a := (A₀ ^ q)⁻¹
  have ha : 0 ≤ a := by positivity
  have hpair := inv_pow_add_inv_pow_ge q hA hb
  have htA : t / A₀ ≤ t := div_le_self ht hA₀1
  -- `A^{−q} ≥ A₀^{−q}(1 − q t)`
  have hb1 : a * (1 - q * t) ≤ (A ^ q)⁻¹ :=
    le_trans (by gcongr) (inv_pow_add_ge q hA₀p ht)
  -- `A^{−q−2} ≥ A₀^{−q}/8`
  have hb2 : a / 8 ≤ (A ^ (q + 2))⁻¹ := by
    refine le_trans ?_ (inv_pow_add_ge (q + 2) hA₀p ht)
    have hqt : ((q + 2 : ℕ) : ℝ) * (t / A₀) ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hy
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left htA (by positivity : (0 : ℝ) ≤ q + 2)]
    have hsq : (1 : ℝ) / 4 ≤ (A₀ ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
    rw [pow_add, mul_inv, mul_assoc]
    calc a / 8 = a * (1 / 4 * (1 / 2)) := by ring
      _ ≤ _ := by gcongr; linarith
  have hsum : (A ^ q)⁻¹ * (2 + q * (q - 1) * (b / A) ^ 2) =
      2 * (A ^ q)⁻¹ + q * (q - 1) * b ^ 2 * (A ^ (q + 2))⁻¹ := by
    rw [pow_add]; field_simp
  have h3 := mul_le_mul_of_nonneg_left hb2
    (mul_nonneg (natCast_mul_sub_one_nonneg q) (sq_nonneg b))
  rw [secondDiff, h1, h2, show barrierFn q ε e = a by simp only [barrierFn, he, one_pow, a, A₀]]
  calc a * (q * ((q - 1) * ⟪e, y⟫ ^ 2 / 2 - 2 * t)) =
        2 * (a * (1 - q * t)) + q * (q - 1) * b ^ 2 * (a / 8) - 2 * a := by rw [hb_def]; ring
    _ ≤ _ := by linarith

/-! ### The symmetric second moment -/

/-- Integrals of `⟪e, y⟫² |y|^{−d−σ}` over balls are invariant under linear isometries. -/
theorem integral_inner_sq_isometry (σ r : ℝ) (T : E ≃ₗᵢ[ℝ] E) (e : E) :
    ∫ y in ball (0 : E) r, ⟪T e, y⟫ ^ 2 * nlKernel d σ y =
      ∫ y in ball (0 : E) r, ⟪e, y⟫ ^ 2 * nlKernel d σ y := by
  rw [← (T.measurePreserving.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding _ _),
    show T ⁻¹' ball 0 r = ball 0 r by ext; simp]
  simp only [T.inner_map_map, nlKernel, T.norm_map]

/-- `⟪e, y⟫² |y|^{−d−σ}` is integrable on balls for `σ < 2`. -/
theorem integrableOn_inner_sq_kernel (hd : 0 < d) {σ r : ℝ} (hσ : σ < 2) (hr : 0 < r)
    (e : E) :
    IntegrableOn (fun y : E ↦ ⟪e, y⟫ ^ 2 * nlKernel d σ y) (ball 0 r) := by
  refine ((integrableOn_ball_kernel_sq hd hσ hr).const_mul (‖e‖ ^ 2)).mono'
    (((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable.mul
      (measurable_nlKernel σ).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (nlKernel_nonneg σ y)), ← mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (sq_le_sq.2 ?_) (nlKernel_nonneg σ y)
  simpa using abs_real_inner_le_norm e y

/-- **Symmetry**: `∫_{B_r} ⟪e, y⟫² |y|^{−d−σ} dy = (1/d) ∫_{B_r} |y|² |y|^{−d−σ} dy` for
`|e| = 1`. -/
theorem integral_inner_sq_kernel (hd : 0 < d) {σ r : ℝ} (hσ : σ < 2) (hr : 0 < r) {e : E}
    (he : ‖e‖ = 1) :
    ∫ y in ball (0 : E) r, ⟪e, y⟫ ^ 2 * nlKernel d σ y =
      (1 / d) * ∫ y in ball (0 : E) r, ‖y‖ ^ 2 * nlKernel d σ y := by
  set b := stdOrthonormalBasis ℝ E
  have hJ (i) : ∫ y in ball (0 : E) r, ⟪b i, y⟫ ^ 2 * nlKernel d σ y =
      ∫ y in ball (0 : E) r, ⟪e, y⟫ ^ 2 * nlKernel d σ y := by
    have := integral_inner_sq_isometry σ r ((ℝ ∙ (e - b i))ᗮ.reflection) e
    rwa [Submodule.reflection_sub (he.trans (b.norm_eq_one i).symm)] at this
  have hsum : ∫ y in ball (0 : E) r, ‖y‖ ^ 2 * nlKernel d σ y =
      ∑ i, ∫ y in ball (0 : E) r, ⟪b i, y⟫ ^ 2 * nlKernel d σ y := by
    rw [← integral_finsetSum _ fun i _ ↦ integrableOn_inner_sq_kernel hd hσ hr (b i)]
    simp_rw [← Finset.sum_mul, b.sum_sq_inner_right]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hsum, Finset.sum_congr rfl fun i _ ↦ hJ i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, finrank_euclideanSpace_fin, nsmul_eq_mul]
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
    ((contDiff_barrierFn q hε).continuous.locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall 0 (1 / 2))).mono_set ball_subset_closedBall
  have hf0 : 0 ≤ᵐ[volume.restrict (ball (0 : E) (1 / 2))] barrierFn q ε :=
    .of_forall fun z ↦ barrierFn_nonneg hε z
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf0 hint.aestronglyMeasurable,
    ← ENNReal.ofReal_le_iff_le_toReal ((hasFiniteIntegral_iff_ofReal hf0).1
      hint.hasFiniteIntegral).ne]
  have hring (j : ℕ) (hj : j < K) : ENNReal.ofReal (ω / 2 ^ (q + 1)) ≤
      ∫⁻ z in dyRing d (1 / 2) j, ENNReal.ofReal (barrierFn q ε z) := by
    set ρ : ℝ := 1 / 2 / 2 ^ j
    have hρ : 0 < ρ := by positivity
    have e : ρ = (1 / 2) ^ (j + 1) := by simp only [ρ, one_div, inv_pow, pow_succ]; field_simp
    have hρ1 : ρ ≤ 1 := e ▸ pow_le_one₀ (by norm_num) (by norm_num)
    have hερ : ε ≤ ρ ^ 2 := by
      refine hεK.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hj).trans_eq ?_)
      rw [e, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hm (z : E) (hz : z ∈ dyRing d (1 / 2) j) : ((2 * ρ ^ 2) ^ q)⁻¹ ≤ barrierFn q ε z := by
      have hz1 : ‖z‖ < ρ := hz.2
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ q)
      nlinarith [norm_nonneg z]
    have h1 : 1 ≤ (ρ ^ (2 * q))⁻¹ * ρ ^ d := by
      rw [inv_mul_eq_div, one_le_div (by positivity)]; exact pow_le_pow_of_le_one hρ.le hρ1 hq
    calc ENNReal.ofReal (ω / 2 ^ (q + 1))
        ≤ ENNReal.ofReal ((2 * ρ ^ 2) ^ q)⁻¹ * ENNReal.ofReal (ω * ρ ^ d / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_right (by positivity) h1).trans_eq ?_)
          rw [mul_pow, ← pow_mul, pow_succ]; field_simp
      _ ≤ ENNReal.ofReal ((2 * ρ ^ 2) ^ q)⁻¹ * volume (dyRing d (1 / 2) j) := by
          gcongr; exact volume_dyRing_ge hd (by norm_num) j
      _ = ∫⁻ z in dyRing d (1 / 2) j, ENNReal.ofReal ((2 * ρ ^ 2) ^ q)⁻¹ :=
          (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' (measurableSet_dyRing _ _) fun z hz ↦
          ENNReal.ofReal_le_ofReal (hm z hz)
  have hsub : dyAnnulus d (1 / 2) K ⊆ ball (0 : E) (1 / 2) := fun z hz ↦ mem_ball_zero_iff.2 hz.2
  refine le_trans ?_ (lintegral_mono_set hsub)
  rw [lintegral_dyAnnulus (by norm_num), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]
  simpa using Finset.card_nsmul_le_sum (Finset.range K) _ _ fun j hj ↦
    hring j (Finset.mem_range.1 hj)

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

/-- **The near part**: at a unit vector, if `λ c ≥ 6 d Λ`, the integral of
`(λ c ⟪e, y⟫²/2 − 2Λ|y|²) |y|^{−d−σ}` over `B_r` is at least `Λ d |B_1| r^{2−σ} / (2 − σ)`. -/
private theorem le_integral_ball_inner_sq_sub (hd : 0 < d) {lam Lam σ r c : ℝ} (hσ : σ < 2)
    (hr : 0 < r) {e : E} (he : ‖e‖ = 1) (hc : 3 * Lam ≤ lam * c / (2 * d)) :
    IntegrableOn (fun y : E ↦ (lam * (c * ⟪e, y⟫ ^ 2 / 2) - Lam * (2 * ‖y‖ ^ 2)) *
      nlKernel d σ y) (ball 0 r) ∧
    Lam * (d * volume.real (ball (0 : E) 1) * r ^ (2 - σ)) ≤
      (2 - σ) * ∫ y in ball (0 : E) r,
        (lam * (c * ⟪e, y⟫ ^ 2 / 2) - Lam * (2 * ‖y‖ ^ 2)) * nlKernel d σ y := by
  have h1 := (integrableOn_inner_sq_kernel hd hσ hr e).const_mul (lam * c / 2)
  have h2 := (integrableOn_ball_kernel_sq hd hσ hr).const_mul (2 * Lam)
  have h (y : E) : (lam * (c * ⟪e, y⟫ ^ 2 / 2) - Lam * (2 * ‖y‖ ^ 2)) * nlKernel d σ y =
      lam * c / 2 * (⟪e, y⟫ ^ 2 * nlKernel d σ y) - 2 * Lam * (‖y‖ ^ 2 * nlKernel d σ y) := by
    ring
  simp_rw [h]
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_inner_sq_kernel hd hσ hr he, ← integral_ball_kernel_sq hd hσ hr]
  set J := ∫ y in ball (0 : E) r, ‖y‖ ^ 2 * nlKernel d σ y
  have hJ : 0 ≤ (2 - σ) * J := by rw [integral_ball_kernel_sq hd hσ hr]; positivity
  calc Lam * ((2 - σ) * J) ≤ (lam * c / (2 * d) - 2 * Lam) * ((2 - σ) * J) :=
        mul_le_mul_of_nonneg_right (by linarith) hJ
    _ = _ := by field_simp

/-- **The singular part**: on `B_{1/2}(−e)`, `|e| = 1`, the kernel is at least `(3/2)^{−d−2}`, so
the integral of `f(e + y) |y|^{−d−σ}` over `|y| ≥ r`, `r ≤ 1/2`, controls the one of `f` over
`B_{1/2}`. -/
private theorem le_integral_compl_ball_comp_add {σ r : ℝ} (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2)
    (hr : r ≤ 1 / 2) {e : E} (he : ‖e‖ = 1) {f : E → ℝ} (hf0 : ∀ z, 0 ≤ f z)
    (hf : IntegrableOn f (ball 0 (1 / 2)))
    (hfk : IntegrableOn (fun y ↦ f (e + y) * nlKernel d σ y) (ball 0 r)ᶜ) :
    (3 / 2) ^ (-((d : ℝ) + 2)) * ∫ z in ball (0 : E) (1 / 2), f z ≤
      ∫ y in (ball (0 : E) r)ᶜ, f (e + y) * nlKernel d σ y := by
  have hsub : ball (-e) (1 / 2) ⊆ (ball (0 : E) r)ᶜ := fun y hy ↦ by
    rw [mem_ball_iff_norm, sub_neg_eq_add] at hy
    have := norm_sub_le (y + e) y
    rw [add_sub_cancel_left, he] at this
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    linarith
  refine le_trans ?_ (setIntegral_mono_set hfk (.of_forall fun y ↦ mul_nonneg (hf0 _)
    (nlKernel_nonneg σ y)) (Filter.Eventually.of_forall hsub))
  have hT := measurePreserving_add_left (volume : Measure E) e
  have hT' := measurableEmbedding_addLeft e
  have hpre : (e + ·) ⁻¹' ball (0 : E) (1 / 2) = ball (-e) (1 / 2) := by
    rw [preimage_add_ball, zero_sub]
  rw [← hT.integrableOn_comp_preimage hT', hpre] at hf
  rw [← hT.setIntegral_preimage_emb hT', hpre, mul_comm, ← integral_mul_const]
  refine setIntegral_mono_on (hf.mul_const _) (hfk.mono_set hsub) measurableSet_ball fun y hy ↦
    mul_le_mul_of_nonneg_left ?_ (hf0 _)
  rw [mem_ball_iff_norm, sub_neg_eq_add] at hy
  have h1 := norm_sub_le (y + e) e
  have h2 := norm_sub_le (y + e) y
  rw [add_sub_cancel_right, he] at h1
  rw [add_sub_cancel_left, he] at h2
  calc (3 / 2 : ℝ) ^ (-((d : ℝ) + 2)) ≤ (3 / 2) ^ (-((d : ℝ) + σ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ ‖y‖ ^ (-((d : ℝ) + σ)) := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
        (neg_nonpos.2 (by positivity))

/-- **The part away from the origin**: for `f ≥ 0` the integral of `m⁻(δ(f, x, y)) |y|^{−d−σ}` over
`|y| ≥ r` is at least `λ ∫ f(x + y) |y|^{−d−σ} dy` up to a multiple of `f(x)`. -/
private theorem le_integral_compl_ball_pucciMinusFn (hd : 0 < d) {lam Lam σ r : ℝ} (hσ : 0 < σ)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hr : 0 < r) {f : E → ℝ} (hf0 : ∀ z, 0 ≤ f z) {x : E}
    (hG : IntegrableOn (fun y ↦ f (x + y) * nlKernel d σ y) (ball 0 r)ᶜ)
    (hF : IntegrableOn (fun y ↦ pucciMinusFn lam Lam (secondDiff f x y) * nlKernel d σ y)
      (ball 0 r)ᶜ) :
    lam * (∫ y in (ball (0 : E) r)ᶜ, f (x + y) * nlKernel d σ y) -
        2 * Lam * f x * (d * volume.real (ball (0 : E) 1) * r ^ (-σ) / σ) ≤
      ∫ y in (ball (0 : E) r)ᶜ, pucciMinusFn lam Lam (secondDiff f x y) * nlKernel d σ y := by
  have hk := integrableOn_compl_ball_kernel hd hσ hr
  rw [← integral_compl_ball_kernel hd hσ hr, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hG.const_mul lam) (hk.const_mul _)]
  refine setIntegral_mono ((hG.const_mul lam).sub (hk.const_mul _)) hF fun y ↦ ?_
  have h : lam * f (x + y) - 2 * Lam * f x ≤ pucciMinusFn lam Lam (secondDiff f x y) := by
    rw [secondDiff]
    linarith [le_pucciMinusFn_sub hlL (add_nonneg (hf0 (x + y)) (hf0 (x - y)))
      (mul_nonneg zero_le_two (hf0 x)), mul_nonneg hl (hf0 (x - y))]
  exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right h (nlKernel_nonneg σ y))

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
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hω : 0 < volume.real (ball (0 : E) 1) := volume_real_ball_pos d
  -- the parameters `q`, `r`, `K`
  obtain ⟨q, hq1, hqd, hkey⟩ : ∃ q : ℕ, 1 ≤ q ∧ d ≤ 2 * q ∧
      3 * Lam ≤ lam * ((q : ℝ) - 1) / (2 * d) := by
    refine ⟨⌈6 * d * Lam / lam⌉₊ + d + 1, by omega, by omega, ?_⟩
    have := Nat.le_ceil (6 * d * Lam / lam)
    rw [div_le_iff₀ hl] at this
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  obtain ⟨r, hr, hr4, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ r ^ 2 ≤ 1 / (2 * (q + 2)) := by
    have h : (1 : ℝ) / (2 * (q + 2)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ⟨1 / (2 * (q + 2)), by positivity, h, pow_le_of_le_one (by positivity)
      (by linarith) two_ne_zero⟩
  set D := d * volume.real (ball (0 : E) 1)
  have hD : 0 < D := mul_pos hd0 hω
  set τ : ℝ := q * r ^ 4 * σ₀ / 2 with hτ_def
  set c₃ : ℝ := (3 / 2) ^ (-((d : ℝ) + 2))
  have hc₃ : 0 < c₃ := by positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (4 * Lam * D / (σ₀ * r ^ 2) /
    (τ * lam * c₃ * (volume.real (ball (0 : E) 1) / 2 ^ (q + 1))))
  rw [div_le_iff₀ (by positivity)] at hK
  refine ⟨q, (1 / 4) ^ K, hq1, by positivity, pow_le_one₀ (by norm_num) (by norm_num),
    fun σ hσ hσ2 ε hε hεK e he ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have h2σ : 0 < 2 - σ := by linarith
  have hε1 : ε ≤ 1 := hεK.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hunit (y : E) := secondDiff_barrierFn_unit q hε hε1 he (y := y)
  obtain ⟨hfint, hflow⟩ := integral_barrierFn_ge hd hqd hε hεK (d := d)
  have hfw := integrableWeighted_barrierFn (d := d) q hε hσ0
  have hF := integrable_comp_secondDiff_of_contDiffAt hd hσ0 hσ2 hL.le
    (abs_pucciMinusFn_le hl.le hlL) pucciMinusFn_continuous hfw
    (contDiff_barrierFn q hε).contDiffAt (x := e)
  have hf0 : ∀ z : E, 0 ≤ barrierFn q ε z := barrierFn_nonneg hε
  have hfe : barrierFn q ε e = ((1 + ε) ^ q)⁻¹ := by simp only [barrierFn, he, one_pow]
  set f := barrierFn (d := d) q ε
  set A : ℝ := ((1 + ε) ^ q)⁻¹
  have hA : 0 < A := by positivity
  have hA1 : A ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  -- the near part
  obtain ⟨hP, hPle⟩ := le_integral_ball_inner_sq_sub hd hσ2 hr he hkey
  have h1 := setIntegral_mono_on (hP.const_mul (A * q)) hF.integrableOn measurableSet_ball
    fun y hy ↦ by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ y)
      refine (mul_le_mul_of_nonneg_left (le_pucciMinusFn_sub hlL (div_nonneg (mul_nonneg
        (sub_nonneg.2 hq0) (sq_nonneg _)) zero_le_two) (by positivity)) (by positivity)).trans ?_
      rw [← pucciMinusFn_mul (by positivity), mul_assoc A]
      exact pucciMinusFn_mono hl.le hL.le (hunit y
        ((pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.1 hy).le 2).trans hr2))
  rw [integral_const_mul] at h1
  -- the singular part and the far part
  have hG : IntegrableOn (fun y ↦ f (e + y) * nlKernel d σ y) (ball 0 r)ᶜ := by
    simpa only [one_smul] using hfw.integrableOn_compl_ball hσ0.le e hr 1 abs_one
  have h2 := le_integral_compl_ball_pucciMinusFn hd hσ0 hl.le hlL hr hf0 hG hF.integrableOn
  rw [hfe] at h2
  have h3 := le_integral_compl_ball_comp_add hσ0.le hσ2.le (by linarith) he hf0 hfint hG
  rw [nonlocalPucciMinus_eq, ← integral_add_compl measurableSet_ball hF]
  set I₁ := ∫ y in ball (0 : E) r,
    (lam * ((q - 1) * ⟪e, y⟫ ^ 2 / 2) - Lam * (2 * ‖y‖ ^ 2)) * nlKernel d σ y
  set I₂ := ∫ y in (ball (0 : E) r)ᶜ, f (e + y) * nlKernel d σ y
  have hI₂ : 4 * Lam * D / (σ₀ * r ^ 2) ≤ τ * (lam * I₂) := by
    calc _ ≤ τ * (lam * (c₃ * (K * (volume.real (ball (0 : E) 1) / 2 ^ (q + 1))))) :=
          hK.trans_eq (by ring)
      _ ≤ τ * (lam * (c₃ * ∫ z in ball (0 : E) (1 / 2), f z)) := by gcongr
      _ ≤ _ := by gcongr
  have hI₂0 : 0 ≤ lam * I₂ :=
    mul_nonneg hl.le (integral_nonneg fun y ↦ mul_nonneg (hf0 _) (nlKernel_nonneg σ y))
  have hI₁ : A * q * Lam * (D * r ^ (2 - σ)) ≤ (2 - σ) * (A * q * I₁) := by
    linarith [mul_le_mul_of_nonneg_left hPle (by positivity : 0 ≤ A * q)]
  -- the far part is controlled by the near part or by the singular part
  have hcase : 2 * Lam * A * (2 - σ) * (D * r ^ (-σ) / σ) ≤
      (2 - σ) * (A * q * I₁) + (2 - σ) * (lam * I₂) := by
    rcases le_or_gt (2 - σ) τ with hτ | hτ
    · have := barrier_case_near hA.le hL.le hD.le hσ0 hσ hσ₀.le hr (by linarith)
        (by positivity : (0 : ℝ) ≤ q) hτ_def hτ (by positivity : 0 ≤ r ^ (-σ))
      rw [← Real.rpow_two, ← Real.rpow_add hr, ← sub_eq_add_neg] at this
      linarith [mul_nonneg h2σ.le hI₂0]
    · refine (barrier_case_far hA1 hL.le hD.le hσ0 hσ hσ₀ hσ2 hr ?_ (by positivity) hτ.le hI₂
        hI₂0).trans (le_add_of_nonneg_left (le_trans (by positivity) hI₁))
      rw [← Real.rpow_two, ← Real.rpow_neg hr.le]
      exact Real.rpow_le_rpow_of_exponent_ge hr (by linarith) (neg_le_neg hσ2.le)
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h2σ.le
  linarith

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
  have hs : 0 < ‖w‖ := by linarith
  have h1 := nonlocalPucciMinus_comp_affine σ lam Lam (barrierFn q ε) 0 hs (‖w‖⁻¹ • w)
  simp_rw [zero_add, barrierFn_smul q hs, smul_inv_smul₀ hs.ne'] at h1
  rw [nonlocalPucciMinus_const_mul _ _ _ _ (by positivity)] at h1
  refine (mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos hs σ)).1 (h1 ▸ mul_nonneg
    (by positivity) (hkey _ (by positivity) ((div_le_self hε.le (one_le_pow₀ hw)).trans hεε₁) _ ?_))
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne']

/-- **Uniform lower bound**: `𝓜⁻ f_ε ≥ −Λ κ d |B_1| (32 + 4/σ₀)` everywhere, with
`κ = max (q ε^{−q−1}/16) ε^{−q}`. -/
theorem nonlocalPucciMinus_barrierFn_ge (hd : 0 < d) {σ₀ σ lam Lam ε : ℝ} {q : ℕ}
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (hσ2 : σ < 2) (hl : 0 < lam) (hlL : lam ≤ Lam) (hε : 0 < ε)
    (w : E) :
    -(Lam * max (2 * q * ((ε ^ q)⁻¹ * ε⁻¹) / 32) ((ε ^ q)⁻¹) *
      (d * volume.real (ball (0 : E) 1) * (32 + 4 / σ₀))) ≤
      nonlocalPucciMinus σ lam Lam (barrierFn q ε) w := by
  have hL : 0 < Lam := hl.trans_le hlL
  have hF := integrable_comp_secondDiff_of_contDiffAt hd (hσ₀.trans_le hσ) hσ2 hL.le
    (abs_pucciMinusFn_le hl.le hlL) pucciMinusFn_continuous
    (integrableWeighted_barrierFn q hε (hσ₀.trans_le hσ)) (contDiff_barrierFn q hε).contDiffAt
    (x := w)
  set κ := max (2 * q * ((ε ^ q)⁻¹ * ε⁻¹) / 32) ((ε ^ q)⁻¹)
  have hκ : 0 ≤ κ := le_max_of_le_right (by positivity)
  obtain ⟨hβint, hβ⟩ := integral_tailBound_le hd hσ₀ hσ hσ2 (d := d)
  have hmono := integral_mono (hβint.const_mul (-(Lam * κ))) hF fun y ↦ by
    have hδ : max (-secondDiff (barrierFn q ε) w y) 0 ≤
        κ * ((ball (0 : E) 1).indicator (fun y ↦ 32 * ‖y‖ ^ 2) y +
          (ball (0 : E) 1)ᶜ.indicator (fun _ ↦ (2 : ℝ)) y) := by
      by_cases hy : y ∈ ball (0 : E) 1
      · simp only [hy, indicator_of_mem, mem_compl_iff, not_true_eq_false, not_false_eq_true,
          indicator_of_notMem, add_zero]
        refine max_le ?_ (by positivity)
        nlinarith [secondDiff_barrierFn_ge q hε w y, mul_le_mul_of_nonneg_right
          (le_max_left _ _ : 2 * q * ((ε ^ q)⁻¹ * ε⁻¹) / 32 ≤ κ) (sq_nonneg ‖y‖)]
      · simp only [hy, indicator_of_mem, mem_compl_iff, not_false_eq_true, indicator_of_notMem,
          zero_add]
        refine max_le ?_ (by positivity)
        rw [secondDiff]
        linarith [barrierFn_nonneg (q := q) hε (w + y), barrierFn_nonneg (q := q) hε (w - y),
          barrierFn_le (q := q) hε w, (le_max_right _ _ : (ε ^ q)⁻¹ ≤ κ)]
    rw [← add_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ y)
    have := mul_le_mul_of_nonneg_left hδ hL.le
    rw [pucciMinusFn]
    linarith [mul_nonneg hl.le (le_max_right (secondDiff (barrierFn q ε) w y) 0)]
  rw [integral_const_mul] at hmono
  rw [nonlocalPucciMinus_eq]
  linarith [mul_le_mul_of_nonneg_left hmono (by linarith : 0 ≤ 2 - σ),
    mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ Lam * κ)]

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
  obtain ⟨q, ε, hq1, hε, -, hkey⟩ := barrier_key d hd hl hlL hσ₀
  have hL : 0 < Lam := hl.trans_le hlL
  set f := barrierFn (d := d) q ε
  have hf0 : ∀ z, 0 ≤ f z := barrierFn_nonneg hε
  have hfB : ∀ z, f z ≤ (ε ^ q)⁻¹ := barrierFn_le hε
  have hfcd : ContDiff ℝ 2 f := contDiff_barrierFn q hε
  set R : ℝ := 1 / ρ₁ with hR_def
  have hR : 2 < R := by rw [hR_def, lt_div_iff₀ hρ₁]; linarith
  have hfR {x y : E} (h : ‖x‖ ≤ ‖y‖) : f (R • y) ≤ f (R • x) :=
    barrierFn_anti hε (by rw [norm_smul, norm_smul]; gcongr)
  have := nontrivial_euclidean hd
  obtain ⟨e₁, he₁⟩ := exists_norm_eq E zero_le_one
  obtain ⟨e₂, he₂⟩ := exists_norm_eq E one_half_pos.le
  have hF : f (R • e₁) < f (R • e₂) := by
    refine inv_strictAnti₀ (by positivity) (pow_lt_pow_left₀ ?_ (by positivity) (by omega))
    rw [norm_smul, norm_smul, he₁, he₂, Real.norm_of_nonneg (by linarith)]
    nlinarith
  set c : ℝ := 2 / (f (R • e₂) - f (R • e₁)) with hc_def
  have hc : 0 < c := div_pos two_pos (by linarith)
  set Ψ : E → ℝ := fun x ↦ c * (f (R • x) - f (R • e₁))
  set C' : ℝ := Lam * max (2 * q * ((ε ^ q)⁻¹ * ε⁻¹) / 32) ((ε ^ q)⁻¹) *
    (d * volume.real (ball (0 : E) 1) * (32 + 4 / σ₀))
  have hC' : 0 ≤ C' := by positivity
  have hΨcd : ContDiff ℝ 2 Ψ :=
    contDiff_const.mul ((hfcd.comp (contDiff_id.const_smul R)).sub contDiff_const)
  have hΨle (x : E) : |Ψ x| ≤ c * (ε ^ q)⁻¹ := by
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left
      (abs_sub_le_of_nonneg_of_le (hf0 _) (hfB _) (hf0 _) (hfB _)) hc.le
  have hΦΨ (x : E) (hx : x ∈ ball (0 : E) 1) : max (Ψ x) 0 = Ψ x :=
    max_eq_left (mul_nonneg hc.le (sub_nonneg.2 (hfR (he₁ ▸ (mem_ball_zero_iff.1 hx).le))))
  refine ⟨fun x ↦ max (Ψ x) 0, Ψ, c * (R ^ 2 * C'), c * (ε ^ q)⁻¹, by positivity,
    hΨcd.continuous.max continuous_const, hΨcd,
    fun x ↦ ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hΨle x)) (by positivity)⟩,
    fun x hx ↦ max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc.le
      (sub_nonpos.2 (hfR (he₁.trans_le hx)))), hΦΨ, fun x hx ↦ ?_, fun σ hσ hσ2 x hx ↦ ?_⟩
  · -- `Φ ≥ 2` on `B_{1/2}`
    refine le_trans ?_ (le_max_left _ _)
    calc (2 : ℝ) = c * (f (R • e₂) - f (R • e₁)) := (div_mul_cancel₀ _ (by linarith)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (sub_le_sub_right (hfR (he₂ ▸ (mem_ball_zero_iff.1 hx).le)) _) hc.le
  · have hσ0 : 0 < σ := hσ₀.trans_le hσ
    have hint {u : E → ℝ} (hu : IntegrableWeighted σ u) (hux : ContDiffAt ℝ 2 u x) :=
      integrable_comp_secondDiff_of_contDiffAt hd hσ0 hσ2 hL.le (abs_pucciMinusFn_le hl.le hlL)
        pucciMinusFn_continuous hu hux
    have hΨw : IntegrableWeighted σ Ψ :=
      integrableWeighted_of_bounded hσ0 hΨcd.continuous.aestronglyMeasurable hΨle
    have hcmp := nonlocalPucciMinus_le_of_touch hσ2.le hl.le hL.le (fun z ↦ le_max_left (Ψ z) 0)
      (hΦΨ x hx) (hint (hΨw.mono (hΨcd.continuous.max continuous_const).aestronglyMeasurable
        fun z ↦ abs_max_le_max_abs_abs.trans (by simp)) (hΨcd.contDiffAt.congr_of_eventuallyEq
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) hΦΨ))) (hint hΨw hΨcd.contDiffAt)
    -- `𝓜⁻ Ψ(x) = c R^σ 𝓜⁻ f(R x)`
    have hΨeq : nonlocalPucciMinus σ lam Lam Ψ x =
        c * (R ^ σ * nonlocalPucciMinus σ lam Lam f (R • x)) := by
      have h : Ψ = fun z ↦ c * f (0 + R • z) + -(c * f (R • e₁)) :=
        funext fun z ↦ by simp only [Ψ, zero_add]; ring
      rw [h, nonlocalPucciMinus_add_const, nonlocalPucciMinus_const_mul _ _ _ _ hc.le,
        nonlocalPucciMinus_comp_affine _ _ _ _ _ (by linarith : 0 < R), zero_add]
    rw [hΨeq] at hcmp
    have hRσ0 : 0 < R ^ σ := Real.rpow_pos_of_pos (by linarith) σ
    refine ⟨le_trans ?_ hcmp, fun hxρ ↦ le_trans (mul_nonneg hc.le (mul_nonneg hRσ0.le
      (nonlocalPucciMinus_barrierFn_nonneg hε le_rfl (hkey σ hσ hσ2) ?_))) hcmp⟩
    · have hRσ : R ^ σ ≤ R ^ 2 := by
        rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hσ2.le
      have h1 := mul_le_mul_of_nonneg_left
        (nonlocalPucciMinus_barrierFn_ge hd hσ₀ hσ hσ2 hl hlL hε (R • x) (q := q)) hRσ0.le
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hRσ hC']) hc.le
    · rwa [norm_smul, Real.norm_of_nonneg (by linarith), hR_def, one_div_mul_eq_div, one_le_div hρ₁]

end EllipticRegularity
