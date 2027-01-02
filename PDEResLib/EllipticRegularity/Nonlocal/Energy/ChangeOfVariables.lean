import PDEResLib.EllipticRegularity.Foundations.Tail.Fractional
import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine

/-!
# Change of variables and tail bounds on Euclidean balls

Elementary tools for the fractional De Giorgi classes (`Nonlocal/Energy/Class.lean`), in
`E = EuclideanSpace ℝ (Fin d)`, for the affine maps `T(y) = z + r y`, `r > 0` (the general changes
of variables are in `Foundations/Geometry/Affine.lean`):

* `fractionalTail_comp_affine` — `Tail(v ∘ T; c, ρ) = Tail(v; z + r c, r ρ)`;
* `fractionalTail_le_of_le` — `Tail(v; z, r) ≤ (r/r')^{2s} Tail(v; z, r')` for `r' ≤ r`;
* `gagliardo_comp_affine`, `goodTerm_comp_affine` — the Gagliardo double integral on balls and
  the good term `∫_{B} f(x) ∫ g(y) |x − y|^q dy dx` pick up the factor `r^{2d+q}`;
* `fractionalTail_le_of_ae_eq_zero` — if `v = 0` a.e. on `B_R(z)`, then
  `Tail(v; z, r) ≤ Tail(v; z, R)` for `r ≤ R`;
* `fractionalTail_le_of_dist_le` — if `v = 0` a.e. on `B_R(x)`, then `Tail(v; z, ρ)` is bounded by
  `Tail(v; x, R)` for `z ∈ B_R(x)`.
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Scaling of the tail at any centre**: `Tail(v(z + r ·); c, ρ) = Tail(v; z + r c, r ρ)`. -/
theorem fractionalTail_comp_affine {s : ℝ} (v : E → ℝ) (z c : E) {r : ℝ} (hr : 0 < r) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    fractionalTail d s (fun y ↦ v (z + r • y)) c ρ = fractionalTail d s v (z + r • c) (r * ρ) := by
  have h1 := fractionalTail_scale (s := s) (fun y ↦ v (z + r • y)) c one_pos hρ
  have h2 := fractionalTail_scale (s := s) v (z + r • c) hr hρ
  rw [one_mul] at h1
  rw [← h1, ← h2]
  congr 1
  funext w
  simp only [one_smul, smul_add, add_assoc]

/-- `Tail(v; z, r) ≤ (r/r')^{2s} Tail(v; z, r')` for `0 < r' ≤ r`. -/
theorem fractionalTail_le_of_le {s : ℝ} (v : E → ℝ) (z : E) {r r' : ℝ}
    (hr' : 0 < r') (hrr : r' ≤ r) :
    fractionalTail d s v z r ≤ ENNReal.ofReal ((r / r') ^ (2 * s)) * fractionalTail d s v z r' := by
  rw [fractionalTail_eq, fractionalTail_eq, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (hr'.le.trans hrr) hr'.le) _),
    Real.div_rpow (by linarith) hr'.le, div_mul_cancel₀ _ (by positivity), tailIntegral,
    tailIntegral]
  exact mul_le_mul' le_rfl
    (lintegral_mono_set (Set.compl_subset_compl.mpr (ball_subset_ball hrr)))

/-- If `v = 0` a.e. on `B_R(z)`, then `Tail(v; z, r) ≤ Tail(v; z, R)` for `0 ≤ r ≤ R`, `s ≥ 0`. -/
theorem fractionalTail_le_of_ae_eq_zero {s : ℝ} (hs : 0 ≤ s) {v : E → ℝ} {z : E} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hv : ∀ᵐ y ∂volume.restrict (ball z R), v y = 0) :
    fractionalTail d s v z r ≤ fractionalTail d s v z R := by
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr hrR (by positivity))) ?_
  rw [← lintegral_indicator measurableSet_ball.compl,
    ← lintegral_indicator measurableSet_ball.compl]
  refine lintegral_mono_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hv] with y hy
  by_cases h : y ∈ ball z R
  · simp [Set.indicator, hy h]
  · rw [Set.indicator_of_mem (Set.mem_compl h)]
    exact Set.indicator_le_self _ _ y

/-- `|T x − T y|^q = r^q |x − y|^q` for `T y = z + r y`, `r ≥ 0`. -/
theorem norm_affine_sub_rpow (z x y : E) {r : ℝ} (hr : 0 ≤ r) (q : ℝ) :
    ‖(z + r • x) - (z + r • y)‖ ^ q = r ^ q * ‖x - y‖ ^ q := by
  rw [norm_add_smul_sub_add_smul _ hr, Real.mul_rpow hr (norm_nonneg _)]

/-- **Scaling of the Gagliardo double integral on balls**:
`∫_{B_{rρ}} ∫_{B_{rρ}} |w(x) − w(y)|² |x − y|^q = r^{2d+q} ∫_{B_ρ} ∫_{B_ρ} |ŵ(x) − ŵ(y)|² |x −
y|^q`, `ŵ = w(z + r ·)`, balls centred at `z + r c` and `c`. -/
theorem gagliardo_comp_affine (w : E → ℝ) (z c : E) {r : ℝ} (hr : 0 < r) (ρ q : ℝ) :
    ∫⁻ x in ball (z + r • c) (r * ρ), ∫⁻ y in ball (z + r • c) (r * ρ),
        ENNReal.ofReal ((w x - w y) ^ 2 * ‖x - y‖ ^ q) =
      ENNReal.ofReal (r ^ d * r ^ d * r ^ q) * ∫⁻ x in ball c ρ, ∫⁻ y in ball c ρ,
        ENNReal.ofReal ((w (z + r • x) - w (z + r • y)) ^ 2 * ‖x - y‖ ^ q) := by
  rw [setLIntegral_ball_eq_comp_affine _ z c hr]
  simp_rw [setLIntegral_ball_eq_comp_affine
    (fun y ↦ ENNReal.ofReal ((w _ - w y) ^ 2 * ‖_ - y‖ ^ q)) z c hr,
    norm_affine_sub_rpow z _ _ hr.le, mul_left_comm _ (r ^ q),
    ENNReal.ofReal_mul (Real.rpow_nonneg hr.le q), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  ring

/-- **Comparison of kernels**: for `x ∈ B_ρ(x₀)` and `y ∉ B_r(x₀)` with `ρ < r`, the power
`|x − y|^{−q}` is at most `(r/(r − ρ))^q |y − x₀|^{−q}`. -/
theorem norm_sub_rpow_neg_le {V : Type*} [NormedAddCommGroup V] {x₀ x y : V} {ρ r q : ℝ}
    (hq : 0 ≤ q) (hρr : ρ < r) (hx : ‖x - x₀‖ ≤ ρ) (hy : r ≤ ‖y - x₀‖) :
    ‖x - y‖ ^ (-q) ≤ (r / (r - ρ)) ^ q * ‖y - x₀‖ ^ (-q) := by
  have hρ := (norm_nonneg _).trans hx
  have hr : 0 < r := hρ.trans_lt hρr
  have hrρ : 0 < r - ρ := sub_pos.2 hρr
  have hy0 : 0 < ‖y - x₀‖ := hr.trans_le hy
  have h : (r - ρ) / r * ‖y - x₀‖ ≤ ‖x - y‖ := by
    have h2 := norm_sub_norm_le (y - x₀) (x - x₀)
    rw [sub_sub_sub_cancel_right, norm_sub_rev y x] at h2
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    nlinarith
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.2 hq)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hy0.le, Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity), inv_div]

/-- **The tail at another centre**: if `v = 0` a.e. on `B_R(x)` and `|z − x| ≤ σ R` with `σ < 1`,
then `Tail(v; z, ρ) ≤ (ρ/R)^{2s} (1 − σ)^{−d−2s} Tail(v; x, R)`. -/
theorem fractionalTail_le_of_dist_le {s : ℝ} (hs : 0 ≤ s) {v : E → ℝ} {x z : E} {R ρ σ : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hσ1 : σ < 1) (hz : dist z x ≤ σ * R)
    (hv : ∀ᵐ y ∂volume.restrict (ball x R), v y = 0) :
    fractionalTail d s v z ρ ≤
      ENNReal.ofReal ((ρ / R) ^ (2 * s) * (1 - σ) ^ (-((d : ℝ) + 2 * s))) *
        fractionalTail d s v x R := by
  have hσ : 0 < 1 - σ := by linarith
  have hq : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have h1 : ∀ᵐ y : E, ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-((d : ℝ) + 2 * s))) ≤
      ENNReal.ofReal ((1 - σ) ^ (-((d : ℝ) + 2 * s))) * (ball x R)ᶜ.indicator
        (fun y ↦ ‖v y‖ₑ * ENNReal.ofReal (‖y - x‖ ^ (-((d : ℝ) + 2 * s)))) y := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hv] with y hy
    by_cases h : y ∈ ball x R
    · simp [hy h]
    · rw [Set.indicator_of_mem (Set.mem_compl h), mul_left_comm,
        ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      have h2 := norm_sub_rpow_neg_le hq (mul_lt_of_lt_one_left hR hσ1) (dist_eq_norm z x ▸ hz)
        (by simpa [dist_eq_norm] using h : R ≤ ‖y - x‖)
      rwa [norm_sub_rev, show R / (R - σ * R) = (1 - σ)⁻¹ by field_simp, Real.inv_rpow hσ.le,
        ← Real.rpow_neg hσ.le] at h2
  calc _ ≤ ENNReal.ofReal (ρ ^ (2 * s)) * _ :=
        mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans (lintegral_mono_ae h1))
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator
        measurableSet_ball.compl, fractionalTail, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        Real.div_rpow hρ hR.le]
      congr 2
      field_simp

/-- The tail is monotone for a.e. inequalities. -/
theorem fractionalTail_mono_ae {s : ℝ} {u v : E → ℝ} (huv : ∀ᵐ y : E, |u y| ≤ |v y|) (z : E)
    (r : ℝ) : fractionalTail d s u z r ≤ fractionalTail d s v z r := by
  refine mul_le_mul' le_rfl (lintegral_mono_ae ((ae_restrict_of_ae huv).mono fun y hy ↦ ?_))
  refine mul_le_mul' ?_ le_rfl
  simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hy

/-- The tail of `f` with `|f| ≤ |u| + c` a.e., if the tail of `u` is at most `t`. -/
theorem fractionalTail_le_ofReal_add {s : ℝ} {T : TailFunctional (euclidean d)}
    (hT : T.tail = fractionalTail d s) {f u : E → ℝ} {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (h : ∀ᵐ y : E, |f y| ≤ |u y| + c) (z : E) {r : ℝ} (hr : 0 < r)
    (hu : fractionalTail d s u z r ≤ ENNReal.ofReal t) :
    fractionalTail d s f z r ≤ ENNReal.ofReal (t + c * T.C) := by
  have hC := T.C_pos
  have h1 := T.tail_le_of_abs_le zero_le_one hc (f := fun y ↦ |u y| + c) (u := u)
    (fun y ↦ by rw [one_mul, abs_of_nonneg (by positivity : 0 ≤ |u y| + c)]) z hr
  rw [hT, ENNReal.ofReal_one, one_mul] at h1
  rw [ENNReal.ofReal_add ht (by positivity)]
  exact (fractionalTail_mono_ae (h.mono fun y hy ↦ hy.trans (le_abs_self _)) z r).trans
    (h1.trans (by gcongr))

/-- `|a₊| ≤ |b₊| + c` for `a ≤ b + c`, `c ≥ 0`. -/
theorem abs_max_zero_le_add {a b c : ℝ} (h : a ≤ b + c) (hc : 0 ≤ c) :
    |max a 0| ≤ |max b 0| + c := by
  rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])

/-- The tail of the positive part. -/
theorem fractionalTail_posPart_le {s : ℝ} (u : E → ℝ) (z : E) (r : ℝ) :
    fractionalTail d s (fun y ↦ max (u y) 0) z r ≤ fractionalTail d s u z r :=
  fractionalTail_mono (fun y ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)) z r

/-- `t₊² ≤ t²`. -/
theorem ofReal_posPart_sq_le (t : ℝ) : ENNReal.ofReal (max t 0 ^ 2) ≤ ENNReal.ofReal (t ^ 2) := by
  rw [← sq_abs t]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2)

/-- The integral of a function which is at most `c` a.e. on a set of measure at most `V`. -/
theorem setLIntegral_ofReal_le {f : E → ℝ} {S : Set E} {c V : ℝ} (hc : 0 ≤ c)
    (hf : ∀ᵐ x ∂volume.restrict S, f x ≤ c) (hV : volume S ≤ ENNReal.ofReal V) :
    ∫⁻ x in S, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (c * V) := by
  refine (lintegral_mono_ae (hf.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)).trans ?_
  rw [setLIntegral_const, ENNReal.ofReal_mul hc]
  gcongr

/-- Square integrability on `B_r(z)` in the coordinates `x = z + r y`. -/
theorem lintegral_sq_comp_affine_lt_top {u : E → ℝ} {z : E} {r : ℝ} (hr : 0 < r)
    (hu : ∫⁻ x in ball z r, ENNReal.ofReal (u x ^ 2) < ⊤) :
    ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (u (z + r • x) ^ 2) < ⊤ := by
  have h := setLIntegral_ball_eq_comp_affine (fun x ↦ ENNReal.ofReal (u x ^ 2)) z 0 hr 1
  rw [smul_zero, add_zero, mul_one] at h
  exact ENNReal.lt_top_of_mul_ne_top_right (h ▸ hu.ne) (by simp [hr])

/-- **Scaling of the good term**:
`∫_{B_{rρ}} f(x) ∫_{ℝᵈ} g(y) |x − y|^q dy dx = r^{2d+q} ∫_{B_ρ} f̂(x) ∫_{ℝᵈ} ĝ(y) |x − y|^q dy dx`.
-/
theorem goodTerm_comp_affine (f g : E → ℝ) (z c : E) {r : ℝ} (hr : 0 < r) (ρ q : ℝ) :
    ∫⁻ x in ball (z + r • c) (r * ρ), ENNReal.ofReal (f x) *
        ∫⁻ y, ENNReal.ofReal (g y * ‖x - y‖ ^ q) =
      ENNReal.ofReal (r ^ d * r ^ d * r ^ q) * ∫⁻ x in ball c ρ, ENNReal.ofReal (f (z + r • x)) *
        ∫⁻ y, ENNReal.ofReal (g (z + r • y) * ‖x - y‖ ^ q) := by
  rw [setLIntegral_ball_eq_comp_affine _ z c hr]
  simp_rw [lintegral_eq_comp_affine (fun y ↦ ENNReal.ofReal (g y * ‖_ - y‖ ^ q)) z hr,
    norm_affine_sub_rpow z _ _ hr.le, mul_left_comm _ (r ^ q),
    ENNReal.ofReal_mul (Real.rpow_nonneg hr.le q), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mul_left_comm (ENNReal.ofReal (f _)), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  ring

end EllipticRegularity
