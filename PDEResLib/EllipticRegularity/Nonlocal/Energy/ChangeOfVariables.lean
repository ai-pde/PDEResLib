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
  `Tail(v; z, r) ≤ Tail(v; z, R)` for `r ≤ R`.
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
  rw [fractionalTail_eq, fractionalTail_eq, tailIntegral, tailIntegral]
  have hR : r ^ (2 * s) ≤ R ^ (2 * s) := Real.rpow_le_rpow hr hrR (by positivity)
  set g : E → ENNReal := fun y ↦ ‖v y‖ₑ * ENNReal.ofReal (‖y - z‖ ^ (-((d : ℝ) + 2 * s)))
  have hsplit : ∫⁻ y in (ball z r)ᶜ, g y ≤ ∫⁻ y in (ball z R)ᶜ, g y := by
    calc ∫⁻ y in (ball z r)ᶜ, g y
        ≤ ∫⁻ y, g y ∂(volume.restrict (ball z R) + volume.restrict (ball z R)ᶜ) := by
          rw [← Measure.restrict_union disjoint_compl_right measurableSet_ball.compl,
            Set.union_compl_self, Measure.restrict_univ]
          exact setLIntegral_le_lintegral _ _
      _ = ∫⁻ y in (ball z R)ᶜ, g y := by
          rw [lintegral_add_measure, lintegral_congr_ae (g := fun _ ↦ 0) (by
            filter_upwards [hv] with y hy; simp [g, hy]), lintegral_zero, zero_add]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hR) hsplit

/-- `|T x − T y|^q = r^q |x − y|^q` for `T y = z + r y`, `r ≥ 0`. -/
theorem norm_affine_sub_rpow (z x y : E) {r : ℝ} (hr : 0 ≤ r) (q : ℝ) :
    ‖(z + r • x) - (z + r • y)‖ ^ q = r ^ q * ‖x - y‖ ^ q := by
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr,
    Real.mul_rpow hr (norm_nonneg _)]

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
    norm_affine_sub_rpow z _ _ hr.le]
  rw [mul_assoc (r ^ d), ENNReal.ofReal_mul (by positivity), mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  simp_rw [mul_left_comm _ (r ^ q), ENNReal.ofReal_mul (Real.rpow_nonneg hr.le q)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ d)]
  ring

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
    norm_affine_sub_rpow z _ _ hr.le]
  rw [mul_assoc (r ^ d), ENNReal.ofReal_mul (by positivity), mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  simp_rw [mul_left_comm _ (r ^ q), ENNReal.ofReal_mul (Real.rpow_nonneg hr.le q)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ d)]
  ring

end EllipticRegularity
