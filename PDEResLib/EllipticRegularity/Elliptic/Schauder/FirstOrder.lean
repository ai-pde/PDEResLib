import PDEResLib.EllipticRegularity.Elliptic.Schauder.Decay
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Iteration
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Representative

/-!
# Interior `C^{1,α}` estimates in divergence form

Weak solutions of `−∇·(A ∇u) + b·∇u = f − ∇·F` with Hölder continuous `A` and `F`, bounded `b` and
`f ∈ L^q`, `α ≤ 1 − d/q`, are of class `C^{1,α}` in the interior.

## Main results

* `coeff_le_of_le_mul`, `decay_add_data_le`: the size of the coefficients at a small scale, and the
  error after one step.
* `exists_improvesAffine_of_isWeakSolution`: the approximation of a weak solution by affine
  functions improves from scale to scale.
* `exists_affine_approx_of_isWeakSolution`: the approximation by affine functions at one point, with
  conditions on the coefficients only at this point.
* `exists_contDiffOn_of_isWeakSolution_of_holder`: the **interior `C^{1,α}` estimate**.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 8.11.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory TopologicalSpace Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- If the coefficients are continuous at a point along a set of full measure, then the ellipticity
bounds hold at this point. -/
theorem IsEllipticCoeff.of_continuousWithinAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} {A : E → E →L[ℝ] E} {lam Lam : ℝ} (hA : IsEllipticCoeff Ω lam Lam A) {S : Set E}
    (hS : ∀ᵐ x ∂volume.restrict (Ω : Set E), x ∈ S) {z : E} (hc : ContinuousWithinAt A S z)
    (hz : z ∈ Ω) :
    (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) ∧ ‖A z‖ ≤ Lam := by
  have h1 : ∀ᵐ x ∂(volume : Measure E), x ∈ (Ω : Set E) →
      ((∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) ∧ ‖A x‖ ≤ Lam) ∧ x ∈ S :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).1 ((hA.lower.and hA.upper).and hS)
  set T : Set E := {x | x ∈ (Ω : Set E) →
    ((∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) ∧ ‖A x‖ ≤ Lam) ∧ x ∈ S} with hT
  have h2 : z ∈ closure ((Ω : Set E) ∩ T) :=
    (Measure.dense_of_ae h1).open_subset_closure_inter Ω.isOpen hz
  have h3 : ContinuousWithinAt A ((Ω : Set E) ∩ T) z := hc.mono fun y hy ↦ (hy.2 hy.1).2
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · refine ContinuousWithinAt.closure_le h2 continuousWithinAt_const
      ((h3.clm_apply continuousWithinAt_const).inner continuousWithinAt_const) fun y hy ↦ ?_
    exact (hy.2 hy.1).1.1 ξ
  · exact ContinuousWithinAt.closure_le h2 h3.norm continuousWithinAt_const fun y hy ↦
      (hy.2 hy.1).1.2

/-- If the coefficients are continuous, then the ellipticity bounds hold at every point. -/
theorem IsEllipticCoeff.of_continuousOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E}
    {lam Lam : ℝ} (hA : IsEllipticCoeff Ω lam Lam A) (hc : ContinuousOn A Ω) {z : E} (hz : z ∈ Ω) :
    (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) ∧ ‖A z‖ ≤ Lam :=
  hA.of_continuousWithinAt (ae_restrict_mem Ω.isOpen.measurableSet) (hc z hz) hz

/-- The size `K_F R^{1+α} + R^{2−d/q} ‖f‖_{L^q(B_R(x))}` of the data in the `C^{1,α}` estimate. -/
def holderDataNorm (α KF : ℝ) (f : (𝔼 d) → ℝ) (q : ℝ≥0) (x : 𝔼 d) (R : ℝ) : ℝ :=
  KF * R ^ (1 + α) + R ^ (2 - (d : ℝ) / q) * (eLpNorm f q (volume.restrict (ball x R))).toReal

/-- The size of the data is nonnegative. -/
theorem holderDataNorm_nonneg {α KF : ℝ} (hKF : 0 ≤ KF) (f : (𝔼 d) → ℝ) (q : ℝ≥0) (x : 𝔼 d) {R : ℝ}
    (hR : 0 ≤ R) : 0 ≤ holderDataNorm α KF f q x R := by
  unfold holderDataNorm
  positivity

/-- For `α < 1` and small `θ`, the number `C θ²` is small with respect to `θ^{1+α}`. -/
theorem exists_mul_sq_le {α C θ₁ : ℝ} (hα1 : α < 1) (hθ₁ : 0 < θ₁) :
    ∃ θ, 0 < θ ∧ θ ≤ θ₁ ∧ C * θ ^ 2 ≤ θ ^ (1 + α) / 4 := by
  obtain ⟨θ, h1, h2, h3⟩ := exists_mul_rpow_le_mul_rpow (by linarith : 1 + α < 2) C
    (by norm_num : (0 : ℝ) < 1 / 4) hθ₁
  refine ⟨θ, h1, h2.le, ?_⟩
  rw [← Real.rpow_natCast]
  push_cast
  linarith

/-- The size of the data on a smaller ball. -/
theorem holderDataNorm_mono {α KF : ℝ} (hα : 0 ≤ α) (hKF : 0 ≤ KF) {f : (𝔼 d) → ℝ} {q : ℝ≥0}
    (hq : (d : ℝ) / q ≤ 2) {x z : 𝔼 d} {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (h : ball z r ⊆ ball x R) (hf : MemLp f q (volume.restrict (ball x R))) :
    holderDataNorm α KF f q z r ≤ holderDataNorm α KF f q x R := by
  have h1 := ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono h le_rfl))
  have hR := hr.trans hrR
  unfold holderDataNorm
  gcongr

/-- The integral of `|u|²` for the normalized measure is the mean of `u²` over the cylinder. -/
theorem CylinderGeometry.integral_norm_sq_avgMeasure {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {G : CylinderGeometry X μ} (u : X → ℝ) (z : X) (R : ℝ) :
    ∫ x, ‖u x‖ ^ 2 ∂G.avgMeasure z R = ⨍ y in G.cyl z R, u y ^ 2 ∂μ := by
  rw [avgMeasure, integral_smul_measure, ENNReal.toReal_inv, setAverage_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- The `L²` average over a cylinder is at most `(R/r)^𝒬` times the square root of the mean of `u²`
over a larger cylinder. -/
theorem CylinderGeometry.eLpNorm_two_avgMeasure_le_sqrt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {G : CylinderGeometry X μ} {u : X → ℝ} {z w : X} {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hsub : G.cyl w r ⊆ G.cyl z R) (hu : MemLp u 2 (μ.restrict (G.cyl z R))) :
    eLpNorm u 2 (G.avgMeasure w r) ≤
      ENNReal.ofReal ((R / r) ^ G.dim * √(⨍ y in G.cyl z R, u y ^ 2 ∂μ)) := by
  have hR := hr.trans_le hrR
  have h1 : MemLp u 2 (G.avgMeasure z R) :=
    hu.smul_measure (ENNReal.inv_ne_top.2 (measure_cyl_ne_zero z hR))
  rw [ENNReal.ofReal_mul (by positivity), ← integral_norm_sq_avgMeasure,
    ← L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq h1,
    ENNReal.ofReal_toReal h1.eLpNorm_ne_top]
  exact eLpNorm_avgMeasure_le_of_subset one_le_two hr hrR hsub u

/-- The size of the data of `u − ℓ` on the ball of radius `r = s R`, where `L = |∇ℓ|`. -/
theorem mul_data_le {α e s r R KA KF κ v B n L : ℝ} (hαe : α ≤ e) (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hR : 0 < R) (hrs : r = s * R) (hv : 0 ≤ v) (hn : 0 ≤ n) (hL : 0 ≤ L)
    (h1 : KA * r ^ α ≤ κ * s ^ α) (h2 : B * r ≤ κ * s ^ α) :
    r * (KF * r ^ α + KA * r ^ α * L + (r ^ e * n + r * v * (L * B))) ≤
      s ^ (1 + α) * (KF * R ^ (1 + α) + R ^ (1 + e) * n + (1 + v) * κ * (R * L)) := by
  have hr : 0 < r := by rw [hrs]; positivity
  have hs1α : s ^ (1 + α) = s * s ^ α := by rw [Real.rpow_add hs0, Real.rpow_one]
  have hrα : r ^ α = s ^ α * R ^ α := by rw [hrs, Real.mul_rpow hs0.le hR.le]
  have a1 : r * (KF * r ^ α) = s ^ (1 + α) * (KF * R ^ (1 + α)) := by
    rw [hs1α, hrα, Real.rpow_add hR, Real.rpow_one, hrs]
    ring
  have a2 : r * (KA * r ^ α * L) ≤ s ^ (1 + α) * (κ * (R * L)) := by
    calc r * (KA * r ^ α * L) ≤ r * (κ * s ^ α * L) := by gcongr
      _ = _ := by rw [hs1α, hrs]; ring
  have a3 : r * (r ^ e * n) ≤ s ^ (1 + α) * (R ^ (1 + e) * n) := by
    have h3 : r * r ^ e = s ^ (1 + e) * R ^ (1 + e) := by
      rw [← Real.mul_rpow hs0.le hR.le, ← hrs, Real.rpow_add hr, Real.rpow_one]
    calc r * (r ^ e * n) = s ^ (1 + e) * (R ^ (1 + e) * n) := by
          rw [← mul_assoc, h3]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
  have a4 : r * (r * v * (L * B)) ≤ s ^ (1 + α) * (v * κ * (R * L)) := by
    calc r * (r * v * (L * B)) = r * v * L * (B * r) := by ring
      _ ≤ r * v * L * (κ * s ^ α) := by gcongr
      _ = _ := by rw [hs1α, hrs]; ring
  calc r * (KF * r ^ α + KA * r ^ α * L + (r ^ e * n + r * v * (L * B))) =
        r * (KF * r ^ α) + r * (KA * r ^ α * L) + (r * (r ^ e * n) + r * (r * v * (L * B))) := by
        ring
    _ ≤ s ^ (1 + α) * (KF * R ^ (1 + α)) + s ^ (1 + α) * (κ * (R * L)) +
        (s ^ (1 + α) * (R ^ (1 + e) * n) + s ^ (1 + α) * (v * κ * (R * L))) :=
      add_le_add (add_le_add a1.le a2) (add_le_add a3 a4)
    _ = _ := by ring

/-- The coefficients on the ball of radius `r ≤ σ R` when `K_A R^α ≤ κ` and `B R ≤ κ`. -/
theorem coeff_le_of_le_mul {α σ r R KA κ B : ℝ} (hα : 0 < α) (hα1 : α < 1) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hR : 0 < R) (hr : 0 < r) (hrσ : r ≤ σ * R) (hκ : 0 ≤ κ) (hKA : KA * R ^ α ≤ κ)
    (hBR : B * R ≤ κ) :
    KA * r ^ α ≤ κ * (r / R) ^ α ∧ B * r ≤ κ * (r / R) ^ α ∧ KA * r ^ α + B * r ≤ 2 * κ * σ ^ α ∧
      (r / R) ^ (1 + α) = (r / (σ * R)) ^ (1 + α) * (σ * σ ^ α) := by
  set s := r / R with hs
  have hs0 : 0 < s := by positivity
  have hrs : r = s * R := by
    rw [hs]
    field_simp
  have hsσ : s ≤ σ := (div_le_iff₀ hR).2 hrσ
  have hsα : s ^ α ≤ σ ^ α := Real.rpow_le_rpow hs0.le hsσ hα.le
  have hss : s ≤ s ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hs0 (hsσ.trans hσ1) hα1.le
  have o1 : KA * r ^ α ≤ κ * s ^ α := by
    calc KA * r ^ α = KA * R ^ α * s ^ α := by rw [hrs, Real.mul_rpow hs0.le hR.le]; ring
      _ ≤ _ := by gcongr
  have o2 : B * r ≤ κ * s ^ α := by
    calc B * r = B * R * s := by rw [hrs]; ring
      _ ≤ _ := by gcongr
  refine ⟨o1, o2, ?_, ?_⟩
  · calc KA * r ^ α + B * r ≤ 2 * κ * s ^ α := by linarith
      _ ≤ _ := by gcongr
  · have h2 : s = r / (σ * R) * σ := by
      rw [hs]
      field_simp
    rw [h2, Real.mul_rpow (by positivity) hσ.le, Real.rpow_add hσ, Real.rpow_one]

/-- The error on the smaller scale: `a` is the oscillation of the coefficients and `δ` the size of
the data on the larger scale. -/
theorem decay_add_data_le {C D θ t κ K ε X H L P R σ m a δ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hX : 0 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (hP : 0 ≤ P) (hR : 0 ≤ R) (hσ : 0 ≤ σ) (hσm : σ * m ≤ 1)
    (hθ : C * θ ^ 2 ≤ t / 4) (ha : a ≤ 2 * κ * m) (hm1 : C * D * (2 * κ) * m ≤ t / 4)
    (hm2 : C * D * K * m ≤ ε) (hδ : δ ≤ P * (σ * m) * (H + K * (R * L))) :
    C * (θ ^ 2 * X + D * (a * X + δ)) ≤ t / 2 * X + P * (ε * (σ * R * L) + C * D * H) := by
  have b1 : C * D * (a * X) ≤ t / 4 * X := by
    calc C * D * (a * X) ≤ C * D * (2 * κ * m * X) := by gcongr
      _ = C * D * (2 * κ) * m * X := by ring
      _ ≤ _ := by gcongr
  have b2 : C * D * δ ≤ P * (ε * (σ * R * L) + C * D * H) := by
    calc C * D * δ ≤ C * D * (P * (σ * m) * (H + K * (R * L))) := by gcongr
      _ = P * (C * D * K * m * (σ * R * L) + C * D * H * (σ * m)) := by ring
      _ ≤ P * (ε * (σ * R * L) + C * D * H * 1) := by gcongr
      _ = _ := by rw [mul_one]
  calc C * (θ ^ 2 * X + D * (a * X + δ)) =
        C * θ ^ 2 * X + C * D * (a * X) + C * D * δ := by ring
    _ ≤ t / 4 * X + t / 4 * X + P * (ε * (σ * R * L) + C * D * H) := by gcongr
    _ = _ := by ring

/-- **The choice of the small scale.** Let `C θ² ≤ θ^{1+α}/4` and `ε > 0`. For a small `σ`, which
depends on these numbers and on the bound `κ` of `K_A R^α` and `B R`, the error of one step of the
decay on the radius `r ≤ σ R` is at most `θ^{1+α} X/2 + (r/(σR))^{1+α} (ε σ R L + C D N)`, where
`L` is the slope and `N = K_F R^{1+α} + R^{1+e} n` the size of the data at the scale `R`. -/
theorem exists_scale_decay_le {α e θ κ C D v ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hαe : α ≤ e)
    (hθ : 0 < θ) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hv : 0 ≤ v)
    (hCθ : C * θ ^ 2 ≤ θ ^ (1 + α) / 4) (hε : 0 < ε) :
    ∃ σ, 0 < σ ∧ σ ≤ 1 ∧ ∀ {r R KA KF B n L X : ℝ}, 0 < R → 0 < r → r ≤ σ * R → 0 ≤ KF → 0 ≤ n →
      0 ≤ L → 0 ≤ X → KA * R ^ α ≤ κ → B * R ≤ κ →
      r ≤ R ∧ KA * r ^ α + B * r ≤ 2 * κ ∧
        C * (θ ^ 2 * X + D * ((KA * r ^ α + B * r) * X +
          r * (KF * r ^ α + KA * r ^ α * L + (r ^ e * n + r * v * (L * B))))) ≤
          θ ^ (1 + α) / 2 * X + (r / (σ * R)) ^ (1 + α) *
            (ε * (σ * R * L) + C * D * (KF * R ^ (1 + α) + R ^ (1 + e) * n)) := by
  obtain ⟨σ, hσ, hσ1, hσG⟩ := exists_mul_rpow_le_of_pos hα
    (C * D * (2 * κ) + C * D * ((1 + v) * κ)) (lt_min (by positivity : 0 < θ ^ (1 + α) / 4) hε)
    one_pos
  have hm1 : σ ^ α ≤ 1 := Real.rpow_le_one hσ.le hσ1.le hα.le
  rw [add_mul, le_min_iff] at hσG
  have g1 : 0 ≤ C * D * (2 * κ) * σ ^ α := by positivity
  have g2 : 0 ≤ C * D * ((1 + v) * κ) * σ ^ α := by positivity
  refine ⟨σ, hσ, hσ1.le, fun {r R KA KF B n L X} hR hr hrσ hKF hn hL hX hKA hBR ↦ ?_⟩
  obtain ⟨o1, o2, o3, hsP⟩ := coeff_le_of_le_mul hα hα1 hσ hσ1.le hR hr hrσ hκ hKA hBR
  have hrR : r ≤ R := hrσ.trans (mul_le_of_le_one_left hR.le hσ1.le)
  have hrδ := mul_data_le (KF := KF) hαe (div_pos hr hR) ((div_le_one hR).2 hrR) hR
    (div_mul_cancel₀ r hR.ne').symm hv hn hL o1 o2
  rw [hsP] at hrδ
  exact ⟨hrR, o3.trans (mul_le_of_le_one_right (by positivity) hm1),
    decay_add_data_le hC hD hX (by positivity) hL (by positivity) hR.le hσ.le
      ((mul_le_mul hσ1.le hm1 (by positivity) zero_le_one).trans_eq (one_mul 1)) hCθ o3
      (by linarith [hσG.1]) (by linarith [hσG.2]) hrδ⟩

/-- A Hölder condition at the center of a ball bounds the oscillation on smaller balls. -/
theorem ae_norm_sub_le_of_holder_center {G : Type*} [NormedAddCommGroup G] {z : 𝔼 d} {g : (𝔼 d) → G}
    {K : ℝ≥0} {α r R : ℝ} (hα : 0 < α) (hrR : r ≤ R)
    (h : ∀ᵐ x ∂volume.restrict (ball z R), ‖g x - g z‖ ≤ K * dist x z ^ α) :
    ∀ᵐ x ∂volume.restrict (ball z r), ‖g x - g z‖ ≤ K * r ^ α := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR) h,
    ae_restrict_mem measurableSet_ball] with x h1 hx
  exact h1.trans (by gcongr; exact (mem_ball.1 hx).le)

/-- A measurable function with bounded oscillation is in `L^p` of a ball. -/
theorem memLp_of_ae_norm_sub_le {G : Type*} [NormedAddCommGroup G] {z : 𝔼 d} {g : (𝔼 d) → G}
    {M r : ℝ} {p : ℝ≥0∞} (hg : AEStronglyMeasurable g (volume.restrict (ball z r)))
    (h : ∀ᵐ x ∂volume.restrict (ball z r), ‖g x - g z‖ ≤ M) :
    MemLp g p (volume.restrict (ball z r)) := by
  have : IsFiniteMeasure (volume.restrict (ball z r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine MemLp.of_bound hg (‖g z‖ + M) ?_
  filter_upwards [h] with x hx
  calc ‖g x‖ = ‖g z + (g x - g z)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by gcongr)

/-- The vector field `F − A ξ` is close to its value at a point, if `F` and `A` are. -/
theorem norm_flux_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A A₀ : E →L[ℝ] E}
    {F F₀ : E} {a k : ℝ} (hA : ‖A - A₀‖ ≤ a) (hF : ‖F - F₀‖ ≤ k) (ξ : E) :
    ‖F - A ξ - (F₀ - A₀ ξ)‖ ≤ k + a * ‖ξ‖ := by
  rw [sub_sub_sub_comm, ← sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add hF ((A - A₀).le_of_opNorm_le hA _))

/-- The size of the data `F − A ξ − (F₀ − A₀ ξ)` and `f − ℓ(b)` of the equation of `u − ℓ` in
`B_r(z)`. -/
private theorem eLpNorm_data_sub_affine_le {q : ℝ≥0} (hq : 1 ≤ q) {z : 𝔼 d} {r a k n B : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hk : 0 ≤ k) (hn : 0 ≤ n) (hB : 0 ≤ B)
    {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {A₀ : (𝔼 d) →L[ℝ] 𝔼 d} {b F : (𝔼 d) → 𝔼 d} {F₀ : 𝔼 d}
    {f : (𝔼 d) → ℝ} (ξ : 𝔼 d) (l : (𝔼 d) →L[ℝ] ℝ)
    (hAm : AEStronglyMeasurable (fun x ↦ F x - A x ξ - (F₀ - A₀ ξ)) (volume.restrict (ball z r)))
    (hbm : AEStronglyMeasurable (fun x ↦ l (b x)) (volume.restrict (ball z r)))
    (hA : ∀ᵐ x ∂volume.restrict (ball z r), ‖F x - A x ξ - (F₀ - A₀ ξ)‖ ≤ k + a * ‖ξ‖)
    (hb : ∀ᵐ x ∂volume.restrict (ball z r), ‖l (b x)‖ ≤ ‖l‖ * B)
    (hf : eLpNorm f q (volume.restrict (ball z r)) ≤ ENNReal.ofReal n) :
    eLpNorm (fun x ↦ F x - A x ξ - (F₀ - A₀ ξ)) 2 ((euclidean d).avgMeasure z r) +
      ENNReal.ofReal (r ^ (1 - (d : ℝ) / q)) *
        eLpNorm (fun x ↦ f x - l (b x)) q (volume.restrict (ball z r)) ≤
      ENNReal.ofReal (k + a * ‖ξ‖ + (r ^ (1 - (d : ℝ) / q) * n +
        r * volume.real (ball (0 : 𝔼 d) 1) ^ (1 / (q : ℝ)) * (‖l‖ * B))) := by
  have h3 : r ^ (1 - (d : ℝ) / q) * r ^ ((d : ℝ) / q) = r := by
    rw [← Real.rpow_add hr, sub_add_cancel, Real.rpow_one]
  have h4 : eLpNorm (fun x ↦ l (b x)) q (volume.restrict (ball z r)) ≤ ENNReal.ofReal
      (r ^ ((d : ℝ) / q) * volume.real (ball (0 : 𝔼 d) 1) ^ (1 / (q : ℝ)) * (‖l‖ * B)) :=
    CylinderGeometry.eLpNorm_cyl_le_of_ae_bound (G := euclidean d) (s := q) hr hbm hb
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add
    (CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound (G := euclidean d) hr hAm hA)
    ((mul_le_mul_right ((eLpNorm_sub_le (by exact_mod_cast hq)).trans (add_le_add hf h4))
      _).trans_eq ?_)
  rw [← ENNReal.ofReal_add hn (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_add,
    mul_assoc (r ^ ((d : ℝ) / q)), ← mul_assoc _ (r ^ ((d : ℝ) / q)), h3, mul_assoc r]

/-- **The approximation by affine functions improves.** Let `u` be a weak solution in `B_R(z)` with
Hölder continuous `A` and `F`. There are `θ ∈ (0, 1)` and `C` such that for every `ε > 0` the
improvement property holds on the balls of radius at most `σ R`, for a small `σ`. The conditions on
the oscillation of `A` and `F` are only used at the center `z`. -/
theorem exists_improvesAffine_of_isWeakSolution (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0} (hq : 1 < q) (hαq : α ≤ 1 - d / q) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < C ∧ ∀ ε, 0 < ε → ∃ σ, 0 < σ ∧ σ ≤ 1 ∧
      ∀ (z : 𝔼 d) (R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : (𝔼 d) → 𝔼 d) (f u : (𝔼 d) → ℝ)
      (KA KF : ℝ≥0) (B : ℝ), 0 < R → IsWeakSolution ⟨ball z R, isOpen_ball⟩ A b f F u →
      IsEllipticCoeff ⟨ball z R, isOpen_ball⟩ lam Lam A →
      (∀ᵐ x ∂volume.restrict (ball z R), ‖A x - A z‖ ≤ KA * dist x z ^ α) → KA * R ^ α ≤ κ →
      AEStronglyMeasurable b (volume.restrict (ball z R)) →
      (∀ᵐ x ∂volume.restrict (ball z R), ‖b x‖ ≤ B) → 0 ≤ B → B * R ≤ κ →
      MemLp f q (volume.restrict (ball z R)) →
      AEStronglyMeasurable F (volume.restrict (ball z R)) →
      (∀ᵐ x ∂volume.restrict (ball z R), ‖F x - F z‖ ≤ KF * dist x z ^ α) →
      ImprovesAffine 2 α θ ε (C * holderDataNorm α KF f q z R) (σ * R) z u := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq
  have hdq : (d : ℝ) < 2 * q := by
    have h1 : (d : ℝ) / q < 1 := by linarith
    rw [div_lt_one hq0] at h1
    linarith
  obtain ⟨C, θ₁, hC, hθ₁, hθ₁1, hdec⟩ := exists_affine_decay d hq hdq hlam Lam (2 * κ)
  obtain ⟨θ, hθ, hθθ₁, hCθ⟩ := exists_mul_sq_le (C := C) hα1 hθ₁
  refine ⟨θ, C * (1 / θ) ^ (d : ℕ), hθ, hθθ₁.trans_lt hθ₁1, by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨σ, hσ, hσ1, hscale⟩ := exists_scale_decay_le (D := (1 / θ) ^ (d : ℕ))
    (v := volume.real (ball (0 : 𝔼 d) 1) ^ (1 / (q : ℝ))) hα hα1 hαq hθ hκ hC.le (by positivity)
    (by positivity) hCθ hε
  refine ⟨σ, hσ, hσ1, fun z R A b F f u KA KF B hR hu hA hAh hKA hb hB hB0 hBR hf hFmR hFh
    r c X l hr hrσ hX hX' ↦ ?_⟩
  obtain ⟨hrR, hκ', hfin⟩ := hscale hR hr hrσ KF.coe_nonneg
    (ENNReal.toReal_nonneg (a := eLpNorm f q (volume.restrict (ball z R)))) (norm_nonneg l) hX hKA
    hBR
  have hsub : ball z r ⊆ ball z R := ball_subset_ball hrR
  have hΩ : (⟨ball z r, isOpen_ball⟩ : Opens (𝔼 d)) ≤ ⟨ball z R, isOpen_ball⟩ := hsub
  have hms := Measure.restrict_mono hsub (le_refl (volume : Measure (𝔼 d)))
  obtain ⟨hlow, hup⟩ := hA.of_continuousWithinAt
    (S := {x | ‖A x - A z‖ ≤ KA * dist x z ^ α}) hAh
    (continuousWithinAt_of_norm_sub_le hα fun y hy ↦ hy) (mem_ball_self hR)
  have hAz := ae_norm_sub_le_of_holder_center hα hrR hAh
  have hFz := ae_norm_sub_le_of_holder_center hα hrR hFh
  have : IsFiniteMeasure (volume.restrict (ball z r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hBr := ae_restrict_of_ae_restrict_of_subset hsub hB
  have hbr := hb.mono_measure hms
  have hfr := hf.mono_measure hms
  have hF2 : MemLp F 2 (volume.restrict (ball z r)) :=
    memLp_of_ae_norm_sub_le (hFmR.mono_measure hms) hFz
  set ξ := (InnerProductSpace.toDual ℝ (𝔼 d)).symm l with hξ
  have hξl : ‖ξ‖ = ‖l‖ := LinearIsometryEquiv.norm_map _ _
  -- the equation of `u - ℓ`
  have hw := (hu.mono hΩ).sub_affine (hA.mono hΩ) measure_ball_lt_top.ne isBounded_ball hbr hBr
    (IntegrableOn.locallyIntegrableOn (hfr.integrable (by exact_mod_cast hq.le))) hF2 c l z
    (F z - A z ξ)
  have hFb : ∀ᵐ x ∂volume.restrict (ball z r),
      ‖F x - A x ξ - (F z - A z ξ)‖ ≤ KF * r ^ α + KA * r ^ α * ‖ξ‖ := by
    filter_upwards [hAz, hFz] with x hxA hxF using norm_flux_sub_le hxA hxF ξ
  have hFm : AEStronglyMeasurable (fun x ↦ F x - A x ξ - (F z - A z ξ))
      (volume.restrict (ball z r)) :=
    (hF2.aestronglyMeasurable.sub ((hA.mono hΩ).aestronglyMeasurable.apply_continuousLinearMap
      ξ)).sub aestronglyMeasurable_const
  have hlb : ∀ᵐ x ∂volume.restrict (ball z r), ‖l (b x)‖ ≤ ‖l‖ * B :=
    hBr.mono fun x hx ↦ l.le_opNorm_of_le hx
  have hlbm := l.continuous.comp_aestronglyMeasurable hbr
  have hdata := eLpNorm_data_sub_affine_le hq.le hr (by positivity) (by positivity)
    ENNReal.toReal_nonneg hB0 ξ l hFm hlbm hFb hlb ((eLpNorm_mono_measure f hms).trans_eq
      (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm)
  rw [hξl] at hdata
  obtain ⟨c', l', hcl⟩ := hdec z r A (A z) b _ _ _ B (KA * r ^ α) X _ hr hw (hA.mono hΩ) hlow hup
    hAz (by positivity) hbr hBr hB0 hκ' (hfr.sub (.of_bound hlbm _ hlb)) (.of_bound hFm _ hFb) hX
    (by positivity) hX' hdata
  refine ⟨c + c', l + l', ?_⟩
  have h1 : (fun y ↦ u y - (c + c' + (l + l') (y - z))) =
      fun y ↦ u y - (c + l (y - z)) - (c' + l' (y - z)) := by
    ext y
    rw [add_apply]
    ring
  have h2 : 2 - (d : ℝ) / q = 1 + (1 - (d : ℝ) / q) := by ring
  rw [h1, holderDataNorm, h2]
  exact (hcl θ hθ hθθ₁).trans (ENNReal.ofReal_le_ofReal hfin)

/-- **Approximation by affine functions at one point.** Let `u` be a weak solution in `B_R(z)`,
where `A` and `F` satisfy the Hölder condition at the center `z` almost everywhere. Then there is an
affine function which approximates `u` with the error
`C (X + K_F R^{1+α} + R^{2−d/q} ‖f‖_{L^q}) (r/(σR))^{1+α}` in the square mean over `B_r(z)` for all
`r ≤ σ R`, where `X` is the square mean of `u` over
`B_{σR}(z)`. -/
theorem exists_affine_approx_of_isWeakSolution (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0} (hq : 1 < q) (hαq : α ≤ 1 - d / q) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ σ C : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < C ∧
      ∀ (z : 𝔼 d) (R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : (𝔼 d) → 𝔼 d) (f u : (𝔼 d) → ℝ)
      (KA KF : ℝ≥0) (B X : ℝ), 0 < R → IsWeakSolution ⟨ball z R, isOpen_ball⟩ A b f F u →
      IsEllipticCoeff ⟨ball z R, isOpen_ball⟩ lam Lam A →
      (∀ᵐ x ∂volume.restrict (ball z R), ‖A x - A z‖ ≤ KA * dist x z ^ α) → KA * R ^ α ≤ κ →
      AEStronglyMeasurable b (volume.restrict (ball z R)) →
      (∀ᵐ x ∂volume.restrict (ball z R), ‖b x‖ ≤ B) → 0 ≤ B → B * R ≤ κ →
      MemLp f q (volume.restrict (ball z R)) →
      AEStronglyMeasurable F (volume.restrict (ball z R)) →
      (∀ᵐ x ∂volume.restrict (ball z R), ‖F x - F z‖ ≤ KF * dist x z ^ α) → 0 ≤ X →
      eLpNorm u 2 ((euclidean d).avgMeasure z (σ * R)) ≤ ENNReal.ofReal X →
      ∃ (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ σ * R →
        eLpNorm (fun y ↦ u y - (c + l (y - z))) 2 ((euclidean d).avgMeasure z r) ≤
          ENNReal.ofReal (C * (X + holderDataNorm α KF f q z R) * (r / (σ * R)) ^ (1 + α)) := by
  obtain ⟨θ, C₁, hθ, hθ1, hC₁, himp⟩ := exists_improvesAffine_of_isWeakSolution d hα hα1 hq hαq
    hlam Lam (abs_nonneg κ)
  obtain ⟨ε₀, C₂, hε₀, hC₂, hiter⟩ :=
    exists_uniform_affine_iteration (d : ℕ) one_le_two hα hθ hθ1
  obtain ⟨σ, hσ, hσ1, himp⟩ := himp ε₀ hε₀
  refine ⟨σ, C₂ * (1 + C₁), hσ, hσ1, by positivity,
    fun z R A b F f u KA KF B X hR hu hA hAh hKA hb hB hB0 hBR hf hFm hFh hX hXu ↦ ?_⟩
  have hH0 := holderDataNorm_nonneg (α := α) KF.coe_nonneg f q z hR.le
  obtain ⟨c, l, h⟩ := hiter z ε₀ _ _ X u hε₀.le le_rfl (by positivity) (by positivity) hX
    (himp z R A b F f u KA KF B hR hu hA hAh (hKA.trans (le_abs_self κ)) hb hB hB0
      (hBR.trans (le_abs_self κ)) hf hFm hFh) hXu
  refine ⟨c, l, fun r hr hrρ ↦ (h r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc C₂ (1 + C₁)]
  gcongr
  linarith [mul_nonneg hC₁.le hX]

/-- **`C^{1,α}` regularity from approximation by affine functions at every point.** Let `Ω` be open
and contain in every ball `B_r(z)`, `z ∈ B_{R/2}(x₀) ∩ Ω`, a ball of radius `η r`. If `N` bounds the
square mean of `u` over `B_R(x₀) ∩ Ω`, and at every `z ∈ B_{R/2}(x₀) ∩ Ω` an affine function
approximates `u` with the error `C₃ N (r/ρ)^{1+α}` in the square mean over `B_r(z) ∩ Ω` for `r ≤ ρ`,
`ρ = σ R/2`, then `u` has a representative `v` of class `C^1` in `B_{R/2}(x₀) ∩ Ω` with
`R |∇v| ≤ C N` and `R |∇v(x) − ∇v(y)| ≤ C N (|x − y|/R)^α`. -/
theorem exists_contDiffOn_half_ball_of_affine_approx (d : ℕ+) {α : ℝ} (hα : 0 < α) {η σ C₃ : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC₃ : 0 < C₃) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R N : ℝ) (Ω : Opens (𝔼 d)) (u : (𝔼 d) → ℝ), 0 < R → 0 ≤ N →
      MemLp u 2 (volume.restrict (ball x₀ R ∩ Ω)) →
      HasInteriorBalls η (σ / 2 * R) (Ω : Set (𝔼 d)) (ball x₀ (R / 2) ∩ Ω) →
      eLpNorm u 2 (((euclidean d).avgMeasure x₀ R).restrict Ω) ≤ ENNReal.ofReal N →
      (∀ z ∈ ball x₀ (R / 2) ∩ Ω, ∃ (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ σ / 2 * R →
        eLpNorm (fun y ↦ u y - (c + l (y - z))) 2 (((euclidean d).avgMeasure z r).restrict Ω) ≤
          ENNReal.ofReal (C₃ * N * (r / (σ / 2 * R)) ^ (1 + α))) →
      ∃ v : (𝔼 d) → ℝ, u =ᵐ[volume.restrict (ball x₀ (R / 2) ∩ Ω)] v ∧
        ContDiffOn ℝ 1 v (ball x₀ (R / 2) ∩ Ω) ∧
        (∀ x ∈ ball x₀ (R / 2) ∩ Ω, R * ‖fderiv ℝ v x‖ ≤ C * N) ∧
        ∀ x ∈ ball x₀ (R / 2) ∩ Ω, ∀ y ∈ ball x₀ (R / 2) ∩ Ω,
          R * ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ C * N * (dist x y / R) ^ α := by
  obtain ⟨C₄, hC₄, hrep⟩ := exists_representative_of_affine_approx_within (d : ℕ) one_le_two hα
    hη hη1
  set D : ℝ := (2 / σ) ^ (d : ℝ)
  have hD0 : 0 < D := by positivity
  refine ⟨1 / (σ / 2) * (1 + (1 / (σ / 2)) ^ α) * (C₄ * (D + C₃)), by positivity,
    fun x₀ R N Ω u hR hN hu hΩ huN happ ↦ ?_⟩
  have hρ0 : 0 < σ / 2 * R := by positivity
  have hρR : σ / 2 * R ≤ R / 2 := by nlinarith
  have hfin : IsFiniteMeasure (volume.restrict (ball x₀ R ∩ Ω)) := isFiniteMeasure_restrict.2
    (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  obtain ⟨v, hv, hc1, hb1, hb2⟩ := hrep Ω (ball x₀ (R / 2) ∩ Ω) (ball x₀ R ∩ Ω) (σ / 2) R
    (C₃ * N) (D * N) u (isOpen_ball.inter Ω.isOpen) (isOpen_ball.inter Ω.isOpen)
    (inter_subset_inter_left _ (ball_subset_ball (by linarith))) inter_subset_right
    (hu.integrable one_le_two) (by positivity) hR (by positivity) (by positivity) hΩ happ
    fun z hz ↦ by
      have h1 := CylinderGeometry.eLpNorm_restrict_avgMeasure_le_of_subset (G := euclidean d)
        one_le_two hρ0 (by linarith : σ / 2 * R ≤ R) (ball_subset_ball' (x := z) (y := x₀) (by
          linarith [mem_ball.1 hz.1])) Ω u
      rw [← div_div, div_right_comm, div_self hR.ne', one_div_div] at h1
      rw [ENNReal.ofReal_mul hD0.le]
      exact h1.trans (by gcongr; exact le_rfl)
  rw [show D * N + C₃ * N = (D + C₃) * N by ring] at hb1 hb2
  simp only [← mul_assoc] at hb1 hb2 ⊢
  exact ⟨v, hv, hc1, hb1, hb2⟩

/-- **Interior `C^{1,α}` estimate.** Let `u` be a weak solution of `−∇·(A ∇u) + b·∇u = f − ∇·F` in
`B_R(x₀)`, where `A` is elliptic, `A` and `F` are Hölder continuous with the exponent `α ∈ (0, 1)`,
`b` is bounded, and `f ∈ L^q` with `α ≤ 1 − d/q`. Then `u` has a representative `v` of class `C^1`
in `B_{R/2}(x₀)`, and with `N = (⨍_{B_R} u²)^{1/2} + [F]_α R^{1+α} + R^{2−d/q} ‖f‖_{L^q}`,
`R |∇v| ≤ C N` and `R |∇v(x) − ∇v(y)| ≤ C N (|x − y|/R)^α` in `B_{R/2}(x₀)`. -/
theorem exists_contDiffOn_of_isWeakSolution_of_holder (d : ℕ+) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0} (hq : 1 < q) (hαq : (α : ℝ) ≤ 1 - d / q) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b F : (𝔼 d) → 𝔼 d)
      (f u : (𝔼 d) → ℝ) (KA KF : ℝ≥0) (B : ℝ), 0 < R →
      IsWeakSolution ⟨ball x₀ R, isOpen_ball⟩ A b f F u →
      IsEllipticCoeff ⟨ball x₀ R, isOpen_ball⟩ lam Lam A →
      HolderOnWith KA α A (ball x₀ R) → KA * R ^ (α : ℝ) ≤ κ →
      AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
      (∀ᵐ x ∂volume.restrict (ball x₀ R), ‖b x‖ ≤ B) → 0 ≤ B → B * R ≤ κ →
      MemLp f q (volume.restrict (ball x₀ R)) → HolderOnWith KF α F (ball x₀ R) →
      ∃ v : (𝔼 d) → ℝ, u =ᵐ[volume.restrict (ball x₀ (R / 2))] v ∧
        ContDiffOn ℝ 1 v (ball x₀ (R / 2)) ∧
        (∀ x ∈ ball x₀ (R / 2), R * ‖fderiv ℝ v x‖ ≤
          C * (√(⨍ y in ball x₀ R, u y ^ 2) + holderDataNorm α KF f q x₀ R)) ∧
        ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2), R * ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤
          C * (√(⨍ y in ball x₀ R, u y ^ 2) + holderDataNorm α KF f q x₀ R) *
            (dist x y / R) ^ (α : ℝ) := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  obtain ⟨σ, C₃, hσ, hσ1, hC₃, hpt⟩ := exists_affine_approx_of_isWeakSolution d hα'
    (by exact_mod_cast hα1) hq hαq hlam Lam κ
  set D : ℝ := (2 / σ) ^ (d : ℝ) with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨C, hC, hreg⟩ := exists_contDiffOn_half_ball_of_affine_approx d hα' one_pos le_rfl hσ hσ1
    (by positivity : 0 < C₃ * (D + 1))
  refine ⟨C, hC, fun x₀ R A b F f u KA KF B hR hu hA hAh hKA hb hB hB0 hBR hf hFh ↦ ?_⟩
  set a := √(⨍ y in ball x₀ R, u y ^ 2) with ha
  set H := holderDataNorm α KF f q x₀ R with hH
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hH0 : 0 ≤ H := holderDataNorm_nonneg KF.coe_nonneg f q x₀ hR.le
  have hR2 : 0 < R / 2 := by positivity
  have hρR2 : σ / 2 * R ≤ R / 2 := by nlinarith
  have hρ2 : σ / 2 * R = σ * (R / 2) := by ring
  have hu2 : MemLp u 2 (volume.restrict (ball x₀ R)) := hu.1.memLp
  have huN : eLpNorm u 2 ((euclidean d).avgMeasure x₀ R) ≤ ENNReal.ofReal (a + H) := by
    have h1 := CylinderGeometry.eLpNorm_two_avgMeasure_le_sqrt (G := euclidean d) (z := x₀) hR
      le_rfl Subset.rfl hu2
    rw [div_self hR.ne', Real.one_rpow, one_mul] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hH0))
  have key := hreg x₀ R (a + H) ⊤ u hR (by positivity)
  simp only [Opens.coe_top, inter_univ, Measure.restrict_univ] at key
  refine key hu2 (hasInteriorBalls_univ _ _) huN fun z hz ↦ ?_
  have hsub : ball z (R / 2) ⊆ ball x₀ R := ball_subset_ball' (by linarith [mem_ball.1 hz])
  have hzR : z ∈ ball x₀ R := hsub (mem_ball_self hR2)
  have hΩ : (⟨ball z (R / 2), isOpen_ball⟩ : Opens (𝔼 d)) ≤ ⟨ball x₀ R, isOpen_ball⟩ := hsub
  have hm := Measure.restrict_mono hsub (le_refl (volume : Measure (𝔼 d)))
  have hXz : eLpNorm u 2 ((euclidean d).avgMeasure z (σ / 2 * R)) ≤ ENNReal.ofReal (D * a) := by
    have h1 := CylinderGeometry.eLpNorm_two_avgMeasure_le_sqrt (G := euclidean d)
      (by positivity : 0 < σ / 2 * R) (by linarith) ((ball_subset_ball hρR2).trans hsub) hu2
    rwa [← div_div, div_right_comm, div_self hR.ne', one_div_div] at h1
  have hhol : ∀ {G : Type} [NormedAddCommGroup G] {K : ℝ≥0} {g : (𝔼 d) → G},
      HolderOnWith K α g (ball x₀ R) →
      ∀ᵐ x ∂volume.restrict (ball z (R / 2)), ‖g x - g z‖ ≤ K * dist x z ^ (α : ℝ) :=
    fun hg ↦ ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ by
      rw [← dist_eq_norm]
      exact hg.dist_le (hsub hx) hzR
  obtain ⟨c, l, hcl⟩ := hpt z (R / 2) A b F f u KA KF B (D * a) hR2 (hu.mono hΩ) (hA.mono hΩ)
    (hhol hAh) (le_trans (by gcongr; linarith) hKA) (hb.mono_measure hm)
    (ae_restrict_of_ae_restrict_of_subset hsub hB) hB0
    ((mul_le_mul_of_nonneg_left (by linarith) hB0).trans hBR) (hf.mono_measure hm)
    (((hFh.continuousOn hα).aestronglyMeasurable measurableSet_ball).mono_measure hm)
    (hhol hFh) (by positivity) (hρ2 ▸ hXz)
  refine ⟨c, l, fun r hr hrρ ↦ (hcl r hr (hrρ.trans_eq hρ2)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h1 : holderDataNorm α KF f q z (R / 2) ≤ H := holderDataNorm_mono hα'.le KF.coe_nonneg
    (by linarith) hR2.le (by linarith) hsub hf
  rw [← hρ2, mul_assoc C₃ (D + 1)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₃.le) (by positivity)
  linarith [mul_nonneg hD0.le hH0]

end EllipticRegularity
