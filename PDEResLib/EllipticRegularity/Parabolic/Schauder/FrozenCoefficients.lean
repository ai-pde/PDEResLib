import PDEResLib.EllipticRegularity.Elliptic.Schauder.SecondOrder
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Decay
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Interpolation

/-!
# Freezing the coefficients of parabolic equations

Let `u` be of class `C^{2,1}` and solve `∂ₜu = tr(A D²u) + b·∇u + c u + f` with coefficients and
data that are Hölder continuous for the parabolic distance. The coefficients are frozen at a point
`z`, and `u` is approximated on backward cylinders with the top center `z` by a polynomial of
parabolic degree two. The space part of the polynomial is the Taylor polynomial of `u`.

## Main definitions

* `IsSchauderCoeff`: elliptic coefficients with Hölder bounds for the parabolic distance, normalized
  at a scale `R`.

## Main results

* `eq_taylor_of_parabPoly_approx`: an approximating polynomial has the coefficients `u(z)`, `Du(z)`
  and `D²u(z)`.
* `exists_quadratic_part_sub_le_of_approx`: comparison of the quadratic parts at two points.
* `abs_frozen_sub_le_of_gradient_variation`, `abs_frozen_sub_le`: the error made by freezing the
  coefficients.
* `exists_local_hessian_estimate`: the estimate at one point, by the bounds of the derivatives.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996, Chapter
  IV.
-/

open MeasureTheory TopologicalSpace Set Metric Module Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-! ### Approximating polynomials -/

/-- A bound almost everywhere of a continuous function on `(T₀, T₁] × B`, for an open set `B`, holds
everywhere, also at the top. -/
theorem forall_abs_le_of_ae_prod {T₀ T₁ : ℝ} (hT : T₀ < T₁) {B : Set (𝔼 d)} (hB : IsOpen B)
    {w : ℝ × (𝔼 d) → ℝ} {X : ℝ} (hw : ContinuousOn w (Ioc T₀ T₁ ×ˢ B))
    (h : ∀ᵐ y ∂volume.restrict (Ioc T₀ T₁ ×ˢ B), |w y| ≤ X) : ∀ y ∈ Ioc T₀ T₁ ×ˢ B, |w y| ≤ X := by
  have hVc : Ioo T₀ T₁ ×ˢ B ⊆ Ioc T₀ T₁ ×ˢ B := prod_mono Ioo_subset_Ioc_self Subset.rfl
  have h1 : (fun y ↦ max |w y| X) =ᵐ[volume.restrict (Ioo T₀ T₁ ×ˢ B)] fun _ ↦ X :=
    (ae_restrict_of_ae_restrict_of_subset hVc h).mono fun y hy ↦ max_eq_right hy
  have h2 := Measure.eqOn_open_of_ae_eq h1 (isOpen_Ioo.prod hB)
    ((hw.mono hVc).abs.sup continuousOn_const) continuousOn_const
  intro y hy
  refine ContinuousWithinAt.closure_le ?_ ((hw y hy).mono hVc).abs continuousWithinAt_const
    fun x hx ↦ max_eq_right_iff.1 (h2 hx)
  rw [closure_prod_eq, closure_Ioo hT.ne]
  exact ⟨Ioc_subset_Icc_self hy.1, subset_closure hy.2⟩

/-- A bound almost everywhere of a continuous function on a backward cylinder holds everywhere, also
at the top. -/
theorem forall_abs_le_of_ae {w : ℝ × (𝔼 d) → ℝ} {z : ℝ × 𝔼 d} {r X : ℝ} (hr : 0 < r)
    (hw : ContinuousOn w (cylinder z r))
    (h : ∀ᵐ y ∂volume.restrict (cylinder z r), |w y| ≤ X) : ∀ y ∈ cylinder z r, |w y| ≤ X :=
  forall_abs_le_of_ae_prod (sub_lt_self z.1 (sq_pos_of_pos hr)) isOpen_ball hw h

/-- **Uniqueness of the approximating polynomial.** If a polynomial of parabolic degree two
approximates `u` of class `C^{2,1}` on the cylinders `Q_r(z)` with an error `O(r^{2+α})`, then its
space part is the Taylor polynomial of `u(t₀, ·)` at `x₀`. -/
theorem eq_taylor_of_parabPoly_approx {α : ℝ} (hα : 0 < α) {U : Set (ℝ × 𝔼 d)} (hU : IsOpen U)
    {u : ℝ × (𝔼 d) → ℝ} (hu : IsC21On u U) {z : ℝ × 𝔼 d} {ρ M c a : ℝ} {l : (𝔼 d) →L[ℝ] ℝ}
    {B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) (hsub : cylinder z ρ ⊆ U)
    (hB : ∀ v v', B v v' = B v' v)
    (h : ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cylinder z r,
      |u y - parabPoly z c l B a y| ≤ M * (r / ρ) ^ (2 + α)) :
    c = u z ∧ l = spaceFDeriv u z ∧ B = spaceFDeriv (spaceFDeriv u) z := by
  have hs := hu.contDiffOn_slice hU z.1
  refine quadPoly_eq_taylor_of_approx (s := ⊤) le_top hα (hU.preimage (by fun_prop)) hs
    (hsub (mem_cylinder_self z hρ)) hρ hM hB fun r hr hrρ ↦ ?_
  have hmem : ∀ x ∈ ball z.2 r, (z.1, x) ∈ cylinder z r := fun x hx ↦
    ⟨(mem_cylinder_self z hr).1, hx⟩
  refine CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound (G := euclidean d) hr
    (((hs.continuousOn.mono fun x hx ↦ hsub (cylinder_subset_cylinder z hr.le hrρ
      (hmem x hx))).sub continuous_quadPoly.continuousOn).aestronglyMeasurable measurableSet_ball)
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_)
  have h1 := h r hr hrρ (z.1, x) (hmem x hx)
  rwa [parabPoly, sub_self, mul_zero, add_zero] at h1

/-- A backward cylinder with an earlier center is contained in the cylinder of twice the radius if
the radius is the distance of the centers. -/
theorem cylinder_subset_cylinder_two_mul {E : Type*} [NormedAddCommGroup E] {w z : ℝ × E}
    (h : w.1 ≤ z.1) :
    cylinder w (parabolicDist w z) ⊆ cylinder z (2 * parabolicDist w z) := by
  have h1 := mem_closedCylinder_of_parabolicDist_le h le_rfl
  refine prod_mono (fun t ht ↦ ⟨?_, ht.2.trans h⟩) (ball_subset_ball' ?_)
  · linarith [h1.1.1, ht.1, sq_nonneg (parabolicDist w z)]
  · linarith [mem_closedBall.1 h1.2]

/-- **Comparison of the quadratic parts.** If polynomials of parabolic degree two approximate `u` on
the cylinders with the centers `z` and `w` with the error `M (r/ρ)^{2+α}`, then their quadratic
parts differ by at most `C M ρ^{-2} (d(w, z)/ρ)^α`, with the parabolic distance `d`. -/
theorem exists_quadratic_part_sub_le_of_approx (d : ℕ+) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z w : ℝ × 𝔼 d) (ρ M c c' a a' : ℝ) (l l' : (𝔼 d) →L[ℝ] ℝ)
      (B B' : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (u : ℝ × (𝔼 d) → ℝ), 0 < ρ → 0 ≤ M →
      (∀ v v', B v v' = B v' v) → (∀ v v', B' v v' = B' v' v) →
      (∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cylinder z r,
        |u y - parabPoly z c l B a y| ≤ M * (r / ρ) ^ (2 + α)) →
      (∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cylinder w r,
        |u y - parabPoly w c' l' B' a' y| ≤ M * (r / ρ) ^ (2 + α)) →
      w.1 ≤ z.1 → 0 < parabolicDist w z → parabolicDist w z ≤ ρ / 2 →
      ρ ^ 2 * ‖B - B'‖ ≤ C * M * (parabolicDist w z / ρ) ^ α := by
  obtain ⟨K, hK, hcoeff⟩ := exists_parabPoly_coeff_le_of_ae_abs_le d
  refine ⟨K * (2 ^ (2 + α) + 1), by positivity,
    fun z w ρ M c c' a a' l l' B B' u hρ hM hB hB' hz hw hwz hr hrρ ↦ ?_⟩
  set r := parabolicDist w z
  have hsub : cylinder w r ⊆ cylinder z (2 * r) := cylinder_subset_cylinder_two_mul hwz
  have h1 := (hcoeff w r (M * (r / ρ) ^ (2 + α) + M * (2 * r / ρ) ^ (2 + α))
    (parabPoly z c l B a w - c') (a - a') (l + B (w.2 - z.2) - l') (B - B') hr (by positivity)
    (fun v v' ↦ by simp only [sub_apply, hB v v', hB' v v'])
    (ae_restrict_of_forall_mem (measurableSet_cylinder w r) fun y hy ↦ by
      rw [← parabPoly_sub, ← parabPoly_eq_parabPoly hB w, Pi.sub_apply, ← sub_sub_sub_cancel_left]
      exact (abs_sub _ _).trans (add_le_add (hw r hr (by linarith) y hy)
        (hz (2 * r) (by positivity) (by linarith) y (hsub hy))))).2.2.1
  rw [mul_div_assoc, Real.mul_rpow zero_le_two (by positivity)] at h1
  exact sq_mul_le_rpow_of_sq_mul_le_rpow hr hρ (h1.trans_eq (by ring))

/-! ### The coefficients -/

/-- **Coefficients of the parabolic Schauder theory** on a set `U`, normalized at the scale `R`: the
matrix `A` is elliptic, `R |b|` and `R² |c|` are bounded by `κ`, and `A`, `R b`, `R² c` are Hölder
continuous for the parabolic distance `d`, with `|A(y) − A(z)| ≤ κ (d(y, z)/R)^α`, and similarly for
`b` and `c`. -/
structure IsSchauderCoeff (U : Set (ℝ × 𝔼 d)) (α lam Lam κ R : ℝ)
    (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c : ℝ × (𝔼 d) → ℝ) : Prop where
  /-- The lower ellipticity bound. -/
  lower : ∀ y ∈ U, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A y ξ) ξ
  /-- The upper ellipticity bound. -/
  upper : ∀ y ∈ U, ‖A y‖ ≤ Lam
  /-- The bound of the drift. -/
  norm_drift_le : ∀ y ∈ U, R * ‖b y‖ ≤ κ
  /-- The bound of the zeroth-order coefficient. -/
  abs_potential_le : ∀ y ∈ U, R ^ 2 * |c y| ≤ κ
  /-- The Hölder bound of the matrix. -/
  matrix_sub_le : ∀ y ∈ U, ∀ z ∈ U, ‖A y - A z‖ ≤ κ * (parabolicDist y z / R) ^ α
  /-- The Hölder bound of the drift. -/
  drift_sub_le : ∀ y ∈ U, ∀ z ∈ U, R * ‖b y - b z‖ ≤ κ * (parabolicDist y z / R) ^ α
  /-- The Hölder bound of the zeroth-order coefficient. -/
  potential_sub_le : ∀ y ∈ U, ∀ z ∈ U, R ^ 2 * |c y - c z| ≤ κ * (parabolicDist y z / R) ^ α

/-- The normalized bounds improve on smaller sets and at smaller scales. -/
theorem IsSchauderCoeff.mono {U V : Set (ℝ × 𝔼 d)} {α lam Lam κ R D : ℝ}
    {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d} {c : ℝ × (𝔼 d) → ℝ}
    (h : IsSchauderCoeff U α lam Lam κ R A b c) (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hVU : V ⊆ U)
    (hD : 0 < D) (hDR : D ≤ R) : IsSchauderCoeff V α lam Lam κ D A b c := by
  have h1 : ∀ x y : ℝ × 𝔼 d,
      κ * (parabolicDist x y / R) ^ α ≤ κ * (parabolicDist x y / D) ^ α := fun x y ↦ by
    have := parabolicDist_nonneg x y
    have hR : 0 < R := hD.trans_le hDR
    gcongr
  refine ⟨fun x hx ↦ h.lower x (hVU hx), fun x hx ↦ h.upper x (hVU hx), fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx y hy ↦ (h.matrix_sub_le x (hVU hx) y (hVU hy)).trans (h1 x y),
    fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · exact le_trans (by gcongr) (h.norm_drift_le x (hVU hx))
  · exact le_trans (by gcongr) (h.abs_potential_le x (hVU hx))
  · exact le_trans (by gcongr) ((h.drift_sub_le x (hVU hx) y (hVU hy)).trans (h1 x y))
  · exact le_trans (by gcongr) ((h.potential_sub_le x (hVU hx) y (hVU hy)).trans (h1 x y))

/-- **The right-hand side in the parabolic Schauder theory** on a set `U`, normalized at the scale
`R`: `R² |f| ≤ Φ` and `R² |f(y) − f(z)| ≤ Φ (d(y, z)/R)^α` for the parabolic distance `d`. -/
structure IsSchauderData (U : Set (ℝ × 𝔼 d)) (α Φ R : ℝ) (f : ℝ × (𝔼 d) → ℝ) : Prop where
  /-- The bound of the function. -/
  abs_le : ∀ y ∈ U, R ^ 2 * |f y| ≤ Φ
  /-- The Hölder bound. -/
  abs_sub_le : ∀ y ∈ U, ∀ z ∈ U, R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α

/-- The constant in the bounds of the right-hand side is nonnegative. -/
theorem IsSchauderData.nonneg {U : Set (ℝ × 𝔼 d)} {α Φ R : ℝ} {f : ℝ × (𝔼 d) → ℝ} {y : ℝ × 𝔼 d}
    (h : IsSchauderData U α Φ R f) (hy : y ∈ U) : 0 ≤ Φ :=
  (by positivity : 0 ≤ R ^ 2 * |f y|).trans (h.abs_le y hy)

/-- The bounds of the right-hand side improve on smaller sets and at smaller scales. -/
theorem IsSchauderData.mono {U V : Set (ℝ × 𝔼 d)} {α Φ R D : ℝ} {f : ℝ × (𝔼 d) → ℝ}
    (h : IsSchauderData U α Φ R f) (hα : 0 ≤ α) (hVU : V ⊆ U) (hD : 0 < D) (hDR : D ≤ R) :
    IsSchauderData V α Φ D f := by
  refine ⟨fun y hy ↦ le_trans (by gcongr) (h.abs_le y (hVU hy)), fun y hy z hz ↦ ?_⟩
  have hΦ := h.nonneg (hVU hy)
  have hR : 0 < R := hD.trans_le hDR
  have hd := parabolicDist_nonneg y z
  exact le_trans (by gcongr) ((h.abs_sub_le y (hVU hy) z (hVU hz)).trans (by gcongr))

section Freezing

variable {U : Set (ℝ × 𝔼 d)} {α lam Lam κ R ρ Φ S P₁ P₂ P₃ : ℝ}
  {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d} {c f u : ℝ × (𝔼 d) → ℝ} {z : ℝ × 𝔼 d}

/-- **The error of freezing the coefficients** between two points `y` and `z`, by the variation `T₀`
of `u` and `T₁` of `Du` between these points. -/
theorem abs_frozen_sub_le_of_variation (hR : 0 < R) (hκ : 0 ≤ κ) {T₀ T₁ : ℝ} (_hT₁ : 0 ≤ T₁)
    (_hP₁ : 0 ≤ P₁) {y : ℝ × 𝔼 d} (hyU : y ∈ U) (hzU : z ∈ U)
    (hco : IsSchauderCoeff U α lam Lam κ R A b c)
    (hy : timeDeriv u y =
      hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y + f y)
    (hz : timeDeriv u z =
      hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z) + spaceFDeriv u z (b z) + c z * u z + f z)
    (hf : R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α) (h0 : |u z| ≤ S)
    (h1 : R * ‖spaceFDeriv u y‖ ≤ P₁) (h2 : R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P₂)
    (hosc0 : |u y - u z| ≤ T₀ * (parabolicDist y z / R) ^ α)
    (hosc1 : R * ‖spaceFDeriv u y - spaceFDeriv u z‖ ≤ T₁ * (parabolicDist y z / R) ^ α) :
    R ^ 2 * |(timeDeriv u y - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y)) -
      (timeDeriv u z - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z))| ≤
        (Φ + κ * P₁ + κ * T₁ + κ * T₀ + κ * S + d * κ * P₂) * (parabolicDist y z / R) ^ α := by
  have hδ0 : 0 ≤ (parabolicDist y z / R) ^ α :=
    Real.rpow_nonneg (div_nonneg (parabolicDist_nonneg y z) hR.le) _
  have e0 : (timeDeriv u y - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y)) -
      (timeDeriv u z - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z)) =
      (f y - f z) + (spaceFDeriv u y (b y - b z) + (spaceFDeriv u y - spaceFDeriv u z) (b z)) +
        (c y * (u y - u z) + (c y - c z) * u z) +
          hessianTrace (A y - A z) (spaceFDeriv (spaceFDeriv u) y) := by
    rw [hessianTrace_sub_left, hy, hz, map_sub, sub_apply]
    ring
  rw [e0]
  exact sq_mul_abs_frozen_error_le hR.le hκ hδ0 hf h1 hosc1 (hco.drift_sub_le y hyU z hzU)
    (hco.norm_drift_le z hzU) (hco.abs_potential_le y hyU) (hco.potential_sub_le y hyU z hzU) hosc0
    h0 (hco.matrix_sub_le y hyU z hzU) h2

/-- **The error of freezing the coefficients** from bounds of the variation of `u` and `Du` between
two points `y` and `z`, where `R |Du| ≤ P₁`, `R² |D²u| ≤ P₂` and `R² |∂ₜu| ≤ P₃`. The numbers `m`
and `n` are the constants in the bound of the variation of `Du`. -/
theorem abs_frozen_sub_le_of_gradient_variation (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 < R)
    (hκ : 0 ≤ κ) (hP₃ : 0 ≤ P₃) {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) {y : ℝ × 𝔼 d} (hyU : y ∈ U)
    (hzU : z ∈ U) (hco : IsSchauderCoeff U α lam Lam κ R A b c)
    (heq : ∀ y ∈ U, timeDeriv u y =
      hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y + f y)
    (hf : R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α) (h0 : |u z| ≤ S)
    (h1 : R * ‖spaceFDeriv u y‖ ≤ P₁) (h2 : R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P₂)
    (hyz : parabolicDist y z ≤ R)
    (hosc0 : |u y - u z| ≤ P₃ / R ^ 2 * |y.1 - z.1| + P₁ / R * dist y.2 z.2)
    (hosc1 : ‖spaceFDeriv u y - spaceFDeriv u z‖ ≤
      (m * (P₂ / R ^ 2) + n * (P₃ / R ^ 2)) * parabolicDist y z) :
    R ^ 2 * |(timeDeriv u y - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y)) -
      (timeDeriv u z - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z))| ≤
        (Φ + 2 * κ * P₁ + κ * S + (d + m) * κ * P₂ + (n + 1) * κ * P₃) *
          (parabolicDist y z / R) ^ α := by
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖spaceFDeriv u y‖).trans h1
  have hP₂ : 0 ≤ P₂ :=
    (by positivity : (0 : ℝ) ≤ R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖).trans h2
  have hp0 := parabolicDist_nonneg y z
  set δ := parabolicDist y z / R with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one hR).2 hyz
  have hδα : δ ≤ δ ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hδ0 hδ1 hα hα1
  have hδR : parabolicDist y z = δ * R := (div_mul_cancel₀ _ hR.ne').symm
  have hosc0' : |u y - u z| ≤ (P₁ + P₃) * δ ^ α := by
    have h5 : |y.1 - z.1| ≤ (δ * R) ^ 2 := hδR ▸ abs_sub_le_sq_parabolicDist y z
    have h6 : dist y.2 z.2 ≤ δ * R := hδR ▸ le_max_right _ _
    calc |u y - u z| ≤ P₃ / R ^ 2 * |y.1 - z.1| + P₁ / R * dist y.2 z.2 := hosc0
      _ ≤ P₃ / R ^ 2 * (δ * R) ^ 2 + P₁ / R * (δ * R) := by gcongr
      _ = P₃ * (δ * δ) + P₁ * δ := by field_simp
      _ ≤ P₃ * (δ * 1) + P₁ * δ := by gcongr
      _ = (P₁ + P₃) * δ := by ring
      _ ≤ _ := by gcongr
  have hosc1' : R * ‖spaceFDeriv u y - spaceFDeriv u z‖ ≤ (m * P₂ + n * P₃) * δ ^ α := by
    rw [hδR] at hosc1
    calc R * ‖spaceFDeriv u y - spaceFDeriv u z‖ ≤
          R * ((m * (P₂ / R ^ 2) + n * (P₃ / R ^ 2)) * (δ * R)) := by gcongr
      _ = (m * P₂ + n * P₃) * δ := by field_simp
      _ ≤ _ := by gcongr
  refine (abs_frozen_sub_le_of_variation hR hκ (by positivity) hP₁ hyU hzU hco (heq y hyU)
    (heq z hzU) hf h0 h1 h2 hosc0' hosc1').trans_eq ?_
  ring

/-- **The error of freezing the coefficients.** With `R |Du| ≤ P₁`, `R² |D²u| ≤ P₂`,
`R² |∂ₜu| ≤ P₃` and `|u| ≤ S` on a closed cylinder with the center `z`, the function
`∂ₜu − tr(A(z) D²u)` differs from its value at `z` by a Hölder term. -/
theorem abs_frozen_sub_le (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 < R) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hρR : ρ ≤ R) (hVU : closedCylinder z ρ ⊆ U)
    (hco : IsSchauderCoeff (closedCylinder z ρ) α lam Lam κ R A b c) (hu : IsC21On u U)
    (heq : ∀ y ∈ closedCylinder z ρ, timeDeriv u y =
      hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y + f y)
    (hf : ∀ y ∈ closedCylinder z ρ, R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α)
    (h0 : ∀ y ∈ closedCylinder z ρ, |u y| ≤ S)
    (h1 : ∀ y ∈ closedCylinder z ρ, R * ‖spaceFDeriv u y‖ ≤ P₁)
    (h2 : ∀ y ∈ closedCylinder z ρ, R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P₂)
    (h3 : ∀ y ∈ closedCylinder z ρ, R ^ 2 * |timeDeriv u y| ≤ P₃) {y : ℝ × 𝔼 d}
    (hy : y ∈ closedCylinder z ρ) :
    R ^ 2 * |(timeDeriv u y - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y)) -
      (timeDeriv u z - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z))| ≤
        (Φ + 2 * κ * P₁ + κ * S + (d + 3) * κ * P₂ + 3 * κ * P₃) *
          (parabolicDist y z / R) ^ α := by
  have hz := mem_closedCylinder_self z hρ
  have hP₃ : 0 ≤ P₃ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |timeDeriv u z|).trans (h3 z hz)
  have h1' : ∀ w ∈ closedCylinder z ρ, ‖spaceFDeriv u w‖ ≤ P₁ / R := fun w hw ↦
    (le_div_iff₀' hR).2 (h1 w hw)
  have h2' : ∀ w ∈ closedCylinder z ρ, ‖spaceFDeriv (spaceFDeriv u) w‖ ≤ P₂ / R ^ 2 := fun w hw ↦
    (le_div_iff₀' (by positivity)).2 (h2 w hw)
  have h3' : ∀ w ∈ closedCylinder z ρ, ‖timeDeriv u w‖ ≤ P₃ / R ^ 2 := fun w hw ↦
    (le_div_iff₀' (by positivity)).2 (h3 w hw)
  refine (abs_frozen_sub_le_of_gradient_variation hα hα1 hR hκ hP₃ (m := 3) (n := 2) (by norm_num)
    (by norm_num) hy hz hco heq (hf y hy) (h0 z hz) (h1 y hy) (h2 y hy)
    ((parabolicDist_le_of_mem_closedCylinder hρ hy).trans hρR)
    (hu.norm_sub_le (convex_Icc _ _) (convex_closedBall _ _) hVU h1' h3' hy hz)
    (hu.norm_spaceFDeriv_sub_le hρ hVU h2' h3' hy)).trans_eq ?_
  ring

/-- **The size of the frozen data.** With `Q = S + Φ + σ² P₁ + σ^{2+α} P₂`, the constants in the
frozen equation at the scale `σR` are bounded by multiples of `Q`. -/
theorem frozen_size_le {σ Λ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hΛ : 0 ≤ Λ) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hS : 0 ≤ S) (hΦ : 0 ≤ Φ) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {G M' : ℝ}
    (hG : R ^ 2 * G ≤ κ * P₁ + κ * S + Φ)
    (hM' : M' ≤ Φ + 2 * κ * P₁ + κ * S + (d + 5) * κ * P₂ +
      9 * κ * (d * Λ * P₂ + κ * P₁ + κ * S + Φ)) :
    S + σ ^ 2 * (R ^ 2 * G) + σ ^ (2 + α) * M' ≤
      (2 + κ + (1 + (d + 8) * κ + 9 * κ * (d * Λ + 2 * κ + 1))) *
        (S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) := by
  set K₁ := 1 + (d + 8) * κ + 9 * κ * (d * Λ + 2 * κ + 1) with hK₁
  have hσ2 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσ1
  have hσα : σ ^ (2 + α) ≤ σ ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hσ hσ1 (by linarith)
  have hM'K : M' ≤ K₁ * (S + Φ + P₁ + P₂) := by
    have h4 : 0 ≤ (1 + (d + 7) * κ + 9 * κ * (d * Λ + κ + 1)) * S +
        ((d + 8) * κ + 9 * κ * (d * Λ + 2 * κ)) * Φ +
        (1 + (d + 6) * κ + 9 * κ * (d * Λ + κ + 1)) * P₁ + (1 + 3 * κ + 9 * κ * (2 * κ + 1)) * P₂ :=
      by positivity
    rw [hK₁]
    linarith
  have h1 : σ ^ (2 + α) * M' ≤ K₁ * (S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) := by
    calc σ ^ (2 + α) * M' ≤ σ ^ (2 + α) * (K₁ * (S + Φ + P₁ + P₂)) := by gcongr
      _ = K₁ * (σ ^ (2 + α) * S + σ ^ (2 + α) * Φ + σ ^ (2 + α) * P₁ + σ ^ (2 + α) * P₂) := by ring
      _ ≤ K₁ * (1 * S + 1 * Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) := by
          have := hσα.trans hσ2
          gcongr
      _ = _ := by rw [one_mul, one_mul]
  have h2 : 0 ≤ κ * Φ + σ ^ 2 * P₁ + (2 + κ) * (σ ^ (2 + α) * P₂) + σ ^ 2 * P₁ := by positivity
  linarith [mul_le_mul_of_nonneg_left hG (sq_nonneg σ), mul_le_mul_of_nonneg_right hσ2 hΦ,
    mul_le_mul_of_nonneg_right hσ2 (mul_nonneg hκ hS)]

/-- The bound of the time derivative by the equation. -/
theorem abs_timeDeriv_le {y : ℝ × 𝔼 d} (hR : 0 < R) (hκ : 0 ≤ κ)
    (hco : IsSchauderCoeff U α lam Lam κ R A b c) (hy : y ∈ U)
    (heq : timeDeriv u y = hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) +
      spaceFDeriv u y (b y) + c y * u y + f y) (hf : R ^ 2 * |f y| ≤ Φ) (h0 : |u y| ≤ S)
    (h1 : R * ‖spaceFDeriv u y‖ ≤ P₁) (h2 : R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P₂) :
    R ^ 2 * |timeDeriv u y - hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y)| ≤
        κ * P₁ + κ * S + Φ ∧
      R ^ 2 * |timeDeriv u y| ≤ d * Lam * P₂ + κ * P₁ + κ * S + Φ := by
  have e1 := mul_abs_hessianTrace_le (sq_nonneg R) (hco.upper y hy) h2
  have e2 : timeDeriv u y - hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) =
      spaceFDeriv u y (b y) + c y * u y + f y := by
    rw [heq]
    ring
  have e3 := sq_mul_abs_lower_order_le hR.le hκ h1 (hco.norm_drift_le y hy)
    (hco.abs_potential_le y hy) h0 hf
  rw [← e2] at e3
  refine ⟨e3, ?_⟩
  have h5 := abs_add_le (timeDeriv u y - hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y))
    (hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y))
  rw [sub_add_cancel] at h5
  linarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg R)]

/-- **The frozen data at the scale `σR`.** Let `|u| ≤ S`, `R |Du| ≤ P₁`, `R² |D²u| ≤ P₂` and
`R² |f| ≤ Φ` on a set `V` that contains `z`. With the bound `P₃` of `R² |∂ₜu|` from the equation,
the constant `σ^α M' / R²` in the Hölder condition of the frozen equation and its value at `z` are
bounded by multiples of `Q = S + Φ + σ² P₁ + σ^{2+α} P₂`. -/
theorem frozen_data_bounds {V : Set (ℝ × 𝔼 d)} {σ M' m n : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hm : 0 ≤ m) (hm5 : m ≤ 5) (hn : 0 ≤ n) (hn9 : n ≤ 9)
    (hz : z ∈ V) (hco : IsSchauderCoeff V α lam Lam κ R A b c)
    (heq : ∀ y ∈ V, timeDeriv u y = hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) +
      spaceFDeriv u y (b y) + c y * u y + f y)
    (hf : ∀ y ∈ V, R ^ 2 * |f y| ≤ Φ) (h0 : ∀ y ∈ V, |u y| ≤ S)
    (h1 : ∀ y ∈ V, R * ‖spaceFDeriv u y‖ ≤ P₁)
    (h2 : ∀ y ∈ V, R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P₂)
    (hP₃ : P₃ = d * max Lam 0 * P₂ + κ * P₁ + κ * S + Φ)
    (hM' : M' = Φ + 2 * κ * P₁ + κ * S + (d + m) * κ * P₂ + n * κ * P₃) :
    0 ≤ S ∧ S ≤ S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂ ∧ 0 ≤ M' ∧
      (∀ y ∈ V, R ^ 2 * |timeDeriv u y| ≤ P₃) ∧
      S + (σ * R) ^ 2 * |timeDeriv u z - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z)| +
          (σ * R) ^ 2 * (σ ^ α * M' / R ^ 2) ≤
        (2 + κ + (1 + (d + 8) * κ + 9 * κ * (d * max Lam 0 + 2 * κ + 1))) *
          (S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z hz)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z|).trans (hf z hz)
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖spaceFDeriv u z‖).trans (h1 z hz)
  have hP₂ : 0 ≤ P₂ :=
    (by positivity : (0 : ℝ) ≤ R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z‖).trans (h2 z hz)
  have hΛ : 0 ≤ max Lam 0 := le_max_right _ _
  have hT := fun y hy ↦ abs_timeDeriv_le hR hκ hco hy (heq y hy) (hf y hy) (h0 y hy) (h1 y hy)
    (h2 y hy)
  have hP₃0 : 0 ≤ P₃ := by rw [hP₃]; positivity
  refine ⟨hS, ?_, by rw [hM']; positivity, fun y hy ↦ (hT y hy).2.trans ?_, ?_⟩
  · linarith [(by positivity : 0 ≤ Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂)]
  · rw [hP₃]
    gcongr
    exact le_max_left _ _
  have h5 : (σ * R) ^ 2 * (σ ^ α * M' / R ^ 2) = σ ^ (2 + α) * M' := by
    rw [Real.rpow_add hσ, Real.rpow_two]
    field_simp
  rw [h5, mul_pow, mul_assoc]
  exact frozen_size_le hα hκ hΛ hσ hσ1 hS hΦ hP₁ hP₂ (hT z hz).1 (by
    rw [hM', ← hP₃]
    gcongr)

/-- The change of the scale in a Hölder bound. -/
theorem div_rpow_eq_mul_div_mul_rpow {σ p : ℝ} (hσ : 0 < σ) (hR : 0 < R) (hp : 0 ≤ p) (α : ℝ) :
    (p / R) ^ α = σ ^ α * (p / (σ * R)) ^ α := by
  rw [← Real.mul_rpow hσ.le (by positivity)]
  congr 1
  field_simp

/-- A Hölder bound at the scale `R` in the normalization at the scale `σR`. -/
theorem le_mul_rpow_of_sq_mul_le {σ M p r x : ℝ} (hσ : 0 < σ) (hR : 0 < R) (hα : 0 ≤ α)
    (hM : 0 ≤ M) (hp : 0 ≤ p) (hpr : p ≤ r) (h : R ^ 2 * x ≤ M * (p / R) ^ α) :
    x ≤ σ ^ α * M / R ^ 2 * (r / (σ * R)) ^ α := by
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), mul_right_comm,
    ← div_rpow_eq_mul_div_mul_rpow hσ hR (hp.trans hpr), mul_comm _ M]
  exact h.trans (by gcongr)

/-- The quadratic part of an approximating polynomial is bounded by the sizes of the function and of
the error. -/
private theorem exists_quadratic_part_le_of_approx (d : ℕ+) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : ℝ × 𝔼 d) (r S N c a : ℝ) (l : (𝔼 d) →L[ℝ] ℝ)
      (B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (u : ℝ × (𝔼 d) → ℝ), 0 < r → (∀ v v', B v v' = B v' v) →
      (∀ y ∈ cylinder z r, |u y| ≤ S) → (∀ y ∈ cylinder z r, |u y - parabPoly z c l B a y| ≤ N) →
      r ^ 2 * ‖B‖ ≤ K * (S + N) := by
  obtain ⟨K, hK, h⟩ := exists_parabPoly_coeff_le_of_ae_abs_le d
  refine ⟨K, hK, fun z r S N c a l B u hr hB h0 h1 ↦ ?_⟩
  have h2 : ∀ y ∈ cylinder z r, |parabPoly z c l B a y| ≤ S + N := fun y hy ↦ by
    rw [← sub_sub_cancel (u y) (parabPoly _ _ _ _ _ _)]
    exact (abs_sub _ _).trans (add_le_add (h0 y hy) (h1 y hy))
  exact (h z r _ c a l B hr ((abs_nonneg _).trans (h2 z (mem_cylinder_self z hr))) hB
    (ae_restrict_of_forall_mem (measurableSet_cylinder z r) h2)).2.2.1

/-- **The estimate at one point.** Let `|u| ≤ S`, `R |Du| ≤ P₁` and `R² |D²u| ≤ P₂` on the closed
cylinder with the center `z` and the radius `σR`, `σ ≤ 1`. Then a polynomial of parabolic degree two
with the coefficients `u(z)`, `Du(z)`, `D²u(z)` approximates `u` on all smaller cylinders with an
error of the order `2 + α`. The size contains `P₂` only with the factor `σ^{2+α}`, so that this term
can be absorbed for small `σ`. -/
theorem exists_local_hessian_estimate (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z : ℝ × 𝔼 d) (R σ Φ S P₁ P₂ : ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ), IsOpen U →
      closedCylinder z (σ * R) ⊆ U → 0 < R → 0 < σ → σ ≤ 1 →
      IsSchauderCoeff (closedCylinder z (σ * R)) α lam Lam κ R A b c → IsC21On u U →
      (∀ y ∈ closedCylinder z (σ * R), timeDeriv u y =
        hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y +
          f y) →
      (∀ y ∈ closedCylinder z (σ * R), R ^ 2 * |f y| ≤ Φ) →
      (∀ y ∈ closedCylinder z (σ * R), R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α) →
      (∀ y ∈ closedCylinder z (σ * R), |u y| ≤ S) →
      (∀ y ∈ closedCylinder z (σ * R), R * ‖spaceFDeriv u y‖ ≤ P₁) →
      (∀ y ∈ closedCylinder z (σ * R), R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P₂) →
      σ ^ 2 * (R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z‖) ≤
        C * (S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) ∧
      ∃ a, ∀ r, 0 < r → r ≤ σ * R → ∀ y ∈ cylinder z r,
        |u y - parabPoly z (u z) (spaceFDeriv u z) (spaceFDeriv (spaceFDeriv u) z) a y| ≤
          C * (S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) * (r / (σ * R)) ^ (2 + α) := by
  obtain ⟨C₁, hC₁, happ⟩ := exists_parabolic_approximation d hα hα1 hlam Lam
  obtain ⟨K, hK, hcoeff⟩ := exists_quadratic_part_le_of_approx d
  set K₂ := 2 + κ + (1 + (d + 8) * κ + 9 * κ * (d * max Lam 0 + 2 * κ + 1)) with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨C₁ * K₂ + K * (1 + C₁ * K₂), by positivity,
    fun U z R σ Φ S P₁ P₂ A b c f u hU hsub hR hσ hσ1 hco hu heq hf0 hf h0 h1 h2 ↦ ?_⟩
  have hρ0 : 0 < σ * R := by positivity
  have hρR : σ * R ≤ R := mul_le_of_le_one_left hR.le hσ1
  have hz : z ∈ closedCylinder z (σ * R) := mem_closedCylinder_self z hρ0.le
  have hcc := cylinder_subset_closedCylinder z (σ * R)
  have hcU := hcc.trans hsub
  obtain ⟨M', hM'⟩ : ∃ M', M' = Φ + 2 * κ * P₁ + κ * S + (d + 3) * κ * P₂ +
    3 * κ * (d * max Lam 0 * P₂ + κ * P₁ + κ * S + Φ) := ⟨_, rfl⟩
  obtain ⟨hS, hSQ, hM'0, h3, hN⟩ := frozen_data_bounds hα hκ hR hσ hσ1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hz hco heq hf0 h0 h1 h2 rfl hM'
  set Q := S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂ with hQ
  have hQ0 : 0 ≤ Q := hS.trans hSQ
  set G := fun y ↦ timeDeriv u y - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y) with hG
  -- the frozen equation
  have hosc : ∀ r, 0 < r → r ≤ σ * R → ∀ᵐ y ∂volume.restrict (cylinder z r),
      |G y - G z| ≤ σ ^ α * M' / R ^ 2 * (r / (σ * R)) ^ α := fun r hr hrρ ↦
    ae_restrict_of_forall_mem (measurableSet_cylinder z r) fun y hy ↦ by
      have hy' := cylinder_subset_closedCylinder z r hy
      exact le_mul_rpow_of_sq_mul_le hσ hR hα.le hM'0 (parabolicDist_nonneg y z)
        (parabolicDist_le_of_mem_closedCylinder hr.le hy') (hM' ▸ abs_frozen_sub_le hα.le hα1.le hR
          hκ hρ0.le hρR hsub hco hu heq hf h0 h1 h2 h3
            (closedCylinder_subset_closedCylinder z hr.le hrρ hy'))
  have hsol := hu.isWeakSolution (T₀ := z.1 - (σ * R) ^ 2) (T₁ := z.1) (Ω := openBall z.2 (σ * R))
    hU (A z) isBounded_ball ((Set.prod_mono Subset.rfl closure_ball_subset_closedBall).trans hsub)
  obtain ⟨c₀, l₀, B₀, a₀, hB₀, hp⟩ := happ z (σ * R) (G z) (σ ^ α * M' / R ^ 2) S (A z) G u _ hρ0
    (by positivity) hS (hco.lower z hz) (hco.upper z hz) hsol
    (((hu.continuousOn_timeDeriv_sub_hessianTrace (A z)).mono hcU).aestronglyMeasurable
      (measurableSet_cylinder z _)) hosc
    (ae_restrict_of_forall_mem (measurableSet_cylinder z _) fun y hy ↦ h0 y (hcc hy))
  have hp' : ∀ r, 0 < r → r ≤ σ * R → ∀ y ∈ cylinder z r,
      |u y - parabPoly z c₀ l₀ B₀ a₀ y| ≤ C₁ * K₂ * Q * (r / (σ * R)) ^ (2 + α) :=
    fun r hr hrρ ↦ by
      have hcr : ContinuousOn (u - parabPoly z c₀ l₀ B₀ a₀) (cylinder z r) :=
        (hu.continuousOn.mono ((cylinder_subset_cylinder z hr.le hrρ).trans hcU)).sub
          continuous_parabPoly.continuousOn
      refine forall_abs_le_of_ae hr hcr ((eLpNorm_top_avgMeasure_le_iff hr (by positivity)
        (hcr.aestronglyMeasurable (measurableSet_cylinder z r))).1
          ((hp r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)))
      rw [mul_assoc C₁ K₂]
      gcongr
  obtain ⟨rfl, rfl, rfl⟩ := eq_taylor_of_parabPoly_approx hα hU hu hρ0 (by positivity) hcU hB₀ hp'
  refine ⟨?_, a₀, fun r hr hrρ y hy ↦ (hp' r hr hrρ y hy).trans ?_⟩
  · have h5 := hcoeff z (σ * R) S (C₁ * K₂ * Q) _ a₀ _ _ u hρ0 hB₀ (fun y hy ↦ h0 y (hcc hy))
      (by simpa [div_self hρ0.ne'] using hp' _ hρ0 le_rfl)
    have h6 : 0 ≤ C₁ * K₂ * Q := by positivity
    rw [mul_pow, mul_assoc] at h5
    linarith [mul_le_mul_of_nonneg_left hSQ hK.le]
  · gcongr
    exact le_add_of_nonneg_right (by positivity)

end Freezing

end EllipticRegularity.Parabolic
