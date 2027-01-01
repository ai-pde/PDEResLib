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
  set V : Set (ℝ × 𝔼 d) := Ioo T₀ T₁ ×ˢ B with hV
  have hVo : IsOpen V := isOpen_Ioo.prod hB
  have hVc : V ⊆ Ioc T₀ T₁ ×ˢ B := prod_mono Ioo_subset_Ioc_self Subset.rfl
  have h1 : (fun y ↦ max |w y| X) =ᵐ[volume.restrict V] fun _ ↦ X := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVc h] with y hy
    exact max_eq_right hy
  have h2 := Measure.eqOn_open_of_ae_eq h1 hVo ((hw.mono hVc).abs.sup continuousOn_const)
    continuousOn_const
  intro y hy
  have hcl : y ∈ closure V := by
    rw [hV, closure_prod_eq, closure_Ioo hT.ne]
    exact ⟨Ioc_subset_Icc_self hy.1, subset_closure hy.2⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine le_of_tendsto ((hw y hy).mono hVc).abs ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact max_eq_right_iff.1 (h2 hx)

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
  have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d) z.2 hr
  have hmem : ∀ x ∈ ball z.2 r, (z.1, x) ∈ cylinder z r := fun x hx ↦
    ⟨(mem_cylinder_self z hr).1, hx⟩
  have hm : AEStronglyMeasurable ((fun x ↦ u (z.1, x)) - quadPoly z.2 c l B)
      ((euclidean d).avgMeasure z.2 r) :=
    (((hs.continuousOn.mono fun x hx ↦ hsub (cylinder_subset_cylinder z hr.le hrρ
      (hmem x hx))).sub continuous_quadPoly.continuousOn).aestronglyMeasurable
        measurableSet_ball).smul_measure _
  refine (eLpNorm_le_of_ae_bound (C := M * (r / ρ) ^ (2 + α)) hm ?_).trans_eq (by simp)
  rw [CylinderGeometry.ae_avgMeasure_iff (G := euclidean d) z.2 hr]
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have h1 := h r hr hrρ (z.1, x) (hmem x hx)
  rwa [parabPoly, sub_self, mul_zero, add_zero] at h1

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
  obtain ⟨K, hK, hcoeff⟩ := exists_parabolic_coeff_le (d : ℕ) (le_top : 1 ≤ (⊤ : ℝ≥0∞))
  refine ⟨K * (2 ^ (2 + α) + 1), by positivity,
    fun z w ρ M c c' a a' l l' B B' u hρ hM hB hB' hz hw hwz hr hrρ ↦ ?_⟩
  set r := parabolicDist w z with hrd
  have hsub : cylinder w r ⊆ cylinder z (2 * r) := by
    have h1 := mem_closedCylinder_of_parabolicDist_le hwz hrd.symm.le
    refine prod_mono (fun t ht ↦ ⟨?_, ht.2.trans hwz⟩) (ball_subset_ball' ?_)
    · linarith [h1.1.1, ht.1, sq_nonneg r]
    · linarith [mem_closedBall.1 h1.2]
  set c₁ := parabPoly z c l B a w
  set l₁ := l + B (w.2 - z.2)
  set X := M * (r / ρ) ^ (2 + α) + M * (2 * r / ρ) ^ (2 + α) with hX
  have hX0 : 0 ≤ X := by positivity
  have hp : ∀ y ∈ cylinder w r, |parabPoly w (c₁ - c') (l₁ - l') (B - B') (a - a') y| ≤ X := by
    intro y hy
    have h2 : parabPoly w (c₁ - c') (l₁ - l') (B - B') (a - a') y =
        (u y - parabPoly w c' l' B' a' y) - (u y - parabPoly z c l B a y) := by
      rw [← parabPoly_sub, ← parabPoly_eq_parabPoly hB w, Pi.sub_apply, sub_sub_sub_cancel_left]
    rw [h2]
    exact (abs_sub _ _).trans (add_le_add (hw r hr (by linarith) y hy)
      (hz (2 * r) (by positivity) (by linarith) y (hsub hy)))
  have h3 := hcoeff w r (c₁ - c') (a - a') (l₁ - l') (B - B') hr fun v v' ↦ by
    simp only [sub_apply, hB v v', hB' v v']
  have h4 := h3.trans (mul_le_mul_right ((eLpNorm_top_avgMeasure_le_iff hr hX0
    continuous_parabPoly.aestronglyMeasurable).2 ((ae_restrict_iff' (measurableSet_cylinder w r)).2
      (ae_of_all _ hp))) _)
  rw [← ENNReal.ofReal_mul hK.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have h5 : r ^ 2 * ‖B - B'‖ ≤ K * X :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h4
  have h6 : (2 * r / ρ) ^ (2 + α) = 2 ^ (2 + α) * (r / ρ) ^ (2 + α) := by
    rw [mul_div_assoc, Real.mul_rpow zero_le_two (by positivity)]
  have h7 : (r / ρ) ^ (2 + α) = r ^ 2 / ρ ^ 2 * (r / ρ) ^ α := by
    rw [Real.rpow_add (by positivity), Real.rpow_two, div_pow]
  rw [hX, h6, h7] at h5
  refine le_of_mul_le_mul_left (a := r ^ 2 / ρ ^ 2) ?_ (by positivity)
  calc r ^ 2 / ρ ^ 2 * (ρ ^ 2 * ‖B - B'‖) = r ^ 2 * ‖B - B'‖ := by field_simp
    _ ≤ _ := h5
    _ = _ := by ring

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

section Freezing

variable {U : Set (ℝ × 𝔼 d)} {α lam Lam κ R ρ Φ S P₁ P₂ P₃ : ℝ}
  {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d} {c f u : ℝ × (𝔼 d) → ℝ} {z : ℝ × 𝔼 d}

/-- **The error of freezing the coefficients** between two points `y` and `z`, by the variation `T₀`
of `u` and `T₁` of `Du` between these points. -/
theorem abs_frozen_sub_le_of_variation (hR : 0 < R) (hκ : 0 ≤ κ) {T₀ T₁ : ℝ} (hT₁ : 0 ≤ T₁)
    (hP₁ : 0 ≤ P₁) {y : ℝ × 𝔼 d} (hyU : y ∈ U) (hzU : z ∈ U)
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
  have hp0 := parabolicDist_nonneg y z
  set δ := parabolicDist y z / R with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set H := spaceFDeriv (spaceFDeriv u) y
  have e0 : (timeDeriv u y - hessianTrace (A z) H) -
      (timeDeriv u z - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z)) =
      (f y - f z) + (spaceFDeriv u y (b y - b z) + (spaceFDeriv u y - spaceFDeriv u z) (b z)) +
        (c y * (u y - u z) + (c y - c z) * u z) + hessianTrace (A y - A z) H := by
    rw [hessianTrace_sub_left, hy, hz, map_sub, sub_apply]
    ring
  have e1 := hf
  have e2 : R ^ 2 * |spaceFDeriv u y (b y - b z)| ≤ P₁ * (κ * δ ^ α) := by
    calc R ^ 2 * |spaceFDeriv u y (b y - b z)| ≤ R ^ 2 * (‖spaceFDeriv u y‖ * ‖b y - b z‖) := by
          gcongr
          exact (spaceFDeriv u y).le_opNorm _
      _ = R * ‖spaceFDeriv u y‖ * (R * ‖b y - b z‖) := by ring
      _ ≤ _ := mul_le_mul h1 (hco.drift_sub_le y hyU z hzU) (by positivity) hP₁
  have e3 : R ^ 2 * |(spaceFDeriv u y - spaceFDeriv u z) (b z)| ≤
      T₁ * δ ^ α * κ := by
    calc R ^ 2 * |(spaceFDeriv u y - spaceFDeriv u z) (b z)| ≤
          R ^ 2 * (‖spaceFDeriv u y - spaceFDeriv u z‖ * ‖b z‖) := by
          gcongr
          exact (spaceFDeriv u y - spaceFDeriv u z).le_opNorm _
      _ = R * ‖spaceFDeriv u y - spaceFDeriv u z‖ * (R * ‖b z‖) := by ring
      _ ≤ _ := mul_le_mul hosc1 (hco.norm_drift_le z hzU) (by positivity)
          (by positivity)
  have e4 : R ^ 2 * |c y * (u y - u z)| ≤ κ * (T₀ * δ ^ α) := by
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul (hco.abs_potential_le y hyU) hosc0 (abs_nonneg _) hκ
  have e5 : R ^ 2 * |(c y - c z) * u z| ≤ κ * δ ^ α * S := by
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul (hco.potential_sub_le y hyU z hzU) h0 (abs_nonneg _) (by positivity)
  have e6 : R ^ 2 * |hessianTrace (A y - A z) H| ≤ d * (κ * δ ^ α * P₂) := by
    calc R ^ 2 * |hessianTrace (A y - A z) H| ≤ R ^ 2 * (d * (‖A y - A z‖ * ‖H‖)) := by
          gcongr
          have h4 := abs_hessianTrace_le (A y - A z) H
          rwa [finrank_euclideanSpace_fin] at h4
      _ = d * (‖A y - A z‖ * (R ^ 2 * ‖H‖)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul (hco.matrix_sub_le y hyU z hzU) h2 (by positivity) (by positivity)
  rw [e0]
  have habs : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, |a₁ + (a₂ + a₃) + (a₄ + a₅) + a₆| ≤
      |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| := fun a₁ a₂ a₃ a₄ a₅ a₆ ↦ by
    linarith [abs_add_le (a₁ + (a₂ + a₃) + (a₄ + a₅)) a₆,
      abs_add_le (a₁ + (a₂ + a₃)) (a₄ + a₅), abs_add_le a₁ (a₂ + a₃), abs_add_le a₂ a₃,
      abs_add_le a₄ a₅]
  refine (mul_le_mul_of_nonneg_left (habs _ _ _ _ _ _) (by positivity)).trans ?_
  simp only [mul_add]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e1 e2) e3) e4) e5) e6).trans_eq
    ?_
  ring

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
    conv_lhs => rw [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge' hδ0 hδ1 hα hα1
  have hδR : parabolicDist y z = δ * R := by
    rw [hδ]
    field_simp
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
  have hK₁0 : 0 < K₁ := by positivity
  set Q := S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂ with hQ
  have hM'K : M' ≤ K₁ * (S + Φ + P₁ + P₂) := by
    have h4 : 0 ≤ (1 + (d + 7) * κ + 9 * κ * (d * Λ + κ + 1)) * S +
        ((d + 8) * κ + 9 * κ * (d * Λ + 2 * κ)) * Φ +
        (1 + (d + 6) * κ + 9 * κ * (d * Λ + κ + 1)) * P₁ + (1 + 3 * κ + 9 * κ * (2 * κ + 1)) * P₂ :=
      by positivity
    rw [hK₁]
    linarith
  have hσ2 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσ1
  have hσα : σ ^ (2 + α) ≤ σ ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hσ hσ1 (by linarith)
  have hM'Q : σ ^ (2 + α) * M' ≤ K₁ * Q := by
    calc σ ^ (2 + α) * M' ≤ σ ^ (2 + α) * (K₁ * (S + Φ + P₁ + P₂)) := by gcongr
      _ = K₁ * (σ ^ (2 + α) * S + σ ^ (2 + α) * Φ + σ ^ (2 + α) * P₁ + σ ^ (2 + α) * P₂) := by ring
      _ ≤ K₁ * (1 * S + 1 * Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) := by
          have := hσα.trans hσ2
          gcongr
      _ = _ := by rw [hQ, one_mul, one_mul]
  have hSQ : S ≤ Q := by
    have : 0 ≤ Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂ := by positivity
    linarith
  have h4 : σ ^ 2 * (R ^ 2 * G) ≤ (1 + κ) * Q := by
    calc σ ^ 2 * (R ^ 2 * G) ≤ σ ^ 2 * (κ * P₁ + κ * S + Φ) := by gcongr
      _ = κ * (σ ^ 2 * P₁) + σ ^ 2 * (κ * S) + σ ^ 2 * Φ := by ring
      _ ≤ κ * (σ ^ 2 * P₁) + 1 * (κ * S) + 1 * Φ := by gcongr
      _ ≤ κ * (σ ^ 2 * P₁) + 1 * (κ * S) + 1 * Φ + (S + κ * Φ + σ ^ 2 * P₁ +
            (1 + κ) * (σ ^ (2 + α) * P₂)) := le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [hQ]; ring
  linarith

/-- The bound of the time derivative by the equation. -/
theorem abs_timeDeriv_le {y : ℝ × 𝔼 d} (hR : 0 < R) (hκ : 0 ≤ κ)
    (hco : IsSchauderCoeff U α lam Lam κ R A b c) (hy : y ∈ U)
    (heq : timeDeriv u y = hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) +
      spaceFDeriv u y (b y) + c y * u y + f y) (hf : R ^ 2 * |f y| ≤ Φ) (h0 : |u y| ≤ S)
    (h1 : R * ‖spaceFDeriv u y‖ ≤ P₁) (h2 : R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P₂) :
    R ^ 2 * |timeDeriv u y - hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y)| ≤
        κ * P₁ + κ * S + Φ ∧
      R ^ 2 * |timeDeriv u y| ≤ d * Lam * P₂ + κ * P₁ + κ * S + Φ := by
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖spaceFDeriv u y‖).trans h1
  have hLam : 0 ≤ Lam := (norm_nonneg _).trans (hco.upper y hy)
  set H := spaceFDeriv (spaceFDeriv u) y
  have e1 : R ^ 2 * |hessianTrace (A y) H| ≤ d * Lam * P₂ := by
    calc R ^ 2 * |hessianTrace (A y) H| ≤ R ^ 2 * (d * (‖A y‖ * ‖H‖)) := by
          gcongr
          have h4 := abs_hessianTrace_le (A y) H
          rwa [finrank_euclideanSpace_fin] at h4
      _ = d * (‖A y‖ * (R ^ 2 * ‖H‖)) := by ring
      _ ≤ d * (Lam * P₂) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hco.upper y hy) h2 (by positivity) hLam) (Nat.cast_nonneg _)
      _ = _ := by ring
  have e2 : R ^ 2 * |spaceFDeriv u y (b y)| ≤ P₁ * κ := by
    calc R ^ 2 * |spaceFDeriv u y (b y)| ≤ R ^ 2 * (‖spaceFDeriv u y‖ * ‖b y‖) := by
          gcongr
          exact (spaceFDeriv u y).le_opNorm _
      _ = R * ‖spaceFDeriv u y‖ * (R * ‖b y‖) := by ring
      _ ≤ _ := mul_le_mul h1 (hco.norm_drift_le y hy) (by positivity) hP₁
  have e3 : R ^ 2 * |c y * u y| ≤ κ * S := by
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul (hco.abs_potential_le y hy) h0 (abs_nonneg _) hκ
  have e4 : R ^ 2 * |timeDeriv u y - hessianTrace (A y) H| ≤ κ * P₁ + κ * S + Φ := by
    have h4 : timeDeriv u y - hessianTrace (A y) H = spaceFDeriv u y (b y) + c y * u y + f y := by
      rw [heq]
      ring
    rw [h4]
    refine (mul_le_mul_of_nonneg_left (abs_add_three _ _ _) (by positivity)).trans ?_
    rw [mul_add, mul_add]
    linarith
  refine ⟨e4, ?_⟩
  have h5 := abs_add_le (timeDeriv u y - hessianTrace (A y) H) (hessianTrace (A y) H)
  rw [sub_add_cancel] at h5
  have h6 : R ^ 2 * |timeDeriv u y| ≤ R ^ 2 * (|timeDeriv u y - hessianTrace (A y) H| +
      |hessianTrace (A y) H|) := by gcongr
  rw [mul_add] at h6
  linarith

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
  obtain ⟨K, hK, hcoeff⟩ := exists_parabolic_coeff_le (d : ℕ) (le_top : 1 ≤ (⊤ : ℝ≥0∞))
  set Λ := max Lam 0 with hΛ
  have hΛ0 : 0 ≤ Λ := le_max_right _ _
  set K₂ := 2 + κ + (1 + (d + 8) * κ + 9 * κ * (d * Λ + 2 * κ + 1)) with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨C₁ * K₂ + K * (1 + C₁ * K₂), by positivity,
    fun U z R σ Φ S P₁ P₂ A b c f u hU hsub hR hσ hσ1 hco hu heq hf0 hf h0 h1 h2 ↦ ?_⟩
  set ρ := σ * R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ ≤ R := mul_le_of_le_one_left hR.le hσ1
  have hz : z ∈ closedCylinder z ρ := mem_closedCylinder_self z hρ0.le
  have hcU : cylinder z ρ ⊆ U := (cylinder_subset_closedCylinder z ρ).trans hsub
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z hz)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z|).trans (hf0 z hz)
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖spaceFDeriv u z‖).trans (h1 z hz)
  have hP₂ : 0 ≤ P₂ :=
    (by positivity : (0 : ℝ) ≤ R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z‖).trans (h2 z hz)
  set Q := S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hSQ : S ≤ Q := by
    have : 0 ≤ Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂ := by positivity
    linarith
  set G := fun y ↦ timeDeriv u y - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y) with hG
  set P₃ := d * Λ * P₂ + κ * P₁ + κ * S + Φ with hP₃
  have h3 : ∀ y ∈ closedCylinder z ρ, R ^ 2 * |timeDeriv u y| ≤ P₃ := fun y hy ↦ by
    refine (abs_timeDeriv_le hR hκ hco hy (heq y hy) (hf0 y hy) (h0 y hy) (h1 y hy)
      (h2 y hy)).2.trans ?_
    rw [hP₃]
    gcongr
    exact le_max_left _ _
  set M' := Φ + 2 * κ * P₁ + κ * S + (d + 3) * κ * P₂ + 3 * κ * P₃ with hM'
  have hM'0 : 0 ≤ M' := by positivity
  -- the frozen equation
  have hosc : ∀ r, 0 < r → r ≤ ρ → ∀ᵐ y ∂volume.restrict (cylinder z r),
      |G y - G z| ≤ σ ^ α * M' / R ^ 2 * (r / ρ) ^ α := fun r hr hrρ ↦ by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder z r)] with y hy
    have hy' := cylinder_subset_closedCylinder z r hy
    have h4 := abs_frozen_sub_le hα.le hα1.le hR hκ hρ0.le hρR hsub hco hu heq hf h0 h1 h2 h3
      (closedCylinder_subset_closedCylinder z hr.le hrρ hy')
    have h5 : (parabolicDist y z / R) ^ α ≤ σ ^ α * (r / ρ) ^ α := by
      rw [← Real.mul_rpow hσ.le (by positivity)]
      have h6 : σ * (r / ρ) = r / R := by
        rw [hρ]
        field_simp
      rw [h6]
      have := parabolicDist_nonneg y z
      have := parabolicDist_le_of_mem_closedCylinder hr.le hy'
      gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    calc _ ≤ M' * (σ ^ α * (r / ρ) ^ α) := h4.trans (by gcongr)
      _ = _ := by ring
  have hGz : R ^ 2 * |G z| ≤ κ * P₁ + κ * S + Φ :=
    (abs_timeDeriv_le hR hκ hco hz (heq z hz) (hf0 z hz) (h0 z hz) (h1 z hz) (h2 z hz)).1
  have hsol := hu.isWeakSolution (T₀ := z.1 - ρ ^ 2) (T₁ := z.1) (Ω := openBall z.2 ρ) hU (A z)
    isBounded_ball ((Set.prod_mono Subset.rfl closure_ball_subset_closedBall).trans hsub)
  have hGm : AEStronglyMeasurable G (volume.restrict (cylinder z ρ)) := by
    have h4 : ContinuousOn G U := by
      refine hu.continuousOn_timeDeriv.sub (continuousOn_finsetSum _ fun i _ ↦ ?_)
      exact (hu.continuousOn_spaceFDeriv_two.clm_apply continuousOn_const).clm_apply
        continuousOn_const
    exact (h4.mono hcU).aestronglyMeasurable (measurableSet_cylinder z ρ)
  have huS : ∀ᵐ y ∂volume.restrict (cylinder z ρ), |u y| ≤ S :=
    (ae_restrict_iff' (measurableSet_cylinder z ρ)).2
      (ae_of_all _ fun y hy ↦ h0 y (cylinder_subset_closedCylinder z ρ hy))
  obtain ⟨c₀, l₀, B₀, a₀, hB₀, hp⟩ := happ z ρ (G z) (σ ^ α * M' / R ^ 2) S (A z) G u _ hρ0
    (by positivity) hS (hco.lower z hz) (hco.upper z hz) hsol hGm hosc huS
  -- the size of the data
  have hN : S + ρ ^ 2 * |G z| + ρ ^ 2 * (σ ^ α * M' / R ^ 2) ≤ K₂ * Q := by
    have h5 : ρ ^ 2 * (σ ^ α * M' / R ^ 2) = σ ^ (2 + α) * M' := by
      rw [hρ, Real.rpow_add hσ, Real.rpow_two]
      field_simp
    have h6 : ρ ^ 2 * |G z| = σ ^ 2 * (R ^ 2 * |G z|) := by rw [hρ]; ring
    rw [h5, h6]
    refine frozen_size_le hα hκ hΛ0 hσ hσ1 hS hΦ hP₁ hP₂ hGz ?_
    rw [hM', hP₃]
    gcongr <;> norm_num
  have hp' : ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cylinder z r,
      |u y - parabPoly z c₀ l₀ B₀ a₀ y| ≤ C₁ * K₂ * Q * (r / ρ) ^ (2 + α) := fun r hr hrρ ↦ by
    have hcr : ContinuousOn (u - parabPoly z c₀ l₀ B₀ a₀) (cylinder z r) :=
      (hu.continuousOn.mono ((cylinder_subset_cylinder z hr.le hrρ).trans hcU)).sub
        continuous_parabPoly.continuousOn
    refine forall_abs_le_of_ae hr hcr ((eLpNorm_top_avgMeasure_le_iff hr (by positivity)
      (hcr.aestronglyMeasurable (measurableSet_cylinder z r))).1
        ((hp r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)))
    rw [mul_assoc C₁ K₂]
    gcongr
  obtain ⟨hc₀, hl₀, hBz⟩ := eq_taylor_of_parabPoly_approx hα hU hu hρ0 (by positivity) hcU hB₀ hp'
  constructor
  · have h4 : ∀ y ∈ cylinder z ρ, |parabPoly z c₀ l₀ B₀ a₀ y| ≤ S + C₁ * K₂ * Q := fun y hy ↦ by
      have h5 := hp' ρ hρ0 le_rfl y hy
      rw [div_self hρ0.ne', Real.one_rpow, mul_one] at h5
      have h6 := abs_sub (u y) (u y - parabPoly z c₀ l₀ B₀ a₀ y)
      rw [sub_sub_cancel] at h6
      exact h6.trans (add_le_add (h0 y (cylinder_subset_closedCylinder z ρ hy)) h5)
    have h5 := (hcoeff z ρ c₀ a₀ l₀ B₀ hρ0 hB₀).trans (mul_le_mul_right
      ((eLpNorm_top_avgMeasure_le_iff hρ0 (by positivity)
        continuous_parabPoly.aestronglyMeasurable).2
          ((ae_restrict_iff' (measurableSet_cylinder z ρ)).2 (ae_of_all _ h4))) _)
    rw [← ENNReal.ofReal_mul hK.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    have h7 : ρ ^ 2 * ‖B₀‖ ≤ _ :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h5
    rw [← hBz]
    calc σ ^ 2 * (R ^ 2 * ‖B₀‖) = ρ ^ 2 * ‖B₀‖ := by rw [hρ]; ring
      _ ≤ K * (S + C₁ * K₂ * Q) := h7
      _ ≤ K * (Q + C₁ * K₂ * Q) := by gcongr
      _ ≤ K * (Q + C₁ * K₂ * Q) + C₁ * K₂ * Q := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · refine ⟨a₀, fun r hr hrρ y hy ↦ ?_⟩
    rw [← hc₀, ← hl₀, ← hBz]
    refine (hp' r hr hrρ y hy).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)

end Freezing

end EllipticRegularity.Parabolic
