import PDEResLib.EllipticRegularity.Kinetic.Schauder.LocalEstimate

/-!
# Freezing the coefficients of a kinetic equation

For a solution of `(∂ₜ + v·∇ₓ) f − tr(A ∇ᵥ² f) = b·∇ᵥ f + c f + g`, the operator with the constant
matrix `A(z)` is Hölder continuous at `z`. The theorem for constant matrices gives an estimate at
`z`, which contains the second-order derivatives on the right side only with a small factor.

## Main definitions

* `IsKineticHolderOn g V α K`: Hölder continuity for the kinetic scaling.
* `IsKineticSchauderSolution`: bounded solutions with Hölder continuous coefficients.

## Main results

* `exists_frozen_holder`: the equation with the coefficients frozen at `z`.
* `exists_kinetic_local_estimate`: the estimate at one point.

## References

* C. Imbert, C. Mouhot, *The Schauder estimate in kinetic theory with application to a toy nonlinear
  model*, Ann. H. Lebesgue 4 (2021).
-/

open MeasureTheory Metric Set EllipticRegularity.Parabolic

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **Hölder continuity for the kinetic scaling**: on the set `V`, the values of `g` at `z` and at
the points of the cylinder `Q_r(z)` differ by at most `K r^α`. -/
def IsKineticHolderOn {F : Type*} [NormedAddCommGroup F] (g : Phase d → F) (V : Set (Phase d))
    (α K : ℝ) : Prop :=
  ∀ z ∈ V, ∀ r, 0 < r → ∀ y ∈ cyl z r ∩ V, ‖g y - g z‖ ≤ K * r ^ α

/-- Restriction of a Hölder bound to a smaller set. -/
theorem IsKineticHolderOn.mono {F : Type*} [NormedAddCommGroup F] {g : Phase d → F}
    {V W : Set (Phase d)} {α K : ℝ} (h : IsKineticHolderOn g V α K) (hWV : W ⊆ V) :
    IsKineticHolderOn g W α K :=
  fun z hz r hr y hy ↦ h z (hWV hz) r hr y ⟨hy.1, hWV hy.2⟩

/-- A Hölder bound with a larger constant. -/
theorem IsKineticHolderOn.mono_const {F : Type*} [NormedAddCommGroup F] {g : Phase d → F}
    {V : Set (Phase d)} {α K K' : ℝ} (h : IsKineticHolderOn g V α K) (hK : K ≤ K') :
    IsKineticHolderOn g V α K' :=
  fun z hz r hr y hy ↦ (h z hz r hr y hy).trans (by gcongr)

/-- The Galilean scaling maps the cylinder `Q_r(y)` onto `Q_{Rr}(T_{z,R} y)`. -/
theorem kinetic_map_mem_cyl_iff (z y w : Phase d) {R r : ℝ} (hR : 0 < R) :
    (kinetic d).map z R w ∈ cyl ((kinetic d).map z R y) (R * r) ↔ w ∈ cyl y r := by
  have h1 : ((kinetic d).map z R w).1 - ((kinetic d).map z R y).1 = R ^ 2 * (w.1 - y.1) := by
    simp only [kinetic]
    ring
  have h2 : ((kinetic d).map z R w).2.1 - ((kinetic d).map z R y).2.1 -
      (((kinetic d).map z R w).1 - ((kinetic d).map z R y).1) • ((kinetic d).map z R y).2.2 =
        R ^ 3 • (w.2.1 - y.2.1 - (w.1 - y.1) • y.2.2) := by
    simp only [kinetic]
    module
  have h3 : ((kinetic d).map z R w).2.2 - ((kinetic d).map z R y).2.2 = R • (w.2.2 - y.2.2) := by
    simp only [kinetic]
    module
  rw [mem_cyl, mem_cyl, h2, h3, norm_smul, norm_smul, Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg (pow_nonneg hR.le 3), mul_pow, mul_pow, mul_lt_mul_iff_right₀ hR,
    mul_lt_mul_iff_right₀ (pow_pos hR 3)]
  have hR2 : 0 < R ^ 2 := by positivity
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ (and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · exact lt_of_mul_lt_mul_left (by linarith) hR2.le
  · linarith [mul_lt_mul_of_pos_left h hR2]
  · exact le_of_mul_le_mul_left (by linarith) hR2
  · linarith [mul_le_mul_of_nonneg_left h hR2.le]

/-- Hölder bounds under the Galilean scaling. -/
theorem IsKineticHolderOn.comp_map {F : Type*} [NormedAddCommGroup F] {g : Phase d → F}
    {V : Set (Phase d)} {α K : ℝ} (h : IsKineticHolderOn g V α K) (z : Phase d) {R : ℝ}
    (hR : 0 < R) :
    IsKineticHolderOn (g ∘ (kinetic d).map z R) ((kinetic d).map z R ⁻¹' V) α (K * R ^ α) :=
  fun y hy r hr w hw ↦ (h _ hy (R * r) (by positivity) _
    ⟨(kinetic_map_mem_cyl_iff z y w hR).2 hw.1, hw.2⟩).trans_eq (by
      rw [Real.mul_rpow hR.le hr.le, mul_assoc])

/-- Hölder bounds of a multiple of a function. -/
theorem IsKineticHolderOn.const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Phase d → F} {V : Set (Phase d)} {α K : ℝ} (h : IsKineticHolderOn g V α K) (a : ℝ) :
    IsKineticHolderOn (a • g) V α (‖a‖ * K) := fun z hz r hr y hy ↦ by
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z hz r hr y hy) (norm_nonneg a)

/-- **Bounded solutions of a kinetic equation with Hölder continuous coefficients**: on the set `V`,
the function `f` satisfies `(∂ₜ + v·∇ₓ) f − tr(A ∇ᵥ² f) = b·∇ᵥ f + c f + g` and `|f| ≤ S`, the
matrix `A` is elliptic, `b` and `c` are bounded by `κ` and `g` by `Φ`, and `A`, `b`, `c`, `g` are
Hölder continuous with the exponent `α` and the constants `κ` and `Φ`. -/
structure IsKineticSchauderSolution (V : Set (Phase d)) (α lam Lam κ Φ S : ℝ)
    (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Phase d → EuclideanSpace ℝ (Fin d)) (c g f : Phase d → ℝ) : Prop where
  /-- The lower ellipticity bound. -/
  lower : ∀ y ∈ V, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A y ξ) ξ
  /-- The upper ellipticity bound. -/
  upper : ∀ y ∈ V, ‖A y‖ ≤ Lam
  /-- The bound of the drift. -/
  norm_drift_le : ∀ y ∈ V, ‖b y‖ ≤ κ
  /-- The bound of the zeroth-order coefficient. -/
  abs_potential_le : ∀ y ∈ V, |c y| ≤ κ
  /-- The bound of the right side. -/
  abs_rhs_le : ∀ y ∈ V, |g y| ≤ Φ
  /-- The Hölder bound of the matrix. -/
  matrix_holder : IsKineticHolderOn A V α κ
  /-- The Hölder bound of the drift. -/
  drift_holder : IsKineticHolderOn b V α κ
  /-- The Hölder bound of the zeroth-order coefficient. -/
  potential_holder : IsKineticHolderOn c V α κ
  /-- The Hölder bound of the right side. -/
  rhs_holder : IsKineticHolderOn g V α Φ
  /-- The bound of the solution. -/
  abs_le : ∀ y ∈ V, |f y| ≤ S
  /-- The equation. -/
  eq : ∀ y ∈ V, kolmogorovOp (A y) f y = vFDeriv f y (b y) + c y * f y + g y

variable {V : Set (Phase d)} {α lam Lam κ Φ S : ℝ}
  {A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : Phase d → EuclideanSpace ℝ (Fin d)} {c g f : Phase d → ℝ}

namespace IsKineticSchauderSolution

/-- Restriction to a smaller set. -/
theorem mono (h : IsKineticSchauderSolution V α lam Lam κ Φ S A b c g f) {W : Set (Phase d)}
    (hWV : W ⊆ V) : IsKineticSchauderSolution W α lam Lam κ Φ S A b c g f where
  lower y hy := h.lower y (hWV hy)
  upper y hy := h.upper y (hWV hy)
  norm_drift_le y hy := h.norm_drift_le y (hWV hy)
  abs_potential_le y hy := h.abs_potential_le y (hWV hy)
  abs_rhs_le y hy := h.abs_rhs_le y (hWV hy)
  matrix_holder := h.matrix_holder.mono hWV
  drift_holder := h.drift_holder.mono hWV
  potential_holder := h.potential_holder.mono hWV
  rhs_holder := h.rhs_holder.mono hWV
  abs_le y hy := h.abs_le y (hWV hy)
  eq y hy := h.eq y (hWV hy)

/-- A larger bound of the right side. -/
theorem mono_rhs (h : IsKineticSchauderSolution V α lam Lam κ Φ S A b c g f) {Φ' : ℝ}
    (hΦ : Φ ≤ Φ') : IsKineticSchauderSolution V α lam Lam κ Φ' S A b c g f :=
  { h with
    abs_rhs_le := fun y hy ↦ (h.abs_rhs_le y hy).trans hΦ
    rhs_holder := h.rhs_holder.mono_const hΦ }

/-- **The equation under the Galilean scaling** `T_{z,R}` with `R ≤ 1`. -/
theorem comp_map (h : IsKineticSchauderSolution V α lam Lam κ Φ S A b c g f) (hα : 0 ≤ α)
    (hκ : 0 ≤ κ) (hΦ : 0 ≤ Φ) (z : Phase d) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    IsKineticSchauderSolution ((kinetic d).map z R ⁻¹' V) α lam Lam κ (R ^ 2 * Φ) S
      (A ∘ (kinetic d).map z R) (R • (b ∘ (kinetic d).map z R))
      (R ^ 2 • (c ∘ (kinetic d).map z R)) (R ^ 2 • (g ∘ (kinetic d).map z R))
      (f ∘ (kinetic d).map z R) := by
  have hR2 : 0 ≤ R ^ 2 := by positivity
  have hR21 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
  have hRα : R ^ α ≤ 1 := Real.rpow_le_one hR.le hR1 hα
  have hκR : κ * R ^ α ≤ κ := mul_le_of_le_one_right hκ hRα
  refine ⟨fun y hy ↦ h.lower _ hy, fun y hy ↦ h.upper _ hy, fun y hy ↦ ?_, fun y hy ↦ ?_,
    fun y hy ↦ ?_, (h.matrix_holder.comp_map z hR).mono_const hκR,
    ((h.drift_holder.comp_map z hR).const_smul R).mono_const ?_,
    ((h.potential_holder.comp_map z hR).const_smul (R ^ 2)).mono_const ?_,
    ((h.rhs_holder.comp_map z hR).const_smul (R ^ 2)).mono_const ?_, fun y hy ↦ h.abs_le _ hy,
    fun y hy ↦ ?_⟩
  · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hR.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hR1).trans (h.norm_drift_le _ hy)
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hR2]
    exact (mul_le_of_le_one_left (abs_nonneg _) hR21).trans (h.abs_potential_le _ hy)
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hR2]
    exact mul_le_mul_of_nonneg_left (h.abs_rhs_le _ hy) hR2
  · rw [Real.norm_of_nonneg hR.le]
    exact (mul_le_of_le_one_left (by positivity) hR1).trans hκR
  · rw [Real.norm_of_nonneg hR2]
    exact (mul_le_of_le_one_left (by positivity) hR21).trans hκR
  · rw [Real.norm_of_nonneg hR2]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hΦ hRα) hR2
  · rw [kolmogorovOp_comp_map, vFDeriv_comp_map, Function.comp_apply, h.eq _ hy]
    simp only [Pi.smul_apply, Function.comp_apply, smul_apply, map_smul, smul_eq_mul]
    ring

/-- The bound of the operator with the coefficients at the same point. -/
theorem abs_kolmogorovOp_le (h : IsKineticSchauderSolution V α lam Lam κ Φ S A b c g f)
    {y : Phase d} (hy : y ∈ V) {P₁ : ℝ} (h1 : ‖vFDeriv f y‖ ≤ P₁) :
    |kolmogorovOp (A y) f y| ≤ κ * P₁ + κ * S + Φ := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (h.norm_drift_le y hy)
  have h2 := sq_mul_abs_lower_order_le zero_le_one hκ ((one_mul _).trans_le h1)
    (by simpa using h.norm_drift_le y hy) (by simpa using h.abs_potential_le y hy) (h.abs_le y hy)
    (by simpa using h.abs_rhs_le y hy)
  rwa [one_pow, one_mul, ← h.eq y hy] at h2

/-- The operators with the coefficients at two points. -/
private theorem kolmogorovOp_eq_add
    (A₀ A₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (f : Phase d → ℝ)
    (y : Phase d) : kolmogorovOp A₀ f y =
      kolmogorovOp A₁ f y + hessianTrace (A₁ - A₀) (vFDeriv (vFDeriv f) y) := by
  rw [kolmogorovOp, kolmogorovOp, hessianTrace_sub_left]
  ring

/-- The bound of the operator with the coefficients at another point. -/
theorem abs_kolmogorovOp_frozen_le (h : IsKineticSchauderSolution V α lam Lam κ Φ S A b c g f)
    {y z : Phase d} (hy : y ∈ V) (hz : z ∈ V) {P₁ P₂ : ℝ} (h1 : ‖vFDeriv f y‖ ≤ P₁)
    (h2 : ‖vFDeriv (vFDeriv f) y‖ ≤ P₂) :
    |kolmogorovOp (A z) f y| ≤ κ * P₁ + κ * S + Φ + d * (Lam + Lam) * P₂ := by
  rw [kolmogorovOp_eq_add (A z) (A y)]
  refine (abs_add_le _ _).trans (add_le_add (h.abs_kolmogorovOp_le hy h1) ?_)
  simpa using mul_abs_hessianTrace_le zero_le_one
    ((norm_sub_le _ _).trans (add_le_add (h.upper y hy) (h.upper z hz)))
    ((one_mul _).trans_le h2)

/-- **The error of freezing the coefficients** at `z`, in terms of the variation of `f` and of its
gradient. -/
theorem abs_kolmogorovOp_frozen_sub_le (h : IsKineticSchauderSolution V α lam Lam κ Φ S A b c g f)
    {y z : Phase d} (hz : z ∈ V) {ρ r P₁ P₂ T : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hy : y ∈ cyl z r ∩ V) (h1 : ‖vFDeriv f y‖ ≤ P₁) (h2 : ‖vFDeriv (vFDeriv f) y‖ ≤ P₂)
    (hT₁ : ρ * ‖vFDeriv f y - vFDeriv f z‖ ≤ T * (r / ρ) ^ α)
    (hT₀ : |f y - f z| ≤ (ρ * P₁ + T) * (r / ρ) ^ α) :
    |kolmogorovOp (A z) f y - kolmogorovOp (A z) f z| ≤
      (ρ ^ α * (Φ + κ * P₁ + κ * S + d * κ * P₂) + κ * (T / ρ) + κ * (ρ * P₁ + T)) *
        (r / ρ) ^ α := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (h.norm_drift_le z hz)
  have hα := Real.div_rpow hr.le hρ.le α
  have hρα : 0 < ρ ^ α := by positivity
  have h3 := sq_mul_abs_frozen_error_le (T₀ := (ρ * P₁ + T) / ρ ^ α) (T₁ := T / ρ / ρ ^ α)
    (δ := r ^ α) zero_le_one hκ (by positivity) (by simpa using h.rhs_holder z hz r hr y hy)
    ((one_mul _).trans_le h1) (l' := vFDeriv f z) (by
      rw [one_mul, ← mul_le_mul_iff_right₀ hρ]
      refine hT₁.trans_eq ?_
      rw [hα]
      field_simp) (by simpa using h.drift_holder z hz r hr y hy)
    (by simpa using h.norm_drift_le z hz) (by simpa using h.abs_potential_le y hy.2)
    (by simpa using h.potential_holder z hz r hr y hy) (hT₀.trans_eq (by rw [hα]; field_simp))
    (h.abs_le z hz) (h.matrix_holder z hz r hr y hy) (P₂ := P₂)
    (H := vFDeriv (vFDeriv f) y) (by rwa [one_pow, one_mul])
  rw [one_pow, one_mul] at h3
  convert h3 using 1
  · rw [kolmogorovOp_eq_add (A z) (A y), h.eq y hy.2, h.eq z hz]
    simp only [map_sub, sub_apply]
    ring_nf
  · rw [hα]
    field_simp
    ring

end IsKineticSchauderSolution

/-- **The size of the frozen data** at the scale `ρ ≤ 1`, where `w = ρ^α`: all constants are bounded
by multiples of `S + Φ + ρ P₁ + ρ² w P₂`. -/
private theorem frozen_data_le {n κ Λ C₁ ρ w S Φ P₁ P₂ G T : ℝ} (hn : 0 ≤ n) (hκ : 0 ≤ κ)
    (hΛ : 0 ≤ Λ) (hC₁ : 0 ≤ C₁) (hρ : 0 < ρ) (hρw : ρ ≤ w) (hw1 : w ≤ 1) (hS : 0 ≤ S) (hΦ : 0 ≤ Φ)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hG : G ≤ κ * P₁ + κ * S + Φ)
    (hT : T = C₁ * (S + ρ ^ 2 * (κ * P₁ + κ * S + Φ + n * (Λ + Λ) * P₂))) :
    S + ρ ^ 2 * G + ρ ^ 2 * (w * (Φ + κ * P₁ + κ * S + n * κ * P₂) + κ * (T / ρ) +
        κ * (ρ * P₁ + T)) ≤
      (3 + 3 * κ + n * κ + 2 * κ * (C₁ * (1 + κ + 2 * n * Λ))) *
        (S + Φ + ρ * P₁ + ρ ^ 2 * w * P₂) := by
  set Q := S + Φ + ρ * P₁ + ρ ^ 2 * w * P₂ with hQ
  have hw : 0 < w := hρ.trans_le hρw
  have hρ1 := hρw.trans hw1
  have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
  have hP₁ρ : 0 ≤ ρ * P₁ := by positivity
  have hP₂ρ : 0 ≤ ρ ^ 2 * w * P₂ := by positivity
  have h1 : ρ ^ 2 * (κ * P₁ + κ * S + Φ) ≤ κ * (ρ * P₁) + κ * S + Φ := by
    have h2 : ρ ^ 2 * (κ * P₁) ≤ ρ * (κ * P₁) := by gcongr
    have h3 : ρ ^ 2 * (κ * S + Φ) ≤ κ * S + Φ :=
      mul_le_of_le_one_left (by positivity) (hρ2.trans hρ1)
    linarith
  have h2 : ρ * T ≤ C₁ * (1 + κ + 2 * n * Λ) * Q := by
    have h3 : ρ * (ρ ^ 2 * (κ * P₁ + κ * S + Φ)) ≤ κ * (ρ * P₁) + κ * S + Φ :=
      (mul_le_of_le_one_left (by positivity) hρ1).trans h1
    have h4 : ρ * (ρ ^ 2 * P₂) ≤ w * (ρ ^ 2 * P₂) := by gcongr
    have h5 : ρ * S ≤ S := mul_le_of_le_one_left hS hρ1
    have h6 : 0 ≤ n * Λ := by positivity
    rw [hT, mul_left_comm, mul_assoc C₁]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    have h7 := mul_le_mul_of_nonneg_left h4 h6
    have h8 : 0 ≤ κ * Φ + 2 * (n * Λ * (S + Φ + ρ * P₁)) + ρ * P₁ +
        (1 + κ) * (ρ ^ 2 * w * P₂) := by positivity
    rw [hQ]
    linarith
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have h3 : ρ ^ 2 * (w * (Φ + κ * P₁ + κ * S + n * κ * P₂)) ≤
      Φ + κ * (ρ * P₁) + κ * S + n * κ * (ρ ^ 2 * w * P₂) := by
    have h4 : ρ ^ 2 * w * (κ * P₁) ≤ ρ * (κ * P₁) :=
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (sq_nonneg ρ) hw1).trans hρ2)
        (by positivity)
    have h5 : ρ ^ 2 * w * (κ * S + Φ) ≤ κ * S + Φ :=
      mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_right (sq_nonneg ρ) hw1).trans
        (hρ2.trans hρ1))
    linarith
  have h4 : ρ ^ 2 * (κ * (T / ρ)) = κ * (ρ * T) := by field_simp
  have h5 : ρ ^ 2 * (κ * (ρ * P₁ + T)) ≤ κ * (ρ * P₁) + κ * (ρ * T) := by
    have h6 : ρ ^ 2 * (κ * (ρ * P₁)) ≤ κ * (ρ * P₁) :=
      mul_le_of_le_one_left (by positivity) (hρ2.trans hρ1)
    have h7 : ρ ^ 2 * (κ * T) ≤ ρ * (κ * T) := by gcongr
    linarith
  have h6 := mul_le_mul_of_nonneg_left h2 hκ
  have h7 := mul_le_mul_of_nonneg_left hG (sq_nonneg ρ)
  have h8 : 0 ≤ 3 * (ρ * P₁) + (3 + 3 * κ) * (ρ ^ 2 * w * P₂) + (1 + 3 * κ) * Φ + (2 + κ) * S +
      n * κ * (S + Φ + ρ * P₁) := by positivity
  rw [mul_add, mul_add, h4]
  rw [hQ] at h6 ⊢
  linarith

/-- **The equation with the coefficients frozen at `z`**: the operator with the coefficients `A(z)`
is Hölder continuous at `z`, and the size of the data contains the bound `P₂` of the second-order
derivatives only with the factor `ρ^{2+α}`. -/
theorem exists_frozen_holder (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Phase d)) (z : Phase d) (ρ Φ S P₁ P₂ : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Phase d → EuclideanSpace ℝ (Fin d)) (c g f : Phase d → ℝ), IsOpen U →
      IsKineticC2On f U → cyl z (2 * ρ) ⊆ U →
      IsKineticSchauderSolution (cyl z (2 * ρ)) α lam Lam κ Φ S A b c g f → 0 < ρ → ρ ≤ 1 → 0 < Φ →
      (∀ y ∈ cyl z (2 * ρ), ‖vFDeriv f y‖ ≤ P₁) →
      (∀ y ∈ cyl z (2 * ρ), ‖vFDeriv (vFDeriv f) y‖ ≤ P₂) →
      ∃ M, 0 < M ∧ S + ρ ^ 2 * |kolmogorovOp (A z) f z| + ρ ^ 2 * M ≤
          C * (S + Φ + ρ * P₁ + ρ ^ 2 * ρ ^ α * P₂) ∧
        ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r,
          |kolmogorovOp (A z) f y - kolmogorovOp (A z) f z| ≤ M * (r / ρ) ^ α := by
  obtain ⟨C₁, hC₁, hgrad⟩ := exists_vFDeriv_sub_le d hα hα1 hlam Lam
  refine ⟨3 + 3 * κ + d * κ + 2 * κ * (C₁ * (1 + κ + 2 * d * max Lam 0)), by positivity,
    fun U z ρ Φ S P₁ P₂ A b c g f hU hf hsub h hρ hρ1 hΦ h1 h2 ↦ ?_⟩
  have hz : z ∈ cyl z (2 * ρ) := self_mem_cyl z (by positivity)
  have hS : 0 ≤ S := (abs_nonneg _).trans (h.abs_le z hz)
  have hP₁ : 0 ≤ P₁ := (norm_nonneg _).trans (h1 z hz)
  have hP₂ : 0 ≤ P₂ := (norm_nonneg _).trans (h2 z hz)
  have hΛ : 0 ≤ Lam := (norm_nonneg _).trans (h.upper z hz)
  have hρsub : cyl z ρ ⊆ cyl z (2 * ρ) := (kinetic d).cyl_mono z (by linarith)
  set N := κ * P₁ + κ * S + Φ + d * (Lam + Lam) * P₂ with hN
  set T := C₁ * (S + ρ ^ 2 * N) with hT
  refine ⟨ρ ^ α * (Φ + κ * P₁ + κ * S + d * κ * P₂) + κ * (T / ρ) + κ * (ρ * P₁ + T), by positivity,
    ?_, fun r hr hrρ y hy ↦ ?_⟩
  · rw [max_eq_left hΛ]
    exact frozen_data_le d.cast_nonneg hκ hΛ hC₁.le hρ
      (Real.self_le_rpow_of_le_one hρ.le hρ1 hα1.le) (Real.rpow_le_one hρ.le hρ1 hα.le) hS hΦ.le hP₁
      hP₂ (h.abs_kolmogorovOp_le hz (h1 z hz)) hT
  · have hy' := hρsub ((kinetic d).cyl_mono z hrρ hy)
    obtain ⟨h3, h4⟩ := hgrad (A z) U z ρ N S f (h.lower z hz) (h.upper z hz) hU hf hsub hρ
      (by positivity) (fun w hw ↦ h.abs_kolmogorovOp_frozen_le hw hz (h1 w hw) (h2 w hw)) h.abs_le r
      hr hrρ y hy
    refine h.abs_kolmogorovOp_frozen_sub_le hz hρ hr ⟨hy, hy'⟩ (h1 y hy') (h2 y hy') h3
      (h4.trans ?_)
    gcongr
    exact h1 z hz

/-- **The second-order estimate at one point** for Hölder continuous coefficients. Let `f` be a
solution on `Q_{2ρ}(z)`, `ρ ≤ 1`, with `|∇ᵥ f| ≤ P₁` and `|∇ᵥ² f| ≤ P₂` there. Then the polynomial
of kinetic degree two with the coefficients `f(z)`, `∇ᵥ f(z)`, `∇ᵥ² f(z)` approximates `f` near `z`
of the order `2 + α`, where the size of the error contains `P₂` only with the factor `ρ^{2+α}`. The
operator with the coefficients at `z` is Hölder continuous with the same bound. -/
theorem exists_kinetic_local_estimate (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Phase d)) (z : Phase d) (ρ Φ S P₁ P₂ : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Phase d → EuclideanSpace ℝ (Fin d)) (c g f : Phase d → ℝ), IsOpen U →
      IsKineticC2On f U → cyl z (2 * ρ) ⊆ U →
      IsKineticSchauderSolution (cyl z (2 * ρ)) α lam Lam κ Φ S A b c g f → 0 < ρ → ρ ≤ 1 → 0 < Φ →
      (∀ y ∈ cyl z (2 * ρ), ‖vFDeriv f y‖ ≤ P₁) →
      (∀ y ∈ cyl z (2 * ρ), ‖vFDeriv (vFDeriv f) y‖ ≤ P₂) →
      ρ ^ 2 * ‖vFDeriv (vFDeriv f) z‖ ≤ C * (S + Φ + ρ * P₁ + ρ ^ 2 * ρ ^ α * P₂) ∧
      (∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r,
        ρ ^ 2 * |kolmogorovOp (A z) f y - kolmogorovOp (A z) f z| ≤
          C * (S + Φ + ρ * P₁ + ρ ^ 2 * ρ ^ α * P₂) * (r / ρ) ^ α) ∧
      ∃ a, ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r,
        |f y - kinPoly z (f z) (vFDeriv f z) (vFDeriv (vFDeriv f) z) a y| ≤
          C * (S + Φ + ρ * P₁ + ρ ^ 2 * ρ ^ α * P₂) * (r / ρ) ^ (2 + α) := by
  obtain ⟨C₃, hC₃0, hfr⟩ := exists_frozen_holder d hα hα1 hlam Lam hκ
  obtain ⟨C₂, hC₂, happ⟩ := exists_kinetic_approximation d hα hα1 hlam Lam
  obtain ⟨K, hK, hcoeff⟩ := exists_kinPoly_coeff_le d
  refine ⟨max C₃ (max (C₂ * C₃) (K * (1 + C₂ * C₃))), by positivity,
    fun U z ρ Φ S P₁ P₂ A b c g f hU hf hsub h hρ hρ1 hΦ h1 h2 ↦ ?_⟩
  have hz : z ∈ cyl z (2 * ρ) := self_mem_cyl z (by positivity)
  have hS : 0 ≤ S := (abs_nonneg _).trans (h.abs_le z hz)
  have hP₁ : 0 ≤ P₁ := (norm_nonneg _).trans (h1 z hz)
  have hP₂ : 0 ≤ P₂ := (norm_nonneg _).trans (h2 z hz)
  have hρsub : cyl z ρ ⊆ cyl z (2 * ρ) := (kinetic d).cyl_mono z (by linarith)
  set Q := S + Φ + ρ * P₁ + ρ ^ 2 * ρ ^ α * P₂ with hQ
  obtain ⟨M, hM, hsize, hfreeze⟩ := hfr U z ρ Φ S P₁ P₂ A b c g f hU hf hsub h hρ hρ1 hΦ h1 h2
  obtain ⟨c', l, B, a, hB, hp⟩ := happ (A z) U z ρ _ M S f (h.lower z hz) (h.upper z hz) hU hf
    (hρsub.trans hsub) hρ hM hfreeze fun y hy ↦ h.abs_le y (hρsub hy)
  have hp' : ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r,
      |f y - kinPoly z c' l B a y| ≤ C₂ * C₃ * Q * (r / ρ) ^ (2 + α) := fun r hr hrρ y hy ↦ by
    refine (hp r hr hrρ y hy).trans ?_
    rw [mul_assoc C₂ C₃]
    gcongr
  have hQ0 : 0 ≤ Q := by positivity
  obtain ⟨rfl, rfl, rfl⟩ := hf.eq_taylor_of_approx hα hU hρ (by positivity) (hρsub.trans hsub) hB
    hp'
  refine ⟨?_, fun r hr hrρ y hy ↦ ?_, a, fun r hr hrρ y hy ↦ (hp' r hr hrρ y hy).trans ?_⟩
  · refine ((hcoeff z ρ ((1 + C₂ * C₃) * Q) (f z) a (vFDeriv f z) _ hρ hB fun y hy ↦
      ?_).2.2.1).trans ?_
    · have h3 := hp' ρ hρ le_rfl y hy
      rw [div_self hρ.ne', Real.one_rpow, mul_one, abs_sub_comm] at h3
      have h4 := h.abs_le y (hρsub hy)
      have h5 : S ≤ Q := by
        have : 0 ≤ Φ + ρ * P₁ + ρ ^ 2 * ρ ^ α * P₂ := by positivity
        linarith
      have h6 := abs_sub_abs_le_abs_sub (kinPoly z (f z) (vFDeriv f z) (vFDeriv (vFDeriv f) z) a y)
        (f y)
      linarith
    · rw [← mul_assoc]
      gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)
  · have h3 := mul_le_mul_of_nonneg_left (hfreeze r hr hrρ y hy) (sq_nonneg ρ)
    rw [← mul_assoc] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h4 : 0 ≤ S + ρ ^ 2 * |kolmogorovOp (A z) f z| := by positivity
    exact (by linarith : ρ ^ 2 * M ≤ C₃ * Q).trans (by gcongr; exact le_max_left _ _)
  · gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)

end EllipticRegularity.Kinetic
