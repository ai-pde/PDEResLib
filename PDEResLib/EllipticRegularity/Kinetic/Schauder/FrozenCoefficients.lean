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
  have hRα : R ^ α ≤ 1 := Real.rpow_le_one hR.le hR1 hα
  have hκR : κ * R ^ α ≤ κ := mul_le_of_le_one_right hκ hRα
  have hn : ‖R‖ ≤ 1 := (Real.norm_of_nonneg hR.le).trans_le hR1
  have hn2 : ‖R ^ 2‖ ≤ 1 := (norm_pow R 2).trans_le (pow_le_one₀ (norm_nonneg R) hn)
  have hs {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} {x : F} (hs : ‖s‖ ≤ 1)
      (hx : ‖x‖ ≤ κ) : ‖s • x‖ ≤ κ :=
    (norm_smul_le s x).trans ((mul_le_of_le_one_left (norm_nonneg x) hs).trans hx)
  have hsκ {s : ℝ} (hs : ‖s‖ ≤ 1) : ‖s‖ * (κ * R ^ α) ≤ κ :=
    (mul_le_of_le_one_left (by positivity) hs).trans hκR
  refine ⟨fun y hy ↦ h.lower _ hy, fun y hy ↦ h.upper _ hy, fun y hy ↦ hs hn (h.norm_drift_le _ hy),
    fun y hy ↦ hs (x := c _) hn2 (h.abs_potential_le _ hy), fun y hy ↦ ?_,
    (h.matrix_holder.comp_map z hR).mono_const hκR,
    ((h.drift_holder.comp_map z hR).const_smul R).mono_const (hsκ hn),
    ((h.potential_holder.comp_map z hR).const_smul (R ^ 2)).mono_const (hsκ hn2),
    ((h.rhs_holder.comp_map z hR).const_smul (R ^ 2)).mono_const ?_, fun y hy ↦ h.abs_le _ hy,
    fun y hy ↦ ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_sq]
    exact mul_le_mul_of_nonneg_left (h.abs_rhs_le _ hy) (sq_nonneg R)
  · rw [Real.norm_of_nonneg (sq_nonneg R)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hΦ hRα) (sq_nonneg R)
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
  have hδ (s : ℝ) : s * (r / ρ) ^ α = s / ρ ^ α * r ^ α := by
    rw [Real.div_rpow hr.le hρ.le]
    ring
  rw [hδ] at hT₀ hT₁ ⊢
  have h3 := sq_mul_abs_frozen_error_le (T₁ := T / ρ ^ α / ρ) (δ := r ^ α) (l' := vFDeriv f z)
    (H := vFDeriv (vFDeriv f) y) (P₂ := P₂) zero_le_one hκ (by positivity)
    (by simpa using h.rhs_holder z hz r hr y hy) ((one_mul _).trans_le h1)
    (by rwa [one_mul, div_mul_eq_mul_div, le_div_iff₀' hρ])
    (by simpa using h.drift_holder z hz r hr y hy) (by simpa using h.norm_drift_le z hz)
    (by simpa using h.abs_potential_le y hy.2) (by simpa using h.potential_holder z hz r hr y hy)
    hT₀ (h.abs_le z hz) (h.matrix_holder z hz r hr y hy) (by rwa [one_pow, one_mul])
  rw [one_pow, one_mul] at h3
  convert h3 using 1
  · rw [kolmogorovOp_eq_add (A z) (A y), h.eq y hy.2, h.eq z hz]
    simp only [map_sub, sub_apply]
    ring_nf
  · field_simp
    ring

end IsKineticSchauderSolution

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
  have hΛ : 0 ≤ max Lam 0 := le_max_right _ _
  obtain ⟨C₁, hC₁, hgrad⟩ := exists_vFDeriv_sub_le d hα hα1 hlam (max Lam 0)
  set K := C₁ * (1 * (2 + 2 * κ) + d * (max Lam 0 + max Lam 0) * 1) with hK
  refine ⟨1 + (2 * κ + 1) + (1 * (1 + 2 * κ) + d * κ + κ * K + κ * (1 * (1 + K))), by positivity,
    fun U z ρ Φ S P₁ P₂ A b c g f hU hf hsub h hρ hρ1 hΦ h1 h2 ↦ ?_⟩
  have hz : z ∈ cyl z (2 * ρ) := self_mem_cyl z (by positivity)
  have hS : 0 ≤ S := (abs_nonneg _).trans (h.abs_le z hz)
  have hP₁ : 0 ≤ ρ * P₁ := mul_nonneg hρ.le ((norm_nonneg _).trans (h1 z hz))
  have hw : 0 < ρ ^ α := by positivity
  have hρw : ρ ≤ ρ ^ α := Real.self_le_rpow_of_le_one hρ.le hρ1 hα1.le
  have hw1 : ρ ^ α ≤ 1 := Real.rpow_le_one hρ.le hρ1 hα.le
  have hP₂ : 0 ≤ ρ ^ 2 * ρ ^ α * P₂ :=
    mul_nonneg (by positivity) ((norm_nonneg _).trans (h2 z hz))
  -- all data are bounded by multiples of `q`
  obtain ⟨q, hq⟩ : ∃ q, S + Φ + ρ * P₁ + ρ ^ 2 * ρ ^ α * P₂ = ρ ^ 2 * q :=
    ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  have hq0 : 0 < q := pos_of_mul_pos_right (by linarith : 0 < ρ ^ 2 * q) (sq_nonneg ρ)
  have hqρ : ρ ^ 2 * q ≤ ρ * q := by gcongr; exact pow_le_of_le_one hρ.le hρ1 two_ne_zero
  have hqq : ρ * q ≤ q := mul_le_of_le_one_left hq0.le hρ1
  have h' : IsKineticSchauderSolution (cyl z (2 * ρ)) α lam (max Lam 0) κ q q A b c g f :=
    { h.mono_rhs (by linarith : Φ ≤ q) with
      upper := fun y hy ↦ (h.upper y hy).trans (le_max_left _ _)
      abs_le := fun y hy ↦ (h.abs_le y hy).trans (by linarith) }
  have h1' : ∀ y ∈ cyl z (2 * ρ), ‖vFDeriv f y‖ ≤ q := fun y hy ↦
    (h1 y hy).trans (le_of_mul_le_mul_left (by linarith) hρ)
  have h2' : ∀ y ∈ cyl z (2 * ρ), ‖vFDeriv (vFDeriv f) y‖ ≤ q / ρ ^ α := fun y hy ↦
    (h2 y hy).trans ((le_div_iff₀' hw).2 (le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos hρ)))
  rw [hq]
  refine ⟨(1 * (1 + 2 * κ) + d * κ + κ * K + κ * (1 * (1 + K))) * q, by positivity, ?_,
    fun r hr hrρ y hy ↦ ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (h'.abs_kolmogorovOp_le hz (h1' z hz)) (sq_nonneg ρ)]
  have hy' := (kinetic d).cyl_mono z (by linarith : r ≤ 2 * ρ) hy
  have h3 := hgrad (A z) U z ρ _ (ρ ^ 2 * q) f (h'.lower z hz) (h'.upper z hz) hU hf hsub hρ
    (by positivity) (fun w hw ↦ h'.abs_kolmogorovOp_frozen_le hw hz (h1' w hw) (h2' w hw))
    (fun w hw ↦ (h.abs_le w hw).trans (by linarith)) r hr hrρ y hy
  have hT : C₁ * (ρ ^ 2 * q + ρ ^ 2 * (κ * q + κ * q + q +
      d * (max Lam 0 + max Lam 0) * (q / ρ ^ α))) ≤ K * (ρ * q) := by
    calc _ = C₁ * (ρ * (2 + 2 * κ) + d * (max Lam 0 + max Lam 0) * (ρ / ρ ^ α)) * (ρ * q) := by
          field_simp
          ring
      _ ≤ _ := by
        rw [hK]
        gcongr
        exact (div_le_one hw).2 hρw
  refine (h'.abs_kolmogorovOp_frozen_sub_le (T := K * (ρ * q)) hz hρ hr ⟨hy, hy'⟩ (h1' y hy')
    (h2' y hy') (h3.1.trans (by gcongr)) (h3.2.trans (by gcongr; exact h1' z hz))).trans ?_
  gcongr
  calc _ = (ρ ^ α * (1 + 2 * κ) + d * κ + κ * K + κ * (ρ * (1 + K))) * q := by
        field_simp
        ring
    _ ≤ _ := by gcongr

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
  refine ⟨K * (1 + C₂ * C₃) + (C₃ + C₂ * C₃), by positivity,
    fun U z ρ Φ S P₁ P₂ A b c g f hU hf hsub h hρ hρ1 hΦ h1 h2 ↦ ?_⟩
  have hz : z ∈ cyl z (2 * ρ) := self_mem_cyl z (by positivity)
  have hS : 0 ≤ S := (abs_nonneg _).trans (h.abs_le z hz)
  have hP : 0 ≤ Φ + ρ * P₁ + ρ ^ 2 * ρ ^ α * P₂ := by
    have hP₁ : 0 ≤ P₁ := (norm_nonneg _).trans (h1 z hz)
    have hP₂ : 0 ≤ P₂ := (norm_nonneg _).trans (h2 z hz)
    positivity
  have hρsub : cyl z ρ ⊆ cyl z (2 * ρ) := (kinetic d).cyl_mono z (by linarith)
  obtain ⟨M, hM, hsize, hfreeze⟩ := hfr U z ρ Φ S P₁ P₂ A b c g f hU hf hsub h hρ hρ1 hΦ h1 h2
  obtain ⟨c', l, B, a, hB, hp⟩ := happ (A z) U z ρ _ M S f (h.lower z hz) (h.upper z hz) hU hf
    (hρsub.trans hsub) hρ hM hfreeze fun y hy ↦ h.abs_le y (hρsub hy)
  set Q := S + Φ + ρ * P₁ + ρ ^ 2 * ρ ^ α * P₂
  have hSQ : S ≤ Q := by linarith
  have hQ0 : 0 ≤ Q := hS.trans hSQ
  have hp' : ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r,
      |f y - kinPoly z c' l B a y| ≤ C₂ * C₃ * Q * (r / ρ) ^ (2 + α) := fun r hr hrρ y hy ↦ by
    refine (hp r hr hrρ y hy).trans ?_
    rw [mul_assoc C₂ C₃]
    gcongr
  obtain ⟨rfl, rfl, rfl⟩ := hf.eq_taylor_of_approx hα hU hρ (by positivity) (hρsub.trans hsub) hB
    hp'
  have hρM : ρ ^ 2 * M ≤ C₃ * Q := by
    linarith [(by positivity : 0 ≤ ρ ^ 2 * |kolmogorovOp (A z) f z|)]
  refine ⟨?_, fun r hr hrρ y hy ↦ ?_, a, fun r hr hrρ y hy ↦ (hp' r hr hrρ y hy).trans ?_⟩
  · refine ((hcoeff z ρ ((1 + C₂ * C₃) * Q) (f z) a (vFDeriv f z) _ hρ hB
      fun y hy ↦ ?_).2.2.1).trans ?_
    · have h3 := hp' ρ hρ le_rfl y hy
      rw [div_self hρ.ne', Real.one_rpow, mul_one, abs_sub_comm] at h3
      linarith [h.abs_le y (hρsub hy), (abs_sub_abs_le_abs_sub _ _).trans h3]
    · rw [← mul_assoc]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
  · calc _ ≤ ρ ^ 2 * (M * (r / ρ) ^ α) := by gcongr; exact hfreeze r hr hrρ y hy
      _ ≤ C₃ * Q * (r / ρ) ^ α := by rw [← mul_assoc]; gcongr
      _ ≤ _ := by gcongr; linarith [(by positivity : 0 ≤ K * (1 + C₂ * C₃) + C₂ * C₃)]
  · gcongr
    linarith [(by positivity : 0 ≤ K * (1 + C₂ * C₃) + C₃)]

end EllipticRegularity.Kinetic
