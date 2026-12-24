import PDEResLib.KineticTheory.Landau.Trilinear.Kernel

/-!
# Landau trilinear estimates: the σ-norm (BCGJVY §5.2, Corollary 5.3)

Part of `KineticTheory/Equations/Landau/Trilinear.lean`. Trilinear building blocks (§5.2), the quadratic
form `Σ`, compact-support bookkeeping, continuity of `A[f]`, a Hardy-type inequality and
Corollary 5.3 (equivalence of the σ-norm).
-/

open MeasureTheory Real Filter Metric
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ}

/-! ### Trilinear estimates (§5.2) -/

section Trilinear

variable {γ θ : ℝ} {u : Vel d}

/-- `∇ M₁^{1/2}(v) = −M₁^{1/2}(v) (v − u)/(2θ)`, i.e. `∇ log M₁^{1/2} = −(v − u)/(2θ)`
(the paper's (5.11) `∇ log M₁^{1/2} = −κ₂ C̄_s⁻¹ V̊`). -/
theorem gradient_sqrtMaxwellian (hθ : 0 < θ) (v : Vel d) :
    gradient (sqrtMaxwellian u θ) v = -(sqrtMaxwellian u θ v) • ((2 * θ)⁻¹ • (v - u)) := by
  set c : ℝ := (2 * π * θ) ^ (-(d : ℝ) / 4) / (2 * π * (2 * θ)) ^ (-(d : ℝ) / 2)
  have hc : (2 * π * (2 * θ)) ^ (-(d : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
  have hs : sqrtMaxwellian (d := d) u θ = fun x => c * maxwellian 1 u (2 * θ) x := by
    funext x
    rw [sqrtMaxwellian_eq hθ, maxwellian]
    simp only [c]
    rw [show -‖x - u‖ ^ 2 / (2 * (2 * θ)) = -‖x - u‖ ^ 2 / (4 * θ) by ring]
    field_simp
  rw [hs, gradient_const_mul, gradient_maxwellian, smul_smul, smul_smul]
  congr 1
  field_simp

/-- If `0 < θ`, then the gradient of `fun x => (sqrtMaxwellian u θ x)⁻¹` at `v` equals
`(sqrtMaxwellian u θ v)⁻¹ • ((2 * θ)⁻¹ • (v - u))`. -/
theorem gradient_inv_sqrtMaxwellian (hθ : 0 < θ) (v : Vel d) :
    gradient (fun x => (sqrtMaxwellian u θ x)⁻¹) v =
      (sqrtMaxwellian u θ v)⁻¹ • ((2 * θ)⁻¹ • (v - u)) := by
  have hs := (sqrtMaxwellian_pos (u := u) hθ v).ne'
  have hd : DifferentiableAt ℝ (sqrtMaxwellian (d := d) u θ) v :=
    (contDiff_sqrtMaxwellian (n := 1) hθ).differentiable one_ne_zero v
  have hdi : DifferentiableAt ℝ (fun x => (sqrtMaxwellian (d := d) u θ x)⁻¹) v :=
    (contDiff_inv_sqrtMaxwellian (n := 1) hθ).differentiable one_ne_zero v
  have h1 : (fun x => sqrtMaxwellian u θ x * (sqrtMaxwellian u θ x)⁻¹) = fun _ => (1 : ℝ) :=
    funext fun x => mul_inv_cancel₀ (sqrtMaxwellian_pos hθ x).ne'
  have h2 := gradient_mul_eq hd hdi
  rw [h1, gradient_sqrtMaxwellian hθ] at h2
  have h0 : gradient (fun _ : Vel d => (1 : ℝ)) v = 0 := by simp [gradient]
  rw [h0] at h2
  have e : (sqrtMaxwellian u θ v)⁻¹ • (-(sqrtMaxwellian u θ v) • ((2 * θ)⁻¹ • (v - u))) =
      -((2 * θ)⁻¹ • (v - u)) := by
    rw [smul_smul, mul_neg, inv_mul_cancel₀ hs, neg_smul, one_smul]
  rw [e] at h2
  have h3 : sqrtMaxwellian u θ v • gradient (fun x => (sqrtMaxwellian u θ x)⁻¹) v =
      (2 * θ)⁻¹ • (v - u) := add_neg_eq_zero.mp h2.symm
  rw [← h3, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- **The weak form of the nonlinear operator** (paper (5.12), the decomposition
`N = N₁ + ⋯ + N₆` of (5.10) in integrated form). For `γ > −1`, `θ > 0` and `f, g, h ∈ C²_c`,
with `ℓ(v) = (v − u)/(2θ) = −∇ log M₁^{1/2}(v)`:
`∫ N(f, g) h = −∫ ⟪A[M₁^{1/2} f](∇g − g ℓ) − g b[M₁^{1/2} f], ∇h + h ℓ⟫`. -/
theorem integral_nonlinOp_mul (hγ : -1 < γ) (hθ : 0 < θ) {f g h : Vel d → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (hh : ContDiff ℝ 2 h) (hhc : HasCompactSupport h) :
    ∫ v, nonlinOp γ u θ f g v * h v =
      -∫ v, ⟪diffMatrix γ (fun w => sqrtMaxwellian u θ w * f w) v
            (gradient g v - g v • ((2 * θ)⁻¹ • (v - u))) -
          g v • drift γ (fun w => sqrtMaxwellian u θ w * f w) v,
        gradient h v + h v • ((2 * θ)⁻¹ • (v - u))⟫ := by
  obtain ⟨hF, hFi, hFg⟩ := sqrtMaxwellian_mul_regular (u := u) hγ hθ hf hfc
  obtain ⟨hG, -, -⟩ := sqrtMaxwellian_mul_regular (u := u) hγ hθ hg hgc
  have hφ : ContDiff ℝ 2 fun v => (sqrtMaxwellian u θ v)⁻¹ * h v :=
    (contDiff_inv_sqrtMaxwellian hθ).mul hh
  have hφc : HasCompactSupport fun v => (sqrtMaxwellian u θ v)⁻¹ * h v := hhc.mul_left
  have hFl := contDiff_landauFlux hγ (hF.differentiable (by norm_num)) hFi hFg hG
  have e1 : ∀ v, nonlinOp γ u θ f g v * h v =
      divergence (landauFlux γ (fun w => sqrtMaxwellian u θ w * f w)
        (fun w => sqrtMaxwellian u θ w * g w)) v * ((sqrtMaxwellian u θ v)⁻¹ * h v) := by
    intro v; rw [nonlinOp, collision_eq_divergence]; ring
  simp_rw [e1]
  rw [integral_divergence_mul hFl (hφ.of_le (by norm_num)) hφc]
  apply congrArg Neg.neg
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hs := (sqrtMaxwellian_pos (u := u) hθ v).ne'
  have hsd : DifferentiableAt ℝ (sqrtMaxwellian (d := d) u θ) v :=
    (contDiff_sqrtMaxwellian (n := 1) hθ).differentiable one_ne_zero v
  have hsid : DifferentiableAt ℝ (fun x => (sqrtMaxwellian (d := d) u θ x)⁻¹) v :=
    (contDiff_inv_sqrtMaxwellian (n := 1) hθ).differentiable one_ne_zero v
  have hgd : DifferentiableAt ℝ g v := hg.differentiable (by norm_num) v
  have hhd : DifferentiableAt ℝ h v := hh.differentiable (by norm_num) v
  simp only [landauFlux]
  rw [gradient_mul_eq hsd hgd, gradient_mul_eq hsid hhd, gradient_sqrtMaxwellian hθ,
    gradient_inv_sqrtMaxwellian hθ]
  set ℓ : Vel d := (2 * θ)⁻¹ • (v - u)
  set A := diffMatrix γ (fun w => sqrtMaxwellian u θ w * f w) v
  set b := drift γ (fun w => sqrtMaxwellian u θ w * f w) v
  set σ := sqrtMaxwellian u θ v
  have hA : A (σ • gradient g v + g v • -σ • ℓ) = σ • A (gradient g v - g v • ℓ) := by
    rw [show σ • gradient g v + g v • -σ • ℓ = σ • (gradient g v - g v • ℓ) by module]
    exact diffMatrix_smul_right γ _ v σ _
  rw [hA, show σ⁻¹ • gradient h v + h v • σ⁻¹ • ℓ = σ⁻¹ • (gradient h v + h v • ℓ) by module,
    show σ • A (gradient g v - g v • ℓ) - (σ * g v) • b =
      σ • (A (gradient g v - g v • ℓ) - g v • b) by module,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- The quadratic form of the paper's anisotropic matrix `Σ = ⟨v⟩^γ Π_n + ⟨v⟩^{γ+2}(I − Π_n)`
(5.1a) (with `C̄_s = 1`, centre `a`): `⟪ξ, Σ(v) ξ⟫`, `n = (v − a)/|v − a|`. -/
def sigmaForm (a : Vel d) (γ : ℝ) (v ξ : Vel d) : ℝ :=
  (1 + ‖v - a‖) ^ γ * ⟪ξ, unitDir a v⟫ ^ 2 +
    (1 + ‖v - a‖) ^ (γ + 2) * ‖ξ - ⟪ξ, unitDir a v⟫ • unitDir a v‖ ^ 2

end Trilinear

/-! ### The quadratic form `Σ` -/

section SigmaForm

variable {γ : ℝ} {u : Vel d}

/-- `sigmaForm u γ v ξ` is nonnegative. -/
theorem sigmaForm_nonneg (v ξ : Vel d) : 0 ≤ sigmaForm u γ v ξ := by
  unfold sigmaForm; positivity

/-- `1` is bounded above by `1 + ‖v - u‖`. -/
theorem one_le_weight (u v : Vel d) : 1 ≤ 1 + ‖v - u‖ := by linarith [norm_nonneg (v - u)]

/-- `(1 + ‖v - u‖) ^ γ` is bounded above by `(1 + ‖v - u‖) ^ (γ + 2)`. -/
theorem weight_rpow_le (γ : ℝ) (u v : Vel d) :
    (1 + ‖v - u‖) ^ γ ≤ (1 + ‖v - u‖) ^ (γ + 2) :=
  rpow_le_rpow_of_exponent_le (one_le_weight u v) (by linarith)

/-- `⟨v⟩^γ |ξ|² ≤ ⟪ξ, Σ ξ⟫`. -/
theorem le_sigmaForm (v ξ : Vel d) : (1 + ‖v - u‖) ^ γ * ‖ξ‖ ^ 2 ≤ sigmaForm u γ v ξ := by
  have h := mul_le_mul_of_nonneg_right (weight_rpow_le γ u v)
    (sq_nonneg ‖ξ - ⟪ξ, unitDir u v⟫ • unitDir u v‖)
  rw [norm_sq_eq_inner_unitDir_sq_add u v ξ, sigmaForm]
  linarith

/-- `⟪ξ, Σ ξ⟫ ≤ ⟨v⟩^{γ+2} |ξ|²`. -/
theorem sigmaForm_le (v ξ : Vel d) : sigmaForm u γ v ξ ≤ (1 + ‖v - u‖) ^ (γ + 2) * ‖ξ‖ ^ 2 := by
  have h := mul_le_mul_of_nonneg_right (weight_rpow_le γ u v) (sq_nonneg ⟪ξ, unitDir u v⟫)
  rw [norm_sq_eq_inner_unitDir_sq_add u v ξ, sigmaForm]
  linarith

/-- `sigmaForm u γ v (c • ξ)` equals `c ^ 2 * sigmaForm u γ v ξ`. -/
theorem sigmaForm_smul (c : ℝ) (v ξ : Vel d) :
    sigmaForm u γ v (c • ξ) = c ^ 2 * sigmaForm u γ v ξ := by
  have e : c • ξ - ⟪c • ξ, unitDir u v⟫ • unitDir u v =
      c • (ξ - ⟪ξ, unitDir u v⟫ • unitDir u v) := by
    rw [real_inner_smul_left, smul_sub, smul_smul]
  rw [sigmaForm, sigmaForm, e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left]
  ring

/-- `sigmaForm u γ v (x + y)` is bounded above by `2 * sigmaForm u γ v x + 2 * sigmaForm u γ v y`.
-/
theorem sigmaForm_add_le (v x y : Vel d) :
    sigmaForm u γ v (x + y) ≤ 2 * sigmaForm u γ v x + 2 * sigmaForm u γ v y := by
  set n := unitDir u v
  have e : x + y - ⟪x + y, n⟫ • n = (x - ⟪x, n⟫ • n) + (y - ⟪y, n⟫ • n) := by
    rw [inner_add_left, add_smul]; abel
  have h1 : ‖(x - ⟪x, n⟫ • n) + (y - ⟪y, n⟫ • n)‖ ^ 2 ≤
      2 * ‖x - ⟪x, n⟫ • n‖ ^ 2 + 2 * ‖y - ⟪y, n⟫ • n‖ ^ 2 := by
    have := norm_add_le (x - ⟪x, n⟫ • n) (y - ⟪y, n⟫ • n)
    nlinarith [norm_nonneg ((x - ⟪x, n⟫ • n) + (y - ⟪y, n⟫ • n)),
      sq_nonneg (‖x - ⟪x, n⟫ • n‖ - ‖y - ⟪y, n⟫ • n‖)]
  have h2 : ⟪x + y, n⟫ ^ 2 ≤ 2 * ⟪x, n⟫ ^ 2 + 2 * ⟪y, n⟫ ^ 2 := by
    rw [inner_add_left]; nlinarith [sq_nonneg (⟪x, n⟫ - ⟪y, n⟫)]
  have hA : 0 ≤ (1 + ‖v - u‖) ^ γ := by positivity
  have hB : 0 ≤ (1 + ‖v - u‖) ^ (γ + 2) := by positivity
  simp only [sigmaForm]
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 hB, mul_le_mul_of_nonneg_left h2 hA]

/-- Radial vectors only see the radial eigenvalue: `⟪c(v − u), Σ c(v − u)⟫ = ⟨v⟩^γ c²|v − u|²`. -/
theorem sigmaForm_radial (c : ℝ) (v : Vel d) :
    sigmaForm u γ v (c • (v - u)) = (1 + ‖v - u‖) ^ γ * (c ^ 2 * ‖v - u‖ ^ 2) := by
  by_cases h : v - u = 0
  · simp [sigmaForm, unitDir, h]
  have hr : ‖v - u‖ ≠ 0 := norm_ne_zero_iff.2 h
  have hi : ⟪c • (v - u), unitDir u v⟫ = c * ‖v - u‖ := by
    rw [unitDir, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hz : c • (v - u) - ⟪c • (v - u), unitDir u v⟫ • unitDir u v = 0 := by
    rw [hi, unitDir, smul_smul, sub_eq_zero]
    congr 1; field_simp
  rw [sigmaForm, hz, hi, norm_zero]
  ring

/-- If `X` is measurable, then the map `fun v => sigmaForm u γ v (X v)` is measurable. -/
theorem measurable_sigmaForm {X : Vel d → Vel d} (hX : Measurable X) :
    Measurable fun v => sigmaForm u γ v (X v) := by
  simp only [sigmaForm, unitDir]; fun_prop

end SigmaForm

/-! ### Compact support bookkeeping, continuity of `A[f]`, and a Hardy-type inequality -/

section Aux

variable {γ : ℝ}

/-- A function vanishing wherever `g` and `∇g` vanish has compact support when `g` does. -/
theorem hasCompactSupport_of_gradient {g F : Vel d → ℝ} (hgc : HasCompactSupport g)
    (h : ∀ x, g x = 0 → gradient g x = 0 → F x = 0) : HasCompactSupport F :=
  HasCompactSupport.intro (hgc.isCompact.union (hasCompactSupport_gradient hgc).isCompact)
    fun x hx => h x (image_eq_zero_of_notMem_tsupport fun h' => hx (Or.inl h'))
      (image_eq_zero_of_notMem_tsupport fun h' => hx (Or.inr h'))

/-- Assume `g` has compact support, `F` is continuous, and `∀ x, g x = 0 → gradient g x = 0 → F x
= 0`. Then `F` is integrable. -/
theorem integrable_of_gradient {g F : Vel d → ℝ} (hgc : HasCompactSupport g) (hF : Continuous F)
    (h : ∀ x, g x = 0 → gradient g x = 0 → F x = 0) : Integrable F :=
  hF.integrable_of_hasCompactSupport (hasCompactSupport_of_gradient hgc h)

/-- Assume `-1 < γ`, `f` is almost everywhere strongly measurable, and `fun w => (1 + ‖w‖) ^ (γ +
2) * f w` is integrable. Then `diffMatrix γ f v ξ` expands as the sum `∑ j,
⟪EuclideanSpace.basisFun (Fin d) ℝ j, ξ⟫ • diffMatrix γ f v (EuclideanSpace.basisFun (Fin d) ℝ
j)`. -/
theorem diffMatrix_eq_sum_basis (hγ : -1 < γ) {f : Vel d → ℝ} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w) (v ξ : Vel d) :
    diffMatrix γ f v ξ = ∑ j, ⟪EuclideanSpace.basisFun (Fin d) ℝ j, ξ⟫ •
      diffMatrix γ f v (EuclideanSpace.basisFun (Fin d) ℝ j) := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have e : ∀ w, f w • kernel γ (v - w) ξ = ∑ j, ⟪b j, ξ⟫ • (f w • kernel γ (v - w) (b j)) := by
    intro w
    conv_lhs => rw [← b.sum_repr' ξ]
    rw [← kernelLin_apply, map_sum, Finset.smul_sum]
    simp only [map_smul, kernelLin_apply, smul_comm (f w)]
  simp only [diffMatrix, e]
  rw [integral_finsetSum _ fun j _ => ?_]
  · simp only [integral_smul]
  · exact (integrable_smul_kernel hγ hf hfi v (b j)).smul ⟪b j, ξ⟫

/-- Assume `-1 < γ`, `f` is almost everywhere strongly measurable, `fun w => (1 + ‖w‖) ^ (γ + 2) *
f w` is integrable, and `X` is continuous. Then the map `fun v => diffMatrix γ f v (X v)` is
continuous. -/
theorem continuous_diffMatrix_apply (hγ : -1 < γ) {f : Vel d → ℝ} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w) {X : Vel d → Vel d}
    (hX : Continuous X) : Continuous fun v => diffMatrix γ f v (X v) := by
  have e : (fun v => diffMatrix γ f v (X v)) = fun v => ∑ j,
      ⟪EuclideanSpace.basisFun (Fin d) ℝ j, X v⟫ •
        diffMatrix γ f v (EuclideanSpace.basisFun (Fin d) ℝ j) :=
    funext fun v => diffMatrix_eq_sum_basis hγ hf hfi v (X v)
  rw [e]
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous fun v => ⟪EuclideanSpace.basisFun (Fin d) ℝ j, X v⟫ :=
    continuous_const.inner hX
  exact h1.smul (contDiff_diffMatrix hγ hf hfi (EuclideanSpace.basisFun (Fin d) ℝ j)).continuous

/-- `divergence (fun x : Vel d => x - u) v` equals `d`. -/
theorem divergence_sub_const (u v : Vel d) : divergence (fun x : Vel d => x - u) v = d := by
  have h : fderiv ℝ (fun x : Vel d => x - u) v = ContinuousLinearMap.id ℝ (Vel d) := by
    rw [fderiv_sub_const]; exact fderiv_fun_id
  rw [divergence, h, ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin]

/-- The uncertainty identity `d ∫ g² = −2 ∫ g ⟪v − u, ∇g⟫` for `g ∈ C¹_c`, behind the Hardy-type
inequality `mul_integral_sq_le_integral_norm_sub_sq_mul_sq_add`. -/
theorem mul_integral_sq_eq_neg_two_mul_integral_mul_inner {g : Vel d → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g)
    (u : Vel d) : (d : ℝ) * ∫ v, g v ^ 2 = -(2 * ∫ v, g v * ⟪v - u, gradient g v⟫) := by
  have hφ : ContDiff ℝ 1 fun v => g v * g v := hg.mul hg
  have h := integral_divergence_mul (F := fun x : Vel d => x - u)
    (contDiff_id.sub contDiff_const) hφ hgc.mul_left
  simp only [divergence_sub_const] at h
  have hgd := hg.differentiable one_ne_zero
  have e : ∀ v, ⟪v - u, gradient (fun v => g v * g v) v⟫ = 2 * (g v * ⟪v - u, gradient g v⟫) := by
    intro v
    rw [gradient_mul_eq (hgd v) (hgd v), inner_add_right, real_inner_smul_right]
    ring
  simp only [e, integral_const_mul] at h
  simp only [sq]
  exact h

/-- **Hardy-type inequality**: `d ∫ g² ≤ ∫ (|v − u|² g² + |∇g|²)` for `g ∈ C¹_c`. -/
theorem mul_integral_sq_le_integral_norm_sub_sq_mul_sq_add {g : Vel d → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (u : Vel d) :
    (d : ℝ) * ∫ v, g v ^ 2 ≤ ∫ v, (‖v - u‖ ^ 2 * g v ^ 2 + ‖gradient g v‖ ^ 2) := by
  have hgr := continuous_gradient hg
  have i1 : Integrable fun v => g v * ⟪v - u, gradient g v⟫ :=
    (hg.continuous.mul ((continuous_id.sub continuous_const).inner hgr)
      ).integrable_of_hasCompactSupport hgc.mul_right
  have i2 : Integrable fun v => ‖v - u‖ ^ 2 * g v ^ 2 + ‖gradient g v‖ ^ 2 :=
    integrable_of_gradient hgc (by fun_prop) fun x h1 h2 => by simp [h1, h2]
  rw
      [mul_integral_sq_eq_neg_two_mul_integral_mul_inner hg hgc u, ← integral_const_mul, ←
          integral_neg]
  refine integral_mono (i1.const_mul 2).neg i2 fun v => ?_
  have hX : |⟪v - u, gradient g v⟫| ≤ ‖v - u‖ * ‖gradient g v‖ := abs_real_inner_le_norm _ _
  have h1 : -(2 * (g v * ⟪v - u, gradient g v⟫)) ≤ 2 * (|g v| * |⟪v - u, gradient g v⟫|) := by
    rw [← abs_mul]; linarith [neg_abs_le (g v * ⟪v - u, gradient g v⟫)]
  have h2 : 2 * (|g v| * |⟪v - u, gradient g v⟫|) ≤ 2 * (|g v| * (‖v - u‖ * ‖gradient g v‖)) := by
    gcongr
  have h3 := sq_nonneg (|g v| * ‖v - u‖ - ‖gradient g v‖)
  have h4 : |g v| ^ 2 = g v ^ 2 := sq_abs _
  simp only
  nlinarith

end Aux

/-! ### Corollary 5.3: equivalence of the σ-norm -/

section SigmaEquiv

variable {γ θ : ℝ}

/-- `⟨v⟩^γ |v − u|² ≤ ⟨v⟩^{γ+2}`. -/
theorem weight_mul_sq_le (γ : ℝ) (u v : Vel d) :
    (1 + ‖v - u‖) ^ γ * ‖v - u‖ ^ 2 ≤ (1 + ‖v - u‖) ^ (γ + 2) := by
  have hW : 0 < 1 + ‖v - u‖ := by linarith [norm_nonneg (v - u)]
  rw [rpow_add hW, rpow_two]
  gcongr
  linarith [norm_nonneg (v - u)]

/-- `⟨v⟩^{γ+2} ≤ 4 ⟨v⟩^γ |v − u|² + 2^{γ+1}` for `γ ≥ 0`. -/
theorem weight_le_aux (hγ : 0 ≤ γ) (u v : Vel d) :
    (1 + ‖v - u‖) ^ (γ + 2) ≤ 4 * ((1 + ‖v - u‖) ^ γ * ‖v - u‖ ^ 2) + 2 ^ (γ + 1) := by
  set r := ‖v - u‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hW : 0 < 1 + r := by linarith
  have hA : 0 ≤ (1 + r) ^ γ := by positivity
  have h2 : (1 + r) ^ (γ + 2) ≤ 2 * (1 + r) ^ γ + 2 * ((1 + r) ^ γ * r ^ 2) := by
    rw [rpow_add hW, rpow_two]
    nlinarith [mul_nonneg hA (sq_nonneg (1 - r))]
  have h3 : (1 + r) ^ γ ≤ (1 + r) ^ γ * r ^ 2 + 2 ^ γ := by
    rcases le_or_gt 1 r with h | h
    · have : (1 + r) ^ γ * 1 ≤ (1 + r) ^ γ * r ^ 2 := by gcongr; nlinarith
      have : (0 : ℝ) ≤ 2 ^ γ := by positivity
      linarith
    · have : (1 + r) ^ γ ≤ 2 ^ γ := rpow_le_rpow hW.le (by linarith) hγ
      have : 0 ≤ (1 + r) ^ γ * r ^ 2 := by positivity
      linarith
  have h4 : (2 : ℝ) ^ (γ + 1) = 2 * 2 ^ γ := by rw [rpow_add_one two_ne_zero]; ring
  rw [h4]
  linarith

/-- **σ-norm equivalence** (paper Corollary 5.3, (5.8); Guo [47, Corollary 1]) for
`M₁ = M_{1,u,θ}`, `d ≥ 2`, `γ ≥ 0`: `|g|²_σ ≍ ∫ ⟨v⟩^{γ+2} g² + ∫ ⟪∇g, Σ ∇g⟫` on `C²_c`.
Proof: `cΣ ⪯ A[M₁] ⪯ CΣ` pointwise, `Σ(ℓ) = ⟨v⟩^γ |ℓ|²` for the radial `ℓ = (v − u)/(2θ)`, and the
Hardy-type bound `d ∫ g² ≤ ∫ |v − u|² g² + ∫ |∇g|²`
(`mul_integral_sq_le_integral_norm_sub_sq_mul_sq_add`). -/
theorem exists_sigmaNormSq_equiv (hd : 2 ≤ d) (hγ : 0 ≤ γ) (hθ : 0 < θ) (u : Vel d) :
    ∃ C > 0, ∀ g : Vel d → ℝ, ContDiff ℝ 2 g → HasCompactSupport g →
      (∫ v, (1 + ‖v - u‖) ^ (γ + 2) * g v ^ 2) + ∫ v, sigmaForm u γ v (gradient g v) ≤
          C * sigmaNormSq γ 1 u θ g ∧
        sigmaNormSq γ 1 u θ g ≤
          C * ((∫ v, (1 + ‖v - u‖) ^ (γ + 2) * g v ^ 2) +
            ∫ v, sigmaForm u γ v (gradient g v)) := by
  obtain ⟨c, hc, hlow⟩ := exists_inner_diffMatrix_maxwellian_ge hd hγ one_pos hθ u
  have hlow' : ∀ v ξ, c * sigmaForm u γ v ξ ≤ ⟪diffMatrix γ (maxwellian 1 u θ) v ξ, ξ⟫ := hlow
  have hMc : Continuous (maxwellian (d := d) 1 u θ) := continuous_maxwellian
  have hMm : Measurable (maxwellian (d := d) 1 u θ) := hMc.measurable
  have hM0 : ∀ w, 0 ≤ maxwellian (d := d) 1 u θ w := fun w => (maxwellian_pos one_pos hθ w).le
  have hi1 : Integrable fun w => (1 + ‖w - u‖) ^ (γ + 2) * maxwellian 1 u θ w :=
    integrable_weight_center_mul_maxwellian hθ (by linarith) u
  have hi2 : Integrable fun w => (1 + ‖w - u‖) ^ (γ + 2) * (‖w - u‖ ^ 2 * maxwellian 1 u θ w) := by
    refine (integrable_weight_center_mul_maxwellian (ρ := 1) hθ (k := γ + 4) (by linarith)
      u).mono' (by fun_prop) (Eventually.of_forall fun w => ?_)
    have hW : 0 < 1 + ‖w - u‖ := by linarith [norm_nonneg (w - u)]
    have e : (1 + ‖w - u‖) ^ (γ + 4) = (1 + ‖w - u‖) ^ (γ + 2) * (1 + ‖w - u‖) ^ 2 := by
      rw [show γ + 4 = (γ + 2) + 2 by ring, rpow_add hW, rpow_two]
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hM0 w; positivity), e]
    have : ‖w - u‖ ^ 2 ≤ (1 + ‖w - u‖) ^ 2 := by gcongr; linarith
    have := hM0 w
    have : 0 ≤ (1 + ‖w - u‖) ^ (γ + 2) := by positivity
    calc (1 + ‖w - u‖) ^ (γ + 2) * (‖w - u‖ ^ 2 * maxwellian 1 u θ w)
        ≤ (1 + ‖w - u‖) ^ (γ + 2) * ((1 + ‖w - u‖) ^ 2 * maxwellian 1 u θ w) := by gcongr
      _ = _ := by ring
  have hK := abs_inner_diffMatrix_le_aniso (by linarith) hMm.aestronglyMeasurable hi1 hi2
  set K := 16 * ((∫ w, (1 + ‖w - u‖) ^ (γ + 2) * |maxwellian 1 u θ w|)
    + ∫ w, (1 + ‖w - u‖) ^ (γ + 2) * (‖w - u‖ ^ 2 * |maxwellian 1 u θ w|)) with hKdef
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ ∫ w, (1 + ‖w - u‖) ^ (γ + 2) * |maxwellian 1 u θ w| :=
      integral_nonneg fun w => by positivity
    have h2 : 0 ≤ ∫ w, (1 + ‖w - u‖) ^ (γ + 2) * (‖w - u‖ ^ 2 * |maxwellian 1 u θ w|) :=
      integral_nonneg fun w => by positivity
    rw [hKdef]; positivity
  have hup : ∀ v ξ, ⟪diffMatrix γ (maxwellian 1 u θ) v ξ, ξ⟫ ≤ K * sigmaForm u γ v ξ :=
    fun v ξ => (le_abs_self _).trans (hK v ξ)
  set q : ℝ := (2 * θ)⁻¹ ^ 2 with hqdef
  have hq : 0 < q := by positivity
  set c' : ℝ := c * q / (1 + q) with hc'def
  have hc' : 0 < c' := by positivity
  have hc'1 : c' ≤ c := by
    rw [hc'def, div_le_iff₀ (by positivity)]; nlinarith
  have hc'2 : c' ≤ c * q := by
    rw [hc'def, div_le_iff₀ (by positivity)]; nlinarith [mul_pos hc hq]
  set C : ℝ := (4 + 2 ^ (γ + 1)) / c' + K * (1 + q) with hCdef
  have hC1 : 0 < (4 + 2 ^ (γ + 1)) / c' := by positivity
  refine ⟨C, by positivity, fun g hg hgc => ?_⟩
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hgr := continuous_gradient hg1
  have hgc' := hg.continuous
  have hW0 : Continuous fun v : Vel d => (1 + ‖v - u‖) ^ γ :=
    Continuous.rpow_const (f := fun v : Vel d => 1 + ‖v - u‖) (by fun_prop)
      fun v => Or.inl (by positivity)
  have hW2 : Continuous fun v : Vel d => (1 + ‖v - u‖) ^ (γ + 2) :=
    Continuous.rpow_const (f := fun v : Vel d => 1 + ‖v - u‖) (by fun_prop)
      fun v => Or.inl (by positivity)
  -- the integrands
  have hrad : ∀ v, sigmaForm u γ v ((2 * θ)⁻¹ • (v - u)) =
      (1 + ‖v - u‖) ^ γ * (q * ‖v - u‖ ^ 2) := fun v => by rw [sigmaForm_radial]
  have hsig : sigmaNormSq γ 1 u θ g = ∫ v,
      (⟪diffMatrix γ (maxwellian 1 u θ) v (gradient g v), gradient g v⟫ +
        ⟪diffMatrix γ (maxwellian 1 u θ) v ((2 * θ)⁻¹ • (v - u)), (2 * θ)⁻¹ • (v - u)⟫ *
          g v ^ 2) := rfl
  have hMi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * maxwellian 1 u θ w :=
    integrable_weight_mul_maxwellian hθ (by linarith)
  have hsI : Integrable fun v =>
      (⟪diffMatrix γ (maxwellian 1 u θ) v (gradient g v), gradient g v⟫ +
        ⟪diffMatrix γ (maxwellian 1 u θ) v ((2 * θ)⁻¹ • (v - u)), (2 * θ)⁻¹ • (v - u)⟫ *
          g v ^ 2) := by
    refine integrable_of_gradient hgc ?_ fun x h1 h2 => by simp [h1, h2]
    have c1 := continuous_diffMatrix_apply (by linarith) hMm.aestronglyMeasurable hMi hgr
    have c2 := continuous_diffMatrix_apply (by linarith) hMm.aestronglyMeasurable hMi
      (X := fun v => (2 * θ)⁻¹ • (v - u)) (by fun_prop)
    exact (c1.inner hgr).add ((c2.inner (by fun_prop)).mul (hgc'.pow 2))
  have hSm : Measurable fun v => sigmaForm u γ v (gradient g v) :=
    measurable_sigmaForm hgr.measurable
  have hSI : Integrable fun v => sigmaForm u γ v (gradient g v) := by
    refine Integrable.mono' (g := fun v => (1 + ‖v - u‖) ^ (γ + 2) * ‖gradient g v‖ ^ 2)
      (integrable_of_gradient hgc (by fun_prop) fun x h1 h2 => by simp [h2])
      hSm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sigmaForm_nonneg v _)]
    exact sigmaForm_le v _
  have hPI : Integrable fun v => (1 + ‖v - u‖) ^ (γ + 2) * g v ^ 2 :=
    integrable_of_gradient hgc (by fun_prop) fun x h1 h2 => by simp [h1]
  have hRI : Integrable fun v => (1 + ‖v - u‖) ^ γ * ‖v - u‖ ^ 2 * g v ^ 2 :=
    integrable_of_gradient hgc (by fun_prop) fun x h1 h2 => by simp [h1]
  have hgI : Integrable fun v => g v ^ 2 :=
    integrable_of_gradient hgc (by fun_prop) fun x h1 h2 => by simp [h1]
  have hTI : Integrable fun v =>
      (1 + ‖v - u‖) ^ γ * ‖v - u‖ ^ 2 * g v ^ 2 + sigmaForm u γ v (gradient g v) :=
    hRI.add hSI
  have hHI : Integrable fun v => ‖v - u‖ ^ 2 * g v ^ 2 + ‖gradient g v‖ ^ 2 :=
    integrable_of_gradient hgc (by fun_prop) fun x h1 h2 => by simp [h1, h2]
  -- pointwise bounds
  have pt_low : ∀ v, c' * ((1 + ‖v - u‖) ^ γ * ‖v - u‖ ^ 2 * g v ^ 2 +
      sigmaForm u γ v (gradient g v)) ≤
      ⟪diffMatrix γ (maxwellian 1 u θ) v (gradient g v), gradient g v⟫ +
        ⟪diffMatrix γ (maxwellian 1 u θ) v ((2 * θ)⁻¹ • (v - u)), (2 * θ)⁻¹ • (v - u)⟫ *
          g v ^ 2 := by
    intro v
    have h1 := hlow' v (gradient g v)
    have h2 := mul_le_mul_of_nonneg_right (hlow' v ((2 * θ)⁻¹ • (v - u))) (sq_nonneg (g v))
    rw [hrad] at h2
    have hS := sigmaForm_nonneg (u := u) (γ := γ) v (gradient g v)
    have hR : 0 ≤ (1 + ‖v - u‖) ^ γ * ‖v - u‖ ^ 2 * g v ^ 2 := by positivity
    have e1 := mul_le_mul_of_nonneg_right hc'1 hS
    have e2 := mul_le_mul_of_nonneg_right hc'2 hR
    nlinarith
  have pt_up : ∀ v,
      ⟪diffMatrix γ (maxwellian 1 u θ) v (gradient g v), gradient g v⟫ +
        ⟪diffMatrix γ (maxwellian 1 u θ) v ((2 * θ)⁻¹ • (v - u)), (2 * θ)⁻¹ • (v - u)⟫ *
          g v ^ 2 ≤
      K * (1 + q) * ((1 + ‖v - u‖) ^ (γ + 2) * g v ^ 2 + sigmaForm u γ v (gradient g v)) := by
    intro v
    have h1 := hup v (gradient g v)
    have h2 := mul_le_mul_of_nonneg_right (hup v ((2 * θ)⁻¹ • (v - u))) (sq_nonneg (g v))
    rw [hrad] at h2
    have hw := mul_le_mul_of_nonneg_right (weight_mul_sq_le γ u v) (sq_nonneg (g v))
    have hS := sigmaForm_nonneg (u := u) (γ := γ) v (gradient g v)
    have hP : 0 ≤ (1 + ‖v - u‖) ^ (γ + 2) * g v ^ 2 := by positivity
    have e1 := mul_le_mul_of_nonneg_left hw (mul_nonneg hK0 hq.le)
    nlinarith [mul_nonneg hK0 hS, mul_nonneg (mul_nonneg hK0 hq.le) hS, mul_nonneg hK0 hP]
  have pt_P : ∀ v, (1 + ‖v - u‖) ^ (γ + 2) * g v ^ 2 ≤
      4 * ((1 + ‖v - u‖) ^ γ * ‖v - u‖ ^ 2 * g v ^ 2) + 2 ^ (γ + 1) * g v ^ 2 := by
    intro v
    have := mul_le_mul_of_nonneg_right (weight_le_aux hγ u v) (sq_nonneg (g v))
    linarith
  have pt_H : ∀ v, ‖v - u‖ ^ 2 * g v ^ 2 + ‖gradient g v‖ ^ 2 ≤
      (1 + ‖v - u‖) ^ γ * ‖v - u‖ ^ 2 * g v ^ 2 + sigmaForm u γ v (gradient g v) := by
    intro v
    have hW1 : 1 ≤ (1 + ‖v - u‖) ^ γ := one_le_rpow (one_le_weight u v) hγ
    have h1 := le_sigmaForm (u := u) (γ := γ) v (gradient g v)
    have h2 := mul_le_mul_of_nonneg_right hW1 (sq_nonneg ‖gradient g v‖)
    have h3 := mul_le_mul_of_nonneg_right hW1 (by positivity : 0 ≤ ‖v - u‖ ^ 2 * g v ^ 2)
    nlinarith
  -- integrated inequalities
  set σ := sigmaNormSq γ 1 u θ g
  set IT := ∫ v, ((1 + ‖v - u‖) ^ γ * ‖v - u‖ ^ 2 * g v ^ 2 + sigmaForm u γ v (gradient g v))
  set IR := ∫ v, (1 + ‖v - u‖) ^ γ * ‖v - u‖ ^ 2 * g v ^ 2
  set IS := ∫ v, sigmaForm u γ v (gradient g v)
  set IP := ∫ v, (1 + ‖v - u‖) ^ (γ + 2) * g v ^ 2
  set Ig := ∫ v, g v ^ 2
  have hIT : IT = IR + IS := integral_add hRI hSI
  have hIS0 : 0 ≤ IS := integral_nonneg fun v => sigmaForm_nonneg v _
  have hIR0 : 0 ≤ IR := integral_nonneg fun v => by positivity
  have hIP0 : 0 ≤ IP := integral_nonneg fun v => by positivity
  have hIg0 : 0 ≤ Ig := integral_nonneg fun v => by positivity
  have hlowI : c' * IT ≤ σ := by
    rw [hsig, ← integral_const_mul]; exact integral_mono (hTI.const_mul c') hsI pt_low
  have hupI : σ ≤ K * (1 + q) * (IP + IS) := by
    rw [hsig, ← integral_add hPI hSI, ← integral_const_mul]
    exact integral_mono hsI ((hPI.add hSI).const_mul _) pt_up
  have hPI' : IP ≤ 4 * IR + 2 ^ (γ + 1) * Ig := by
    have := integral_mono hPI ((hRI.const_mul 4).add (hgI.const_mul _)) pt_P
    simp only [Pi.add_apply] at this
    rwa [integral_add (hRI.const_mul 4) (hgI.const_mul _), integral_const_mul,
      integral_const_mul] at this
  have hHardy : (d : ℝ) * Ig ≤ IT :=
    (mul_integral_sq_le_integral_norm_sub_sq_mul_sq_add hg1 hgc u).trans
        (integral_mono hHI hTI pt_H)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hIg : Ig ≤ IT := le_trans (le_mul_of_one_le_left hIg0 hd1) hHardy
  have hσ0 : 0 ≤ σ := le_trans (by rw [hIT]; positivity) hlowI
  have h2p : (0 : ℝ) ≤ 2 ^ (γ + 1) := by positivity
  clear_value σ IT IR IS IP Ig C c' q K
  have hX : (0 : ℝ) ≤ 4 + 2 ^ (γ + 1) := by positivity
  have hKq : 0 ≤ K * (1 + q) := mul_nonneg hK0 (by positivity)
  constructor
  · have hA : IP + IS ≤ (4 + 2 ^ (γ + 1)) * IT := by
      have := mul_le_mul_of_nonneg_left hIg h2p
      rw [hIT] at this ⊢; linarith
    have hIT' : IT ≤ σ / c' := (le_div_iff₀ hc').2 (by linarith)
    have hB : (4 + 2 ^ (γ + 1)) * IT ≤ (4 + 2 ^ (γ + 1)) / c' * σ := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hIT' hX
    have hC : (4 + 2 ^ (γ + 1)) / c' * σ ≤ C * σ := by
      rw [hCdef, add_mul]; linarith [mul_nonneg hKq hσ0]
    linarith
  · refine hupI.trans ?_
    have : 0 ≤ IP + IS := by positivity
    rw [hCdef, add_mul]; linarith [mul_nonneg hC1.le this]

end SigmaEquiv

end KineticTheory.Landau

end
