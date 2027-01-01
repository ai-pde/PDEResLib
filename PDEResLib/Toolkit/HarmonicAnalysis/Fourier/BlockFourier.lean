import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.ShortTimeFourier

/-! # Separate Fourier weights on the two blocks of a product -/

open MeasureTheory SchwartzMap FourierTransform
open scoped Real RealInnerProductSpace ENNReal LineDeriv

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "P" => WithLp 2 (E × E)

/-- The Fourier weight associated with the operator one minus the Laplacian. -/
def helmholtzWeight (x : E) : ℝ := 1 + 4 * Real.pi ^ 2 * ‖x‖ ^ 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Helmholtz weight is positive. -/
theorem helmholtzWeight_pos (x : E) : 0 < helmholtzWeight x := by
  unfold helmholtzWeight
  positivity

/-- One minus the Laplacian in the first block of a product. -/
def helmholtzFst (f : 𝓢(P, ℂ)) : 𝓢(P, ℂ) :=
  f - ∑ i, FourierSchwartz.listDeriv
    [WithLp.toLp 2 (stdOrthonormalBasis ℝ E i, 0),
      WithLp.toLp 2 (stdOrthonormalBasis ℝ E i, 0)] f

/-- One minus the Laplacian in the second block of a product. -/
def helmholtzSnd (f : 𝓢(P, ℂ)) : 𝓢(P, ℂ) :=
  f - ∑ i, FourierSchwartz.listDeriv
    [WithLp.toLp 2 (0, stdOrthonormalBasis ℝ E i),
      WithLp.toLp 2 (0, stdOrthonormalBasis ℝ E i)] f

omit [MeasurableSpace E] [BorelSpace E] in
/-- The squares of the coordinates in an orthonormal basis sum to `‖x‖²`. -/
private theorem sum_real_inner_sq (x : E) :
    ∑ i, ⟪x, stdOrthonormalBasis ℝ E i⟫ ^ 2 = ‖x‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left x

/-- The second derivative in direction `v` is multiplication by `-4π² ⟪z, v⟫²` on the Fourier side.
-/
private theorem fourier_listDeriv_twice (v : P) (f : 𝓢(P, ℂ)) (z : P) :
    𝓕 (FourierSchwartz.listDeriv [v, v] f) z =
      (-(4 * Real.pi ^ 2 * ⟪z, v⟫ ^ 2 : ℝ) : ℂ) * 𝓕 f z := by
  rw [FourierSchwartz.fourier_listDeriv_apply]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, smul_eq_mul]
  push_cast
  linear_combination (4 * (Real.pi : ℂ) ^ 2 * (⟪z, v⟫ : ℂ) ^ 2 * 𝓕 f z) *
    Complex.I_sq

/-- If `⟪z, vᵢ⟫ = ⟪x, eᵢ⟫` for the standard orthonormal basis `eᵢ`, then `1 - ∑ᵢ ∂_{vᵢ}²` is
multiplication by the Helmholtz weight of `x` on the Fourier side at `z`. -/
private theorem fourier_sub_sum_listDeriv_twice {v : Fin (Module.finrank ℝ E) → P} {x : E}
    (f : 𝓢(P, ℂ)) {z : P} (hv : ∀ i, ⟪z, v i⟫ = ⟪x, stdOrthonormalBasis ℝ E i⟫) :
    𝓕 (f - ∑ i, FourierSchwartz.listDeriv [v i, v i] f) z =
      (helmholtzWeight x : ℂ) * 𝓕 f z := by
  change (fourierₗ ℂ (𝓢(P, ℂ)) (f - ∑ i, _)) z = _
  rw [map_sub, map_sum, sub_apply, sum_apply]
  simp only [fourierₗ_apply, fourier_listDeriv_twice, hv]
  rw [helmholtzWeight, ← sum_real_inner_sq, ← Finset.sum_mul]
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- The Fourier transform diagonalizes the first block Laplacian. -/
theorem fourier_helmholtzFst (f : 𝓢(P, ℂ)) (z : P) :
    𝓕 (helmholtzFst f) z = (helmholtzWeight (WithLp.ofLp z).1 : ℂ) * 𝓕 f z :=
  fourier_sub_sum_listDeriv_twice f fun i ↦ by simp [WithLp.prod_inner_apply]

/-- The Fourier transform diagonalizes the second block Laplacian. -/
theorem fourier_helmholtzSnd (f : 𝓢(P, ℂ)) (z : P) :
    𝓕 (helmholtzSnd f) z = (helmholtzWeight (WithLp.ofLp z).2 : ℂ) * 𝓕 f z :=
  fourier_sub_sum_listDeriv_twice f fun i ↦ by simp [WithLp.prod_inner_apply]

/-- Plancherel with one quadratic Fourier weight in each variable. -/
theorem lintegral_enorm_sq_fourier_helmholtz (f : 𝓢(P, ℂ)) :
    (∫⁻ z : P, (ENNReal.ofReal (helmholtzWeight (WithLp.ofLp z).1) *
        ENNReal.ofReal (helmholtzWeight (WithLp.ofLp z).2) * ‖𝓕 f z‖ₑ) ^ 2) =
      ∫⁻ z : P, ‖helmholtzFst (helmholtzSnd f) z‖ₑ ^ 2 := by
  rw [← lintegral_enorm_sq_fourier_schwartz]
  apply lintegral_congr
  intro z
  rw [fourier_helmholtzFst, fourier_helmholtzSnd, eNorm_mul, eNorm_mul, ← mul_assoc]
  have h (x : E) : ‖(helmholtzWeight x : ℂ)‖ₑ = ENNReal.ofReal (helmholtzWeight x) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (helmholtzWeight_pos x).le]
  rw [h, h]

/-- Inverse Fourier transform of a separated product, on the Hilbert product space. -/
theorem fourierInv_separated_mul (f g : E → ℂ) (x y : E) :
    𝓕⁻ (fun z : P ↦ f (WithLp.ofLp z).1 * g (WithLp.ofLp z).2)
      (WithLp.toLp 2 (x, y)) = 𝓕⁻ f x * 𝓕⁻ g y := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  rw [← (WithLp.volume_preserving_toLp E E).integral_comp
    (MeasurableEquiv.toLp 2 (E × E)).measurableEmbedding]
  change (∫ z : E × E, (𝐞 (⟪WithLp.toLp 2 z, (WithLp.toLp 2 (x, y) : P)⟫) : ℂ) *
    (f z.1 * g z.2) ∂volume.prod volume) = _
  have he (z : E × E) :
      (𝐞 (⟪WithLp.toLp 2 z, (WithLp.toLp 2 (x, y) : P)⟫) : ℂ) * (f z.1 * g z.2) =
        ((𝐞 (⟪z.1, x⟫) : ℂ) * f z.1) * ((𝐞 (⟪z.2, y⟫) : ℂ) * g z.2) := by
    rw [WithLp.prod_inner_apply, AddChar.map_add_eq_mul]
    push_cast
    ring
  simp_rw [he]
  exact integral_prod_mul (μ := volume) (ν := volume)
    (fun v ↦ (𝐞 (⟪v, x⟫) : ℂ) * f v) (fun v ↦ (𝐞 (⟪v, y⟫) : ℂ) * g v)

end PDEResLib
