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

/-- The Fourier transform diagonalizes the first block Laplacian. -/
theorem fourier_helmholtzFst (f : 𝓢(P, ℂ)) (z : P) :
    𝓕 (helmholtzFst f) z = (helmholtzWeight (WithLp.ofLp z).1 : ℂ) * 𝓕 f z := by
  unfold helmholtzFst
  change (fourierₗ ℂ (𝓢(P, ℂ)) (f - ∑ i, _)) z = _
  rw [map_sub, map_sum, sub_apply, sum_apply]
  simp only [fourierₗ_apply]
  simp_rw [fourier_listDeriv_twice]
  have hi (i : Fin (Module.finrank ℝ E)) :
      ⟪z, (WithLp.toLp 2 (stdOrthonormalBasis ℝ E i, 0) : P)⟫ =
        ⟪(WithLp.ofLp z).1, stdOrthonormalBasis ℝ E i⟫ := by simp [WithLp.prod_inner_apply]
  simp_rw [hi]
  rw [helmholtzWeight, ← sum_real_inner_sq, Finset.sum_congr rfl
    (fun i _ ↦ show _ = (-4 * (Real.pi : ℂ) ^ 2 * 𝓕 f z) *
      (⟪(WithLp.ofLp z).1, stdOrthonormalBasis ℝ E i⟫ : ℂ) ^ 2 by push_cast; ring),
    ← Finset.mul_sum]
  push_cast
  ring

/-- The Fourier transform diagonalizes the second block Laplacian. -/
theorem fourier_helmholtzSnd (f : 𝓢(P, ℂ)) (z : P) :
    𝓕 (helmholtzSnd f) z = (helmholtzWeight (WithLp.ofLp z).2 : ℂ) * 𝓕 f z := by
  unfold helmholtzSnd
  change (fourierₗ ℂ (𝓢(P, ℂ)) (f - ∑ i, _)) z = _
  rw [map_sub, map_sum, sub_apply, sum_apply]
  simp only [fourierₗ_apply]
  simp_rw [fourier_listDeriv_twice]
  have hi (i : Fin (Module.finrank ℝ E)) :
      ⟪z, (WithLp.toLp 2 (0, stdOrthonormalBasis ℝ E i) : P)⟫ =
        ⟪(WithLp.ofLp z).2, stdOrthonormalBasis ℝ E i⟫ := by simp [WithLp.prod_inner_apply]
  simp_rw [hi]
  rw [helmholtzWeight, ← sum_real_inner_sq, Finset.sum_congr rfl
    (fun i _ ↦ show _ = (-4 * (Real.pi : ℂ) ^ 2 * 𝓕 f z) *
      (⟪(WithLp.ofLp z).2, stdOrthonormalBasis ℝ E i⟫ : ℂ) ^ 2 by push_cast; ring),
    ← Finset.mul_sum]
  push_cast
  ring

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
