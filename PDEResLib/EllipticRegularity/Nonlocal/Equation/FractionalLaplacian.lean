import PDEResLib.EllipticRegularity.Nonlocal.Equation.InteriorRegularity
import PDEResLib.Toolkit.HarmonicAnalysis.FractionalLaplacian.Energy

/-!
# Weak solutions for the fractional Laplacian

The weak formulation of `(−Δ)ˢ u = f` is the case of the kernel `2 C_{d,s} |x − y|^{−d−2s}`.

## Main definitions

* `fracLaplacianKernel s`: the kernel of `(−Δ)ˢ`.

## Main results

* `isNonlocalKernel_fracLaplacianKernel`: the kernel is in the class of the energy method.
* `nonlocalForm_fracLaplacianKernel`: the form is the energy form `fracLaplacianForm s`; on
  `H^s(ℝᵈ)` it is `∫ (2π|ξ|)^{2s} 𝓕u conj(𝓕φ)` by `fracLaplacianForm_eq_integral_fourier`.
-/

open MeasureTheory Metric Set PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The kernel `2 C_{d,s} |x − y|^{−d−2s}` of the fractional Laplacian `(−Δ)ˢ`, for first
differences. -/
def fracLaplacianKernel (s : ℝ) (x y : E) : ℝ :=
  2 * fracLaplacianConst d s * ‖x - y‖ ^ (-((d : ℝ) + 2 * s))

/-- The kernel of the fractional Laplacian is symmetric. -/
theorem fracLaplacianKernel_comm (s : ℝ) (x y : E) :
    fracLaplacianKernel s x y = fracLaplacianKernel s y x := by
  rw [fracLaplacianKernel, fracLaplacianKernel, norm_sub_rev]

/-- The kernel of the fractional Laplacian is in the class of the energy method. -/
theorem isNonlocalKernel_fracLaplacianKernel (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IsNonlocalKernel s (2 * fracLaplacianConst d s) (2 * fracLaplacianConst d s) 0
      (fracLaplacianKernel (d := d) s) :=
  .of_symm hd (mul_pos two_pos (fracLaplacianConst_pos hd.ne' hs0 hs1))
    (((measurable_fst.sub measurable_snd).norm.pow_const _).const_mul _)
    (fracLaplacianKernel_comm s) (fun _ _ _ ↦ le_rfl) fun _ _ _ ↦ le_rfl

/-- **The form of the fractional Laplacian**: `nonlocalForm` for the kernel of `(−Δ)ˢ` is the energy
form of `(−Δ)ˢ`. -/
theorem nonlocalForm_fracLaplacianKernel (s : ℝ) (u φ : E → ℝ) :
    ((nonlocalForm (fracLaplacianKernel s) u φ : ℝ) : ℂ) =
      fracLaplacianForm s (fun x ↦ (u x : ℂ)) fun x ↦ (φ x : ℂ) := by
  rw [nonlocalForm_of_symm (fracLaplacianKernel_comm s), fracLaplacianForm,
    finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_mul, ← integral_complex_ofReal,
    ← integral_const_mul, ← integral_const_mul, Measure.volume_eq_prod]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [fracLaplacianKernel, RCLike.inner_apply', Complex.real_smul, ← Complex.ofReal_sub,
    Complex.conj_ofReal]
  push_cast
  ring

end EllipticRegularity
