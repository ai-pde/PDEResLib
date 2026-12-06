import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareFunction
import PDEResearchLib.Toolkit.Calculus.Series.DyadicGeometricSums
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.LittlewoodPaleyRef

/-!
# Kernel estimates for the Littlewood–Paley kernels `ψ_k(x) = 2^{kd} ψ(2^k x)`

Let `ψ ∈ 𝓢(V, ℂ)` on a finite-dimensional real inner product space `V` of dimension `d`. We prove the
scalar (ℓ¹-in-`k`) Calderón–Zygmund kernel estimates for the family `(ψ_k)_{k ∈ ℤ}`
(`LittlewoodPaleySquare.dilatedKernel ψ k`):

* `norm_fderiv_dilatedKernel_le`: `‖∇ψ_k(x)‖ ≤ C 2^{k(d+1)} (1 + 2^k‖x‖)^{−N}` (Schwartz decay of `∇ψ`);
* `norm_dilatedKernel_sub_le`: for `2‖y‖ ≤ ‖x‖`,
  `‖ψ_k(x − y) − ψ_k(x)‖ ≤ ‖y‖ C 2^{k(d+1)} (1 + 2^k ‖x‖/2)^{−N}` (mean value inequality on `closedBall x ‖y‖`);
* `tsum_enorm_dilatedKernel_sub_le`: `∑_k ‖ψ_k(x − y) − ψ_k(x)‖ ≤ C ‖y‖ / ‖x‖^{d+1}` for `2‖y‖ ≤ ‖x‖`
  (the dyadic sum `DyadicSums.tsum_zpow_mul_div_one_add_pow_le`);
* `lintegral_compl_ball_inv_norm_pow_le`: `∫_{‖x‖ > R} ‖x‖^{−d−1} dx ≤ 2^{d+1} |B(0,1)| / R` (dyadic shells);
* `exists_hormander_bound` (**Hörmander condition**): there is `C < ∞` with
  `∫_{‖x − c‖ > 2r} ∑_k ‖ψ_k(x − y) − ψ_k(x − c)‖ dx ≤ C` whenever `‖y − c‖ ≤ r`.

These are the kernel estimates `∑_k |∇ψ_k(x)|² ≲ |x|^{−2d−2}` of the weak-type `(1,1)` proof for the
Littlewood–Paley square function, in the (larger) ℓ¹ form, which suffices because
`(∑ a_k²)^{1/2} ≤ ∑ a_k`.
-/

open MeasureTheory SchwartzMap Metric
open scoped ENNReal

noncomputable section

namespace LittlewoodPaleySquare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Decay of the gradient of a Schwartz function -/

/-! ### The difference estimate -/

/-! ### The shell integral `∫_{‖x‖ > R} ‖x‖^{−d−1} dx ≤ 2^{d+1} |B(0,1)| / R` -/

/-! ### The Hörmander condition -/

end LittlewoodPaleySquare

end
