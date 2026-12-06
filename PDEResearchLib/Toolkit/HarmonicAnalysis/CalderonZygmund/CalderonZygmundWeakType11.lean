import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleyWeakType
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals

/-!
# Weak type `(1,1)` of a Calderón–Zygmund convolution operator

Let `K : ℝⁿ → ℂ` (`n ≥ 1`) be a bounded continuous kernel satisfying the **Hörmander condition**

  `∫_{‖x − c‖ > 2r} ‖K(x − y) − K(x − c)‖ dx ≤ C_H`   whenever `‖y − c‖ ≤ r`, `r > 0`,

and suppose the convolution operator `T h = K ∗ h` (`ConvolutionL2.conv K h x = ∫ K(x − y) h(y) dy`)
satisfies the `L²` bound `∫ ‖K ∗ h‖² ≤ C₂ ∫ ‖h‖²` for all integrable `h`. Then `T` is of
**weak type `(1,1)`**:

  `|{‖K ∗ f‖ > λ}| ≤ (C/λ) ‖f‖₁`   for all integrable `f` and `λ > 0`

(`CZKernel.weakType11`), with the explicit constant `C = weakConst n C_H C₂` depending only on
`n`, `C_H`, `C₂` (not on `K`). The proof is the Calderón–Zygmund method, exactly as for the
Littlewood–Paley square function (`LittlewoodPaleySquare.IsSmoothDecomposition.weakType11`):

* `f = g + b` at height `λ` (`CalderonZygmund.goodPart`, `badPart`), `‖g‖_∞ ≤ 2^n λ`, `‖g‖₁ ≤ ‖f‖₁`,
  `b = ∑_Q b_Q` with `b_Q = 𝟙_Q (f − ⨍_Q f)` on the Calderón–Zygmund cubes `Q`, `∑_Q |Q| ≤ ‖f‖₁/λ`;
* `K ∗ f = K ∗ g + K ∗ b`, so `{‖Tf‖ > λ} ⊆ {‖Tg‖ > λ/2} ∪ Ω* ∪ ({‖Tb‖ > λ/2} ∖ Ω*)`, where
  `Ω* = ⋃_Q Q*` with `Q* = closedBall c_Q (2 n 2^j)` the enlarged cubes
  (`LittlewoodPaleySquare.enlargedSet`), `|Ω*| ≤ (2n)^n |B(0,1)| ‖f‖₁/λ`;
* good part: Chebyshev and the `L²` bound, `|{‖Tg‖ > λ/2}| ≤ 4C₂ ‖g‖₂²/λ² ≤ 4C₂ 2^n ‖f‖₁/λ`;
* bad part: by the mean-zero property `K ∗ b_Q (x) = ∫_Q (K(x − y) − K(x − c_Q)) b_Q(y) dy`
  (`conv_badPart_eq`), so by the Hörmander condition `∫_{(Q*)ᶜ} ‖K ∗ b_Q‖ ≤ C_H ‖b_Q‖₁`
  (`lintegral_compl_enlargedCube_conv_le`); since `K ∗ b = ∑_Q K ∗ b_Q`
  (`conv_sub_goodPart_eq_tsum`), `∫_{(Ω*)ᶜ} ‖K ∗ b‖ ≤ C_H ∑_Q ‖b_Q‖₁ ≤ 2 C_H ‖f‖₁`
  (`lintegral_compl_enlargedSet_conv_le`), and Chebyshev gives `|{‖Tb‖ > λ/2} ∖ Ω*| ≤ 4C_H ‖f‖₁/λ`.
-/

open MeasureTheory Metric Set CalderonZygmund ConvolutionL2 LittlewoodPaleySquare
open scoped ENNReal

noncomputable section

namespace CZKernel

variable {n : ℕ}

/-! ### Elementary facts about `K ∗ h` for bounded continuous `K` and integrable `h` -/

/-- The integrand `y ↦ K(x − y) h(y)` is integrable. -/
theorem integrable_conv_integrand_of_continuous {K h : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y => K (x - y) * h y) :=
  _root_.Library.CZKernel.integrable_conv_integrand_of_continuous hKc hK hh x

/-! ### The pieces of a bad part: the mean-zero representation -/

/-! ### The bad part outside `Ω*` -/

/-! ### Assembly -/

end CZKernel

end
