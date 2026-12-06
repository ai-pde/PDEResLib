import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleyKernelEstimates
import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareSublinear
import PDEResearchLib.Toolkit.MeasureTheory.Dyadic.CalderonZygmundDecomposition
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

/-!
# Weak type `(1,1)` of the smooth Littlewood–Paley square function

Let `ψ ∈ 𝓢(ℝⁿ, ℂ)`, `n ≥ 1`, generate a smooth Littlewood–Paley decomposition
(`LittlewoodPaleySquare.IsSmoothDecomposition ψ`) and `Sf = (∑_k |ψ_k ⋆ f|²)^{1/2}` the square function.
We prove the **weak type `(1,1)` estimate**

  `|{Sf > λ}| ≤ (C/λ) ‖f‖₁`   for all integrable `f` and `λ > 0`

(`IsSmoothDecomposition.weakType11`), by the Calderón–Zygmund method:

* `f = g + b` at height `λ` (`CalderonZygmund.goodPart`, `badPart`), `‖g‖_∞ ≤ 2^n λ`, `‖g‖₁ ≤ ‖f‖₁`,
  `b = ∑_Q b_Q` with `b_Q = 𝟙_Q (f − ⨍_Q f)` on the Calderón–Zygmund cubes `Q`, `∑_Q |Q| ≤ ‖f‖₁/λ`;
* `S f ≤ S g + S b` (`squareFunction_le_add`), so `{Sf > λ} ⊆ {Sg > λ/2} ∪ Ω* ∪ ({Sb > λ/2} ∖ Ω*)`, where
  `Ω* = ⋃_Q Q*` with `Q* = closedBall c_Q (2 n 2^j)` the enlarged cubes, `|Ω*| ≤ (2n)^n |B(0,1)| ‖f‖₁/λ`
  (`volume_enlargedSet_le`);
* good part: Chebyshev and the `L²` bound, `|{Sg > λ/2}| ≤ 4A ‖g‖₂²/λ² ≤ 4A 2^n ‖f‖₁/λ`;
* bad part: by the mean-zero property `P_k b_Q (x) = ∫_Q (ψ_k(x − y) − ψ_k(x − c_Q)) b_Q(y) dy`
  (`proj_badPart_eq`), so by the Hörmander condition (`exists_hormander_bound`)
  `∫_{(Q*)ᶜ} ∑_k |P_k b_Q| ≤ C_H ‖b_Q‖₁` (`lintegral_compl_enlargedCube_le`); since
  `S b ≤ ∑_k |P_k b| ≤ ∑_Q ∑_k |P_k b_Q|`, `∫_{(Ω*)ᶜ} Sb ≤ C_H ∑_Q ‖b_Q‖₁ ≤ 2 C_H ‖f‖₁`
  (`lintegral_compl_enlargedSet_squareFunction_le`), and Chebyshev gives `|{Sb > λ/2} ∖ Ω*| ≤ 4C_H ‖f‖₁/λ`.
-/

open MeasureTheory SchwartzMap Metric Set CalderonZygmund
open scoped ENNReal

noncomputable section

namespace LittlewoodPaleySquare

variable {n : ℕ}

/-! ### The pieces of a bad part: the mean-zero representation -/

/-- **Mean-zero representation**: `P_k b_Q (x) = ∫_Q (ψ_k(x − y) − ψ_k(x − c_Q)) b_Q(y) dy`. -/
theorem proj_badPart_eq (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (k : ℤ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ) (Q : DyadicCube n)
    (x : EuclideanSpace ℝ (Fin n)) :
    proj ψ k (badPart f l Q) x =
      ∫ y in Q.set, (dilatedKernel ψ k (x - y) - dilatedKernel ψ k (x - Q.corner)) *
        badPart f l Q y := by
  have hb : Integrable (badPart f l Q) := integrable_badPart hf Q
  have h1 : Integrable (fun y => dilatedKernel ψ k (x - y) * badPart f l Q y) :=
    integrable_proj_integrand ψ k hb x
  have h2 : Integrable (fun y => dilatedKernel ψ k (x - Q.corner) * badPart f l Q y) :=
    hb.const_mul _
  have h3 : ∫ y in Q.set, dilatedKernel ψ k (x - Q.corner) * badPart f l Q y = 0 := by
    rw [integral_const_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => badPart_of_notMem hy,
      integral_badPart, mul_zero]
  simp_rw [sub_mul]
  rw [integral_sub h1.integrableOn h2.integrableOn, h3, sub_zero, proj,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [badPart_of_notMem hy, mul_zero]]

/-! ### Enlarged cubes -/

/-! ### The bad part outside `Ω*` -/

/-! ### Assembly -/

end LittlewoodPaleySquare

end
