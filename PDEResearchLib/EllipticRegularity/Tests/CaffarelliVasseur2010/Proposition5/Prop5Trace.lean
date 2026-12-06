import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Extension.Harmonic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.SobolevInequality
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Basic

/-!
# Proposition 5, step (b): trace + Sobolev for `C¹_c` functions on `ℝᴺ⁺¹`

For `N ≥ 2` and a compactly supported `C¹` function `V` on `ℝᴺ⁺¹`,

  `‖V(·, 0)‖²_{L^{2N/(N−1)}(ℝᴺ)} ≤ C ∫_{z>0} |∇V|²`   (`eLpNorm_trace_sq_le`).

Chain, for the trace `g = V(·, 0)`: the fractional Sobolev inequality `Ḣ^{1/2} ⊂ L^{2N/(N−1)}` in
Gagliardo form (`PDEResLib.eLpNorm_le_fracSobolevConst_mul_fracDiffENorm`), the Fourier formula
for the Gagliardo seminorm (`PDEResLib.fracDiffENorm_two_sq_eq`, applied to the complexification
of `g`), and the trace inequality `2π ‖g‖²_{Ḣ^{1/2}} ≤ ∫_{z>0} |∇V|²`
(`PDEResLib.homogeneousSobolevENorm_trace_sq_le`).
-/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap

open PDEResLib.Laplace (upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

/-- The trace–Sobolev exponent `2N/(N−1)`. -/
def traceExp (N : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2 * N / (N - 1))

/-- **Trace + Sobolev**: `‖V(·, 0)‖²_{L^{2N/(N−1)}} ≤ C ∫_{z>0} |∇V|²` for `V ∈ C¹_c(ℝᴺ⁺¹)`,
`N ≥ 2`. -/
theorem eLpNorm_trace_sq_le {N : ℕ} (hN : 2 ≤ N) : ∃ C : ℝ, 0 < C ∧
    ∀ V : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) → ℝ, ContDiff ℝ 1 V → HasCompactSupport V →
      eLpNorm (fun x => V (WithLp.toLp 2 (x, 0))) (traceExp N) volume ^ 2 ≤
        ENNReal.ofReal C *
          ∫⁻ p in upperHalfSpace (EuclideanSpace ℝ (Fin N)), ‖fderiv ℝ V p‖ₑ ^ 2 := by
  have hd : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set S : ℝ≥0 := fracSobolevConst (volume : Measure (EuclideanSpace ℝ (Fin N))) (1 / 2) 2
  set c := fracFourierConst N (1 / 2)
  have hc : c ≠ ⊤ := (fracFourierConst_lt_top N (σ := 1 / 2) (by norm_num) (by norm_num)).ne
  have hexp : (fracSobolevConjugate (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) (1 / 2) 2 :
      ℝ≥0∞) = traceExp N := by
    rw [coe_fracSobolevConjugate_eq_ofReal, finrank_euclideanSpace_fin, traceExp,
      NNReal.coe_ofNat]
    congr 1; ring
  refine ⟨(S : ℝ) ^ 2 * c.toReal / (2 * Real.pi) + 1, by positivity, fun V hV hVc => ?_⟩
  set g : EuclideanSpace ℝ (Fin N) → ℝ := fun x => V (WithLp.toLp 2 (x, 0))
  have hg : MemLp g 2 volume := memLp_slice hV.continuous hVc 0 2
  -- the fractional Sobolev inequality for `g`, with the seminorm of its complexification
  have h2 := eLpNorm_le_fracSobolevConst_mul_fracDiffENorm (μ := volume) (p := 2) (s := 1 / 2)
    one_le_two (by norm_num) (by rw [finrank_euclideanSpace_fin]; norm_num; linarith) hg
  rw [hexp, ENNReal.coe_ofNat, fracDiffENorm_congr_norm (g := fun x => (g x : ℂ))
    fun x y => by rw [← Complex.ofReal_sub, Complex.norm_real]] at h2
  -- the Fourier formula and the trace inequality
  have h3 := fracDiffENorm_two_sq_eq (hg.ofReal (K := ℂ)) (1 / 2)
  rw [finrank_euclideanSpace_fin] at h3
  have h4 := homogeneousSobolevENorm_trace_sq_le hV hVc hg
  set H := homogeneousSobolevENorm (1 / 2)
    ((hg.ofReal (K := ℂ)).toLp (fun x => (g x : ℂ)) : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) ^ 2
  set I := ∫⁻ p in upperHalfSpace (EuclideanSpace ℝ (Fin N)), ‖fderiv ℝ V p‖ₑ ^ 2
  have h2π : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by simp [Real.pi_pos]
  have hH : H ≤ I / ENNReal.ofReal (2 * Real.pi) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl h2π) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h4
  calc eLpNorm g (traceExp N) volume ^ 2
      ≤ ((S : ℝ≥0∞) * fracDiffENorm volume Set.univ 2 (1 / 2) (fun x => (g x : ℂ))) ^ 2 := by
        gcongr
    _ = ENNReal.ofReal ((S : ℝ) ^ 2) * c * H := by
        rw [mul_pow]
        erw [h3]
        rw [← mul_assoc, ENNReal.ofReal_pow S.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        rfl
    _ ≤ ENNReal.ofReal ((S : ℝ) ^ 2) * c * (I / ENNReal.ofReal (2 * Real.pi)) := by gcongr
    _ = ENNReal.ofReal ((S : ℝ) ^ 2 * c.toReal / (2 * Real.pi)) * I := by
        rw [ENNReal.ofReal_div_of_pos Real.two_pi_pos, ENNReal.ofReal_mul (sq_nonneg _),
          ENNReal.ofReal_toReal hc, div_eq_mul_inv, div_eq_mul_inv]
        ring
    _ ≤ _ := by gcongr; linarith

end CaffarelliVasseur2010
