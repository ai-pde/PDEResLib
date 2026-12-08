import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.DampedHighOrderPairing
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Multipliers.Laplacian

/-! # Integer velocity estimates used in the spatial Sobolev allocation

The allocation of derivatives in Proposition 4.6 of [AMUXY12] uses the Sobolev embeddings in
velocity `H²(ℝ³_v) ⊂ L^∞` and, for the bounded Lipschitz input of the trilinear estimate,
`H³(ℝ³_v) ⊂ W^{1,∞}`. This file states them for the Bessel potential norms `H^s` of the Toolkit,
with the integer norms expressed through coordinate derivatives on Schwartz functions.

## Main results

* `enorm_velocityBessel_zero`: `‖g‖_{H⁰} = ‖g‖_{L²}`.
* `enorm_velocityBesselTwo_le`: `‖u‖_{H²} ≤ ‖u‖_{L²} + (2π)^{-2} ∑_j ‖∂_j² u‖_{L²}`.
* `exists_velocityBesselTwo_sup_le`: `|g(v)| ≤ C ‖g‖_{H²}`.
* `norm_fderiv_velocity_le`: `‖Dg(v)‖ ≤ ∑_i |∂_i g(v)|`.
* `exists_velocityBesselTwo_lipschitz`: `g` is bounded by `A` and `L`-Lipschitz with
  `L + 2A ≤ C (‖g‖_{H²} + ∑_i ‖∂_i g‖_{H²})`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap LineDeriv Laplacian RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "B[" s ", " g "]" =>
  (BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM (g : S)) :
    BesselPotentialSpace V ℂ s 2)
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "L₂" => fun (u : S) => eLpNorm (u : V → ℝ) 2 volume

/-- At index zero the Bessel and real Lebesgue norms agree: `‖g‖_{H⁰} = ‖g‖_{L²}`. -/
theorem enorm_velocityBessel_zero (g : S) : ‖B[0, g]‖ₑ = L₂ g := by
  rw [BesselPotentialSpace.enorm_ofSchwartz_zero]
  apply eLpNorm_congr_enorm_ae
  exact Filter.Eventually.of_forall fun v => by
    rw [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, ← ofReal_norm,
      Complex.norm_real, ofReal_norm]

/-- Directional derivatives commute with the inclusion of real into complex Schwartz functions. -/
private theorem lineDeriv_postcomp_ofReal (u : S) (e : V) :
    ∂_{e} (u.postcompCLM Complex.ofRealCLM) = (∂_{e} u : S).postcompCLM Complex.ofRealCLM := by
  ext v
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp v
    u.differentiable.differentiableAt.hasFDerivAt).fderiv
  exact congrArg (fun L : V →L[ℝ] ℂ => L e) hd

/-- Triangle inequality for the Laplacian: `‖Δu‖_{L²} ≤ ∑_j ‖∂_j² u‖_{L²}`. -/
private theorem eLpNorm_velocityLaplacian_le (u : S) :
    L₂ (Δ u) ≤ ∑ j : Fin 3, L₂ (∂_{b j} (∂_{b j} u)) := by
  let F (j : Fin 3) : V → ℝ := (∂_{b j} (∂_{b j} u) : S)
  have hF (j : Fin 3) : AEStronglyMeasurable (F j) (volume : Measure V) :=
    (SchwartzMap.continuous (∂_{b j} (∂_{b j} u) : S)).aestronglyMeasurable
  rw [SchwartzMap.laplacian_eq_sum b]
  have h := eLpNorm_sum_le (μ := (volume : Measure V)) (p := 2) (f := F)
    (s := Finset.univ) (fun i _ => hF i) (by norm_num)
  exact le_trans (le_of_eq (eLpNorm_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [sum_apply, Finset.sum_apply, F]))) h

/-- `‖u‖_{H²} ≤ ‖u‖_{L²} + (2π)^{-2} ‖Δu‖_{L²}`, by comparing the Fourier multipliers
`1 + 4π²|ξ|²` and `1` and `4π²|ξ|²` on the Fourier side. -/
private theorem enorm_velocityBesselTwo_le_laplacian (u : S) :
    ‖B[2, u]‖ₑ ≤ ‖B[0, u]‖ₑ +
      ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) * ‖B[0, Δ u]‖ₑ := by
  let U := B[(0 : ℝ) + 2, u]
  let Q := B[0, u]
  let D := B[0, Δ u]
  have he : (Δ (u.postcompCLM Complex.ofRealCLM)) = (Δ u).postcompCLM Complex.ofRealCLM := by
    ext v
    rw [SchwartzMap.laplacian_eq_sum b, SchwartzMap.laplacian_eq_sum b]
    simp only [SchwartzMap.postcompCLM_apply, sum_apply,
      lineDeriv_postcomp_ofReal, Complex.ofRealCLM_apply, Complex.ofReal_sum]
  have hQ : Q.toDistribution = U.toDistribution := by
    simp only [Q, U, BesselPotentialSpace.toDistribution_ofSchwartz]
  have hD : D.toDistribution = Δ U.toDistribution := by
    rw [← BesselPotentialSpace.toDistribution_laplacian (h := le_rfl),
      BesselPotentialSpace.laplacian_ofSchwartz]
    change _ = (BesselPotentialSpace.ofSchwartz _ : BesselPotentialSpace V ℂ 0 2).toDistribution
    rw [he]
  have hu := ENNReal.ofReal_le_ofReal (BesselPotentialSpace.norm_le_norm_add_norm_laplacian hQ hD)
  rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_norm, ofReal_norm, ofReal_norm] at hu
  exact le_of_eq_of_le
    (congrArg (fun r : ℝ => ‖B[r, u]‖ₑ) (zero_add (2 : ℝ))).symm hu

/-- The ordinary two-derivative norm is controlled by the field and
the coordinate second derivatives on the velocity core:
`‖u‖_{H²} ≤ ‖u‖_{L²} + (2π)^{-2} ∑_j ‖∂_j² u‖_{L²}`. -/
theorem enorm_velocityBesselTwo_le (u : S) :
    ‖B[2, u]‖ₑ ≤ L₂ u + ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
      ∑ j : Fin 3, L₂ (∂_{b j} (∂_{b j} u)) := by
  refine (enorm_velocityBesselTwo_le_laplacian u).trans ?_
  simp only [enorm_velocityBessel_zero]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (eLpNorm_velocityLaplacian_le u))

/-- The two-derivative velocity Sobolev norm controls pointwise values
and the essential supremum: `|g(v)| ≤ C ‖g‖_{H²}` since `2 > 3/2`. -/
theorem exists_velocityBesselTwo_sup_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S, ∀ v : V, ‖g v‖ₑ ≤ C * ‖B[2, g]‖ₑ := by
  let C := sobolevEmbeddingConst V 2
  have hdim : (Module.finrank ℝ V : ℝ) < 2 * (2 : ℝ) := by
    norm_num [Vel, finrank_euclideanSpace]
  refine ⟨C, (sobolevEmbeddingConst_lt_top hdim).ne, fun g v => ?_⟩
  have h := BesselPotentialSpace.enorm_apply_le_enorm_ofSchwartz (s := 2)
    (g.postcompCLM Complex.ofRealCLM) v
  rwa [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, ← ofReal_norm,
    Complex.norm_real, ofReal_norm] at h

/-- Coordinate first derivatives bound the velocity gradient norm. -/
theorem norm_fderiv_velocity_le (u : S) (v : V) :
    ‖fderiv ℝ u v‖ ≤ ∑ i : Fin 3, ‖(∂_{b i} u) v‖ := by
  let D := fderiv ℝ u v
  let C := ∑ i : Fin 3, ‖(∂_{b i} u) v‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  apply (ContinuousLinearMap.opNorm_le_iff hC).2
  intro w
  let ob : OrthonormalBasis (Fin 3) ℝ V := b
  have hw : w = ∑ i : Fin 3, ⟪b i, w⟫ • b i := by
    simpa only [ob, OrthonormalBasis.repr_apply_apply] using (ob.sum_repr w).symm
  calc
    ‖D w‖ = ‖∑ i : Fin 3, ⟪b i, w⟫ • D (b i)‖ := by
      conv_lhs => rw [hw, map_sum]; simp only [map_smul]
    _ ≤ ∑ i : Fin 3, ‖⟪b i, w⟫ • D (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ‖(∂_{b i} u) v‖ * ‖w‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, SchwartzMap.lineDerivOp_apply_eq_fderiv, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (b i) w) (norm_nonneg _)).trans_eq
        (by rw [show ‖b i‖ = 1 from ob.norm_eq_one i, one_mul]; exact mul_comm _ _)
    _ = C * ‖w‖ := by rw [Finset.sum_mul]

/-- A velocity Lipschitz bound costs one derivative on top of the
velocity Sobolev embedding: `g` is bounded by some `A` and `L`-Lipschitz, with
`L + 2A ≤ C (‖g‖_{H²} + ∑_i ‖∂_i g‖_{H²})`. -/
theorem exists_velocityBesselTwo_lipschitz :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S, ∃ A : ℝ, 0 ≤ A ∧ ∃ L : ℝ≥0,
      (∀ v, |g v| ≤ A) ∧ LipschitzWith L g ∧
      ENNReal.ofReal ((L : ℝ) + 2 * A) ≤
        C * (‖B[2, g]‖ₑ + ∑ i : Fin 3, ‖B[2, ∂_{b i} g]‖ₑ) := by
  obtain ⟨C, hC, h⟩ := exists_velocityBesselTwo_sup_le
  refine ⟨2 * C, by finiteness, fun g => ?_⟩
  let A := (C * ‖B[2, g]‖ₑ).toReal
  let W := ∑ i : Fin 3, (C * ‖B[2, ∂_{b i} g]‖ₑ).toReal
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  let L : ℝ≥0 := ⟨W, hW⟩
  have hSup (u : S) (v : V) : ‖u v‖ ≤ (C * ‖B[2, u]‖ₑ).toReal := by
    have hz := ENNReal.toReal_mono (by finiteness) (h u v)
    simpa only [toReal_enorm] using hz
  refine ⟨A, ENNReal.toReal_nonneg, L, ?_, ?_, ?_⟩
  · intro v
    simpa only [Real.norm_eq_abs] using hSup g v
  · apply lipschitzWith_of_nnnorm_fderiv_le g.differentiable
    intro v
    change ‖fderiv ℝ g v‖ ≤ W
    exact (norm_fderiv_velocity_le g v).trans (Finset.sum_le_sum fun _ _ => hSup _ v)
  · change ENNReal.ofReal (W + 2 * A) ≤ _
    unfold W A
    rw [ENNReal.ofReal_add hW (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal (by finiteness)]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    have hT (i : Fin 3) : ENNReal.ofReal (C * ‖B[2, ∂_{b i} g]‖ₑ).toReal =
        C * ‖B[2, ∂_{b i} g]‖ₑ := ENNReal.ofReal_toReal (by finiteness)
    simp only [hT, ← Finset.mul_sum, ENNReal.ofReal_ofNat]
    rw [mul_assoc 2 C, add_comm]
    simp only [mul_add]
    apply add_le_add le_rfl
    exact le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)

end KineticTheory.Boltzmann.AMUXY.JFA
