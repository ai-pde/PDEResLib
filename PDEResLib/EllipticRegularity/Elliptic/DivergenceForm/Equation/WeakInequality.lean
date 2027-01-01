import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.ZeroTrace
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero

/-!
# Testing a weak inequality with Sobolev functions

The weak formulation of `−∇·(A ∇u) + b·∇u ≤ f − ∇·F` is stated for smooth test functions. Here it is
extended to the test functions `ψ w`, where `w ≥ 0` is in `H¹(Ω)` and `ψ ≥ 0` is smooth with compact
support in `Ω`.

## Main results

* `IsWeakSubsolution.integral_le_smul_of_embedding`: the weak inequality tested with `ψ w`, with the
  differential of `ψ w` written out as `ψ Dw + w Dψ`.
* `IsWeakSubsolution.integral_le_smul`: the case of square integrable data.

## Implementation notes

The data `F` is square integrable and `f ∈ L^q(Ω)`, where `W₀^{1,2}(Ω)` embeds in the dual space of
`L^q(Ω)`. The product `ψ w` is in `H¹₀(Ω)`, and the result is the weak inequality for nonnegative
test functions in `H¹₀(Ω)`, `IsWeakSubsolution.integral_le_of_memWkpZero`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace Filter Set
open scoped Distributions ENNReal NNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E} {f : E → ℝ}
  {F : E → E} {u w ψ : E → ℝ} {lam Lam B : ℝ}

/-- **Testing a weak subsolution with `ψ w`**, where `w ≥ 0` is in `H¹(Ω)` and `ψ ≥ 0` is smooth
with compact support in `Ω`, for data `f ∈ L^q(Ω)` such that `W₀^{1,2}(Ω)` embeds in the dual space
`L^r(Ω)`. The differential of `ψ w` is `ψ Dw + w Dψ`. -/
theorem IsWeakSubsolution.integral_le_smul_of_embedding {r q : ℝ≥0∞} [ENNReal.HolderTriple r q 1]
    {S : ℝ≥0} (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v r (volume.restrict Ω) ≤
      S * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω)))
    (h : IsWeakSubsolution Ω A b f F u)
    (hA : IsEllipticCoeff Ω lam Lam A) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hf : MemLp f q (volume.restrict Ω))
    (hF : MemLp F 2 (volume.restrict Ω)) (hw : MemWkp volume Ω 2 1 w) (hw0 : ∀ x, 0 ≤ w x)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hψ0 : ∀ x, 0 ≤ ψ x) :
    ∫ x in Ω, ((ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x) (A x (weakGrad Ω u x)) +
        weakFDeriv volume Ω u x (b x) * (ψ x * w x)) ≤
      ∫ x in Ω, (f x * (ψ x * w x) +
        (ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x) (F x)) := by
  have hψ1 : ContDiffOn ℝ 1 ψ Ω := (hψ.of_le (by simp)).contDiffOn
  have hle := h.integral_le_of_memWkpZero hS hA hb hB hf hF
    (hw.memWkpZero_contDiffOn_smul one_le_two ENNReal.ofNat_ne_top (by exact_mod_cast hψ1) hψc hψΩ)
    (.of_forall fun x ↦ mul_nonneg (hψ0 x) (hw0 x))
  have hD : weakFDeriv volume Ω (fun x ↦ ψ x • w x) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x := by
    filter_upwards [(hw.hasWeakFDeriv_weakFDeriv le_rfl).weakFDeriv_smul_of_contDiffOn hψ1]
      with x hx
    rw [hx]
    ext y
    simp [mul_comm]
  refine (le_of_eq ?_).trans (hle.trans (le_of_eq ?_))
  · exact integral_congr_ae (hD.mono fun x hx ↦ by
      beta_reduce
      rw [hx, smul_eq_mul, mul_comm (ψ x * w x)])
  · exact integral_congr_ae (hD.mono fun x hx ↦ by
      beta_reduce
      rw [hx, smul_eq_mul, mul_comm (ψ x * w x), add_comm])

/-- **Testing a weak subsolution with `ψ w`**, for square integrable data. -/
theorem IsWeakSubsolution.integral_le_smul (h : IsWeakSubsolution Ω A b f F u)
    (hA : IsEllipticCoeff Ω lam Lam A) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hf : MemLp f 2 (volume.restrict Ω))
    (hF : MemLp F 2 (volume.restrict Ω)) (hw : MemWkp volume Ω 2 1 w) (hw0 : ∀ x, 0 ≤ w x)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hψ0 : ∀ x, 0 ≤ ψ x) :
    ∫ x in Ω, ((ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x) (A x (weakGrad Ω u x)) +
        weakFDeriv volume Ω u x (b x) * (ψ x * w x)) ≤
      ∫ x in Ω, (f x * (ψ x * w x) +
        (ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x) (F x)) :=
  h.integral_le_smul_of_embedding (r := 2) (q := 2) (S := 1) (fun v _ ↦ by simp) hA
    hb hB hf hF hw hw0 hψ hψc hψΩ hψ0

end EllipticRegularity
