import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Elementary facts for minimum principles

Domain-independent ingredients of parabolic minimum (comparison) principles:

* `HasDerivAt.nonpos_of_pos_left`: if `f > 0` to the left of `s` and `f(s) = 0`, then
  `f'(s) ≤ 0` (the time derivative at a first touching point);
* `IsLocalMin.fderiv_fderiv_nonneg`: the **second-derivative test** — at a local minimum of a
  `C²` function `g`, `D²g(x₀)(e, e) ≥ 0` for every direction `e`;
* `sum_bilin_apply_symm_nonneg`: **`tr(A H) ≥ 0`** for a symmetric positive semidefinite `A` and
  a bilinear form `H` with `H(x, x) ≥ 0`, in the form `Σᵢ H(A bᵢ, bᵢ) ≥ 0` over an orthonormal
  basis `b` (no symmetry of `H` is needed).
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Toolkit.Calculus

/-- **The time derivative at a first touching point**: if `f(s) = 0`, `f > 0` on a left
neighbourhood of `s` and `f'(s) = d`, then `d ≤ 0`. -/
theorem HasDerivAt.nonpos_of_pos_left {f : ℝ → ℝ} {d s : ℝ} (hf : HasDerivAt f d s)
    (h0 : f s = 0) (hpos : ∀ᶠ τ in 𝓝[<] s, 0 < f τ) : d ≤ 0 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope.1 (hf.hasDerivWithinAt (s := Iio s)))
  have hset : Iio s \ {s} = Iio s := Set.sdiff_singleton_eq_self (by simp)
  rw [hset] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with τ hτ hτs
  rw [slope_def_field, h0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos hτ.le (by linarith [mem_Iio.1 hτs])

/-- **The second-derivative test**: at a local minimum `x₀` of a function `g` that is `C²` at
`x₀`, `D²g(x₀)(e, e) = ∂_e(∂_e g)(x₀) ≥ 0` for every `e`. -/
theorem IsLocalMin.fderiv_fderiv_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x₀ : E} (hg : ContDiffAt ℝ 2 g x₀) (hmin : IsLocalMin g x₀) (e : E) :
    0 ≤ fderiv ℝ (fun x ↦ fderiv ℝ g x e) x₀ e := by
  have hl (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x₀ + t • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x₀
  have hl0 : Tendsto (fun t : ℝ ↦ x₀ + t • e) (𝓝 0) (𝓝 x₀) := by
    simpa using (hl 0).continuousAt.tendsto
  set φ : ℝ → ℝ := fun t ↦ g (x₀ + t • e)
  have hφmin : IsLocalMin φ 0 := by simpa [φ, IsLocalMin, IsMinFilter] using hl0.eventually hmin
  have hφ' : deriv φ =ᶠ[𝓝 0] fun t ↦ fderiv ℝ g (x₀ + t • e) e :=
    (hl0.eventually (hg.eventually (by simp))).mono fun t ht ↦
      ((ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hD : HasFDerivAt (fun x ↦ fderiv ℝ g x e) (fderiv ℝ (fun x ↦ fderiv ℝ g x e) x₀)
      (x₀ + (0 : ℝ) • e) := by
    simpa using (((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const e)).hasFDerivAt
  have hψ : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (x₀ + t • e) e)
    (fderiv ℝ (fun x ↦ fderiv ℝ g x e) x₀ e) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun x ↦ fderiv ℝ g x e) (0 : ℝ) hD (hl 0)
  rw [← hψ.deriv, ← hφ'.deriv_eq]
  by_contra! hneg
  -- otherwise `0` is also a local maximum of `φ`, so that `φ` is constant near `0`
  have hφmax := isLocalMax_of_deriv_deriv_neg hneg hφmin.deriv_eq_zero
    (ContinuousAt.comp (by simpa using hg.continuousAt) (hl 0).continuousAt)
  have hc : φ =ᶠ[𝓝 0] fun _ ↦ φ 0 := (hφmin.and hφmax).mono fun t ht ↦ le_antisymm ht.2 ht.1
  exact hneg.ne (by simpa using hc.deriv.deriv_eq)

/-- **`tr(A H) ≥ 0`**: for a symmetric positive semidefinite `A` and a bilinear form `H` with
`H(x, x) ≥ 0`, `Σᵢ H(A bᵢ, bᵢ) ≥ 0` over any orthonormal basis `b` (diagonalize `A`:
the sum is `Σₖ λₖ H(uₖ, uₖ)` with `λₖ ≥ 0`). -/
theorem sum_bilin_apply_symm_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : E →ₗ[ℝ] E) (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApos : ∀ x, 0 ≤ ⟪A x, x⟫)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : ∀ x, 0 ≤ H x x) : 0 ≤ ∑ i, H (A (b i)) (b i) := by
  have hsym : A.IsSymmetric := hA
  -- both sums are the trace of the operator `T` with `⟪y, T x⟫ = H(A x, y)`
  let T : E →ₗ[ℝ] E := ((InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toLinearMap ∘ₗ
    H.toLinearMap) ∘ₗ A
  have hT (x y : E) : ⟪y, T x⟫ = H (A x) y := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have h := (T.trace_eq_sum_inner b).symm.trans (T.trace_eq_sum_inner (hsym.eigenvectorBasis rfl))
  simp only [hT] at h
  rw [h]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hk := hApos (hsym.eigenvectorBasis rfl k)
  rw [hsym.apply_eigenvectorBasis] at hk ⊢
  rw [RCLike.ofReal_real_eq_id, id, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (hsym.eigenvectorBasis rfl).orthonormal.1 k, one_pow, mul_one] at hk
  simpa using mul_nonneg hk (hH _)

end Toolkit.Calculus
