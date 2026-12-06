import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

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
    0 ≤ fderiv ℝ (fun x => fderiv ℝ g x e) x₀ e := by
  by_contra hneg
  push Not at hneg
  set a := fderiv ℝ (fun x => fderiv ℝ g x e) x₀ e with ha
  -- `g` is differentiable near `x₀` and `x ↦ ∂_e g(x)` is differentiable at `x₀`
  have hg1 : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 g x := hg.eventually (by simp)
  have hdiff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ g x :=
    hg1.mono fun x hx => hx.differentiableAt (by norm_num)
  have hD : DifferentiableAt ℝ (fun x => fderiv ℝ g x e) x₀ := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) x₀ := hg.fderiv_right (by norm_num)
    exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const e)
  -- the line `t ↦ x₀ + t e`
  have hline : Tendsto (fun t : ℝ => x₀ + t • e) (𝓝 0) (𝓝 x₀) := by
    have : Continuous fun t : ℝ => x₀ + t • e := continuous_const.add
      (continuous_id.smul continuous_const)
    simpa using this.tendsto 0
  set ψ : ℝ → ℝ := fun t => fderiv ℝ g (x₀ + t • e) e with hψ
  have hψ0 : ψ 0 = 0 := by
    simp only [hψ, zero_smul, add_zero, hmin.fderiv_eq_zero, zero_apply]
  have hψd : HasDerivAt ψ a 0 := by
    have hl : HasDerivAt (fun t : ℝ => x₀ + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x₀
    have hD' : HasFDerivAt (fun x => fderiv ℝ g x e)
        (fderiv ℝ (fun x => fderiv ℝ g x e) x₀) (x₀ + (0 : ℝ) • e) := by
      simpa using hD.hasFDerivAt
    have h := hD'.comp_hasDerivAt (0 : ℝ) hl
    simpa [hψ, ha, Function.comp_def] using h
  -- `ψ < 0` on a right neighbourhood of `0`
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 (hψd.hasDerivWithinAt (s := Ioi 0))
  have hset : Ioi (0 : ℝ) \ {0} = Ioi 0 := Set.sdiff_singleton_eq_self (by simp)
  rw [hset] at hslope
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ t < 0 := by
    filter_upwards [hslope.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field, hψ0, sub_zero, sub_zero] at ht
    have ht0' : 0 < t := ht0
    exact (div_neg_iff.1 ht).resolve_left (fun h => absurd h.2 (not_lt.2 ht0'.le)) |>.1
  -- choose `δ > 0` with `ψ < 0` on `(0, δ]`, `g` differentiable and `≥ g(x₀)` near the segment
  have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (x₀ + t • e) ∧ g x₀ ≤ g (x₀ + t • e) :=
    (hline.eventually hdiff).and (hline.eventually hmin)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 hev2
  obtain ⟨δ', hδ', hδ's⟩ : ∃ δ' > 0, ∀ t ∈ Ioo 0 δ', ψ t < 0 := by
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨ε, hε, fun t ht => hεs ⟨?_, ht.1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  set t₁ := min (δ / 2) (δ' / 2) with ht₁
  have ht₁0 : 0 < t₁ := lt_min (by linarith) (by linarith)
  have hball : ∀ t ∈ Icc 0 t₁, dist t 0 < δ := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2, min_le_left (δ / 2) (δ' / 2)]
  -- `φ(t) = g(x₀ + t e)` is strictly decreasing on `[0, t₁]`
  set φ : ℝ → ℝ := fun t => g (x₀ + t • e) with hφ
  have hφd : ∀ t ∈ Icc 0 t₁, HasDerivAt φ (ψ t) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => x₀ + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x₀
    have h := ((hδs t (hball t ht)).1.hasFDerivAt).comp_hasDerivAt t hl
    exact h
  have hanti : StrictAntiOn φ (Icc 0 t₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t₁)
      (fun t ht => (hφd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hφd t ⟨ht.1.le, ht.2.le⟩).deriv]
    exact hδ's t ⟨ht.1, lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (by linarith))⟩
  have h1 := hanti ⟨le_rfl, ht₁0.le⟩ ⟨ht₁0.le, le_rfl⟩ ht₁0
  have h2 := (hδs t₁ (hball t₁ ⟨ht₁0.le, le_rfl⟩)).2
  simp only [hφ, zero_smul, add_zero] at h1
  linarith

/-- **`tr(A H) ≥ 0`**: for a symmetric positive semidefinite `A` and a bilinear form `H` with
`H(x, x) ≥ 0`, `Σᵢ H(A bᵢ, bᵢ) ≥ 0` over any orthonormal basis `b` (diagonalize `A`:
the sum is `Σₖ λₖ H(uₖ, uₖ)` with `λₖ ≥ 0`). -/
theorem sum_bilin_apply_symm_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : E →ₗ[ℝ] E) (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApos : ∀ x, 0 ≤ ⟪A x, x⟫)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : ∀ x, 0 ≤ H x x) : 0 ≤ ∑ i, H (A (b i)) (b i) := by
  have hsym : A.IsSymmetric := hA
  set n := Module.finrank ℝ E
  set u := hsym.eigenvectorBasis (rfl : Module.finrank ℝ E = n) with hu
  set lam := hsym.eigenvalues (rfl : Module.finrank ℝ E = n) with hlam
  have hAu : ∀ k, A (u k) = lam k • u k := fun k => by
    have h := hsym.apply_eigenvectorBasis (rfl : Module.finrank ℝ E = n) k
    rw [h, RCLike.ofReal_real_eq_id, id]
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => by
    have h := hApos (u k)
    rw [hAu, real_inner_smul_left, real_inner_self_eq_norm_sq, u.orthonormal.1 k] at h
    simpa using h
  -- `A bᵢ = Σₖ λₖ ⟪uₖ, bᵢ⟫ uₖ`
  have hAb : ∀ i, A (b i) = ∑ k, (lam k * ⟪u k, b i⟫) • u k := by
    intro i
    conv_lhs => rw [← u.sum_repr' (b i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hAu, smul_smul, mul_comm]
  have e : ∑ i, H (A (b i)) (b i) = ∑ k, lam k * H (u k) (u k) := by
    simp_rw [hAb, map_sum, sum_apply, map_smul,
      smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ∑ i, ⟪u k, b i⟫ • b i = u k := by
      conv_rhs => rw [← b.sum_repr' (u k)]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
    calc ∑ i, lam k * ⟪u k, b i⟫ * H (u k) (b i)
        = lam k * H (u k) (∑ i, ⟪u k, b i⟫ • b i) := by
          rw [map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
      _ = lam k * H (u k) (u k) := by rw [hk]
  rw [e]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hlam0 k) (hH _)

end Toolkit.Calculus
