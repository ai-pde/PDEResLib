import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.EllipticOperators
import PDEResLib.Toolkit.HarmonicAnalysis.FractionalLaplacian.ConstantBounds

/-!
# Viscosity solutions for the fractional Laplacian

The operator `−(−Δ)ˢ` is elliptic of order `σ = 2s`, with ellipticity constants uniform for
`s ∈ [s₀, 1)`.

## Main results

* `fracLaplacian_eq_neg_linearNonlocal`: `−(−Δ)ˢ` is the linear operator with kernel
  `C_{d,s} |y|^{−d−2s}`.
* `exists_isNonlocalElliptic_fracLaplacian`: uniform ellipticity.
* `exists_harnack_fracLaplacian`, `exists_holder_fracLaplacian`: the Harnack inequality and the
  interior Hölder estimate for viscosity solutions of `(−Δ)ˢ u = f`, uniform for `s ∈ [s₀, 1)`.
-/

open MeasureTheory Metric Set PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `−(−Δ)ˢ` is the linear operator with kernel `C_{d,s} |y|^{−d−2s}`. -/
theorem fracLaplacian_eq_neg_linearNonlocal (s : ℝ) (v : E → ℝ) (x : E) :
    -fracLaplacian s v x =
      linearNonlocal (fun _ y ↦ fracLaplacianConst d s * nlKernel d (2 * s) y) v x := by
  rw [fracLaplacian, neg_neg, linearNonlocal, finrank_euclideanSpace_fin, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, secondDiff, nlKernel]
  ring

/-- **Uniform ellipticity of the fractional Laplacian**: for `s ∈ [s₀, 1)` the operators `−(−Δ)ˢ`
are elliptic with respect to `𝓜^±_{2s}`, with constants independent of `s`. -/
theorem exists_isNonlocalElliptic_fracLaplacian (hd : 0 < d) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧ ∀ s : ℝ, s₀ ≤ s → s < 1 → ∀ Ω : Set E,
      IsNonlocalElliptic (2 * s) lam Lam Ω fun v x ↦ -fracLaplacian s v x := by
  obtain ⟨k, K, hk, hkK, h⟩ := exists_fracLaplacianConst_bounds hd.ne' hs₀
  refine ⟨k / 2, K / 2, by positivity, by linarith, fun s hs hs1 Ω ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h s hs hs1
  simp only [fracLaplacian_eq_neg_linearNonlocal]
  refine isNonlocalElliptic_linearNonlocal hd (by linarith) (by linarith) (by positivity)
    (by linarith) (fun x _ ↦ (measurable_nlKernel _).const_mul _) (fun x _ y ↦ ?_) fun x _ y ↦ ?_
  · exact mul_le_mul_of_nonneg_right (by linarith) (nlKernel_nonneg _ y)
  · exact mul_le_mul_of_nonneg_right (by linarith) (nlKernel_nonneg _ y)

/-- The fractional Laplacian of `0` vanishes. -/
theorem fracLaplacian_zero_apply (s : ℝ) (x : E) : fracLaplacian s (0 : E → ℝ) x = 0 :=
  congrFun (fracLaplacian_const s (0 : ℝ)) x

/-- **The Harnack inequality for the fractional Laplacian**: for viscosity solutions of
`(−Δ)ˢ u = f` in `B_1` with `|f| ≤ C₀` and `u ≥ 0` on `ℝᵈ`, `sup_{B_{1/2}} u ≤ C (u(0) + C₀)`, with
a constant uniform for `s ∈ [s₀, 1)`. -/
theorem exists_harnack_fracLaplacian (hd : 0 < d) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, s₀ ≤ s → s < 1 → ∀ (f u : E → ℝ) (C₀ : ℝ), 0 ≤ C₀ →
      IsNonlocalViscSol (2 * s) (fun v x ↦ -fracLaplacian s v x) (fun x ↦ -f x) (ball 0 1) u →
      (∀ x ∈ ball (0 : E) 1, |f x| ≤ C₀) → (∀ x, 0 ≤ u x) →
      ∀ x ∈ ball (0 : E) (1 / 2), u x ≤ C * (u 0 + C₀) := by
  obtain ⟨lam, Lam, hl, hlL, hI⟩ := exists_isNonlocalElliptic_fracLaplacian hd hs₀
  obtain ⟨C, hC, h⟩ := exists_harnack_of_isNonlocalElliptic hd hl hlL
    (show 0 < 2 * s₀ by positivity)
  refine ⟨C, hC, fun s hs hs1 f u C₀ hC₀ hu hf hu0 ↦ ?_⟩
  refine h (2 * s) (by linarith) (by linarith) _ _ u C₀ hC₀ (hI s hs hs1 _) hu (fun x hx ↦ ?_) hu0
  simpa [fracLaplacian_zero_apply] using hf x hx

/-- **The interior Hölder estimate for the fractional Laplacian**: for viscosity solutions of
`(−Δ)ˢ u = f` in `B_1` with `|f| ≤ C₀` and `|u| ≤ M` on `ℝᵈ`,
`|u(x) − u(y)| ≤ C |x − y|^α (M + C₀)` on `B_{1/2}`, with `α` and `C` uniform for
`s ∈ [s₀, 1)`. -/
theorem exists_holder_fracLaplacian (hd : 0 < d) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ s : ℝ, s₀ ≤ s → s < 1 → ∀ (f u : E → ℝ) (C₀ M : ℝ), 0 ≤ C₀ →
      IsNonlocalViscSol (2 * s) (fun v x ↦ -fracLaplacian s v x) (fun x ↦ -f x) (ball 0 1) u →
      (∀ x ∈ ball (0 : E) 1, |f x| ≤ C₀) → (∀ x, |u x| ≤ M) →
      ∀ x ∈ ball (0 : E) (1 / 2), ∀ y ∈ ball (0 : E) (1 / 2),
        |u x - u y| ≤ C * dist x y ^ α * (M + C₀) := by
  obtain ⟨lam, Lam, hl, hlL, hI⟩ := exists_isNonlocalElliptic_fracLaplacian hd hs₀
  obtain ⟨α, C, hα, hC, h⟩ := exists_holder_of_isNonlocalElliptic hd hl hlL
    (show 0 < 2 * s₀ by positivity)
  refine ⟨α, C, hα, hC, fun s hs hs1 f u C₀ M hC₀ hu hf huM ↦ ?_⟩
  refine h (2 * s) (by linarith) (by linarith) _ _ u C₀ M hC₀ (hI s hs hs1 _) hu
    (fun x hx ↦ ?_) huM
  simpa [fracLaplacian_zero_apply] using hf x hx

end EllipticRegularity
