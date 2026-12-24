import PDEResLib.ConvexIntegration.Diffeo.Integral
import PDEResLib.ConvexIntegration.Operators.ImprovedHolder
import PDEResLib.ConvexIntegration.Operators.FastOscillation

/-!
# Fast oscillations composed with a volume-preserving diffeomorphism

The `Φ`-versions of the two oscillation estimates of the library, for `Φ : SDiff ι` with inverse
`Ψ`, a slowly varying `f` and a fast oscillation `g(n ·)`, `n ∈ ℕ`:

* `SDiff.eLpNorm_mul_comp_nsmul_le` — the **improved Hölder inequality** (30) of
  Modena–Székelyhidi (2019):
  `‖f · g(n Φ)‖_{L^p} ≤ ‖f‖_{L^p} ‖g‖_{L^p} + (2p ‖f‖_∞^{p−1} ‖Df‖_∞ ‖DΨ‖_∞ / n)^{1/p} ‖g‖_{L^p}`;
* `SDiff.abs_integral_mul_comp_nsmul_le` — the **mean-value estimate** (37):
  `|∫ f · g(n Φ)| ≤ (2 ‖Df‖_∞ ‖DΨ‖_∞ / n) ‖g‖_{L¹}` for `∫ g = 0`.

Both are reduced, exactly as in the paper, to the `Φ = id` statements
`Torus.eLpNorm_mul_nsmul_le` (`Operators/ImprovedHolder.lean`) and
`Torus.abs_integral_mul_nsmul_le_of_integral_eq_zero` (`Operators/FastOscillation.lean`) by the
change of variables `y = Φ(x)` (`Diffeo/Integral.lean`), which turns `f · g(nΦ)` into
`(f ∘ Ψ) · g(n ·)`; the factor `‖DΨ‖_∞` bounds the Lipschitz constant of `f ∘ Ψ`. (The paper
further bounds `‖DΨ‖_∞ = ‖(DΦ)⁻¹‖_∞ ≤ C ‖DΦ‖_∞^{d−1}` by Lemma 3.1; for flow maps both norms are
controlled directly.) With `Φ = SDiff.refl ι` one recovers the library statements.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Torus

namespace SDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : SDiff ι)

/-- **Improved Hölder inequality with a diffeomorphism** (estimate (30)). -/
theorem eLpNorm_mul_comp_nsmul_le {f g : (ι → ℝ) → ℝ} (hf : IsPeriodic f) (hfc : ContDiff ℝ 1 f)
    (hg : IsPeriodic g) (hgc : Continuous g) {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : n ≠ 0) :
    eLpNorm (fun x => f x * g ((n : ℝ) • Φ x)) (ENNReal.ofReal p) (vol ι)
      ≤ eLpNorm f (ENNReal.ofReal p) (vol ι) * eLpNorm g (ENNReal.ofReal p) (vol ι)
        + ENNReal.ofReal (2 * (p * supNorm f ^ (p - 1) * (supNorm (fderiv ℝ f) * Φ.normDinv)) / n)
          ^ (1 / p) * eLpNorm g (ENNReal.ofReal p) (vol ι) := by
  set ft : (ι → ℝ) → ℝ := fun y => f (Φ.invFun y) with hft
  have hftp : IsPeriodic ft := Φ.symm.isPeriodic_comp hf
  have hftc : ContDiff ℝ 1 ft := hfc.comp (Φ.contDiff_invFun.of_le (by exact_mod_cast le_top))
  -- the change of variables `y = Φ x`
  have e : eLpNorm (fun x => f x * g ((n : ℝ) • Φ x)) (ENNReal.ofReal p) (vol ι)
      = eLpNorm (fun y => ft y * g ((n : ℝ) • y)) (ENNReal.ofReal p) (vol ι) := by
    have h := Φ.eLpNorm_comp_of_continuous (f := fun y => ft y * g ((n : ℝ) • y))
      (hftp.mul (hg.nsmul n)) (hftc.continuous.mul (hgc.comp (continuous_const_smul (n : ℝ))))
      (ENNReal.ofReal_ne_top (r := p))
    simpa [hft] using h
  have hnorm : eLpNorm ft (ENNReal.ofReal p) (vol ι) = eLpNorm f (ENNReal.ofReal p) (vol ι) :=
    Φ.symm.eLpNorm_comp_of_continuous hf hfc.continuous ENNReal.ofReal_ne_top
  have hsup : supNorm ft = supNorm f := Φ.symm.supNorm_comp f
  have hD : supNorm (fderiv ℝ ft) ≤ supNorm (fderiv ℝ f) * Φ.normDinv :=
    Φ.symm.supNorm_fderiv_comp_le hf hfc
  rw [e]
  refine (eLpNorm_mul_nsmul_le hftp hftc hg hgc hp hn).trans ?_
  rw [hnorm, hsup]
  have hp0 : 0 ≤ p := by linarith
  have hM : 0 ≤ supNorm f ^ (p - 1) := Real.rpow_nonneg (supNorm_nonneg f) _
  gcongr

/-- **Mean value of a fast oscillation composed with a diffeomorphism** (estimate (37)). -/
theorem abs_integral_mul_comp_nsmul_le {f g : (ι → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfc : ContDiff ℝ 1 f) (hg : IsPeriodic g) (hgc : Continuous g)
    (hg0 : ∫ x, g x ∂(vol ι) = 0) {n : ℕ} (hn : n ≠ 0) :
    |∫ x, f x * g ((n : ℝ) • Φ x) ∂(vol ι)|
      ≤ 2 * (supNorm (fderiv ℝ f) * Φ.normDinv) / n * ∫ x, |g x| ∂(vol ι) := by
  set ft : (ι → ℝ) → ℝ := fun y => f (Φ.invFun y) with hft
  have hftp : IsPeriodic ft := Φ.symm.isPeriodic_comp hf
  have hftc : ContDiff ℝ 1 ft := hfc.comp (Φ.contDiff_invFun.of_le (by exact_mod_cast le_top))
  have e : ∫ x, f x * g ((n : ℝ) • Φ x) ∂(vol ι) = ∫ y, ft y * g ((n : ℝ) • y) ∂(vol ι) :=
    Φ.integral_mul_comp hf (hg.nsmul n)
  have hD : supNorm (fderiv ℝ ft) ≤ supNorm (fderiv ℝ f) * Φ.normDinv :=
    Φ.symm.supNorm_fderiv_comp_le hf hfc
  have hL0 : 0 ≤ supNorm (fderiv ℝ f) * Φ.normDinv :=
    mul_nonneg (supNorm_nonneg _) Φ.normDinv_nonneg
  have hL : ∀ x y, |ft x - ft y| ≤ supNorm (fderiv ℝ f) * Φ.normDinv * ‖x - y‖ := fun x y =>
    (hftp.abs_sub_le_supNorm_fderiv_mul hftc x y).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  rw [e]
  exact abs_integral_mul_nsmul_le_of_integral_eq_zero hftc.continuous hL0 hL hg hgc hg0 hn

end SDiff

end Torus
