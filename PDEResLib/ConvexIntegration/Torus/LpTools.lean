import PDEResLib.ConvexIntegration.Torus.LpReal
import PDEResLib.ConvexIntegration.Torus.Calculus
import PDEResLib.ConvexIntegration.Torus.SmoothNorms

/-!
# Elementary `L^p` tools on the torus

Small facts about `eLpNorm` on `𝕋^ι` used throughout the estimates of convex-integration schemes:
`L¹` norms as integrals, componentwise and finite-sum bounds, the triangle inequality for finite sums
in real form, and arithmetic of `ENNReal.ofReal` and real powers.

(Collected from the estimate files of both formalized papers of Modena–Székelyhidi.)
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Torus

variable {ι : Type*} [Fintype ι]

/-- If `f` is continuous, then the $L^1$ seminorm of `f` for `vol ι` equals the nonnegative
extended-real value of `(∫ x, |f x| ∂vol ι)`. -/
theorem eLpNorm_one_eq {f : (ι → ℝ) → ℝ} (hc : Continuous f) :
    eLpNorm f 1 (vol ι) = ENNReal.ofReal (∫ x, |f x| ∂vol ι) := by
  have := eLpNorm_ofReal_eq hc (p := 1) le_rfl
  simpa using this

/-- A component is bounded by the (sup-)norm: `‖Fⱼ‖_{L^p} ≤ ‖F‖_{L^p}`. -/
theorem eLpNorm_apply_le {δ : Type*} [Fintype δ] (F : (ι → ℝ) → δ → ℝ) (j : δ) (p : ℝ≥0∞) :
    PDEResLib.eLpNormWithoutMeasurability (fun x => F x j) p (vol ι) ≤
      PDEResLib.eLpNormWithoutMeasurability F p (vol ι) :=
  PDEResLib.eLpNormWithoutMeasurability_mono_eNorm_ae (Eventually.of_forall fun x =>
    eNorm_le_iff_norm_le.mpr (norm_le_pi_norm (F x) j))

/-- The component bound using the Mathlib seminorm on a.e. strongly measurable vector fields. -/
theorem eLpNorm_apply_le_of_aestronglyMeasurable {δ : Type*} [Fintype δ]
    {F : (ι → ℝ) → δ → ℝ} (hF : AEStronglyMeasurable F (vol ι)) (j : δ) (p : ℝ≥0∞) :
    eLpNorm (fun x => F x j) p (vol ι) ≤ eLpNorm F p (vol ι) :=
  eLpNorm_mono ((continuous_apply j).comp_aestronglyMeasurable hF)
    (fun x => norm_le_pi_norm (F x) j)

/-- `‖F‖_{L^p} ≤ Σᵢ ‖Fᵢ‖_{L^p}` for a continuous vector field (sup norm on `δ → ℝ`). -/
theorem eLpNorm_le_sum_eLpNorm_apply {δ : Type*} [Fintype δ] {F : (ι → ℝ) → δ → ℝ}
    (hF : Continuous F) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm F p (vol ι) ≤ ∑ i, eLpNorm (fun x => F x i) p (vol ι) := by
  have h1 : ∀ x, ‖F x‖ ≤ ∑ i, ‖F x i‖ := fun x =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).2 fun i =>
      Finset.single_le_sum (f := fun i => ‖F x i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  calc eLpNorm F p (vol ι) ≤ eLpNorm (fun x => ∑ i, ‖F x i‖) p (vol ι) :=
        eLpNorm_mono_ae hF.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
          exact h1 x)
    _ = eLpNorm (∑ i, fun x => ‖F x i‖) p (vol ι) := by
        congr 1; funext x; simp [Finset.sum_apply]
    _ ≤ ∑ i, eLpNorm (fun x => ‖F x i‖) p (vol ι) :=
        eLpNorm_sum_le hp
    _ = ∑ i, eLpNorm (fun x => F x i) p (vol ι) := by
          exact Finset.sum_congr rfl fun j _ =>
            eLpNorm_norm _ ((continuous_apply j).comp hF).aestronglyMeasurable

/-- The partial derivative of a vector field is computed componentwise. -/
theorem pd_apply_coord [DecidableEq ι] {δ : Type*} [Fintype δ] {v : (ι → ℝ) → δ → ℝ}
    (hv : Differentiable ℝ v) (i : ι) (k : δ) (x : ι → ℝ) :
    pd i v x k = pd i (fun y => v y k) x := by
  simp only [pd_apply]
  have hd : ∀ k, DifferentiableAt ℝ (fun y => v y k) x := fun k =>
    ((ContinuousLinearMap.proj k : (δ → ℝ) →L[ℝ] ℝ).differentiable.comp hv) x
  have h := fderiv_pi (𝕜 := ℝ) (φ := fun k y => v y k) (x := x) hd
  rw [h, ContinuousLinearMap.pi_apply]

/-- `(ofReal C)^(1/p)` for `C ≥ 0` as the `ofReal` of a real power. -/
theorem ofReal_rpow_one_div {C p : ℝ} (hC : 0 ≤ C) (hp : 0 < p) :
    ENNReal.ofReal C ^ (1 / p) = ENNReal.ofReal (C ^ (1 / p)) :=
  ENNReal.ofReal_rpow_of_nonneg hC (by positivity)

/-- `μ^b (μ⁻¹ X)^s = μ^(b − s) X^s`. -/
theorem rpow_mul_inv_mul_rpow {μ X b s : ℝ} (hμ : 0 < μ) (hX : 0 ≤ X) :
    μ ^ b * (μ⁻¹ * X) ^ s = μ ^ (b - s) * X ^ s := by
  rw [Real.mul_rpow (inv_nonneg.2 hμ.le) hX, Real.inv_rpow hμ.le, Real.rpow_sub hμ, div_eq_mul_inv]
  ring

/-- `‖Σⱼ Fⱼ‖_{L^p} ≤ Σⱼ ‖Fⱼ‖_{L^p}` for continuous `Fⱼ` (lambda form). -/
theorem eLpNorm_fun_sum_le {δ : Type*} (s : Finset δ) {F : δ → (ι → ℝ) → ℝ}
    (hF : ∀ j ∈ s, Continuous (F j)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑ j ∈ s, F j x) p (vol ι) ≤ ∑ j ∈ s, eLpNorm (F j) p (vol ι) := by
  have : (fun x => ∑ j ∈ s, F j x) = ∑ j ∈ s, F j := by funext x; simp [Finset.sum_apply]
  rw [this]
  exact eLpNorm_sum_le hp

/-- `∑ _k : Fin d, ENNReal.ofReal c` equals the nonnegative extended-real value of `d * c`. -/
theorem sum_const_ofReal (d : ℕ) (c : ℝ) :
    ∑ _k : Fin d, ENNReal.ofReal c = ENNReal.ofReal (d * c) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]

end Torus

namespace ConvexIntegration

/-- Summing a bound `f k ≤ ofReal c` over `Fin m`. -/
theorem sum_fin_le_ofReal {m : ℕ} {f : Fin m → ℝ≥0∞} {c : ℝ} (_hc : 0 ≤ c)
    (hf : ∀ k, f k ≤ ENNReal.ofReal c) : ∑ k, f k ≤ ENNReal.ofReal (m * c) := by
  calc ∑ k, f k ≤ ∑ _k : Fin m, ENNReal.ofReal c := Finset.sum_le_sum fun k _ => hf k
    _ = m * ENNReal.ofReal c := by simp
    _ = ENNReal.ofReal (m * c) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]

/-- If `0 ≤ a`, then `ENNReal.ofReal a * ENNReal.ofReal b` equals the nonnegative extended-real
value of `a * b`. -/
theorem ofReal_mul_ofReal {a b : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (a * b) :=
  (ENNReal.ofReal_mul ha).symm

end ConvexIntegration
