import PDEResearchLib.ConvexIntegration.Torus.Calculus
import PDEResearchLib.ConvexIntegration.Torus.Integration
import PDEResearchLib.ConvexIntegration.Torus.SmoothNorms
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Schauder theory on the torus, I: the periodic Laplacian

Generic analysis on the flat torus `𝕋^d`, modelled (as in `Library/Torus`) by `1`-periodic
functions on `Fin d → ℝ` with the sup norm, integrated over the unit cube (`Torus.vol`), with
partial derivatives `Torus.pd i f x = fderiv ℝ f x (Pi.single i 1)`. Hölder seminorms are
Mathlib's `eHolderNorm` (with values in `ℝ≥0∞`) for the sup metric.

This file: the Laplacian `lap u = Σᵢ ∂ᵢ∂ᵢ u`, symmetry of second derivatives, commutation of `∂ᵢ`
with `lap`, and the vanishing of the spatial means of derivatives of periodic functions.
Nothing here (or anywhere in `Library/Schauder`) depends on convex integration.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal NNReal ContDiff

namespace Schauder

variable {d : ℕ}

/-- The Laplacian `lap u = Σᵢ ∂ᵢ∂ᵢ u`. -/
noncomputable def lap (u : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ := fun x => ∑ i, pd i (pd i u) x

variable {u f : (Fin d → ℝ) → ℝ}

/-- If `f` is twice continuously differentiable, then `pd i (pd j f) x` equals `fderiv ℝ (fderiv ℝ
f) x (Pi.single i 1) (Pi.single j 1)`. -/
theorem pd_pd_eq_fderiv_fderiv (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : Fin d → ℝ) :
    pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have h := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin d → ℝ)).hasFDerivAt.comp x hd
  have he : pd j f = (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin d → ℝ)) ∘ fderiv ℝ f := by
    funext y; rfl
  rw [pd_apply, he, h.fderiv]
  rfl

/-- Partial derivatives of a `C²` function commute. -/
theorem pd_comm (hf : ContDiff ℝ 2 f) (i j : Fin d) : pd i (pd j f) = pd j (pd i f) := by
  funext x
  rw [pd_pd_eq_fderiv_fderiv hf, pd_pd_eq_fderiv_fderiv hf]
  exact ContDiffAt.isSymmSndFDerivAt (hf.contDiffAt (x := x)) (by simp) _ _

/-- If `u` is smooth, then the partial derivative of `pd j u` in direction `i` is smooth. -/
theorem contDiff_pd_pd (hu : ContDiff ℝ ∞ u) (i j : Fin d) : ContDiff ℝ ∞ (pd i (pd j u)) :=
  contDiff_pd_smooth (contDiff_pd_smooth hu j) i

/-- If `u` is smooth, then the Laplacian of `u` is smooth. -/
theorem contDiff_lap (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lap u) :=
  ContDiff.sum fun i _ => contDiff_pd_pd hu i i

/-- If `u` is periodic, then `Schauder.lap u` is periodic. -/
theorem IsPeriodic.lap (hu : IsPeriodic u) : IsPeriodic (Schauder.lap u) :=
  IsPeriodic.sum Finset.univ fun i _ => (hu.pd i).pd i

/-- `∂ᵢ (lap u) = lap (∂ᵢ u)`. -/
theorem pd_lap (hu : ContDiff ℝ ∞ u) (i : Fin d) : pd i (lap u) = lap (pd i u) := by
  unfold Schauder.lap
  rw [pd_sum _ (fun j _ => (contDiff_pd_pd hu j j).differentiable (by simp))]
  funext x
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_comm ((contDiff_pd_smooth hu j).of_le (by norm_cast)) i j,
    pd_comm (hu.of_le (by norm_cast)) i j]

/-- If `u` is smooth and `v` is smooth, then `lap` preserves addition. -/
theorem lap_add {v : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    lap (u + v) = lap u + lap v := by
  unfold Schauder.lap
  funext x
  simp_rw [pd_add (hu.differentiable (by simp)) (hv.differentiable (by simp))]
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_add ((contDiff_pd_smooth hu i).differentiable (by simp))
    ((contDiff_pd_smooth hv i).differentiable (by simp))]
  rfl

/-- If `u` is smooth, then `lap` preserves scalar multiplication. -/
theorem lap_const_smul (hu : ContDiff ℝ ∞ u) (c : ℝ) : lap (c • u) = c • lap u := by
  unfold Schauder.lap
  funext x
  simp_rw [pd_const_smul (hu.differentiable (by simp))]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_const_smul ((contDiff_pd_smooth hu i).differentiable (by simp))]
  rfl

/-- The mean of a derivative of a periodic `C¹` function vanishes. -/
theorem integral_pd_eq_zero {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : IsPeriodic f) (i : Fin (n + 1)) : ∫ x, pd i f x ∂(vol (Fin (n + 1))) = 0 :=
  Torus.integral_pd_eq_zero hf hp i

/-- If `u` is smooth and `u` is periodic, then `∫ x, lap u x ∂(vol (Fin (n + 1)))` vanishes. -/
theorem integral_lap_eq_zero {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hp : IsPeriodic u) : ∫ x, lap u x ∂(vol (Fin (n + 1))) = 0 :=
  Torus.integral_lap_eq_zero (hu.of_le (by norm_cast)) hp

end Schauder
