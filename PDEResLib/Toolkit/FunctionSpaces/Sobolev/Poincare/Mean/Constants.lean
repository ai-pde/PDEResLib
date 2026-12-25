import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The explicit constants of the Riesz-potential and Poincaré estimates on `ℝⁿ`

The explicit constants of the Riesz-potential and Poincaré estimates
(`Sobolev/Embeddings/Cone/RieszPotential.lean`, `Sobolev/Poincare/Mean/Basic.lean`) and of the
radial-power bound (`Sobolev/Embeddings/Sharpness/RadialPower.lean`) are closed formulas in
`n = dim E` and the Haar measure `μ(B(0,1))` of the unit ball. This file evaluates them for Lebesgue
measure on `ℝⁿ = EuclideanSpace ℝ (Fin n)`, where `μ(B(0,1)) = ωₙ = π^{n/2} / Γ(n/2 + 1)` (Mathlib's
`EuclideanSpace.volume_ball`).

## Main results

* `PDEResLib.volume_real_ball_zero_one_euclideanSpace`: `|B(0,1)| = π^{n/2} / Γ(n/2 + 1)`.
* `PDEResLib.lintegral_rieszKernel_le_euclideanSpace`: the kernel bound
  `∫_A |x - z|^{1-n} dz ≤ (n ωₙ + 1) |A|^{1/n}` on `ℝⁿ`.
* `PDEResLib.MemWkp.eLpNorm_sub_setAverage_le_euclideanSpace`: the Poincaré inequality with the
  mean over a subset on `ℝⁿ`, `‖u - ⨍_S u‖_{Lᵖ(Ω)} ≤ C Dⁿ |S|^{-(1 - 1/n)} ‖Du‖_{Lᵖ(Ω)}` with
  `C = 2 (n ωₙ + 2) / n`.

The classical constants of these estimates (Gilbarg–Trudinger, Lemmas 7.12, 7.16) are
`2 ∫_{B(0,1)} |y|^{1-n} dy + 1 = 2 n ωₙ + 1` for the kernel bound and
`4 (2ⁿ / n) (2 n ωₙ + 1)` for the Poincaré inequality; the constants here are smaller.
-/

open MeasureTheory Metric Module TopologicalSpace
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-- The Lebesgue measure of the unit ball of `ℝⁿ`, `n ≥ 1`: `ωₙ = π^{n/2} / Γ(n/2 + 1)`. -/
theorem volume_real_ball_zero_one_euclideanSpace {n : ℕ} (hn : 0 < n) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      √Real.pi ^ n / Real.Gamma (n / 2 + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Measure.real, EuclideanSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]

/-- **The kernel bound on `ℝⁿ`** (`PDEResLib.lintegral_rieszKernel_le` for Lebesgue measure):
`∫_A |x - z|^{1-n} dz ≤ (n ωₙ + 1) |A|^{1/n}`, `ωₙ = π^{n/2} / Γ(n/2 + 1)`. -/
theorem lintegral_rieszKernel_le_euclideanSpace {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    ∫⁻ z in A, rieszKernel (x - z) ≤
      ENNReal.ofReal (n * √Real.pi ^ n / Real.Gamma (n / 2 + 1) + 1) *
        volume A ^ (1 / (n : ℝ)) := by
  have hn' : 0 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  have h := lintegral_rieszKernel_le volume hn' x A
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h
  convert h using 2
  rw [← ofReal_measureReal measure_ball_lt_top.ne, volume_real_ball_zero_one_euclideanSpace hn,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) zero_le_one, mul_div_assoc]

/-- **Poincaré inequality with the mean over a subset on `ℝⁿ`**
(`PDEResLib.MemWkp.eLpNorm_sub_setAverage_le` for Lebesgue measure): for an open convex
`Ω ⊆ ℝⁿ` of diameter at most `D`, `S ⊆ Ω` with `|S| > 0`, `1 ≤ p ≤ ∞` and `u ∈ W^{1,p}(Ω; F)`,
`‖u - ⨍_S u‖_{Lᵖ(Ω)} ≤ C Dⁿ |S|^{-(1 - 1/n)} ‖Du‖_{Lᵖ(Ω)}` with `C = 2 (n ωₙ + 2) / n`,
`ωₙ = π^{n/2} / Γ(n/2 + 1)`. -/
theorem MemWkp.eLpNorm_sub_setAverage_le_euclideanSpace {n : ℕ} (hn : 0 < n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {D : ℝ} (hdiam : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (Ω : Set _), ‖x - y‖ ≤ D)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSΩ : S ⊆ Ω) (hS0 : volume S ≠ 0) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {u : EuclideanSpace ℝ (Fin n) → F} (hu : MemWkp volume Ω p 1 u) :
    eLpNorm (fun x => u x - ⨍ y in S, u y) p (volume.restrict Ω) ≤
      ENNReal.ofReal (2 * (n * (√Real.pi ^ n / Real.Gamma (n / 2 + 1)) + 2) / n * D ^ n) *
        volume S ^ (-(1 - 1 / (n : ℝ))) *
          eLpNorm (weakFDeriv volume Ω u) p (volume.restrict Ω) := by
  have hn' : 0 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  have h := hu.eLpNorm_sub_setAverage_le hn' hconv hdiam hSΩ hS0 hp
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h
  rwa [volume_real_ball_zero_one_euclideanSpace hn] at h

end PDEResLib
