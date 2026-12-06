import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoIntegrals

/-!
# Non-renormalized solutions, VIII: the Mikado building blocks of Section 5.1

Proposition 5.1 of Modena–Székelyhidi (2019) is Proposition 4.1 of the 2018 paper, which the
library provides as `mikadoDensity P a μ j = μ^a · pipe` and `mikadoField P b μ j = μ^b · pipe · eⱼ`
(`BuildingBlocks/Mikado.lean`, `BuildingBlocks/MikadoIntegrals.lean`). The new paper uses the
specific choice (49)

  `a = d − 1`, `b = 0`,

so that the densities `Θ^j_μ` have `μ`-independent `L¹` norm while the fields `W^j_μ` are bounded
and small in `L¹` (estimates (50)–(51)). This file specializes the library statements to this
choice (`d = n + 1`, so `a = n`):

* `div_W`, `div_Θ_smul_W`, `integral_Θ`, `integral_W_apply`, `integral_Θ_mul_W`: the identities (46);
* `eLpNorm_Θ_one`: `‖Θ^j_μ‖_{L¹} = ‖φ‖_{L¹}^{d−1}` (the constant `M₀` of (50));
* `eLpNorm_W_apply_one`: `‖W^j_μ‖_{L¹} = μ^{−(d−1)} ‖φ‖_{L¹}^{d−1}` (the first half of (51));
* `Θ_mul_W_eq_zero`: the disjointness of the supports of `Θ^j_μ` and `W^k_μ`, `j ≠ k`, for
  `μ > 2d` (Proposition 5.1(c)).
-/

open MeasureTheory Set Torus
open scoped ContDiff ENNReal

namespace ConvexIntegration.NonRenormalized

variable {n : ℕ} (P : Profile) {μ : ℝ}

/-- The Mikado density `Θ^j_μ = μ^{d−1} pipe` of (49), on `𝕋^{n+1}`. -/
noncomputable def Θ (μ : ℝ) (j : Fin (n + 1)) : (Fin (n + 1) → ℝ) → ℝ :=
  mikadoDensity P (n : ℝ) μ j

/-- The Mikado field `W^j_μ = pipe · eⱼ` of (49), on `𝕋^{n+1}`. -/
noncomputable def W (μ : ℝ) (j : Fin (n + 1)) : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
  mikadoField P 0 μ j

theorem contDiff_Θ (hμ : 2 ≤ μ) (j : Fin (n + 1)) : ContDiff ℝ ∞ (Θ P μ j) :=
  contDiff_mikadoDensity P hμ _ j

theorem isPeriodic_Θ (j : Fin (n + 1)) : IsPeriodic (Θ P μ j) := IsPeriodic.mikadoDensity P _ μ j

theorem contDiff_W (hμ : 2 ≤ μ) (j : Fin (n + 1)) : ContDiff ℝ ∞ (W P μ j) :=
  contDiff_mikadoField P hμ _ j

theorem isPeriodic_W (j : Fin (n + 1)) : IsPeriodic (W P μ j) := IsPeriodic.mikadoField P _ μ j

/-- (46): `div W^j_μ = 0`. -/
theorem div_W (hμ : 2 ≤ μ) (j : Fin (n + 1)) : div (W P μ j) = 0 := div_mikadoField P hμ 0 j

/-- (46): `div (Θ^j_μ W^j_μ) = 0`. -/
theorem div_Θ_smul_W (hμ : 2 ≤ μ) (j : Fin (n + 1)) :
    div (fun x => Θ P μ j x • W P μ j x) = 0 :=
  div_density_smul_field P hμ _ _ j

/-- (46): `∫ Θ^j_μ = 0`. -/
theorem integral_Θ (hn : 1 ≤ n) (hμ : 2 ≤ μ) (j : Fin (n + 1)) :
    ∫ x, Θ P μ j x ∂(vol (Fin (n + 1))) = 0 :=
  integral_density P (by omega) hμ j

/-- (46): `∫ W^j_μ = 0`. -/
theorem integral_W_apply (hn : 1 ≤ n) (hμ : 2 ≤ μ) (j i : Fin (n + 1)) :
    ∫ x, W P μ j x i ∂(vol (Fin (n + 1))) = 0 :=
  integral_field_apply P (by omega) hμ j i

/-- (46): `∫ Θ^j_μ W^j_μ = eⱼ` (here `a + b = d − 1` holds by the choice (49)). -/
theorem integral_Θ_mul_W (hμ : 2 ≤ μ) (j i : Fin (n + 1)) :
    ∫ x, Θ P μ j x * W P μ j x i ∂(vol (Fin (n + 1))) = if i = j then 1 else 0 :=
  integral_density_mul_field P hμ (by push_cast; ring) (Nat.succ_pos n) j i

/-- Proposition 5.1(c): for `d ≥ 3`, `μ > 2d` and `j ≠ k`, `Θ^j_μ W^k_μ = 0`. -/
theorem Θ_mul_W_eq_zero (hn : 2 ≤ n) (hμ : 2 * ((n + 1 : ℕ) : ℝ) < μ) {j k : Fin (n + 1)}
    (hjk : j ≠ k) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Θ P μ j x * W P μ k x i = 0 :=
  mikadoDensity_mul_mikadoField_eq_zero P (by omega) hμ _ _ hjk x i

/-- (50): `‖Θ^j_μ‖_{L¹} = ‖φ‖_{L¹}^{d−1}`, independently of `μ`. -/
theorem eLpNorm_Θ_one (hμ : 2 ≤ μ) (j : Fin (n + 1)) :
    eLpNorm (Θ P μ j) 1 (vol (Fin (n + 1))) = ENNReal.ofReal ((∫ s, |P.φ s|) ^ n) := by
  have hμ0 : 0 < μ := by linarith
  have h := eLpNorm_density P (a := (n : ℝ)) hμ j (r := 1) le_rfl
  rw [ENNReal.ofReal_one] at h
  rw [Θ, h]
  congr 1
  simp only [Real.rpow_one, Nat.add_sub_cancel, div_one, Real.rpow_natCast]
  rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hμ0.ne', one_pow, one_mul]

/-- (51): `‖W^j_μ · eⱼ‖_{L¹} = μ^{−(d−1)} ‖φ‖_{L¹}^{d−1}`; the other components vanish. -/
theorem eLpNorm_W_apply_one (hμ : 2 ≤ μ) (j i : Fin (n + 1)) :
    eLpNorm (fun x => W P μ j x i) 1 (vol (Fin (n + 1)))
      = if i = j then ENNReal.ofReal (μ⁻¹ ^ n * (∫ s, |P.φ s|) ^ n) else 0 := by
  have h := eLpNorm_field_apply P (b := 0) hμ j i (r := 1) le_rfl
  rw [ENNReal.ofReal_one] at h
  rw [W, h]
  split_ifs with hij
  · congr 1
    simp only [Real.rpow_one, Nat.add_sub_cancel, div_one, Real.rpow_natCast, Real.rpow_zero,
      one_mul, mul_pow]
  · rfl

end ConvexIntegration.NonRenormalized
