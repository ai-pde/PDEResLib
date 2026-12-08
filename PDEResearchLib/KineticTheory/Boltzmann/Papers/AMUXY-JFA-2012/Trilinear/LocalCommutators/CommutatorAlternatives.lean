import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalBounds

/-!
# The two local norm choices in AMUXY JFA 2012, Corollary 3.15

Corollary 3.15 of the paper (p. 972): for `0 < s < 1`, `γ > −3` and `l ≥ 0`, `|(W^l Γ(f, g) − Γ(f,
W^l g), h)| ≲ (‖f‖_{L²_{s+γ/2}} ‖W^{l−s} g‖_{L²_{s+γ/2}} + min{…} + min{‖μ^{1/40} f‖_{L^∞} ‖μ^{1/40}
g‖_{H^s}, ‖μ^{1/40} f‖_{L²} ‖μ^{1/60} g‖_{H¹}}) |||h|||`. The last minimum offers two local norm
choices; Proposition 4.6 uses both. This file proves the corollary with both alternatives over the
full kinetic range of the paper, comparing the Gaussian-localized `H¹` norms.

## Main results

* `IsPowerLawNonCutoff.exists_enorm_collisionWeightCommutator_le`: Corollary 3.15.
-/

open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)
local notation "W" => gaussianLocalized (1 / 60) (by norm_num)
local notation "N₁" => fun (g : V → ℝ) => eLpNorm (fderiv ℝ g) 2 volume + eLpNorm g 2 volume

/-- The `H¹` norm with one Gaussian localization is bounded by the `H¹` norm with the other, which
lets the two local alternatives of (3.8) use the same factor. -/
private theorem AMUXY.JFA.exists_gaussianLocalized_H1_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S, N₁ (U g) ≤ C * N₁ (W g) := by
  let P := stdMaxwellianPowerRealSchwartz 3 (1 / 120) (by norm_num)
  let P' := SchwartzMap.fderivCLM ℝ V ℝ P
  let A := eLpNorm P ⊤ volume
  let B := eLpNorm P' ⊤ volume
  have hA : A ≠ ⊤ := (P.memLp ⊤ volume).eLpNorm_ne_top
  have hB : B ≠ ⊤ := (P'.memLp ⊤ volume).eLpNorm_ne_top
  refine ⟨A + B, by finiteness, fun g => ?_⟩
  let G := W g
  let G' := SchwartzMap.fderivCLM ℝ V ℝ G
  have hprod : (U g : V → ℝ) = (P : V → ℝ) * G := by
    funext v
    simp only [G, P, gaussianLocalized_apply, Pi.mul_apply, stdMaxwellianPowerRealSchwartz_apply]
    rw [← mul_assoc, ← Real.rpow_add (stdMaxwellian_pos v),
      show (1 / 120 : ℝ) + 1 / 60 = 1 / 40 by norm_num]
  have hG' : (G' : V → V →L[ℝ] ℝ) = fderiv ℝ (G : V → ℝ) :=
    funext fun v => SchwartzMap.fderivCLM_apply ℝ G v
  have hderiv : fderiv ℝ (U g : V → ℝ) =
      (P : V → ℝ) • (G' : V → V →L[ℝ] ℝ) + (G : V → ℝ) • (P' : V → V →L[ℝ] ℝ) := by
    rw [hprod]
    funext v
    change fderiv ℝ ((P : V → ℝ) * (G : V → ℝ)) v = P v • G' v + G v • P' v
    simpa only [P', G', SchwartzMap.fderivCLM_apply] using
      fderiv_mul (P.differentiable v) (G.differentiable v)
  have hL : eLpNorm (U g : V → ℝ) 2 volume ≤ A * eLpNorm G 2 volume := by
    rw [hprod]
    exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 G.continuous.aestronglyMeasurable (P : V → ℝ)
  have hD : eLpNorm (fderiv ℝ (U g : V → ℝ)) 2 volume ≤
      A * eLpNorm G' 2 volume + B * eLpNorm G 2 volume := by
    rw [hderiv]
    refine (eLpNorm_add_le (P.continuous.smul G'.continuous).aestronglyMeasurable
      (G.continuous.smul P'.continuous).aestronglyMeasurable (by norm_num)).trans ?_
    exact add_le_add
      (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 G'.continuous.aestronglyMeasurable (P : V → ℝ))
      ((eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 (P' : V → V →L[ℝ] ℝ)
        G.continuous.aestronglyMeasurable).trans_eq (mul_comm _ _))
  change _ ≤ (A + B) * (eLpNorm (fderiv ℝ (G : V → ℝ)) 2 volume + eLpNorm G 2 volume)
  rw [← hG', mul_add]
  refine (add_le_add hD hL).trans ?_
  rw [add_mul _ _ (eLpNorm (G : V → ℝ) 2 volume)]
  calc
    _ = A * eLpNorm G' 2 volume + (A * eLpNorm G 2 volume + B * eLpNorm G 2 volume) := by
      ac_rfl
    _ ≤ _ := add_le_add (mul_le_mul_left le_self_add _) le_rfl

/-- Corollary 3.15, (3.8) (p. 972), over the full kinetic range `γ > −3` of the paper:
`|(W^l Γ(f, g) − Γ(f, W^l g), h)|` is bounded by `|||h|||` times the global terms and the minimum of
the two local alternatives `‖μ^{1/40} f‖_{L^∞} ‖μ^{1/40} g‖_{H^s}` and
`‖μ^{1/40} f‖_{L²} ‖μ^{1/60} g‖_{H¹}`. The `H¹` factor uses its `L²`-plus-gradient norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_collisionWeightCommutator_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := weightedVelocityEnergy b f ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g h : S,
      ‖collisionWeightCommutator K ℓ f g h‖ₑ ≤ D *
        (L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g) +
          min (eLpNorm (U f : V → ℝ) ⊤ volume *
            ‖(BesselPotentialSpace.ofSchwartz ((U g).postcompCLM Complex.ofRealCLM) :
              BesselPotentialSpace V ℂ s 2)‖ₑ)
            (eLpNorm (U f : V → ℝ) 2 volume * N₁ (W g))) *
        nonIsotropicEnergy K h ^ (1 / 2 : ℝ) := by
  intro β a L
  obtain ⟨A, hA, hbounded⟩ := hK.exists_enorm_collisionWeightCommutator_le_of_Linfty ℓ hℓ
  obtain ⟨B, hB, h₁⟩ := hK.exists_enorm_collisionWeightCommutator_le_of_H1 ℓ hℓ
  obtain ⟨C, hC, hGauss⟩ := exists_gaussianLocalized_H1_le
  let D := A + B * (1 + C)
  refine ⟨D, by unfold D; finiteness, fun f g h => ?_⟩
  let F := L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g)
  let H := nonIsotropicEnergy K h ^ (1 / 2 : ℝ)
  let X := eLpNorm (U f : V → ℝ) ⊤ volume *
    ‖(BesselPotentialSpace.ofSchwartz ((U g).postcompCLM Complex.ofRealCLM) :
      BesselPotentialSpace V ℂ s 2)‖ₑ
  let Y := eLpNorm (U f : V → ℝ) 2 volume * N₁ (W g)
  change _ ≤ D * (F + min X Y) * H
  by_cases hXY : X ≤ Y
  · rw [min_eq_left hXY]
    exact (hbounded f g h).trans (mul_le_mul_left (mul_le_mul_left le_self_add _) _)
  · rw [min_eq_right (le_of_not_ge hXY)]
    have hg : eLpNorm (U f : V → ℝ) 2 volume * N₁ (U g) ≤ C * Y :=
      (mul_le_mul_right (hGauss g) _).trans_eq (by unfold Y; ac_rfl)
    calc
      _ ≤ B * (F + C * Y) * H :=
        (h₁ f g h).trans (mul_le_mul_left (mul_le_mul_right (add_le_add le_rfl hg) _) _)
      _ ≤ (B * (1 + C)) * (F + Y) * H := by
        rw [mul_assoc B]
        have hZ : F + C * Y ≤ (1 + C) * (F + Y) := by
          rw [add_mul, one_mul, mul_add]
          exact (add_le_add (le_self_add : F ≤ F + Y) (le_add_self : C * Y ≤ C * F + C * Y))
        exact (mul_le_mul_right (mul_le_mul_left hZ H) B).trans_eq (by ac_rfl)
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left le_add_self _) _

end KineticTheory.Boltzmann
