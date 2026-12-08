import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.InteractionSourceBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.InteractionMomentBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.MacroGradientNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.NonlinearEnergy

/-!
# Squared norm bounds for the interaction rows

The proof of Lemma 6.3 (pp. 994–996) bounds each row of the macroscopic system by `A₁² + A₂²` with
`A₁ = ‖∇_x g₂‖_{X^{N−1}}` and `A₂ = (E_N D_N)^{1/2}` from Lemma 6.2. This file squares the linear
bounds of `InteractionSourceBounds` and `InteractionMomentBounds` into the form used by the Young
inequalities of the interaction estimate.

## Main results

* `IsPowerLawNonCutoff.exists_interactionSource_sq_bounds`: the squared bounds on the forcing rows
  and stress combinations.
* `IsPowerLawNonCutoff.exists_interactionMoment_sq_bounds`: the squared bounds on the moments.
-/

open Filter MeasureTheory PDEResLib MultiIndex
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "I" => HydroIdx 3
local notation "A" => Fin 3 → ℕ
local notation "w" => ContinuousWeight.bracketRpow V
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "Z" => Lp ℝ 2 (volume : Measure V)

/-- `(a + b)² ≤ 2 (a² + b²)`. -/
private theorem square_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

/-- Squaring a linear source bound `q ≤ C (x + d)` with `x² ≤ D` gives `q² ≤ 2C² (D + d²)`. -/
private theorem square_linear_source_le {q C d x D : ℝ}
    (hq : 0 ≤ q)
    (h : q ≤ C * (x + d)) (hX : x ^ 2 ≤ D) :
    q ^ 2 ≤ 2 * C ^ 2 * (D + d ^ 2) := by
  calc
    _ ≤ (C * (x + d)) ^ 2 := pow_le_pow_left₀ hq h 2
    _ = C ^ 2 * (x + d) ^ 2 := mul_pow _ _ _
    _ ≤ C ^ 2 * (2 * (x ^ 2 + d ^ 2)) := mul_le_mul_of_nonneg_left (square_add_le _ _) (sq_nonneg _)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hX (sq_nonneg C)]

/-- Squaring a quadratic source bound `q ≤ C (d + e (x + d))` gives `q² ≤ 4C² (d² + e² (x² + d²))`.
-/
private theorem square_quadratic_source_le {q C d e x : ℝ} (hq : 0 ≤ q)
    (h : q ≤ C * (d + e * (x + d))) :
    q ^ 2 ≤ 4 * C ^ 2 * (d ^ 2 + e ^ 2 * (x ^ 2 + d ^ 2)) := by
  calc
    _ ≤ (C * (d + e * (x + d))) ^ 2 := pow_le_pow_left₀ hq h 2
    _ = C ^ 2 * (d + e * (x + d)) ^ 2 := mul_pow _ _ _
    _ ≤ C ^ 2 * (2 * (d ^ 2 + (e * (x + d)) ^ 2)) :=
      mul_le_mul_of_nonneg_left (square_add_le _ _) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_pow]
      nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg d), mul_le_mul_of_nonneg_left
        (square_add_le x d) (by positivity : 0 ≤ C ^ 2 * e ^ 2)]

/-- The two forcing rows and the stress combinations obey the same
energy-dissipation bound. The time derivatives of the macroscopic
coefficients are controlled by the total dissipation. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_interactionSource_sq_bounds
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    let hN' : 0 < N := by omega
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : W K N) (a : A) (ha : order a < N),
      let f (i : MacroMomentIdx) := hK.macroInteractionForcing hsoft hγ hN ha i u
      let D := spatialMicroscopicDissipation u
      let G := spatialMacroGradientSq hN' u.toEnergy
      let R := D + ‖u.toEnergy‖ ^ 2 * spatialMacroMicroDissipation u
      (∀ i, ‖f i‖ ^ 2 ≤ C * R) ∧
      (∀ i j, ‖macroMomentumStressL2 f i j‖ ^ 2 ≤ C * R) ∧
      (∀ i : I, ‖spatialMacroPolynomialSource ha i u‖ ^ 2 ≤ C * (D + G)) := by
  intro hN'
  obtain ⟨CF, hCF, hForce⟩ := hK.exists_enorm_macroInteractionForcing_le hsoft hγ hN
  obtain ⟨CT, hCT, hTime⟩ := hK.exists_enorm_spatialMacroPolynomialSource_le (N := N)
  obtain ⟨CG, hCG, hGrad⟩ := exists_spatialMacroCoefficientGradient_sq_le (K := K) hN'
  let B := 4 * (6 * CF.toReal) ^ 2
  let C := 2 * CT.toReal ^ 2 * (1 + CG)
  refine ⟨B + C, by positivity, fun u a ha => ?_⟩
  intro f D G R
  let d := phaseCollisionNorm (spatialMicroPart hK u)
  let x := (spatialMacroCoefficientGradient u).toReal
  let e := ‖u.toEnergy‖
  let d' := ‖(spatialMicroPart hK u).coordinates.snd‖ₑ
  let x' := spatialMacroCoefficientGradient u
  have hD : d ^ 2 = D := phaseCollisionNorm_spatialMicroPart_sq hK u
  have hG : 0 ≤ G := by unfold G spatialMacroGradientSq; positivity
  have hR : R = d ^ 2 + e ^ 2 * (x ^ 2 + d ^ 2) := by
    change D + e ^ 2 * (x ^ 2 + D) = _
    rw [hD]
  have hf (i : MacroMomentIdx) : ‖f i‖ₑ ≤ CF * (d' + ‖u.toEnergy‖ₑ * (x' + d')) :=
    hForce u a ha i
  have hFTop : (d' + ‖u.toEnergy‖ₑ * (x' + d')) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨enorm_ne_top, ENNReal.mul_ne_top enorm_ne_top
      (ENNReal.add_ne_top.mpr ⟨spatialMacroCoefficientGradient_ne_top u, enorm_ne_top⟩)⟩
  have hReal {q : Z} (hq : ‖q‖ₑ ≤ (6 * CF) * (d' + ‖u.toEnergy‖ₑ * (x' + d'))) :
      ‖q‖ ^ 2 ≤ (B + C) * R := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hCF)
      hFTop) hq
    have hXD : x' + d' ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨spatialMacroCoefficientGradient_ne_top u, enorm_ne_top⟩
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add enorm_ne_top (ENNReal.mul_ne_top enorm_ne_top hXD),
      ENNReal.toReal_mul, ENNReal.toReal_add (spatialMacroCoefficientGradient_ne_top u)
        enorm_ne_top,
      ENNReal.toReal_ofNat, toReal_enorm, toReal_enorm, toReal_enorm] at h
    have hh : ‖q‖ ≤ (6 * CF.toReal) * (d + e * (x + d)) := h
    have hB := square_quadratic_source_le (norm_nonneg _) hh
    rw [hR]
    exact hB.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
  refine ⟨fun i => hReal ((hf i).trans (mul_le_mul' ?_ le_rfl)), fun i j => hReal
    ((enorm_macroMomentumStressL2_le f i j hf).trans_eq (mul_assoc _ _ _).symm), ?_⟩
  · simpa only [one_mul] using (mul_le_mul' (show (1 : ℝ≥0∞) ≤ 6 by norm_num) (le_rfl (a := CF)))
  · intro i
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hCT
      (ENNReal.add_ne_top.mpr ⟨spatialMacroCoefficientGradient_ne_top u, enorm_ne_top⟩))
        (hTime u a ha i)
    have hh : ‖spatialMacroPolynomialSource ha i u‖ ≤ CT.toReal * (x + d) := by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_add (spatialMacroCoefficientGradient_ne_top u)
        enorm_ne_top, toReal_enorm, x, d, phaseCollisionNorm] using h
    have h' := square_linear_source_le (norm_nonneg _) hh (hGrad u)
    change _ ≤ 2 * CT.toReal ^ 2 * (CG * G + d ^ 2) at h'
    rw [hD] at h'
    have hC : 2 * CT.toReal ^ 2 * (CG * G + D) ≤ (B + C) * (D + G) := by
      unfold C
      rw [add_mul]
      have hG' : CG * G + D ≤ (1 + CG) * (D + G) := by
        nlinarith [sq_nonneg d, mul_nonneg hCG (show 0 ≤ D by rw [← hD]; exact sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hG' (by positivity)).trans (by
        rw [← mul_assoc]; exact le_add_of_nonneg_left (by rw [← hD]; positivity))
    exact h'.trans hC

/-- The square of a differentiated moment costs microscopic
dissipation, with the additional momentum gradient in the density row. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_interactionMoment_sq_bounds
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : W K N) (a : A) (ha : order a < N) (i j : Fin 3),
      let D := spatialMicroscopicDissipation u
      ‖spatialMomentGradientCLM ha (macroMomentDual (.cubic j)) j u.toEnergy‖ ^ 2 ≤ C * D ∧
      ‖spatialMomentGradientCLM ha (macroMomentDual (.linear j)) j u.toEnergy‖ ^ 2 ≤
        2 * ‖spatialMacroPolynomialGradient ha u.toEnergy (.mom j) j‖ ^ 2 + C * D ∧
      ‖macroMomentumStressL2 (fun k => spatialMomentGradientCLM ha (macroMomentDual k) j u.toEnergy)
          i j‖ ^ 2 ≤ C * D := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_enorm_interactionMomentGradientBounds (N := N)
  refine ⟨2 * C.toReal ^ 2, by positivity, fun u a ha i j => ?_⟩
  intro D
  let d := phaseCollisionNorm (spatialMicroPart hK u)
  let b := ‖spatialMacroPolynomialGradient ha u.toEnergy (.mom j) j‖
  have hD : d ^ 2 = D := phaseCollisionNorm_spatialMicroPart_sq hK u
  have hSimple {q : Z} (h : ‖q‖ₑ ≤ C * ‖(spatialMicroPart hK u).coordinates.snd‖ₑ) :
      ‖q‖ ^ 2 ≤ 2 * C.toReal ^ 2 * D := by
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hC enorm_ne_top) h
    have hq : ‖q‖ ≤ C.toReal * d := by simpa only [ENNReal.toReal_mul, toReal_enorm, d,
      phaseCollisionNorm] using hr
    calc
      _ ≤ (C.toReal * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
      _ ≤ _ := by rw [mul_pow, hD]; nlinarith [mul_nonneg (sq_nonneg C.toReal) (hD ▸ sq_nonneg d)]
  obtain ⟨h₁, h₂, h₃⟩ := hBound u a ha i j
  refine ⟨hSimple h₁, ?_, hSimple h₃⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨enorm_ne_top, ENNReal.mul_ne_top hC enorm_ne_top⟩) h₂
  have hr : ‖spatialMomentGradientCLM ha (macroMomentDual (.linear j)) j u.toEnergy‖ ≤
      b + C.toReal * d := by
    simpa only [ENNReal.toReal_add enorm_ne_top (ENNReal.mul_ne_top hC enorm_ne_top),
      ENNReal.toReal_mul, toReal_enorm, d, b, phaseCollisionNorm] using h
  calc
    _ ≤ (b + C.toReal * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
    _ ≤ 2 * (b ^ 2 + (C.toReal * d) ^ 2) := square_add_le _ _
    _ = _ := by rw [mul_pow, hD]; ring

end KineticTheory.Boltzmann.AMUXY.JFA
