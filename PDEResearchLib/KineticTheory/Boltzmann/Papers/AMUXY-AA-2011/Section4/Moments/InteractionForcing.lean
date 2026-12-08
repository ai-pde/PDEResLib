import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Moments.TimePrimitives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.InteractionSquareBounds
/-! # The hard-potential source in the macroscopic interaction estimate -/
open Filter MeasureTheory PDEResLib MultiIndex
open scoped ENNReal SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "I" => HydroIdx 3
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => Fin 3 → ℕ
local notation "w" => ContinuousWeight.bracketRpow V
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "Z" => Lp ℝ 2 (volume : Measure V)
/-- Separate the linear macroscopic flux from the microscopic and quadratic sources. -/
def hardMacroInteractionForcing
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    {a : A} (ha : (∑ j, a j) < N) (i : MacroMomentIdx) (u : W K N) : Z :=
  let ψ := macroMomentDual i
  let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  (-(spatialFluxDivergenceCLM ψ ha (spatialMicroPart hK u))) +
    hK.linearizedSpatialMomentCLM (hhard.trilinear_range hK) ψ k u +
    hardQuadraticDualMomentCLM hK hhard hN k i u u
section
attribute [local irreducible] hardQuadraticDualMomentCLM
  IsPowerLawNonCutoff.linearizedSpatialMomentCLM spatialFluxDivergenceCLM
/-- The differentiated total moment equation separates into the
macroscopic flux and the forcing of the interaction estimate. -/
theorem hardMacroInteractionForcing_sub_source
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    {a : A} (ha : (∑ j, a j) < N) (i : MacroMomentIdx) (u : W K N) :
    hardMacroInteractionForcing hK hhard hN ha i u - hardSpatialMomentSource hK hhard hN ha i u =
      spatialFluxDivergenceCLM (macroMomentDual i) ha (spatialMacroPart hK u) := by
  let F := spatialFluxDivergenceCLM (K := K) (macroMomentDual i) ha
  let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  let L := hK.linearizedSpatialMomentCLM (hhard.trilinear_range hK) (macroMomentDual i) k u
  let Q := hardQuadraticDualMomentCLM hK hhard hN k i u u
  change (-F (u - spatialMacroPart hK u) + L + Q) - (-F u + L + Q) = F (spatialMacroPart hK u)
  rw [map_sub]
  abel
end
section
attribute [local irreducible] hardQuadraticDualMomentCLM
  IsPowerLawNonCutoff.linearizedSpatialMomentCLM spatialFluxDivergenceCLM
/-- The microscopic transport and linearized terms contribute the
microscopic dissipation, and the quadratic term contributes (6.6). -/
theorem exists_enorm_hardMacroInteractionForcing_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a : A) (ha : order a < N) (i : MacroMomentIdx),
      let D := ‖(spatialMicroPart hK u).coordinates.snd‖ₑ
      let X := spatialMacroCoefficientGradient u
      ‖hardMacroInteractionForcing hK hhard hN ha i u‖ₑ ≤ C * (D + ‖u.toEnergy‖ₑ * (X + D)) := by
  choose C hC hT using fun i : MacroMomentIdx =>
    hK.exists_enorm_spatialFluxDivergenceCLM_micro_le (macroMomentDual i) (N := N)
  choose B hB hL using fun i : MacroMomentIdx =>
    hK.exists_enorm_linearizedSpatialMomentCLM_le (hhard.trilinear_range hK)
      (macroMomentDual i) (N := N)
  choose A' hA hQ using fun i : MacroMomentIdx =>
    exists_enorm_hardQuadraticDualMomentCLM_self_le hK hhard hN i
  let M := ∑ i : MacroMomentIdx, (C i + B i + A' i)
  have hM : M ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ =>
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hC i, hB i⟩, hA i⟩
  refine ⟨M, hM, fun u a ha i => ?_⟩
  intro D X
  let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  let E := ‖u.toEnergy‖ₑ
  unfold hardMacroInteractionForcing
  have h₁ := hT i u a ha
  have h₂ := hL i k u
  have h₃ := hQ i u k
  have hM₁ : C i + B i ≤ M := le_self_add.trans (Finset.single_le_sum
    (f := fun j => C j + B j + A' j) (fun _ _ => bot_le) (Finset.mem_univ i))
  have hM₂ : A' i ≤ M := le_add_self.trans (Finset.single_le_sum
    (f := fun j => C j + B j + A' j) (fun _ _ => bot_le) (Finset.mem_univ i))
  have hT' : ‖-spatialFluxDivergenceCLM (macroMomentDual i) ha (spatialMicroPart hK u)‖ₑ ≤ C i *
    D := by
    rw [enorm_neg]
    exact h₁
  calc
    _ ≤ C i * D + B i * D + A' i * (E * (X + D)) :=
      enorm_add_le_of_le (enorm_add_le_of_le hT' h₂) h₃
    _ ≤ _ := by
      rw [← add_mul (C i) (B i) D, mul_add M]
      exact add_le_add (mul_le_mul' hM₁ le_rfl) (mul_le_mul' hM₂ le_rfl)
end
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
    hardExists_interactionSource_sq_bounds
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N) :
    let hN' : 0 < N := by omega
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : W K N) (a : A) (ha : order a < N),
      let f (i : MacroMomentIdx) := hardMacroInteractionForcing hK hhard hN ha i u
      let D := spatialMicroscopicDissipation u
      let G := spatialMacroGradientSq hN' u.toEnergy
      let R := D + ‖u.toEnergy‖ ^ 2 * spatialMacroMicroDissipation u
      (∀ i, ‖f i‖ ^ 2 ≤ C * R) ∧
      (∀ i j, ‖macroMomentumStressL2 f i j‖ ^ 2 ≤ C * R) ∧
      (∀ i : I, ‖spatialMacroPolynomialSource ha i u‖ ^ 2 ≤ C * (D + G)) := by
  intro hN'
  obtain ⟨CF, hCF, hForce⟩ := exists_enorm_hardMacroInteractionForcing_le hK hhard hN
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
end KineticTheory.Boltzmann.AMUXY.AA
