import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Pairings.MixedVelocityPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.ProjectionSlice

/-!
# The two mixed contributions in the spatial energy estimate

Estimation of `J¹²` and `J²¹` in the proof of Lemma 6.4 (pp. 997–998). In these terms one input is
macroscopic and one microscopic. The velocity bound of `MixedVelocityPairing` removes the collision
norm of the macroscopic factor, and then, as in the paper, the Sobolev embedding in `x` is applied
to the factor with fewer derivatives (`|α₁| ≤ N − 2` or `|α₂| ≤ 1`), giving
`|J¹²| + |J²¹| ≲ ‖A‖_{H^N} ‖g₂‖²_{X^N} ≲ E_N^{1/2} D_N`.

## Main results

* `IsPowerLawNonCutoff.exists_lintegral_spatialGraphComponent_mixed_le`: integrability of one
  ordinary and two collision slice norms.
* `IsPowerLawNonCutoff.exists_spatialComponentGraphPairing_mixed_le`: the bound for one Leibniz
  term, in both orientations.
* `IsPowerLawNonCutoff.exists_spatialEnergyGraphPairing_mixed_le`: the two mixed terms of (6.11).
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))
local notation "I" => PhaseDerivativeIndex
local notation "L" => velocitySliceL2
local notation "J" => velocitySliceDissipation

/-- Each spatial derivative component has `L²` norm at most the energy norm. -/
private theorem AMUXY.JFA.eLpNorm_spatialGraphComponent_le {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (a : I (derivativeOrders N 0)) :
    eLpNorm (u.toEnergy.components a : Phase → ℝ) 2 volume ≤ ‖u.toEnergy‖ₑ := by
  rw [← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.toEnergy.components a)

/-- Each spatial derivative component has integrated collision energy at most the total dissipation.
-/
private theorem AMUXY.JFA.sliceDissipation_spatialGraphComponent_le {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (a : I (derivativeOrders N 0)) :
    sliceDissipation K (u.toEnergy.components a) ≤ phaseDissipation K u.toEnergy :=
  Finset.single_le_sum (f := fun b => sliceDissipation K (u.toEnergy.components b))
    (fun _ _ => bot_le) (Finset.mem_univ a)

/-- The `L²_x` norm of the slice `L²_v` norms of a component is at most the energy norm. -/
private theorem AMUXY.JFA.velocitySliceL2_integrated {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (a : I (derivativeOrders N 0)) :
    (∫⁻ x : V, L K (u.toEnergy.components a) x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ‖u.toEnergy‖ₑ := by
  obtain ⟨hm, h₂, hD⟩ := finite_spatialGraphComponent u a
  rw [lintegral_velocitySliceL2_sq hm h₂ hD, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  exact eLpNorm_spatialGraphComponent_le u a

/-- The `L²_x` norm of the slice collision norms of a component is at most the dissipation norm. -/
private theorem AMUXY.JFA.velocitySliceDissipation_integrated {K : CollisionKernel 3} {N : ℕ}
    (u : W K N) (a : I (derivativeOrders N 0)) :
    (∫⁻ x : V, J K (u.toEnergy.components a) x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ‖u.coordinates.snd‖ₑ := by
  obtain ⟨hm, h₂, hD⟩ := finite_spatialGraphComponent u a
  rw [lintegral_velocitySliceDissipation_sq hm h₂ hD, ← phaseDissipation_root_eq_coordinates]
  exact ENNReal.rpow_le_rpow (sliceDissipation_spatialGraphComponent_le u a) (by norm_num)

/-- For a component with at least two spare spatial derivatives, the slice norms `‖g(x, ·)‖_{L²_v}`
and `|||g(x, ·)|||` are bounded uniformly in `x` by the energy and dissipation norms: the embedding
`H²_x ⊂ L^∞_x` and Lemma 4.2. -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_velocitySlice_spatialGraphComponent_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {N : ℕ} (u : W K N) (a : I (derivativeOrders N 0)),
      (∑ i, a.val i) + 2 ≤ N →
      ∀ᵐ x ∂(volume : Measure V),
        L K (u.toEnergy.components a) x ≤ C * ‖u.toEnergy‖ₑ ∧
        J K (u.toEnergy.components a) x ≤ C * ‖u.coordinates.snd‖ₑ := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_velocitySlice_spatialComponents_le hsoft
  refine ⟨C, hC, fun {N} u a ha => ?_⟩
  have h := hBound (spatialUnitGraph u) a ha
  rw [spatialComponents_spatialUnitGraph, phaseDissipation_root_eq_coordinates] at h
  have he₁ : ‖(spatialUnitGraph u).toEnergy‖ₑ = ‖u.toEnergy‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, (spatialUnitGraph_invariant u).2.1]
  have he₂ : ‖(spatialUnitGraph u).coordinates.snd‖ₑ = ‖u.coordinates.snd‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg ENNReal.ofReal (spatialUnitGraph_invariant u).2.2
  rwa [he₁, he₂] at h

/-- The product of one ordinary slice norm and two collision slice norms
is integrable with the mixed spatial norm bound. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_spatialGraphComponent_mixed_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ u v w : W K N,
      ∀ a b c : I (derivativeOrders N 0), (∑ j, (a.val + b.val) j) ≤ N →
      (∫⁻ x : V, L K (u.toEnergy.components a) x * J K (v.toEnergy.components b) x *
        J K (w.toEnergy.components c) x) ≤
      C * ‖u.toEnergy‖ₑ * ‖v.coordinates.snd‖ₑ * ‖w.coordinates.snd‖ₑ := by
  obtain ⟨C, hC, hEmb⟩ := hK.exists_velocitySlice_spatialGraphComponent_le hsoft
  refine ⟨C, hC, fun {N} hN u v w a b c hab => ?_⟩
  let A := L K (u.toEnergy.components a)
  let B := J K (v.toEnergy.components b)
  let C' := J K (w.toEnergy.components c)
  have hu := finite_spatialGraphComponent u a
  have hv := finite_spatialGraphComponent v b
  have hw := finite_spatialGraphComponent w c
  have hAm : AEMeasurable A volume := aemeasurable_velocitySliceL2 hu.1 hu.2.1 hu.2.2
  have hBm : AEMeasurable B volume := aemeasurable_velocitySliceDissipation hv.1 hv.2.1 hv.2.2
  have hCm : AEMeasurable C' volume := aemeasurable_velocitySliceDissipation hw.1 hw.2.1 hw.2.2
  have hA := velocitySliceL2_integrated u a
  have hB := velocitySliceDissipation_integrated v b
  have hC' := velocitySliceDissipation_integrated w c
  have hlow : (∑ j, a.val j) + 2 ≤ N ∨ (∑ j, b.val j) + 2 ≤ N := by
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hab
    omega
  rcases hlow with ha | hb
  · have h := lintegral_three_mul_le (ENNReal.mul_ne_top hC enorm_ne_top)
      ((hEmb u a ha).mono fun _ hx => hx.1) hBm hCm
    exact h.trans (mul_le_mul' (mul_le_mul' le_rfl hB) hC')
  · have h := lintegral_three_mul_le (ENNReal.mul_ne_top hC enorm_ne_top)
      ((hEmb v b hb).mono fun _ hx => hx.2) hAm hCm
    calc
      _ = ∫⁻ x : V, (B x * A x) * C' x :=
        lintegral_congr (fun x => congrArg (· * C' x) (mul_comm (A x) (B x)))
      _ ≤ (C * ‖v.coordinates.snd‖ₑ) * ‖u.toEnergy‖ₑ * ‖w.coordinates.snd‖ₑ :=
        h.trans (mul_le_mul' (mul_le_mul' le_rfl hA) hC')
      _ = _ := by ac_rfl

/-- Both orientations of a mixed Leibniz term use the ordinary
spatial norm of the macroscopic factor and dissipation on the other
input and test. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialComponentGraphPairing_mixed_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ u v w : W K N,
      ∀ a b c : I (derivativeOrders N 0), (∑ j, (a.val + b.val) j) ≤ N →
      let f := spatialMacroPart hK u
      let M := C * ‖f.toEnergy‖ₑ * ‖v.coordinates.snd‖ₑ * ‖w.coordinates.snd‖ₑ
      ‖spatialComponentGraphPairing hK hγ ![a, b, c] ![f, v, w]‖ₑ ≤ M ∧
        ‖spatialComponentGraphPairing hK hγ ![b, a, c] ![v, f, w]‖ₑ ≤ M := by
  obtain ⟨A, hA, hMacro⟩ := hK.exists_velocitySlice_macroPart_dissipation_le
  obtain ⟨B, hB, hBound⟩ := hK.exists_enorm_globalCollisionForm_le_mixed hsoft hγ hA
  obtain ⟨C, hC, hProd⟩ := hK.exists_lintegral_spatialGraphComponent_mixed_le hsoft
  refine ⟨B * C, ENNReal.mul_ne_top hB hC, fun {N} hN u v w a b c hab => ?_⟩
  intro f M
  let F := (f.toEnergy.components a : Phase → ℝ)
  let G := (v.toEnergy.components b : Phase → ℝ)
  let H := (w.toEnergy.components c : Phase → ℝ)
  let Z (x : V) := L K F x * J K G x * J K H x
  have hZ := hProd hN f v w a b c hab
  have h₁ : ∀ᵐ x ∂(volume : Measure V),
      ‖spatialCollisionIntegrand hK hγ F G H x‖ₑ ≤ B * Z x := by
    filter_upwards [hMacro u a] with x hx
    exact ((hBound ![velocitySlice K F x, velocitySlice K G x, velocitySlice K H x]).1 hx).trans_eq
      (by change B * (L K F x * J K G x) * J K H x = B * Z x; rw [mul_assoc])
  have h₂ : ∀ᵐ x ∂(volume : Measure V),
      ‖spatialCollisionIntegrand hK hγ G F H x‖ₑ ≤ B * Z x := by
    filter_upwards [hMacro u a] with x hx
    exact ((hBound ![velocitySlice K G x, velocitySlice K F x, velocitySlice K H x]).2 hx).trans_eq
      (by change B * (J K G x * L K F x) * J K H x = B * Z x
          unfold Z
          ac_rfl)
  have hFinal : (∫⁻ x, B * Z x) ≤ M := by
    rw [lintegral_const_mul' _ _ hB]
    exact (mul_le_mul' le_rfl hZ).trans_eq (by unfold M; ac_rfl)
  exact ⟨(enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae h₁).trans hFinal),
    (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae h₂).trans hFinal)⟩

/-- The two mixed spatial energy terms in (6.11) use one
macroscopic energy norm and two collision norms. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialEnergyGraphPairing_mixed_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v w : W K N,
      let f := spatialMacroPart hK u
      let M := C * ‖f.toEnergy‖ * phaseCollisionNorm v * phaseCollisionNorm w
      ‖spatialEnergyGraphPairing hK hγ ![f, v, w]‖ ≤ M ∧
        ‖spatialEnergyGraphPairing hK hγ ![v, f, w]‖ ≤ M := by
  let A := I (derivativeOrders N 0)
  let coeff (a : A) (b : ↥(Finset.Iic a.val)) := phaseLeibnizCoefficient a.val b.val
  let B : ℝ≥0∞ := ∑ a : A, ∑ b : ↥(Finset.Iic a.val), (coeff a b : ℝ≥0∞)
  have hB : B ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun a _ => ENNReal.sum_ne_top.mpr fun b _ => ENNReal.natCast_ne_top _
  obtain ⟨C, hC, hBound⟩ := hK.exists_spatialComponentGraphPairing_mixed_le hsoft hγ
  refine ⟨(B * C).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro u v w f M
  let Y := C * ‖f.toEnergy‖ₑ * ‖v.coordinates.snd‖ₑ * ‖w.coordinates.snd‖ₑ
  let P (z : Fin 3 → W K N) (a : A) (b : ↥(Finset.Iic a.val)) :=
    spatialComponentGraphPairing hK hγ (spatialLeibnizIndices a b) z
  have hvec (a : A) (b : ↥(Finset.Iic a.val)) :
      (![spatialLeibnizIndices a b 0, spatialLeibnizIndices a b 1, spatialLeibnizIndices a b 2] :
        Fin 3 → A) = spatialLeibnizIndices a b := by
    funext j
    fin_cases j <;> rfl
  have hEstimate (z : Fin 3 → W K N) (hz : ∀ a b, ‖P z a b‖ₑ ≤ Y) :
      ‖spatialEnergyGraphPairing hK hγ z‖ ≤ M := by
    have h : ‖spatialEnergyGraphPairing hK hγ z‖ₑ ≤ B * Y := by
      unfold spatialEnergyGraphPairing
      refine (enorm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ a : A, (∑ b : ↥(Finset.Iic a.val), (coeff a b : ℝ≥0∞) * Y) := by
          refine Finset.sum_le_sum fun a _ => (enorm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun b _ => ?_
          rw [enorm_mul, ← ofReal_norm, Real.norm_of_nonneg (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
          exact mul_le_mul' le_rfl (hz a b)
        _ = B * Y := by
          unfold B
          simp only [Finset.sum_mul]
    have hY : Y ≠ ⊤ := by unfold Y; finiteness
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hB hY) h
    change ‖spatialEnergyGraphPairing hK hγ z‖ ≤
      (B * C).toReal * ‖f.toEnergy‖ * ‖v.coordinates.snd‖ * ‖w.coordinates.snd‖
    simpa only [Y, ENNReal.toReal_mul, toReal_enorm, mul_assoc] using hh
  constructor
  · apply hEstimate
    intro a b
    let i := spatialLeibnizIndices a b
    have h := (hBound hN u v w (i 0) (i 1) (i 2) (spatialLeibnizIndices_total a b)).1
    rwa [show (![i 0, i 1, i 2] : Fin 3 → A) = i from hvec a b] at h
  · apply hEstimate
    intro a b
    have hab := spatialLeibnizIndices_total a b
    rw [add_comm] at hab
    let i := spatialLeibnizIndices a b
    have h := (hBound hN u v w (i 1) (i 0) (i 2) hab).2
    rwa [show (![i 0, i 1, i 2] : Fin 3 → A) = i from hvec a b] at h

end KineticTheory.Boltzmann
