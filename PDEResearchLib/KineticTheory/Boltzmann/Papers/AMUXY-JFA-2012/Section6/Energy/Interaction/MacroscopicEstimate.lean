import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.InteractionRowEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.InteractionCombination

/-!
# The integrated macroscopic estimate (6.8)

Lemma 6.3 (p. 994): for `|α| ≤ N − 1`, `N ≥ 3`,
`d/dt {(∂^α r, ∇_x ∂^α(a, −b, c)) + (∂^α b, ∇_x ∂^α a)} + ‖∇_x ∂^α A‖² ≲ ‖g₂‖²_{X^N} + E_N D_N`.
This file sums the three interaction rows over `|α| ≤ N − 1`, combines them with the weights of
`InteractionCombination`, and compares the result with the macroscopic part of the dissipation
`D_N`. The result is the integrated form of (6.8): the interaction functional at time `t` minus its
initial value, plus `c ∫₀ᵗ ‖∇_x A‖²_{H^{N−1}}`, is bounded by the integrated microscopic dissipation
and the nonlinear term `E_N D_N`.

## Main results

* `intervalIntegral_spatialMacroGradientSq_eq_rows`, `scaled_intervalIntegral_macroGradient_le`: the
  gradient in terms of the rows.
* `intervalIntegral_interactionSourceEnvelope_eq`: the source envelope.
* `IsPowerLawNonCutoff.exists_integrated_spatialMacroscopicEstimate`: the estimate (6.8).
-/

open Filter MeasureTheory PDEResLib MultiIndex Set
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- The time integral of the row bound splits into the integrated source envelope, the integrated
microscopic dissipation and an `ε`-multiple of the integrated macroscopic gradient. -/
theorem AMUXY.JFA.intervalIntegral_spatialInteractionRowBound {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (hN : 0 < N) {T t : ℝ} (ht : t ∈ Ioo 0 T)
    {u : ℝ → W K N} (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (K₀ ε M : ℝ) (L : H N → ℝ)
    (hL : IntegrableOn (fun t => L (u t).toEnergy) (Ioo 0 T)) :
    (∫ x in 0..t, spatialInteractionRowBound hN K₀ ε M L (u x)) =
      K₀ * (∫ x in 0..t, interactionSourceEnvelope M (u x)) +
        (4 * ε)⁻¹ * (2 * (∫ x in 0..t, L (u x).toEnergy) +
          K₀ * (∫ x in 0..t, spatialMicroscopicDissipation (u x))) +
        ε * (K₀ * ((∫ x in 0..t, spatialMicroscopicDissipation (u x)) +
          (∫ x in 0..t, spatialMacroGradientSq hN (u x).toEnergy))) := by
  let hD := intervalIntegrable_of_integrableOn_prefix ht
    (integrable_spatialMicroscopicDissipation hK hu)
  let hG := intervalIntegrable_of_integrableOn_prefix ht (integrableOn_spatialMacroGradientSq hN hu)
  let hR := intervalIntegrable_of_integrableOn_prefix ht (integrableOn_interactionSourceEnvelope
    hK hu M)
  let hL' := intervalIntegrable_of_integrableOn_prefix ht hL
  unfold spatialInteractionRowBound
  rw [intervalIntegral.integral_add ((hR.const_mul _).add
      (((hL'.const_mul _).add (hD.const_mul _)).const_mul _)) (((hD.add hG).const_mul
        _).const_mul _),
    intervalIntegral.integral_add (hR.const_mul _) (((hL'.const_mul _).add (hD.const_mul
      _)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hL'.const_mul _) (hD.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hD hG]

/-- The interaction functional is the `δ`-weighted density row plus the momentum and temperature
rows, summed over the interaction indices. -/
private theorem AMUXY.JFA.spatialMacroInteraction_eq_rows {N : ℕ} (hN : 0 < N) (δ : ℝ) (u : H N) :
    spatialMacroInteraction hN δ u =
      δ * (∑ a : InteractionIndex N, spatialScalarInteractionBilin
        (interactionIndex_lt hN a) .mass MacroMomentIdx.linear u u) +
      (∑ a : InteractionIndex N, spatialMomentumInteractionBilin (interactionIndex_lt hN a) u u) +
      (∑ a : InteractionIndex N, spatialScalarInteractionBilin
        (interactionIndex_lt hN a) .energy MacroMomentIdx.cubic u u) := by
  simp only [spatialMacroInteraction, spatialMacroInteractionBilin, sum_apply,
    add_apply, smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- The integrated macroscopic gradient is the sum over the three hydrodynamic rows. -/
private theorem AMUXY.JFA.intervalIntegral_spatialMacroGradientSq_eq_rows
    {K : CollisionKernel 3} {N : ℕ} (hN' : 0 < N) {T t : ℝ} (ht : t ∈ Ioo 0 T)
    {u : ℝ → W K N} (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    (∫ τ in 0..t, spatialMacroGradientSq hN' (u τ).toEnergy) =
      (∫ τ in 0..t, spatialMacroGradientRowSq hN' .mass (u τ).toEnergy) +
      (∫ τ in 0..t, spatialMacroMomentumGradientSq hN' (u τ).toEnergy) +
      (∫ τ in 0..t, spatialMacroGradientRowSq hN' .energy (u τ).toEnergy) := by
  let hGa := intervalIntegrable_of_integrableOn_prefix ht (integrableOn_spatialMacroGradientRowSq
    hN' hu .mass)
  let hGb := intervalIntegrable_of_integrableOn_prefix ht
    (integrableOn_spatialMacroMomentumGradientSq hN' hu)
  let hGc := intervalIntegrable_of_integrableOn_prefix ht (integrableOn_spatialMacroGradientRowSq
    hN' hu .energy)
  simp only [spatialMacroGradientSq_eq_rows]
  rw [intervalIntegral.integral_add (hGa.add hGb) hGc, intervalIntegral.integral_add hGa hGb]

/-- Compare the integrated coefficient gradient with the integrated sum of rows. -/
private theorem AMUXY.JFA.scaled_intervalIntegral_macroGradient_le
    {K : CollisionKernel 3} {N : ℕ} (hN' : 0 < N) {T t c G : ℝ}
    (ht : t ∈ Ioo 0 T) {u : ℝ → W K N} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hc : 0 ≤ c) (hG : 0 ≤ G)
    (hCoeff : ∀ v : W K N, (spatialMacroCoefficientGradient v).toReal ^ 2 ≤
      G * spatialMacroGradientSq hN' v.toEnergy) :
    c / (G + 1) * (∫ τ in 0..t, (spatialMacroCoefficientGradient (u τ)).toReal ^ 2) ≤
      c * (∫ τ in 0..t, spatialMacroGradientSq hN' (u τ).toEnergy) := by
  let S := ∫ τ in 0..t, spatialMacroGradientSq hN' (u τ).toEnergy
  have hS : 0 ≤ S := intervalIntegral.integral_nonneg ht.1.le fun _ _ => by
    unfold spatialMacroGradientSq
    positivity
  have hCoeffI : (∫ τ in 0..t, (spatialMacroCoefficientGradient (u τ)).toReal ^ 2) ≤
      G * S := by
    dsimp only [S]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht.1.le
      (intervalIntegrable_of_integrableOn_prefix ht (memLp_spatialMacroCoefficientGradient_toReal
        hu).integrable_sq)
      ((intervalIntegrable_of_integrableOn_prefix ht (integrableOn_spatialMacroGradientSq hN'
        hu)).const_mul _)
      (fun x _ => hCoeff (u x))
  change _ ≤ c * S
  calc
    _ ≤ c / (G + 1) * (G * S) := mul_le_mul_of_nonneg_left hCoeffI (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hS
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity : 0 < G + 1)).2 (by linarith)

/-- The interaction source is the microscopic dissipation plus a weighted remainder. -/
private theorem AMUXY.JFA.intervalIntegral_interactionSourceEnvelope_eq {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} {T t M : ℝ}
    (ht : t ∈ Ioo 0 T) {u : ℝ → W K N} (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    (∫ τ in 0..t, interactionSourceEnvelope M (u τ)) =
      (∫ τ in 0..t, spatialMicroscopicDissipation (u τ)) +
        M ^ 2 * (∫ τ in 0..t, spatialMacroMicroDissipation (u τ)) := by
  unfold interactionSourceEnvelope
  rw [intervalIntegral.integral_add
    (intervalIntegrable_of_integrableOn_prefix ht (integrable_spatialMicroscopicDissipation hK
      hu))
    ((intervalIntegrable_of_integrableOn_prefix ht
      (integrable_spatialMacroMicroDissipation hK hu)).const_mul _),
        intervalIntegral.integral_const_mul]

/-- Lemma 6.3, (6.8) (p. 994), in integrated form and summed over `|α| ≤ N − 1`: there are
`δ, η > 0` and `C` such that, along a local solution with moment primitives and `‖u(t)‖ ≤ M`, the
interaction functional `I_δ` satisfies
`I_δ(u(t)) − I_δ(u₀) + η ∫₀ᵗ ‖∇_x A‖²_{H^{N−1}} ≤ C (∫₀ᵗ ‖g₂‖²_{X^N} + M² ∫₀ᵗ D_N)`. The three rows
(a)–(c) of the proof are combined with the density row weighted by `δ`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_integrated_spatialMacroscopicEstimate
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    let hN' : 0 < N := by omega
    ∃ δ η C : ℝ, 0 < δ ∧ 0 < η ∧ 0 ≤ C ∧
      ∀ {T M : ℝ} (u₀ : H N) (u : ℝ → W K N), MemLp u 2 (volume.restrict (Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ M) →
      SpatialMomentPrimitives hK hsoft hγ hN T u₀ u →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        spatialMacroInteraction hN' δ (u t).toEnergy - spatialMacroInteraction hN' δ u₀ +
          η * (∫ τ in 0..t, (spatialMacroCoefficientGradient (u τ)).toReal ^ 2) ≤
        C * ((∫ τ in 0..t, spatialMicroscopicDissipation (u τ)) +
          M ^ 2 * (∫ τ in 0..t, spatialMacroMicroDissipation (u τ))) := by
  intro hN'
  obtain ⟨A, hA, hForcing⟩ := hK.exists_interactionSource_sq_bounds hsoft hγ hN
  obtain ⟨B, hB, hMoment⟩ := hK.exists_interactionMoment_sq_bounds (N := N)
  obtain ⟨G, hG, hCoeff⟩ := exists_spatialMacroCoefficientGradient_sq_le (K := K) hN'
  let K₀ : ℝ := Fintype.card (InteractionIndex N) * 9 * (A + B)
  have hK₀ : 0 ≤ K₀ := by positivity
  have hKA (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 9) :
      (Fintype.card (InteractionIndex N) : ℝ) * k * A ≤ K₀ := by
    unfold K₀
    gcongr
    exact le_add_of_nonneg_right hB
  have hKB (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 9) :
      (Fintype.card (InteractionIndex N) : ℝ) * k * B ≤ K₀ := by
    unfold K₀
    gcongr
    exact le_add_of_nonneg_left hA
  obtain ⟨δ, εa, εb, c, C, hδ, hεa, hεb, hc, hC, hCombine⟩ :=
    exists_macroInteraction_row_combination hK₀
  refine ⟨δ, c / (G + 1), C * (1 + K₀), hδ, by positivity, by positivity,
    fun {T M} u₀ u hu hM hPrim => ?_⟩
  let density := spatialMacroMomentumGradientSq hN'
  let d (a : InteractionIndex N) (j : Fin 3) (v : H N) :=
    ‖spatialMacroPolynomialGradient (interactionIndex_lt hN' a) v (.mom j) j‖ ^ 2
  have hDensity := ae_summed_scalarInteraction hK hsoft hγ hN hN' u₀ u hu hM hPrim hεa
    .mass MacroMomentIdx.linear
    (fun v a j => (spatialFluxDivergenceCLM_macro_density_energy hK v (interactionIndex_lt hN' a)
      j).1)
    hA hK₀ (hKA 3 (by norm_num) (by norm_num)) (hKB 3 (by norm_num) (by norm_num)) d density
    (integrableOn_spatialMacroMomentumGradientSq hN' hu) (sum_diagonal_macroMomentumGradientSq_le
      hN')
    (fun v a j => (hForcing v a.val (interactionIndex_lt hN' a)).1 (.linear j))
    (fun v a j => (hMoment v a.val (interactionIndex_lt hN' a) j j).2.1)
    (fun v a => (hForcing v a.val (interactionIndex_lt hN' a)).2.2 .mass)
  have hTemperature := ae_summed_scalarInteraction hK hsoft hγ hN hN' u₀ u hu hM hPrim hεb
    .energy MacroMomentIdx.cubic
    (fun v a j => (spatialFluxDivergenceCLM_macro_density_energy hK v (interactionIndex_lt hN' a)
      j).2)
    hA hK₀ (hKA 3 (by norm_num) (by norm_num)) (hKB 3 (by norm_num) (by norm_num))
    (fun _ _ _ => 0) (fun _ => 0) (integrable_zero ℝ ℝ _) (by simp)
    (fun v a j => (hForcing v a.val (interactionIndex_lt hN' a)).1 (.cubic j))
    (fun v a j => by simpa only [mul_zero, zero_add] using
      (hMoment v a.val (interactionIndex_lt hN' a) j j).1)
    (fun v a => (hForcing v a.val (interactionIndex_lt hN' a)).2.2 .energy)
  have hMomentum := ae_summed_momentumInteraction hK hsoft hγ hN hN' u₀ u hu hM hPrim hεb
    hA hK₀ (hKA 9 (by norm_num) le_rfl) (hKB 9 (by norm_num) le_rfl)
    (fun v a j => (hForcing v a.val (interactionIndex_lt hN' a)).2.1 j.1 j.2)
    (fun v a j => (hMoment v a.val (interactionIndex_lt hN' a) j.1 j.2).2.2)
    (fun v a j => (hForcing v a.val (interactionIndex_lt hN' a)).2.2 (.mom j.1))
  filter_upwards [hDensity, hMomentum, hTemperature,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t hda hdb hdc ht
  let D := ∫ τ in 0..t, spatialMicroscopicDissipation (u τ)
  let R := ∫ τ in 0..t, interactionSourceEnvelope M (u τ)
  let Ga := ∫ τ in 0..t, spatialMacroGradientRowSq hN' .mass (u τ).toEnergy
  let Gb := ∫ τ in 0..t, spatialMacroMomentumGradientSq hN' (u τ).toEnergy
  let Gc := ∫ τ in 0..t, spatialMacroGradientRowSq hN' .energy (u τ).toEnergy
  have hGrad : (∫ τ in 0..t, spatialMacroGradientSq hN' (u τ).toEnergy) = Ga + Gb + Gc :=
    intervalIntegral_spatialMacroGradientSq_eq_rows hN' ht hu
  rw [intervalIntegral_spatialInteractionRowBound hK hN' ht hu K₀ εa M density
    (integrableOn_spatialMacroMomentumGradientSq hN' hu), hGrad] at hda
  rw [intervalIntegral_spatialInteractionRowBound hK hN' ht hu K₀ εb M (fun _ => 0)
    (integrable_zero ℝ ℝ _), hGrad, intervalIntegral.integral_zero, mul_zero, zero_add] at hdb hdc
  have hPos {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ ∫ x in 0..t, f x :=
    intervalIntegral.integral_nonneg ht.1.le fun x _ => hf x
  have hD₀ : 0 ≤ D := hPos fun _ => by unfold spatialMicroscopicDissipation; positivity
  have hR₀ : 0 ≤ R := hPos fun _ => nonneg_interactionSourceEnvelope M _
  have hDR : D ≤ R := intervalIntegral.integral_mono_on ht.1.le
    (intervalIntegrable_of_integrableOn_prefix ht (integrable_spatialMicroscopicDissipation hK hu))
    (intervalIntegrable_of_integrableOn_prefix ht (integrableOn_interactionSourceEnvelope hK hu M))
    fun x _ => by
      exact le_add_of_nonneg_right (show 0 ≤ M ^ 2 * spatialMacroMicroDissipation (u x) by
        unfold spatialMacroMicroDissipation spatialMicroscopicDissipation
        positivity)
  have h' := hCombine _ _ _ Ga Gb Gc D (K₀ * R)
    (hPos fun _ => by unfold spatialMacroGradientRowSq; positivity)
    (hPos fun _ => by unfold spatialMacroMomentumGradientSq; positivity)
    (hPos fun _ => by unfold spatialMacroGradientRowSq; positivity)
    hD₀ (mul_nonneg hK₀ hR₀) hda hdb hdc
  have hScaled := scaled_intervalIntegral_macroGradient_le hN' ht hu hc.le hG hCoeff
  rw [hGrad] at hScaled
  have hR_eq := intervalIntegral_interactionSourceEnvelope_eq (M := M) hK ht hu
  rw [← hR_eq, spatialMacroInteraction_eq_rows, spatialMacroInteraction_eq_rows]
  nlinarith only [h', hScaled, mul_le_mul_of_nonneg_left hDR hC]

end KineticTheory.Boltzmann
