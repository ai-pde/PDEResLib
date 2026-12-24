import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedBlocks.SeparatedRegularCancellationBound
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.AnnularLowKineticFactor
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.WeakForm.SchwartzTruncation
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.SeparatedCutoffAssembly
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Calculations.RadialCutoff
import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.BernsteinL2

/-!
# Low kinetic block in the separated cancellation estimate

The multiplier bound for the weak-form product difference is uniform
in the angular cutoff and gives the rate in He, Lemma 2.1, Step 2.
-/

open MeasureTheory Metric Set Filter
open scoped Convolution ENNReal FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The cutoff cancellation convolution for the singular low block has
the factor N^(-(d+γ)) on the incoming shell of scale N. -/
theorem HasAngularTailBound.exists_enorm_integral_low_cancellationKernel_convolution_mul_le
    {d : ℕ} [NeZero d] {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs : s < 1) (χ : Besov.Cutoff (Vel d))
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) {γ : ℝ} (hγ : -(d : ℝ) < γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ j : ℕ, ∀ {ε : ℝ}, 0 < ε → ε < Real.pi / 2 →
      ∀ φ : ℝ → ℝ, Measurable φ → Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)) →
      (∀ ξ, 𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ)) ξ =
        separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel d => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v)) ξ) →
      ∀ {g : Vel d → ℂ}, Integrable g → Function.support (𝓕 g) ⊆ separatedInputShell j →
      ∀ f : 𝓢(Vel d, ℂ),
      let S : Vel d → ℂ := fun z => (cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)
      ‖∫ v, (S ⋆[ContinuousLinearMap.mul ℂ ℂ] g) v * f v‖ₑ ≤
        B * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-((d : ℝ) + γ))) *
          (eLpNorm g 2 volume * eLpNorm f 2 volume) := by
  let β := (d : ℝ) + γ
  have hβ : 0 < β := by dsimp [β]; linarith
  obtain ⟨A, hA, H⟩ := exists_norm_sub_fourier_low_kineticPower_le χ hγ
  obtain ⟨D, hD, hCan⟩ :=
    h.exists_enorm_integral_separated_cancellationKernel_convolution_mul_le hs
  let M : ℝ := A * (2 : ℝ) ^ β
  have hM : 0 ≤ M := by positivity
  refine ⟨D * ENNReal.ofReal M, ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top, ?_⟩
  intro j ε hε hεπ φ hφ hΦ hRep g hg hShell f
  let R := (2 : ℝ) ^ j
  have hR : 0 < R := pow_pos two_pos _
  -- On the shell `‖ξ‖ ≥ R / 2`, so the Fourier profile of `|v|^γ χ₀` is `O(R^{-(d+γ)})`
  -- Lipschitz along dilations.
  have hF (ξ : Vel d) (hξ : ξ ∈ separatedInputShell j) (c : ℝ) (hc : 1 / 2 ≤ c) (hc₁ : c ≤ 1) :
      ‖𝓕 (fun v : Vel d => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v) (c • ξ) -
        𝓕 (fun v : Vel d => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v) ξ‖ ≤
        (M * R ^ (-β)) * (1 - c) := by
    have hJ : ‖ξ‖ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)
      nlinarith [Real.sqrt_nonneg (1 + ‖ξ‖ ^ 2)]
    have hbound := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < R / 2)
      (hξ.1.trans hJ) (neg_nonpos.mpr hβ.le)
    refine (H c hc hc₁ ξ).trans ?_
    change A * (1 - c) * (Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ (-β) ≤ M * R ^ (-β) * (1 - c)
    calc
      _ ≤ A * (1 - c) * (R / 2) ^ (-β) := by gcongr
      _ = _ := by
        rw [Real.div_rpow hR.le (by norm_num), Real.rpow_neg (show 0 ≤ (2 : ℝ) by norm_num),
          div_inv_eq_mul]
        unfold M
        ring
  have hb := hCan hρ j (by positivity) hF hε hεπ φ hφ hΦ hRep hg hShell f
  refine hb.trans_eq ?_
  rw [ENNReal.ofReal_mul hM, show β = γ + (d : ℝ) from add_comm _ _]
  ac_rfl

/-- The physical cutoff product difference for the annular low kinetic block
has the uniform cancellation gain in He, Lemma 2.1, Step 2. The radial
Littlewood–Paley cutoff can be chosen using `Besov.Cutoff.exists_radial`. -/
theorem HasAngularTailBound.exists_enorm_integral_low_cutoff_productDifference_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hd : 2 ≤ d) (hs : s < 1) (χ : Besov.Cutoff (Vel d))
    (hχ : ∀ (A : Vel d ≃ₗᵢ[ℝ] Vel d) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) {γ : ℝ} (hγ : -(d : ℝ) < γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ j : ℕ, ∃ φ : ℝ → ℝ,
      IsSeparatedKineticProfile ρ j (fun v : Vel d => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v) φ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < Real.pi / 2 →
      ∀ {g p : Vel d → ℝ}, Integrable g → Measurable p →
        Function.support (𝓕 (fun v => (g v : ℂ))) ⊆ separatedInputShell j →
      ∀ P : 𝓢(Vel d, ℂ), (∀ v, P v = (p v : ℂ)) →
      ‖(↑(∫ vs, g vs * ∫ v, ∫ σ : sphere (0 : Vel d) 1,
        φ ‖v - vs‖ * (K.angularTruncation ε).ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
          (p (postVel v vs σ) - p v) ∂sphereMeasure d) : ℂ)‖ₑ ≤
        B * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-((d : ℝ) + γ))) *
          (eLpNorm (fun v => (g v : ℂ)) 2 volume * eLpNorm P 2 volume) := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨B, hB, H⟩ := h.exists_enorm_integral_low_cancellationKernel_convolution_mul_le
    hs χ hρ hγ
  refine ⟨B, hB, fun j => ?_⟩
  obtain ⟨φ, hc, hi, he, hF⟩ := exists_real_profile_fourier_annular_low_kineticPower χ hχ hρ hγ j
  refine ⟨φ, ⟨hc, hi, he⟩, ?_⟩
  intro ε hε hεπ g p hg hp hshell P hP
  have hG : Integrable (fun v => (g v : ℂ)) := Complex.ofRealCLM.integrable_comp hg
  rw [h.integral_cutoff_productDifference_eq_fourier hforward hd hε hεπ φ
    hc.measurable hi hg hp P hP, ← h.integral_cancellationKernel_convolution_mul_eq
    hε hεπ φ hc.measurable hi hG P]
  exact H j hε hεπ φ hc.measurable hi hF hG hshell P

/-- The low-block product difference `D₂` with the dyadic test-product
factor of He, Lemma 2.1(4). The hypotheses on the two incoming Fourier
supports are satisfied by their Littlewood–Paley blocks. -/
theorem HasAngularTailBound.exists_enorm_partnerProductDifference_low_dyadic_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hs : s < 1) (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) {γ : ℝ} (hγ : -3 < γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ j : ℕ, ∃ φ : ℝ → ℝ,
      IsSeparatedKineticProfile ρ j (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v) φ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < Real.pi / 2 → ∀ l : ℕ,
      ∀ {g : Vel 3 → ℝ}, Integrable g →
        Function.support (𝓕 (fun v => (g v : ℂ))) ⊆ separatedInputShell j →
      ∀ H T : 𝓢(Vel 3, ℂ), (∀ v, (H v).im = 0) → (∀ v, (T v).im = 0) →
      (∀ ξ, 𝓕 (H : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * (2 : ℝ) ^ l) →
      ‖partnerProductDifference (K.angularTruncation ε) φ g (fun v => (H v).re) T‖ₑ ≤
        B * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-(3 + γ))) *
          ENNReal.ofReal (((2 : ℝ) ^ l) ^ (3 / 2 : ℝ)) *
          (eLpNorm g 2 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  obtain ⟨B, hB, hb⟩ := h.exists_enorm_integral_low_cutoff_productDifference_le hforward
    (by decide) hs χ hχ hρ (by simpa using hγ)
  -- `D` is the constant of the `L²` Bernstein bound for the test product `H T`.
  let D : ℝ≥0∞ := volume (ball (0 : Vel 3) 1) ^ (1 / 2 : ℝ) *
    ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ))
  have hD : D ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)
      ENNReal.ofReal_ne_top
  refine ⟨B * D, ENNReal.mul_ne_top hB hD, fun j => ?_⟩
  obtain ⟨φ, hφ, hest⟩ := hb j
  refine ⟨φ, hφ, ?_⟩
  intro ε hε hεπ l g hg hsupp H T hH hT hlow
  let Hᵣ := H.postcompCLM Complex.reCLM
  let p (v : Vel 3) := (H v).re * (T v).re
  let P := SchwartzMap.smulLeftCLM ℂ (H : Vel 3 → ℂ) T
  have hP (v : Vel 3) : P v = H v * T v :=
    SchwartzMap.smulLeftCLM_apply_apply H.hasTemperateGrowth T v
  have hp : Measurable p :=
    (Complex.continuous_re.comp H.continuous).measurable.mul
      (Complex.continuous_re.comp T.continuous).measurable
  have hPr (v : Vel 3) : P v = (p v : ℂ) := by
    have heH : ((H v).re : ℂ) = H v := Complex.ext (by simp) (by simp [hH v])
    have heT : ((T v).re : ℂ) = T v := Complex.ext (by simp) (by simp [hT v])
    rw [hP, Complex.ofReal_mul, heH, heT]
  have hng : eLpNorm (fun v => (g v : ℂ)) 2 volume = eLpNorm g 2 volume :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      hg.aestronglyMeasurable (ae_of_all _ fun _ => Complex.norm_real _)
  change ‖partnerProductDifference (K.angularTruncation ε) φ g Hᵣ T‖ₑ ≤ _
  rw [h.partnerProductDifference_angularTruncation_eq_ofReal (by decide) hε hφ.continuous.measurable
    hφ.integrable g Hᵣ T hT]
  have hbound := hest hε hεπ hg hp hsupp P hPr
  rw [hng] at hbound
  -- Bernstein: `‖H T‖_{L²} ≲ L^{3/2} ‖H‖_{L²} ‖T‖_{L²}` for `supp 𝓕 H ⊆ B(0, 2L)`.
  have hBern := FourierL2.eLpNorm_schwartz_mul_le_of_fourier_support_ball H T
    (show 0 < 2 * (2 : ℝ) ^ l by positivity) hlow
  simp_rw [← hP] at hBern
  rw [finrank_euclideanSpace_fin,
    Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (by positivity),
    ENNReal.ofReal_mul (by positivity)] at hBern
  have hmul := mul_le_mul' (le_refl (B * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-(3 + γ)))))
    (mul_le_mul' (le_refl (eLpNorm g 2 volume)) hBern)
  exact hbound.trans (hmul.trans_eq (by dsimp only [D]; ac_rfl))

/-- Angular truncations of a fixed separated low kinetic block converge
to the signed non-cutoff weak form. The finite-frequency profile itself
supplies the hypothesis on the velocity moment. -/
theorem HasAngularTailBound.tendsto_signedWeakCollision_of_separated_low_kineticPower
    {d : ℕ} [NeZero d] {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (χ : Besov.Cutoff (Vel d)) {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    {γ : ℝ} (hγ : -(d : ℝ) < γ) (j : ℕ)
    {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hRep : ∀ z : Vel d, (φ ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
      (𝓕 (fun v : Vel d => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v))) z)
    {g H : Vel d → ℝ} (hg : Integrable g) (hH : Integrable H) (T : 𝓢(Vel d, ℂ)) :
    Tendsto (fun ε => Cutoff.signedWeakCollision (K.angularTruncation ε) φ g H T)
      (𝓝[>] 0) (𝓝 (signedWeakCollision K φ g H T)) := by
  obtain ⟨P, hP⟩ := exists_schwartz_fourierInv_cutoff_low_kineticPower χ hρ hγ j
  refine h.tendsto_signedWeakCollision_angularTruncation_of_schwartz hd hs₀ hs hφ P ?_ hg hH T
  intro z
  rw [hRep, hP]
  rfl

end KineticTheory.Boltzmann.NonCutoff
