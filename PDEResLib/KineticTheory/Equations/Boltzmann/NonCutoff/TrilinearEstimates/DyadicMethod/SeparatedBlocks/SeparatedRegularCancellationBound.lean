import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Decompositions.FrequencyDecomposition
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.CancellationLemma.CancellationKernelBound

/-!
# Cancellation of separated kinetic blocks on the incoming shell

He, Lemma 2.1, Step 2: on the shell `separatedInputShell j` the annular cutoff of the separated
kinetic symbol is invisible to the dilations `ξ ↦ c ξ`, `1/2 ≤ c ≤ 1`, so a Lipschitz bound on
the unlocalized Fourier profile controls the cancellation pairing. The first theorem is the
common step; the other two apply it to high physical blocks and to Schwartz profiles.
-/

open MeasureTheory Metric
open scoped Convolution ENNReal FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The cancellation pairing for a separated kinetic symbol. If the unlocalized Fourier profile
`F` satisfies `‖F (c ξ) - F ξ‖ ≤ a (1 - c)` on the shell for `1/2 ≤ c ≤ 1`, the cutoff
cancellation pairing on an incoming block supported in the shell is bounded by `a`, uniformly
in the angular cutoff and the scale. -/
theorem HasAngularTailBound.exists_enorm_integral_separated_cancellationKernel_convolution_mul_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs : s < 1) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, AnnularCutoff.IsProfile ρ →
      ∀ (j : ℕ) {F : Vel d → ℂ} {a : ℝ}, 0 ≤ a →
      (∀ ξ ∈ separatedInputShell j, ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 1 →
        ‖F (c • ξ) - F ξ‖ ≤ a * (1 - c)) →
      ∀ {ε : ℝ}, 0 < ε → ε < Real.pi / 2 →
      ∀ φ : ℝ → ℝ, Measurable φ → Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)) →
      (∀ ξ, 𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ)) ξ = separatedKineticSymbol ρ j F ξ) →
      ∀ {g : Vel d → ℂ}, Integrable g → Function.support (𝓕 g) ⊆ separatedInputShell j →
      ∀ f : 𝓢(Vel d, ℂ),
      let S : Vel d → ℂ := fun z => (cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)
      ‖∫ v, (S ⋆[ContinuousLinearMap.mul ℂ ℂ] g) v * f v‖ₑ ≤
        D * ENNReal.ofReal a * (eLpNorm g 2 volume * eLpNorm f 2 volume) := by
  let D : ℝ≥0∞ := C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) *
    (2 / (2 - 2 * s) * (Real.pi / 2) ^ (2 - 2 * s)))
  refine ⟨D * ENNReal.ofReal (1 / 8), ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top, ?_⟩
  intro ρ hρ j F a ha hF ε hε hεπ φ hφ hΦ hRep g hg hShell f
  -- On the shell the annular cutoff equals one at `ξ` and at `c ξ`.
  have hbound (ξ : Vel d) (hξ : 𝓕 g ξ ≠ 0) (c : ℝ) (hc : 1 / 2 ≤ c) (hc₁ : c ≤ 1) :
      ‖𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ)) (c • ξ) - 𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ)) ξ‖ ≤
        a * (1 - c) := by
    obtain ⟨hξ₀, hξ₁⟩ := hShell hξ
    rw [hRep, hRep]
    unfold separatedKineticSymbol
    rw [sub_kineticSymbol_smul_eq_of_scaled_annular_cutoff hρ (pow_pos two_pos j) hξ₀ hξ₁ hc hc₁]
    exact hF ξ (hShell hξ) c hc hc₁
  have hb := h.enorm_integral_cancellationKernel_convolution_mul_le hs hε hεπ φ hφ hΦ hg f
    (A := fun _ => a) (fun _ => ha) measurable_const hbound
  refine hb.trans_eq ?_
  -- Plancherel for the incoming block.
  change D * (eLpNorm ((a / 8) • (𝓕 g)) 2 volume * eLpNorm f 2 volume) = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity),
    LittlewoodPaleySquare.eLpNorm_fourier_eq_of_integrable hg,
    show a / 8 = 1 / 8 * a by ring, ENNReal.ofReal_mul (by norm_num)]
  ac_rfl

/-- The integrated Fourier contraction for a high physical block of He,
Lemma 2.1, Step 2. The estimate is uniform in the angular cutoff and in
the two scales. -/
theorem HasAngularTailBound.exists_enorm_integral_high_cancellationKernel_convolution_mul_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs : s < 1)
    (P : 𝓢(Vel d, ℂ)) (hPc : HasCompactSupport (P : Vel d → ℂ))
    (hP₀ : (P : Vel d → ℂ) =ᶠ[𝓝 0] fun _ => 0)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) (γ : ℝ) (n : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ j : ℕ, ∀ {L ε : ℝ}, 0 < L → 0 < ε → ε < Real.pi / 2 →
      ∀ φ : ℝ → ℝ, Measurable φ → Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)) →
      (∀ ξ, 𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ)) ξ =
        separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel d => ((‖v‖ ^ γ : ℝ) : ℂ) * P (L⁻¹ • v))) ξ) →
      ∀ {g : Vel d → ℂ}, Integrable g → Function.support (𝓕 g) ⊆ separatedInputShell j →
      ∀ f : 𝓢(Vel d, ℂ),
      let S : Vel d → ℂ := fun z => (cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)
      ‖∫ v, (S ⋆[ContinuousLinearMap.mul ℂ ℂ] g) v * f v‖ₑ ≤
        B * ENNReal.ofReal (L ^ (γ + d - n) * ((2 : ℝ) ^ j) ^ (-(n : ℝ))) *
          (eLpNorm g 2 volume * eLpNorm f 2 volume) := by
  obtain ⟨A, hA, H⟩ := exists_norm_sub_fourier_high_kineticPower_le P hPc hP₀ γ n
  obtain ⟨D, hD, hCan⟩ :=
    h.exists_enorm_integral_separated_cancellationKernel_convolution_mul_le hs
  refine ⟨D * ENNReal.ofReal A, ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top, ?_⟩
  intro j L ε hL hε hεπ φ hφ hΦ hRep g hg hShell f
  have hN : 0 < (2 : ℝ) ^ j := pow_pos two_pos _
  let Q := L ^ (γ + d - n) * ((2 : ℝ) ^ j) ^ (-(n : ℝ))
  have hQ : 0 ≤ Q := by positivity
  have hb := hCan hρ j (mul_nonneg hA hQ) (fun ξ hξ c hc hc₁ =>
    (H hL hN hc hc₁ ξ hξ.1).trans_eq (by ring)) hε hεπ φ hφ hΦ hRep hg hShell f
  refine hb.trans_eq ?_
  rw [ENNReal.ofReal_mul hA]
  ac_rfl

/-- Rapid cancellation for the annular localization of any Schwartz
profile. This includes the Maxwell low block of He, Lemma 2.1(1). -/
theorem HasAngularTailBound.exists_enorm_integral_smooth_cancellationKernel_convolution_mul_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs : s < 1)
    (P : 𝓢(Vel d, ℂ)) {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) (n : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ j : ℕ, ∀ {ε : ℝ}, 0 < ε → ε < Real.pi / 2 →
      ∀ φ : ℝ → ℝ, Measurable φ → Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)) →
      (∀ ξ, 𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ)) ξ =
        separatedKineticSymbol ρ j (𝓕 (P : Vel d → ℂ)) ξ) →
      ∀ {g : Vel d → ℂ}, Integrable g → Function.support (𝓕 g) ⊆ separatedInputShell j →
      ∀ f : 𝓢(Vel d, ℂ),
      let S : Vel d → ℂ := fun z => (cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)
      ‖∫ v, (S ⋆[ContinuousLinearMap.mul ℂ ℂ] g) v * f v‖ₑ ≤
        B * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-(n : ℝ))) *
          (eLpNorm g 2 volume * eLpNorm f 2 volume) := by
  obtain ⟨A, hA, H⟩ := FourierDecayTopOrder.exists_norm_sub_smul_schwartz_le (𝓕 P) n
  obtain ⟨D, hD, hCan⟩ :=
    h.exists_enorm_integral_separated_cancellationKernel_convolution_mul_le hs
  refine ⟨D * ENNReal.ofReal A, ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top, ?_⟩
  intro j ε hε hεπ φ hφ hΦ hRep g hg hShell f
  have hN : 0 < (2 : ℝ) ^ j := pow_pos two_pos _
  let Q := ((2 : ℝ) ^ j) ^ (-(n : ℝ))
  have hQ : 0 ≤ Q := by positivity
  have he : ((2 : ℝ) ^ j)⁻¹ ^ n = Q := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hN.le]
  have hF (ξ : Vel d) (hξ : ξ ∈ separatedInputShell j) (c : ℝ) (hc : 1 / 2 ≤ c)
      (hc₁ : c ≤ 1) : ‖𝓕 (P : Vel d → ℂ) (c • ξ) - 𝓕 (P : Vel d → ℂ) ξ‖ ≤ A * Q * (1 - c) := by
    have hstep := H hN hc hc₁ ξ hξ.1
    rw [he, SchwartzMap.fourier_coe] at hstep
    exact hstep.trans_eq (by ring)
  have hb := hCan hρ j (mul_nonneg hA hQ) hF hε hεπ φ hφ hΦ hRep hg hShell f
  refine hb.trans_eq ?_
  rw [ENNReal.ofReal_mul hA]
  ac_rfl

end KineticTheory.Boltzmann.NonCutoff
