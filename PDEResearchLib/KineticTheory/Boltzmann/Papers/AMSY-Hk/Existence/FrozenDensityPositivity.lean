import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenBackgroundFields
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenDensityEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseSignedCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseSignedTransport

/-! # Nonnegativity in the frozen inviscid equation -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Volume measure on the position space. -/
local notation "μx" => (volume : Measure Position)
/-- Local notation for `(some (Sum.inl i) : SpatialDerivative)`. -/
local notation "a[" i "]" => (some (Sum.inl i) : SpatialDerivative)

set_option maxHeartbeats 570000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `w ≤ derivativeWeight m₀ k none` and `f.IsReal`, then `(∀ᵐ x : Position ∂volume, ∀ᵐ v : V
∂volume, 0 ≤ lowerRealPhasePivot hw (f + maxwellianState 0 m₀ k) x v)` if and only if
`f.HasNonnegativeDensity`. -/
private theorem lowerRealPhasePivot_full_nonnegative_iff {m₀ : ℝ≥0} {k w : ℝ}
    (hw : w ≤ derivativeWeight m₀ k none) {f : WeightedJet 0 m₀ k} (hf : f.IsReal) :
    (∀ᵐ x : Position ∂volume, ∀ᵐ v : V ∂volume,
      0 ≤ lowerRealPhasePivot hw (f + maxwellianState 0 m₀ k) x v) ↔ f.HasNonnegativeDensity := by
  have he := ae_lowerRealPhasePivot hw _ (maxwellianState_add_isReal hf)
  have hF := f.ae_perturbation_add_maxwellianState
  constructor
  · intro h
    filter_upwards [h, he, hF] with x hx hwx hfx
    filter_upwards [hx, hwx, hfx] with v hv hl hf'
    rw [hl, hf'] at hv
    exact nonneg_of_mul_nonneg_right hv (bracket_rpow_pos v w)
  · intro h
    filter_upwards [h, he, hF] with x hx hwx hfx
    filter_upwards [hx, hwx, hfx] with v hv hl hf'
    rw [hl, hf']
    exact mul_nonneg (bracket_rpow_nonneg _ _) hv

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The frozen inviscid construction preserves nonnegativity when its
background satisfies the smallness in (7.2). -/
theorem exists_frozen_density_positivity_radius {K : CollisionKernel 3}
    {s γ k w : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hs₀ : 0 < s) (hs : s < 1) (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w)
    (hwk : w ≤ derivativeWeight m₀ k none)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k a[i])
    (hbg : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (hF : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (Q : WeightedL2DiagonalCoercivity K s γ w hs₀.le hγ.le) :
    ∃ δ > (0 : ℝ), ∀ {T : ℝ}, 0 < T →
      ∀ (f₀ : WeightedJet 0 m₀ k) (g f : ℝ → WeightedJet 0 m₀ k)
        (F : ℝ → WeightedJet s m₀ (k + γ / 2)),
      let ν := volume.restrict (Ioo 0 T)
      f₀.IsReal → f₀.HasNonnegativeDensity → FrozenWeakEquation K T g f f₀ →
      MemLp g ⊤ ν → MemLp f 2 ν → MemLp F 2 ν →
      (∀ᵐ t ∂ν, (g t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖g t‖ ≤ δ ∧
        (f t).IsReal ∧ (F t).IsReal ∧ (f t).SameTopCoeffs (F t)) →
      ∀ᵐ t ∂ν, (f t).HasNonnegativeDensity := by
  have hw' : 9 / 2 < w := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hw'' : 3 / 2 + (3 + γ + 2 * s) < w :=
    (add_le_add (le_refl _) (le_max_right _ _)).trans_lt hw
  have hSigned := exists_phaseCollision_signed_energy_bound (w := w) hK hfwd hk hkin
    hγ hs₀ hs hw'' Q
  dsimp only at hSigned
  obtain ⟨ε, hε, b, hb, hSign⟩ := hSigned
  let d := w + γ / 2
  let e := d + 2 * s
  let G := lowerBackgroundComponent (s := 0) hbg
  let C₀ := lowerBackgroundBound 0 hbg
  have hC₀ : 0 < C₀ := lowerBackgroundBound_pos 0 hbg
  let δ := ε / (1 + C₀)
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro T hT f₀ g f F ν hf₀ hpos₀ heq hg hf hF₂ hRf
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let M := maxwellianState 0 m₀ k
  let M₁ := maxwellianState s m₀ (k + γ / 2)
  let g₁ (t : ℝ) := g t + M
  let f₁ (t : ℝ) := f t + M
  let F₁ (t : ℝ) := F t + M₁
  have hReal : ∀ᵐ t ∂ν, (g₁ t).IsReal ∧ (f₁ t).IsReal ∧ (F₁ t).IsReal ∧
      (f₁ t).SameTopCoeffs (F₁ t) := hRf.mono fun _ h =>
    ⟨maxwellianState_add_isReal h.1, maxwellianState_add_isReal h.2.2.2.1,
      maxwellianState_add_isReal h.2.2.2.2.1,
      sameTopCoeffs_add_maxwellian hs₀.le (by linarith) h.2.2.2.2.2⟩
  have hEq := frozenDensityEquation_memW hK hfwd hk hkin hs₀.le hs hγ hγ₁ hw' hT
    Q.Q hwk htr hbg hF f₀ hf₀ g f F heq hg hf hF₂
    (hRf.mono fun _ h => ⟨h.1, h.2.2.2⟩)
  obtain ⟨hW, hInit⟩ := hEq
  let H := phaseSignGelfandBetween μx hs₀.le (show w ≤ d by dsimp [d]; linarith)
  let P := (realVelocityInclusion (s := s) le_rfl (show d ≤ e by dsimp [e]; linarith))
    |>.compLpL 2 μx
  let U (t : ℝ) := P (lowerPhaseEnergyComponent hF (F₁ t))
  let W (t : ℝ) := integrateVelocityForm μx Q.Q.pairing (G (g₁ t))
    (lowerPhaseEnergyComponent hF (F₁ t)) - H.j (phaseTransport m₀ k w htr (f₁ t))
  have hinit : ∀ᵐ x : Position ∂volume, ∀ᵐ v : V ∂volume,
      0 ≤ H.continuousRep 0 T U 0 x v := by
    change (∀ᵐ x : Position ∂volume, ∀ᵐ v : V ∂volume,
      0 ≤ H.continuousRep 0 T U 0 x v)
    rw [hInit]
    exact (lowerRealPhasePivot_full_nonnegative_iff hwk hf₀).mpr hpos₀
  have hPivot : ∀ᵐ t ∂ν, H.ι (U t) = lowerRealPhasePivot hwk (f₁ t) := by
    filter_upwards [hReal] with t ht
    have hde : d ≤ e := by dsimp [e]; linarith
    have hwd : w ≤ d := by dsimp [d]; linarith
    change H.ι ((realVelocityInclusion (s := s) le_rfl hde).compLpL 2 μx
      (lowerPhaseEnergyComponent hF (F₁ t))) = _
    rw [lowerPhaseEnergyComponent_weight_comp hde hF (F₁ t) ht.2.2.1]
    exact phaseSignGelfand_lowerPhaseEnergyComponent hs₀.le hwd hwk (hde.trans hF)
      ht.2.1 ht.2.2.1 ht.2.2.2
  have hBound : ∀ᵐ t ∂ν, W t (phaseNegativePart hs₀ hs (U t)) ≤
      b * fiberNegativePartEnergy (H.ι (U t)) := by
    filter_upwards [hRf, hReal, hPivot] with t ht ht' hp
    obtain ⟨hG, hGp⟩ := lowerBackground_full_fields hbg ht.1 ht.2.1
    have hbg₀ : ∀ᵐ x : Position ∂volume, ‖G (g t) x‖ ≤ ε := by
      have h : ∀ᵐ x ∂μx, ‖G (g t) x‖ₑ ≤ eLpNormEssSup (⇑(G (g t))) μx :=
        ae_le_eLpNormEssSup
      filter_upwards [h] with x hx
      have hx' := ENNReal.toReal_mono (Lp.memLp (G (g t))).eLpNorm_ne_top hx
      rw [toReal_enorm, ← Lp.norm_def] at hx'
      refine hx'.trans ((lowerBackgroundComponent_norm_le hbg (g t)).trans
        ((mul_le_mul_of_nonneg_left ht.2.2.1 hC₀.le).trans ?_))
      have hh := mul_le_mul_of_nonneg_right (show C₀ ≤ 1 + C₀ by linarith) hδ.le
      exact hh.trans_eq (by unfold δ; field_simp)
    have hC := hSign (G (g t)) (G (g₁ t)) (lowerPhaseEnergyComponent hF (F₁ t)) hG hbg₀ hGp
    have hT₀ := phaseTransport_inner_negativePart_eq_zero hwk htr (f₁ t) ht'.2.1
    have hι := phaseSignGelfandBetween_negativePart hs₀ hs (show w ≤ d by dsimp [d]; linarith) (U t)
    have hι' : H.ι (phaseNegativePart hs₀ hs (U t)) =
        fiberNegativePartL2 (lowerRealPhasePivot hwk (f₁ t)) :=
      hι.trans (congrArg fiberNegativePartL2 hp)
    have hT' : ⟪phaseTransport m₀ k w htr (f₁ t), H.ι (phaseNegativePart hs₀ hs (U t))⟫_ℝ = 0 :=
      (congrArg (fun v : Lp (Lp ℝ 2 (volume : Measure V)) 2 μx =>
        ⟪phaseTransport m₀ k w htr (f₁ t), v⟫_ℝ) hι').trans hT₀
    change integrateVelocityForm μx Q.Q.pairing (G (g₁ t))
        (lowerPhaseEnergyComponent hF (F₁ t)) (phaseNegativePart hs₀ hs (U t)) -
      ⟪phaseTransport m₀ k w htr (f₁ t), H.ι (phaseNegativePart hs₀ hs (U t))⟫_ℝ ≤ _
    exact (congrArg (fun b => _ - b) hT').le.trans (by simpa only [sub_zero] using hC)
  obtain ⟨C, hC, hc⟩ := exists_norm_phaseNegativePart_le (μ := μx) (w := d) hs₀ hs
  have hNN := ae_nonnegative_of_negative_part_energy (G := H) hT hW
    (phaseNegativePart hs₀ hs) (continuous_phaseNegativePart hs₀ hs) hC hc
    (phaseSignGelfandBetween_negativePart hs₀ hs _) hinit (intervalIntegrable_const (c := b))
    (fun _ _ => hb) hBound
  filter_upwards [hNN, hPivot, hRf] with t ht hp ht'
  rw [hp] at ht
  exact (lowerRealPhasePivot_full_nonnegative_iff hwk ht'.2.2.2.1).mp ht

end KineticTheory.Boltzmann.AMSY
