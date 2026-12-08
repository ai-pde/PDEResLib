import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.WeightedPhaseTermBounds

/-! # Hölder estimates for the weighted collision terms in position

For one Leibniz term of Proposition 4.6 in [AMUXY12], the pairing
`∫_x (T(f, g, ∂^{β₃} μ^{1/2}), ⟨v⟩^ℓ h)(x) dx` is split at each `x` into the weight commutator
`([⟨v⟩^ℓ, T] g, h)` and the term with the weight on the second input. Both are bounded by products
of velocity profiles of `f`, `g`, `h` (the velocity estimates of `WeightBounds`), and this file
integrates these products in `x`: one factor is estimated in `L^∞_x`, the two others in `L²_x`.

## Main results

* `integral_profileProduct_le`: `∫ f g h ≤ C ‖g‖_{L²} ‖h‖_{L²}` when `f ≤ C` a.e. (and
  symmetrically).
* `enorm_integral_le_profileProducts`: separation of a two-product pointwise bound.
* `IsPowerLawNonCutoff.exists_weightedPhaseTerm_le`: the four derivative allocations of a weighted
  Leibniz term, according to which velocity profile is bounded uniformly in `x`: the Lipschitz
  profile of `f`; the `H²` profile of `f` and the weighted dissipation profile of `g`; or the
  dissipation profile and the `H¹`, `H²` profiles of `g`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "ν" => (volume : Measure V)
local notation "L₂" => fun (F : V → ℝ≥0∞) => eLpNorm F 2 ν
local notation "J" => velocityDissipationProfile
local notation "N" => velocityL2Profile

/-- Integrate three velocity profiles with one bounded in space:
`∫ f g h ≤ C ‖g‖_{L²} ‖h‖_{L²}` if `f ≤ C` a.e., and `∫ f g h ≤ C ‖f‖_{L²} ‖h‖_{L²}` if `g ≤ C`
a.e. -/
theorem integral_profileProduct_le {f g h : V → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ((∀ᵐ x ∂ν, f x ≤ C) →
      (∫⁻ x, f x * g x * h x ∂ν) ≤ C * L₂ g * L₂ h) ∧
    ((∀ᵐ x ∂ν, g x ≤ C) →
      (∫⁻ x, f x * g x * h x ∂ν) ≤ C * L₂ f * L₂ h) := by
  have hNorm (F : V → ℝ≥0∞) : (∫⁻ x, F x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = L₂ F := by
    simp only [ENNReal.rpow_two, ← eLpNorm_ennreal_two_sq]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  constructor
  · intro ha
    have h := lintegral_three_mul_le hC ha hg.aemeasurable hh.aemeasurable
    simpa only [hNorm] using h
  · intro ha
    have h := lintegral_three_mul_le hC ha hf.aemeasurable hh.aemeasurable
    simpa only [hNorm, mul_comm (f _) (g _)] using h

/-- Separate the two products in a spatial pairing bound: a pointwise bound
`|P| ≤ C (F G + F' G') H` gives `|∫ P| ≤ C (∫ F G H + ∫ F' G' H)`. -/
theorem enorm_integral_le_profileProducts {P : V → ℝ}
    {F G F' G' H : V → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ x, ‖P x‖ₑ ≤ C * (F x * G x + F' x * G' x) * H x) :
    ‖∫ x, P x ∂ν‖ₑ ≤ C * ((∫⁻ x, F x * G x * H x ∂ν) + ∫⁻ x, F' x * G' x * H x ∂ν) := by
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono h).trans_eq ?_)
  have he (x : V) : C * (F x * G x + F' x * G' x) * H x =
      C * (F x * G x * H x + F' x * G' x * H x) := by
    rw [mul_assoc, add_mul]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ hC]
  congr 1
  exact lintegral_add_left (f := fun x => F x * G x * H x)
    ((hF.mul hG).mul hH) (fun x => F' x * G' x * H x)

/-- Separate the velocity-weight commutator from the weighted input in each spatial slice:
`|(T(f, g, m), ⟨v⟩^ℓ h)| ≤ |([⟨v⟩^ℓ, T(f, ·, m)] g, h)| + |(T(f, ⟨v⟩^ℓ g, m), h)|` at each `x`. -/
private theorem enorm_weightedPhaseSlice_le {K : CollisionKernel 3} (ℓ : ℝ) (E : List V)
    {f g h : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) (x : V) :
    ‖backgroundCollisionPairing K (maxwellianDerivative E) (fun v => f (x, v))
      (fun v => g (x, v)) (fun v => phaseBracketMul ℓ h (x, v))‖ₑ ≤
      ‖backgroundWeightCommutator K ℓ (maxwellianDerivative E)
        (smoothVelocitySlice f hf hfc x) (smoothVelocitySlice g hg hgc x)
        (smoothVelocitySlice h hh hhc x)‖ₑ +
      ‖backgroundCollisionPairing K (maxwellianDerivative E) (smoothVelocitySlice f hf hfc x)
        (weightedSchwartzCLM ℓ (smoothVelocitySlice g hg hgc x))
        (smoothVelocitySlice h hh hhc x)‖ₑ := by
  let f₀ := smoothVelocitySlice f hf hfc x
  let g₀ := smoothVelocitySlice g hg hgc x
  let h₀ := smoothVelocitySlice h hh hhc x
  have he : (weightedSchwartzCLM ℓ h₀ : V → ℝ) = fun v => phaseBracketMul ℓ h (x, v) := by
    funext v
    rw [weightedSchwartzCLM_apply]
    rfl
  have hr := enorm_add_le (backgroundWeightCommutator K ℓ (maxwellianDerivative E) f₀ g₀ h₀)
    (backgroundCollisionPairing K (maxwellianDerivative E) f₀ (weightedSchwartzCLM ℓ g₀) h₀)
  unfold backgroundWeightCommutator at hr ⊢
  rw [sub_add_cancel, he] at hr
  rw [he]
  exact hr

/-- The largest velocity order uses both profiles of the second input in the integrated bound:
an elementary combination of `integral_profileProduct_le` for the two products. -/
private theorem integral_highProfileProducts_le {F Q G H R₁ R₂ : V → ℝ≥0∞}
    (hF : Measurable F) (hJ : Measurable Q) (hG : Measurable G) (hH : Measurable H)
    (hR₁ : Measurable R₁) (hR₂ : Measurable R₂) {M₂ M₃ : ℝ≥0∞}
    (hM₂ : M₂ ≠ ⊤) (hM₃ : M₃ ≠ ⊤) (hGsup : ∀ᵐ x ∂ν, G x ≤ M₂)
    (hRsup : ∀ᵐ x ∂ν, R₁ x ≤ M₃) (hRsup' : ∀ᵐ x ∂ν, R₂ x ≤ M₃) :
    (∫⁻ x, (2 * F x) * G x * H x ∂ν) + (∫⁻ x, Q x * (R₁ x + R₂ x) * H x ∂ν) ≤
      2 * (M₂ * L₂ F + M₃ * L₂ Q) * L₂ H := by
  have hSup : ∀ᵐ x ∂ν, R₁ x + R₂ x ≤ 2 * M₃ := by
    filter_upwards [hRsup, hRsup'] with x hx hx'
    rw [two_mul]
    exact add_le_add hx hx'
  have hTwo : Measurable (fun x => (2 : ℝ≥0∞) * F x) := measurable_const.mul hF
  have h₁ := (integral_profileProduct_le hTwo hG hH hM₂).2 hGsup
  have h₂ := (integral_profileProduct_le hJ (hR₁.add hR₂) hH
    (ENNReal.mul_ne_top (by norm_num) hM₃)).2 hSup
  refine (add_le_add h₁ h₂).trans_eq ?_
  have he := @eLpNorm_const_mul_ennreal V _ ν 2
    (by norm_num) (F) 2 (by norm_num) (by norm_num)
  simp only [he, mul_add, add_mul]
  ac_rfl

/-- The four derivative allocations of a single weighted Leibniz term
in Proposition 4.6. The order restrictions enter by bounding the
displayed slice profiles with the corresponding Sobolev embedding. Each of the four conjuncts
assumes `L^∞_x` bounds `M₁, M₂, M₃` on some of the profiles and bounds the term by the `L²_x`
norms of the others, times `‖|||h(x, ·)|||‖_{L²_x}`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_weightedPhaseTerm_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport g → HasCompactSupport h →
      let T := ‖phaseBackgroundPairing K (maxwellianDerivative E) f g (phaseBracketMul ℓ h)‖ₑ
      let F := velocityH2ProfileBound f
      let F' := velocityLipProfileBound f
      let G := J K (phaseBracketMul ℓ g)
      let R₁ := velocityH1ProfileBound g
      let R₂ := N (phaseBracketMul ℓ g) + velocityH2ProfileBound g
      let H := J K h
      ∀ {M₁ M₂ M₃ : ℝ≥0∞}, M₁ ≠ ⊤ → M₂ ≠ ⊤ → M₃ ≠ ⊤ →
        (((∀ᵐ x ∂ν, F' x ≤ M₁) → T ≤ (2 * C) * M₁ * L₂ G * L₂ H)) ∧
        (((∀ᵐ x ∂ν, F x ≤ M₁) → (∀ᵐ x ∂ν, G x ≤ M₂) →
          T ≤ C * (M₁ * L₂ G + M₂ * L₂ F') * L₂ H)) ∧
        (((∀ᵐ x ∂ν, G x ≤ M₂) → (∀ᵐ x ∂ν, R₁ x ≤ M₃) →
          T ≤ C * (M₂ * (L₂ (N f) + L₂ F') + M₃ * L₂ (J K f)) * L₂ H)) ∧
        (((∀ᵐ x ∂ν, G x ≤ M₂) → (∀ᵐ x ∂ν, R₁ x ≤ M₃) → (∀ᵐ x ∂ν, R₂ x ≤ M₃) →
          T ≤ (2 * C) * (M₂ * L₂ (N f) + M₃ * L₂ (J K f)) * L₂ H)) := by
  obtain ⟨A, hA, hA'⟩ := hK.exists_phaseWeightCommutator_enorm_le hsoft ℓ hℓ E
  obtain ⟨B, hB, hB'⟩ := hK.exists_phaseCollisionWeightedInput_enorm_le hsoft ℓ E
  let C := A + B
  refine ⟨C, ENNReal.add_ne_top.2 ⟨hA, hB⟩, fun {f g h} hf hg hh hfc hgc hhc => ?_⟩
  intro T F F' G R₁ R₂ H M₁ M₂ M₃ hM₁ hM₂ hM₃
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hA, hB⟩
  have hF : Measurable F := measurable_velocityH2ProfileBound hf
  have hF' : Measurable F' := measurable_velocityLipProfileBound hf
  have hgm := (contDiff_phaseBracketMul ℓ hg).continuous.measurable
  have hG : Measurable G := measurable_velocityDissipationProfile hgm
  have hR₁ : Measurable R₁ := measurable_velocityH1ProfileBound hg
  have hR₂ : Measurable R₂ :=
    (measurable_velocityL2Profile hgm).add (measurable_velocityH2ProfileBound hg)
  have hN : Measurable (N f) := measurable_velocityL2Profile hf.continuous.measurable
  have hJ : Measurable (J K f) := measurable_velocityDissipationProfile hf.continuous.measurable
  have hH : Measurable H := measurable_velocityDissipationProfile hh.continuous.measurable
  let P (x : V) :=
    backgroundCollisionPairing K (maxwellianDerivative E) (fun v => f (x, v))
      (fun v => g (x, v)) (fun v => phaseBracketMul ℓ h (x, v))
  have hPair (x : V) := enorm_weightedPhaseSlice_le (K := K) ℓ E hf hg hh hfc hgc hhc x
  have hLow (x : V) : ‖P x‖ₑ ≤ C * (F x * G x + F' x * G x) * H x := by
    refine (hPair x).trans ((add_le_add ((hA' hf hg hh hfc hgc hhc x).1)
      ((hB' hf hg hh hfc hgc hhc x).1)).trans ?_)
    change A * F x * G x * H x + B * F' x * G x * H x ≤ _
    calc
      _ ≤ C * F x * G x * H x + C * F' x * G x * H x :=
        add_le_add (mul_le_mul' (mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl) le_rfl)
          (mul_le_mul' (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl) le_rfl)
      _ = _ := by simp only [mul_add, add_mul, mul_assoc]
  have hMiddle (x : V) :
      ‖P x‖ₑ ≤ C * ((N f x + F' x) * G x + J K f x * R₁ x) * H x := by
    refine (hPair x).trans ((add_le_add ((hA' hf hg hh hfc hgc hhc x).2)
      ((hB' hf hg hh hfc hgc hhc x).1)).trans ?_)
    change A * (N f x * G x + J K f x * R₁ x) * H x + B * F' x * G x * H x ≤ _
    calc
      _ ≤ C * (N f x * G x + J K f x * R₁ x) * H x + C * F' x * G x * H x :=
        add_le_add (mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl)
          (mul_le_mul' (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl) le_rfl)
      _ = _ := by simp only [mul_add, add_mul, mul_assoc]; ac_rfl
  have hHigh (x : V) :
      ‖P x‖ₑ ≤ C * ((2 * N f x) * G x + J K f x * (R₁ x + R₂ x)) * H x := by
    refine (hPair x).trans ((add_le_add ((hA' hf hg hh hfc hgc hhc x).2)
      ((hB' hf hg hh hfc hgc hhc x).2)).trans ?_)
    change A * (N f x * G x + J K f x * R₁ x) * H x +
      B * (N f x * G x + J K f x * R₂ x) * H x ≤ _
    calc
      _ ≤ C * (N f x * G x + J K f x * R₁ x) * H x +
          C * (N f x * G x + J K f x * R₂ x) * H x :=
        add_le_add (mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl)
          (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl)
      _ = _ := by rw [two_mul]; simp only [mul_add, add_mul, mul_assoc]; ac_rfl
  have hLowI := enorm_integral_le_profileProducts hF hG hH hC hLow
  have hMiddleI := enorm_integral_le_profileProducts (hN.add hF') hG hH hC hMiddle
  have hHighI := enorm_integral_le_profileProducts (measurable_const.mul hN) hG hH hC hHigh
  refine ⟨fun hSup => ?_, fun hFsup hGsup => ?_, fun hGsup hRsup => ?_, fun hGsup hRsup hRsup' =>
    ?_⟩
  · have hFS : ∀ᵐ x ∂ν, F x ≤ M₁ := hSup.mono fun x hx =>
      (show F x ≤ F' x from le_self_add).trans hx
    have h₁ := (integral_profileProduct_le hF hG hH hM₁).1 hFS
    have h₂ := (integral_profileProduct_le hF' hG hH hM₁).1 hSup
    exact hLowI.trans ((mul_le_mul' le_rfl (add_le_add h₁ h₂)).trans_eq (by
      rw [← two_mul]; ac_rfl))
  · have h₁ := (integral_profileProduct_le hF hG hH hM₁).1 hFsup
    have h₂ := (integral_profileProduct_le hF' hG hH hM₂).2 hGsup
    exact hLowI.trans ((mul_le_mul' le_rfl (add_le_add h₁ h₂)).trans_eq
      (by simp only [add_mul, mul_add, mul_assoc]))
  · have h₁ := (integral_profileProduct_le (hN.add hF') hG hH hM₂).2 hGsup
    have h₂ := (integral_profileProduct_le hJ hR₁ hH hM₃).2 hRsup
    have hAdd := eLpNorm_add_le (μ := ν) (p := 2) hN.aestronglyMeasurable
      hF'.aestronglyMeasurable (by norm_num)
    have hb : M₂ * L₂ (N f + F') * L₂ H ≤ M₂ * (L₂ (N f) + L₂ F') * L₂ H :=
      mul_le_mul' (mul_le_mul' le_rfl hAdd) le_rfl
    exact hMiddleI.trans ((mul_le_mul' le_rfl (add_le_add (h₁.trans hb) h₂)).trans_eq
      (by simp only [add_mul, mul_add, mul_assoc]))
  · refine hHighI.trans ((mul_le_mul' le_rfl
      (integral_highProfileProducts_le hN hJ hG hH hR₁ hR₂ hM₂ hM₃ hGsup hRsup hRsup')).trans_eq ?_)
    ac_rfl

end KineticTheory.Boltzmann.AMUXY.JFA
