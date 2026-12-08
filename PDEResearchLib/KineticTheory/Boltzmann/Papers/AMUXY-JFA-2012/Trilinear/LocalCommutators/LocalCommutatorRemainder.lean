import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.DensityComparison
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.GaussianFactors
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.WeightCommutator
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalSegmentMoment

/-! # AMUXY JFA 2012 local commutator terms controlled absolutely

In the near-velocity part of the weight commutator of Corollary 3.15 in [AMUXY12], after removing
the frozen term (`LocalCommutatorFrozen`), the remaining gain is

  `(⟨w⟩^ℓ - ⟨v⟩^ℓ) f(u) h(w) (R(w, y) (g(v) - g(w)) + (R(w, y) - R(w, u)) g(w))`,

with `w = v'`, `y = v'_*` and a residual Gaussian background `R`. Each part contains two factors
vanishing on the diagonal: the weight increment (order `|w - v|`) and either the increment of `g` or
that of `R` (order `|w - v|` again). This file bounds it absolutely by
`‖f‖_{L²} (‖∇g‖_{L²} + ‖g‖_{L²}) ‖h‖_{L²}`, uniformly in the angular cutoff (the `L² × H¹`
alternative).

## Main definitions

* `localCommutatorRemainder ℓ f g h u v σ`: the remainder for the Gaussian of `Γ`.
* `localCommutatorRemainderWith R ℓ f g h u v σ`: the remainder for a general background `R`.
* `HasLocalCommutatorGainBounds R ℓ A`: `|R Δ| ≤ A |w - v|` and
  `|(R(w, y) - R(w, u)) Δ| ≤ A |w - v|²`
  for `|v - u| ≤ 1`, where `Δ = ⟨w⟩^ℓ - ⟨v⟩^ℓ`.

## Main results

* `lintegral_velocity_product_le`: `∫ |g| |h| ≤ ‖g‖_{L²} ‖h‖_{L²}`.
* `enorm_localCommutatorRemainderWith_le`: the pointwise splitting into two absolute parts.
* `exists_lintegral_localCommutatorRemainderWith_le`,
  `exists_lintegral_localCommutatorRemainder_le`: the `L² × H¹` bound.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1

/-- The local gain after subtracting the term with both tested factors
at the outgoing velocity and the Gaussian frozen at the incoming partner:
`(⟨w⟩^ℓ - ⟨v⟩^ℓ) f(u) h(w) (G(w, y) (g(v) - g(w)) + (G(w, y) - G(w, u)) g(w))` with
`G = localCommutatorGaussian`, `w = v'`, `y = v'_*`. -/
def localCommutatorRemainder (ℓ : ℝ) (f g h : V → ℝ) (u v : V) (σ : S) : ℝ :=
  let w := postVel v u σ
  let y := postVelStar v u σ
  (bracket w ^ ℓ - bracket v ^ ℓ) * f u * h w *
    (localCommutatorGaussian w y * (g v - g w) +
      (localCommutatorGaussian w y - localCommutatorGaussian w u) * g w)

/-- The same absolute remainder for a general localized background. -/
def localCommutatorRemainderWith (R : V → V → ℝ) (ℓ : ℝ) (f g h : V → ℝ)
    (u v : V) (σ : S) : ℝ :=
  let w := postVel v u σ
  let y := postVelStar v u σ
  (bracket w ^ ℓ - bracket v ^ ℓ) * f u * h w *
    (R w y * (g v - g w) + (R w y - R w u) * g w)

/-- The two factors which give the first and second displacement orders in
the absolute local remainder. -/
def HasLocalCommutatorGainBounds (R : V → V → ℝ) (ℓ : ℝ) (A : ℝ≥0∞) : Prop :=
  ∀ (v u : V) (σ : S), ‖v - u‖ ≤ 1 →
    let w := postVel v u σ
    let y := postVelStar v u σ
    let Δ := bracket w ^ ℓ - bracket v ^ ℓ
    ‖R w y * Δ‖ₑ ≤ A * ‖w - v‖ₑ ∧ ‖(R w y - R w u) * Δ‖ₑ ≤ A * ‖w - v‖ₑ ^ 2

/-- The velocity (L^2) product bound used in the local commutator: Cauchy–Schwarz. -/
theorem lintegral_velocity_product_le {g h : V → ℝ} (hg : Measurable g)
    (hh : Measurable h) :
    (∫⁻ v, ‖g v‖ₑ * ‖h v‖ₑ) ≤ eLpNorm g 2 volume * eLpNorm h 2 volume := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V)
    Real.HolderConjugate.two_two (f := fun v => ‖g v‖ₑ) (g := fun v => ‖h v‖ₑ)
    hg.enorm.aemeasurable hh.enorm.aemeasurable
  simpa only [Pi.mul_apply, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat] using H

/-- Linearity of the iterated integral over `(u, v, σ)` for a sum with a common constant. -/
private theorem lintegral_three_const_mul_add (A : ℝ≥0∞) {X Y : V → V → S → ℝ≥0∞}
    (hX : Measurable (fun x : (V × V) × S => X x.1.1 x.1.2 x.2))
    (hY : Measurable (fun x : (V × V) × S => Y x.1.1 x.1.2 x.2)) :
    (∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : S, A * X u v σ + A * Y u v σ ∂sphereMeasure 3) =
      A * (∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : S, X u v σ ∂sphereMeasure 3) +
      A * ∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : S, Y u v σ ∂sphereMeasure 3 := by
  simp_rw [show ∀ u v : V, (∫⁻ σ : S, A * X u v σ + A * Y u v σ ∂sphereMeasure 3) =
      A * (∫⁻ σ : S, X u v σ ∂sphereMeasure 3) + A * ∫⁻ σ : S, Y u v σ ∂sphereMeasure 3 by
    intro u v
    have hx : Measurable (X u v) :=
      hX.comp (show Measurable (fun σ : S => ((u, v), σ)) by fun_prop)
    have hy : Measurable (Y u v) :=
      hY.comp (show Measurable (fun σ : S => ((u, v), σ)) by fun_prop)
    rw [lintegral_add_left (hx.const_mul A), lintegral_const_mul _ hx,
      lintegral_const_mul _ hy]]
  have outerX : Measurable (fun u => ∫⁻ v : V, ∫⁻ σ : S, X u v σ ∂sphereMeasure 3) :=
    hX.lintegral_prod_right'.lintegral_prod_right'
  have outerY : Measurable (fun u => ∫⁻ v : V, ∫⁻ σ : S, Y u v σ ∂sphereMeasure 3) :=
    hY.lintegral_prod_right'.lintegral_prod_right'
  have mid (u : V) : (∫⁻ v : V, A * (∫⁻ σ : S, X u v σ ∂sphereMeasure 3) +
      A * ∫⁻ σ : S, Y u v σ ∂sphereMeasure 3) =
      A * (∫⁻ v : V, ∫⁻ σ : S, X u v σ ∂sphereMeasure 3) +
      A * ∫⁻ v : V, ∫⁻ σ : S, Y u v σ ∂sphereMeasure 3 := by
    have hx : Measurable (fun v => ∫⁻ σ : S, X u v σ ∂sphereMeasure 3) :=
      hX.lintegral_prod_right'.comp (measurable_const.prodMk measurable_id :
      Measurable (fun v : V => (u, v)))
    have hy : Measurable (fun v => ∫⁻ σ : S, Y u v σ ∂sphereMeasure 3) :=
      hY.lintegral_prod_right'.comp (measurable_const.prodMk measurable_id :
      Measurable (fun v : V => (u, v)))
    rw [lintegral_add_left (hx.const_mul A), lintegral_const_mul _ hx,
      lintegral_const_mul _ hy]
  simp_rw [mid]
  rw [lintegral_add_left (outerX.const_mul A), lintegral_const_mul _ outerX,
    lintegral_const_mul _ outerY]

/-- The two absolute parts of the outgoing local remainder. -/
theorem enorm_localCommutatorRemainderWith_le {R : V → V → ℝ} {ℓ : ℝ} {A : ℝ≥0∞}
    (hFactors : HasLocalCommutatorGainBounds R ℓ A) (f g h : V → ℝ)
    (u v : V) (σ : S) (hr : ‖v - u‖ ≤ 1) :
    let w := postVel v u σ
    ‖localCommutatorRemainderWith R ℓ f g h u v σ‖ₑ ≤ A *
      (‖f u‖ₑ * ‖g w - g v‖ₑ * ‖w - v‖ₑ * ‖h w‖ₑ +
        ‖w - v‖ₑ ^ 2 * ‖f u‖ₑ * (‖g w‖ₑ * ‖h w‖ₑ)) := by
  intro w
  obtain ⟨h₁, h₂⟩ := hFactors v u σ hr
  let y := postVelStar v u σ
  let Δ := bracket w ^ ℓ - bracket v ^ ℓ
  let U := R w y * Δ
  let W := (R w y - R w u) * Δ
  have he : localCommutatorRemainderWith R ℓ f g h u v σ =
      U * f u * (g v - g w) * h w + W * f u * g w * h w := by
    unfold localCommutatorRemainderWith U W w y Δ
    ring
  rw [he]
  refine (enorm_add_le _ _).trans ?_
  rw [mul_add]
  simp only [enorm_mul, enorm_sub_rev (g v) (g w)]
  exact add_le_add
    ((mul_le_mul_left (mul_le_mul_left (mul_le_mul_left h₁ _) _) _).trans_eq (by ac_rfl))
    ((mul_le_mul_left (mul_le_mul_left (mul_le_mul_left h₂ _) _) _).trans_eq (by ac_rfl))

/-- The two absolute parts of the outgoing local remainder. -/
theorem exists_enorm_localCommutatorRemainder_le (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (f g h : V → ℝ) (u v : V) (σ : S), ‖v - u‖ ≤ 1 →
      let w := postVel v u σ
      ‖localCommutatorRemainder ℓ f g h u v σ‖ₑ ≤ A *
        (‖f u‖ₑ * ‖g w - g v‖ₑ * ‖w - v‖ₑ * ‖h w‖ₑ +
          ‖w - v‖ₑ ^ 2 * ‖f u‖ₑ * (‖g w‖ₑ * ‖h w‖ₑ)) := by
  obtain ⟨A, hA, hFactors⟩ := exists_enorm_localCommutator_gain_factors ℓ hℓ
  exact ⟨A, hA, fun f g h u v σ hr => enorm_localCommutatorRemainderWith_le
    (R := localCommutatorGaussian) (ℓ := ℓ) hFactors f g h u v σ hr⟩

/-- AMUXY JFA 2012, Corollary 3.15, the local (H^1) estimate for the
absolute remainder, uniformly in the angular cutoff. -/
theorem exists_lintegral_localCommutatorRemainderWith_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : -3 < γ) {R : V → V → ℝ} {ℓ : ℝ} {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hFactors : HasLocalCommutatorGainBounds R ℓ A) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (ε : ℝ) {f g h : V → ℝ},
      Measurable f → ContDiff ℝ 1 g → Continuous h →
      (∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : S, localDensity (K.angularTruncation ε) γ (u, v, σ) *
        ‖localCommutatorRemainderWith R ℓ f g h u v σ‖ₑ ∂sphereMeasure 3) ≤
        D * eLpNorm f 2 volume * (eLpNorm (fderiv ℝ g) 2 volume + eLpNorm g 2 volume) *
          eLpNorm h 2 volume := by
  obtain ⟨B, hB, hDifference⟩ := exists_lintegral_local_gain_difference_le hK hfwd hs hγ
  obtain ⟨E, hE, hSecond⟩ := exists_lintegral_local_second_product_le hK hfwd hs hγ
  refine ⟨A * (B + E), by finiteness, fun ε {f g h} hf hg hh => ?_⟩
  let w (u v : V) (σ : S) := postVel v u σ
  let X (u v : V) (σ : S) := localDensity K γ (u, v, σ) * ‖f u‖ₑ * ‖g (w u v σ) - g v‖ₑ *
    ‖w u v σ - v‖ₑ * ‖h (w u v σ)‖ₑ
  let Y (u v : V) (σ : S) := localDensity K γ (u, v, σ) * ‖w u v σ - v‖ₑ ^ 2 *
    ‖f u‖ₑ * (‖g (w u v σ)‖ₑ * ‖h (w u v σ)‖ₑ)
  have hpt (u v : V) (σ : S) :
      localDensity (K.angularTruncation ε) γ (u, v, σ) *
        ‖localCommutatorRemainderWith R ℓ f g h u v σ‖ₑ ≤ A * X u v σ + A * Y u v σ := by
    by_cases hr : ‖v - u‖ ∈ Ioc (0 : ℝ) 1
    · refine (mul_le_mul' (localDensity_truncation_le K ε γ _)
        (enorm_localCommutatorRemainderWith_le hFactors f g h u v σ hr.2)).trans_eq ?_
      dsimp only [X, Y, w]
      simp only [mul_add]
      ac_rfl
    · simp only [localDensity, if_neg hr, zero_mul, zero_le]
  have hd : Measurable (fun x : (V × V) × S => localDensity K γ (x.1.1, x.1.2, x.2)) :=
    (measurable_localDensity hK.measurable_ang γ).comp (by fun_prop)
  have mh := hh.measurable
  have mg := hg.continuous.measurable
  have hX : Measurable (fun x : (V × V) × S => X x.1.1 x.1.2 x.2) := by
    unfold X w postVel
    exact ((hd.mul (hf.enorm.comp measurable_fst.fst)).mul
      (show Measurable _ from by have := hg.continuous; fun_prop)).mul
      (show Measurable _ from by fun_prop) |>.mul (show Measurable _ from by fun_prop)
  have hY : Measurable (fun x : (V × V) × S => Y x.1.1 x.1.2 x.2) := by
    unfold Y w postVel
    exact ((hd.mul (show Measurable _ from by fun_prop)).mul (hf.enorm.comp measurable_fst.fst)).mul
      (show Measurable _ from by have := hg.continuous; fun_prop)
  refine (lintegral_mono fun u => lintegral_mono fun v => lintegral_mono (hpt u v)).trans ?_
  rw [lintegral_three_const_mul_add A hX hY]
  have hgh : Continuous (fun v => ‖g v‖ₑ * ‖h v‖ₑ) := by
    simpa only [Pi.mul_apply, enorm_mul] using (hg.continuous.mul hh).enorm
  have hy := (hSecond hf hgh).trans
    (mul_le_mul' le_rfl (lintegral_velocity_product_le hg.continuous.measurable hh.measurable))
  refine (add_le_add (mul_le_mul' le_rfl (hDifference hf hg hh)) (mul_le_mul' le_rfl hy)).trans ?_
  have hB' : B ≤ B + E := le_self_add
  have hE' : E ≤ B + E := le_add_self
  have h₁ := mul_le_mul' (le_refl A) (mul_le_mul' (mul_le_mul' (mul_le_mul' hB'
    (le_refl (eLpNorm f 2 volume))) (le_refl (eLpNorm (fderiv ℝ g) 2 volume)))
    (le_refl (eLpNorm h 2 volume)))
  have h₂ := mul_le_mul' (le_refl A) (mul_le_mul' (mul_le_mul' hE' (le_refl (eLpNorm f 2 volume)))
    (le_refl (eLpNorm g 2 volume * eLpNorm h 2 volume)))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- AMUXY JFA 2012, Corollary 3.15, the local (H^1) estimate for the
absolute remainder, uniformly in the angular cutoff. -/
theorem exists_lintegral_localCommutatorRemainder_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : -3 < γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (ε : ℝ) {f g h : V → ℝ},
      Measurable f → ContDiff ℝ 1 g → Continuous h →
      (∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : S, localDensity (K.angularTruncation ε) γ (u, v, σ) *
        ‖localCommutatorRemainder ℓ f g h u v σ‖ₑ ∂sphereMeasure 3) ≤
        D * eLpNorm f 2 volume * (eLpNorm (fderiv ℝ g) 2 volume + eLpNorm g 2 volume) *
          eLpNorm h 2 volume := by
  obtain ⟨A, hA, hFactors⟩ := exists_enorm_localCommutator_gain_factors ℓ hℓ
  exact exists_lintegral_localCommutatorRemainderWith_le hK hfwd hs hγ
    (R := localCommutatorGaussian) (ℓ := ℓ) hA hFactors

end KineticTheory.Boltzmann.AMUXY.JFA
