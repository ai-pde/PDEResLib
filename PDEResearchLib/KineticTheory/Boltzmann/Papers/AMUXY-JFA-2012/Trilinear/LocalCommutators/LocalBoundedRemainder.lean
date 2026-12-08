import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalBoundedBackground
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestRemainder
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestFrozen
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalCommutatorFrozen
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestDifference
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestComparison
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestAbsolute
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCutoff
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCancellation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestRadial
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalSegmentMoment
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Slab

/-! # The bounded-background alternative in Corollary 3.15

The absolute remainder of the local weight commutator (`LocalCommutatorRemainder`) consists of a
term with the increment `g(v) - g(v')` and a term with the increment of the residual background.
This file bounds it by `‖f‖_{L^∞} ‖g‖_{H^s} ‖h‖_{L²}`, uniformly in the angular cutoff: the first
input is taken out in `L^∞`, Cauchy–Schwarz separates the test, and the increment of `g` is bounded
in `H^s` by `LocalBoundedBackground`. This is the second local alternative of Corollary 3.15 of
[AMUXY12].

## Main results

* `exists_lintegral_localCommutatorRemainderWith_le_of_Linfty`: the bound for a general residual
  background satisfying `HasLocalCommutatorGainBounds`.
* `exists_lintegral_localCommutatorRemainder_le_of_Linfty`: the bound for the background of
  `Γ`, i.e. the Gaussian `localCommutatorGaussian`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Ω" => sphere (0 : V) 1
local notation "Y" => V × (V × Ω)
local notation "μ" => Measure.prod (volume : Measure V) (volume.prod (sphereMeasure 3))
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
local notation "Hnorm(" s ", " h ")" =>
  ‖(BesselPotentialSpace.ofSchwartz (cS h) : BesselPotentialSpace V ℂ s 2)‖ₑ

/-- `(x y²)^{1/2} = x^{1/2} y` in `ℝ≥0∞`. -/
private theorem rpow_half_product_sq (x y : ℝ≥0∞) :
    (x * y ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * y := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The (L^infty × H^s) bound for the absolute outgoing
remainder in AMUXY JFA 2012, Corollary 3.15. -/
theorem exists_lintegral_localCommutatorRemainderWith_le_of_Linfty
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound K s C)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -3 < γ) {G₀ : V → V → ℝ} {ℓ : ℝ}
    {D : ℝ≥0∞} (hD : D ≠ ⊤) (hR : HasLocalCommutatorGainBounds G₀ ℓ D) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ε : ℝ, ∀ f g h : S,
      (∫⁻ x : Y, localDensity (K.angularTruncation ε) γ x *
        ‖localCommutatorRemainderWith G₀ ℓ f g h x.1 x.2.1 x.2.2‖ₑ ∂μ) ≤
        D * eLpNorm f ⊤ volume * Hnorm(s, g) * eLpNorm h 2 volume := by
  obtain ⟨A, hA, hI⟩ := exists_lintegral_local_difference_sq_le_sobolev ht hs₀ hs hγ
  obtain ⟨B, hB, hJ⟩ := exists_lintegral_localOutgoing_displacement_sq_le_unweighted ht hs hγ
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  let L := A ^ q * B ^ q + B
  have hL : L ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq hA)
      (ENNReal.rpow_ne_top_of_nonneg hq hB), hB⟩
  refine ⟨D * L, by finiteness, fun ε f g h => ?_⟩
  let j := localDensity K γ
  let v (x : Y) := x.2.1
  let w (x : Y) := postVel (v x) x.1 x.2.2
  let δ (x : Y) := ‖w x - v x‖ₑ
  let G (x : Y) := ‖g (w x)‖ₑ
  let H (x : Y) := ‖h (w x)‖ₑ
  let R (x : Y) := ‖g (w x) - g (v x)‖ₑ
  let M := eLpNorm f ⊤ volume
  let X (x : Y) := j x * R x * (δ x * H x)
  let Y₀ (x : Y) := j x * δ x ^ 2 * G x * H x
  have hj : Measurable j := measurable_localDensity ht.measurable_ang γ
  have hv : Measurable v := measurable_fst.comp measurable_snd
  have hw : Measurable w := by unfold w v postVel; fun_prop
  have hδ : Measurable δ := (hw.sub hv).enorm
  have hG : Measurable G := (g.continuous.measurable.comp hw).enorm
  have hH : Measurable H := (h.continuous.measurable.comp hw).enorm
  have hR₀ : Measurable R := ((g.continuous.measurable.comp hw).sub
    (g.continuous.measurable.comp hv)).enorm
  have hX : Measurable X := (hj.mul hR₀).mul (hδ.mul hH)
  have hY : Measurable Y₀ := ((hj.mul (hδ.pow_const 2)).mul hG).mul hH
  have hXle : (∫⁻ x, X x ∂μ) ≤ A ^ q * B ^ q * Hnorm(s, g) * eLpNorm h 2 volume := by
    refine (lintegral_weighted_product_le hj hR₀ (hδ.mul hH)).trans ?_
    have hJ' : (∫⁻ x, j x * (δ x * H x) ^ (2 : ℕ) ∂μ) ≤ B * eLpNorm h 2 volume ^ 2 := by
      simpa only [mul_pow, ← mul_assoc] using hJ h
    exact (mul_le_mul' (ENNReal.rpow_le_rpow (hI g) hq) (ENNReal.rpow_le_rpow hJ' hq)).trans_eq
      (by simp only [q, rpow_half_product_sq]; ac_rfl)
  have hYle : (∫⁻ x, Y₀ x ∂μ) ≤ B * Hnorm(s, g) * eLpNorm h 2 volume := by
    refine (lintegral_weighted_product_le (hj.mul (hδ.pow_const 2)) hG hH).trans ?_
    have hb := mul_le_mul' (ENNReal.rpow_le_rpow (hJ g) hq) (ENNReal.rpow_le_rpow (hJ h) hq)
    calc
      _ ≤ B ^ q * eLpNorm g 2 volume * (B ^ q * eLpNorm h 2 volume) := by
        simpa only [q, rpow_half_product_sq, Pi.mul_apply] using hb
      _ = B * eLpNorm g 2 volume * eLpNorm h 2 volume := by
        rw [show B ^ q * eLpNorm g 2 volume * (B ^ q * eLpNorm h 2 volume) =
          (B ^ q * B ^ q) * eLpNorm g 2 volume * eLpNorm h 2 volume by ac_rfl,
          ← ENNReal.rpow_add_of_nonneg q q hq hq, show q + q = 1 by norm_num [q], ENNReal.rpow_one]
      _ ≤ _ := mul_le_mul_left (mul_le_mul_right (eLpNorm_two_le_sobolev hs₀ g) _) _
  have hM (u : V) : ‖f u‖ₑ ≤ M :=
    enorm_le_eLpNormEssSup_of_continuous f.continuous u
  have hpt (x : Y) : localDensity (K.angularTruncation ε) γ x *
      ‖localCommutatorRemainderWith G₀ ℓ f g h x.1 x.2.1 x.2.2‖ₑ ≤ (D * M) * (X x + Y₀ x) := by
    by_cases hx : ‖x.2.1 - x.1‖ ∈ Ioc 0 1
    · refine (mul_le_mul' (localDensity_truncation_le K ε γ x)
        (enorm_localCommutatorRemainderWith_le hR f g h x.1 x.2.1 x.2.2 hx.2)).trans ?_
      have h₁ := mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (hM x.1) (R x)) (δ x)) (H x)
      have h₂ := mul_le_mul' (mul_le_mul_right (hM x.1) (δ x ^ 2)) (le_refl (G x * H x))
      exact (mul_le_mul_right (mul_le_mul_right (add_le_add h₁ h₂) D) (j x)).trans_eq (by
        dsimp only [X, Y₀, R, H, G, δ, w, v]
        ring)
    · simp only [localDensity, if_neg hx, zero_mul]
      exact bot_le
  refine (lintegral_mono hpt).trans ?_
  have hSum : Measurable (fun x => X x + Y₀ x) := hX.add hY
  rw [lintegral_const_mul _ hSum, lintegral_add_left hX]
  exact (mul_le_mul_right (add_le_add hXle hYle) (D * M)).trans_eq (by dsimp [L]; ring)

/-- The (L^infty × H^s) bound for the absolute outgoing
remainder in AMUXY JFA 2012, Corollary 3.15. -/
theorem exists_lintegral_localCommutatorRemainder_le_of_Linfty
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound K s C)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -3 < γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ε : ℝ, ∀ f g h : S,
      (∫⁻ x : Y, localDensity (K.angularTruncation ε) γ x *
        ‖localCommutatorRemainder ℓ f g h x.1 x.2.1 x.2.2‖ₑ ∂μ) ≤
        D * eLpNorm f ⊤ volume * Hnorm(s, g) * eLpNorm h 2 volume := by
  obtain ⟨D, hD, hR⟩ := exists_enorm_localCommutator_gain_factors ℓ hℓ
  exact exists_lintegral_localCommutatorRemainderWith_le_of_Linfty ht hs₀ hs hγ
    (G₀ := localCommutatorGaussian) (ℓ := ℓ) hD hR

end KineticTheory.Boltzmann.AMUXY.JFA
