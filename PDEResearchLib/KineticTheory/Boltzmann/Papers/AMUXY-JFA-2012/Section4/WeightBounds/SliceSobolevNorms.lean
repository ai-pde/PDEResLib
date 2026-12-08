import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.VelocityIntegerSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.SpatialCollisionLeibniz
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.SpatialTrilinear

/-! # Velocity slice norms and finite Sobolev majorants

The spatial integrations in Propositions 4.3 and 4.6 of [AMUXY12] work with functions of `x`
obtained by taking velocity norms of the slices `f(x, ·)`. This file defines these profiles,
identifies their `L²_x` norms with the phase norms, and introduces finite sums of slice `L²` norms
of derivatives that majorize the velocity Sobolev norms `‖f(x, ·)‖_{H²}` and the Lipschitz bound
of `f(x, ·)` used by the bounded-input estimate.

## Main definitions

* `velocityL2Profile f x = ‖f(x, ·)‖_{L²_v}` and `velocityDissipationProfile K f x = |||f(x, ·)|||`.
* `velocityH1ProfileBound f x = ‖f(x, ·)‖ + ∑_j ‖∂_{v_j} f(x, ·)‖`.
* `velocityH2ProfileBound f x = ‖f(x, ·)‖ + ∑_j ‖∂²_{v_j} f(x, ·)‖`.
* `velocityLipProfileBound f x`: the `H²` majorant of `f` plus those of its first velocity
  derivatives.

## Main results

* `eLpNorm_velocityL2Profile`, `eLpNorm_velocityDissipationProfile`: `‖‖f(x, ·)‖‖_{L²_x} = ‖f‖_{L²}`
  and `‖|||f(x, ·)|||‖_{L²_x} = (∫ |||f(x, ·)|||² dx)^{1/2}`.
* `enorm_smoothVelocitySlice_H2_le`: `‖f(x, ·)‖_{H²} ≤ velocityH2ProfileBound f x`.
* `enorm_smoothVelocitySlice_Lip_le`: the `H²` norms of `f(x, ·)` and of its first derivatives are
  bounded by `velocityLipProfileBound f x`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal NNReal SchwartzMap LineDeriv

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "B[" s ", " f "]" =>
  (BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM (f : S)) :
    BesselPotentialSpace V ℂ s 2)
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The raw ordinary velocity norm of a measurable slice: `‖f(x, ·)‖_{L²_v}`. -/
def velocityL2Profile (f : Phase → ℝ) (x : V) : ℝ≥0∞ :=
  eLpNorm (fun v : V => f (x, v)) 2 volume

/-- The raw collision-energy velocity norm: `|||f(x, ·)||| = (nonIsotropicEnergy K f(x, ·))^{1/2}`.
-/
def velocityDissipationProfile (K : CollisionKernel 3) (f : Phase → ℝ) (x : V) : ℝ≥0∞ :=
  nonIsotropicEnergy K (fun v => f (x, v)) ^ (1 / 2 : ℝ)

/-- `(a²)^{1/2} = a` in `ℝ≥0∞`. -/
private theorem ennreal_pow_two_rpow_half (a : ℝ≥0∞) : (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Square of the spatial L² seminorm of an extended nonnegative profile. -/
theorem eLpNorm_ennreal_two_sq (F : V → ℝ≥0∞) :
    eLpNorm F 2 volume ^ 2 = ∫⁻ x, F x ^ 2 := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure V)) (f := F)
    (p := (2 : ℝ≥0)) (by norm_num)
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl,
    ENNReal.rpow_natCast, enorm_eq_self] using he

/-- The `L²_v` profile of a measurable phase field is measurable in `x`. -/
theorem measurable_velocityL2Profile {f : Phase → ℝ} (hf : Measurable f) :
    Measurable (velocityL2Profile f) := by
  have he (x : V) : velocityL2Profile f x = (∫⁻ v : V, ‖f (x, v)‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← eLpNorm_two_sq, ennreal_pow_two_rpow_half]
    rfl
  rw [funext he]
  exact ((hf.enorm.pow_const (2 : ℕ)).lintegral_prod_right').pow_const _

/-- The dissipation profile of a measurable phase field is measurable in `x`. -/
theorem measurable_velocityDissipationProfile {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) : Measurable (velocityDissipationProfile K f) :=
  (measurable_sliceEnergy K hf).pow_const _

/-- Fubini: the `L²_x` norm of the `L²_v` profile is the phase `L²` norm. -/
theorem eLpNorm_velocityL2Profile {f : Phase → ℝ} (hf : Measurable f) :
    eLpNorm (velocityL2Profile f) 2 volume = eLpNorm f 2 volume := by
  have h : eLpNorm (velocityL2Profile f) 2 volume ^ 2 = eLpNorm f 2 volume ^ 2 := by
    simp only [eLpNorm_ennreal_two_sq, eLpNorm_two_sq, velocityL2Profile]
    exact (lintegral_prod _ (hf.enorm.pow_const (2 : ℕ)).aemeasurable).symm
  simpa only [ennreal_pow_two_rpow_half] using congrArg (· ^ (1 / 2 : ℝ)) h

/-- The `L²_x` norm of the dissipation profile is `(∫ |||f(x, ·)|||² dx)^{1/2}`. -/
theorem eLpNorm_velocityDissipationProfile (K : CollisionKernel 3) (f : Phase → ℝ) :
    eLpNorm (velocityDissipationProfile K f) 2 volume = sliceDissipation K f ^ (1 / 2 : ℝ) := by
  have h : eLpNorm (velocityDissipationProfile K f) 2 volume ^ 2 = sliceDissipation K f := by
    rw [eLpNorm_ennreal_two_sq]
    unfold velocityDissipationProfile sliceDissipation
    simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simpa only [ennreal_pow_two_rpow_half] using congrArg (· ^ (1 / 2 : ℝ)) h

/-- The raw profiles agree with the phase graph velocity sections
where the component has finite energy and dissipation. -/
theorem ae_velocityL2Profile_eq_graph {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (h₂ : MemLp f 2 volume) (hD : sliceDissipation K f ≠ ⊤) :
    velocityL2Profile f =ᵐ[(volume : Measure V)] velocitySliceL2 K f := by
  filter_upwards [ae_velocitySliceL2_sq hf h₂ hD] with x hx
  have he : velocityL2Profile f x ^ 2 = velocitySliceL2 K f x ^ 2 :=
    (eLpNorm_two_sq _).trans hx.symm
  simpa only [ennreal_pow_two_rpow_half] using congrArg (· ^ (1 / 2 : ℝ)) he

/-- The dissipation profile agrees almost everywhere with the collision norm of the graph
section. -/
theorem ae_velocityDissipationProfile_eq_graph {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (h₂ : MemLp f 2 volume) (hD : sliceDissipation K f ≠ ⊤) :
    velocityDissipationProfile K f =ᵐ[(volume : Measure V)] velocitySliceDissipation K f := by
  filter_upwards [ae_velocitySliceDissipation_sq hf h₂ hD] with x hx
  exact (congrArg (· ^ (1 / 2 : ℝ)) hx.symm).trans (ennreal_pow_two_rpow_half _)

/-- The two ordinary velocity derivatives in the high-order bound are
majorized by raw L² norms of the available phase components. -/
def velocityH2ProfileBound (f : Phase → ℝ) (x : V) : ℝ≥0∞ :=
  velocityL2Profile f x + ∑ j : Fin 3, velocityL2Profile
    (phaseDirectionalDerivative (0, b j) (phaseDirectionalDerivative (0, b j) f)) x

/-- The velocity Lipschitz bound also uses the H² majorant of each first derivative. -/
def velocityLipProfileBound (f : Phase → ℝ) (x : V) : ℝ≥0∞ :=
  velocityH2ProfileBound f x + ∑ j : Fin 3, velocityH2ProfileBound
    (phaseDirectionalDerivative (0, b j) f) x

/-- The `H²` majorant of a smooth phase field is measurable. -/
theorem measurable_velocityH2ProfileBound {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) :
    Measurable (velocityH2ProfileBound f) := by
  unfold velocityH2ProfileBound
  refine (measurable_velocityL2Profile hf.continuous.measurable).add ?_
  exact Finset.measurable_sum _ fun j _ => measurable_velocityL2Profile
    (contDiff_phaseDirectionalDerivative (contDiff_phaseDirectionalDerivative hf _)
      _).continuous.measurable

/-- The Lipschitz majorant of a smooth phase field is measurable. -/
theorem measurable_velocityLipProfileBound {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) :
    Measurable (velocityLipProfileBound f) := by
  unfold velocityLipProfileBound
  exact (measurable_velocityH2ProfileBound hf).add (Finset.measurable_sum _ fun j _ =>
    measurable_velocityH2ProfileBound (contDiff_phaseDirectionalDerivative hf _))

/-- The Schwartz velocity section commutes with the corresponding phase derivative. -/
theorem sliceLineDeriv_eq {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (e x : V) :
    ∂_{e} (smoothVelocitySlice f hf hc x) =
      smoothVelocitySlice (phaseDirectionalDerivative (0, e) f)
        (contDiff_phaseDirectionalDerivative hf _) (hasCompactSupport_phaseDirectionalDerivative
          hc _) x := by
  ext v
  rw [lineDeriv_smoothVelocitySlice_apply, smoothVelocitySlice_apply]
  rfl

/-- Comparison of the coordinate majorant with the Sobolev velocity slice. -/
theorem enorm_smoothVelocitySlice_H2_le {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : V) :
    ‖B[2, smoothVelocitySlice f hf hc x]‖ₑ ≤ velocityH2ProfileBound f x := by
  refine (enorm_velocityBesselTwo_le (smoothVelocitySlice f hf hc x)).trans ?_
  simp only [sliceLineDeriv_eq, velocityH2ProfileBound,
    velocityL2Profile]
  refine add_le_add le_rfl ?_
  apply mul_le_of_le_one_left'
  apply ENNReal.ofReal_le_one.mpr
  have hπ : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three, sq_nonneg Real.pi]
  exact inv_le_one_of_one_le₀ hπ

/-- The spatial L² majorant for the ordinary two velocity derivatives. -/
theorem eLpNorm_velocityH2ProfileBound_le {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) :
    eLpNorm (velocityH2ProfileBound f) 2 volume ≤ eLpNorm f 2 volume +
      ∑ j : Fin 3, eLpNorm
        (phaseDirectionalDerivative (0, b j) (phaseDirectionalDerivative (0, b j) f)) 2 volume := by
  let G (j : Fin 3) := phaseDirectionalDerivative (0, b j) (phaseDirectionalDerivative (0, b j) f)
  have hG (j : Fin 3) : Measurable (G j) :=
    (contDiff_phaseDirectionalDerivative (contDiff_phaseDirectionalDerivative hf _)
      _).continuous.measurable
  have hm (j : Fin 3) : Measurable (velocityL2Profile (G j)) := measurable_velocityL2Profile (hG j)
  have hs := eLpNorm_sum_le (μ := (volume : Measure V)) (p := 2)
    (f := fun j => velocityL2Profile (G j))
    (s := Finset.univ) (fun j _ => (hm j).aestronglyMeasurable) (by norm_num)
  have he : velocityH2ProfileBound f = velocityL2Profile f + ∑ j, velocityL2Profile (G j) := by
    funext x
    simp only [velocityH2ProfileBound, Pi.add_apply, Finset.sum_apply, G]
  rw [he]
  have hsum : Measurable (∑ j, velocityL2Profile (G j)) := by
    have hmeas := Finset.measurable_sum (Finset.univ : Finset (Fin 3)) (fun j _ => hm j)
    simpa only [← Finset.sum_apply] using hmeas
  have hAdd := eLpNorm_add_le (μ := (volume : Measure V)) (p := 2)
    (f := velocityL2Profile f) (g := ∑ j, velocityL2Profile (G j))
    (measurable_velocityL2Profile hf.continuous.measurable).aestronglyMeasurable
    hsum.aestronglyMeasurable (by norm_num)
  refine hAdd.trans ?_
  simp only [eLpNorm_velocityL2Profile hf.continuous.measurable,
    show ∀ j, eLpNorm (velocityL2Profile (G j)) 2 volume = eLpNorm (G j) 2 volume from
      fun j => eLpNorm_velocityL2Profile (hG j)] at hs ⊢
  exact add_le_add le_rfl hs

/-- The first-order velocity majorant used for the high A1 branch. -/
def velocityH1ProfileBound (f : Phase → ℝ) (x : V) : ℝ≥0∞ :=
  velocityL2Profile f x + ∑ j : Fin 3,
    velocityL2Profile (phaseDirectionalDerivative (0, b j) f) x

/-- The `H¹` majorant of a smooth phase field is measurable. -/
theorem measurable_velocityH1ProfileBound {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) :
    Measurable (velocityH1ProfileBound f) := by
  unfold velocityH1ProfileBound
  exact (measurable_velocityL2Profile hf.continuous.measurable).add
    (Finset.measurable_sum _ fun j _ =>
      measurable_velocityL2Profile (contDiff_phaseDirectionalDerivative hf _).continuous.measurable)

/-- The velocity Lipschitz majorant costs at most three derivatives. -/
theorem enorm_smoothVelocitySlice_Lip_le {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : V) :
    ‖B[2, smoothVelocitySlice f hf hc x]‖ₑ + ∑ j : Fin 3,
      ‖B[2, ∂_{b j} (smoothVelocitySlice f hf hc x)]‖ₑ ≤ velocityLipProfileBound f x := by
  unfold velocityLipProfileBound
  refine add_le_add (enorm_smoothVelocitySlice_H2_le hf hc x) (Finset.sum_le_sum fun j _ => ?_)
  rw [sliceLineDeriv_eq hf hc]
  exact enorm_smoothVelocitySlice_H2_le (contDiff_phaseDirectionalDerivative hf _)
    (hasCompactSupport_phaseDirectionalDerivative hc _) x

end KineticTheory.Boltzmann.AMUXY.JFA
