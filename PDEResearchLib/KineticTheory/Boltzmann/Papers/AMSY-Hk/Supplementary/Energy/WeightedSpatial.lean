import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # The spatially integrated form of AMSY (3.14) -/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f
v) q volume)`. -/
local notation "n[" p "," q "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume)

/-- Jointly measurable inputs give a measurable spatial collision pairing. -/
theorem measurable_extendedWeightedSelfCollision {X : Type*} [MeasurableSpace X]
    (K : CollisionKernel 3) (γ k : ℝ) {F f : X → V → ℝ}
    (hF : Measurable (Function.uncurry F)) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => extendedWeightedSelfCollision K γ k (F x) (f x)) := by
  haveI : SFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    set_option synthInstance.maxSize 512 in infer_instance
  let u (x : X) (v : V) := bracket v ^ k * f x v
  have hbr : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
  have hu : Measurable (Function.uncurry u) :=
    ((continuous_bracket_rpow _).measurable.comp measurable_snd).mul hf
  have hE : Measurable (fun x => collisionDifferenceEnergyWith K (F x) (u x)) := by
    let I (xz : X × Z) := ENNReal.ofReal (F xz.1 xz.2.1.2 *
      (u xz.1 (postVel xz.2.1.1 xz.2.1.2 xz.2.2) - u xz.1 xz.2.1.1) ^ 2)
    have hI : Measurable I := by
      unfold I
      fun_prop
    exact hI.lintegral_prod_right'
  have hQ : Measurable (fun x => weightedSelfCollision K γ k (F x) (f x)) := by
    let A (y : (X × V) × V) := ‖y.2 - y.1.2‖ ^ γ * u y.1.1 y.2 ^ 2
    have hA : Measurable A := by unfold A; fun_prop
    have hA' := (hA.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have hM := (hF.mul hA').stronglyMeasurable.integral_prod_right' (ν := volume)
    have hC : Measurable (fun y : X × Z => cosineCollisionSquare k (F y.1) (u y.1) y.2) := by
      have ha := measurable_commutatorCosine k
      unfold cosineCollisionSquare
      dsimp only
      fun_prop
    have hR : Measurable (fun y : X × Z =>
        regularCosineCommutatorIntegrand k (F y.1) (f y.1) (u y.1) y.2) := by
      unfold regularCosineCommutatorIntegrand regularCommutatorIntegrand
      dsimp only
      fun_prop
    have hO : Measurable (fun y : X × Z =>
        oddCommutatorIntegrandOnFunctions (commutatorCosine k) (F y.1) (u y.1) (u y.1) y.2) := by
      have ha := measurable_commutatorCosine k
      unfold oddCommutatorIntegrandOnFunctions
      dsimp only
      fun_prop
    have hC' := (hC.stronglyMeasurable.integral_prod_right' (ν := K.collisionMeasure)).measurable
    have hR' := (hR.stronglyMeasurable.integral_prod_right' (ν := K.collisionMeasure)).measurable
    have hO' := (hO.stronglyMeasurable.integral_prod_right' (ν := K.collisionMeasure)).measurable
    exact (((hM.measurable.const_mul (-(angularCosineLoss K (2 * k - 3 - γ) / 2))).sub
      (hC'.div_const 2)).add hR').add (hO'.const_mul k)
  exact Measurable.ite (measurableSet_eq_fun hE measurable_const) measurable_const
    (continuous_coe_real_ereal.measurable.comp hQ)

/-- Spatial integral of the extended real collision pairing. An integrable
upper bound makes the positive integral finite and permits an infinite
negative integral. -/
def integralExtendedWeightedSelfCollision {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (K : CollisionKernel 3) (γ k : ℝ) (F f : X → V → ℝ) : EReal :=
  ((∫⁻ x, (extendedWeightedSelfCollision K γ k (F x) (f x)).toENNReal ∂ν) : EReal) -
    ((∫⁻ x, (-extendedWeightedSelfCollision K γ k (F x) (f x)).toENNReal ∂ν) : EReal)

/-- An integrable almost-everywhere upper bound also bounds the extended
integral used for the weighted collision form. -/
theorem integral_extended_le_of_ae_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {q : X → EReal} {r : X → ℝ} (_hq : AEMeasurable q ν) (hr : Integrable r ν)
    (h : ∀ᵐ x ∂ν, q x ≤ Real.toEReal (r x)) :
    ((∫⁻ x, (q x).toENNReal ∂ν) : EReal) -
      ((∫⁻ x, (-q x).toENNReal ∂ν) : EReal) ≤ Real.toEReal (∫ x, r x ∂ν) := by
  let p := ∫⁻ x, (q x).toENNReal ∂ν
  let n := ∫⁻ x, (-q x).toENNReal ∂ν
  let R (x : X) := max (r x) 0
  let S (x : X) := max (-r x) 0
  have hR : Integrable R ν := hr.pos_part
  have hS : Integrable S ν := hr.neg.pos_part
  have hR₀ (x : X) : 0 ≤ R x := le_max_right _ _
  have hS₀ (x : X) : 0 ≤ S x := le_max_right _ _
  have hP : p ≤ ENNReal.ofReal (∫ x, R x ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hR (ae_of_all _ hR₀)]
    apply lintegral_mono_ae
    filter_upwards [h] with x hx
    exact (EReal.toENNReal_le_toENNReal hx).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hN : ENNReal.ofReal (∫ x, S x ∂ν) ≤ n := by
    rw [ofReal_integral_eq_lintegral_ofReal hS (ae_of_all _ hS₀)]
    apply lintegral_mono_ae
    filter_upwards [h] with x hx
    have he : ENNReal.ofReal (S x) = ENNReal.ofReal (-r x) := by
      simp only [S, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    rw [he]
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hx)
  change (p : EReal) - (n : EReal) ≤ _
  by_cases hnt : n = ⊤
  · rw [hnt, EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_le
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hP
  have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
  have hn := ENNReal.toReal_mono hnt hN
  rw [ENNReal.toReal_ofReal (integral_nonneg hR₀)] at hp
  rw [ENNReal.toReal_ofReal (integral_nonneg hS₀)] at hn
  rw [← EReal.coe_ennreal_toReal hpt, ← EReal.coe_ennreal_toReal hnt,
    ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have he : ∫ x, r x ∂ν = (∫ x, R x ∂ν) - ∫ x, S x ∂ν := by
    rw [← integral_sub hR hS]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only [R, S]
      rcases le_total (r x) 0 with h₀ | h₀
      · rw [max_eq_right h₀, max_eq_left (neg_nonneg.mpr h₀)]
        ring
      · rw [max_eq_left h₀, max_eq_right (neg_nonpos.mpr h₀), sub_zero]
  rw [he]
  exact sub_le_sub hp hn

/-- Equation (3.14) with the spatial integral, valid in particular for Haar
measure on the torus. The four integrability premises are exactly those of
the velocity norms appearing in the inequality. -/
theorem exists_integralExtendedWeightedSelfCollision_coercive
    {K : CollisionKernel 3} {s γ k a c C : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hk₁ : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ δ : ℝ≥0∞, ∃ α β D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < α ∧ 0 < β ∧ 0 < D ∧
      ∀ {X : Type*} [MeasurableSpace X] (ν : Measure X) (g f : X → V → ℝ)
        (H : X → WeightedBesselPotentialSpace V ℂ s (γ / 2) 2),
        let F (x : X) (v : V) := stdMaxwellian 3 v + g x v
        let W (x : X) := n[k + γ / 2,2,f x] ^ 2
        let P (x : X) := n[γ,1,f x] * n[k + γ / 2,2,g x] * n[k + γ / 2,2,f x]
        let R (x : X) := n[k,2,f x] ^ 2 + n[1 + γ,1,f x] * n[k,2,g x] * n[k,2,f x]
        Measurable (Function.uncurry g) → Measurable (Function.uncurry f) →
        (∀ᵐ x ∂ν, (∀ᵐ v ∂volume, 0 ≤ F x v) ∧
          N[3 + γ + 2 * s,1,g x] ≤ δ ∧ N[k + γ / 2,2,g x] ≠ ⊤ ∧ N[k + γ / 2,2,f x] ≠ ⊤ ∧
          (BesselPotentialSpace.toL2 ℂ hs₀.le (H x).toBessel : V → ℂ) =ᵐ[volume]
            (fun v => (bracket v ^ (k + γ / 2) * f x v : ℝ))) →
        Integrable W ν → Integrable (fun x => ‖H x‖ ^ 2) ν →
        Integrable P ν → Integrable R ν →
        integralExtendedWeightedSelfCollision ν K γ k F f ≤ Real.toEReal
          ((partnerAngularMoment K γ k).toReal * (∫ x, P x ∂ν) + D * (∫ x, R x ∂ν) -
            α * (∫ x, W x ∂ν) - β * (∫ x, ‖H x‖ ^ 2 ∂ν)) := by
  obtain ⟨δ, α, β, D, hδ, hδ₁, hα, hβ, hD, hbound⟩ :=
    exists_extendedWeightedSelfCollision_coercive hK hs₀ hs hfwd hk hkin hγ hγ₁ ha hc hC hang hk₁
  refine ⟨δ, α, β, D, hδ, hδ₁, hα, hβ, hD, ?_⟩
  intro X _ ν g f H F W P R hg hf hsmall hW hH hP hR
  let A := (partnerAngularMoment K γ k).toReal
  let J (x : X) := A * P x + D * R x - α * W x - β * ‖H x‖ ^ 2
  have hJ : Integrable J ν :=
    (((hP.const_mul A).add (hR.const_mul D)).sub (hW.const_mul α)).sub (hH.const_mul β)
  have hpt : ∀ᵐ x ∂ν, extendedWeightedSelfCollision K γ k (F x) (f x) ≤ Real.toEReal (J x) := by
    filter_upwards [hsmall] with x hx
    obtain ⟨hF, hgs, hgW, hfW, hrep⟩ := hx
    have hp : Measurable (fun v : V => (x, v)) := measurable_const.prodMk measurable_id
    have hgx : Measurable (g x) := hg.comp hp
    have hfx : Measurable (f x) := hf.comp hp
    simpa only [J, A, F, P, R, W, mul_assoc] using hbound hgx hfx hgs hgW hfW hF (H x) hrep
  have hFm : Measurable (Function.uncurry F) :=
    (continuous_maxwellian.measurable.comp measurable_snd).add hg
  have hq := (measurable_extendedWeightedSelfCollision K γ k hFm hf).aemeasurable (μ := ν)
  have hi := integral_extended_le_of_ae_le hq hJ hpt
  have he : (∫ x, J x ∂ν) =
      A * (∫ x, P x ∂ν) + D * (∫ x, R x ∂ν) -
        α * (∫ x, W x ∂ν) - β * (∫ x, ‖H x‖ ^ 2 ∂ν) := by
    change (∫ x, (((fun x => A * P x) + fun x => D * R x) - fun x => α * W x) x -
        β * ‖H x‖ ^ 2 ∂ν) = _
    rw [integral_sub (((hP.const_mul A).add (hR.const_mul D)).sub (hW.const_mul α))
      (hH.const_mul β)]
    simp only [Pi.sub_apply]
    rw [integral_sub ((hP.const_mul A).add (hR.const_mul D)) (hW.const_mul α)]
    simp only [Pi.add_apply]
    rw [integral_add (hP.const_mul A) (hR.const_mul D)]
    simp only [integral_const_mul]
  rw [he] at hi
  exact hi

end KineticTheory.Boltzmann.AMSY
