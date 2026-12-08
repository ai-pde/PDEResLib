import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.WeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.GlobalWeightedLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.RealPhaseInclusions
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.WeakTimeEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.GlobalEnergyClosure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.ViscousExistence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianDecay
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.SourceRepresentation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedGap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.PhaseMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection

/-! # The simultaneous viscosity and Galerkin limit for the polynomial equation -/

open Filter MeasureTheory Set PDEResLib WeakConv
open scoped ENNReal NNReal SchwartzMap Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "Y[" s "," m "," k "]" => WeightedJet.realSubmodule s m k
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed additive group structure on `[s, m₀, k]`. -/
local instance polynomialRealNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : NormedAddCommGroup Y[s, m₀, k] :=
  (WeightedJet.realSubmodule s m₀ k).normedAddCommGroup

set_option synthInstance.maxHeartbeats 150000 in
/-- The inner product space structure over `ℝ` on `[s, m₀, k]`. -/
local instance polynomialRealInner (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : InnerProductSpace ℝ Y[s, m₀, k] :=
  WeightedJet.realSubmoduleInnerProductSpace s m₀ k

set_option synthInstance.maxHeartbeats 150000 in
/-- `[s, m₀, k]` is complete. -/
local instance polynomialRealComplete (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : CompleteSpace Y[s, m₀, k] :=
  WeightedJet.realSubmoduleCompleteSpace s m₀ k

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 1500000 in
/-- If `∀ j, ‖u j‖ ≤ D`, then there exists `(ns : ℕ → ℕ) (U : Lp Y[s, m₀, k] 2 ν)` such that `ns`
is strictly increasing and `WeakTendsto (fun j => u (ns j)) U`. -/
private theorem exists_polynomial_weak_subsequence {s k D : ℝ} {m₀ : ℝ≥0} {ν : Measure ℝ}
    (u : ℕ → Lp Y[s, m₀, k] 2 ν)
    (hu : ∀ j, ‖u j‖ ≤ D) :
    ∃ (ns : ℕ → ℕ) (U : Lp Y[s, m₀, k] 2 ν), StrictMono ns ∧
      WeakTendsto (fun j => u (ns j)) U := by
  let E := Y[s, m₀, k]
  let H := Lp E 2 ν
  letI : InnerProductSpace ℝ H := MeasureTheory.L2.innerProductSpace
  letI : CompleteSpace H := inferInstanceAs (CompleteSpace (Lp E 2 ν))
  exact exists_weak_subseq_of_bounded_span (H := H) hu

/-- Weak convergence is preserved by the maps into the two polynomial spaces. -/
private theorem weakTendsto_map_two_polynomial_spaces {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {v : ℕ → V} {u : V}
    (h : WeakTendsto v u) (I : V →L[ℝ] W) (C : W →L[ℝ] X) :
    WeakTendsto (fun n => C (I (v n))) (C (I u)) :=
  (h.map I).map C

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 1500000 in
/-- Map a weakly convergent sequence in the dissipation space to the
zeroth phase components used by the separated collision tests. -/
theorem weakTendsto_polynomial_top_components {s k l : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hk : k ≤ l) {ν : Measure ℝ}
    {u : ℕ → Lp Y[s, m₀, l] 2 ν} {U : Lp Y[s, m₀, l] 2 ν}
    (h : WeakTendsto u U) :
    let I := realPhaseInclusion m₀ hs hk
    let C := realTopComponent m₀ k
    let P := C.compLpL 2 ν
    WeakTendsto (fun n => P (I.compLpL 2 ν (u n))) (P (I.compLpL 2 ν U)) := by
  intro I C P
  let V := Lp Y[s, m₀, l] 2 ν
  let W := Lp Y[0, m₀, k] 2 ν
  let X := Lp (PhaseL2 0 (derivativeWeight m₀ k none)) 2 ν
  let J : V →L[ℝ] W := I.compLpL 2 ν
  change WeakTendsto (fun n => P (J (u n))) (P (J U))
  exact @weakTendsto_map_two_polynomial_spaces V W X _ _ _ _ _ _ u U h J P

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A uniformly bounded sequence of projected solutions of (S1) has a
subsequence satisfying the inviscid weak equation. The same subsequence
is available for both weighted energy limits. -/
theorem exists_polynomialWeakEquation_of_bounded_projections {K : CollisionKernel 3}
    {s γ k T lam M D : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (R : ℕ) (g q : ℝ → WeightedJet 0 m₀ k) (f₀ : WeightedJet 0 m₀ k)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0)) :
    let ν := volume.restrict (Ioo 0 T)
    let I := realPhaseInclusion m₀ hs₀ (show k ≤ k + γ / 2 by linarith)
    let H := Lp Y[s, m₀, k + γ / 2] 2 ν
    ∀ u : ℕ → H, (∀ j, ‖u j‖ ≤ D) →
      let f (j : ℕ) (t : ℝ) := (I.compLpL 2 ν (u j) t).val
      (∀ n : Modes, ∀ᶠ j in atTop,
        ∀ (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
          let fⱼ (r : ℝ) := (f j r).component none
          let L t v := frozenPhaseTestResidual K n φ η (fun r => (g r).component none) t v +
            (η t : ℂ) * polynomialPhaseCorrection K R M n φ v
          let D₀ := viscousPhaseTestResidual (m₀ : ℝ) lam n φ η
          (∫ t in Ioo 0 T, L t (fⱼ t)) + (κ j : ℂ) * (∫ t in Ioo 0 T, D₀ t (fⱼ t)) =
            (η 0 : ℂ) * f₀.moment n φ + ∫ t in Ioo 0 T, (η t : ℂ) *
              collisionMoment K n φ (g t).perturbation (q t).perturbation) →
      ∃ (ns : ℕ → ℕ) (U : H), StrictMono ns ∧ WeakTendsto (fun n => u (ns n)) U ∧
        PolynomialWeakEquation K T R M g (fun t => (I.compLpL 2 ν U t).val) q f₀ := by
  intro ν I H u hu f hEq
  obtain ⟨ns, U, hns, hU⟩ :=
    exists_polynomial_weak_subsequence (s := s) (m₀ := m₀) (k := k + γ / 2) (ν := ν) u hu
  let C := realTopComponent m₀ k
  let P := C.compLpL 2 ν
  let b (v : Lp Y[0, m₀, k] 2 ν) (t : ℝ) := (v t).val
  have hb (v : Lp Y[0, m₀, k] 2 ν) : MemLp (b v) 2 ν :=
    (Lp.memLp v).of_le
      (continuous_subtype_val.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
      (ae_of_all _ fun _ => le_rfl)
  have he (v : Lp Y[0, m₀, k] 2 ν) :
      P v = (WeightedJet.memLp_top_component (hb v)).toLp _ := by
    apply Lp.ext
    exact (C.coeFn_compLpL v).trans (WeightedJet.memLp_top_component (hb v)).coeFn_toLp.symm
  let F (j : ℕ) := I.compLpL 2 ν (u (ns j))
  let V := I.compLpL 2 ν U
  have hlim : WeakTendsto (fun j => P (F j)) (P V) :=
    weakTendsto_polynomial_top_components hs₀ (show k ≤ k + γ / 2 by linarith) hU
  refine ⟨ns, U, hns, hU, ?_⟩
  apply polynomialWeakEquation_of_projected_weak_limit hK hk hs hγ hγ₁ hkin hw R M
    g (b V) q f₀ (fun j => b (F j)) hg (hb V) (fun j => hb (F j))
      (hκ.comp hns.tendsto_atTop)
  · simpa only [he] using hlim
  · exact fun n => hns.tendsto_atTop.eventually (hEq n)

end KineticTheory.Boltzmann.AMSY
