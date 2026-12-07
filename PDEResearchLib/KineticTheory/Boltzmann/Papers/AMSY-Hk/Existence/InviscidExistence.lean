import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.InviscidWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure
import PDEResearchLib.Toolkit.MeasureTheory.L2NormSqIntegral

/-! # The bounded limit of the projected frozen solutions -/

open MeasureTheory Filter Set PDEResLib WeakConv
open scoped NNReal ENNReal SchwartzMap Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "Y[" s "," m "," k "]" => WeightedJet.realSubmodule s m k

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Inclusion between the real weighted phase spaces preserves the
velocity distributions of every derivative component. -/
def realPhaseInclusion {s t k l : ℝ} (m₀ : ℝ≥0) (hs : s ≤ t) (hk : k ≤ l) :
    Y[t, m₀, l] →L[ℝ] Y[s, m₀, k] := by
  let A := WeightedJet.inclusion (m₀ := m₀) hs hk
  have h (u : Y[t, m₀, l]) : (A u.val).IsReal := by
    intro a
    filter_upwards [u.val.toDistribution_component_inclusion hs hk a, u.property a] with x hx hr
    exact hx.symm ▸ hr
  refine
    { toFun := fun u => ⟨A u.val, h u⟩
      map_add' := fun u v => Subtype.ext (A.map_add u.val v.val)
      map_smul' := fun c u => Subtype.ext (A.map_smul (c : ℂ) u.val)
      cont := (A.continuous.comp continuous_subtype_val).subtype_mk _ }

set_option synthInstance.maxHeartbeats 150000 in
/-- Successive inclusions give the same spatial and velocity distributions
as the inclusion that lowers both indices at once. -/
theorem WeightedJet.inclusion_comp_apply {r s t k l w : ℝ} {m₀ : ℝ≥0}
    (hrs : r ≤ s) (hst : s ≤ t) (hkl : k ≤ l) (hlw : l ≤ w)
    (u : WeightedJet t m₀ w) :
    WeightedJet.inclusion hrs hkl (WeightedJet.inclusion hst hlw u) =
      WeightedJet.inclusion (hrs.trans hst) (hkl.trans hlw) u := by
  apply WeightedJet.component_none_injective r m₀ k
  apply Lp.ext
  filter_upwards [(WeightedJet.inclusion hst hlw u).toDistribution_component_inclusion hrs hkl
      none, u.toDistribution_component_inclusion hst hlw none,
    u.toDistribution_component_inclusion (hrs.trans hst) (hkl.trans hlw) none] with x h₁ h₂ h₃
  exact WeightedBesselPotentialSpace.toDistribution_injective (h₁.trans (h₂.trans h₃.symm))

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The real-linear zeroth component used in the lower-weight convergence. -/
def realTopComponent (m₀ : ℝ≥0) (k : ℝ) :
    Y[0, m₀, k] →L[ℝ] PhaseL2 0 (derivativeWeight m₀ k none) := by
  let C := WeightedJet.component (s := 0) (m₀ := m₀) (k := k) none
  refine
    { toFun := fun u => C u.val
      map_add' := fun u v => C.map_add u.val v.val
      map_smul' := fun c u => by
        change C ((c : ℂ) • u.val) = (c : ℂ) • C u.val
        exact C.map_smul _ _
      cont := C.continuous.comp continuous_subtype_val }

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed additive group structure on `[s, m₀, k]`. -/
local instance inviscidRealNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : NormedAddCommGroup Y[s, m₀, k] :=
  (WeightedJet.realSubmodule s m₀ k).normedAddCommGroup

set_option synthInstance.maxHeartbeats 150000 in
/-- The inner product space structure over `ℝ` on `[s, m₀, k]`. -/
local instance inviscidRealInner (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : InnerProductSpace ℝ Y[s, m₀, k] :=
  WeightedJet.realSubmoduleInnerProductSpace s m₀ k

set_option synthInstance.maxHeartbeats 150000 in
/-- `[s, m₀, k]` is complete. -/
local instance inviscidRealComplete (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : CompleteSpace Y[s, m₀, k] :=
  WeightedJet.realSubmoduleCompleteSpace s m₀ k

/-- A representative of the time-dependent $L^2$ class as an ordinary function. -/
def timeL2Value {E : Type*} [NormedAddCommGroup E] {ν : Measure ℝ}
    (u : Lp E 2 ν) : ℝ → E := u

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
/-- Uniform energy and dissipation estimates on the projected solutions
give a real solution of the inviscid frozen equation with those bounds. -/
theorem exists_frozen_weak_of_uniform_projections {K : CollisionKernel 3}
    {s γ k T lam M D A : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (hD : 0 ≤ D) (hDA : D ^ 2 < A)
    (g : ℝ → WeightedJet 0 m₀ k) (f₀ : WeightedJet 0 m₀ k)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0)) :
    let ν := volume.restrict (Ioo 0 T)
    let I := realPhaseInclusion m₀ hs₀ (show k ≤ k + γ / 2 by linarith)
    ∀ u : ℕ → Lp Y[s, m₀, k + γ / 2] 2 ν,
      (∀ j, (∫ t, ‖(timeL2Value (E := Y[s, m₀, k + γ / 2]) (u j) t).val‖ ^ 2 ∂ν) ≤ D ^ 2) →
      (∀ j, ∀ᵐ t ∂ν, ‖(timeL2Value (E := Y[0, m₀, k]) (I.compLpL 2 ν (u j)) t).val‖ ≤ M) →
      (∀ n : Λ, ∀ᶠ j in atTop,
        ∀ (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
          (∫ t in Ioo 0 T, separatedAdjointResidual K (κ j) lam (g t)
            ((timeL2Value (E := Y[0, m₀, k]) (I.compLpL 2 ν (u j)) t).val) n φ (η t) (deriv η t)) =
            η 0 * (f₀.moment n φ).re + ∫ t in Ioo 0 T, η t *
              (collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)).re) →
      ∃ (f : ℝ → WeightedJet 0 m₀ k) (ns : ℕ → ℕ) (U : Lp Y[s, m₀, k + γ / 2] 2 ν),
        FrozenWeakEquation K T g f f₀ ∧ MemLp f ⊤ ν ∧ (∀ t, (f t).IsReal) ∧
        eLpNorm f ⊤ ν ≤ ENNReal.ofReal M ∧ HasVelocityDissipation s γ T f A ∧
        StrictMono ns ∧ WeakTendsto (fun n => u (ns n)) U ∧
        (∀ t, f t = (timeL2Value (E := Y[0, m₀, k]) (I.compLpL 2 ν U) t).val) := by
  intro ν I u hu hM hEq
  have hnorm (j : ℕ) : ‖u j‖ ≤ D := by
    have hsq := L2NormSq.norm_sq_eq_integral (u j)
    change ‖u j‖ ^ 2 = ∫ t, ‖(u j t).val‖ ^ 2 ∂ν at hsq
    exact le_of_sq_le_sq (hsq.le.trans (hu j)) hD
  let H := Lp Y[s, m₀, k + γ / 2] 2 ν
  letI : NormedAddCommGroup H := inferInstanceAs (NormedAddCommGroup (Lp Y[s, m₀, k + γ / 2] 2 ν))
  letI : InnerProductSpace ℝ H := MeasureTheory.L2.innerProductSpace
  letI : CompleteSpace H := inferInstanceAs (CompleteSpace (Lp Y[s, m₀, k + γ / 2] 2 ν))
  have hcompact : ∃ (ns : ℕ → ℕ) (U : H), StrictMono ns ∧
      WeakTendsto (fun i => u (ns i)) U :=
    exists_weak_subseq_of_bounded_span (H := H) hnorm
  obtain ⟨ns, U, hns, hU₀⟩ := hcompact
  have hU := hU₀.map (I.compLpL 2 ν)
  have hUn := hU₀.norm_le_of_frequently (Frequently.of_forall fun n => hnorm (ns n))
  have hUM := ae_norm_le_of_weakTendsto hU (fun n => hM (ns n))
  let u₁ (j : ℕ) := I.compLpL 2 ν (u (ns j))
  let F := I.compLpL 2 ν U
  let f (t : ℝ) := (F t).val
  let v (j : ℕ) (t : ℝ) := (u₁ j t).val
  have hf₂ : MemLp f 2 ν := (Lp.memLp F).of_le
    (continuous_subtype_val.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F))
    (ae_of_all _ fun t => le_rfl)
  have hv₂ (j : ℕ) : MemLp (v j) 2 ν := (Lp.memLp (u₁ j)).of_le
    (continuous_subtype_val.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (u₁ j)))
    (ae_of_all _ fun t => le_rfl)
  let C := realTopComponent m₀ k
  let C₂ := C.compLpL 2 ν
  have hC (G : Lp Y[0, m₀, k] 2 ν) (h : MemLp (fun t => (G t).val) 2 ν) :
      C₂ G = (WeightedJet.memLp_top_component h).toLp _ := by
    apply Lp.ext
    exact (C.coeFn_compLpL G).trans (WeightedJet.memLp_top_component h).coeFn_toLp.symm
  have hlim : WeakTendsto (fun j => (WeightedJet.memLp_top_component (hv₂ j)).toLp _)
      ((WeightedJet.memLp_top_component hf₂).toLp _) := by
    have h := hU.map C₂
    change WeakTendsto (fun j => C₂ (u₁ j)) (C₂ F) at h
    simp_rw [hC F hf₂, show ∀ j, C₂ (u₁ j) = (WeightedJet.memLp_top_component (hv₂ j)).toLp _
      from fun j => hC (u₁ j) (hv₂ j)] at h
    exact h
  refine ⟨f, ns, U, frozen_weak_equation_of_projected_weak_limit hK hk hkin hs hγ hγ₁ hw
    g f f₀ v hg hf₂ hv₂ (hκ.comp hns.tendsto_atTop) hlim
    (fun n => hns.tendsto_atTop.eventually (hEq n)), ?_, fun t => (F t).property, ?_, ?_,
    hns, hU₀, fun _ => rfl⟩
  · exact memLp_top_of_bound hf₂.1 M hUM
  · rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (show ∀ᵐ t ∂ν, ‖f t‖ ≤ M from hUM)
  · have hU₂ : MemLp (fun t => (U t).val) 2 ν := (Lp.memLp U).of_le
      (continuous_subtype_val.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U))
      (ae_of_all _ fun t => le_rfl)
    refine ⟨fun t => (U t).val, hU₂, ?_, ?_⟩
    · filter_upwards [I.coeFn_compLpL U] with t ht a
      change ∀ᵐ x : Position ∂volume, ((U t).val.component a x).toDistribution =
        ((F t).val.component a x).toDistribution
      rw [show F t = I (U t) from ht]
      have hweight : k ≤ k + γ / 2 := le_add_of_nonneg_right (by positivity)
      exact ((U t).val.toDistribution_component_inclusion hs₀ hweight a).mono
        (fun _ hx => hx.symm)
    · change (∫ t, ‖U t‖ ^ 2 ∂ν) < A
      rw [← L2NormSq.norm_sq_eq_integral]
      exact (pow_le_pow_left₀ (norm_nonneg U) hUn 2).trans_lt hDA

end KineticTheory.Boltzmann.AMSY
