import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeTimeTrace

/-! # The energy identity for a weighted jet with a dual time derivative -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The inner product space structure over `ℝ` on `WeightedJet s m₀ k`. -/
local instance (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ (WeightedJet s m₀ k) := InnerProductSpace.complexToReal

set_option maxHeartbeats 3800000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The jet triple used for the energy test with velocity-regularized data. -/
def weightedJetGelfand {s t k l : ℝ} (m₀ : ℝ≥0) (hs : s ≤ t) (hk : k ≤ l) :
    GelfandTriple (WeightedJet t m₀ l) (WeightedJet s m₀ k) := by
  let A := WeightedJet.inclusion (m₀ := m₀) hs hk
  let B : WeightedJet t m₀ l →L[ℝ] WeightedJet s m₀ k :=
    { toFun := A
      map_add' := A.map_add
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), A.map_smul]
      cont := A.continuous }
  have hι : Function.Injective (fun x : WeightedJet t m₀ l => B x) := by
    change Function.Injective (fun x : WeightedJet t m₀ l => A x)
    exact WeightedJet.inclusion_injective (m₀ := m₀) hs hk
  have hD : DenseRange (fun x : WeightedJet t m₀ l => B x) := by
    change DenseRange (fun x : WeightedJet t m₀ l => A x)
    exact WeightedJet.inclusion_denseRange (m₀ := m₀) hs hk
  exact { ι := B, injective := hι, denseRange := hD }

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A dual time derivative tested on a dense set of spatial and velocity
tests gives the weak derivative needed for the jet energy identity. -/
theorem weightedJetGelfand_memW_of_dense_tests {s t k l T : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ t) (hk : k ≤ l) {u : ℝ → WeightedJet t m₀ l}
    {w : ℝ → StrongDual ℝ (WeightedJet t m₀ l)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hw : MemLp w 2 (volume.restrict (Ioo 0 T)))
    {J : Type*} (j : J → WeightedJet t m₀ l) (hj : DenseRange j)
    (h : ∀ x : J, HasWeakLineDeriv volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun time => (weightedJetGelfand m₀ hs hk).jι (u time) (j x)) 1
      (fun time => w time (j x))) :
    (weightedJetGelfand m₀ hs hk).MemW 0 T 2 2 u w := by
  exact memW_of_dense_tests (weightedJetGelfand m₀ hs hk) hu hw j hj h

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The Hilbert energy of the continuous weighted jet representative is
absolutely continuous and its derivative is the weak dual pairing. -/
theorem weightedJetGelfand_energy {s t k l T : ℝ} {m₀ : ℝ≥0} (hs : s ≤ t) (hk : k ≤ l)
    (hT : 0 < T) {u : ℝ → WeightedJet t m₀ l} {w : ℝ → StrongDual ℝ (WeightedJet t m₀ l)}
    (hu : (weightedJetGelfand m₀ hs hk).MemW 0 T 2 2 u w) :
    let G := weightedJetGelfand m₀ hs hk
    let E (time : ℝ) := ‖G.continuousRep 0 T u time‖ ^ 2 / 2
    AbsolutelyContinuousOnInterval E 0 T ∧
      ∀ᵐ time ∂volume.restrict (Ioo 0 T), HasDerivAt E (w time (u time)) time := by
  intro G E
  have hc := hu.absolutelyContinuousOnInterval_norm_sq hT
  have hd := hu.ae_hasDerivAt_norm_sq hT
  refine ⟨?_, ?_⟩
  · simpa only [E, div_eq_mul_inv, mul_comm] using hc.const_mul ((2 : ℝ)⁻¹)
  · filter_upwards [hd] with time ht
    have he := ht.div_const (2 : ℝ)
    simpa only [E, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using he

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Integrate the tested energy inequality for a solution with a dual
time derivative. Any nonnegative viscous term included in the dissipation
can be retained on the left. -/
theorem weightedJetGelfand_energy_bound {s t k l T rate : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ t) (hk : k ≤ l) (hT : 0 < T) (hrate : 0 ≤ rate)
    {u : ℝ → WeightedJet t m₀ l} {w : ℝ → StrongDual ℝ (WeightedJet t m₀ l)}
    (hu : (weightedJetGelfand m₀ hs hk).MemW 0 T 2 2 u w) {D F : ℝ → ℝ}
    (hD : IntervalIntegrable D volume 0 T) (hF : IntervalIntegrable F volume 0 T)
    (hD₀ : ∀ time ∈ Icc 0 T, 0 ≤ D time) (hF₀ : ∀ time ∈ Icc 0 T, 0 ≤ F time) :
    let G := weightedJetGelfand m₀ hs hk
    let E (time : ℝ) := ‖G.continuousRep 0 T u time‖ ^ 2 / 2
    (∀ᵐ time ∂volume.restrict (Ioo 0 T),
      w time (u time) + D time ≤ rate * E time + F time) →
    ∀ time ∈ Icc 0 T, E time + (∫ τ in 0..time, D τ) ≤
      Real.exp (rate * T) * (E 0 + ∫ τ in 0..T, F τ) := by
  intro G E hweak
  obtain ⟨hE, hderiv⟩ := weightedJetGelfand_energy hs hk hT hu
  apply energy_add_integral_dissipation_le_exp hT.le hrate hE hD hF hD₀ hF₀
    (show 0 ≤ E 0 by unfold E; positivity)
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [hweak, hderiv] with time htime hdt
  have h := hdt.deriv
  change deriv E time = _ at h
  rwa [h]

end KineticTheory.Boltzmann.AMSY
