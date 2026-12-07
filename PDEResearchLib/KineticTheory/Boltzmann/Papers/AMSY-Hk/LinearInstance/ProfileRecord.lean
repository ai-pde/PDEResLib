import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ProfileHypotheses
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialInitialReal

/-! # Initial data and the horizon-independent growth bound for (E1) -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped ProjectedSpace ForwardFormInstances

/-- The real weighted jet space `WeightedJet.realSubmodule s m (k + γ / 2)`. -/
local notation "W[" s "," γ "," m "," k "]" => WeightedJet.realSubmodule s m (k + γ / 2)

attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The real initial datum has the correct pivot coordinates and energy. -/
theorem exists_forward_profile_initial {K : CollisionKernel 3}
    {k T : ℝ} {m₀ : ℝ≥0} {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (hf : IsWeakSolution K T f₀ f) (hT : 0 < T) :
    ∃ u₀ : forwardEnergySubmodule 0 m₀ k,
      u₀.val = weightedEnergyToRange 0 m₀ k f₀ ∧ ‖u₀‖ ^ 2 ≤ ‖f₀‖ ^ 2 := by
  have hReal := hf.initial_isReal_of_positive_time hT
  let I := realForwardEnergyEquiv 0 m₀ k
  let v : WeightedJet.realSubmodule 0 m₀ k := ⟨f₀, hReal⟩
  refine ⟨I v, rfl, ?_⟩
  obtain ⟨_, _, hE⟩ := @exists_norm_sq_le_energy 0 m₀ k
  exact (norm_sq_realForwardEnergyEquiv v).trans_le (hE f₀).1

/-- A radius bound on the background gives a growth constant independent of the horizon. -/
theorem forward_profile_growth_bound {W : Type*} [Norm W]
    {T A ρ r : ℝ} (G : ℝ → W) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hRadius : ρ ≤ r)
    (hD : (∫ t in Ioo 0 T, ‖G t‖ ^ 2) ≤ ρ ^ 2) :
    Real.exp (2 * ∫ t in Ioo 0 T, 2 * A * ‖G t‖ ^ 2) ≤ Real.exp (4 * A * r ^ 2) := by
  rw [integral_const_mul]
  apply Real.exp_le_exp.mpr
  have hd := hD.trans (pow_le_pow_left₀ hρ hRadius 2)
  calc
    2 * (2 * A * ∫ t in Ioo 0 T, ‖G t‖ ^ 2) =
        (4 * A) * ∫ t in Ioo 0 T, ‖G t‖ ^ 2 := by ring
    _ ≤ 4 * A * r ^ 2 := mul_le_mul_of_nonneg_left hd (by positivity)

set_option maxHeartbeats 980000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Forward evolution data satisfying the matching identities realize the physical forward forms.
-/
private theorem physical_forward_forms_of_matches {K : CollisionKernel 3}
    {s γ k T rate M : ℝ} {m₀ : ℝ≥0} (hs : 0 ≤ s) (hγ : 0 ≤ γ)
    (hs₁ : s ≤ 1) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hm : 1 ≤ 2 * (m₀ : ℝ)) (hk : 0 ≤ k - 2 * m₀) (R : ℕ)
    (Q : ForwardPolynomialCollision K s γ k m₀ hs hγ)
    (G : ℝ → W[s, γ, m₀, k]) (f : ℝ → WeightedJet 0 m₀ k)
    (P : ForwardEvolutionData s γ k m₀)
    (hEq : ForwardPhysicalLift hs hγ T G f)
    (hI : P.incVW = forwardTrialToDissipation m₀ k hs₁ hγ₁)
    (hS : P.skewForm = forwardTransportForm (k := k) hm)
    (hForm : P.gardingForm = fun t =>
      -(Q.background (G t) + Q.maxwellian) + forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate) :
    PhysicalForwardForms (K := K) (T := T) hs hγ rate f R M P := by
  refine ⟨hs₁, hγ₁, hm, hk, Q, G, hEq, ?_, ?_, ?_⟩
  · intro v
    exact congrArg (fun I => I v) hI
  · intro v z
    exact congrArg (fun S => S v z) hS
  · refine ae_of_all _ fun t p v => ?_
    exact (congrArg (fun F => F t p v) hForm).trans rfl

set_option maxHeartbeats 970000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Item (b) follows from the forward collision and absorption inequalities
with compatible scalar constants. -/
theorem frameworkForwardRecord_of_garding {K : CollisionKernel 3} {s γ k : ℝ}
    {m₀ : ℝ≥0} {hs : 0 ≤ s} {hγ : 0 ≤ γ}
    (hs₁ : s ≤ 1) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hm : 1 ≤ 2 * (m₀ : ℝ)) (hk : 0 ≤ k - 2 * m₀)
    (C : FrameworkProfileConstants) {α β δ A D : ℝ}
    (Q : ForwardPolynomialCollision K s γ k m₀ hs hγ)
    (hQ : ForwardCollisionDiagonalBound hs hs₁ hγ hγ₁ Q α β δ A D)
    (hG : ForwardGardingBound hs hs₁ hγ hγ₁ C.cutoffRadius hk (α / 4) β D
      C.cutoffStrength C.coercivity)
    (hA : 0 ≤ A) (hδ : C.radius ≤ δ) (hRate : C.rate ≤ 1)
    (hDatum : C.pivot * C.growth ≤ C.datum)
    (hGrowth : Real.exp (4 * A * C.radius ^ 2) ≤ C.growth)
    (hPivot : ∀ u : W[s, γ, m₀, k],
      let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
      ‖(I u).val‖ ^ 2 ≤ C.pivot * ‖forwardDissipationToEnergy m₀ k hs hγ u‖ ^ 2) :
    FrameworkForwardRecord K (k := k) (m₀ := m₀) hs hγ C := by
  intro T ρ f₀ f hT hρ hRadius _ hLoc
  let R := C.cutoffRadius
  let M := C.cutoffStrength
  obtain ⟨u₀, hu₀, hInit⟩ := exists_forward_profile_initial hLoc.weak hT
  let build := @ForwardCollisionDiagonalBound.exists_local_forward_data K
    s γ k α β δ A D T ρ M C.coercivity C.rate m₀ hs hs₁ hγ hγ₁ Q
  let localData := build hQ hm R hk hG hT C.coercivity_pos hRate
  let record := localData hA hρ.le (hRadius.trans hδ) (f := f) (f₀ := f₀)
  obtain ⟨G, P, hEq, hD, hP⟩ := record hLoc
  obtain ⟨hPT, hI, hL, hSkew, hSkewForm, hc, hCoeff, hForm⟩ := hP
  refine ⟨P, u₀, hPT, hSkew, hc, ?_, hu₀, ?_, ?_, ?_, ?_⟩
  · intro u
    exact congrArg (fun L => L u) hL
  · intro u p hLift
    filter_upwards [hLift] with t ht
    have hp := hPivot (u t)
    rw [hL]
    exact (congrArg (fun x => ‖x‖ ^ 2) ht.symm).le.trans hp
  · calc
      C.pivot * (‖u₀‖ ^ 2 * C.growth) = (C.pivot * C.growth) * ‖u₀‖ ^ 2 := by ring
      _ ≤ (C.pivot * C.growth) * ‖f₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hInit (mul_nonneg (by linarith [C.pivot_ge_one]) C.growth_pos.le)
      _ ≤ C.datum * ‖f₀‖ ^ 2 := mul_le_mul_of_nonneg_right hDatum (sq_nonneg _)
  · rw [hCoeff]
    exact (forward_profile_growth_bound G hA hρ.le hRadius hD.le).trans hGrowth
  · let forms := @physical_forward_forms_of_matches K s γ k T C.rate M m₀
      hs hγ hs₁ hγ₁ hm hk R Q G f P
    exact forms hEq hI hSkewForm hForm

set_option maxHeartbeats 970000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The forward record permits any smaller positive radius and rate, with the
Gaussian constants left for the estimates on the chosen cutoff. -/
theorem exists_frameworkForwardRecord_constants {K : CollisionKernel 3}
    {s γ k a c C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hm₁ : 1 < (m₀ : ℝ)) (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2) :
    ∃ (δ : ℝ) (R : ℕ) (M Kp : ℝ), 0 < δ ∧ 0 < M ∧ 0 < Kp ∧
      ∀ {ρ rate gE gD gS : ℝ}, 0 < ρ → ρ ≤ δ → 0 < rate → rate ≤ 1 →
        0 ≤ gE → 0 ≤ gD → 0 ≤ gS →
      ∃ P : FrameworkProfileConstants,
        P.radius = ρ ∧ P.rate = rate ∧ P.gaussianEnergy = gE ∧
        P.gaussianDissipation = gD ∧ P.gaussianSup = gS ∧
        P.cutoffRadius = R ∧ P.cutoffStrength = M ∧
        P.pivot * P.growth / P.coercivity ≤ Kp ∧
        min (1 / 4) (1 / (4 * Kp * (gE + 1))) ≤ P.small ∧
        FrameworkForwardRecord K (k := k) (m₀ := m₀) hs.le hγ.le P := by
  have hmass : γ / 2 ≤ 3 * (m₀ : ℝ) := by linarith
  have hk₀ : 0 ≤ k - 2 * m₀ := by linarith
  have hhalf : 1 ≤ 2 * (m₀ : ℝ) := by linarith
  let collision := @exists_framework_forwardGarding K s γ k a c C B m₀
    hK hfwd hk hkin hs hs₁ hγ hγ₁ ha hc hC hang hm₁ hm₀ hw hweight hmass hk₀
  obtain ⟨Q, δ, α, β, A, D, R, M, b, hδ, hM, hb, hA, hQ, hG⟩ := collision
  let pivot := @exists_forward_solution_pivot_comparison s γ k m₀ hs.le hγ.le
  obtain ⟨N, hN, hPivot⟩ := pivot
  have hN₀ : 0 < N := by linarith
  let Kp := N * Real.exp (4 * A * δ ^ 2) / b
  have hKp : 0 < Kp := by positivity
  have hKpb : 1 ≤ Kp * b := by
    have h1 : 1 ≤ Real.exp (4 * A * δ ^ 2) := Real.one_le_exp (by positivity)
    have h2 : Kp * b = N * Real.exp (4 * A * δ ^ 2) := by
      dsimp only [Kp]
      field_simp
    rw [h2]
    nlinarith
  refine ⟨δ, R, M, Kp, hδ, hM, hKp, ?_⟩
  intro ρ rate gE gD gS hρ hρδ hRate hRate₁ hgE hgD hgS
  let g := Real.exp (4 * A * ρ ^ 2)
  let η := min (1 / 4) (b / (4 * (gE + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : 4 * η ≤ 1 := by linarith [min_le_left (1 / 4 : ℝ) (b / (4 * (gE + 1)))]
  have hη₂ : 4 * η * gE ≤ b := by
    have hden : 0 < 4 * (gE + 1) := by positivity
    have hb' := (le_div_iff₀ hden).mp (min_le_right (1 / 4 : ℝ) (b / (4 * (gE + 1))))
    have hη₀ : 0 ≤ η := hη.le
    dsimp only [η] at hη₀ ⊢
    nlinarith only [hb', hη₀]
  let P : FrameworkProfileConstants :=
    ⟨ρ, rate, η, gE, b, N * g, gD, gS, N, g, hρ, hRate, hη.le, hgE, hb,
      mul_pos (by linarith) (Real.exp_pos _), hgD, hgS, hN, Real.exp_pos _, hη₁, hη₂, R, M, hM⟩
  have hRatio : P.pivot * P.growth / P.coercivity ≤ Kp := by
    change N * Real.exp (4 * A * ρ ^ 2) / b ≤ N * Real.exp (4 * A * δ ^ 2) / b
    have hsq : ρ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hρ.le hρδ 2
    have hexp : Real.exp (4 * A * ρ ^ 2) ≤ Real.exp (4 * A * δ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hN₀.le) hb.le
  have hSmallLower : min (1 / 4) (1 / (4 * Kp * (gE + 1))) ≤ P.small := by
    change min (1 / 4) (1 / (4 * Kp * (gE + 1))) ≤ min (1 / 4) (b / (4 * (gE + 1)))
    refine min_le_min le_rfl ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨P, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRatio, hSmallLower, ?_⟩
  have hCompare (u : WeightedJet.realSubmodule s m₀ (k + γ / 2)) := hPivot u 1
  let record := @frameworkForwardRecord_of_garding K s γ k m₀ hs.le hγ.le
    hs₁.le hmass hhalf hk₀ P α β δ A D Q
  have hPivot₀ (u : WeightedJet.realSubmodule s m₀ (k + γ / 2)) :
      let I := forwardRealInclusion (m₀ := m₀) hs.le (show k ≤ k + γ / 2 by linarith)
      ‖(I u).val‖ ^ 2 ≤ N * ‖forwardDissipationToEnergy m₀ k hs.le hγ.le u‖ ^ 2 := by
    simpa only [one_mul] using hCompare u
  have ready : FrameworkForwardRecord K (k := k) (m₀ := m₀) hs.le hγ.le P :=
    record hQ hG hA hρδ hRate₁ le_rfl le_rfl hPivot₀
  exact @ready

end KineticTheory.Boltzmann.AMSY
