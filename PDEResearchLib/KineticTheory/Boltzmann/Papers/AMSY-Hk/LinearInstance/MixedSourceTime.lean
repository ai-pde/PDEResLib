import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.MixedPhysicalDual
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ProfileHypotheses
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ForwardSolution

/-! # Time integrability of the mixed forward force -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {E G X Y W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The mixed force is square integrable when the low profile of each input is
essentially bounded and the high profiles are square integrable. -/
theorem memLp_forward_mixed_source_of_profiles {T C N₁ N₂ : ℝ}
    (S : E →L[ℝ] G →L[ℝ] StrongDual ℝ W)
    (L : E →L[ℝ] X) (R : G →L[ℝ] Y) (hC : 0 ≤ C)
    (hB : ∀ f g, ‖S f g‖ ≤ C * (‖L f‖ * ‖g‖ + ‖f‖ * ‖R g‖))
    {f : ℝ → E} {g : ℝ → G} :
    let ν := volume.restrict (Ioo 0 T)
    MemLp f 2 ν → MemLp g 2 ν →
    (∀ᵐ t ∂ν, ‖L (f t)‖ ≤ N₁) → (∀ᵐ t ∂ν, ‖R (g t)‖ ≤ N₂) →
    MemLp (fun t => S (f t) (g t)) 2 ν := by
  intro ν hf hg h₁ h₂
  have measurableForce := S.aestronglyMeasurable_comp₂ hf.1 hg.1
  have hDom := ((hg.norm.const_mul N₁).add (hf.norm.const_mul N₂)).const_mul C
  refine hDom.mono' measurableForce ?_
  filter_upwards [h₁, h₂] with t ht₁ ht₂
  have h := add_le_add (mul_le_mul_of_nonneg_right ht₁ (norm_nonneg (g t)))
    (mul_le_mul_of_nonneg_left ht₂ (norm_nonneg (f t)))
  simpa only [Pi.add_apply, mul_comm N₂] using
    (hB (f t) (g t)).trans (mul_le_mul_of_nonneg_left h hC)

/-- Multiplying the square-integrable force by the exponential weight is
admissible on each finite horizon. -/
theorem forward_mixed_memLp_weighted {T rate : ℝ} (F : ℝ → StrongDual ℝ W)
    (h : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t => Real.exp (rate * t) • F t) 2 (volume.restrict (Ioo 0 T)) :=
  h.smul (memLp_exp_time (rate := rate))

open scoped ProjectedSpace ForwardFormInstances

/-- The real weighted jet space `WeightedJet.realSubmodule s m w`. -/
local notation "Y[" s "," m "," w "]" => WeightedJet.realSubmodule s m w
/-- The forward trial space `ForwardTrialSpace m k`. -/
local notation "V[" m "," k "]" => ForwardTrialSpace m k
/-- The weighted jet space `WeightedJet 0 m k`. -/
local notation "J[" m "," k "]" => WeightedJet 0 m k

attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

set_option maxHeartbeats 980000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The extended mixed dual force represents the physical collision against
the trial tests, for any two time trajectories represented by their lifts. -/
theorem forwardMixedForceAgreement_of_lifts {K : CollisionKernel 3} {s γ k e T : ℝ}
    {m₀ : ℝ≥0} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hs₁ : s ≤ 1) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (P : ForwardEvolutionData s γ k m₀)
    (Q : Y[s, m₀, k + γ / 2] →L[ℝ] Y[s, m₀, e] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (F : Y[s, m₀, k + γ / 2] →L[ℝ] Y[s, m₀, e] →L[ℝ] StrongDual ℝ Y[s, m₀, k + γ / 2])
    (I : Y[s, m₀, e] →L[ℝ] Y[s, m₀, k + γ / 2])
    (u : ℝ → Y[s, m₀, k + γ / 2]) (g : ℝ → Y[s, m₀, e]) (f q : ℝ → J[m₀, k]) :
    let L := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let J := forwardTrialToDissipation m₀ k hs₁ hγ₁
    (∀ v, P.incVW v = J v) →
    (∀ a b v, F a b (J v) = Q a b v) →
    MixedFormPhysicalIdentity K Q L I →
    ForwardPhysicalLift hs hγ T u f →
    ForwardPhysicalLift hs hγ T (fun t => I (g t)) q →
    ForwardMixedForceAgreement (K := K) (T := T) P f q (fun t => F (u t) (g t)) := by
  intro L J hJ hCore hPhys hLift hQLift
  filter_upwards [hLift, hQLift] with t hf hq
  intro v D ψ hψ hD
  let eval (a b : J[m₀, k]) :=
    (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
      a.perturbation b.perturbation).re
  let hApply := congrArg (fun w => F (u t) (g t) w) (hJ v)
  let hValue := hApply.trans (hCore (u t) (g t) v)
  let known := hPhys (u t) (g t) v D ψ hψ hD
  exact (hValue.trans known).trans (congrArg₂ eval hf hq)

open scoped ForwardProfileInstances

/-- Lebesgue measure on the open time interval `Ioo 0 T`. -/
local notation "ν[" T "]" => Measure.restrict (volume : Measure ℝ) (Ioo 0 T)

set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Real lifted input profiles produce a square-integrable force with the
physical values required in the polynomial weak equation. -/
theorem exists_timed_physical_mixed_force {K : CollisionKernel 3}
    {s γ k e l T rate C N₁ N₂ : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hs₁ : s ≤ 1) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (P : ForwardEvolutionData s γ k m₀)
    (Q : Y[s, m₀, k + γ / 2] →L[ℝ] Y[s, m₀, e] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (S : Y[s, m₀, k + γ / 2] →L[ℝ] Y[s, m₀, e] →L[ℝ] StrongDual ℝ Y[s, m₀, k + γ / 2])
    (I : Y[s, m₀, e] →L[ℝ] Y[s, m₀, k + γ / 2]) (R : Y[s, m₀, e] →L[ℝ] Y[0, m₀, l])
    (u : ℝ → Y[s, m₀, k + γ / 2]) (g : ℝ → Y[s, m₀, e]) (f q : ℝ → J[m₀, k])
    (hC : 0 ≤ C) (hu : MemLp u 2 ν[T]) (hg : MemLp g 2 ν[T]) :
    let L := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let J := forwardTrialToDissipation m₀ k hs₁ hγ₁
    (∀ v, P.incVW v = J v) →
    (∀ a b v, S a b (J v) = Q a b v) →
    (∀ a b, ‖S a b‖ ≤ C * (‖L a‖ * ‖b‖ + ‖a‖ * ‖R b‖)) →
    MixedFormPhysicalIdentity K Q L I →
    ForwardPhysicalLift hs hγ T u f →
    ForwardPhysicalLift hs hγ T (fun t => I (g t)) q →
    (∀ᵐ t ∂ν[T], ‖L (u t)‖ ≤ N₁) → (∀ᵐ t ∂ν[T], ‖R (g t)‖ ≤ N₂) →
    ∃ F : ℝ → StrongDual ℝ Y[s, m₀, k + γ / 2],
      MemLp F 2 ν[T] ∧ WeightedProfileMemLp ν[T] rate F ∧
      ForwardMixedForceAgreement (K := K) (T := T) P f q F ∧
      ∀ t, ‖F t‖ ≤ C * (‖L (u t)‖ * ‖g t‖ + ‖u t‖ * ‖R (g t)‖) := by
  intro L J hJ hCore hBound hPhys hLeft hRight hN₁ hN₂
  let F (t : ℝ) := S (u t) (g t)
  let lp := memLp_forward_mixed_source_of_profiles (T := T) (N₁ := N₁) (N₂ := N₂)
    S L R hC hBound (f := u) (g := g)
  have hF : MemLp F 2 ν[T] := lp hu hg hN₁ hN₂
  have hFW : WeightedProfileMemLp ν[T] rate F := forward_mixed_memLp_weighted F hF
  let agreement := @forwardMixedForceAgreement_of_lifts K s γ k e T m₀ hs hγ hs₁ hγ₁
    P Q S I u g f q
  let onCore := agreement hJ hCore hPhys
  let physical := onCore hLeft hRight
  exact ⟨F, hF, hFW, physical, fun t => hBound (u t) (g t)⟩

set_option maxHeartbeats 920000 in
set_option backward.isDefEq.respectTransparency false in
/-- Convert the time-weighted mixed source estimate into the budget used in
the profile closure. The velocity dissipation of the full solution is unweighted. -/
theorem forward_mixed_budget_of_profiles {W₁ : Type*} [NormedAddCommGroup W₁]
    [InnerProductSpace ℝ W₁] {T rate C ρ B G E b p A η : ℝ}
    {F : ℝ → StrongDual ℝ W₁} {d g q : ℝ → ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hG : 0 ≤ G) (hE : 0 ≤ E)
    (hb : 0 < b) (hp : 0 ≤ p) (hA : 0 ≤ A)
    (hF : MemLp (fun t => Real.exp (rate * t) • F t) 2 (volume.restrict (Ioo 0 T)))
    (hd : MemLp d 2 (volume.restrict (Ioo 0 T)))
    (hg : MemLp (fun t => Real.exp (rate * t) * g t) 2 (volume.restrict (Ioo 0 T)))
    (hD : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ d t)
    (hS : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Real.exp (rate * t) * q t ≤ B * Real.sqrt E)
    (hbound : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖F t‖ ≤ C * (ρ * g t + q t * d t))
    (hDiss : (∫ t in Ioo 0 T, d t ^ 2) ≤ ρ ^ 2)
    (hGauss : (∫ t in Ioo 0 T, (Real.exp (rate * t) * g t) ^ 2) ≤ G)
    (hSmall : p * A / b * (2 * C ^ 2 * ρ ^ 2) * max 1 (B ^ 2) ≤ η) :
    p * ((∫ t in Ioo 0 T, (Real.exp (rate * t) * ‖F t‖) ^ 2) / b * A) ≤ η * (G + E) := by
  let estimate := @forward_mixed_source_integral_bound_of_gaussian_sup W₁ _ _
    T rate C ρ (B * Real.sqrt E) F d g q
  let given := estimate hC hF hd hg hD hS
  have h := given hbound
  have hTerm₁ := mul_le_mul_of_nonneg_left hGauss (by positivity : 0 ≤ 2 * C ^ 2 * ρ ^ 2)
  have hTerm₂ := mul_le_mul_of_nonneg_left hDiss
    (by positivity : 0 ≤ 2 * C ^ 2 * (B * Real.sqrt E) ^ 2)
  have hsquare : (B * Real.sqrt E) ^ 2 = B ^ 2 * E := by rw [mul_pow, Real.sq_sqrt hE]
  rw [hsquare] at h hTerm₂
  have hsum := h.trans (add_le_add hTerm₁ hTerm₂)
  let A₀ := 2 * C ^ 2 * ρ ^ 2
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hsum' : (∫ t in Ioo 0 T, (Real.exp (rate * t) * ‖F t‖) ^ 2) ≤
      A₀ * (G + B ^ 2 * E) := by
    refine hsum.trans_eq ?_
    dsimp only [A₀]
    ring
  have hmax : G + B ^ 2 * E ≤ max 1 (B ^ 2) * (G + E) := by
    rw [mul_add]
    have hFirst : G ≤ max 1 (B ^ 2) * G := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (B ^ 2)) hG
    exact add_le_add hFirst (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)
  calc
    _ = (p * A / b) * (∫ t in Ioo 0 T, (Real.exp (rate * t) * ‖F t‖) ^ 2) := by ring
    _ ≤ (p * A / b) * (A₀ * (max 1 (B ^ 2) * (G + E))) :=
      mul_le_mul_of_nonneg_left (hsum'.trans (mul_le_mul_of_nonneg_left hmax hA₀))
        (div_nonneg (mul_nonneg hp hA) hb.le)
    _ = (p * A / b * A₀ * max 1 (B ^ 2)) * (G + E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (add_nonneg hG hE)

end KineticTheory.Boltzmann.AMSY
