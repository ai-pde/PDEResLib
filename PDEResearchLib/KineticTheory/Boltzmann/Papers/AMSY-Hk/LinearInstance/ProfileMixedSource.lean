import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.LocalMixedSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.MixedProfileBudget
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.MixedCoreBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.MixedPhysicalDual
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.GaussianProfile
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalConservation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.InviscidExistence

/-! # The physical mixed source for the Gaussian summand -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped ProjectedSpace ForwardFormInstances ForwardProfileInstances

/-- Lebesgue measure on the open time interval `Ioo 0 T`. -/
local notation "ν[" T "]" => Measure.restrict (volume : Measure ℝ) (Ioo 0 T)
/-- The real weighted jet space `WeightedJet.realSubmodule s m w`. -/
local notation "Y[" s "," m "," w "]" => WeightedJet.realSubmodule s m w

attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Lowering the polynomial weight of a Gaussian profile gives its embedding at the lower weight. -/
theorem inclusion_gaussianSpatialEmbedding {m₀ : ℝ≥0} {k l : ℝ} (hkl : k ≤ l)
    (u : GaussianSpatialSpace) :
    WeightedJet.inclusion le_rfl hkl (gaussianSpatialEmbedding m₀ l u) =
      gaussianSpatialEmbedding m₀ k u := by
  apply WeightedJet.component_none_injective 0 m₀ k
  apply Lp.ext
  filter_upwards [(gaussianSpatialEmbedding m₀ l u).toDistribution_component_inclusion le_rfl hkl
      none, (gaussianSpatialEmbedding_sameTopCoeffs (m₀ := m₀) hkl u).ae_component_toDistribution_eq
      none] with x h₁ h₂
  exact WeightedBesselPotentialSpace.toDistribution_injective (h₁.trans h₂.symm)

set_option maxHeartbeats 920000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- `exists_real_gaussian_mixed_profile` at a weight given by an equation. -/
theorem exists_real_gaussian_mixed_profile_at {s γ l e T rate : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hRate : 0 ≤ rate) (he : e = l + γ / 2 + 2 * s) (hle : l ≤ e)
    (u : ℝ → GaussianSpatialSpace) (z : ℝ → WeightedJet s m₀ e) (hz : MemLp z 2 ν[T])
    (hReal : ∀ᵐ t ∂ν[T], (gaussianSpatialEmbedding m₀ l (u t)).IsReal)
    (hzc : ∀ᵐ t ∂ν[T], ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
      ((z t).component a x).toDistribution =
        ((gaussianSpatialEmbedding m₀ e (Real.exp (rate * t) • u t)).component a
          x).toDistribution) :
    ∃ g : ℝ → Y[s, m₀, e], MemLp g 2 ν[T] ∧
      (fun t => (forwardRealInclusion (m₀ := m₀) hs hle (g t)).val) =ᵐ[ν[T]]
        (fun t => gaussianSpatialEmbedding m₀ l (u t)) ∧
      (fun t => (Real.exp (rate * t) : ℂ) • (g t).val) =ᵐ[ν[T]] z := by
  subst he
  exact exists_real_gaussian_mixed_profile hs hγ hRate u z hz hReal hzc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A real lift of the Gaussian summand at a high weight is a forward physical lift
of its polynomial-weight embedding. -/
theorem forwardPhysicalLift_of_gaussian_lift {s γ k l e T : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hd : k + γ / 2 ≤ e) (hkl : k ≤ l) (hle : l ≤ e)
    (g : ℝ → Y[s, m₀, e]) (u : ℝ → GaussianSpatialSpace)
    (h : (fun t => (forwardRealInclusion (m₀ := m₀) hs hle (g t)).val) =ᵐ[ν[T]]
      (fun t => gaussianSpatialEmbedding m₀ l (u t))) :
    ForwardPhysicalLift hs hγ T
      (fun t => forwardRealInclusion (s := s) (t := s) (m₀ := m₀) le_rfl hd (g t))
      (fun t => gaussianSpatialEmbedding m₀ k (u t)) := by
  filter_upwards [h] with t ht
  have h₁ := WeightedJet.inclusion_comp_apply hs (le_refl s)
    (show k ≤ k + γ / 2 by linarith) hd (g t).val
  have h₂ := WeightedJet.inclusion_comp_apply (le_refl (0 : ℝ)) hs hkl hle (g t).val
  have h₃ : WeightedJet.inclusion hs hle (g t).val = gaussianSpatialEmbedding m₀ l (u t) := ht
  calc _ = WeightedJet.inclusion (hs.trans le_rfl) ((show k ≤ k + γ / 2 by linarith).trans hd)
          (g t).val := h₁
    _ = WeightedJet.inclusion le_rfl hkl (WeightedJet.inclusion hs hle (g t).val) := h₂.symm
    _ = _ := by rw [h₃, inclusion_gaussianSpatialEmbedding]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Volterra energy, the dissipation of the Gaussian summand and the absorption of the
mixed force, for one local solution. -/
theorem frameworkMixedSource_profile_clause {s γ k e l T δ C₀ cB CE CP CD : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (P : FrameworkProfileConstants) (p q : ℝ → WeightedJet 0 m₀ k)
    (F : ℝ → StrongDual ℝ Y[s, m₀, k + γ / 2]) (ubg : ℝ → Y[s, m₀, k + γ / 2])
    (g : ℝ → Y[s, m₀, e]) (z : ℝ → WeightedJet s m₀ e) (Rg : Y[s, m₀, e] →L[ℝ] Y[0, m₀, l])
    (hT : 0 < T) (hδ : 0 ≤ δ) (hδP : δ ≤ P.radius) (hC₀ : 0 ≤ C₀) (hcB : 0 ≤ cB)
    (hCE : 0 ≤ CE)
    (hSmall : P.pivot * P.growth / P.coercivity * (2 * C₀ ^ 2 * P.radius ^ 2) *
      max 1 (cB ^ 2) ≤ P.small)
    (hFW : WeightedProfileMemLp ν[T] P.rate F) (hubg : MemLp ubg 2 ν[T]) (hg : MemLp g 2 ν[T])
    (hForce : ∀ᵐ t ∂ν[T], ‖F t‖ ≤ C₀ * (δ * ‖g t‖ + ‖Rg (g t)‖ * ‖ubg t‖))
    (hubgδ : (∫ t in Ioo 0 T, ‖ubg t‖ ^ 2) ≤ δ ^ 2)
    (hSupR : ∀ B ≥ 0, (∀ᵐ t ∂ν[T], ‖p t‖ ≤ Real.exp (-P.rate * t) * B) →
      ∀ᵐ t ∂ν[T], ‖Rg (g t)‖ ≤ cB * (Real.exp (-P.rate * t) * B))
    (hgz : (fun t => (Real.exp (P.rate * t) : ℂ) • (g t).val) =ᵐ[ν[T]] z)
    (hzI : (∫ t, ‖z t‖ ^ 2 ∂ν[T]) ≤ CE * ∫ t, ‖Real.exp (P.rate * t) • p t‖ ^ 2 ∂ν[T])
    (hPhys : ∀ u, ForwardPhysicalLift hs hγ T u p → WeightedProfileMemLp ν[T] P.rate u →
      forwardProfileDissipation T P.rate p ≤ CP * forwardProfileDissipation T P.rate u)
    (hDissq : ∀ A G, (∫ t, ‖z t‖ ^ 2 ∂ν[T]) ≤ G → CD * G < A → HasVelocityDissipation s γ T q A)
    (hPgE : P.gaussianEnergy = CE * CP) (hPgD : P.gaussianDissipation = CD) :
    ∀ u : ℝ → Y[s, m₀, k + γ / 2],
      ForwardPhysicalLift hs hγ T u p →
      WeightedProfileMemLp ν[T] P.rate u →
      ∃ G, G ≤ P.gaussianEnergy * forwardProfileDissipation T P.rate u ∧
        (∀ B > P.gaussianDissipation * G, HasVelocityDissipation s γ T q B) ∧
        ∀ E, WeightedProfileBound T P.rate E p →
          P.pivot * (forwardProfileDissipation T P.rate F / P.coercivity * P.growth) ≤
            P.small * (G + E) := by
  intro u hLift hU
  have hDg : forwardProfileDissipation T P.rate g = ∫ t, ‖z t‖ ^ 2 ∂ν[T] := by
    unfold forwardProfileDissipation
    refine integral_congr_ae ?_
    filter_upwards [hgz] with t ht
    change (Real.exp (P.rate * t) * ‖(g t).val‖) ^ 2 = ‖z t‖ ^ 2
    rw [← ht, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hDp : (∫ t, ‖Real.exp (P.rate * t) • p t‖ ^ 2 ∂ν[T]) =
      forwardProfileDissipation T P.rate p := by
    unfold forwardProfileDissipation
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change ‖Real.exp (P.rate * t) • p t‖ ^ 2 = (Real.exp (P.rate * t) * ‖p t‖) ^ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine ⟨forwardProfileDissipation T P.rate g, ?_, ?_, ?_⟩
  · rw [hDg, hPgE]
    calc (∫ t, ‖z t‖ ^ 2 ∂ν[T]) ≤ CE * forwardProfileDissipation T P.rate p := hzI.trans_eq
          (by rw [hDp])
      _ ≤ CE * (CP * forwardProfileDissipation T P.rate u) :=
          mul_le_mul_of_nonneg_left (hPhys u hLift hU) hCE
      _ = CE * CP * forwardProfileDissipation T P.rate u := by ring
  · intro A hA
    rw [hPgD] at hA
    exact hDissq A _ hDg.ge hA
  · intro E hE
    exact forward_profile_mixed_budget_of_trajectories P p F ubg g (fun t => Rg (g t)) hT hδ hδP
      hC₀ hcB hSmall hFW hubg hg hForce hubgδ hSupR E hE

set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian summand of one local solution, with its Volterra energy, its real lift at the
mixed weight, and the supremum comparisons with the polynomial part. -/
theorem exists_gaussian_mixed_data {K : CollisionKernel 3} {s γ k a b κ CE rate T δ : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hb : 0 < b) (hsin : ∀ θ ∈ Ioc 0 a, b * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3))
    (hGen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0)
    (hMicro : ∀ t ≥ 0, ‖((1 : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace) -
      gaussianSpatialMacroProj).comp (gaussianSpatialSemigroup S hS t)‖ ≤
        2 * Real.exp (-κ * t))
    (hk₁ : 34 + 2 * (m₀ : ℝ) ≤ k) (hk₀ : 0 ≤ k - 2 * (m₀ : ℝ))
    (hkw : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none) (hrκ : rate < κ) (hr : 0 < rate)
    (R : ℕ) (M : ℝ)
    (hE2 : ∀ {T : ℝ}, 0 < T → ∀ (f : ℝ → WeightedJet 0 m₀ k) (u : ℝ → GaussianSpatialSpace),
      let q t := gaussianSpatialEmbedding m₀ k (u t)
      let p t := f t - q t
      let A := gaussianSpatialSemigroup S hS
      let F t := ((M : ℂ) • gaussianSpatialCutoff R hk₀) (p t)
      MemLp f ⊤ ν[T] → ContinuousOn u (Icc 0 T) →
      (∀ᵐ t ∂ν[T], (f t).HasZeroHydroMoments) →
      (∀ t ∈ Icc 0 T, IntervalIntegrable (fun r => A (t - r) (F r)) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, A (t - r) (F r)) →
      ∃ z : ℝ → WeightedJet s m₀ (k + γ / 2 + 2 * s + 2 * m₀), MemLp z 2 ν[T] ∧
        (∀ᵐ t ∂ν[T], ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
          ((z t).component a x).toDistribution =
            ((gaussianSpatialEmbedding m₀ (k + γ / 2 + 2 * s + 2 * m₀)
              (Real.exp (rate * t) • u t)).component a x).toDistribution) ∧
        (∫ t, ‖z t‖ ^ 2 ∂ν[T]) ≤ CE * ∫ t, ‖Real.exp (rate * t) • p t‖ ^ 2 ∂ν[T])
    {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k} (hT : 0 < T) (hδ : 0 < δ)
    (hZero₀ : f₀.HasZeroHydroMoments) (hLoc : IsLocalSolution K s γ T δ f₀ f) :
    let cG := 2 * ‖(M : ℂ) • gaussianSpatialCutoff R hk₀‖ / (κ - rate) + ‖weightedMacroPart hkw‖
    let Rg := forwardRealInclusion (m₀ := m₀) hs.le
      (show k + 2 * (m₀ : ℝ) ≤ k + γ / 2 + 2 * s + 2 * m₀ by linarith [m₀.coe_nonneg])
    ∃ (u : ℝ → GaussianSpatialSpace) (z : ℝ → WeightedJet s m₀ (k + γ / 2 + 2 * s + 2 * m₀))
      (g : ℝ → Y[s, m₀, k + γ / 2 + 2 * s + 2 * m₀]),
      let q t := gaussianSpatialEmbedding m₀ k (u t)
      let p t := f t - q t
      PolynomialWeakEquation K T R M f p q f₀ ∧ (∀ᵐ t ∂ν[T], (q t).IsReal) ∧
      MemLp z 2 ν[T] ∧
      (∀ᵐ t ∂ν[T], ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
        ((z t).component a x).toDistribution =
          (((Real.exp (rate * t) : ℂ) • q t).component a x).toDistribution) ∧
      (∫ t, ‖z t‖ ^ 2 ∂ν[T]) ≤ CE * ∫ t, ‖Real.exp (rate * t) • p t‖ ^ 2 ∂ν[T] ∧
      MemLp g 2 ν[T] ∧
      (fun t => (Real.exp (rate * t) : ℂ) • (g t).val) =ᵐ[ν[T]] z ∧
      ForwardPhysicalLift hs.le hγ.le T
        (fun t => forwardRealInclusion (s := s) (t := s) (m₀ := m₀) le_rfl
          (show k + γ / 2 ≤ k + γ / 2 + 2 * s + 2 * m₀ by linarith [m₀.coe_nonneg]) (g t)) q ∧
      (∃ N, ∀ᵐ t ∂ν[T], ‖Rg (g t)‖ ≤ N) ∧
      (∀ B ≥ 0, (∀ᵐ t ∂ν[T], ‖p t‖ ≤ Real.exp (-rate * t) * B) →
        ∀ᵐ t ∂ν[T], ‖q t‖ ≤ ‖gaussianSpatialEmbedding m₀ k‖ * cG * (Real.exp (-rate * t) * B)) ∧
      (∀ B ≥ 0, (∀ᵐ t ∂ν[T], ‖p t‖ ≤ Real.exp (-rate * t) * B) →
        ∀ᵐ t ∂ν[T], ‖Rg (g t)‖ ≤
          ‖gaussianSpatialEmbedding m₀ (k + 2 * m₀)‖ * cG * (Real.exp (-rate * t) * B)) := by
  intro cG Rg
  have hw9 : (9 : ℝ) / 2 < derivativeWeight m₀ k none :=
    lt_of_lt_of_le (by linarith) (commonWeight_le m₀ k none)
  have hm₀ : (0 : ℝ) ≤ m₀ := m₀.coe_nonneg
  let split := @IsWeakSolution.exists_real_gaussian_polynomial_splitting K s γ a b k T B m₀
    hK hfwd hk hkin hs hs₁ hγ hγ₁ ha haπ hb hsin S hGen hS hT R M hk₀ hw9 f₀ f hLoc.weak
  obtain ⟨u, hu, hVol, hEq, hRealAll⟩ := split
  have hZ := hLoc.ae_hasZeroHydroMoments hT (hK.hasFiniteMomentumTransfer (by norm_num) hs₁) hk
    hγ.le hγ₁ hkin (d := k - 2 * m₀) (by linarith) le_rfl hδ.le hZero₀
  let e2 := hE2 hT f u hLoc.weak.1 hu hZ hVol
  obtain ⟨z, hz, hzc, hzI⟩ := e2
  let lift := @exists_real_gaussian_mixed_profile_at s γ (k + 2 * m₀)
    (k + γ / 2 + 2 * s + 2 * m₀) T rate m₀ hs.le hγ.le hr.le (by ring) (by linarith) u z hz
    (hRealAll _) hzc
  obtain ⟨g, hg, hgR, hgz⟩ := lift
  have hQg := forwardPhysicalLift_of_gaussian_lift hs.le hγ.le
    (show k + γ / 2 ≤ k + γ / 2 + 2 * s + 2 * m₀ by linarith)
    (show k ≤ k + 2 * m₀ by linarith) _ g u hgR
  let bound := isCompact_Icc.exists_bound_of_continuousOn
    ((gaussianSpatialEmbedding m₀ (k + 2 * m₀)).continuous.comp_continuousOn hu)
  obtain ⟨N, hN⟩ := bound
  have hRg : ∀ᵐ t ∂ν[T], ‖Rg (g t)‖ = ‖gaussianSpatialEmbedding m₀ (k + 2 * m₀) (u t)‖ := by
    filter_upwards [hgR] with t ht
    change ‖(Rg (g t)).val‖ = _
    exact congrArg norm ht
  have hZp : ∀ᵐ t ∂ν[T], (f t - gaussianSpatialEmbedding m₀ k (u t) +
      gaussianSpatialEmbedding m₀ k (u t)).HasZeroHydroMoments := by
    filter_upwards [hZ] with t ht
    rwa [sub_add_cancel]
  refine ⟨u, z, g, hEq, hRealAll k, hz, ?_, hzI, hg, hgz, hQg, ⟨N, ?_⟩, ?_, ?_⟩
  · exact ae_gaussian_weighted_profile_to_physical (l := k)
      (show k ≤ k + γ / 2 + 2 * s + 2 * m₀ by linarith) u z hzc
  · filter_upwards [hRg, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo]
      with t ht htI
    rw [ht]
    exact hN t (Ioo_subset_Icc_self htI)
  · intro B₀ hB₀ hSup
    exact ae_gaussianEmbedding_norm_le_polynomial_sup (l := k) hkw
      (gaussianSpatialSemigroup S hS) hrκ _ hMicro _ u hZp hB₀ hSup hVol
  · intro B₀ hB₀ hSup
    have h := ae_gaussianEmbedding_norm_le_polynomial_sup (l := k + 2 * m₀) hkw
      (gaussianSpatialSemigroup S hS) hrκ _ hMicro _ u hZp hB₀ hSup hVol
    filter_upwards [h, hRg] with t ht hR
    rw [hR]
    exact ht

set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The physical mixed force of one local solution with its Gaussian summand, together with
the energy, dissipation and absorption clause. -/
theorem exists_mixed_force_clause {K : CollisionKernel 3} {s γ k T δ C₀ CE CP CD N cB : ℝ}
    {m₀ : ℝ≥0} (hs : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ) (hγm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hle₁ : k + 2 * (m₀ : ℝ) ≤ k + γ / 2 + 2 * s + 2 * m₀)
    (hd₁ : k + γ / 2 ≤ k + γ / 2 + 2 * s + 2 * m₀) (P : FrameworkProfileConstants)
    (hcB : 0 ≤ cB) (hCE : 0 ≤ CE)
    (hSmall : P.pivot * P.growth / P.coercivity * (2 * C₀ ^ 2 * P.radius ^ 2) *
      max 1 (cB ^ 2) ≤ P.small)
    (Q : Y[s, m₀, k + γ / 2] →L[ℝ] Y[s, m₀, k + γ / 2 + 2 * s + 2 * m₀] →L[ℝ]
      ForwardTrialSpace m₀ k →L[ℝ] ℝ)
    (Sx : Y[s, m₀, k + γ / 2] →L[ℝ] Y[s, m₀, k + γ / 2 + 2 * s + 2 * m₀] →L[ℝ]
      StrongDual ℝ Y[s, m₀, k + γ / 2])
    (hC₀ : 0 ≤ C₀)
    (hEval : ∀ x y v, Sx x y (forwardTrialToDissipation m₀ k hs₁.le hγm v) = Q x y v)
    (hBound : ∀ x y, ‖Sx x y‖ ≤ C₀ *
      (‖forwardRealInclusion (m₀ := m₀) hs.le (show k ≤ k + γ / 2 by linarith) x‖ * ‖y‖ +
        ‖x‖ * ‖forwardRealInclusion (m₀ := m₀) hs.le hle₁ y‖))
    (hId : MixedFormPhysicalIdentity K Q
      (forwardRealInclusion (m₀ := m₀) hs.le (show k ≤ k + γ / 2 by linarith))
      (forwardRealInclusion (s := s) (t := s) (m₀ := m₀) le_rfl hd₁))
    {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k} (u : ℝ → GaussianSpatialSpace)
    (z : ℝ → WeightedJet s m₀ (k + γ / 2 + 2 * s + 2 * m₀))
    (g : ℝ → Y[s, m₀, k + γ / 2 + 2 * s + 2 * m₀])
    (hT : 0 < T) (hδ : 0 < δ) (hδP : δ ≤ P.radius) (hLoc : IsLocalSolution K s γ T δ f₀ f)
    (hg : MemLp g 2 ν[T])
    (hQg : ForwardPhysicalLift hs.le hγ.le T
      (fun t => forwardRealInclusion (s := s) (t := s) (m₀ := m₀) le_rfl hd₁ (g t))
      (fun t => gaussianSpatialEmbedding m₀ k (u t)))
    (hNg : ∀ᵐ t ∂ν[T], ‖forwardRealInclusion (m₀ := m₀) hs.le hle₁ (g t)‖ ≤ N)
    (hSupR : ∀ B ≥ 0, (∀ᵐ t ∂ν[T], ‖f t - gaussianSpatialEmbedding m₀ k (u t)‖ ≤
        Real.exp (-P.rate * t) * B) →
      ∀ᵐ t ∂ν[T], ‖forwardRealInclusion (m₀ := m₀) hs.le hle₁ (g t)‖ ≤
        cB * (Real.exp (-P.rate * t) * B))
    (hgz : (fun t => (Real.exp (P.rate * t) : ℂ) • (g t).val) =ᵐ[ν[T]] z)
    (hzI : (∫ t, ‖z t‖ ^ 2 ∂ν[T]) ≤ CE * ∫ t, ‖Real.exp (P.rate * t) •
      (f t - gaussianSpatialEmbedding m₀ k (u t))‖ ^ 2 ∂ν[T])
    (hPhys : ∀ v, ForwardPhysicalLift hs.le hγ.le T v
        (fun t => f t - gaussianSpatialEmbedding m₀ k (u t)) →
      WeightedProfileMemLp ν[T] P.rate v →
      forwardProfileDissipation T P.rate (fun t => f t - gaussianSpatialEmbedding m₀ k (u t)) ≤
        CP * forwardProfileDissipation T P.rate v)
    (hDissq : ∀ A G, (∫ t, ‖z t‖ ^ 2 ∂ν[T]) ≤ G → CD * G < A →
      HasVelocityDissipation s γ T (fun t => gaussianSpatialEmbedding m₀ k (u t)) A)
    (hPgE : P.gaussianEnergy = CE * CP) (hPgD : P.gaussianDissipation = CD)
    (A : ForwardEvolutionData s γ k m₀) (u₀ : forwardEnergySubmodule 0 m₀ k)
    (hRecord : PhysicalForwardRecord (K := K) (T := T) hs.le hγ.le P f f₀
      P.cutoffRadius P.cutoffStrength A u₀) :
    let q (t : ℝ) := gaussianSpatialEmbedding m₀ k (u t)
    let p (t : ℝ) := f t - q t
    ∃ F : ℝ → StrongDual ℝ Y[s, m₀, k + γ / 2],
      MemLp F 2 ν[T] ∧ WeightedProfileMemLp A.μ P.rate F ∧
      ForwardMixedForceAgreement (K := K) (T := T) A f q F ∧
      ∀ v : ℝ → Y[s, m₀, k + γ / 2],
        ForwardPhysicalLift hs.le hγ.le T v p →
        WeightedProfileMemLp ν[T] P.rate v →
        ∃ G, G ≤ P.gaussianEnergy * forwardProfileDissipation T P.rate v ∧
          (∀ B > P.gaussianDissipation * G, HasVelocityDissipation s γ T q B) ∧
          ∀ E, WeightedProfileBound T P.rate E p →
            P.pivot * (forwardProfileDissipation T P.rate F / P.coercivity * P.growth) ≤
              P.small * (G + E) := by
  intro q p
  let force := @exists_local_physical_mixed_force K s γ k (k + γ / 2 + 2 * s + 2 * m₀)
    (k + 2 * m₀) C₀ T δ N m₀ hs.le hγ.le hs₁.le hγm P hC₀ Q Sx _
    (forwardRealInclusion (m₀ := m₀) hs.le hle₁) f₀ f q g hδ.le hLoc hg hQg hNg A u₀ hRecord
  let forceData := force hEval hBound hId
  obtain ⟨F, ubg, hF, hFW, hFW', hFA, hubg, hubgδ, hForce⟩ := forceData
  let clause := @frameworkMixedSource_profile_clause s γ k (k + γ / 2 + 2 * s + 2 * m₀)
    (k + 2 * m₀) T δ C₀ cB CE CP CD m₀ hs.le hγ.le P p q F ubg g z
    (forwardRealInclusion (m₀ := m₀) hs.le hle₁) hT hδ.le hδP hC₀ hcB hCE hSmall hFW hubg hg
    hForce hubgδ hSupR hgz hzI hPhys hDissq hPgE hPgD
  exact ⟨F, hF, hFW', hFA, clause⟩

set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- (a) For a fixed cutoff, every rate below the microscopic decay rate admits Gaussian
constants such that the physical mixed source holds once the radius absorbs the force. -/
theorem exists_frameworkMixedSource_constants {K : CollisionKernel 3} {s γ k a c : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ))
    (hm₁ : 1 < (m₀ : ℝ)) (hms : 4 * s < (m₀ : ℝ)) (hk₁ : 34 + 2 * (m₀ : ℝ) ≤ k)
    (R : ℕ) (M : ℝ) :
    ∃ κ > (0 : ℝ), ∀ rate, 0 < rate → rate < κ →
      ∃ gE gD gS C₀ cB : ℝ, 0 ≤ gE ∧ 0 ≤ gD ∧ 0 ≤ gS ∧ 0 ≤ C₀ ∧ 0 ≤ cB ∧
        ∀ P : FrameworkProfileConstants, P.rate = rate → P.gaussianEnergy = gE →
          P.gaussianDissipation = gD → P.gaussianSup = gS → P.cutoffRadius = R →
          P.cutoffStrength = M →
          P.pivot * P.growth / P.coercivity * (2 * C₀ ^ 2 * P.radius ^ 2) *
            max 1 (cB ^ 2) ≤ P.small →
          FrameworkMixedSource K (k := k) (m₀ := m₀) hs.le hγ.le P := by
  have hk₀ : 0 ≤ k - 2 * (m₀ : ℝ) := by linarith
  have hkw : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none :=
    lt_of_lt_of_le (by linarith) (commonWeight_le m₀ k none)
  have hw9 : (9 : ℝ) / 2 < derivativeWeight m₀ k none :=
    lt_of_lt_of_le (by linarith) (commonWeight_le m₀ k none)
  have hwcore : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ) := by
    have : max (4 + γ) (3 + γ + 2 * s) < 10 := max_lt (by linarith) (by linarith)
    linarith
  have hγm : γ / 2 ≤ 3 * (m₀ : ℝ) := by linarith
  have hm₀ : (0 : ℝ) ≤ m₀ := m₀.coe_nonneg
  have hkin' : ∀ r > 0, K.kin r = r ^ γ := fun r hr => hkin r hr.le
  have haπ : a ≤ Real.pi := ha.2.trans (by linarith [Real.pi_pos])
  let decay := @exists_gaussianSpatial_decay_for_splitting K s γ a c B hK hs hs₁ hγ ha hc hkin hang
  obtain ⟨b, hb, hsin, S, hGen, hS, κ, hκ, hMicro⟩ := decay
  refine ⟨κ, hκ, fun rate hr hrκ => ?_⟩
  let L : WeightedJet 0 m₀ k →L[ℂ] GaussianSpatialSpace := (M : ℂ) • gaussianSpatialCutoff R hk₀
  let E2 := @exists_gaussian_volterra_E2 K s γ a b rate κ k (k + γ / 2 + 2 * s + 2 * m₀) B m₀
    hK hs hs₁ hγ hγ₁ ha.1 haπ hb hk hkin' hsin S hGen hS hr.le hrκ hMicro hkw L
  obtain ⟨CE, hCE, hE2⟩ := E2
  obtain ⟨CP, hCP, hPhys⟩ := exists_forwardProfileDissipation_physical_bound (k := k) (m₀ := m₀)
    hs.le hγ.le
  let dissipation := @exists_dissipation_of_stronger_gaussian_lift s γ k
    (k + γ / 2 + 2 * s + 2 * m₀) rate m₀ (by linarith) hr.le
  obtain ⟨CD, hCD, hDiss⟩ := dissipation
  let core := @exists_forward_mixedCoreBound K s γ k B m₀ hK hfwd hk hkin hs hs₁ hγ hγ₁ hm₁ hms
    hwcore
  obtain ⟨Q, C₀, hC₀, hCore, hId⟩ := core
  obtain ⟨Sx, hEval, hBound⟩ := exists_forwardMixedForce_of_trial_bound hs₁.le hγm Q _ _ hC₀ hCore
  have hκr : 0 < κ - rate := by linarith
  let cG := 2 * ‖L‖ / (κ - rate) + ‖weightedMacroPart hkw‖
  have hcG : 0 ≤ cG := by positivity
  refine ⟨CE * CP, CD, ‖gaussianSpatialEmbedding m₀ k‖ * cG, C₀,
    ‖gaussianSpatialEmbedding m₀ (k + 2 * m₀)‖ * cG, mul_nonneg hCE hCP, hCD,
    by positivity, hC₀, by positivity, ?_⟩
  intro P hPr hPgE hPgD hPgS hPR hPM hSmall
  subst hPr hPR hPM
  have hle₁ : k + 2 * (m₀ : ℝ) ≤ k + γ / 2 + 2 * s + 2 * m₀ := by linarith
  have hcB : 0 ≤ ‖gaussianSpatialEmbedding m₀ (k + 2 * m₀)‖ * cG :=
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hcG
  have hd₁ : k + γ / 2 ≤ k + γ / 2 + 2 * s + 2 * m₀ := by linarith
  intro T δ f₀ f hT hδ hδP hZero₀ hLoc Afw u₀ hRecord
  let data := @exists_gaussian_mixed_data K s γ k a b κ CE P.rate T δ B m₀ hK hfwd hk hkin hs hs₁
    hγ hγ₁ ha.1 haπ hb hsin S hGen hS hMicro hk₁ hk₀ hkw hrκ hr P.cutoffRadius P.cutoffStrength
    hE2 f₀ f hT hδ hZero₀ hLoc
  obtain ⟨u, z, g, hEq, hReal, hz, hzq, hzI, hg, hgz, hQg, ⟨N, hNg⟩, hSupq, hSupR⟩ := data
  let fc := @exists_mixed_force_clause K s γ k T δ C₀ CE CP CD N
    (‖gaussianSpatialEmbedding m₀ (k + 2 * m₀)‖ * cG) m₀ hs hs₁ hγ hγm hle₁ hd₁ P hcB hCE hSmall
    Q Sx hC₀ hEval hBound hId f₀ f u z g hT hδ hδP hLoc hg hQg hNg hSupR hgz hzI
    (fun v hv hV => hPhys hv hV) (fun A G hG hA => hDiss _ z hz hzq hG hA) hPgE hPgD Afw u₀ hRecord
  obtain ⟨F, hF, hFW', hFA, hClause⟩ := fc
  refine ⟨fun t => gaussianSpatialEmbedding m₀ k (u t), F, ?_⟩
  intro p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hEq
  · exact hReal
  · exact ⟨CD * ∫ t, ‖z t‖ ^ 2 ∂ν[T] + 1, hDiss _ z hz hzq le_rfl (lt_add_one _)⟩
  · exact hF
  · exact hFW'
  · exact hFA
  · intro S₀ hS₀ hSup
    exact (hSupq S₀ hS₀ hSup).mono fun t ht =>
      ht.trans_eq (congrArg (· * (Real.exp (-P.rate * t) * S₀)) hPgS.symm)
  · exact hClause

end KineticTheory.Boltzmann.AMSY
