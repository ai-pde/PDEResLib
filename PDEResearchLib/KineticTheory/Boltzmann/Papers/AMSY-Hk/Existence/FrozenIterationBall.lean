import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenRadius
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenGalerkinLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenDensityPositivity

/-! # The invariant ball of the successive frozen problems -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Local notation for `(some (Sum.inl i) : SpatialDerivative)`. -/
local notation "a[" i "]" => (some (Sum.inl i) : SpatialDerivative)

/-- The pair of representatives used in the iteration. The second
component records the time-integrated Sobolev dissipation. -/
structure FrozenIterationBall (s γ T α β R : ℝ) (hs : 0 ≤ s)
    (m₀ : ℝ≥0) (k : ℝ) where
  /-- The time-dependent background in the base energy space. -/
  f : ℝ → WeightedJet 0 m₀ k
  /-- The more regular time-dependent representative in the dissipative jet space. -/
  F : ℝ → WeightedJet s m₀ (k + γ / 2)
  /-- `f` belongs to $L^\infty$ with respect to `volume.restrict (Ioo 0 T)`. -/
  bounded : MemLp f ⊤ (volume.restrict (Ioo 0 T))
  /-- `F` belongs to $L^2$ with respect to `volume.restrict (Ioo 0 T)`. -/
  dissipation : MemLp F 2 (volume.restrict (Ioo 0 T))
  /-- For almost every `t` with respect to `volume.restrict (Ioo 0 T)`, `(f t).IsReal` and `(F
  t).IsReal`. -/
  real : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal ∧ (F t).IsReal
  /-- For almost every `t` with respect to `volume.restrict (Ioo 0 T)`, `(f t).SameTopCoeffs (F
  t)`. -/
  same : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).SameTopCoeffs (F t)
  /-- For almost every `t` with respect to `volume.restrict (Ioo 0 T)`, `(f
  t).HasNonnegativeDensity`. -/
  nonnegative : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).HasNonnegativeDensity
  /-- For almost every `t` with respect to `volume.restrict (Ioo 0 T)`, `(f t).energy / 2` is
  bounded above by `R`. -/
  energy : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).energy / 2 ≤ R
  /-- The time integral of the two weighted dissipative energies is bounded by the prescribed
  remainder. -/
  integrated : let I := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs le_rfl
    (∫ t in Ioo 0 T, α / 2 * (I (F t)).energy + β * (F t).energy) ≤ R

set_option synthInstance.maxHeartbeats 650000 in
set_option maxHeartbeats 1700000 in
/-- `(phaseFourierCoeff s (derivativeWeight m₀ k none) n ((WeightedJet.component none) (0 :
WeightedJet s m₀ k))).toDistribution` vanishes. -/
private theorem zero_component_distribution (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) :
    (phaseFourierCoeff s (derivativeWeight m₀ k none) n
      ((WeightedJet.component none) (0 : WeightedJet s m₀ k))).toDistribution = 0 := by
  rw [map_zero, map_zero, WeightedBesselPotentialSpace.toDistribution_zero]

set_option synthInstance.maxHeartbeats 650000 in
set_option maxHeartbeats 1700000 in
/-- `(0 : WeightedJet s m₀ k).energy` vanishes. -/
private theorem zero_phase_energy (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    (0 : WeightedJet s m₀ k).energy = 0 := by
  rw [← norm_sq_weightedEnergyEmbedding, map_zero, norm_zero]
  norm_num

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- If `0 ≤ s` and `0 ≤ R`, then `FrozenIterationBall s γ T α β R hs m₀ k` is nonempty. -/
theorem FrozenIterationBall.nonempty {s γ T α β R : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (hs : 0 ≤ s) (hR : 0 ≤ R) :
    Nonempty (FrozenIterationBall s γ T α β R hs m₀ k) := by
  refine ⟨⟨0, 0, MemLp.zero, MemLp.zero, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ae_of_all _ fun _ => ⟨WeightedJet.isReal_zero 0 m₀ k,
      WeightedJet.isReal_zero s m₀ (k + γ / 2)⟩
  · exact ae_of_all _ fun _ n =>
      (zero_component_distribution 0 m₀ k n).trans
        (zero_component_distribution s m₀ (k + γ / 2) n).symm
  · refine ae_of_all _ fun t => ?_
    change (0 : WeightedJet 0 m₀ k).HasNonnegativeDensity
    unfold WeightedJet.HasNonnegativeDensity WeightedJet.density WeightedJet.perturbation
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero (WeightedBesselPotentialSpace (Vel 3) ℂ 0
      (derivativeWeight m₀ k none) 2) 2 (volume : Measure Position)] with x hx
    rw [hx, Pi.zero_apply]
    let u : WeightedBesselPotentialSpace (Vel 3) ℂ 0 (derivativeWeight m₀ k none) 2 := 0
    have hu : u + u = u := zero_add 0
    have hv := velocityRepresentative_add u u
    rw [hu] at hv
    filter_upwards [hv] with v hv'
    have hz : velocityRepresentative u v = 0 := add_left_cancel (hv'.symm.trans (add_zero _).symm)
    rw [show velocityRepresentative 0 v = 0 from hz, Complex.zero_re, add_zero]
    exact (stdMaxwellian_pos v).le
  · exact ae_of_all _ fun t => by
      change (0 : WeightedJet 0 m₀ k).energy / 2 ≤ R
      simpa only [zero_phase_energy, zero_div] using hR
  · let I := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs le_rfl
    change (∫ _ : ℝ in Ioo 0 T, α / 2 * (I 0).energy +
      β * (0 : WeightedJet s m₀ (k + γ / 2)).energy) ≤ R
    simpa only [map_zero, zero_phase_energy, mul_zero, add_zero, integral_zero] using hR

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The frozen equation has a nonnegative solution inside a common
energy ball for every background in that ball. -/
theorem exists_frozen_iteration_ball {K : CollisionKernel 3}
    {s γ k w a c C ζ R₀ T₀ : ℝ} {m₀ B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hm₁ : 1 < (m₀ : ℝ)) (hm₂ : 4 * s < (m₀ : ℝ)) (hbig : 5 * (m₀ : ℝ) ≤ k)
    (hw₀ : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w)
    (hwk : w ≤ derivativeWeight m₀ k none)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k a[i])
    (hbg : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (hF : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (Q₀ : WeightedL2DiagonalCoercivity K s γ w hs₀.le hγ.le)
    (hζ : 0 < ζ) (hR₀ : 0 < R₀) (hT₀ : 0 < T₀) :
    ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ R ∈ Ioc 0 R₀, ∃ T ∈ Ioc 0 T₀,
      (∀ g : FrozenIterationBall s γ T α β R hs₀.le m₀ k,
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖g.f t‖ ≤ ζ) ∧
        (∫ t in Ioo 0 T, ‖g.F t‖ ^ 2) ≤ ζ ^ 2 / 2) ∧
      ∃ δ₀ > (0 : ℝ), ∀ (f₀ : WeightedJet 0 m₀ k),
      f₀.IsReal → f₀.HasNonnegativeDensity → ‖f₀‖ ≤ δ₀ →
      ∀ g : FrozenIterationBall s γ T α β R hs₀.le m₀ k,
        ∃ f : FrozenIterationBall s γ T α β R hs₀.le m₀ k, FrozenWeakEquation K T g.f f.f f₀ := by
  obtain ⟨δ, α, β, A, hδ, hα, hβ, hA, hαeq, hCoerc⟩ :=
    exists_collision_energy_dissipation_bound hK hfwd hk hkin hs₀ hs hγ hγ₁
      ha hc hC hang hm₂ hw₀
  have hSrc := exists_forward_source_modes_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw₀
    hweight hα hαeq
  dsimp only at hSrc
  obtain ⟨D, hD, hSource⟩ := hSrc
  obtain ⟨Q⟩ := nonempty_projectedVelocityCollision hK hfwd hs₀ hs hγ hγ₁ hkin hm₁ hm₂ hbig
  obtain ⟨δp, hδp, hpos⟩ := exists_frozen_density_positivity_radius hK hfwd hk hkin hγ hγ₁ hs₀ hs
    hw hwk htr hbg hF Q₀
  obtain ⟨C₀, hC₀, hE₀⟩ := exists_norm_sq_le_energy (s := 0) (m₀ := m₀) (k := k)
  obtain ⟨C₁, hC₁, hE₁⟩ := exists_norm_sq_le_energy (s := s) (m₀ := m₀) (k := k + γ / 2)
  have hc₀ : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hc₁ : 0 < C₁ := zero_lt_one.trans_le hC₁
  let Rcap := min R₀ (min (ζ ^ 2 / (2 * C₀)) (β * ζ ^ 2 / (2 * C₁)))
  have hcap : 0 < Rcap := lt_min hR₀ (lt_min (by positivity) (by positivity))
  have hRadius := exists_uniform_frozen_radius_of_energy (m₀ := m₀) (k := k) (γ := γ)
    hs₀.le (lt_min hδ hδp) hA hD hα hβ hcap hT₀
  dsimp only at hRadius
  obtain ⟨R, hR, T, hT, δ₀, hδ₀, hBound⟩ := hRadius
  refine ⟨α, hα, β, hβ, R, ⟨hR.1, hR.2.trans (min_le_left _ _)⟩, T, hT, ?_,
    δ₀, hδ₀, fun f₀ hf₀ hp₀ hf₀small g => ?_⟩
  · intro g
    have hR' := hR.2.trans (min_le_right R₀ _)
    have hlow := (le_div_iff₀ (show 0 < 2 * C₀ by positivity)).mp
      (hR'.trans (min_le_left _ _))
    have hhigh := (le_div_iff₀ (show 0 < 2 * C₁ by positivity)).mp
      (hR'.trans (min_le_right _ _))
    refine ⟨?_, ?_⟩
    · filter_upwards [g.energy] with t ht
      apply le_of_sq_le_sq _ hζ.le
      have hh := mul_le_mul_of_nonneg_left ht hc₀.le
      nlinarith only [(hE₀ (g.f t)).2, hh, hlow]
    · have h := integral_norm_sq_le_of_two_dissipations hs₀.le g.dissipation
        (div_nonneg hα.le (by norm_num)) hβ hc₁.le (fun t => (hE₁ (g.F t)).2) g.integrated
      refine h.trans ?_
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hβ).mpr (by nlinarith only [hhigh])
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let lam := ∑ a : SpatialDerivative, (1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2)
  have hlam (a : SpatialDerivative) :
      1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam :=
    Finset.single_le_sum
      (f := fun b : SpatialDerivative => 1 + (derivativeWeight m₀ k b + 3 * m₀) ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ a)
  have hg : MemLp g.f 2 ν := g.bounded.mono_exponent le_top
  obtain ⟨hgδ, hM⟩ := hBound g.f g.F f₀ hg g.dissipation g.energy g.integrated hf₀small
  have hgG : ∀ᵐ t ∂ν, (g.f t).SameTopCoeffs (g.F t) ∧
      (g.f t).IsReal ∧ (g.F t).IsReal ∧ (g.f t).HasNonnegativeDensity ∧ ‖(g.f t).val‖ ≤ δ := by
    filter_upwards [g.same, g.real, g.nonnegative, hgδ] with t hs hr hp hd
    exact ⟨hs, hr.1, hr.2, hp, hd.trans (min_le_left _ _)⟩
  have hsol := exists_frozen_galerkin_limit hK hfwd hk hkin hs₀ hs hγ hγ₁ hw₀
    (show γ / 2 ≤ 3 * (m₀ : ℝ) by linarith) (show 1 ≤ 2 * (3 * (m₀ : ℝ)) by linarith)
    Q hlam hT.1 hδ.le hα.le hβ hA hD hCoerc g.f g.F hg g.dissipation hgG f₀ hf₀ hSource
  dsimp only at hsol
  obtain ⟨f, F, hEq, hf, hF₂, hfR, hFE, hDiss⟩ := hsol
  have hFreal : ∀ᵐ t ∂ν, (F t).IsReal := by
    filter_upwards [hFE] with t ht a
    filter_upwards [ht.1.ae_component_toDistribution_eq a, hfR t a] with x hx hr
    exact hx ▸ hr
  have hNonneg := hpos hT.1 f₀ g.f f F hf₀ hp₀ hEq g.bounded
    (hf.mono_exponent le_top) hF₂ (by
      filter_upwards [hgG, hFE, hFreal, hgδ] with t ht he hr hd
      exact ⟨ht.2.1, ht.2.2.2.1, hd.trans (min_le_right _ _), hfR t, hr, he.1⟩)
  refine ⟨⟨f, F, hf, hF₂, hFreal.mono fun t hr => ⟨hfR t, hr⟩, hFE.mono fun _ ht => ht.1,
    hNonneg, hFE.mono fun _ ht => ht.2.trans (hM.trans (by linarith [hR.1])), ?_⟩, hEq⟩
  exact hDiss.trans (hM.trans (by linarith [hR.1]))

end KineticTheory.Boltzmann.AMSY
