import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.FrozenRadius
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.FrozenFramework
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.NonNegativity.FrozenDensityPositivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.Kernel

/-! # The invariant ball of the successive frozen problems -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Local notation for `(some (Sum.inl i) : SpatialDerivative)`. -/
local notation "a[" i "]" => (some (Sum.inl i) : SpatialDerivative)

/-- The pair of representatives used in the iteration. The second
component records the time-integrated Sobolev dissipation. -/
structure FrozenIterationBall (s γ T α β R : ℝ) (hs : 0 ≤ s)
    (m₀ : ℝ≥0) (k : ℝ) where
  /-- The trajectory in the energy space. -/
  f : ℝ → PhaseSobolev 0 m₀ k
  /-- The trajectory in the dissipation space. -/
  F : ℝ → PhaseSobolev s m₀ (k + γ / 2)
  bounded : MemLp f ⊤ (volume.restrict (Ioo 0 T))
  /-- `F` belongs to $L^2$ with respect to `volume.restrict (Ioo 0 T)`. -/
  dissipation : MemLp F 2 (volume.restrict (Ioo 0 T))
  /-- For almost every `t` with respect to `volume.restrict (Ioo 0 T)`, `(f t).IsReal` and `(F
  t).IsReal`. -/
  real : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal ∧ (F t).IsReal
  same : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).SameFunction (F t)
  nonnegative : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).HasNonnegativeDensity
  /-- For almost every `t` with respect to `volume.restrict (Ioo 0 T)`, `(f t).energy / 2` is
  bounded above by `R`. -/
  energy : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).energy / 2 ≤ R
  integrated : let I := PhaseSobolev.inclusion (m₀ := m₀) (k := k + γ / 2) hs le_rfl
    (∫ t in Ioo 0 T, α / 2 * (I (F t)).energy + β * (F t).energy) ≤ R

private theorem zero_derivative_distribution (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (n : Fin 3 → ℤ) :
    (phaseFourierCoeff s (derivativeWeight m₀ k none) n
      ((PhaseSobolev.derivative none) (0 : PhaseSobolev s m₀ k))).toDistribution = 0 := by
  rw [map_zero, map_zero, WeightedBesselPotentialSpace.toDistribution_zero]

private theorem zero_phase_energy (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    (0 : PhaseSobolev s m₀ k).energy = 0 := by
  rw [← norm_sq_weightedEnergyToRange, map_zero, norm_zero]
  norm_num

theorem FrozenIterationBall.nonempty {s γ T α β R : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (hs : 0 ≤ s) (hR : 0 ≤ R) :
    Nonempty (FrozenIterationBall s γ T α β R hs m₀ k) := by
  refine ⟨⟨0, 0, MemLp.zero, MemLp.zero, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ae_of_all _ fun _ => ⟨PhaseSobolev.isReal_zero 0 m₀ k,
      PhaseSobolev.isReal_zero s m₀ (k + γ / 2)⟩
  · exact ae_of_all _ fun _ n =>
      (zero_derivative_distribution 0 m₀ k n).trans
        (zero_derivative_distribution s m₀ (k + γ / 2) n).symm
  · refine ae_of_all _ fun t => ?_
    change (0 : PhaseSobolev 0 m₀ k).HasNonnegativeDensity
    unfold PhaseSobolev.HasNonnegativeDensity PhaseSobolev.density PhaseSobolev.perturbation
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
      change (0 : PhaseSobolev 0 m₀ k).energy / 2 ≤ R
      simpa only [zero_phase_energy, zero_div] using hR
  · let I := PhaseSobolev.inclusion (m₀ := m₀) (k := k + γ / 2) hs le_rfl
    change (∫ _ : ℝ in Ioo 0 T, α / 2 * (I 0).energy +
      β * (0 : PhaseSobolev s m₀ (k + γ / 2)).energy) ≤ R
    simpa only [map_zero, zero_phase_energy, mul_zero, add_zero, integral_zero] using hR

/-- The two dissipations of the ball control the square integral of the full norm. -/
theorem integral_norm_sq_le_of_two_dissipations {s k a b R C : ℝ} {m₀ : ℝ≥0}
    {ν : Measure ℝ} (hs : 0 ≤ s) {f : ℝ → PhaseSobolev s m₀ k}
    (hf : MemLp f 2 ν) (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 ≤ C)
    (hn : ∀ t, ‖f t‖ ^ 2 ≤ C * (f t).energy) :
    let E := PhaseSobolev.inclusion (m₀ := m₀) (k := k) hs le_rfl
    (∫ t, a * (E (f t)).energy + b * (f t).energy ∂ν) ≤ R →
    (∫ t, ‖f t‖ ^ 2 ∂ν) ≤ C * (R / b) := by
  intro E h
  have hE : Integrable (fun t => (E (f t)).energy) ν :=
    PhaseSobolev.integrable_energy (E.comp_memLp' hf)
  have hF := PhaseSobolev.integrable_energy hf
  rw [integral_add (hE.const_mul a) (hF.const_mul b), integral_const_mul,
    integral_const_mul] at h
  have hF' : (∫ t, (f t).energy ∂ν) ≤ R / b := by
    apply (le_div_iff₀ hb).mpr
    have h0 : 0 ≤ ∫ t, a * (E (f t)).energy ∂ν :=
      integral_nonneg fun t => mul_nonneg ha (add_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun ij _ => sq_nonneg ‖(E (f t)).derivative (some (.inr ij))‖))
    rw [integral_const_mul] at h0
    linarith only [h, h0]
  have hfSq : Integrable (fun t => ‖f t‖ ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hf.integrable_norm_rpow (by norm_num) (by norm_num)
  calc
    _ ≤ ∫ t, C * (f t).energy ∂ν := integral_mono hfSq (hF.const_mul C) hn
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hF' hC

/-- The frozen equation has a nonnegative solution inside a common
energy ball for every background in that ball. -/
theorem exists_frozen_iteration_ball {K : CollisionKernel 3}
    {s γ k w ζ R₀ T₀ : ℝ} {m₀ : ℝ≥0}
    (hK : AMSYKernel K s γ)
    (hm₁ : 1 < (m₀ : ℝ)) (hm₂ : 4 * s < (m₀ : ℝ)) (hbig : 5 * (m₀ : ℝ) ≤ k)
    (hw₀ : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w)
    (hwk : w ≤ derivativeWeight m₀ k none)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k a[i])
    (hbg : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (hF : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (Q₀ : WeightedL2DiagonalCoercivity K s γ w hK.s_pos.le hK.γ_pos.le)
    (hζ : 0 < ζ) (hR₀ : 0 < R₀) (hT₀ : 0 < T₀) :
    ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ R ∈ Ioc 0 R₀, ∃ T ∈ Ioc 0 T₀,
      (∀ g : FrozenIterationBall s γ T α β R hK.s_pos.le m₀ k,
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖g.f t‖ ≤ ζ) ∧
        (∫ t in Ioo 0 T, ‖g.F t‖ ^ 2) ≤ ζ ^ 2 / 2) ∧
      ∃ δ₀ > (0 : ℝ), ∀ (f₀ : PhaseSobolev 0 m₀ k),
      f₀.IsReal → f₀.HasNonnegativeDensity → ‖f₀‖ ≤ δ₀ →
      ∀ g : FrozenIterationBall s γ T α β R hK.s_pos.le m₀ k,
        ∃ f : FrozenIterationBall s γ T α β R hK.s_pos.le m₀ k, FrozenWeakEquation K T g.f f.f f₀ :=
            by
  obtain ⟨⟨_, hKt⟩, hfwd, hk, hkin, hs₀, hs, hγ, hγ₁, ⟨a, _, _, _, _, _, _⟩⟩ := id hK
  obtain ⟨δ, α, β, A, hδ, hα, hβ, hA, hαeq, hCoerc⟩ :=
    exists_collision_energy_dissipation_bound hK hm₂ hw₀
  have hSrc := exists_forward_source_modes_le hKt hfwd hk hkin hs₀ hs hγ hγ₁ hw₀
    hweight hα hαeq
  dsimp only at hSrc
  obtain ⟨D, hD, hSource⟩ := hSrc
  obtain ⟨δp, hδp, hpos⟩ := exists_frozen_density_positivity_radius hKt hfwd hk hkin hγ hγ₁ hs₀ hs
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
  have hg : MemLp g.f 2 ν := g.bounded.mono_exponent le_top
  obtain ⟨hgδ, hM⟩ := hBound g.f g.F f₀ hg g.dissipation g.energy g.integrated hf₀small
  have hgG : ∀ᵐ t ∂ν, (g.f t).SameFunction (g.F t) ∧
      (g.f t).IsReal ∧ (g.F t).IsReal ∧ (g.f t).HasNonnegativeDensity ∧ ‖(g.f t).val‖ ≤ δ := by
    filter_upwards [g.same, g.real, g.nonnegative, hgδ] with t hs hr hp hd
    exact ⟨hs, hr.1, hr.2, hp, hd.trans (min_le_left _ _)⟩
  obtain ⟨f, F, hEq, hf, hF₂, hfR, hFE, hDiss⟩ := exists_frozen_linear_solution_of_framework
    hKt hfwd hk hkin hs₀ hs hγ hγ₁ hw₀ (show γ / 2 ≤ 3 * (m₀ : ℝ) by linarith) hm₁ hm₂ hT.1
    hα.le hβ hA hD hCoerc g.f g.F hg g.dissipation hgG f₀ hf₀ hSource
  have hFreal : ∀ᵐ t ∂ν, (F t).IsReal := by
    filter_upwards [hFE] with t ht a
    filter_upwards [ht.1.ae_derivative_toDistribution_eq a, hfR t a] with x hx hr
    exact hx ▸ hr
  have hNonneg := hpos hT.1 f₀ g.f f F hf₀ hp₀ hEq g.bounded
    (hf.mono_exponent le_top) hF₂ (by
      filter_upwards [hgG, hFE, hFreal, hgδ] with t ht he hr hd
      exact ⟨ht.2.1, ht.2.2.2.1, hd.trans (min_le_right _ _), hfR t, hr, he.1⟩)
  refine ⟨⟨f, F, hf, hF₂, hFreal.mono fun t hr => ⟨hfR t, hr⟩, hFE.mono fun _ ht => ht.1,
    hNonneg, hFE.mono fun _ ht => ht.2.trans (hM.trans (by linarith [hR.1])), ?_⟩, hEq⟩
  exact hDiss.trans ((mul_le_mul_of_nonneg_left hM zero_le_two).trans_eq
    (mul_div_cancel₀ R two_ne_zero))

end KineticTheory.Boltzmann.AMSY
