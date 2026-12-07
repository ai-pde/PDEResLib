import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalAssembly
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalContinuation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalRestartTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalTheorem

/-! # Continuation from a uniform finite-horizon estimate -/

open Filter MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

set_option synthInstance.maxHeartbeats 150000 in
/-- The finite-horizon estimate of Steps C–F in the splitting proof of
Theorem 1.2. The constants are uniform in the lifespan and the initial datum.
The strict dissipation budget can be any number above the quadratic bound. -/
def FiniteHorizonSplittingEstimate (K : CollisionKernel 3) (s γ : ℝ) (m₀ : ℝ≥0) (k ρ : ℝ) :
    Prop :=
  ∃ rate > (0 : ℝ), ∃ C > (0 : ℝ), ∃ D > (0 : ℝ),
    ∀ {T δ : ℝ} {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k},
      0 < T → δ ≤ ρ → f₀.HasZeroHydroMoments → IsLocalSolution K s γ T δ f₀ f →
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ C * Real.exp (-rate * t) * ‖f₀‖) ∧
        ∀ A > D * ‖f₀‖ ^ 2, HasVelocityDissipation s γ T f A

/-- If `0 ≤ T`, then `(∫ r in (0 : ℝ)..T, p r)` is the integral `∫ r in (0 : ℝ)..T, q r`. -/
private theorem primitive_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) {p q : ℝ → E}
    (h : p =ᵐ[volume.restrict (Ioo 0 T)] q) :
    (∫ r in (0 : ℝ)..T, p r) = ∫ r in (0 : ℝ)..T, q r := by
  simp only [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The finite-horizon bootstrap and the local theory with a margin give every
finite horizon and uniqueness, with the same radius throughout the construction. -/
theorem exists_allHorizons_of_splitting {K : CollisionKernel 3} {s γ k rate C D : ℝ}
    {m₀ : ℝ≥0} {τ δ δ₀ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hC : 0 < C) (hRate : 0 < rate)
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (hloc : ∀ f₀ : WeightedJet 0 m₀ k, f₀.IsReal → f₀.HasNonnegativeDensity → ‖f₀‖ ≤ δ₀ →
      ∃ f : ℝ → WeightedJet 0 m₀ k,
        IsLocalSolution K s γ τ (δ / 2) f₀ f ∧
        ∀ U ∈ Ioc (0 : ℝ) τ, ∀ g : ℝ → WeightedJet 0 m₀ k,
          IsLocalSolution K s γ U δ f₀ g → g =ᵐ[volume.restrict (Ioo 0 U)] f)
    (hConserve : ∀ {T : ℝ} {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k},
      0 < T → f₀.HasZeroHydroMoments → IsLocalSolution K s γ T δ f₀ f →
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).HasZeroHydroMoments)
    (hEst : ∀ {T : ℝ} {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k},
      0 < T → f₀.HasZeroHydroMoments → IsLocalSolution K s γ T δ f₀ f →
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ C * Real.exp (-rate * t) * ‖f₀‖) ∧
        ∀ A > D * ‖f₀‖ ^ 2, HasVelocityDissipation s γ T f A)
    {f₀ : WeightedJet 0 m₀ k} (hf₀ : f₀.IsReal) (hp₀ : f₀.HasNonnegativeDensity)
    (hz₀ : f₀.HasZeroHydroMoments) (hs₀ : ‖f₀‖ ≤ δ₀)
    (hs₁ : C * ‖f₀‖ ≤ min δ₀ (δ / 2)) (hs₂ : D * ‖f₀‖ ^ 2 < (δ / 2) ^ 2) :
    ∀ T > (0 : ℝ), ∃ f : ℝ → WeightedJet 0 m₀ k,
      IsLocalSolution K s γ T δ f₀ f ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ C * Real.exp (-rate * t) * ‖f₀‖) ∧
      ∀ g : ℝ → WeightedJet 0 m₀ k, IsLocalSolution K s γ T δ f₀ g →
        g =ᵐ[volume.restrict (Ioo 0 T)] f := by
  have hhalf := (half_pos hδ).le
  have hhalfδ := (half_lt_self hδ).le
  have hShrink {T : ℝ} {f : ℝ → WeightedJet 0 m₀ k} (hT : 0 < T)
      (hf : IsLocalSolution K s γ T δ f₀ f) :
      IsLocalSolution K s γ T (δ / 2) f₀ f ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ C * ‖f₀‖) := by
    obtain ⟨hDecay, hD⟩ := hEst hT hz₀ hf
    have hB : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ C * ‖f₀‖ := by
      filter_upwards [hDecay, ae_restrict_mem measurableSet_Ioo] with t ht ht'
      have he : Real.exp (-rate * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht'.1])
      exact ht.trans (by
        calc
          C * Real.exp (-rate * t) * ‖f₀‖ ≤ C * 1 * ‖f₀‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) (norm_nonneg _)
          _ = _ := by rw [mul_one])
    refine ⟨⟨hf.weak, hf.nonnegative, ?_, hD _ hs₂⟩, hB⟩
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [hB] with t ht
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (ht.trans (hs₁.trans (min_le_right _ _)))
  have hSteps (n : ℕ) : ∃ f : ℝ → WeightedJet 0 m₀ k,
      IsLocalSolution K s γ (((n : ℝ) + 1) * τ) δ f₀ f ∧
      ∀ U ∈ Ioc (0 : ℝ) (((n : ℝ) + 1) * τ), ∀ v : ℝ → WeightedJet 0 m₀ k,
        IsLocalSolution K s γ U δ f₀ v → v =ᵐ[volume.restrict (Ioo 0 U)] f := by
    induction n with
    | zero =>
        obtain ⟨f, hf, hfuniq⟩ := hloc f₀ hf₀ hp₀ hs₀
        simpa only [Nat.cast_zero, zero_add, one_mul] using
          (show ∃ f, IsLocalSolution K s γ τ δ f₀ f ∧
            ∀ U ∈ Ioc (0 : ℝ) τ, ∀ v, IsLocalSolution K s γ U δ f₀ v →
              v =ᵐ[volume.restrict (Ioo 0 U)] f from
            ⟨f, hf.increase_radius hhalf hhalfδ, hfuniq⟩)
    | succ n ih =>
        let S := ((n : ℝ) + 1) * τ
        have hS : 0 < S := by dsimp [S]; positivity
        obtain ⟨f, hf, hfuniq⟩ := ih
        obtain ⟨hfHalf, hfB⟩ := hShrink hS hf
        obtain ⟨f₁, hf₁r, hf₁p, hf₁b, _, hf₁m⟩ :=
          hf.exists_restartTrace hS hfB (hConserve hS hz₀ hf) hk
        obtain ⟨g, hg, hguniq⟩ := hloc f₁ hf₁r hf₁p (hf₁b.trans (hs₁.trans (min_le_left _ _)))
        let z (t : ℝ) := if t < S then f t else g (t - S)
        have hz : IsLocalSolution K s γ (S + τ) δ f₀ z :=
          hfHalf.paste hg hS hτ hhalfδ hhalfδ (by nlinarith [sq_nonneg δ]) hf₁m
        have htime : ((↑(n + 1) : ℝ) + 1) * τ = S + τ := by
          simp only [S, Nat.cast_add, Nat.cast_one]
          ring
        rw [htime]
        refine ⟨z, hz, fun U hU v hv => ?_⟩
        by_cases hUS : U ≤ S
        · exact (hfuniq U ⟨hU.1, hUS⟩ v hv).trans
            ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
              (if_pos (ht.2.trans_le hUS) : z t = f t).symm)
        have hSU : S < U := lt_of_not_ge hUS
        have hwrap : S + (U - S) = U := by ring
        have hvf := hfuniq S ⟨hS, le_rfl⟩ v (hv.restrict hSU.le)
        have hv₁m (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)) :
            f₁.moment n φ = f₀.moment n φ + ∫ r in (0 : ℝ)..S,
              (v r).moment n (transportTest n φ) +
                collisionMoment K n φ (v r).density (v r).density := by
          rw [hf₁m]
          congr 1
          apply primitive_congr_ae hS.le
          exact hvf.symm.mono fun t ht => congrArg (fun u : WeightedJet 0 m₀ k =>
            u.moment n (transportTest n φ) + collisionMoment K n φ u.density u.density) ht
        have hv' : IsLocalSolution K s γ (U - S) δ f₁ (fun t => v (t + S)) :=
          (hwrap ▸ hv).restart hS (sub_pos.2 hSU) hv₁m
        have hvg := hguniq (U - S) ⟨sub_pos.2 hSU, by linarith [hU.2]⟩ _ hv'
        exact paste_unique_of_ae hS (sub_pos.2 hSU) hwrap hvf hvg
  intro T hT
  obtain ⟨n, hn⟩ := exists_nat_ge (T / τ)
  have hTn : T ≤ ((n : ℝ) + 1) * τ :=
    ((div_le_iff₀ hτ).1 hn).trans (mul_le_mul_of_nonneg_right (by linarith) hτ.le)
  obtain ⟨f, hf, hu⟩ := hSteps n
  exact ⟨f, hf.restrict hTn, (hEst hT hz₀ (hf.restrict hTn)).1, hu T ⟨hT, hTn⟩⟩

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The global conclusion of Theorem 1.2 follows once the finite-horizon
splitting estimate is proved with an arbitrarily large weight threshold. -/
theorem globalStabilityDecay_of_finiteHorizonSplitting {K : CollisionKernel 3} {s γ : ℝ}
    {m₀ : ℝ≥0} (hK : HasFiniteMomentumTransfer K) (hk : Measurable K.kin)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hLocal : UniformLocalWellPosednessWithMargin K s γ m₀)
    (hUniform : ∃ k₀ : ℝ, ∀ k ≥ k₀,
      ∃ ρ > (0 : ℝ), FiniteHorizonSplittingEstimate K s γ m₀ k ρ) :
    GlobalStabilityDecay K s γ m₀ := by
  obtain ⟨kE, hE⟩ := hUniform
  obtain ⟨kL, hL⟩ := hLocal
  let d := (6 : ℝ)
  refine ⟨max (d + 2 * m₀) (max kE kL), fun k hk₀ => ?_⟩
  have hdk : d ≤ k - 2 * m₀ := by have := (le_max_left _ _).trans hk₀; linarith
  have hd : 3 / 2 + 4 < d := by norm_num [d]
  have hkM : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none := by
    have hW := commonWeight_le m₀ k none
    linarith
  have hkE : kE ≤ k := (le_max_left kE kL).trans ((le_max_right _ _).trans hk₀)
  have hkL : kL ≤ k := (le_max_right kE kL).trans ((le_max_right _ _).trans hk₀)
  obtain ⟨ρ, hρ, rate, hRate, C, hC, D, hD, hEst⟩ := hE k hkE
  obtain ⟨δ₀, hδ₀, τ, hτ, δ, hδ, hloc⟩ := hL k hkL ρ hρ
  let A := min δ₀ (δ / 2)
  have hA : 0 < A := lt_min hδ₀ (half_pos hδ.1)
  have hD' : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  let ε := min δ₀ (min (A / C) (δ / (4 * Real.sqrt D)))
  have hε : 0 < ε := lt_min hδ₀
    (lt_min (div_pos hA hC) (div_pos hδ.1 (by positivity)))
  refine ⟨ε, hε, rate, hRate, C, hC, δ, hδ.1, fun f₀ hf₀ hp₀ hz₀ hfB => ?_⟩
  have hs₀ : ‖f₀‖ ≤ δ₀ := hfB.trans (min_le_left _ _)
  have hs₁ : C * ‖f₀‖ ≤ A := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).1 (hfB.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsmall : ‖f₀‖ * (4 * Real.sqrt D) ≤ δ :=
    (le_div_iff₀ (by positivity)).1 (hfB.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall' : ‖f₀‖ * Real.sqrt D ≤ δ / 4 := by linarith
  have hs₂ : D * ‖f₀‖ ^ 2 < (δ / 2) ^ 2 := by
    have hb := pow_le_pow_left₀ (mul_nonneg (norm_nonneg f₀) hD'.le) hsmall' 2
    rw [mul_pow, Real.sq_sqrt hD.le] at hb
    nlinarith [sq_pos_of_pos hδ.1]
  apply exists_globalSolution_of_finite_horizon
  intro n
  exact exists_allHorizons_of_splitting hτ hδ.1 hC hRate hkM hloc
    (fun hT h₀ hf => hf.ae_hasZeroHydroMoments hT hK hk hγ hγ₁ hkin hd hdk hδ.1.le h₀)
    (fun hT h₀ hf => hEst hT hδ.2.le h₀ hf) hf₀ hp₀ hz₀ hs₀ hs₁ hs₂
    ((n : ℝ) + 1) (by positivity)

set_option synthInstance.maxHeartbeats 150000 in
/-- The local kernel hypotheses of Theorem 1.1 supply the continuation
inputs once the uniform finite-horizon splitting estimate is available. -/
theorem globalStabilityDecay_of_splittingEstimate
    {K : CollisionKernel 3} {s γ a c C : ℝ} {B m₀ : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hfwd : NonCutoff.IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hm₀ : max (4 * s) 1 < (m₀ : ℝ))
    (hEstimate : ∃ k₀ : ℝ, ∀ k ≥ k₀,
      ∃ ρ > (0 : ℝ), FiniteHorizonSplittingEstimate K s γ m₀ k ρ) :
    GlobalStabilityDecay K s γ m₀ :=
  globalStabilityDecay_of_finiteHorizonSplitting (hK.hasFiniteMomentumTransfer (by norm_num) hs)
    hk hγ.le hγ₁ hkin
    (localWellPosedness_uniformWithMargin hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang hm₀)
    hEstimate

end KineticTheory.Boltzmann.AMSY
