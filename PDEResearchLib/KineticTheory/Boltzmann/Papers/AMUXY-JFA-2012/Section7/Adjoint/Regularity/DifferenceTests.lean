import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.EnergyTranslation
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.Converse
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.BoundedLift

/-! # Weak limits of difference quotients tested on compact fields

This file proves the converse half of the difference-quotient characterization of Sobolev regularity
(Nirenberg's method) in the weighted phase energy. If the quotients `t⁻¹ (τ_{t d} u - u)` stay
bounded in the energy, then every stored component of `u` has a weak derivative in direction `d`,
and these derivatives again form an element of the energy of norm at most the bound. The
translations `τ` are those of `EnergyTranslation.lean`, which keep the original weight on each
coordinate.

## Main result

* `exists_phaseEnergyWeakDerivative_of_bounded_differences`.

It is used in `VariationalRegularity.lean` to show that the variational solution defining the
weighted Riesz lift has one more derivative.

## Proof outline

The bounded quotients have a weakly convergent subsequence in the Hilbert space `H`, with limit `v`,
`‖v‖ ≤ C`. Testing against compactly supported smooth `ψ`, the quotient of each stored component
converges to `-∫ u_a ∂_d ψ` (`tendsto_locallyIntegrable_integral_mul_slope`). Weak convergence gives
`∫ v_a ψ` in the limit. Hence `v_a` is the weak derivative of `u_a` in direction `d`.
-/

open Filter MeasureTheory PDEResLib Metric Set TopologicalSpace Topology WeakConv
open scoped ContDiff Distributions RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- For a locally integrable `f` and a test `ψ`, `∫ ψ · t⁻¹(f(· + t d) - f)` converges to
`-∫ f ∂_d ψ` as `t → 0`. The difference quotient is moved onto the test by translation. -/
private theorem tendsto_locallyIntegrable_integral_mul_slope {f : Phase → ℝ}
    (hf : LocallyIntegrable f volume) (ψ : 𝓓((⊤ : Opens Phase), ℝ))
    (d : Phase) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] 0)) :
    Tendsto (fun n => ∫ z, ψ z * ((t n)⁻¹ * (f (z + t n • d) - f z))) atTop
      (𝓝 (-∫ z, f z * fderiv ℝ ψ z d)) := by
  letI : (volume : Measure Phase).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : Phase)
  let Ω : Opens Phase := ⟨ball 0 R, isOpen_ball⟩
  let φ : 𝓓(Ω, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hR⟩
  obtain ⟨ε, hε, hSupp⟩ := ψ.hasCompactSupport.isCompact.exists_cthickening_subset_open
    isOpen_ball hR
  have hfΩ : Integrable ((Ω : Set Phase).indicator f) volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).2
      ((hf.integrableOn_isCompact (isCompact_closedBall (0 :
        Phase) R)).mono_set ball_subset_closedBall)
  have hsmall : ∀ᶠ n in atTop, ‖t n • d‖ ≤ ε := by
    have h := (((ht.mono_right nhdsWithin_le_nhds).smul_const d).norm.eventually_le_const
      (show ‖(0 : ℝ) • d‖ < ε by simpa only [zero_smul, norm_zero] using hε))
    exact h
  have h := tendsto_integral_mul_slope hfΩ (φ.contDiff.of_le (by exact_mod_cast le_top))
    φ.hasCompactSupport d ht
  have h₁ : (∫ z, (Ω : Set Phase).indicator f z * fderiv ℝ φ z d) =
      ∫ z, f z * fderiv ℝ ψ z d := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only
      by_cases hz : z ∈ (Ω : Set Phase)
      · rw [indicator_of_mem hz]
        rfl
      · have hz' : z ∉ tsupport ψ := fun h => hz (hR h)
        have hzD := fderiv_of_notMem_tsupport ℝ (f := (ψ : Phase → ℝ)) hz'
        simp only [indicator_of_notMem hz, zero_mul, hzD, zero_apply, mul_zero]
  rw [h₁] at h
  refine h.congr' ?_
  filter_upwards [hsmall] with n hn
  rw [← setIntegral_indicator_slope_mul_eq hfΩ φ hSupp hn,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only
      by_cases hz : z ∈ tsupport ψ
      · have hz' : z + t n • d ∈ (Ω : Set Phase) := hSupp
          (mem_cthickening_of_dist_le _ z _ _ hz (by rwa [dist_eq_norm, add_sub_cancel_left]))
        rw [indicator_of_mem (show z ∈ {x | x ∈ Ω ∧ x + t n • d ∈ Ω}
          from ⟨hR hz, hz'⟩)]
        simp only [φ, smul_eq_mul, mul_comm]
        rfl
      · simp [φ, image_eq_zero_of_notMem_tsupport hz]
  · intro z hz
    simp [φ, image_eq_zero_of_notMem_tsupport fun h => hz (hR h)]

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow V

variable {I : PhaseDerivativeSet 3 3} {p : A → ℝ}

local notation "X" => PhaseSobolevSpace I (w ∘ p)

/-- Bounded difference quotients in the full energy yield the weak directional derivatives of every
stored component in that same energy. The derivative field `v` is a weak limit of the quotients and
satisfies `‖v‖ ≤ C`. -/
theorem exists_phaseEnergyWeakDerivative_of_bounded_differences (u : X) (d : Phase)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] 0))
    (hs : ∀ n, ‖(t n • d).2‖ ≤ 1 / 2) {C : ℝ}
    (hbound : ∀ n, ‖(t n)⁻¹ • (phaseEnergyTranslate (t n • d) (hs n) u - u)‖ ≤ C) :
    ∃ v : X, ‖v‖ ≤ C ∧ ∀ a : PhaseDerivativeIndex I,
      HasWeakLineDeriv volume ⊤ (phaseComponentRepresentative (w ∘ p) u.components a.val) d
        (phaseComponentRepresentative (w ∘ p) v.components a.val) := by
  let h (n : ℕ) := (t n)⁻¹ • (phaseEnergyTranslate (t n • d) (hs n) u - u)
  obtain ⟨k, v, hk, hConv⟩ := exists_weakTendsto_subseq_of_norm_le hbound
  refine ⟨v, hConv.norm_le_of_frequently (Frequently.of_forall fun n => hbound (k n)), fun a => ?_⟩
  let f := phaseComponentRepresentative (w ∘ p) u.components a.val
  let g := phaseComponentRepresentative (w ∘ p) v.components a.val
  have hf : LocallyIntegrableOn f Set.univ volume := by
    unfold f
    rw [phaseComponentRepresentative_apply]
    exact locallyIntegrableOn_unweightPhase _ _
  have hg : LocallyIntegrableOn g Set.univ volume := by
    unfold g
    rw [phaseComponentRepresentative_apply]
    exact locallyIntegrableOn_unweightPhase _ _
  refine ⟨hf, hg, fun ψ => ?_⟩
  let ψw := weightedPhaseTest (w (p a.val)) ψ ψ.continuous ψ.hasCompactSupport
  let L : X →L[ℝ] ℝ := (innerSL ℝ ψw).comp ((PiLp.proj _ _ a).comp
    PhaseSobolevSpace.componentsIsometry.toContinuousLinearMap)
  have hL (v' : X) : L v' = ∫ z, ψ z * phaseComponentRepresentative (w ∘ p) v'.components a.val z
    := by
    rw [phaseComponentRepresentative_apply]
    exact inner_weightedPhaseTest _ _ _ _ _
  have hLim := hConv L
  simp only [hL] at hLim
  have he (n : ℕ) :
      (∫ z, ψ z * phaseComponentRepresentative (w ∘ p) (h n).components a.val z) =
        ∫ z, ψ z * ((t n)⁻¹ * (f (z + t n • d) - f z)) := by
    apply integral_congr_ae
    filter_upwards [(phaseEnergyTranslate_derivative (t n • d) (hs n) u a),
      Lp.coeFn_smul (t n)⁻¹ ((phaseEnergyTranslate (t n • d) (hs n) u).components a - u.components
        a),
      Lp.coeFn_sub ((phaseEnergyTranslate (t n • d) (hs n) u).components a) (u.components a)]
      with z hz hsmul hsub
    rw [phaseComponentRepresentative_apply] at hz
    rw [phaseComponentRepresentative_apply]
    simp only [f, phaseComponentRepresentative_apply] at hz ⊢
    change ψ z * unweightPhase (w (p a.val))
      ((t n)⁻¹ • ((phaseEnergyTranslate (t n • d) (hs n) u).components a - u.components a)) z = _
    rw [unweightPhase, hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hsub, ← hz]
    simp only [unweightPhase, Pi.sub_apply, Function.comp_apply]
    ring
  have hT := tendsto_locallyIntegrable_integral_mul_slope
    (locallyIntegrableOn_univ.mp hf) ψ d
    (ht.comp hk.tendsto_atTop)
  have hEq : (∫ z, ψ z * g z) = -(∫ z, f z * fderiv ℝ ψ z d) :=
    tendsto_nhds_unique (hLim.congr' (Eventually.of_forall fun n => he (k n))) hT
  rw [Opens.coe_top, Measure.restrict_univ]
  have hEq' := congrArg Neg.neg hEq.symm
  simpa only [smul_eq_mul, f, g, neg_neg, mul_comm] using hEq'

end KineticTheory.Boltzmann.AMUXY.JFA
