import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.PhysicalTestDual
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.SmoothEnergyCore

/-! # A compactly supported family as a function into the weighted graph

This file proves a continuity criterion for families of compact smooth phase functions. Suppose all
mixed derivatives `∂^a f_y(z)` are jointly continuous in `(y, z)` and the supports stay in a fixed
compact set for `y` near any given point. Then `y ↦ f_y` is continuous into the weighted energy
graph `H(I, ⟨v⟩^p)`. It is used to integrate translated collision products over relative velocities
(`CutoffShiftedFields.lean`).

## Main result

* `continuous_smoothEnergyLinear_of_compactFamily`.

## Proof outline

On the common compact support, each weight `⟨v⟩^{p(a)}` is bounded, and the jointly continuous
derivatives are uniformly continuous on compact sets. So `y ↦ ⟨v⟩^{p(a)} ∂^a f_y` is continuous into
`L²`. The graph norm is the finite sum of these component norms.
-/

open Filter MeasureTheory PDEResLib Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "S" => smoothCollisionCore
local notation "D" => smoothPhaseDerivatives
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)

/-- A smooth family with jointly continuous phase derivatives and locally uniform compact support is
continuous in the weighted Hilbert graph. On a common compact support each weight is bounded, so
continuity follows from uniform convergence of each derivative. -/
theorem continuous_smoothEnergyLinear_of_compactFamily
    {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (f : Y → S)
    (hJet : ∀ a, Continuous (fun y : Y × Phase => D (f y.1 : Phase → ℝ) a y.2))
    (hSupport : ∀ y : Y, ∃ K : Set Phase, IsCompact K ∧
      ∀ᶠ q in 𝓝 y, tsupport (f q : Phase → ℝ) ⊆ K) :
    Continuous (fun y => smoothEnergyLinear I p (f y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨K, hK, hSup⟩ := hSupport y
  let F := fun x => smoothEnergyLinear I p (f x)
  let E (a : PhaseDerivativeIndex I) (x : Y) (z : Phase) :=
    bracket z.2 ^ p a.val * D (f x : Phase → ℝ) a.val z
  have hE (a : PhaseDerivativeIndex I) :
      Continuous (fun q : Y × Phase => E a q.1 q.2) :=
    ((continuous_bracket_rpow _).comp continuous_snd.snd).mul (hJet a.val)
  have hSupportE (a : PhaseDerivativeIndex I) {x : Y}
      (hx : tsupport (f x : Phase → ℝ) ⊆ K) (z : Phase) (hz : z ∉ K) :
      E a x z = 0 := by
    obtain ⟨q, _, hq⟩ := exists_smoothPhaseDerivatives_iterated (f x).property.1 a.val
    have hd : iteratedFDeriv ℝ (∑ i, a.val i) (f x : Phase → ℝ) z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hz' => hz (hx (tsupport_iteratedFDeriv_subset _ hz'))
    change bracket z.2 ^ p a.val * D (f x : Phase → ℝ) a.val z = 0
    simp only [hq, hd, zero_apply, mul_zero]
  have hE_ae (a : PhaseDerivativeIndex I) (x : Y) :
      ((F x).components a : Phase → ℝ) =ᵐ[volume] E a x :=
    (smoothEnergyLinear_spec I p (f x)).2 a
  have hLim (a : PhaseDerivativeIndex I) :
      Tendsto (fun x => ∫ z, (E a x z - E a y z) ^ 2) (𝓝 y) (𝓝 0) := by
    let g (q : Y × Phase) := (E a q.1 q.2 - E a y q.2) ^ 2
    have hg : Continuous g := ((hE a).sub
      ((hE a).comp (continuous_const.prodMk continuous_snd))).pow 2
    have hU : ∀ᶠ x in 𝓝 y, ∀ z ∈ K, ‖g (x, z)‖ ≤ 1 :=
      hK.eventually_forall_of_forall_eventually fun z _ =>
        (hg.norm.continuousAt.tendsto (x := (y, z))).eventually
          (eventually_le_nhds (by simp [g] : ‖g (y, z)‖ < 1))
    have hb : ∀ᶠ x in 𝓝 y, ∀ z : Phase, ‖g (x, z)‖ ≤ K.indicator (fun _ => (1 : ℝ)) z := by
      filter_upwards [hSup, hU] with x hx hx'
      intro z
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz]
        exact hx' z hz
      · rw [indicator_of_notMem hz]
        simp [g, hSupportE a hx z hz, hSupportE a hSup.self_of_nhds z hz]
    have hB : Integrable (K.indicator (fun _ : Phase => (1 : ℝ))) := by
      rw [integrable_indicator_iff hK.measurableSet]
      exact (integrable_const_iff).2
        (Or.inr (isFiniteMeasure_restrict.2 (hK.measure_lt_top (μ := volume)).ne))
    have hm : ∀ x : Y, AEStronglyMeasurable (fun z => g (x, z)) volume :=
      fun x => (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hPt (z : Phase) : Tendsto (fun x => g (x, z)) (𝓝 y) (𝓝 0) := by
      have hCont : Continuous (fun x : Y => g (x, z)) :=
        hg.comp (continuous_id.prodMk continuous_const)
      have ht := hCont.tendsto y
      have hz : g (y, z) = 0 := by simp [g]
      rwa [hz] at ht
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (K.indicator (fun _ : Phase => (1 : ℝ))) (Eventually.of_forall hm)
      (hb.mono fun _ hu => ae_of_all _ hu) hB (ae_of_all _ hPt)
  have hnorm (x : Y) : ‖F x - F y‖ ^ 2 =
      ∑ a : PhaseDerivativeIndex I, ∫ z, (E a x z - E a y z) ^ 2 := by
    rw [(F x - F y).norm_sq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hDiff : ((F x - F y).components a : Phase → ℝ) =ᵐ[volume]
        fun z => E a x z - E a y z := by
      change ⇑((F x).components a - (F y).components a) =ᵐ[volume] _
      exact (Lp.coeFn_sub _ _).trans ((hE_ae a x).sub (hE_ae a y))
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hDiff] with z hz
    change inner ℝ (((F x - F y).components a : Phase → ℝ) z)
      (((F x - F y).components a : Phase → ℝ) z) = (E a x z - E a y z) ^ 2
    rw [Real.inner_apply, hz, pow_two]
  have hsum : Tendsto (fun x => ‖F x - F y‖ ^ 2) (𝓝 y) (𝓝 0) := by
    simpa only [← hnorm, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun a _ => hLim a
  apply tendsto_iff_norm_sub_tendsto_zero.2
  change Tendsto (fun x => ‖F x - F y‖) (𝓝 y) (𝓝 0)
  convert Real.continuous_sqrt.continuousAt.tendsto.comp hsum using 1
  · funext x
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · rw [Real.sqrt_zero]

end KineticTheory.Boltzmann.AMUXY.JFA
