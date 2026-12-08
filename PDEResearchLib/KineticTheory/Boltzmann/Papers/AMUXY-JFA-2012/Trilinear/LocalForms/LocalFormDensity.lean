import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalForms.LocalFormCore
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.RegularizedDomain
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.FormContinuity
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.TestKineticProfiles

/-! # Density for the local branch of the velocity collision form

The local estimates of `LocalFormCore` are proved on Schwartz functions with the second input
measured in `H²(ℝ³_v)`. This file extends them to measurable inputs: the first input in `L²` with
finite non-isotropic norm, the second represented by an element of the real velocity Sobolev
space `H²`. The extension uses Schwartz approximations converging both in norm and almost
everywhere, and lower semicontinuity of the input square. This is the velocity input estimate of
Proposition 3.3 of [AMUXY12] in the form used for the high-order branch of Proposition 4.6.

## Main definitions

* `AMUXY.JFA.VelocitySobolevTwo`: the real unweighted velocity Sobolev space `H²(ℝ³)`.
* `AMUXY.JFA.RepresentsVelocitySobolevTwo u g`: `g` is a measurable representative of `u`.

## Main results

* `AMUXY.JFA.exists_velocitySobolevTwo_core`: Schwartz approximations converging in `H²` and a.e.
* `IsPowerLawNonCutoff.exists_energy_le_sobolevTwo`: `|||g|||² ≤ C ‖u‖²_{H²}` in the soft range.
* `IsPowerLawNonCutoff.exists_velocityGraph_core`: Schwartz approximations in `L²` and `|||·|||`.
* `IsPowerLawNonCutoff.exists_localInputEnergy_le_graph_sobolevTwo`:
  `E(f, g) ≤ C (‖f‖²_{L²} + |||f|||²) ‖u‖²_{H²}`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "E" "(" K "," f ")" => nonIsotropicEnergy K f
local notation "L" "(" f ")" => weightedVelocityEnergy 0 f
local notation "J" "(" K "," f ")" => E(K,f) ^ (1 / 2 : ℝ)

/-- The real, unweighted velocity Sobolev space at order two. -/
abbrev AMUXY.JFA.VelocitySobolevTwo := WeightedBesselPotentialSpace.realSubmodule V 2 0

/-- The real Schwartz core of the two-derivative velocity space. -/
abbrev AMUXY.JFA.velocitySobolevTwoOfSchwartz : S →ₗ[ℝ] VelocitySobolevTwo :=
  WeightedBesselPotentialSpace.ofRealSchwartzₗ 2 0

local notation "Φ" => velocitySobolevTwoOfSchwartz
local notation "ι₂" => (weightedSobolevToL2 (ℓ := 0) (by norm_num : (0 : ℝ) ≤ 2))

/-- A measurable real function representing an element of the two-derivative
velocity Sobolev space. -/
def AMUXY.JFA.RepresentsVelocitySobolevTwo (u : VelocitySobolevTwo) (g : V → ℝ) : Prop :=
  ⇑(ι₂ ↑u) =ᵐ[volume] fun v => (g v : ℂ)

/-- The ordinary Schwartz embedding represents the input in velocity. -/
theorem AMUXY.JFA.representsVelocitySobolevTwo_ofSchwartz (g : S) :
    RepresentsVelocitySobolevTwo (Φ g) g := by
  change ⇑(ι₂ (WeightedBesselPotentialSpace.ofSchwartz
    (g.postcompCLM Complex.ofRealCLM))) =ᵐ[volume] fun v => (g v : ℂ)
  simpa only [Real.rpow_zero, one_mul] using
    weightedSobolevToL2_ofSchwartz_ae (ℓ := 0) (by norm_num : (0 : ℝ) ≤ 2) g

/-- The representative relation commutes with differences. -/
theorem AMUXY.JFA.RepresentsVelocitySobolevTwo.sub {u v : VelocitySobolevTwo} {g h : V → ℝ}
    (hgu : RepresentsVelocitySobolevTwo u g) (hhv : RepresentsVelocitySobolevTwo v h) :
    RepresentsVelocitySobolevTwo (u - v) (g - h) := by
  change ⇑(ι₂ (↑u - ↑v)) =ᵐ[volume] fun x => ((g - h) x : ℂ)
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (ι₂ ↑u) (ι₂ ↑v), hgu, hhv] with x hx hg hh
  rw [hx, Pi.sub_apply, Pi.sub_apply, hg, hh, Complex.ofReal_sub]

/-- A Sobolev norm in the real subspace agrees with its unweighted Fourier norm
on the smooth core. -/
theorem AMUXY.JFA.enorm_velocitySobolevTwo_ofSchwartz (g : S) :
    ‖Φ g‖ₑ = ‖(BesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
      BesselPotentialSpace V ℂ 2 2)‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ,
    WeightedBesselPotentialSpace.norm_ofSchwartz_of_eq_zero rfl]

/-- Subsequencing the dense Sobolev core gives pointwise convergence to the
specified representative in addition to Sobolev convergence. -/
theorem AMUXY.JFA.exists_velocitySobolevTwo_core {u : VelocitySobolevTwo} {g : V → ℝ}
    (hu : RepresentsVelocitySobolevTwo u g) :
    ∃ G : ℕ → S, Tendsto (fun n => Φ (G n)) atTop (𝓝 u) ∧
      (∀ᵐ v ∂(volume : Measure V), Tendsto (fun n => G n v) atTop (𝓝 (g v))) := by
  have hD : DenseRange Φ := WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ 2 0
  obtain ⟨U, hU, ht⟩ := mem_closure_iff_seq_limit.mp (hD u)
  choose G hG using hU
  have hGlim : Tendsto (fun n => Φ (G n)) atTop (𝓝 u) := ht.congr (fun n => (hG n).symm)
  have hcon : Continuous (fun u : VelocitySobolevTwo => ι₂ ↑u) :=
    (ι₂).continuous.comp continuous_subtype_val
  have hLp := hcon.continuousAt.tendsto.comp hGlim
  obtain ⟨j, hj, hj'⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  refine ⟨G ∘ j, hGlim.comp hj.tendsto_atTop, ?_⟩
  filter_upwards [hj', hu,
    ae_all_iff.mpr fun n => representsVelocitySobolevTwo_ofSchwartz (G (j n))]
    with v hv hgv hGv
  have hpt : Tendsto (fun n => (G (j n) v : ℂ)) atTop (𝓝 (g v : ℂ)) :=
    (hgv ▸ hv).congr hGv
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hpt
  change Tendsto (fun n => ((G (j n) v : ℂ)).re) atTop (𝓝 ((g v : ℂ)).re) at hre
  simpa only [Function.comp_apply, Complex.ofReal_re] using hre

/-- The velocity Sobolev representative is square integrable. -/
theorem AMUXY.JFA.RepresentsVelocitySobolevTwo.memLp {u : VelocitySobolevTwo} {g : V → ℝ}
    (hu : RepresentsVelocitySobolevTwo u g) (hg : Measurable g) : MemLp g 2 volume := by
  have hm := (Lp.memLp (ι₂ ↑u)).ae_eq hu
  have he : eLpNorm (fun v => (g v : ℂ)) 2 volume = eLpNorm g 2 volume :=
    eLpNorm_congr_enorm_ae (Eventually.of_forall fun v => by
      rw [← ofReal_norm, Complex.norm_real, ofReal_norm])
  exact ⟨hg.aestronglyMeasurable, he ▸ hm.eLpNorm_lt_top⟩

/-- Collision energy on the full two-derivative velocity domain in the soft range:
`|||g|||² ≤ C ‖u‖²_{H²}` for every measurable representative `g` of `u`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_energy_le_sobolevTwo
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g → ∀ u : VelocitySobolevTwo,
      RepresentsVelocitySobolevTwo u g → E(K,g) ≤ C * ‖u‖ₑ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := hK.exists_schwartz_energy_le_besselTwo hβ
  refine ⟨C, hC, fun {g} hg u hu => ?_⟩
  obtain ⟨G, hG, hGpt⟩ := exists_velocitySobolevTwo_core hu
  have hlim := ENNReal.Tendsto.const_mul
    ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp hG.enorm) (a := C) (Or.inr hC)
  refine (nonIsotropicEnergy_le_liminf K hg (fun n => (G n).continuous.measurable) hGpt).trans ?_
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => by
    simpa only [Function.comp_apply, enorm_velocitySobolevTwo_ofSchwartz] using hc (G n))

/-- Convergence in velocity Sobolev norm also gives convergence in ordinary
square norm for the chosen representatives. -/
theorem AMUXY.JFA.RepresentsVelocitySobolevTwo.tendsto_eLpNorm_sub {α : Type*} {l : Filter α}
    {u : VelocitySobolevTwo} {g : V → ℝ} {U : α → VelocitySobolevTwo} {G : α → V → ℝ}
    (hu : RepresentsVelocitySobolevTwo u g) (hU : ∀ n, RepresentsVelocitySobolevTwo (U n) (G n))
    (hlim : Tendsto U l (𝓝 u)) :
    Tendsto (fun n => eLpNorm (G n - g) 2 volume) l (𝓝 0) := by
  have hcon : Continuous (fun u : VelocitySobolevTwo => ι₂ ↑u) :=
    (ι₂).continuous.comp continuous_subtype_val
  have hLp := hcon.continuousAt.tendsto.comp hlim
  have hLp' := (hLp.sub (tendsto_const_nhds (x := ι₂ ↑u))).enorm
  rw [sub_self, enorm_zero] at hLp'
  refine hLp'.congr fun n => ?_
  change ‖ι₂ ↑(U n) - ι₂ ↑u‖ₑ = _
  rw [← map_sub, Lp.enorm_def]
  exact eLpNorm_congr_enorm_ae (((hU n).sub hu).mono fun v hv => by
    change ‖ι₂ ↑(U n - u) v‖ₑ = ‖(G n - g) v‖ₑ
    rw [hv, ← ofReal_norm, Complex.norm_real, ofReal_norm])

/-- A two-derivative Schwartz approximation is also an energy approximation: convergence in `H²`
gives convergence in `L²` and in the non-isotropic norm (soft range). -/
theorem NonCutoff.IsPowerLawNonCutoff.energyApproximation_of_sobolevTwo
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0) {g : V → ℝ} (hg : Measurable g)
    {u : VelocitySobolevTwo} (hu : RepresentsVelocitySobolevTwo u g)
    {G : ℕ → S} (hG : Tendsto (fun n => Φ (G n)) atTop (𝓝 u)) :
    IsSchwartzEnergyApproximation K g G := by
  obtain ⟨C, hC, hc⟩ := hK.exists_energy_le_sobolevTwo hβ
  have hGrep (n : ℕ) := representsVelocitySobolevTwo_ofSchwartz (G n)
  have he (n : ℕ) := hc (G n).continuous.measurable _ (hGrep n)
  refine ⟨fun n => ne_top_of_le_ne_top (by finiteness) (he n), ?_,
    fun _ => hu.tendsto_eLpNorm_sub hGrep hG⟩
  have ht := (hG.sub (tendsto_const_nhds (x := u))).enorm
  rw [sub_self, enorm_zero] at ht
  have ht' := ENNReal.Tendsto.const_mul ht (a := C ^ (1 / 2 : ℝ)) (Or.inr (by finiteness))
  rw [mul_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ => bot_le) ?_
  intro n
  have hh := ENNReal.rpow_le_rpow
    (hc ((G n).continuous.measurable.sub hg) _ ((hGrep n).sub hu)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [Function.comp_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, Nat.cast_ofNat] using hh

/-- Schwartz approximation in both the ordinary and collision norms, with
pointwise convergence along the same sequence. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_velocityGraph_core
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {f : V → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 volume)
    (hfE : E(K,f) ≠ ⊤) :
    ∃ F : ℕ → S, IsSchwartzEnergyApproximation K f F ∧
      (∀ᵐ v ∂(volume : Measure V), Tendsto (fun n => F n v) atTop (𝓝 (f v))) := by
  obtain ⟨F, hF⟩ := hK.exists_energy_approximation hf hfE
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun n => (F n).continuous.aestronglyMeasurable) hf₂.1 (hF.lp_tendsto hf₂)
  obtain ⟨j, hj, hj'⟩ := hm.exists_seq_tendsto_ae
  exact ⟨F ∘ j, ⟨fun n => hF.finite_energy (j n), hF.energy_tendsto.comp hj.tendsto_atTop,
    fun hp => (hF.lp_tendsto hp).comp hj.tendsto_atTop⟩, hj'⟩

/-- Along an energy approximation, `‖F n‖²_{L²} + |||F n|||²` converges to the same quantity for
`f`. -/
private theorem AMUXY.JFA.tendsto_velocityGraph_squares {K : CollisionKernel 3} {f : V → ℝ}
    {F : ℕ → S} (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hfE : E(K,f) ≠ ⊤)
    (hF : IsSchwartzEnergyApproximation K f F) :
    Tendsto (fun n => L(F n) + E(K,F n)) atTop (𝓝 (L(f) + E(K,f))) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hfLp := tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (fun n => (F n).continuous.aestronglyMeasurable) hf₂ (hF.lp_tendsto hf₂)
  have hLp := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp hfLp
  have hJ := (tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub K
    (fun n => (F n).continuous.measurable) hf hF.finite_energy hfE
    hF.energy_tendsto).ennrpow_const 2
  simp only [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hJ
  simp only [weightedVelocityEnergy_eq_eLpNorm_sq, zero_div, Real.rpow_zero, one_mul]
  exact hLp.add hJ

/-- The local input-square estimate on the soft evolution's velocity domains:
`E(f, g) ≤ C (‖f‖²_{L²} + |||f|||²) ‖u‖²_{H²}` for `f ∈ L²` with `|||f||| < ∞` and `g` representing
`u ∈ H²`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_localInputEnergy_le_graph_sobolevTwo
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : γ + 2 * s ≤ 0)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      MemLp f 2 volume → E(K,f) ≠ ⊤ → ∀ u : VelocitySobolevTwo,
      RepresentsVelocitySobolevTwo u g → gaussianWeightedInputEnergy K 1 f g ≤
        C * (L(f) + E(K,f)) * ‖u‖ₑ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := hK.exists_localInputEnergy_le_graph_besselTwo hβ hk hkin
  refine ⟨C, hC, fun {f g} hf hg hf₂ hfE u hu => ?_⟩
  obtain ⟨F, hF, hFpt⟩ := hK.exists_velocityGraph_core hf hf₂ hfE
  obtain ⟨G, hG, hGpt⟩ := exists_velocitySobolevTwo_core hu
  have hF' := tendsto_velocityGraph_squares hf hf₂ hfE hF
  have hf₀ : L(f) ≠ ⊤ := by
    simp only [weightedVelocityEnergy_eq_eLpNorm_sq, zero_div, Real.rpow_zero, one_mul]
    exact ENNReal.pow_ne_top hf₂.eLpNorm_ne_top
  have hG' := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp hG.enorm
  have ht := ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hF' (Or.inr hC))
    (Or.inr (by finiteness)) hG'
    (Or.inr (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨hf₀, hfE⟩)))
  refine (gaussianWeightedInputEnergy_le_liminf hk hK.measurable_angular hf hg
    (fun n => (F n).continuous.measurable) (fun n => (G n).continuous.measurable)
    hFpt hGpt).trans ?_
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => by
    simp only [Function.comp_apply, enorm_velocitySobolevTwo_ofSchwartz]
    exact hc (F n) (G n))

end KineticTheory.Boltzmann
