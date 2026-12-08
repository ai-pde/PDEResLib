import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightAllocation.WeightedSpatialEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.WeightedPhaseTermBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.DissipationDensity

/-! # Compact smooth fields in the weighted mixed-derivative graph

The weighted energy space of Proposition 4.6 in [AMUXY12] is realized as the graph
`MixedDerivativeGraph K N ρ ℓ`, whose component of index `(α, β)` is `∂^α_β u` with velocity weight
`⟨v⟩^{ρ(ℓ - |β|)}`. This file shows that every smooth compactly supported `f` defines an element of
this graph whose components are its classical derivatives, and transfers the graph bounds to the
classical weighted derivatives `⟨v⟩^p ∂^a f` for every reduced weight `p ≤ ρ(ℓ - |β|)`.

## Main results

* `IsPowerLawNonCutoff.exists_mixedDerivativeGraph_of_smooth`: the graph element of `f`.
* `AMUXY.JFA.enorm_phaseBracketMul_smoothPhaseDerivatives_le`: `‖⟨v⟩^p ∂^a f‖_{L²} ≤ ‖u‖`.
* `IsPowerLawNonCutoff.exists_smoothWeightedDissipation_le`:
  `∫ |||⟨v⟩^p ∂^a f(x, ·)|||² dx ≤ C D(u)`, with `D` the graph dissipation.
* `IsPowerLawNonCutoff.exists_smoothWeightedSlice_le`: in the soft range and with two spare spatial
  derivatives, the slice norms of `⟨v⟩^p ∂^a f` are bounded uniformly in `x`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => ContinuousWeight.bracketRpow V
local notation "N" => velocityL2Profile
local notation "J" => velocityDissipationProfile

/-- On the dense core the physical derivatives give exactly the
components of the weighted Hilbert graph: there is `u` in the graph represented by `f` whose
weighted component at index `a` and weight `p` is `⟨v⟩^p ∂^a f` almost everywhere. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_mixedDerivativeGraph_of_smooth
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (N₀ : ℕ) (ρ ℓ : ℝ) {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ u : MixedDerivativeGraph K N₀ ρ ℓ,
      u.toEnergy.representative =ᵐ[volume] f ∧
      ∀ a : Ix (derivativeOrders N₀ N₀), ∀ p : ℝ,
        mixedWeightedComponent u.toEnergy a.val p =ᵐ[volume]
          phaseBracketMul p (smoothPhaseDerivatives f a.val) := by
  let weight := W ∘ fun a => ρ * polynomialWeightExponent ℓ a
  let D := smoothPhaseDerivatives f
  have hm (a : A) : Measurable (D a) := (contDiff_smoothPhaseDerivatives hf a).continuous.measurable
  have hfin (a : A) : phaseComponentNorm K (fun z => weight a z.2 * D a z) ≠ ⊤ := by
    let q := ρ * polynomialWeightExponent ℓ a
    have hS := contDiff_phaseBracketMul q (contDiff_smoothPhaseDerivatives hf a)
    have hC := hasCompactSupport_phaseBracketMul q (hasCompactSupport_smoothPhaseDerivatives hc a)
    have h₂ := hS.continuous.memLp_of_hasCompactSupport hC (p := 2)
      (μ := (volume : Measure Phase))
    have hD := (hK.exists_smoothSliceEnergy_le (hS.of_le (by simp)) hC).1
    change phaseComponentNorm K (phaseBracketMul q (D a)) ≠ ⊤
    exact (phaseComponentNorm_ne_top hS.continuous.measurable).2 ⟨h₂, hD⟩
  obtain ⟨u, hu, h⟩ := exists_dissipation_representative (wt := weight)
    (smoothPhaseDerivatives_hasWeakDerivatives (I := derivativeOrders N₀ N₀) hf)
    (fun a _ => hm a) (fun a _ => hfin a)
  refine ⟨u, by simpa only [smoothPhaseDerivatives_zero] using hu, fun a p => ?_⟩
  rw [mixedWeightedComponent_eq_mul]
  filter_upwards [h a] with z hz
  rw [hz]
  change bracket z.2 ^ (p - ρ * polynomialWeightExponent ℓ a.val) *
    (bracket z.2 ^ (ρ * polynomialWeightExponent ℓ a.val) * D a.val z) =
      bracket z.2 ^ p * D a.val z
  rw [← mul_assoc, ← Real.rpow_add (bracket_pos _), sub_add_cancel]

/-- Ordinary velocity slice norms are invariant under a.e. equality of
their phase fields. -/
theorem AMUXY.JFA.velocityL2Profile_congr_ae {f g : Phase → ℝ} (h : f =ᵐ[volume] g) :
    N f =ᵐ[(volume : Measure V)] N g := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact eLpNorm_congr_ae hx

/-- Collision velocity slice norms are invariant under a.e. equality. -/
theorem AMUXY.JFA.velocityDissipationProfile_congr_ae (K : CollisionKernel 3) {f g : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g) (h : f =ᵐ[volume] g) :
    J K f =ᵐ[(volume : Measure V)] J K g := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure; infer_instance
  filter_upwards [Measure.ae_ae_of_ae_prod (phaseCollisionVector_congr_ae K h)] with x hx
  unfold velocityDissipationProfile
  rw [sliceEnergy_eq_lintegral_collisionVector K hf, sliceEnergy_eq_lintegral_collisionVector K hg,
    lintegral_congr_ae (hx.mono fun _ hy => congrArg (fun r => ‖r‖ₑ ^ 2) hy)]

/-- The weighted derivative of a compact field has the ordinary energy
bound of its admissible Hilbert graph component: `‖⟨v⟩^p ∂^a f‖_{L²} ≤ ‖u‖` for
`p ≤ ρ(ℓ - |β|)`. -/
theorem AMUXY.JFA.enorm_phaseBracketMul_smoothPhaseDerivatives_le {K : CollisionKernel 3}
    {N₀ : ℕ} {ρ ℓ p : ℝ} (u : MixedDerivativeGraph K N₀ ρ ℓ) (f : Phase → ℝ)
    (a : Ix (derivativeOrders N₀ N₀))
    (h : mixedWeightedComponent u.toEnergy a.val p =ᵐ[volume]
      phaseBracketMul p (smoothPhaseDerivatives f a.val))
    (hp : p ≤ ρ * polynomialWeightExponent ℓ a.val) :
    eLpNorm (phaseBracketMul p (smoothPhaseDerivatives f a.val)) 2 volume ≤ ‖u.toEnergy‖ₑ := by
  rw [← eLpNorm_congr_ae h]
  exact (mixedWeightedComponent_memLp_le u.toEnergy a hp).2.2

/-- Lowering the weight of a classical derivative preserves its
collision norm, with the corresponding bound from the mixed graph:
`∫ |||⟨v⟩^p ∂^a f(x, ·)|||² dx ≤ C D(u)`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_smoothWeightedDissipation_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N₀ : ℕ} {ρ ℓ p : ℝ} (a : Ix (derivativeOrders N₀ N₀))
    (hp : p ≤ ρ * polynomialWeightExponent ℓ a.val) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : MixedDerivativeGraph K N₀ ρ ℓ) {f : Phase → ℝ},
      ContDiff ℝ ∞ f →
      mixedWeightedComponent u.toEnergy a.val p =ᵐ[volume]
        phaseBracketMul p (smoothPhaseDerivatives f a.val) →
      sliceDissipation K (phaseBracketMul p (smoothPhaseDerivatives f a.val)) ≤
        C * phaseDissipation K u.toEnergy := by
  obtain ⟨C, hC, h⟩ := hK.exists_mixedWeightedComponent_dissipation_le a hp
  refine ⟨C, hC, fun u {f} hf he => ?_⟩
  have h₁ := (mixedWeightedComponent_memLp_le u.toEnergy a hp).1
  have h₂ := (contDiff_phaseBracketMul p (contDiff_smoothPhaseDerivatives hf
    a.val)).continuous.measurable
  rw [sliceDissipation_eq_eLpNorm_sq K h₂, ← eLpNorm_congr_ae (phaseCollisionVector_congr_ae K he),
    ← sliceDissipation_eq_eLpNorm_sq K h₁]
  exact h u

/-- A reduced-weight derivative on the smooth graph inherits the
spatial supremum of the ordinary and collision slice norms: for `|a| + 2 ≤ N`, almost every `x`
has `‖⟨v⟩^p ∂^a f(x, ·)‖_{L²_v} ≤ C ‖u‖` and `|||⟨v⟩^p ∂^a f(x, ·)||| ≤ C D(u)^{1/2}`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_smoothWeightedSlice_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {N₀ : ℕ} {ρ ℓ p : ℝ} {a : A}
    (ha : (∑ i, a i) + 2 ≤ N₀) (hp : p ≤ ρ * polynomialWeightExponent ℓ a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : MixedDerivativeGraph K N₀ ρ ℓ) {f : Phase → ℝ},
      mixedWeightedComponent u.toEnergy a p =ᵐ[volume] phaseBracketMul p (smoothPhaseDerivatives f
        a) →
      ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ᵐ x ∂(volume : Measure V),
        N (phaseBracketMul p (smoothPhaseDerivatives f a)) x ≤ C * ‖u.toEnergy‖ₑ ∧
        J K (phaseBracketMul p (smoothPhaseDerivatives f a)) x ≤
          C * phaseDissipation K u.toEnergy ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := hK.exists_mixedWeightedComponent_slice_le hsoft ha hp
  refine ⟨C, hC, fun u {f} he hf hc => ?_⟩
  let F := phaseBracketMul p (smoothPhaseDerivatives f a)
  let G := mixedWeightedComponent u.toEnergy a p
  have hF : ContDiff ℝ ∞ F := contDiff_phaseBracketMul p (contDiff_smoothPhaseDerivatives hf a)
  have hFc : HasCompactSupport F := hasCompactSupport_phaseBracketMul p
    (hasCompactSupport_smoothPhaseDerivatives hc a)
  have hm := hF.continuous.measurable
  have h₂ := hF.continuous.memLp_of_hasCompactSupport hFc (p := 2)
    (μ := (volume : Measure Phase))
  have hD := (hK.exists_smoothSliceEnergy_le (hF.of_le (by simp)) hFc).1
  have hGm : Measurable G := by
    by_cases ha' : a ∈ (derivativeOrders N₀ N₀).indices
    · exact (mixedWeightedComponent_memLp_le u.toEnergy ⟨a, ha'⟩ hp).1
    · unfold G mixedWeightedComponent phaseComponentRepresentative
      rw [dif_neg ha']
      simp
  have hG₂ := h₂.ae_eq he.symm
  have hGD : sliceDissipation K G ≠ ⊤ := by
    rw [sliceDissipation_eq_eLpNorm_sq K hGm,
      eLpNorm_congr_ae (phaseCollisionVector_congr_ae K he),
      ← sliceDissipation_eq_eLpNorm_sq K hm]
    exact hD
  filter_upwards [h u, ae_velocityL2Profile_eq_graph hGm hG₂ hGD,
    ae_velocityDissipationProfile_eq_graph hGm hG₂ hGD, velocityL2Profile_congr_ae he,
    velocityDissipationProfile_congr_ae K hGm hm he] with x hx hL hJ hL' hJ'
  rw [← hL', ← hJ', hL, hJ]
  exact hx

end KineticTheory.Boltzmann
