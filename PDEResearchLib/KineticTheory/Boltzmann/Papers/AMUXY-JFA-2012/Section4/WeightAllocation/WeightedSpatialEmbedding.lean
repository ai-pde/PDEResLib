import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightAllocation.WeightedSpatialComponents

/-! # The mixed derivative graph supplies the spatial slice embeddings

In the proof of Proposition 4.6 of [AMUXY12] the factor carrying few derivatives is estimated in
`L^∞` in `x`, through the Sobolev embedding `H²(ℝ³_x) ⊂ L^∞` and Lemma 4.2. On the mixed
derivative graph this needs two further spatial derivatives of the same component; adding spatial
derivatives does not change the velocity order `|β|`, hence not the weight `⟨v⟩^{ρ(ℓ-|β|)}`. This
file verifies this and applies the spatial embeddings of `Spaces/Embeddings` to the weighted
components.

## Main results

* `IsPowerLawNonCutoff.exists_mixedWeightedComponent_slice_le`: for `|a| + 2 ≤ N` and
  `p ≤ ρ(ℓ - |β|)`, almost every `x` has `‖⟨v⟩^p ∂^a u(x, ·)‖_{L²_v} ≤ C ‖u‖` and
  `|||⟨v⟩^p ∂^a u(x, ·)||| ≤ C D(u)^{1/2}`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "Idx" => PhaseMultiIndex 3 3
local notation "I" => PhaseDerivativeIndex
local notation "W" => ContinuousWeight.bracketRpow V

/-- The velocity order is additive. -/
private theorem AMUXY.JFA.velocityOrder_add_component (a b : Idx) :
    velocityOrder (a + b) = velocityOrder a + velocityOrder b := by
  simp only [velocityOrder, Pi.add_apply, Finset.sum_add_distrib]

/-- Adding at most two spatial derivatives to an index of order at most `N - 2` stays in the
graph indices. -/
private theorem AMUXY.JFA.mixedShift_mem {N : ℕ} {a : Idx}
    (ha : (∑ i, a i) + 2 ≤ N) {b : Idx} (hb : b ∈ (derivativeOrders 2 0).indices) :
    a + b ∈ (derivativeOrders N N).indices := by
  change (∑ i, b i) ≤ 2 ∧ velocityOrder b ≤ 0 at hb
  have hva : velocityOrder a ≤ ∑ i, a i := by
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_left _ _
  change (∑ i, (a + b) i) ≤ N ∧ velocityOrder (a + b) ≤ N
  rw [velocityOrder_add_component]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  omega

/-- Spatial derivatives do not change the weight exponent `ℓ - |β|`. -/
private theorem AMUXY.JFA.polynomialWeightExponent_mixedShift (ℓ : ℝ) (a : Idx) {b : Idx}
    (hb : b ∈ (derivativeOrders 2 0).indices) :
    polynomialWeightExponent ℓ (a + b) = polynomialWeightExponent ℓ a := by
  have h : velocityOrder b = 0 := Nat.eq_zero_of_le_zero hb.2
  simp only [polynomialWeightExponent, velocityOrder_add_component, h, add_zero]

/-- The components `b ↦ ⟨v⟩^p ∂^{a + b} u`, `b` spatial of order at most two, form a family of
weak spatial derivatives of `⟨v⟩^p ∂^a u`. -/
private theorem AMUXY.JFA.mixedShift_hasWeakDerivatives {N : ℕ} {ρ ℓ p : ℝ} {a : Idx}
    (ha : (∑ i, a i) + 2 ≤ N)
    (u : PhaseSobolevSpace (derivativeOrders N N)
      (W ∘ fun a => ρ * polynomialWeightExponent ℓ a)) :
    HasPhaseWeakDerivatives (derivativeOrders 2 0)
      (fun b => mixedWeightedComponent u (a + b) p) := by
  have hu := (mem_phaseSobolevGraph_iff _ u.components).1 u.ofGraph.property
  intro b i hb
  have hab := mixedShift_mem ha hb
  rw [← add_assoc] at hab
  let U := phaseComponentRepresentative (W ∘ fun a => ρ * polynomialWeightExponent ℓ a) u.components
  let q (z : Phase) := bracket z.2 ^ p
  have hq : ContDiff ℝ ∞ q := (contDiff_bracket_rpow p).comp contDiff_snd
  let e := phaseDirection i
  have hsp : e.2 = 0 := by
    rcases i with i | i
    · rfl
    · have horder : (b + Pi.single (.inr i) 1 : Idx) (.inr i) ≤
          velocityOrder (b + Pi.single (.inr i) 1 : Idx) :=
        Finset.single_le_sum (f := fun j : Fin 3 => (b + Pi.single (.inr i) 1 : Idx) (.inr j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have he := hb.2
      rw [Pi.add_apply, Pi.single_eq_same] at horder
      omega
  have hderiv (z : Phase) : fderiv ℝ q z e = 0 := by
    let S : Phase →L[ℝ] V := ContinuousLinearMap.snd ℝ V V
    change fderiv ℝ ((fun v : V => bracket v ^ p) ∘ S) z e = 0
    rw [fderiv_comp z ((contDiff_bracket_rpow p).differentiable (by simp) _)
      S.differentiableAt, S.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (fun v : V => bracket v ^ p) (S z) e.2 = 0
    rw [hsp, map_zero]
  have h := (hu (a + b) i hab).contDiff_smul hq
  change ∀ z : Phase, fderiv ℝ q z (phaseDirection i) = 0 at hderiv
  change HasWeakLineDeriv volume ⊤ (fun z => q z * U (a + b) z) (phaseDirection i)
    (fun z => q z * U (a + (b + Pi.single i 1)) z)
  simpa only [add_assoc, smul_eq_mul, hderiv, zero_mul, add_zero, U] using h

/-- The scalar and non-isotropic spatial embeddings at a fixed reduced
weight. Two further x derivatives suffice, with the velocity order unchanged. The constant does
not depend on the graph element `u`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_mixedWeightedComponent_slice_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {N : ℕ} {ρ ℓ p : ℝ} {a : Idx} (ha : (∑ i, a i) + 2 ≤ N)
    (hp : p ≤ ρ * polynomialWeightExponent ℓ a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : MixedDerivativeGraph K N ρ ℓ,
      ∀ᵐ x ∂(volume : Measure V),
        velocitySliceL2 K (mixedWeightedComponent u.toEnergy a p) x ≤ C * ‖u.toEnergy‖ₑ ∧
        velocitySliceDissipation K (mixedWeightedComponent u.toEnergy a p) x ≤
          C * phaseDissipation K u.toEnergy ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA, hA'⟩ := exists_velocityL2_slice_le_spatialPartials
  obtain ⟨B, hB, hB'⟩ := hK.exists_sliceEnergy_le_of_weakDerivatives hsoft
  let shift (b : I (derivativeOrders 2 0)) : I (derivativeOrders N N) :=
    ⟨a + b.val, mixedShift_mem ha b.property⟩
  have hp' (b : I (derivativeOrders 2 0)) : p ≤ ρ * polynomialWeightExponent ℓ (shift b).val := by
    rw [show (shift b).val = a + b.val from rfl, polynomialWeightExponent_mixedShift ℓ a b.property]
    exact hp
  choose C hC hC' using fun (b : I (derivativeOrders 2 0)) =>
    hK.exists_mixedWeightedComponent_dissipation_le (shift b) (hp' b)
  let card : ℝ≥0∞ := (Fintype.card (I (derivativeOrders 2 0)) : ℕ)
  let D := (A * card) ^ (1 / 2 : ℝ) + (B * ∑ b, C b) ^ (1 / 2 : ℝ)
  have hAcard : A * card ≠ ⊤ := ENNReal.mul_ne_top hA (ENNReal.natCast_ne_top _)
  have hBC : B * ∑ b, C b ≠ ⊤ :=
    ENNReal.mul_ne_top hB (ENNReal.sum_ne_top.2 fun b _ => hC b)
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  refine ⟨D, ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg hhalf hAcard, ENNReal.rpow_ne_top_of_nonneg hhalf hBC⟩, fun
      u => ?_⟩
  let F (b : Idx) := mixedWeightedComponent u.toEnergy (a + b) p
  have hF := mixedShift_hasWeakDerivatives (p := p) ha u.toEnergy
  have hLp (b : I (derivativeOrders 2 0)) :=
    mixedWeightedComponent_memLp_le u.toEnergy (shift b) (hp' b)
  have hm (b : Idx) : Measurable (F b) := by
    unfold F mixedWeightedComponent
    apply ((continuous_bracket_rpow _).measurable.comp measurable_snd).mul
    by_cases hb : a + b ∈ (derivativeOrders N N).indices
    · rw [phaseComponentRepresentative_apply _ _ ⟨a + b, hb⟩]
      exact (continuous_inv_phaseWeight (W (ρ * polynomialWeightExponent ℓ (a + b)))).measurable.mul
        (Lp.stronglyMeasurable _).measurable
    · rw [phaseComponentRepresentative, dif_neg hb]
      exact measurable_zero
  have hE (b : I (derivativeOrders 2 0)) : sliceDissipation K (F b.val) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (hC b) u.finite_dissipation) (hC' b u)
  let z : I (derivativeOrders 2 0) := ⟨0, (derivativeOrders 2 0).zero_mem⟩
  filter_upwards [hA' hF hm (fun b => (hLp b).2.1),
    hB' hF (fun b _ => hm b) (fun b hb => hE ⟨b, hb⟩),
    ae_velocitySliceL2_sq (hm 0) (hLp z).2.1 (hE z),
    ae_velocitySliceDissipation_sq (hm 0) (hLp z).2.1 (hE z)] with x hx hy hL hD
  have hsumL : (∑ b : I (derivativeOrders 2 0), eLpNorm (F b.val) 2 volume ^ 2) ≤
      card * ‖u.toEnergy‖ₑ ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card] using
      Finset.sum_le_sum (s := Finset.univ) fun b _ => pow_le_pow_left' (hLp b).2.2 2
  have hsumD : (∑ b : I (derivativeOrders 2 0), sliceDissipation K (F b.val)) ≤
      (∑ b, C b) * phaseDissipation K u.toEnergy := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ => hC' b u
  have root (u v : ℝ≥0∞) (h : u ^ 2 ≤ v) : u ≤ v ^ (1 / 2 : ℝ) := by
    have hh := ENNReal.rpow_le_rpow h hhalf
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hh
    norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hh
    exact hh
  have hx' := root _ _ (hL.le.trans (hx.trans (mul_le_mul' le_rfl hsumL)))
  have hy' := root _ _ (hD.le.trans (hy.trans (mul_le_mul' le_rfl hsumD)))
  rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hhalf] at hx' hy'
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hx'
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hx'
  have he : F 0 = mixedWeightedComponent u.toEnergy a p := by simp only [F, add_zero]
  rw [← he]
  exact ⟨hx'.trans (mul_le_mul_left le_self_add _), hy'.trans (mul_le_mul_left le_add_self _)⟩

end KineticTheory.Boltzmann
