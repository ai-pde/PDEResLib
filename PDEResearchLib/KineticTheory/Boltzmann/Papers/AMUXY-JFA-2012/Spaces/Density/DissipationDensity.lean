import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.DissipationSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.DerivativeCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.Mollification

/-! # A compact smooth core for the JFA dissipation spaces

The energy-dissipation spaces `W` of [AMUXY12] (energy space elements `g` with finite dissipation
`∑ ∫ |||⟨v⟩^{p(a)} ∂^a g(x, ·)|||² dx`) are used as solution spaces in Sections 5–7. This file
proves
that smooth compactly supported functions are dense in `W` in the soft range, for antitone weights,
and specializes the result to the three families of spaces of the paper. The proof truncates with
the expanding cutoff (`DerivativeCutoff`), then mollifies the compactly supported truncation
(`Mollification`), each step converging componentwise in the component norm.

## Main definitions

* `smoothDissipationCore K I wt`: the elements of `W` represented by smooth compactly supported
  functions.

## Main results

* `exists_dissipation_representative`: a weak derivative family with finite component norms
  defines an element of `W`.
* `IsPowerLawNonCutoff.dense_smooth_dissipationSpace`: density for antitone polynomial weights.
* `IsPowerLawNonCutoff.dense_spatialDissipationCore`, `…dense_polynomialDissipationCore`,
  `…dense_modifiedDissipationCore`: the three cases of the paper.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Multi-indices with three position coordinates and three velocity coordinates. -/
local notation "A" => PhaseMultiIndex 3 3

/-- A weak derivative family of finite component norms defines a dissipation-space element. -/
theorem exists_dissipation_representative {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3} {D : A → Phase → ℝ}
    (hD : HasPhaseWeakDerivatives I D) (hm : ∀ a ∈ I.indices, Measurable (D a))
    (hfin : ∀ a ∈ I.indices, phaseComponentNorm K (fun z => wt a z.2 * D a z) ≠ ⊤) :
    ∃ u : PhaseDissipationSpace K I wt,
      u.toEnergy.representative =ᵐ[volume] D 0 ∧
        ∀ a : PhaseDerivativeIndex I,
          ⇑(u.toEnergy.components a) =ᵐ[volume] fun z => wt a.val z.2 * D a.val z := by
  have hm' (a : A) (ha : a ∈ I.indices) :
      Measurable (fun z : Phase => wt a z.2 * D a z) :=
    ((wt a).continuous_of_top.measurable.comp measurable_snd).mul (hm a ha)
  have hLp (a : A) (ha : a ∈ I.indices) :=
    ((phaseComponentNorm_ne_top (hm' a ha)).mp (hfin a ha)).1
  obtain ⟨v, hv⟩ := MemPhaseSobolev.exists_representative (weight := wt)
    (I := I) (f := D 0) ⟨D, rfl, hD, fun a ha => hLp a ha⟩
  have hV := (mem_phaseSobolevGraph_iff wt v.components).mp v.ofGraph.property
  have hW (a : PhaseDerivativeIndex I) :
      ⇑(v.components a) =ᵐ[volume] fun z => wt a.val z.2 * D a.val z := by
    filter_upwards [hV.ae_eq hD hv a.val a.property] with z hz
    rw [← phaseWeight_mul_componentRepresentative wt v.components a z, hz]
  have hDiss : phaseDissipation K v ≠ ⊤ := by
    apply (phaseDissipation_ne_top_iff K v).2
    intro a
    have hf := ((phaseComponentNorm_ne_top (hm' a.val a.property)).mp (hfin a.val a.property)).2
    exact ((memLp_phaseCollisionVector_iff K (hm' a.val a.property)).mpr hf).ae_eq
      (phaseCollisionVector_congr_ae K (hW a).symm)
  obtain ⟨u, hu⟩ := PhaseDissipationSpace.exists_toEnergy_eq v hDiss
  exact ⟨u, hu ▸ hv, fun a => hu ▸ hW a⟩

/-- Componentwise bounds by `δ` in the component norm bound the norm of the difference in `W` by
`2 (#I + 1) δ`. -/
private theorem norm_sub_le_of_componentNorm_le {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    (u v : PhaseDissipationSpace K I wt) {f : PhaseDerivativeIndex I → Phase → ℝ}
    (he : ∀ a, ⇑((v - u).toEnergy.components a) =ᵐ[volume] f a)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ a, phaseComponentNorm K (f a) ≤ ENNReal.ofReal δ) :
    ‖v - u‖ ≤ 2 * ((Fintype.card (PhaseDerivativeIndex I) : ℝ) + 1) * δ := by
  let w := v - u
  let μ := phaseCollisionMeasure K
  have hH (a : PhaseDerivativeIndex I) : ‖w.toEnergy.components a‖ ≤ δ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (he a)]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_self_add.trans (h a))).trans ?_
    rw [ENNReal.toReal_ofReal hδ]
  have hD (a : PhaseDerivativeIndex I) : ‖w.coordinates.snd a‖ ≤ δ := by
    have hh : ⇑(w.coordinates.snd a) =ᵐ[μ] phaseCollisionVector (f a) :=
      (w.ofGraph.property a).trans (phaseCollisionVector_congr_ae K (he a))
    rw [Lp.norm_def, eLpNorm_congr_ae hh]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_add_self.trans (h a))).trans ?_
    rw [ENNReal.toReal_ofReal hδ]
  let N : ℝ := Fintype.card (PhaseDerivativeIndex I)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hsq : ‖w‖ ^ 2 ≤ N * δ ^ 2 + N * δ ^ 2 := by
    change ‖w.coordinates‖ ^ 2 ≤ _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖w.toEnergy‖ ^ 2 + ‖w.coordinates.snd‖ ^ 2 ≤ _
    rw [PhaseSobolevSpace.norm_sq, PiLp.norm_sq_eq_of_L2]
    apply add_le_add
    · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N] using
        (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
          pow_le_pow_left₀ (norm_nonneg _) (hH a) 2)
    · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N] using
        (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
          pow_le_pow_left₀ (norm_nonneg _) (hD a) 2)
  have hconst : N * δ ^ 2 + N * δ ^ 2 ≤ (2 * (N + 1) * δ) ^ 2 := by
    have hh : 0 ≤ 4 * (N + 1) ^ 2 - 2 * N := by nlinarith [sq_nonneg N]
    nlinarith only [mul_nonneg hh (sq_nonneg δ)]
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) (hsq.trans hconst)

/-- Dissipation-space elements represented by smooth, compactly supported fields. -/
def smoothDissipationCore (K : CollisionKernel 3) (I : PhaseDerivativeSet 3 3)
    (wt : PhaseWeight 3 3) : Set (PhaseDissipationSpace K I wt) :=
  {u | ∃ f : Phase → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    u.toEnergy.representative =ᵐ[volume] f}

/-- Adding a finite-energy weighted increment preserves finiteness of the component norm. -/
private theorem weighted_phaseComponentNorm_ne_top_of_sub {K : CollisionKernel 3}
    (p : ℝ) {f g : Phase → ℝ}
    (hsub : Measurable (fun z : Phase => bracket z.2 ^ p * (g z - f z)))
    (hf : Measurable (fun z : Phase => bracket z.2 ^ p * f z))
    (hsubFin : phaseComponentNorm K (fun z : Phase => bracket z.2 ^ p * (g z - f z)) ≠ ⊤)
    (hfFin : phaseComponentNorm K (fun z : Phase => bracket z.2 ^ p * f z) ≠ ⊤) :
    phaseComponentNorm K (fun z : Phase => bracket z.2 ^ p * g z) ≠ ⊤ := by
  have hsum : (fun z : Phase => bracket z.2 ^ p * (g z - f z)) +
      (fun z : Phase => bracket z.2 ^ p * f z) = fun z : Phase => bracket z.2 ^ p * g z := by
    funext z
    simp only [Pi.add_apply]
    ring
  rw [← hsum]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hsubFin, hfFin⟩)
    (phaseComponentNorm_add_le hsub hf)

/-- The smooth compactly supported fields are dense in the intersection of
energy and non-isotropic dissipation for decreasing polynomial exponents. The approximations are
`mollify(χ_n g)`: first the expanding cutoff, then the phase mollifier. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.dense_smooth_dissipationSpace
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (I : PhaseDerivativeSet 3 3) {p : A → ℝ} (hp : Antitone p) :
    Dense (smoothDissipationCore K I (ContinuousWeight.bracketRpow (Vel 3) ∘ p)) := by
  -- Approximate first by a compactly supported truncation, then by its mollifications.
  classical
  let wt := ContinuousWeight.bracketRpow (Vel 3) ∘ p
  intro u
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε / (8 * ((Fintype.card (PhaseDerivativeIndex I) : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  let D := phaseComponentRepresentative wt u.toEnergy.components
  have hDW := (mem_phaseSobolevGraph_iff wt u.toEnergy.components).mp u.toEnergy.ofGraph.property
  have hm (a : A) : Measurable (D a) := by
    by_cases ha : a ∈ I.indices
    · simp only [D, phaseComponentRepresentative, dif_pos ha]
      exact (continuous_inv_phaseWeight (wt a)).measurable.mul (Lp.stronglyMeasurable _).measurable
    · simp [D, phaseComponentRepresentative, ha, measurable_zero]
  let w (a : A) (z : Phase) := bracket z.2 ^ p a * D a z
  have hw (a : A) : Measurable (w a) :=
    ((continuous_bracket_rpow (p a)).measurable.comp measurable_snd).mul (hm a)
  have he (a : PhaseDerivativeIndex I) : w a.val = ⇑(u.toEnergy.components a) :=
    funext (phaseWeight_mul_componentRepresentative wt u.toEnergy.components a)
  have hfin (a : A) (ha : a ∈ I.indices) : phaseComponentNorm K (w a) ≠ ⊤ := by
    rw [he ⟨a, ha⟩]
    have hD := (phaseDissipation_ne_top_iff K u.toEnergy).mp u.finite_dissipation ⟨a, ha⟩
    exact (phaseComponentNorm_ne_top (Lp.stronglyMeasurable _).measurable).mpr
      ⟨Lp.memLp _, (memLp_phaseCollisionVector_iff K (Lp.stronglyMeasurable _).measurable).mp hD⟩
  obtain ⟨hWeak, hc, hConv⟩ := hK.cutoff_phaseDerivatives hsoft hp hDW hm hfin
  let G (n : ℕ) := weakPhaseProduct (phaseCutoffDerivatives n) D
  let U (a : A) (n : ℕ) (z : Phase) := bracket z.2 ^ p a * (G n a z - D a z)
  obtain ⟨n, hn⟩ := ((I.finite.eventually_all).mpr fun a ha =>
    (hConv a ha).2.eventually_lt_const hδ').exists
  have hGw (a : A) : Measurable (fun z : Phase => bracket z.2 ^ p a * G n a z) :=
    ((continuous_bracket_rpow (p a)).measurable.comp measurable_snd).mul (hc n a).2
  have hUm (a : A) : Measurable (U a n) := by
    exact ((continuous_bracket_rpow (p a)).measurable.comp measurable_snd).mul
      ((hc n a).2.sub (hm a))
  have hGfin (a : A) (ha : a ∈ I.indices) :
      phaseComponentNorm K (fun z => bracket z.2 ^ p a * G n a z) ≠ ⊤ :=
    weighted_phaseComponentNorm_ne_top_of_sub (p a) (hUm a) (hw a)
      ((hConv a ha).1 n) (hfin a ha)
  have hM a ha := hK.mollifyPhaseComponent_weighted_converges hsoft (hc n a).2
    (hc n a).1 (p a) (hGfin a ha)
  let T (m : ℕ) (a : A) := mollifyPhaseComponent m (G n a)
  let V (a : A) (m : ℕ) (z : Phase) := bracket z.2 ^ p a * (T m a z - G n a z)
  obtain ⟨m, hm₀⟩ := ((I.finite.eventually_all).mpr fun a ha =>
    (hM a ha).2.2.eventually_lt_const hδ').exists
  have hVm (a : A) (ha : a ∈ I.indices) : Measurable (V a m) :=
    ((continuous_bracket_rpow (p a)).measurable.comp measurable_snd).mul
      (((hM a ha).2.1 m).1.continuous.measurable.sub (hc n a).2)
  have hTfin (a : A) (ha : a ∈ I.indices) :
      phaseComponentNorm K (fun z => bracket z.2 ^ p a * T m a z) ≠ ⊤ :=
    weighted_phaseComponentNorm_ne_top_of_sub (p a) (hVm a ha) (hGw a)
      (hm₀ a ha).ne_top (hGfin a ha)
  have hTweak : HasPhaseWeakDerivatives I (T m) := by
    apply mollify_hasPhaseWeakDerivatives (hWeak n) (fun a ha => (hM a ha).1)
    · exact (phaseMollifierBump m).contDiff_normed
    · exact (phaseMollifierBump m).hasCompactSupport_normed
  obtain ⟨v, hv₀, hv⟩ := exists_dissipation_representative (wt := wt) hTweak
    (fun a ha => ((hM a ha).2.1 m).1.continuous.measurable) hTfin
  refine ⟨v, ⟨T m 0, ((hM 0 I.zero_mem).2.1 m).1, ((hM 0 I.zero_mem).2.1 m).2, hv₀⟩, ?_⟩
  have hle (a : PhaseDerivativeIndex I) :
      phaseComponentNorm K (V a.val m + U a.val n) ≤ ENNReal.ofReal (2 * δ) := by
    have hV := (hm₀ a.val a.property).le
    have hU := (hn a.val a.property).le
    rw [two_mul, ENNReal.ofReal_add hδ.le hδ.le]
    exact (phaseComponentNorm_add_le (hVm a.val a.property) (hUm a.val)).trans (add_le_add hV hU)
  have hAE (a : PhaseDerivativeIndex I) :
      ⇑((v - u).toEnergy.components a) =ᵐ[volume] V a.val m + U a.val n := by
    change ⇑(v.toEnergy.components a - u.toEnergy.components a) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_sub (v.toEnergy.components a) (u.toEnergy.components a), hv a]
      with z hz hz'
    rw [hz, Pi.sub_apply, hz', ← he a]
    change bracket z.2 ^ p a.val * T m a.val z - w a.val z = _
    dsimp only [V, U, w, Pi.add_apply]
    ring
  rw [dist_comm, dist_eq_norm]
  refine (norm_sub_le_of_componentNorm_le u v hAE (by positivity) hle).trans_lt ?_
  have hden : (8 * ((Fintype.card (PhaseDerivativeIndex I) : ℝ) + 1)) ≠ 0 := by positivity
  dsimp only [δ]
  field_simp
  linarith

/-- Smooth-core density for the spatial-only energy space. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.dense_spatialDissipationCore
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (N : ℕ) :
    Dense (smoothDissipationCore K (derivativeOrders N 0)
      (fun _ => ContinuousWeight.one ⊤)) := by
  have he : ContinuousWeight.bracketRpow (Vel 3) ∘ (fun _ : A => (0 : ℝ)) =
      (fun _ => ContinuousWeight.one ⊤) := by
    funext a
    change ContinuousWeight.bracketRpow (Vel 3) 0 = ContinuousWeight.one ⊤
    unfold ContinuousWeight.bracketRpow ContinuousWeight.one
    congr
    funext v
    exact Real.rpow_zero _
  rw [← he]
  exact hK.dense_smooth_dissipationSpace hsoft (derivativeOrders N 0) (fun _ _ _ => le_rfl)

/-- Smooth-core density for the ordinary polynomial weights. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.dense_polynomialDissipationCore
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (N : ℕ) (ℓ : ℝ) :
    Dense (smoothDissipationCore K (derivativeOrders N N)
      (ContinuousWeight.bracketRpow (Vel 3) ∘ polynomialWeightExponent ℓ)) := by
  apply hK.dense_smooth_dissipationSpace hsoft
  intro a b hab
  exact sub_le_sub_left (Nat.cast_le.mpr (velocityOrder_mono hab)) ℓ

/-- Smooth-core density for the modified polynomial weights of Theorem 1.5. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.dense_modifiedDissipationCore
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (N : ℕ) (ℓ : ℝ) :
    Dense (smoothDissipationCore K (derivativeOrders N N)
      (ContinuousWeight.bracketRpow (Vel 3) ∘ modifiedWeightExponent s γ ℓ)) := by
  apply hK.dense_smooth_dissipationSpace hsoft
  intro a b hab
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (Nat.cast_le.mpr (velocityOrder_mono hab)) ℓ) (abs_nonneg _)

end KineticTheory.Boltzmann.AMUXY.JFA
