import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.DensityApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.TestEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.DissipationDensity
/-! # Smooth core for the fixed-weight collision graph -/
open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "A" => PhaseMultiIndex 3 3
/-- Finite coordinate bounds control the norm of a graph difference. -/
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
energy and non-isotropic dissipation for the fixed weight of Section 3. -/
theorem dense_smooth_fixed_dissipationSpace
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    (I : PhaseDerivativeSet 3 3) (ℓ : ℝ) :
    Dense (smoothDissipationCore K I ((fun _ => ContinuousWeight.bracketRpow (Vel 3) ℓ))) := by
  classical
  let wt : PhaseWeight 3 3 := fun _ => ContinuousWeight.bracketRpow (Vel 3) ℓ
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
  let w (a : A) (z : Phase) := bracket z.2 ^ ℓ * D a z
  have hw (a : A) : Measurable (w a) :=
    ((continuous_bracket_rpow (ℓ)).measurable.comp measurable_snd).mul (hm a)
  have he (a : PhaseDerivativeIndex I) : w a.val = ⇑(u.toEnergy.components a) :=
    funext (phaseWeight_mul_componentRepresentative wt u.toEnergy.components a)
  have hfin (a : A) (ha : a ∈ I.indices) : phaseComponentNorm K (w a) ≠ ⊤ := by
    rw [he ⟨a, ha⟩]
    have hD := (phaseDissipation_ne_top_iff K u.toEnergy).mp u.finite_dissipation ⟨a, ha⟩
    exact (phaseComponentNorm_ne_top (Lp.stronglyMeasurable _).measurable).mpr
      ⟨Lp.memLp _, (memLp_phaseCollisionVector_iff K (Lp.stronglyMeasurable _).measurable).mp hD⟩
  obtain ⟨hWeak, hc, hConv⟩ := cutoff_fixedPhaseDerivatives hK ℓ hDW hm hfin
  let G (n : ℕ) := weakPhaseProduct (phaseCutoffDerivatives n) D
  let U (a : A) (n : ℕ) (z : Phase) := bracket z.2 ^ ℓ * (G n a z - D a z)
  obtain ⟨n, hn⟩ := ((I.finite.eventually_all).mpr fun a ha =>
    (hConv a ha).2.eventually_lt_const hδ').exists
  have hGw (a : A) : Measurable (fun z : Phase => bracket z.2 ^ ℓ * G n a z) :=
    ((continuous_bracket_rpow (ℓ)).measurable.comp measurable_snd).mul (hc n a).2
  have hUm (a : A) : Measurable (U a n) := by
    exact ((continuous_bracket_rpow (ℓ)).measurable.comp measurable_snd).mul
      ((hc n a).2.sub (hm a))
  have hGfin (a : A) (ha : a ∈ I.indices) :
      phaseComponentNorm K (fun z => bracket z.2 ^ ℓ * G n a z) ≠ ⊤ :=
    weighted_phaseComponentNorm_ne_top_of_sub (ℓ) (hUm a) (hw a)
      ((hConv a ha).1 n) (hfin a ha)
  have hM a ha := mollifyPhaseComponent_weighted_converges hK (hc n a).2
    (hc n a).1 (ℓ) (hGfin a ha)
  let T (m : ℕ) (a : A) := mollifyPhaseComponent m (G n a)
  let V (a : A) (m : ℕ) (z : Phase) := bracket z.2 ^ ℓ * (T m a z - G n a z)
  obtain ⟨m, hm₀⟩ := ((I.finite.eventually_all).mpr fun a ha =>
    (hM a ha).2.2.eventually_lt_const hδ').exists
  have hVm (a : A) (ha : a ∈ I.indices) : Measurable (V a m) :=
    ((continuous_bracket_rpow (ℓ)).measurable.comp measurable_snd).mul
      (((hM a ha).2.1 m).1.continuous.measurable.sub (hc n a).2)
  have hTfin (a : A) (ha : a ∈ I.indices) :
      phaseComponentNorm K (fun z => bracket z.2 ^ ℓ * T m a z) ≠ ⊤ :=
    weighted_phaseComponentNorm_ne_top_of_sub (ℓ) (hVm a ha) (hGw a)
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
    change bracket z.2 ^ ℓ * T m a.val z - w a.val z = _
    dsimp only [V, U, w, Pi.add_apply]
    ring
  rw [dist_comm, dist_eq_norm]
  refine (norm_sub_le_of_componentNorm_le u v hAE (by positivity) hle).trans_lt ?_
  have hden : (8 * ((Fintype.card (PhaseDerivativeIndex I) : ℝ) + 1)) ≠ 0 := by positivity
  dsimp only [δ]
  field_simp
  linarith
/-- Every compatible test inclusion is dense in the collision graph
because its range contains the common compact smooth core. -/
theorem denseRange_fixedTestToDissipation {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} {ℓ : ℝ}
    {j : FixedTest N ℓ s γ →L[ℝ] FixedDissipation K N ℓ}
    (hj : PhaseDissipationSpace.toEnergy ∘L j = fixedTestToEnergy N ℓ s γ) :
    DenseRange j := by
  apply (dense_smooth_fixed_dissipationSpace hK (derivativeOrders N N) ℓ).mono
  rintro u ⟨f, hf, hfc, hu⟩
  let φ : smoothCollisionCore := ⟨f, hf, hfc⟩
  let v := smoothEnergyLinear (derivativeOrders (N + 1) (N + 1))
    (fun _ => ℓ + fixedTestShift s γ) φ
  refine ⟨v, PhaseDissipationSpace.toEnergy_injective (PhaseSobolevSpace.ext_ae ?_)⟩
  have h : (j v).toEnergy = fixedTestToEnergy N ℓ s γ v :=
    congrArg (fun L => L v) hj
  rw [h]
  exact ((fixedTestToEnergy_representative N ℓ s γ v).trans
    (smoothEnergyLinear_spec _ _ φ).1).trans hu.symm
end KineticTheory.Boltzmann.AMUXY.AA
