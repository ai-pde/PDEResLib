import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.EnergyPairing
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedL2
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SobolevUpper

/-! # The perturbative collision form on the velocity energy domain -/

open Filter MeasureTheory PDEResLib Set TopologicalSpace
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- Angular limit of the symmetric weak pairing on smooth velocity fields. -/
def AMUXY.JFA.smoothCollisionPairing (K : CollisionKernel 3) (f g h : 𝓢(V, ℝ)) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε =>
    symmetricPerturbationPairing (K.angularTruncation ε) f g h

/-- A common limit along all simultaneous Schwartz approximations in the norm domain
of Theorem 1.2. Existence of approximations prevents a vacuous limit condition. -/
structure AMUXY.JFA.IsCollisionFormLimit
    (K : CollisionKernel 3) (f g h : V → ℝ) (p : ℝ) : Prop where
  exists_approximation : ∃ F G H : ℕ → 𝓢(V, ℝ),
    IsSchwartzEnergyApproximation K f F ∧ IsSchwartzEnergyApproximation K g G ∧
    IsSchwartzEnergyApproximation K h H
  /-- Along any three Schwartz energy approximations of the inputs, the smooth collision pairings
  converge to `p`. -/
  tendsto_approximation :
    ∀ {F G H : ℕ → 𝓢(V, ℝ)}, IsSchwartzEnergyApproximation K f F →
      IsSchwartzEnergyApproximation K g G → IsSchwartzEnergyApproximation K h H →
      Tendsto (fun n => smoothCollisionPairing K (F n) (G n) (H n)) atTop (𝓝 p)

/-- A single approximating triple determines the limit. -/
private theorem AMUXY.JFA.IsCollisionFormLimit.unique {K : CollisionKernel 3} {f g h : V → ℝ}
    {p q : ℝ} (hp : IsCollisionFormLimit K f g h p) (hq : IsCollisionFormLimit K f g h q) :
    p = q := by
  obtain ⟨F, G, H, hF, hG, hH⟩ := hp.exists_approximation
  exact tendsto_nhds_unique (hp.tendsto_approximation hF hG hH)
    (hq.tendsto_approximation hF hG hH)

/-- The perturbative form `⟨Γ(f,g),h⟩`. The common form-core limit realizes the
continuous energy extension. The symmetric weak pairing is its integral realization
on data for which the collision product is integrable. -/
def AMUXY.JFA.collisionForm (K : CollisionKernel 3) (f g h : V → ℝ) : ℝ := by
  classical
  exact if hp : ∃ p, IsCollisionFormLimit K f g h p then hp.choose
    else symmetricPerturbationPairing K f g h

/-- The collision form takes the value of any justified form-core limit. -/
theorem AMUXY.JFA.IsCollisionFormLimit.collisionForm_eq {K : CollisionKernel 3} {f g h : V → ℝ}
    {p : ℝ} (hp : IsCollisionFormLimit K f g h p) : collisionForm K f g h = p := by
  classical
  unfold collisionForm
  let hh : ∃ q, IsCollisionFormLimit K f g h q := ⟨p, hp⟩
  rw [dif_pos hh]
  exact IsCollisionFormLimit.unique hh.choose_spec hp

/-- Agreement with the symmetric pairing follows from a single compatible
approximation. The local branch may use convergence in its additional
velocity norms to establish this approximation. -/
theorem AMUXY.JFA.collisionForm_eq_symmetricPairing_of_approximation {K : CollisionKernel 3}
    {f g h : V → ℝ} {F G H : ℕ → 𝓢(V, ℝ)}
    (hF : IsSchwartzEnergyApproximation K f F) (hG : IsSchwartzEnergyApproximation K g G)
    (hH : IsSchwartzEnergyApproximation K h H)
    (hlim : Tendsto (fun n => smoothCollisionPairing K (F n) (G n) (H n)) atTop
      (𝓝 (symmetricPerturbationPairing K f g h))) :
    collisionForm K f g h = symmetricPerturbationPairing K f g h := by
  classical
  unfold collisionForm
  split_ifs with hp
  · exact tendsto_nhds_unique (hp.choose_spec.tendsto_approximation hF hG hH) hlim
  · rfl

/-- Use the normalized kinetic kernel to obtain Schwartz approximants in collision energy. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_energy_approximation
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    {g : V → ℝ} (hg : Measurable g) (hE : nonIsotropicEnergy K g ≠ ⊤) :
    ∃ F : ℕ → 𝓢(V, ℝ), IsSchwartzEnergyApproximation K g F := by
  obtain ⟨J, hJ, hm, hj, he⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨b, hb, hs⟩ := hJ.grazing_asymptotic
  have h (v : V → ℝ) : nonIsotropicEnergy J v = nonIsotropicEnergy K v := by
    simp only [nonIsotropicEnergy, ← he]
  obtain ⟨F, hF, ht, ht₂⟩ := exists_schwartz_approx_nonIsotropicEnergy J
    hJ.s_pos hJ.s_lt_one hJ.neg_three_lt_gamma hb hJ.forward_supported hm hJ.measurable_angular
    hj hJ.angular_mass_finite hs hg (by rwa [h])
  refine ⟨F, ⟨fun n => by simpa only [h] using hF n, ?_, ht₂⟩⟩
  simpa only [h, ← Pi.sub_def] using ht

/-- Choose simultaneous form-core sequences for three measurable finite-energy inputs. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_triple_energy_approximation
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {f g h : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfE : nonIsotropicEnergy K f ≠ ⊤) (hgE : nonIsotropicEnergy K g ≠ ⊤)
    (hhE : nonIsotropicEnergy K h ≠ ⊤) :
    ∃ F G H : ℕ → 𝓢(V, ℝ), IsSchwartzEnergyApproximation K f F ∧
      IsSchwartzEnergyApproximation K g G ∧ IsSchwartzEnergyApproximation K h H := by
  obtain ⟨F, hF⟩ := hK.exists_energy_approximation hf hfE
  obtain ⟨G, hG⟩ := hK.exists_energy_approximation hg hgE
  obtain ⟨H, hH⟩ := hK.exists_energy_approximation hh hhE
  exact ⟨F, G, H, hF, hG, hH⟩

/-- The constant sequence approximates a Schwartz input in both norms. -/
theorem NonCutoff.IsPowerLawNonCutoff.const_energy_approximation
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f : 𝓢(V, ℝ)) :
    IsSchwartzEnergyApproximation K f (fun _ => f) := by
  obtain ⟨C, hC, hE⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hf : nonIsotropicEnergy K f ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hE f)
  refine ⟨fun _ => hf, ?_, fun _ => ?_⟩
  · have hz : nonIsotropicEnergy K (0 : V → ℝ) = 0 := by simp [nonIsotropicEnergy]
    simpa only [sub_self, hz, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
      using (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := atTop (α := ℕ)))
  · simpa only [sub_self, eLpNorm_zero] using
      (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := atTop (α := ℕ)))

/-- Agreement with the symmetric weak collision integral on Schwartz functions
whenever its angular truncations converge to that integral. -/
theorem NonCutoff.IsPowerLawNonCutoff.collisionForm_eq_smoothCollisionPairing
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (f g h : 𝓢(V, ℝ))
    (hweak : Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) f g h)
      (𝓝[>] (0 : ℝ)) (𝓝 (symmetricPerturbationPairing K f g h))) :
    collisionForm K f g h = smoothCollisionPairing K f g h := by
  classical
  unfold collisionForm
  by_cases hp : ∃ p, IsCollisionFormLimit K f g h p
  · rw [dif_pos hp]
    exact tendsto_nhds_unique (hp.choose_spec.tendsto_approximation
      (hK.const_energy_approximation f) (hK.const_energy_approximation g)
      (hK.const_energy_approximation h)) tendsto_const_nhds
  · rw [dif_neg hp]
    exact hweak.limUnder_eq.symm

/-- On Schwartz functions, the angular cutoffs converge to the symmetric
weak pairing throughout the paper's local parameter range. -/
theorem NonCutoff.IsPowerLawNonCutoff.tendsto_symmetricPairing_schwartz
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f g h : 𝓢(V, ℝ)) :
    Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) f g h)
      (𝓝[>] (0 : ℝ)) (𝓝 (symmetricPerturbationPairing K f g h)) := by
  obtain ⟨D, hD, hb⟩ := hK.exists_symmetricPairing_le_of_lipschitz
  let A := SchwartzMap.seminorm ℝ 0 0 f
  let B := SchwartzMap.seminorm ℝ 0 1 f
  have hA : 0 ≤ A := apply_nonneg _ _
  have hB : 0 ≤ B := apply_nonneg _ _
  have hfb (v : V) : |f v| ≤ A := SchwartzMap.norm_le_seminorm ℝ f v
  have hLip : LipschitzWith B.toNNReal (f : V → ℝ) := by
    refine lipschitzWith_of_nnnorm_fderiv_le f.differentiable fun v => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hB]
    simpa only [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 1 v
  obtain ⟨C, hC, hE⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have he (u : 𝓢(V, ℝ)) : nonIsotropicEnergy K u ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (hE u)
  exact (hb hA hfb hLip g.continuous.measurable h.continuous.measurable (he g) (he h)).1

/-- The common collision form agrees with the symmetric weak collision
integral on Schwartz functions. -/
theorem NonCutoff.IsPowerLawNonCutoff.collisionForm_eq_symmetricPairing
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f g h : 𝓢(V, ℝ)) :
    collisionForm K f g h = symmetricPerturbationPairing K f g h := by
  have ht := hK.tendsto_symmetricPairing_schwartz f g h
  rw [hK.collisionForm_eq_smoothCollisionPairing f g h ht, smoothCollisionPairing, ht.limUnder_eq]

/-- The Schwartz angular limit takes the value used in the energy extension. -/
theorem NonCutoff.IsPowerLawNonCutoff.tendsto_smoothCollisionPairing
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f g h : 𝓢(V, ℝ)) :
    Tendsto (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) f g h)
      (𝓝[>] (0 : ℝ)) (𝓝 (smoothCollisionPairing K f g h)) := by
  have ht := hK.tendsto_symmetricPairing_schwartz f g h
  rwa [smoothCollisionPairing, ht.limUnder_eq]

/-- Theorem 1.2. The paper's estimate holds for the named perturbative collision form
on measurable finite-energy velocities. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_collisionForm_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    let N (f : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume
    let J (f : V → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ → nonIsotropicEnergy K h ≠ ⊤ →
      min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume) ≠ ⊤ →
      IsCollisionFormLimit K f g h (collisionForm K f g h) ∧
      ‖collisionForm K f g h‖ₑ ≤ D * (N f * J g + N g * J f +
        min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume)) * J h := by
  obtain ⟨D, hD, hh⟩ := exists_trilinear_energy_pairing hK hγ
  refine ⟨D, hD, fun hf hg hh' hfE hgE hhE hmin => ?_⟩
  obtain ⟨p, ⟨hp, hlim⟩, _⟩ := hh hf hg hh' hfE hgE hhE hmin
  obtain ⟨F, G, H, hF, hG, hH⟩ := hK.exists_triple_energy_approximation hf hg hh' hfE hgE hhE
  have hP : IsCollisionFormLimit K _ _ _ p :=
    ⟨⟨F, G, H, hF, hG, hH⟩, fun hF hG hH =>
      hlim hF hG hH _ (fun _ => hK.tendsto_smoothCollisionPairing _ _ _)⟩
  rw [hP.collisionForm_eq]
  exact ⟨hP, hp⟩

/-- Proposition 3.4(i), as the corresponding restriction of Theorem 1.2. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_collisionForm_le_of_gamma_gt_neg_three_halves
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hγ : -(3 / 2 : ℝ) < γ) :
    let N (f : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume
    let J (f : V → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ → nonIsotropicEnergy K h ≠ ⊤ →
      min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume) ≠ ⊤ →
      IsCollisionFormLimit K f g h (collisionForm K f g h) ∧
      ‖collisionForm K f g h‖ₑ ≤ D * (N f * J g + N g * J f +
        min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume)) * J h :=
  hK.exists_collisionForm_le (max_lt hK.neg_three_lt_gamma (by linarith [hK.s_pos]))

/-- The velocity weight in Theorem 1.2 is the norm of the Phase 1 weighted space. -/
theorem AMUXY.JFA.enorm_weightedVelocityL2 (p : ℝ) (f : WeightedVelocityL2 p) :
    ‖f‖ₑ = eLpNorm (fun v => bracket v ^ p * f v) 2 volume := by
  rw [Lp.enorm_def]
  have hfm := Lp.aestronglyMeasurable f
  generalize (f : V → ℝ) = F at hfm ⊢
  let w := ContinuousWeight.bracketRpow V (2 * p)
  have hm : Measurable (w : V → ℝ) := w.continuous_of_top.measurable
  have hpos : ∀ᵐ v ∂(volume : Measure V), 0 < w v := ae_of_all _ w.pos_of_top
  have hfw : AEStronglyMeasurable F
      ((volume : Measure V).withDensity fun v => ENNReal.ofReal (w v)) := by
    rw [ContinuousWeight.measure_of_top] at hfm
    exact hfm
  have hf := hfw.mono_ac (absolutelyContinuous_withDensity_ofReal hm.aemeasurable hpos)
  have hmul : AEStronglyMeasurable (fun v => √(w v) • F v) (volume : Measure V) :=
    hm.sqrt.aestronglyMeasurable.smul hf
  have h := eLpNorm_sqrt_smul (μ := (volume : Measure V)) hm.aemeasurable
    (hpos.mono fun _ hv => hv.le) F
  rw [eLpNormWithoutMeasurability_eq hfw, eLpNormWithoutMeasurability_eq hmul] at h
  rw [ContinuousWeight.measure_of_top]
  have hw (v : V) : Real.sqrt (w v) = bracket v ^ p := by
    rw [show w v = bracket v ^ (2 * p) from rfl, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (bracket_pos v).le, show 2 * p * (1 / 2) = p by ring]
  simpa only [hw, smul_eq_mul] using h.symm

/-- Theorem 1.2 in real norms on the Phase 1 weighted velocity space, using
the velocity-slice dissipation. The extended minimum is finite if either
unweighted input factor in the minimum is finite. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_norm_collisionForm_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    let p := s + γ / 2
    let J (f : V → ℝ) := ((nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)).toReal
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : WeightedVelocityL2 p) {h : V → ℝ}, Measurable h →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ →
      nonIsotropicEnergy K h ≠ ⊤ →
      ∀ (_ : min (eLpNorm (f : V → ℝ) 2 volume * ‖g‖ₑ)
        (‖f‖ₑ * eLpNorm (g : V → ℝ) 2 volume) ≠ ⊤),
      ‖collisionForm K f g h‖ ≤ C * (‖f‖ * J g + ‖g‖ * J f +
        (min (eLpNorm (f : V → ℝ) 2 volume * ‖g‖ₑ)
          (‖f‖ₑ * eLpNorm (g : V → ℝ) 2 volume)).toReal) * J h := by
  intro p J
  obtain ⟨D, hD, hbound⟩ := hK.exists_collisionForm_le hγ
  refine ⟨D.toReal, ENNReal.toReal_nonneg, fun f g h hh hfE hgE hhE hm => ?_⟩
  have hf : Measurable (f : V → ℝ) := (Lp.stronglyMeasurable f).measurable
  have hg : Measurable (g : V → ℝ) := (Lp.stronglyMeasurable g).measurable
  have hfW := enorm_weightedVelocityL2 p f
  have hgW := enorm_weightedVelocityL2 p g
  obtain ⟨_, hb⟩ := hbound hf hg hh hfE hgE hhE (by simpa only [hfW, hgW] using hm)
  dsimp only at hb
  rw [← hfW, ← hgW] at hb
  have hroot {X : ℝ≥0∞} (hX : X ≠ ⊤) : X ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hX
  have h₁ := ENNReal.mul_ne_top (show ‖f‖ₑ ≠ ⊤ from enorm_ne_top) (hroot hgE)
  have h₂ := ENNReal.mul_ne_top (show ‖g‖ₑ ≠ ⊤ from enorm_ne_top) (hroot hfE)
  have hbR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hD
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩, hm⟩)) (hroot hhE)) hb
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) hm,
    ENNReal.toReal_add h₁ h₂, toReal_enorm, J] using hbR

end KineticTheory.Boltzmann
