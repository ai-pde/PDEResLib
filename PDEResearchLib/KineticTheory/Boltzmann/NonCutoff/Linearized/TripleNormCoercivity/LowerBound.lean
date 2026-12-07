import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.AngularLimit
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.CancellationEstimate
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.CutoffIntegrability
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.MixedCancellation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.ParticleLower

/-! # The non-isotropic lower bound with a weighted defect -/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel 3 => Real.sqrt (stdMaxwellian 3 v)

/-- Under the angular tail and kinetic power bounds, the nonisotropic energy is controlled by four
times the linearized Dirichlet form plus a weighted velocity energy of order $γ+2s$. -/
private theorem HasAngularTailBound.exists_nonIsotropicEnergy_le_dirichletForm_add_of_power
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -3 < γ)
    (hf : IsForwardSupported K) (hk : K.kin = fun r => |r| ^ γ)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {g : Vel 3 → ℝ}, Measurable g →
      nonIsotropicEnergy K g ≤ 4 * linearizedDirichletForm K g +
        B * weightedVelocityEnergy (γ + 2 * s) g := by
  have hkM : Measurable K.kin := hk ▸ (by fun_prop)
  have hkE (r : ℝ) (hr : 0 ≤ r) : K.kin r = r ^ γ := by simp only [hk, abs_of_nonneg hr]
  have hγs : -((3 : ℕ) : ℝ) < γ + 2 * s := by push_cast; linarith
  obtain ⟨A, hA, hdiag⟩ := h.exists_nonIsotropicEnergy_le_particleDirichletForm_add
    hf (by decide) hs₀ hs hγs hkM hkE
  obtain ⟨E, hE, hev⟩ := h.exists_lintegral_abs_evenMixedGaussianRemainder_le
    hf (by decide) hs₀ hs hγs hkM hkE
  obtain ⟨L, hL, hcancel⟩ := h.exists_enorm_mixedCancellation_le hs₀ hs
    (by simpa only [Nat.cast_ofNat] using hγ)
  refine ⟨4 * (E + L) + A + 1, by finiteness, fun {g} hg => ?_⟩
  let W := weightedVelocityEnergy (γ + 2 * s) g
  by_cases hW : W = ⊤
  · change _ ≤ _ + _ * W
    rw [hW, ENNReal.mul_top (by positivity), add_top]
    exact le_top
  have hWγ : weightedVelocityEnergy γ g ≠ ⊤ := ne_top_of_le_ne_top hW (lintegral_mono fun v =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bracket_rpow_mono (by linarith)) (sq_nonneg _)))
  let R (x : Z) := evenMixedGaussianRemainder (collisionPair x) *
    (g (postVel x.1.1 x.1.2 x.2) * g x.1.2)
  have hEven : Measurable (evenMixedGaussianRemainder (d := 3)) := by
    unfold evenMixedGaussianRemainder
    simp_rw [stdMaxwellian_def]
    fun_prop
  have hp := (continuous_collisionPair (d := 3)).measurable
  have hpost : Measurable (fun x : Z => postVel x.1.1 x.1.2 x.2) :=
    measurable_fst.comp (measurable_snd.comp hp)
  have hpre : Measurable (fun x : Z => x.1.2) := measurable_snd.comp measurable_fst
  have hR : Measurable R := (hEven.comp hp).mul ((hg.comp hpost).mul (hg.comp hpre))
  have hRest (x : Z) : ‖R x‖ₑ =
      ENNReal.ofReal (|evenMixedGaussianRemainder (collisionPair x)| *
        |g (postVel x.1.1 x.1.2 x.2) * g x.1.2|) := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    dsimp only [R]
    rw [abs_mul]
  have hpart : particleDirichletForm K g ≤ linearizedDirichletForm K g + (E + L) * W := by
    apply particleDirichletForm_le_of_angularTruncation_le K hkM h.measurable_ang hg
    intro ε hε
    let J := K.angularTruncation ε
    have hJK : J.collisionMeasure ≤ K.collisionMeasure :=
      collisionMeasure_angularTruncation_le K ε
    have hJb : Measurable J.ang := K.measurable_angularTruncation_ang h.measurable_ang ε
    have hRcut : (∫⁻ x : Z, ‖R x‖ₑ ∂J.collisionMeasure) ≤ E * W := by
      simp_rw [hRest]
      exact (lintegral_mono' hJK le_rfl).trans (hev hg)
    have hRI : Integrable R J.collisionMeasure :=
      ⟨hR.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr
        (hRcut.trans_lt (ENNReal.mul_lt_top hE.lt_top (lt_top_iff_ne_top.mpr hW)))⟩
    have hd : 2 ≤ (3 : ℕ) := by decide
    obtain ⟨hLi, hGi, hFi⟩ := h.integrable_mixed_gain_loss_angularTruncation hd
      (by simpa only [Nat.cast_ofNat] using hγ) hkM hkE hε hg hWγ
    have hmass' : (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
        (Real.sin θ ^ (3 - 2 : ℕ) * K.ang (Real.cos θ))) ≠ ⊤ := by
      simpa only [show (3 - 2 : ℕ) = 1 by decide, pow_one] using hmass ε hε
    have hPi := integrable_referenceMixedGain_angularTruncation hd
      (by simpa only [Nat.cast_ofNat] using hγ) hkM
      (fun r hr => hkE r hr.le) h.measurable_ang hf hε hmass' hg hWγ
    have hsplit := symmetricPerturbationPairing_mixed_eq_even_add_cancellation hd hf
      h.measurable_ang hε.le (φ := fun r => r ^ γ) (by fun_prop) hkM hkE hg hLi hGi hPi hRI
    have hbnd : ENNReal.ofReal (symmetricPerturbationPairing J g q g) ≤ (E + L) * W := by
      refine (le_trans ?_ (b := ‖symmetricPerturbationPairing J g q g‖ₑ)) ?_
      · rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      rw [hsplit, add_mul]
      exact (enorm_add_le _ _).trans (add_le_add
        ((enorm_integral_le_lintegral_enorm _).trans hRcut) (hcancel ε hε.le hg))
    refine (particleDirichletForm_le_linearizedDirichletForm_add_of_mixed_le J hkM hJb
      hg hFi hbnd).trans ?_
    apply add_le_add_left
    unfold linearizedDirichletForm
    exact mul_le_mul_right (lintegral_mono' hJK le_rfl) _
  change nonIsotropicEnergy K g ≤ 4 * linearizedDirichletForm K g + (4 * (E + L) + A + 1) * W
  have hdiag' : nonIsotropicEnergy K g ≤ 4 * particleDirichletForm K g + A * W := hdiag hg
  refine hdiag'.trans ((?_ : _ ≤ 4 * linearizedDirichletForm K g + (4 * (E + L) + A) * W).trans
    (add_le_add_right (mul_le_mul_left le_self_add W) _))
  simpa only [mul_add, add_assoc, ← mul_assoc, ← add_mul] using
    add_le_add_left (mul_le_mul_right hpart (4 : ℝ≥0∞)) (A * W)

/-- AMUXY Proposition 2.1 before removal of the macroscopic component, for
every measurable input. The lower-order weighted term is the one controlled
by B2; the bound is trivial when that term is infinite. -/
theorem exists_nonIsotropicEnergy_le_dirichletForm_add_weightedVelocityEnergy
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g →
      nonIsotropicEnergy K g ≤ 4 * linearizedDirichletForm K g +
        B * weightedVelocityEnergy (γ + 2 * s) g := by
  let J : CollisionKernel 3 := ⟨fun r => |r| ^ γ, K.ang,
    fun r => Real.rpow_nonneg (abs_nonneg r) _, K.ang_nonneg⟩
  have he := collisionMeasure_congr_kin_of_pos (J := J)
    (fun r hr => (hk r hr).trans (by simp [J, abs_of_nonneg hr.le])) rfl
  have hforward : IsForwardSupported J := hfwd
  have hB : Measurable J.ang := hb
  obtain ⟨C, hC, _⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto J hs hb₀ hB hmass hasymp
  obtain ⟨A, hA, hest⟩ := hC.exists_nonIsotropicEnergy_le_dirichletForm_add_of_power
    hs.le hs' hγ hforward rfl hmass
  exact ⟨A, hA, fun g hg => by
    simpa only [nonIsotropicEnergy, linearizedDirichletForm, ← he] using hest hg⟩

end KineticTheory.Boltzmann.NonCutoff
