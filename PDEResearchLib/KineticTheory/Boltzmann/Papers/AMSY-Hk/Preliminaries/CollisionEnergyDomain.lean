import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CancellationEstimate
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.SchwartzRelativePower
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianWidth
import
  PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.KineticRegularization
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev

/-! # Finiteness of the Maxwell-molecule energy on Schwartz tests -/

open MeasureTheory PDEResLib Filter Metric Set
open scoped ENNReal NNReal Topology SchwartzMap RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

variable {d : ℕ}
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-- `fun ε => (K.angularTruncation ε).collisionMeasure` is antitone. -/
private theorem collisionMeasure_cutoff_antitone (K : CollisionKernel d) :
    Antitone (fun ε => (K.angularTruncation ε).collisionMeasure) := by
  intro a b hab
  unfold CollisionKernel.collisionMeasure
  apply withDensity_mono
  filter_upwards with x
  apply ENNReal.ofReal_le_ofReal
  unfold CollisionKernel.B
  apply mul_le_mul_of_nonneg_left _ (K.kin_nonneg _)
  simp only [CollisionKernel.angularTruncation, angularTruncation]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact (h₂ (hab.trans_lt h₁)).elim
  · exact K.ang_nonneg _
  · exact le_rfl

/-- A bound on the limiting right-hand side of an angular-cutoff estimate
controls the full difference energy. The cutoff energies increase as the
positive cutoff tends to zero. -/
theorem collisionDifferenceEnergyWith_le_of_tendsto_angularTruncation
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    {f g : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ → ℝ≥0∞} {b : ℝ≥0∞} (hlim : Tendsto B (𝓝[>] 0) (𝓝 b))
    (hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      collisionDifferenceEnergyWith (K.angularTruncation ε) f g ≤ B ε) :
    collisionDifferenceEnergyWith K f g ≤ b := by
  apply collisionDifferenceEnergyWith_le_of_angularTruncation_le K hk hb hf hg
  intro ε hε
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [hbound, nhdsWithin_le_nhds (eventually_lt_nhds hε.1)] with η hη hηε
  exact (lintegral_mono' (collisionMeasure_cutoff_antitone K hηε.le) le_rfl).trans hη

/-- An infinite collision-difference energy forces the finite positive-cutoff
energies to grow without bound. -/
theorem tendsto_cutoff_collisionDifferenceEnergyWith_toReal_atTop
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    {f g : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfinite : ∀ ε > 0, collisionDifferenceEnergyWith (K.angularTruncation ε) f g ≠ ⊤)
    (hinfinite : collisionDifferenceEnergyWith K f g = ⊤) :
    Tendsto (fun ε => (collisionDifferenceEnergyWith (K.angularTruncation ε) f g).toReal)
      (𝓝[>] 0) atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  have hex : ∃ ε ∈ Ioc 0 Real.pi,
      ENNReal.ofReal (max b 0) < collisionDifferenceEnergyWith (K.angularTruncation ε) f g := by
    by_contra! h
    have hle := collisionDifferenceEnergyWith_le_of_angularTruncation_le K hk hb hf hg h
    rw [hinfinite] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  obtain ⟨ε, hε, hbig⟩ := hex
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hε.1)]
    with η hη hηε
  have hη' : 0 < η := hη
  have hmono : collisionDifferenceEnergyWith (K.angularTruncation ε) f g ≤
      collisionDifferenceEnergyWith (K.angularTruncation η) f g :=
    lintegral_mono' (collisionMeasure_cutoff_antitone K hηε.le) le_rfl
  have hstrict := ENNReal.toReal_strict_mono (hfinite η hη') (hbig.trans_le hmono)
  rw [ENNReal.toReal_ofReal (le_max_right b 0)] at hstrict
  exact (le_max_left b 0).trans hstrict.le

/-- A real Schwartz test has finite first Maxwell-molecule energy. The proof
first uses finite angular mass at each cutoff, then bounds the cutoff energy
uniformly near zero by the convergent weak pairing and the scalar error. -/
theorem collisionDifferenceEnergy_ne_top_of_kin_eq_one
    [NeZero d] {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hfwd : IsForwardSupported K) (hs : s < 1) (hk : ∀ r, K.kin r = 1)
    (g : 𝓢(Vel d, ℝ)) : collisionDifferenceEnergy K g ≠ ⊤ := by
  let q := stdMaxwellianPowerRealSchwartz d 1 one_pos
  let F := stdMaxwellian d
  have hq (v : Vel d) : q v = F v := by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hFm : Measurable F := continuous_maxwellian.measurable
  have hF₀ (v : Vel d) : 0 ≤ F v := (stdMaxwellian_pos _).le
  have hFint : Integrable F := by
    rw [← funext hq]
    exact q.integrable
  have hgsq : Integrable (fun v => g v ^ 2) := by
    have hg := (g.memLp 2 (volume : Measure (Vel d))).integrable_norm_pow two_ne_zero
    simpa only [Real.norm_eq_abs, sq_abs] using hg
  have hFm' : Integrable (fun v => bracket v ^ (0 : ℝ) * |F v|) := by
    simpa only [Real.rpow_zero, one_mul, abs_of_nonneg (hF₀ _)] using hFint
  have hg' : Integrable (fun v => bracket v ^ (0 : ℝ) * g v ^ 2) := by simpa using hgsq
  have hk' : Measurable K.kin := by simp_rw [show K.kin = fun _ => 1 from funext hk]; fun_prop
  have hkin (r : ℝ) (_ : 0 ≤ r) : K.kin r = r ^ (0 : ℝ) := by simp [hk]
  let R (x : Z) := F x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2
  have hR₀ (x : Z) : 0 ≤ R x := mul_nonneg (hF₀ _) (sq_nonneg _)
  have hRm : Measurable R := by
    exact (hFm.comp (measurable_snd.comp measurable_fst)).mul
      (((g.continuous.measurable.comp (by fun_prop)).sub
        (g.continuous.measurable.comp (measurable_fst.comp measurable_fst))).pow_const 2)
  have henergy (J : CollisionKernel d) : collisionDifferenceEnergy J g =
      ∫⁻ x, ENNReal.ofReal (R x) ∂J.collisionMeasure :=
    (collisionDifferenceEnergyWith_stdMaxwellian J g).symm
  have hcutIntegrable (ε : ℝ) (hε : 0 < ε) (hεπ : ε ≤ Real.pi) :
      Integrable R (K.angularTruncation ε).collisionMeasure := by
    let J := K.angularTruncation ε
    have hmass : (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
        (Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))) ≠ ⊤ :=
      ((h.lintegral_Ioc_le ε ⟨hε, hεπ⟩).trans_lt (by finiteness)).ne
    obtain ⟨M, hM⟩ := exists_hasAngularTailBound_zero_angularTruncation K h.measurable_ang hmass
    have hzero : J.ang 1 = 0 := by
      simp [J, CollisionKernel.angularTruncation, angularTruncation, hε.not_gt]
    have hJkin (r : ℝ) (_ : 0 < r) : J.kin r = r ^ (0 : ℝ) * bracket r ^ (0 : ℝ) := by
      change K.kin r = _
      simp [hk]
    obtain ⟨A, hA, hbound⟩ :=
      exists_collisionDifferenceEnergy_le_of_finiteAngularMass hd hM
        (hfwd.angularTruncation ε) hzero hk' (by
          exact neg_lt_zero.mpr (by exact_mod_cast (show 0 < d by omega))) hJkin
    refine ⟨hRm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_of_nonneg (hR₀ _)]
    rw [← henergy (K.angularTruncation ε)]
    refine (hbound g g.continuous.measurable).trans_lt ?_
    simp only [add_zero, Real.rpow_zero, one_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hgsq (ae_of_all _ fun _ => sq_nonneg _)]
    finiteness
  let D := SchwartzMap.fderivCLM ℝ (Vel d) ℝ g
  let D₂ := SchwartzMap.fderivCLM ℝ (Vel d) (Vel d →L[ℝ] ℝ) D
  let L : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 D₂, apply_nonneg _ _⟩
  have hLip : LipschitzWith L (fderiv ℝ g) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) D.differentiable fun v => ?_
    change ‖D₂ v‖₊ ≤ L
    exact_mod_cast (SchwartzMap.norm_le_seminorm ℝ D₂ v)
  have hmoment : Integrable (fun p : Vel d × Vel d => F p.2 * g p.1 *
      (K.kin ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ 2))) := by
    have hβ (β : ℝ) (hβ : 0 ≤ β) := integrable_schwartz_mul_schwartz_relative_rpow q g
      (γ := β) (by
        have hdim : 0 < Module.finrank ℝ (Vel d) := by
          simpa only [Vel, finrank_euclideanSpace_fin] using (show 0 < d by omega)
        have hdim' : 0 < (Module.finrank ℝ (Vel d) : ℝ) := by exact_mod_cast hdim
        linarith)
    refine ((hβ 1 zero_le_one).add (hβ 2 (by norm_num))).congr (ae_of_all _ fun _ => ?_)
    simp only [Pi.add_apply, hq, Real.rpow_one, Real.rpow_two, hk, one_mul, mul_add]
  have hlim := tendsto_weakCollision_angularTruncation_of_integrable_kin_mul
    (h.hasFiniteMomentumTransfer hd hs) hk' hFm.aemeasurable g.continuous.measurable.aemeasurable
    g.differentiable (SchwartzMap.norm_le_seminorm ℝ g) (SchwartzMap.norm_le_seminorm ℝ D)
    hLip hmoment
  let B := ‖2 * weakCollision K F g g‖ + 1
  have hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖2 * Cutoff.weakCollision (K.angularTruncation ε) F g g‖ ≤ B :=
    ((hlim.const_mul 2).norm.eventually (eventually_lt_nhds (lt_add_one _))).mono
      (fun _ h => h.le)
  obtain ⟨A, hA, hcancel⟩ := exists_enorm_integral_cancellation_sq_le h hs (γ := 0) le_rfl
  let S := A * (∫⁻ w, ENNReal.ofReal (|F w|)) * ∫⁻ v, ENNReal.ofReal (g v ^ 2)
  have hSt : S ≠ ⊤ := by
    unfold S
    rw [← ofReal_integral_eq_lintegral_ofReal hFint.abs (ae_of_all _ fun _ => abs_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hgsq (ae_of_all _ fun _ => sq_nonneg _)]
    finiteness
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), collisionDifferenceEnergy (K.angularTruncation ε) g ≤
      S + ENNReal.ofReal B := by
    filter_upwards [hB, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds Real.pi_pos)] with ε hεB hε₀ hεπ
    have hε : 0 < ε := hε₀
    let J := K.angularTruncation ε
    let N (x : Z) := F x.1.2 * g x.1.1 ^ 2
    let G (x : Z) := F x.1.2 * g (postVel x.1.1 x.1.2 x.2) ^ 2
    have hR := hcutIntegrable ε hε hεπ.le
    have hN := integrable_incoming_sq_angularTruncation h hd hk' hkin le_rfl hε hFm
      g.continuous.measurable hFm' hg'
    have hG : Integrable G J.collisionMeasure :=
      integrable_outgoing_sq_of_difference hFm g.continuous.measurable hN hR
    have hei := twice_cutoff_weakCollision_self hd hfwd h.measurable_ang hk' hε.le
      g.continuous.measurable hG hN hR
    let W := ∫ w, F w * ∫ v, g v ^ 2 *
      cancellationKernel d (fun _ t => K.ang t) ε ‖v - w‖
    have he : (∫ x, R x ∂J.collisionMeasure) = W - 2 * Cutoff.weakCollision J F g g := by
      simp only [hk, one_mul] at hei
      change 2 * Cutoff.weakCollision J F g g = W - ∫ x, R x ∂J.collisionMeasure at hei
      linarith
    have hW : ‖W‖ₑ ≤ S := by
      simpa only [S, W, Real.rpow_zero, one_mul] using hcancel ε hε.le hFm g.continuous.measurable
    rw [henergy J, ← ofReal_integral_eq_lintegral_ofReal hR (ae_of_all _ hR₀), he]
    refine (show ENNReal.ofReal _ ≤ ‖W - 2 * Cutoff.weakCollision J F g g‖ₑ from by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
    exact
      (enorm_sub_le.trans (add_le_add hW (by rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff
        (by unfold B; positivity)])))
  have hbound (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) Real.pi) :
      collisionDifferenceEnergyWith (K.angularTruncation ε) F g ≤ S + ENNReal.ofReal B := by
    have hmem : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < ε :=
      nhdsWithin_le_nhds (eventually_lt_nhds hε.1)
    obtain ⟨η, hη, hηb⟩ := (hmem.and hnear).exists
    rw [collisionDifferenceEnergyWith_stdMaxwellian]
    rw [henergy (K.angularTruncation ε)] at ⊢
    rw [henergy (K.angularTruncation η)] at hηb
    exact (lintegral_mono' (collisionMeasure_cutoff_antitone K hη.le) le_rfl).trans hηb
  have hfinal := collisionDifferenceEnergyWith_le_of_angularTruncation_le K hk'
    h.measurable_ang hFm g.continuous.measurable hbound
  rw [collisionDifferenceEnergyWith_stdMaxwellian] at hfinal
  exact ne_top_of_le_ne_top (by finiteness : S + ENNReal.ofReal B ≠ ⊤) hfinal

end KineticTheory.Boltzmann.AMSY
