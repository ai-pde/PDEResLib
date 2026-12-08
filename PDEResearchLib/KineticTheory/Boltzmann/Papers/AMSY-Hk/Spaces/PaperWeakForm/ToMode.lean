import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.Compact
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.Cutoff

/-!
# The paper weak formulation implies the mode-wise one

A solution of the paper weak formulation `IsPaperWeakSolution` with real initial datum in `Y_l`,
`l > 9/2`, is a mode-wise weak solution `IsWeakSolution`
(`isWeakSolution_of_isPaperWeakSolution`). For compactly supported velocity tests this is the
compact assembly (`modeResidual_eq_zero_of_isPaperWeakSolution`); a Schwartz test `φ` is the limit
of its cutoffs `χ_j φ`, and every term of the mode identity converges by dominated convergence:

* the moments, by the bound `|⟨u, ψ⟩| ≤ ‖⟨v⟩^{-l} φ‖₂ ‖u‖` for `|ψ| ≤ |φ|`
  (`norm_integral_mul_velocityRepresentative_le`);
* the collision moments, by the bound L4 with constants uniform in `j`
  (`exists_isCollisionTest_cutoffTest`, `PhaseSobolev.exists_weakCollision_density_bound`).
-/

open MeasureTheory Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(Vel 3, ℂ)
local notation "H₀" => fun w => WeightedBesselPotentialSpace (Vel 3) ℂ 0 w 2

variable {K : CollisionKernel 3} {s γ : ℝ} {m₀ : ℝ≥0} {k : ℝ}

/-! ### Moments of cutoff tests -/

/-- The weighted `L²` norm `‖⟨v⟩^{-w} φ‖₂` of a velocity test. -/
def weightedTestNorm (w : ℝ) (φ : S) : ℝ :=
  (∫ v, ‖SchwartzMap.smulLeftCLM ℂ (bracketWeight (-w)) φ v‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))

/-- `|∫ ψ u| ≤ ‖⟨v⟩^{-w} φ‖₂ ‖u‖` for `|ψ| ≤ |φ|`. -/
theorem norm_integral_mul_velocityRepresentative_le {w : ℝ} (u : H₀ w) (φ : S) {ψ : V → ℂ}
    (hψ : ∀ v, ‖ψ v‖ ≤ ‖φ v‖) :
    ‖∫ v, ψ v * velocityRepresentative u v‖ ≤ weightedTestNorm w φ * ‖u‖ := by
  let ψ₀ : S := SchwartzMap.smulLeftCLM ℂ (bracketWeight (-w)) φ
  let F := BesselPotentialSpace.besselLp u.toBessel
  have hψ₀ (v : V) : ψ₀ v = bracketWeight (-w) v * φ v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _), smul_eq_mul]
  have hF : MemLp (F : V → ℂ) 2 volume := Lp.memLp F
  have h₂ : ENNReal.ofReal 2 = 2 := by norm_num
  have hint : Integrable fun v => ‖ψ₀ v‖ * ‖(F : V → ℂ) v‖ :=
    ((ψ₀.memLp 2 (μ := volume)).integrable_mul hF).norm.congr
      (ae_of_all _ fun v => by simp only [Pi.mul_apply, norm_mul])
  have hpt (v : V) : ‖ψ v * velocityRepresentative u v‖ ≤ ‖ψ₀ v‖ * ‖(F : V → ℂ) v‖ := by
    rw [hψ₀, velocityRepresentative, norm_mul, norm_mul, norm_mul, ← mul_assoc,
      mul_comm ‖bracketWeight (-w) v‖]
    gcongr
    exact hψ v
  have hnorm : (∫ v, ‖(F : V → ℂ) v‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖u‖ := by
    have he := hF.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have hI : ‖F‖ = ‖u‖ := ((WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ 0 w 2).trans
      (BesselPotentialSpace.besselLpₗᵢ V ℂ 0 2)).norm_map u
    rw [← hI, Lp.norm_def, he, ENNReal.toReal_ofReal (by positivity)]
    norm_num
  calc ‖∫ v, ψ v * velocityRepresentative u v‖
      ≤ ∫ v, ‖ψ v * velocityRepresentative u v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, ‖ψ₀ v‖ * ‖(F : V → ℂ) v‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint (ae_of_all _ hpt)
    _ ≤ _ := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by rw [h₂]; exact ψ₀.memLp 2) (by rw [h₂]; exact hF)
    _ = weightedTestNorm w φ * ‖u‖ := by rw [hnorm]; rfl

private theorem norm_phaseFourierCoeff_le (w : ℝ) (n : Fin 3 → ℤ) (a : PhaseL2 0 w) :
    ‖phaseFourierCoeff 0 w n a‖ ≤ ‖a‖ := by
  have h : ‖phaseFourierCoeff 0 w n‖ ≤ 1 := by
    rw [phaseFourierCoeff_eq_torusModeCoeff]
    exact norm_torusModeCoeff_le n
  simpa using (phaseFourierCoeff 0 w n).le_of_opNorm_le h a

/-- The moment as the velocity integral against the Fourier coefficient. -/
theorem PhaseSobolev.moment_eq_integral_coeff (f : PhaseSobolev 0 m₀ k) (n : Fin 3 → ℤ)
    (ψ : S) : f.moment n ψ = ∫ v, ψ v * velocityRepresentative
      (phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.derivative none)) v :=
  toDistribution_apply_eq_integral_velocityRepresentative _ _

/-- The moments of the cutoffs `χ_j φ` are bounded uniformly in `j`. -/
theorem PhaseSobolev.norm_moment_cutoffTest_le (f : PhaseSobolev 0 m₀ k) (n : Fin 3 → ℤ)
    (φ : S) (j : ℕ) :
    ‖f.moment n (cutoffTest j φ)‖ ≤ weightedTestNorm (derivativeWeight m₀ k none) φ * ‖f‖ := by
  rw [f.moment_eq_integral_coeff]
  refine (norm_integral_mul_velocityRepresentative_le _ φ
    fun v => ?_).trans ?_
  · rw [cutoffTest_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Landau.cutoff_nonneg j v)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Landau.cutoff_le_one j v)
  · have h₀ : 0 ≤ weightedTestNorm (derivativeWeight m₀ k none) φ := by
      unfold weightedTestNorm
      positivity
    gcongr
    exact (norm_phaseFourierCoeff_le _ n _).trans (PiLp.norm_apply_le f.val none)

/-- The moments of the cutoffs converge. -/
theorem PhaseSobolev.tendsto_moment_cutoffTest (f : PhaseSobolev 0 m₀ k) (n : Fin 3 → ℤ)
    (φ : S) : Tendsto (fun j => f.moment n (cutoffTest j φ)) atTop (𝓝 (f.moment n φ)) := by
  simp_rw [f.moment_eq_integral_coeff]
  let u := phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.derivative none)
  refine tendsto_integral_of_dominated_convergence (fun v => ‖φ v * velocityRepresentative u v‖)
    (fun j => (integrable_mul_velocityRepresentative u (cutoffTest j φ)).aestronglyMeasurable)
    (integrable_mul_velocityRepresentative u φ).norm (fun j => ae_of_all _ fun v => ?_)
    (ae_of_all _ fun v => (tendsto_cutoffTest φ v).mul_const _)
  rw [cutoffTest_apply, mul_assoc, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Landau.cutoff_nonneg j v)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Landau.cutoff_le_one j v)

/-- The transport test commutes with the velocity cutoff. -/
theorem transportTest_cutoffTest (n : Fin 3 → ℤ) (j : ℕ) (φ : S) :
    transportTest n (cutoffTest j φ) = cutoffTest j (transportTest n φ) := by
  ext v
  simp only [transportTest_apply, cutoffTest_apply]
  ring

/-! ### Collision moments of cutoff tests -/

/-- The collision moments of the cutoffs are bounded uniformly in `j`, and converge. -/
theorem PhaseSobolev.exists_collisionMoment_cutoffTest (hK : AMSYKernel K s γ)
    (hkw : 9 / 2 < k) (n : Fin 3 → ℤ) (φ : S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : PhaseSobolev 0 m₀ k,
      (∀ j, ‖collisionMoment K n (cutoffTest j φ) f.density f.density‖ ≤ A * (1 + ‖f‖ ^ 2)) ∧
      Tendsto (fun j => collisionMoment K n (cutoffTest j φ) f.density f.density) atTop
        (𝓝 (collisionMoment K n φ f.density f.density)) := by
  obtain ⟨B, hB⟩ := hK.tail
  obtain ⟨C₀, C₁, L, hχ⟩ := exists_isCollisionTest_cutoffTest φ
  obtain ⟨M, c, hM, hc, hbd⟩ := PhaseSobolev.exists_weakCollision_density_bound (m₀ := m₀)
    hB hK.measurable_kin hK.s_lt_one hK.γ_pos.le hK.γ_le_one hK.kin_eq hkw
  obtain ⟨_, _, _, _, hmom⟩ := PhaseSobolev.exists_bracket_density_bound (m₀ := m₀) hkw
  let D := collisionTestConst B s C₀ C₁ L
  have hD : 0 ≤ D := collisionTestConst_nonneg hK.s_lt_one
    ((norm_nonneg _).trans ((hχ 0).bound_fderiv 0))
  let μP := (volume : Measure Position) Set.univ
  refine ⟨D * (2 * M ^ 2 * μP.toReal + 2 * c ^ 2), by positivity, fun f => ?_⟩
  let a := f.derivative none
  let e (θ : Position) := UnitAddTorus.mFourier (-n) θ
  have he (θ : Position) : ‖e θ‖ ≤ 1 :=
    ((UnitAddTorus.mFourier (-n)).norm_coe_le_norm θ).trans UnitAddTorus.mFourier_norm.le
  have hg : MemLp (fun θ => M + c * ‖a θ‖) 2 (volume : Measure Position) :=
    (memLp_const M).add ((Lp.memLp a).norm.const_mul c)
  have hgi : Integrable (fun θ => (M + c * ‖a θ‖) ^ 2) (volume : Measure Position) :=
    (memLp_two_iff_integrable_sq hg.1).1 hg
  have hpt (j : ℕ) (θ : Position) :
      ‖e θ * weakCollision K (f.density θ) (f.density θ) (cutoffTest j φ)‖ ≤
        D * (M + c * ‖a θ‖) ^ 2 := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (he θ) |>.trans (hbd f θ (hχ j))
  have hsq : (∫ θ, ‖a θ‖ ^ 2) = ‖a‖ ^ 2 := by
    have h := (Lp.memLp a).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [Lp.norm_def, h, ENNReal.toReal_ofReal (by positivity)]
    norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
    norm_num
  have hint : (∫ θ, D * (M + c * ‖a θ‖) ^ 2) ≤
      D * (2 * M ^ 2 * μP.toReal + 2 * c ^ 2) * (1 + ‖f‖ ^ 2) := by
    have ha2 : Integrable (fun θ => ‖a θ‖ ^ 2) (volume : Measure Position) :=
      (memLp_two_iff_integrable_sq (Lp.memLp a).norm.1).1 (Lp.memLp a).norm
    rw [integral_const_mul]
    have h₁ : (∫ θ, (M + c * ‖a θ‖) ^ 2) ≤ ∫ θ, (2 * M ^ 2 + 2 * c ^ 2 * ‖a θ‖ ^ 2) :=
      integral_mono hgi ((integrable_const _).add (ha2.const_mul _)) fun θ => by
        nlinarith [sq_nonneg (M - c * ‖a θ‖)]
    rw [integral_add (integrable_const _) (ha2.const_mul _), integral_const, smul_eq_mul,
      integral_const_mul, hsq] at h₁
    have hμ : (μP.toReal) = ((volume : Measure Position).real Set.univ) := rfl
    have hfa : ‖a‖ ≤ ‖f‖ := PiLp.norm_apply_le f.val none
    have hμ₀ : 0 ≤ μP.toReal := ENNReal.toReal_nonneg
    rw [mul_assoc D]
    gcongr
    calc (∫ θ, (M + c * ‖a θ‖) ^ 2)
        ≤ (volume : Measure Position).real Set.univ * (2 * M ^ 2) + 2 * c ^ 2 * ‖a‖ ^ 2 := h₁
      _ ≤ (2 * M ^ 2 * μP.toReal + 2 * c ^ 2) * (1 + ‖f‖ ^ 2) := by
        rw [← hμ]
        have : ‖a‖ ^ 2 ≤ ‖f‖ ^ 2 := by gcongr
        have h₁ : 0 ≤ M ^ 2 * μP.toReal * ‖f‖ ^ 2 := by positivity
        have h₂ : c ^ 2 * ‖a‖ ^ 2 ≤ c ^ 2 * ‖f‖ ^ 2 := by gcongr
        nlinarith [sq_nonneg c]
  refine ⟨fun j => ?_, ?_⟩
  · unfold collisionMoment
    refine (norm_integral_le_of_norm_le (hgi.const_mul D) (ae_of_all _ (hpt j))).trans ?_
    exact hint
  · unfold collisionMoment
    refine tendsto_integral_of_dominated_convergence _
      (fun j => ((f.integrable_weakCollision_density hK hkw n (cutoffTest j φ)).1.bdd_mul
        (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
        (ae_of_all _ he)).aestronglyMeasurable)
      (hgi.const_mul D) (fun j => ae_of_all _ (hpt j)) (ae_of_all _ fun θ => ?_)
    exact (tendsto_weakCollision_cutoffTest hB hK.measurable_kin hK.s_lt_one hK.γ_pos.le
      hK.γ_le_one hK.kin_eq φ (hmom f θ).1 (hmom f θ).1).const_mul _


/-! ### Assembly -/

variable {T : ℝ} {f₀ : PhaseSobolev 0 m₀ k} {f : ℝ → PhaseSobolev 0 m₀ k}

private theorem integrable_modeIntegrand (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k)
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))) (n : Fin 3 → ℤ) (ψ : S) (η : 𝓢(ℝ, ℝ))
    (hη : HasCompactSupport η) :
    Integrable (fun t => Complex.ofReal (deriv (η : ℝ → ℝ) t) * (f t).moment n ψ +
      (η t : ℂ) * ((f t).moment n (transportTest n ψ) +
        collisionMoment K n ψ (f t).density (f t).density)) (volume.restrict (Ioo 0 T)) := by
  have hdc : Continuous (deriv (η : ℝ → ℝ)) := (η.smooth 1).continuous_deriv le_rfl
  obtain ⟨Cd, hCd⟩ := hdc.bounded_above_of_compact_support hη.deriv
  obtain ⟨Ce, hCe⟩ := η.continuous.bounded_above_of_compact_support hη
  have hη'm := (Complex.continuous_ofReal.comp hdc).aestronglyMeasurable
    (μ := volume.restrict (Ioo (0 : ℝ) T))
  have hηm := (Complex.continuous_ofReal.comp η.continuous).aestronglyMeasurable
    (μ := volume.restrict (Ioo (0 : ℝ) T))
  have hη'b : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ‖((deriv (η : ℝ → ℝ) t : ℝ) : ℂ)‖ ≤ Cd :=
    ae_of_all _ fun t => by rw [Complex.norm_real]; exact hCd t
  have hηb : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ‖(η t : ℂ)‖ ≤ Ce :=
    ae_of_all _ fun t => by rw [Complex.norm_real]; exact hCe t
  exact ((integrableOn_moment hf n ψ).bdd_mul hη'm hη'b).add
    (((integrableOn_moment hf n (transportTest n ψ)).add
      (integrableOn_collisionMoment hK hkw hf n ψ)).bdd_mul hηm hηb)

/-- **Paper ⇒ mode.** A solution of the paper weak formulation with real initial datum in
`Y_l`, `l > 9/2`, is a mode-wise weak solution. -/
theorem isWeakSolution_of_isPaperWeakSolution (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k)
    (hf₀ : f₀.IsReal) (hp : IsPaperWeakSolution K T f₀ f) : IsWeakSolution K T f₀ f := by
  have hf := hp.1
  refine ⟨hp.1, hp.2.1, fun n φ => ⟨ae_of_all _ fun t =>
    ((f t).integrable_weakCollision_density hK hkw n φ).1,
    integrableOn_collisionMoment hK hkw hf n φ, fun η hη hηT => ?_⟩⟩
  change modeResidual K T f₀ f n φ η = 0
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hzero (j : ℕ) : modeResidual K T f₀ f n (cutoffTest j φ) η = 0 :=
    modeResidual_eq_zero_of_isPaperWeakSolution hK hkw hf₀ hp n _
      (hasCompactSupport_cutoffTest j φ) η hη hηT
  -- the essential bound of `f`
  have hfin : eLpNormEssSup f ν ≠ ⊤ := by rw [← eLpNorm_exponent_top]; exact hf.2.ne
  let R := (eLpNormEssSup f ν).toReal
  have hR : ∀ᵐ t ∂ν, ‖f t‖ ≤ R := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with t ht
    simpa only [toReal_enorm] using ENNReal.toReal_mono hfin ht
  have hR₀ : 0 ≤ R := ENNReal.toReal_nonneg
  -- bounds on the time test
  have hdc : Continuous (deriv (η : ℝ → ℝ)) := (η.smooth 1).continuous_deriv le_rfl
  obtain ⟨Cd, hCd⟩ := hdc.bounded_above_of_compact_support hη.deriv
  obtain ⟨Ce, hCe⟩ := η.continuous.bounded_above_of_compact_support hη
  have hCd₀ : 0 ≤ Cd := (norm_nonneg _).trans (hCd 0)
  have hCe₀ : 0 ≤ Ce := (norm_nonneg _).trans (hCe 0)
  obtain ⟨A, hA₀, hA⟩ := PhaseSobolev.exists_collisionMoment_cutoffTest (m₀ := m₀) hK hkw n φ
  let w := derivativeWeight m₀ k none
  have hP₀ : 0 ≤ weightedTestNorm w φ := by unfold weightedTestNorm; positivity
  have hP₁ : 0 ≤ weightedTestNorm w (transportTest n φ) := by
    unfold weightedTestNorm; positivity
  let bound : ℝ := Cd * (weightedTestNorm w φ * R) +
    Ce * (weightedTestNorm w (transportTest n φ) * R + A * (1 + R ^ 2))
  have htime : Tendsto (fun j => ∫ t in Ioo 0 T,
      Complex.ofReal (deriv (η : ℝ → ℝ) t) * (f t).moment n (cutoffTest j φ) +
        (η t : ℂ) * ((f t).moment n (transportTest n (cutoffTest j φ)) +
          collisionMoment K n (cutoffTest j φ) (f t).density (f t).density)) atTop
      (𝓝 (∫ t in Ioo 0 T, Complex.ofReal (deriv (η : ℝ → ℝ) t) * (f t).moment n φ +
        (η t : ℂ) * ((f t).moment n (transportTest n φ) +
          collisionMoment K n φ (f t).density (f t).density))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => bound)
      (fun j => (integrable_modeIntegrand hK hkw hf n (cutoffTest j φ) η hη).aestronglyMeasurable)
      (integrable_const _) (fun j => ?_) (ae_of_all _ fun t => ?_)
    · filter_upwards [hR] with t ht
      have hf₀' : 0 ≤ ‖f t‖ := norm_nonneg _
      rw [transportTest_cutoffTest]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      have h₁ := (f t).norm_moment_cutoffTest_le n φ j
      have h₂ := (f t).norm_moment_cutoffTest_le n (transportTest n φ) j
      have h₃ := (hA (f t)).1 j
      have h₄ : ‖(f t).moment n (cutoffTest j (transportTest n φ)) +
          collisionMoment K n (cutoffTest j φ) (f t).density (f t).density‖ ≤
          weightedTestNorm w (transportTest n φ) * R + A * (1 + R ^ 2) := by
        refine (norm_add_le _ _).trans (add_le_add (h₂.trans ?_) (h₃.trans ?_))
        · gcongr
        · gcongr
      have h₅ : ‖(f t).moment n (cutoffTest j φ)‖ ≤ weightedTestNorm w φ * R :=
        h₁.trans (by gcongr)
      exact add_le_add (mul_le_mul (hCd t) h₅ (norm_nonneg _) hCd₀)
        (mul_le_mul (hCe t) h₄ (norm_nonneg _) hCe₀)
    · simp_rw [transportTest_cutoffTest]
      exact ((f t).tendsto_moment_cutoffTest n φ).const_mul _ |>.add
        ((((f t).tendsto_moment_cutoffTest n (transportTest n φ)).add
          ((hA (f t)).2)).const_mul _)
  have hlim : Tendsto (fun j => modeResidual K T f₀ f n (cutoffTest j φ) η) atTop
      (𝓝 (modeResidual K T f₀ f n φ η)) :=
    htime.add ((f₀.tendsto_moment_cutoffTest n φ).const_mul _)
  simp_rw [hzero] at hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

end KineticTheory.Boltzmann.AMSY
