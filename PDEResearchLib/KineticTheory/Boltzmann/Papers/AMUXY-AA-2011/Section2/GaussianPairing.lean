import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section2.CutoffPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.WeakForm.SchwartzTruncation
/-! # The three-term identity of AA Proposition 2.4 without an angular cutoff -/
open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "P" => V × V
local notation "Z" => P × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "cS" => fun f : S => SchwartzMap.postcompCLM Complex.ofRealCLM f
local notation "q" => stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)
/-- The exact-power weak collision term converges against a Schwartz test.
The moments at the two relative powers control the compensated angular remainder. -/
private theorem tendsto_cutoffWeakCollision_power {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hk : Measurable K.kin)
    (hp : ∀ r ≥ 0, K.kin r = r ^ γ) (f g : S) (u : 𝓢(V, ℂ)) :
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) f g u)
      (𝓝[>] (0 : ℝ)) (𝓝 (weakCollision K f g u)) := by
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  have hβ : 0 < γ + 2 * s := hhard
  have h₁ := integrable_schwartz_mul_schwartz_relative_rpow f g (γ := γ + 1) (by
    simp only [Vel, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
    linarith [hK.neg_three_lt_gamma])
  have h₂ := integrable_schwartz_mul_schwartz_relative_rpow f g (γ := γ + 2 * s) (by
    simp only [Vel, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
    linarith)
  have hMeas : MeasurableSet {p : P | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hae : ∀ᵐ p : P ∂(volume.prod volume), p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae hMeas).2 (ae_of_all _ fun v =>
      ((volume : Measure V).ae_ne v).mono fun _ h => h.symm)
  have hMoment : Integrable (fun p : P => f p.2 * g p.1 *
      (K.kin ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s))))
      (volume.prod volume) := by
    refine (h₁.add h₂).congr (hae.mono fun p h => ?_)
    have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    simp only [Pi.add_apply, hp _ hr.le, mul_add, Real.rpow_add hr, Real.rpow_one]
  rw [weakCollision_eq_signedWeakCollision]
  convert hC.tendsto_signedWeakCollision_angularTruncation_schwartz_test (by decide)
    hK.s_lt_one hk f.continuous.measurable.aemeasurable
    g.continuous.measurable.aemeasurable u hMoment using 1
  funext ε
  exact Cutoff.weakCollision_eq_signedWeakCollision _ _ _ _
/-- The splitting in Proposition 2.4 for a measurable representative of
the kinetic factor. Finiteness of the first Gaussian correction suffices for
its angular limit. -/
theorem pairing_eq_gaussian_terms {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hk : Measurable K.kin)
    (hp : ∀ r ≥ 0, K.kin r = r ^ γ) (f g u : S)
    (hD : Integrable (fun x : Z => gaussianDifferenceIntegrand f g u (collisionPair x))
      K.collisionMeasure) :
    (collisionForm K f g u : ℂ) =
      weakCollision K (fun v => q v * f v) g (cS u) +
        Complex.ofReal (∫ x : Z, gaussianDifferenceIntegrand f g u (collisionPair x)
          ∂K.collisionMeasure) +
        weakCollision K (fun v => g v * u v) f (cS q) := by
  let F := SchwartzMap.smulLeftCLM ℝ (q : V → ℝ) f
  let G := SchwartzMap.smulLeftCLM ℝ (g : V → ℝ) u
  have hF : (F : V → ℝ) = fun v => q v * f v := by
    funext v
    rw [SchwartzMap.smulLeftCLM_apply_apply (q).hasTemperateGrowth, smul_eq_mul]
  have hG : (G : V → ℝ) = fun v => g v * u v := by
    funext v
    rw [SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth, smul_eq_mul]
  have hQ₁ := tendsto_cutoffWeakCollision_power hK hhard hk hp F g (cS u)
  have hQ₂ := tendsto_cutoffWeakCollision_power hK hhard hk hp G f (cS q)
  rw [hF] at hQ₁
  rw [hG] at hQ₂
  have hDiff := tendsto_integral_collisionPair_angularTruncation K hk hK.measurable_angular
    (D := gaussianDifferenceIntegrand f g u) (by simp [gaussianDifferenceIntegrand]) hD
  have hSum := (hQ₁.add (Complex.continuous_ofReal.continuousAt.tendsto.comp hDiff)).add hQ₂
  have hSymm :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hK.tendsto_symmetricPairing_schwartz f g u)
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  rw [hK.collisionForm_eq_symmetricPairing]
  refine tendsto_nhds_unique hSymm (hSum.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hIncoming := hC.integrable_incoming_schwartz_angularTruncation
    (by decide) (by simpa using hK.neg_three_lt_gamma) hk (A := 1) zero_le_one
    (fun r hr => by rw [hp r hr, one_mul]) hε f g
  have hCoe (a : S) : (cS a : V → ℂ) = fun v => (a v : ℂ) := by
    funext v
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  simpa only [Function.comp_apply, hCoe] using
    (cutoff_pairing_eq_gaussian_terms (J := K.angularTruncation ε) hk
      (K.measurable_angularTruncation_ang hK.measurable_angular ε) f g u hIncoming).symm
/-- The velocity splitting with the differentiated Maxwellian of the
Leibniz formula. The cutoff limit is taken against the same three forms. -/
theorem backgroundPairing_eq_collision_terms {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hk : Measurable K.kin)
    (hp : ∀ r ≥ 0, K.kin r = r ^ γ) (dirs : List V) (f g u : S)
    (hD : Integrable (fun x : Z =>
      backgroundDifferenceIntegrand (maxwellianDerivative dirs) f g u (collisionPair x))
      K.collisionMeasure) :
    let m := maxwellianDerivative dirs
    (backgroundCollisionPairing K m f g u : ℂ) =
      weakCollision K (fun v => m v * f v) g (cS u) +
        Complex.ofReal (∫ x : Z, backgroundDifferenceIntegrand m f g u (collisionPair x)
          ∂K.collisionMeasure) +
        weakCollision K (fun v => g v * u v) f (cS m) := by
  intro m
  let F := SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) f
  let G := SchwartzMap.smulLeftCLM ℝ (g : V → ℝ) u
  have hF : (F : V → ℝ) = fun v => m v * f v := by
    funext v
    rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, smul_eq_mul]
  have hG : (G : V → ℝ) = fun v => g v * u v := by
    funext v
    rw [SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth, smul_eq_mul]
  have hQ₁ := tendsto_cutoffWeakCollision_power hK hhard hk hp F g (cS u)
  have hQ₂ := tendsto_cutoffWeakCollision_power hK hhard hk hp G f (cS m)
  rw [hF] at hQ₁
  rw [hG] at hQ₂
  have hDiff := tendsto_integral_collisionPair_angularTruncation K hk hK.measurable_angular
    (D := backgroundDifferenceIntegrand m f g u) (by simp [backgroundDifferenceIntegrand]) hD
  have hSum := (hQ₁.add (Complex.continuous_ofReal.continuousAt.tendsto.comp hDiff)).add hQ₂
  obtain ⟨A, hA, hAmp, hDeriv⟩ := exists_maxwellianDerivative_bounds dirs
  have ht := hK.tendsto_testedCollisionT_cutoff m f g u hA hAmp hDeriv
  have hBg := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  refine tendsto_nhds_unique hBg (hSum.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hCoe (a : S) : (cS a : V → ℂ) = fun v => (a v : ℂ) := by
    funext v
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  simpa only [Function.comp_apply, hCoe] using
    (cutoff_testedCollisionT_eq_collision_terms hK hk hp hε m f g u).symm
end KineticTheory.Boltzmann.AMUXY.AA
