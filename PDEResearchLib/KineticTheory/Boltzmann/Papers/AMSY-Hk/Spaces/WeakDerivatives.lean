import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakForm
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.WeakDeriv

/-! # Weak spatial derivatives of velocity-tested phase Sobolev fields -/

open MeasureTheory TopologicalSpace PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The real Euclidean space of dimension `3`. -/
local notation "X" => EuclideanSpace ℝ (Fin 3)

/-- Evaluation of the velocity distribution on a fixed Schwartz test, as a continuous linear
functional. -/
private def velocityTestCLM (s w : ℝ) (φ : S) :
    WeightedBesselPotentialSpace (Vel 3) ℂ s w 2 →L[ℂ] ℂ :=
  { toFun := fun u => u.toDistribution φ
    map_add' := fun u v => by rw [WeightedBesselPotentialSpace.toDistribution_add]; rfl
    map_smul' := fun c u => by rw [WeightedBesselPotentialSpace.toDistribution_smul]; rfl
    cont := (continuous_eval_const φ).comp WeightedBesselPotentialSpace.continuous_toDistribution }

/-- Evaluate a velocity distribution against a Schwartz test while retaining
its spatial square-integrability. -/
def PhaseSobolev.testComponent {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : PhaseSobolev s m₀ k) (a : SpatialDerivative) (φ : S) :
    Lp ℂ 2 (volume : Measure Position) :=
  (velocityTestCLM s (derivativeWeight m₀ k a) φ).compLpL 2 volume (f.derivative a)

theorem PhaseSobolev.coeFn_testComponent {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : PhaseSobolev s m₀ k) (a : SpatialDerivative) (φ : S) :
    (⇑(f.testComponent a φ)) =ᵐ[volume]
      fun x => (f.derivative a x).toDistribution φ :=
  (velocityTestCLM s (derivativeWeight m₀ k a) φ).coeFn_compLpL (f.derivative a)

/-- `UnitAddTorus.mFourierCoeff (⇑(f.testComponent a φ)) n` equals `(phaseFourierCoeff s
(derivativeWeight m₀ k a) n (f.component a)).toDistribution φ`. -/
theorem coefficient_testComponent {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : PhaseSobolev s m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ) (φ : S) :
    UnitAddTorus.mFourierCoeff (⇑(f.testComponent a φ)) n =
      (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.derivative a)).toDistribution φ := by
  let L := velocityTestCLM s (derivativeWeight m₀ k a) φ
  rw [phaseFourierCoeff_eq]
  unfold UnitAddTorus.mFourierCoeff
  change (∫ x : Position, UnitAddTorus.mFourier (-n) x • f.testComponent a φ x) =
    L (∫ x : Position, UnitAddTorus.mFourier (-n) x • f.derivative a x)
  have hf : Integrable (⇑(f.derivative a)) (volume : Measure Position) :=
    (Lp.memLp (f.derivative a)).integrable (by norm_num)
  have hφ : Integrable (fun x : Position =>
      UnitAddTorus.mFourier (-n) x • f.derivative a x) := by
    refine hf.norm.mono'
      ((UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.smul
        hf.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have h := ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier (-n)) x
    rw [UnitAddTorus.mFourier_norm] at h
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  rw [← L.integral_comp_comm hφ]
  apply integral_congr_ae
  filter_upwards [f.coeFn_testComponent a φ] with x hx
  change f.testComponent a φ x = L (f.derivative a x) at hx
  rw [hx, map_smul]

/-- The weak and dissipative phase Sobolev fields describe the same spatial Fourier
coefficients as velocity distributions. -/
def PhaseSobolev.SameFunction {s t k l : ℝ} {m₀ : ℝ≥0}
    (f : PhaseSobolev s m₀ k) (g : PhaseSobolev t m₀ l) : Prop :=
  ∀ n : Fin 3 → ℤ,
    (phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.derivative none)).toDistribution =
      (phaseFourierCoeff t (derivativeWeight m₀ l none) n (g.derivative none)).toDistribution

/-- Almost-everywhere agreement of the velocity distributions gives
agreement of the top coefficients, as required for the energy pairing. -/
theorem PhaseSobolev.sameFunction_of_ae_eq {s t k l : ℝ} {m₀ : ℝ≥0}
    {f : PhaseSobolev s m₀ k} {g : PhaseSobolev t m₀ l}
    (h : ∀ᵐ x : Position ∂volume, (f.derivative none x).toDistribution =
      (g.derivative none x).toDistribution) : f.SameFunction g := by
  intro n
  apply ContinuousLinearMap.ext
  intro φ
  have he : UnitAddTorus.mFourierCoeff (⇑(f.testComponent none φ)) n =
      UnitAddTorus.mFourierCoeff (⇑(g.testComponent none φ)) n := by
    unfold UnitAddTorus.mFourierCoeff
    apply integral_congr_ae
    filter_upwards [f.coeFn_testComponent none φ, g.coeFn_testComponent none φ, h]
      with x hf hg hx
    rw [hf, hg, hx]
  exact (coefficient_testComponent f none n φ).symm.trans
    (he.trans (coefficient_testComponent g none n φ))

theorem PhaseSobolev.mFourierCoeff_testComponent {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : PhaseSobolev s m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ) (φ : S) :
    UnitAddTorus.mFourierCoeff (⇑(f.testComponent a φ)) n =
      a.symbol n * UnitAddTorus.mFourierCoeff (⇑(f.testComponent none φ)) n := by
  rw [coefficient_testComponent, coefficient_testComponent,
    f.toDistribution_phaseFourierCoeff_derivative]
  rfl

/-- The tensor moment is the iterated physical pairing of the perturbation
representative against the spatial character and the velocity test. -/
theorem PhaseSobolev.moment_eq_integral_velocityRepresentative {m₀ : ℝ≥0} {k : ℝ}
    (f : PhaseSobolev 0 m₀ k) (n : Fin 3 → ℤ) (φ : S) :
    f.moment n φ = ∫ x : Position, UnitAddTorus.mFourier (-n) x *
      ∫ v, φ v * velocityRepresentative (f.derivative none x) v := by
  rw [PhaseSobolev.moment, ← coefficient_testComponent]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [f.coeFn_testComponent none φ] with x hx
  rw [hx, toDistribution_apply_eq_integral_velocityRepresentative, smul_eq_mul]

/-- A separated velocity and spatial Fourier test on a phase component. -/
def phaseMomentCLM (w : ℝ) (n : Fin 3 → ℤ) (φ : S) : PhaseL2 0 w →L[ℂ] ℂ :=
  (velocityTestCLM 0 w φ).comp (phaseFourierCoeff 0 w n)

end KineticTheory.Boltzmann.AMSY
