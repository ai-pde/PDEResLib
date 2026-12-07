import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakForm
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.WeakDeriv

/-! # Weak spatial derivatives of velocity-tested jets -/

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
def WeightedJet.testComponent {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet s m₀ k) (a : SpatialDerivative) (φ : S) :
    Lp ℂ 2 (volume : Measure Position) :=
  (velocityTestCLM s (derivativeWeight m₀ k a) φ).compLpL 2 volume (f.component a)

/-- The underlying function of `f.testComponent a φ` agrees with the map `fun x => (f.component a
x).toDistribution φ` almost everywhere with respect to `volume`. -/
theorem WeightedJet.coeFn_testComponent {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet s m₀ k) (a : SpatialDerivative) (φ : S) :
    (⇑(f.testComponent a φ)) =ᵐ[volume]
      fun x => (f.component a x).toDistribution φ :=
  (velocityTestCLM s (derivativeWeight m₀ k a) φ).coeFn_compLpL (f.component a)

/-- `UnitAddTorus.mFourierCoeff (⇑(f.testComponent a φ)) n` equals `(phaseFourierCoeff s
(derivativeWeight m₀ k a) n (f.component a)).toDistribution φ`. -/
theorem coefficient_testComponent {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet s m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ) (φ : S) :
    UnitAddTorus.mFourierCoeff (⇑(f.testComponent a φ)) n =
      (phaseFourierCoeff s (derivativeWeight m₀ k a) n (f.component a)).toDistribution φ := by
  let L := velocityTestCLM s (derivativeWeight m₀ k a) φ
  rw [phaseFourierCoeff_eq]
  unfold UnitAddTorus.mFourierCoeff
  change (∫ x : Position, UnitAddTorus.mFourier (-n) x • f.testComponent a φ x) =
    L (∫ x : Position, UnitAddTorus.mFourier (-n) x • f.component a x)
  have hf : Integrable (⇑(f.component a)) (volume : Measure Position) :=
    (Lp.memLp (f.component a)).integrable (by norm_num)
  have hφ : Integrable (fun x : Position =>
      UnitAddTorus.mFourier (-n) x • f.component a x) := by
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
  change f.testComponent a φ x = L (f.component a x) at hx
  rw [hx, map_smul]

/-- The weak and dissipative jets describe the same spatial Fourier
coefficients as velocity distributions. -/
def WeightedJet.SameTopCoeffs {s t k l : ℝ} {m₀ : ℝ≥0}
    (f : WeightedJet s m₀ k) (g : WeightedJet t m₀ l) : Prop :=
  ∀ n : Fin 3 → ℤ,
    (phaseFourierCoeff s (derivativeWeight m₀ k none) n (f.component none)).toDistribution =
      (phaseFourierCoeff t (derivativeWeight m₀ l none) n (g.component none)).toDistribution

set_option synthInstance.maxHeartbeats 150000 in
/-- Almost-everywhere agreement of the velocity distributions gives
agreement of the top coefficients, as required for the energy pairing. -/
theorem WeightedJet.sameTopCoeffs_of_ae_eq {s t k l : ℝ} {m₀ : ℝ≥0}
    {f : WeightedJet s m₀ k} {g : WeightedJet t m₀ l}
    (h : ∀ᵐ x : Position ∂volume, (f.component none x).toDistribution =
      (g.component none x).toDistribution) : f.SameTopCoeffs g := by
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

/-- `UnitAddTorus.mFourierCoeff (⇑(f.testComponent a φ)) n` equals `a.symbol n *
UnitAddTorus.mFourierCoeff (⇑(f.testComponent none φ)) n`. -/
theorem WeightedJet.mFourierCoeff_testComponent {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet s m₀ k) (a : SpatialDerivative) (n : Fin 3 → ℤ) (φ : S) :
    UnitAddTorus.mFourierCoeff (⇑(f.testComponent a φ)) n =
      a.symbol n * UnitAddTorus.mFourierCoeff (⇑(f.testComponent none φ)) n := by
  rw [coefficient_testComponent, coefficient_testComponent,
    f.toDistribution_phaseFourierCoeff_component]
  rfl

/-- The Fourier differentiation identity for the jet components gives the corresponding weak line
derivative in position. -/
private theorem weakLineDeriv_of_symbol {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet s m₀ k) (φ : S) (a b : SpatialDerivative) (i : Fin 3)
    (h : ∀ n : Fin 3 → ℤ, b.symbol n = (2 * Real.pi * Complex.I * (n i : ℂ)) * a.symbol n)
    (Ω : Opens X) :
    HasWeakLineDeriv volume Ω
      (fun x => (f.component a (TorusSobolev.toTorus x)).toDistribution φ)
      (EuclideanSpace.single i 1)
      (fun x => (f.component b (TorusSobolev.toTorus x)).toDistribution φ) := by
  have hweak := TorusSobolev.hasWeakLineDeriv_comp_toTorus
    (f := f.testComponent a φ) (g := f.testComponent b φ) (j := i) (fun n => by
      rw [f.mFourierCoeff_testComponent b, f.mFourierCoeff_testComponent a, h, mul_assoc]) Ω
  exact hweak.congr_ae
    ((TorusSobolev.comp_toTorus_ae_eq (f.coeFn_testComponent a φ)).filter_mono ae_restrict_le)
    ((TorusSobolev.comp_toTorus_ae_eq (f.coeFn_testComponent b φ)).filter_mono ae_restrict_le)

/-- The first-order entries of the weighted jet are weak spatial derivatives
after testing against any Schwartz velocity function. -/
theorem WeightedJet.hasWeakLineDeriv_tested {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet s m₀ k) (φ : S) (i : Fin 3) (Ω : Opens X) :
    HasWeakLineDeriv volume Ω
      (fun x => (f.component none (TorusSobolev.toTorus x)).toDistribution φ)
      (EuclideanSpace.single i 1)
      (fun x => (f.component (some (.inl i)) (TorusSobolev.toTorus x)).toDistribution φ) :=
  weakLineDeriv_of_symbol f φ none (some (.inl i)) i
    (fun _ => by simp [SpatialDerivative.symbol]) Ω

/-- The stored mixed second derivative is the weak derivative of the first
entry in either order. The first identity differentiates in the larger index. -/
theorem WeightedJet.hasWeakLineDeriv_tested_second {s : ℝ} {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet s m₀ k) (φ : S) {i j : Fin 3} (hij : i ≤ j) (Ω : Opens X) :
    HasWeakLineDeriv volume Ω
      (fun x => (f.component (some (.inl i)) (TorusSobolev.toTorus x)).toDistribution φ)
      (EuclideanSpace.single j 1)
      (fun x => (f.component (some (.inr ⟨(i, j), hij⟩))
        (TorusSobolev.toTorus x)).toDistribution φ) ∧
    HasWeakLineDeriv volume Ω
      (fun x => (f.component (some (.inl j)) (TorusSobolev.toTorus x)).toDistribution φ)
      (EuclideanSpace.single i 1)
      (fun x => (f.component (some (.inr ⟨(i, j), hij⟩))
        (TorusSobolev.toTorus x)).toDistribution φ) :=
  ⟨weakLineDeriv_of_symbol f φ (some (.inl i)) (some (.inr ⟨(i, j), hij⟩)) j
    (fun _ => by simp [SpatialDerivative.symbol, mul_comm]) Ω,
    weakLineDeriv_of_symbol f φ (some (.inl j)) (some (.inr ⟨(i, j), hij⟩)) i
      (fun _ => rfl) Ω⟩

/-- The tensor moment is the iterated physical pairing of the perturbation
representative against the spatial character and the velocity test. -/
theorem WeightedJet.moment_eq_integral_velocityRepresentative {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet 0 m₀ k) (n : Fin 3 → ℤ) (φ : S) :
    f.moment n φ = ∫ x : Position, UnitAddTorus.mFourier (-n) x *
      ∫ v, φ v * velocityRepresentative (f.component none x) v := by
  rw [WeightedJet.moment, ← coefficient_testComponent]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [f.coeFn_testComponent none φ] with x hx
  rw [hx, toDistribution_apply_eq_integral_velocityRepresentative, smul_eq_mul]

/-- A separated velocity and spatial Fourier test on a phase component. -/
def phaseMomentCLM (w : ℝ) (n : Fin 3 → ℤ) (φ : S) : PhaseL2 0 w →L[ℂ] ℂ :=
  (velocityTestCLM 0 w φ).comp (phaseFourierCoeff 0 w n)

end KineticTheory.Boltzmann.AMSY
