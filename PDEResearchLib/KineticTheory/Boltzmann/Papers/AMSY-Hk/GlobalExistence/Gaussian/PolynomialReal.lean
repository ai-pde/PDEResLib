import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.VelocityProfileNorms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Real
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure

/-! # Reality of the Gaussian summand in the polynomial spaces -/

open Filter MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "V" => Vel 3

private theorem gaussianVelocityEmbedding_isReal (w : ℝ) (u : GaussianVelocitySpace 3)
    (hu : ∀ᵐ v ∂volume, (u v).im = 0) :
    (gaussianEmbedding 3 w u).toDistribution.IsReal := by
  apply temperedConjugation_eq_self_iff.1
  ext φ
  simp only [temperedConjugation_apply, toDistribution_apply_eq_integral_velocityRepresentative]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [hu, ae_velocityRepresentative_gaussianEmbedding w u] with v hv h
  simp only [h, SchwartzMap.conjCLM_apply, map_mul, Complex.conj_ofReal]
  rw [show (starRingEnd ℂ) ((starRingEnd ℂ) (φ v)) = φ v from star_star _,
    show (starRingEnd ℂ) (u v) = u v from Complex.conj_eq_iff_im.mpr hv]

/-- Reality of the zeroth Gaussian component gives a real polynomial
embedding at every velocity weight needed for (S1) and (E2). -/
theorem gaussianSpatialEmbedding_isReal_of_top (m₀ : ℝ≥0) (k : ℝ)
    (u : GaussianSpatialSpace)
    (hu : gaussianPhaseConj (u.derivative none) = u.derivative none) :
    (gaussianSpatialEmbedding m₀ k u).IsReal := by
  let q := gaussianSpatialEmbedding m₀ k u
  let w := derivativeWeight m₀ k none
  let J := gaussianEmbedding 3 w
  have hcomp : q.derivative none = J.compLpL 2 volume (u.derivative none) :=
    gaussianSpatialEmbedding_derivative m₀ k u none
  have hTop : ∀ᵐ x : Position ∂volume, (q.derivative none x).toDistribution.IsReal := by
    rw [hcomp]
    filter_upwards [J.coeFn_compLpL (u.derivative none), ae_im_gaussianPhase_eq_zero hu]
      with x he hx
    rw [he]
    exact gaussianVelocityEmbedding_isReal w (u.derivative none x) hx
  apply PhaseSobolev.conjugation_eq_self_iff.1
  apply PhaseSobolev.derivative_none_injective
  rw [PhaseSobolev.derivative_conjugation, phaseConjugation_eq_self_iff.2 hTop]

/-- Two weighted realizations with the same top velocity distributions
have the same physical Fourier data. -/
theorem PhaseSobolev.sameFunction_of_top_distributions {s t k l : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ t) (hk : k ≤ l) (f : PhaseSobolev s m₀ k) (g : PhaseSobolev t m₀ l)
    (he : ∀ᵐ x : Position ∂volume, (f.derivative none x).toDistribution =
      (g.derivative none x).toDistribution) : f.SameFunction g := by
  let I := PhaseSobolev.inclusion (m₀ := m₀) hs hk
  have hf : (I g).derivative none = f.derivative none := by
    apply Lp.ext
    filter_upwards [he, g.toDistribution_derivative_inclusion hs hk none] with x hx hI
    exact WeightedBesselPotentialSpace.toDistribution_injective (hI.trans hx.symm)
  have h : I g = f := PhaseSobolev.derivative_none_injective s m₀ k hf
  intro n
  rw [← h]
  exact PhaseSobolev.toDistribution_coeff_inclusion hs hk g none n

/-- The Gaussian summand has common physical Fourier data at the two
polynomial weights used in its mixed collision with the background. -/
theorem gaussianSpatialEmbedding_sameFunction {m₀ : ℝ≥0} {k l : ℝ} (hkl : k ≤ l)
    (u : GaussianSpatialSpace) :
    (gaussianSpatialEmbedding m₀ k u).SameFunction (gaussianSpatialEmbedding m₀ l u) := by
  apply PhaseSobolev.sameFunction_of_top_distributions le_rfl hkl
  let w := derivativeWeight m₀ k none
  let z := derivativeWeight m₀ l none
  let f := u.derivative none
  let I := gaussianEmbedding 3 w
  let J := gaussianEmbedding 3 z
  have he (q : ℝ) :
      (gaussianSpatialEmbedding m₀ q u).derivative none =
        (gaussianEmbedding 3 (derivativeWeight m₀ q none)).compLpL 2 volume f :=
    gaussianSpatialEmbedding_derivative m₀ q u none
  have hk : ⇑((gaussianSpatialEmbedding m₀ k u).derivative none) =ᵐ[volume] fun x => I (f x) :=
    (he k).symm ▸ I.coeFn_compLpL f
  have hl : ⇑((gaussianSpatialEmbedding m₀ l u).derivative none) =ᵐ[volume] fun x => J (f x) :=
    (he l).symm ▸ J.coeFn_compLpL f
  filter_upwards [hk, hl] with x hx hy
  rw [hx, hy]
  ext φ
  rw [toDistribution_apply_eq_integral_velocityRepresentative,
    toDistribution_apply_eq_integral_velocityRepresentative]
  have h := (ae_velocityRepresentative_gaussianEmbedding w (f x)).trans
    (ae_velocityRepresentative_gaussianEmbedding z (f x)).symm
  exact integral_congr_ae (h.mono fun _ he => congrArg (_ * ·) he)

end KineticTheory.Boltzmann.AMSY
