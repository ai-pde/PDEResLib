import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointProfileNorms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianReal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure

/-! # Reality of the Gaussian summand in the polynomial spaces -/

open Filter MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- The Gaussian velocity embedding of real data represents a real distribution. -/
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

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Reality of the zeroth Gaussian component gives a real polynomial
embedding at every velocity weight needed for (S1) and (E2). -/
theorem gaussianSpatialEmbedding_isReal_of_top (m₀ : ℝ≥0) (k : ℝ)
    (u : GaussianSpatialSpace)
    (hu : gaussianPhaseConj (u.component none) = u.component none) :
    (gaussianSpatialEmbedding m₀ k u).IsReal := by
  let q := gaussianSpatialEmbedding m₀ k u
  let w := derivativeWeight m₀ k none
  let J := gaussianEmbedding 3 w
  have hcomp : q.component none = J.compLpL 2 volume (u.component none) :=
    gaussianSpatialEmbedding_component m₀ k u none
  have hTop : ∀ᵐ x : Position ∂volume, (q.component none x).toDistribution.IsReal := by
    rw [hcomp]
    filter_upwards [J.coeFn_compLpL (u.component none), ae_im_gaussianPhase_eq_zero hu]
      with x he hx
    rw [he]
    exact gaussianVelocityEmbedding_isReal w (u.component none x) hx
  apply WeightedJet.conjugation_eq_self_iff.1
  apply WeightedJet.component_none_injective
  rw [WeightedJet.component_conjugation, phaseConjugation_eq_self_iff.2 hTop]

set_option maxHeartbeats 575000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Reality of a polynomial field follows from its zeroth component,
which determines every other spatial derivative. -/
theorem WeightedJet.isReal_of_top_distributions {s k : ℝ} {m₀ : ℝ≥0}
    (f : WeightedJet s m₀ k)
    (hf : ∀ᵐ x : Position ∂volume, (f.component none x).toDistribution.IsReal) :
    f.IsReal := by
  apply WeightedJet.conjugation_eq_self_iff.1
  apply WeightedJet.component_none_injective
  rw [WeightedJet.component_conjugation, phaseConjugation_eq_self_iff.2 hf]

set_option maxHeartbeats 675000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Two weighted realizations with the same top velocity distributions
have the same physical Fourier data. -/
theorem WeightedJet.sameTopCoeffs_of_top_distributions {s t k l : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ t) (hk : k ≤ l) (f : WeightedJet s m₀ k) (g : WeightedJet t m₀ l)
    (he : ∀ᵐ x : Position ∂volume, (f.component none x).toDistribution =
      (g.component none x).toDistribution) : f.SameTopCoeffs g := by
  let I := WeightedJet.inclusion (m₀ := m₀) hs hk
  have hf : (I g).component none = f.component none := by
    apply Lp.ext
    filter_upwards [he, g.toDistribution_component_inclusion hs hk none] with x hx hI
    exact WeightedBesselPotentialSpace.toDistribution_injective (hI.trans hx.symm)
  have h : I g = f := WeightedJet.component_none_injective s m₀ k hf
  intro n
  rw [← h]
  exact WeightedJet.toDistribution_coeff_inclusion hs hk g none n

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The Gaussian summand has common physical Fourier data at the two
polynomial weights used in its mixed collision with the background. -/
theorem gaussianSpatialEmbedding_sameTopCoeffs {m₀ : ℝ≥0} {k l : ℝ} (hkl : k ≤ l)
    (u : GaussianSpatialSpace) :
    (gaussianSpatialEmbedding m₀ k u).SameTopCoeffs (gaussianSpatialEmbedding m₀ l u) := by
  apply WeightedJet.sameTopCoeffs_of_top_distributions le_rfl hkl
  let w := derivativeWeight m₀ k none
  let z := derivativeWeight m₀ l none
  let f := u.component none
  let I := gaussianEmbedding 3 w
  let J := gaussianEmbedding 3 z
  have he (q : ℝ) :
      (gaussianSpatialEmbedding m₀ q u).component none =
        (gaussianEmbedding 3 (derivativeWeight m₀ q none)).compLpL 2 volume f :=
    gaussianSpatialEmbedding_component m₀ q u none
  have hk : ⇑((gaussianSpatialEmbedding m₀ k u).component none) =ᵐ[volume] fun x => I (f x) :=
    (he k).symm ▸ I.coeFn_compLpL f
  have hl : ⇑((gaussianSpatialEmbedding m₀ l u).component none) =ᵐ[volume] fun x => J (f x) :=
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
