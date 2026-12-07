import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.ModeOperator

/-! # Transport cancellation in the energy test -/

open MeasureTheory PDEResLib
open scoped SchwartzMap InnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ 0`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ 0

/-- The transport in the weak Fourier test is the same multiplier used
for the generator on each spatial mode. -/
theorem transportTest_eq_transportSchwartz (n : Fin 3 → ℤ) (φ : 𝓢(V, ℂ)) :
    transportTest n φ = transportSchwartz n φ := by
  ext v
  rw [transportSchwartz_apply, transportSymbol, inner_waveVector]
  simp only [transportTest, sum_apply, smul_apply, smul_eq_mul,
    FourierSchwartz.coordMul_apply, PiLp.zero_apply, sub_zero]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `BesselPotentialSpace.besselLp (BesselPotentialSpace.ofSchwartz φ : BesselPotentialSpace V ℂ 0
2)` equals `φ.toLp 2 volume`. -/
private theorem besselLp_ofSchwartz_zero (φ : 𝓢(V, ℂ)) :
    BesselPotentialSpace.besselLp (BesselPotentialSpace.ofSchwartz φ :
      BesselPotentialSpace V ℂ 0 2) = φ.toLp 2 volume := by
  have he : (BesselPotentialSpace.ofSchwartz φ : BesselPotentialSpace V ℂ 0 2) =
      BesselPotentialSpace.ofLp (φ.toLp 2 volume) := by
    apply BesselPotentialSpace.toDistribution_injective
    rw [BesselPotentialSpace.toDistribution_ofSchwartz,
      BesselPotentialSpace.toDistribution_ofLp_zero, Lp.toTemperedDistribution_toLp_eq]
  rw [he, BesselPotentialSpace.besselLp_ofLp]

/-- The real part of the weighted transport pairing vanishes on each
Schwartz velocity coefficient, at any polynomial energy weight. -/
theorem re_inner_weighted_transportTest_self (w : ℝ) (n : Fin 3 → ℤ) (φ : 𝓢(V, ℂ)) :
    (⟪(WeightedBesselPotentialSpace.ofSchwartz (transportTest n φ) : H w 2),
      (WeightedBesselPotentialSpace.ofSchwartz φ : H w 2)⟫_ℂ).re = 0 := by
  let U := SchwartzMap.smulLeftCLM ℂ (bracketWeight w) φ
  have hcomm : SchwartzMap.smulLeftCLM ℂ (bracketWeight w) (transportTest n φ) =
      transportSchwartz n U := by
    ext v
    rw [transportTest_eq_transportSchwartz, smulLeftCLM_bracketWeight_apply,
      transportSchwartz_apply, transportSchwartz_apply]
    simp only [U, smulLeftCLM_bracketWeight_apply, Complex.real_smul]
    ring
  rw [WeightedBesselPotentialSpace.inner_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz, hcomm, BesselPotentialSpace.inner_def,
    besselLp_ofSchwartz_zero, besselLp_ofSchwartz_zero]
  rw [← transportOp_toLp n U]
  exact re_inner_transportOp_self n ⟨U.toLp 2 volume, toLp_mem_transportOp_domain n U⟩

/-- In the weighted velocity inner product a Schwartz coefficient tests the
underlying distribution against the conjugated coefficient times the square
of the energy weight. -/
theorem inner_weighted_ofSchwartz_left {w : ℝ} (φ : 𝓢(Vel 3, ℂ))
    (u : WeightedBesselPotentialSpace (Vel 3) ℂ 0 w 2) :
    ⟪(WeightedBesselPotentialSpace.ofSchwartz φ :
      WeightedBesselPotentialSpace (Vel 3) ℂ 0 w 2), u⟫_ℂ =
      u.toDistribution (SchwartzMap.smulLeftCLM ℂ (bracketWeight (w + w))
        (SchwartzMap.conjCLM φ)) := by
  let ψ := SchwartzMap.smulLeftCLM ℂ (bracketWeight w) φ
  rw [WeightedBesselPotentialSpace.inner_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    BesselPotentialSpace.inner_def, besselLp_ofSchwartz_zero,
    toDistribution_apply_eq_integral_velocityRepresentative, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ψ.coeFn_toLp 2 volume] with v hv
  change ⟪ψ.toLp 2 volume v, BesselPotentialSpace.besselLp u.toBessel v⟫_ℂ = _
  rw [hv, ← bracketWeight_mul_velocityRepresentative u v, RCLike.inner_apply]
  simp only [ψ, smulLeftCLM_bracketWeight_apply, SchwartzMap.conjCLM_apply, Complex.real_smul,
    map_mul, ← bracketWeight_eq]
  have hconj : (starRingEnd ℂ) (bracketWeight w v) = bracketWeight w v := by
    rw [bracketWeight_eq, Complex.conj_ofReal]
  have h := congrFun (bracketWeight_mul_bracketWeight (E := Vel 3) w w) v
  change bracketWeight w v * bracketWeight w v = bracketWeight (w + w) v at h
  rw [hconj, ← h]
  ring

/-- The order-zero representative recovers a Schwartz coefficient almost everywhere. -/
theorem velocityRepresentative_ofSchwartz {w : ℝ} (φ : 𝓢(V, ℂ)) :
    (velocityRepresentative (WeightedBesselPotentialSpace.ofSchwartz φ :
      H w 2)) =ᵐ[volume] φ := by
  let P := SchwartzMap.smulLeftCLM ℂ (bracketWeight w) φ
  let u : H w 2 := WeightedBesselPotentialSpace.ofSchwartz φ
  have h : BesselPotentialSpace.besselLp u.toBessel = P.toLp 2 volume := by
    rw [show u.toBessel = BesselPotentialSpace.ofSchwartz P from
      WeightedBesselPotentialSpace.toBessel_ofSchwartz φ, besselLp_ofSchwartz_zero]
  filter_upwards [P.coeFn_toLp 2 volume] with v hv
  have hw : bracketWeight w v ≠ 0 := by
    rw [bracketWeight_eq]
    exact Complex.ofReal_ne_zero.mpr (bracket_rpow_pos v w).ne'
  change velocityRepresentative u v = φ v
  apply mul_left_cancel₀ hw
  rw [bracketWeight_mul_velocityRepresentative, h, hv]
  exact SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight w) φ v

end KineticTheory.Boltzmann.AMSY
