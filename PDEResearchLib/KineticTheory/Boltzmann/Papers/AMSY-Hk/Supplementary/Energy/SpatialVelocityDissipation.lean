import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.WeightedSpatial
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation

/-! # Spatial integration of the diagonal collision terms in (6.10) -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume`. -/
local notation "N[" w "," p "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

set_option maxHeartbeats 900000 in
/-- Spatial version of the absorbed diagonal collision estimate. The
weighted test is represented by its square-integrable field `u`. -/
theorem exists_integral_diagonal_velocity_dissipation {K : CollisionKernel 3} {s γ k a c C : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hweight : (1 / 2 : ℝ) * (k - (3 + γ) / 2 - 2) ≥ 2 * 2 ^ (2 : ℕ)) :
    ∃ δ : ℝ≥0∞, ∃ β D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < β ∧ 0 < D ∧
      ∃ Q : L →L[ℝ] L →L[ℝ] ℂ,
        (∀ f h : 𝓢(V, ℝ),
          Q (weightedSchwartzToLp (k + γ / 2) 2 f) (weightedSchwartzToLp (γ / 2) 2 h) =
            weakCollision K f (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
              (SchwartzMap.postcompCLM Complex.ofRealCLM (weightedSchwartzCLM k h))) ∧
        ∀ {X : Type*} [MeasurableSpace X] (ν : Measure X) (g f : X → V → ℝ)
          (H : X → WeightedBesselPotentialSpace V ℂ s (γ / 2) 2) (u : X → L),
          let F (x : X) (v : V) := stdMaxwellian 3 v + g x v
          let W (x : X) := n[k + γ / 2,2,f x] ^ 2
          let P (x : X) := n[γ,1,f x] * n[k + γ / 2,2,g x] * n[k + γ / 2,2,f x]
          let R (x : X) := n[k,2,f x] ^ 2 + n[1 + γ,1,f x] * n[k,2,g x] * n[k,2,f x]
          Measurable (Function.uncurry g) → Measurable (Function.uncurry f) → MemLp u 2 ν →
          (∀ᵐ x ∂ν, (∀ᵐ v ∂volume, 0 ≤ F x v) ∧ N[3 + γ + 2 * s,1,g x] ≤ δ ∧
            N[k + γ / 2,2,g x] ≠ ⊤ ∧
            (BesselPotentialSpace.toL2 ℂ hs₀.le (H x).toBessel : V → ℂ) =ᵐ[volume]
              (fun v => (bracket v ^ (k + γ / 2) * f x v : ℝ)) ∧
            (u x : V → ℝ) =ᵐ[volume] (fun v => bracket v ^ (k + γ / 2) * f x v)) →
          Integrable W ν → Integrable (fun x => ‖H x‖ ^ 2) ν →
          Integrable P ν → Integrable R ν →
          integralExtendedWeightedSelfCollision ν K γ k F f +
            Real.toEReal (∫ x, (Q (u x) (u x)).re ∂ν) ≤ Real.toEReal
              ((partnerAngularMoment K γ k).toReal * (∫ x, P x ∂ν) + D * (∫ x, R x ∂ν) -
                angularCosineLoss K 2 / 32 * (∫ x, W x ∂ν) - β * (∫ x, ‖H x‖ ^ 2 ∂ν)) := by
  obtain ⟨δ, β, D, hδ, hδ₁, hβ, hD, Q, hQ, hpt⟩ :=
    exists_diagonal_velocity_dissipation hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang hweight
  refine ⟨δ, β, D, hδ, hδ₁, hβ, hD, Q, hQ, ?_⟩
  intro X _ ν g f H u F W P R hg hf hu hsmall hW hH hP hR
  let A := (partnerAngularMoment K γ k).toReal
  let C := angularCosineLoss K 2 / 32
  let M (x : X) := (Q (u x) (u x)).re
  let J (x : X) := A * P x + D * R x - C * W x - β * ‖H x‖ ^ 2
  have hM : Integrable M ν := by
    have hcplx : Continuous (fun v : L => Q v v) := Q.continuous.clm_apply continuous_id
    have hm : AEStronglyMeasurable M ν :=
      (Complex.continuous_re.comp hcplx).comp_aestronglyMeasurable hu.aestronglyMeasurable
    refine ((hu.norm.integrable_mul hu.norm).const_mul ‖Q‖).mono' hm
      (ae_of_all _ fun x => ?_)
    change ‖(Q (u x) (u x)).re‖ ≤ ‖Q‖ * (‖u x‖ * ‖u x‖)
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (((Q (u x)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)))
  have hJ : Integrable J ν :=
    (((hP.const_mul A).add (hR.const_mul D)).sub (hW.const_mul C)).sub (hH.const_mul β)
  have hpoint : ∀ᵐ x ∂ν,
      extendedWeightedSelfCollision K γ k (F x) (f x) ≤ Real.toEReal (J x - M x) := by
    filter_upwards [hsmall] with x hx
    obtain ⟨hF, hgs, hgW, hrep, hu'⟩ := hx
    have hin : Measurable (fun v : V => (x, v)) := measurable_const.prodMk measurable_id
    have hfW := (Lp.memLp (u x)).ae_eq hu'
    have hLp : hfW.toLp _ = u x := Lp.ext (hfW.coeFn_toLp.trans hu'.symm)
    have hb := hpt (g := g x) (f := f x)
      (hg.comp hin) (hf.comp hin) hgs hgW hfW (H x) hF hrep
    dsimp only at hb
    rw [hLp] at hb
    have hb' : extendedWeightedSelfCollision K γ k (F x) (f x) +
        Real.toEReal (M x) ≤ Real.toEReal (J x) := by
      simpa only [F, J, A, P, R, C, W, M, mul_assoc] using hb
    have hsub := add_le_add_left hb' (Real.toEReal (-M x))
    rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      ← EReal.coe_add, ← sub_eq_add_neg] at hsub
    exact hsub
  have hFm : Measurable (Function.uncurry F) :=
    (continuous_maxwellian.measurable.comp measurable_snd).add hg
  have hq := (measurable_extendedWeightedSelfCollision K γ k hFm hf).aemeasurable (μ := ν)
  have hi := integral_extended_le_of_ae_le hq (hJ.sub hM) hpoint
  change integralExtendedWeightedSelfCollision ν K γ k F f ≤
    Real.toEReal (∫ x, J x - M x ∂ν) at hi
  rw [integral_sub hJ hM] at hi
  have hj : (∫ x, J x ∂ν) = A * (∫ x, P x ∂ν) + D * (∫ x, R x ∂ν) -
      C * (∫ x, W x ∂ν) - β * (∫ x, ‖H x‖ ^ 2 ∂ν) := by
    change (∫ x, (((fun x => A * P x) + fun x => D * R x) - fun x => C * W x) x -
      β * ‖H x‖ ^ 2 ∂ν) = _
    rw [integral_sub (((hP.const_mul A).add (hR.const_mul D)).sub (hW.const_mul C))
      (hH.const_mul β)]
    simp only [Pi.sub_apply]
    rw [integral_sub ((hP.const_mul A).add (hR.const_mul D)) (hW.const_mul C)]
    simp only [Pi.add_apply]
    rw [integral_add (hP.const_mul A) (hR.const_mul D)]
    simp only [integral_const_mul]
  have hh := add_le_add_left hi (Real.toEReal (∫ x, M x ∂ν))
  rw [← EReal.coe_add, sub_add_cancel, hj] at hh
  exact hh

end KineticTheory.Boltzmann.AMSY
