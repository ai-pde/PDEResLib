import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.VelocityRepresentative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.MaxwellianExtension
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence
import Mathlib.MeasureTheory.Function.Holder

/-! # The Maxwellian part of the data functional in §7 -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

/-- The norm of `∫ x, Q (u x) (v x) ∂ν` is bounded above by `‖Q‖ * ‖u‖ * ‖v‖`. -/
private theorem norm_integral_L2_pairing_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (Q : L →L[ℝ] L →L[ℝ] ℂ) (u v : Lp L 2 ν) :
    ‖∫ x, Q (u x) (v x) ∂ν‖ ≤ ‖Q‖ * ‖u‖ * ‖v‖ := by
  have h := L2Convergence.integral_abs_mul_le (Lp.memLp u).norm (Lp.memLp v).norm
  simp only [abs_of_nonneg (norm_nonneg _), eLpNorm_norm, ← Lp.norm_def] at h
  have hi := ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm).const_mul ‖Q‖
  have hb (x : X) : ‖Q (u x) (v x)‖ ≤ ‖Q‖ * (‖u x‖ * ‖v x‖) :=
    ((Q (u x)).le_opNorm (v x)).trans
      ((mul_le_mul_of_nonneg_right (Q.le_opNorm (u x)) (norm_nonneg _)).trans_eq (mul_assoc ..))
  exact (norm_integral_le_of_norm_le hi (ae_of_all _ hb)).trans (by
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg Q))

/-- The source contribution in the data functional is bounded in the
weighted L² norms of the perturbation and the smooth adjoint test.
The ambient measure can include both time and position. -/
theorem exists_adjoint_Maxwellian_source_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {X : Type} [MeasurableSpace X] (ν : Measure X)
      (g : X → V → ℝ) (h : X → S) (u v : Lp L 2 ν),
      (∀ᵐ x ∂ν, ∃ hg : MemLp (fun z => bracket z ^ (k + γ / 2) * g x z) 2 volume,
        u x = hg.toLp _ ∧
        v x = weightedSchwartzToLp (γ / 2) 2 (weightedSchwartzCLM k (h x))) →
      let B (x : X) := weakCollision K (g x) (stdMaxwellian 3)
        (cS (weightedSchwartzCLM k (weightedSchwartzCLM k (h x))))
      Integrable B ν ∧ ‖∫ x, B x ∂ν‖ ≤ M * ‖u‖ * ‖v‖ := by
  obtain ⟨_, _, Q, _, _, hQ, _⟩ :=
    exists_maxwellian_collision_extension hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  refine ⟨‖Q‖, norm_nonneg Q, fun {X} _ ν g h u v huv => ?_⟩
  intro B
  have he : (fun x => Q (u x) (v x)) =ᵐ[ν] B := by
    filter_upwards [huv] with x hx
    obtain ⟨hg, hu, hv⟩ := hx
    rw [hu, hv, hQ hg]
    have hM (z : V) : stdMaxwellianPowerRealSchwartz 3 1 one_pos z = stdMaxwellian 3 z := by
      rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
    simp only [B, funext hM]
  have hi := memLp_one_iff_integrable.mp (Q.memLp_of_bilin 1 (Lp.memLp u) (Lp.memLp v))
  exact ⟨hi.congr he, (by rw [← integral_congr_ae he]; exact norm_integral_L2_pairing_le Q u v)⟩

/-- Local notation for `fun w => WeightedBesselPotentialSpace V ℂ 0 w 2`. -/
local notation "H₀" => fun w => WeightedBesselPotentialSpace V ℂ 0 w 2

/-- The source estimate in the order-zero weighted Bessel representation
of the background. The test argument carries the same velocity weight. -/
theorem exists_adjoint_Maxwellian_source_le_bessel {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {X : Type} [MeasurableSpace X] (ν : Measure X)
      (u : Lp (H₀ (k + γ / 2)) 2 ν) (h : X → S) (v : Lp L 2 ν),
      (∀ᵐ x ∂ν, v x = weightedSchwartzToLp (γ / 2) 2 (weightedSchwartzCLM k (h x))) →
      let B (x : X) := weakCollision K (fun z => (velocityRepresentative (u x) z).re)
        (stdMaxwellian 3) (cS (weightedSchwartzCLM k (weightedSchwartzCLM k (h x))))
      Integrable B ν ∧ ‖∫ x, B x ∂ν‖ ≤ M * ‖u‖ * ‖v‖ := by
  obtain ⟨M, hM, hsource⟩ := exists_adjoint_Maxwellian_source_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  refine ⟨M, hM, fun {X} _ ν u h v hv => ?_⟩
  intro B
  let J := weightedVelocityReal (k + γ / 2)
  let u' := J.compLpL 2 ν u
  have hu' : ‖u'‖ ≤ ‖u‖ := (J.norm_compLp_le u).trans (by
    exact (mul_le_mul_of_nonneg_right (norm_weightedVelocityReal_le _) (norm_nonneg u)).trans_eq
      (one_mul _))
  have hrep : ∀ᵐ x ∂ν, ∃ hg : MemLp (fun z =>
      bracket z ^ (k + γ / 2) * (velocityRepresentative (u x) z).re) 2 volume,
        u' x = hg.toLp _ ∧
        v x = weightedSchwartzToLp (γ / 2) 2 (weightedSchwartzCLM k (h x)) := by
    filter_upwards [J.coeFn_compLpL u, hv] with x hx hvx
    let he := ae_weightedVelocityReal (k + γ / 2) (u x)
    have hg := (Lp.memLp (J (u x))).ae_eq he
    refine ⟨hg, ?_, hvx⟩
    exact hx.trans (Lp.ext (he.trans hg.coeFn_toLp.symm))
  obtain ⟨hi, hb⟩ := hsource ν (fun x z => (velocityRepresentative (u x) z).re) h u' v hrep
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' hM)
    (norm_nonneg v))⟩

end KineticTheory.Boltzmann.AMSY
