import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenCollisionTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionExtension

/-! # Evaluating the lower-weight collision form on smooth tests -/

open Filter MeasureTheory PDEResLib
open scoped NNReal ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

/-- The velocity representative of the real Schwartz embedding agrees almost everywhere with the
original test after lowering regularity. -/
private theorem velocityProfile_of_realSchwartz {σ w : ℝ} (hσ : 0 ≤ σ) (g : S) :
    let I : H σ w 2 →L[ℂ] H 0 w 2 := WeightedBesselPotentialSpace.inclusion ℂ hσ
    (fun v => (velocityRepresentative (I (J σ w g)) v).re) =ᵐ[volume] g := by
  intro I
  have hI : I (J σ w g) = WeightedBesselPotentialSpace.ofSchwartz (cS g) := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_inclusion]
    exact (WeightedBesselPotentialSpace.toDistribution_ofSchwartz _).trans
      (WeightedBesselPotentialSpace.toDistribution_ofSchwartz _).symm
  rw [hI]
  filter_upwards [velocityRepresentative_ofSchwartz (w := w) (cS g)] with v hv
  rw [hv]
  rfl

set_option maxHeartbeats 650000 in
/-- A Schwartz test in the continuous collision form gives the paper's
weak pairing on both rough velocity slots. The identity follows by density
in the two weighted norms. -/
theorem realWeightedCollisionForm_eq_weakCollision_test {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (Q : RealWeightedCollisionForm K s γ w) (h : S) :
    let d := w + γ / 2
    let e := d + 2 * s
    let I : H s e 2 →L[ℂ] H 0 e 2 := WeightedBesselPotentialSpace.inclusion ℂ hs₀
    ∀ (G : Hᵣ 0 d) (U : Hᵣ s e), Q.pairing G U (J s d h) =
      weakCollision K (fun v => (velocityRepresentative G.val v).re)
        (fun v => (velocityRepresentative (I U.val) v).re)
        (cS (weightedSchwartzCLM w (weightedSchwartzCLM w h))) := by
  intro d e I G U
  let φ := cS (weightedSchwartzCLM w (weightedSchwartzCLM w h))
  obtain ⟨A, hA⟩ := exists_weighted_velocity_moment d (by dsimp [d]; linarith)
  obtain ⟨D, hD⟩ := exists_weighted_velocity_moment e (by dsimp [e, d]; linarith)
  obtain ⟨R, hR⟩ := exists_bilinear_weakCollision_fixed_test hK hk hs hγ hγ₁ hkin φ
  let P (F : Hᵣ 0 d) (f : Hᵣ s e) := R (A F.val) (D (I f.val))
  have hP (F : Hᵣ 0 d) (f : Hᵣ s e) :
      P F f = weakCollision K (fun v => (velocityRepresentative F.val v).re)
        (fun v => (velocityRepresentative (I f.val) v).re) φ := by
    let F₀ (v : V) := (velocityRepresentative F.val v).re
    let f₀ (v : V) := (velocityRepresentative (I f.val) v).re
    have hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F₀ v) 1 volume :=
      (Lp.memLp (A F.val)).ae_eq (hA F.val)
    have hf : MemLp (fun v => bracket v ^ (3 : ℕ) * f₀ v) 1 volume :=
      (Lp.memLp (D (I f.val))).ae_eq (hD (I f.val))
    have hFe : A F.val = hF.toLp _ := Lp.ext ((hA F.val).trans hF.coeFn_toLp.symm)
    have hfe : D (I f.val) = hf.toLp _ := Lp.ext ((hD (I f.val)).trans hf.coeFn_toLp.symm)
    change R (A F.val) (D (I f.val)) = weakCollision K F₀ f₀ φ
    rw [hFe, hfe]
    exact hR hF hf
  have hcore (g f : S) : P (J 0 d g) (J s e f) = weakCollision K g f φ := by
    rw [hP]
    symm
    have hg : (fun v => (velocityRepresentative ((J 0 d g).val) v).re) =ᵐ[volume] g := by
      filter_upwards [velocityRepresentative_ofSchwartz (w := d) (cS g)] with v hv
      change (velocityRepresentative (WeightedBesselPotentialSpace.ofSchwartz (cS g)) v).re = _
      rw [hv]
      rfl
    exact weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin
      hg.symm
      (velocityProfile_of_realSchwartz (w := e) hs₀ f).symm
      (memLp_moment_schwartz g) (memLp_moment_schwartz f) φ
  rw [← hP]
  refine (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (E := V) 0 d).induction_on G
    (isClosed_eq ((Q.pairing.continuous.clm_apply continuous_const).clm_apply continuous_const)
      (R.continuous.clm_apply continuous_const |>.comp
        (A.continuous.comp continuous_subtype_val))) fun g => ?_
  refine (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (E := V) s e).induction_on U
    (isClosed_eq ((Q.pairing (J 0 d g)).continuous.clm_apply continuous_const)
      ((R (A (J 0 d g).val)).continuous.comp
        (D.continuous.comp (I.continuous.comp continuous_subtype_val)))) fun f => ?_
  exact (Q.agrees g f h).trans (hcore g f).symm

end KineticTheory.Boltzmann.AMSY
