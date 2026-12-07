import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.Transport
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.MaxwellianWeakTest
import PDEResearchLib.Toolkit.MeasureTheory.LpComplexification
import Mathlib.MeasureTheory.Function.Holder

/-! # Continuous collision residuals for smooth separated tests in §7 -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal PDEResLib.TorusSobolev SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The Lebesgue space `Lp ℝ 1 (volume : Measure V)`. -/
local notation "L₁" => Lp ℝ 1 (volume : Measure V)

/-- The weighted moment used by the weak collision test is a bounded
linear image of the real part of the weighted velocity representative. -/
theorem exists_weighted_velocity_moment (w : ℝ) (hw : 9 / 2 < w) :
    ∃ J : H 0 w 2 →L[ℝ] L₁, ∀ u : H 0 w 2,
      (J u : V → ℝ) =ᵐ[volume] fun v => bracket v ^ (3 : ℕ) * (velocityRepresentative u v).re := by
  let a (v : V) := bracket v ^ (3 - w)
  have ha : MemLp a 2 volume := by
    apply (memLp_two_iff_integrable_sq (continuous_bracket_rpow _).aestronglyMeasurable).mpr
    have hm := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V))
      (r := 2 * (w - 3)) (by norm_num [Vel, finrank_euclideanSpace_fin]; linarith)
    refine hm.congr (ae_of_all _ fun v => ?_)
    change _ = (bracket v ^ (3 - w)) ^ 2
    rw [bracket_rpow_eq, ← Real.rpow_natCast ((1 + ‖v‖ ^ 2) ^ ((3 - w) / 2)) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖v‖ ^ 2)]
    push_cast
    ring_nf
  let C := ((WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ 0 w 2).trans
    (BesselPotentialSpace.besselLpₗᵢ V ℂ 0 2)).toLinearIsometry.toContinuousLinearMap
      |>.restrictScalars ℝ
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure V) 2 2 1 (ha.toLp _)
  refine ⟨M.comp (LpComplexification.reLp.comp C), fun u => ?_⟩
  have hC : C u = BesselPotentialSpace.besselLp u.toBessel := rfl
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1)
      (ha.toLp a) (LpComplexification.reLp (C u)), ha.coeFn_toLp,
    LpComplexification.coeFn_reLp (C u)] with v hv ha' hr
  change M (LpComplexification.reLp (C u)) v = _
  change M (LpComplexification.reLp (C u)) v =
    (ha.toLp a) v * LpComplexification.reLp (C u) v at hv
  rw [hv, ha', hr, hC]
  have he := congrArg Complex.re (bracketWeight_mul_velocityRepresentative u v)
  simp only [bracketWeight_eq, Complex.re_ofReal_mul] at he
  rw [← he]
  change bracket v ^ (3 - w) * (bracket v ^ w * (velocityRepresentative u v).re) = _
  rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), sub_add_cancel]
  exact congrArg (· * (velocityRepresentative u v).re)
    (Real.rpow_natCast (bracket v) 3)

/-- There exists `R : Lp E 2 (volume : Measure Position) →L[ℝ] Lp E 2 (volume : Measure Position)
→L[ℝ] ℂ` such that for every `a b`, `fun x => Q (a x) (b x)` is integrable and `R a b` is the
integral `∫ x, UnitAddTorus.mFourier (-n) x * Q (a x) (b x)`. -/
private theorem exists_phase_pairing {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Q : E →L[ℝ] E →L[ℝ] ℂ) (n : Fin 3 → ℤ) :
    ∃ R : Lp E 2 (volume : Measure Position) →L[ℝ]
        Lp E 2 (volume : Measure Position) →L[ℝ] ℂ,
      ∀ a b, Integrable (fun x => Q (a x) (b x)) ∧
        R a b = ∫ x, UnitAddTorus.mFourier (-n) x * Q (a x) (b x) := by
  let μ : Measure Position := volume
  let B := Q.holderL μ 2 2 1
  let χ := UnitAddTorus.mFourier (-n)
  have hχ : MemLp χ ⊤ μ := memLp_top_of_bound χ.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => (χ.norm_coe_le_norm x).trans UnitAddTorus.mFourier_norm.le)
  let U := (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ ⊤ 1 (hχ.toLp χ)
  refine ⟨(ContinuousLinearMap.compL ℝ _ _ ℂ (U.restrictScalars ℝ)) ∘L B, fun a b => ?_⟩
  have hEq := Q.coeFn_holder (r := 1) a b
  refine ⟨(memLp_one_iff_integrable.mp (Lp.memLp (B a b))).congr hEq, ?_⟩
  change U (B a b) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae (by
    filter_upwards [hEq, hχ.coeFn_toLp] with x hx hχx
    change (hχ.toLp χ) x * B a b x = _
    change B a b x = _ at hx
    rw [hx, hχx])

/-- Matching phase-space velocity representatives give the same weak collision pairing almost
everywhere in position. -/
private theorem phase_pairing_ae_eq {K : CollisionKernel 3} {φ : S} {w : ℝ}
    (J : H 0 w 2 →L[ℝ] L₁) (Q : L₁ →L[ℝ] L₁ →L[ℝ] ℂ)
    (hJ : ∀ u : H 0 w 2, (J u : V → ℝ) =ᵐ[volume]
      fun v => bracket v ^ (3 : ℕ) * (velocityRepresentative u v).re)
    (hQ : ∀ {F f : V → ℝ}
      (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
      (hf : MemLp (fun v => bracket v ^ (3 : ℕ) * f v) 1 volume),
      Q (hF.toLp _) (hf.toLp _) = weakCollision K F f φ)
    (a b : PhaseL2 0 w) :
    (fun x => Q (J.compLpL 2 volume a x) (J.compLpL 2 volume b x)) =ᵐ[volume]
      fun x => weakCollision K (fun v => (velocityRepresentative (a x) v).re)
        (fun v => (velocityRepresentative (b x) v).re) φ := by
  have hvel (u : H 0 w 2) : MemLp
      (fun v => bracket v ^ (3 : ℕ) * (velocityRepresentative u v).re) 1 volume :=
    (Lp.memLp (J u)).ae_eq (hJ u)
  have hvel' (u : H 0 w 2) : (hvel u).toLp _ = J u :=
    Lp.ext ((hvel u).coeFn_toLp.trans (hJ u).symm)
  filter_upwards [J.coeFn_compLpL a, J.coeFn_compLpL b] with x ha hb
  rw [ha, hb, ← hvel' (a x), ← hvel' (b x)]
  exact hQ (hvel (a x)) (hvel (b x))

/-- The tested collision term of (7.4) is continuous in both weighted
phase-space inputs. It agrees with the concrete Fourier moment in the
weak formulation. -/
theorem exists_continuous_frozen_collisionMoment {K : CollisionKernel 3} {s γ w : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (n : Fin 3 → ℤ) (φ : S) :
    ∃ R : PhaseL2 0 w →L[ℝ] PhaseL2 0 w →L[ℝ] ℂ, ∀ a b : PhaseL2 0 w,
      let F (x : Position) (v : V) := (velocityRepresentative (a x) v).re
      let f (x : Position) (v : V) := (velocityRepresentative (b x) v).re
      Integrable (fun x => weakCollision K (F x) (f x) φ) ∧ R a b = collisionMoment K n φ F f := by
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w hw
  obtain ⟨Q, hQ⟩ := exists_bilinear_weakCollision_fixed_test hK hk hs hγ hγ₁ hkin φ
  obtain ⟨P, hP⟩ := exists_phase_pairing Q n
  let C₀ := J.compLpL 2 (volume : Measure Position)
  let R : PhaseL2 0 w →L[ℝ] PhaseL2 0 w →L[ℝ] ℂ :=
    ((P.precompR (PhaseL2 0 w)).flip C₀) ∘L C₀
  refine ⟨R, fun a b => ?_⟩
  dsimp only
  have hEq := phase_pairing_ae_eq J Q hJ (fun hf hg => hQ hf hg) a b
  refine ⟨(hP (C₀ a) (C₀ b)).1.congr hEq, ?_⟩
  change P (C₀ a) (C₀ b) = _
  rw [(hP (C₀ a) (C₀ b)).2]
  apply integral_congr_ae
  filter_upwards [hEq] with x hx
  change UnitAddTorus.mFourier (-n) x * Q (C₀ a x) (C₀ b x) = _
  rw [show Q (C₀ a x) (C₀ b x) = _ from hx]

/-- The weak collision pairing commutes with finite linear combinations of Schwartz tests. -/
private theorem weakCollision_sum_tests {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {F f : V → ℝ}
    (hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume)
    (hf : MemLp (fun v => bracket v ^ (3 : ℕ) * f v) 1 volume)
    {ι : Type*} (D : Finset ι) (c : ι → ℂ) (φ : ι → S) :
    (∑ n ∈ D, c n * weakCollision K F f (φ n)) =
      weakCollision K F f ((∑ n ∈ D, c n • φ n : S) : V → ℂ) := by
  let L := weakCollisionSchwartzTestₗ hK hk hs hγ hγ₁ hkin hF hf
  have hL (T : S) : L T = weakCollision K F f T :=
    weakCollisionSchwartzTestₗ_apply hK hk hs hγ hγ₁ hkin hF hf T
  simp_rw [← hL]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- For two weighted phase inputs, the collision moment at a fixed
frequency acts linearly on the Schwartz velocity test. -/
def collisionMomentPhaseTestₗ {K : CollisionKernel 3}
    {s γ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (n : Fin 3 → ℤ) (a b : PhaseL2 0 w) : S →ₗ[ℂ] ℂ := by
  let F (x : Position) (v : V) := (velocityRepresentative (a x) v).re
  let f (x : Position) (v : V) := (velocityRepresentative (b x) v).re
  let χ := UnitAddTorus.mFourier (-n)
  let I (φ : S) (x : Position) := χ x * weakCollision K (F x) (f x) φ
  have hi (φ : S) : Integrable (I φ) := by
    obtain ⟨R, hR⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
    exact (hR a b).1.bdd_mul χ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (χ.norm_coe_le_norm x).trans UnitAddTorus.mFourier_norm.le)
  have hvel (u : H 0 w 2) : MemLp
      (fun v => bracket v ^ (3 : ℕ) * (velocityRepresentative u v).re) 1 volume := by
    obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w hw
    exact (Lp.memLp (J u)).ae_eq (hJ u)
  let L (x : Position) :=
    weakCollisionSchwartzTestₗ hK hk hs hγ hγ₁ hkin (hvel (a x)) (hvel (b x))
  have hL (x : Position) (φ : S) : χ x * L x φ = I φ x :=
    congrArg (χ x * ·) (weakCollisionSchwartzTestₗ_apply hK hk hs hγ hγ₁ hkin _ _ φ)
  refine { toFun := fun φ => ∫ x, I φ x, map_add' := ?_, map_smul' := ?_ }
  · intro φ ψ
    rw [← integral_add (hi φ) (hi ψ)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [← hL, map_add, mul_add]
  · intro c φ
    rw [← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [← hL, map_smul, smul_eq_mul, RingHom.id_apply]
      ring

/-- Applying the phase collision test functional gives the collision moment of the two velocity
representatives. -/
@[simp]
theorem collisionMomentPhaseTestₗ_apply {K : CollisionKernel 3} {s γ w : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (n : Fin 3 → ℤ) (a b : PhaseL2 0 w) (φ : S) :
    collisionMomentPhaseTestₗ hK hk hs hγ hγ₁ hkin hw n a b φ =
      collisionMoment K n φ (fun x v => (velocityRepresentative (a x) v).re)
        (fun x v => (velocityRepresentative (b x) v).re) := rfl

/-- A finite sum of collision moments is the pairing against the sum of the
corresponding spatially modulated Schwartz tests. -/
theorem sum_collisionMoment_eq_integral_weakCollision {K : CollisionKernel 3}
    {s γ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (D : Finset (Fin 3 → ℤ)) (φ : (Fin 3 → ℤ) → S)
    (a b : PhaseL2 0 w) :
    let F (x : Position) (v : V) := (velocityRepresentative (a x) v).re
    let f (x : Position) (v : V) := (velocityRepresentative (b x) v).re
    ∑ n ∈ D, collisionMoment K n (φ n) F f =
      ∫ x, weakCollision K (F x) (f x)
        ((∑ n ∈ D, UnitAddTorus.mFourier (-n) x • φ n : S) : V → ℂ) := by
  intro F f
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w hw
  have hvel (u : H 0 w 2) : MemLp
      (fun v => bracket v ^ (3 : ℕ) * (velocityRepresentative u v).re) 1 volume :=
    (Lp.memLp (J u)).ae_eq (hJ u)
  have hi (n : Fin 3 → ℤ) :
      Integrable (fun x => UnitAddTorus.mFourier (-n) x * weakCollision K (F x) (f x) (φ n)) := by
    obtain ⟨R, hR⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw n (φ n)
    let χ := UnitAddTorus.mFourier (-n)
    exact (hR a b).1.bdd_mul χ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (χ.norm_coe_le_norm x).trans UnitAddTorus.mFourier_norm.le)
  simp only [collisionMoment]
  rw [← integral_finsetSum D fun n _ => hi n]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  exact weakCollision_sum_tests hK hk hs hγ hγ₁ hkin (hvel (a x)) (hvel (b x))
    D (fun n => UnitAddTorus.mFourier (-n) x) φ

/-- The map `fun v => bracket v ^ (3 : ℕ) * f v` belongs to $L^1$ with respect to `volume`. -/
theorem memLp_moment_schwartz (f : 𝓢(V, ℝ)) :
    MemLp (fun v => bracket v ^ (3 : ℕ) * f v) 1 volume := by
  have hEq (v : V) : weightedSchwartzCLM 3 f v = bracket v ^ (3 : ℕ) * f v := by
    rw [weightedSchwartzCLM_apply, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  exact ((weightedSchwartzCLM 3 f).memLp 1 volume).ae_eq (ae_of_all _ hEq)

/-- `(fun v : V => bracket v ^ (3 : ℕ) * stdMaxwellian 3 v)` belongs to $L^1$ with respect to
`volume`. -/
private theorem memLp_weighted_Maxwellian_moment :
    MemLp (fun v : V => bracket v ^ (3 : ℕ) * stdMaxwellian 3 v) 1 volume := by
  let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  refine (memLp_moment_schwartz M).ae_eq (ae_of_all _ fun v => ?_)
  rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]

/-- The Maxwellian source of (7.4), evaluated at a separated smooth test,
is a continuous linear functional of the frozen perturbation. -/
theorem exists_continuous_Maxwellian_sourceMoment {K : CollisionKernel 3} {s γ w : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (n : Fin 3 → ℤ) (φ : S) :
    ∃ R : PhaseL2 0 w →L[ℝ] ℂ, ∀ a : PhaseL2 0 w,
      let g (x : Position) (v : V) := (velocityRepresentative (a x) v).re
      Integrable (fun x => weakCollision K (g x) (stdMaxwellian 3) φ) ∧
        R a = collisionMoment K n φ g (fun _ => stdMaxwellian 3) := by
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w hw
  obtain ⟨Q, hQ⟩ := exists_bilinear_weakCollision_fixed_test hK hk hs hγ hγ₁ hkin φ
  obtain ⟨P, hP⟩ := exists_phase_pairing Q n
  let M := memLp_weighted_Maxwellian_moment.toLp _
  have hM : MemLp (fun _ : Position => M) 2 volume := memLp_const M
  let M₀ := hM.toLp _
  let C₀ := J.compLpL 2 (volume : Measure Position)
  refine ⟨(P.flip M₀).comp C₀, fun a => ?_⟩
  intro g
  have hEq : (fun x => Q (C₀ a x) (M₀ x)) =ᵐ[volume]
      fun x => weakCollision K (g x) (stdMaxwellian 3) φ := by
    filter_upwards [J.coeFn_compLpL a, hM.coeFn_toLp] with x hx hMx
    have hvel := (Lp.memLp (J (a x))).ae_eq (hJ (a x))
    have hvel' : hvel.toLp _ = J (a x) :=
      Lp.ext (hvel.coeFn_toLp.trans (hJ (a x)).symm)
    rw [hx, hMx, ← hvel']
    exact hQ hvel memLp_weighted_Maxwellian_moment
  refine ⟨(hP (C₀ a) M₀).1.congr hEq, ?_⟩
  change P (C₀ a) M₀ = _
  rw [(hP (C₀ a) M₀).2]
  apply integral_congr_ae
  filter_upwards [hEq] with x hx
  change UnitAddTorus.mFourier (-n) x * Q (C₀ a x) (M₀ x) = _
  rw [show Q (C₀ a x) (M₀ x) = _ from hx]

/-- The Maxwellian as an element of the weighted velocity Sobolev space. -/
private def maxwellianVelocity (s w : ℝ) : H s w 2 :=
  WeightedBesselPotentialSpace.ofSchwartz
    ((stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM)

/-- The spatially constant Maxwellian at the velocity order and weight
of the frozen background. -/
def maxwellianPhaseAt (s w : ℝ) : PhaseL2 s w :=
  (memLp_const (μ := (volume : Measure Position)) (p := 2) (maxwellianVelocity s w)).toLp _

/-- The order-zero Maxwellian used in the frozen weak formulation. -/
def maxwellianPhase (w : ℝ) : PhaseL2 0 w := maxwellianPhaseAt 0 w

/-- Adding the spatially constant Maxwellian adds its velocity
distribution at almost every position. -/
theorem ae_toDistribution_add_maxwellianPhaseAt {s w : ℝ} (a : PhaseL2 s w) :
    ∀ᵐ x : Position ∂volume, ((a + maxwellianPhaseAt s w) x).toDistribution =
      (a x).toDistribution +
        ((stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM
          Complex.ofRealCLM : 𝓢'(V, ℂ)) := by
  have hM : ∀ᵐ x : Position ∂volume, maxwellianPhaseAt s w x = maxwellianVelocity s w :=
    (memLp_const (maxwellianVelocity s w)).coeFn_toLp
  filter_upwards [hM, Lp.coeFn_add a (maxwellianPhaseAt s w)] with x hx hax
  rw [hax, Pi.add_apply, hx, WeightedBesselPotentialSpace.toDistribution_add, maxwellianVelocity,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz]

/-- The top phase component of the full density has the physical
representative used in the frozen equation. -/
theorem ae_velocityRepresentative_add_maxwellianPhase (w : ℝ) (a : PhaseL2 0 w) :
    ∀ᵐ x : Position ∂volume, ∀ᵐ v : V ∂volume,
      (velocityRepresentative ((a + maxwellianPhase w) x) v).re =
        stdMaxwellian 3 v + (velocityRepresentative (a x) v).re := by
  have hM : ∀ᵐ x : Position ∂volume, maxwellianPhase w x = maxwellianVelocity 0 w :=
    (memLp_const (maxwellianVelocity 0 w)).coeFn_toLp
  have hV := velocityRepresentative_ofSchwartz (w := w)
    ((stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM)
  filter_upwards [Lp.coeFn_add a (maxwellianPhase w), hM] with x hx hMx
  rw [hx, Pi.add_apply, hMx]
  filter_upwards [velocityRepresentative_add (a x) (maxwellianVelocity 0 w), hV] with v hv hVv
  have hVr : (velocityRepresentative (maxwellianVelocity 0 w) v).re = stdMaxwellian 3 v := by
    unfold maxwellianVelocity
    rw [hVv]
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re,
      stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  rw [hv, Complex.add_re, hVr, add_comm]

set_option maxHeartbeats 650000 in
/-- One continuous bilinear form gives both the plain and the Maxwellian-shifted
physical collision moments, as needed when subtracting (S2) from the full equation. -/
theorem exists_continuous_frozen_and_density_collisionMoment {K : CollisionKernel 3} {s γ w : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (n : Fin 3 → ℤ) (φ : S) :
    ∃ R : PhaseL2 0 w →L[ℝ] PhaseL2 0 w →L[ℝ] ℂ,
      (∀ a b : PhaseL2 0 w, R a b = collisionMoment K n φ
        (fun x v => (velocityRepresentative (a x) v).re)
        (fun x v => (velocityRepresentative (b x) v).re)) ∧
      ∀ a b : PhaseL2 0 w,
      let F (x : Position) (v : V) := stdMaxwellian 3 v + (velocityRepresentative (a x) v).re
      let f (x : Position) (v : V) := (velocityRepresentative (b x) v).re
      Integrable (fun x => weakCollision K (F x) (f x) φ) ∧
        R (a + maxwellianPhase w) b = collisionMoment K n φ F f := by
  obtain ⟨R, hR⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w hw
  obtain ⟨Q, hQ⟩ := exists_bilinear_weakCollision_fixed_test hK hk hs hγ hγ₁ hkin φ
  refine ⟨R, fun a b => (hR a b).2, fun a b => ?_⟩
  intro F f
  let F₀ (x : Position) (v : V) := (velocityRepresentative ((a + maxwellianPhase w) x) v).re
  have hvel (u : H 0 w 2) : MemLp
      (fun v => bracket v ^ (3 : ℕ) * (velocityRepresentative u v).re) 1 volume :=
    (Lp.memLp (J u)).ae_eq (hJ u)
  have hEq : (fun x => weakCollision K (F₀ x) (f x) φ) =ᵐ[volume]
      fun x => weakCollision K (F x) (f x) φ := by
    filter_upwards [ae_velocityRepresentative_add_maxwellianPhase w a] with x hx
    have h₁ : MemLp (fun v => bracket v ^ (3 : ℕ) * F₀ x v) 1 volume :=
      hvel ((a + maxwellianPhase w) x)
    have hEq₁ := show (fun v => bracket v ^ (3 : ℕ) * F₀ x v) =ᵐ[volume]
        (fun v => bracket v ^ (3 : ℕ) * F x v) from by
      filter_upwards [hx] with v hv
      exact congrArg (bracket v ^ (3 : ℕ) * ·) hv
    have h₂ : MemLp (fun v => bracket v ^ (3 : ℕ) * F x v) 1 volume := h₁.ae_eq hEq₁
    have he : h₁.toLp _ = h₂.toLp _ :=
      Lp.ext (h₁.coeFn_toLp.trans (hEq₁.trans h₂.coeFn_toLp.symm))
    rw [← hQ h₁ (hvel (b x)), ← hQ h₂ (hvel (b x)), he]
  refine ⟨(hR (a + maxwellianPhase w) b).1.congr hEq, ?_⟩
  rw [(hR (a + maxwellianPhase w) b).2]
  exact integral_congr_ae (by
    filter_upwards [hEq] with x hx
    exact congrArg (UnitAddTorus.mFourier (-n) x * ·) hx)

/-- Adding the constant Maxwellian in phase space yields the frozen
physical collision term in (7.4). -/
theorem exists_continuous_frozen_density_collisionMoment {K : CollisionKernel 3} {s γ w : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (n : Fin 3 → ℤ) (φ : S) :
    ∃ R : PhaseL2 0 w →L[ℝ] PhaseL2 0 w →L[ℝ] ℂ, ∀ a b : PhaseL2 0 w,
      let F (x : Position) (v : V) := stdMaxwellian 3 v + (velocityRepresentative (a x) v).re
      let f (x : Position) (v : V) := (velocityRepresentative (b x) v).re
      Integrable (fun x => weakCollision K (F x) (f x) φ) ∧
        R (a + maxwellianPhase w) b = collisionMoment K n φ F f := by
  obtain ⟨R, _, hR⟩ := exists_continuous_frozen_and_density_collisionMoment
    hK hk hs hγ hγ₁ hkin hw n φ
  exact ⟨R, hR⟩

end KineticTheory.Boltzmann.AMSY
