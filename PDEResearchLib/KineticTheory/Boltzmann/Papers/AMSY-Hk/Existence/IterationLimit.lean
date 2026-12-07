import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenCollisionTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.InviscidWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.MaxwellianEquilibrium

/-! # Convergence of tested collision terms in the local iteration -/

open MeasureTheory Set PDEResLib Filter Topology
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- If `η` belongs to $L^\infty$ with respect to `ν`, then `fun (p : Lp E 2 ν × Lp E 2 ν) => ∫ t,
η t * Q (p.1 t + M) (p.2 t) ∂ν` is continuous. -/
private theorem continuous_integral_affine_bilinear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : Measure ℝ} [IsFiniteMeasure ν] (Q : E →L[ℝ] E →L[ℝ] ℂ)
    (M : E) {η : ℝ → ℂ} (hη : MemLp η ⊤ ν) :
    Continuous fun (p : Lp E 2 ν × Lp E 2 ν) =>
      ∫ t, η t * Q (p.1 t + M) (p.2 t) ∂ν := by
  let μ := (memLp_const (μ := ν) (p := (2 : ℝ≥0∞)) M).toLp _
  let B := Q.holderL ν 2 2 1
  let I := (ContinuousLinearMap.mul ℂ ℂ).lpPairing ν ⊤ 1 (hη.toLp η)
  have hB : Continuous fun p : Lp E 2 ν × Lp E 2 ν => B (p.1 + μ) p.2 :=
    (B.continuous.comp (continuous_fst.add continuous_const)).clm_apply continuous_snd
  refine (I.continuous.comp hB).congr (fun p => ?_)
  change I (B (p.1 + μ) p.2) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [Q.coeFn_holder (r := 1) (p.1 + μ) p.2, Lp.coeFn_add p.1 μ,
    (memLp_const (μ := ν) (p := (2 : ℝ≥0∞)) M).coeFn_toLp, hη.coeFn_toLp]
    with t hB hsum hμ hηt
  change B (p.1 + μ) p.2 t = _ at hB
  change (hη.toLp η) t * B (p.1 + μ) p.2 t = _
  rw [hηt, hB, hsum, Pi.add_apply, hμ]

/-- A separated time and velocity test of the frozen collision term. -/
def timeFrozenCollisionMoment (K : CollisionKernel 3) (n : Fin 3 → ℤ) (φ : S)
    (η : 𝓢(ℝ, ℝ)) {w T : ℝ}
    (g f : Lp (PhaseL2 0 w) 2 (volume.restrict (Ioo 0 T))) : ℂ :=
  ∫ t in Ioo 0 T, (η t : ℂ) * collisionMoment K n φ
    (fun x v => stdMaxwellian 3 v + (velocityRepresentative (g t x) v).re)
    (fun x v => (velocityRepresentative (f t x) v).re)

/-- A continuous collision form makes the time-integrated frozen collision moment continuous in
the pair of paths. -/
private theorem continuous_frozen_collisionMoment_in_time_of_form {K : CollisionKernel 3}
    {w T : ℝ} (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ))
    (Q : PhaseL2 0 w →L[ℝ] PhaseL2 0 w →L[ℝ] ℂ)
    (hQ : ∀ g f : PhaseL2 0 w, Q (g + maxwellianPhase w) f = collisionMoment K n φ
      (fun x v => stdMaxwellian 3 v + (velocityRepresentative (g x) v).re)
      (fun x v => (velocityRepresentative (f x) v).re)) :
    let U := Lp (PhaseL2 0 w) 2 (volume.restrict (Ioo 0 T))
    Continuous fun p : U × U => timeFrozenCollisionMoment K n φ η p.1 p.2 := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top)
  let η₀ (t : ℝ) : ℂ := η t
  have hη : MemLp η₀ ⊤ ν :=
    memLp_top_of_bound (Complex.continuous_ofReal.comp η.continuous).aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 η)
      (ae_of_all _ fun t => by simpa only [η₀, Complex.norm_real] using
        SchwartzMap.norm_le_seminorm ℝ η t)
  exact (continuous_integral_affine_bilinear Q (maxwellianPhase w) hη).congr
    (fun p => integral_congr_ae
      (ae_of_all _ fun t => congrArg (η₀ t * ·) (hQ (p.1 t) (p.2 t))))

/-- The finite Fourier–Schwartz tests in (7.29) are continuous under the
strong time-space convergence of (7.27). -/
theorem continuous_frozen_collisionMoment_in_time {K : CollisionKernel 3}
    {s γ w T : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ)) :
    let U := Lp (PhaseL2 0 w) 2 (volume.restrict (Ioo 0 T))
    Continuous fun p : U × U => timeFrozenCollisionMoment K n φ η p.1 p.2 :=
  (exists_continuous_frozen_density_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ).elim
    (fun Q hQ => continuous_frozen_collisionMoment_in_time_of_form (T := T)
      n φ η Q (fun g f => (hQ g f).2))

/-- The full collision moment in (7.29) is the sum of the two frozen
moments at a fixed point of the iteration. -/
theorem collisionMoment_density_eq_frozen {K : CollisionKernel 3} {s γ k : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (g f : WeightedJet 0 m₀ k)
    (n : Fin 3 → ℤ) (φ : S) :
    Integrable (fun x : Position => weakCollision K (g.density x) (f.density x) φ) ∧
      collisionMoment K n φ g.density f.density =
        collisionMoment K n φ g.density f.perturbation +
          collisionMoment K n φ g.perturbation (fun _ => stdMaxwellian 3) := by
  let F (x : Position) := weakCollision K (g.density x) (f.perturbation x) φ
  let G (x : Position) := weakCollision K (g.perturbation x) (stdMaxwellian 3) φ
  obtain ⟨_, hR⟩ := exists_continuous_frozen_density_collisionMoment hK hk hs hγ.le hγ₁ hkin hw n φ
  obtain ⟨_, hL⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ.le hγ₁ hkin hw n φ
  have hF : Integrable F := (hR (g.component none) (f.component none)).1
  have hG : Integrable G := (hL (g.component none)).1
  have he := density_collision_eq_frozen hK hfwd hk hs₀ hs hγ hγ₁ hkin hw g f φ
  refine ⟨(hF.add hG).congr he.symm, ?_⟩
  let a (x : Position) := UnitAddTorus.mFourier (-n) x
  have hi (q : Position → ℂ) (hq : Integrable q) : Integrable (fun x => a x * q x) :=
    hq.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => ((UnitAddTorus.mFourier (-n)).norm_coe_le_norm x).trans
        UnitAddTorus.mFourier_norm.le)
  unfold collisionMoment
  refine (integral_congr_ae (he.mono fun x hx => congrArg (a x * ·) hx)).trans ?_
  change (∫ x, a x * (F x + G x)) = (∫ x, a x * F x) + ∫ x, a x * G x
  simp_rw [mul_add]
  exact integral_add (hi F hF) (hi G hG)

set_option synthInstance.maxHeartbeats 150000 in
/-- The self-collision moment agrees with the sum of the frozen density-perturbation moment and
the Maxwellian source moment. -/
theorem collisionMoment_self_eq_frozen {K : CollisionKernel 3} {s γ k : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (f : WeightedJet 0 m₀ k)
    (n : Fin 3 → ℤ) (φ : S) :
    Integrable (fun x : Position => weakCollision K (f.density x) (f.density x) φ) ∧
      collisionMoment K n φ f.density f.density =
        collisionMoment K n φ f.density f.perturbation +
          collisionMoment K n φ f.perturbation (fun _ => stdMaxwellian 3) :=
  collisionMoment_density_eq_frozen hK hfwd hk hkin hs₀ hs hγ hγ₁ hw f f n φ

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- A fixed point of the frozen weak equation solves the full Boltzmann
equation in the local solution class. -/
theorem isWeakSolution_of_frozen_fixed_point {K : CollisionKernel 3} {s γ k T : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (f₀ : WeightedJet 0 m₀ k) (f : ℝ → WeightedJet 0 m₀ k)
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    (hr : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal)
    (he : FrozenWeakEquation K T f f f₀) :
    IsWeakSolution K T f₀ f := by
  refine ⟨hf, hr, fun n φ => ?_⟩
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let a (t : ℝ) := (f t).component none
  let C (t : ℝ) := collisionMoment K n φ (f t).density (f t).density
  let P (t : ℝ) := collisionMoment K n φ (f t).density (f t).perturbation
  let M (t : ℝ) := collisionMoment K n φ (f t).perturbation (fun _ => stdMaxwellian 3)
  have hf₂ : MemLp f 2 ν := hf.mono_exponent le_top
  have ha := WeightedJet.memLp_top_component hf₂
  obtain ⟨R, hR⟩ := exists_continuous_frozen_density_collisionMoment hK hk hs hγ.le hγ₁ hkin hw n φ
  obtain ⟨L, hL⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ.le hγ₁ hkin hw n φ
  have hP : Integrable P ν :=
    (memLp_one_iff_integrable.1 (R.memLp_of_bilin 1
      (ha.add (memLp_const (maxwellianPhase _))) ha)).congr
      (ae_of_all _ fun t => (hR (a t) (a t)).2)
  have hM : Integrable M ν :=
    (L.integrable_comp (ha.integrable (by norm_num))).congr (ae_of_all _ fun t => (hL (a t)).2)
  have hC (t : ℝ) := collisionMoment_self_eq_frozen hK hfwd hk hkin hs₀ hs hγ hγ₁ hw (f t) n φ
  have hsum (t : ℝ) : C t = P t + M t := (hC t).2
  refine ⟨ae_of_all _ fun t => (hC t).1, (hP.add hM).congr (ae_of_all _ fun t => (hsum t).symm),
    fun η hη hηT => ?_⟩
  have h := he n φ η hη hηT
  let X (t : ℝ) := frozenPhaseTestResidual K n φ η a t (a t)
  let Y (t : ℝ) := (η t : ℂ) * M t
  have hη_bound : MemLp η ⊤ ν := memLp_top_of_bound η.continuous.aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hY : Integrable Y ν := (hM.mul_of_top_right hη_bound.ofReal).congr (ae_of_all _ fun _ => rfl)
  obtain ⟨L₁, hLp, hLe⟩ := exists_memLp_frozen_complex_residual hK hk hs hγ.le hγ₁ hkin hw n φ η ha
  have hX : Integrable X ν :=
    (memLp_one_iff_integrable.1 ((ContinuousLinearMap.apply ℝ ℂ).memLp_of_bilin 1 ha hLp)).congr
      (ae_of_all _ fun t => hLe t (a t))
  change (∫ t, X t ∂ν) = (η 0 : ℂ) * f₀.moment n φ + (∫ t, Y t ∂ν) at h
  have hint :
      (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * (f t).moment n φ +
        (η t : ℂ) * ((f t).moment n (transportTest n φ) + C t)) =
      (∫ t, Y t - X t ∂ν) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change ((deriv η t : ℝ) : ℂ) * (f t).moment n φ +
      (η t : ℂ) * ((f t).moment n (transportTest n φ) + C t) = Y t - X t
    have hm (ψ : S) : phaseMomentCLM _ n ψ (a t) = (f t).moment n ψ := rfl
    change _ = Y t - (-((deriv η t : ℝ) : ℂ) * phaseMomentCLM _ n φ (a t) -
      (η t : ℂ) * (phaseMomentCLM _ n (transportTest n φ) (a t) + P t))
    rw [hsum, hm, hm]
    unfold Y
    ring
  change (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * (f t).moment n φ +
        (η t : ℂ) * ((f t).moment n (transportTest n φ) + C t)) +
      (η 0 : ℂ) * f₀.moment n φ = 0
  rw [hint, integral_sub hY hX, h]
  ring

/-- `η` belongs to $L^\infty$ with respect to `ν` and the derivative of `(η : ℝ → ℝ)` belongs to
$L^\infty$ with respect to `ν`. -/
private theorem memLp_test_coefficients {ν : Measure ℝ} (η : 𝓢(ℝ, ℝ)) :
    MemLp η ⊤ ν ∧ MemLp (deriv (η : ℝ → ℝ)) ⊤ ν := by
  have coeff (u : 𝓢(ℝ, ℝ)) : MemLp u ⊤ ν :=
    memLp_top_of_bound u.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 u) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ u))
  exact ⟨coeff η, (coeff (SchwartzMap.derivCLM ℝ ℝ η)).ae_eq
    (ae_of_all _ (SchwartzMap.derivCLM_apply ℝ η))⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A solution of the nonlinear weak equation is a fixed point of the
frozen equation used in the iteration. -/
theorem frozen_fixed_point_of_isWeakSolution {K : CollisionKernel 3} {s γ k T : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (hf : IsWeakSolution K T f₀ f) : FrozenWeakEquation K T f f f₀ := by
  intro n φ η hη hηT
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let a (t : ℝ) := (f t).component none
  let P (t : ℝ) := collisionMoment K n φ (f t).density (f t).perturbation
  let M (t : ℝ) := collisionMoment K n φ (f t).perturbation (fun _ => stdMaxwellian 3)
  let X (t : ℝ) := frozenPhaseTestResidual K n φ η a t (a t)
  let Y (t : ℝ) := (η t : ℂ) * M t
  have hf₂ : MemLp f 2 ν := hf.1.mono_exponent le_top
  have ha : MemLp a 2 ν := WeightedJet.memLp_top_component hf₂
  obtain ⟨L, hL⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ.le hγ₁ hkin hw n φ
  have hM : Integrable M ν :=
    (L.integrable_comp (ha.integrable (by norm_num))).congr (ae_of_all _ fun t => (hL (a t)).2)
  have hηb : MemLp η ⊤ ν := (memLp_test_coefficients η).1
  have hY : Integrable Y ν :=
    (hM.mul_of_top_right hηb.ofReal).congr (ae_of_all _ fun _ => rfl)
  obtain ⟨R, hR, hRe⟩ := exists_memLp_frozen_complex_residual hK hk hs hγ.le hγ₁ hkin hw n φ η ha
  have hX : Integrable X ν :=
    (memLp_one_iff_integrable.1 ((ContinuousLinearMap.apply ℝ ℂ).memLp_of_bilin 1 ha hR)).congr
      (ae_of_all _ fun t => hRe t (a t))
  have he := (hf.2.2 n φ).2.2 η hη hηT
  have hi :
      (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * (f t).moment n φ +
        (η t : ℂ) * ((f t).moment n (transportTest n φ) +
          collisionMoment K n φ (f t).density (f t).density)) =
      ∫ t, Y t - X t ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hsum := (collisionMoment_self_eq_frozen hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
      (f t) n φ).2
    change ((deriv η t : ℝ) : ℂ) * (f t).moment n φ +
        (η t : ℂ) * ((f t).moment n (transportTest n φ) +
          collisionMoment K n φ (f t).density (f t).density) =
      Y t - (-((deriv η t : ℝ) : ℂ) * (f t).moment n φ -
        (η t : ℂ) * ((f t).moment n (transportTest n φ) + P t))
    rw [hsum]
    unfold Y P M
    ring
  rw [hi, integral_sub hY hX] at he
  change (∫ t, X t ∂ν) = (η 0 : ℂ) * f₀.moment n φ + ∫ t, Y t ∂ν
  linear_combination -he

set_option maxHeartbeats 3700000 in
/-- The entire separated residual, including the Maxwellian source,
is continuous in the two strong weighted phase L² inputs. -/
theorem exists_continuous_time_frozen_residual {K : CollisionKernel 3} {s γ w T : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ)) :
    let ν := volume.restrict (Ioo 0 T)
    let U := Lp (PhaseL2 0 w) 2 ν
    ∃ L : U × U → ℂ, Continuous L ∧ ∀ g f : U,
      L (g, f) = (∫ t, frozenPhaseTestResidual K n φ η g t (f t) ∂ν) -
        (∫ t, (η t : ℂ) * collisionMoment K n φ
          (fun x v => (velocityRepresentative (g t x) v).re) (fun _ => stdMaxwellian 3) ∂ν) := by
  intro ν U
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  obtain ⟨hη, hη'⟩ := memLp_test_coefficients (ν := ν) η
  let M := (phaseMomentCLM w n φ).restrictScalars ℝ
  let B := (phaseMomentCLM w n (transportTest n φ)).restrictScalars ℝ
  let p (t : ℝ) := -(deriv (η : ℝ → ℝ) t) • M - η t • B
  have hM : MemLp (fun _ : ℝ => M) 2 ν := memLp_const M
  have hB : MemLp (fun _ : ℝ => B) 2 ν := memLp_const B
  have hp : MemLp p 2 ν := (hM.smul hη'.neg).sub (hB.smul hη)
  obtain ⟨L, hL⟩ := exists_L2_time_residual_functional hp
  obtain ⟨Q, hQ⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ hγ₁ hkin hw n φ
  let q (t : ℝ) := η t • Q
  have hq₀ : MemLp (fun _ : ℝ => Q) 2 ν := memLp_const Q
  have hq : MemLp q 2 ν := hq₀.smul hη
  obtain ⟨J, hJ⟩ := exists_L2_time_residual_functional hq
  let R (p : U × U) := timeFrozenCollisionMoment K n φ η p.1 p.2
  have hR : Continuous R := continuous_frozen_collisionMoment_in_time hK hk hs hγ hγ₁ hkin hw
    n φ η
  refine ⟨fun u => L u.2 - R u - J u.1,
    ((L.continuous.comp continuous_snd).sub hR).sub (J.continuous.comp continuous_fst), ?_⟩
  intro g f
  let r (t : ℝ) := frozenPhaseTestResidual K n φ η (⇑g) t (f t)
  let c (t : ℝ) := (η t : ℂ) * collisionMoment K n φ
    (fun x v => stdMaxwellian 3 v + (velocityRepresentative (g t x) v).re)
    (fun x v => (velocityRepresentative (f t x) v).re)
  have hP : Integrable (fun t => p t (f t)) ν := memLp_one_iff_integrable.1
    ((ContinuousLinearMap.apply ℝ ℂ).memLp_of_bilin 1 (Lp.memLp f) hp)
  obtain ⟨P, hP₂, hPe⟩ := exists_memLp_frozen_complex_residual hK hk hs hγ hγ₁ hkin hw
    n φ η (Lp.memLp g)
  have hri : Integrable r ν :=
    (memLp_one_iff_integrable.1 ((ContinuousLinearMap.apply ℝ ℂ).memLp_of_bilin 1
      (Lp.memLp f) hP₂)).congr (ae_of_all _ fun t => hPe t (f t))
  have hpr (t : ℝ) : p t (f t) - c t = r t := by
    simp only [p, c, r, frozenPhaseTestResidual, sub_apply, smul_apply, Complex.real_smul,
      Complex.ofReal_neg, ContinuousLinearMap.coe_restrictScalars', M, B]
    ring
  have hci : Integrable c ν := (hP.sub hri).congr (ae_of_all _ fun t => by
    change p t (f t) - r t = c t
    rw [← hpr]
    ring)
  have he₁ : L f - R (g, f) = ∫ t, r t ∂ν := by
    rw [hL f]
    change (∫ t, p t (f t) ∂ν) - (∫ t, c t ∂ν) = _
    exact (integral_sub hP hci).symm.trans (integral_congr_ae (ae_of_all _ hpr))
  have he₂ : J g = ∫ t, (η t : ℂ) * collisionMoment K n φ
      (fun x v => (velocityRepresentative (g t x) v).re) (fun _ => stdMaxwellian 3) ∂ν := by
    rw [hJ g]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    simp only [q, smul_apply, Complex.real_smul, (hQ (g t)).2]
  exact congrArg₂ (· - ·) he₁ he₂

set_option maxHeartbeats 580000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The strong convergence of both phase inputs passes the separated
frozen weak equations to the limit. -/
theorem frozen_weak_equation_of_strong_top_limit {K : CollisionKernel 3} {s γ k T : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (f₀ : WeightedJet 0 m₀ k)
    (g f : ℕ → ℝ → WeightedJet 0 m₀ k) (G F : ℝ → WeightedJet 0 m₀ k)
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict (Ioo 0 T)))
    (hf : ∀ j, MemLp (f j) 2 (volume.restrict (Ioo 0 T)))
    (hG : MemLp G 2 (volume.restrict (Ioo 0 T))) (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (heq : ∀ j, FrozenWeakEquation K T (g j) (f j) f₀) :
    let G₀ := (WeightedJet.memLp_top_component hG).toLp _
    let F₀ := (WeightedJet.memLp_top_component hF).toLp _
    Tendsto (fun j => (WeightedJet.memLp_top_component (hg j)).toLp _) atTop (𝓝 G₀) →
    Tendsto (fun j => (WeightedJet.memLp_top_component (hf j)).toLp _) atTop (𝓝 F₀) →
    FrozenWeakEquation K T G F f₀ := by
  intro G₀ F₀ hgt hft n φ η hη hηT
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let w := derivativeWeight m₀ k none
  obtain ⟨L, hL, hLe⟩ := exists_continuous_time_frozen_residual (T := T) hK hk hs hγ hγ₁
    hkin hw n φ η
  have he (g f : ℝ → WeightedJet 0 m₀ k) (hg : MemLp g 2 ν) (hf : MemLp f 2 ν) :
      L ((WeightedJet.memLp_top_component hg).toLp _,
          (WeightedJet.memLp_top_component hf).toLp _) =
        (∫ t, frozenPhaseTestResidual K n φ η (fun r => (g r).component none)
          t ((f t).component none) ∂ν) -
          (∫ t, (η t : ℂ) * collisionMoment K n φ (g t).perturbation
            (fun _ => stdMaxwellian 3) ∂ν) := by
    rw [hLe]
    congr 1
    · apply integral_congr_ae
      filter_upwards [(WeightedJet.memLp_top_component hg).coeFn_toLp,
        (WeightedJet.memLp_top_component hf).coeFn_toLp] with t ht ht'
      unfold frozenPhaseTestResidual
      rw [show ((WeightedJet.memLp_top_component hg).toLp _) t = (g t).component none from ht,
        show ((WeightedJet.memLp_top_component hf).toLp _) t = (f t).component none from ht']
    · apply integral_congr_ae
      filter_upwards [(WeightedJet.memLp_top_component hg).coeFn_toLp] with t ht
      rw [show ((WeightedJet.memLp_top_component hg).toLp _) t = (g t).component none from ht]
      rfl
  have h := (hL.tendsto (G₀, F₀)).comp (hgt.prodMk_nhds hft)
  have h₀ (j : ℕ) :
      L ((WeightedJet.memLp_top_component (hg j)).toLp _,
        (WeightedJet.memLp_top_component (hf j)).toLp _) = (η 0 : ℂ) * f₀.moment n φ := by
    rw [he _ _ (hg j) (hf j)]
    exact sub_eq_of_eq_add (heq j n φ η hη hηT)
  have hlim := tendsto_nhds_unique h (tendsto_const_nhds.congr fun j => (h₀ j).symm)
  change L (G₀, F₀) = _ at hlim
  rw [he G F hG hF] at hlim
  exact eq_add_of_sub_eq hlim

end KineticTheory.Boltzmann.AMSY
