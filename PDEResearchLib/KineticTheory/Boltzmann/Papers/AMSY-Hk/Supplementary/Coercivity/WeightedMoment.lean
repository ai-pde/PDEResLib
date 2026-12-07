import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # The signed square estimate in AMSY Proposition 3.2 -/

open MeasureTheory Metric PDEResLib Set Filter
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- The unit sphere centered at the origin of `V`. -/
local notation "Ω" => sphere (0 : V) 1

/-- The pointwise signed form of (3.15) followed by the square bound on its first term. -/
theorem weighted_collision_mul_sub_le_square_add (k : ℝ) (f : V → ℝ) (v w : V) (σ : Ω) :
    let p := postVel v w σ
    let a := commutatorCosine k (⟪v - w, (σ : V)⟫ / ‖v - w‖)
    let u (y : V) := bracket y ^ k * f y
    f v * (bracket p ^ k * u p - bracket v ^ k * u v) ≤
      ((a * u p) ^ 2 - u v ^ 2) / 2 +
        f v * u p * (bracket p ^ k - bracket v ^ k * a) := by
  intro p a u
  have he : f v * (bracket p ^ k * u p - bracket v ^ k * u v) =
      u v * (a * u p) - u v ^ 2 + f v * u p * (bracket p ^ k - bracket v ^ k * a) := by
    unfold u
    ring
  rw [he]
  linarith [sq_nonneg (a * u p - u v)]

/-- `fun v => bracket v ^ γ * u v ^ 2` is integrable. -/
private theorem integrable_weighted_schwartz_sq (γ : ℝ) (u : S) :
    Integrable (fun v => bracket v ^ γ * u v ^ 2) := by
  let U := SchwartzMap.smulLeftCLM ℝ u u
  have hU (v : V) : U v = u v ^ 2 :=
    (SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth u v).trans (pow_two _).symm
  exact ((weightedSchwartzCLM γ U).integrable (μ := (volume : Measure V))).congr
    (ae_of_all _ fun v => by rw [weightedSchwartzCLM_apply, hU])

/-- The cutoff decomposition (3.15) with the dissipative square retained. -/
theorem cutoff_weighted_self_eq_integral_square_sub_add {K : CollisionKernel 3}
    {s γ k ε : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (hk₀ : 0 ≤ k) (hε : 0 < ε) (F f : S) :
    let J := K.angularTruncation ε
    let u := weightedSchwartzCLM k f
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let a (x : Z) := commutatorCosine k (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖)
    Cutoff.weakCollision J F f (weightedSchwartzCLM k u) =
      (∫ x, F x.1.2 * ((a x * u (p x)) ^ 2 - u x.1.1 ^ 2) ∂J.collisionMeasure) / 2 -
        (∫ x, F x.1.2 * (a x * u (p x) - u x.1.1) ^ 2 ∂J.collisionMeasure) / 2 +
        ∫ x, F x.1.2 * f x.1.1 * u (p x) *
          (bracket (p x) ^ k - bracket x.1.1 ^ k * a x) ∂J.collisionMeasure := by
  intro J u p a
  have hI := (integral_cutoff_pairing_schwartz hK hfwd hk hkin hγ hε F f
    (weightedSchwartzCLM k u)).1
  have hFi : Integrable (fun v => bracket v ^ γ * |F v|) := by
    simpa only [weightedSchwartzCLM_apply, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)] using
      (weightedSchwartzCLM γ F).integrable.abs
  have hfi := integrable_weighted_schwartz_sq γ u
  rw [show (weightedSchwartzCLM k u : V → ℝ) = fun v => bracket v ^ k * u v from
    funext (weightedSchwartzCLM_apply k u)]
  simp only [u, weightedSchwartzCLM_apply] at hI hfi ⊢
  exact cutoff_weighted_self_eq_integral_square_sub_add_of_integrable hK hfwd hk hkin hγ
    hk₀ hε F.continuous.measurable f.continuous.measurable hFi hfi (Or.inl hI)

/-- At each positive angular cutoff, the signed decomposition (3.15)
bounds the weighted weak collision pairing by a square difference and the commutator
with the incoming cosine factor. -/
theorem cutoff_weighted_self_le_integral_square_add {K : CollisionKernel 3}
    {s γ k ε : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (hk₀ : 0 ≤ k) (hε : 0 < ε) (F f : S) (hF : ∀ w, 0 ≤ F w) :
    let J := K.angularTruncation ε
    let u := weightedSchwartzCLM k f
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let a (x : Z) := commutatorCosine k (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖)
    Cutoff.weakCollision J F f (weightedSchwartzCLM k u) ≤
      (∫ x, F x.1.2 * ((a x * u (p x)) ^ 2 - u x.1.1 ^ 2) ∂J.collisionMeasure) / 2 +
        ∫ x, F x.1.2 * f x.1.1 * u (p x) *
          (bracket (p x) ^ k - bracket x.1.1 ^ k * a x) ∂J.collisionMeasure := by
  intro J u p a
  rw [cutoff_weighted_self_eq_integral_square_sub_add hK hfwd hk hkin hγ hk₀ hε F f]
  have hL : 0 ≤ ∫ x, F x.1.2 * (a x * u (p x) - u x.1.1) ^ 2 ∂J.collisionMeasure :=
    integral_nonneg fun x => mul_nonneg (hF x.1.2) (sq_nonneg _)
  dsimp only
  linarith

/-- The cutoff decomposition (3.15) with the velocity moment factored as in (3.16). -/
theorem cutoff_weighted_self_eq_moment_sub_add {K : CollisionKernel 3}
    {s γ k ε : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (hk₀ : 0 ≤ k) (hp : 0 ≤ 2 * k - 3 - γ) (hε : 0 < ε) (F f : S)
    (hF : ∀ w, 0 ≤ F w) :
    let J := K.angularTruncation ε
    let u := weightedSchwartzCLM k f
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let a (x : Z) := commutatorCosine k (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖)
    Cutoff.weakCollision J F f (weightedSchwartzCLM k u) =
      -(angularCosineLoss J (2 * k - 3 - γ) / 2) *
        (∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2) -
        (∫ x, F x.1.2 * (a x * u (p x) - u x.1.1) ^ 2 ∂J.collisionMeasure) / 2 +
        ∫ x, F x.1.2 * f x.1.1 * u (p x) *
          (bracket (p x) ^ k - bracket x.1.1 ^ k * a x) ∂J.collisionMeasure := by
  intro J u p a
  have hI := (integral_cutoff_pairing_schwartz hK hfwd hk hkin hγ hε F f
    (weightedSchwartzCLM k u)).1
  have hFi : Integrable (fun v => bracket v ^ γ * |F v|) := by
    simpa only [weightedSchwartzCLM_apply, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)] using
      (weightedSchwartzCLM γ F).integrable.abs
  have hfi := integrable_weighted_schwartz_sq γ u
  rw [show (weightedSchwartzCLM k u : V → ℝ) = fun v => bracket v ^ k * u v from
    funext (weightedSchwartzCLM_apply k u)]
  simp only [u, weightedSchwartzCLM_apply] at hI hfi ⊢
  exact cutoff_weighted_self_eq_moment_sub_add_of_integrable hK hfwd hk hkin hγ hk₀ hp hε
    F.continuous.measurable hF f.continuous.measurable hFi hfi (Or.inl hI)

/-- The non-cutoff moment estimate in (3.15)–(3.17), before bounding the
regular and odd parts of the remaining commutator. -/
theorem weak_weighted_self_le_moment_add_cosine_commutator {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hk₀ : 0 ≤ k) (hp : 1 ≤ 2 * k - 3 - γ)
    (F f : S) (hF : ∀ w, 0 ≤ F w)
    (hR : Integrable (regularCosineCommutatorIntegrand k F f (weightedSchwartzCLM k f))
      K.collisionMeasure) :
    let u := weightedSchwartzCLM k f
    weakCollision K F f (weightedSchwartzCLM k u) ≤
      -(angularCosineLoss K (2 * k - 3 - γ) / 2) *
        (∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2) +
      (∫ x, regularCosineCommutatorIntegrand k F f u x ∂K.collisionMeasure) +
      k * ∫ x, oddCommutatorIntegrand (commutatorCosine k) F u u x ∂K.collisionMeasure := by
  intro u
  let A := commutatorCosine k
  let R := regularCosineCommutatorIntegrand k F f u
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
  let O (x : Z) := A (t x) * ⟪x.1.2, p x - x.1.1⟫ * u (p x) * F x.1.2 *
    (bracket x.1.1 ^ (-2 : ℝ) * u x.1.1)
  have hA := measurable_commutatorCosine k
  have hA₁ := abs_commutatorCosine_le_one hk₀
  have hQ := tendsto_cutoff_pairing_schwartz hK hs₀ hs hγ hk hkin F f
    (weightedSchwartzCLM k u)
  have hM := ((tendsto_angularCosineLoss_angularTruncation hK hs hp).div_const 2).neg.mul_const
    (∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2)
  have hreg := tendsto_integral_regular_cosine_commutator_cutoff hk hK.measurable_ang
    hkin hγ k F f u hR
  have ht := hK.of_order_le (le_max_left s (1 / 2))
  have hodd := tendsto_integral_odd_commutator_cutoff ht hfwd hk hkin (le_max_right s (1 / 2))
    (max_lt hs (by norm_num)) hγ.le hA hA₁ F u u
  refine le_of_tendsto_of_tendsto hQ ((hM.add hreg).add (hodd.const_mul k)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  let J := K.angularTruncation ε
  change Cutoff.weakCollision J F f (weightedSchwartzCLM k u) ≤
    -(angularCosineLoss J (2 * k - 3 - γ) / 2) *
      (∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2) +
    (∫ x, R x ∂J.collisionMeasure) + k * ∫ x, O x ∂J.collisionMeasure
  rw [cutoff_weighted_self_eq_moment_sub_add hK hfwd hk hkin hγ.le hk₀
    (by linarith : 0 ≤ 2 * k - 3 - γ) hε' F f hF]
  have hL : 0 ≤ ∫ x, F x.1.2 * (A (t x) * u (p x) - u x.1.1) ^ 2 ∂J.collisionMeasure :=
    integral_nonneg fun x => mul_nonneg (hF x.1.2) (sq_nonneg _)
  have hRε := hR.mono_measure (collisionMeasure_angularTruncation_le K ε)
  have hW (v : V) : bracket v ^ (-2 : ℝ) * u v = bracket v ^ (k - 2) * f v := by
    rw [weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos v)]
    congr 2
    ring
  have hOε : Integrable O J.collisionMeasure := by
    have hh := (integrable_cutoff_weighted_displacement hK hfwd hk hkin hγ.le hε' hA hA₁ F
      (weightedSchwartzCLM (k - 2) f) u).1
    simpa only [O, hW, weightedSchwartzCLM_apply] using hh
  have hE : (∫ x, F x.1.2 * f x.1.1 * u (p x) *
        (bracket (p x) ^ k - bracket x.1.1 ^ k * A (t x)) ∂J.collisionMeasure) =
      (∫ x, R x ∂J.collisionMeasure) + k * ∫ x, O x ∂J.collisionMeasure := by
    rw [← integral_const_mul, ← integral_add hRε (hOε.const_mul k)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hcos : 0 ≤ Real.cos (Real.arccos (t x) / 2) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.arccos_nonneg (t x), Real.pi_pos],
        by linarith [Real.arccos_le_pi (t x)]⟩
    simp only [regularCosineCommutatorIntegrand, regularCommutatorIntegrand,
      O, hW, A, commutatorCosine, p, t]
    rw [Real.mul_rpow (bracket_pos _).le hcos]
    ring
  change _ - (∫ x, F x.1.2 * (A (t x) * u (p x) - u x.1.1) ^ 2 ∂J.collisionMeasure) / 2 +
      (∫ x, F x.1.2 * f x.1.1 * u (p x) *
        (bracket (p x) ^ k - bracket x.1.1 ^ k * A (t x)) ∂J.collisionMeasure) ≤ _
  rw [hE]
  linarith

/-- The strictly negative velocity moment in (3.18) on the weighted Lebesgue domain. -/
theorem exists_neg_angularCosineLoss_mul_kinetic_le_of_measurable
    {K : CollisionKernel 3} {s γ a c : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : 0 ≤ γ) (ha : 0 < a) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ δ > 0, ∃ A > 0, ∀ p ≥ 1, ∀ {g u : V → ℝ}, Measurable g → Measurable u →
      Integrable (fun w => bracket w ^ γ * |g w|) →
      Integrable (fun v => bracket v ^ γ * u v ^ 2) →
      (∫ w, bracket w ^ γ * |g w|) ≤ δ →
      -(angularCosineLoss K p / 2) *
        (∫ w : V, (stdMaxwellian 3 w + g w) * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2) ≤
        -A * ∫ v, bracket v ^ γ * u v ^ 2 := by
  obtain ⟨r, hr, hlowK⟩ := exists_integral_kinetic_perturbation_sq_ge hγ
  obtain ⟨b, hb, hlowB⟩ := exists_pos_le_angularCosineLoss hK hfwd hs ha hc hlow
  refine ⟨r / 2, by positivity, b * r / 4, by positivity, ?_⟩
  intro p hp g u hg hu hgi hui hgSmall
  let U := ∫ v, bracket v ^ γ * u v ^ 2
  have hU : 0 ≤ U := integral_nonneg fun v => mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _)
  have hKinetic := hlowK hg hu hgi hui
  have hB := hlowB p hp
  have hB₀ : 0 ≤ angularCosineLoss K p := hb.le.trans hB
  have hKinetic' : r / 2 * U ≤
      ∫ w : V, (stdMaxwellian 3 w + g w) * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith) hU).trans hKinetic
  calc
    _ ≤ -(angularCosineLoss K p / 2) * (r / 2 * U) :=
      mul_le_mul_of_nonpos_left hKinetic' (by linarith)
    _ ≤ -(b / 2) * (r / 2 * U) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) hU)
    _ = _ := by unfold U; ring

/-- The strictly negative velocity moment in (3.18) for a Schwartz test. -/
theorem exists_neg_angularCosineLoss_mul_kinetic_le
    {K : CollisionKernel 3} {s γ a c : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : 0 ≤ γ) (ha : 0 < a) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ δ > 0, ∃ A > 0, ∀ p ≥ 1, ∀ {g : V → ℝ} (u : S), Measurable g →
      Integrable (fun w => bracket w ^ γ * |g w|) →
      (∫ w, bracket w ^ γ * |g w|) ≤ δ →
      -(angularCosineLoss K p / 2) *
        (∫ w : V, (stdMaxwellian 3 w + g w) * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2) ≤
        -A * ∫ v, bracket v ^ γ * u v ^ 2 := by
  obtain ⟨δ, hδ, A, hA, h⟩ :=
    exists_neg_angularCosineLoss_mul_kinetic_le_of_measurable hK hfwd hs hγ ha hc hlow
  refine ⟨δ, hδ, A, hA, fun p hp g u hg hgi hgs => ?_⟩
  exact h p hp hg u.continuous.measurable hgi (integrable_weighted_schwartz_sq γ u) hgs

end KineticTheory.Boltzmann.AMSY
