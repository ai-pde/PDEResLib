import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CollisionUpper
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.MaxwellianCommutator

/-! # The Maxwellian pairing in AMSY Proposition 3.3 -/

open MeasureTheory Metric PDEResLib
open scoped SchwartzMap ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The weighted embedding of Schwartz functions into the velocity Lebesgue space. -/
local notation "j" => weightedSchwartzToLp (E := V)
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * g v) q volume`. -/
local notation "N[" p "," q "," g "]" =>
  eLpNorm (fun v : V => bracket v ^ (p : ℝ) * g v) q volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (p : ℝ) * g
v) q volume)`. -/
local notation "n[" p "," q "," g "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (p : ℝ) * g v) q volume)

/-- If `p ≤ q`, then `n[p,r,f]` is bounded above by `n[q,r,f]`. -/
private theorem norm_weighted_schwartz_mono {p q : ℝ} (hpq : p ≤ q)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (f : S) : n[p,r,f] ≤ n[q,r,f] :=
  ENNReal.toReal_mono (weightedSchwartz_eLpNorm_ne_top _ _ _) (weightedNorm_mono hpq _ _)

/-- The norm of `jH 0 0 h` equals the norm of `j 0 2 h`. -/
private theorem norm_ofRealSchwartz_zero_zero (h : S) : ‖jH 0 0 h‖ = ‖j 0 2 h‖ := by
  rw [WeightedBesselPotentialSpace.norm_ofRealSchwartzₗ, ← toReal_enorm,
    WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  have hE : SchwartzMap.smulLeftCLM ℂ (bracketWeight (0 : ℝ)) (cS h) = cS h := by
    ext v
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
      bracketWeight_zero]
    simp
  rw [hE, BesselPotentialSpace.enorm_ofSchwartz_zero, norm_weightedSchwartzToLp]
  simp only [Real.rpow_zero, one_mul]
  congr 1
  exact eLpNorm_congr_norm_ae (ae_of_all _ fun v => by
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.norm_real])

set_option maxHeartbeats 800000 in
/-- The term (3.24) in which one copy of the velocity weight is placed on
the Maxwellian. Only the two weighted Lebesgue norms of the outer inputs enter. -/
theorem exists_norm_weakCollision_weightedMaxwellian_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hweight : 3 / 2 + γ + 2 * s < k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g h : S,
      ‖weakCollision K g (weightedSchwartzCLM k (stdMaxwellianPowerRealSchwartz 3 1 one_pos))
        (cS h)‖ ≤ D * ‖j k 2 g‖ * ‖j 0 2 h‖ := by
  let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  let U := weightedSchwartzCLM k M
  obtain ⟨A, hA, Q, hQ, hEq⟩ := exists_weakCollision_weighted_extension
    (m := γ / 2) (σ := s) hK hfwd hs₀ hs hγ (by positivity) (by linarith) le_rfl hkin
  obtain ⟨B, hB, hb⟩ := exists_eLpNorm_weighted_one_le_two
    (p := γ + 2 * s) (k := k) (by linarith)
  let H := ‖jH (s + s) (γ / 2 + 2 * s + γ / 2) U‖
  refine ⟨A * H * (B.toReal + 1), by positivity, fun g h => ?_⟩
  have hL : n[γ + 2 * s,1,g] ≤ B.toReal * ‖j k 2 g‖ := by
    have hi := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hB (weightedSchwartz_eLpNorm_ne_top _ _ g)) (hb g.continuous.measurable)
    simpa only [ENNReal.toReal_mul, norm_weightedSchwartzToLp] using hi
  have hN : ‖weightedSchwartzToIntersection (max (γ / 2 - γ / 2) 0 + γ + 2 * s) 0 g‖ ≤
      (B.toReal + 1) * ‖j k 2 g‖ := by
    rw [sub_self, max_self, zero_add, norm_weightedSchwartzToIntersection, add_mul, one_mul,
      norm_weightedSchwartzToLp]
    exact add_le_add (by simpa only [norm_weightedSchwartzToLp] using hL)
      (norm_weighted_schwartz_mono (by linarith : 0 ≤ k) 2 g)
  rw [← hEq g U h]
  have hh := hQ (weightedSchwartzToIntersection _ _ g) (jH _ _ U) (jH _ _ h)
  have ht : ‖jH (s - s) (γ / 2 - γ / 2) h‖ = ‖j 0 2 h‖ := by
    rw [sub_self, sub_self, norm_ofRealSchwartz_zero_zero]
  rw [ht] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hA) (norm_nonneg _))
    (norm_nonneg _)).trans_eq ?_)
  dsimp only [H]
  ring

/-- A real test lifted to complex scalars gives the same weak collision pairing. -/
theorem weakCollision_ofReal_schwartz_test (K : CollisionKernel 3) (F G φ : V → ℝ)
    (hφ : Differentiable ℝ φ) :
    weakCollision K F G (fun v => (φ v : ℂ)) = ((weakCollision K F G φ : ℝ) : ℂ) := by
  have hd (v : V) : fderiv ℝ (fun w => (φ w : ℂ)) v =
      Complex.ofRealCLM.comp (fderiv ℝ φ v) :=
    (Complex.ofRealCLM.hasFDerivAt.comp v (hφ v).hasFDerivAt).fderiv
  unfold weakCollision angularRemainder
  simp_rw [hd, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have he (v w : V) (σ : Metric.sphere (0 : V) 1) :
      (if ‖postVel v w σ - v‖ ≤ 1 then ((fderiv ℝ φ v (postVel v w σ - v) : ℝ) : ℂ) else 0) =
        ((if ‖postVel v w σ - v‖ ≤ 1 then fderiv ℝ φ v (postVel v w σ - v) else 0 : ℝ) : ℂ) := by
    split_ifs <;> simp
  simp_rw [he, ← Complex.ofReal_sub, Complex.real_smul, ← Complex.ofReal_mul,
    integral_complex_ofReal, ← Complex.ofReal_add, smul_eq_mul]
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]

/-- `N[0,1,stdMaxwellianPowerRealSchwartz 3 1 one_pos]` equals one. -/
private theorem maxwellian_mass :
    N[0,1,stdMaxwellianPowerRealSchwartz 3 1 one_pos] = 1 := by
  simp only [Real.rpow_zero, one_mul]
  rw [eLpNorm_one_eq_lintegral_enorm]
  have h (v : V) : stdMaxwellianPowerRealSchwartz 3 1 one_pos v = stdMaxwellian 3 v := by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  simp_rw [h, ← ofReal_norm, Real.norm_of_nonneg (stdMaxwellian_pos _).le]
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_stdMaxwellian, ENNReal.ofReal_one]
  · exact (stdMaxwellianPowerRealSchwartz 3 1 one_pos).integrable.congr (ae_of_all _ h)
  · exact ae_of_all _ fun v => (stdMaxwellian_pos v).le

/-- If `p + 3 / 2 < k`, then there exists `D : ℝ` such that `D` is nonnegative and for every `g :
S`, `n[p,1,g]` is bounded above by `D * ‖j k 2 g‖`. -/
private theorem weighted_one_le_two_schwartz {p k : ℝ} (hw : p + 3 / 2 < k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g : S, n[p,1,g] ≤ D * ‖j k 2 g‖ := by
  obtain ⟨D, hD, h⟩ := exists_eLpNorm_weighted_one_le_two (p := p) (k := k) (by linarith)
  refine ⟨D.toReal, ENNReal.toReal_nonneg, fun g => ?_⟩
  have hb := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hD (weightedSchwartz_eLpNorm_ne_top _ _ g)) (h g.continuous.measurable)
  simpa only [ENNReal.toReal_mul, norm_weightedSchwartzToLp] using hb

set_option maxHeartbeats 1000000 in
/-- The odd commutator against the Maxwellian is bounded by the weighted norms of its velocity
tests. -/
private theorem exists_norm_maxwellian_odd_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hweight : 9 / 2 + γ / 2 + 2 * s < k)
    (hk₀ : 0 ≤ k) (U : S) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g h : S,
      ‖∫ x, oddCommutatorIntegrand (commutatorCosine k) g U h x ∂K.collisionMeasure‖ ≤
        D * ‖j k 2 g‖ * ‖j 0 2 h‖ := by
  have ha := measurable_commutatorCosine k
  have hb := abs_commutatorCosine_le_one hk₀
  by_cases hsm : s < 1 / 2
  · obtain ⟨A, hA, h⟩ := exists_enorm_integral_mild_odd_commutator_two_inputs_le
      hK hfwd hk hkin hsm hγ.le hγ₁
    by_cases hw : (2 + γ) + 3 / 2 < k
    · obtain ⟨D, hD, hDg⟩ := weighted_one_le_two_schwartz hw
      refine ⟨A.toReal * ‖j 0 2 U‖ * D, by positivity, fun g v => ?_⟩
      have he := ENNReal.toReal_mono
        (show A * eLpNorm (U : V → ℝ) 2 volume * eLpNorm (v : V → ℝ) 2 volume *
            N[2 + γ,1,g] ≠ ⊤ by
          have hu := (U.memLp 2 volume).eLpNorm_ne_top
          have hv := (v.memLp 2 volume).eLpNorm_ne_top
          have hg := weightedSchwartz_eLpNorm_ne_top (2 + γ) 1 g
          finiteness) (h ha hb g U v)
      simp only [toReal_enorm, ENNReal.toReal_mul] at he
      simp only [norm_weightedSchwartzToLp, Real.rpow_zero, one_mul]
      have h' := hDg g
      rw [norm_weightedSchwartzToLp] at h'
      exact he.trans ((mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq (by ring))
    · exfalso
      linarith
  · obtain ⟨A, hA, h⟩ := exists_lintegral_odd_commutator_fixed_schwartz_le
      hK hfwd hk hkin hγ.le hγ₁ hs ha hb U
    obtain ⟨D, hD, hDg⟩ := weighted_one_le_two_schwartz (p := 3 + γ) (k := k)
      (by linarith [le_of_not_gt hsm])
    refine ⟨A.toReal * D, by positivity, fun g v => ?_⟩
    have he := (enorm_integral_le_lintegral_enorm _).trans
      (h g.continuous.measurable v.continuous.measurable)
    have he' := ENNReal.toReal_mono (show A * N[3 + γ,1,g] *
        eLpNorm (v : V → ℝ) 2 volume ≠ ⊤ by
      have hv := (v.memLp 2 volume).eLpNorm_ne_top
      have hg := weightedSchwartz_eLpNorm_ne_top (3 + γ) 1 g
      finiteness) he
    simp only [toReal_enorm, ENNReal.toReal_mul] at he'
    rw [norm_weightedSchwartzToLp 0]
    simp only [Real.rpow_zero, one_mul]
    refine he'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hDg g) (ENNReal.toReal_nonneg (a := A)))
      (show 0 ≤ (eLpNorm (v : V → ℝ) 2 volume).toReal from ENNReal.toReal_nonneg)).trans_eq ?_)
    ring

set_option maxHeartbeats 1200000 in
/-- AMSY Proposition 3.3 on smooth inputs, with the coefficient of the highest
weight equal to the partner angular moment from Proposition 3.1. -/
theorem exists_norm_maxwellian_collision_schwartz_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hweight : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g h : S,
      ‖weakCollision K g (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
          (cS (weightedSchwartzCLM k h))‖ ≤
        (partnerAngularMoment K γ k).toReal * ‖j (k + γ / 2) 2 g‖ * ‖j (γ / 2) 2 h‖ +
        D * ‖j k 2 g‖ * ‖j (γ / 2) 2 h‖ := by
  let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  let U := weightedSchwartzCLM k M
  let P := partnerAngularMoment K γ k
  let P' := partnerAngularMoment K 0 (k - γ)
  let B := commutatorAngularMoment K 2
  have hk₀ : 0 ≤ k := by linarith
  have hP : P ≠ ⊤ := partnerAngularMoment_ne_top hK hfwd hs₀.le (by linarith)
  have hP' : P' ≠ ⊤ := partnerAngularMoment_ne_top hK hfwd hs₀.le (by linarith)
  have hB : B ≠ ⊤ := commutatorAngularMoment_ne_top hK hfwd (by norm_num) (by linarith)
  obtain ⟨A, hA, hR⟩ := exists_lintegral_regular_commutator_split_le hγ.le hγ₁
    (show 9 / 2 ≤ k by linarith)
  obtain ⟨D₀, hD₀, h₀⟩ := exists_norm_weakCollision_weightedMaxwellian_le hK hfwd hs₀ hs hγ hkin
    (show 3 / 2 + γ + 2 * s < k by linarith)
  obtain ⟨D₁, hD₁, h₁⟩ := exists_norm_maxwellian_odd_le hK hfwd hk hkin hs₀.le hs hγ hγ₁
    hweight hk₀ U
  obtain ⟨D₂, hD₂, h₂⟩ := weighted_one_le_two_schwartz
    (show (2 + γ) + 3 / 2 < k by linarith)
  obtain ⟨D₃, hD₃, h₃⟩ := weighted_one_le_two_schwartz
    (show γ + 3 / 2 < k by linarith)
  let D := P'.toReal * n[γ,1,M] + A.toReal * B.toReal *
    (n[1 + γ,1,M] + D₂ * n[k,2,M] + D₃ * n[k + γ / 2,2,M]) + k * D₁ + D₀
  refine ⟨D, by unfold D; positivity, fun g h => ?_⟩
  have hbase := hR hK.measurable_ang hfwd hk hkin g.continuous.measurable
    M.continuous.measurable h.continuous.measurable
  change _ ≤ P * N[0,1,M] * N[k + γ / 2,2,g] * N[γ / 2,2,h] +
      P' * N[γ,1,M] * N[k,2,g] * N[0,2,h] +
      A * B * (N[1 + γ,1,M] * N[k,2,g] * N[0,2,h] +
        N[2 + γ,1,g] * N[k,2,M] * N[0,2,h] +
        N[γ,1,g] * N[k + γ / 2,2,M] * N[γ / 2,2,h]) at hbase
  have hFin (p : ℝ) (q : ℝ≥0∞) (f : S) :
      N[p,q,f] ≠ ⊤ := weightedSchwartz_eLpNorm_ne_top p q f
  have hTop : (∫⁻ x, ‖regularCommutatorIntegrand k g M h x‖ₑ ∂K.collisionMeasure) ≠ ⊤ :=
    ne_top_of_le_ne_top (by
      repeat first
        | assumption
        | exact hFin _ _ _
        | apply ENNReal.add_ne_top.mpr; constructor
        | apply ENNReal.mul_ne_top) hbase
  have hi : Integrable (regularCommutatorIntegrand k g M h) K.collisionMeasure :=
    ⟨(measurable_regularCommutatorIntegrand k g.continuous.measurable
      M.continuous.measurable h.continuous.measurable).aestronglyMeasurable, hTop.lt_top⟩
  have hreg := ENNReal.toReal_mono
    (by
      repeat first
        | assumption
        | exact hFin _ _ _
        | apply ENNReal.add_ne_top.mpr; constructor
        | apply ENNReal.mul_ne_top)
    ((enorm_integral_le_lintegral_enorm _).trans hbase)
  simp (disch := repeat first
      | assumption
      | exact hFin _ _ _
      | apply ENNReal.add_ne_top.mpr; constructor
      | apply ENNReal.mul_ne_top) only [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_add,
    show N[0,1,M] = 1 from maxwellian_mass, mul_one] at hreg
  have hK' := hK.of_order_le (le_max_left s (1 / 2))
  have he := weak_weight_commutator_eq_regular_add_odd hK' hfwd hk hkin
    (le_max_right s (1 / 2)) (max_lt hs (by norm_num)) hγ hk₀ g M h hi
  have htest : ‖j 0 2 h‖ ≤ ‖j (γ / 2) 2 h‖ := by
    simpa only [norm_weightedSchwartzToLp] using
      norm_weighted_schwartz_mono (by positivity : 0 ≤ γ / 2) 2 h
  have h₀' := (h₀ g h).trans (mul_le_mul_of_nonneg_left htest (by positivity))
  have h₁' := (h₁ g h).trans (mul_le_mul_of_nonneg_left htest (by positivity))
  have hw (u : S) (v : S) :
      ‖weakCollision K g u (cS v)‖ = ‖weakCollision K g u v‖ := by
    have hh : (cS v : V → ℂ) = fun v' => (v v' : ℂ) := by
      ext v'
      simp
    rw [hh, weakCollision_ofReal_schwartz_test K g u v v.differentiable, Complex.norm_real]
  rw [hw] at h₀'
  rw [hw]
  change ‖weakCollision K g M (weightedSchwartzCLM k h)‖ ≤ _
  have he' : weakCollision K g M (weightedSchwartzCLM k h) =
      ((∫ x, regularCommutatorIntegrand k g M h x ∂K.collisionMeasure) +
        k * ∫ x, oddCommutatorIntegrand (commutatorCosine k) g U h x ∂K.collisionMeasure) +
      weakCollision K g U h := by
    have hWh : (weightedSchwartzCLM k h : V → ℝ) = fun v => bracket v ^ k * h v :=
      funext (weightedSchwartzCLM_apply k h)
    have hWM : (U : V → ℝ) = fun v => bracket v ^ k * M v :=
      funext (weightedSchwartzCLM_apply k M)
    rw [hWh, hWM]
    exact eq_add_of_sub_eq he
  rw [he']
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, Real.norm_of_nonneg hk₀]
  have hr := add_le_add (add_le_add hreg (mul_le_mul_of_nonneg_left h₁' hk₀)) h₀'
  refine hr.trans ?_
  simp only [norm_weightedSchwartzToLp] at htest h₂ h₃ h₀' h₁' ⊢
  dsimp only [D]
  calc
    _ ≤ P.toReal * n[k + γ / 2,2,g] * n[γ / 2,2,h] +
        P'.toReal * n[γ,1,M] * n[k,2,g] * n[γ / 2,2,h] +
        A.toReal * B.toReal * (n[1 + γ,1,M] * n[k,2,g] * n[γ / 2,2,h] +
          (D₂ * n[k,2,g]) * n[k,2,M] * n[γ / 2,2,h] +
          (D₃ * n[k,2,g]) * n[k + γ / 2,2,M] * n[γ / 2,2,h]) +
        k * (D₁ * n[k,2,g] * n[γ / 2,2,h]) + D₀ * n[k,2,g] * n[γ / 2,2,h] := by
      gcongr <;> first | exact h₂ g | exact h₃ g
    _ = _ := by ring

end KineticTheory.Boltzmann.AMSY
