import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.MaxwellianPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.MaxwellianWeakTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # AMSY Proposition 3.3 on the weighted Lebesgue domain -/

open MeasureTheory PDEResLib
open scoped SchwartzMap ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)
/-- The weighted embedding of Schwartz functions into the velocity Lebesgue space. -/
local notation "j" => weightedSchwartzToLp (E := V)
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

/-- If `0 ≤ δ`, then the map `fun v => bracket v ^ (-δ) * g v` belongs to $L^2$ with respect to
`volume`. -/
private theorem memLp_lower_weight {δ : ℝ} (hδ : 0 ≤ δ) (g : L) :
    MemLp (fun v => bracket v ^ (-δ) * g v) 2 volume :=
  (Lp.memLp g).of_le ((continuous_bracket_rpow _).aestronglyMeasurable.mul
    (Lp.memLp g).aestronglyMeasurable) (ae_of_all _ fun v => by
      rw [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        simpa only [Real.rpow_zero] using
          (bracket_rpow_mono (show -δ ≤ 0 by linarith) (ξ := v))))

/-- Multiplication by a nonpositive power of the velocity bracket in L². -/
def maxwellianLowerWeight {δ : ℝ} (hδ : 0 ≤ δ) : L →L[ℝ] L := by
  let m (v : V) := bracket v ^ (-δ)
  let B (g : L) := (memLp_lower_weight hδ g).toLp _
  have hB (g : L) : (B g : V → ℝ) =ᵐ[volume] fun v => m v * g v :=
    (memLp_lower_weight hδ g).coeFn_toLp
  let T : L →ₗ[ℝ] L :=
    { toFun := B
      map_add' := fun g h => by
        apply Lp.ext
        filter_upwards [hB (g + h), hB g, hB h, Lp.coeFn_add g h, Lp.coeFn_add (B g) (B h)]
          with v h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply] at h₄ h₅
        rw [h₁, h₅, h₂, h₃, h₄, mul_add]
      map_smul' := fun r g => by
        apply Lp.ext
        filter_upwards [hB (r • g), hB g, Lp.coeFn_smul r g, Lp.coeFn_smul r (B g)]
          with v h₁ h₂ h₃ h₄
        simp only [Pi.smul_apply, smul_eq_mul] at h₃ h₄
        rw [RingHom.id_apply, h₁, h₄, h₂, h₃]
        ring }
  refine T.mkContinuous 1 fun g => ?_
  change ‖B g‖ ≤ 1 * ‖g‖
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top
  refine eLpNorm_mono_ae (ae_of_all _ fun v => ?_)
  rw [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
    simpa only [Real.rpow_zero] using
      (bracket_rpow_mono (show -δ ≤ 0 by linarith) (ξ := v)))

/-- If `0 ≤ δ`, then `(maxwellianLowerWeight hδ g : V → ℝ)` agrees with the map `fun v => bracket
v ^ (-δ) * g v` almost everywhere with respect to `volume`. -/
private theorem lowerWeight_apply {δ : ℝ} (hδ : 0 ≤ δ) (g : L) :
    (maxwellianLowerWeight hδ g : V → ℝ) =ᵐ[volume] fun v => bracket v ^ (-δ) * g v :=
  (memLp_lower_weight hδ g).coeFn_toLp

/-- If `0 ≤ δ`, then `maxwellianLowerWeight hδ (j (k + δ) 2 g)` equals `j k 2 g`. -/
private theorem lowerWeight_schwartz {δ : ℝ} (hδ : 0 ≤ δ) (k : ℝ) (g : S) :
    maxwellianLowerWeight hδ (j (k + δ) 2 g) = j k 2 g := by
  apply Lp.ext
  filter_upwards [lowerWeight_apply hδ (j (k + δ) 2 g), coeFn_weightedSchwartzToLp (k + δ) 2 g,
    coeFn_weightedSchwartzToLp k 2 g] with v h₁ h₂ h₃
  change _ = bracket v ^ (k + δ) * g v at h₂
  change _ = bracket v ^ k * g v at h₃
  rw [h₁, h₂, h₃, ← mul_assoc, ← Real.rpow_add (bracket_pos v)]
  congr 2
  ring

set_option maxHeartbeats 1300000 in
/-- The Maxwellian collision pairing extends continuously to the two weighted
(L^2) inputs of Proposition 3.3 and retains the same leading coefficient. -/
theorem exists_maxwellian_collision_extension {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hweight : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ Q : L →L[ℝ] L →L[ℝ] ℂ,
      (∀ g h, ‖Q g h‖ ≤ ((partnerAngularMoment K γ k).toReal * ‖g‖ +
        D * ‖maxwellianLowerWeight (show 0 ≤ γ / 2 by positivity) g‖) * ‖h‖) ∧
      (∀ g h : S, Q (j (k + γ / 2) 2 g) (j (γ / 2) 2 h) =
        weakCollision K g (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
          (cS (weightedSchwartzCLM k h))) ∧
      (∀ {g : V → ℝ} (hg : MemLp (fun v => bracket v ^ (k + γ / 2) * g v) 2 volume)
        (h : S), Q (hg.toLp _) (j (γ / 2) 2 h) =
          weakCollision K g (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
            (cS (weightedSchwartzCLM k h))) ∧
      ∀ {g h : V → ℝ}
        (hg : MemLp (fun v => bracket v ^ (k + γ / 2) * g v) 2 volume)
        (hh : MemLp (fun v => bracket v ^ (γ / 2) * h v) 2 volume),
        ‖Q (hg.toLp _) (hh.toLp _)‖ ≤
          ((partnerAngularMoment K γ k).toReal * ‖hg.toLp _‖ +
            D * (eLpNorm (fun v => bracket v ^ k * g v) 2 volume).toReal) * ‖hh.toLp _‖ := by
  let P := (partnerAngularMoment K γ k).toReal
  let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  let δ := γ / 2
  have hδ : 0 ≤ δ := by positivity
  obtain ⟨D, hD, hb⟩ :=
    exists_norm_maxwellian_collision_schwartz_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hweight
  obtain ⟨_, _, T, _, hT⟩ := exists_weakCollision_weighted_extension
    (m := k) (σ := s) hK hfwd hs₀ hs hγ (by linarith) (by linarith) le_rfl hkin
  let f (g h : S) :=
    T (weightedSchwartzToIntersection (max (k - δ) 0 + γ + 2 * s) 0 g)
      (jH (s + s) (δ + 2 * s + k) M) (jH (s - s) (δ - k) (weightedSchwartzCLM k h))
  have hf (g h : S) :
      f g h = weakCollision K g M (cS (weightedSchwartzCLM k h)) :=
    hT g M (weightedSchwartzCLM k h)
  let F : S →ₗ[ℝ] S →ₗ[ℝ] ℝ →ₗ[ℝ] ℂ :=
    LinearMap.mk₂ ℝ (fun g h => LinearMap.toSpanSingleton ℝ ℂ (f g h))
      (fun g g' h => by ext; simp [f, smul_add])
      (fun r g h => by ext; simp [f])
      (fun g h h' => by ext; simp [f, smul_add])
      (fun r g h => by ext; simp [f])
  let i := j (k + δ) 2
  let l := j δ 2
  have hi : DenseRange i := denseRange_weightedSchwartzToLp _ _ (by norm_num)
  have hl : DenseRange l := denseRange_weightedSchwartzToLp _ _ (by norm_num)
  have hb' (g h : S) : ‖f g h‖ ≤ (P * ‖i g‖ + D * ‖j k 2 g‖) * ‖l h‖ := by
    rw [hf, add_mul]
    exact hb g h
  obtain ⟨G, _, hG⟩ := exists_extend_trilinear_of_bound F i l (LinearMap.id (R := ℝ))
    hi hl denseRange_id (show 0 ≤ P + D by exact add_nonneg ENNReal.toReal_nonneg hD)
    (fun g h r => by
      change ‖r • f g h‖ ≤ (P + D) * ‖i g‖ * ‖l h‖ * ‖r‖
      have hm : ‖j k 2 g‖ ≤ ‖i g‖ := by
        simp only [norm_weightedSchwartzToLp, i]
        exact ENNReal.toReal_mono (weightedSchwartz_eLpNorm_ne_top _ _ _)
          (weightedNorm_mono (show k ≤ k + δ by linarith) _ _)
      rw [norm_smul, mul_comm ‖r‖, add_mul]
      refine mul_le_mul_of_nonneg_right ((hb' g h).trans ?_) (norm_nonneg _)
      gcongr)
  let Q : L →L[ℝ] L →L[ℝ] ℂ :=
    (ContinuousLinearMap.compL ℝ L (ℝ →L[ℝ] ℂ) ℂ
      (ContinuousLinearMap.apply ℝ ℂ 1)).comp G
  have hEq (g h : S) : Q (i g) (l h) = f g h := by
    change G (i g) (l h) 1 = _
    simpa only [F, LinearMap.mk₂_apply, LinearMap.toSpanSingleton_apply, LinearMap.id_apply,
      one_smul] using hG g h 1
  have hAll (g h : L) :
      ‖Q g h‖ ≤ (P * ‖g‖ + D * ‖maxwellianLowerWeight hδ g‖) * ‖h‖ := by
    refine hi.induction_on g (isClosed_le ((ContinuousLinearMap.apply ℝ ℂ h).continuous.comp
      Q.continuous).norm (by fun_prop)) fun f => ?_
    refine hl.induction_on h (isClosed_le (Q (i f)).continuous.norm (by fun_prop)) fun u => ?_
    rw [hEq, show maxwellianLowerWeight hδ (i f) = j k 2 f from lowerWeight_schwartz hδ k f]
    exact hb' f u
  have hWeak {g : V → ℝ} (hg : MemLp (fun v => bracket v ^ (k + δ) * g v) 2 volume)
      (h : S) : Q (hg.toLp _) (l h) =
        weakCollision K g M (cS (weightedSchwartzCLM k h)) := by
    obtain ⟨R, hR⟩ := exists_weakCollision_fixed_schwartz_test_of_weightedL2 hK hk hs hγ.le
      hγ₁ hkin (show 9 / 2 < k + δ by linarith) M (cS (weightedSchwartzCLM k h))
    have heq : (fun a => Q a (l h)) = R := hi.equalizer
      ((ContinuousLinearMap.apply ℝ ℂ (l h)).continuous.comp Q.continuous) R.continuous
      (funext fun u => by
        change Q (i u) (l h) = R (i u)
        have hu : MemLp (fun v => bracket v ^ (k + δ) * u v) 2 volume :=
          (Lp.memLp (i u)).ae_eq (coeFn_weightedSchwartzToLp _ _ u)
        have hu' : hu.toLp _ = i u :=
          Lp.ext (hu.coeFn_toLp.trans (coeFn_weightedSchwartzToLp _ _ u).symm)
        rw [← hu', hR, hu', hEq, hf])
    exact (congrFun heq (hg.toLp _)).trans (hR hg)
  refine ⟨D, hD, Q, hAll, fun g h => (hEq g h).trans (hf g h), hWeak, fun {g h} hg hh => ?_⟩
  have hL : (maxwellianLowerWeight hδ (hg.toLp _) : V → ℝ) =ᵐ[volume]
      fun v => bracket v ^ k * g v := by
    filter_upwards [lowerWeight_apply hδ (hg.toLp _), hg.coeFn_toLp] with v h₁ h₂
    rw [h₁, h₂, ← mul_assoc, ← Real.rpow_add (bracket_pos v)]
    congr 2
    ring
  have he : ‖maxwellianLowerWeight hδ (hg.toLp _)‖ =
      (eLpNorm (fun v => bracket v ^ k * g v) 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hL]
  simpa only [he] using hAll (hg.toLp _) (hh.toLp _)

/-- The spatial pairing in Proposition 3.3, applied to weighted velocity representatives.
The first field represents the (k + gamma/2) weighted input and the second represents
the (gamma/2) weighted test after one copy of the (k) weight. -/
theorem exists_integral_maxwellian_collision_le {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hweight : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ Q : L →L[ℝ] L →L[ℝ] ℂ,
      (∀ g h : S, Q (j (k + γ / 2) 2 g) (j (γ / 2) 2 h) =
        weakCollision K g (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
          (cS (weightedSchwartzCLM k h))) ∧
      ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} {g h : X → L},
        MemLp g 2 μ → MemLp h 2 μ →
        Integrable (fun x => Q (g x) (h x)) μ ∧
        ‖∫ x, Q (g x) (h x) ∂μ‖ ≤
          (partnerAngularMoment K γ k).toReal * (∫ x, ‖g x‖ * ‖h x‖ ∂μ) +
            D * (∫ x, ‖maxwellianLowerWeight (show 0 ≤ γ / 2 by positivity) (g x)‖ *
              ‖h x‖ ∂μ) := by
  obtain ⟨D, hD, Q, hQ, hEq, _, _⟩ :=
    exists_maxwellian_collision_extension hK hfwd hk hkin hs₀ hs hγ hγ₁ hweight
  let P := (partnerAngularMoment K γ k).toReal
  let W := maxwellianLowerWeight (show 0 ≤ γ / 2 by positivity)
  refine ⟨D, hD, Q, hEq, fun {X} _ {μ g h} hg hh => ?_⟩
  have hW : MemLp (fun x => W (g x)) 2 μ :=
    (W.comp_memLp (hg.toLp _)).ae_eq (hg.coeFn_toLp.fun_comp W)
  have h₁ : Integrable (fun x => ‖g x‖ * ‖h x‖) μ := hg.norm.integrable_mul hh.norm
  have h₂ : Integrable (fun x => ‖W (g x)‖ * ‖h x‖) μ := hW.norm.integrable_mul hh.norm
  have h₁' := h₁.const_mul P
  have h₂' := h₂.const_mul D
  have hdom : Integrable (fun x => P * (‖g x‖ * ‖h x‖) + D * (‖W (g x)‖ * ‖h x‖)) μ :=
    h₁'.add h₂'
  have hm : AEStronglyMeasurable (fun x => Q (g x) (h x)) μ := by
    have hc : Continuous (fun u : L × L => Q u.1 u.2) :=
      (Q.continuous.comp continuous_fst).clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable (hg.aestronglyMeasurable.prodMk hh.aestronglyMeasurable)
  have hb : ∀ᵐ x ∂μ, ‖Q (g x) (h x)‖ ≤ P * (‖g x‖ * ‖h x‖) + D * (‖W (g x)‖ * ‖h x‖) :=
    ae_of_all _ fun x => by
      simpa only [add_mul, mul_assoc] using hQ (g x) (h x)
  have hi := hdom.mono' hm hb
  refine ⟨hi, (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi.norm hdom hb).trans_eq ?_)⟩
  rw [integral_add h₁' h₂', integral_const_mul, integral_const_mul]

end KineticTheory.Boltzmann.AMSY
