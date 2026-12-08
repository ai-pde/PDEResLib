import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.AngularDensity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalCommutatorRemainder
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorAngularCancellation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.WeightCommutator
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration

/-! # The signed local gain in AMUXY JFA 2012, Corollary 3.15

In the near-velocity part of the weight commutator of Corollary 3.15 in [AMUXY12], the term `K₁`
has both test factors at the outgoing velocity `w = v'` and the background frozen at the partner
`u = v_*`:

  `∫∫ |v - u|^γ b(cos θ) g(w) h(w) R(w, u) (⟨v⟩^ℓ - ⟨w⟩^ℓ) dv dσ`.

The first-order Taylor term of `⟨v⟩^ℓ - ⟨w⟩^ℓ` is odd in the collision displacement and integrates
to
zero at fixed `u` (`LocalSegmentMoment`); the remainder gains `|v - u|²` and leaves the integrable
power `|v - u|^{γ+2}`. Hence the term is bounded by `‖f‖ ‖g‖_{L²} ‖h‖_{L²}`, with `f` in `L²` or in
`L^∞`, uniformly in the angular cutoff.

## Main definitions

* `localCommutatorFrozenGain J γ ℓ g h u`: the term above for the Gaussian background of `Γ`.
* `localCommutatorFrozenGainWith R J γ ℓ g h u`: the same for a general residual background `R`.

## Main results

* `exists_enorm_integral_localCommutatorFrozenGainWith_le`: `|∫ f(u) K₁(u) du| ≤ D ‖f‖ ‖g‖ ‖h‖` in
  `L²`.
* `exists_enorm_integral_localCommutatorFrozenGainWith_le_of_Linfty`: the same with `‖f‖_{L^∞}`.
* `exists_enorm_integral_localCommutatorFrozenGain_le`, `…_le_of_Linfty`: the case of `Γ`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1
local notation "μ" => Measure.prod (volume : Measure V) (sphereMeasure 3)

/-- The restricted angular density is measurable if the angular factor is. -/
theorem measurable_localAngularDensity {J : CollisionKernel 3} (hb : Measurable J.ang)
    (γ : ℝ) (u : V) : Measurable (localAngularDensity J γ u) := by
  have hv : Measurable (fun x : V × S => x.1 - u) := by fun_prop
  exact (Measurable.ite (hv.norm measurableSet_Ioc) (hv.norm.pow_const _) measurable_const).mul
    (hb.comp ((hv.inner (by fun_prop)).div hv.norm))

/-- At a positive angular cutoff the local kinetic-angular density is integrable in `(v, σ)`. -/
private theorem integrable_localAngularDensity {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) {γ ε : ℝ} (hγ : -3 < γ) (hε : 0 < ε) (u : V) :
    Integrable (localAngularDensity (K.angularTruncation ε) γ u) μ := by
  let J := K.angularTruncation ε
  let b := localAngularDensity J γ u
  let c := (C : ℝ≥0∞) * ENNReal.ofReal (UnitSphereArea.unitSphereArea 2 * ε ^ (-2 * s))
  have hc : c ≠ ⊤ := by unfold c; finiteness
  have hb := measurable_localAngularDensity
    (K.measurable_angularTruncation_ang hK.measurable_ang ε) γ u
  refine ⟨hb.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 ?_⟩
  have he (v : V) : (∫⁻ σ : S, ‖b (v, σ)‖ₑ ∂sphereMeasure 3) ≤
      c * ({v : V | ‖v - u‖ ∈ Ioc (0 : ℝ) 1}.indicator (fun v => ‖v - u‖ₑ ^ γ) v) := by
    have heq (σ : S) : ‖b (v, σ)‖ₑ = localDensity J γ (u, v, σ) :=
      (Real.enorm_of_nonneg (localAngularDensity_nonneg J γ u _)).trans
        (ofReal_localAngularDensity J γ u v σ)
    simp_rw [heq, localDensity]
    by_cases hr : ‖v - u‖ ∈ Ioc (0 : ℝ) 1
    · simp only [if_pos hr, indicator_of_mem (show v ∈ {v : V | ‖v - u‖ ∈ Ioc (0 : ℝ) 1} from hr)]
      simp_rw [mul_comm (J.ang _), ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_rpow_of_pos hr.1, ofReal_norm]
      exact (mul_le_mul' le_rfl
        (lintegral_cutoff_angularWeight_le hK hε (norm_pos_iff.mp hr.1))).trans_eq
        (mul_comm _ _)
    · rw [indicator_of_notMem (show v ∉ {v : V | ‖v - u‖ ∈ Ioc (0 : ℝ) 1} from hr)]
      simp only [if_neg hr, lintegral_zero, mul_zero, le_refl]
  rw [lintegral_prod _ hb.enorm.aemeasurable]
  refine (lintegral_mono he).trans_lt ?_
  have hset : MeasurableSet {v : V | ‖v - u‖ ∈ Ioc (0 : ℝ) 1} :=
    (show Measurable (fun v : V => ‖v - u‖) by fun_prop) measurableSet_Ioc
  rw [lintegral_const_mul' _ _ hc, lintegral_indicator hset]
  refine ENNReal.mul_lt_top hc.lt_top ?_
  have hsub : {v : V | ‖v - u‖ ∈ Ioc (0 : ℝ) 1} ⊆ ball u 2 :=
    fun v hv => mem_ball.mpr (lt_of_le_of_lt hv.2 (by norm_num))
  have hball : (∫⁻ v in ball u 2, ‖v - u‖ₑ ^ γ) = ∫⁻ v in ball (0 : V) 2, ‖v‖ₑ ^ γ := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    rw [← lintegral_add_right_eq_self _ u]
    apply lintegral_congr
    intro v
    have he : v + u ∈ ball u 2 ↔ v ∈ ball (0 : V) 2 := by
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
    by_cases hv : v ∈ ball (0 : V) 2
    · rw [indicator_of_mem (he.mpr hv), indicator_of_mem hv, add_sub_cancel_right]
    · rw [indicator_of_notMem (fun h => hv (he.mp h)), indicator_of_notMem hv]
  have hbtop : (∫⁻ v in ball (0 : V) 2, ‖v‖ₑ ^ γ) < ⊤ :=
    lintegral_ball_norm_rpow_lt_top (volume : Measure V) (by
      simpa only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] using hγ)
  exact (lintegral_mono_set hsub).trans_lt (hball ▸ hbtop)

/-- A cutoff-weighted local integrand is integrable if the other factor
is measurable and bounded on its support. -/
theorem integrable_localAngularDensity_mul {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) {γ ε : ℝ} (hγ : -3 < γ) (hε : 0 < ε)
    (u : V) {G : V × S → ℝ} (hg : Measurable G) {A : ℝ}
    (hA : ∀ x : V × S, ‖x.1 - u‖ ∈ Ioc (0 : ℝ) 1 → ‖G x‖ ≤ A) :
    Integrable (fun x => localAngularDensity (K.angularTruncation ε) γ u x * G x) μ := by
  let B := localAngularDensity (K.angularTruncation ε) γ u
  have hB := integrable_localAngularDensity hK hγ hε u
  have hm := measurable_localAngularDensity
    (K.measurable_angularTruncation_ang hK.measurable_ang ε) γ u
  refine (hB.norm.mul_const A).mono' (hm.mul hg).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases hx : ‖x.1 - u‖ ∈ Ioc (0 : ℝ) 1
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hA x hx) (norm_nonneg _)
  · simp only [localAngularDensity, if_neg hx, zero_mul, norm_zero, le_refl]

/-- The term with both test factors at the outgoing velocity. The sign
matches the Taylor expansion at that velocity. -/
def localCommutatorFrozenGain (J : CollisionKernel 3) (γ ℓ : ℝ) (g h : 𝓢(V, ℝ)) (u : V) :
    ℝ :=
  ∫ x : V × S, localAngularDensity J γ u x *
    (let w := postVel x.1 u x.2
     g w * h w * localCommutatorGaussian w u * (bracket x.1 ^ ℓ - bracket w ^ ℓ)) ∂μ

/-- The signed outgoing gain with a general localized background. -/
def localCommutatorFrozenGainWith (R : V → V → ℝ) (J : CollisionKernel 3) (γ ℓ : ℝ)
    (g h : 𝓢(V, ℝ)) (u : V) : ℝ :=
  ∫ x : V × S, localAngularDensity J γ u x *
    (let w := postVel x.1 u x.2
     g w * h w * R w u * (bracket x.1 ^ ℓ - bracket w ^ ℓ)) ∂μ

/-- The frozen integrand is integrable at a positive cutoff. -/
private theorem localCommutatorFrozenGain_integrable {K : CollisionKernel 3}
    {s : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) {γ ε : ℝ}
    (hγ : -3 < γ) (hε : 0 < ε) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (g h : 𝓢(V, ℝ)) (u : V)
    {R : V → V → ℝ} (hR : Continuous (fun v => R v u)) {B : ℝ}
    (hGauss : ∀ v : V, ‖v - u‖ ≤ 1 → bracket v ^ ℓ * ‖R v u‖ ≤ B) :
    let J := K.angularTruncation ε
    let H (v : V) := g v * h v * R v u
    let W (v : V) := bracket v ^ ℓ
    let w (x : V × S) := postVel x.1 u x.2
    Continuous H ∧
      Integrable (fun x => localAngularDensity J γ u x * (H (w x) * (W x.1 - W (w x)))) μ ∧
      Integrable (fun x => localAngularDensity J γ u x * H (w x) *
        fderiv ℝ W (w x) (x.1 - w x)) μ := by
  intro J H W w
  obtain ⟨A, hA, hdiff⟩ := exists_enorm_bracket_increment_local ℓ hℓ
  let N (f : 𝓢(V, ℝ)) := SchwartzMap.seminorm ℝ 0 0 f
  have hH : Continuous H := (g.continuous.mul h.continuous).mul hR
  have hw : Continuous w := by unfold w postVel; fun_prop
  have hW := continuous_bracket_rpow (E := V) ℓ
  have hD : Continuous (fderiv ℝ W) :=
    (contDiff_bracket_rpow (E := V) ℓ).continuous_fderiv (by simp)
  have hHbound (v : V) (hv : ‖v - u‖ ≤ 1) :
      ‖H v‖ₑ * ENNReal.ofReal (bracket v ^ ℓ) ≤ ENNReal.ofReal (N g * N h * B) := by
    have he (f : 𝓢(V, ℝ)) : ‖f v‖ₑ ≤ ENNReal.ofReal (N f) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℝ f v)
    have hGauss' := ENNReal.ofReal_le_ofReal (hGauss v hv)
    rw [ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ofReal_norm] at hGauss'
    simp only [H, enorm_mul]
    rw [mul_assoc (‖g v‖ₑ * ‖h v‖ₑ), mul_comm _ (ENNReal.ofReal (bracket v ^ ℓ)),
      ENNReal.ofReal_mul (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)),
      ENNReal.ofReal_mul (show 0 ≤ N g from apply_nonneg _ _)]
    exact mul_le_mul' (mul_le_mul' (he g) (he h)) hGauss'
  have hdis (x : V × S) (hx : ‖x.1 - u‖ ∈ Ioc (0 : ℝ) 1) :
      ‖w x - u‖ ≤ 1 ∧ ‖x.1 - w x‖ ≤ 1 := by
    have hσ := norm_eq_of_mem_sphere x.2
    refine ⟨(norm_sub_le_of_mem_segment_postVel hσ.le
      (right_mem_segment ℝ x.1 (w x))).trans hx.2, ?_⟩
    rw [norm_sub_rev]
    change ‖postVel x.1 u x.2 - x.1‖ ≤ 1
    rw [postVel_sub_self_eq_neg, norm_neg]
    exact (norm_postVelStar_zero_le (x.1 - u) hσ).trans hx.2
  have hnorm {r : ℝ} {B : ℝ≥0∞} (hB : B ≠ ⊤) (h : ‖r‖ₑ ≤ B) : ‖r‖ ≤ B.toReal := by
    simpa only [toReal_enorm] using ENNReal.toReal_mono hB h
  refine ⟨hH, ?_, ?_⟩
  · apply integrable_localAngularDensity_mul hK hγ hε u
    · exact ((hH.comp hw).mul ((hW.comp continuous_fst).sub (hW.comp hw))).measurable
    · intro x hx
      obtain ⟨hwu, hd⟩ := hdis x hx
      apply hnorm (B := ENNReal.ofReal (N g * N h * B) * A) (by finiteness)
      have he := mul_le_mul' (le_refl ‖H (w x)‖ₑ) (hdiff (w x) x.1 hd)
      rw [enorm_mul]
      refine he.trans ?_
      have hd' : ‖x.1 - w x‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hd
      exact (show _ = ‖H (w x)‖ₑ * ENNReal.ofReal (bracket (w x) ^ ℓ) *
        A * ‖x.1 - w x‖ₑ by ac_rfl).le.trans
        ((mul_le_mul' (mul_le_mul' (hHbound _ hwu) le_rfl) hd').trans_eq (mul_one _))
  · have he (x : V × S) :
        localAngularDensity J γ u x * H (w x) * fderiv ℝ W (w x) (x.1 - w x) =
          localAngularDensity J γ u x * (H (w x) * fderiv ℝ W (w x) (x.1 - w x)) := mul_assoc _ _ _
    simp_rw [he]
    apply integrable_localAngularDensity_mul hK hγ hε u
    · exact ((hH.comp hw).mul ((hD.comp hw).clm_apply (continuous_fst.sub hw))).measurable
    · intro x hx
      obtain ⟨hwu, hd⟩ := hdis x hx
      apply hnorm (B := ENNReal.ofReal (N g * N h * B) * ENNReal.ofReal |ℓ|)
        (by finiteness)
      have hd' : ‖fderiv ℝ W (w x) (x.1 - w x)‖ ≤ |ℓ| * bracket (w x) ^ ℓ := by
        refine ((fderiv ℝ W (w x)).le_opNorm _).trans (le_trans
          ((mul_le_mul_of_nonneg_left hd (norm_nonneg (fderiv ℝ W (w x)))).trans_eq (mul_one _)) ?_)
        exact (norm_fderiv_bracketPower_le ℓ _).trans
          (mul_le_mul_of_nonneg_left (bracket_rpow_mono (by linarith)) (abs_nonneg _))
      have hd'' := ENNReal.ofReal_le_ofReal hd'
      rw [ofReal_norm, ENNReal.ofReal_mul (abs_nonneg _)] at hd''
      rw [enorm_mul]
      exact (mul_le_mul' le_rfl hd'').trans ((show _ = ‖H (w x)‖ₑ *
        ENNReal.ofReal (bracket (w x) ^ ℓ) * ENNReal.ofReal |ℓ| by ac_rfl).le.trans
        (mul_le_mul' (hHbound _ hwu) le_rfl))

/-- At each partner `u`, after the cancellation of the odd Taylor term, the frozen gain is bounded
by `A ∫_{|v - u| ≤ 1} |v - u|^{min(γ+2, 0)} |g(v)| |h(v)| dv`, uniformly in the cutoff. -/
private theorem exists_enorm_localCommutatorFrozenGain_le_radial
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hs : s < 1) (hγ : -3 < γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    {R : V → V → ℝ} (hR : ∀ u : V, Continuous (fun v => R v u)) {B : ℝ}
    (hGauss : ∀ v u : V, ‖v - u‖ ≤ 1 → bracket v ^ ℓ * ‖R v u‖ ≤ B) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (g h : 𝓢(V, ℝ)) (u : V),
      ‖localCommutatorFrozenGainWith R (K.angularTruncation ε) γ ℓ g h u‖ₑ ≤
        A * ∫⁻ v in closedBall u 1, ‖v - u‖ₑ ^ min (γ + 2) 0 * (‖g v‖ₑ * ‖h v‖ₑ) := by
  obtain ⟨D, hD, hbound⟩ := exists_enorm_integral_local_gain_le_uniform C hs γ ℓ hℓ
  let p := min (γ + 2) 0
  refine ⟨D * ENNReal.ofReal B, by finiteness, fun {ε} hε g h u => ?_⟩
  let F (v : V) := ‖g v‖ₑ * ‖h v‖ₑ
  obtain ⟨hH, hO, hT⟩ :=
    localCommutatorFrozenGain_integrable hK hγ hε ℓ hℓ g h u (hR u) (fun v hv => hGauss v u hv)
  refine (hbound (hK.angularTruncation ε) (hfwd.angularTruncation ε) u hH hO hT).trans ?_
  rw [mul_assoc]
  apply mul_le_mul'
  · exact le_rfl
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_closedBall fun v hv => ?_
  have hGauss' := ENNReal.ofReal_le_ofReal (hGauss v u (mem_closedBall.mp hv))
  rw [ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ofReal_norm] at hGauss'
  simp only [enorm_mul]
  exact (show _ = (ENNReal.ofReal (bracket v ^ ℓ) * ‖R v u‖ₑ) *
    (‖v - u‖ₑ ^ p * F v) by unfold F p; ac_rfl).le.trans (mul_le_mul' hGauss' le_rfl)

/-- AMUXY JFA 2012, Corollary 3.15, term (K_1). Its angular-cutoff bound
uses only the (L^2) norms of the three Gaussian-localized inputs. -/
theorem exists_enorm_integral_localCommutatorFrozenGainWith_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : -3 < γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    {R : V → V → ℝ} (hR₀ : ∀ u : V, Continuous (fun v => R v u)) {B : ℝ}
    (hGauss : ∀ v u : V, ‖v - u‖ ≤ 1 → bracket v ^ ℓ * ‖R v u‖ ≤ B) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (f g h : 𝓢(V, ℝ)),
      ‖∫ u, f u * localCommutatorFrozenGainWith R (K.angularTruncation ε) γ ℓ g h u‖ₑ ≤
        D * eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h 2 volume := by
  obtain ⟨A, hA, hmain⟩ := exists_enorm_localCommutatorFrozenGain_le_radial
    hK hfwd hs hγ ℓ hℓ hR₀ hGauss
  let p := min (γ + 2) 0
  let J := (∫⁻ z in ball (0 : V) 2, ‖z‖ₑ ^ (2 * p)) ^ (1 / 2 : ℝ)
  have hp : -(3 : ℝ) < 2 * p := by
    unfold p
    rcases le_or_gt 0 (γ + 2) with h | h
    · rw [min_eq_right h]
      norm_num
    · rw [min_eq_left h.le]
      linarith
  have hJ : J ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (lintegral_ball_norm_rpow_lt_top (volume : Measure V) (by
      simpa only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] using hp)).ne
  refine ⟨A * J, by finiteness, fun {ε} hε f g h => ?_⟩
  let F (v : V) := ‖g v‖ₑ * ‖h v‖ₑ
  have hF : Measurable F := g.continuous.measurable.enorm.mul h.continuous.measurable.enorm
  let P (u : V) := ‖f u‖ₑ * ∫⁻ v in closedBall u 1, ‖v - u‖ₑ ^ p * F v
  have hprod : (∫⁻ u, ‖f u * localCommutatorFrozenGainWith R (K.angularTruncation ε) γ ℓ g h u‖ₑ) ≤
      (∫⁻ u, A * P u) := by
    refine lintegral_mono fun u => ?_
    rw [enorm_mul]
    have hu := hmain hε g h u
    change _ ≤ A * (∫⁻ v in closedBall u 1, ‖v - u‖ₑ ^ p * F v) at hu
    exact (mul_le_mul_right hu ‖f u‖ₑ).trans_eq (by dsimp only [P]; ac_rfl)
  refine (enorm_integral_le_lintegral_enorm _).trans (hprod.trans ?_)
  rw [lintegral_const_mul' _ _ (by finiteness)]
  have hR := lintegral_localRadial_mul_partner_le p f.continuous.measurable hF
  have hc := lintegral_velocity_product_le g.continuous.measurable h.continuous.measurable
  have hh := mul_le_mul' (le_refl (A))
    (hR.trans (mul_le_mul' le_rfl hc))
  exact hh.trans_eq (by unfold J; ac_rfl)

/-- The signed outgoing term of Corollary 3.15 with a bounded background. -/
theorem exists_enorm_integral_localCommutatorFrozenGainWith_le_of_Linfty
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hs : s < 1) (hγ : -3 < γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    {R : V → V → ℝ} (hR₀ : ∀ u : V, Continuous (fun v => R v u)) {B : ℝ}
    (hGauss : ∀ v u : V, ‖v - u‖ ≤ 1 → bracket v ^ ℓ * ‖R v u‖ ≤ B) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (f g h : 𝓢(V, ℝ)),
      ‖∫ u, f u * localCommutatorFrozenGainWith R (K.angularTruncation ε) γ ℓ g h u‖ₑ ≤
        D * eLpNorm f ⊤ volume * eLpNorm g 2 volume * eLpNorm h 2 volume := by
  obtain ⟨A, hA, hmain⟩ := exists_enorm_localCommutatorFrozenGain_le_radial
    hK hfwd hs hγ ℓ hℓ hR₀ hGauss
  let p := min (γ + 2) 0
  let J := ∫⁻ z in closedBall (0 : V) 1, ‖z‖ₑ ^ p
  have hp : -(3 : ℝ) < p := lt_min (by linarith) (by norm_num)
  have hJ : J ≠ ⊤ := ((lintegral_mono_set
    (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))).trans_lt
      (lintegral_ball_norm_rpow_lt_top (volume : Measure V) (by
        simpa [finrank_euclideanSpace] using hp))).ne
  refine ⟨A * J, by finiteness, fun {ε} hε f g h => ?_⟩
  let F (v : V) := ‖g v‖ₑ * ‖h v‖ₑ
  have hF : Measurable F := g.continuous.measurable.enorm.mul h.continuous.measurable.enorm
  let P (u : V) := ‖f u‖ₑ * ∫⁻ v in closedBall u 1, ‖v - u‖ₑ ^ p * F v
  have hprod : (∫⁻ u, ‖f u * localCommutatorFrozenGainWith R (K.angularTruncation ε) γ ℓ g h u‖ₑ) ≤
      (∫⁻ u, A * P u) := by
    refine lintegral_mono fun u => ?_
    rw [enorm_mul]
    have hu := hmain hε g h u
    change _ ≤ A * (∫⁻ v in closedBall u 1, ‖v - u‖ₑ ^ p * F v) at hu
    exact (mul_le_mul_right hu ‖f u‖ₑ).trans_eq (by dsimp only [P]; ac_rfl)
  refine (enorm_integral_le_lintegral_enorm _).trans (hprod.trans ?_)
  rw [lintegral_const_mul' _ _ hA]
  have hR := lintegral_localRadial_mul_bounded_partner_le p f.continuous hF
  have hc := lintegral_velocity_product_le g.continuous.measurable h.continuous.measurable
  have hh : (∫⁻ u, P u) ≤ J * eLpNorm f ⊤ volume * (eLpNorm g 2 volume * eLpNorm h 2 volume) :=
    hR.trans (mul_le_mul_right hc (J * eLpNorm f ⊤ volume))
  exact (mul_le_mul_right hh A).trans_eq (by ac_rfl)

/-- AMUXY JFA 2012, Corollary 3.15, term (K_1). Its angular-cutoff bound
uses only the (L^2) norms of the three Gaussian-localized inputs. -/
theorem exists_enorm_integral_localCommutatorFrozenGain_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : -3 < γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (f g h : 𝓢(V, ℝ)),
      ‖∫ u, f u * localCommutatorFrozenGain (K.angularTruncation ε) γ ℓ g h u‖ₑ ≤
        D * eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h 2 volume := by
  obtain ⟨B, _, hGauss, _⟩ := exists_localCommutatorGaussian_bounds ℓ
  have hR (u : V) : Continuous (fun v => localCommutatorGaussian v u) :=
    (continuous_maxwellian.rpow_const (fun v => Or.inl (stdMaxwellian_pos v).ne')).mul_const _
  exact exists_enorm_integral_localCommutatorFrozenGainWith_le hK hfwd hs hγ ℓ hℓ hR hGauss

/-- The signed outgoing term of Corollary 3.15 with a bounded background. -/
theorem exists_enorm_integral_localCommutatorFrozenGain_le_of_Linfty
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hs : s < 1) (hγ : -3 < γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (f g h : 𝓢(V, ℝ)),
      ‖∫ u, f u * localCommutatorFrozenGain (K.angularTruncation ε) γ ℓ g h u‖ₑ ≤
        D * eLpNorm f ⊤ volume * eLpNorm g 2 volume * eLpNorm h 2 volume := by
  obtain ⟨B, _, hGauss, _⟩ := exists_localCommutatorGaussian_bounds ℓ
  have hR (u : V) : Continuous (fun v => localCommutatorGaussian v u) :=
    (continuous_maxwellian.rpow_const (fun v => Or.inl (stdMaxwellian_pos v).ne')).mul_const _
  exact exists_enorm_integral_localCommutatorFrozenGainWith_le_of_Linfty
    hK hfwd hs hγ ℓ hℓ hR hGauss

end KineticTheory.Boltzmann.AMUXY.JFA
