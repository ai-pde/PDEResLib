import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundWeightCommutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.LocalBackgroundFactors
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalCommutator

/-! # The local part of the differentiated polynomial weight commutator

The weight commutator `(T(f, g, m), W^ℓ h) - (T(f, W^ℓ g, m), h)` of Proposition 4.6 in [AMUXY12]
is split, as in Corollary 3.15, into the near-velocity region `|v - v_*| ≤ 1` and its complement.
This file treats the near region for every Maxwellian derivative `m = ∂^{β₃} μ^{1/2}` of (4.4).
After damping the two inputs and the test by `μ^{1/40}` (the map `U` below), the remaining
background `localBackgroundGaussian m` satisfies the local gain-factor bounds of
`LocalBackgroundFactors`, so the absolute remainder estimates of
`Trilinear/LocalCommutators/LocalCommutatorRemainder.lean` and the frozen-gain estimates apply.

## Main results

* `IsPowerLawNonCutoff.exists_enorm_near_cutoff_background_commutator_le`: uniformly in the cutoff
  `ε > 0`, the near-velocity gain integral is bounded by both alternatives
  `C₁ ‖U f‖_{L²} (‖∇(U g)‖_{L²} + ‖U g‖_{L²}) ‖U h‖_{L²}` and
  `C₂ ‖U f‖_{L^∞} ‖U g‖_{H^s} ‖U h‖_{L²}`, where `U = μ^{1/40} ·`.

These are the two local alternatives in the commutator term `A₁` of the proof of Proposition 4.6.

## Implementation notes

The near-region gain is written as the absolute remainder `localBackgroundRemainder` minus a
signed term with the test and the second input at the outgoing velocity and the Gaussian frozen at
the incoming partner. The proof is done for a kernel with kinetic factor exactly `|v - v_*|^γ` and
then transferred to `K`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Ω" => sphere (0 : V) 1
local notation "Z" => (V × V) × Ω
local notation "Y" => V × (V × Ω)
local notation "S" => 𝓢(V, ℝ)
local notation "νphase" => Measure.prod (volume : Measure V) (volume.prod (sphereMeasure 3))
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)
local notation "Hnorm(" s ", " f ")" =>
  ‖(BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM f) :
    BesselPotentialSpace V ℂ s 2)‖ₑ

/-- The local absolute remainder with the density included: the local kinetic-angular density
`|v - u|^γ b(cos θ)` (restricted to `0 < |v - u| ≤ 1`) times `localCommutatorRemainderWith`. -/
private def AMUXY.JFA.localBackgroundRemainder (R : V → V → ℝ) (J : CollisionKernel 3)
    (γ ℓ : ℝ) (f g h : S) (x : Y) : ℝ :=
  localAngularDensity J γ x.1 x.2 * localCommutatorRemainderWith R ℓ f g h x.1 x.2.1 x.2.2

/-- The density-weighted remainder is measurable for a measurable angular kernel and a continuous
residual background `R`. -/
private theorem AMUXY.JFA.measurable_localBackgroundRemainder {J : CollisionKernel 3}
    (hb : Measurable J.ang) {R : V → V → ℝ} (hR : Continuous (Function.uncurry R))
    (γ ℓ : ℝ) (f g h : S) :
    Measurable (localBackgroundRemainder R J γ ℓ f g h) := by
  have hd : Measurable (fun x : Y => localAngularDensity J γ x.1 x.2) := by
    have hv : Measurable (fun x : Y => x.2.1 - x.1) := by fun_prop
    unfold localAngularDensity
    exact (Measurable.ite (hv.norm measurableSet_Ioc) (hv.norm.pow_const _) measurable_const).mul
      (hb.comp ((hv.inner (by fun_prop)).div hv.norm))
  unfold localBackgroundRemainder
  apply hd.mul
  let w (x : Y) := postVel x.2.1 x.1 x.2.2
  let y (x : Y) := postVelStar x.2.1 x.1 x.2.2
  have hw : Measurable w := by unfold w; fun_prop
  have hy : Measurable y := by unfold y; fun_prop
  have hR₁ : Measurable (fun x : Y => R (w x) (y x)) := hR.measurable.comp (hw.prodMk hy)
  have hR₂ : Measurable (fun x : Y => R (w x) x.1) := hR.measurable.comp (hw.prodMk measurable_fst)
  have hv : Measurable (fun x : Y => x.2.1) := measurable_snd.fst
  change Measurable (fun x : Y => (bracket (w x) ^ ℓ - bracket x.2.1 ^ ℓ) *
    f x.1 * h (w x) * (R (w x) (y x) * (g x.2.1 - g (w x)) +
      (R (w x) (y x) - R (w x) x.1) * g (w x)))
  have hW := (continuous_bracket_rpow (E := V) ℓ).measurable
  exact ((((hW.comp hw).sub (hW.comp hv)).mul (f.continuous.measurable.comp measurable_fst)).mul
    (h.continuous.measurable.comp hw)).mul
      ((hR₁.mul ((g.continuous.measurable.comp hv).sub (g.continuous.measurable.comp hw))).add
        ((hR₁.sub hR₂).mul (g.continuous.measurable.comp hw)))

/-- The absolute integral of the remainder factors as the local density times the absolute value
of `localCommutatorRemainderWith`. -/
private theorem AMUXY.JFA.lintegral_localBackgroundRemainder_eq {J : CollisionKernel 3}
    {R : V → V → ℝ} (γ ℓ : ℝ) (f g h : S) :
    (∫⁻ x : Y, ‖localBackgroundRemainder R J γ ℓ f g h x‖ₑ ∂νphase) =
      ∫⁻ x : Y, localDensity J γ x *
        ‖localCommutatorRemainderWith R ℓ f g h x.1 x.2.1 x.2.2‖ₑ ∂νphase := by
  refine lintegral_congr fun x => ?_
  rw [localBackgroundRemainder, enorm_mul,
    Real.enorm_of_nonneg (localAngularDensity_nonneg J γ _ _), ofReal_localAngularDensity]

/-- Tonelli: the same absolute integral as an iterated integral over the partner `u`, the velocity
`v` and the angle `σ`, the form used by the remainder estimates. -/
private theorem AMUXY.JFA.lintegral_localBackgroundRemainder_iterated {J : CollisionKernel 3}
    (hb : Measurable J.ang) {R : V → V → ℝ} (hR : Continuous (Function.uncurry R))
    (γ ℓ : ℝ) (f g h : S) :
    (∫⁻ x : Y, ‖localBackgroundRemainder R J γ ℓ f g h x‖ₑ ∂νphase) =
      ∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : Ω, localDensity J γ (u, v, σ) *
        ‖localCommutatorRemainderWith R ℓ f g h u v σ‖ₑ ∂sphereMeasure 3 := by
  let F := localBackgroundRemainder R J γ ℓ f g h
  have hF := measurable_localBackgroundRemainder hb hR γ ℓ f g h
  rw [lintegral_prod _ hF.enorm.aemeasurable]
  refine lintegral_congr fun u => ?_
  have hu : Measurable (fun x : V × Ω => ‖F (u, x)‖ₑ) :=
    hF.enorm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hu.aemeasurable]
  exact lintegral_congr fun v => lintegral_congr fun σ => by
    unfold F
    rw [localBackgroundRemainder, enorm_mul,
      Real.enorm_of_nonneg (localAngularDensity_nonneg J γ _ _), ofReal_localAngularDensity]

/-- The residual background `localBackgroundGaussian m` is jointly continuous. -/
private theorem AMUXY.JFA.localBackgroundGauss_continuous (m : S) :
    Continuous (Function.uncurry (localBackgroundGaussian m)) := by
  unfold Function.uncurry localBackgroundGaussian
  exact ((continuous_maxwellian.rpow_const
    (fun v => Or.inl (stdMaxwellian_pos v).ne')).comp continuous_fst).mul
    (((continuous_maxwellian.rpow_const (fun v => Or.inl (stdMaxwellian_pos v).ne')).comp
      continuous_snd).mul (m.continuous.comp continuous_snd))

/-- The local cutoff gain is the absolute remainder minus the signed
outgoing term. The two integrals use the same Gaussian-localized fields. -/
private theorem AMUXY.JFA.localBackgroundWeightGain_split {K : CollisionKernel 3} {s γ ε : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hε : 0 < ε) (ℓ : ℝ) (E : List V) (f g h : S) :
    let J := K.angularTruncation ε
    let R := localBackgroundGaussian (maxwellianDerivative E)
    let X := localBackgroundRemainder R J γ ℓ (U f) (U g) (U h)
    Integrable X νphase →
      (∫ x : Z in {x | ‖x.1.1 - x.1.2‖ ≤ 1},
        backgroundWeightGain ℓ (maxwellianDerivative E) f g h x ∂J.collisionMeasure) =
        (∫ x, X x ∂νphase) - ∫ u, U f u * localCommutatorFrozenGainWith R J γ ℓ (U g) (U h) u := by
  intro J R X hiX
  let F := U f
  let G := U g
  let H := U h
  have hb := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hi := (hK.testedCollisionT_cutoff_commutator_eq hε ℓ (maxwellianDerivative E) f g h).1
  obtain ⟨hiG, hG⟩ := localGainWith_integral_eq (J := J) hk hb hkin f g h
    (localBackgroundGaussian_factorization (maxwellianDerivative E)) hi
  change (∫ x : Z in {x | ‖x.1.1 - x.1.2‖ ≤ 1},
    backgroundWeightGain ℓ (maxwellianDerivative E) f g h x ∂J.collisionMeasure) = _
  have heG : (∫ x : Z in {x | ‖x.1.1 - x.1.2‖ ≤ 1},
    backgroundWeightGain ℓ (maxwellianDerivative E) f g h x ∂J.collisionMeasure) =
      ∫ x : Y, localGainWith R J γ ℓ F G H x ∂νphase := hG
  rw [heG]
  let T (x : Y) : ℝ := F x.1 * (localAngularDensity J γ x.1 x.2 *
    (let w := postVel x.2.1 x.1 x.2.2
     G w * H w * R w x.1 * (bracket x.2.1 ^ ℓ - bracket w ^ ℓ)))
  have he (x : Y) : localGainWith R J γ ℓ F G H x = X x - T x := by
    dsimp only [localGainWith, X, T, localBackgroundRemainder, localCommutatorRemainderWith]
    ring
  have hiT : Integrable T νphase := (hiX.sub hiG).congr (ae_of_all _ fun x => by
    simp only [Pi.sub_apply, F, G, H] at he ⊢
    rw [he, sub_sub_cancel])
  simp_rw [he]
  rw [integral_sub hiX hiT, integral_prod _ hiT]
  simp only [T, integral_const_mul, localCommutatorFrozenGainWith, F, G, H]

/-- Both local bounds for the absolute remainder, uniformly in the cutoff: the `L² × H¹ × L²`
alternative and the `L^∞ × H^s × L²` alternative, together with integrability. -/
private theorem AMUXY.JFA.exists_localBackgroundRemainder_bounds {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (E : List V) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ ε : ℝ, ∀ f g h : S,
      let R := localBackgroundGaussian (maxwellianDerivative E)
      let X := localBackgroundRemainder R (K.angularTruncation ε) γ ℓ f g h
      Integrable X νphase ∧
      (∫⁻ x, ‖X x‖ₑ ∂νphase) ≤ A * eLpNorm (f : V → ℝ) 2 volume *
        (eLpNorm (fderiv ℝ g) 2 volume + eLpNorm (g : V → ℝ) 2 volume) *
        eLpNorm (h : V → ℝ) 2 volume ∧
      (∫⁻ x, ‖X x‖ₑ ∂νphase) ≤ B * eLpNorm (f : V → ℝ) ⊤ volume * Hnorm(s, g) *
        eLpNorm (h : V → ℝ) 2 volume := by
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  obtain ⟨D, hD, hGain⟩ := exists_localBackgroundGainBounds E hℓ
  obtain ⟨A, hA, hRem⟩ := exists_lintegral_localCommutatorRemainderWith_le hC
    hK.forward_supported hK.s_lt_one hK.neg_three_lt_gamma hD hGain
  obtain ⟨B, hB, hRem'⟩ := exists_lintegral_localCommutatorRemainderWith_le_of_Linfty hC
    hK.s_pos.le hK.s_lt_one hK.neg_three_lt_gamma hD hGain
  refine ⟨A, B, hA, hB, fun ε f g h => ?_⟩
  intro R X
  have hb := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hR := localBackgroundGauss_continuous (maxwellianDerivative E)
  have h₁ := hRem ε f.continuous.measurable (g.smooth 1) h.continuous
  rw [← lintegral_localBackgroundRemainder_iterated hb hR] at h₁
  have h₂ := hRem' ε f g h
  rw [← lintegral_localBackgroundRemainder_eq] at h₂
  refine ⟨⟨(measurable_localBackgroundRemainder hb hR _ _ _ _ _).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.2 (h₁.trans_lt ?_)⟩, h₁, h₂⟩
  have hd : eLpNorm (fderiv ℝ (g : V → ℝ)) 2 volume ≠ ⊤ := by
    rw [show fderiv ℝ (g : V → ℝ) = ⇑(SchwartzMap.fderivCLM ℝ V ℝ g) from
      funext fun v => (SchwartzMap.fderivCLM_apply ℝ g v).symm]
    exact ((SchwartzMap.fderivCLM ℝ V ℝ g).memLp 2 volume).eLpNorm_ne_top
  have hf := (f.memLp 2 volume).eLpNorm_ne_top
  have hg := (g.memLp 2 volume).eLpNorm_ne_top
  have hh := (h.memLp 2 volume).eLpNorm_ne_top
  finiteness

/-- The main estimate for a kernel whose kinetic factor is exactly `|v - v_*|^γ`. The remainder
is bounded by `exists_localBackgroundRemainder_bounds`, the signed frozen term by the frozen-gain
estimates of Corollary 3.15. -/
private theorem AMUXY.JFA.exists_enorm_near_cutoff_background_commutator_le_normalized
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (E : List V) (hkm : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ C₁ C₂ : ℝ≥0∞, C₁ ≠ ⊤ ∧ C₂ ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ f g h : S,
      let J := K.angularTruncation ε
      let P := ‖∫ x : Z in {x | ‖x.1.1 - x.1.2‖ ≤ 1},
        backgroundWeightGain ℓ (maxwellianDerivative E) f g h x ∂J.collisionMeasure‖ₑ
      P ≤ C₁ * eLpNorm (U f : V → ℝ) 2 volume *
          (eLpNorm (fderiv ℝ (U g)) 2 volume + eLpNorm (U g : V → ℝ) 2 volume) *
          eLpNorm (U h : V → ℝ) 2 volume ∧
      P ≤ C₂ * eLpNorm (U f : V → ℝ) ⊤ volume * Hnorm(s, U g) *
          eLpNorm (U h : V → ℝ) 2 volume := by
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  let m := maxwellianDerivative E
  let R : V → V → ℝ := localBackgroundGaussian m
  have hcont (u : V) : Continuous (fun v : V => R v u) := by
    unfold R localBackgroundGaussian
    exact (continuous_maxwellian.rpow_const
      (fun v : V => Or.inl (stdMaxwellian_pos v).ne')).mul_const _
  obtain ⟨_, _, hGauss, _⟩ := exists_localBackgroundGaussian_bounds E ℓ
  obtain ⟨A, B, hA, hB, hRem⟩ := exists_localBackgroundRemainder_bounds hK ℓ hℓ E
  obtain ⟨F, hF, hFro⟩ := exists_enorm_integral_localCommutatorFrozenGainWith_le hC
    hK.forward_supported hK.s_lt_one hK.neg_three_lt_gamma ℓ hℓ hcont hGauss
  obtain ⟨G, hG, hFro'⟩ := exists_enorm_integral_localCommutatorFrozenGainWith_le_of_Linfty hC
    hK.forward_supported hK.s_lt_one hK.neg_three_lt_gamma ℓ hℓ hcont hGauss
  refine ⟨A + F, B + G, by finiteness, by finiteness, fun {ε} hε f g h => ?_⟩
  intro J P
  obtain ⟨hiX, hh₁, hh₂⟩ := hRem ε (U f) (U g) (U h)
  have he := localBackgroundWeightGain_split hK hkm hkin hε ℓ E f g h hiX
  unfold P
  rw [he]
  have h₁ := (enorm_integral_le_lintegral_enorm (μ := νphase)
    (localBackgroundRemainder R J γ ℓ (U f) (U g) (U h))).trans hh₁
  have h₂ := (enorm_integral_le_lintegral_enorm (μ := νphase)
    (localBackgroundRemainder R J γ ℓ (U f) (U g) (U h))).trans hh₂
  refine ⟨enorm_sub_le.trans ((add_le_add h₁ (hFro hε (U f) (U g) (U h))).trans ?_),
    enorm_sub_le.trans ((add_le_add h₂ (hFro' hε (U f) (U g) (U h))).trans ?_)⟩
  · have hd' : eLpNorm (U g : V → ℝ) 2 volume ≤
        eLpNorm (fderiv ℝ (U g)) 2 volume + eLpNorm (U g : V → ℝ) 2 volume := le_add_self
    exact (add_le_add le_rfl (mul_le_mul_left (mul_le_mul_right hd' _) _)).trans_eq (by ring)
  · exact (add_le_add le_rfl (mul_le_mul_left
        (mul_le_mul_right (eLpNorm_two_le_sobolev hK.s_pos.le (U g)) _) _)).trans_eq (by ring)

/-- Both local alternatives of the commutator estimate apply to the
Maxwellian derivatives in (4.4). The constants `C₁, C₂` do not depend on the cutoff `ε` or on
the Schwartz inputs `f, g, h`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_near_cutoff_background_commutator_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (E : List V) :
    ∃ C₁ C₂ : ℝ≥0∞, C₁ ≠ ⊤ ∧ C₂ ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ f g h : S,
      let J := K.angularTruncation ε
      let P := ‖∫ x : Z in {x | ‖x.1.1 - x.1.2‖ ≤ 1},
        backgroundWeightGain ℓ (maxwellianDerivative E) f g h x ∂J.collisionMeasure‖ₑ
      P ≤ C₁ * eLpNorm (U f : V → ℝ) 2 volume *
          (eLpNorm (fderiv ℝ (U g)) 2 volume + eLpNorm (U g : V → ℝ) 2 volume) *
          eLpNorm (U h : V → ℝ) 2 volume ∧
      P ≤ C₂ * eLpNorm (U f : V → ℝ) ⊤ volume * Hnorm(s, U g) *
          eLpNorm (U h : V → ℝ) 2 volume := by
  obtain ⟨K₀, hK₀, hkm, hkin, _, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨A, B, hA, hB, h⟩ := exists_enorm_near_cutoff_background_commutator_le_normalized
    hK₀ ℓ hℓ E hkm hkin
  refine ⟨A, B, hA, hB, fun {ε} hε f g h₀ => ?_⟩
  intro J P
  have hQJ : (K₀.angularTruncation ε).collisionMeasure = J.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos
      (fun r hr => (hkin r hr.le).trans (hK.kinetic_power r hr).symm)
      (by simp only [J, CollisionKernel.angularTruncation, hAng])
  unfold P
  simpa only [hQJ] using h hε f g h₀

end KineticTheory.Boltzmann
