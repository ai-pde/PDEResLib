import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.Gain
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalCommutatorFrozen
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalEstimates.LocalInputEnergy
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestRemainder
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestFrozen
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestDifference
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestComparison
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestAbsolute
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCutoff
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCancellation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestRadial
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalSegmentMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalBoundedRemainder

/-! # AMUXY JFA 2012 local gain commutator in partner-first coordinates

The near-velocity part of the weight commutator in Corollary 3.15 of [AMUXY12] is the integral over
`|v - v_*| ≤ 1` of the gain term `f_* g (μ'_*)^{1/2} h' (W'^ℓ - W^ℓ)` at an angular cutoff. In
partner-first coordinates `(u, v, σ) = (v_*, v, σ)` it splits into

* the absolute remainder `localCommutatorRemainder`, in which `g` and the Gaussian are compared
  between the incoming and outgoing velocities (bounded in `LocalCommutatorRemainder` and
  `LocalBoundedRemainder`), and
* the signed frozen term, in which both test factors sit at the outgoing velocity and the Gaussian
  is frozen at the partner (bounded in `LocalCommutatorFrozen` through the cancellation of the odd
  Taylor term).

Both pieces are estimated on the Gaussian-localized inputs `U f = μ^{1/40} f`, `U g`, `U h`,
uniformly
in the cutoff.

## Main results

* `IsPowerLawNonCutoff.exists_enorm_near_cutoff_weightCommutator_le`: the bound
  `D ‖U f‖_{L²} (‖∇(U g)‖_{L²} + ‖U g‖_{L²}) ‖U h‖_{L²}`.
* `IsPowerLawNonCutoff.exists_enorm_near_cutoff_weightCommutator_le_of_Linfty`: the bound
  `D ‖U f‖_{L^∞} ‖U g‖_{H^s} ‖U h‖_{L²}`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Ω" => sphere (0 : V) 1
local notation "Z" => (V × V) × Ω
local notation "Y" => V × (V × Ω)
local notation "S" => 𝓢(V, ℝ)
local notation "ν" => Measure.prod (volume : Measure V) (sphereMeasure 3)
local notation "μ" => Measure.prod (volume : Measure V) ν
local notation "M" => stdMaxwellian 3
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)

/-- The local gain integrand equals the density times the absolute remainder, minus `f(u)` times
the frozen integrand with both test factors at the outgoing velocity. -/
private theorem AMUXY.JFA.localGain_eq_remainder_sub (J : CollisionKernel 3) (γ ℓ : ℝ)
    (f g h : S) (x : Y) :
    localGain J γ ℓ f g h x =
      localAngularDensity J γ x.1 x.2 * localCommutatorRemainder ℓ f g h x.1 x.2.1 x.2.2 -
        f x.1 * (localAngularDensity J γ x.1 x.2 *
          (let w := postVel x.2.1 x.1 x.2.2
           g w * h w * localCommutatorGaussian w x.1 * (bracket x.2.1 ^ ℓ - bracket w ^ ℓ))) := by
  simp only [localGain, localGainWith, localCommutatorRemainder]
  ring

/-- AMUXY JFA 2012, Corollary 3.15. The local cutoff commutator obeys
the (L^2 × H^1) estimate on Gaussian-localized inputs. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_near_cutoff_weightCommutator_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (f g h : S),
      ‖∫ x : Z in {x | ‖x.1.1 - x.1.2‖ ≤ 1},
        f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
          (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
          ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤
        D * eLpNorm (U f : V → ℝ) 2 volume *
          (eLpNorm (fderiv ℝ (U g)) 2 volume + eLpNorm (U g : V → ℝ) 2 volume) *
          eLpNorm (U h : V → ℝ) 2 volume := by
  obtain ⟨R, hR, hk, hkin, _, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨C, hC⟩ := hR.exists_angular_tail_bound
  obtain ⟨A, hA, hRem⟩ := exists_lintegral_localCommutatorRemainder_le hC hR.forward_supported
    hR.s_lt_one hR.neg_three_lt_gamma ℓ hℓ
  obtain ⟨B, hB, hFro⟩ := exists_enorm_integral_localCommutatorFrozenGain_le hC
    hR.forward_supported hR.s_lt_one hR.neg_three_lt_gamma ℓ hℓ
  refine ⟨A + B, by finiteness, fun {ε} hε f g h => ?_⟩
  let J := R.angularTruncation ε
  let Q := K.angularTruncation ε
  have hJQ : J.collisionMeasure = Q.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos
      (fun r hr => (hkin r hr.le).trans (hK.kinetic_power r hr).symm)
      (by simp only [J, Q, CollisionKernel.angularTruncation, hAng])
  have hi := (hK.integrable_and_eq_cutoff_weightCommutator hε ℓ f g h).1
  rw [← hJQ] at hi ⊢
  obtain ⟨hiG, hG⟩ := localGain_integral_eq (J := J) hk
    (R.measurable_angularTruncation_ang hR.measurable_angular ε) hkin f g h hi
  change ‖∫ x : Z in nearCommutatorVelocities,
      f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
    (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ) ∂J.collisionMeasure‖ₑ ≤ _
  rw [hG]
  let F := U f
  let G := U g
  let H := U h
  let X (x : Y) := localAngularDensity J γ x.1 x.2 *
    localCommutatorRemainder ℓ F G H x.1 x.2.1 x.2.2
  let T (x : Y) := F x.1 * (localAngularDensity J γ x.1 x.2 *
    (let w := postVel x.2.1 x.1 x.2.2
     G w * H w * localCommutatorGaussian w x.1 * (bracket x.2.1 ^ ℓ - bracket w ^ ℓ)))
  have hX : Measurable X := by
    have hz : Measurable (fun x : Y => x.2.1 - x.1) := by fun_prop
    have hb : Measurable J.ang := R.measurable_angularTruncation_ang hR.measurable_angular ε
    have hm : Measurable (fun x : Y => localAngularDensity J γ x.1 x.2) := by
      unfold localAngularDensity
      exact (Measurable.ite (hz.norm measurableSet_Ioc) (hz.norm.pow_const _) measurable_const).mul
        (hb.comp ((hz.inner (by fun_prop)).div hz.norm))
    unfold X
    refine hm.mul ?_
    unfold localCommutatorRemainder localCommutatorGaussian postVel postVelStar
    simp only [stdMaxwellian_def, bracket_rpow_eq]
    fun_prop
  have hXbound :
      (∫⁻ x, ‖X x‖ₑ ∂μ) ≤ A * eLpNorm F 2 volume *
        (eLpNorm (fderiv ℝ G) 2 volume + eLpNorm G 2 volume) * eLpNorm H 2 volume := by
    rw [lintegral_prod _ hX.enorm.aemeasurable]
    refine (lintegral_congr fun u => ?_).le.trans
      (hRem ε F.continuous.measurable (G.smooth 1) H.continuous)
    have hm : Measurable (fun y : V × Ω => ‖X (u, y)‖ₑ) :=
      hX.enorm.comp (measurable_const.prodMk measurable_id :
      Measurable (fun x : V × Ω => (u, x)))
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun v => lintegral_congr fun σ => ?_
    dsimp only [X]
    rw [enorm_mul, Real.enorm_of_nonneg (localAngularDensity_nonneg J γ _ _),
      ofReal_localAngularDensity]
  have hD : eLpNorm (fderiv ℝ (G : V → ℝ)) 2 volume ≠ ⊤ := by
    rw [show fderiv ℝ (G : V → ℝ) = ⇑(SchwartzMap.fderivCLM ℝ V ℝ G) from
      funext fun v => (SchwartzMap.fderivCLM_apply ℝ G v).symm]
    exact ((SchwartzMap.fderivCLM ℝ V ℝ G).memLp 2 volume).eLpNorm_ne_top
  have hXfin : Integrable X μ := ⟨hX.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2
    (hXbound.trans_lt (lt_top_iff_ne_top.2 (by
      have hf := (F.memLp 2 volume).eLpNorm_ne_top
      have hg := (G.memLp 2 volume).eLpNorm_ne_top
      have hh := (H.memLp 2 volume).eLpNorm_ne_top
      finiteness)))⟩
  have he (x : Y) : localGain J γ ℓ F G H x = X x - T x := localGain_eq_remainder_sub J γ ℓ F G H x
  have hTfin : Integrable T μ := (hXfin.sub hiG).congr (ae_of_all _ fun x => by
    simp only [Pi.sub_apply, F, G, H] at he ⊢
    rw [he, sub_sub_cancel])
  change ‖∫ x, localGain J γ ℓ F G H x ∂μ‖ₑ ≤ _
  simp_rw [he]
  rw [integral_sub hXfin hTfin, integral_prod _ hTfin]
  simp only [T, integral_const_mul]
  change ‖(∫ x, X x ∂μ) - ∫ u, F u * localCommutatorFrozenGain J γ ℓ G H u‖ₑ ≤ _
  refine (enorm_sub_le.trans (add_le_add
    ((enorm_integral_le_lintegral_enorm _).trans hXbound) (hFro hε F G H))).trans ?_
  have hde : eLpNorm G 2 volume ≤ eLpNorm (fderiv ℝ G) 2 volume + eLpNorm G 2 volume := le_add_self
  exact (add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl hde) le_rfl)).trans_eq (by ring)

/-- The bounded-background near-velocity contribution in Corollary 3.15. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_near_cutoff_weightCommutator_le_of_Linfty
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (f g h : S),
      ‖∫ x : Z in {x | ‖x.1.1 - x.1.2‖ ≤ 1},
        f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
          (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
          ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤
        D * eLpNorm (U f : V → ℝ) ⊤ volume *
          ‖(BesselPotentialSpace.ofSchwartz ((U g).postcompCLM Complex.ofRealCLM) :
            BesselPotentialSpace V ℂ s 2)‖ₑ * eLpNorm (U h : V → ℝ) 2 volume := by
  obtain ⟨R, hR, hk, hkin, _, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨C, hC⟩ := hR.exists_angular_tail_bound
  obtain ⟨A, hA, hRem⟩ := exists_lintegral_localCommutatorRemainder_le_of_Linfty hC
    hR.s_pos.le hR.s_lt_one hR.neg_three_lt_gamma ℓ hℓ
  obtain ⟨B, hB, hFro⟩ := exists_enorm_integral_localCommutatorFrozenGain_le_of_Linfty hC
    hR.forward_supported hR.s_lt_one hR.neg_three_lt_gamma ℓ hℓ
  refine ⟨A + B, by finiteness, fun {ε} hε f g h => ?_⟩
  let J := R.angularTruncation ε
  let Q := K.angularTruncation ε
  have hJQ : J.collisionMeasure = Q.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos
      (fun r hr => (hkin r hr.le).trans (hK.kinetic_power r hr).symm)
      (by simp only [J, Q, CollisionKernel.angularTruncation, hAng])
  have hi := (hK.integrable_and_eq_cutoff_weightCommutator hε ℓ f g h).1
  rw [← hJQ] at hi ⊢
  have hb : Measurable J.ang := R.measurable_angularTruncation_ang hR.measurable_angular ε
  obtain ⟨hiG, hG⟩ := localGain_integral_eq (J := J) hk hb hkin f g h hi
  change ‖∫ x : Z in nearCommutatorVelocities,
      f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
    (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ) ∂J.collisionMeasure‖ₑ ≤ _
  rw [hG]
  let F := U f
  let G := U g
  let H := U h
  let X (x : Y) := localAngularDensity J γ x.1 x.2 *
    localCommutatorRemainder ℓ F G H x.1 x.2.1 x.2.2
  let T (x : Y) := F x.1 * (localAngularDensity J γ x.1 x.2 *
    (let w := postVel x.2.1 x.1 x.2.2
     G w * H w * localCommutatorGaussian w x.1 * (bracket x.2.1 ^ ℓ - bracket w ^ ℓ)))
  let P := eLpNorm F ⊤ volume *
    ‖(BesselPotentialSpace.ofSchwartz (G.postcompCLM Complex.ofRealCLM) :
      BesselPotentialSpace V ℂ s 2)‖ₑ * eLpNorm H 2 volume
  have hXm : Measurable X := by
    have hz : Measurable (fun x : Y => x.2.1 - x.1) := by fun_prop
    have hm : Measurable (fun x : Y => localAngularDensity J γ x.1 x.2) := by
      unfold localAngularDensity
      exact (Measurable.ite (hz.norm measurableSet_Ioc) (hz.norm.pow_const _) measurable_const).mul
        (hb.comp ((hz.inner (by fun_prop)).div hz.norm))
    unfold X
    refine hm.mul ?_
    unfold localCommutatorRemainder localCommutatorGaussian postVel postVelStar
    simp only [stdMaxwellian_def, bracket_rpow_eq]
    fun_prop
  have hXbound : (∫⁻ x, ‖X x‖ₑ ∂μ) ≤ A * P := by
    have he (x : Y) : ‖X x‖ₑ = localDensity J γ x *
        ‖localCommutatorRemainder ℓ F G H x.1 x.2.1 x.2.2‖ₑ := by
      rcases x with ⟨u, v, σ⟩
      dsimp only [X]
      rw [enorm_mul, Real.enorm_of_nonneg (localAngularDensity_nonneg J γ _ _),
        ofReal_localAngularDensity]
    simp_rw [he]
    simpa only [P, mul_assoc] using hRem ε F G H
  have hP : P ≠ ⊤ := by
    have hf := (F.memLp ⊤ volume).eLpNorm_ne_top
    have hh := (H.memLp 2 volume).eLpNorm_ne_top
    unfold P
    finiteness
  have hXi : Integrable X μ := ⟨hXm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2
    (hXbound.trans_lt (ENNReal.mul_lt_top hA.lt_top hP.lt_top))⟩
  have he (x : Y) : localGain J γ ℓ F G H x = X x - T x := localGain_eq_remainder_sub J γ ℓ F G H x
  have hTi : Integrable T μ := (hXi.sub hiG).congr (ae_of_all _ fun x => by
    simp only [Pi.sub_apply, F, G, H] at he ⊢
    rw [he, sub_sub_cancel])
  change ‖∫ x, localGain J γ ℓ F G H x ∂μ‖ₑ ≤ _
  simp_rw [he]
  rw [integral_sub hXi hTi, integral_prod _ hTi]
  simp only [T, integral_const_mul]
  change ‖(∫ x, X x ∂μ) - ∫ u, F u * localCommutatorFrozenGain J γ ℓ G H u‖ₑ ≤ _
  have hTbound : ‖∫ u, F u * localCommutatorFrozenGain J γ ℓ G H u‖ₑ ≤ B * P := by
    refine (hFro hε F G H).trans ?_
    exact (mul_le_mul_left (mul_le_mul_right (eLpNorm_two_le_sobolev hR.s_pos.le G) _) _)
      |>.trans_eq (by unfold P; ac_rfl)
  exact (enorm_sub_le.trans (add_le_add
    ((enorm_integral_le_lintegral_enorm _).trans hXbound) hTbound)).trans_eq (by
      dsimp only [P, F, G, H]
      ring)

end KineticTheory.Boltzmann
