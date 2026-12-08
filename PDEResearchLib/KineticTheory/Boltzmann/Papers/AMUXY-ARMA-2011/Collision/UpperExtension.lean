import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.LocalUpper
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Extension

/-! # Continuous raw collision form for the nonnegative orders used in §4 -/

open MeasureTheory PDEResLib
open scoped SchwartzMap ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

private theorem weakCollision_congr_kin_of_pos {J K : CollisionKernel 3}
    (hkin : ∀ r > 0, J.kin r = K.kin r) (hang : J.ang = K.ang)
    (F G : V → ℝ) (H : V → ℂ) : weakCollision J F G H = weakCollision K F G H := by
  rw [weakCollision_eq_signedWeakCollision J,
    weakCollision_eq_signedWeakCollision_of_ang_eq (K := J) (K' := K) hang.symm]
  unfold signedWeakCollision
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
  filter_upwards [Measure.ae_ne volume v] with u hu
  rw [hkin _ (norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm))]

/-- A continuous realization of the weak trilinear pairing on specified weighted spaces. -/
def HasVelocityCollisionExtension (K : CollisionKernel 3) (u v a w b w' : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∃ Q : weightedLpIntersection V volume u v →L[ℝ]
      Hᵣ a w →L[ℝ] Hᵣ b w' →L[ℝ] ℂ,
    (∀ f g h, ‖Q f g h‖ ≤ B * ‖f‖ * ‖g‖ * ‖h‖) ∧
    ∀ f g h : S, Q (weightedSchwartzToIntersection u v f) (jH a w g)
      (jH b w' h) = weakCollision K f g (cS h)

private theorem HasVelocityCollisionExtension.congr_kernel
    {J K : CollisionKernel 3} {u v a w b w' : ℝ}
    (hf : HasVelocityCollisionExtension J u v a w b w')
    (he : ∀ f g h : S, weakCollision J f g (cS h) = weakCollision K f g (cS h)) :
    HasVelocityCollisionExtension K u v a w b w' := by
  obtain ⟨B, hB, Q, hQ, hs⟩ := hf
  exact ⟨B, hB, Q, hQ, fun f g h => (hs f g h).trans (he f g h)⟩

/-- The soft-potential branch of Proposition 2.9 with the approved weight.
This extension controls the second input already at order `s + m`. -/
theorem exists_correctedProp29_soft_extension {K : CollisionKernel 3} {s γ ℓ m : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hβ : γ + 2 * s < 0) (hm₀ : s - 1 ≤ m) (hm₁ : m ≤ s) :
    HasVelocityCollisionExtension K (max ℓ 0 + max (γ + 2 * s) 0) 0
      (s + m) (max ℓ (max (ℓ + γ + 2 * s) 0)) (s - m) (-ℓ) := by
  let J : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ,
             kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hkin (r : ℝ) (hr : 0 ≤ r) : J.kin r = r ^ γ := by
    simp only [J, abs_of_nonneg hr]
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  have hJ : HasAngularTailBound J s A := ⟨hA.measurable_ang, hA.lintegral_Ioc_le⟩
  have hβ₀ : -(3 / 2 : ℝ) < γ + 2 * s := by
    linarith [(max_lt_iff.mp hγ).2]
  have hw : max ℓ (max (ℓ + γ + 2 * s) 0) = max ℓ 0 := by
    rw [← max_assoc, max_eq_left (by linarith : ℓ + γ + 2 * s ≤ ℓ)]
  rw [hw, max_eq_right hβ.le, add_zero]
  have hRaw : HasVelocityCollisionExtension J (max ℓ 0) 0
      (s + m) (max ℓ 0) (s - m) (-ℓ) :=
    hJ.exists_weakCollision_soft_weighted_extension hK.forward_supported hK.s_pos
      hK.s_lt_one hK.neg_three_lt_gamma hβ₀ hβ hm₀ hm₁ hkin
  exact hRaw.congr_kernel fun f g h => weakCollision_congr_kin_of_pos
    (fun r hr => (hkin r hr.le).trans (hK.kinetic_power r hr).symm) rfl f g (cS h)

/-- Velocity weights for the raw form when the first input supplies enough
moment for the local and nonlocal kinetic sums. -/
theorem exists_enorm_weakCollision_of_weight_summability
    {K : CollisionKernel 3} {s γ ℓ m u w δ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hm₀ : s - 1 ≤ m) (hm₁ : m ≤ s) (hδ : 0 < δ) (hu₀ : 0 ≤ u) :
    let β := γ + 2 * s
    max ℓ (ℓ + β) ≤ w →
    β + (if 0 < β then 0 else if β = 0 then δ else -β) ≤ u + (w + -ℓ) →
    β + max (-w) 0 + max ℓ 0 ≤ u →
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f g h : S,
      ‖weakCollision K f g (cS h)‖ₑ ≤
        B * (eLpNorm (fun v => bracket v ^ u * f v) 1 volume + eLpNorm f 2 volume) *
          (‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
            WeightedBesselPotentialSpace V ℂ (s + m) w 2)‖ₑ *
           ‖(WeightedBesselPotentialSpace.ofSchwartz (cS h) :
            WeightedBesselPotentialSpace V ℂ (s - m) (-ℓ) 2)‖ₑ) := by
  intro β hw hu₁ hu₂
  have hβ : -(3 / 2 : ℝ) < β := by
    dsimp only [β]
    linarith [(max_lt_iff.mp hγ).2]
  have hwℓ : ℓ ≤ w := (le_max_left _ _).trans hw
  have hwβ : ℓ + β ≤ w := (le_max_right _ _).trans hw
  have hsum : β ≤ w + -ℓ := by linarith
  have hsum₀ : 0 ≤ w + -ℓ := by linarith
  rw [← neg_neg ℓ] at hu₂
  let J : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ,
             kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hk : Measurable J.kin := continuous_abs.measurable.pow_const _
  have hkin (r : ℝ) (hr : 0 ≤ r) : J.kin r = r ^ γ := by
    simp only [J, abs_of_nonneg hr]
  have hJK : IsPowerLawNonCutoff J s γ :=
    { hK with kinetic_power := fun r hr => hkin r hr.le }
  obtain ⟨A, hA⟩ := hJK.exists_angular_tail_bound
  obtain ⟨D, χ, φ, hD, hφ, hφspec, hχ, hlocal⟩ :=
    exists_enorm_localCollision_le hJK hγ hm₀ hm₁
  obtain ⟨ρ, hρ⟩ := CZLaplacianSchwartz.exists_isProfile
  have hlocal' (f g h : 𝓢(V, ℂ)) (hf : ∀ v, (f v).im = 0)
      (hg : ∀ v, (g v).im = 0) (hh : ∀ v, (h v).im = 0) :
      ‖signedWeakCollision J φ (fun v => (f v).re) (fun v => (g v).re) h‖ₑ ≤
        D * (eLpNorm f 1 volume + 1 * eLpNorm f 2 volume) *
          (‖(BesselPotentialSpace.ofSchwartz g : BesselPotentialSpace V ℂ (s + m) 2)‖ₑ *
           ‖(BesselPotentialSpace.ofSchwartz h :
             BesselPotentialSpace V ℂ (s - m) 2)‖ₑ) := by
    rw [one_mul]
    exact (hlocal f g h hf hg hh).trans
      (mul_le_mul_left (mul_le_mul_right le_add_self _) _)
  obtain ⟨B, hB, hbound⟩ := hA.exists_weighted_bound_of_kinetic_estimates_of_weights
    hJK.forward_supported hJK.s_pos hJK.s_lt_one hJK.neg_three_lt_gamma hβ
    (show (s + m) + (s - m) = 2 * s by ring) hk hkin χ hχ hρ
    w (-ℓ) δ u hδ hsum hu₀ hu₁ hu₂ 1 D hD φ hφ hφspec hlocal'
  refine ⟨B, hB, fun f g h => ?_⟩
  have him (p : S) (v : V) : (cS p v).im = 0 := by
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_im]
  have he := hbound (cS f) (cS g) (cS h) (him f) (him g) (him h)
  have hker := weakCollision_congr_kin_of_pos
    (fun r hr => (hkin r hr.le).trans (hK.kinetic_power r hr).symm) rfl f g (cS h)
  rw [← hker]
  simpa only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re,
    max_eq_right (neg_nonpos.mpr hsum₀), Real.rpow_zero, one_mul] using he

/-- Proposition 2.9 with the approved weight, away from the double zero
`γ + 2s = ℓ = 0`. The estimate holds at order `s + m` on the second input. -/
theorem exists_enorm_correctedProp29_le_of_not_both_zero
    {K : CollisionKernel 3} {s γ ℓ m : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hm₀ : s - 1 ≤ m) (hm₁ : m ≤ s) (hzero : γ + 2 * s ≠ 0 ∨ ℓ ≠ 0) :
    let β := γ + 2 * s
    let u := max ℓ 0 + max β 0
    let w := max ℓ (max (ℓ + β) 0)
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f g h : S,
      ‖weakCollision K f g (cS h)‖ₑ ≤
        B * (eLpNorm (fun v => bracket v ^ u * f v) 1 volume + eLpNorm f 2 volume) *
          (‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
            WeightedBesselPotentialSpace V ℂ (s + m) w 2)‖ₑ *
           ‖(WeightedBesselPotentialSpace.ofSchwartz (cS h) :
            WeightedBesselPotentialSpace V ℂ (s - m) (-ℓ) 2)‖ₑ) := by
  intro β u w
  have hβ : -(3 / 2 : ℝ) < β := by
    dsimp only [β]
    linarith [(max_lt_iff.mp hγ).2]
  have hw₀ : 0 ≤ w := (le_max_right _ _).trans (le_max_right _ _)
  have hwℓ : ℓ ≤ w := le_max_left _ _
  have hwβ : ℓ + β ≤ w := (le_max_left _ _).trans (le_max_right _ _)
  have hu₀ : 0 ≤ u := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hsum : β ≤ w + -ℓ := by linarith
  have hsum₀ : 0 ≤ w + -ℓ := by linarith
  have hu₂ : β + max (-w) 0 + max (- -ℓ) 0 ≤ u := by
    rw [max_eq_right (neg_nonpos.mpr hw₀), add_zero, neg_neg]
    change β + max ℓ 0 ≤ max ℓ 0 + max β 0
    linarith [le_max_left β 0]
  let δ := if β = 0 then |ℓ| else 1
  have hδ : 0 < δ := by
    by_cases hb : β = 0
    · simpa only [δ, if_pos hb] using abs_pos.mpr (hzero.resolve_left (not_ne_iff.mpr hb))
    · simp [δ, hb]
  have hu₁ : β + (if 0 < β then 0 else if β = 0 then δ else -β) ≤ u + (w + -ℓ) := by
    rcases lt_trichotomy β 0 with hn | he | hp
    · simp only [if_neg hn.not_gt, if_neg hn.ne, add_neg_cancel]
      exact add_nonneg hu₀ hsum₀
    · simp only [he, lt_irrefl, if_false, if_true, zero_add]
      have hu' : u = max ℓ 0 := by simp [u, he]
      have hw' : w = max ℓ 0 := by simp [w, he]
      rw [show δ = |ℓ| by simp [δ, he], hu', hw']
      rcases le_total 0 ℓ with hℓ | hℓ
      · rw [max_eq_left hℓ, abs_of_nonneg hℓ]; ring_nf; rfl
      · rw [max_eq_right hℓ, abs_of_nonpos hℓ, zero_add, zero_add]
    · simp only [if_pos hp, add_zero]
      linarith
  exact exists_enorm_weakCollision_of_weight_summability hK hγ hm₀ hm₁ hδ hu₀
    (max_le hwℓ hwβ) hu₁ (by simpa only [neg_neg] using hu₂)

/-- Proposition 2.9 with the printed Sobolev orders and the approved velocity
weight, except at `γ + 2s = ℓ = 0`. -/
theorem exists_enorm_correctedProp29_le
    {K : CollisionKernel 3} {s γ ℓ m ε : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hm₀ : s - 1 ≤ m) (hm₁ : m ≤ s) (hzero : γ + 2 * s ≠ 0 ∨ ℓ ≠ 0) :
    let β := γ + 2 * s
    let u := max ℓ 0 + max β 0
    let w := max ℓ (max (ℓ + β) 0)
    let a := max (s + m) (max (2 * s - 1 + ε) 0)
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f g h : S,
      ‖weakCollision K f g (cS h)‖ₑ ≤
        B * (eLpNorm (fun v => bracket v ^ u * f v) 1 volume + eLpNorm f 2 volume) *
          (‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
            WeightedBesselPotentialSpace V ℂ a w 2)‖ₑ *
           ‖(WeightedBesselPotentialSpace.ofSchwartz (cS h) :
            WeightedBesselPotentialSpace V ℂ (s - m) (-ℓ) 2)‖ₑ) := by
  intro β u w a
  obtain ⟨B, hB, hbound⟩ :=
    exists_enorm_correctedProp29_le_of_not_both_zero hK hγ hm₀ hm₁ hzero
  refine ⟨B, hB, fun f g h => (hbound f g h).trans ?_⟩
  have ha : s + m ≤ a := le_max_left _ _
  have hg :
      ‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
        WeightedBesselPotentialSpace V ℂ (s + m) w 2)‖ₑ ≤
      ‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
        WeightedBesselPotentialSpace V ℂ a w 2)‖ₑ := by
    simp only [WeightedBesselPotentialSpace.enorm_def,
      WeightedBesselPotentialSpace.toBessel_ofSchwartz]
    exact BesselPotentialSpace.enorm_le_enorm_of_le ha _ _ (by
      simp only [BesselPotentialSpace.toDistribution_ofSchwartz])
  exact mul_le_mul_right (mul_le_mul_left hg _) _

/-- At the zero-order weight endpoint, the dyadic assembly gives the
same Sobolev orders with an arbitrarily small positive first moment. -/
theorem exists_enorm_correctedProp29_zero_with_moment
    {K : CollisionKernel 3} {s γ m δ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hm₀ : s - 1 ≤ m) (hm₁ : m ≤ s) (hβ : γ + 2 * s = 0) (hδ : 0 < δ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f g h : S,
      ‖weakCollision K f g (cS h)‖ₑ ≤
        B * (eLpNorm (fun v => bracket v ^ δ * f v) 1 volume + eLpNorm f 2 volume) *
          (‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
            WeightedBesselPotentialSpace V ℂ (s + m) 0 2)‖ₑ *
           ‖(WeightedBesselPotentialSpace.ofSchwartz (cS h) :
            WeightedBesselPotentialSpace V ℂ (s - m) 0 2)‖ₑ) := by
  have h := exists_enorm_weakCollision_of_weight_summability (ℓ := 0) (u := δ) (w := 0)
    hK hγ hm₀ hm₁ hδ hδ.le
  obtain ⟨B, hB, hbound⟩ := h (by simp [hβ]) (by simp [hβ]) (by simpa [hβ] using hδ.le)
  rw [neg_zero] at hbound
  exact ⟨B, hB, hbound⟩

/-- A positive Maxwellian factor supplies the first-input moment in
the unweighted `γ + 2s = 0` case, with an unweighted L² bound on its coefficient. -/
theorem exists_enorm_correctedProp29_zero_maxwellian_input
    {K : CollisionKernel 3} {s γ m ρ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hm₀ : s - 1 ≤ m) (hm₁ : m ≤ s) (hβ : γ + 2 * s = 0) (hρ : 0 < ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f g h : S,
      ‖weakCollision K (fun v => stdMaxwellian 3 v ^ ρ * f v) g (cS h)‖ₑ ≤
        B * eLpNorm f 2 volume *
          (‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
            WeightedBesselPotentialSpace V ℂ (s + m) 0 2)‖ₑ *
           ‖(WeightedBesselPotentialSpace.ofSchwartz (cS h) :
            WeightedBesselPotentialSpace V ℂ (s - m) 0 2)‖ₑ) := by
  obtain ⟨B, hB, hbound⟩ := exists_enorm_correctedProp29_zero_with_moment
    hK hγ hm₀ hm₁ hβ (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨D, hD, hgauss⟩ := exists_eLpNorm_maxwellianPower_mul_le (d := 3) ρ hρ (-1)
  refine ⟨B * D, ENNReal.mul_ne_top hB hD, fun f g h => ?_⟩
  let M := stdMaxwellianPowerRealSchwartz 3 ρ hρ
  let F := SchwartzMap.smulLeftCLM ℝ (M : V → ℝ) f
  let U := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ (1 : ℝ)) f
  have hF (v : V) : F v = stdMaxwellian 3 v ^ ρ * f v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply M.hasTemperateGrowth, smul_eq_mul,
      stdMaxwellianPowerRealSchwartz_apply]
  have hU (v : V) : U v = bracket v * f v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (by simp_rw [bracket_rpow_eq]; fun_prop),
      smul_eq_mul, Real.rpow_one]
  let G := SchwartzMap.smulLeftCLM ℂ
    (stdMaxwellianPowerSchwartz 3 ρ hρ : V → ℂ) (cS U)
  have he (v : V) : G v = ((bracket v * F v : ℝ) : ℂ) := by
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (stdMaxwellianPowerSchwartz 3 ρ hρ).hasTemperateGrowth, stdMaxwellianPowerSchwartz_apply,
      SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul, hU, hF]
    push_cast
    ring
  have hLp (p : ℝ≥0∞) : eLpNorm G p volume =
      eLpNorm (fun v => bracket v * F v) p volume :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun v => by rw [he, Complex.norm_real])
  have hWeight (v : V) : bracket v ^ (-1 : ℝ) * U v = f v := by
    rw [hU, ← mul_assoc, Real.rpow_neg_one, inv_mul_cancel₀ (bracket_pos v).ne', one_mul]
  have hFirst := hgauss U
  change eLpNorm G 1 volume + eLpNorm G 2 volume ≤ _ at hFirst
  simp_rw [hLp, hWeight] at hFirst
  have hSecond : eLpNorm F 2 volume ≤ eLpNorm (fun v => bracket v * F v) 2 volume :=
    eLpNorm_mono_ae (ae_of_all _ fun v => by
      rw [norm_mul, Real.norm_of_nonneg (bracket_pos v).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_bracket v))
  have hf := (add_le_add le_rfl hSecond).trans hFirst
  have hPair := hbound F g h
  rw [← show (F : V → ℝ) = _ from funext hF]
  simp only [Real.rpow_one] at hPair
  change _ ≤ D * eLpNorm f 2 volume at hf
  exact hPair.trans ((mul_le_mul_left (mul_le_mul_right hf _) _).trans_eq (by ac_rfl))

/-- The weighted upper bound used in the uniqueness argument for nonnegative weight placement
and `0 ≤ m ≤ s`. When `γ + 2s < 0` the second weight is `ℓ`, the local weight from the
proof of Proposition 2.9. The first `L¹` weight allows a positive moment at `γ + 2s = 0`;
the applications to Gaussian backgrounds give that moment. The form agrees with the signed
weak operator on real Schwartz inputs. -/
theorem exists_velocityCollision_extension {K : CollisionKernel 3} {s γ ℓ m δ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hℓ : 0 ≤ ℓ) (hm₀ : 0 ≤ m) (hm₁ : m ≤ s) (hδ : 0 < δ) :
    let β := γ + 2 * s
    let w := ℓ + max β 0
    let u := max w (if β = 0 then δ else 0)
    HasVelocityCollisionExtension K u 0 (s + m) w (s - m) (-ℓ) := by
  intro β w u
  let J : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ,
             kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hkin (r : ℝ) (hr : 0 ≤ r) : J.kin r = r ^ γ := by simp only [J, abs_of_nonneg hr]
  have he (f g h : S) : weakCollision J f g (cS h) = weakCollision K f g (cS h) :=
    weakCollision_congr_kin_of_pos
      (fun r hr => (hkin r hr.le).trans (hK.kinetic_power r hr).symm) rfl f g (cS h)
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  have hJ : HasAngularTailBound J s A := ⟨hA.measurable_ang, hA.lintegral_Ioc_le⟩
  have hJF : IsForwardSupported J := hK.forward_supported
  have hβ : -(3 / 2 : ℝ) < β := by
    have h := (max_lt_iff.mp hγ).2
    dsimp only [β]
    linarith
  by_cases hneg : β < 0
  · have hw : w = ℓ := by
      change ℓ + max β 0 = ℓ
      rw [max_eq_right hneg.le, add_zero]
    have hu : u = ℓ := by
      change max w (if β = 0 then δ else 0) = ℓ
      rw [hw, if_neg hneg.ne, max_eq_left hℓ]
    rw [hw, hu]
    have hRaw := hJ.exists_weakCollision_soft_weighted_extension
      (m := m) (ℓ := ℓ) hJF hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hβ hneg
      (by linarith [hK.s_lt_one]) hm₁ hkin
    change HasVelocityCollisionExtension J (max ℓ 0) 0 (s + m) (max ℓ 0) (s - m) (-ℓ) at hRaw
    rw [max_eq_left hℓ] at hRaw
    exact hRaw.congr_kernel he
  · have hβ₀ := le_of_not_gt hneg
    have hw' : β + ℓ = w := by
      change β + ℓ = ℓ + max β 0
      rw [max_eq_left hβ₀, add_comm]
    have hw : w + -ℓ = β := by rw [← hw']; ring
    have hw₀ : 0 ≤ w := add_nonneg hℓ (le_max_right β 0)
    have hRaw := hJ.exists_weakCollision_weighted_extension
      (a := s + m) (b := s - m) (w₁ := w) (w₂ := -ℓ) hJF hK.s_pos hK.s_lt_one
      (by linarith) (by linarith [hK.s_pos]) (by linarith) (by ring) hkin hδ hw
    have hU : max (β + max (-w) 0 + max (- -ℓ) 0)
        (if 0 < β then 0 else if β = 0 then δ else -β) = u := by
      rw [max_eq_right (neg_nonpos.mpr hw₀), neg_neg, max_eq_left hℓ, add_zero,
        hw']
      rcases hβ₀.eq_or_lt with heq | hpos
      · change max w _ = max w (if β = 0 then δ else 0)
        rw [← heq]
        simp
      · change max w _ = max w (if β = 0 then δ else 0)
        simp only [if_pos hpos, if_neg (ne_of_gt hpos)]
    change HasVelocityCollisionExtension J
      (max (β + max (-w) 0 + max (- -ℓ) 0) (if 0 < β then 0 else if β = 0 then δ else -β))
      (max (-β) 0) (s + m) w (s - m) (-ℓ) at hRaw
    rw [hU, max_eq_right (neg_nonpos.mpr hβ₀)] at hRaw
    exact hRaw.congr_kernel he

end KineticTheory.Boltzmann.AMUXY.ARMA
