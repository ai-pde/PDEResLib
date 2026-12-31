import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestAbsolute
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.CompactSupportEnergy
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange

/-!
# Local test increments for the JFA kernel

The comparison power is more singular on the unit ball and lies in the
range of the unweighted soft trilinear bound. The JFA kernel is used in
the estimate on the left.
-/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "μ" => Measure.prod (Measure.prod (volume : Measure V) volume) (sphereMeasure 3)

/-- The collisions with relative speed at most `1`. -/
private def AMUXY.JFA.near : Set Z := {x : Z | ‖x.1.1 - x.1.2‖ ≤ 1}

/-- For small relative velocities, a power of the relative speed is bounded by any smaller power. -/
private theorem AMUXY.JFA.lintegral_local_test_le_power
    {K J : CollisionKernel 3} {γ a : ℝ} (ha : a ≤ γ)
    (hK : ∀ r > 0, K.kin r = r ^ γ) (hJ : ∀ r > 0, J.kin r = r ^ a)
    (hk : Measurable K.kin) (hj : Measurable J.kin) (hb : Measurable K.ang)
    (hang : J.ang = K.ang) (f h : S) :
    (∫⁻ x : Z in near, ENNReal.ofReal
      (|f x.1.2| * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2) ∂K.collisionMeasure) ≤
        collisionDifferenceEnergyWith J (fun v ↦ |f v|) h := by
  let W (L : CollisionKernel 3) (x : Z) := ENNReal.ofReal (L.B (x.1.1 - x.1.2) x.2)
  let A (x : Z) := ENNReal.ofReal
    (|f x.1.2| * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2)
  have hW {L : CollisionKernel 3} (hl : Measurable L.kin) (ha : Measurable L.ang) :
      Measurable (W L) :=
    (L.measurable_B_comp hl ha (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hA : Measurable A := by
    have hf := f.continuous.measurable
    have hh := h.continuous.measurable
    unfold A postVel
    fun_prop
  have hnear : MeasurableSet near := measurableSet_le (by fun_prop) measurable_const
  change (∫⁻ x in near, A x ∂(μ).withDensity (W K)) ≤ ∫⁻ x, A x ∂(μ).withDensity (W J)
  rw [restrict_withDensity hnear, lintegral_withDensity_eq_lintegral_mul _ (hW hk hb) hA,
    lintegral_withDensity_eq_lintegral_mul _ (hW hj (hang.symm ▸ hb)) hA]
  refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self fun _ ↦ le_rfl)
  filter_upwards [ae_restrict_mem hnear] with x hx
  have hr : ‖x.1.1 - x.1.2‖ ≤ 1 := hx
  rcases (norm_nonneg (x.1.1 - x.1.2)).eq_or_lt with hz | hz
  · have hv : x.1.1 = x.1.2 := sub_eq_zero.mp (norm_eq_zero.mp hz.symm)
    have he : postVel x.1.1 x.1.2 x.2 = x.1.1 := by
      rw [hv]
      simp only [postVel, sub_self, norm_zero, zero_div, zero_smul, add_zero]
      module
    simp [A, he]
  · change W K x * A x ≤ W J x * A x
    apply mul_le_mul_left
    simp only [W, CollisionKernel.B, hK _ hz, hJ _ hz, hang]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hz hr ha) (K.ang_nonneg _))

/-- Angular truncation only depends on the angular part. Proving this by rewriting, rather than
by `rfl` on the concrete replacement kernels, keeps the kernel from comparing their kinetic
exponents. -/
private theorem angularTruncation_ang_congr {J L : CollisionKernel 3} (h : J.ang = L.ang)
    (ε : ℝ) : (J.angularTruncation ε).ang = (L.angularTruncation ε).ang := by
  simp only [CollisionKernel.angularTruncation, h]

/-- The squared test difference on relative speeds at most one. This
is the use of ARMA 2011, Lemma 2.7 in JFA 2012, Proposition 3.13, with
the first-input (L^1) term available for Gaussian absorption. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_near_testDifference_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ε : ℝ, ∀ f h : S,
      (∫⁻ x : Z in near, ENNReal.ofReal
        (|f x.1.2| * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2)
        ∂(K.angularTruncation ε).collisionMeasure) ≤
          D * (eLpNorm f 1 volume + eLpNorm f 2 volume) *
            ‖(BesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
              PDEResLib.BesselPotentialSpace V ℂ s 2)‖ₑ ^ 2 := by
  let a := min γ (-(3 / 2 : ℝ) - s)
  have ha : a ≤ γ := min_le_left _ _
  have ha' : a ≤ -(3 / 2 : ℝ) - s := min_le_right _ _
  have hamin : -3 < a := lt_min hK.neg_three_lt_gamma (by linarith [hK.s_lt_one])
  have hβmin : -(3 / 2 : ℝ) < a + 2 * s := by
    rcases le_total γ (-(3 / 2 : ℝ) - s) with he | he
    · rwa [show a = γ from min_eq_left he]
    · rw [show a = -(3 / 2 : ℝ) - s from min_eq_right he]
      linarith [hK.s_pos]
  let L : CollisionKernel 3 :=
    { K with kin := fun r ↦ |r| ^ γ, kin_nonneg := fun r ↦ Real.rpow_nonneg (abs_nonneg r) _ }
  have hk : Measurable L.kin := continuous_abs.measurable.pow_const _
  have hkin (r : ℝ) (hr : 0 ≤ r) : L.kin r = r ^ γ := by simp [L, abs_of_nonneg hr]
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  let J : CollisionKernel 3 :=
    { K with kin := fun r ↦ |r| ^ a, kin_nonneg := fun r ↦ Real.rpow_nonneg (abs_nonneg r) _ }
  have hj : Measurable J.kin := continuous_abs.measurable.pow_const _
  have hJ (r : ℝ) (hr : 0 ≤ r) : J.kin r = r ^ a := by simp [J, abs_of_nonneg hr]
  have hJt : HasAngularTailBound J s C := ⟨hC.measurable_ang, hC.lintegral_Ioc_le⟩
  have hJf : IsForwardSupported J := hK.forward_supported
  have hLa : Measurable L.ang := hK.measurable_angular
  have hJL : J.ang = L.ang := rfl
  have hKL₀ : K.ang = L.ang := rfl
  have hang (ε : ℝ) : (J.angularTruncation ε).ang = (L.angularTruncation ε).ang :=
    angularTruncation_ang_congr hJL ε
  have hkinL (ε : ℝ) (r : ℝ) (hr : 0 < r) : (L.angularTruncation ε).kin r = r ^ γ :=
    hkin r hr.le
  have hkinJ (ε : ℝ) (r : ℝ) (hr : 0 < r) : (J.angularTruncation ε).kin r = r ^ a :=
    hJ r hr.le
  have hLaTrunc (ε : ℝ) : Measurable (L.angularTruncation ε).ang :=
    L.measurable_angularTruncation_ang hLa ε
  have hKL (ε : ℝ) :
      (K.angularTruncation ε).collisionMeasure = (L.angularTruncation ε).collisionMeasure :=
    collisionMeasure_congr_kin_of_pos
      (fun r hr ↦ (hK.kinetic_power r hr).trans (hkin r hr.le).symm)
      (angularTruncation_ang_congr hKL₀ ε)
  have hkTrunc (ε : ℝ) : Measurable (L.angularTruncation ε).kin := hk
  have hjTrunc (ε : ℝ) : Measurable (J.angularTruncation ε).kin := hj
  clear_value L J
  obtain ⟨D, hD, hbound⟩ := exists_collisionDifferenceEnergyWith_abs_le_sobolev hJt
    hJf hK.s_pos hK.s_lt_one hamin (by linarith [hK.s_pos])
    hβmin (by linarith [hK.s_lt_one]) hJ hj
  refine ⟨D, hD, fun ε f h ↦ ?_⟩
  rw [hKL ε]
  have hLJ := lintegral_local_test_le_power (K := L.angularTruncation ε)
    (J := J.angularTruncation ε) ha (hkinL ε) (hkinJ ε)
    (hkTrunc ε) (hjTrunc ε) (hLaTrunc ε) (hang ε) f h
  have hmono : collisionDifferenceEnergyWith (J.angularTruncation ε) (fun v ↦ |f v|) h ≤
      collisionDifferenceEnergyWith J (fun v ↦ |f v|) h :=
    lintegral_mono' (collisionMeasure_angularTruncation_le J ε) fun _ ↦ le_rfl
  exact hLJ.trans (hmono.trans (hbound f h))

end KineticTheory.Boltzmann
