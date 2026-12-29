import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.AngularTailEnergy
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.LocalizedCarlemanEnergy

/-!
# Regularization of the first collision energy

AMUXY JFA (2012), Proposition 2.10. The angular split uses a positive
cutoff inside the interval of pointwise comparability. Above the cutoff,
only finite angular mass is used.
-/

open MeasureTheory Set Metric Filter PDEResLib
open scoped ENNReal NNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann

open NonCutoff

variable {d : ℕ}

/-- The complementary angular restriction to `CollisionKernel.angularTruncation`. -/
def CollisionKernel.angularRestrictLE (K : CollisionKernel d) (ε : ℝ) : CollisionKernel d where
  kin := K.kin
  ang t := if Real.arccos t ≤ ε then K.ang t else 0
  kin_nonneg := K.kin_nonneg
  ang_nonneg t := by split_ifs; exacts [K.ang_nonneg _, le_rfl]

/-- If `K.ang` is measurable, then `(K.angularRestrictLE ε).ang` is measurable. -/
theorem CollisionKernel.measurable_angularRestrictLE_ang (K : CollisionKernel d)
    (hb : Measurable K.ang) (ε : ℝ) : Measurable (K.angularRestrictLE ε).ang :=
  Measurable.ite (measurableSet_le Real.continuous_arccos.measurable measurable_const)
    hb measurable_const

/-- A positive angular truncation with finite angular mass has an angular
tail bound of order zero. -/
theorem exists_hasAngularTailBound_zero_angularTruncation (K : CollisionKernel d)
    (hb : Measurable K.ang) {ε : ℝ}
    (h : (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))) ≠ ⊤) :
    ∃ C : ℝ≥0, HasAngularTailBound (K.angularTruncation ε) 0 C := by
  let G (θ : ℝ) := ENNReal.ofReal (Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
  let C := ∫⁻ θ in Ioc ε Real.pi, G θ
  refine ⟨C.toNNReal, K.measurable_angularTruncation_ang hb ε, fun x hx ↦ ?_⟩
  simp only [mul_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
  rw [ENNReal.coe_toNNReal (show C ≠ ⊤ from h)]
  calc
    _ = ∫⁻ θ in Ioc x Real.pi, (Ioc ε Real.pi).indicator G θ := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro θ hθ
      have hh : Real.arccos (Real.cos θ) = θ := Real.arccos_cos (hx.1.trans hθ.1).le hθ.2
      by_cases hh' : ε < θ
      · simp [CollisionKernel.angularTruncation, angularTruncation, hh, hh',
          indicator_of_mem (show θ ∈ Ioc ε Real.pi from ⟨hh', hθ.2⟩), G]
      · simp [CollisionKernel.angularTruncation, angularTruncation, hh, hh']
    _ ≤ ∫⁻ θ : ℝ, (Ioc ε Real.pi).indicator G θ := setLIntegral_le_lintegral _ _
    _ = C := lintegral_indicator measurableSet_Ioc _

/-- The first collision energy splits exactly across the angular cutoff. -/
theorem collisionDifferenceEnergyWith_eq_add_angularRestrictLE_angularTruncation
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    (ε : ℝ) (m g : Vel d → ℝ) :
    collisionDifferenceEnergyWith K m g =
      collisionDifferenceEnergyWith (K.angularRestrictLE ε) m g +
        collisionDifferenceEnergyWith (K.angularTruncation ε) m g := by
  let X := (Vel d × Vel d) × sphere (0 : Vel d) 1
  let P : Measure X := ((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)
  let W (J : CollisionKernel d) (x : X) := ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)
  have hw : Measurable (W (K.angularRestrictLE ε)) :=
    ((K.angularRestrictLE ε).measurable_B_comp hk
      (K.measurable_angularRestrictLE_ang hb ε) (by fun_prop) (by fun_prop)).ennreal_ofReal
  have he : W K = W (K.angularRestrictLE ε) + W (K.angularTruncation ε) := by
    funext x
    dsimp [W, CollisionKernel.B, CollisionKernel.angularRestrictLE,
      CollisionKernel.angularTruncation, angularTruncation]
    by_cases hθ : Real.arccos (inner ℝ (x.1.1 - x.1.2) (x.2 : Vel d) /
        ‖x.1.1 - x.1.2‖) ≤ ε
    · simp only [ite_eq_left hθ, ite_eq_right (not_lt.mpr hθ), mul_zero,
        ENNReal.ofReal_zero, add_zero]
    · simp only [ite_eq_right hθ, ite_eq_left (lt_of_not_ge hθ), mul_zero,
        ENNReal.ofReal_zero, zero_add]
  unfold collisionDifferenceEnergyWith
  have hmeasure : K.collisionMeasure =
      (K.angularRestrictLE ε).collisionMeasure + (K.angularTruncation ε).collisionMeasure := by
    change P.withDensity (W K) =
      P.withDensity (W (K.angularRestrictLE ε)) + P.withDensity (W (K.angularTruncation ε))
    rw [he, withDensity_add_left hw]
  rw [hmeasure, lintegral_add_measure]

/-- The first collision energy splits exactly across the angular cutoff. -/
theorem collisionDifferenceEnergy_eq_add_angularRestrictLE_angularTruncation
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    (ε : ℝ) (g : Vel d → ℝ) :
    collisionDifferenceEnergy K g =
      collisionDifferenceEnergy (K.angularRestrictLE ε) g +
        collisionDifferenceEnergy (K.angularTruncation ε) g := by
  simpa only [collisionDifferenceEnergyWith_stdMaxwellian] using
    collisionDifferenceEnergyWith_eq_add_angularRestrictLE_angularTruncation
      K hk hb ε (stdMaxwellian d) g

/-- Comparison of first collision energies whose radial powers have the same total
order, including the test-side profile in AMUXY JFA (2012), equation (3.3). -/
theorem exists_collisionDifferenceEnergyWith_gaussian_add_weighted_comparable_of_local_bounds
    (K R : CollisionKernel 3) {ρ : ℝ} (hρ : 0 < ρ) {s a b a' b' ε c C : ℝ}
    (hs : 0 < s) (ha : -3 < a) (ha' : -3 < a') (htotal : -3 < a + b)
    (heq : a + b = a' + b') (hε : ε ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hk : Measurable K.kin) (hkR : Measurable R.kin)
    (hb : Measurable K.ang) (hfwd : IsForwardSupported K) (hAng : R.ang = K.ang)
    (hkin : ∀ r > 0, K.kin r = r ^ a * bracket r ^ b)
    (hkin' : ∀ r > 0, R.kin r = r ^ a' * bracket r ^ b')
    (hang : ∀ θ ∈ Ioc 0 ε, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (htail : (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g →
      let W := ∫⁻ v : Vel 3, ENNReal.ofReal (bracket v ^ (a + b + 2 * s) * g v ^ 2)
      collisionDifferenceEnergyWith K (collisionGaussian 3 ρ) g + W ≤
        D * (collisionDifferenceEnergyWith R (collisionGaussian 3 ρ) g + W) ∧
      collisionDifferenceEnergyWith R (collisionGaussian 3 ρ) g + W ≤
        D * (collisionDifferenceEnergyWith K (collisionGaussian 3 ρ) g + W) := by
  let m := collisionGaussian 3 ρ
  let G := K.angularRestrictLE ε
  let T := K.angularTruncation ε
  let G' := R.angularRestrictLE ε
  let T' := R.angularTruncation ε
  have hAngG : G'.ang = G.ang := by simp only [G', G, CollisionKernel.angularRestrictLE, hAng]
  have hAngT : T'.ang = T.ang := by simp only [T', T, CollisionKernel.angularTruncation, hAng]
  have hbR : Measurable R.ang := hAng.symm ▸ hb
  have hG : ∀ θ ∈ Ioc 0 ε, c * θ ^ (-2 - 2 * s) ≤ G.ang (Real.cos θ) ∧
      G.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s) := by
    intro θ hθ
    have hθπ : θ ≤ Real.pi := by linarith [hθ.2, hε.2, Real.pi_pos]
    simpa only [G, CollisionKernel.angularRestrictLE, Real.arccos_cos hθ.1.le hθπ,
      ite_eq_left hθ.2] using hang θ hθ
  have hG₀ : ∀ θ ∈ Ioc ε Real.pi, G.ang (Real.cos θ) = 0 := by
    intro θ hθ
    simp only [G, CollisionKernel.angularRestrictLE,
      Real.arccos_cos (hε.1.trans hθ.1).le hθ.2, ite_eq_right (not_le.mpr hθ.1)]
  obtain ⟨L, hL, hlocal⟩ :=
    exists_collisionDifferenceEnergyWith_gaussian_add_weighted_comparable_localized
      G G' hρ hs hε hc hC ha ha' htotal heq hk hkR
      (K.measurable_angularRestrictLE_ang hb ε) hkin hkin' hAngG hG hG₀
  obtain ⟨B, hB⟩ := exists_hasAngularTailBound_zero_angularTruncation K hb
    (ε := ε) (by simpa only [Nat.reduceSub, pow_one] using htail)
  have hB' : HasAngularTailBound T' 0 B := by
    have hmeas : Measurable T'.ang := hAngT.symm ▸ hB.measurable_ang
    exact ⟨hmeas, by simpa only [hAngT] using hB.lintegral_Ioc_le⟩
  have hT₀ : T.ang 1 = 0 := by
    simp [T, CollisionKernel.angularTruncation, angularTruncation, hε.1.not_gt]
  obtain ⟨M, hM, hMle⟩ := exists_collisionDifferenceEnergyWith_gaussian_le_of_finiteAngularMass
    (by decide : 2 ≤ 3) hB (hfwd.angularTruncation ε) hT₀ hk hρ (by norm_num; exact ha) hkin
  have hfwdR : IsForwardSupported R := by
    intro θ hθ
    rw [hAng]
    exact hfwd θ hθ
  obtain ⟨N, hN, hNle⟩ := exists_collisionDifferenceEnergyWith_gaussian_le_of_finiteAngularMass
    (by decide : 2 ≤ 3) hB' (hfwdR.angularTruncation ε) (hAngT.symm ▸ hT₀) hkR hρ
    (by norm_num; exact ha') hkin'
  refine ⟨L + M + N, ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hL, hM⟩, hN⟩,
    fun g hg ↦ ?_⟩
  let Wγ := ∫⁻ v : Vel 3, ENNReal.ofReal (bracket v ^ (a + b) * g v ^ 2)
  have hW : Wγ ≤ (∫⁻ v : Vel 3, ENNReal.ofReal (bracket v ^ (a + b + 2 * s) * g v ^ 2)) := by
    apply lintegral_mono
    intro v
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bracket_rpow_mono (by linarith)) (sq_nonneg _))
  let U := ∫⁻ v : Vel 3, ENNReal.ofReal (bracket v ^ (a + b + 2 * s) * g v ^ 2)
  have hM' : collisionDifferenceEnergyWith T m g ≤ M * U :=
    (hMle g hg).trans (mul_le_mul_right hW M)
  have hN' : collisionDifferenceEnergyWith T' m g ≤ N * U :=
    (by simpa only [← heq] using hNle g hg : _ ≤ N * Wγ).trans (mul_le_mul_right hW N)
  have hs₁ : collisionDifferenceEnergyWith K m g =
      collisionDifferenceEnergyWith G m g + collisionDifferenceEnergyWith T m g :=
    collisionDifferenceEnergyWith_eq_add_angularRestrictLE_angularTruncation K hk hb ε m g
  have hs₂ : collisionDifferenceEnergyWith R m g =
      collisionDifferenceEnergyWith G' m g +
        collisionDifferenceEnergyWith T' m g :=
    collisionDifferenceEnergyWith_eq_add_angularRestrictLE_angularTruncation R hkR hbR ε m g
  have hchain {J J' A A' B' M' : ℝ≥0∞} (hJ : J = A + B') (hJ' : A' ≤ J')
      (hlocal : A + U ≤ L * (A' + U)) (hB' : B' ≤ M' * U) :
      J + U ≤ (L + M') * (J' + U) := by
    rw [hJ, add_right_comm A, add_mul]
    exact add_le_add
      (hlocal.trans (mul_le_mul_right (add_le_add_left hJ' U) L))
      (hB'.trans (mul_le_mul_right le_add_self M'))
  have h₁ := hchain hs₁ (hs₂.symm ▸ (le_self_add : collisionDifferenceEnergyWith
    G' m g ≤ _)) (hlocal g hg).1 hM'
  have h₂ := hchain hs₂ (hs₁.symm ▸ (le_self_add : collisionDifferenceEnergyWith G m g ≤ _))
    (hlocal g hg).2 hN'
  exact ⟨h₁.trans (mul_le_mul_left le_self_add _),
    h₂.trans (mul_le_mul_left (by rw [add_right_comm L]; exact le_self_add) _)⟩

/-- Comparison of first collision energies whose radial powers have the same total
order, including the test-side profile in AMUXY JFA (2012), equation (3.3). -/
theorem exists_collisionDifferenceEnergy_add_weighted_comparable_of_local_bounds
    (K R : CollisionKernel 3) {s a b a' b' ε c C : ℝ}
    (hs : 0 < s) (ha : -3 < a) (ha' : -3 < a') (htotal : -3 < a + b)
    (heq : a + b = a' + b') (hε : ε ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hk : Measurable K.kin) (hkR : Measurable R.kin)
    (hb : Measurable K.ang) (hfwd : IsForwardSupported K) (hAng : R.ang = K.ang)
    (hkin : ∀ r > 0, K.kin r = r ^ a * bracket r ^ b)
    (hkin' : ∀ r > 0, R.kin r = r ^ a' * bracket r ^ b')
    (hang : ∀ θ ∈ Ioc 0 ε, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (htail : (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g →
      let W := ∫⁻ v : Vel 3, ENNReal.ofReal (bracket v ^ (a + b + 2 * s) * g v ^ 2)
      collisionDifferenceEnergy K g + W ≤ D * (collisionDifferenceEnergy R g + W) ∧
      collisionDifferenceEnergy R g + W ≤ D * (collisionDifferenceEnergy K g + W) := by
  simpa only [collisionGaussian_half, collisionDifferenceEnergyWith_stdMaxwellian] using
    exists_collisionDifferenceEnergyWith_gaussian_add_weighted_comparable_of_local_bounds
      K R (ρ := 1 / 2) (by norm_num) hs ha ha' htotal heq hε hc hC hk hkR hb hfwd hAng
      hkin hkin' hang htail

/-- AMUXY JFA (2012), Proposition 2.10, with explicit local angular bounds
and finite mass on their complement. The comparison is uniform over
measurable inputs and holds for extended nonnegative energies. -/
theorem exists_collisionDifferenceEnergy_add_weighted_regularized_comparable_of_local_bounds
    (K : CollisionKernel 3) {s γ ε c C : ℝ} (hs : 0 < s) (hγ : -3 < γ)
    (hε : ε ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hk : Measurable K.kin) (hb : Measurable K.ang) (hfwd : IsForwardSupported K)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 ε, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (htail : (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g →
      let W := ∫⁻ v : Vel 3, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)
      collisionDifferenceEnergy K g + W ≤
        D * (collisionDifferenceEnergy (K.regularizedPower γ) g + W) ∧
      collisionDifferenceEnergy (K.regularizedPower γ) g + W ≤
        D * (collisionDifferenceEnergy K g + W) := by
  have hkR : Measurable (K.regularizedPower γ).kin := by
    change Measurable fun r : ℝ ↦ (1 + r ^ 2) ^ (γ / 2)
    fun_prop
  have hkin₀ (r : ℝ) (hr : 0 < r) : K.kin r = r ^ γ * bracket r ^ (0 : ℝ) := by
    simpa only [Real.rpow_zero, mul_one] using hkin r hr
  have hkin₁ (r : ℝ) (_ : 0 < r) : (K.regularizedPower γ).kin r =
      r ^ (0 : ℝ) * bracket r ^ γ := by
    change (1 + r ^ 2) ^ (γ / 2) = _
    rw [Real.rpow_zero, one_mul, bracket_rpow_eq, Real.norm_eq_abs, sq_abs]
  simpa only [add_zero] using
    exists_collisionDifferenceEnergy_add_weighted_comparable_of_local_bounds
      K (K.regularizedPower γ) hs hγ (by norm_num) (by simpa only [add_zero] using hγ)
      (by ring) hε hc hC hk hkR hb hfwd rfl hkin₀ hkin₁ hang htail

/-- The kernel with the original angular factor and kinetic factor $|r|^γ$ away from zero,
retaining the original value at zero. -/
private def kineticPowerAwayFromZero (K : CollisionKernel d) (γ : ℝ) : CollisionKernel d where
  kin r := if r = 0 then K.kin 0 else |r| ^ γ
  ang := K.ang
  kin_nonneg r := by
    split_ifs
    · exact K.kin_nonneg _
    · exact Real.rpow_nonneg (abs_nonneg _) _
  ang_nonneg := K.ang_nonneg

/-- `(kineticPowerAwayFromZero K γ).kin` is measurable. -/
private theorem measurable_kineticPowerAwayFromZero (K : CollisionKernel d) (γ : ℝ) :
    Measurable (kineticPowerAwayFromZero K γ).kin :=
  Measurable.ite (measurableSet_singleton _) measurable_const
    (continuous_abs.measurable.pow_const _)

/-- If `0 < r`, then `(kineticPowerAwayFromZero K γ).kin r` equals `r ^ γ`. -/
private theorem kineticPowerAwayFromZero_eq (K : CollisionKernel d) (γ : ℝ) {r : ℝ}
    (hr : 0 < r) : (kineticPowerAwayFromZero K γ).kin r = r ^ γ := by
  simp [kineticPowerAwayFromZero, hr.ne', abs_of_pos hr]

/-- If `∀ r > 0, K.kin r = r ^ γ`, then `(kineticPowerAwayFromZero K γ).collisionMeasure` equals
`K.collisionMeasure`. -/
private theorem collisionMeasure_kineticPowerAwayFromZero (K : CollisionKernel d) (γ : ℝ)
    (hkin : ∀ r > 0, K.kin r = r ^ γ) :
    (kineticPowerAwayFromZero K γ).collisionMeasure = K.collisionMeasure := by
  have he (r : ℝ) (hr : 0 ≤ r) : (kineticPowerAwayFromZero K γ).kin r = K.kin r := by
    rcases hr.eq_or_lt with h | h
    · simp [kineticPowerAwayFromZero, ← h]
    · exact (kineticPowerAwayFromZero_eq K γ h).trans (hkin r h).symm
  unfold CollisionKernel.collisionMeasure
  congr 1
  funext x
  simp only [CollisionKernel.B]
  rw [he _ (norm_nonneg _)]
  rfl

/-- AMUXY JFA (2012), Proposition 2.10. The asymptotic in (1.2)
supplies the local lower and upper bounds. Outside that neighborhood
the angular kernel is only required to be integrable. The radial
identity is needed at positive relative speeds. -/
theorem exists_collisionDifferenceEnergy_add_weighted_regularized_comparable
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hγ : -3 < γ)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K)
    (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g →
      let W := ∫⁻ v : Vel 3, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)
      collisionDifferenceEnergy K g + W ≤
        D * (collisionDifferenceEnergy (K.regularizedPower γ) g + W) ∧
      collisionDifferenceEnergy (K.regularizedPower γ) g + W ≤
        D * (collisionDifferenceEnergy K g + W) := by
  obtain ⟨ε, hε, c, C, hc, hC, hang⟩ := exists_angular_power_bounds_of_tendsto K s b₀ hb₀ hasymp
  let K₀ := kineticPowerAwayFromZero K γ
  have hmeasure := collisionMeasure_kineticPowerAwayFromZero K γ hkin
  have hE (g : Vel 3 → ℝ) : collisionDifferenceEnergy K₀ g = collisionDifferenceEnergy K g := by
    unfold collisionDifferenceEnergy collisionDifferenceEnergyOn
    rw [hmeasure]
  have hR : K₀.regularizedPower γ = K.regularizedPower γ := rfl
  obtain ⟨D, hD, h⟩ :=
    exists_collisionDifferenceEnergy_add_weighted_regularized_comparable_of_local_bounds
      K₀ hs hγ hε hc hC (measurable_kineticPowerAwayFromZero K γ) hb hfwd
      (fun _ hr ↦ kineticPowerAwayFromZero_eq K γ hr) hang (hmass ε hε.1)
  exact ⟨D, hD, fun g hg ↦ by simpa only [hE, hR] using h g hg⟩

/-- The test-side kinetic factor in AMUXY JFA (2012), equation (3.3).
For positive relative speeds this is `r ^ (2 * γ) / ⟨r⟩ ^ γ`. -/
def CollisionKernel.redistributedTestPower (K : CollisionKernel d) (γ : ℝ) :
    CollisionKernel d where
  kin r := |r| ^ (2 * γ) * bracket r ^ (-γ)
  ang := K.ang
  kin_nonneg r := mul_nonneg (Real.rpow_nonneg (abs_nonneg r) _) (bracket_rpow_nonneg _ _)
  ang_nonneg := K.ang_nonneg

/-- The first difference energy with the test-side kinetic factor in (3.3)
is controlled, up to the weighted squared L² term, by the original energy
with the standard Maxwellian. The test-side local integrability condition
is `2 * γ > -3`, as in the proof of Proposition 3.4. -/
theorem exists_redistributedTestPower_collisionDifferenceEnergy_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hγ : -3 < 2 * γ)
    (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ ↦ θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g →
      collisionDifferenceEnergy (K.redistributedTestPower γ) g ≤
        D * (collisionDifferenceEnergy K g +
          ∫⁻ v : Vel 3, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) := by
  obtain ⟨ε, hε, c, C, hc, hC, hang⟩ := exists_angular_power_bounds_of_tendsto K s b₀ hb₀ hasymp
  let R := K.redistributedTestPower γ
  let P := kineticPowerAwayFromZero K γ
  have hm := collisionMeasure_kineticPowerAwayFromZero K γ hkin
  have hkR : Measurable R.kin := by
    change Measurable fun r : ℝ ↦ |r| ^ (2 * γ) * bracket r ^ (-γ)
    exact (continuous_abs.measurable.pow_const _).mul (continuous_bracket_rpow _).measurable
  obtain ⟨D, hD, h⟩ := exists_collisionDifferenceEnergy_add_weighted_comparable_of_local_bounds
    (a := γ) (b := 0) (a' := 2 * γ) (b' := -γ) P R hs (by linarith) hγ
    (by linarith) (by ring) hε hc hC (measurable_kineticPowerAwayFromZero K γ) hkR hb hfwd rfl
    (fun r hr ↦ by simpa only [Real.rpow_zero, mul_one] using kineticPowerAwayFromZero_eq K γ hr)
    (fun r hr ↦ by simp [R, CollisionKernel.redistributedTestPower, abs_of_pos hr])
    hang (hmass ε hε.1)
  refine ⟨D, hD, fun g hg ↦ ?_⟩
  have hh := (h g hg).2
  have he : collisionDifferenceEnergy P g = collisionDifferenceEnergy K g := by
    unfold collisionDifferenceEnergy collisionDifferenceEnergyOn
    rw [hm]
  rw [add_zero, he] at hh
  exact le_self_add.trans hh

end KineticTheory.Boltzmann
