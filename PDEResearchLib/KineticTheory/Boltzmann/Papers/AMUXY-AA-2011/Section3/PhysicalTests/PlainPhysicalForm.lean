import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.PhysicalCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.VelocityGraphSections
/-! # Compact-test collision pairings on the plain phase graph -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal NNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "P" => PlainCollisionGraph
/-- For a compact smooth test the velocity graph norm of every section is uniformly bounded
almost everywhere. Only the test uses compact support. -/
private theorem exists_enorm_velocitySlice_test_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (φ : smoothCollisionCore) :
    sliceDissipation K φ ≠ ⊤ ∧
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᵐ x ∂(volume : Measure V), ‖velocitySlice K φ x‖ₑ ≤ C := by
  have h := φ.property.1.continuous
  have h₂ := h.memLp_of_hasCompactSupport φ.property.2
    (p := (2 : ℝ≥0∞)) (μ := (volume : Measure Phase))
  obtain ⟨hD, B, hB, hS⟩ := hK.exists_smoothSliceEnergy_le
    (φ.property.1.of_le (by simp)) φ.property.2
  obtain ⟨A, hA, hL⟩ := exists_eLpNorm_phaseSlice_le h φ.property.2
  refine ⟨hD, (A ^ 2 + B) ^ (1 / 2 : ℝ), by finiteness, ?_⟩
  filter_upwards [ae_velocitySliceL2_sq h.measurable h₂ hD,
    ae_velocitySliceDissipation_sq h.measurable h₂ hD] with x hx hdx
  have hNorm : ‖velocitySlice K φ x‖ₑ ^ 2 =
      velocitySliceL2 K φ x ^ 2 + velocitySliceDissipation K φ x ^ 2 := by
    let q : VelocityDissipationSpace K := velocitySlice K φ x
    have hq : ‖q‖ ^ 2 = ‖q.toL2‖ ^ 2 + ‖q.val.snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 q.val
    change ‖q‖ₑ ^ 2 = ‖q.toL2‖ₑ ^ 2 + ‖q.val.snd‖ₑ ^ 2
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hq]
  rw [hx, hdx, ← eLpNorm_two_sq] at hNorm
  have hb := ENNReal.rpow_le_rpow
    (hNorm.trans_le (add_le_add (pow_le_pow_left' (hL x) 2) (hS x)))
    (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hb
private theorem continuous_collisionSliceIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (f : V → E) (hf : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂(volume : Measure V), ‖f x‖ ≤ C)
    (v : Lp E 2 (volume : Measure V)) :
    let F (u w : Lp E 2 (volume : Measure V)) := ∫ x : V, B ![u x, w x, f x]
    Continuous (fun u => F u v) ∧ Continuous (fun u => F v u) := by
  intro F
  let X := Lp E 2 (volume : Measure V)
  let I (u w : X) (x : V) := B ![u x, w x, f x]
  let c := ‖B‖ * C
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) hC
  have hDom (u w : X) : ∀ᵐ x ∂(volume : Measure V), ‖I u w x‖ ≤ c * (‖u x‖ * ‖w x‖) := by
    filter_upwards [hb] with x hx
    have h := B.le_opNorm ![u x, w x, f x]
    rw [Fin.prod_univ_three] at h
    change ‖I u w x‖ ≤ ‖B‖ * (‖u x‖ * ‖w x‖ * ‖f x‖) at h
    exact h.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (norm_nonneg _)).trans_eq (by unfold c; ring))
  have hProd (u w : X) : Integrable (fun x => ‖u x‖ * ‖w x‖) volume :=
    memLp_one_iff_integrable.mp ((Lp.memLp w).norm.mul' (Lp.memLp u).norm)
  have hInt (u w : X) : Integrable (I u w) volume := by
    apply ((hProd u w).const_mul c).mono' _ (hDom u w)
    let J (y : E × E × E) := B ![y.1, y.2.1, y.2.2]
    have hJ : Continuous J := (map_continuous B).comp (continuous_pi fun i => by
      fin_cases i
      exacts [continuous_fst, continuous_snd.fst, continuous_snd.snd])
    exact hJ.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable u).prodMk
      ((Lp.aestronglyMeasurable w).prodMk hf))
  have hBound (u w : X) : ‖F u w‖ ≤ c * (‖u‖ * ‖w‖) := by
    refine (norm_integral_le_of_norm_le ((hProd u w).const_mul c) (hDom u w)).trans ?_
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hc
    have h := norm_integral_le_lintegral_norm (μ := (volume : Measure V)) (fun x => ‖u x‖ * ‖w x‖)
    simp_rw [ofReal_norm, ← eLpNorm_one_eq_lintegral_enorm] at h
    rw [Real.norm_eq_abs] at h
    refine (le_abs_self _).trans (h.trans ?_)
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
    apply ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) (Lp.eLpNorm_ne_top w))
    simpa only [smul_eq_mul, Pi.mul_def, eLpNorm_norm] using
      eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (f := fun x => ‖w x‖)
        (φ := fun x => ‖u x‖) (Lp.aestronglyMeasurable w).norm (Lp.aestronglyMeasurable u).norm
  have hDiff₀ (u w : X) : F (u - w) v = F u v - F w v := by
    change (∫ x, I (u - w) v x) = (∫ x, I u v x) - ∫ x, I w v x
    rw [← integral_sub (hInt u v) (hInt w v)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u w] with x hx
    change B ![(u - w) x, _, _] = B ![u x, _, _] - B ![w x, _, _]
    rw [hx, Pi.sub_apply]
    have he (q : E) : Function.update ![0, v x, f x] 0 q = ![q, v x, f x] := by
      funext j; fin_cases j <;> rfl
    simpa only [he] using B.map_update_sub ![0, v x, f x] 0 (u x) (w x)
  have hDiff₁ (u w : X) : F v (u - w) = F v u - F v w := by
    change (∫ x, I v (u - w) x) = (∫ x, I v u x) - ∫ x, I v w x
    rw [← integral_sub (hInt v u) (hInt v w)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u w] with x hx
    change B ![_, (u - w) x, _] = B ![_, u x, _] - B ![_, w x, _]
    rw [hx, Pi.sub_apply]
    have he (q : E) : Function.update ![v x, 0, f x] 1 q = ![v x, q, f x] := by
      funext j; fin_cases j <;> rfl
    simpa only [he] using B.map_update_sub ![v x, 0, f x] 1 (u x) (w x)
  constructor
  all_goals
    apply (lipschitzWith_iff_dist_le_mul.mpr ?_ :
      LipschitzWith (c.toNNReal * ‖v‖₊) _).continuous
    intro u w
    rw [dist_eq_norm, dist_eq_norm]
  · rw [← hDiff₀, NNReal.coe_mul, Real.coe_toNNReal _ hc, coe_nnnorm]
    exact (hBound (u - w) v).trans_eq (by ring)
  · rw [← hDiff₁, NNReal.coe_mul, Real.coe_toNNReal _ hc, coe_nnnorm]
    exact (hBound v (u - w)).trans_eq (by ring)
/-- Compact smooth tests give separately continuous physical pairings on the phase graph. -/
theorem continuous_plainPhysicalCollision_slot {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (φ : smoothCollisionCore) (v : P K) :
    let F (u w : P K) :=
      spatialCollisionPairing hK hγ u.toEnergy.representative w.toEnergy.representative φ
    Continuous (fun u => F u v) ∧ Continuous (fun u => F v u) := by
  intro F
  obtain ⟨hφD, C, hC, hφ⟩ := exists_enorm_velocitySlice_test_le hK φ
  let B := hK.globalCollisionForm hγ
  let S := plainGraphSections K
  have hEq (u w : P K) : F u w = ∫ x : V, B ![S u x, S w x, velocitySlice K φ x] := by
    apply integral_congr_ae
    filter_upwards [plainGraphSections_ae u, plainGraphSections_ae w] with x hu hw
    change B ![_, _, _] = B ![_, _, _]
    rw [hu, hw]
  have hφ₂ : MemLp (φ : Phase → ℝ) 2 volume :=
    φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2
  have hM := aestronglyMeasurable_phaseVelocitySlice φ.property.1.continuous.measurable hφ₂ hφD
  have hb := hφ.mono fun x hx => by simpa only [toReal_enorm] using ENNReal.toReal_mono hC hx
  obtain ⟨h₁, h₂⟩ := continuous_collisionSliceIntegral B _ hM ENNReal.toReal_nonneg hb (S v)
  exact ⟨(h₁.comp S.continuous).congr (fun u => (hEq u v).symm),
    (h₂.comp S.continuous).congr (fun u => (hEq v u).symm)⟩
end KineticTheory.Boltzmann.AMUXY.AA
