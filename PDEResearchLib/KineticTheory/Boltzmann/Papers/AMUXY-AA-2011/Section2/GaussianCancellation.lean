import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section2.MomentIntegrals
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
/-! # The angular cancellation term in AA Proposition 2.4 -/
open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal SchwartzMap Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open NonCutoff
local notation "V" => Vel 3
local notation "N" => fun (p : ℝ) (f : V → ℝ) =>
  eLpNorm (fun v => bracket v ^ p * f v) 2 volume
/-- Split the polynomial test weight equally between the two inputs. -/
private theorem lintegral_weighted_product_le (β : ℝ) {g u : V → ℝ}
    (hg : Measurable g) (hu : Measurable u) :
    (∫⁻ v, ENNReal.ofReal (bracket v ^ β * |g v| * |u v|)) ≤
      N (β / 2) g * N (β / 2) u := by
  let G (v : V) := bracket v ^ (β / 2) * g v
  let U (v : V) := bracket v ^ (β / 2) * u v
  have hG : Measurable G := (continuous_bracket_rpow _).measurable.mul hg
  have hU : Measurable U := (continuous_bracket_rpow _).measurable.mul hu
  have he : (∫⁻ v, ENNReal.ofReal (bracket v ^ β * |g v| * |u v|)) =
      eLpNorm (G • U) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    apply lintegral_congr
    intro v
    rw [← ofReal_norm]
    change ENNReal.ofReal (bracket v ^ β * |g v| * |u v|) = ENNReal.ofReal ‖G v * U v‖
    simp only [G, U, norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _), Real.norm_eq_abs]
    rw [mul_mul_mul_comm, ← Real.rpow_add (bracket_pos _), show β / 2 + β / 2 = β by ring,
      mul_assoc]
  rw [he]
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hU.aestronglyMeasurable
    hG.aestronglyMeasurable
/-- The joint cancellation moment is bounded by the separated velocity
norms of Proposition 2.4. -/
private theorem exists_jointCancellationMoment_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {C : ℝ≥0}
    (hC : HasAngularTailBound K s C) (η : ℝ) (hη : 3 / 2 < η) :
    let β := γ + 2 * s
    let W (z : V) := (1 + ‖z‖⁻¹) * remainderWeight K z
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {f g u : V → ℝ}, Measurable f → Measurable g → Measurable u →
      (∫⁻ p : V × V, ENNReal.ofReal (W (p.1 - p.2) * |f p.1| * |g p.2| * |u p.2|)) ≤
        B * N (β + η) f * (N (β / 2) g * N (β / 2) u) := by
  intro β W
  have hβ : 0 < β := hhard
  let D : ℝ := 2 * C * angularMomentConst 3 s
  have hD : 0 ≤ D := mul_nonneg (by positivity) (angularMomentConst_nonneg hK.s_lt_one)
  obtain ⟨A, hA, hMom⟩ := exists_radialMoment_le β η hβ.le hη
  let B := ENNReal.ofReal D * A
  refine ⟨B, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA, fun {f g u} hf hg hu => ?_⟩
  let ψ (z : V) := localInverseSpeed z + bracket z ^ β
  have hψ : Measurable ψ := measurable_localInverseSpeed.add (continuous_bracket_rpow _).measurable
  have hψ₀ (z : V) : 0 ≤ ψ z :=
    add_nonneg (localInverseSpeed_nonneg _) (bracket_rpow_nonneg _ _)
  have hsymm (v w : V) : ψ (v - w) = ψ (w - v) := by
    have he : ‖v - w‖ = ‖w - v‖ := norm_sub_rev _ _
    simp only [ψ, localInverseSpeed, indicator, mem_closedBall_zero_iff, he, bracket_sub_comm v w]
  let F (p : V × V) := ENNReal.ofReal ((ψ (p.2 - p.1) * |f p.1|) * (D * |g p.2| * |u p.2|))
  have hF : Measurable F := by
    unfold F
    fun_prop
  refine (lintegral_mono (g := F) fun p => ?_).trans ?_
  · rw [show F p = ENNReal.ofReal ((D * ψ (p.1 - p.2)) * |f p.1| * |g p.2| * |u p.2|) by
      dsimp only [F]
      rw [hsymm p.2 p.1]
      congr 1
      ring]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hard_remainderWeight_le hK hC hhard (p.1 - p.2))
        (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _))
  · change (∫⁻ p, F p ∂(volume : Measure V).prod volume) ≤ _
    rw [lintegral_prod_symm' _ hF]
    have he (v w : V) :
        F (v, w) = ENNReal.ofReal (ψ (w - v) * |f v|) *
          ENNReal.ofReal (D * |g w| * |u w|) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (hψ₀ _) (abs_nonneg _))]
    have hP (w : V) :
        (∫⁻ v, F (v, w)) ≤ (B * N (β + η) f) *
          ENNReal.ofReal (bracket w ^ β * |g w| * |u w|) := by
      simp_rw [he]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_left (hMom hf w) _).trans_eq ?_
      unfold B
      rw [ENNReal.ofReal_mul (mul_nonneg hD (abs_nonneg _)),
        ENNReal.ofReal_mul hD, ENNReal.ofReal_mul (mul_nonneg (bracket_rpow_nonneg _ _)
          (abs_nonneg _)), ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
      ring
    refine (lintegral_mono hP).trans ?_
    have hM : Measurable (fun w : V =>
        ENNReal.ofReal (bracket w ^ β * |g w| * |u w|)) :=
      (((continuous_bracket_rpow _).measurable.mul (continuous_abs.measurable.comp hg)).mul
        (continuous_abs.measurable.comp hu)).ennreal_ofReal
    rw [lintegral_const_mul _ hM]
    exact mul_le_mul_right (lintegral_weighted_product_le β hg hu) _
/-- Bounding the collision operator against a fixed Schwartz test bounds
the signed angular cancellation of the Gaussian correction. -/
theorem exists_cancellationPairing_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hk : Measurable K.kin)
    (η : ℝ) (hη : 3 / 2 < η) (q : 𝓢(V, ℂ)) :
    let β := γ + 2 * s
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {f g u : V → ℝ}, Measurable f → Measurable g → Measurable u →
      N (β + η) f ≠ ⊤ → N (β / 2) g ≠ ⊤ → N (β / 2) u ≠ ⊤ →
      ‖weakCollision K (g * u) f q‖ₑ ≤ B * N (β + η) f * (N (β / 2) g * N (β / 2) u) := by
  intro β
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  obtain ⟨A, hA, hMoment⟩ := exists_jointCancellationMoment_le hK hhard hC η hη
  let D := SchwartzMap.fderivCLM ℝ V ℂ q
  let D₂ := SchwartzMap.fderivCLM ℝ V (V →L[ℝ] ℂ) D
  let L : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 D₂, apply_nonneg _ _⟩
  let M := max (max (L : ℝ) (2 * SchwartzMap.seminorm ℝ 0 0 q))
    (SchwartzMap.seminorm ℝ 0 0 D)
  have hL : LipschitzWith L (fderiv ℝ q) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) D.differentiable ?_
    intro v
    change ‖D₂ v‖₊ ≤ L
    exact_mod_cast (SchwartzMap.norm_le_seminorm ℝ D₂ v)
  have hM : 0 ≤ M := L.coe_nonneg.trans ((le_max_left (L : ℝ) _).trans (le_max_left _ _))
  refine ⟨ENNReal.ofReal M * A, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA, ?_⟩
  intro f g u hf hg hu hfN hgN huN
  let W (z : V) := (1 + ‖z‖⁻¹) * remainderWeight K z
  let F (p : V × V) := (g p.2 * u p.2) * f p.1 * W (p.1 - p.2)
  have hW : Measurable W :=
    (measurable_const.add measurable_norm.inv).mul
      (measurable_remainderWeight K hk hK.measurable_angular)
  have hW₀ (z : V) : 0 ≤ W z :=
    mul_nonneg (by positivity) (remainderWeight_nonneg K z)
  have hF : Measurable F := by unfold F; fun_prop
  have he (p : V × V) :
      ‖F p‖ₑ = ENNReal.ofReal (W (p.1 - p.2) * |f p.1| * |g p.2| * |u p.2|) := by
    rw [← ofReal_norm]
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hW₀ _)]
    simp only [Real.norm_eq_abs]
    congr 1
    ring
  have hb : (∫⁻ p : V × V, ‖F p‖ₑ) ≤
      A * N (β + η) f * (N (β / 2) g * N (β / 2) u) := by
    simp_rw [he]
    exact hMoment hf hg hu
  have hI : Integrable F := ⟨hF.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr
    (hb.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hA.lt_top hfN.lt_top)
      (ENNReal.mul_lt_top hgN.lt_top huN.lt_top)))⟩
  rw [weakCollision_eq_signedWeakCollision K]
  have he' (p : V × V) : (g * u) p.2 * f p.1 * (K.kin ‖p.1 - p.2‖ *
      ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2))) = F p := by
    simp only [F, W, Pi.mul_apply]
    rw [remainderWeight_eq_kin_mul K]
    ring
  have hI' : Integrable (fun p : V × V => (g * u) p.2 * f p.1 * (K.kin ‖p.1 - p.2‖ *
      ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K.angularKernel (p.1 - p.2)))) := by
    simp_rw [he']
    exact hI
  have hbound := norm_signedWeakCollision_le (hC.hasFiniteMomentumTransfer (by decide) hK.s_lt_one)
    hk (hg.mul hu).aemeasurable hf.aemeasurable q.differentiable
    (SchwartzMap.norm_le_seminorm ℝ q) (SchwartzMap.norm_le_seminorm ℝ D) hL hI'
  simp_rw [he'] at hbound
  have h := ENNReal.ofReal_le_ofReal hbound
  rw [ofReal_norm, ENNReal.ofReal_mul hM, integral_norm_eq_lintegral_enorm hF.aestronglyMeasurable,
    ENNReal.ofReal_toReal hI.hasFiniteIntegral.ne] at h
  exact h.trans ((mul_le_mul_right hb _).trans_eq (by ring))
end KineticTheory.Boltzmann.AMUXY.AA
