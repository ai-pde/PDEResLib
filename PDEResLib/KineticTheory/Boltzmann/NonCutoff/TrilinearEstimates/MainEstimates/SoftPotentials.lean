import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.MainEstimates.WeightedCollision
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLaplacianSchwartz

/-!
# Unweighted trilinear estimates below the He threshold
-/

open Filter MeasureTheory PDEResLib Besov.Cutoff
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The input exponents admit a positive output regularity and an intermediate rate satisfying the
interpolation inequalities. -/
private theorem exists_small_output_rate {s γ a : ℝ}
    (hs₀ : 0 < s) (hs : s < 1) (hβ₀ : -(3 / 2 : ℝ) < γ + 2 * s)
    (ha : 2 * s - 1 ≤ a) :
    ∃ t R : ℝ, s ≤ t ∧ 0 < t ∧ t < 1 ∧ R ≤ γ + 2 * t + 3 / 2 ∧
      R < 1 ∧ 0 < R + a ∧ 2 * t - R ≤ 2 * s := by
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  by_cases hh : 1 / 2 ≤ s
  · refine ⟨s, r, le_rfl, hs₀, hs, min_le_left _ _,
      (min_le_right _ _).trans_lt (by norm_num), ?_, by linarith⟩
    linarith
  · let q := min (γ + 5 / 2) 1
    let R := ((1 - 2 * s) + q) / 2
    have hq : 1 - 2 * s < q := lt_min (by linarith) (by linarith)
    have hq₁ : q ≤ 1 := min_le_right _ _
    have hqγ : q ≤ γ + 5 / 2 := min_le_left _ _
    refine ⟨1 / 2, R, le_of_lt (lt_of_not_ge hh), by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only [R]; linarith

/-- The unweighted soft-potential estimate, including the negative second-input
orders of AMUXY (2011), Proposition 2.9. A signed kinetic partition yields the
bound with no regularity loss when the weight commutator vanishes. -/
theorem HasAngularTailBound.exists_enorm_weakCollision_soft_unweighted_le
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ)
    (hβ₀ : -(3 / 2 : ℝ) < γ + 2 * s) (hβ : γ + 2 * s < 0)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hb : 0 ≤ b) (hab : a + b = 2 * s)
    (ha : 2 * s - 1 ≤ a)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g H T : 𝓢(Vel 3, ℂ),
      (∀ v, (g v).im = 0) → (∀ v, (H v).im = 0) → (∀ v, (T v).im = 0) →
      ‖weakCollision K (fun v ↦ (g v).re) (fun v ↦ (H v).re) T‖ₑ ≤
        B * (eLpNorm g 1 volume + eLpNorm g 2 volume) *
        (‖(BesselPotentialSpace.ofSchwartz H :
          PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ *
          ‖(BesselPotentialSpace.ofSchwartz T :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ) := by
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  obtain ⟨t, R, hst, ht₀, ht, hRb, hR, hRa, horder⟩ := exists_small_output_rate hs₀ hs hβ₀ ha
  obtain ⟨B₀, hB₀, φ₀, hφ₀, hrep₀, hlow⟩ :=
    h.exists_enorm_signedWeakCollision_low_kineticPower_le_of_rates
      hfwd hs₀ hs hγ hβ₀ le_rfl hr (h.of_order_le hst) ht₀ ht
      (by linarith) hRb hR hRa horder hb hab χ hχ hρ
  obtain ⟨B₁, hB₁, hhigh⟩ :=
    h.exists_enorm_signedWeakCollision_high_kineticPower_le_of_integrable_power
      hfwd hs₀ hs hγ hβ₀ hab χ hχ hρ
  obtain ⟨D, hD, hsum⟩ := exists_sum_range_weight_le (γ + 2 * s) 1 one_pos
  have hS (n : ℕ) : ∑ k ∈ Finset.range n, weight (γ + 2 * s) k ≤ D := by
    refine (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ n))).trans ?_
    simpa only [ite_eq_right hβ.not_gt, ite_eq_right hβ.ne, weight_zero, mul_one] using hsum n
  choose φ₁ hφ₁ hrep₁ hhigh using hhigh
  let φ : ℕ → ℝ → ℝ := Nat.rec φ₀ (fun k _ ↦ φ₁ k)
  have hφ : ∀ k, Measurable (φ k) := fun k ↦ by
    cases k with
    | zero => exact hφ₀
    | succ k => exact hφ₁ k
  have hrep (k : ℕ) (z : Vel 3) : φ k ‖z‖ = ‖z‖ ^ γ * χ.block k z := by
    cases k with
    | zero => exact hrep₀ z
    | succ k => exact hrep₁ k z
  refine ⟨B₁ * D + B₀, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hB₁ hD, hB₀⟩, ?_⟩
  intro g H T hg hH hT
  let gᵣ := SchwartzMap.postcompCLM Complex.reCLM g
  let Hᵣ := SchwartzMap.postcompCLM Complex.reCLM H
  let P :=
    ‖(BesselPotentialSpace.ofSchwartz H : PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ *
    ‖(BesselPotentialSpace.ofSchwartz T : PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ
  have hlim := h.tendsto_sum_signedWeakCollision_kineticBlocks χ hχ
    (by decide) hs₀.le hs hγ hkin φ hφ hrep gᵣ Hᵣ T
  apply le_of_tendsto hlim.eNorm
  filter_upwards with n
  refine (eNorm_sum_le _ _).trans ?_
  rw [Finset.sum_range_succ']
  have hb₀ : ‖signedWeakCollision K (φ 0) gᵣ Hᵣ T‖ₑ ≤ B₀ * eLpNorm g 2 volume * P := by
    change ‖signedWeakCollision K φ₀ (fun v ↦ (g v).re) (fun v ↦ (H v).re) T‖ₑ ≤
      B₀ * eLpNorm g 2 volume * P
    simpa only [ite_eq_left hβ.le] using hlow g H T hg hH hT
  have hb₁ (k : ℕ) : ‖signedWeakCollision K (φ (k + 1)) gᵣ Hᵣ T‖ₑ ≤
      (B₁ * eLpNorm g 1 volume * P) * weight (γ + 2 * s) k :=
    (hhigh k g H T hg hH hT).trans_eq (by dsimp only [P]; ac_rfl)
  calc
    _ ≤ (∑ k ∈ Finset.range n, (B₁ * eLpNorm g 1 volume * P) * weight (γ + 2 * s) k) +
        B₀ * eLpNorm g 2 volume * P := add_le_add
      (Finset.sum_le_sum fun k _ ↦ hb₁ k) hb₀
    _ ≤ (B₁ * eLpNorm g 1 volume * P) * D + B₀ * eLpNorm g 2 volume * P := by
      rw [← Finset.mul_sum]
      exact add_le_add (mul_le_mul_right (hS n) _) le_rfl
    _ = ((B₁ * D) * eLpNorm g 1 volume + B₀ * eLpNorm g 2 volume) * P := by
      rw [add_mul]
      ac_rfl
    _ ≤ _ := by
      rw [mul_add]
      exact mul_le_mul_left
        (add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)) _

/-- The singular contribution used in AMUXY (2011), Proposition 2.9. The
velocity cut-off is the low block of a radial Littlewood–Paley partition.
The velocity weights on the two Sobolev factors cancel in the pairing. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_soft_singular_weighted_le
    {K : CollisionKernel 3} {s γ m ℓ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ)
    (hβ₀ : -(3 / 2 : ℝ) < γ + 2 * s) (hβ : γ + 2 * s ≤ 0)
    (hm₀ : s - 1 ≤ m) (hm₁ : m ≤ s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ φ : ℝ → ℝ, Measurable φ ∧
      (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z) ∧
      ∀ g H T : 𝓢(Vel 3, ℂ),
        (∀ v, (g v).im = 0) → (∀ v, (H v).im = 0) → (∀ v, (T v).im = 0) →
        ‖signedWeakCollision K φ (fun v ↦ (g v).re)
          (fun v ↦ bracket v ^ ℓ * (H v).re)
          (SchwartzMap.smulLeftCLM ℂ (bracketWeight (-ℓ)) T)‖ₑ ≤
            B * eLpNorm g 2 volume *
              (‖(WeightedBesselPotentialSpace.ofSchwartz H :
                WeightedBesselPotentialSpace (Vel 3) ℂ (s + m) ℓ 2)‖ₑ *
                ‖(WeightedBesselPotentialSpace.ofSchwartz T :
                  WeightedBesselPotentialSpace (Vel 3) ℂ (s - m) (-ℓ) 2)‖ₑ) := by
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  obtain ⟨t, R, hst, ht₀, ht, hRb, hR, hRa, horder⟩ :=
    exists_small_output_rate hs₀ hs hβ₀ (a := s + m) (by linarith)
  obtain ⟨B, hB, φ, hφ, hrep, hlow⟩ :=
    h.exists_enorm_signedWeakCollision_low_kineticPower_le_of_rates
      hfwd hs₀ hs hγ hβ₀ le_rfl hr (h.of_order_le hst) ht₀ ht
      (by linarith) hRb hR hRa horder (b := s - m) (by linarith) (by ring) χ hχ hρ
  refine ⟨B, hB, φ, hφ, hrep, fun g H T hg hH hT ↦ ?_⟩
  let H' := SchwartzMap.smulLeftCLM ℂ (bracketWeight ℓ) H
  let T' := SchwartzMap.smulLeftCLM ℂ (bracketWeight (-ℓ)) T
  have hval (w : ℝ) (f : 𝓢(Vel 3, ℂ)) (v : Vel 3) :
      SchwartzMap.smulLeftCLM ℂ (bracketWeight w) f v = (bracket v ^ w : ℝ) • f v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight w),
      bracketWeight_eq, Complex.real_smul, smul_eq_mul]
  have hh := hlow g H' T' hg
    (fun v ↦ by rw [hval, Complex.real_smul, Complex.mul_im]; simp [hH])
    (fun v ↦ by rw [hval, Complex.real_smul, Complex.mul_im]; simp [hT])
  have hreal : (fun v ↦ (H' v).re) = (fun v ↦ bracket v ^ ℓ * (H v).re) := by
    funext v
    rw [hval, Complex.real_smul, Complex.mul_re]
    simp
  rw [hreal, ite_eq_left hβ] at hh
  simpa only [← ofReal_norm, WeightedBesselPotentialSpace.norm_def,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz] using hh

/-- Weighted soft-potential estimate in the range of AMUXY (2011), Proposition 2.9.
Velocity localization permits the full Sobolev interval with order `s + m`.
The second-input weight is the maximum of the two weights used in the paper's proof. -/
theorem HasAngularTailBound.exists_enorm_weakCollision_soft_weighted_le
    {K : CollisionKernel 3} {s γ m ℓ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ)
    (hβ₀ : -(3 / 2 : ℝ) < γ + 2 * s) (hβ : γ + 2 * s < 0)
    (hm₀ : s - 1 ≤ m) (hm₁ : m ≤ s)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g H T : 𝓢(Vel 3, ℂ),
      (∀ v, (g v).im = 0) → (∀ v, (H v).im = 0) → (∀ v, (T v).im = 0) →
      ‖weakCollision K (fun v ↦ (g v).re) (fun v ↦ (H v).re) T‖ₑ ≤
        B * (eLpNorm (fun v ↦ bracket v ^ max ℓ 0 * (g v).re) 1 volume +
          eLpNorm (fun v ↦ (g v).re) 2 volume) *
        (‖(WeightedBesselPotentialSpace.ofSchwartz H :
          WeightedBesselPotentialSpace (Vel 3) ℂ (s + m) (max ℓ 0) 2)‖ₑ *
          ‖(WeightedBesselPotentialSpace.ofSchwartz T :
            WeightedBesselPotentialSpace (Vel 3) ℂ (s - m) (-ℓ) 2)‖ₑ) := by
  let K' : CollisionKernel 3 :=
    ⟨fun r ↦ |r| ^ γ, K.ang, fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _, K.ang_nonneg⟩
  have hK' : HasAngularTailBound K' s C := ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hk' : ∀ r ≥ 0, K'.kin r = r ^ γ := fun r hr ↦ by
    change |r| ^ γ = r ^ γ
    rw [abs_of_nonneg hr]
  have hmeas : Measurable K'.kin := continuous_abs.measurable.pow_const _
  obtain ⟨ρ, hρ⟩ := CZLaplacianSchwartz.exists_isProfile
  obtain ⟨χ, hχ⟩ := Besov.Cutoff.exists_radial (V := Vel 3) hρ
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  obtain ⟨t, R, hst, ht₀, ht, hRb, hR, hRa, horder⟩ :=
    exists_small_output_rate hs₀ hs hβ₀ (a := s + m) (by linarith)
  have hab : (s + m) + (s - m) = 2 * s := by ring
  obtain ⟨D, hD, φ, hφ, hrep, hlow⟩ :=
    hK'.exists_enorm_signedWeakCollision_low_kineticPower_le_of_rates
      hfwd hs₀ hs hγ hβ₀ le_rfl hr (hK'.of_order_le hst) ht₀ ht
      (by linarith) hRb hR hRa horder (b := s - m) (by linarith) hab χ hχ hρ
  let w := max ℓ 0
  have hw₀ : 0 ≤ w := le_max_right _ _
  have hw : 0 ≤ w + -ℓ := by
    linarith [show ℓ ≤ w from le_max_left _ _]
  have hsums : γ + 2 * s ≤ w + -ℓ := hβ.le.trans hw
  have hrate : γ + 2 * s +
      (if 0 < γ + 2 * s then 0 else if γ + 2 * s = 0 then 1 else -(γ + 2 * s)) ≤
        w + (w + -ℓ) := by
    simpa only [ite_eq_right hβ.not_gt, ite_eq_right hβ.ne, add_neg_cancel] using add_nonneg hw₀ hw
  have hcomp : γ + 2 * s + max (-w) 0 + max (- -ℓ) 0 ≤ w := by
    rw [neg_neg, max_eq_right (neg_nonpos.mpr hw₀), add_zero]
    exact add_le_of_nonpos_left hβ.le
  obtain ⟨B, hB, hbound⟩ := hK'.exists_weighted_bound_of_kinetic_estimates_of_weights
    hfwd hs₀ hs hγ hβ₀ hab hmeas hk' χ hχ hρ w (-ℓ) 1 w one_pos hsums hw₀ hrate hcomp
    1 D hD φ hφ hrep (fun g H T hg hH hT ↦ by
      have he := hlow g H T hg hH hT
      rw [ite_eq_left hβ.le] at he
      simpa only [one_mul] using he.trans
        (mul_le_mul_left (mul_le_mul_right le_add_self _) _))
  refine ⟨B, hB, fun g H T hg hH hT ↦ ?_⟩
  have he : weakCollision K (fun v ↦ (g v).re) (fun v ↦ (H v).re) T =
      weakCollision K' (fun v ↦ (g v).re) (fun v ↦ (H v).re) T := by
    rw [weakCollision_eq_signedWeakCollision K,
      weakCollision_eq_signedWeakCollision_of_ang_eq (K := K) (K' := K') rfl]
    unfold signedWeakCollision
    refine integral_congr_ae (ae_of_all _ fun v ↦ integral_congr_ae (ae_of_all _ fun vs ↦ ?_))
    dsimp only
    rw [hkin _ (norm_nonneg _), hk' _ (norm_nonneg _)]
  rw [he]
  have hh := hbound g H T hg hH hT
  rw [max_eq_right (neg_nonpos.mpr hw)] at hh
  change ‖weakCollision K' (fun v ↦ (g v).re) (fun v ↦ (H v).re) T‖ₑ ≤
    B * (eLpNorm (fun v ↦ bracket v ^ w * (g v).re) 1 volume +
      1 * eLpNorm (fun v ↦ bracket v ^ (0 : ℝ) * (g v).re) 2 volume) * _ at hh
  simpa only [Real.rpow_zero, one_mul] using hh

end KineticTheory.Boltzmann.NonCutoff
