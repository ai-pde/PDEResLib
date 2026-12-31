import PDEResLib.EllipticRegularity.Foundations.Mechanisms.BallAbsorption
import PDEResLib.EllipticRegularity.Parabolic.SobolevRegularity.PastSpace
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.AveragingLp

/-!
# Integrability by comparison and absorption on backward cylinders

The mechanisms for doubling spaces, applied to the space-time up to the final time. The conclusions
hold on backward cylinders up to the final time, and the assumptions are needed only for the
backward cylinders contained in the large one.

## Main results

* `exists_lintegral_sum_rpow_le_of_cylinder_comparison`: the integrability by comparison.
* `exists_eLpNorm_le_of_cylinder_absorption`: the absorption of small multiples of norms on larger
  cylinders.
-/

open MeasureTheory TopologicalSpace Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The inverse of the measure of a comparable cylinder. -/
private theorem inv_volume_cylinder_le {t₀ : ℝ} {z : ℝ × 𝔼 d} (hz : z.1 ≤ t₀) {r : ℝ}
    (ρ : ℝ) :
    (volume (cylinder (pastVertex t₀ z ρ) r))⁻¹ ≤ 2 * (volume (pastBall t₀ z r))⁻¹ := by
  have h1 : volume (cylinder (pastVertex t₀ z ρ) r) =
      ENNReal.ofReal (r ^ 2) * volume (closedBall z.2 r) := by
    rw [cylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_sub_cancel,
      Measure.addHaar_closedBall_eq_addHaar_ball]
    rfl
  have h2 := (volume_pastBall_mem hz r).2
  rw [← h1] at h2
  have h3 := ENNReal.inv_le_inv.2 h2
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)] at h3
  calc _ = 2 * (2⁻¹ * (volume (cylinder (pastVertex t₀ z ρ) r))⁻¹) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ _ := by gcongr

/-- **Integrability by comparison on backward cylinders.** Let `Φ = ∑ Φᵢ`, and suppose that for
every backward cylinder `Q_{2r}(z)` in `Q_{2R}(Z)` there are `Wᵢ ≥ 0` with `Φᵢ ≤ C₀ ⨍_{Q_{2r}} (Φᵢ +
Hᵢ) + Wᵢ` in `Q_{3r/2}(z)` and `∫_{Q_{2r}} Wᵢ ≤ C₀ ∫_{Q_{2r}} Hᵢ`. If `∑ Hᵢ ≤ δ Φ + G` with a small
`δ`, then `∫_{Q_R} Φ^s ≤ C (|Q_{2R}| (⨍_{Q_{2R}} Φ)^s + ∫_{Q_{2R}} G^s)`. -/
theorem exists_lintegral_sum_rpow_le_of_cylinder_comparison (d : ℕ+) {C₀ : ℝ≥0} (hC₀ : 1 ≤ C₀)
    {s : ℝ} (hs : 1 < s) :
    ∃ δ C : ℝ≥0, 0 < δ ∧ ∀ {ι : Type*} [Fintype ι] (Φ H : ι → ℝ × (𝔼 d) → ℝ≥0∞)
      (G : ℝ × (𝔼 d) → ℝ≥0∞) (Z : ℝ × 𝔼 d) (R : ℝ), 0 < R →
      (∀ i, AEMeasurable (Φ i) (volume.restrict (cylinder Z (2 * R)))) →
      (∀ i, AEMeasurable (H i) (volume.restrict (cylinder Z (2 * R)))) →
      AEMeasurable G (volume.restrict (cylinder Z (2 * R))) →
      (∀ i, ∫⁻ y in cylinder Z (2 * R), Φ i y ≠ ∞) →
      (∀ᵐ y ∂volume.restrict (cylinder Z (2 * R)), ∑ i, H i y ≤ δ * ∑ i, Φ i y + G y) →
      (∀ i (z : ℝ × 𝔼 d) r, 0 < r → r ≤ R → Z.1 - (2 * R) ^ 2 ≤ z.1 - (2 * r) ^ 2 → z.1 ≤ Z.1 →
        ball z.2 (2 * r) ⊆ ball Z.2 (2 * R) → ∃ W : ℝ × (𝔼 d) → ℝ≥0∞,
        AEMeasurable W (volume.restrict (cylinder z (2 * r))) ∧
        (∀ᵐ y ∂volume.restrict (cylinder z (3 / 2 * r)), Φ i y ≤
          C₀ * ((volume (cylinder z (2 * r)))⁻¹ * ∫⁻ y in cylinder z (2 * r), (Φ i y + H i y)) +
            W y) ∧
        ∫⁻ y in cylinder z (2 * r), W y ≤ C₀ * ∫⁻ y in cylinder z (2 * r), H i y) →
      ∫⁻ y in cylinder Z R, (∑ i, Φ i y) ^ s ≤ C * (volume (cylinder Z (2 * R)) *
        ((volume (cylinder Z (2 * R)))⁻¹ * ∫⁻ y in cylinder Z (2 * R), ∑ i, Φ i y) ^ s +
          ∫⁻ y in cylinder Z (2 * R), G y ^ s) := by
  obtain ⟨δ, C, hδ, hmain⟩ := exists_lintegral_sum_rpow_le_of_comparison (2 ^ ((d : ℕ) + 3))
    (C₀ := 2 * C₀) (hC₀.trans (le_mul_of_one_le_left zero_le one_le_two)) hs
  refine ⟨δ, C, hδ, fun {ι} _ Φ H G Z R hR mΦ mH mG hfin hdata hcomp ↦ ?_⟩
  set Z' : PastSpace (𝔼 d) Z.1 := ⟨Z, le_rfl⟩ with hZ'
  have hball : ∀ r, 0 ≤ r →
      volume.restrict (pastVal Z.1 '' closedBall Z' r) = volume.restrict (cylinder Z r) :=
    fun r hr ↦ by
      rw [image_pastVal_closedBall Z' hr]
      exact restrict_pastBall_self Z r
  have h2R : 0 ≤ 2 * R := by positivity
  have hvol : pastMeasure d Z.1 (closedBall Z' (2 * R)) = volume (cylinder Z (2 * R)) := by
    rw [pastMeasure_apply, ← Measure.restrict_apply_univ, hball _ h2R, Measure.restrict_apply_univ]
  have key := hmain (μ := pastMeasure d Z.1) (fun i y ↦ Φ i (pastVal Z.1 y))
    (fun i y ↦ H i (pastVal Z.1 y)) (fun y ↦ G (pastVal Z.1 y)) Z' R
    (isDoublingWith_pastMeasure d Z.1) hR
  rw [setLIntegral_pastMeasure Z.1 _ fun y ↦ (∑ i, Φ i y) ^ s,
    setLIntegral_pastMeasure Z.1 _ fun y ↦ ∑ i, Φ i y,
    setLIntegral_pastMeasure Z.1 _ fun y ↦ G y ^ s, hball _ h2R, hball _ hR.le, hvol] at key
  refine key (fun i ↦ aemeasurable_pastMeasure_iff.2 (by rw [hball _ h2R]; exact mΦ i))
    (fun i ↦ aemeasurable_pastMeasure_iff.2 (by rw [hball _ h2R]; exact mH i))
    (aemeasurable_pastMeasure_iff.2 (by rw [hball _ h2R]; exact mG))
    (fun i ↦ by rw [setLIntegral_pastMeasure, hball _ h2R]; exact hfin i)
    ((ae_restrict_pastMeasure_iff (p := fun y ↦ ∑ i, H i y ≤ δ * ∑ i, Φ i y + G y)).2
      (by rw [hball _ h2R]; exact hdata)) fun i z r hr hzr ↦ ?_
  have hz := pastVal_fst_le z
  have hr2 : 0 ≤ 2 * r := by positivity
  have hsub := image_mono (f := pastVal Z.1) hzr
  rw [image_pastVal_closedBall z hr2, image_pastVal_closedBall Z' h2R] at hsub
  obtain ⟨b1, b2, b3, b4⟩ := bounds_of_pastBall_subset (Z := Z) hz (by positivity) hsub r
  set v := pastVertex Z.1 (pastVal Z.1 z) r with hv
  obtain ⟨W, hW, hW1, hW2⟩ := hcomp i v r hr (by linarith) b1 b2 b3
  have s1 : pastBall Z.1 (pastVal Z.1 z) r ⊆ cylinder v (3 / 2 * r) :=
    pastBall_subset_cylinder _ hr le_rfl
  have s2 : cylinder v (3 / 2 * r) ⊆ cylinder v (2 * r) :=
    cylinder_subset_cylinder v (by positivity) (by linarith)
  have s3 : cylinder v (2 * r) ⊆ pastBall Z.1 (pastVal Z.1 z) (2 * r) :=
    cylinder_subset_pastBall hz hr.le (by linarith)
  have hC : (C₀ : ℝ≥0∞) ≤ ((2 * C₀ : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    exact le_mul_of_one_le_left zero_le one_le_two
  refine ⟨fun y ↦ W (pastVal Z.1 y), ?_, ?_, ?_⟩
  · rw [aemeasurable_pastMeasure_iff, image_pastVal_closedBall z hr.le]
    exact hW.mono_measure (Measure.restrict_mono (s1.trans s2) le_rfl)
  · rw [pastMeasure_apply, setLIntegral_pastMeasure Z.1 _ fun y ↦ Φ i y + H i y,
      image_pastVal_closedBall z hr2]
    refine (ae_restrict_pastMeasure_iff (p := fun y ↦ Φ i y ≤ _ + W y)).2 ?_
    rw [image_pastVal_closedBall z hr.le]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset s1 hW1] with y hy
    refine hy.trans (add_le_add ?_ le_rfl)
    calc _ ≤ C₀ * (2 * (volume (pastBall Z.1 (pastVal Z.1 z) (2 * r)))⁻¹ *
          ∫⁻ y in pastBall Z.1 (pastVal Z.1 z) (2 * r), (Φ i y + H i y)) :=
          mul_le_mul' le_rfl (mul_le_mul' (inv_volume_cylinder_le hz _)
            (lintegral_mono_set s3))
      _ = _ := by
          push_cast
          ring
  · rw [setLIntegral_pastMeasure, setLIntegral_pastMeasure, image_pastVal_closedBall z hr.le,
      image_pastVal_closedBall z hr2]
    exact (lintegral_mono_set (s1.trans s2)).trans (hW2.trans (mul_le_mul' hC
      (lintegral_mono_set s3)))

/-- **Absorption for `L^q` norms on backward cylinders.** If the norm of `g` in `Q_r(z)` is at most
`(R/r)^k a + ε ‖g‖_{L^q(Q_{4r}(z))}` whenever `Q_{4r}(z) ⊆ Q_R(Z)`, with a small `ε`, then
`‖g‖_{L^q(Q_{R/4}(Z))} ≤ C a`. -/
theorem exists_eLpNorm_le_of_cylinder_absorption (d : ℕ+) (k : ℕ) :
    ∃ ε C : ℝ≥0, 0 < ε ∧ ∀ {G : Type*} [NormedAddCommGroup G] {g : ℝ × (𝔼 d) → G} {q a : ℝ≥0∞}
      {Z : ℝ × 𝔼 d} {R : ℝ}, 1 ≤ q → 0 < R → MemLp g q (volume.restrict (cylinder Z R)) →
      (∀ (z : ℝ × 𝔼 d) r, 0 < r → r ≤ R → Z.1 - R ^ 2 ≤ z.1 - (4 * r) ^ 2 → z.1 ≤ Z.1 →
        ball z.2 (4 * r) ⊆ ball Z.2 R → eLpNorm g q (volume.restrict (cylinder z r)) ≤
          ENNReal.ofReal (R / r) ^ k * a + ε * eLpNorm g q (volume.restrict (cylinder z (4 * r)))) →
      eLpNorm g q (volume.restrict (cylinder Z (R / 4))) ≤ C * a := by
  set D : ℝ≥0 := 2 ^ ((d : ℕ) + 3) with hD
  obtain ⟨ε, C, hε, habs⟩ := exists_le_of_ball_absorption D k
  set M : ℝ≥0 := (⌈D ^ 8⌉₊ : ℝ≥0) + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨ε / M, C * (M * 8 ^ k), by positivity, fun {G} _ {g q a Z R} hq hR hg h ↦ ?_⟩
  set Z' : PastSpace (𝔼 d) Z.1 := ⟨Z, le_rfl⟩ with hZ'
  set N : PastSpace (𝔼 d) Z.1 → ℝ → ℝ≥0∞ := fun z r ↦
    eLpNorm (fun y ↦ g (pastVal Z.1 y)) q ((pastMeasure d Z.1).restrict (ball z r)) with hN
  have hNmono : ∀ {s t : Set (PastSpace (𝔼 d) Z.1)}, s ⊆ t →
      eLpNorm (fun y ↦ g (pastVal Z.1 y)) q ((pastMeasure d Z.1).restrict s) ≤
        eLpNorm (fun y ↦ g (pastVal Z.1 y)) q ((pastMeasure d Z.1).restrict t) := fun h ↦
    eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)
  -- balls around the top are cylinders
  have hself : ∀ r, 0 ≤ r → eLpNorm (fun y ↦ g (pastVal Z.1 y)) q
      ((pastMeasure d Z.1).restrict (closedBall Z' r)) =
        eLpNorm g q (volume.restrict (cylinder Z r)) := fun r hr ↦ by
    rw [eLpNorm_restrict_pastMeasure, image_pastVal_closedBall Z' hr]
    exact congrArg _ (restrict_pastBall_self Z r)
  have hdoub := isDoublingWith_pastMeasure d Z.1
  suffices h0 : ∀ z r, 0 < r → r ≤ R → ball z (4 * r) ⊆ ball Z' R →
      N z r ≤ ENNReal.ofReal (R / r) ^ k * (M * 8 ^ k * a) + ε * N z (4 * r) by
    have key := habs hdoub N Z' R (M * 8 ^ k * a) (eLpNorm g q (volume.restrict (cylinder Z R))) hR
      hg.eLpNorm_ne_top (fun z r ρ t _ ht ↦ eLpNorm_restrict_le_sum t (fun y ↦ ball y ρ) ht _ hq)
      (fun z r hr _ hs ↦ (hNmono (((ball_subset_ball (by linarith)).trans hs).trans
        ball_subset_closedBall)).trans (hself R hR.le).le) h0
    have h1 : eLpNorm g q (volume.restrict (cylinder Z (R / 4))) ≤ N Z' (R / 4) := by
      rw [hN]
      dsimp only
      rw [eLpNorm_restrict_pastMeasure]
      exact eLpNorm_mono_measure _
        (Measure.restrict_mono (cylinder_subset_image_ball Z (by positivity)) le_rfl)
    refine h1.trans (key.trans (le_of_eq ?_))
    push_cast
    ring
  intro z r hr hrR hs
  obtain ⟨t, htc, htz, htcov⟩ := hdoub.exists_finset_cover z hr
  have hone : ∀ y ∈ t, N y (r / 16) ≤
      ENNReal.ofReal (R / r) ^ k * (8 ^ k * a) + (ε / M : ℝ≥0) * N z (4 * r) := by
    intro y hy
    have hy' := mem_ball.1 (htz y hy)
    set v := pastVertex Z.1 (pastVal Z.1 y) (r / 16) with hv
    have hyt := pastVal_fst_le y
    have s1 : closedBall y (r / 2) ⊆ ball z (4 * r) := fun w hw ↦ by
      rw [mem_ball]
      linarith [dist_triangle w y z, mem_closedBall.1 hw]
    have s2 := image_mono (f := pastVal Z.1) ((s1.trans hs).trans ball_subset_closedBall)
    rw [image_pastVal_closedBall y (by positivity), image_pastVal_closedBall Z' hR.le] at s2
    obtain ⟨b1, b2, b3, -⟩ := bounds_of_pastBall_subset (Z := Z) hyt (by positivity) s2 (r / 16)
    have h1 := h v (r / 8) (by positivity) (by linarith)
    rw [show 4 * (r / 8) = r / 2 by ring] at h1
    have h2 : ENNReal.ofReal (R / (r / 8)) ^ k = ENNReal.ofReal (R / r) ^ k * 8 ^ k := by
      rw [← mul_pow, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    have h3 : N y (r / 16) ≤ eLpNorm g q (volume.restrict (cylinder v (r / 8))) := by
      refine (hNmono ball_subset_closedBall).trans ?_
      rw [eLpNorm_restrict_pastMeasure, image_pastVal_closedBall y (by positivity)]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono
        (pastBall_subset_cylinder _ (by positivity) (by linarith)) le_rfl)
    have h4 : eLpNorm g q (volume.restrict (cylinder v (r / 2))) ≤ N z (4 * r) := by
      refine le_trans ?_ (hNmono s1)
      rw [eLpNorm_restrict_pastMeasure, image_pastVal_closedBall y (by positivity)]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono
        (cylinder_subset_pastBall hyt (by positivity) (by linarith)) le_rfl)
    calc _ ≤ _ := h3.trans (h1 b1 b2 b3)
      _ ≤ _ := by
        rw [h2, mul_assoc]
        gcongr
  have hcard : (t.card : ℝ≥0∞) ≤ M := by
    rw [hM]
    push_cast
    exact (Nat.cast_le.2 htc).trans le_self_add
  have hMε : (M : ℝ≥0∞) * (ε / M : ℝ≥0) = ε := by
    rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hM0.ne']
  calc N z r ≤ ∑ y ∈ t, N y (r / 16) :=
        eLpNorm_restrict_le_sum t (fun y ↦ ball y (r / 16)) htcov _ hq
    _ ≤ ∑ _y ∈ t, (ENNReal.ofReal (R / r) ^ k * (8 ^ k * a) + (ε / M : ℝ≥0) * N z (4 * r)) :=
        Finset.sum_le_sum hone
    _ ≤ M * (ENNReal.ofReal (R / r) ^ k * (8 ^ k * a) + (ε / M : ℝ≥0) * N z (4 * r)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
    _ = _ := by
        rw [mul_add, ← mul_assoc _ ((ε / M : ℝ≥0) : ℝ≥0∞), hMε]
        ring

end EllipticRegularity.Parabolic
