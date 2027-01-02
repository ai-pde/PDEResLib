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

/-- Closed balls of the past around a point at the final time are backward cylinders. -/
private theorem restrict_image_pastVal_closedBall_self (Z : ℝ × 𝔼 d) {r : ℝ} (hr : 0 ≤ r) :
    volume.restrict (pastVal Z.1 '' closedBall (⟨Z, le_rfl⟩ : PastSpace (𝔼 d) Z.1) r) =
      volume.restrict (cylinder Z r) := by
  rw [image_pastVal_closedBall _ hr]
  exact restrict_pastBall_self Z r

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
  have h2R : 0 ≤ 2 * R := by positivity
  have hball := restrict_image_pastVal_closedBall_self Z h2R
  have hvol : pastMeasure d Z.1 (closedBall Z' (2 * R)) = volume (cylinder Z (2 * R)) := by
    rw [pastMeasure_apply, ← Measure.restrict_apply_univ, hball, Measure.restrict_apply_univ]
  have key := hmain (μ := pastMeasure d Z.1) (fun i y ↦ Φ i (pastVal Z.1 y))
    (fun i y ↦ H i (pastVal Z.1 y)) (fun y ↦ G (pastVal Z.1 y)) Z' R
    (isDoublingWith_pastMeasure d Z.1) hR
  rw [setLIntegral_pastMeasure Z.1 _ fun y ↦ (∑ i, Φ i y) ^ s,
    setLIntegral_pastMeasure Z.1 _ fun y ↦ ∑ i, Φ i y,
    setLIntegral_pastMeasure Z.1 _ fun y ↦ G y ^ s, hball,
    restrict_image_pastVal_closedBall_self Z hR.le, hvol] at key
  refine key (fun i ↦ aemeasurable_pastMeasure_iff.2 (by rw [hball]; exact mΦ i))
    (fun i ↦ aemeasurable_pastMeasure_iff.2 (by rw [hball]; exact mH i))
    (aemeasurable_pastMeasure_iff.2 (by rw [hball]; exact mG))
    (fun i ↦ by rw [setLIntegral_pastMeasure, hball]; exact hfin i)
    ((ae_restrict_pastMeasure_iff (p := fun y ↦ ∑ i, H i y ≤ δ * ∑ i, Φ i y + G y)).2
      (by rw [hball]; exact hdata)) fun i z r hr hzr ↦ ?_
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
    exact (lintegral_mono_set (s1.trans s2)).trans (hW2.trans (mul_le_mul'
      (by exact_mod_cast le_mul_of_one_le_left zero_le one_le_two) (lintegral_mono_set s3)))

/-- The estimate of the norm on backward cylinders in `Q_R(Z)` gives the corresponding estimate on
balls of the space-time up to the final time. -/
private theorem eLpNorm_ball_le_of_cylinder {k : ℕ} {ε : ℝ≥0} {G : Type*} [NormedAddCommGroup G]
    {g : ℝ × (𝔼 d) → G} {q a : ℝ≥0∞} {Z : ℝ × 𝔼 d} {R ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ (z : ℝ × 𝔼 d) r, 0 < r → r ≤ R → Z.1 - R ^ 2 ≤ z.1 - (4 * r) ^ 2 → z.1 ≤ Z.1 →
      ball z.2 (4 * r) ⊆ ball Z.2 R → eLpNorm g q (volume.restrict (cylinder z r)) ≤
        ENNReal.ofReal (R / r) ^ k * a + ε * eLpNorm g q (volume.restrict (cylinder z (4 * r))))
    (hR : 0 ≤ R) {y : PastSpace (𝔼 d) Z.1}
    (hy : closedBall y (4 * ρ) ⊆ closedBall (⟨Z, le_rfl⟩ : PastSpace (𝔼 d) Z.1) R) :
    eLpNorm (fun y ↦ g (pastVal Z.1 y)) q ((pastMeasure d Z.1).restrict (ball y (ρ / 2))) ≤
      ENNReal.ofReal (R / ρ) ^ k * a + ε * eLpNorm (fun y ↦ g (pastVal Z.1 y)) q
        ((pastMeasure d Z.1).restrict (closedBall y (4 * ρ))) := by
  have hyt := pastVal_fst_le y
  have hsub := image_mono (f := pastVal Z.1) hy
  rw [image_pastVal_closedBall y (by positivity), image_pastVal_closedBall _ hR] at hsub
  obtain ⟨b1, b2, b3, b4⟩ := bounds_of_pastBall_subset (Z := Z) hyt (by positivity) hsub (ρ / 2)
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)).trans ?_
  rw [eLpNorm_restrict_pastMeasure, eLpNorm_restrict_pastMeasure,
    image_pastVal_closedBall y (by positivity), image_pastVal_closedBall y (by positivity)]
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono
    (pastBall_subset_cylinder _ (by positivity) (by linarith)) le_rfl)).trans
      ((h _ ρ hρ (by linarith) b1 b2 b3).trans ?_)
  gcongr
  exact cylinder_subset_pastBall hyt (by positivity) (by linarith)

/-- **From cylinders to balls.** By a covering, the estimate of the norm on backward cylinders gives
an estimate on all balls of the space-time up to the final time, with the factor `4` in the
radius. -/
private theorem exists_eLpNorm_ball_le_of_cylinder (d : ℕ+) (k : ℕ) :
    ∃ M : ℝ≥0, 0 < M ∧ ∀ {ε : ℝ≥0} {G : Type*} [NormedAddCommGroup G] {g : ℝ × (𝔼 d) → G}
      {q a : ℝ≥0∞} {Z : ℝ × 𝔼 d} {R r : ℝ}, 1 ≤ q → 0 < r →
      (∀ (z : ℝ × 𝔼 d) r, 0 < r → r ≤ R → Z.1 - R ^ 2 ≤ z.1 - (4 * r) ^ 2 → z.1 ≤ Z.1 →
        ball z.2 (4 * r) ⊆ ball Z.2 R → eLpNorm g q (volume.restrict (cylinder z r)) ≤
          ENNReal.ofReal (R / r) ^ k * a + (ε / M : ℝ≥0) *
            eLpNorm g q (volume.restrict (cylinder z (4 * r)))) →
      0 ≤ R → ∀ {z : PastSpace (𝔼 d) Z.1}, ball z (4 * r) ⊆ ball ⟨Z, le_rfl⟩ R →
      eLpNorm (fun y ↦ g (pastVal Z.1 y)) q ((pastMeasure d Z.1).restrict (ball z r)) ≤
        ENNReal.ofReal (R / r) ^ k * (M * a) + ε * eLpNorm (fun y ↦ g (pastVal Z.1 y)) q
          ((pastMeasure d Z.1).restrict (ball z (4 * r))) := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌈((2 ^ ((d : ℕ) + 3) : ℝ≥0)) ^ 8⌉₊ := ⟨_, rfl⟩
  set N : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)
  have hN : 0 < N := by positivity
  refine ⟨N * 8 ^ k, by positivity, fun {ε G} _ {g q a Z R r} hq hr h hR {z} hs ↦ ?_⟩
  obtain ⟨t, htc, htz, htcov⟩ := (isDoublingWith_pastMeasure d Z.1).exists_finset_cover z hr
  set I := eLpNorm (fun y ↦ g (pastVal Z.1 y)) q ((pastMeasure d Z.1).restrict (ball z (4 * r)))
  have hone : ∀ y ∈ t, eLpNorm (fun y ↦ g (pastVal Z.1 y)) q
      ((pastMeasure d Z.1).restrict (ball y (r / 16))) ≤
        ENNReal.ofReal (R / r) ^ k * (8 ^ k * a) + (ε / (N * 8 ^ k) : ℝ≥0) * I := fun y hy ↦ by
    have s1 : closedBall y (4 * (r / 8)) ⊆ ball z (4 * r) :=
      closedBall_subset_ball' (by linarith [mem_ball.1 (htz y hy)])
    have h1 := eLpNorm_ball_le_of_cylinder (ρ := r / 8) (by positivity) h hR
      ((s1.trans hs).trans ball_subset_closedBall)
    have h2 : ENNReal.ofReal (R / (r / 8)) ^ k = ENNReal.ofReal (R / r) ^ k * 8 ^ k := by
      rw [← mul_pow, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    rw [show r / 8 / 2 = r / 16 by ring, h2, mul_assoc] at h1
    exact h1.trans (add_le_add le_rfl (mul_le_mul' le_rfl (eLpNorm_mono_measure _
      (Measure.restrict_mono s1 le_rfl))))
  have hcard : (t.card : ℝ≥0∞) ≤ N := by
    rw [← hn] at htc
    rw [ENNReal.coe_natCast]
    exact_mod_cast htc.trans (Nat.le_succ n)
  have hε : N * (ε / (N * 8 ^ k)) ≤ ε := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ hN.ne']
    exact div_le_self zero_le (one_le_pow₀ (by norm_num))
  calc _ ≤ ∑ y ∈ t, _ := eLpNorm_restrict_le_sum t (fun y ↦ ball y (r / 16)) htcov _ hq
    _ ≤ ∑ _y ∈ t, (ENNReal.ofReal (R / r) ^ k * (8 ^ k * a) + (ε / (N * 8 ^ k) : ℝ≥0) * I) :=
        Finset.sum_le_sum hone
    _ ≤ N * (ENNReal.ofReal (R / r) ^ k * (8 ^ k * a) + (ε / (N * 8 ^ k) : ℝ≥0) * I) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
    _ = ENNReal.ofReal (R / r) ^ k * ((N * 8 ^ k : ℝ≥0) * a) +
          (N * (ε / (N * 8 ^ k)) : ℝ≥0) * I := by
        push_cast
        ring
    _ ≤ _ := by gcongr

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
  obtain ⟨M, hM0, hball⟩ := exists_eLpNorm_ball_le_of_cylinder d k
  obtain ⟨ε, C, hε, habs⟩ := exists_le_of_ball_absorption (2 ^ ((d : ℕ) + 3)) k
  refine ⟨ε / M, C * M, by positivity, fun {G} _ {g q a Z R} hq hR hg h ↦ ?_⟩
  set Z' : PastSpace (𝔼 d) Z.1 := ⟨Z, le_rfl⟩ with hZ'
  have key := habs (isDoublingWith_pastMeasure d Z.1) (fun z r ↦ eLpNorm (fun y ↦ g (pastVal Z.1 y))
      q ((pastMeasure d Z.1).restrict (ball z r))) Z' R (M * a)
    (eLpNorm g q (volume.restrict (cylinder Z R))) hR hg.eLpNorm_ne_top
    (fun z r ρ t _ ht ↦ eLpNorm_restrict_le_sum t (fun y ↦ ball y ρ) ht _ hq) (fun z r hr _ hs ↦ ?_)
    fun z r hr _ hs ↦ hball hq hr h hR.le hs
  · rw [← mul_assoc, ← ENNReal.coe_mul] at key
    refine le_trans ?_ key
    rw [eLpNorm_restrict_pastMeasure]
    exact eLpNorm_mono_measure _
      (Measure.restrict_mono (cylinder_subset_image_ball Z (by positivity)) le_rfl)
  · rw [← restrict_image_pastVal_closedBall_self Z hR.le, ← eLpNorm_restrict_pastMeasure]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (((ball_subset_ball (by linarith)).trans
      hs).trans ball_subset_closedBall) le_rfl)

end EllipticRegularity.Parabolic
