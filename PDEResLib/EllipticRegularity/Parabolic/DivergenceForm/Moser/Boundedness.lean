import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.Iteration
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.ReverseHolder

/-!
# Local boundedness for parabolic equations by Moser's iteration

The reverse Hölder inequality for the powers `u^p` of a positive subsolution is used with
`p = χⁿ`, `χ = 1 + 2/d`, on a decreasing sequence of cylinders. In the limit it bounds the supremum
of `u` by its square mean.

## Main results

* `Moser.exists_reverse_holder_rpow`: the reverse Hölder inequality for the powers of a positive
  subsolution, with a constant that does not depend on the power.
* `Moser.exists_ae_rpow_two_le`: **local boundedness** of subsolutions, by **Moser's iteration**.

## References

* J. Moser, *A Harnack inequality for parabolic differential equations*, Communications on Pure and
  Applied Mathematics 17 (1964), 101–134.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- The measure of a backward cylinder is positive and finite. -/
theorem volume_cylinder_ne_zero_and_ne_top (z : ℝ × EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) : volume (cylinder z R) ≠ 0 ∧ volume (cylinder z R) ≠ ⊤ := by
  rw [volume_cylinder z hR]
  exact ⟨mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (measure_ball_pos _ _ one_pos).ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne⟩

/-- The affine extension of a convex function is below the function. -/
theorem IsConvexExtension.le {G g g' H : ℝ → ℝ} {a N : ℝ} (hH : IsConvexExtension G g a N H)
    (haN : a ≤ N) (hG : ∀ t, a ≤ t → HasDerivAt G (g t) t)
    (hg : ∀ t, a ≤ t → HasDerivAt g (g' t) t) (hg'0 : ∀ t, a ≤ t → 0 ≤ g' t) {t : ℝ} (ht : a ≤ t) :
    H t ≤ G t := by
  have hmono : MonotoneOn g (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a)
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · exact (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · rw [(hg t (interior_subset ht)).deriv]
      exact hg'0 t (interior_subset ht)
  have h1 : MonotoneOn (fun t ↦ G t - H t) (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a)
      (fun t ht ↦ ((hG t ht).sub (hH.hasDerivAt t)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_) fun t ht ↦ ?_
    · exact ((hG t (interior_subset ht)).sub
        (hH.hasDerivAt t)).differentiableAt.differentiableWithinAt
    · have h2 : a ≤ t := interior_subset ht
      have h3 : deriv (fun t ↦ G t - H t) t = g t - g (clampTo a N t) :=
        ((hG t h2).sub (hH.hasDerivAt t)).deriv
      rw [h3, sub_nonneg]
      refine hmono (clampTo_mem haN t).1 h2 ?_
      rw [clampTo, max_eq_left h2]
      exact min_le_left _ _
  have h4 := h1 self_mem_Ici ht ht
  simp only [hH.eq_of_mem a ⟨le_rfl, haN⟩, sub_self] at h4
  linarith

namespace Moser

/-- **Truncated powers of a positive subsolution** are subsolutions. -/
private theorem exists_truncated_rpow {T₀ T₁ lam Lam B a q N : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : IsWeakSubsolution T₀ T₁ Ω A b 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) ≠ ⊤) (ha : 0 < a)
    (haN : a ≤ N) (hq : 1 ≤ q) :
    ∃ v Dv, IsWeakSubsolution T₀ T₁ Ω A b 0 0 v Dv ∧
      ∀ y, a ≤ u y → 0 ≤ v y ∧ v y ≤ u y ^ q ∧ (u y ≤ N → v y = u y ^ q) := by
  have hq0 : 0 ≤ q := by linarith
  have hG : ∀ t, a ≤ t → HasDerivAt (fun t : ℝ ↦ t ^ q) (q * t ^ (q - 1)) t := fun t ht ↦
    Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht).ne')
  have hg : ∀ t, a ≤ t → HasDerivAt (fun t : ℝ ↦ q * t ^ (q - 1))
      (q * ((q - 1) * t ^ (q - 1 - 1))) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht).ne')).const_mul q
  have hg0 : ∀ t, a ≤ t → 0 ≤ q * t ^ (q - 1) := fun t ht ↦
    mul_nonneg hq0 (Real.rpow_nonneg (ha.le.trans ht) _)
  have hg'0 : ∀ t, a ≤ t → 0 ≤ q * ((q - 1) * t ^ (q - 1 - 1)) := fun t ht ↦
    mul_nonneg hq0 (mul_nonneg (by linarith) (Real.rpow_nonneg (ha.le.trans ht) _))
  obtain ⟨H, hH⟩ := exists_isConvexExtension haN (fun t ht ↦ hG t ht.1)
    fun t ht ↦ (hg t ht.1).continuousAt.continuousWithinAt
  refine ⟨_, _, hu.comp_convex hA hQ haN hH (fun t ht ↦ hg t ht.1)
    (continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.rpow_const
      fun t ht ↦ Or.inl (ha.trans_le ht.1).ne'))) (fun t ht ↦ hg0 t ht.1)
      fun t ht ↦ hg'0 t ht.1, fun y hy ↦ ⟨?_, hH.le haN hG hg hg'0 hy,
        fun hN ↦ hH.eq_of_mem _ ⟨hy, hN⟩⟩⟩
  have h1 := hH.add_mul_sub_le haN (fun t ht ↦ hg t ht.1) (fun t ht ↦ hg'0 t ht.1) a (u y)
  rw [clampTo_of_mem ⟨le_rfl, haN⟩, hH.eq_of_mem a ⟨le_rfl, haN⟩] at h1
  exact (add_nonneg (Real.rpow_nonneg ha.le _)
    (mul_nonneg (hg0 a le_rfl) (sub_nonneg.2 hy))).trans h1

/-- **The reverse Hölder inequality for powers**: if `u ≥ a > 0` is a subsolution on `Q_R(z)` and
`s ≥ 2`, then `⨍_{Q_ρ} u^{sχ} ≤ (C (R/(R − ρ))² ⨍_{Q_R} u^s)^χ` for `R/2 ≤ ρ < R`, with
`χ = 1 + 2/d` and a constant that does not depend on `s` and `a`. -/
theorem exists_reverse_holder_rpow (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {B ρ R a s : ℝ}
      {z : ℝ × EuclideanSpace ℝ (Fin d)},
      IsWeakSubsolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → 0 < a → (∀ᵐ y ∂volume.restrict (cylinder z R), a ≤ u y) → 2 ≤ s →
      0 < R → R / 2 ≤ ρ → ρ < R →
      ⨍⁻ y in cylinder z ρ, ENNReal.ofReal (u y) ^ (s * (1 + 2 / (d : ℝ))) ≤
        (ENNReal.ofReal (C * (R / (R - ρ)) ^ 2) *
          ⨍⁻ y in cylinder z R, ENNReal.ofReal (u y) ^ s) ^ (1 + 2 / (d : ℝ)) := by
  obtain ⟨C, hC, hRH⟩ := exists_reverse_holder d hlam Lam κ
  refine ⟨C, hC, fun {A b u Du B ρ R a s z} hu hA hκ ha hua hs hR hρ hρR ↦ ?_⟩
  set χ : ℝ := 1 + 2 / (d : ℝ) with hχ
  have hχ0 : 0 ≤ χ := by positivity
  set q := s / 2 with hq
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hsub : cylinder z ρ ⊆ cylinder z R := cylinder_subset_cylinder z (by linarith) hρR.le
  have hex (N : ℕ) := exists_truncated_rpow (N := a + (N + 1 : ℝ)) hu hA
    (volume_cylinder_ne_top _ _ _ _) ha (by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]) hq1
  choose v Dv hv hvu using hex
  set M := (ENNReal.ofReal (C * (R / (R - ρ)) ^ 2) *
    ⨍⁻ y in cylinder z R, ENNReal.ofReal (u y) ^ s) ^ χ with hM
  have hbound (N : ℕ) : ⨍⁻ y in cylinder z ρ, ENNReal.ofReal (v N y) ^ (2 * χ) ≤ M := by
    refine (hRH (hv N) hA hκ hR hρ hρR).trans
      (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) hχ0)
    refine laverage_mono_ae ?_
    filter_upwards [hua] with y h3
    have h4 : 0 ≤ u y := ha.le.trans h3
    calc ENNReal.ofReal (v N y) ^ (2 : ℝ) ≤ ENNReal.ofReal (u y ^ q) ^ (2 : ℝ) := by
          gcongr
          exact (hvu N y h3).2.1
      _ = _ := by
          rw [← ENNReal.ofReal_rpow_of_nonneg h4 hq0, ← ENNReal.rpow_mul, hq,
            div_mul_cancel₀ s two_ne_zero]
  have hfatou : ∫⁻ y in cylinder z ρ, ENNReal.ofReal (u y) ^ (s * χ) ≤
      liminf (fun N ↦ ∫⁻ y in cylinder z ρ, ENNReal.ofReal (v N y) ^ (2 * χ)) atTop := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' fun N ↦ ?_)
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hua] with y h3
      have h4 : 0 ≤ u y := ha.le.trans h3
      refine le_of_eq (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      filter_upwards [eventually_ge_atTop ⌈u y⌉₊] with N hN
      have h5 : u y ≤ a + (N + 1 : ℝ) := by
        have : u y ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
        linarith
      rw [(hvu N y h3).2.2 h5, ← ENNReal.ofReal_rpow_of_nonneg h4 hq0, ← ENNReal.rpow_mul]
      congr 1
      rw [hq]
      ring
    · have h1 := (hv N).1.memLp.aestronglyMeasurable.aemeasurable
      rw [← restrict_cylinder] at h1
      exact ((h1.mono_measure (Measure.restrict_mono hsub le_rfl)).ennreal_ofReal).pow_const _
  obtain ⟨hV0, hVt⟩ := volume_cylinder_ne_zero_and_ne_top z (show 0 < ρ by linarith)
  have h6 (N : ℕ) : ∫⁻ y in cylinder z ρ, ENNReal.ofReal (v N y) ^ (2 * χ) ≤
      M * volume (cylinder z ρ) := by
    have h7 := hbound N
    rw [setLAverage_eq] at h7
    exact (ENNReal.div_le_iff hV0 hVt).1 h7
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul (hfatou.trans ?_)
  exact (liminf_le_liminf (Eventually.of_forall h6)).trans_eq (liminf_const _)

/-- **Moser's iteration for positive subsolutions**: if `u ≥ a > 0` is a subsolution on `Q_R(z)`,
then `u² ≤ C ⨍_{Q_R} u²` almost everywhere on `Q_{R/2}(z)`, with a constant that does not depend
on `a`. -/
theorem exists_ae_rpow_two_le_of_pos (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {B R a : ℝ}
      {z : ℝ × EuclideanSpace ℝ (Fin d)},
      IsWeakSubsolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → 0 < a → (∀ᵐ y ∂volume.restrict (cylinder z R), a ≤ u y) → 0 < R →
      ∀ᵐ y ∂volume.restrict (cylinder z (R / 2)), ENNReal.ofReal (u y) ^ (2 : ℝ) ≤
        ENNReal.ofReal C * ⨍⁻ y in cylinder z R, ENNReal.ofReal (u y) ^ (2 : ℝ) := by
  obtain ⟨C₁, hC₁, hRH⟩ := exists_reverse_holder_rpow d hlam Lam κ
  set χ : ℝ := 1 + 2 / (d : ℝ) with hχ
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hχ1 : 1 < χ := by
    have : 0 < 2 / (d : ℝ) := by positivity
    linarith
  obtain ⟨C, hC, hit⟩ := exists_ae_le_of_reverse_holder (χ := χ) (K := 16 * C₁ + 1)
    (a := 4) hχ1 (by linarith) (by norm_num)
  refine ⟨C, hC, fun {A b u Du B R a z} hu hA hκ ha hua hR ↦ ?_⟩
  -- the radii
  set r : ℕ → ℝ := fun n ↦ R / 2 + R / 2 * (1 / 2) ^ n with hr
  have hpow (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow0 (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := by positivity
  have hr0 : r 0 = R := by
    simp only [hr, pow_zero]
    ring
  have hrR (n : ℕ) : r n ≤ R := by
    have := mul_le_mul_of_nonneg_left (hpow n) (by linarith : 0 ≤ R / 2)
    simp only [hr]
    linarith
  have hrh (n : ℕ) : R / 2 < r n := by
    have := mul_pos (by linarith : 0 < R / 2) (hpow0 n)
    simp only [hr]
    linarith
  have hrp (n : ℕ) : 0 < r n := by linarith [hrh n]
  have hdiff (n : ℕ) : r n - r (n + 1) = R / 4 * (1 / 2) ^ n := by
    simp only [hr, pow_succ]
    ring
  have hum := hu.1.memLp.aestronglyMeasurable.aemeasurable
  rw [← restrict_cylinder] at hum
  have h1 := hit (μ := volume) (S := cylinder z (R / 2)) (B := fun n ↦ cylinder z (r n))
    (f := fun y ↦ ENNReal.ofReal (u y) ^ (2 : ℝ))
    (fun n ↦ cylinder_subset_cylinder z (by linarith) (hrh n).le)
    (fun n ↦ cylinder_subset_cylinder z (hrp n).le ((hrR n).trans hr0.ge))
    (volume_cylinder_ne_zero_and_ne_top z (hrp 0)).2
    ((hum.mono_measure (Measure.restrict_mono (cylinder_subset_cylinder z (by linarith)
      (by linarith)) le_rfl)).ennreal_ofReal.pow_const _) fun n ↦ ?_
  · simpa only [hr0] using h1
  · have hpos : 0 < r n - r (n + 1) := by
      rw [hdiff]
      positivity
    have hsq : r n ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hrp n).le (hrR n) 2
    have hle : openBall z.2 (r n) ≤ openBall z.2 R := ball_subset_ball (hrR n)
    have h2 := hRH (hu.mono (by linarith) le_rfl hle)
      (hA.mono (timeCylinder_mono (by linarith) le_rfl hle))
      ((mul_le_mul_of_nonneg_left (hrR n) hA.bound_nonneg).trans hκ) ha
      (ae_restrict_of_ae_restrict_of_subset (cylinder_subset_cylinder z (hrp n).le (hrR n)) hua)
      (s := 2 * χ ^ n) (by linarith [one_le_pow₀ hχ1.le (n := n)]) (hrp n) (ρ := r (n + 1))
      (by linarith [hrh (n + 1), hrR n]) (by linarith)
    simp only [← ENNReal.rpow_mul]
    rw [pow_succ, ← mul_assoc]
    refine h2.trans (ENNReal.rpow_le_rpow (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      (by linarith))
    rw [hdiff]
    have h4 : r n / (R / 4 * (1 / 2) ^ n) ≤ 4 * 2 ^ n := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by
        rw [← mul_pow]
        norm_num
      calc r n ≤ R * (2 ^ n * (1 / 2) ^ n) := by rw [h5, mul_one]; exact hrR n
        _ = _ := by ring
    have h6 : 0 ≤ r n / (R / 4 * (1 / 2) ^ n) := div_nonneg (hrp n).le (by positivity)
    have h7 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
      rw [← mul_pow]
      norm_num
    calc C₁ * (r n / (R / 4 * (1 / 2) ^ n)) ^ 2 ≤ C₁ * (4 * 2 ^ n) ^ 2 := by gcongr
      _ = 16 * C₁ * 4 ^ n := by rw [h7]; ring
      _ ≤ _ := by
        have : (0 : ℝ) < 4 ^ n := by positivity
        linarith

/-- **Positive subsolutions close to `u₊`**: for `δ > 0` there is a subsolution `v ≥ δ` with
`u₊ ≤ v ≤ u₊ + 2δ`. -/
private theorem exists_pos_subsolution {T₀ T₁ lam Lam B δ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : IsWeakSubsolution T₀ T₁ Ω A b 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hQ : volume (timeCylinder T₀ T₁ Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) ≠ ⊤) (hδ : 0 < δ) :
    ∃ v Dv, IsWeakSubsolution T₀ T₁ Ω A b 0 0 v Dv ∧
      ∀ y, δ ≤ v y ∧ max (u y) 0 ≤ v y ∧ v y ≤ max (u y) 0 + 2 * δ := by
  have hG (t : ℝ) : HasDerivAt (fun t ↦ (t + δ) ^ 2 / (4 * δ) + δ) ((t + δ) / (2 * δ)) t := by
    have h1 := ((((hasDerivAt_id t).add_const δ).pow 2).div_const (4 * δ)).add_const δ
    refine h1.congr_deriv ?_
    simp only [id]
    field_simp
    norm_num
    ring
  have hg (t : ℝ) : HasDerivAt (fun t ↦ (t + δ) / (2 * δ)) (1 / (2 * δ)) t :=
    ((hasDerivAt_id t).add_const δ).div_const (2 * δ)
  have hδδ : -δ ≤ δ := by linarith
  obtain ⟨H, hH⟩ := exists_isConvexExtension hδδ (fun t _ ↦ hG t)
    fun t _ ↦ (hg t).continuousAt.continuousWithinAt
  have hg'0 : (0 : ℝ) ≤ 1 / (2 * δ) := by positivity
  refine ⟨_, _, hu.comp_convex hA hQ hδδ hH (fun t _ ↦ hg t) continuousOn_const
    (fun t ht ↦ div_nonneg (by linarith [ht.1]) (by positivity)) fun _ _ ↦ hg'0, fun y ↦ ?_⟩
  have htan := hH.add_mul_sub_le hδδ (fun t _ ↦ hg t) fun _ _ ↦ hg'0
  have e1 : H δ = 2 * δ := by
    rw [hH.eq_of_mem δ ⟨hδδ, le_rfl⟩]
    field_simp
    ring
  have e2 : H (-δ) = δ := by
    rw [hH.eq_of_mem (-δ) ⟨le_rfl, hδδ⟩]
    simp
  set t := u y
  have h1 := htan (-δ) t
  rw [clampTo_of_mem ⟨le_rfl, hδδ⟩, e2, neg_add_cancel, zero_div, zero_mul, add_zero] at h1
  have h2 := htan δ t
  rw [clampTo_of_mem ⟨hδδ, le_rfl⟩, e1, ← two_mul, div_self (by positivity), one_mul] at h2
  refine ⟨h1, max_le (by linarith) (hδ.le.trans h1), ?_⟩
  rcases le_total t δ with h3 | h3
  · have h4 := htan t δ
    rw [e1] at h4
    have h5 : 0 ≤ (clampTo (-δ) δ t + δ) / (2 * δ) :=
      div_nonneg (by linarith [(clampTo_mem hδδ t).1]) (by positivity)
    linarith [mul_nonneg h5 (sub_nonneg.2 h3), le_max_right t 0]
  · have h4 := htan t δ
    have h5 : clampTo (-δ) δ t = δ := by
      rw [clampTo, max_eq_left (by linarith), min_eq_right h3]
    rw [e1, h5, ← two_mul, div_self (by positivity), one_mul] at h4
    linarith [le_max_left t 0]

/-- **Local boundedness, by Moser's iteration**: if `u` is a subsolution on `Q_R(z)`, then
`u₊² ≤ C ⨍_{Q_R} u₊²` almost everywhere on `Q_{R/2}(z)`. The constant depends only on the dimension,
the ellipticity constants and a bound `κ` of `B R`. -/
theorem exists_ae_rpow_two_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {B R : ℝ}
      {z : ℝ × EuclideanSpace ℝ (Fin d)},
      IsWeakSubsolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → 0 < R →
      ∀ᵐ y ∂volume.restrict (cylinder z (R / 2)), ENNReal.ofReal (u y) ^ (2 : ℝ) ≤
        ENNReal.ofReal C * ⨍⁻ y in cylinder z R, ENNReal.ofReal (u y) ^ (2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_ae_rpow_two_le_of_pos d hlam Lam κ
  refine ⟨C * 2, by positivity, fun {A b u Du B R z} hu hA hκ hR ↦ ?_⟩
  set I := ⨍⁻ y in cylinder z R, ENNReal.ofReal (u y) ^ (2 : ℝ) with hI
  obtain ⟨hV0, hVt⟩ := volume_cylinder_ne_zero_and_ne_top z hR
  have key (n : ℕ) : ∀ᵐ y ∂volume.restrict (cylinder z (R / 2)), ENNReal.ofReal (u y) ^ (2 : ℝ) ≤
      ENNReal.ofReal C * (2 * (I + ENNReal.ofReal (2 * (1 / (n + 1 : ℝ))) ^ (2 : ℝ))) := by
    set δ : ℝ := 1 / (n + 1 : ℝ) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨v, Dv, hv, hvb⟩ := exists_pos_subsolution hu hA (volume_cylinder_ne_top _ _ _ _) hδ0
    filter_upwards [h hv hA hκ hδ0 (ae_of_all _ fun y ↦ (hvb y).1) hR] with y hy
    have hle : ENNReal.ofReal (u y) ≤ ENNReal.ofReal (v y) :=
      ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (hvb y).2.1)
    refine ((ENNReal.rpow_le_rpow hle zero_le_two).trans hy).trans (mul_le_mul' le_rfl ?_)
    calc ⨍⁻ y in cylinder z R, ENNReal.ofReal (v y) ^ (2 : ℝ)
        ≤ ⨍⁻ y in cylinder z R, 2 * (ENNReal.ofReal (u y) ^ (2 : ℝ) +
            ENNReal.ofReal (2 * δ) ^ (2 : ℝ)) := by
          refine laverage_mono_ae (.of_forall fun w ↦ ?_)
          have h2 : ENNReal.ofReal (v w) ≤ ENNReal.ofReal (u w) + ENNReal.ofReal (2 * δ) := by
            refine (ENNReal.ofReal_le_ofReal (hvb w).2.2).trans ?_
            rw [ENNReal.ofReal_add (le_max_right _ _) (by positivity), ENNReal.ofReal_max,
              ENNReal.ofReal_zero, max_eq_left (by simp)]
          refine (ENNReal.rpow_le_rpow h2 zero_le_two).trans
            ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ one_le_two).trans_eq ?_)
          norm_num [show (2 : ℝ) - 1 = 1 by norm_num]
      _ = _ := by
          rw [setLAverage_eq, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_add_right _ measurable_const, setLIntegral_const, hI, setLAverage_eq,
            mul_div_assoc, ENNReal.add_div, ENNReal.mul_div_cancel_right hV0 hVt]
  filter_upwards [ae_all_iff.2 key] with y hy
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal C *
      (2 * (I + ENNReal.ofReal (2 * (1 / (n + 1 : ℝ))) ^ (2 : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal C * (2 * (I + 0)))) := by
    refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add ?_)
      (Or.inr ENNReal.ofNat_ne_top)) (Or.inr ENNReal.ofReal_ne_top)
    have h1 := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
    rw [mul_zero, ENNReal.ofReal_zero] at h1
    have h2 := ((ENNReal.continuous_rpow_const (y := 2)).tendsto 0).comp h1
    rwa [ENNReal.zero_rpow_of_pos two_pos] at h2
  refine (ge_of_tendsto' hlim hy).trans_eq ?_
  rw [add_zero, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_ofNat, mul_assoc]

end Moser

end EllipticRegularity.Parabolic
