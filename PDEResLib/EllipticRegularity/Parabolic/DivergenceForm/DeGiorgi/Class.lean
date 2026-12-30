import PDEResLib.EllipticRegularity.Elliptic.Energy.Class
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.DeGiorgi.Energy
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Cylinder
import PDEResLib.EllipticRegularity.Parabolic.Euclidean.Setting
import PDEResLib.EllipticRegularity.Parabolic.Energy.ScaledGradient
import PDEResLib.Toolkit.Calculus.Cutoffs.ConcentricBallCutoff

/-!
# Weak solutions of parabolic equations belong to the parabolic De Giorgi classes

Weak subsolutions of `∂ₜu − ∇·(A ∇u) + b·∇u ≤ 0` belong to the class `PDG⁺`, supersolutions to
`PDG⁻`, and solutions to `PDG`.

## Main definitions

* `gradScale lam`: the factor `√(min(lam, 1))` of the gradient.
* `pdgConst C₀ lam Lam κ`: the constant of the class.

## Main results

* `exists_memPDGPlus_of_isWeakSubsolution`, `exists_memPDGMinus_of_isWeakSupersolution`.
* `MemL2H1.mem_adm`: the admissibility of `(u, √(min(lam, 1)) |∇u|)`.
* `exists_mem_pdgClass_of_isWeakSolution`: a weak solution is in the parabolic De Giorgi class.

## Implementation notes

The drift enters through a bound `κ ≥ B R`, as in the elliptic case.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapters II and III.
* E. DiBenedetto, *Degenerate Parabolic Equations*, Springer, 1993, Chapter II.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- The factor `√(min(lam, 1))` that normalizes the gradient in the energy estimate. -/
def gradScale (lam : ℝ) : ℝ := √(min lam 1)

/-- The factor of the gradient is positive. -/
theorem gradScale_pos {lam : ℝ} (hlam : 0 < lam) : 0 < gradScale lam :=
  Real.sqrt_pos.2 (lt_min hlam one_pos)

/-- The square of the factor of the gradient is at most the ellipticity constant. -/
theorem sq_gradScale_le {lam : ℝ} (hlam : 0 < lam) : gradScale lam ^ 2 ≤ lam := by
  rw [gradScale, Real.sq_sqrt (lt_min hlam one_pos).le]
  exact min_le_left _ _

/-- The constant of the parabolic De Giorgi class of an equation; `C₀` is the constant of the cutoff
functions. -/
def pdgConst (C₀ lam Lam κ : ℝ) : ℝ := 8 * Lam ^ 2 / lam * C₀ ^ 2 + 2 * κ ^ 2 / lam

/-- The constant of the parabolic De Giorgi class is nonnegative. -/
theorem pdgConst_nonneg {C₀ lam Lam κ : ℝ} (hlam : 0 < lam) : 0 ≤ pdgConst C₀ lam Lam κ := by
  unfold pdgConst
  positivity

/-- The energy setting of a parabolic equation with ellipticity constant `lam`. -/
def equationSetting (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) :
    ParabolicEnergySetting (EuclideanSpace ℝ (Fin d)) volume :=
  (euclideanParabolic d).scaleGrad (gradScale lam) (gradScale_pos hlam)

/-- Comparison of integrals over two sets, when the integrand vanishes outside the second one. -/
theorem setLIntegral_le_of_le_indicator {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) {g h : X → ℝ≥0∞}
    (hgh : ∀ x ∈ s, g x ≤ t.indicator h x) : ∫⁻ x in s, g x ∂ν ≤ ∫⁻ x in t, h x ∂ν :=
  (setLIntegral_mono' hs hgh).trans
    ((setLIntegral_le_lintegral _ _).trans_eq (lintegral_indicator ht _))

variable {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
  {lam Lam B κ R : ℝ} {z : ℝ × EuclideanSpace ℝ (Fin d)}

/-- The energy estimate between two times on concentric balls, for a given cutoff function. -/
private theorem energy_ball {C₀ ρ r : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hlam : 0 < lam) (hB : 0 ≤ B)
    (hκ : B * R ≤ κ) (hrR : r ≤ R) (hu : Measurable u) (hρ : 0 < ρ) (hρr : ρ < r)
    (hr : ball x₀ r ⊆ ball z.2 R) (hηr : tsupport η ⊆ ball x₀ r)
    (hη1 : ∀ x ∈ ball x₀ ρ, η x = 1) (hηI : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hDη : ∀ x, ‖fderiv ℝ η x‖ ≤ C₀ / (r - ρ)) (k t₁ t₂ : ℝ)
    (h : (∫⁻ x in ball z.2 R, ENNReal.ofReal (η x ^ 2 * max (u (t₂, x) - k) 0 ^ 2)) +
        ∫⁻ y in Ioc t₁ t₂ ×ˢ ball z.2 R,
          ENNReal.ofReal (lam * (η y.2 ^ 2 * ‖{z | k < u z}.indicator Du y‖ ^ 2)) ≤
      (∫⁻ x in ball z.2 R, ENNReal.ofReal (η x ^ 2 * max (u (t₁, x) - k) 0 ^ 2)) +
        ∫⁻ y in Ioc t₁ t₂ ×ˢ ball z.2 R,
          ENNReal.ofReal ((8 * Lam ^ 2 / lam * ‖fderiv ℝ η y.2‖ ^ 2 +
            2 * B ^ 2 / lam * η y.2 ^ 2) * max (u y - k) 0 ^ 2)) :
    (∫⁻ x in ball x₀ ρ, ENNReal.ofReal (max (u (t₂, x) - k) 0 ^ 2)) +
        ∫⁻ y in Ioc t₁ t₂ ×ˢ ball x₀ ρ ∩ {y | k < u y},
          ENNReal.ofReal ((gradScale lam * ‖Du y‖) ^ 2) ≤
      (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u (t₁, x) - k) 0 ^ 2)) +
        ENNReal.ofReal (pdgConst C₀ lam Lam κ * (r - ρ) ^ (-2 : ℝ)) *
          ∫⁻ y in Ioc t₁ t₂ ×ˢ ball x₀ r, ENNReal.ofReal (max (u y - k) 0 ^ 2) := by
  have hd : 0 < r - ρ := sub_pos.2 hρr
  have hsub : ball x₀ ρ ⊆ ball z.2 R := (ball_subset_ball hρr.le).trans hr
  have hη0 : ∀ x ∉ ball x₀ r, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hηr h)
  have hηD0 : ∀ x ∉ ball x₀ r, fderiv ℝ η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hηr (tsupport_fderiv_subset ℝ h))
  have hκ0 : 0 ≤ κ := (mul_nonneg hB ((hρ.trans hρr).le.trans hrR)).trans hκ
  refine (add_le_add ?_ ?_).trans (h.trans (add_le_add ?_ ?_))
  · refine (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_).trans (lintegral_mono_set hsub)
    rw [hη1 x hx, one_pow, one_mul]
  · refine (setLIntegral_mono' ((measurableSet_Ioc.prod measurableSet_ball).inter
      (measurableSet_lt measurable_const hu)) fun y hy ↦ ?_).trans
      (lintegral_mono_set (inter_subset_left.trans (prod_mono Subset.rfl hsub)))
    rw [hη1 y.2 hy.1.2, indicator_of_mem hy.2, one_pow, one_mul, mul_pow]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (sq_gradScale_le hlam) (sq_nonneg _))
  · refine setLIntegral_le_of_le_indicator (s := ball z.2 R) (t := ball x₀ r)
      measurableSet_ball measurableSet_ball fun x _ ↦ ?_
    by_cases hx : x ∈ ball x₀ r
    · rw [indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) ?_)
      exact pow_le_one₀ (hηI x).1 (hηI x).2
    · rw [hη0 x hx]
      simp
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_le_of_le_indicator (s := Ioc t₁ t₂ ×ˢ ball z.2 R)
      (t := Ioc t₁ t₂ ×ˢ ball x₀ r) (measurableSet_Ioc.prod measurableSet_ball)
      (measurableSet_Ioc.prod measurableSet_ball) fun y hyR ↦ ?_
    by_cases hy : y ∈ Ioc t₁ t₂ ×ˢ ball x₀ r
    · rw [indicator_of_mem hy, ← ENNReal.ofReal_mul (mul_nonneg (pdgConst_nonneg hlam)
        (by positivity))]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have e1 : ‖fderiv ℝ η y.2‖ ^ 2 ≤ C₀ ^ 2 / (r - ρ) ^ 2 := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hDη _) 2
      have e2 : B ^ 2 * η y.2 ^ 2 ≤ κ ^ 2 / (r - ρ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : B * (r - ρ) ≤ κ :=
          (mul_le_mul_of_nonneg_left (by linarith) hB).trans hκ
        calc B ^ 2 * η y.2 ^ 2 * (r - ρ) ^ 2 ≤ B ^ 2 * 1 * (r - ρ) ^ 2 := by
              gcongr
              exact pow_le_one₀ (hηI _).1 (hηI _).2
          _ = (B * (r - ρ)) ^ 2 := by ring
          _ ≤ κ ^ 2 := pow_le_pow_left₀ (mul_nonneg hB hd.le) h1 2
      rw [Real.rpow_neg hd.le, Real.rpow_two, pdgConst]
      calc 8 * Lam ^ 2 / lam * ‖fderiv ℝ η y.2‖ ^ 2 + 2 * B ^ 2 / lam * η y.2 ^ 2
          = 8 * Lam ^ 2 / lam * ‖fderiv ℝ η y.2‖ ^ 2 + 2 / lam * (B ^ 2 * η y.2 ^ 2) := by ring
        _ ≤ 8 * Lam ^ 2 / lam * (C₀ ^ 2 / (r - ρ) ^ 2) + 2 / lam * (κ ^ 2 / (r - ρ) ^ 2) := by
            gcongr
        _ = _ := by ring
    · have hx : y.2 ∉ ball x₀ r := fun hx ↦ hy ⟨hyR.1, hx⟩
      rw [hη0 _ hx, hηD0 _ hx]
      simp

/-- **Weak subsolutions are in `PDG⁺`** on the cylinder `Q_R(z)`, with a constant depending only on
the dimension, the ellipticity constants and a bound `κ` of `B R`. The gradient is normalized by
`gradScale lam`. -/
theorem exists_memPDGPlus_of_isWeakSubsolution (d : ℕ+) :
    ∃ C₀ : ℝ, ∀ {lam : ℝ} (hlam : 0 < lam) (Lam B κ : ℝ)
      (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < R →
      Measurable u → IsWeakSubsolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → MemPDGPlus (equationSetting d hlam) (pdgConst C₀ lam Lam κ) z R u
        (fun y ↦ gradScale lam * ‖Du y‖) := by
  obtain ⟨C₀, -, hC⟩ := exists_cutoff_ball (E := EuclideanSpace ℝ (Fin d))
  refine ⟨C₀, fun {lam} hlam Lam B κ z R A b u Du hR hum h hA hκ x₀ r hr ρ hρ hρr k ↦ ?_⟩
  change ball x₀ r ⊆ ball z.2 R at hr
  obtain ⟨η, hη, hηc, hηr, hη1, hηI, hDη⟩ := hC x₀ hρ.le hρr
  obtain ⟨S, hS, hST, hle⟩ := h.exists_forall_energy_le hA (volume_cylinder_ne_top _ _ _ _) hη hηc
    (hηr.trans hr) (fun x ↦ (hηI x).1) k
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hS
  refine hS.mono fun t₁ ht₁ ↦ ?_
  have hsub : Ioc t₁ z.1 ⊆ Ioc (z.1 - R ^ 2) z.1 := Ioc_subset_Ioc_left (hST ht₁).1.le
  have hS₂ : ∀ᵐ t₂ ∂volume.restrict (Ioc t₁ z.1), t₂ ∈ S ∧ t₂ ∈ Ioc t₁ z.1 :=
    (ae_restrict_of_ae_restrict_of_subset hsub hS).and (ae_restrict_mem measurableSet_Ioc)
  refine hS₂.mono fun t₂ ht₂ ↦ ?_
  exact energy_ball hlam hA.bound_nonneg hκ (radius_le_of_ball_subset hR hr) hum hρ hρr hr hηr hη1
    hηI hDη k t₁ t₂ (hle t₁ ht₁ t₂ ht₂.1 ht₂.2.1.le)

/-- **Admissibility** of a function in `L²(H¹)` with the length of its spatial differential, on the
cylinder `Q_R(z)`. -/
theorem MemL2H1.mem_adm (hlam : 0 < lam) (hR : 0 < R) (hu : Measurable u) (hDu : Measurable Du)
    (h : MemL2H1 (z.1 - R ^ 2) z.1 (openBall z.2 R) u Du) :
    (u, fun y ↦ gradScale lam * ‖Du y‖) ∈ (equationSetting d hlam).adm z R := by
  have hset : (volume.prod volume).restrict (parabolicCyl (euclideanBallFamily d) z R) =
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
        (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) := by
    rw [parabolicCyl, max_eq_left hR.le, restrict_timeCylinder, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rfl
  have hfin {G : Type _} [NormedAddCommGroup G] {W : ℝ × EuclideanSpace ℝ (Fin d) → G}
      (hW : MemLp W 2 (volume.restrict (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)))) :
      ∫⁻ y in parabolicCyl (euclideanBallFamily d) z R, ENNReal.ofReal (‖W y‖ ^ 2)
        ∂(volume.prod volume) < ⊤ := by
    rw [hset]
    exact hW.norm.integrable_sq.lintegral_lt_top
  refine ⟨fun y ↦ ‖Du y‖, ⟨hu, hDu.norm, fun y ↦ norm_nonneg _, ?_, hfin h.memLp_deriv, ?_⟩, rfl⟩
  · simpa only [Real.norm_eq_abs, sq_abs] using hfin h.memLp
  · rw [max_eq_left hR.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [h.ae_memWkp] with t ht
    refine ⟨by simpa using ht.1, ?_, fun y ↦ norm_nonneg _⟩
    filter_upwards [ht.2] with x hx
    rw [hx]

/-- **Weak supersolutions are in `PDG⁻`**, with the constant of the class of subsolutions. -/
theorem exists_memPDGMinus_of_isWeakSupersolution (d : ℕ+) :
    ∃ C₀ : ℝ, ∀ {lam : ℝ} (hlam : 0 < lam) (Lam B κ : ℝ)
      (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < R →
      Measurable u → IsWeakSupersolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → MemPDGMinus (equationSetting d hlam) (pdgConst C₀ lam Lam κ) z R u
        (fun y ↦ gradScale lam * ‖Du y‖) := by
  obtain ⟨C₀, hC⟩ := exists_memPDGPlus_of_isWeakSubsolution d
  refine ⟨C₀, fun {lam} hlam Lam B κ z R A b u Du hR hum h hA hκ ↦ ?_⟩
  have h1 := (hC hlam Lam B κ z R A b (-u) (-Du) hR hum.neg (by simpa using h.neg) hA hκ).neg
  simpa using h1

/-- **Weak solutions are in the parabolic De Giorgi class** on the cylinder `Q_R(z)`, if they and
their spatial differentials are measurable. -/
theorem exists_mem_pdgClass_of_isWeakSolution (d : ℕ+) :
    ∃ C₀ : ℝ, ∀ {lam : ℝ} (hlam : 0 < lam) (Lam B κ : ℝ)
      (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < R →
      Measurable u → Measurable Du →
      IsWeakSolution (z.1 - R ^ 2) z.1 (openBall z.2 R) A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder (z.1 - R ^ 2) z.1 (openBall z.2 R)) lam Lam B A b →
      B * R ≤ κ → u ∈ pdgClass (equationSetting d hlam) (pdgConst C₀ lam Lam κ) z R := by
  obtain ⟨C₀, hC⟩ := exists_memPDGPlus_of_isWeakSubsolution d
  refine ⟨C₀, fun {lam} hlam Lam B κ z R A b u Du hR hum hDum h hA hκ ↦
    ⟨_, h.1.mem_adm hlam hR hum hDum,
      hC hlam Lam B κ z R A b u Du hR hum h.isWeakSubsolution hA hκ, ?_⟩⟩
  have h1 := (hC hlam Lam B κ z R A b (-u) (-Du) hR hum.neg
    (by simpa using h.neg.isWeakSubsolution) hA hκ).neg
  simpa using h1

end EllipticRegularity.Parabolic
