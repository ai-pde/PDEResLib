import PDEResLib.EllipticRegularity.Parabolic.Energy.Boundedness
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.DeGiorgi.Class
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Harnack
import PDEResLib.EllipticRegularity.Parabolic.Energy.Oscillation

/-!
# The regularity of weak solutions of parabolic equations by De Giorgi's method

The theorems of De Giorgi and Nash for `∂ₜu − ∇·(A ∇u) + b·∇u = 0` with bounded measurable
coefficients, on the backward cylinders `Q_R(t, x) = (t − R², t] × B_R(x)`.

## Main results

* `exists_ae_le_of_isWeakSubsolution`: **local boundedness** from above of weak subsolutions.
* `exists_ae_abs_le_of_isWeakSolution`: local boundedness of weak solutions.
* `exists_solutionsBoundedBelow`: the lower bound from the past, from De Giorgi's second lemma.
* `exists_holder_representative_of_isWeakSolution`: the **De Giorgi–Nash theorem** for parabolic
  equations, with a scale-invariant estimate.
* `exists_harnack_of_isWeakSolution`: the **parabolic Harnack inequality**.

## Implementation notes

The constants depend only on the dimension, the ellipticity constants and a bound `κ` of `B R`.

## References

* J. Nash, *Continuity of solutions of parabolic and elliptic equations*, American Journal of
  Mathematics 80 (1958), 931–954.
* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapters II and III.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- **Local boundedness of weak subsolutions**: if `∂ₜu − ∇·(A ∇u) + b·∇u ≤ 0` on
`(T₀, T₁) × Ω`, then on every cylinder `Q_R(z)` in it
`ess sup_{Q_{R/2}(z)} u ≤ k + C (⨍_{Q_R(z)} (u − k)₊²)^{1/2}`. The constant `C` depends only on the
dimension, the ellipticity constants and a bound `κ` of `B R`. -/
theorem exists_ae_le_of_isWeakSubsolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSubsolution T₀ T₁ Ω A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
      ball z.2 R ⊆ Ω → B * R ≤ κ → ∀ k : ℝ, ∀ᵐ y ∂volume.restrict (cylinder z (R / 2)),
        u y ≤ k + C * ((⨍⁻ y' in cylinder z R,
          ENNReal.ofReal (max (u y' - k) 0 ^ 2)) ^ (1 / 2 : ℝ)).toReal := by
  obtain ⟨C₀, hC₀⟩ := exists_memPDGPlus_of_isWeakSubsolution d
  obtain ⟨C, hC, h⟩ := ae_le_add_of_memPDGPlus (equationSetting d hlam)
    (pdgConst_nonneg (C₀ := C₀) (Lam := Lam) (κ := κ) hlam)
  refine ⟨C, hC, fun T₀ T₁ Ω A b u Du B hu hA z R hR h0 h1 hΩ hκ k ↦ ?_⟩
  have hsub := timeCylinder_mono h0 h1 (show openBall z.2 R ≤ Ω from hΩ)
  obtain ⟨v, Dv, hv, hDv, huv, -, hvs⟩ :=
    (hu.mono h0 h1 (show openBall z.2 R ≤ Ω from hΩ)).exists_measurable
  have key : ∀ᵐ y ∂volume.restrict (cylinder z (R / 2)), v y ≤ k + C * ((⨍⁻ y' in cylinder z R,
      ENNReal.ofReal (max (v y' - k) 0 ^ 2)) ^ (1 / 2 : ℝ)).toReal := by
    have := h z R hR v _ (hvs.1.mem_adm hlam hR hv hDv)
      (hC₀ hlam Lam B κ z R A b v Dv hR hv hvs (hA.mono hsub) hκ) k
    rw [← parabolicCyl_eq_cylinder z hR.le, ← parabolicCyl_eq_cylinder z (half_pos hR).le]
    exact this
  rw [← restrict_cylinder] at huv
  have hav : ⨍⁻ y' in cylinder z R, ENNReal.ofReal (max (u y' - k) 0 ^ 2) =
      ⨍⁻ y' in cylinder z R, ENNReal.ofReal (max (v y' - k) 0 ^ 2) :=
    laverage_congr (huv.mono fun y hy ↦ by simp only [hy])
  rw [hav]
  filter_upwards [key, ae_restrict_of_ae_restrict_of_subset
    (cylinder_subset_cylinder z (half_pos hR).le (half_le_self hR.le)) huv] with y h2 h3
  rwa [h3]

/-- **Local boundedness of weak solutions**: if `∂ₜu − ∇·(A ∇u) + b·∇u = 0` on `(T₀, T₁) × Ω`, then
`ess sup_{Q_{R/2}(z)} |u| ≤ C (⨍_{Q_R(z)} u²)^{1/2}` on every cylinder `Q_R(z)` in it. -/
theorem exists_ae_abs_le_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSolution T₀ T₁ Ω A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
      ball z.2 R ⊆ Ω → B * R ≤ κ → ∀ᵐ y ∂volume.restrict (cylinder z (R / 2)),
        |u y| ≤ C * ((⨍⁻ y' in cylinder z R, ENNReal.ofReal (u y' ^ 2)) ^ (1 / 2 : ℝ)).toReal := by
  obtain ⟨C, hC, h⟩ := exists_ae_le_of_isWeakSubsolution d hlam Lam κ
  refine ⟨C, hC, fun T₀ T₁ Ω A b u Du B hu hA z R hR h0 h1 hΩ hκ ↦ ?_⟩
  have hsub := timeCylinder_mono h0 h1 (show openBall z.2 R ≤ Ω from hΩ)
  have hfin : ⨍⁻ y' in cylinder z R, ENNReal.ofReal (u y' ^ 2) ≠ ⊤ := by
    refine (setLAverage_lt_top ?_).ne
    rw [restrict_cylinder]
    exact (hu.1.mono h0 h1
      (show openBall z.2 R ≤ Ω from hΩ)).memLp.integrable_sq.lintegral_lt_top.ne
  have hle (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hv : ∀ y, v y ^ 2 = u y ^ 2) :
      ((⨍⁻ y' in cylinder z R, ENNReal.ofReal (max (v y' - 0) 0 ^ 2)) ^ (1 / 2 : ℝ)).toReal ≤
        ((⨍⁻ y' in cylinder z R, ENNReal.ofReal (u y' ^ 2)) ^ (1 / 2 : ℝ)).toReal := by
    refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin) ?_
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    refine laverage_mono_ae (.of_forall fun y ↦ ENNReal.ofReal_le_ofReal ?_)
    rw [sub_zero, ← hv y, ← sq_abs (v y)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2
  filter_upwards [h T₀ T₁ Ω A b u Du B hu.isWeakSubsolution hA z R hR h0 h1 hΩ hκ 0,
    h T₀ T₁ Ω A b (-u) (-Du) B (by simpa using hu.neg.isWeakSubsolution) hA z R hR h0 h1 hΩ hκ 0]
    with y h2 h3
  rw [zero_add] at h2 h3
  refine abs_le.2 ⟨?_, h2.trans (mul_le_mul_of_nonneg_left (hle u fun _ ↦ rfl) hC.le)⟩
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (hle (-u) fun y ↦ by simp) hC.le)
  simp only [Pi.neg_apply] at h4
  linarith

/-- **The lower bound from the past**, from De Giorgi's second lemma for the function `1 − u`. -/
theorem exists_solutionsBoundedBelow (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ SolutionsBoundedBelow d lam Lam κ μ₀ θ := by
  obtain ⟨C₀, hC₀⟩ := exists_mem_pdgClass_of_isWeakSolution d
  have hγ := pdgConst_nonneg (C₀ := C₀) (Lam := Lam) (κ := κ) hlam
  obtain ⟨θ, hθ, hθ1, h⟩ := measureToPointwise_pdgClass (equationSetting d hlam) hγ hμ₀
  refine ⟨θ, hθ, hθ1, fun z R A b u Du B hR hu hA hκ hu0 hinfo ↦ ?_⟩
  obtain ⟨v, Dv, hv, hDv, huv, hDuv, -⟩ := hu.isWeakSubsolution.exists_measurable
  have hvs := hu.congr_ae huv hDuv
  rw [← restrict_cylinder] at huv
  have hclass := isBallClass_pdgClass (equationSetting d hlam) (pdgConst C₀ lam Lam κ)
  have hmem := hclass.affine z R _ (hclass.neg _ _ v
    (hC₀ hlam Lam B κ z R A b v Dv hR hv hDv hvs hA hκ)) 1 1 zero_le_one
  have hpast : Ioc (z.1 - R ^ 2) (z.1 - R ^ 2 / 2) ×ˢ ball z.2 (R / 2) ⊆ cylinder z R :=
    prod_mono (Ioc_subset_Ioc_right (by linarith [sq_nonneg R])) (ball_subset_ball (by linarith))
  have hstep := h z R hR _ hmem ?_ ?_
  · change ∀ᵐ y ∂volume.restrict (parabolicCyl (euclideanBallFamily d) z (R / 4)), _ at hstep
    rw [parabolicCyl_eq_cylinder _ (by positivity)] at hstep
    filter_upwards [hstep, ae_restrict_of_ae_restrict_of_subset
      (cylinder_subset_cylinder _ (by positivity) (by linarith)) huv] with y h2 h3
    rw [h3]
    linarith
  · change ∀ᵐ y ∂volume.restrict (parabolicCyl (euclideanBallFamily d) z R), _
    rw [parabolicCyl_eq_cylinder _ hR.le]
    filter_upwards [huv, hu0] with y h2 h3
    rw [h2] at h3
    linarith
  · change ENNReal.ofReal μ₀ * volume (pastRegion (euclideanBallFamily d) z R) ≤ volume _
    rw [pastRegion, euclideanBallFamily_ball]
    refine hinfo.trans (measure_mono_ae ?_)
    filter_upwards [(ae_restrict_iff' (measurableSet_cylinder _ _)).1 huv] with y h1 h2
    refine ⟨h2.1, ?_⟩
    have h3 : 1 ≤ u y := h2.2
    rw [h1 (hpast h2.1)] at h3
    linarith

/-- **The De Giorgi–Nash theorem for parabolic equations**: if `∂ₜu − ∇·(A ∇u) + b·∇u = 0` on
`(T₀, T₁) × Ω` and `Q_R(z)` is contained in it, then `u` is a.e. equal on `Q_{R/4}(z)` to a function
`v` with `|v(x) − v(y)| ≤ C (δ(x, y)/R)^α (⨍_{Q_R(z)} u²)^{1/2}`, where `δ` is the parabolic
distance. The constants depend only on the dimension, the ellipticity constants and a bound `κ` of
`B R`. -/
theorem exists_holder_representative_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Lam κ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSolution T₀ T₁ Ω A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R → T₀ ≤ z.1 - R ^ 2 → z.1 ≤ T₁ →
      ball z.2 R ⊆ Ω → B * R ≤ κ → ∃ v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        u =ᵐ[volume.restrict (cylinder z (R / 4))] v ∧ ∀ x y, |v x - v y| ≤
          C * (parabolicDist x y / R) ^ α *
            ((⨍⁻ y' in cylinder z R, ENNReal.ofReal (u y' ^ 2)) ^ (1 / 2 : ℝ)).toReal := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_ae_abs_le_of_isWeakSolution d hlam Lam κ
  obtain ⟨θ, hθ, hθ1, hlow⟩ := exists_solutionsBoundedBelow d hlam Lam κ (μ₀ := 1 / 2)
    (by norm_num)
  obtain ⟨α, C₂, hα, hC₂, hosc⟩ := hlow.exists_oscillationDecay hθ hθ1
  exact exists_solutionsHolder hC₁ hbd hα hC₂ hosc

/-- **The parabolic Harnack inequality**, by De Giorgi's method: let `u ≥ 0` be a weak solution of
`∂ₜu − ∇·(A ∇u) + b·∇u = 0` on `(T₀, T₁) × Ω`. If `(t₀ − 64 r², t₀ + 60 r²) × B_{9r}(x₀)` is
contained in the domain, then `u(y) ≤ C u(w)` for almost all `y ∈ (t₀ − r²/4, t₀] × B_{r/2}(x₀)` and
`w ∈ (t₀ + 40 r², t₀ + 60 r²] × B_r(x₀)`. The constant depends only on the dimension, the
ellipticity constants and a bound `κ` of `B r`. -/
theorem exists_harnack_of_isWeakSolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSolution T₀ T₁ Ω A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      (∀ᵐ y ∂volume.restrict (timeCylinder T₀ T₁ Ω), 0 ≤ u y) →
      ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → T₀ ≤ z.1 - 64 * r ^ 2 →
      z.1 + 60 * r ^ 2 ≤ T₁ → ball z.2 (9 * r) ⊆ Ω → B * r ≤ κ →
        ∀ᵐ y ∂volume.restrict (cylinder z (r / 2)),
          ∀ᵐ w ∂volume.restrict (Ioc (z.1 + 40 * r ^ 2) (z.1 + 60 * r ^ 2) ×ˢ ball z.2 r),
            u y ≤ C * u w := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_ae_abs_le_of_isWeakSolution d hlam Lam (8 * κ)
  exact exists_solutionsHarnack hC₁ hbd fun μ₀ hμ₀ ↦
    exists_solutionsBoundedBelow d hlam Lam (8 * κ) hμ₀

end EllipticRegularity.Parabolic
