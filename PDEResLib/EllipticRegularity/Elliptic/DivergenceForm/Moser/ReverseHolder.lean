import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Class
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.Composition
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Support

/-!
# Reverse Hölder inequalities for powers of subsolutions

For a positive weak subsolution `u` of `−∇·(A ∇u) + b·∇u ≤ 0` and every exponent `s ≥ 2`, the
average of `u^{sχ}` over a ball is bounded by the average of `u^s` over a larger ball, with a
constant that does not depend on `s`.

## Main definitions

* `IsEllipticWithDrift Ω lam Lam B A b`: the assumptions on the coefficients.

## Main results

* `exists_sobolev_average_le`: Sobolev's inequality on concentric balls, with averages.
* `exists_reverse_holder_of_energy`: an energy estimate gives a reverse Hölder inequality.
* `exists_reverse_holder_of_isWeakSubsolution`: the reverse Hölder inequality for nonnegative
  subsolutions.
* `exists_reverse_holder_rpow_of_isWeakSubsolution`: the reverse Hölder inequality for the powers
  `u^s`, `s ≥ 2`.

## Implementation notes

The powers `u^{s/2}` are subsolutions, after a truncation. The truncation is removed with Fatou's
lemma, so that the integrability of `u^s` is not assumed.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.,
  1961.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 8.5.
-/

open MeasureTheory Metric Set TopologicalSpace Module Filter Topology
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+}

/-- The `L^p` norm to the power `2`, as an integral. -/
private theorem eLpNorm_rpow_two_eq {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {f : α → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_mul]
  simp

/-- **Coefficients with a bounded drift**: `A` is uniformly elliptic with the constants `lam` and
`Lam`, and `b` is measurable with `|b| ≤ B`. -/
structure IsEllipticWithDrift (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam Lam B : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The coefficients of the second order part are elliptic. -/
  elliptic : IsEllipticCoeff Ω lam Lam A
  /-- The drift is measurable. -/
  aestronglyMeasurable_drift : AEStronglyMeasurable b (volume.restrict Ω)
  /-- The drift is bounded by `B`. -/
  drift_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B
  /-- The bound of the drift is nonnegative. -/
  bound_nonneg : 0 ≤ B

/-- The assumptions on the coefficients pass to smaller open sets. -/
theorem IsEllipticWithDrift.mono {Ω Ω' : Opens (EuclideanSpace ℝ (Fin d))} {lam Lam B : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsEllipticWithDrift Ω lam Lam B A b) (hΩ : Ω' ≤ Ω) :
    IsEllipticWithDrift Ω' lam Lam B A b where
  elliptic := h.elliptic.mono hΩ
  aestronglyMeasurable_drift := h.aestronglyMeasurable_drift.mono_measure
    (Measure.restrict_mono hΩ le_rfl)
  drift_le := ae_restrict_of_ae_restrict_of_subset hΩ h.drift_le
  bound_nonneg := h.bound_nonneg

/-- The volume of a ball, in the form `R^d |B_1|`. -/
private theorem volume_ball_eq_mul (x : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    volume (ball x R) =
      ENNReal.ofReal (R ^ (d : ℕ)) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [Measure.addHaar_ball_of_pos volume x hR, finrank_euclideanSpace_fin]

/-- **Sobolev's inequality for a cutoff**: `‖v‖_{L^P(B_ρ)} ≤ S |B_R|^σ (‖Dv‖ + ‖v‖ / (R − ρ))`, with
`L²(B_R)` norms on the right side and `σ = 1/d + 1/P − 1/2`. -/
private theorem exists_eLpNorm_ball_le (d : ℕ+) {P : ℝ≥0} (hP : 1 ≤ P)
    (hPd : 1 / 2 - 1 / (d : ℝ) < 1 / (P : ℝ)) :
    ∃ S : ℝ≥0, ∀ (x : EuclideanSpace ℝ (Fin d)) (ρ R : ℝ), 0 < ρ → ρ < R →
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, MemWkp volume ⟨ball x R, isOpen_ball⟩ 2 1 v →
      eLpNorm v P (volume.restrict (ball x ρ)) ≤
        S * volume (ball x R) ^ (1 / (d : ℝ) + 1 / (P : ℝ) - 1 / 2) *
          (eLpNorm (weakFDeriv volume ⟨ball x R, isOpen_ball⟩ v) 2 (volume.restrict (ball x R)) +
            ENNReal.ofReal (1 / (R - ρ)) * eLpNorm v 2 (volume.restrict (ball x R))) := by
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_ball (E := EuclideanSpace ℝ (Fin d))
  obtain ⟨S, hS⟩ := exists_eLpNorm_le_measure_rpow_mul_of_exponents
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (p := 2) (r := P) one_le_two hP (by simp)
    (by simpa using hPd)
  refine ⟨S * (C₀.toNNReal + 1), fun x ρ R hρ hρR v hv ↦ ?_⟩
  obtain ⟨ζ, hζ, hζc, hζR, hζ1, hζI, hDζ⟩ := hcut x hρ.le hρR
  set U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x R, isOpen_ball⟩ with hU
  have hδ : 0 < R - ρ := sub_pos.2 hρR
  have hw0 : MemWkpZero volume U 2 1 fun x ↦ ζ x * v x :=
    hv.memWkpZero_contDiffOn_smul one_le_two ENNReal.ofNat_ne_top
      (hζ.of_le (by exact_mod_cast le_top)).contDiffOn hζc hζR
  have hD := (hv.hasWeakFDeriv_weakFDeriv le_rfl).contDiffOn_smul hζ.contDiffOn
  have hDv := (hv.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have h1 : eLpNorm v P (volume.restrict (ball x ρ)) ≤
      eLpNorm (fun x ↦ ζ x * v x) P (volume.restrict (ball x R)) := by
    refine (eLpNorm_congr_ae ?_).trans_le
      (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball hρR.le) le_rfl))
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [hζ1 y hy, one_mul]
  have h2 : eLpNorm (weakFDeriv volume U fun x ↦ ζ x * v x) 2 (volume.restrict (ball x R)) ≤
      eLpNorm (weakFDeriv volume U v) 2 (volume.restrict (ball x R)) +
        ENNReal.ofReal (C₀ / (R - ρ)) * eLpNorm v 2 (volume.restrict (ball x R)) := by
    calc eLpNorm (weakFDeriv volume U fun x ↦ ζ x * v x) 2 (volume.restrict (ball x R))
        ≤ eLpNorm (fun y ↦ ‖weakFDeriv volume U v y‖ + C₀ / (R - ρ) * ‖v y‖) 2
            (volume.restrict (ball x R)) := by
          refine eLpNorm_mono_ae_real
            (hw0.1.memLp_weakFDeriv le_rfl).aestronglyMeasurable ?_
          filter_upwards [hD.weakFDeriv_ae_eq] with y hy
          rw [show (fun x ↦ ζ x * v x) = fun x ↦ ζ x • v x from rfl, hy]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg (hζI y).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hζI y).2
          · rw [ContinuousLinearMap.norm_smulRight_apply]
            exact mul_le_mul_of_nonneg_right (hDζ y) (norm_nonneg _)
      _ ≤ _ := by
          have hvn : eLpNorm (fun y ↦ ‖v y‖) 2 (volume.restrict (ball x R)) =
              eLpNorm v 2 (volume.restrict (ball x R)) :=
            eLpNorm_norm v hv.memLp.aestronglyMeasurable
          refine (eLpNorm_add_le (f := fun y ↦ ‖weakFDeriv volume U v y‖)
            (g := (C₀ / (R - ρ)) • fun y ↦ ‖v y‖) one_le_two).trans
              (add_le_add (eLpNorm_norm _ hDv).le ?_)
          rw [eLpNorm_const_smul, hvn, Real.eNorm_eq_ofReal (by positivity : 0 ≤ C₀ / (R - ρ))]
  have h3 := hS U measure_ball_lt_top.ne _ hw0 (ball x R)
    ((ae_restrict_mem measurableSet_ball).mono fun y hy hy' ↦ absurd hy hy')
  rw [← eLpNorm_weakFDeriv, finrank_euclideanSpace_fin] at h3
  refine h1.trans (h3.trans ?_)
  have h4 : ENNReal.ofReal (C₀ / (R - ρ)) = C₀.toNNReal * ENNReal.ofReal (1 / (R - ρ)) := by
    rw [div_eq_mul_one_div, ENNReal.ofReal_mul hC₀]
    rfl
  rw [h4] at h2
  have h5 : eLpNorm (weakFDeriv volume U fun x ↦ ζ x * v x) 2 (volume.restrict (ball x R)) ≤
      ((C₀.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * (eLpNorm (weakFDeriv volume U v) 2
        (volume.restrict (ball x R)) +
          ENNReal.ofReal (1 / (R - ρ)) * eLpNorm v 2 (volume.restrict (ball x R))) := by
    refine h2.trans ?_
    rw [mul_add, ← mul_assoc]
    refine add_le_add (le_mul_of_one_le_left' (by simp)) ?_
    gcongr
    simp
  refine (mul_le_mul' le_rfl h5).trans_eq ?_
  push_cast
  ring

/-- **Sobolev's inequality with averages** on concentric balls: for `2 ≤ P` with
`1/2 − 1/d < 1/P` and `R/2 ≤ ρ < R`,
`(⨍_{B_ρ} |v|^P)^{2/P} ≤ S (R² ⨍_{B_R} |Dv|² + (R / (R − ρ))² ⨍_{B_R} |v|²)`. -/
theorem exists_sobolev_average_le (d : ℕ+) {P : ℝ≥0} (hP : 1 ≤ P)
    (hPd : 1 / 2 - 1 / (d : ℝ) < 1 / (P : ℝ)) :
    ∃ S : ℝ, 0 < S ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (ρ R : ℝ), 0 < R → R / 2 ≤ ρ → ρ < R →
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, MemWkp volume ⟨ball x R, isOpen_ball⟩ 2 1 v →
      (⨍⁻ y in ball x ρ, ‖v y‖ₑ ^ (P : ℝ) ∂volume) ^ (2 / (P : ℝ)) ≤
        ENNReal.ofReal S * (ENNReal.ofReal (R ^ 2) *
            (⨍⁻ y in ball x R, ‖weakFDeriv volume ⟨ball x R, isOpen_ball⟩ v y‖ₑ ^ (2 : ℝ) ∂volume) +
          ENNReal.ofReal ((R / (R - ρ)) ^ 2) *
            ⨍⁻ y in ball x R, ‖v y‖ₑ ^ (2 : ℝ) ∂volume) := by
  obtain ⟨S, hS⟩ := exists_eLpNorm_ball_le d hP hPd
  have hP0 : (0 : ℝ) < P := lt_of_lt_of_le one_pos (by exact_mod_cast hP)
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  set V₁ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hV₁
  have hV₁0 : V₁ ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hV₁t : V₁ ≠ ⊤ := measure_ball_lt_top.ne
  set w := V₁.toReal with hw
  have hw0 : 0 < w := ENNReal.toReal_pos hV₁0 hV₁t
  have hV₁w : V₁ = ENNReal.ofReal w := (ENNReal.ofReal_toReal hV₁t).symm
  set c : ℝ := 2 * (S + 1) ^ 2 * 2 ^ (d * (2 / (P : ℝ))) * w ^ (2 / (d : ℝ)) with hc
  refine ⟨c, by positivity, fun x ρ R hR hRρ hρR v hv ↦ ?_⟩
  have hρ : 0 < ρ := by linarith
  have hδ : 0 < R - ρ := sub_pos.2 hρR
  have hsub : ball x ρ ⊆ ball x R := ball_subset_ball hρR.le
  have hvm : AEStronglyMeasurable v (volume.restrict (ball x R)) := hv.memLp.aestronglyMeasurable
  have hDm : AEStronglyMeasurable (weakFDeriv volume ⟨ball x R, isOpen_ball⟩ v)
    (volume.restrict (ball x R)) := (hv.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  set I := ∫⁻ y in ball x ρ, ‖v y‖ₑ ^ (P : ℝ) with hI
  set G := eLpNorm (weakFDeriv volume ⟨ball x R, isOpen_ball⟩ v) 2 (volume.restrict (ball x R))
    with hG
  set H := eLpNorm v 2 (volume.restrict (ball x R)) with hH
  have hVρ : volume (ball x ρ) = ENNReal.ofReal (ρ ^ (d : ℕ) * w) := by
    rw [volume_ball_eq_mul x hρ, ← hV₁, hV₁w, ENNReal.ofReal_mul (by positivity)]
  have hVR : volume (ball x R) = ENNReal.ofReal (R ^ (d : ℕ) * w) := by
    rw [volume_ball_eq_mul x hR, ← hV₁, hV₁w, ENNReal.ofReal_mul (by positivity)]
  have hIe : I ^ (2 / (P : ℝ)) = eLpNorm v P (volume.restrict (ball x ρ)) ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hP0.ne') ENNReal.coe_ne_top
      (hvm.mono_measure (Measure.restrict_mono hsub le_rfl)), ← ENNReal.rpow_mul,
      ENNReal.coe_toReal]
    congr 1
    ring
  have h1 : I ^ (2 / (P : ℝ)) ≤ ENNReal.ofReal ((S + 1) ^ 2 *
      (R ^ (d : ℕ) * w) ^ (2 * (1 / (d : ℝ) + 1 / (P : ℝ) - 1 / 2))) *
        (2 * (G ^ (2 : ℝ) + ENNReal.ofReal ((1 / (R - ρ)) ^ 2) * H ^ (2 : ℝ))) := by
    rw [hIe]
    refine (ENNReal.rpow_le_rpow (hS x ρ R hρ hρR v hv) zero_le_two).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    refine mul_le_mul' ?_ ?_
    · rw [hVR, ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        Real.rpow_two, mul_comm (1 / (d : ℝ) + 1 / (P : ℝ) - 1 / 2) 2]
      have : (S : ℝ) ^ 2 ≤ (S + 1) ^ 2 := by gcongr; linarith
      gcongr
    · refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ one_le_two).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
      norm_num [show (2 : ℝ) - 1 = 1 by norm_num]
      rfl
  -- the averages
  rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, ← eLpNorm_rpow_two_eq hvm,
    ← eLpNorm_rpow_two_eq hDm, ← hI, ← hG, ← hH, ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.div_le_of_le_mul (h1.trans ?_)
  have hPp : 0 ≤ 2 / (P : ℝ) := by positivity
  have key : (S + 1 : ℝ) ^ 2 * (R ^ (d : ℕ) * w) ^ (2 * (1 / (d : ℝ) + 1 / (P : ℝ) - 1 / 2)) * 2 ≤
      c * (R ^ 2 * (1 / (R ^ (d : ℕ) * w)) * (ρ ^ (d : ℕ) * w) ^ (2 / (P : ℝ))) := by
    have hV : 0 < R ^ (d : ℕ) * w := by positivity
    have e1 : (R ^ (d : ℕ) * w) ^ (2 * (1 / (d : ℝ) + 1 / (P : ℝ) - 1 / 2)) =
        R ^ 2 * w ^ (2 / (d : ℝ)) * (R ^ (d : ℕ) * w) ^ (2 / (P : ℝ)) *
          (1 / (R ^ (d : ℕ) * w)) := by
      rw [show 2 * (1 / (d : ℝ) + 1 / (P : ℝ) - 1 / 2) = 2 / (d : ℝ) + 2 / (P : ℝ) + -1 by ring,
        Real.rpow_add hV, Real.rpow_add hV, Real.rpow_neg_one, one_div]
      congr 2
      rw [Real.mul_rpow (by positivity) hw0.le, ← Real.rpow_natCast R, ← Real.rpow_mul hR.le,
        mul_div_cancel₀ _ hd.ne', Real.rpow_two]
    have e2 : (R ^ (d : ℕ) * w) ^ (2 / (P : ℝ)) ≤
        2 ^ (d * (2 / (P : ℝ))) * (ρ ^ (d : ℕ) * w) ^ (2 / (P : ℝ)) := by
      rw [Real.rpow_mul two_pos.le, ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow hV.le ?_ hPp
      rw [Real.rpow_natCast, ← mul_assoc, ← mul_pow]
      gcongr
      linarith
    calc _ = 2 * (S + 1 : ℝ) ^ 2 * w ^ (2 / (d : ℝ)) * (R ^ 2 * (1 / (R ^ (d : ℕ) * w))) *
          (R ^ (d : ℕ) * w) ^ (2 / (P : ℝ)) := by rw [e1]; ring
      _ ≤ 2 * (S + 1 : ℝ) ^ 2 * w ^ (2 / (d : ℝ)) * (R ^ 2 * (1 / (R ^ (d : ℕ) * w))) *
          (2 ^ (d * (2 / (P : ℝ))) * (ρ ^ (d : ℕ) * w) ^ (2 / (P : ℝ))) := by gcongr
      _ = _ := by rw [hc]; ring
  have key' : ENNReal.ofReal ((S + 1) ^ 2 *
      (R ^ (d : ℕ) * w) ^ (2 * (1 / (d : ℝ) + 1 / (P : ℝ) - 1 / 2))) * 2 ≤
      ENNReal.ofReal c * ENNReal.ofReal (R ^ 2) * (volume (ball x R))⁻¹ *
        volume (ball x ρ) ^ (2 / (P : ℝ)) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [hVR, hVρ, ENNReal.ofReal_rpow_of_nonneg (by positivity) hPp,
      ← ENNReal.ofReal_inv_of_pos (by positivity), h2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (key.trans_eq ?_)
    rw [one_div]
    ring
  have e3 : ENNReal.ofReal ((R / (R - ρ)) ^ 2) =
      ENNReal.ofReal (R ^ 2) * ENNReal.ofReal ((1 / (R - ρ)) ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← mul_assoc, e3, div_eq_mul_inv (G ^ (2 : ℝ)), div_eq_mul_inv (H ^ (2 : ℝ))]
  refine (mul_le_mul' key' le_rfl).trans_eq ?_
  ring

/-- Averages over balls, one contained in the other. -/
theorem setLAverage_ball_le_of_subset {x z : EuclideanSpace ℝ (Fin d)} {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hsub : ball z r ⊆ ball x R) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ⨍⁻ y in ball z r, g y ∂volume ≤
      ENNReal.ofReal ((R / r) ^ (d : ℕ)) * ⨍⁻ y in ball x R, g y ∂volume := by
  rw [setLAverage_eq, setLAverage_eq, ← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  have hV : volume (ball x R) = ENNReal.ofReal ((R / r) ^ (d : ℕ)) * volume (ball z r) := by
    rw [volume_ball_eq_mul x hR, volume_ball_eq_mul z hr, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow, div_mul_cancel₀ _ hr.ne']
  have hV0 : volume (ball x R) ≠ 0 := (measure_ball_pos _ _ hR).ne'
  have hVt : volume (ball x R) ≠ ⊤ := measure_ball_lt_top.ne
  calc ∫⁻ y in ball z r, g y ≤ ∫⁻ y in ball x R, g y := lintegral_mono_set hsub
    _ = (∫⁻ y in ball x R, g y) / volume (ball x R) * volume (ball x R) :=
        (ENNReal.div_mul_cancel hV0 hVt).symm
    _ = (∫⁻ y in ball x R, g y) / volume (ball x R) *
          (ENNReal.ofReal ((R / r) ^ (d : ℕ)) * volume (ball z r)) := by rw [← hV]
    _ = _ := by
        simp only [div_eq_mul_inv]
        ring

/-- Averages over concentric balls with comparable radii. -/
theorem setLAverage_ball_le (x : EuclideanSpace ℝ (Fin d)) {r R : ℝ} (hR : 0 < R)
    (hr : R / 2 ≤ r) (hrR : r ≤ R) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ⨍⁻ y in ball x r, g y ∂volume ≤
      ENNReal.ofReal (2 ^ (d : ℕ)) * ⨍⁻ y in ball x R, g y ∂volume := by
  have hr0 : 0 < r := by linarith
  refine (setLAverage_ball_le_of_subset hr0 hR (ball_subset_ball hrR) g).trans ?_
  gcongr
  rw [div_le_iff₀ hr0]
  linarith

/-- An energy estimate with averages. -/
private theorem average_weakFDeriv_le {γ r R : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hR : 0 < R) (hr : R / 2 ≤ r) (hrR : r < R)
    (h1 : ∫⁻ y in ball x r, ‖weakFDeriv volume ⟨ball x R, isOpen_ball⟩ v y‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (γ * (R - r) ^ (-2 : ℝ)) * ∫⁻ y in ball x R, ‖v y‖ₑ ^ (2 : ℝ)) :
    ENNReal.ofReal (R ^ 2) * (⨍⁻ y in ball x r,
      ‖weakFDeriv volume ⟨ball x R, isOpen_ball⟩ v y‖ₑ ^ (2 : ℝ) ∂volume) ≤
        ENNReal.ofReal (2 ^ (d : ℕ) * γ * (R / (R - r)) ^ 2) *
          ⨍⁻ y in ball x R, ‖v y‖ₑ ^ (2 : ℝ) ∂volume := by
  set U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x R, isOpen_ball⟩
  have hδ : 0 < R - r := sub_pos.2 hrR
  have h3 : ⨍⁻ y in ball x r, ‖weakFDeriv volume U v y‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (2 ^ (d : ℕ)) * (ENNReal.ofReal (γ *
        (R - r) ^ (-2 : ℝ)) * ⨍⁻ y in ball x R, ‖v y‖ₑ ^ (2 : ℝ) ∂volume) := by
    have h4 := setLAverage_ball_le x hR hr hrR.le
      ((ball x r).indicator fun y ↦ ‖weakFDeriv volume U v y‖ₑ ^ (2 : ℝ))
    rw [setLAverage_congr_fun (g := fun y ↦ ‖weakFDeriv volume U v y‖ₑ ^ (2 : ℝ))
      measurableSet_ball (fun y hy ↦ indicator_of_mem hy _)] at h4
    refine h4.trans (mul_le_mul' le_rfl ?_)
    rw [setLAverage_eq, setLAverage_eq, ← mul_div_assoc,
      lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 (ball_subset_ball hrR.le)]
    exact ENNReal.div_le_div_right h1 _
  refine (mul_le_mul' le_rfl h3).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.rpow_neg hδ.le, Real.rpow_two]
  field_simp

/-- **From the energy estimate to a reverse Hölder inequality**: if `v ∈ H¹(B_R)` satisfies
`∫_{B_r} |Dv|² ≤ γ (R − r)⁻² ∫_{B_R} v²` for `r = (ρ + R) / 2`, where `R/2 ≤ ρ < R`, then
`(⨍_{B_ρ} |v|^P)^{2/P} ≤ C (γ + 1) (R / (R − ρ))² ⨍_{B_R} |v|²`. -/
theorem exists_reverse_holder_of_energy (d : ℕ+) {P : ℝ≥0} (hP : 1 ≤ P)
    (hPd : 1 / 2 - 1 / (d : ℝ) < 1 / (P : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ} {γ ρ R : ℝ}
      {x : EuclideanSpace ℝ (Fin d)}, 0 ≤ γ → MemWkp volume ⟨ball x R, isOpen_ball⟩ 2 1 v →
      0 < R → R / 2 ≤ ρ → ρ < R →
      ∫⁻ y in ball x ((ρ + R) / 2),
        ‖weakFDeriv volume ⟨ball x R, isOpen_ball⟩ v y‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (γ * (R - (ρ + R) / 2) ^ (-2 : ℝ)) *
            ∫⁻ y in ball x R, ‖v y‖ₑ ^ (2 : ℝ) →
      (⨍⁻ y in ball x ρ, ‖v y‖ₑ ^ (P : ℝ) ∂volume) ^ (2 / (P : ℝ)) ≤
        ENNReal.ofReal (C * (γ + 1) * (R / (R - ρ)) ^ 2) *
          ⨍⁻ y in ball x R, ‖v y‖ₑ ^ (2 : ℝ) ∂volume := by
  obtain ⟨S, hS, hsob⟩ := exists_sobolev_average_le d hP hPd
  refine ⟨S * (4 * 2 ^ (d : ℕ)), by positivity, fun {v γ ρ R x} hγ hv hR hρ hρR hE ↦ ?_⟩
  set r := (ρ + R) / 2 with hr
  have hr0 : 0 < r := by linarith
  have hrR : r < R := by linarith
  have hρr : ρ < r := by linarith
  have hδ : 0 < R - ρ := sub_pos.2 hρR
  have hle : (⟨ball x r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
    ⟨ball x R, isOpen_ball⟩ := ball_subset_ball hrR.le
  set J := ⨍⁻ y in ball x R, ‖v y‖ₑ ^ (2 : ℝ) ∂volume
  refine (hsob x ρ r hr0 (by linarith) hρr v (hv.mono_set hle)).trans ?_
  have h1 : ENNReal.ofReal (r ^ 2) * (⨍⁻ y in ball x r,
      ‖weakFDeriv volume ⟨ball x r, isOpen_ball⟩ v y‖ₑ ^ (2 : ℝ) ∂volume) ≤
        ENNReal.ofReal (4 * 2 ^ (d : ℕ) * γ * (R / (R - ρ)) ^ 2) * J := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr0.le hrR.le 2))
      (le_of_eq ?_)).trans ((average_weakFDeriv_le hR (by linarith) hrR hE).trans_eq ?_)
    · rw [setLAverage_eq, setLAverage_eq]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [weakFDeriv_ae_eq_of_le hv hle] with y hy
      rw [hy]
    · congr 2
      rw [show R - r = (R - ρ) / 2 by rw [hr]; ring]
      field_simp
      ring
  have h2 : ENNReal.ofReal ((r / (r - ρ)) ^ 2) * (⨍⁻ y in ball x r, ‖v y‖ₑ ^ (2 : ℝ) ∂volume) ≤
      ENNReal.ofReal (4 * 2 ^ (d : ℕ) * (R / (R - ρ)) ^ 2) * J := by
    refine (mul_le_mul' le_rfl (setLAverage_ball_le x hR (by linarith) hrR.le _)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h3 : r / (r - ρ) ≤ 2 * (R / (R - ρ)) := by
      rw [show r - ρ = (R - ρ) / 2 by rw [hr]; ring, div_div_eq_mul_div, mul_comm r 2,
        mul_div_assoc]
      gcongr
    have h4 : 0 ≤ r / (r - ρ) := div_nonneg hr0.le (by linarith)
    calc (r / (r - ρ)) ^ 2 * 2 ^ (d : ℕ) ≤ (2 * (R / (R - ρ))) ^ 2 * 2 ^ (d : ℕ) := by gcongr
      _ = _ := by ring
  refine (mul_le_mul' le_rfl (add_le_add h1 h2)).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul hS.le]
  congr 2
  ring

/-- **The energy estimate for a nonnegative subsolution**, with norms in `[0, ∞]`. -/
private theorem exists_lintegral_weakFDeriv_le (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d) → ℝ}
      {B r R : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSubsolution ⟨ball x R, isOpen_ball⟩ A b 0 0 v →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ →
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ v y) → 0 < r → r < R →
      ∫⁻ y in ball x r, ‖weakFDeriv volume ⟨ball x R, isOpen_ball⟩ v y‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (γ * (R - r) ^ (-2 : ℝ)) * ∫⁻ y in ball x R, ‖v y‖ₑ ^ (2 : ℝ) := by
  obtain ⟨C₀, h⟩ := exists_memDeGiorgiPlus_of_isWeakSubsolution d
  have hγ := deGiorgiConst_nonneg (C₀ := C₀) (Lam := Lam) (κ := κ) hlam
  refine ⟨deGiorgiConst C₀ lam Lam κ, hγ, fun {A b v B r R x} hv hA hκ hv0 hr0 hrR ↦ ?_⟩
  have hR : 0 < R := hr0.trans hrR
  set U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x R, isOpen_ball⟩
  have hDG := h U A b v lam Lam B κ hv hA.elliptic hA.aestronglyMeasurable_drift hA.drift_le
    hA.bound_nonneg (fun y t hyt ↦ (mul_le_mul_of_nonneg_left (radius_le_of_ball_subset hR hyt)
      hA.bound_nonneg).trans hκ) x R subset_rfl r hr0 hrR 0
  refine le_trans ?_ (hDG.trans_eq ?_)
  · have hsub : ball x r ⊆ ball x R := ball_subset_ball hrR.le
    have h2 : NullMeasurableSet {y | 0 < v y} (volume.restrict (ball x r)) :=
      nullMeasurableSet_lt aemeasurable_const
        (hv.1.aestronglyMeasurable.aemeasurable.mono_measure (Measure.restrict_mono hsub le_rfl))
    rw [inter_comm, ← Measure.restrict_restrict₀ h2, ← lintegral_indicator₀ h2]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (hv.1.ae_weakFDeriv_eq_zero_of_eq 0), ae_restrict_of_ae_restrict_of_subset hsub hv0] with
      y hy hy0
    by_cases hvy : 0 < v y
    · rw [indicator_of_mem (show y ∈ {y | 0 < v y} from hvy), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
    · have h0 : ‖weakFDeriv volume U v y‖ₑ = 0 := by
        rw [← ofReal_norm, norm_eq_zero.2 (hy (le_antisymm (not_lt.1 hvy) hy0)),
          ENNReal.ofReal_zero]
      rw [h0, ENNReal.zero_rpow_of_pos two_pos]
      exact bot_le
  · congr 1
    refine lintegral_congr_ae (hv0.mono fun y hy ↦ ?_)
    dsimp only
    rw [sub_zero, max_eq_left hy, Real.eNorm_eq_ofReal hy,
      ENNReal.ofReal_rpow_of_nonneg hy zero_le_two]

/-- **The reverse Hölder inequality for nonnegative subsolutions**: for `R/2 ≤ ρ < R`,
`(⨍_{B_ρ} v^P)^{2/P} ≤ C (R / (R − ρ))² ⨍_{B_R} v²`. -/
theorem exists_reverse_holder_of_isWeakSubsolution (d : ℕ+) {P : ℝ≥0} (hP : 1 ≤ P)
    (hPd : 1 / 2 - 1 / (d : ℝ) < 1 / (P : ℝ)) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d) → ℝ}
      {B ρ R : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSubsolution ⟨ball x R, isOpen_ball⟩ A b 0 0 v →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ →
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ v y) → 0 < R → R / 2 ≤ ρ → ρ < R →
      (⨍⁻ y in ball x ρ, ‖v y‖ₑ ^ (P : ℝ) ∂volume) ^ (2 / (P : ℝ)) ≤
        ENNReal.ofReal (C * (R / (R - ρ)) ^ 2) * ⨍⁻ y in ball x R, ‖v y‖ₑ ^ (2 : ℝ) ∂volume := by
  obtain ⟨C, hC, hRH⟩ := exists_reverse_holder_of_energy d hP hPd
  obtain ⟨γ, hγ, hen⟩ := exists_lintegral_weakFDeriv_le d hlam Lam κ
  exact ⟨C * (γ + 1), by positivity, fun {A b v B ρ R x} hv hA hκ hv0 hR hρ hρR ↦
    hRH hγ hv.1 hR hρ hρR (hen hv hA hκ hv0 (by linarith) (by linarith))⟩

/-- **The reverse Hölder inequality for powers of subsolutions**: if `u ≥ a > 0` is a subsolution
and `s ≥ 2`, then `(⨍_{B_ρ} u^{sP/2})^{2/P} ≤ C (R / (R − ρ))² ⨍_{B_R} u^s` for `R/2 ≤ ρ < R`, with
a constant that does not depend on `s` and `a`. -/
theorem exists_reverse_holder_rpow_of_isWeakSubsolution (d : ℕ+) {P : ℝ≥0} (hP : 1 ≤ P)
    (hPd : 1 / 2 - 1 / (d : ℝ) < 1 / (P : ℝ)) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B ρ R a s : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSubsolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < a →
      (∀ᵐ y ∂volume.restrict (ball x R), a ≤ u y) → 2 ≤ s → 0 < R → R / 2 ≤ ρ → ρ < R →
      (⨍⁻ y in ball x ρ, ENNReal.ofReal (u y) ^ (s * (P / 2)) ∂volume) ^ (2 / (P : ℝ)) ≤
        ENNReal.ofReal (C * (R / (R - ρ)) ^ 2) *
          ⨍⁻ y in ball x R, ENNReal.ofReal (u y) ^ s ∂volume := by
  obtain ⟨C, hC, hRH⟩ := exists_reverse_holder_of_isWeakSubsolution d hP hPd hlam Lam κ
  refine ⟨C, hC, fun {A b u B ρ R a s x} hu hA hκ ha hua hs hR hρ hρR ↦ ?_⟩
  have hP0 : (0 : ℝ) < P := lt_of_lt_of_le one_pos (by exact_mod_cast hP)
  set q := s / 2 with hq
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hsub : ball x ρ ⊆ ball x R := ball_subset_ball hρR.le
  -- the truncated powers
  have hex (N : ℕ) := hu.exists_truncated_comp measure_ball_lt_top.ne hA.elliptic
    hA.aestronglyMeasurable_drift hA.drift_le (G := fun t ↦ t ^ q) (g := fun t ↦ q * t ^ (q - 1))
    (g' := fun t ↦ q * ((q - 1) * t ^ (q - 1 - 1))) (a := a) (N := a + (N + 1 : ℝ))
    (by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)])
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht).ne'))
    (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht).ne')).const_mul q)
    (continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.rpow_const
      fun t ht ↦ Or.inl (ha.trans_le ht).ne')))
    (fun t ht ↦ mul_nonneg hq0 (Real.rpow_nonneg (ha.le.trans ht) _))
    (fun t ht ↦ mul_nonneg hq0 (mul_nonneg (by linarith) (Real.rpow_nonneg (ha.le.trans ht) _))) hua
  choose v hv hvu using hex
  have haq : 0 ≤ a ^ q := by positivity
  have hv0 (N : ℕ) : ∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ v N y :=
    (hvu N).mono fun y hy ↦ haq.trans hy.1
  have hbound (N : ℕ) : (⨍⁻ y in ball x ρ, ‖v N y‖ₑ ^ (P : ℝ) ∂volume) ^ (2 / (P : ℝ)) ≤
      ENNReal.ofReal (C * (R / (R - ρ)) ^ 2) *
        ⨍⁻ y in ball x R, ENNReal.ofReal (u y) ^ s ∂volume := by
    refine (hRH (hv N) hA hκ (hv0 N) hR hρ hρR).trans (mul_le_mul' le_rfl ?_)
    rw [setLAverage_eq, setLAverage_eq]
    refine ENNReal.div_le_div_right (lintegral_mono_ae ?_) _
    filter_upwards [hvu N, hv0 N, hua] with y h1 h2 h3
    have h4 : 0 ≤ u y := ha.le.trans h3
    calc ‖v N y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (u y ^ q) ^ (2 : ℝ) := by
          rw [Real.eNorm_eq_ofReal h2]
          gcongr
          exact h1.2.1
      _ = _ := by
          rw [← ENNReal.ofReal_rpow_of_nonneg h4 hq0, ← ENNReal.rpow_mul, hq,
            div_mul_cancel₀ s two_ne_zero]
  -- removing the truncation
  have hfatou : ∫⁻ y in ball x ρ, ENNReal.ofReal (u y) ^ (s * (P / 2)) ≤
      liminf (fun N ↦ ∫⁻ y in ball x ρ, ‖v N y‖ₑ ^ (P : ℝ)) atTop := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' fun N ↦
      ((hv N).1.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hsub le_rfl)).eNorm.pow_const _)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_all_iff.2 hvu),
      ae_restrict_of_ae_restrict_of_subset hsub hua] with y h1 h3
    have h4 : 0 ≤ u y := ha.le.trans h3
    refine le_of_eq (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
    filter_upwards [eventually_ge_atTop ⌈u y⌉₊] with N hN
    have h5 : u y ≤ a + (N + 1 : ℝ) := by
      have : u y ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
      linarith
    rw [(h1 N).2.2 h5, Real.eNorm_eq_ofReal (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg h4 hq0, ← ENNReal.rpow_mul]
    congr 1
    rw [hq]
    ring
  have hV0 : volume (ball x ρ) ≠ 0 := (measure_ball_pos _ _ (by linarith)).ne'
  have hVt : volume (ball x ρ) ≠ ⊤ := measure_ball_lt_top.ne
  set M := ENNReal.ofReal (C * (R / (R - ρ)) ^ 2) *
    ⨍⁻ y in ball x R, ENNReal.ofReal (u y) ^ s ∂volume
  have hinv : (0 : ℝ) < P / 2 := by positivity
  have h6 (N : ℕ) : ∫⁻ y in ball x ρ, ‖v N y‖ₑ ^ (P : ℝ) ≤
      M ^ ((P : ℝ) / 2) * volume (ball x ρ) := by
    have h7 := ENNReal.rpow_le_rpow (hbound N) hinv.le
    rw [← ENNReal.rpow_mul, show 2 / (P : ℝ) * (P / 2) = 1 by field_simp, ENNReal.rpow_one,
      setLAverage_eq] at h7
    exact (ENNReal.div_le_iff hV0 hVt).1 h7
  have h8 : ⨍⁻ y in ball x ρ, ENNReal.ofReal (u y) ^ (s * (P / 2)) ∂volume ≤ M ^ ((P : ℝ) / 2) := by
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul (hfatou.trans ?_)
    exact (liminf_le_liminf (Eventually.of_forall h6)).trans_eq (liminf_const _)
  refine (ENNReal.rpow_le_rpow h8 (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul, show (P : ℝ) / 2 * (2 / P) = 1 by field_simp, ENNReal.rpow_one]

end EllipticRegularity
