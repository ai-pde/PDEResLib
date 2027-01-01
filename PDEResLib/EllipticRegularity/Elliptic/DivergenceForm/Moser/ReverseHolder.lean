import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Class
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.Composition
import PDEResLib.EllipticRegularity.Foundations.Geometry.AverageNorms
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.RellichLq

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

/-- Comparison of concentric balls: `|B_R| ≤ 2^d |B_ρ|` for `0 < R/2 ≤ ρ`. -/
private theorem volume_ball_le_two_pow_mul (x : EuclideanSpace ℝ (Fin d)) {ρ R : ℝ} (hR : 0 < R)
    (hρ : R / 2 ≤ ρ) :
    volume (ball x R) ≤ ENNReal.ofReal (2 ^ (d : ℕ)) * volume (ball x ρ) := by
  rw [volume_ball_eq_mul x hR, volume_ball_eq_mul x (by linarith : 0 < ρ), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  gcongr
  linarith

/-- **Sobolev's inequality on the unit ball**, with averages. -/
private theorem exists_sobolev_unitBall_le (d : ℕ+) {P : ℝ≥0} (hP : 1 ≤ P)
    (hPd : 1 / 2 - 1 / (d : ℝ) < 1 / (P : ℝ)) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ w : EuclideanSpace ℝ (Fin d) → ℝ,
      MemWkp volume ⟨ball 0 1, isOpen_ball⟩ 2 1 w →
      (⨍⁻ y in ball 0 1, ‖w y‖ₑ ^ (P : ℝ) ∂volume) ^ (2 / (P : ℝ)) ≤
        K * ((⨍⁻ y in ball 0 1,
            ‖weakFDeriv volume ⟨ball 0 1, isOpen_ball⟩ w y‖ₑ ^ (2 : ℝ) ∂volume) +
          ⨍⁻ y in ball 0 1, ‖w y‖ₑ ^ (2 : ℝ) ∂volume) := by
  have hP0 : P ≠ 0 := (one_pos.trans_le hP).ne'
  obtain ⟨q, hPq, hq2, hqd⟩ : ∃ q : ℝ≥0, P ≤ q ∧ 2 ≤ q ∧ 1 / 2 - 1 / (d : ℝ) < 1 / (q : ℝ) := by
    rcases le_total P 2 with h | h
    · exact ⟨2, h, le_rfl, by simp⟩
    · exact ⟨P, le_rfl, h, hPd⟩
  obtain ⟨C, hC, hS⟩ := exists_eLpNorm_le_ball (μ := volume) (E := EuclideanSpace ℝ (Fin d))
    (F := ℝ) (p := 2) (q := q) one_le_two (by exact_mod_cast hq2) ENNReal.coe_ne_top
    (by simpa using hqd) one_pos
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set K := C * V ^ (1 / (P : ℝ) - 1 / (q : ℝ)) with hK
  refine ⟨K ^ 2 * 2 * V / V ^ (2 / (P : ℝ)), by finiteness, fun w hw ↦ ?_⟩
  have hwm : AEStronglyMeasurable w (volume.restrict (ball 0 1)) := hw.memLp.aestronglyMeasurable
  have hDm : AEStronglyMeasurable (weakFDeriv volume ⟨ball 0 1, isOpen_ball⟩ w)
    (volume.restrict (ball 0 1)) := (hw.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have h1 : eLpNorm w P (volume.restrict (ball 0 1)) ≤ K * (eLpNorm (weakFDeriv volume
      ⟨ball 0 1, isOpen_ball⟩ w) 2 (volume.restrict (ball 0 1)) +
        eLpNorm w 2 (volume.restrict (ball 0 1))) := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.coe_le_coe.2 hPq) hwm).trans ?_
    rw [Measure.restrict_apply_univ, hK, mul_right_comm, add_comm, eLpNorm_weakFDeriv]
    exact mul_le_mul' (hS 0 w hw) le_rfl
  have h2 := eLpNorm_rpow_toReal_eq_lintegral (p := 2) two_ne_zero ENNReal.ofNat_ne_top hwm
  have h3 := eLpNorm_rpow_toReal_eq_lintegral (p := 2) two_ne_zero ENNReal.ofNat_ne_top hDm
  have h4 := eLpNorm_rpow_toReal_eq_lintegral (by exact_mod_cast hP0) ENNReal.coe_ne_top hwm
  simp only [ENNReal.toReal_ofNat, ENNReal.coe_toReal, ENNReal.rpow_two] at h2 h3 h4
  simp only [setLAverage_eq, ENNReal.rpow_two]
  rw [← h2, ← h3, ← h4, ENNReal.div_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hP0), ENNReal.rpow_two, ← ENNReal.add_div, 
    ← ENNReal.mul_div_right_comm, ← hV]
  refine ENNReal.div_le_div_right ((pow_le_pow_left h1 2).trans ?_) _
  rw [mul_pow, mul_assoc _ V, ENNReal.mul_div_cancel hV0 hVt, mul_assoc]
  exact mul_le_mul' le_rfl ((ennreal_add_sq_le _ _).trans_eq (mul_add _ _ _).symm)

/-- **Sobolev's inequality on balls**, with averages: for `1 ≤ P` and `1/2 − 1/d < 1/P` there is
`S = S(d, P)` with `(⨍_{B_R} |v|^P)^{2/P} ≤ S (R² ⨍_{B_R} |Dv|² + ⨍_{B_R} |v|²)` for
`v ∈ W^{1,2}(B_R)`. -/
private theorem exists_sobolev_ball_le (d : ℕ+) {P : ℝ≥0} (hP : 1 ≤ P)
    (hPd : 1 / 2 - 1 / (d : ℝ) < 1 / (P : ℝ)) :
    ∃ S : ℝ, 0 < S ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, MemWkp volume ⟨ball x R, isOpen_ball⟩ 2 1 v →
      (⨍⁻ y in ball x R, ‖v y‖ₑ ^ (P : ℝ) ∂volume) ^ (2 / (P : ℝ)) ≤
        ENNReal.ofReal S * (ENNReal.ofReal (R ^ 2) *
            (⨍⁻ y in ball x R, ‖weakFDeriv volume ⟨ball x R, isOpen_ball⟩ v y‖ₑ ^ (2 : ℝ) ∂volume) +
          ⨍⁻ y in ball x R, ‖v y‖ₑ ^ (2 : ℝ) ∂volume) := by
  obtain ⟨K, hK, hS⟩ := exists_sobolev_unitBall_le d hP hPd
  refine ⟨K.toReal + 1, by positivity, fun x R hR v hv ↦ ?_⟩
  have hpre : (fun y ↦ x + R • y) ⁻¹' ball x R = ball 0 1 := by
    simpa using preimage_affine_ball_zero x hR 1
  have hsc (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
      ⨍⁻ y in ball x R, g y ∂volume = ⨍⁻ y in ball 0 1, g (x + R • y) ∂volume := by
    rw [← setLAverage_comp_affine volume x hR, hpre]
  -- the rescaled function on the unit ball
  have hle : (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
      Opens.comap ⟨(R • ·), continuous_const_smul R⟩
        (Opens.comap ⟨(· + x), continuous_add_const x⟩ ⟨ball x R, isOpen_ball⟩) :=
    fun y hy ↦ by simpa [add_comm] using (Set.ext_iff.1 hpre y).2 hy
  have hw := ((hv.comp_add_right x).comp_smul hR.ne').mono_set hle
  have hD := (((hv.hasWeakFDeriv_weakFDeriv le_rfl).comp_add_right x).comp_smul hR.ne').mono hle
  simp only [add_comm _ x] at hw hD
  rw [hsc, hsc, hsc]
  refine (hS _ hw).trans (mul_le_mul' ?_ (le_of_eq ?_))
  · rw [ENNReal.le_ofReal_iff_toReal_le hK (by positivity)]
    linarith
  · congr 1
    refine (laverage_congr (hD.weakFDeriv_ae_eq.mono fun y hy ↦ ?_)).trans
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    rw [hy, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, Real.eNorm_eq_ofReal hR.le,
      ENNReal.rpow_two, ENNReal.ofReal_pow hR.le]

/-- `I / |B_ρ| ≤ 2ᵈ I / |B_R|` for `R/2 ≤ ρ`. -/
private theorem div_volume_ball_le (x : EuclideanSpace ℝ (Fin d)) {ρ R : ℝ} (hR : 0 < R)
    (hρ : R / 2 ≤ ρ) (I : ℝ≥0∞) :
    I / volume (ball x ρ) ≤ ENNReal.ofReal (2 ^ (d : ℕ)) * (I / volume (ball x R)) := by
  refine ENNReal.div_le_of_le_mul ((ENNReal.div_mul_cancel (measure_ball_pos volume x hR).ne'
    measure_ball_lt_top.ne).symm.trans_le
      ((mul_le_mul' le_rfl (volume_ball_le_two_pow_mul x hR hρ)).trans_eq ?_))
  ring

/-- **Means increase with the exponent**: `(⨍ f^q)^{1/q} ≤ (⨍ f^p)^{1/p}` for `0 < q ≤ p`. -/
theorem laverage_rpow_le_laverage_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    (⨍⁻ x, f x ^ q ∂μ) ^ (1 / q) ≤ (⨍⁻ x, f x ^ p ∂μ) ^ (1 / p) := by
  rcases eq_zero_or_neZero μ with rfl | h
  · simp [hq]
  · simpa [eLpNorm', laverage] using eLpNorm'_le_eLpNorm'_of_exponent_le hq hqp
      ((μ univ)⁻¹ • μ) (hf.smul_measure _).aestronglyMeasurable

/-- **Averages over comparable sets**: if `S ⊆ T` and `|T| ≤ K |S|`, then `⨍_S g ≤ K ⨍_T g`. -/
theorem setLAverage_le_mul_of_subset {α : Type*} [MeasurableSpace α] {μ : Measure α} {S T : Set α}
    (hST : S ⊆ T) (hT : μ T ≠ ⊤) {K : ℝ≥0∞} (hK : μ T ≤ K * μ S) (g : α → ℝ≥0∞) :
    ⨍⁻ y in S, g y ∂μ ≤ K * ⨍⁻ y in T, g y ∂μ := by
  rw [setLAverage_eq, setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ((lintegral_mono_set hST).trans ?_)
  rcases eq_or_ne (μ T) 0 with h0 | h0
  · simp [setLIntegral_measure_zero T g h0]
  · refine (ENNReal.div_mul_cancel h0 hT).symm.trans_le ((mul_le_mul' le_rfl hK).trans_eq ?_)
    ring

/-- Averages over balls, one contained in the other. -/
theorem setLAverage_ball_le_of_subset {x z : EuclideanSpace ℝ (Fin d)} {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hsub : ball z r ⊆ ball x R) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ⨍⁻ y in ball z r, g y ∂volume ≤
      ENNReal.ofReal ((R / r) ^ (d : ℕ)) * ⨍⁻ y in ball x R, g y ∂volume := by
  refine setLAverage_le_mul_of_subset hsub measure_ball_lt_top.ne (le_of_eq ?_) g
  rw [volume_ball_eq_mul x hR, volume_ball_eq_mul z hr, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow, div_mul_cancel₀ _ hr.ne']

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
  obtain ⟨S, hS, hsob⟩ := exists_sobolev_ball_le d hP hPd
  refine ⟨ENNReal.toReal (ENNReal.ofReal (2 ^ (d : ℕ)) ^ (2 / (P : ℝ))) * S + S, by positivity,
    fun x ρ R hR hρ hρR v hv ↦ ?_⟩
  have h1 : 1 ≤ (R / (R - ρ)) ^ 2 :=
    one_le_pow₀ ((one_le_div (by linarith)).2 (by linarith))
  refine (ENNReal.rpow_le_rpow (setLAverage_ball_le x hR hρ hρR.le _) (by positivity)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  refine (mul_le_mul' le_rfl (hsob x R hR v hv)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  · linarith
  · exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 h1)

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
  obtain ⟨S, hS, hsob⟩ := exists_sobolev_ball_le d hP hPd
  refine ⟨S * (4 * 2 ^ (d : ℕ)), by positivity, fun {v γ ρ R x} hγ hv hR hρ hρR hE ↦ ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hδ : 0 < R - ρ := sub_pos.2 hρR
  have hle : (⟨ball x ρ, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
    ⟨ball x R, isOpen_ball⟩ := ball_subset_ball hρR.le
  set J := ⨍⁻ y in ball x R, ‖v y‖ₑ ^ (2 : ℝ) ∂volume with hJ
  have h1 : ENNReal.ofReal (ρ ^ 2) * (⨍⁻ y in ball x ρ,
      ‖weakFDeriv volume ⟨ball x ρ, isOpen_ball⟩ v y‖ₑ ^ (2 : ℝ) ∂volume) ≤
        ENNReal.ofReal (4 * 2 ^ (d : ℕ) * γ * (R / (R - ρ)) ^ 2) * J := by
    have hD : weakFDeriv volume ⟨ball x ρ, isOpen_ball⟩ v =ᵐ[volume.restrict (ball x ρ)]
      weakFDeriv volume ⟨ball x R, isOpen_ball⟩ v := weakFDeriv_ae_eq_of_le hv hle
    rw [setLAverage_eq, lintegral_congr_ae (hD.mono fun y hy ↦ congrArg (‖·‖ₑ ^ (2 : ℝ)) hy)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ0.le hρR.le 2))
      ((ENNReal.div_le_div_right ((lintegral_mono_set (ball_subset_ball (by linarith))).trans hE)
        _).trans (div_volume_ball_le x hR hρ _))).trans_eq ?_
    rw [mul_div_assoc, ← setLAverage_eq, ← hJ, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show R - (ρ + R) / 2 = (R - ρ) / 2 by ring, Real.rpow_neg (by positivity), Real.rpow_two]
    congr 2
    field_simp
    ring
  have h2 : ⨍⁻ y in ball x ρ, ‖v y‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (4 * 2 ^ (d : ℕ) * (R / (R - ρ)) ^ 2) * J := by
    refine (setLAverage_ball_le x hR hρ hρR.le _).trans ?_
    gcongr
    have h3 : 1 ≤ (R / (R - ρ)) ^ 2 := one_le_pow₀ ((one_le_div hδ).2 (by linarith))
    nlinarith [show (0 : ℝ) < 2 ^ (d : ℕ) by positivity]
  refine (hsob x ρ hρ0 v (hv.mono_set hle)).trans
    ((mul_le_mul' le_rfl (add_le_add h1 h2)).trans_eq ?_)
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

/-- **Bounds of averages pass to the limit**: if `fₙ → g` almost everywhere on `s` and
`(⨍_s fₙ)^r ≤ M` for every `n`, `r > 0`, then `(⨍_s g)^r ≤ M`. -/
theorem setLAverage_rpow_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f : ℕ → α → ℝ≥0∞} {g : α → ℝ≥0∞} {r : ℝ} {M : ℝ≥0∞} (hr : 0 < r)
    (hf : ∀ n, AEMeasurable (f n) (μ.restrict s))
    (hlim : ∀ᵐ y ∂μ.restrict s, Tendsto (fun n ↦ f n y) atTop (𝓝 (g y)))
    (h : ∀ n, (⨍⁻ y in s, f n y ∂μ) ^ r ≤ M) : (⨍⁻ y in s, g y ∂μ) ^ r ≤ M := by
  rw [← ENNReal.le_rpow_inv_iff hr]
  calc ⨍⁻ y in s, g y ∂μ = ⨍⁻ y in s, liminf (fun n ↦ f n y) atTop ∂μ :=
        lintegral_congr_ae (Measure.ae_smul_measure (hlim.mono fun y hy ↦ hy.liminf_eq.symm) _)
    _ ≤ liminf (fun n ↦ ⨍⁻ y in s, f n y ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (hf n).smul_measure _
    _ ≤ M ^ r⁻¹ := liminf_le_of_frequently_le'
        (Frequently.of_forall fun n ↦ (ENNReal.le_rpow_inv_iff hr).2 (h n))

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
  refine setLAverage_rpow_le_of_tendsto (by positivity) (fun N ↦
    ((hv N).1.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hsub le_rfl)).eNorm.pow_const _) ?_ hbound
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_all_iff.2 hvu),
    ae_restrict_of_ae_restrict_of_subset hsub hua] with y h1 h3
  have h4 : 0 ≤ u y := ha.le.trans h3
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈u y⌉₊] with N hN
  have h5 : u y ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  rw [(h1 N).2.2 (by linarith), Real.eNorm_eq_ofReal (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg h4 hq0, ← ENNReal.rpow_mul]
  congr 1
  rw [hq]
  ring

end EllipticRegularity
