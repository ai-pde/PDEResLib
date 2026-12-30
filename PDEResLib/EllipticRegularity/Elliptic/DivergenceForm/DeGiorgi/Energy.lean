import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.WeakInequality
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation

/-!
# The energy estimate for truncations of subsolutions

For a weak subsolution of `−∇·(A ∇u) + b·∇u ≤ 0` the truncations `(u − k)₊` satisfy a Caccioppoli
inequality: the gradient is controlled by the function itself on a slightly larger set.

## Main results

* `energy_estimate_of_tested`: the energy estimate, from the equation tested with `η² (u − k)₊` and
  a bound of its right side.
* `IsWeakSubsolution.energy_estimate`: the **Caccioppoli inequality** for `(u − k)₊` with a smooth
  cutoff `η`.
* `IsWeakSubsolution.lintegral_energy_estimate`: the same for integrals with values in `[0, ∞]`.

## Implementation notes

The inequality is tested with `η² (u − k)₊`. The cross term and the drift term are absorbed by
Young's inequality, so the constants depend only on the ellipticity constants and on the bound of
the drift.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino, 1957.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace Set
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-- The algebra of the energy estimate: Young's inequality for the cross and drift terms. -/
theorem young_absorb {lam Lam B e t m w P Q R : ℝ} (hlam : 0 < lam) (he : 0 ≤ e)
    (hw : 0 ≤ w) (hP : lam * t ^ 2 ≤ P) (hQ : -(m * (Lam * t)) ≤ Q) (hR : -(t * B) ≤ R) :
    lam / 2 * (e ^ 2 * t ^ 2) - (4 * Lam ^ 2 / lam * m ^ 2 + B ^ 2 / lam * e ^ 2) * w ^ 2 ≤
      e ^ 2 * P + w * (2 * e * Q) + R * (e ^ 2 * w) := by
  have h1 : 0 ≤ lam / 4 * (e * t - 4 * Lam * m * w / lam) ^ 2 := by positivity
  have h2 : 0 ≤ lam / 4 * (e * t - 2 * B * e * w / lam) ^ 2 := by positivity
  have e1 : lam / 4 * (e * t - 4 * Lam * m * w / lam) ^ 2 =
      lam / 4 * (e ^ 2 * t ^ 2) - 2 * e * w * (m * (Lam * t)) +
        4 * Lam ^ 2 / lam * m ^ 2 * w ^ 2 := by
    field_simp
    ring
  have e2 : lam / 4 * (e * t - 2 * B * e * w / lam) ^ 2 =
      lam / 4 * (e ^ 2 * t ^ 2) - e ^ 2 * w * (t * B) + B ^ 2 / lam * e ^ 2 * w ^ 2 := by
    field_simp
    ring
  have h3 := mul_le_mul_of_nonneg_left hP (sq_nonneg e)
  have h4 := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 2 * e * w)
  have h5 := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ e ^ 2 * w)
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E}
  {u η : E → ℝ} {lam Lam B : ℝ}

/-- The Caccioppoli inequality for truncations, with the integrability of both sides, for a function
`u` satisfying the equation tested with `η² (u − k)₊` up to a number `T` on the right side. -/
theorem energy_estimate_of_tested (hu : MemWkp volume Ω 2 1 u)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hη0 : ∀ x, 0 ≤ η x) (k : ℝ) {T : ℝ}
    (ht : ∫ x in Ω, ((η x ^ 2 • weakFDeriv volume Ω (fun x ↦ max (u x - k) 0) x +
        max (u x - k) 0 • fderiv ℝ (fun x ↦ η x ^ 2) x) (A x (weakGrad Ω u x)) +
        weakFDeriv volume Ω u x (b x) * (η x ^ 2 * max (u x - k) 0)) ≤ T) :
    Integrable (fun x ↦ lam / 2 * (η x ^ 2 *
      ‖{y | k < u y}.indicator (weakFDeriv volume Ω u) x‖ ^ 2)) (volume.restrict Ω) ∧
    Integrable (fun x ↦ (4 * Lam ^ 2 / lam * ‖fderiv ℝ η x‖ ^ 2 + B ^ 2 / lam * η x ^ 2) *
        max (u x - k) 0 ^ 2) (volume.restrict Ω) ∧
    ∫ x in Ω, lam / 2 * (η x ^ 2 * ‖{y | k < u y}.indicator (weakFDeriv volume Ω u) x‖ ^ 2) ≤
      (∫ x in Ω, (4 * Lam ^ 2 / lam * ‖fderiv ℝ η x‖ ^ 2 + B ^ 2 / lam * η x ^ 2) *
        max (u x - k) 0 ^ 2) + T := by
  have hw := hu.posPart_sub_const_of_measure_ne_top hΩ k
  have hDw := hu.weakFDeriv_posPart_sub_const k
  set w : E → ℝ := fun x ↦ max (u x - k) 0
  set Dw := {y | k < u y}.indicator (weakFDeriv volume Ω u)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hDη : Continuous (fderiv ℝ η) := hη1.continuous_fderiv one_ne_zero
  have hDψ (x : E) : fderiv ℝ (fun x ↦ η x ^ 2) x = (2 * η x) • fderiv ℝ η x := by
    simpa using fderiv_fun_pow 2 (hη1.differentiable one_ne_zero x)
  -- integrability of the three terms
  have hwL : MemLp w 2 (volume.restrict Ω) := hw.memLp
  have hDwL : MemLp Dw 2 (volume.restrict Ω) := (hw.memLp_weakFDeriv le_rfl).ae_eq hDw
  have hηT : MemLp η ⊤ (volume.restrict Ω) :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).restrict _
  have hDηT : MemLp (fderiv ℝ η) ⊤ (volume.restrict Ω) :=
    (hDη.memLp_of_hasCompactSupport (hηc.fderiv ℝ)).restrict _
  have hηw : MemLp (fun x ↦ η x * w x) 2 (volume.restrict Ω) :=
    (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 2 hηT hwL
  have hηDw : MemLp (fun x ↦ η x • Dw x) 2 (volume.restrict Ω) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2 hηT hDwL
  have hwDη : MemLp (fun x ↦ w x • fderiv ℝ η x) 2 (volume.restrict Ω) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2 hwL hDηT
  have i1 : Integrable (fun x ↦ lam / 2 * (η x ^ 2 * ‖Dw x‖ ^ 2)) (volume.restrict Ω) := by
    refine (hηDw.norm.integrable_sq.const_mul (lam / 2)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have i2 : Integrable (fun x ↦ (4 * Lam ^ 2 / lam * ‖fderiv ℝ η x‖ ^ 2 +
      B ^ 2 / lam * η x ^ 2) * w x ^ 2) (volume.restrict Ω) := by
    refine ((hwDη.norm.integrable_sq.const_mul (4 * Lam ^ 2 / lam)).add
      (hηw.integrable_sq.const_mul (B ^ 2 / lam))).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hψw : MemLp (fun x ↦ η x ^ 2 * w x) 2 (volume.restrict Ω) :=
    ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 2 hηT hηw).ae_eq
      (ae_of_all _ fun x ↦ by simp [sq, mul_assoc])
  have hψDw : MemLp (fun x ↦ η x ^ 2 • Dw x + w x • ((2 * η x) • fderiv ℝ η x)) 2
      (volume.restrict Ω) := by
    refine (((ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2 hηT hηDw).add
      (((ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2 hηT hwDη).const_smul (2 : ℝ))).ae_eq
      (ae_of_all _ fun x ↦ ?_)
    ext v
    simp
    ring
  have i3 : Integrable (fun x ↦ (η x ^ 2 • Dw x + w x • ((2 * η x) • fderiv ℝ η x))
      (A x (weakGrad Ω u x)) + weakFDeriv volume Ω u x (b x) * (η x ^ 2 * w x))
      (volume.restrict Ω) :=
    (memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hψDw
      (hA.memLp_flux hu))).add (memLp_one_iff_integrable.1
      ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (memLp_drift hb hB hu) hψw))
  refine ⟨i1, i2, ?_⟩
  rw [← sub_le_iff_le_add', ← integral_sub i1 i2]
  refine (integral_mono_ae (i1.sub i2) i3 ?_).trans (le_of_eq_of_le (integral_congr_ae ?_) ht)
  · filter_upwards [hA.lower, hA.upper, hB] with x hl hU hBx
    simp only [Pi.sub_apply]
    by_cases hx : k < u x
    · have hDx : Dw x = weakFDeriv volume Ω u x := indicator_of_mem hx _
      set G := weakGrad Ω u x
      have hn : ‖weakFDeriv volume Ω u x‖ = ‖G‖ := (norm_weakGrad Ω u x).symm
      have hP : lam * ‖G‖ ^ 2 ≤ weakFDeriv volume Ω u x (A x G) := by
        rw [← inner_weakGrad, real_inner_comm]
        exact hl G
      have hQ : -(‖fderiv ℝ η x‖ * (Lam * ‖G‖)) ≤ fderiv ℝ η x (A x G) :=
        (abs_le.1 (((fderiv ℝ η x).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((A x).le_of_opNorm_le hU G) (norm_nonneg _)))).1
      have hR : -(‖G‖ * B) ≤ weakFDeriv volume Ω u x (b x) := by
        rw [← hn]
        exact (abs_le.1 (((weakFDeriv volume Ω u x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hBx (norm_nonneg _)))).1
      have := young_absorb hA.lam_pos (hη0 x) (le_max_right (u x - k) 0) hP hQ hR
      simpa [hDx, hn, w] using this
    · have hDx : Dw x = 0 := indicator_of_notMem hx _
      have hwx : w x = 0 := max_eq_right (by linarith [not_lt.1 hx])
      simp [hDx, hwx]
  · filter_upwards [hDw] with x hx
    rw [hx, hDψ]

/-- The Caccioppoli inequality for truncations, with the integrability of both sides. -/
private theorem energy_aux (h : IsWeakSubsolution Ω A b 0 0 u)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) (hη0 : ∀ x, 0 ≤ η x) (k : ℝ) :
    Integrable (fun x ↦ lam / 2 * (η x ^ 2 *
      ‖{y | k < u y}.indicator (weakFDeriv volume Ω u) x‖ ^ 2)) (volume.restrict Ω) ∧
    Integrable (fun x ↦ (4 * Lam ^ 2 / lam * ‖fderiv ℝ η x‖ ^ 2 + B ^ 2 / lam * η x ^ 2) *
        max (u x - k) 0 ^ 2) (volume.restrict Ω) ∧
    ∫ x in Ω, lam / 2 * (η x ^ 2 * ‖{y | k < u y}.indicator (weakFDeriv volume Ω u) x‖ ^ 2) ≤
      ∫ x in Ω, (4 * Lam ^ 2 / lam * ‖fderiv ℝ η x‖ ^ 2 + B ^ 2 / lam * η x ^ 2) *
        max (u x - k) 0 ^ 2 := by
  have hw := h.1.posPart_sub_const_of_measure_ne_top hΩ k
  have hψ : ContDiff ℝ ∞ fun x ↦ η x ^ 2 := hη.pow 2
  have hs : Function.support (fun x ↦ η x ^ 2) ⊆ Function.support η := fun x hx hx0 ↦
    hx (by simp [hx0])
  have ht := h.integral_le_smul hA hb hB MemLp.zero MemLp.zero hw (fun x ↦ le_max_right _ _) hψ
    (hηc.mono hs) ((closure_mono hs).trans hηΩ) fun x ↦ sq_nonneg _
  simp only [Pi.zero_apply, zero_mul, map_zero, add_zero, integral_zero] at ht
  simpa only [add_zero] using energy_estimate_of_tested h.1 hΩ hA hb hB hη hηc hη0 k ht

/-- **Caccioppoli inequality** for the truncations of a weak subsolution of
`−∇·(A ∇u) + b·∇u ≤ 0` on a set of finite measure, with a smooth cutoff `η ≥ 0`:
`(lam/2) ∫ η² |D(u − k)₊|² ≤ ∫ ((4 Lam²/lam) |Dη|² + (B²/lam) η²) (u − k)₊²`. -/
theorem IsWeakSubsolution.energy_estimate (h : IsWeakSubsolution Ω A b 0 0 u)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) (hη0 : ∀ x, 0 ≤ η x) (k : ℝ) :
    ∫ x in Ω, lam / 2 * (η x ^ 2 * ‖{y | k < u y}.indicator (weakFDeriv volume Ω u) x‖ ^ 2) ≤
      ∫ x in Ω, (4 * Lam ^ 2 / lam * ‖fderiv ℝ η x‖ ^ 2 + B ^ 2 / lam * η x ^ 2) *
        max (u x - k) 0 ^ 2 :=
  (energy_aux h hΩ hA hb hB hη hηc hηΩ hη0 k).2.2

/-- The Caccioppoli inequality `IsWeakSubsolution.energy_estimate` for integrals with values in
`[0, ∞]`. -/
theorem IsWeakSubsolution.lintegral_energy_estimate (h : IsWeakSubsolution Ω A b 0 0 u)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) (hη0 : ∀ x, 0 ≤ η x) (k : ℝ) :
    ∫⁻ x in Ω, ENNReal.ofReal (lam / 2 * (η x ^ 2 *
        ‖{y | k < u y}.indicator (weakFDeriv volume Ω u) x‖ ^ 2)) ≤
      ∫⁻ x in Ω, ENNReal.ofReal ((4 * Lam ^ 2 / lam * ‖fderiv ℝ η x‖ ^ 2 +
        B ^ 2 / lam * η x ^ 2) * max (u x - k) 0 ^ 2) := by
  have hlam := hA.lam_pos
  obtain ⟨i1, i2, hi⟩ := energy_aux h hΩ hA hb hB hη hηc hηΩ hη0 k
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun x ↦ by positivity),
    ← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun x ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal hi

end EllipticRegularity
