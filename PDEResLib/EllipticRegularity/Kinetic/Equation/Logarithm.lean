import Mathlib.Analysis.Calculus.Deriv.Abs
import PDEResLib.EllipticRegularity.Kinetic.Equation.Cutoff
import PDEResLib.EllipticRegularity.Kinetic.Equation.Truncation

/-!
# The logarithm of a kinetic subsolution

For a subsolution `f ≤ 1` with a source at most `ε`, the function `-log (1 - f + ε)` is a
subsolution whose source contains the good term `-lam ‖H‖²`. This term bounds the velocity gradient
of its positive part by the size of the function, which is at most `log (1 / ε)`.

## Main definitions

* `logPart ε f`: the positive part of `-log (1 - f + ε)`.

## Main results

* `exists_isEllipticSub_logPart`: `logPart ε f` is a subsolution with source `1`, and the square
  integral of its velocity gradient is at most linear in `log (1 / ε)`.
* `exists_integral_sq_grad_le`: the energy bound for bounded subsolutions with the source
  `Lam ‖H‖ + 1 - lam ‖H‖²`.
* `exists_contDiff_eq_neg_log`: a `C²` extension of `-log (1 - s + ε)`, `s ≤ 1`, with bounded first
  and second derivatives.
-/

open MeasureTheory Set Filter Topology Metric PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {U : Set (Phase d)} {lam Lam : ℝ}

/-- The positive part of `-log (1 - f + ε)`. -/
def logPart (ε : ℝ) (f : Phase d → ℝ) (z : Phase d) : ℝ :=
  max (-Real.log (1 - f z + ε)) 0

/-- The derivative of `x / (ε + |x|)` is `ε / (ε + |x|)²`, also at the origin. -/
private theorem hasDerivAt_div_add_abs {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun x ↦ x / (ε + |x|)) (ε / (ε + |x|) ^ 2) x := by
  have h0 (y : ℝ) : ε + |y| ≠ 0 := by positivity
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (g := fun x ↦ ε / (ε + |x|) ^ 2) (fun y hy ↦ ?_)
    (continuous_id.div₀ (by fun_prop) h0).continuousAt
    (continuous_const.div₀ (by fun_prop) fun y ↦ pow_ne_zero 2 (h0 y)).continuousAt x
  refine ((hasDerivAt_id y).fun_div ((hasDerivAt_abs hy).const_add ε) (h0 y)).congr_deriv ?_
  rw [id, self_mul_sign, one_mul, add_sub_cancel_right]

/-- A `C¹` extension `(1 + x / (ε + |x|)) / ε`, `x = s - 1`, of `1 / (1 - s + ε)`, `s ≤ 1`, that is
bounded together with its derivative. -/
private theorem exists_contDiff_eq_inv {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℝ → ℝ) (B : ℝ), ContDiff ℝ 1 p ∧ (∀ s, |p s| ≤ B) ∧ (∀ s, |deriv p s| ≤ B) ∧
      ∀ s ≤ 1, p s = (1 - s + ε)⁻¹ ∧ deriv p s = (1 - s + ε)⁻¹ ^ 2 := by
  let p (s : ℝ) := ε⁻¹ * (1 + (s - 1) / (ε + |s - 1|))
  have h0 (y : ℝ) : 0 < ε + |y| := by positivity
  have dp (s : ℝ) : HasDerivAt p ((ε + |s - 1|)⁻¹ ^ 2) s :=
    ((((hasDerivAt_div_add_abs hε (s - 1)).comp_sub_const s 1).const_add 1).const_mul
      ε⁻¹).congr_deriv (by field_simp)
  have dp' : deriv p = fun s ↦ (ε + |s - 1|)⁻¹ ^ 2 := funext fun s ↦ (dp s).deriv
  have b (s : ℝ) : |(s - 1) / (ε + |s - 1|)| ≤ 1 := by
    rw [abs_div, abs_of_pos (h0 _)]
    exact (div_le_one (h0 _)).2 (le_add_of_nonneg_left hε.le)
  refine ⟨p, ε⁻¹ * (1 + 1) + ε⁻¹ ^ 2, contDiff_one_iff_deriv.2 ⟨fun s ↦ (dp s).differentiableAt,
    dp' ▸ (Continuous.inv₀ (by fun_prop) fun s ↦ (h0 (s - 1)).ne').pow 2⟩, fun s ↦ ?_, fun s ↦ ?_,
    fun s hs ↦ ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.2 hε)]
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hε).le) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add abs_one.le (b s))
  · rw [dp', abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hε (le_add_of_nonneg_right (abs_nonneg _))) 2)
  · have : 1 - s + ε ≠ 0 := by linarith
    rw [dp']
    simp only [p, abs_of_nonpos (sub_nonpos.2 hs), neg_sub, add_comm ε, and_true]
    field_simp
    ring

/-- A `C²` extension of `-log (1 - s + ε)`, `s ≤ 1`, with bounded first and second derivatives. -/
theorem exists_contDiff_eq_neg_log {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ℝ → ℝ) (B : ℝ), ContDiff ℝ 2 Φ ∧ (∀ s, |deriv Φ s| ≤ B) ∧
      (∀ s, |deriv (deriv Φ) s| ≤ B) ∧ ∀ s ≤ 1, Φ s = -Real.log (1 - s + ε) ∧
        deriv Φ s = (1 - s + ε)⁻¹ ∧ deriv (deriv Φ) s = (1 - s + ε)⁻¹ ^ 2 := by
  obtain ⟨p, B, hp, h1, h2, he⟩ := exists_contDiff_eq_inv hε
  obtain ⟨e, hΦ⟩ := contDiff_two_integral hp 1
  refine ⟨fun s ↦ -Real.log ε + ∫ t in (1 : ℝ)..s, p t, B, contDiff_const.add hΦ, ?_⟩
  simp only [deriv_const_add', e]
  refine ⟨h1, h2, fun s hs ↦ ⟨?_, he s hs⟩⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -Real.log (1 - t + ε))
    (fun t ht ↦ ?_) (hp.continuous.intervalIntegrable _ _)]
  · simp
  · have ht1 : t ≤ 1 := (uIcc_of_ge hs ▸ ht).2
    rw [(he t ht1).1]
    simpa [neg_div] using ((((hasDerivAt_id t).const_sub 1).add_const ε).log
      (by simpa using (by linarith : 0 < 1 - t + ε).ne')).fun_neg

/-- The source with the good term is locally integrable. -/
private theorem IsKineticSub.integrableOn_source {f g : Phase d → ℝ}
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} (h : IsKineticSub U f H S g) (lam Lam : ℝ)
    (K : Set (Phase d)) (hK : K ⊆ U) (hKc : IsCompact K) :
    IntegrableOn (fun z ↦ Lam * ‖H z‖ + 1 - lam * ‖H z‖ ^ 2) K := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
  have hH := (h.memLp_grad K hK hKc).norm
  exact (((hH.integrable one_le_two).const_mul Lam).add (integrable_const 1)).sub
    (hH.integrable_sq.const_mul lam)

/-- `logPart ε f` is a subsolution, with the good term in the source. -/
private theorem IsEllipticSub.exists_isKineticSub_logPart (hU : IsOpen U) (hlam : 0 ≤ lam)
    {f : Phase d → ℝ} {H S : Phase d → EuclideanSpace ℝ (Fin d)} {ε A : ℝ} (hε : 0 < ε)
    (hA : A ≤ ε) (h : IsEllipticSub U lam Lam f H S fun _ ↦ A)
    (hf : ∀ᵐ z ∂volume.restrict U, f z ≤ 1) :
    ∃ H' S' : Phase d → EuclideanSpace ℝ (Fin d), IsEllipticFlux U lam Lam H' S' ∧
      IsKineticSub U (logPart ε f) H' S' fun z ↦ Lam * ‖H' z‖ + 1 - lam * ‖H' z‖ ^ 2 := by
  obtain ⟨Φ, B, hΦ, h1, h2, he⟩ := exists_contDiff_eq_neg_log hε
  have hpos {s : ℝ} (hs : s ≤ 1) : 0 < (1 - s + ε)⁻¹ := inv_pos.2 (by linarith)
  have hc := h.sub.comp hU isClosed_Iic (convex_Iic 1) hf hΦ h1 h2
    fun s hs ↦ (he s hs).2.1 ▸ (hpos hs).le
  have hfl := h.flux.smul fun z ↦ deriv Φ (f z)
  have hm := (hc.mono_source (hc.integrableOn_source lam Lam) ?_).posPart_sub_const hU
    (hfl.inner_nonneg hlam) 0
  · refine ⟨_, _, hfl.indicator _, (hm.mono_source (hm.integrableOn_source lam Lam)
      (.of_forall fun z ↦ ?_)).congr (hf.mono fun z hz ↦ ?_)⟩
    · by_cases hz : 0 < Φ (f z) <;> simp [hz]
    · simp only [sub_zero, logPart, (he _ hz).1]
  · filter_upwards [hf, h.flux.lower] with z hz hl
    have hp := hpos hz
    have hA' : (1 - f z + ε)⁻¹ * A ≤ 1 := by
      rw [inv_mul_le_iff₀ (inv_pos.1 hp)]
      linarith
    rw [(he _ hz).2.1, (he _ hz).2.2, norm_smul, Real.norm_of_nonneg hp.le]
    linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (1 - f z + ε)⁻¹)]

/-- The pointwise bound in the energy estimate: Young's inequality for the product of the gradient
`x`, the cutoff `e` and the gradient `n` of the cutoff. -/
private theorem energy_pointwise_le (hlam : 0 < lam) {x e n s W T M i : ℝ} (hn : 0 ≤ n)
    (hs : s ≤ Lam * x) (hW : |W| ≤ M) (hi : |i| ≤ s * (2 * (|e| * n))) :
    (Lam * x + 1 - lam * x ^ 2) * (e * e) + lam / 2 * (x ^ 2 * (e * e)) -
      (e * e + (Lam * (|e| + 2 * n)) ^ 2 / (2 * lam)) - M * |T| ≤ -(W * T) + i := by
  have h1 : W * T ≤ M * |T| := (le_abs_self _).trans
    ((abs_mul W T).trans_le (mul_le_mul_of_nonneg_right hW (abs_nonneg T)))
  have h2 := (neg_le_of_abs_le hi)
  have h3 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2 * (|e| * n))
  have h4 : 0 ≤ (lam * (|e| * x) - Lam * (|e| + 2 * n)) ^ 2 / (2 * lam) := by positivity
  have h5 : (lam * (|e| * x) - Lam * (|e| + 2 * n)) ^ 2 / (2 * lam) =
      lam / 2 * (x ^ 2 * |e| ^ 2) - Lam * x * |e| ^ 2 - Lam * x * (2 * (|e| * n)) +
        (Lam * (|e| + 2 * n)) ^ 2 / (2 * lam) := by field_simp; ring
  rw [sq_abs] at h5
  linarith

/-- The almost everywhere bound in the energy estimate. -/
private theorem ae_energy_le (hlam : 0 < lam) {η W : Phase d → ℝ} (hη : IsTest U η)
    {H S : Phase d → EuclideanSpace ℝ (Fin d)} {M : ℝ} (hW : ∀ᵐ z ∂volume.restrict U, |W z| ≤ M)
    (hfl : IsEllipticFlux U lam Lam H S) : ∀ᵐ z, (Lam * ‖H z‖ + 1 - lam * ‖H z‖ ^ 2) * (η z * η z) +
      lam / 2 * (‖H z‖ ^ 2 * (η z * η z)) -
        (η z * η z + (Lam * (|η z| + 2 * ‖vGrad η z‖)) ^ 2 / (2 * lam)) -
          M * |transport (fun z ↦ η z * η z) z| ≤
      -(W z * transport (fun z ↦ η z * η z) z) + inner ℝ (S z) (vGrad (fun z ↦ η z * η z) z) := by
  filter_upwards [(ae_restrict_iff' (isClosed_tsupport η).measurableSet).1
    (ae_restrict_of_ae_restrict_of_subset hη.tsupport_subset (hW.and hfl.upper))] with z hz
  have dη := hη.contDiff.differentiable (by simp) z
  by_cases hzη : z ∈ tsupport η
  · refine energy_pointwise_le hlam (norm_nonneg _) (hz hzη).2 (hz hzη).1
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    rw [vGrad_mul dη dη, ← two_smul ℝ, norm_smul, norm_smul]
    simp
  · simp [vGrad_mul dη dη, transport_mul dη dη, image_eq_zero_of_notMem_tsupport hzη,
      vGrad_of_notMem_tsupport hzη]

/-- **Energy bound with a good term.** For a subsolution with values in `[-M, M]` and the source
`Lam ‖H‖ + 1 - lam ‖H‖²`, the square integral of the velocity gradient is at most linear in `M`. -/
theorem exists_integral_sq_grad_le (hlam : 0 < lam) {η : Phase d → ℝ} (hη : IsTest U η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (M : ℝ),
      0 ≤ M → (∀ᵐ z ∂volume.restrict U, |W z| ≤ M) → IsEllipticFlux U lam Lam H S →
      IsKineticSub U W H S (fun z ↦ Lam * ‖H z‖ + 1 - lam * ‖H z‖ ^ 2) →
        ∫ z, η z ^ 2 * ‖H z‖ ^ 2 ≤ C * (1 + M) := by
  have cη := hη.contDiff
  have hφ : IsTest U fun z ↦ η z * η z := ⟨cη.mul cη, hη.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans hη.tsupport_subset⟩
  have hK := hη.hasCompactSupport.isCompact
  have hU := hη.tsupport_subset
  have cT := continuous_transport hφ.contDiff
  have cG := continuous_vGrad hφ.contDiff
  have z0 {z : Phase d} (hz : z ∉ tsupport η) : η z = 0 ∧ vGrad η z = 0 ∧
      transport (fun z ↦ η z * η z) z = 0 ∧ vGrad (fun z ↦ η z * η z) z = 0 :=
    have h := notMem_subset (tsupport_mul_subset_left (g := η)) hz
    ⟨image_eq_zero_of_notMem_tsupport hz, vGrad_of_notMem_tsupport hz,
      transport_of_notMem_tsupport h, vGrad_of_notMem_tsupport h⟩
  have ia : Integrable fun z ↦ η z * η z + (Lam * (|η z| + 2 * ‖vGrad η z‖)) ^ 2 / (2 * lam) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.intro hK fun z hz ↦ by simp [z0 hz])
  have iT := (cT.integrable_of_hasCompactSupport (μ := volume)
    (.intro hK fun z hz ↦ (z0 hz).2.2.1)).abs
  have a0 := integral_nonneg (μ := volume) fun z ↦ add_nonneg (mul_self_nonneg (η z))
    (by positivity : 0 ≤ (Lam * (|η z| + 2 * ‖vGrad η z‖)) ^ 2 / (2 * lam))
  have T0 := integral_nonneg (μ := volume) fun z ↦ abs_nonneg (transport (fun z ↦ η z * η z) z)
  refine ⟨2 / lam * (_ + _), mul_nonneg (by positivity) (add_nonneg a0 T0),
    fun W H S M hM hW hfl h ↦ ?_⟩
  have : IsFiniteMeasure (volume.restrict (tsupport η)) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have z1 (z : Phase d) (hz : z ∉ tsupport η) : η z * η z = 0 := by simp [z0 hz]
  have i1 := integrable_mul_of_integrableOn_support hK (h.integrableOn _ hU hK) (by fun_prop) z1
  have i2 := integrable_mul_of_integrableOn_support hK (h.memLp_grad _ hU hK).norm.integrable_sq
    (by fun_prop) z1
  have i3 := integrable_mul_of_integrableOn_support hK ((h.memLp _ hU hK).integrable one_le_two) cT
    fun z hz ↦ (z0 hz).2.2.1
  have i4 := (show IntegrableOn _ _ from integrable_inner_of_memLp (h.memLp_flux _ hU hK)
    ((cG.memLp_of_hasCompactSupport (.intro hK fun z hz ↦ (z0 hz).2.2.2)).restrict
      _)).integrable_of_forall_notMem_eq_zero fun z hz ↦ by simp [z0 hz]
  have hle := (integral_mono_ae (((i1.add (i2.const_mul (lam / 2))).sub ia).sub (iT.const_mul M))
    (i3.neg.add i4) (ae_energy_le hlam hη hW hfl)).trans (h.le _ hφ fun z ↦ mul_self_nonneg _)
  rw [integral_sub' ((i1.add (i2.const_mul _)).sub ia) (iT.const_mul M),
    integral_sub' (i1.add (i2.const_mul _)) ia, integral_add' i1 (i2.const_mul _),
    integral_const_mul, integral_const_mul] at hle
  rw [show (fun z ↦ η z ^ 2 * ‖H z‖ ^ 2) = fun z ↦ ‖H z‖ ^ 2 * (η z * η z) by ext; ring,
    mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hlam]
  linarith [mul_nonneg a0 hM]

/-- **The logarithm of a subsolution.** If `f ≤ 1` is a subsolution with a source at most `ε`, then
`logPart ε f` is a subsolution with source `1`, and its velocity gradient is square integrable with
a bound linear in `log (1 / ε)`. -/
theorem exists_isEllipticSub_logPart {U : Set (Phase d)} (hU : IsOpen U) {lam Lam : ℝ}
    (hlam : 0 < lam) {η : Phase d → ℝ} (hη : IsTest U η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (ε A : ℝ),
      0 < ε → ε ≤ 1 → 0 ≤ A → A ≤ ε → IsEllipticSub U lam Lam f H S (fun _ ↦ A) →
      (∀ᵐ z ∂volume.restrict U, f z ≤ 1) → ∃ H' S' : Phase d → EuclideanSpace ℝ (Fin d),
        IsEllipticSub U lam Lam (logPart ε f) H' S' (fun _ ↦ 1) ∧
        ∫ z, η z ^ 2 * ‖H' z‖ ^ 2 ≤ C * (1 + Real.log (1 / ε)) := by
  obtain ⟨C, hC, hE⟩ := exists_integral_sq_grad_le (Lam := Lam) hlam hη
  refine ⟨C, hC, fun f H S ε A hε hε1 _ hA h hf ↦ ?_⟩
  obtain ⟨H', S', hfl, hs⟩ := h.exists_isKineticSub_logPart hU hlam.le hε hA hf
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  refine ⟨H', S', ⟨hs.mono_source (fun K hK hKc ↦ ?_) (.of_forall fun z ↦ ?_), hfl⟩,
    hE _ _ _ _ hl (hf.mono fun z hz ↦ ?_) hfl hs⟩
  · simpa using hs.integrableOn_source 0 Lam K hK hKc
  · exact sub_le_self _ (by positivity)
  · rw [logPart, abs_of_nonneg (le_max_right _ _), one_div, Real.log_inv]
    exact max_le (neg_le_neg (Real.log_le_log hε (by linarith))) (by simpa using hl)

end EllipticRegularity.Kinetic
