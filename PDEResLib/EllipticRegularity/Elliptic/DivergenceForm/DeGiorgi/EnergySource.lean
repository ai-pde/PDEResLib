import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Energy
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Support

/-!
# The energy estimate with source terms

The Caccioppoli inequality for the truncations `(u − k)₊` of a weak subsolution of
`−∇·(A ∇u) + b·∇u ≤ f − ∇·F`, with `f ∈ L^q` and `F ∈ L^s`. The data contributes powers of the
measure of the level set `{u > k}`.

## Main results

* `IsWeakSubsolution.lintegral_energy_estimate_source`: the **Caccioppoli inequality with source
  terms**.

## Implementation notes

The inequality is tested with `η² (u − k)₊`. The field `F` is estimated by Young's inequality and by
Hölder's inequality on the level set. The term with `f` is estimated by duality and by the Sobolev
inequality for `η (u − k)₊`, which vanishes off the level set. The Sobolev inequality is an
assumption of the theorem, so that the exponents enter only through the power `θ` of the measure.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
* O. A. Ladyzhenskaya, N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*, Academic
  Press, 1968.
-/

open MeasureTheory TopologicalSpace Set
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-- The integral of the square of the norm is the square of the `L²` norm. -/
private theorem integral_norm_sq_eq {X V : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] {g : X → V} (hg : MemLp g 2 ν) :
    ∫ x, ‖g x‖ ^ 2 ∂ν = (eLpNorm g 2 ν).toReal ^ 2 := by
  have h0 : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂ν := integral_nonneg fun x ↦ sq_nonneg _
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_two, ← Real.rpow_mul h0]
  norm_num

/-- **Hölder's inequality** for the integral of a product. -/
private theorem integral_mul_le_toReal {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {r q : ℝ≥0∞} [ENNReal.HolderTriple r q 1] {v f : X → ℝ} (hv : MemLp v r ν)
    (hf : MemLp f q ν) :
    ∫ x, v x * f x ∂ν ≤ (eLpNorm v r ν * eLpNorm f q ν).toReal := by
  have h1 := eLpNorm_smul_le_mul_eLpNorm (p := r) (q := q) (r := 1) hv.aestronglyMeasurable
    hf.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x ↦ v x * f x) ν :=
    hv.aestronglyMeasurable.mul hf.aestronglyMeasurable
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← toReal_eNorm]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hv.eLpNorm_ne_top hf.eLpNorm_ne_top) ?_
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans (le_of_eq ?_) h1)
  exact (eLpNorm_one_eq_lintegral_eNorm hm).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E} {f : E → ℝ}
  {F : E → E} {u η w : E → ℝ} {lam Lam B : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise estimate of the term with the field `F`. -/
private theorem field_pointwise {ℓ m G : E →L[ℝ] ℝ} {v : E} {e t : ℝ} (hlam : 0 < lam)
    (he : 0 ≤ e) (he1 : e ≤ 1) (ht : 0 ≤ t) (hG : G = (e ^ 2) • ℓ + t • ((2 * e) • m)) :
    G v ≤ lam / 8 * (e ^ 2 * ‖ℓ‖ ^ 2) + t ^ 2 * ‖m‖ ^ 2 + (2 / lam + 1) * ‖v‖ ^ 2 := by
  have h1 : ℓ v ≤ ‖ℓ‖ * ‖v‖ := (le_abs_self _).trans (ℓ.le_opNorm v)
  have h2 : m v ≤ ‖m‖ * ‖v‖ := (le_abs_self _).trans (m.le_opNorm v)
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg e)
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ t * (2 * e))
  have h5 : e ^ 2 * (‖ℓ‖ * ‖v‖) ≤ e ^ 2 * (lam / 8 * ‖ℓ‖ ^ 2 + 2 / lam * ‖v‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg e)
    have : 0 ≤ lam / 8 * (‖ℓ‖ - 4 / lam * ‖v‖) ^ 2 := by positivity
    have h : lam / 8 * (‖ℓ‖ - 4 / lam * ‖v‖) ^ 2 =
        lam / 8 * ‖ℓ‖ ^ 2 - ‖ℓ‖ * ‖v‖ + 2 / lam * ‖v‖ ^ 2 := by
      field_simp
      ring
    linarith
  have h6 : e ^ 2 ≤ 1 := pow_le_one₀ he he1
  have h7 : e ^ 2 * (2 / lam * ‖v‖ ^ 2) ≤ 1 * (2 / lam * ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_right h6 (by positivity)
  have h8 : e ^ 2 * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h6 (by positivity)
  have h9 : G v = e ^ 2 * ℓ v + t * (2 * e) * m v := by
    rw [hG]
    simp
    ring
  rw [h9]
  nlinarith [sq_nonneg (t * ‖m‖ - e * ‖v‖)]

/-- The `L²` norm of the differential of `η w`, estimated by the two terms of the product rule. -/
private theorem sq_eLpNorm_weakFDeriv_le (hw : MemWkp volume Ω 2 1 w) (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) :
    Integrable (fun x ↦ η x ^ 2 * ‖weakFDeriv volume Ω w x‖ ^ 2) (volume.restrict Ω) ∧
    Integrable (fun x ↦ w x ^ 2 * ‖fderiv ℝ η x‖ ^ 2) (volume.restrict Ω) ∧
    (eLpNorm (weakFDeriv volume Ω fun x ↦ η x • w x) 2 (volume.restrict Ω)).toReal ^ 2 ≤
      2 * (∫ x in Ω, η x ^ 2 * ‖weakFDeriv volume Ω w x‖ ^ 2) +
        2 * ∫ x in Ω, w x ^ 2 * ‖fderiv ℝ η x‖ ^ 2 := by
  have h1 : MemLp (fun x ↦ η x • weakFDeriv volume Ω w x) 2 (volume.restrict Ω) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2
      ((hη.continuous.memLp_of_hasCompactSupport hηc).restrict _ : MemLp η ⊤ _)
      (hw.memLp_weakFDeriv le_rfl)
  have h2 : MemLp (fun x ↦ w x • fderiv ℝ η x) 2 (volume.restrict Ω) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2 hw.memLp
      (((hη.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
        (hηc.fderiv ℝ)).restrict _ : MemLp (fderiv ℝ η) ⊤ _)
  have i1 : Integrable (fun x ↦ η x ^ 2 * ‖weakFDeriv volume Ω w x‖ ^ 2) (volume.restrict Ω) := by
    refine h1.norm.integrable_sq.congr (ae_of_all _ fun x ↦ ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have i2 : Integrable (fun x ↦ w x ^ 2 * ‖fderiv ℝ η x‖ ^ 2) (volume.restrict Ω) := by
    refine h2.norm.integrable_sq.congr (ae_of_all _ fun x ↦ ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨i1, i2, ?_⟩
  have hD := (hw.hasWeakFDeriv_weakFDeriv le_rfl).weakFDeriv_smul_of_contDiffOn hη.contDiffOn
  have hD' : weakFDeriv volume Ω (fun x ↦ η x • w x) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ η x • weakFDeriv volume Ω w x + w x • fderiv ℝ η x := by
    filter_upwards [hD] with x hx
    rw [hx]
    ext y
    simp [mul_comm]
  have h12 : MemLp (fun x ↦ η x • weakFDeriv volume Ω w x + w x • fderiv ℝ η x) 2
    (volume.restrict Ω) := h1.add h2
  rw [eLpNorm_congr_ae hD', ← integral_norm_sq_eq h12, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono h12.norm.integrable_sq ((i1.const_mul 2).add (i2.const_mul 2)) fun x ↦ ?_
  have h3 := norm_add_le (η x • weakFDeriv volume Ω w x) (w x • fderiv ℝ η x)
  have h4 : ‖η x • weakFDeriv volume Ω w x‖ ^ 2 = η x ^ 2 * ‖weakFDeriv volume Ω w x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h5 : ‖w x • fderiv ℝ η x‖ ^ 2 = w x ^ 2 * ‖fderiv ℝ η x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  dsimp only
  rw [← h4, ← h5]
  nlinarith [sq_nonneg (‖η x • weakFDeriv volume Ω w x‖ - ‖w x • fderiv ℝ η x‖),
    norm_nonneg (η x • weakFDeriv volume Ω w x + w x • fderiv ℝ η x)]

/-- The estimate of the term with `f`, by duality and the Sobolev inequality. -/
private theorem integral_source_le {r q : ℝ≥0∞} [ENNReal.HolderTriple r q 1] {a : ℝ≥0∞}
    (ha : a ≠ ⊤) (hW : MemWkp volume Ω 2 1 fun x ↦ η x • w x)
    (hS : eLpNorm (fun x ↦ η x • w x) r (volume.restrict Ω) ≤
      a * eLpNorm (weakFDeriv volume Ω fun x ↦ η x • w x) 2 (volume.restrict Ω))
    (hf : MemLp f q (volume.restrict Ω)) (hη : Continuous η) (hηI : ∀ x, η x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x ↦ f x * (η x ^ 2 * w x)) (volume.restrict Ω) ∧
    ∫ x in Ω, f x * (η x ^ 2 * w x) ≤ (a * eLpNorm f q (volume.restrict Ω)).toReal *
      (eLpNorm (weakFDeriv volume Ω fun x ↦ η x • w x) 2 (volume.restrict Ω)).toReal := by
  have hN := (hW.memLp_weakFDeriv le_rfl).eLpNorm_ne_top
  have hr0 : r ≠ 0 := by
    rintro rfl
    simpa using ENNReal.HolderTriple.inv_add_inv_eq_inv 0 q 1
  have hv : MemLp (fun x ↦ η x • w x) r (volume.restrict Ω) :=
    (memLp_iff_eLpNorm_of_ne_zero hr0).2 (hS.trans_lt (ENNReal.mul_lt_top ha.lt_top hN.lt_top))
  have hm : AEStronglyMeasurable (fun x ↦ η x * f x) (volume.restrict Ω) :=
    hη.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hle (x : E) : ‖η x * f x‖ ≤ ‖f x‖ := by
    rw [norm_mul, Real.norm_of_nonneg (hηI x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hηI x).2
  have hg : MemLp (fun x ↦ η x * f x) q (volume.restrict Ω) := hf.of_le hm (ae_of_all _ hle)
  have he : (fun x ↦ f x * (η x ^ 2 * w x)) = fun x ↦ η x • w x * (η x * f x) := by
    funext x
    simp only [smul_eq_mul]
    ring
  rw [he]
  refine ⟨memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hv hg),
    (integral_mul_le_toReal hv hg).trans ?_⟩
  rw [← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha hf.eLpNorm_ne_top) hN) ?_
  calc _ ≤ a * eLpNorm (weakFDeriv volume Ω fun x ↦ η x • w x) 2 (volume.restrict Ω) *
        eLpNorm f q (volume.restrict Ω) := mul_le_mul' hS (eLpNorm_mono hm hle)
    _ = _ := by ring

/-- **Caccioppoli inequality with source terms**: for a weak subsolution of
`−∇·(A ∇u) + b·∇u ≤ f − ∇·F` on a set of finite measure, with a smooth cutoff `0 ≤ η ≤ 1` and
`α = |{u > k}|`,
`(lam/4) ∫ η² |D(u − k)₊|² ≤ ∫ ((4 Lam²/lam + lam/8 + 1) |Dη|² + (B²/lam) η²) (u − k)₊²
  + (2/lam + 1) (α^{1/2 − 1/s} ‖F‖_{L^s})² + (4/lam) (S α^θ ‖f‖_{L^q})²`.
Here `S` and `θ` are the constant and the exponent of a Sobolev inequality in `L^r`,
`1/r + 1/q = 1`, for functions vanishing off a set. -/
theorem IsWeakSubsolution.lintegral_energy_estimate_source {r q s : ℝ≥0∞}
    [ENNReal.HolderTriple r q 1] (hs : 2 ≤ s) {S : ℝ≥0} {θ : ℝ} (hθ : 0 ≤ θ)
    (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → ∀ V : Set E,
      (∀ᵐ x ∂volume.restrict (Ω : Set E), x ∉ V → v x = 0) → eLpNorm v r (volume.restrict Ω) ≤
        S * volume V ^ θ * eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω))
    (h : IsWeakSubsolution Ω A b f F u) (hΩ : volume (Ω : Set E) ≠ ⊤)
    (hA : IsEllipticCoeff Ω lam Lam A) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hf : MemLp f q (volume.restrict Ω))
    (hF : MemLp F s (volume.restrict Ω)) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) (hηI : ∀ x, η x ∈ Icc (0 : ℝ) 1) (k : ℝ) :
    ∫⁻ x in Ω, ENNReal.ofReal (lam / 4 * (η x ^ 2 *
        ‖{y | k < u y}.indicator (weakFDeriv volume Ω u) x‖ ^ 2)) ≤
      (∫⁻ x in Ω, ENNReal.ofReal (((4 * Lam ^ 2 / lam + lam / 8 + 1) * ‖fderiv ℝ η x‖ ^ 2 +
        B ^ 2 / lam * η x ^ 2) * max (u x - k) 0 ^ 2)) +
      (ENNReal.ofReal (2 / lam + 1) * (volume (Ω ∩ {x | k < u x}) ^ (1 / 2 - 1 / s.toReal) *
          eLpNorm F s (volume.restrict Ω)) ^ 2 +
        ENNReal.ofReal (4 / lam) * (S * volume (Ω ∩ {x | k < u x}) ^ θ *
          eLpNorm f q (volume.restrict Ω)) ^ 2) := by
  have hlam := hA.lam_pos
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ
  have hw := h.1.posPart_sub_const_of_measure_ne_top hΩ k
  have hDw := h.1.weakFDeriv_posPart_sub_const k
  set w : E → ℝ := fun x ↦ max (u x - k) 0 with hw_def
  set Dw := {y | k < u y}.indicator (weakFDeriv volume Ω u) with hDw_def
  set V : Set E := Ω ∩ {x | k < u x} with hV
  have hw0 (x : E) : 0 ≤ w x := le_max_right _ _
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hW₀ : MemWkpZero volume Ω 2 1 fun x ↦ η x • w x :=
    hw.memWkpZero_contDiffOn_smul one_le_two ENNReal.ofNat_ne_top
      (by exact_mod_cast hη1.contDiffOn) hηc hηΩ
  -- the Sobolev inequality on the level set and on the whole domain
  have hαt : volume V ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hΩ
  have hat : (S : ℝ≥0∞) * volume V ^ θ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ hαt)
  have hSW := hS _ hW₀ V (by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxV
    have : w x = 0 := max_eq_right (sub_nonpos.2 (not_lt.1 fun h' : k < u x ↦ hxV ⟨hx, h'⟩))
    simp [this])
  have hSΩ (v : E → ℝ) (hv : MemWkpZero volume Ω 2 1 v) : eLpNorm v r (volume.restrict Ω) ≤
      (S * (volume (Ω : Set E) ^ θ).toNNReal : ℝ≥0) * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω)) := by
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg hθ hΩ)]
    refine (hS v hv Ω ?_).trans (mul_le_mul' le_rfl le_add_self)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx hx' using absurd hx hx'
  -- the field on the level set
  have hVm : NullMeasurableSet {y | k < u y} (volume.restrict (Ω : Set E)) :=
    nullMeasurableSet_lt aemeasurable_const h.1.memLp.aestronglyMeasurable.aemeasurable
  set Fk := {y | k < u y}.indicator F
  have hFs : MemLp Fk s (volume.restrict Ω) :=
    hF.of_le (hF.aestronglyMeasurable.indicator₀ hVm)
      (ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _)
  have hF2 : MemLp Fk 2 (volume.restrict Ω) := hFs.mono_exponent hs
  have hFk : eLpNorm Fk 2 (volume.restrict Ω) ≤
      volume V ^ (1 / 2 - 1 / s.toReal) * eLpNorm F s (volume.restrict Ω) := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_eq_zero (ν := volume.restrict Ω)
      (A := {y | k < u y}) (ae_of_all _ fun x hx ↦ indicator_of_notMem hx F)
      hFs.aestronglyMeasurable hs
    rw [Measure.restrict_apply₀ hVm, inter_comm, mul_comm, ENNReal.toReal_ofNat] at h1
    exact h1.trans (mul_le_mul' le_rfl (eLpNorm_mono hFs.aestronglyMeasurable
      fun x ↦ norm_indicator_le_norm_self _ _))
  -- the tested equation
  have hsupp : Function.support (fun x ↦ η x ^ 2) ⊆ Function.support η := fun x hx hx0 ↦
    hx (by simp [hx0])
  have ht := h.integral_le_smul_of_embedding hSΩ hA hb hB hf (hF.mono_exponent hs) hw hw0
    (hη.pow 2) (hηc.mono hsupp) ((closure_mono hsupp).trans hηΩ) fun x ↦ sq_nonneg _
  obtain ⟨i1, i2, hE⟩ := energy_estimate_of_tested h.1 hΩ hA hb hB hη hηc (fun x ↦ (hηI x).1) k ht
  obtain ⟨j1, j2, hN⟩ := sq_eLpNorm_weakFDeriv_le hw hη1 hηc
  obtain ⟨j3, hT⟩ := integral_source_le hat hW₀.memWkp hSW hf hη.continuous hηI
  set N := (eLpNorm (weakFDeriv volume Ω fun x ↦ η x • w x) 2 (volume.restrict Ω)).toReal
  set a := (S * volume V ^ θ * eLpNorm f q (volume.restrict Ω)).toReal with ha
  have hDw2 : (fun x ↦ η x ^ 2 * ‖weakFDeriv volume Ω w x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ η x ^ 2 * ‖Dw x‖ ^ 2 := by
    filter_upwards [hDw] with x hx
    rw [hx]
  have j1' := j1.congr hDw2
  rw [integral_congr_ae hDw2] at hN
  -- integrability of the field term
  have hsq : ContDiff ℝ 1 fun x ↦ η x ^ 2 := hη1.pow 2
  have hDsq (x : E) : fderiv ℝ (fun x ↦ η x ^ 2) x = (2 * η x) • fderiv ℝ η x := by
    simpa using fderiv_fun_pow 2 (hη1.differentiable one_ne_zero x)
  have hG : MemLp (fun x ↦ η x ^ 2 • weakFDeriv volume Ω w x +
      w x • fderiv ℝ (fun x ↦ η x ^ 2) x) 2 (volume.restrict Ω) := by
    refine ((hw.memWkpZero_contDiffOn_smul one_le_two ENNReal.ofNat_ne_top
      (by exact_mod_cast hsq.contDiffOn) (hηc.mono hsupp)
      ((closure_mono hsupp).trans hηΩ)).memWkp.memLp_weakFDeriv le_rfl).ae_eq ?_
    filter_upwards [(hw.hasWeakFDeriv_weakFDeriv le_rfl).weakFDeriv_smul_of_contDiffOn
      hsq.contDiffOn] with x hx
    rw [hx]
    ext y
    simp [mul_comm]
  have j4 : Integrable (fun x ↦ (η x ^ 2 • weakFDeriv volume Ω w x +
      w x • fderiv ℝ (fun x ↦ η x ^ 2) x) (F x)) (volume.restrict Ω) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hG
      (hF.mono_exponent hs))
  have j5 := hF2.norm.integrable_sq
  set X := ∫ x in Ω, η x ^ 2 * ‖Dw x‖ ^ 2 with hX
  set Z := ∫ x in Ω, w x ^ 2 * ‖fderiv ℝ η x‖ ^ 2 with hZ
  have hfield : ∫ x in Ω, (η x ^ 2 • weakFDeriv volume Ω w x +
      w x • fderiv ℝ (fun x ↦ η x ^ 2) x) (F x) ≤
      lam / 8 * X + Z + (2 / lam + 1) * (eLpNorm Fk 2 (volume.restrict Ω)).toReal ^ 2 := by
    rw [← integral_norm_sq_eq hF2, hX, hZ, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (j1'.const_mul _) j2,
      ← integral_add (by exact (j1'.const_mul _).add j2) (j5.const_mul _)]
    refine integral_mono_ae j4 (((j1'.const_mul _).add j2).add (j5.const_mul _)) ?_
    filter_upwards [hDw] with x hx
    rw [hx, hDsq]
    by_cases hxk : k < u x
    · have hFx : Fk x = F x := indicator_of_mem (show x ∈ {y | k < u y} from hxk) F
      rw [hFx]
      exact field_pointwise hlam (hηI x).1 (hηI x).2 (hw0 x) rfl
    · have hDx : Dw x = 0 := indicator_of_notMem hxk _
      have hwx : w x = 0 := max_eq_right (sub_nonpos.2 (not_lt.1 hxk))
      rw [hDx, hwx]
      exact le_of_eq_of_le (b := 0) (by simp) (by positivity)
  rw [integral_add j3 j4, integral_const_mul] at hE
  -- absorb
  set Φ := (eLpNorm Fk 2 (volume.restrict Ω)).toReal
  set Q := ∫ x in Ω, (4 * Lam ^ 2 / lam * ‖fderiv ℝ η x‖ ^ 2 + B ^ 2 / lam * η x ^ 2) * w x ^ 2
    with hQ
  have hreal : lam / 4 * X ≤ Q + (lam / 8 + 1) * Z + ((2 / lam + 1) * Φ ^ 2 + 4 / lam * a ^ 2) := by
    have h1 : a * N ≤ lam / 16 * N ^ 2 + 4 / lam * a ^ 2 := by
      have h2 : 0 ≤ lam / 16 * (N - 8 / lam * a) ^ 2 := by positivity
      have h3 : lam / 16 * (N - 8 / lam * a) ^ 2 =
          lam / 16 * N ^ 2 - a * N + 4 / lam * a ^ 2 := by
        field_simp
        ring
      linarith
    have h4 := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ lam / 16)
    linarith
  have j6 : Integrable (fun x ↦ ((4 * Lam ^ 2 / lam + lam / 8 + 1) * ‖fderiv ℝ η x‖ ^ 2 +
      B ^ 2 / lam * η x ^ 2) * w x ^ 2) (volume.restrict Ω) :=
    (i2.add (j2.const_mul (lam / 8 + 1))).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.add_apply]
      ring)
  have hQZ : ∫ x in Ω, ((4 * Lam ^ 2 / lam + lam / 8 + 1) * ‖fderiv ℝ η x‖ ^ 2 +
      B ^ 2 / lam * η x ^ 2) * w x ^ 2 = Q + (lam / 8 + 1) * Z := by
    rw [hQ, hZ, ← integral_const_mul, ← integral_add i2 (j2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal (j1'.const_mul _) (ae_of_all _ fun x ↦ by positivity),
    ← ofReal_integral_eq_lintegral_ofReal j6 (ae_of_all _ fun x ↦ by positivity), hQZ,
    integral_const_mul]
  refine (ENNReal.ofReal_le_ofReal hreal).trans (ENNReal.ofReal_add_le.trans
    (add_le_add le_rfl (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))))
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hF2.eLpNorm_ne_top]
    gcongr
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top hat hf.eLpNorm_ne_top)]

end EllipticRegularity
