import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Energy
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Support
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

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

/-- **Hölder's inequality** for the integral of a product. -/
theorem integral_mul_le_toReal {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {r q : ℝ≥0∞} [ENNReal.HolderTriple r q 1] {v f : X → ℝ} (hv : MemLp v r ν)
    (hf : MemLp f q ν) :
    ∫ x, v x * f x ∂ν ≤ (eLpNorm v r ν * eLpNorm f q ν).toReal := by
  refine (le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.mul_ne_top hv.eLpNorm_ne_top hf.eLpNorm_ne_top)).1 ?_)
  rw [← Real.eNorm_eq_ofReal_abs]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((eLpNorm_one_eq_lintegral_eNorm
    (hv.aestronglyMeasurable.mul hf.aestronglyMeasurable)).symm.trans_le
      (eLpNorm_smul_le_mul_eLpNorm hv.aestronglyMeasurable hf.aestronglyMeasurable))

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
  have h5 : 0 ≤ lam / 8 * (e * ‖ℓ‖ - 4 / lam * (e * ‖v‖)) ^ 2 := by positivity
  have h6 : lam / 8 * (e * ‖ℓ‖ - 4 / lam * (e * ‖v‖)) ^ 2 =
      lam / 8 * (e ^ 2 * ‖ℓ‖ ^ 2) - e ^ 2 * (‖ℓ‖ * ‖v‖) + e ^ 2 * (2 / lam * ‖v‖ ^ 2) := by
    field_simp
    ring
  have h7 : e ^ 2 * ((2 / lam + 1) * ‖v‖ ^ 2) ≤ (2 / lam + 1) * ‖v‖ ^ 2 :=
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ he he1)
  have h8 : G v = e ^ 2 * ℓ v + t * (2 * e) * m v := by
    simp [hG, mul_assoc]
  linarith [sq_nonneg (t * ‖m‖ - e * ‖v‖)]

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
    simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using h1.norm.integrable_sq
  have i2 : Integrable (fun x ↦ w x ^ 2 * ‖fderiv ℝ η x‖ ^ 2) (volume.restrict Ω) := by
    simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using h2.norm.integrable_sq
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
  rw [eLpNorm_congr_ae hD', ← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two h12,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono h12.norm.integrable_sq ((i1.const_mul 2).add (i2.const_mul 2)) fun x ↦ ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans_eq ?_)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_add]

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

/-- The `L²` norm of a field on a superlevel set, by Hölder's inequality:
`‖F 1_{u>k}‖_{L²(Ω)} ≤ |Ω ∩ {u > k}|^{1/2 − 1/s} ‖F‖_{L^s(Ω)}` for `s ≥ 2`. -/
private theorem eLpNorm_indicator_superlevel_le {s : ℝ≥0∞} (hs : 2 ≤ s)
    (hu : AEMeasurable u (volume.restrict Ω)) (hF : MemLp F s (volume.restrict Ω)) (k : ℝ) :
    MemLp ({y | k < u y}.indicator F) s (volume.restrict Ω) ∧
      eLpNorm ({y | k < u y}.indicator F) 2 (volume.restrict Ω) ≤
        volume ((Ω : Set E) ∩ {x | k < u x}) ^ (1 / 2 - 1 / s.toReal) *
          eLpNorm F s (volume.restrict Ω) := by
  have hVm : NullMeasurableSet {y | k < u y} (volume.restrict (Ω : Set E)) :=
    nullMeasurableSet_lt aemeasurable_const hu
  have hFs : MemLp ({y | k < u y}.indicator F) s (volume.restrict Ω) :=
    hF.of_le (hF.aestronglyMeasurable.indicator₀ hVm)
      (ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _)
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_eq_zero (ν := volume.restrict Ω)
    (A := {y | k < u y}) (ae_of_all _ fun x hx ↦ indicator_of_notMem hx F)
    hFs.aestronglyMeasurable hs
  rw [Measure.restrict_apply₀ hVm, inter_comm, mul_comm, ENNReal.toReal_ofNat] at h1
  exact ⟨hFs, h1.trans (mul_le_mul' le_rfl (eLpNorm_mono hFs.aestronglyMeasurable
    fun x ↦ norm_indicator_le_norm_self _ _))⟩

/-- **The term with the field `F`** in the energy estimate, tested with `η² (u − k)₊`, by Young's
inequality:
`∫ F·∇(η² (u−k)₊) ≤ (lam/8) ∫ η² |D(u−k)₊|² + ∫ (u−k)₊² |Dη|² + (2/lam + 1) ∫_{u>k} |F|²`. -/
private theorem integral_field_le (hlam : 0 < lam) (hu : MemWkp volume Ω 2 1 u)
    (hΩ : volume (Ω : Set E) ≠ ⊤) (hF : MemLp F 2 (volume.restrict Ω)) (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (hηI : ∀ x, η x ∈ Icc (0 : ℝ) 1) (k : ℝ) :
    Integrable (fun x ↦ (η x ^ 2 • weakFDeriv volume Ω (fun x ↦ max (u x - k) 0) x +
      max (u x - k) 0 • fderiv ℝ (fun x ↦ η x ^ 2) x) (F x)) (volume.restrict Ω) ∧
    ∫ x in Ω, (η x ^ 2 • weakFDeriv volume Ω (fun x ↦ max (u x - k) 0) x +
      max (u x - k) 0 • fderiv ℝ (fun x ↦ η x ^ 2) x) (F x) ≤
      lam / 8 * (∫ x in Ω, η x ^ 2 * ‖{y | k < u y}.indicator (weakFDeriv volume Ω u) x‖ ^ 2) +
        (∫ x in Ω, max (u x - k) 0 ^ 2 * ‖fderiv ℝ η x‖ ^ 2) +
        (2 / lam + 1) *
          (eLpNorm ({y | k < u y}.indicator F) 2 (volume.restrict Ω)).toReal ^ 2 := by
  have hw := hu.posPart_sub_const_of_measure_ne_top hΩ k
  have hDw := hu.weakFDeriv_posPart_sub_const k
  have hF2 := (eLpNorm_indicator_superlevel_le le_rfl
    hu.memLp.aestronglyMeasurable.aemeasurable hF k).1
  obtain ⟨j1, j2, -⟩ := sq_eLpNorm_weakFDeriv_le hw hη hηc
  replace j1 : Integrable (fun x ↦ η x ^ 2 *
      ‖{y | k < u y}.indicator (weakFDeriv volume Ω u) x‖ ^ 2) (volume.restrict Ω) :=
    j1.congr (hDw.mono fun x hx ↦ by simp only [hx])
  have hsq : ContDiff ℝ 1 fun x ↦ η x ^ 2 := hη.pow 2
  have hsc : HasCompactSupport fun x ↦ η x ^ 2 := hηc.comp_left (g := (· ^ 2)) (by simp)
  have j4 : Integrable (fun x ↦ (η x ^ 2 • weakFDeriv volume Ω (fun x ↦ max (u x - k) 0) x +
      max (u x - k) 0 • fderiv ℝ (fun x ↦ η x ^ 2) x) (F x)) (volume.restrict Ω) := by
    refine memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1
      (MemLp.add ?_ ?_ : MemLp _ 2 _) hF)
    · exact (ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2
        ((hsq.continuous.memLp_of_hasCompactSupport hsc).restrict _ : MemLp _ ⊤ _)
        (hw.memLp_weakFDeriv le_rfl)
    · exact (ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 2 hw.memLp
        (((hsq.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
          (hsc.fderiv ℝ)).restrict _ : MemLp _ ⊤ _)
  have j5 := hF2.norm.integrable_sq
  refine ⟨j4, ?_⟩
  rw [← L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two hF2,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (j1.const_mul _) j2,
    ← integral_add (by exact (j1.const_mul _).add j2) (j5.const_mul _)]
  refine integral_mono_ae j4 (((j1.const_mul _).add j2).add (j5.const_mul _)) ?_
  filter_upwards [hDw] with x hx
  have hDsq : fderiv ℝ (fun x ↦ η x ^ 2) x = (2 * η x) • fderiv ℝ η x := by
    simpa using fderiv_fun_pow 2 (hη.differentiable one_ne_zero x)
  rw [hx, hDsq]
  by_cases hxk : k < u x
  · rw [indicator_of_mem (show x ∈ {y | k < u y} from hxk) F]
    exact field_pointwise hlam (hηI x).1 (hηI x).2 (le_max_right _ _) rfl
  · rw [indicator_of_notMem hxk, max_eq_right (sub_nonpos.2 (not_lt.1 hxk))]
    exact le_of_eq_of_le (b := 0) (by simp) (by positivity)

/-- A Sobolev inequality with the measure of the set off which the functions vanish gives an
embedding of `H¹₀(Ω)` into `L^r`. -/
private theorem eLpNorm_le_of_vanishing_off {r : ℝ≥0∞} {S : ℝ≥0} {θ : ℝ} (hθ : 0 ≤ θ)
    (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → ∀ V : Set E,
      (∀ᵐ x ∂volume.restrict (Ω : Set E), x ∉ V → v x = 0) → eLpNorm v r (volume.restrict Ω) ≤
        S * volume V ^ θ * eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω))
    (hΩ : volume (Ω : Set E) ≠ ⊤) (v : E → ℝ) (hv : MemWkpZero volume Ω 2 1 v) :
    eLpNorm v r (volume.restrict Ω) ≤
      (S * (volume (Ω : Set E) ^ θ).toNNReal : ℝ≥0) * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω)) := by
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg hθ hΩ)]
  refine (hS v hv Ω ?_).trans (mul_le_mul' le_rfl le_add_self)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx hx' using absurd hx hx'

/-- Young's inequality `a N ≤ (lam/16) N² + (4/lam) a²`. -/
private theorem mul_le_young (hlam : 0 < lam) (a N : ℝ) :
    a * N ≤ lam / 16 * N ^ 2 + 4 / lam * a ^ 2 := by
  have h1 : 0 ≤ lam / 16 * (N - 8 / lam * a) ^ 2 := by positivity
  have h2 : lam / 16 * (N - 8 / lam * a) ^ 2 =
      lam / 16 * N ^ 2 - a * N + 4 / lam * a ^ 2 := by field_simp; ring
  linarith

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
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ
  have hlam := hA.lam_pos
  have hw := h.1.posPart_sub_const_of_measure_ne_top hΩ k
  have hDw := h.1.weakFDeriv_posPart_sub_const k
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  obtain ⟨hFs, hFk⟩ := eLpNorm_indicator_superlevel_le hs
    h.1.memLp.aestronglyMeasurable.aemeasurable hF k
  obtain ⟨j4, hfield⟩ := integral_field_le hlam h.1 hΩ (hF.mono_exponent hs) hη1 hηc hηI k
  set w : E → ℝ := fun x ↦ max (u x - k) 0
  set Dw := {y | k < u y}.indicator (weakFDeriv volume Ω u)
  set V : Set E := Ω ∩ {x | k < u x}
  have hW₀ : MemWkpZero volume Ω 2 1 fun x ↦ η x • w x :=
    hw.memWkpZero_contDiffOn_smul one_le_two ENNReal.ofNat_ne_top
      (by exact_mod_cast hη1.contDiffOn) hηc hηΩ
  -- the Sobolev inequality on the level set and on the whole domain
  have hat : (S : ℝ≥0∞) * volume V ^ θ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hθ (measure_ne_top_of_subset inter_subset_left hΩ))
  have hSW := hS _ hW₀ V (by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxV
    have : w x = 0 := max_eq_right (sub_nonpos.2 (not_lt.1 fun h' : k < u x ↦ hxV ⟨hx, h'⟩))
    simp [this])
  -- the tested equation
  have ht := h.integral_le_smul_of_embedding (eLpNorm_le_of_vanishing_off hθ hS hΩ) hA hb hB hf
    (hF.mono_exponent hs) hw
    (fun x ↦ le_max_right _ _) (hη.pow 2) (hηc.comp_left (g := (· ^ 2)) (by simp))
    ((tsupport_comp_subset (g := (· ^ 2)) (by simp) η).trans hηΩ) fun x ↦ sq_nonneg _
  obtain ⟨i1, i2, hE⟩ := energy_estimate_of_tested h.1 hΩ hA hb hB hη hηc (fun x ↦ (hηI x).1) k ht
  obtain ⟨j1, j2, hN⟩ := sq_eLpNorm_weakFDeriv_le hw hη1 hηc
  obtain ⟨j3, hT⟩ := integral_source_le hat hW₀.memWkp hSW hf hη.continuous hηI
  have hDw2 : (fun x ↦ η x ^ 2 * ‖weakFDeriv volume Ω w x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ η x ^ 2 * ‖Dw x‖ ^ 2 := hDw.mono fun x hx ↦ by simp only [hx]
  rw [integral_congr_ae hDw2] at hN
  rw [integral_add j3 j4, integral_const_mul] at hE
  -- absorb
  set N := (eLpNorm (weakFDeriv volume Ω fun x ↦ η x • w x) 2 (volume.restrict Ω)).toReal
  set a := (S * volume V ^ θ * eLpNorm f q (volume.restrict Ω)).toReal
  have h1 := mul_le_young hlam a N
  have h4 := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ lam / 16)
  have hQ : (fun x ↦ ((4 * Lam ^ 2 / lam + lam / 8 + 1) * ‖fderiv ℝ η x‖ ^ 2 +
      B ^ 2 / lam * η x ^ 2) * w x ^ 2) = fun x ↦ (4 * Lam ^ 2 / lam * ‖fderiv ℝ η x‖ ^ 2 +
        B ^ 2 / lam * η x ^ 2) * w x ^ 2 + (lam / 8 + 1) * (w x ^ 2 * ‖fderiv ℝ η x‖ ^ 2) := by
    funext x; ring
  have j6 := i2.add (j2.const_mul (lam / 8 + 1))
  rw [← ofReal_integral_eq_lintegral_ofReal ((j1.congr hDw2).const_mul _)
      (ae_of_all _ fun x ↦ by positivity),
    ← ofReal_integral_eq_lintegral_ofReal (hQ ▸ j6) (ae_of_all _ fun x ↦ by positivity), hQ,
    integral_add i2 (j2.const_mul _), integral_const_mul, integral_const_mul]
  refine (ENNReal.ofReal_le_ofReal (q := _ + ((2 / lam + 1) *
    (eLpNorm ({y | k < u y}.indicator F) 2 (volume.restrict Ω)).toReal ^ 2 + 4 / lam * a ^ 2))
    (by linarith)).trans (ENNReal.ofReal_add_le.trans
      (add_le_add le_rfl (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))))
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hFs.mono_exponent hs).eLpNorm_ne_top]
    gcongr
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top hat hf.eLpNorm_ne_top)]

end EllipticRegularity
