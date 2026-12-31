import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Cordes.MixedSymbolDerivatives
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The two-derivative Cordes estimate for left quantization -/

open MeasureTheory SchwartzMap FourierTransform Set Filter
open scoped ContDiff Real RealInnerProductSpace ENNReal ComplexConjugate

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "P" => WithLp 2 (E × E)

/-- The square of the inverse Helmholtz weight is integrable in dimension less than `4`. -/
private theorem lintegral_inverseHelmholtzWeightSq_ne_top (hd : Module.finrank ℝ E < 4) :
    (∫⁻ x : E, inverseHelmholtzWeightSq x) ≠ ⊤ := by
  have hd' : (Module.finrank ℝ E : ℝ) < (4 : ℝ) := by exact_mod_cast hd
  have hi := integrable_rpow_neg_one_add_norm_sq
    (E := E) (μ := (volume : Measure E)) hd'
  have hh (x : E) : inverseHelmholtzWeightSq x ≤
      ENNReal.ofReal (((1 : ℝ) + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2)) := by
    have hpi : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hle : (1 : ℝ) + ‖x‖ ^ 2 ≤ helmholtzWeight x := by
      unfold helmholtzWeight
      nlinarith [sq_nonneg ‖x‖]
    unfold inverseHelmholtzWeightSq
    rw [← ENNReal.ofReal_inv_of_pos (helmholtzWeight_pos x),
      ← ENNReal.ofReal_pow (inv_nonneg.mpr (helmholtzWeight_pos x).le)]
    have he : -(4 : ℝ) / 2 = -(2 : ℝ) := by norm_num
    rw [he, Real.rpow_neg (by positivity : 0 ≤ (1 : ℝ) + ‖x‖ ^ 2), Real.rpow_two, ← inv_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.mpr (helmholtzWeight_pos x).le)
      (inv_anti₀ (by positivity) hle) 2)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hh)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _)]
  exact ENNReal.ofReal_ne_top

/-- There is a compactly supported Schwartz function that is not zero. -/
private theorem exists_nonzero_compact_window :
    ∃ w : 𝓢(E, ℂ), HasCompactSupport (w : E → ℂ) ∧
      0 < ∫ x, ‖w x‖ ^ 2 := by
  obtain ⟨b, -, hb, hbD, -, hb₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (s := (univ : Set E))
      (x := (0 : E)) univ_mem
  let q (x : E) : ℂ := b x
  have hq : HasCompactSupport q := hb.comp_left (map_zero Complex.ofRealCLM)
  have hs : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp hbD
  let w := hq.toSchwartzMap hs
  refine ⟨w, hq, ?_⟩
  have hz : w 0 = 1 := by
    change (b (0 : E) : ℂ) = 1
    rw [hb₀, Complex.ofReal_one]
  exact (w.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := 0) (show HasCompactSupport (fun x ↦ ‖w x‖ ^ 2) from by
      change HasCompactSupport (fun x ↦ ‖q x‖ ^ 2)
      simp only [pow_two]
      exact hq.norm.mul_right (f' := fun x ↦ ‖q x‖)) (fun _ ↦ sq_nonneg _) (by rw [hz]; norm_num)

/-- Cordes's bilinear bound for smooth left symbols in dimension at most
three, with only two bounded derivatives required in each block. -/
theorem exists_enorm_leftSymbolPairing_le (hd : Module.finrank ℝ E < 4) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {a : P → ℂ} (_ha : ContDiff ℝ ∞ a) {M : ℝ},
      HasBoundedMixedDerivatives a M → ∀ f g : 𝓢(E, ℂ),
        ‖leftSymbolPairing a f g‖ₑ ≤ C * ENNReal.ofReal M *
          ((∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖g x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) := by
  obtain ⟨w, hw, hpos⟩ := exists_nonzero_compact_window (E := E)
  obtain ⟨D, hD, hSob⟩ := exists_lintegral_sq_localSymbol_helmholtz_le w hw
  let W := ∫⁻ x, ‖w x‖ₑ ^ 2
  have hWe : ENNReal.ofReal (∫ x, ‖w x‖ ^ 2 : ℝ) = W := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((w.memLp 2 two_ne_zero volume).integrable_norm_pow (by norm_num))
      (Eventually.of_forall fun x ↦ sq_nonneg ‖w x‖)]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hW₀ : W ≠ 0 := hWe ▸ ENNReal.ofReal_ne_zero_iff.mpr hpos
  have hWt : W ≠ ⊤ := hWe ▸ ENNReal.ofReal_ne_top
  let B := ∫⁻ x : E, inverseHelmholtzWeightSq x
  refine ⟨D * B * W⁻¹, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hD (lintegral_inverseHelmholtzWeightSq_ne_top hd))
    (ENNReal.inv_ne_top.mpr hW₀), fun {a} ha {M} hM f g ↦ ?_⟩
  have h := enorm_leftSymbolPairing_mul_window_le w f g hw ha hM.norm_le (hSob ha hM)
  let N := (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖g x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
  change W ^ 2 * ‖leftSymbolPairing a f g‖ₑ ≤ D * ENNReal.ofReal M * B * W * N at h
  change ‖leftSymbolPairing a f g‖ₑ ≤ D * B * W⁻¹ * ENNReal.ofReal M * N
  apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 hW₀) (ENNReal.pow_ne_top hWt)).mp
  refine h.trans_eq ?_
  rw [pow_two]
  calc
    _ = (W * W⁻¹) * (D * ENNReal.ofReal M * B * W * N) := by
      rw [ENNReal.mul_inv_cancel hW₀ hWt, one_mul]
    _ = _ := by ac_rfl

local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The map from Schwartz functions to `L²`. -/
private abbrev schwartzToL2 : 𝓢(E, ℂ) →ₗ[ℂ] L² :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap

/-- Schwartz functions are dense in `L²`. -/
private theorem denseRange_schwartzToL2 : DenseRange (schwartzToL2 (E := E)) :=
  SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top

/-- A function whose pairings with Schwartz functions are bounded in `L²` is itself in `L²`. -/
private theorem exists_memLp_two_of_schwartz_pairing {q : E → ℂ} (hq : Continuous q)
    (hI : ∀ f : 𝓢(E, ℂ), Integrable (fun x ↦ f x * q x)) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ f : 𝓢(E, ℂ), ‖∫ x, f x * q x‖ ≤ B * ‖schwartzToL2 f‖) :
    ∃ h : MemLp q 2 volume, ‖h.toLp q‖ ≤ B := by
  let T : 𝓢(E, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∫ x, f x * q x
      map_add' := fun f g ↦ by
        simpa only [add_apply, add_mul] using integral_add (hI f) (hI g)
      map_smul' := fun c f ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, integral_const_mul] }
  let S := T.extendOfNorm schwartzToL2
  have hS : ‖S‖ ≤ B := ContinuousLinearMap.opNorm_le_bound _ hB₀
    (LinearMap.norm_extendOfNorm_apply_le denseRange_schwartzToL2 B hB)
  let u : L² := (InnerProductSpace.toDual ℂ L²).symm S
  have hu : InnerProductSpace.toDual ℂ L² u = S :=
    (InnerProductSpace.toDual ℂ L²).apply_symm_apply S
  have hU : MemLp (fun x ↦ conj (u x)) 2 volume :=
    (Lp.memLp u).congr_norm
      (RCLike.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      (Eventually.of_forall fun x ↦ (RCLike.norm_conj (u x)).symm)
  have he : q =ᵐ[volume] (fun x ↦ conj (u x)) := by
    refine PDEResLib.ae_eq_of_integral_schwartz_smul_eq hq.locallyIntegrable
      (hU.locallyIntegrable one_le_two) fun f ↦ ?_
    have h := LinearMap.extendOfNorm_eq (f := T) denseRange_schwartzToL2 ⟨B, hB⟩ f
    change S (schwartzToL2 f) = ∫ x, f x * q x at h
    simp only [smul_eq_mul]
    rw [← h, ← hu, InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [f.coeFn_toLp two_ne_zero volume] with x hx
    change (schwartzToL2 f) x = f x at hx
    change (schwartzToL2 f) x * conj (u x) = f x * conj (u x)
    rw [hx]
  have hqLp := hU.ae_eq he.symm
  refine ⟨hqLp, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_congr_ae he]
  rw [eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop)
    (Eventually.of_forall fun x ↦ RCLike.norm_conj (u x))]
  simpa only [← Lp.norm_def, u, LinearIsometryEquiv.norm_map] using hS

/-- Kohn–Nirenberg left quantization on Schwartz inputs, in the 2π Fourier convention. -/
def leftQuantize (a : P → ℂ) (g : 𝓢(E, ℂ)) (x : E) : ℂ :=
  ∫ ξ, a (WithLp.toLp 2 (x, ξ)) * (𝐞 (⟪x, ξ⟫) : ℂ) * 𝓕 g ξ

/-- The integrand of the left quantization of a bounded symbol is bounded by `M |ĝ|`. -/
private theorem norm_leftQuantize_integrand_le {a : P → ℂ} {M : ℝ}
    (hM : ∀ y, ‖a y‖ ≤ M) (g : 𝓢(E, ℂ)) (x ξ : E) :
    ‖a (WithLp.toLp 2 (x, ξ)) * (𝐞 (⟪x, ξ⟫) : ℂ) * 𝓕 g ξ‖ ≤ M * ‖𝓕 g ξ‖ := by
  simp only [norm_mul, Circle.norm_coe, mul_one]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

/-- The integrand of the left quantization of a bounded continuous symbol is integrable. -/
private theorem integrable_leftQuantize_integrand {a : P → ℂ} (ha : Continuous a)
    {M : ℝ} (hM : ∀ y, ‖a y‖ ≤ M) (g : 𝓢(E, ℂ)) (x : E) :
    Integrable (fun ξ ↦ a (WithLp.toLp 2 (x, ξ)) * (𝐞 (⟪x, ξ⟫) : ℂ) * 𝓕 g ξ) := by
  refine ((𝓕 g).integrable.norm.const_mul M).mono'
    (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall
      (norm_leftQuantize_integrand_le hM g x))
  have ht := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.continuous
  have hg := (𝓕 g).continuous
  fun_prop

/-- The left quantization of a bounded continuous symbol gives continuous functions. -/
private theorem continuous_leftQuantize {a : P → ℂ} (ha : Continuous a)
    {M : ℝ} (hM : ∀ y, ‖a y‖ ≤ M) (g : 𝓢(E, ℂ)) : Continuous (leftQuantize a g) := by
  have ht := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.continuous
  unfold leftQuantize
  refine continuous_of_dominated (bound := fun ξ ↦ M * ‖𝓕 g ξ‖)
    (fun x ↦ (integrable_leftQuantize_integrand ha hM g x).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall (norm_leftQuantize_integrand_le hM g x))
    ((𝓕 g).integrable.norm.const_mul _)
    (Eventually.of_forall fun ξ ↦ by fun_prop)

/-- The `L²` norm of a Schwartz function as an integral. -/
private theorem half_rpow_lintegral_schwartz (f : 𝓢(E, ℂ)) :
    (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖schwartzToL2 f‖ := by
  rw [← eLpNorm_two_sq (by fun_prop), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [schwartzToL2, SchwartzMap.norm_toLp, ENNReal.ofReal_toReal,
    (f.memLp 2 two_ne_zero volume).eLpNorm_ne_top]

/-- Cordes's estimate on Schwartz inputs, with the quantization given by the Fourier integral. -/
theorem exists_memLp_leftQuantize_le (hd : Module.finrank ℝ E < 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : P → ℂ} (_ha : ContDiff ℝ ∞ a) {M : ℝ},
      HasBoundedMixedDerivatives a M → ∀ g : 𝓢(E, ℂ),
      ∃ h : MemLp (leftQuantize a g) 2 volume,
        ‖h.toLp (leftQuantize a g)‖ ≤ C * M * ‖g.toLp 2 volume‖ := by
  obtain ⟨C, hC, h⟩ := exists_enorm_leftSymbolPairing_le (E := E) hd
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun {a} ha {M} hM g ↦ ?_⟩
  have hM₀ := (norm_nonneg (a 0)).trans (hM.norm_le 0)
  have hc := continuous_leftQuantize ha.continuous hM.norm_le g
  refine exists_memLp_two_of_schwartz_pairing hc (fun f ↦ ?_)
    (by positivity : 0 ≤ C.toReal * M * ‖schwartzToL2 g‖) (fun f ↦ ?_)
  · refine (f.integrable.norm.const_mul (M * ∫ ξ, ‖𝓕 g ξ‖)).mono'
      (Continuous.aestronglyMeasurable (f.continuous.mul hc)) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    change ‖f x‖ * ‖leftQuantize a g x‖ ≤ _
    rw [mul_comm (M * _)]
    gcongr
    unfold leftQuantize
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono ((integrable_leftQuantize_integrand ha.continuous hM.norm_le g x).norm)
        ((𝓕 g).integrable.norm.const_mul M) (norm_leftQuantize_integrand_le hM.norm_le g x))
        |>.trans_eq (integral_const_mul _ _))
  · have hb := h ha hM f (𝓕 g)
    rw [leftSymbolPairing_eq_integral_iterated ha.continuous hM.norm_le,
      half_rpow_lintegral_schwartz, half_rpow_lintegral_schwartz] at hb
    have hPl : ‖schwartzToL2 (𝓕 g)‖ = ‖schwartzToL2 g‖ := norm_fourier_toL2_eq g
    rw [hPl] at hb
    have hR := ENNReal.toReal_mono (by finiteness) hb
    simp only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM₀,
      ENNReal.toReal_ofReal (norm_nonneg _)] at hR
    change ‖∫ x, f x * leftQuantize a g x‖ ≤ _ at hR
    rw [mul_comm ‖schwartzToL2 f‖ ‖schwartzToL2 g‖, ← mul_assoc] at hR
    exact hR

/-- The left quantization is additive in the function. -/
private theorem leftQuantize_add {a : P → ℂ} (ha : Continuous a)
    {M : ℝ} (hM : ∀ y, ‖a y‖ ≤ M) (f g : 𝓢(E, ℂ)) (x : E) :
    leftQuantize a (f + g) x = leftQuantize a f x + leftQuantize a g x := by
  unfold leftQuantize
  rw [show 𝓕 (f + g) = 𝓕 f + 𝓕 g from (fourierTransformCLM ℂ).map_add f g]
  simp only [add_apply, mul_add]
  exact integral_add (integrable_leftQuantize_integrand ha hM f x)
    (integrable_leftQuantize_integrand ha hM g x)

/-- The left quantization is homogeneous in the function. -/
private theorem leftQuantize_smul (a : P → ℂ) (c : ℂ) (f : 𝓢(E, ℂ)) (x : E) :
    leftQuantize a (c • f) x = c * leftQuantize a f x := by
  simp only [leftQuantize, fourier_smul, smul_apply, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ ↦ by ac_rfl

/-- The two-derivative Cordes theorem for smooth symbols in dimension at most three.
The bound is uniform in all symbols with the stated mixed derivative bounds.
This is the smooth-symbol case of Cordes (1975), Theorem B₂′ with p = 1. -/
theorem exists_bounded_leftQuantization (hd : Module.finrank ℝ E < 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : P → ℂ} (_ha : ContDiff ℝ ∞ a) {M : ℝ},
      HasBoundedMixedDerivatives a M →
      ∃ A : L² →L[ℂ] L², ‖A‖ ≤ C * M ∧
        ∀ g : 𝓢(E, ℂ), A (g.toLp 2 volume) =ᵐ[volume] leftQuantize a g := by
  obtain ⟨C, hC, h⟩ := exists_memLp_leftQuantize_le (E := E) hd
  refine ⟨C, hC, fun {a} ha {M} hM ↦ ?_⟩
  let hLp (g : 𝓢(E, ℂ)) : MemLp (leftQuantize a g) 2 volume := (h ha hM g).choose
  let F (g : 𝓢(E, ℂ)) : L² := (hLp g).toLp (leftQuantize a g)
  let T : 𝓢(E, ℂ) →ₗ[ℂ] L² :=
    { toFun := F
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(hLp (f + g)).coeFn_toLp, (hLp f).coeFn_toLp,
          (hLp g).coeFn_toLp, Lp.coeFn_add (F f) (F g)] with x hfg hf hg hx
        change F (f + g) x = (F f + F g) x
        rw [hfg, hx, Pi.add_apply, hf, hg, leftQuantize_add ha.continuous hM.norm_le]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(hLp (c • f)).coeFn_toLp, (hLp f).coeFn_toLp,
          Lp.coeFn_smul c (F f)] with x hcf hf hx
        change F (c • f) x = (c • F f) x
        rw [hcf, hx, Pi.smul_apply, hf, leftQuantize_smul, smul_eq_mul] }
  have hT (g : 𝓢(E, ℂ)) : ‖T g‖ ≤ (C * M) * ‖schwartzToL2 g‖ :=
    (h ha hM g).choose_spec
  have hM₀ := (norm_nonneg (a 0)).trans (hM.norm_le 0)
  refine ⟨T.extendOfNorm schwartzToL2, ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC hM₀) (LinearMap.norm_extendOfNorm_apply_le
      denseRange_schwartzToL2 (C * M) hT), fun g ↦ ?_⟩
  change T.extendOfNorm schwartzToL2 (schwartzToL2 g) =ᵐ[volume] leftQuantize a g
  rw [LinearMap.extendOfNorm_eq denseRange_schwartzToL2 ⟨C * M, hT⟩]
  exact (hLp g).coeFn_toLp

end PDEResLib
