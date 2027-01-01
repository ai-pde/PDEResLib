import PDEResLib.Toolkit.FunctionSpaces.BMO.Basic
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLpBound
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.L2.FourierMultiplierL2

/-!
# Calderón–Zygmund operators map `L^∞` to BMO

The Calderón–Zygmund setting of
`Toolkit/HarmonicAnalysis/CalderonZygmund/CalderonZygmundLpBound.lean`:
an integrable symbol `m` with `|m| ≤ C₀` whose kernel `K = 𝓕⁻m` satisfies
`|K(x)| ≤ A|x|^{−n}`, `|∇K(x)| ≤ A|x|^{−n−1}`; `T f = K ∗ f`. The constants below depend only on
`n, A, C₀`, not on `m`.

* `seminorm_conv_le` — `‖K ∗ f‖_BMO ≤ C ‖f‖_∞` for integrable bounded `f` (split `f` near and far
  from a cube: `L²` bound for the near part, Hörmander smoothness for the far part).

Helpers: `lintegral_conv_indicator_le` (near part), `enorm_conv_sub_conv_le` (far part, via the
Hörmander condition for the adjoint kernel `CZKernel.adjKernel`), `meanOsc_conv_le` (one cube).
-/

open MeasureTheory FourierTransform FourierMultiplierL2 ConvolutionL2
open scoped ENNReal

noncomputable section

namespace BMO

variable {n : ℕ}

/-- The closed ball `{‖y − c‖ ≤ 2ρ}` lies in the cube `cube c (3ρ)`. -/
private theorem setOf_norm_sub_le_subset_cube (c : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    {y : EuclideanSpace ℝ (Fin n) | ‖y - c‖ ≤ 2 * ρ} ⊆ cube c (3 * ρ) := fun y hy i ↦ by
  have h := PiLp.norm_apply_le (y - c) i
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h
  exact h.trans_lt (by linarith [show ‖y - c‖ ≤ 2 * ρ from hy])

/-- The splitting `K ∗ f = K ∗ (1_{‖y − c‖ ≤ ρ} f) + K ∗ (1_{‖y − c‖ > ρ} f)`. -/
theorem conv_indicator_add_conv_indicator {K f : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Continuous K)
    {M : ℝ} (hM : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f) (c : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    conv K ({y | ‖y - c‖ ≤ ρ}.indicator f) + conv K ({y | ρ < ‖y - c‖}.indicator f) =
      conv K f := by
  have h : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | ‖y - c‖ ≤ ρ} :=
    measurableSet_le (by fun_prop) measurable_const
  have e : {y : EuclideanSpace ℝ (Fin n) | ρ < ‖y - c‖} = {y | ‖y - c‖ ≤ ρ}ᶜ := by ext; simp
  rw [e, ← CZKernel.conv_add hK.aestronglyMeasurable hM (hf.indicator h) (hf.indicator h.compl),
    Set.indicator_self_add_compl]

/-- `|K ∗ (1_T f) (x) − K ∗ (1_T f) (c)| ≤ ∫_T |K(x − y) − K(c − y)| |f(y)| dy`. -/
theorem eNorm_conv_indicator_sub_le {K f : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Continuous K)
    {M : ℝ} (hM : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f) {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : MeasurableSet T) (x c : EuclideanSpace ℝ (Fin n)) :
    ‖conv K (T.indicator f) x - conv K (T.indicator f) c‖ₑ ≤
      ∫⁻ y in T, ‖K (x - y) - K (c - y)‖ₑ * ‖f y‖ₑ := by
  have hsub : conv K (T.indicator f) x - conv K (T.indicator f) c =
      ∫ y in T, (K (x - y) - K (c - y)) * f y := by
    unfold conv
    rw [← integral_indicator hT, ← integral_sub
      (CZKernel.integrable_conv_integrand_of_continuous hK hM (hf.indicator hT) x)
      (CZKernel.integrable_conv_integrand_of_continuous hK hM (hf.indicator hT) c)]
    simp_rw [Set.indicator_mul_right, sub_mul]
  rw [hsub]
  simpa only [eNorm_mul] using eNorm_integral_le_lintegral_eNorm
    (μ := volume.restrict T) fun y ↦ (K (x - y) - K (c - y)) * f y

/-- **Near part** (Plancherel and Cauchy–Schwarz): if `|f| ≤ M` a.e., `|t| ≤ T` and `|s| ≤ S`, then
`∫_s |K ∗ (1_t f)| ≤ C₀ √T M √S`. -/
theorem lintegral_conv_indicator_le {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Integrable m)
    {C₀ : ℝ} (hC₀ : ∀ w, ‖m w‖ ≤ C₀) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ᵐ x, ‖f x‖ ≤ M) {s t : Set (EuclideanSpace ℝ (Fin n))}
    (ht : MeasurableSet t) {S T : ℝ} (hS : volume s ≤ ENNReal.ofReal S)
    (hT : volume t ≤ ENNReal.ofReal T) (hS0 : 0 ≤ S) (hT0 : 0 ≤ T) :
    ∫⁻ x in s, ‖conv (𝓕⁻ m) (t.indicator f) x‖ₑ ≤
      ENNReal.ofReal (C₀ * √T * M * √S) := by
  have hC₀0 := CZKernel.nonneg_of_norm_le hC₀
  have hc := CZKernel.continuous_conv_fourierInv hm (hf.indicator ht)
  have hsq : ∀ {u : Set (EuclideanSpace ℝ (Fin n))} {U : ℝ}, 0 ≤ U → volume u ≤ ENNReal.ofReal U →
      volume u ^ (2 : ℝ≥0∞).toReal⁻¹ ≤ ENNReal.ofReal √U := fun hU h ↦ by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hU (by norm_num)]
    exact (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq (by norm_num)
  rw [← eLpNorm_one_eq_lintegral_eNorm hc.aestronglyMeasurable]
  calc eLpNorm (conv (𝓕⁻ m) (t.indicator f)) 1 (volume.restrict s)
      ≤ eLpNorm (conv (𝓕⁻ m) (t.indicator f)) 2 (volume.restrict s) *
          volume.restrict s Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hc.aestronglyMeasurable
    _ ≤ ENNReal.ofReal C₀ * (volume t ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M) *
          volume s ^ (2 : ℝ≥0∞).toReal⁻¹ := by
        rw [Measure.restrict_apply_univ]
        refine mul_le_mul' ?_ (le_of_eq (by norm_num))
        refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          ((CZKernel.eLpNorm_conv_two_le hm hC₀ (hf.indicator ht)).trans ?_)
        rw [eLpNorm_indicator_eq_eLpNorm_restrict ht.nullMeasurableSet]
        gcongr
        simpa only [Measure.restrict_apply_univ] using
          eLpNorm_le_of_ae_bound (μ := volume.restrict t) (p := 2)
            hf.aestronglyMeasurable.restrict (ae_restrict_of_ae hM)
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal √T * ENNReal.ofReal M) * ENNReal.ofReal √S := by
        gcongr
        exacts [hsq hT0 hT, hsq hS0 hS]
    _ = ENNReal.ofReal (C₀ * √T * M * √S) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul hC₀0]
        ring

/-- **Far part** (Hörmander condition for the adjoint kernel `K̃(z) = conj K(−z)`): if
`‖x − c‖ ≤ ρ` and `|f| ≤ M` a.e., then for `f₂ = 1_{‖y − c‖ > 2ρ} f`,
`|K ∗ f₂ (x) − K ∗ f₂ (c)| ≤ C_H M`. -/
theorem enorm_conv_sub_conv_le (hn : 0 < n) {m : EuclideanSpace ℝ (Fin n) → ℂ}
    (hm : Integrable m) (hK : Differentiable ℝ (𝓕⁻ m)) {A : ℝ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) {M : ℝ} (hM : ∀ᵐ x, ‖f x‖ ≤ M)
    {c x : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ) (hx : ‖x - c‖ ≤ ρ) :
    ‖conv (𝓕⁻ m) ({y | 2 * ρ < ‖y - c‖}.indicator f) x -
        conv (𝓕⁻ m) ({y | 2 * ρ < ‖y - c‖}.indicator f) c‖ₑ ≤
      CZKernel.hormanderConst n A * ENNReal.ofReal M := by
  have hT : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | 2 * ρ < ‖y - c‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine (eNorm_conv_indicator_sub_le (FourierL2.continuous_fourierInv_of_integrable hm)
    (FourierL2.norm_fourierInv_le m) hf hT x c).trans ?_
  have hH := CZKernel.lintegral_enorm_sub_le hn (CZKernel.differentiable_adjKernel hK)
    (CZKernel.nonneg_of_kernel_bound hn fun z hz ↦ (hA z hz).1) (fun z hz ↦ by
      rw [CZKernel.norm_fderiv_adjKernel hK, ← norm_neg z]
      exact (hA (-z) (neg_ne_zero.mpr hz)).2) c x hρ hx
  refine le_trans ?_ (mul_le_mul_left hH _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ae_restrict_of_ae (hM.mono fun y hy ↦ mul_le_mul' (le_of_eq ?_) ?_))
  · simp only [CZKernel.adjKernel, neg_sub, ← map_sub, ← ofReal_norm, Complex.norm_conj]
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hy

/-- `K ∗ f` is bounded and continuous, hence integrable on every cube. -/
theorem integrableOn_conv_cube {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Integrable m)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) : IntegrableOn (conv (𝓕⁻ m) f) (cube c r) :=
  Measure.integrableOn_of_bounded (by rw [volume_cube c hr]; exact ENNReal.ofReal_ne_top)
    (CZKernel.continuous_conv_fourierInv hm hf).aestronglyMeasurable
    (ae_of_all _ fun x ↦ CZKernel.norm_conv_le (FourierL2.norm_fourierInv_le m) hf x)

/-- **Mean oscillation on a cube**: splitting `f` at the ball `‖y − c‖ ≤ 2nr` around `Q = cube c r`,
`⨍_Q |K ∗ f − (K ∗ f)_Q| ≤ 2 (C₀ √((3n)ⁿ) + 2ⁿ σ_n A) M`. -/
theorem meanOsc_conv_le (hn : 0 < n) {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Integrable m)
    {C₀ : ℝ} (hC₀ : ∀ w, ‖m w‖ ≤ C₀) (hK : Differentiable ℝ (𝓕⁻ m)) {A : ℝ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x, ‖f x‖ ≤ M) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    meanOsc (conv (𝓕⁻ m) f) (cube c r) ≤ ENNReal.ofReal (2 * ((C₀ * √((3 * n) ^ n) +
      2 ^ n * UnitSphereArea.unitSphereArea n * A) * M)) := by
  set K := 𝓕⁻ m
  set κ : ℝ := (3 * n) ^ n
  set H : ℝ := 2 ^ n * UnitSphereArea.unitSphereArea n * A
  have hC₀0 := CZKernel.nonneg_of_norm_le hC₀
  have hA0 : 0 ≤ A := CZKernel.nonneg_of_kernel_bound hn fun z hz ↦ (hA z hz).1
  have hH0 : 0 ≤ H := mul_nonneg (mul_nonneg (by positivity)
    (UnitSphereArea.unitSphereArea_nonneg n)) hA0
  have hρ : 0 < (n : ℝ) * r := mul_pos (by exact_mod_cast hn) hr
  set ρ : ℝ := n * r
  set t : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖y - c‖ ≤ 2 * ρ}
  set T : Set (EuclideanSpace ℝ (Fin n)) := {y | 2 * ρ < ‖y - c‖}
  have ht : MeasurableSet t := measurableSet_le (by fun_prop) measurable_const
  set V : ℝ := (2 * r) ^ n
  have hV : 0 < V := by positivity
  have hvol : volume (cube c r) = ENNReal.ofReal V := volume_cube c hr.le
  have hsplit := conv_indicator_add_conv_indicator
    (FourierL2.continuous_fourierInv_of_integrable hm) (FourierL2.norm_fourierInv_le m) hf c (2 * ρ)
  have hvt : volume t ≤ ENNReal.ofReal (κ * V) := by
    refine (measure_mono (setOf_norm_sub_le_subset_cube c hρ)).trans_eq ?_
    rw [volume_cube c (by positivity)]
    congr 1
    simp only [κ, V, ρ]
    rw [← mul_pow]
    ring
  have hnear := lintegral_conv_indicator_le hm hC₀ hf hM0 hM ht hvol.le hvt hV.le (by positivity)
  set a := conv K (T.indicator f) c
  have hfar : ∀ x ∈ cube c r, ‖conv K (T.indicator f) x - a‖ₑ ≤ ENNReal.ofReal (H * M) :=
    fun x hx ↦ (enorm_conv_sub_conv_le hn hm hK hA hf hM hρ
      (norm_sub_le_of_mem_cube hr.le hx)).trans_eq (ENNReal.ofReal_mul hH0).symm
  rw [add_mul, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine meanOsc_cube_le_of_forall_sub_le hr (integrableOn_conv_cube hm hf c hr.le) a
    (hnear.trans_eq ?_) fun x hx ↦ ?_
  · rw [hvol, ← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul (by positivity)]
    congr 1
    linear_combination (C₀ * √κ * M) * Real.mul_self_sqrt hV.le
  · rw [← hsplit, Pi.add_apply, add_sub_cancel_left]
    exact hfar x hx

/-- **`L^∞ → BMO`** for Calderón–Zygmund convolution operators, uniformly in the symbol. -/
theorem seminorm_conv_le (hn : 0 < n) (A C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ) (M : ℝ), Integrable f → (∀ᵐ x, ‖f x‖ ≤ M) →
        MemBMO (conv (𝓕⁻ m) f) ∧ seminorm (conv (𝓕⁻ m) f) ≤ ENNReal.ofReal (C * M) := by
  set κ : ℝ := (3 * n) ^ n
  set H : ℝ := 2 ^ n * UnitSphereArea.unitSphereArea n
  have hH0 : 0 ≤ H := mul_nonneg (by positivity) (UnitSphereArea.unitSphereArea_nonneg n)
  refine ⟨2 * (|C₀| * √κ + H * |A|) + 1, by positivity, fun m hm hC₀ hK hA f M hf hM ↦ ?_⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hM.exists
    exact (norm_nonneg _).trans hx
  have hC : 2 * (C₀ * √κ + H * A) ≤ 2 * (|C₀| * √κ + H * |A|) + 1 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self C₀) (Real.sqrt_nonneg κ)
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self A) hH0
    linarith
  have hbound : seminorm (conv (𝓕⁻ m) f) ≤
      ENNReal.ofReal ((2 * (|C₀| * √κ + H * |A|) + 1) * M) :=
    iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun _ ↦
      (meanOsc_conv_le hn hm hC₀ hK hA hf hM0 hM c hr).trans <| ENNReal.ofReal_le_ofReal <| by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hC hM0
  exact ⟨⟨fun c r hr _ ↦ integrableOn_conv_cube hm hf c hr.le,
    hbound.trans_lt ENNReal.ofReal_lt_top⟩, hbound⟩

end BMO
