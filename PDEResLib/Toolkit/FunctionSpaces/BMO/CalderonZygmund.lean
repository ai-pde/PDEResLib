import PDEResLib.Toolkit.FunctionSpaces.BMO.Basic
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLpBound
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.FourierMultiplierL2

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

/-- Points of `cube c r` lie within distance `n r` of the centre. -/
private theorem norm_sub_le_of_mem_cube {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ cube c r) : ‖x - c‖ ≤ n * r := by
  have hsum : ∑ i, ‖(x - c) i‖ ^ 2 ≤ ∑ _i : Fin n, r ^ 2 := Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (by rw [PiLp.sub_apply, Real.norm_eq_abs]; exact (hx i).le) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · exact_mod_cast Nat.le_self_pow two_ne_zero n
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n * r)]
  exact Real.sqrt_le_sqrt (hsum.trans (by rw [mul_pow]; nlinarith [sq_nonneg r]))

/-- The closed ball `{‖y − c‖ ≤ 2ρ}` lies in the cube `cube c (3ρ)`. -/
private theorem setOf_norm_sub_le_subset_cube (c : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    {y : EuclideanSpace ℝ (Fin n) | ‖y - c‖ ≤ 2 * ρ} ⊆ cube c (3 * ρ) := fun y hy i => by
  have h := PiLp.norm_apply_le (y - c) i
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h
  exact h.trans_lt (by linarith [show ‖y - c‖ ≤ 2 * ρ from hy])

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
      volume u ^ (2 : ℝ≥0∞).toReal⁻¹ ≤ ENNReal.ofReal √U := fun hU h => by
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
  set K := 𝓕⁻ m
  set T : Set (EuclideanSpace ℝ (Fin n)) := {y | 2 * ρ < ‖y - c‖}
  have hT : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  have hKc : Continuous K := FourierL2.continuous_fourierInv_of_integrable hm
  have hKb : ∀ z, ‖K z‖ ≤ ∫ ξ, ‖m ξ‖ := FourierL2.norm_fourierInv_le m
  have hg := hf.indicator hT
  have hA0 : 0 ≤ A := CZKernel.nonneg_of_kernel_bound hn fun z hz => (hA z hz).1
  have hH := CZKernel.lintegral_enorm_sub_le hn (CZKernel.differentiable_adjKernel hK) hA0
    (fun z hz => by
      rw [CZKernel.norm_fderiv_adjKernel hK, ← norm_neg z]
      exact (hA (-z) (neg_ne_zero.mpr hz)).2) c x hρ hx
  have hsub : conv K (T.indicator f) x - conv K (T.indicator f) c =
      ∫ y, (K (x - y) - K (c - y)) * T.indicator f y := by
    unfold conv
    rw [← integral_sub (CZKernel.integrable_conv_integrand_of_continuous hKc hKb hg x)
      (CZKernel.integrable_conv_integrand_of_continuous hKc hKb hg c)]
    simp_rw [sub_mul]
  rw [hsub]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ y, ‖(K (x - y) - K (c - y)) * T.indicator f y‖ₑ
      ≤ ∫⁻ y, T.indicator (fun y => ‖CZKernel.adjKernel K (y - x) -
          CZKernel.adjKernel K (y - c)‖ₑ * ENNReal.ofReal M) y := by
        refine lintegral_mono_ae (hM.mono fun y hy => ?_)
        by_cases hyT : y ∈ T
        · rw [Set.indicator_of_mem hyT, Set.indicator_of_mem hyT, enorm_mul]
          refine mul_le_mul' (le_of_eq ?_)
            (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hy)
          simp only [CZKernel.adjKernel, neg_sub, ← map_sub, ← ofReal_norm, Complex.norm_conj]
        · simp [hyT]
    _ = (∫⁻ y in T, ‖CZKernel.adjKernel K (y - x) - CZKernel.adjKernel K (y - c)‖ₑ) *
          ENNReal.ofReal M := by
        rw [lintegral_indicator hT, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ ≤ CZKernel.hormanderConst n A * ENNReal.ofReal M := by gcongr; exact hH

/-- `K ∗ f` is bounded and continuous, hence integrable on every cube. -/
theorem integrableOn_conv_cube {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Integrable m)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) : IntegrableOn (conv (𝓕⁻ m) f) (cube c r) :=
  Measure.integrableOn_of_bounded (by rw [volume_cube c hr]; exact ENNReal.ofReal_ne_top)
    (CZKernel.continuous_conv_fourierInv hm hf).aestronglyMeasurable
    (ae_of_all _ fun x => CZKernel.norm_conv_le (FourierL2.norm_fourierInv_le m) hf x)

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
  have hA0 : 0 ≤ A := CZKernel.nonneg_of_kernel_bound hn fun z hz => (hA z hz).1
  have hH0 : 0 ≤ H := mul_nonneg (mul_nonneg (by positivity)
    (UnitSphereArea.unitSphereArea_nonneg n)) hA0
  have hρ : 0 < (n : ℝ) * r := mul_pos (by exact_mod_cast hn) hr
  set ρ : ℝ := n * r
  set t : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖y - c‖ ≤ 2 * ρ}
  set T : Set (EuclideanSpace ℝ (Fin n)) := {y | 2 * ρ < ‖y - c‖}
  have ht : MeasurableSet t := measurableSet_le (by fun_prop) measurable_const
  have hT : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  set V : ℝ := (2 * r) ^ n
  have hV : 0 < V := by positivity
  have hvol : volume (cube c r) = ENNReal.ofReal V := volume_cube c hr.le
  have hsplit : conv K f = conv K (t.indicator f) + conv K (T.indicator f) := by
    rw [← CZKernel.conv_add (FourierL2.continuous_fourierInv_of_integrable hm).aestronglyMeasurable
      (FourierL2.norm_fourierInv_le m) (hf.indicator ht) (hf.indicator hT)]
    congr 1
    funext y
    by_cases hy : ‖y - c‖ ≤ 2 * ρ
    · simp [t, T, hy, not_lt.mpr hy]
    · simp [t, T, hy, not_le.mp hy]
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
    fun x hx => (enorm_conv_sub_conv_le hn hm hK hA hf hM hρ
      (norm_sub_le_of_mem_cube hr.le hx)).trans_eq (ENNReal.ofReal_mul hH0).symm
  calc meanOsc (conv K f) (cube c r)
      ≤ 2 * ⨍⁻ x in cube c r, ‖conv K f x - a‖ₑ ∂volume :=
        meanOsc_le_two_mul (by rw [hvol]; exact ENNReal.ofReal_ne_top)
          (integrableOn_conv_cube hm hf c hr.le) a
    _ ≤ 2 * ENNReal.ofReal ((C₀ * √κ + H) * M) := by
        gcongr
        rw [setLAverage_eq, hvol]
        refine ENNReal.div_le_of_le_mul ?_
        calc ∫⁻ x in cube c r, ‖conv K f x - a‖ₑ
            ≤ ∫⁻ x in cube c r, (‖conv K (t.indicator f) x‖ₑ + ENNReal.ofReal (H * M)) :=
              setLIntegral_mono' (isOpen_cube c r).measurableSet fun x hx => by
                rw [hsplit, Pi.add_apply, add_sub_assoc]
                exact (enorm_add_le _ _).trans (by gcongr; exact hfar x hx)
          _ = (∫⁻ x in cube c r, ‖conv K (t.indicator f) x‖ₑ) +
                ENNReal.ofReal (H * M) * ENNReal.ofReal V := by
              rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol]
          _ ≤ ENNReal.ofReal (C₀ * √(κ * V) * M * √V) +
                ENNReal.ofReal (H * M) * ENNReal.ofReal V := by gcongr
          _ = ENNReal.ofReal ((C₀ * √κ + H) * M) * ENNReal.ofReal V := by
              rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ H * M),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_mul (by positivity : 0 ≤ (C₀ * √κ + H) * M)]
              congr 1
              rw [Real.sqrt_mul (by positivity)]
              linear_combination (C₀ * √κ * M) * Real.mul_self_sqrt hV.le
    _ = ENNReal.ofReal (2 * ((C₀ * √κ + H) * M)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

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
  refine ⟨2 * (|C₀| * √κ + H * |A|) + 1, by positivity, fun m hm hC₀ hK hA f M hf hM => ?_⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hM.exists
    exact (norm_nonneg _).trans hx
  have hC : 2 * (C₀ * √κ + H * A) ≤ 2 * (|C₀| * √κ + H * |A|) + 1 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self C₀) (Real.sqrt_nonneg κ)
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self A) hH0
    linarith
  have hbound : seminorm (conv (𝓕⁻ m) f) ≤
      ENNReal.ofReal ((2 * (|C₀| * √κ + H * |A|) + 1) * M) :=
    iSup_le fun c => iSup_le fun r => iSup_le fun hr => iSup_le fun _ =>
      (meanOsc_conv_le hn hm hC₀ hK hA hf hM0 hM c hr).trans <| ENNReal.ofReal_le_ofReal <| by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hC hM0
  exact ⟨⟨fun c r hr _ => integrableOn_conv_cube hm hf c hr.le,
    hbound.trans_lt ENNReal.ofReal_lt_top⟩, hbound⟩

end BMO
