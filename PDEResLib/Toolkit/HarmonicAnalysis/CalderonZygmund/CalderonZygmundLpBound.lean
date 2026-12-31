import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundHormanderCondition
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundConvolutionBridge
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundAdjointKernel
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundWeakType11
import PDEResLib.Toolkit.HarmonicAnalysis.Interpolation.MarcinkiewiczWeak11Strong22

/-!
# The Calderón–Zygmund theorem: `L^p` bounds for convolution multipliers

Let `m : ℝⁿ → ℂ` be an integrable symbol with `|m| ≤ C₀`, whose kernel `K = 𝓕⁻m` is
differentiable with the Calderón–Zygmund bounds

  `|K(x)| ≤ A |x|^{−n}`, `|∇K(x)| ≤ A |x|^{−n−1}`   (`x ≠ 0`).

Then the convolution operator `T f = K ∗ f = 𝓕⁻(m · 𝓕f)` satisfies, for every `1 < p < ∞`,

  `‖T f‖_{L^p} ≤ C(n, p, A, C₀) ‖f‖_{L^p}`   for all Schwartz `f`

(`CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le`), with a constant **independent of `m`**.

The proof is the classical one:

* the gradient bound gives the Hörmander condition `∫_{|x−c|>2r} |K(x−y) − K(x−c)| dx ≤ 2^n σ_n A`
  (`CZKernel.lintegral_enorm_sub_le`), the sup bound gives the `L²` bound `∫|K ∗ h|² ≤ C₀² ∫|h|²`
  by Plancherel (`CZKernel.lintegral_enorm_conv_fourierInv_sq_le`), hence the Calderón–Zygmund
  decomposition gives the **weak type `(1,1)`** bound (`CZKernel.weakType11`);
* **Marcinkiewicz interpolation** between weak `(1,1)` and strong `(2,2)` gives the strong `(p,p)`
  bound for `1 < p < 2` on all integrable functions (`MarcinkiewiczWeak11.exists_lintegral_rpow_le`,
  `CZKernel.exists_lintegral_rpow_conv_le`);
* **duality** gives `2 < p < ∞`: with `q = p/(p−1) ∈ (1,2)` and the adjoint kernel
  `K̃(z) = conj K(−z) = 𝓕⁻(conj m)(z)` (same bounds), for `h = K ∗ f` and the truncated test
  functions `g_R = 𝟙_{B_R} |h|^{p−2} h`,
  `∫_{B_R} |h|^p = ∫ h conj g_R = ∫ f conj (K̃ ∗ g_R) ≤ ‖f‖_p ‖K̃ ∗ g_R‖_q ≤ C ‖f‖_p
  (∫_{B_R}|h|^p)^{1/q}`, so `(∫_{B_R} |h|^p)^{1/p} ≤ C ‖f‖_p` and `R →
  ∞` (`CZKernel.lintegral_rpow_conv_le_of_dual`);
* `p = 2` is Plancherel, and `n = 0` is trivial
  (`CZKernel.eLpNorm_fourierInv_mul_fourier_le_zero_dim`).

Convention: `conv K h x = ∫ K(x − y) h(y) dy` (`ConvolutionL2.conv`); `L^p` norms are
`MeasureTheory.eLpNorm · p volume`.
-/

open MeasureTheory Metric Set ConvolutionL2
open scoped FourierTransform ENNReal SchwartzMap

noncomputable section

namespace CZKernel

variable {n : ℕ}

/-! ### Packaging the hypotheses on a Calderón–Zygmund symbol -/

/-- The sup bound `|m| ≤ C₀` forces `0 ≤ C₀`. -/
theorem nonneg_of_norm_le {m : EuclideanSpace ℝ (Fin n) → ℂ} {C₀ : ℝ} (hC₀ : ∀ w, ‖m w‖ ≤ C₀) :
    0 ≤ C₀ :=
  (norm_nonneg _).trans (hC₀ 0)

/-- For `n ≥ 1` the kernel bound `|K(x)| ≤ A/|x|^n` at one point `x ≠ 0` forces `0 ≤ A`. -/
theorem nonneg_of_kernel_bound (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ} {A : ℝ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n) : 0 ≤ A := by
  set x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) with hx
  have hx0 : x ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp [hx] at this
  have h1 := (norm_nonneg _).trans (hA x hx0)
  have hpos : 0 < ‖x‖ ^ n := pow_pos (norm_pos_iff.mpr hx0) n
  exact (div_nonneg_iff.mp h1).elim (fun h ↦ h.1) fun h ↦ by linarith [h.2]

/-- The Hörmander constant `C_H = 2^n σ_n A`. -/
def hormanderConst (n : ℕ) (A : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ n * UnitSphereArea.unitSphereArea n * A)

/-- The constant in Hörmander's condition is finite. -/
theorem hormanderConst_ne_top (n : ℕ) (A : ℝ) : hormanderConst n A ≠ ∞ := ENNReal.ofReal_ne_top

/-- The Hörmander condition for `K = 𝓕⁻m`, from the gradient bound. -/
theorem hormander_of_bounds (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Differentiable ℝ K) {A : ℝ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖K x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1)) :
    ∀ (c y : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → ‖y - c‖ ≤ r →
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ ≤
        hormanderConst n A := fun c y _ hr hy ↦
  lintegral_enorm_sub_le hn hK (nonneg_of_kernel_bound hn fun x hx ↦ (hA x hx).1)
    (fun x hx ↦ (hA x hx).2) c y hr hy

/-- The weak type `(1,1)` bound for `K ∗ ·`, `K = 𝓕⁻ m`, with the explicit constant
`weakConst n (hormanderConst n A) (C₀²)`. -/
theorem weakType11_of_bounds (hn : 0 < n) {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Integrable m)
    {C₀ : ℝ} (hC₀ : ∀ w, ‖m w‖ ≤ C₀) (hK : Differentiable ℝ (𝓕⁻ m)) {A : ℝ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) {l : ℝ} (hl : 0 < l) :
    volume {x | ENNReal.ofReal l < ‖conv (𝓕⁻ m) f x‖ₑ} ≤
      ENNReal.ofReal (weakConst n (hormanderConst n A) (C₀ ^ 2) / l) * ∫⁻ x, ‖f x‖ₑ :=
  weakType11 hn (FourierL2.continuous_fourierInv_of_integrable hm)
    (fun x ↦ FourierL2.norm_fourierInv_le m x) (hormanderConst_ne_top n A)
    (hormander_of_bounds hn hK hA) (sq_nonneg C₀)
    (fun _ hh ↦ lintegral_enorm_conv_fourierInv_sq_le hm hC₀ hh) hf hl

/-! ### `p = 2`: Plancherel -/

/-- `K ∗ f` is a.e. strongly measurable for the kernel `K = 𝓕⁻ m` of an integrable symbol. -/
theorem aestronglyMeasurable_conv_fourierInv {m : EuclideanSpace ℝ (Fin n) → ℂ}
    (hm : Integrable m) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (conv (𝓕⁻ m) f) volume := by
  have h : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      𝓕⁻ m (z.1 - z.2) * f z.2) (volume.prod volume) :=
    ((FourierL2.continuous_fourierInv_of_integrable hm).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul hf.comp_snd
  exact h.integral_prod_right'

/-- `‖K ∗ f‖₂ ≤ C₀ ‖f‖₂` for integrable `f`. -/
theorem eLpNorm_conv_two_le {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Integrable m) {C₀ : ℝ}
    (hC₀ : ∀ w, ‖m w‖ ≤ C₀) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) :
    eLpNorm (conv (𝓕⁻ m) f) 2 volume ≤ ENNReal.ofReal C₀ * eLpNorm f 2 volume := by
  have hC₀0 : 0 ≤ C₀ := nonneg_of_norm_le hC₀
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_conv_fourierInv hm hf.aestronglyMeasurable),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have h := lintegral_enorm_conv_fourierInv_sq_le hm hC₀ hf
  calc (∫⁻ x, ‖conv (𝓕⁻ m) f x‖ₑ ^ 2) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal (C₀ ^ 2) * ∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal C₀ * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / (2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_pow hC₀0,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-! ### `2 < p < ∞`: duality -/

/-- From `S ≤ X^{1/p} (c S)^{1/q}` with `S < ∞` and `1/p + 1/q = 1` deduce `S ≤ c^{p/q} X`. -/
theorem le_of_le_rpow_mul_rpow {S X c : ℝ≥0∞} (hS : S ≠ ∞) {p q : ℝ} (hpq : p.HolderConjugate q)
    (h : S ≤ X ^ (1 / p) * (c * S) ^ (1 / q)) : S ≤ c ^ (p / q) * X := by
  obtain ⟨hp1, hinv⟩ := Real.holderConjugate_iff.mp hpq
  have hq1 : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  by_cases hS0 : S = 0
  · rw [hS0]; exact zero_le
  have hsplit : S = S ^ (1 / p) * S ^ (1 / q) := by
    rw [← ENNReal.rpow_add _ _ hS0 hS, one_div, one_div, hinv, ENNReal.rpow_one]
  have hSq0 : S ^ (1 / q) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h0, _⟩ | ⟨ht, _⟩)
    · exact hS0 h0
    · exact hS ht
  have hSqt : S ^ (1 / q) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS).ne
  have h1 : S ^ (1 / q) * S ^ (1 / p) ≤ S ^ (1 / q) * (X ^ (1 / p) * c ^ (1 / q)) := by
    rw [mul_comm, ← hsplit, mul_comm (S ^ (1 / q)), mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact h
  have h2 : S ^ (1 / p) ≤ X ^ (1 / p) * c ^ (1 / q) := by
    rw [mul_comm (S ^ (1 / q)) (S ^ (1 / p)), mul_comm (S ^ (1 / q))] at h1
    exact (ENNReal.mul_le_mul_iff_left hSq0 hSqt).mp h1
  calc S = (S ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    _ ≤ (X ^ (1 / p) * c ^ (1 / q)) ^ p := ENNReal.rpow_le_rpow h2 hp0.le
    _ = c ^ (p / q) * X := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one, mul_comm, one_div, inv_mul_eq_div]

/-- Exhaustion by balls: `∫ F = ⨆_R ∫_{B(0,R)} F` for measurable `F`. -/
theorem lintegral_eq_iSup_ball {F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ⨆ R : ℕ, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, F x := by
  have hmono : Monotone fun R : ℕ ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator F := by
    intro R R' hRR' x
    exact indicator_le_indicator_of_subset (ball_subset_ball (by exact_mod_cast hRR'))
      (fun _ ↦ zero_le) x
  have heq : ∀ x, F x = ⨆ R : ℕ, (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator F x := by
    intro x
    obtain ⟨R, hR⟩ : ∃ R : ℕ, x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      have := Metric.iUnion_ball_nat (0 : EuclideanSpace ℝ (Fin n))
      have hx : x ∈ ⋃ R : ℕ, ball (0 : EuclideanSpace ℝ (Fin n)) R := by rw [this]; trivial
      exact mem_iUnion.mp hx
    apply le_antisymm
    · exact le_iSup_of_le R (by rw [indicator_of_mem hR])
    · exact iSup_le fun R ↦ indicator_le_self' (fun _ _ ↦ zero_le) x
  calc ∫⁻ x, F x = ∫⁻ x, ⨆ R : ℕ, (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator F x :=
        lintegral_congr heq
    _ = ⨆ R : ℕ, ∫⁻ x, (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator F x :=
        lintegral_iSup (fun R ↦ hF.indicator measurableSet_ball) hmono
    _ = _ := by simp_rw [lintegral_indicator measurableSet_ball]

/-- The test function `g_R = 𝟙_{B(0,R)} |h|^{p−2} h` for a bounded continuous `h`. -/
def dualTest (h : EuclideanSpace ℝ (Fin n) → ℂ) (p : ℝ) (R : ℝ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator fun x ↦ ((‖h x‖ ^ (p - 2) : ℝ) : ℂ) * h x

/-- The function `|h|^{p-2} h` is continuous for `p ≥ 2`. -/
theorem continuous_dualTest_fun {h : EuclideanSpace ℝ (Fin n) → ℂ} (hc : Continuous h) {p : ℝ}
    (hp : 2 ≤ p) :
    Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ((‖h x‖ ^ (p - 2) : ℝ) : ℂ) * h x :=
  (Complex.continuous_ofReal.comp (hc.norm.rpow_const fun _ ↦ Or.inr (by linarith))).mul hc

/-- The modulus of `|h|^{p-2} h` is `|h|^{p-1}`. -/
theorem norm_dualTest_fun (h : EuclideanSpace ℝ (Fin n) → ℂ) {p : ℝ} (hp : 2 ≤ p)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖((‖h x‖ ^ (p - 2) : ℝ) : ℂ) * h x‖ = ‖h x‖ ^ (p - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith)
      zero_le_one, Real.rpow_one]

/-- The dual test function of a bounded continuous function is integrable. -/
theorem integrable_dualTest {h : EuclideanSpace ℝ (Fin n) → ℂ} (hc : Continuous h) {M : ℝ}
    (hM : ∀ x, ‖h x‖ ≤ M) {p : ℝ} (hp : 2 ≤ p) (R : ℝ) : Integrable (dualTest h p R) := by
  rw [dualTest, integrable_indicator_iff measurableSet_ball]
  refine Measure.integrableOn_of_bounded (M := M ^ (p - 1)) measure_ball_ne_top
    (continuous_dualTest_fun hc hp).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_dualTest_fun h hp]
  exact Real.rpow_le_rpow (norm_nonneg _) (hM x) (by linarith)

/-- `h · conj g_R = 𝟙_{B_R} |h|^p` pointwise. -/
theorem mul_conj_dualTest (h : EuclideanSpace ℝ (Fin n) → ℂ) {p : ℝ} (hp : 2 ≤ p) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    h x * (starRingEnd ℂ) (dualTest h p R x) =
      (((ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun x ↦ ‖h x‖ ^ p) x : ℝ) : ℂ) := by
  unfold dualTest
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
  · rw [indicator_of_mem hx, indicator_of_mem hx, map_mul, Complex.conj_ofReal, mul_left_comm,
      Complex.mul_conj']
    have e : ‖h x‖ ^ p = ‖h x‖ ^ (p - 2) * ‖h x‖ ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by norm_num)]
      ring_nf
    rw [e, Complex.ofReal_mul, Complex.ofReal_pow]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero, mul_zero, Complex.ofReal_zero]

/-- `|∫ h conj g_R| = ∫_{B_R} |h|^p` (in `ℝ≥0∞`). -/
theorem enorm_integral_mul_conj_dualTest {h : EuclideanSpace ℝ (Fin n) → ℂ} (hc : Continuous h)
    {M : ℝ} (hM : ∀ x, ‖h x‖ ≤ M) {p : ℝ} (hp : 2 ≤ p) (R : ℝ) :
    ‖∫ x, h x * (starRingEnd ℂ) (dualTest h p R x)‖ₑ =
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖h x‖ₑ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hint : Integrable ((ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator fun x ↦ ‖h x‖ ^ p) := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine Measure.integrableOn_of_bounded (M := M ^ p) measure_ball_ne_top
      (hc.norm.rpow_const fun _ ↦ Or.inr hp0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hM x) hp0
  simp_rw [mul_conj_dualTest h hp R]
  rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg fun x ↦ indicator_nonneg (fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x),
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ indicator_nonneg
        (fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x),
    ← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
  · rw [indicator_of_mem hx, indicator_of_mem hx, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]

/-- `∫ |g_R|^q = ∫_{B_R} |h|^p` when `(p − 1) q = p`. -/
theorem lintegral_enorm_dualTest_rpow (h : EuclideanSpace ℝ (Fin n) → ℂ) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hp : 2 ≤ p) (R : ℝ) :
    ∫⁻ x, ‖dualTest h p R x‖ₑ ^ q = ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖h x‖ₑ ^ p := by
  have hq1 : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
  have hq0 : 0 ≤ q := by linarith
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun x ↦ ?_
  unfold dualTest
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
  · rw [indicator_of_mem hx, indicator_of_mem hx, ← ofReal_norm, norm_dualTest_fun h hp,
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
      ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, eNorm_zero,
      ENNReal.zero_rpow_of_pos (by linarith)]

/-- **Duality**: if `K̃ ∗ ·` is strong type `(q,q)` on integrable functions with constant `C'`,
`q = p/(p−1)`, `2 < p`, then `∫ |K ∗ f|^p ≤ C'^{p/q} ∫ |f|^p` for integrable `f`. -/
theorem lintegral_rpow_conv_le_of_dual {K : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) {p q : ℝ} (hpq : p.HolderConjugate q) (hp2 : 2 ≤ p)
    {C' : ℝ}
    (hT : ∀ g : EuclideanSpace ℝ (Fin n) → ℂ, Integrable g →
      ∫⁻ x, ‖conv (adjKernel K) g x‖ₑ ^ q ≤ ENNReal.ofReal C' * ∫⁻ x, ‖g x‖ₑ ^ q)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) :
    ∫⁻ x, ‖conv K f x‖ₑ ^ p ≤ ENNReal.ofReal C' ^ (p / q) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  set h := conv K f with hh
  have hc : Continuous h := continuous_conv_of_continuous hKc hK hf
  have hM : ∀ x, ‖h x‖ ≤ M * ∫ y, ‖f y‖ := fun x ↦ norm_conv_le hK hf x
  have hp0 : 0 ≤ p := by linarith
  rw [lintegral_eq_iSup_ball (hc.measurable.eNorm.pow_const p)]
  refine iSup_le fun R ↦ ?_
  set S := ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖h x‖ₑ ^ p with hS
  have hSfin : S ≠ ∞ := by
    refine (lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball fun x _ ↦
      (ENNReal.rpow_le_rpow ((ofReal_norm (h x)).symm ▸ ENNReal.ofReal_le_ofReal (hM x)) hp0))
      ?_).ne
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top)
      measure_ball_lt_top
  have hg : Integrable (dualTest h p R) := integrable_dualTest hc hM hp2 R
  -- `S = |∫ h conj g_R| = |∫ f conj (K̃ ∗ g_R)| ≤ ∫ |f| |K̃ ∗ g_R|`
  have h1 : S ≤ ∫⁻ x, ‖f x‖ₑ * ‖conv (adjKernel K) (dualTest h p R) x‖ₑ := by
    rw [hS, ← enorm_integral_mul_conj_dualTest hc hM hp2 R]
    have e : ∫ x, h x * (starRingEnd ℂ) (dualTest h p R x) =
        ∫ y, f y * (starRingEnd ℂ) (conv (adjKernel K) (dualTest h p R) y) :=
      integral_conv_mul_conj hKc.measurable hK hf hg
    rw [e]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    simp_rw [eNorm_mul, RCLike.eNorm_conj]
  -- Hölder
  have h2 : ∫⁻ x, ‖f x‖ₑ * ‖conv (adjKernel K) (dualTest h p R) x‖ₑ ≤
      (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) *
        (∫⁻ x, ‖conv (adjKernel K) (dualTest h p R) x‖ₑ ^ q) ^ (1 / q) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf.aestronglyMeasurable.eNorm
      (continuous_conv_of_continuous (continuous_adjKernel hKc)
        (fun z ↦ by rw [norm_adjKernel]; exact hK _) hg).measurable.eNorm.aemeasurable
  -- the strong `(q,q)` bound for `K̃` and `∫ |g_R|^q = S`
  have h3 : (∫⁻ x, ‖conv (adjKernel K) (dualTest h p R) x‖ₑ ^ q) ≤ ENNReal.ofReal C' * S := by
    rw [hS, ← lintegral_enorm_dualTest_rpow h hpq hp2 R]
    exact hT _ hg
  have h4 : S ≤ (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) * (ENNReal.ofReal C' * S) ^ (1 / q) :=
    h1.trans (h2.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h3
      (one_div_nonneg.mpr (by linarith [(Real.holderConjugate_iff.mp hpq.symm).1])))))
  exact le_of_le_rpow_mul_rpow hSfin hpq h4

/-! ### `1 < p < 2`: Marcinkiewicz interpolation -/

/-- The Marcinkiewicz hypotheses (weak `(1,1)` and strong `(2,2)`) for `K ∗ ·`, `K = 𝓕⁻ m`. -/
theorem hyp_conv (hn : 0 < n) {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Integrable m) {C₀ : ℝ}
    (hC₀ : ∀ w, ‖m w‖ ≤ C₀) (hK : Differentiable ℝ (𝓕⁻ m)) {A : ℝ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) :
    MarcinkiewiczWeak11.Hyp (conv (𝓕⁻ m)) volume (weakConst n (hormanderConst n A) (C₀ ^ 2))
      (C₀ ^ 2) where
  aestronglyMeasurable f hf := (continuous_conv_fourierInv hm hf).aestronglyMeasurable
  add f g hf hg := by
    rw [conv_add (FourierL2.continuous_fourierInv_of_integrable hm).aestronglyMeasurable
      (fun x ↦ FourierL2.norm_fourierInv_le m x) hf hg]
  weak f hf l hl := weakType11_of_bounds hn hm hC₀ hK hA hf hl
  strong f hf := lintegral_enorm_conv_fourierInv_sq_le hm hC₀ hf

/-- **Strong type `(p,p)`, `1 < p < 2`**, on integrable functions, with a constant depending only
on `n, p, A, C₀`. -/
theorem exists_lintegral_rpow_conv_le (hn : 0 < n) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (A C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f →
        ∫⁻ x, ‖conv (𝓕⁻ m) f x‖ₑ ^ p ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ p := by
  obtain ⟨C, hC0, hC⟩ := MarcinkiewiczWeak11.exists_lintegral_rpow_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (weakConst n (hormanderConst n A) (C₀ ^ 2)) (C₀ ^ 2) hp1 hp2
  exact ⟨C, hC0, fun m hm hC₀ hK hA f hf ↦ hC _ (hyp_conv hn hm hC₀ hK hA) f hf⟩

/-- **Strong type `(p,p)`, `2 < p < ∞`**, on integrable functions, by duality with the adjoint
symbol `conj m` (whose kernel `K̃(z) = conj K(−z)` has the same bounds). -/
theorem exists_lintegral_rpow_conv_le_of_two_lt (hn : 0 < n) {p : ℝ} (hp : 2 < p) (A C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f →
        ∫⁻ x, ‖conv (𝓕⁻ m) f x‖ₑ ^ p ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ p := by
  set q : ℝ := p / (p - 1) with hq
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
    rw [hq, inv_div]
    field_simp
    ring
  have hq1 : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
  have hq2 : q < 2 := by
    rw [hq, div_lt_iff₀ hp1]
    linarith
  obtain ⟨C', hC'0, hC'⟩ := exists_lintegral_rpow_conv_le hn hq1 hq2 A C₀
  refine ⟨C' ^ (p / q), Real.rpow_nonneg hC'0 _, fun m hm hC₀ hK hA f hf ↦ ?_⟩
  -- the adjoint symbol `conj m`
  set m' : EuclideanSpace ℝ (Fin n) → ℂ := fun w ↦ (starRingEnd ℂ) (m w) with hm'def
  have hm' : Integrable m' :=
    hm.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w ↦ by simp [m'])
  have hC₀' : ∀ w, ‖m' w‖ ≤ C₀ := fun w ↦ by simpa [m', Complex.norm_conj] using hC₀ w
  have hadj : adjKernel (𝓕⁻ m) = 𝓕⁻ m' := adjKernel_fourierInv m
  have hK' : Differentiable ℝ (𝓕⁻ m') := hadj ▸ differentiable_adjKernel hK
  have hA' : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖𝓕⁻ m' x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m') x‖ ≤ A / ‖x‖ ^ (n + 1) := by
    intro x hx
    have h := hA (-x) (neg_ne_zero.mpr hx)
    rw [norm_neg] at h
    rw [← hadj, norm_adjKernel, norm_fderiv_adjKernel hK]
    exact h
  have hT : ∀ g : EuclideanSpace ℝ (Fin n) → ℂ, Integrable g →
      ∫⁻ x, ‖conv (adjKernel (𝓕⁻ m)) g x‖ₑ ^ q ≤ ENNReal.ofReal C' * ∫⁻ x, ‖g x‖ₑ ^ q := by
    intro g hg
    rw [hadj]
    exact hC' m' hm' hC₀' hK' hA' g hg
  have := lintegral_rpow_conv_le_of_dual (FourierL2.continuous_fourierInv_of_integrable hm)
    (fun x ↦ FourierL2.norm_fourierInv_le m x) hpq hp.le hT hf
  rwa [ENNReal.ofReal_rpow_of_nonneg hC'0 (by positivity)] at this

/-! ### Assembly -/

/-- From `∫ |g|^p ≤ C ∫ |f|^p` to `‖g‖_p ≤ C^{1/p} ‖f‖_p`. -/
theorem eLpNorm_le_of_lintegral_rpow_le {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp2 : p ≠ ⊤)
    {g f : EuclideanSpace ℝ (Fin n) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hg : AEStronglyMeasurable g volume) (hf : AEStronglyMeasurable f volume)
    (h : ∫⁻ x, ‖g x‖ₑ ^ p.toReal ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ p.toReal) :
    eLpNorm g p volume ≤ ENNReal.ofReal (C ^ (1 / p.toReal)) * eLpNorm f p volume := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp2 hg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp2 hf,
    ← ENNReal.ofReal_rpow_of_nonneg hC (by positivity),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow h (by positivity)

/-- **The Calderón–Zygmund theorem** for convolution multipliers: for `1 < p < ∞` and constants
`A`, `C₀` there is `C = C(n, p, A, C₀)` such that for every integrable symbol `m` with `|m| ≤ C₀`
whose kernel `K = 𝓕⁻m` is differentiable with `|K(x)| ≤ A/|x|^n`, `|∇K(x)| ≤ A/|x|^{n+1}` (`x ≠ 0`),
`‖𝓕⁻(m · 𝓕f)‖_p ≤ C ‖f‖_p` for all Schwartz `f`. -/
theorem exists_eLpNorm_fourierInv_mul_fourier_le (n : ℕ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≠ ⊤)
    (A C₀ : ℝ) :
    ∃ C : ℝ, ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        eLpNorm (𝓕⁻ (fun w ↦ m w * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) w)) p volume ≤
          ENNReal.ofReal C * eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨C₀, fun m _ hC₀ _ _ f ↦ eLpNorm_fourierInv_mul_fourier_le_zero_dim hC₀ _ p⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hr1 : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp2).mpr hp1
    rwa [ENNReal.toReal_one] at this
  -- `T f = K ∗ f`
  have hconv : ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m →
      ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        𝓕⁻ (fun w ↦ m w * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) w) =
          conv (𝓕⁻ m) (f : EuclideanSpace ℝ (Fin n) → ℂ) := fun m hm f ↦
    funext fun x ↦ (conv_fourierInv_eq hm f.integrable x).symm
  -- from a strong `(p,p)` lintegral bound on integrable functions to the claim
  have key : ∀ C : ℝ, 0 ≤ C →
      (∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
        Differentiable ℝ (𝓕⁻ m) →
        (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
        ∀ g : EuclideanSpace ℝ (Fin n) → ℂ, Integrable g →
          ∫⁻ x, ‖conv (𝓕⁻ m) g x‖ₑ ^ p.toReal ≤ ENNReal.ofReal C * ∫⁻ x, ‖g x‖ₑ ^ p.toReal) →
      ∃ C : ℝ, ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
        Differentiable ℝ (𝓕⁻ m) →
        (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
        ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
          eLpNorm (𝓕⁻ (fun w ↦ m w * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) w)) p volume ≤
            ENNReal.ofReal C * eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
    intro C hC0 hC
    refine ⟨C ^ (1 / p.toReal), fun m hm hC₀ hK hA f ↦ ?_⟩
    rw [hconv m hm f]
    exact eLpNorm_le_of_lintegral_rpow_le hp0 hp2 hC0
      (aestronglyMeasurable_conv_fourierInv hm f.integrable.aestronglyMeasurable)
      f.integrable.aestronglyMeasurable (hC m hm hC₀ hK hA f f.integrable)
  rcases lt_trichotomy p.toReal 2 with h | h | h
  · obtain ⟨C, hC0, hC⟩ := exists_lintegral_rpow_conv_le hn hr1 h A C₀
    exact key C hC0 hC
  · have hp2' : p = 2 := by
      rw [← ENNReal.ofReal_toReal hp2, h]
      norm_num
    subst hp2'
    exact ⟨C₀, fun m hm hC₀ _ _ f ↦ by
      rw [hconv m hm f]; exact eLpNorm_conv_two_le hm hC₀ f.integrable⟩
  · obtain ⟨C, hC0, hC⟩ := exists_lintegral_rpow_conv_le_of_two_lt hn h A C₀
    exact key C hC0 hC

end CZKernel

end
