import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierDecayTopOrder
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.SymbolClassZero
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierIteratedDerivBound
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.HomogeneousKernelAnnulusBounds

/-!
# Calderón–Zygmund kernel bounds for symbols of order `0`

Let `a : V → ℂ` be a smooth, compactly supported symbol of order `0` on a `d`-dimensional real
inner product space (`SymbolClassZero.IsSymbolZero N A a`: `‖w‖^j ‖D^j a(w)‖ ≤ A j` for `j ≤ N`,
`w ≠ 0`). Its inverse Fourier transform `K = 𝓕⁻ a` satisfies the Calderón–Zygmund kernel bounds

  `‖x‖^d ‖K(x)‖ ≤ C`,  `‖x‖^{d+1} ‖∇K(x)‖ ≤ C'`   (`x ≠ 0`),

with constants depending only on `d`, the symbol constants `A` and a fixed smooth profile `η`
(`AnnularCutoff.IsProfile`) used to split frequencies — **not** on the support of `a`
(`exists_norm_fourierInv_le`, `exists_norm_fderiv_fourierInv_le`). This is the uniformity in `ε`
needed for the truncated multipliers `Ψ_ε m` of Calderón–Zygmund theory.

Proof: fix `x ≠ 0` and split `a = a(1 − φ) + aφ` with `φ(w) = η(‖x‖‖w‖)` (`= 0` for
`‖w‖ ≤ 1/(2‖x‖)`, `= 1` for `‖w‖ ≥ 1/‖x‖`).
* Low frequencies: `‖𝓕⁻(a(1−φ))(x)‖ ≤ ‖a(1−φ)‖₁ ≤ A₀(1+B) |B(0, 1/‖x‖)| = C ‖x‖^{−d}`.
* High frequencies: `aφ` is again a symbol of order `0` with constants independent of `x`
  (`IsSymbolZero.mul`, dilation structure of `φ`) and vanishes for `‖w‖ ≤ 1/(2‖x‖)`, so the
  top-order decay estimate `‖x‖^{d+1} ‖𝓕⁻(aφ)(x)‖ ≤ ∫ ‖D^{d+1}(aφ)‖` (`FourierDecayTopOrder`) and
  `∫_{‖w‖ > 1/(4‖x‖)} ‖w‖^{−d−1} dw = σ · 4‖x‖` (`HomogeneousKernelAnnulus`) give `C ‖x‖^{−d}`.
* Gradient: `∇𝓕⁻a (x) = 𝓕(−2πi ⟪·,y⟫ a)(−x)` in direction `y`; the symbol `⟪·,y⟫ aφ` has order `1`
  (Leibniz with the linear functional `⟪·,y⟫`, whose derivatives of order `≥ 2` vanish), and the
  same argument with `d+2` derivatives gives `C ‖x‖^{−d−1}`.
-/

open MeasureTheory Real Set Filter Topology SymbolClassZero AnnularCutoff Metric
open scoped FourierTransform ContDiff

noncomputable section

namespace SymbolZeroKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `(n : ℕ∞ω) ≤ ∞` (`∞ = ((⊤ : ℕ∞) : ℕ∞ω)`). -/
theorem natCast_le_infty (n : ℕ) : ((n : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-! ### Linearity, differentiability and derivative of `𝓕⁻` -/

/-- If `f` is integrable and `g` is integrable, then the inverse Fourier transform of `f + g`
equals `𝓕⁻ f + 𝓕⁻ g`. -/
theorem fourierInv_add {f g : V → E} (hf : Integrable f) (hg : Integrable g) :
    𝓕⁻ (f + g) = 𝓕⁻ f + 𝓕⁻ g :=
  VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    (by exact (continuous_inner (𝕜 := ℝ) (E := V)).neg) hf hg

/-- A constant factor comes out of the Fourier transform. -/
theorem fourier_const_smul' (c : ℂ) (f : V → E) : 𝓕 (c • f) = c • 𝓕 f :=
  VectorFourier.fourierIntegral_const_smul _ _ _ _ _

/-- The inverse Fourier transform of `-f` is minus that of `f`. -/
theorem fourierInv_neg' (f : V → E) : 𝓕⁻ (-f) = -𝓕⁻ f := by
  ext w
  simp only [Pi.neg_apply, Real.fourierInv_eq, smul_neg, integral_neg]

/-- If `f` is integrable and `g` is integrable, then the inverse Fourier transform of `f - g`
equals `𝓕⁻ f - 𝓕⁻ g`. -/
theorem fourierInv_sub {f g : V → E} (hf : Integrable f) (hg : Integrable g) :
    𝓕⁻ (f - g) = 𝓕⁻ f - 𝓕⁻ g := by
  rw [sub_eq_add_neg, fourierInv_add hf hg.neg, fourierInv_neg', sub_eq_add_neg]

/-- If `f` and `‖v‖ f` are integrable, the inverse Fourier transform of `f` is differentiable. -/
theorem differentiable_fourierInv {f : V → E} (hf : Integrable f)
    (hf' : Integrable fun v ↦ ‖v‖ * ‖f v‖) : Differentiable ℝ (𝓕⁻ f) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  refine Real.differentiable_fourier hf.comp_neg ?_
  have := hf'.comp_neg
  simpa only [norm_neg] using this

omit [NormedSpace ℂ E] in
/-- A continuous function of compact support, times any power of the norm, is integrable. -/
theorem integrable_pow_mul_norm_of_hasCompactSupport {f : V → E} (hf : Continuous f)
    (hc : HasCompactSupport f) (k : ℕ) : Integrable fun v ↦ ‖v‖ ^ k * ‖f v‖ :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop)
    ((hc.comp_left norm_zero).mul_left (f := fun v : V ↦ ‖v‖ ^ k))

/-- If `f` is continuous and `f` has compact support, then `𝓕⁻ f` is differentiable. -/
theorem differentiable_fourierInv_of_hasCompactSupport {f : V → E} (hf : Continuous f)
    (hc : HasCompactSupport f) : Differentiable ℝ (𝓕⁻ f) :=
  differentiable_fourierInv (hf.integrable_of_hasCompactSupport hc)
    (by simpa only [pow_one] using integrable_pow_mul_norm_of_hasCompactSupport hf hc 1)

/-- `fourierSMulRight (innerSL ℝ) f` is integrable for continuous compactly supported `f`. -/
theorem integrable_fourierSMulRight' {f : V → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable fun v ↦ VectorFourier.fourierSMulRight (innerSL ℝ) f v := by
  refine Integrable.mono'
    ((integrable_pow_mul_norm_of_hasCompactSupport hf hc 1).const_mul
    (2 * π * ‖innerSL ℝ (E := V)‖))
    hf.aestronglyMeasurable.fourierSMulRight (ae_of_all _ fun v ↦ ?_)
  rw [pow_one]
  calc ‖VectorFourier.fourierSMulRight (innerSL ℝ) f v‖
      ≤ 2 * π * ‖innerSL ℝ (E := V)‖ * ‖v‖ * ‖f v‖ := VectorFourier.norm_fourierSMulRight_le _ _ _
    _ = 2 * π * ‖innerSL ℝ (E := V)‖ * (‖v‖ * ‖f v‖) := by ring

/-- `‖∇(𝓕⁻ f)(x)‖ ≤ ‖∇(𝓕 f)(−x)‖`. -/
theorem norm_fderiv_fourierInv_le {f : V → E} (hf : Differentiable ℝ (𝓕 f)) (x : V) :
    ‖fderiv ℝ (𝓕⁻ f) x‖ ≤ ‖fderiv ℝ (𝓕 f) (-x)‖ := by
  have h1 : 𝓕⁻ f = 𝓕 f ∘ fun y : V ↦ -y := by
    funext y
    exact Real.fourierInv_eq_fourier_neg f y
  rw [h1]
  have hneg : HasFDerivAt (fun y : V ↦ -y) (-ContinuousLinearMap.id ℝ V) x :=
    (hasFDerivAt_id x).neg
  rw [((hf (-x)).hasFDerivAt.comp x hneg).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_neg]
  exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le

/-! ### Derivatives of continuous linear maps vanish from order `2` on -/

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- The derivatives of a linear map of order two and higher vanish. -/
theorem iteratedFDeriv_clm_add_two [NormedSpace ℝ V]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : V →L[ℝ] G) (n : ℕ) (x : V) : iteratedFDeriv ℝ (n + 2) (L : V → G) x = 0 := by
  induction n generalizing x with
  | zero =>
    have h1 : iteratedFDeriv ℝ 1 (L : V → G) =
        fun _ ↦ (continuousMultilinearCurryFin1 ℝ V G).symm L := by
      funext y
      ext m
      rw [iteratedFDeriv_one_apply, L.fderiv]
      simp
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h1, fderiv_fun_const]
    exact LinearIsometryEquiv.map_zero _
  | succ n ih =>
    have h2 : iteratedFDeriv ℝ (n + 2) (L : V → G) = fun _ ↦ 0 := funext ih
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h2, fderiv_fun_const]
    exact LinearIsometryEquiv.map_zero _

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- Derivatives vanish where the function vanishes on a ball. -/
theorem iteratedFDeriv_eq_zero_of_ball [NormedSpace ℝ V]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : V → G} {w : V} {r : ℝ} (hr : 0 < r) (h : ∀ v ∈ ball w r, g v = 0) (N : ℕ) :
    iteratedFDeriv ℝ N g w = 0 := by
  have hev : g =ᶠ[𝓝 w] fun _ ↦ 0 := by
    filter_upwards [ball_mem_nhds w hr] with v hv
    exact h v hv
  rw [(hev.iteratedFDeriv ℝ N).eq_of_nhds, iteratedFDeriv_fun_zero]

/-! ### Elementary integral bounds -/

/-- Integral of a nonnegative function supported in a closed ball and bounded a.e. there. -/
theorem integral_le_of_closedBall {g : V → ℝ} {R C : ℝ} (hg0 : ∀ w, 0 ≤ g w)
    (hg : ∀ᵐ w, w ∈ closedBall (0 : V) R → g w ≤ C) (hsupp : ∀ w : V, R < ‖w‖ → g w = 0) :
    ∫ w, g w ≤ C * volume.real (closedBall (0 : V) R) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : V) R) (f := g)
    fun w hw ↦ hsupp w (by rwa [mem_closedBall, dist_zero_right, not_le] at hw)]
  have h := norm_setIntegral_le_of_norm_le_const_ae' (μ := volume) (s := closedBall (0 : V) R)
    (f := g) (C := C) measure_closedBall_lt_top
    (hg.mono fun w hw hw' ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 w)]; exact hw hw')
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

omit [NormedSpace ℂ E] in
/-- **Exterior decay integral**: if `‖w‖^{d+1} ‖g w‖ ≤ K` for `‖w‖ > s` and `g = 0` for
`‖w‖ ≤ s`, then `∫ ‖g‖ ≤ K σ / s`, `σ = |S^{d−1}|`. -/
theorem integral_norm_le_of_decay [Nontrivial V] {g : V → E} (hg : Integrable g) {K s : ℝ}
    (hs : 0 < s)
    (hdecay : ∀ w : V, s < ‖w‖ → ‖w‖ ^ (Module.finrank ℝ V + 1) * ‖g w‖ ≤ K)
    (hzero : ∀ w : V, ‖w‖ ≤ s → g w = 0) :
    ∫ w, ‖g w‖ ≤ K * ((volume : Measure V).toSphere.real univ * s⁻¹) := by
  have hSmeas : MeasurableSet {w : V | s < ‖w‖} := measurableSet_lt measurable_const measurable_norm
  have hβ : (-((Module.finrank ℝ V + 1 : ℕ) : ℝ)) < -(Module.finrank ℝ V : ℝ) := by
    push_cast; linarith
  have hmaj : ∀ w : V, ‖g w‖ ≤ {w : V | s < ‖w‖}.indicator
      (fun w ↦ K * ‖w‖ ^ (-((Module.finrank ℝ V + 1 : ℕ) : ℝ))) w := by
    intro w
    by_cases hw : s < ‖w‖
    · rw [Set.indicator_of_mem (show w ∈ {w : V | s < ‖w‖} from hw)]
      have hw0 : 0 < ‖w‖ := hs.trans hw
      have hpos : 0 < ‖w‖ ^ (Module.finrank ℝ V + 1) := pow_pos hw0 _
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
      calc ‖g w‖ * ‖w‖ ^ (Module.finrank ℝ V + 1)
          = ‖w‖ ^ (Module.finrank ℝ V + 1) * ‖g w‖ := mul_comm _ _
        _ ≤ K := hdecay w hw
    · rw [Set.indicator_apply, ite_eq_right (show w ∉ {w : V | s < ‖w‖} from hw),
        hzero w (not_lt.mp hw), norm_zero]
  have hint_maj : Integrable ({w : V | s < ‖w‖}.indicator
      fun w ↦ K * ‖w‖ ^ (-((Module.finrank ℝ V + 1 : ℕ) : ℝ))) := by
    rw [integrable_indicator_iff hSmeas]
    exact (HomogeneousKernelAnnulus.integrableOn_rpow_norm_gtNorm hβ hs).const_mul _
  calc ∫ w, ‖g w‖
      ≤ ∫ w, {w : V | s < ‖w‖}.indicator
          (fun w ↦ K * ‖w‖ ^ (-((Module.finrank ℝ V + 1 : ℕ) : ℝ))) w :=
        integral_mono hg.norm hint_maj hmaj
    _ = K * ∫ w in {w : V | s < ‖w‖}, ‖w‖ ^ (-((Module.finrank ℝ V + 1 : ℕ) : ℝ)) := by
        rw [integral_indicator hSmeas, integral_const_mul]
    _ = K * ((volume : Measure V).toSphere.real univ * s⁻¹) := by
        rw [HomogeneousKernelAnnulus.setIntegral_rpow_norm_gtNorm hβ hs]
        congr 2
        have h1 : (Module.finrank ℝ V : ℝ) + (-((Module.finrank ℝ V + 1 : ℕ) : ℝ)) = -1 := by
          push_cast; ring
        rw [h1, Real.rpow_neg_one, neg_div_neg_eq, div_one]

/-! ### Smoothness of the dilated profile -/

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `w ↦ η(t‖w‖)` is `C^∞` (it vanishes near the origin). -/
theorem contDiff_profile_mul_norm {η : ℝ → ℝ} (hη : IsProfile η) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun w : V ↦ η (t * ‖w‖)) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  rcases lt_or_ge ‖w‖ (1 / (2 * t)) with hw | hw
  · have hev : (fun v : V ↦ η (t * ‖v‖)) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
      have hball : ball w (1 / (2 * t) - ‖w‖) ∈ 𝓝 w := ball_mem_nhds w (by linarith)
      filter_upwards [hball] with v hv
      rw [mem_ball, dist_eq_norm] at hv
      have h1 : ‖v‖ ≤ 1 / (2 * t) := by
        calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
          _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ 1 / (2 * t) := by linarith
      apply hη.eq_zero
      calc t * ‖v‖ ≤ t * (1 / (2 * t)) := by gcongr
        _ = 1 / 2 := by rw [mul_one_div, mul_comm 2 t, ← div_div, div_self ht.ne']
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hw
      have : (0 : ℝ) < 1 / (2 * t) := by positivity
      linarith
    exact hη.smooth.contDiffAt.comp w (contDiffAt_const.mul (contDiffAt_norm ℝ hw0))

/-! ### The kernel bounds -/

/-- **Kernel bound.** For a profile `η` and symbol constants `A` there is `C = C(d, A, η)` such that
every smooth compactly supported symbol `a` of order `0` (up to order `d+1`, constants `A`) has
`‖x‖^d ‖𝓕⁻ a (x)‖ ≤ C` for all `x ≠ 0`. -/
theorem exists_norm_fourierInv_le {η : ℝ → ℝ} (hη : IsProfile η) (A : ℕ → ℝ) :
    ∃ C : ℝ, ∀ a : V → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
      IsSymbolZero (Module.finrank ℝ V + 1) A a →
      ∀ x : V, x ≠ 0 → ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ a x‖ ≤ C := by
  obtain ⟨Aη, hAη⟩ := exists_isSymbolZero_profileLow (V := V) hη (Module.finrank ℝ V + 1)
  obtain ⟨B, -, hB⟩ := exists_bound hη
  refine ⟨A 0 * (1 + B) * volume.real (ball (0 : V) 1) +
    4 * (volume : Measure V).toSphere.real univ * mulConst A Aη (Module.finrank ℝ V + 1),
    fun a ha hac hsym x hx ↦ ?_⟩
  have : Nontrivial V := nontrivial_of_ne x 0 hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  -- the frequency cutoff `φ(w) = η(‖x‖‖w‖)`
  obtain ⟨φ, hφdef⟩ : ∃ φ : V → ℝ, φ = fun w ↦ η (‖x‖ * ‖w‖) := ⟨_, rfl⟩
  have hφsym : IsSymbolZero (Module.finrank ℝ V + 1) Aη φ := hφdef ▸ hAη ‖x‖ hx0
  have hφsmooth : ContDiff ℝ ∞ φ := hφdef ▸ contDiff_profile_mul_norm hη hx0
  have hφzero : ∀ w : V, ‖x‖ * ‖w‖ ≤ 1 / 2 → φ w = 0 := fun w hw ↦ by
    rw [hφdef]; exact hη.eq_zero _ hw
  have hφone : ∀ w : V, 1 ≤ ‖x‖ * ‖w‖ → φ w = 1 := fun w hw ↦ by
    rw [hφdef]; exact hη.eq_one _ hw
  have hφbound : ∀ w : V, |φ w| ≤ B := fun w ↦ by rw [hφdef]; exact hB _
  -- the two pieces
  obtain ⟨L, hLdef⟩ : ∃ L : V → ℂ, L = fun w ↦ a w * ((1 - φ w : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : V → ℂ, H = fun w ↦ a w * ((φ w : ℝ) : ℂ) := ⟨_, rfl⟩
  have hsplit : a = L + H := by
    funext w
    rw [hLdef, hHdef, Pi.add_apply]
    push_cast
    ring
  have hLc : Continuous L := by
    rw [hLdef]
    exact ha.continuous.mul (Complex.continuous_ofReal.comp (continuous_const.sub
      hφsmooth.continuous))
  have hHc : Continuous H := by
    rw [hHdef]
    exact ha.continuous.mul (Complex.continuous_ofReal.comp hφsmooth.continuous)
  have hLs : HasCompactSupport L := by rw [hLdef]; exact hac.mul_right
  have hHs : HasCompactSupport H := by rw [hHdef]; exact hac.mul_right
  have hsum : 𝓕⁻ a x = 𝓕⁻ L x + 𝓕⁻ H x := by
    rw [hsplit, fourierInv_add (hLc.integrable_of_hasCompactSupport hLs)
      (hHc.integrable_of_hasCompactSupport hHs), Pi.add_apply]
  -- low frequencies
  have hA0 : ∀ w : V, w ≠ 0 → ‖a w‖ ≤ A 0 := fun w hw ↦ by
    have := hsym.bound 0 (Nat.zero_le _) w hw
    simpa only [pow_zero, one_mul, norm_iteratedFDerivWithin_zero] using this
  have hae : ∀ᵐ w : V, w ≠ 0 := by
    have : ({0}ᶜ : Set V) ∈ ae (volume : Measure V) :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [this] with w hw
    exact hw
  have hLbound : ∀ᵐ w : V, ‖L w‖ ≤ A 0 * (1 + B) := by
    filter_upwards [hae] with w hw
    rw [hLdef]
    simp only []
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 - φ w| ≤ 1 + B := by
      calc |1 - φ w| ≤ |1| + |φ w| := abs_sub _ _
        _ ≤ 1 + B := by rw [abs_one]; exact add_le_add le_rfl (hφbound w)
    exact mul_le_mul (hA0 w hw) h1 (abs_nonneg _) (le_trans (norm_nonneg _) (hA0 w hw))
  have hLsupp : ∀ w : V, ‖x‖⁻¹ < ‖w‖ → L w = 0 := fun w hw ↦ by
    have h1 : 1 ≤ ‖x‖ * ‖w‖ := by
      calc (1 : ℝ) = ‖x‖ * ‖x‖⁻¹ := (mul_inv_cancel₀ hx0.ne').symm
        _ ≤ ‖x‖ * ‖w‖ := by gcongr
    rw [hLdef]
    simp only []
    rw [hφone w h1, sub_self, Complex.ofReal_zero, mul_zero]
  have hLow : ‖𝓕⁻ L x‖ ≤
      A 0 * (1 + B) * (‖x‖⁻¹ ^ Module.finrank ℝ V * volume.real (ball (0 : V) 1)) := by
    refine (FourierL2.norm_fourierInv_le L x).trans ?_
    rw [← Measure.addHaar_real_closedBall volume (0 : V) (inv_nonneg.mpr hx0.le)]
    exact integral_le_of_closedBall (fun _ ↦ norm_nonneg _) (hLbound.mono fun w hw _ ↦ hw)
      fun w hw ↦ by rw [hLsupp w hw, norm_zero]
  -- high frequencies
  have hHsym : IsSymbolZero (Module.finrank ℝ V + 1) (mulConst A Aη) H := by
    rw [hHdef]; exact hsym.mul hφsym.ofReal
  have hHsmooth : ContDiff ℝ ∞ H := by
    rw [hHdef]; exact ha.mul (Complex.ofRealCLM.contDiff.comp hφsmooth)
  have hHint : ∀ j, Integrable (iteratedFDeriv ℝ j H) := fun j ↦
    (hHsmooth.continuous_iteratedFDeriv (natCast_le_infty _))
      |>.integrable_of_hasCompactSupport (hHs.iteratedFDeriv j)
  have hHdecay := FourierDecayTopOrder.pow_mul_norm_fourierInv_le'
    (N := Module.finrank ℝ V + 1)
    (hHsmooth.of_le (natCast_le_infty _))
    (fun j _ ↦ hHint j) x
  set s : ℝ := 1 / (4 * ‖x‖) with hs_def
  have hs : 0 < s := by positivity
  have hs2 : ‖x‖ * (2 * s) = 1 / 2 := by
    rw [hs_def, mul_one_div, ← mul_div_assoc, div_eq_iff (by positivity)]
    ring
  have hHzero : ∀ w : V, ‖w‖ ≤ s → iteratedFDeriv ℝ (Module.finrank ℝ V + 1) H w = 0 := by
    intro w hw
    refine iteratedFDeriv_eq_zero_of_ball hs (fun v hv ↦ ?_) _
    rw [mem_ball, dist_eq_norm] at hv
    have hv' : ‖v‖ < 2 * s := by
      calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
        _ < 2 * s := by linarith
    have hφv : φ v = 0 := hφzero v (by
      have : ‖x‖ * ‖v‖ < ‖x‖ * (2 * s) := by gcongr
      linarith)
    rw [hHdef]
    simp only []
    rw [hφv, Complex.ofReal_zero, mul_zero]
  have hHintegral : ∫ v, ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 1) H v‖ ≤
      mulConst A Aη (Module.finrank ℝ V + 1) * ((volume : Measure V).toSphere.real univ * s⁻¹) :=
    integral_norm_le_of_decay (hHint _) hs
      (fun w hw ↦ hHsym.norm_iteratedFDeriv_le le_rfl (fun h ↦ by
        rw [h, norm_zero] at hw; linarith)) hHzero
  have hs_inv : s⁻¹ = 4 * ‖x‖ := by rw [hs_def, one_div, inv_inv]
  have hHigh : ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ H x‖ ≤
      4 * (volume : Measure V).toSphere.real univ * mulConst A Aη (Module.finrank ℝ V + 1) := by
    have h := hHdecay.trans hHintegral
    rw [hs_inv, pow_succ] at h
    have h' : (‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ H x‖) * ‖x‖ ≤
        (4 * (volume : Measure V).toSphere.real univ *
          mulConst A Aη (Module.finrank ℝ V + 1)) * ‖x‖ := by
      calc (‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ H x‖) * ‖x‖
          = ‖x‖ ^ Module.finrank ℝ V * ‖x‖ * ‖𝓕⁻ H x‖ := by ring
        _ ≤ mulConst A Aη (Module.finrank ℝ V + 1) *
            ((volume : Measure V).toSphere.real univ * (4 * ‖x‖)) := h
        _ = _ := by ring
    exact le_of_mul_le_mul_right h' hx0
  -- conclusion
  have hne : ‖x‖ ^ Module.finrank ℝ V ≠ 0 := pow_ne_zero _ hx0.ne'
  calc ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ a x‖
      = ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ L x + 𝓕⁻ H x‖ := by rw [hsum]
    _ ≤ ‖x‖ ^ Module.finrank ℝ V * (‖𝓕⁻ L x‖ + ‖𝓕⁻ H x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ L x‖ + ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ H x‖ :=
        mul_add _ _ _
    _ ≤ A 0 * (1 + B) * volume.real (ball (0 : V) 1) +
        4 * (volume : Measure V).toSphere.real univ * mulConst A Aη (Module.finrank ℝ V + 1) := by
        refine add_le_add ?_ hHigh
        calc ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ L x‖
            ≤ ‖x‖ ^ Module.finrank ℝ V *
              (A 0 * (1 + B) * (‖x‖⁻¹ ^ Module.finrank ℝ V * volume.real (ball (0 : V) 1))) :=
              mul_le_mul_of_nonneg_left hLow (by positivity)
          _ = (‖x‖ ^ Module.finrank ℝ V * (‖x‖ ^ Module.finrank ℝ V)⁻¹) *
              (A 0 * (1 + B) * volume.real (ball (0 : V) 1)) := by rw [inv_pow]; ring
          _ = A 0 * (1 + B) * volume.real (ball (0 : V) 1) := by
              rw [mul_inv_cancel₀ hne, one_mul]

/-- The symbol constants of `w ↦ ⟪y,w⟫ · H(w)` of order `1`: `Σ_i C(N,i) M_{N−i}`. -/
def gradConst (M : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * M (N - i)

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- Derivative bounds for the linear functional `w ↦ ⟪y, w⟫` (as a complex-valued map):
`‖w‖^i ‖D^i ⟪y,·⟫ (w)‖ ≤ ‖y‖ ‖w‖` for every `i`. -/
theorem pow_mul_norm_iteratedFDeriv_inner_le (y w : V) (i : ℕ) :
    ‖w‖ ^ i * ‖iteratedFDeriv ℝ i
      (fun v : V ↦ ((inner ℝ y v : ℝ) : ℂ)) w‖ ≤ ‖y‖ * ‖w‖ := by
  set T : V →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ y) with hT
  have hTapp : (fun v : V ↦ ((inner ℝ y v : ℝ) : ℂ)) = T := by
    funext v; simp [hT]
  have hTnorm : ‖T‖ ≤ ‖y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun v ↦ ?_
    rw [hT, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      innerSL_apply_apply, Real.norm_eq_abs]
    exact abs_real_inner_le_norm y v
  rw [hTapp]
  rcases i with _ | _ | n
  · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, hT, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, Complex.norm_real, innerSL_apply_apply, Real.norm_eq_abs]
    exact abs_real_inner_le_norm y w
  · rw [pow_one, norm_iteratedFDeriv_one, T.fderiv, mul_comm]
    exact mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _)
  · rw [iteratedFDeriv_clm_add_two T n w, norm_zero, mul_zero]
    positivity

/-- Decay of the Fourier transform of `H` times a linear function (step in the proof of
`exists_norm_fderiv_fourierInv_le`). -/
private theorem exists_norm_fderiv_fourierInv_le_hdir {A Aη : ℕ → ℝ} {x : V} (hx : x ≠ 0)
    [Nontrivial V] (hx0 : 0 < ‖x‖) {H : V → ℂ} (hHs : HasCompactSupport H)
    (hHsym : IsSymbolZero (Module.finrank ℝ V + 2) (mulConst A Aη) H) (hHsmooth : ContDiff ℝ ∞ H)
    {s : ℝ} (hs_def : s = 1 / (4 * ‖x‖)) (hs : 0 < s) (hHzero : ∀ v : V, ‖v‖ < 2 * s → H v = 0)
    (hs_inv : s⁻¹ = 4 * ‖x‖) {σ : ℝ} (hσ_def : σ = (volume : Measure V).toSphere.real univ) {M₁ : ℝ}
    (hM₁ : M₁ = gradConst (mulConst A Aη) (Module.finrank ℝ V + 2)) :
    ∀ y : V, ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕 (fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * H v) (-x)‖ ≤ 4 *
    σ * M₁ * ‖y‖ := by
  subst hM₁ hσ_def hs_def
  set s : ℝ := 1 / (4 * ‖x‖) with hs_def
  set σ : ℝ := (volume : Measure V).toSphere.real univ with hσ_def
  set M₁ : ℝ := gradConst (mulConst A Aη) (Module.finrank ℝ V + 2) with hM₁
  intro y
  obtain ⟨G, hGdef⟩ : ∃ G : V → ℂ, G = fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * H v := ⟨_, rfl⟩
  have hℓsmooth : ContDiff ℝ ∞ (fun v : V ↦ ((inner ℝ y v : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id)
  have hGsmooth : ContDiff ℝ ∞ G := by rw [hGdef]; exact hℓsmooth.mul hHsmooth
  have hGs : HasCompactSupport G := by rw [hGdef]; exact hHs.mul_left
  have hGint : ∀ j, Integrable (iteratedFDeriv ℝ j G) := fun j ↦
    (hGsmooth.continuous_iteratedFDeriv (natCast_le_infty _))
      |>.integrable_of_hasCompactSupport (hGs.iteratedFDeriv j)
  have hGdecay := FourierDecayTopOrder.pow_mul_norm_fourier_le
    (N := Module.finrank ℝ V + 2)
    (hGsmooth.of_le (natCast_le_infty _))
    (fun j _ ↦ hGint j) (-x)
  rw [norm_neg] at hGdecay
  -- Leibniz bound for `D^{d+2} G` away from the origin
  have hGpoint : ∀ w : V, s < ‖w‖ →
      ‖w‖ ^ (Module.finrank ℝ V + 1) * ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2) G w‖ ≤
        ‖y‖ * M₁ := by
    intro w hw
    have hw0 : 0 < ‖w‖ := hs.trans hw
    have hL := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) hℓsmooth hHsmooth w
      (n := Module.finrank ℝ V + 2)
      (natCast_le_infty _)
    have hmain : ‖w‖ ^ (Module.finrank ℝ V + 2) *
        ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2) G w‖ ≤ ‖y‖ * M₁ * ‖w‖ := by
      rw [hGdef]
      calc ‖w‖ ^ (Module.finrank ℝ V + 2) *
            ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2)
              (fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * H v) w‖
          ≤ ‖w‖ ^ (Module.finrank ℝ V + 2) *
            ∑ i ∈ Finset.range (Module.finrank ℝ V + 2 + 1),
              ((Module.finrank ℝ V + 2).choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun v : V ↦ ((inner ℝ y v : ℝ) : ℂ)) w‖ *
                ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2 - i) H w‖ :=
            mul_le_mul_of_nonneg_left hL (by positivity)
        _ = ∑ i ∈ Finset.range (Module.finrank ℝ V + 2 + 1),
              ((Module.finrank ℝ V + 2).choose i : ℝ) *
                ((‖w‖ ^ i * ‖iteratedFDeriv ℝ i (fun v : V ↦ ((inner ℝ y v : ℝ) : ℂ)) w‖) *
                (‖w‖ ^ (Module.finrank ℝ V + 2 - i) *
                  ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2 - i) H w‖)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi' : i ≤ Module.finrank ℝ V + 2 := Finset.mem_range_succ_iff.mp hi
            have : ‖w‖ ^ (Module.finrank ℝ V + 2) =
                ‖w‖ ^ i * ‖w‖ ^ (Module.finrank ℝ V + 2 - i) := by
              rw [← pow_add, Nat.add_sub_cancel' hi']
            rw [this]; ring
        _ ≤ ∑ i ∈ Finset.range (Module.finrank ℝ V + 2 + 1),
              ((Module.finrank ℝ V + 2).choose i : ℝ) *
                ((‖y‖ * ‖w‖) * mulConst A Aη (Module.finrank ℝ V + 2 - i)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' : i ≤ Module.finrank ℝ V + 2 := Finset.mem_range_succ_iff.mp hi
            have h1 := pow_mul_norm_iteratedFDeriv_inner_le y w i
            have h2 := hHsym.norm_iteratedFDeriv_le (j := Module.finrank ℝ V + 2 - i)
              (Nat.sub_le _ _) (w := w) (norm_pos_iff.mp hw0)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
        _ = ‖y‖ * M₁ * ‖w‖ := by
            rw [hM₁, gradConst, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    have h' : (‖w‖ ^ (Module.finrank ℝ V + 1) *
        ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2) G w‖) * ‖w‖ ≤ (‖y‖ * M₁) * ‖w‖ := by
      calc (‖w‖ ^ (Module.finrank ℝ V + 1) *
            ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2) G w‖) * ‖w‖
          = ‖w‖ ^ (Module.finrank ℝ V + 2) *
            ‖iteratedFDeriv ℝ (Module.finrank ℝ V + 2) G w‖ := by ring
        _ ≤ ‖y‖ * M₁ * ‖w‖ := hmain
    exact le_of_mul_le_mul_right h' hw0
  have hGzero : ∀ w : V, ‖w‖ ≤ s → iteratedFDeriv ℝ (Module.finrank ℝ V + 2) G w = 0 := by
    intro w hw
    refine iteratedFDeriv_eq_zero_of_ball hs (fun v hv ↦ ?_) _
    rw [mem_ball, dist_eq_norm] at hv
    have hv' : ‖v‖ < 2 * s := by
      calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
        _ < 2 * s := by linarith
    rw [hGdef]
    simp only []
    rw [hHzero v hv', mul_zero]
  have hGintegral := integral_norm_le_of_decay (hGint _) hs hGpoint hGzero
  have h := hGdecay.trans hGintegral
  rw [hs_inv] at h
  have hpow : (2 * π) ^ (Module.finrank ℝ V + 2) *
      ‖x‖ ^ (Module.finrank ℝ V + 2) * ‖𝓕 G (-x)‖ ≥
      ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕 G (-x)‖ * ‖x‖ := by
    have h1 : (1 : ℝ) ≤ (2 * π) ^ (Module.finrank ℝ V + 2) :=
      one_le_pow₀ (by linarith [Real.two_le_pi])
    calc ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕 G (-x)‖ * ‖x‖
        = 1 * (‖x‖ ^ (Module.finrank ℝ V + 2) * ‖𝓕 G (-x)‖) := by ring
      _ ≤ (2 * π) ^ (Module.finrank ℝ V + 2) * (‖x‖ ^ (Module.finrank ℝ V + 2) * ‖𝓕 G (-x)‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have h' : ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕 G (-x)‖ * ‖x‖ ≤ (4 * σ * M₁ * ‖y‖) * ‖x‖ := by
    calc ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕 G (-x)‖ * ‖x‖
        ≤ (2 * π) ^ (Module.finrank ℝ V + 2) * ‖x‖ ^ (Module.finrank ℝ V + 2) * ‖𝓕 G (-x)‖ :=
          hpow
      _ ≤ ‖y‖ * M₁ * (σ * (4 * ‖x‖)) := h
      _ = (4 * σ * M₁ * ‖y‖) * ‖x‖ := by ring
  rw [hGdef] at h'
  exact le_of_mul_le_mul_right h' hx0

/-- **Gradient kernel bound.** For a profile `η` and symbol constants `A` there is
`C = C(d, A, η)` such that every smooth compactly supported symbol `a` of order `0` (up to order
`d+2`, constants `A`) has `‖x‖^{d+1} ‖∇(𝓕⁻ a)(x)‖ ≤ C` for all `x ≠ 0`. -/
theorem exists_norm_fderiv_fourierInv_le {η : ℝ → ℝ} (hη : IsProfile η) (A : ℕ → ℝ) :
    ∃ C : ℝ, ∀ a : V → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
      IsSymbolZero (Module.finrank ℝ V + 2) A a →
      ∀ x : V, x ≠ 0 → ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ a) x‖ ≤ C := by
  obtain ⟨Aη, hAη⟩ := exists_isSymbolZero_profileLow (V := V) hη (Module.finrank ℝ V + 2)
  obtain ⟨B, -, hB⟩ := exists_bound hη
  refine ⟨2 * π * (A 0 * (1 + B) * volume.real (ball (0 : V) 1)) +
    2 * π * (4 * (volume : Measure V).toSphere.real univ *
      gradConst (mulConst A Aη) (Module.finrank ℝ V + 2)),
    fun a ha hac hsym x hx ↦ ?_⟩
  have : Nontrivial V := nontrivial_of_ne x 0 hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨φ, hφdef⟩ : ∃ φ : V → ℝ, φ = fun w ↦ η (‖x‖ * ‖w‖) := ⟨_, rfl⟩
  have hφsym : IsSymbolZero (Module.finrank ℝ V + 2) Aη φ := hφdef ▸ hAη ‖x‖ hx0
  have hφsmooth : ContDiff ℝ ∞ φ := hφdef ▸ contDiff_profile_mul_norm hη hx0
  have hφzero : ∀ w : V, ‖x‖ * ‖w‖ ≤ 1 / 2 → φ w = 0 := fun w hw ↦ by
    rw [hφdef]; exact hη.eq_zero _ hw
  have hφone : ∀ w : V, 1 ≤ ‖x‖ * ‖w‖ → φ w = 1 := fun w hw ↦ by
    rw [hφdef]; exact hη.eq_one _ hw
  have hφbound : ∀ w : V, |φ w| ≤ B := fun w ↦ by rw [hφdef]; exact hB _
  obtain ⟨L, hLdef⟩ : ∃ L : V → ℂ, L = fun w ↦ a w * ((1 - φ w : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : V → ℂ, H = fun w ↦ a w * ((φ w : ℝ) : ℂ) := ⟨_, rfl⟩
  have hsplit : a = L + H := by
    funext w
    rw [hLdef, hHdef, Pi.add_apply]
    push_cast
    ring
  have hLc : Continuous L := by
    rw [hLdef]
    exact ha.continuous.mul (Complex.continuous_ofReal.comp (continuous_const.sub
      hφsmooth.continuous))
  have hHc : Continuous H := by
    rw [hHdef]
    exact ha.continuous.mul (Complex.continuous_ofReal.comp hφsmooth.continuous)
  have hLs : HasCompactSupport L := by rw [hLdef]; exact hac.mul_right
  have hHs : HasCompactSupport H := by rw [hHdef]; exact hac.mul_right
  have hLint : Integrable L := hLc.integrable_of_hasCompactSupport hLs
  have hHint0 : Integrable H := hHc.integrable_of_hasCompactSupport hHs
  have hHmom : Integrable fun v ↦ ‖v‖ * ‖H v‖ := by
    simpa only [pow_one] using integrable_pow_mul_norm_of_hasCompactSupport hHc hHs 1
  have hsumF : 𝓕⁻ a = fun y ↦ 𝓕⁻ L y + 𝓕⁻ H y := by
    rw [hsplit, fourierInv_add hLint hHint0]; rfl
  have hfderiv : fderiv ℝ (𝓕⁻ a) x = fderiv ℝ (𝓕⁻ L) x + fderiv ℝ (𝓕⁻ H) x := by
    rw [hsumF]
    exact fderiv_add (differentiable_fourierInv_of_hasCompactSupport hLc hLs x)
      (differentiable_fourierInv_of_hasCompactSupport hHc hHs x)
  -- low frequencies
  have hA0 : ∀ w : V, w ≠ 0 → ‖a w‖ ≤ A 0 := fun w hw ↦ by
    have := hsym.bound 0 (Nat.zero_le _) w hw
    simpa only [pow_zero, one_mul, norm_iteratedFDerivWithin_zero] using this
  have hae : ∀ᵐ w : V, w ≠ 0 := by
    have : ({0}ᶜ : Set V) ∈ ae (volume : Measure V) :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [this] with w hw
    exact hw
  have hLbound : ∀ᵐ w : V, ‖L w‖ ≤ A 0 * (1 + B) := by
    filter_upwards [hae] with w hw
    rw [hLdef]
    simp only []
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 - φ w| ≤ 1 + B := by
      calc |1 - φ w| ≤ |1| + |φ w| := abs_sub _ _
        _ ≤ 1 + B := by rw [abs_one]; exact add_le_add le_rfl (hφbound w)
    exact mul_le_mul (hA0 w hw) h1 (abs_nonneg _) (le_trans (norm_nonneg _) (hA0 w hw))
  have hLsupp : ∀ w : V, ‖x‖⁻¹ < ‖w‖ → L w = 0 := fun w hw ↦ by
    have h1 : 1 ≤ ‖x‖ * ‖w‖ := by
      calc (1 : ℝ) = ‖x‖ * ‖x‖⁻¹ := (mul_inv_cancel₀ hx0.ne').symm
        _ ≤ ‖x‖ * ‖w‖ := by gcongr
    rw [hLdef]
    simp only []
    rw [hφone w h1, sub_self, Complex.ofReal_zero, mul_zero]
  have hLow : ‖fderiv ℝ (𝓕⁻ L) x‖ ≤ 2 * π * ((‖x‖⁻¹ * (A 0 * (1 + B))) *
      (‖x‖⁻¹ ^ Module.finrank ℝ V * volume.real (ball (0 : V) 1))) := by
    rw [← norm_iteratedFDeriv_one]
    refine (FourierIteratedDerivBound.norm_iteratedFDeriv_fourierInv_le hLc.aestronglyMeasurable
      (fun k _ ↦ integrable_pow_mul_norm_of_hasCompactSupport hLc hLs k) x).trans ?_
    rw [pow_one, ← Measure.addHaar_real_closedBall volume (0 : V) (inv_nonneg.mpr hx0.le)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [pow_one]
    refine integral_le_of_closedBall (fun w ↦ by positivity) ?_ ?_
    · filter_upwards [hLbound] with w hw hwball
      rw [mem_closedBall, dist_zero_right] at hwball
      exact mul_le_mul hwball hw (norm_nonneg _) (inv_nonneg.mpr hx0.le)
    · intro w hw
      rw [hLsupp w hw, norm_zero, mul_zero]
  -- high frequencies: reduce to the scalar symbols `⟪y,·⟫ H`
  have hHsym : IsSymbolZero (Module.finrank ℝ V + 2) (mulConst A Aη) H := by
    rw [hHdef]; exact hsym.mul hφsym.ofReal
  have hHsmooth : ContDiff ℝ ∞ H := by
    rw [hHdef]; exact ha.mul (Complex.ofRealCLM.contDiff.comp hφsmooth)
  set s : ℝ := 1 / (4 * ‖x‖) with hs_def
  have hs : 0 < s := by positivity
  have hs2 : ‖x‖ * (2 * s) = 1 / 2 := by
    rw [hs_def, mul_one_div, ← mul_div_assoc, div_eq_iff (by positivity)]
    ring
  have hHzero : ∀ v : V, ‖v‖ < 2 * s → H v = 0 := fun v hv ↦ by
    have hφv : φ v = 0 := hφzero v (by
      have : ‖x‖ * ‖v‖ < ‖x‖ * (2 * s) := by gcongr
      linarith)
    rw [hHdef]
    simp only []
    rw [hφv, Complex.ofReal_zero, mul_zero]
  have hs_inv : s⁻¹ = 4 * ‖x‖ := by rw [hs_def, one_div, inv_inv]
  set σ : ℝ := (volume : Measure V).toSphere.real univ with hσ
  set M₁ : ℝ := gradConst (mulConst A Aη) (Module.finrank ℝ V + 2) with hM₁
  have hM₁nn : 0 ≤ M₁ := by
    rw [hM₁, gradConst]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hi' : i ≤ Module.finrank ℝ V + 2 := Finset.mem_range_succ_iff.mp hi
    exact mul_nonneg (by positivity) (hHsym.nonneg ((Nat.sub_le _ _).trans le_rfl) hx)
  -- the directional bound
  have hdir : ∀ y : V, ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕 (fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * H v)
      (-x)‖ ≤ 4 * σ * M₁ * ‖y‖ := exists_norm_fderiv_fourierInv_le_hdir hx hx0 hHs hHsym hHsmooth
      rfl hs hHzero hs_inv rfl hM₁
  -- assemble the operator-norm bound for `∇(𝓕⁻ H)(x)`
  have hHdiff : Differentiable ℝ (𝓕 H) := Real.differentiable_fourier hHint0 hHmom
  have hHigh : ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ H) x‖ ≤ 2 * π * (4 * σ * M₁) := by
    have hpos : 0 < ‖x‖ ^ (Module.finrank ℝ V + 1) := pow_pos hx0 _
    have hbound : ‖fderiv ℝ (𝓕 H) (-x)‖ ≤
        2 * π * (4 * σ * M₁) / ‖x‖ ^ (Module.finrank ℝ V + 1) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      rw [Real.fderiv_fourier hHint0 hHmom,
        Real.fourier_continuousLinearMap_apply (integrable_fourierSMulRight' hHc hHs)]
      have heq : (fun v ↦ VectorFourier.fourierSMulRight (innerSL ℝ) H v y) =
          (-(2 * π * Complex.I)) • fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * H v := by
        funext v
        rw [VectorFourier.fourierSMulRight_apply, Pi.smul_apply, innerSL_apply_apply,
          real_inner_comm, Complex.real_smul]
      rw [heq, fourier_const_smul', Pi.smul_apply, norm_smul, norm_neg,
        div_mul_eq_mul_div, le_div_iff₀ hpos]
      have h2pi : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
      rw [h2pi]
      have := hdir y
      calc 2 * π * ‖𝓕 (fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * H v) (-x)‖ *
            ‖x‖ ^ (Module.finrank ℝ V + 1)
          = 2 * π * (‖x‖ ^ (Module.finrank ℝ V + 1) *
              ‖𝓕 (fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * H v) (-x)‖) := by ring
        _ ≤ 2 * π * (4 * σ * M₁ * ‖y‖) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 * π * (4 * σ * M₁) * ‖y‖ := by ring
    calc ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ H) x‖
        ≤ ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕 H) (-x)‖ :=
          mul_le_mul_of_nonneg_left (norm_fderiv_fourierInv_le hHdiff x) (by positivity)
      _ ≤ ‖x‖ ^ (Module.finrank ℝ V + 1) *
          (2 * π * (4 * σ * M₁) / ‖x‖ ^ (Module.finrank ℝ V + 1)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 2 * π * (4 * σ * M₁) := by field_simp
  -- conclusion
  have hne : ‖x‖ ^ (Module.finrank ℝ V + 1) ≠ 0 := pow_ne_zero _ hx0.ne'
  calc ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ a) x‖
      = ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ L) x + fderiv ℝ (𝓕⁻ H) x‖ := by
        rw [hfderiv]
    _ ≤ ‖x‖ ^ (Module.finrank ℝ V + 1) * (‖fderiv ℝ (𝓕⁻ L) x‖ + ‖fderiv ℝ (𝓕⁻ H) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ L) x‖ +
        ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ H) x‖ := mul_add _ _ _
    _ ≤ 2 * π * (A 0 * (1 + B) * volume.real (ball (0 : V) 1)) + 2 * π * (4 * σ * M₁) := by
        refine add_le_add ?_ hHigh
        calc ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ L) x‖
            ≤ ‖x‖ ^ (Module.finrank ℝ V + 1) * (2 * π * ((‖x‖⁻¹ * (A 0 * (1 + B))) *
                (‖x‖⁻¹ ^ Module.finrank ℝ V * volume.real (ball (0 : V) 1)))) :=
              mul_le_mul_of_nonneg_left hLow (by positivity)
          _ = (‖x‖ ^ (Module.finrank ℝ V + 1) * (‖x‖ ^ (Module.finrank ℝ V + 1))⁻¹) *
              (2 * π * (A 0 * (1 + B) * volume.real (ball (0 : V) 1))) := by
              rw [inv_pow, pow_succ, mul_inv]; ring
          _ = 2 * π * (A 0 * (1 + B) * volume.real (ball (0 : V) 1)) := by
              rw [mul_inv_cancel₀ hne, one_mul]

end SymbolZeroKernel

end
