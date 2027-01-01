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
`‖w‖ ≤ 1/(2‖x‖)`, `= 1` for `‖w‖ ≥ 1/‖x‖`), see `exists_frequency_splitting`.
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
  exact Real.differentiable_fourier hf.comp_neg (by simpa only [norm_neg] using hf'.comp_neg)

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
  exact (VectorFourier.norm_fourierSMulRight_le _ _ _).trans_eq (by ring)

/-- `‖∇(𝓕⁻ f)(x)‖ ≤ ‖∇(𝓕 f)(−x)‖`. -/
theorem norm_fderiv_fourierInv_le {f : V → E} (hf : Differentiable ℝ (𝓕 f)) (x : V) :
    ‖fderiv ℝ (𝓕⁻ f) x‖ ≤ ‖fderiv ℝ (𝓕 f) (-x)‖ := by
  rw [show 𝓕⁻ f = 𝓕 f ∘ fun y : V ↦ -y from funext (Real.fourierInv_eq_fourier_neg f),
    ((hf (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg).fderiv]
  simp

/-! ### Derivatives of continuous linear maps vanish from order `2` on -/

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- The derivatives of a linear map of order two and higher vanish. -/
theorem iteratedFDeriv_clm_add_two [NormedSpace ℝ V]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : V →L[ℝ] G) (n : ℕ) (x : V) : iteratedFDeriv ℝ (n + 2) (L : V → G) x = 0 := by
  have h (m : ℕ) (c : V [×m]→L[ℝ] G) (hm : iteratedFDeriv ℝ m (L : V → G) = fun _ ↦ c) :
      iteratedFDeriv ℝ (m + 1) (L : V → G) = fun _ ↦ 0 := by
    rw [iteratedFDeriv_succ_eq_comp_left, hm, fderiv_fun_const]
    exact funext fun _ ↦ LinearIsometryEquiv.map_zero _
  suffices iteratedFDeriv ℝ (n + 2) (L : V → G) = fun _ ↦ 0 from congrFun this x
  induction n with
  | zero => exact h 1 ((continuousMultilinearCurryFin1 ℝ V G).symm L) (by ext y m; simp)
  | succ k hk => exact h (k + 2) 0 hk

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- Derivatives vanish where the function vanishes on a ball. -/
theorem iteratedFDeriv_eq_zero_of_ball [NormedSpace ℝ V]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : V → G} {w : V} {r : ℝ} (hr : 0 < r) (h : ∀ v ∈ ball w r, g v = 0) (N : ℕ) :
    iteratedFDeriv ℝ N g w = 0 := by
  have hev : g =ᶠ[𝓝 w] fun _ ↦ 0 := Filter.eventually_of_mem (ball_mem_nhds w hr) h
  rw [(hev.iteratedFDeriv ℝ N).eq_of_nhds, iteratedFDeriv_fun_zero]

/-! ### Elementary integral bounds -/

/-- Integral of a nonnegative function supported in a closed ball and bounded a.e. there. -/
theorem integral_le_of_closedBall {g : V → ℝ} {R C : ℝ} (hg0 : ∀ w, 0 ≤ g w)
    (hg : ∀ᵐ w, w ∈ closedBall (0 : V) R → g w ≤ C) (hsupp : ∀ w : V, R < ‖w‖ → g w = 0) :
    ∫ w, g w ≤ C * volume.real (closedBall (0 : V) R) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : V) R) (f := g)
    fun w hw ↦ hsupp w (by rwa [mem_closedBall, dist_zero_right, not_le] at hw)]
  exact (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const_ae'
    measure_closedBall_lt_top (hg.mono fun w hw hw' ↦ (Real.norm_of_nonneg (hg0 w)).trans_le
      (hw hw')))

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
  have h := HomogeneousKernelAnnulus.setIntegral_rpow_norm_gtNorm (E := V) hβ hs
  rw [show (Module.finrank ℝ V : ℝ) + (-((Module.finrank ℝ V + 1 : ℕ) : ℝ)) = -1 by push_cast; ring,
    Real.rpow_neg_one, neg_div_neg_eq, div_one] at h
  rw [← h, ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := {w : V | s < ‖w‖}) fun w hw ↦ by rw [hzero w (not_lt.1 hw), norm_zero]]
  refine setIntegral_mono_on hg.norm.integrableOn
    ((HomogeneousKernelAnnulus.integrableOn_rpow_norm_gtNorm hβ hs).const_mul _) hSmeas
    fun w hw ↦ ?_
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (hs.trans (show s < ‖w‖ from hw)) _), mul_comm]
  exact hdecay w hw

/-! ### Smoothness of the dilated profile -/

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `w ↦ η(t‖w‖)` is `C^∞` (it vanishes near the origin). -/
theorem contDiff_profile_mul_norm {η : ℝ → ℝ} (hη : IsProfile η) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun w : V ↦ η (t * ‖w‖)) := by
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  rcases lt_or_ge ‖w‖ (1 / (2 * t)) with hw | hw
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((continuous_norm.continuousAt.eventually_lt_const hw).mono fun v hv ↦ hη.eq_zero _ ?_)
    rw [lt_div_iff₀ (by positivity)] at hv
    linarith
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hw)
    exact hη.smooth.contDiffAt.comp w (contDiffAt_const.mul (contDiffAt_norm ℝ hw0))

/-! ### The kernel bounds -/

/-- **Frequency splitting of a symbol at `x ≠ 0`**. For a profile `η` and an order `N` there are
constants `Aη`, `B` such that every smooth compactly supported symbol `a` of order `0` (up to order
`N`, constants `A`) is a sum `a = L + H`: the low-frequency part `L` is bounded by `A 0 (1 + B)` and
vanishes for `‖w‖ > 1/‖x‖`; the high-frequency part `H` is a smooth symbol of order `0` with
constants `mulConst A Aη`, independent of `x`, and vanishes for `‖w‖ < 1/(2‖x‖)`. -/
theorem exists_frequency_splitting {η : ℝ → ℝ} (hη : IsProfile η) (N : ℕ) :
    ∃ (Aη : ℕ → ℝ) (B : ℝ), ∀ (A : ℕ → ℝ) (a : V → ℂ), ContDiff ℝ ∞ a → HasCompactSupport a →
      IsSymbolZero N A a → ∀ x : V, x ≠ 0 → ∃ L H : V → ℂ, a = L + H ∧
        (Continuous L ∧ HasCompactSupport L ∧ (∀ᵐ w : V, ‖L w‖ ≤ A 0 * (1 + B)) ∧
          ∀ w : V, ‖x‖⁻¹ < ‖w‖ → L w = 0) ∧
        ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ IsSymbolZero N (mulConst A Aη) H ∧
          ∀ w : V, ‖w‖ < 2 * (1 / (4 * ‖x‖)) → H w = 0 := by
  obtain ⟨Aη, hAη⟩ := exists_isSymbolZero_profileLow (V := V) hη N
  obtain ⟨B, -, hB⟩ := exists_bound hη
  refine ⟨Aη, B, fun A a ha hac hsym x hx ↦ ?_⟩
  have : Nontrivial V := nontrivial_of_ne x 0 hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨φ, hφdef⟩ : ∃ φ : V → ℝ, φ = fun w ↦ η (‖x‖ * ‖w‖) := ⟨_, rfl⟩
  have hφsym : IsSymbolZero N Aη φ := hφdef ▸ hAη ‖x‖ hx0
  have hφsmooth : ContDiff ℝ ∞ φ := hφdef ▸ contDiff_profile_mul_norm hη hx0
  refine ⟨fun w ↦ a w * ((1 - φ w : ℝ) : ℂ), fun w ↦ a w * ((φ w : ℝ) : ℂ), ?_,
    ⟨?_, hac.mul_right, ?_, fun w hw ↦ ?_⟩, ha.mul (Complex.ofRealCLM.contDiff.comp hφsmooth),
    hac.mul_right, hsym.mul hφsym.ofReal, fun w hw ↦ ?_⟩
  · funext w
    rw [Pi.add_apply]
    push_cast
    ring
  · fun_prop
  · filter_upwards [Measure.ae_ne volume (0 : V)] with w hw
    have hA0 : ‖a w‖ ≤ A 0 := by
      simpa only [pow_zero, one_mul, norm_iteratedFDerivWithin_zero] using
        hsym.bound 0 (Nat.zero_le _) w hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 - φ w| ≤ 1 + B :=
      (abs_sub _ _).trans (by rw [abs_one, hφdef]; exact add_le_add_right (hB _) 1)
    exact mul_le_mul hA0 h1 (abs_nonneg _) ((norm_nonneg _).trans hA0)
  · have h1 : φ w = 1 := by
      rw [hφdef]; exact hη.eq_one _ ((inv_le_iff_one_le_mul₀' hx0).1 hw.le)
    simp only [h1, sub_self, Complex.ofReal_zero, mul_zero]
  · have h1 : φ w = 0 := by
      rw [hφdef]; exact hη.eq_zero _ (by field_simp at hw; linarith)
    simp only [h1, Complex.ofReal_zero, mul_zero]

/-- **Low frequencies.** If `‖L‖ ≤ C` almost everywhere and `L = 0` for `‖w‖ > 1/‖x‖`, then
`‖x‖^d ‖𝓕⁻ L (x)‖ ≤ C |B(0,1)|`. -/
theorem pow_mul_norm_fourierInv_le_of_low {L : V → E} {x : V} (hx : x ≠ 0) {C : ℝ}
    (hL : ∀ᵐ w, ‖L w‖ ≤ C) (hL0 : ∀ w : V, ‖x‖⁻¹ < ‖w‖ → L w = 0) :
    ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ L x‖ ≤ C * volume.real (ball (0 : V) 1) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := (FourierL2.norm_fourierInv_le L x).trans <| integral_le_of_closedBall
    (fun _ ↦ norm_nonneg _) (hL.mono fun w hw _ ↦ hw) fun w hw ↦ by rw [hL0 w hw, norm_zero]
  rw [Measure.addHaar_real_closedBall volume (0 : V) (inv_nonneg.mpr hx0.le)] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [inv_pow]
  field_simp

/-- **High frequencies.** If `H` is smooth with compact support, `H = 0` for `‖w‖ < 1/(2‖x‖)` and
`‖w‖^{d+1} ‖D^N H(w)‖ ≤ K` for `w ≠ 0`, then `‖x‖^N ‖𝓕⁻ H (x)‖ ≤ 4 σ K ‖x‖`, `σ = |S^{d−1}|`. -/
theorem pow_mul_norm_fourierInv_le_of_high {H : V → E} {x : V} (hx : x ≠ 0) {K : ℝ} {N : ℕ}
    (hH : ContDiff ℝ ∞ H) (hHs : HasCompactSupport H)
    (hK : ∀ w : V, w ≠ 0 → ‖w‖ ^ (Module.finrank ℝ V + 1) * ‖iteratedFDeriv ℝ N H w‖ ≤ K)
    (hH0 : ∀ w : V, ‖w‖ < 2 * (1 / (4 * ‖x‖)) → H w = 0) :
    ‖x‖ ^ N * ‖𝓕⁻ H x‖ ≤ 4 * (volume : Measure V).toSphere.real univ * K * ‖x‖ := by
  have : Nontrivial V := nontrivial_of_ne x 0 hx
  have hs : 0 < 1 / (4 * ‖x‖) := by have := norm_pos_iff.mpr hx; positivity
  have hint (j : ℕ) : Integrable (iteratedFDeriv ℝ j H) :=
    (hH.continuous_iteratedFDeriv (natCast_le_infty j)).integrable_of_hasCompactSupport
      (hHs.iteratedFDeriv j)
  refine ((FourierDecayTopOrder.pow_mul_norm_fourierInv_le' (hH.of_le (natCast_le_infty N))
    (fun j _ ↦ hint j) x).trans (integral_norm_le_of_decay (hint N) hs
      (fun w hw ↦ hK w (norm_pos_iff.mp (hs.trans hw))) fun w hw ↦
        iteratedFDeriv_eq_zero_of_ball hs (fun v hv ↦ hH0 v ?_) N)).trans_eq ?_
  · have := norm_le_norm_add_norm_sub' v w
    linarith [mem_ball_iff_norm.mp hv]
  · rw [one_div, inv_inv]
    ring

/-- **Kernel bound.** For a profile `η` and symbol constants `A` there is `C = C(d, A, η)` such that
every smooth compactly supported symbol `a` of order `0` (up to order `d+1`, constants `A`) has
`‖x‖^d ‖𝓕⁻ a (x)‖ ≤ C` for all `x ≠ 0`. -/
theorem exists_norm_fourierInv_le {η : ℝ → ℝ} (hη : IsProfile η) (A : ℕ → ℝ) :
    ∃ C : ℝ, ∀ a : V → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
      IsSymbolZero (Module.finrank ℝ V + 1) A a →
      ∀ x : V, x ≠ 0 → ‖x‖ ^ Module.finrank ℝ V * ‖𝓕⁻ a x‖ ≤ C := by
  obtain ⟨Aη, B, hsplit⟩ := exists_frequency_splitting (V := V) hη (Module.finrank ℝ V + 1)
  refine ⟨A 0 * (1 + B) * volume.real (ball (0 : V) 1) +
    4 * (volume : Measure V).toSphere.real univ * mulConst A Aη (Module.finrank ℝ V + 1),
    fun a ha hac hsym x hx ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨L, H, rfl, ⟨hLc, hLs, hLbound, hLsupp⟩, hHsmooth, hHs, hHsym, hHvanish⟩ :=
    hsplit A a ha hac hsym x hx
  have hlow := pow_mul_norm_fourierInv_le_of_low hx hLbound hLsupp
  have hhigh := pow_mul_norm_fourierInv_le_of_high hx hHsmooth hHs
    (fun w hw ↦ hHsym.norm_iteratedFDeriv_le le_rfl hw) hHvanish
  rw [pow_succ, mul_right_comm] at hhigh
  rw [fourierInv_add (hLc.integrable_of_hasCompactSupport hLs)
    (hHsmooth.continuous.integrable_of_hasCompactSupport hHs), Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add hlow (le_of_mul_le_mul_right hhigh hx0)

/-- The symbol constants of `w ↦ ⟪y,w⟫ · H(w)` of order `1`: `Σ_i C(N,i) M_{N−i}`. -/
def gradConst (M : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * M (N - i)

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- Derivative bounds for the linear functional `w ↦ ⟪y, w⟫` (as a complex-valued map):
`‖w‖^i ‖D^i ⟪y,·⟫ (w)‖ ≤ ‖y‖ ‖w‖` for every `i`. -/
theorem pow_mul_norm_iteratedFDeriv_inner_le (y w : V) (i : ℕ) :
    ‖w‖ ^ i * ‖iteratedFDeriv ℝ i
      (fun v : V ↦ ((inner ℝ y v : ℝ) : ℂ)) w‖ ≤ ‖y‖ * ‖w‖ := by
  set T : V →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ y)
  have hT (v) : ‖T v‖ ≤ ‖y‖ * ‖v‖ := by simpa [T] using abs_real_inner_le_norm y v
  change ‖w‖ ^ i * ‖iteratedFDeriv ℝ i T w‖ ≤ _
  rcases i with _ | _ | n
  · simpa using hT w
  · rw [pow_one, norm_iteratedFDeriv_one, T.fderiv, mul_comm]
    exact mul_le_mul_of_nonneg_right (T.opNorm_le_bound (norm_nonneg _) hT) (norm_nonneg _)
  · rw [iteratedFDeriv_clm_add_two T n w, norm_zero, mul_zero]
    positivity

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- If `H` is a smooth symbol of order `0` with constants `M`, then `⟪y,·⟫ H` is a symbol of order
`1`: `‖w‖^N ‖D^N(⟪y,·⟫ H)(w)‖ ≤ gradConst M N ‖y‖ ‖w‖`. -/
theorem pow_mul_norm_iteratedFDeriv_inner_mul_le {N : ℕ} {M : ℕ → ℝ} {H : V → ℂ}
    (hH : ContDiff ℝ ∞ H) (hM : IsSymbolZero N M H) (y : V) {w : V} (hw : w ≠ 0) :
    ‖w‖ ^ N * ‖iteratedFDeriv ℝ N (fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * H v) w‖ ≤
      gradConst M N * ‖y‖ * ‖w‖ := by
  have hy : ContDiff ℝ ∞ (fun v : V ↦ ((inner ℝ y v : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id)
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le hy hH w (natCast_le_infty N)) (by positivity)).trans ?_
  rw [gradConst, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h := mul_le_mul (pow_mul_norm_iteratedFDeriv_inner_le y w i)
    (hM.norm_iteratedFDeriv_le (Nat.sub_le N i) hw) (by positivity) (by positivity)
  rw [← pow_mul_pow_sub ‖w‖ (Finset.mem_range_succ_iff.mp hi)]
  refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (N.choose i))).trans_eq (by ring))

/-- For continuous `f` with compact support, `∂_y (𝓕⁻ f) = 𝓕⁻ (2πi ⟪y,·⟫ f)`. -/
theorem fderiv_fourierInv_apply {f : V → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (x y : V) : fderiv ℝ (𝓕⁻ f) x y =
      (2 * π * Complex.I) • 𝓕⁻ (fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * f v) x := by
  have hf' : Continuous fun v ↦ f (-v) := hf.comp continuous_neg
  have hc' : HasCompactSupport fun v ↦ f (-v) := hc.comp_homeomorph (Homeomorph.neg V)
  rw [Real.fourierInv_eq_fourier_comp_neg, Real.fderiv_fourier
    (hf'.integrable_of_hasCompactSupport hc')
    (by simpa only [pow_one] using integrable_pow_mul_norm_of_hasCompactSupport hf' hc' 1),
    Real.fourier_continuousLinearMap_apply (integrable_fourierSMulRight' hf' hc'),
    Real.fourierInv_eq_fourier_comp_neg, ← Pi.smul_apply, ← fourier_const_smul']
  refine congrFun (congrArg _ (funext fun v ↦ ?_)) x
  rw [VectorFourier.fourierSMulRight_apply, innerSL_apply_apply, real_inner_comm]
  simp

/-- **Gradient kernel bound.** For a profile `η` and symbol constants `A` there is
`C = C(d, A, η)` such that every smooth compactly supported symbol `a` of order `0` (up to order
`d+2`, constants `A`) has `‖x‖^{d+1} ‖∇(𝓕⁻ a)(x)‖ ≤ C` for all `x ≠ 0`. -/
theorem exists_norm_fderiv_fourierInv_le {η : ℝ → ℝ} (hη : IsProfile η) (A : ℕ → ℝ) :
    ∃ C : ℝ, ∀ a : V → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
      IsSymbolZero (Module.finrank ℝ V + 2) A a →
      ∀ x : V, x ≠ 0 → ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖fderiv ℝ (𝓕⁻ a) x‖ ≤ C := by
  obtain ⟨Aη, B, hsplit⟩ := exists_frequency_splitting (V := V) hη (Module.finrank ℝ V + 2)
  refine ⟨2 * π * (A 0 * (1 + B) * volume.real (ball (0 : V) 1) +
    4 * (volume : Measure V).toSphere.real univ *
      gradConst (mulConst A Aη) (Module.finrank ℝ V + 2)),
    fun a ha hac hsym x hx ↦ ?_⟩
  have : Nontrivial V := nontrivial_of_ne x 0 hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨L, H, rfl, ⟨hLc, hLs, hLbound, hLsupp⟩, hHsmooth, hHs, hHsym, hHzero⟩ :=
    hsplit A a ha hac hsym x hx
  have hyc (y : V) : Continuous fun v : V ↦ ((inner ℝ y v : ℝ) : ℂ) := by fun_prop
  have hdir (y : V) (hy : ‖y‖ = 1) : ‖x‖ ^ (Module.finrank ℝ V + 1) *
      ‖𝓕⁻ (fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * (L + H) v) x‖ ≤
        A 0 * (1 + B) * volume.real (ball (0 : V) 1) + 4 * (volume : Measure V).toSphere.real univ *
          gradConst (mulConst A Aη) (Module.finrank ℝ V + 2) := by
    have hlow := pow_mul_norm_fourierInv_le_of_low (C := ‖x‖⁻¹ * (A 0 * (1 + B))) hx
      (L := fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * L v) (hLbound.mono fun w hw ↦ ?_)
      fun w hw ↦ by rw [hLsupp w hw, mul_zero]
    · have hhigh := pow_mul_norm_fourierInv_le_of_high hx (N := Module.finrank ℝ V + 2)
        (H := fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * H v)
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id)).mul hHsmooth)
        (hHs.mul_left (f := fun v ↦ ((inner ℝ y v : ℝ) : ℂ))) (fun w hw ↦ by
          have h := pow_mul_norm_iteratedFDeriv_inner_mul_le hHsmooth hHsym y hw
          rw [hy, mul_one, pow_succ, mul_right_comm] at h
          exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hw))
        fun w hw ↦ by rw [hHzero w hw, mul_zero]
      have hiL : Integrable fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * L v :=
        ((hyc y).mul hLc).integrable_of_hasCompactSupport hLs.mul_left
      have hiH : Integrable fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * H v :=
        ((hyc y).mul hHsmooth.continuous).integrable_of_hasCompactSupport hHs.mul_left
      have hsum : (fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * (L + H) v) =
          (fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * L v) + fun v ↦ ((inner ℝ y v : ℝ) : ℂ) * H v :=
        funext fun v ↦ mul_add _ _ _
      rw [hsum, fourierInv_add hiL hiH, Pi.add_apply]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
      rw [mul_add]
      rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hx0, mul_right_comm, ← pow_succ] at hlow
      rw [pow_succ, mul_right_comm] at hhigh
      exact add_le_add hlow (le_of_mul_le_mul_right hhigh hx0)
    · rcases le_or_gt ‖w‖ ‖x‖⁻¹ with h | h
      · rw [norm_mul, Complex.norm_real]
        exact mul_le_mul ((norm_inner_le_norm y w).trans (by rwa [hy, one_mul])) hw (norm_nonneg _)
          (by positivity)
      · rw [hLsupp w h, mul_zero, norm_zero]
        exact mul_nonneg (by positivity) ((norm_nonneg _).trans hw)
  obtain ⟨y₀, hy₀⟩ := exists_norm_eq V zero_le_one
  have hC := (show (0 : ℝ) ≤ _ by positivity).trans (hdir y₀ hy₀)
  rw [← le_div_iff₀' (by positivity)]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun y hy ↦ ?_
  rw [fderiv_fourierInv_apply ha.continuous hac, norm_smul, le_div_iff₀' (by positivity),
    mul_left_comm]
  have h2π : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [h2π]
  gcongr
  exact hdir y hy

/-- **Calderón–Zygmund bounds in quotient form.** The inverse Fourier transforms of the smooth
compactly supported symbols `a` of order `0` with constants `A` on `ℝⁿ` are differentiable and
satisfy `‖𝓕⁻ a (x)‖ ≤ C / ‖x‖ⁿ` and `‖∇(𝓕⁻ a)(x)‖ ≤ C / ‖x‖ⁿ⁺¹` with one constant `C`. -/
theorem exists_differentiable_and_norm_le_div {n : ℕ} {η : ℝ → ℝ} (hη : IsProfile η)
    (A : ℕ → ℝ) : ∃ C : ℝ, ∀ a : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ a →
      HasCompactSupport a → IsSymbolZero (n + 2) A a → Differentiable ℝ (𝓕⁻ a) ∧
        ∀ x, x ≠ 0 → ‖𝓕⁻ a x‖ ≤ C / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ a) x‖ ≤ C / ‖x‖ ^ (n + 1) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_fourierInv_le (V := EuclideanSpace ℝ (Fin n)) hη A
  obtain ⟨C₂, hC₂⟩ := exists_norm_fderiv_fourierInv_le (V := EuclideanSpace ℝ (Fin n)) hη A
  simp only [finrank_euclideanSpace_fin] at hC₁ hC₂
  refine ⟨max C₁ C₂, fun a ha hs hA ↦
    ⟨differentiable_fourierInv_of_hasCompactSupport ha.continuous hs, fun x hx ↦ ?_⟩⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [le_div_iff₀' (by positivity), le_div_iff₀' (by positivity)]
  exact ⟨(hC₁ a ha hs (hA.of_le (by omega)) x hx).trans (le_max_left _ _),
    (hC₂ a ha hs hA x hx).trans (le_max_right _ _)⟩

end SymbolZeroKernel

end
