import PDEResLib.Toolkit.HarmonicAnalysis.FractionalLaplacian.Basic
import PDEResLib.Toolkit.HarmonicAnalysis.FractionalLaplacian.ExtensionKernel
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The extension problem for the fractional Laplacian

For `0 < s < 1` the extension `U(x, z) = ∫ P_z(y) f(x − y) dy` solves the degenerate elliptic
equation `∂_z (z^{1−2s} ∂_z U) + z^{1−2s} Δ_x U = 0` in the upper half-space, and the fractional
Laplacian is its weighted normal derivative:
`−z^{1−2s} ∂_z U(x, z) → c_s (−Δ)ˢ f(x)` as `z → 0`, `c_s = 2^{1−2s} Γ(1 − s) / Γ(s)`.

The functions are `f = 𝓕⁻g` with `g` integrable; the normal derivative also needs `‖ξ‖^{2s} g`
integrable, which is the condition under which `(−Δ)ˢ f` is given by its Fourier multiplier.

## Main results

* `hasDerivAt_fourierInv_extensionProfile`: the derivative in `z` on the Fourier side.
* `hasDerivAt_fracExtension`: `∂_z U`.
* `laplacian_fourierInv`: the Laplacian of `𝓕⁻h` for `h` and `‖ξ‖² h` integrable.
* `fracExtension_equation`: the degenerate elliptic equation.
* `tendsto_rpow_mul_deriv_fracExtension`: the weighted normal derivative.
-/

open MeasureTheory FourierTransform Module Set Filter Topology
open scoped RealInnerProductSpace Real Laplacian

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {s z : ℝ} {g : E → F}

/-! ### Bounds of the multipliers -/

/-- `r^{2s} Φ_{s'}(r) ≤ 1 + 8 · 2^{s'}` for `0 ≤ s ≤ 1`, `s' > 0` and `r ≥ 0`. -/
theorem rpow_mul_extensionProfile_le (hs : 0 ≤ s) (hs1 : s ≤ 1) {s' r : ℝ} (hs' : 0 < s')
    (hr : 0 ≤ r) : r ^ (2 * s) * extensionProfile s' r ≤ 1 + 8 * 2 ^ s' := by
  have h0 := extensionProfile_nonneg hs' r
  have h1 := extensionProfile_le_one hs' r
  have h2 := sq_mul_extensionProfile_le hs' hr
  have h3 : (0 : ℝ) < 8 * 2 ^ s' := by positivity
  rcases le_total r 1 with hr1 | hr1
  · have h4 : r ^ (2 * s) ≤ 1 := Real.rpow_le_one hr hr1 (by positivity)
    nlinarith [Real.rpow_nonneg hr (2 * s)]
  · have h4 : r ^ (2 * s) ≤ r ^ 2 := by
      rw [← Real.rpow_natCast r 2]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by push_cast; linarith)
    nlinarith

/-- The multiplier `(2π ‖ξ‖)^{2s} Φ_{s'}(2π ‖ξ‖ z)` is bounded for `z > 0`. -/
theorem rpow_mul_extensionProfile_mul_le (hs : 0 ≤ s) (hs1 : s ≤ 1) {s' r : ℝ} (hs' : 0 < s')
    (hr : 0 ≤ r) (hz : 0 < z) :
    r ^ (2 * s) * extensionProfile s' (r * z) ≤ (z ^ (2 * s))⁻¹ * (1 + 8 * 2 ^ s') := by
  have h := rpow_mul_extensionProfile_le hs hs1 hs' (mul_nonneg hr hz.le)
  rw [Real.mul_rpow hr hz.le] at h
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Measurability of the multiplier `(2π ‖ξ‖)^{a} Φ_{s'}(2π ‖ξ‖ z)`. -/
theorem measurable_rpow_mul_extensionProfile (a : ℝ) {s' : ℝ} (hs' : 0 < s') (z : ℝ) :
    Measurable fun ξ : E ↦ (2 * π * ‖ξ‖) ^ a * extensionProfile s' (2 * π * ‖ξ‖ * z) :=
  (by fun_prop : Measurable fun ξ : E ↦ (2 * π * ‖ξ‖) ^ a).mul
    ((continuous_extensionProfile hs').measurable.comp (by fun_prop))

/-- `(2π ‖ξ‖)^{2s} Φ_{s'}(2π ‖ξ‖ z) g` is integrable for `g` integrable and `z > 0`. -/
theorem integrable_rpow_mul_extensionProfile_smul (hs : 0 ≤ s) (hs1 : s ≤ 1) {s' : ℝ}
    (hs' : 0 < s') (hz : 0 < z) (hg : Integrable g) :
    Integrable fun ξ ↦ ((2 * π * ‖ξ‖) ^ (2 * s) * extensionProfile s' (2 * π * ‖ξ‖ * z)) • g ξ :=
  (hg.norm.const_mul ((z ^ (2 * s))⁻¹ * (1 + 8 * 2 ^ s'))).mono'
    ((measurable_rpow_mul_extensionProfile _ hs' z).aestronglyMeasurable.smul
      hg.aestronglyMeasurable) (.of_forall fun ξ ↦ by
      rw [norm_smul,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (extensionProfile_nonneg hs' _))]
      exact mul_le_mul_of_nonneg_right
        (rpow_mul_extensionProfile_mul_le hs hs1 hs' (by positivity) hz) (norm_nonneg _))

/-- `Φ_s(2π ‖ξ‖ z) g` is integrable for `g` integrable. -/
theorem integrable_extensionProfile_smul (hs : 0 < s) (z : ℝ) (hg : Integrable g) :
    Integrable fun ξ ↦ extensionProfile s (2 * π * ‖ξ‖ * z) • g ξ :=
  hg.norm.mono' (((continuous_extensionProfile hs).comp
    (by fun_prop : Continuous fun ξ : E ↦ 2 * π * ‖ξ‖ * z)).aestronglyMeasurable.smul
      hg.aestronglyMeasurable) (.of_forall fun ξ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (extensionProfile_nonneg hs _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (extensionProfile_le_one hs _))

/-! ### The derivative in `z` -/

/-- The derivative of `z ↦ Φ_s(r z)` for `r ≥ 0` and `z > 0`. -/
theorem hasDerivAt_extensionProfile_mul (hs : 0 < s) (hs1 : s < 1) {r : ℝ} (hr : 0 ≤ r)
    (hz : 0 < z) : HasDerivAt (fun z ↦ extensionProfile s (r * z))
      (-(extensionConst s * z ^ (2 * s - 1)) * (r ^ (2 * s) * extensionProfile (1 - s) (r * z)))
      z := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [Real.zero_rpow (by positivity)]
    simpa using hasDerivAt_const z (extensionProfile s 0)
  · have h := (hasDerivAt_extensionProfile hs hs1 (mul_pos hr hz)).comp z
      ((hasDerivAt_id z).const_mul r)
    have e : r ^ (2 * s) = r ^ (2 * s - 1) * r := by
      rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    refine h.congr_deriv ?_
    rw [Real.mul_rpow hr.le hz.le, e]
    ring

/-- **The derivative in `z` on the Fourier side**: if `Φ_s(2π ‖ξ‖ z) h` and
`(2π ‖ξ‖)^{2s} Φ_{1−s}(2π ‖ξ‖ z) h` are integrable for all `z > 0`, then
`∂_z 𝓕⁻(Φ_s(2π ‖ξ‖ z) h) = −c_s z^{2s−1} 𝓕⁻((2π ‖ξ‖)^{2s} Φ_{1−s}(2π ‖ξ‖ z) h)`. -/
theorem hasDerivAt_fourierInv_extensionProfile (hs : 0 < s) (hs1 : s < 1) {h : E → F}
    (hh : ∀ z > 0, Integrable fun ξ ↦ extensionProfile s (2 * π * ‖ξ‖ * z) • h ξ)
    (hh' : ∀ z > 0, Integrable fun ξ ↦
      ((2 * π * ‖ξ‖) ^ (2 * s) * extensionProfile (1 - s) (2 * π * ‖ξ‖ * z)) • h ξ)
    (hz : 0 < z) (x : E) :
    HasDerivAt (fun z ↦ 𝓕⁻ (fun ξ ↦ extensionProfile s (2 * π * ‖ξ‖ * z) • h ξ) x)
      (-(extensionConst s * z ^ (2 * s - 1)) • 𝓕⁻ (fun ξ ↦ ((2 * π * ‖ξ‖) ^ (2 * s) *
        extensionProfile (1 - s) (2 * π * ‖ξ‖ * z)) • h ξ) x) z := by
  have hs1' : 0 < 1 - s := sub_pos.2 hs1
  have hc := extensionConst_pos hs hs1
  have hchar : ∀ {k : E → F}, Integrable k → Integrable fun ξ ↦ 𝐞 ⟪ξ, x⟫ • k ξ := fun hk ↦ by
    simpa using (Real.fourierIntegral_convergent_iff (-x)).2 hk
  -- a bound of the power of `z` near `z`
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ t ∈ Icc (z / 2) (2 * z), t ^ (2 * s - 1) ≤ B := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (2 * s - 1)) (Icc (z / 2) (2 * z)) := fun t ht ↦
      (Real.continuousAt_rpow_const t _ (.inl ((half_pos hz).trans_le ht.1).ne')).continuousWithinAt
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont
    exact ⟨B, fun t ht ↦ hB (mem_image_of_mem _ ht)⟩
  have hH : Integrable fun ξ ↦ (extensionConst s * B) * ‖((2 * π * ‖ξ‖) ^ (2 * s) *
      extensionProfile (1 - s) (2 * π * ‖ξ‖ * (z / 2))) • h ξ‖ :=
    (hh' (z / 2) (half_pos hz)).norm.const_mul _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
    (x₀ := z) (s := Ioo (z / 2) (2 * z))
    (F := fun z ξ ↦ 𝐞 ⟪ξ, x⟫ • (extensionProfile s (2 * π * ‖ξ‖ * z) • h ξ))
    (F' := fun z ξ ↦ 𝐞 ⟪ξ, x⟫ • ((-(extensionConst s * z ^ (2 * s - 1)) *
      ((2 * π * ‖ξ‖) ^ (2 * s) * extensionProfile (1 - s) (2 * π * ‖ξ‖ * z))) • h ξ))
    (Ioo_mem_nhds (half_lt_self hz) (by linarith))
    (eventually_of_mem (Ioi_mem_nhds hz) fun t ht ↦ (hchar (hh t ht)).aestronglyMeasurable)
    (hchar (hh z hz)) ?_ (.of_forall fun ξ t ht ↦ ?_) hH (.of_forall fun ξ t ht ↦ ?_)
  · have h2 := key.2
    simp only [Real.fourierInv_eq]
    refine h2.congr_deriv ?_
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only
    rw [mul_smul, smul_comm]
  · have h1 := (hh' z hz).smul (-(extensionConst s * z ^ (2 * s - 1)))
    refine (hchar (h1.congr (.of_forall fun ξ ↦ ?_))).aestronglyMeasurable
    simp only [Pi.smul_apply, smul_smul]
  · have ht0 : 0 < t := (half_pos hz).trans ht.1
    have hp := extensionProfile_nonneg hs1'
    have hr : 0 ≤ 2 * π * ‖ξ‖ := by positivity
    have h1 : extensionProfile (1 - s) (2 * π * ‖ξ‖ * t) ≤
        extensionProfile (1 - s) (2 * π * ‖ξ‖ * (z / 2)) := by
      refine extensionProfile_anti hs1' ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ht.1.le hr
    have h2 := hB t (Ioo_subset_Icc_self ht)
    have h3 : 0 ≤ t ^ (2 * s - 1) := by positivity
    have h4 := hp (2 * π * ‖ξ‖ * t)
    rw [Circle.norm_smul, norm_smul, norm_smul, norm_mul, norm_neg,
      Real.norm_of_nonneg (mul_nonneg hc.le h3),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr _) (hp _)),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr _) (hp _)),
      ← mul_assoc (extensionConst s * B) (_ * _) ‖h ξ‖]
    refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h2 hc.le)
      (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr _))
      (mul_nonneg (Real.rpow_nonneg hr _) h4)
      (mul_nonneg hc.le (h3.trans h2))) (norm_nonneg (h ξ))
  · have ht0 : 0 < t := (half_pos hz).trans ht.1
    have h1 := (hasDerivAt_extensionProfile_mul hs hs1 (r := 2 * π * ‖ξ‖) (by positivity) ht0)
    have h2 := h1.smul_const (h ξ)
    exact HasDerivAt.fun_const_smul (𝐞 ⟪ξ, x⟫) h2

variable [CompleteSpace F]

/-- **The derivative of the extension in `z`**, for `f = 𝓕⁻g`, `g` integrable. -/
theorem hasDerivAt_fracExtension (hs : 0 < s) (hs1 : s < 1) (hg : Integrable g) (hz : 0 < z)
    (x : E) : HasDerivAt (fracExtension s (𝓕⁻ g) x) (-(extensionConst s * z ^ (2 * s - 1)) •
      𝓕⁻ (fun ξ ↦ ((2 * π * ‖ξ‖) ^ (2 * s) * extensionProfile (1 - s) (2 * π * ‖ξ‖ * z)) • g ξ) x)
      z :=
  (hasDerivAt_fourierInv_extensionProfile hs hs1
    (fun z _ ↦ integrable_extensionProfile_smul hs z hg)
    (fun _ ht ↦ integrable_rpow_mul_extensionProfile_smul hs.le hs1.le (sub_pos.2 hs1) ht hg)
    hz x).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hz) fun _ ht ↦
      fracExtension_fourierInv hs ht hg x)

/-- **The weighted derivative**: `z^{1−2s} ∂_z U = −c_s 𝓕⁻((2π ‖ξ‖)^{2s} Φ_{1−s}(2π ‖ξ‖ z) g)`. -/
theorem rpow_mul_deriv_fracExtension (hs : 0 < s) (hs1 : s < 1) (hg : Integrable g) (hz : 0 < z)
    (x : E) : z ^ (1 - 2 * s) • deriv (fracExtension s (𝓕⁻ g) x) z = -(extensionConst s •
      𝓕⁻ (fun ξ ↦ ((2 * π * ‖ξ‖) ^ (2 * s) * extensionProfile (1 - s) (2 * π * ‖ξ‖ * z)) •
        g ξ) x) := by
  have h : z ^ (1 - 2 * s) * z ^ (2 * s - 1) = 1 := by
    rw [← Real.rpow_add hz, show 1 - 2 * s + (2 * s - 1) = 0 by ring, Real.rpow_zero]
  rw [(hasDerivAt_fracExtension hs hs1 hg hz x).deriv, smul_smul, ← neg_smul]
  congr 1
  linear_combination -extensionConst s * h

/-- **The weighted normal derivative is the fractional Laplacian**: for `f = 𝓕⁻g` with `g` and
`‖ξ‖^{2s} g` integrable, `z^{1−2s} ∂_z U(x, z) → −c_s (−Δ)ˢ f(x)` as `z → 0`. -/
theorem tendsto_rpow_mul_deriv_fracExtension (hs : 0 < s) (hs1 : s < 1) (hg : Integrable g)
    (hg' : Integrable fun ξ ↦ ‖ξ‖ ^ (2 * s) • g ξ) (x : E) :
    Tendsto (fun z ↦ z ^ (1 - 2 * s) • deriv (fracExtension s (𝓕⁻ g) x) z) (𝓝[>] 0)
      (𝓝 (-(extensionConst s • fracLaplacian s (𝓕⁻ g) x))) := by
  have hs1' : 0 < 1 - s := sub_pos.2 hs1
  have hg'' : Integrable fun ξ ↦ (2 * π * ‖ξ‖) ^ (2 * s) • g ξ := by
    refine (hg'.smul ((2 * π) ^ (2 * s))).congr (.of_forall fun ξ ↦ ?_)
    simp only [Pi.smul_apply, smul_smul]
    rw [Real.mul_rpow (by positivity) (norm_nonneg ξ)]
  have hlim : Tendsto (fun z ↦ 𝓕⁻ (fun ξ ↦ ((2 * π * ‖ξ‖) ^ (2 * s) *
      extensionProfile (1 - s) (2 * π * ‖ξ‖ * z)) • g ξ) x) (𝓝[>] 0)
        (𝓝 (fracLaplacian s (𝓕⁻ g) x)) := by
    rw [fracLaplacian_fourierInv hs hs1 hg hg' x]
    simp only [Real.fourierInv_eq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ ↦ ‖(2 * π * ‖ξ‖) ^ (2 * s) • g ξ‖)
      (eventually_of_mem self_mem_nhdsWithin fun z hz ↦ ?_)
      (.of_forall fun z ↦ .of_forall fun ξ ↦ ?_) hg''.norm (.of_forall fun ξ ↦ ?_)
    · have h1 := integrable_rpow_mul_extensionProfile_smul hs.le hs1.le hs1' hz hg
      exact (show Integrable fun ξ ↦ 𝐞 ⟪ξ, x⟫ • _ by
        simpa using (Real.fourierIntegral_convergent_iff (-x)).2 h1).aestronglyMeasurable
    · rw [Circle.norm_smul, mul_comm, mul_smul, norm_smul,
        Real.norm_of_nonneg (extensionProfile_nonneg hs1' _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (extensionProfile_le_one hs1' _)
    · have h1 : Tendsto (fun z ↦ extensionProfile (1 - s) (2 * π * ‖ξ‖ * z)) (𝓝[>] 0) (𝓝 1) := by
        have := ((continuous_extensionProfile hs1').comp
          (by fun_prop : Continuous fun z : ℝ ↦ 2 * π * ‖ξ‖ * z)).tendsto 0
        simp only [Function.comp_def, mul_zero, extensionProfile_zero hs1'] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using ((h1.const_mul ((2 * π * ‖ξ‖) ^ (2 * s))).smul_const (g ξ)).const_smul (𝐞 ⟪ξ, x⟫)
  exact (hlim.const_smul (extensionConst s)).neg.congr' (eventually_of_mem self_mem_nhdsWithin
    fun z hz ↦ (rpow_mul_deriv_fracExtension hs hs1 hg hz x).symm)

/-! ### The equation -/

/-- **The second derivative in `z`**:
`∂_z (z^{1−2s} ∂_z U) = z^{1−2s} 𝓕⁻((2π ‖ξ‖)² Φ_s(2π ‖ξ‖ z) g)`. -/
theorem hasDerivAt_rpow_mul_deriv_fracExtension (hs : 0 < s) (hs1 : s < 1) (hg : Integrable g)
    (hz : 0 < z) (x : E) :
    HasDerivAt (fun z ↦ z ^ (1 - 2 * s) • deriv (fracExtension s (𝓕⁻ g) x) z)
      (z ^ (1 - 2 * s) • 𝓕⁻ (fun ξ ↦ ((2 * π * ‖ξ‖) ^ 2 *
        extensionProfile s (2 * π * ‖ξ‖ * z)) • g ξ) x) z := by
  have hs1' : 0 < 1 - s := sub_pos.2 hs1
  have e1 : ∀ (z : ℝ) (ξ : E), extensionProfile (1 - s) (2 * π * ‖ξ‖ * z) •
      ((2 * π * ‖ξ‖) ^ (2 * s) • g ξ) =
        ((2 * π * ‖ξ‖) ^ (2 * s) * extensionProfile (1 - s) (2 * π * ‖ξ‖ * z)) • g ξ := fun z ξ ↦ by
    rw [smul_smul, mul_comm]
  have e2 : ∀ (z : ℝ) (ξ : E), ((2 * π * ‖ξ‖) ^ (2 * (1 - s)) *
      extensionProfile (1 - (1 - s)) (2 * π * ‖ξ‖ * z)) • ((2 * π * ‖ξ‖) ^ (2 * s) • g ξ) =
        ((2 * π * ‖ξ‖) ^ 2 * extensionProfile s (2 * π * ‖ξ‖ * z)) • g ξ := fun z ξ ↦ by
    have h : (2 * π * ‖ξ‖) ^ (2 * (1 - s)) * (2 * π * ‖ξ‖) ^ (2 * s) = (2 * π * ‖ξ‖) ^ 2 := by
      rw [← Real.rpow_add_of_nonneg (by positivity) (by positivity) (by positivity),
        show 2 * (1 - s) + 2 * s = (2 : ℕ) by push_cast; ring, Real.rpow_natCast]
    rw [smul_smul, sub_sub_cancel, ← h]
    congr 1
    ring
  have h := hasDerivAt_fourierInv_extensionProfile hs1' (sub_lt_self 1 hs)
    (h := fun ξ ↦ (2 * π * ‖ξ‖) ^ (2 * s) • g ξ) (fun z hz ↦ by
      simp only [e1]
      exact integrable_rpow_mul_extensionProfile_smul hs.le hs1.le hs1' hz hg) (fun z hz ↦ by
      simp only [e2]
      have := integrable_rpow_mul_extensionProfile_smul zero_le_one le_rfl hs hz hg
      simpa only [mul_one, Real.rpow_two] using this) hz x
  simp only [e1, e2] at h
  have h2 := (h.const_smul (extensionConst s)).neg
  refine (h2.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hz) fun t ht ↦
    rpow_mul_deriv_fracExtension hs hs1 hg ht x)).congr_deriv ?_
  rw [smul_smul, ← neg_smul]
  congr 1
  rw [show 2 * (1 - s) - 1 = 1 - 2 * s by ring]
  linear_combination z ^ (1 - 2 * s) * extensionConst_mul hs hs1

omit [CompleteSpace F] in
/-- **The Laplacian on the Fourier side**: `Δ 𝓕⁻h = −𝓕⁻((2π ‖ξ‖)² h)` for `h` and `‖ξ‖² h`
integrable; moreover `𝓕⁻h` is `C²`. -/
theorem laplacian_fourierInv {h : E → F} (hh : Integrable h)
    (hh' : Integrable fun ξ ↦ ‖ξ‖ ^ 2 * ‖h ξ‖) (x : E) :
    ContDiff ℝ 2 (𝓕⁻ h) ∧ Δ (𝓕⁻ h) x = -𝓕⁻ (fun ξ ↦ (2 * π * ‖ξ‖) ^ 2 • h ξ) x := by
  set k : E → F := fun ξ ↦ h (-ξ) with hk
  have hk1 : Integrable k := hh.comp_neg
  have hk2 : Integrable fun ξ ↦ ‖ξ‖ ^ 2 * ‖k ξ‖ := by simpa using hh'.comp_neg
  have hn : ∀ n : ℕ, n ≤ (2 : ℕ∞) → Integrable fun ξ ↦ ‖ξ‖ ^ n * ‖k ξ‖ := fun n hn ↦ by
    have hn : n ≤ 2 := by exact_mod_cast hn
    refine (hk1.norm.add hk2).mono' (by fun_prop) (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
    have h1 : ‖ξ‖ ^ n ≤ 1 + ‖ξ‖ ^ 2 := by
      rcases le_total ‖ξ‖ 1 with h | h
      · linarith [pow_le_one₀ (n := n) (norm_nonneg ξ) h, sq_nonneg ‖ξ‖]
      · linarith [pow_le_pow_right₀ h hn]
    linarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (k ξ))]
  have e : 𝓕⁻ h = 𝓕 k := Real.fourierInv_eq_fourier_comp_neg h
  refine ⟨e ▸ Real.contDiff_fourier hn, ?_⟩
  have hd := Real.iteratedFDeriv_fourier hn hk1.aestronglyMeasurable le_rfl (n := 2)
  set G : E → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) F :=
    fun v ↦ VectorFourier.fourierPowSMulRight (innerSL ℝ) k v 2 with hG
  have hGi : Integrable G := VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ)
    (hn 2 le_rfl) hk1.aestronglyMeasurable
  set b := stdOrthonormalBasis ℝ E with hb
  have hGv : ∀ v : E, ∑ i, G v ![b i, b i] = -((2 * π * ‖v‖) ^ 2 • k v) := fun v ↦ by
    have h1 : ∀ i, G v ![b i, b i] = -((2 * π) ^ 2 * ⟪v, b i⟫ ^ 2) • k v := fun i ↦ by
      simp only [hG, VectorFourier.fourierPowSMulRight_apply, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show innerSL ℝ v (b i) = ⟪v, b i⟫ from rfl]
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul]
      congr 1
      push_cast
      linear_combination (4 * π ^ 2 * (⟪v, b i⟫ : ℂ) ^ 2) * Complex.I_sq
    simp only [h1]
    rw [← Finset.sum_smul, ← neg_smul, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_pow]
    have h2 : ∑ i, ⟪v, b i⟫ ^ 2 = ‖v‖ ^ 2 := by simpa using b.sum_sq_norm_inner_left v
    rw [h2, mul_pow, mul_pow]
  have hint : ∀ i, Integrable fun v ↦ G v ![b i, b i] := fun i ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) F ![b i, b i]).integrable_comp hGi
  have e2 : 𝓕⁻ (fun ξ ↦ (2 * π * ‖ξ‖) ^ 2 • h ξ) = 𝓕 fun ξ ↦ (2 * π * ‖ξ‖) ^ 2 • k ξ := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    simp only [norm_neg, hk]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, e2, e]
  simp only [hd]
  calc ∑ i, 𝓕 G x ![b i, b i] = ∑ i, 𝓕 (fun v ↦ G v ![b i, b i]) x :=
        Finset.sum_congr rfl fun i _ ↦ Real.fourier_continuousMultilinearMap_apply hGi
    _ = 𝓕 (fun v ↦ ∑ i, G v ![b i, b i]) x := by
        simp only [Real.fourier_eq, Finset.smul_sum]
        exact (integral_finsetSum _ fun i _ ↦
          (Real.fourierIntegral_convergent_iff x).2 (hint i)).symm
    _ = _ := by
        simp only [hGv, Real.fourier_eq, smul_neg, integral_neg]

/-- **The degenerate elliptic equation of the extension**:
`∂_z (z^{1−2s} ∂_z U) + z^{1−2s} Δ_x U = 0` for `z > 0`. -/
theorem fracExtension_equation (hs : 0 < s) (hs1 : s < 1) (hg : Integrable g) (hz : 0 < z)
    (x : E) : deriv (fun z ↦ z ^ (1 - 2 * s) • deriv (fracExtension s (𝓕⁻ g) x) z) z +
      z ^ (1 - 2 * s) • Δ (fun x ↦ fracExtension s (𝓕⁻ g) x z) x = 0 := by
  have e : (fun x ↦ fracExtension s (𝓕⁻ g) x z) =
      𝓕⁻ (fun ξ ↦ extensionProfile s (2 * π * ‖ξ‖ * z) • g ξ) :=
    funext fun x ↦ fracExtension_fourierInv hs hz hg x
  have h1 := integrable_rpow_mul_extensionProfile_smul zero_le_one le_rfl hs hz hg
  have h2 : Integrable fun ξ ↦ ‖ξ‖ ^ 2 * ‖extensionProfile s (2 * π * ‖ξ‖ * z) • g ξ‖ := by
    refine (h1.norm.const_mul ((2 * π) ^ 2)⁻¹).congr (.of_forall fun ξ ↦ ?_)
    simp only [mul_one, Real.rpow_two]
    rw [mul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  rw [(hasDerivAt_rpow_mul_deriv_fracExtension hs hs1 hg hz x).deriv, e,
    (laplacian_fourierInv (integrable_extensionProfile_smul hs z hg) h2 x).2, smul_neg]
  simp only [smul_smul]
  exact add_neg_cancel _

end PDEResLib
