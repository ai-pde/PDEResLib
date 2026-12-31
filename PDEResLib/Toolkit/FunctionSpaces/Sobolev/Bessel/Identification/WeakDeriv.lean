import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.Tempered
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Weak derivatives on the whole space: distributions and the Fourier side

For functions on the whole space `E` (Lebesgue measure, `Ω = ⊤`), the weak derivatives
`PDEResLib.HasWeakLineDeriv` of `Sobolev/Basic/Defs.lean` are compared with the derivatives of
tempered distributions, and, for `L²` functions with values in a complex Hilbert space `F`, with
the Fourier transform (Mathlib's convention `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`).

## Main results

* `HasWeakLineDeriv.integral_fderiv_smul_eq_neg_of_integrable`: the weak derivative identity
  `∫ (∂_v φ) • f = -∫ φ • g` extends from test functions to all smooth `φ` (real or complex valued)
  with `φ • f`, `φ • g` and `(∂_v φ) • f` integrable (cutoff at infinity and dominated
  convergence); `HasWeakLineDeriv.integral_fderiv_smul_eq_neg_of_memLp` is the version for
  `f, g ∈ Lᵖ` and `φ, ∂_v φ ∈ L^q` (Hölder), and `HasWeakLineDeriv.integral_lineDerivOp_smul_eq_neg`
  the version for Schwartz functions `φ`.
* `hasWeakLineDeriv_iff_lineDerivOp_toTemperedDistribution`,
  `hasWeakLineDeriv_coeFn_iff_lineDerivOp`: for `f, g ∈ Lᵖ`, `1 ≤ p`, `g` is a weak derivative
  of `f` along `v` iff `∂_v f = g` as tempered distributions.
* `lineDerivOp_toTemperedDistribution_eq_iff_fourier`, `hasWeakLineDeriv_iff_fourier`,
  `hasWeakLineDeriv_coeFn_iff_fourier`: **first derivatives on the Fourier side**: for
  `f, g ∈ L²(E; F)`, `g` is a weak derivative of `f` along `v` iff `𝓕g(ξ) = 2πi⟪ξ, v⟫ 𝓕f(ξ)` for
  a.e. `ξ`.
* `exists_hasWeakLineDeriv_of_memLp_fourier`: conversely, if `ξ ↦ 2πi⟪ξ, v⟫ 𝓕f(ξ)` is in `L²`,
  then `f` has a weak derivative along `v` in `L²`.
* `HasWeakLineDeriv.lintegral_enorm_sq_eq`: the `L²` norm of a weak derivative,
  `∫ ‖∂_v f‖² = ∫ (2π⟪ξ, v⟫)² ‖𝓕f(ξ)‖² dξ`; `lintegral_enorm_fourier_sq` is Plancherel in the
  same form.

## Implementation notes

* Complex test functions are reduced to real ones through their real and imaginary parts, using
  the weak derivatives of `f` and of `I • f`.
* The comparison of `L²` functions with multiplication operators on tempered distributions
  (`ae_eq_smul_of_smulLeftCLM_toTemperedDistribution_eq`,
  `smulLeftCLM_toTemperedDistribution_eq_of_ae_eq`) holds for all `Lᵖ` and is proved in
  `Sobolev/Basic/Distribution/Tempered.lean`.
-/

open MeasureTheory TopologicalSpace Filter TemperedDistribution FourierTransform
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### Weak derivatives tested against smooth integrable functions -/

section Integrable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f g : E → F} {v : E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth compactly supported `χ : E → [0, 1]` which is `1` near every point of the open unit
ball. -/
private theorem exists_cutoff : ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x, ‖x‖ < 1 → χ =ᶠ[𝓝 x] fun _ ↦ 1 := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x ↦ ⟨b.nonneg, b.le_one⟩, fun x hx ↦ ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
  exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)

omit [CompleteSpace F] [BorelSpace E] in
/-- A function with a weak derivative on the whole space is a.e. strongly measurable. -/
theorem HasWeakLineDeriv.aestronglyMeasurable (h : HasWeakLineDeriv μ ⊤ f v g) :
    AEStronglyMeasurable f μ := by
  simpa using h.1.aestronglyMeasurable

omit [CompleteSpace F] [BorelSpace E] in
/-- A weak derivative on the whole space is a.e. strongly measurable. -/
theorem HasWeakLineDeriv.aestronglyMeasurable_deriv (h : HasWeakLineDeriv μ ⊤ f v g) :
    AEStronglyMeasurable g μ := by
  simpa using h.2.1.aestronglyMeasurable

omit [CompleteSpace F] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The weak derivative identity on the whole space, for compactly supported smooth `φ`. -/
theorem HasWeakLineDeriv.integral_fderiv_smul_eq_neg_of_hasCompactSupport
    (h : HasWeakLineDeriv μ ⊤ f v g) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ φ x v • f x ∂μ = -∫ x, φ x • g x ∂μ := by
  simpa using (hasWeakLineDeriv_iff.1 h).2.2 φ hφ hφc (by simp)

omit [CompleteSpace F] in
/-- The real case of `HasWeakLineDeriv.integral_fderiv_smul_eq_neg_of_integrable`. -/
private theorem integral_fderiv_smul_eq_neg_of_integrable_real
    (h : HasWeakLineDeriv μ ⊤ f v g) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφf : Integrable (fun x ↦ φ x • f x) μ) (hφg : Integrable (fun x ↦ φ x • g x) μ)
    (hDφf : Integrable (fun x ↦ fderiv ℝ φ x v • f x) μ) :
    ∫ x, fderiv ℝ φ x v • f x ∂μ = -∫ x, φ x • g x ∂μ := by
  obtain ⟨χ, hχ, hχc, hχ01, hχ1⟩ := exists_cutoff (E := E)
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖fderiv ℝ χ x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hχ.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
      (hχc.fderiv (𝕜 := ℝ)).norm
    exact ⟨C, fun x ↦ hC ⟨x, rfl⟩⟩
  set R : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹ with hR
  have hR0 : ∀ m, 0 < R m := fun m ↦ by positivity
  have hR1 : ∀ m, R m ≤ 1 := fun m ↦ inv_le_one_of_one_le₀ (by simp)
  set ψ : ℕ → E → ℝ := fun m x ↦ χ (R m • x) * φ x with hψ
  have hψd : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m ↦
    (hχ.comp (contDiff_const_smul (R m))).mul hφ
  have hψc : ∀ m, HasCompactSupport (ψ m) := fun m ↦ (hχc.comp_smul (hR0 m).ne').mul_right
  -- the derivative of `ψ m`
  have hfd : ∀ m x, fderiv ℝ (ψ m) x v =
      χ (R m • x) * fderiv ℝ φ x v + φ x * (R m * fderiv ℝ χ (R m • x) v) := by
    intro m x
    have h1 : HasFDerivAt (fun y ↦ χ (R m • y))
        ((fderiv ℝ χ (R m • x)).comp (R m • ContinuousLinearMap.id ℝ E)) x :=
      (hχ.differentiable (by simp) _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (R m))
    have h2 := h1.mul (hφ.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ ((fun y ↦ χ (R m • y)) * φ) x v = _
    rw [h2.fderiv]
    simp [smul_eq_mul]
  -- eventually `ψ m = φ` near a given point
  have hev : ∀ x, ∀ᶠ m : ℕ in atTop, ψ m =ᶠ[𝓝 x] φ := by
    intro x
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with m hm
    have hlt : ‖R m • x‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (hR0 m).le, hR, inv_mul_lt_iff₀ (by positivity),
        mul_one]
      calc ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _
        _ ≤ m := by exact_mod_cast hm
        _ < m + 1 := lt_add_one _
    have := (hχ1 _ hlt).comp_tendsto ((continuous_const_smul (R m)).tendsto x)
    filter_upwards [this] with y hy
    simp only [Function.comp_apply] at hy
    simp [hψ, hy]
  have hfm := h.aestronglyMeasurable
  have hgm := h.aestronglyMeasurable_deriv
  -- the identity for the cut-off functions
  have hid : ∀ m, ∫ x, fderiv ℝ (ψ m) x v • f x ∂μ = -∫ x, ψ m x • g x ∂μ := fun m ↦
    h.integral_fderiv_smul_eq_neg_of_hasCompactSupport (hψd m) (hψc m)
  -- convergence of the right-hand sides
  have hRlim : Tendsto (fun m ↦ ∫ x, ψ m x • g x ∂μ) atTop (𝓝 (∫ x, φ x • g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x • g x‖)
      (fun m ↦ (hψd m).continuous.aestronglyMeasurable.smul hgm) hφg.norm
      (fun m ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [norm_smul, norm_smul, hψ, norm_mul]
      gcongr
      rw [Real.norm_of_nonneg (hχ01 _).1]
      calc χ (R m • x) * ‖φ x‖ ≤ 1 * ‖φ x‖ := by gcongr; exact (hχ01 _).2
        _ = ‖φ x‖ := one_mul _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x] with m hm
      rw [hm.eq_of_nhds]
  -- convergence of the left-hand sides
  have hLlim : Tendsto (fun m ↦ ∫ x, fderiv ℝ (ψ m) x v • f x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ φ x v • f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖fderiv ℝ φ x v • f x‖ + C * ‖v‖ * ‖φ x • f x‖)
      (fun m ↦ (((hψd m).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.smul hfm)
      (hDφf.norm.add (hφf.norm.const_mul _)) (fun m ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · have hc1 : |χ (R m • x)| ≤ 1 := by
        rw [abs_of_nonneg (hχ01 _).1]; exact (hχ01 _).2
      have hc2 : |R m * fderiv ℝ χ (R m • x) v| ≤ C * ‖v‖ := by
        rw [abs_mul, abs_of_pos (hR0 m)]
        calc R m * |fderiv ℝ χ (R m • x) v| ≤ 1 * (C * ‖v‖) := by
              gcongr
              · exact hR1 m
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg v))
          _ = C * ‖v‖ := one_mul _
      rw [hfd, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc |χ (R m • x) * fderiv ℝ φ x v + φ x * (R m * fderiv ℝ χ (R m • x) v)| * ‖f x‖
          ≤ (|χ (R m • x)| * |fderiv ℝ φ x v| + |φ x| * |R m * fderiv ℝ χ (R m • x) v|) *
              ‖f x‖ := by
            gcongr
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (1 * |fderiv ℝ φ x v| + |φ x| * (C * ‖v‖)) * ‖f x‖ := by gcongr
        _ = |fderiv ℝ φ x v| * ‖f x‖ + C * ‖v‖ * (|φ x| * ‖f x‖) := by ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x] with m hm
      rw [hm.fderiv_eq]
  refine tendsto_nhds_unique hLlim ?_
  simp only [hid]
  exact hRlim.neg

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- `z • y` equals `RCLike.re z • y + RCLike.im z • (RCLike.I : 𝕜) • y`. -/
private theorem rclike_smul_eq (z : 𝕜) (y : F) :
    z • y = RCLike.re z • y + RCLike.im z • (RCLike.I : 𝕜) • y := by
  conv_lhs => rw [← RCLike.re_add_im z]
  rw [add_smul, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜),
    RCLike.real_smul_eq_coe_smul (K := 𝕜) (RCLike.im z)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- If `φ` is differentiable, then `fderiv ℝ (fun y ↦ RCLike.re (φ y)) x v` equals the real part
of `fderiv ℝ φ x v`. -/
private theorem fderiv_re_apply {φ : E → 𝕜} (hφ : Differentiable ℝ φ) (x : E) :
    fderiv ℝ (fun y ↦ RCLike.re (φ y)) x v = RCLike.re (fderiv ℝ φ x v) := by
  rw [show (fun y ↦ RCLike.re (φ y)) = RCLike.reCLM ∘ φ from rfl,
    (RCLike.reCLM.hasFDerivAt.comp x (hφ x).hasFDerivAt).fderiv]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- If `φ` is differentiable, then `fderiv ℝ (fun y ↦ RCLike.im (φ y)) x v` equals `RCLike.im
(fderiv ℝ φ x v)`. -/
private theorem fderiv_im_apply {φ : E → 𝕜} (hφ : Differentiable ℝ φ) (x : E) :
    fderiv ℝ (fun y ↦ RCLike.im (φ y)) x v = RCLike.im (fderiv ℝ φ x v) := by
  rw [show (fun y ↦ RCLike.im (φ y)) = RCLike.imCLM ∘ φ from rfl,
    (RCLike.imCLM.hasFDerivAt.comp x (hφ x).hasFDerivAt).fderiv]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]
  [IsScalarTower ℝ 𝕜 F] in
/-- The norm of `RCLike.re z • y` is bounded above by the norm of `z • y`. -/
private theorem norm_re_smul_le (z : 𝕜) (y : F) : ‖RCLike.re z • y‖ ≤ ‖z • y‖ := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs]
  gcongr
  exact RCLike.abs_re_le_norm z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]
  [IsScalarTower ℝ 𝕜 F] in
/-- The norm of `RCLike.im z • (RCLike.I : 𝕜) • y` is bounded above by the norm of `z • y`. -/
private theorem norm_im_smul_I_smul_le (z : 𝕜) (y : F) :
    ‖RCLike.im z • (RCLike.I : 𝕜) • y‖ ≤ ‖z • y‖ := by
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, ← mul_assoc]
  gcongr
  calc |RCLike.im z| * ‖(RCLike.I : 𝕜)‖ ≤ ‖z‖ * 1 := by
        gcongr
        · exact RCLike.abs_im_le_norm z
        · rw [RCLike.norm_I]; split_ifs <;> norm_num
    _ = ‖z‖ := mul_one _

omit [CompleteSpace F] in
/-- **Weak derivatives tested against smooth integrable functions**: if `g` is a weak derivative
of `f` along `v` on the whole space, then `∫ (∂_v φ) • f = -∫ φ • g` for every smooth `φ : E → 𝕜`
(`𝕜 = ℝ` or `ℂ`) such that `φ • f`, `φ • g` and `(∂_v φ) • f` are integrable. -/
theorem HasWeakLineDeriv.integral_fderiv_smul_eq_neg_of_integrable
    (h : HasWeakLineDeriv μ ⊤ f v g) {φ : E → 𝕜} (hφ : ContDiff ℝ ∞ φ)
    (hφf : Integrable (fun x ↦ φ x • f x) μ) (hφg : Integrable (fun x ↦ φ x • g x) μ)
    (hDφf : Integrable (fun x ↦ fderiv ℝ φ x v • f x) μ) :
    ∫ x, fderiv ℝ φ x v • f x ∂μ = -∫ x, φ x • g x ∂μ := by
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hre : ContDiff ℝ ∞ (fun x ↦ RCLike.re (φ x)) := by
    simpa [Function.comp_def] using RCLike.reCLM.contDiff.comp hφ
  have him : ContDiff ℝ ∞ (fun x ↦ RCLike.im (φ x)) := by
    simpa [Function.comp_def] using RCLike.imCLM.contDiff.comp hφ
  have hfm := h.aestronglyMeasurable
  have hgm := h.aestronglyMeasurable_deriv
  have hI : HasWeakLineDeriv μ ⊤ ((RCLike.I : 𝕜) • f) v ((RCLike.I : 𝕜) • g) := h.const_smul _
  have hcre : Continuous fun x ↦ RCLike.re (fderiv ℝ φ x v) :=
    RCLike.continuous_re.comp ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcim : Continuous fun x ↦ RCLike.im (fderiv ℝ φ x v) :=
    RCLike.continuous_im.comp ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  -- integrability of the real and imaginary parts
  have i1 : Integrable (fun x ↦ RCLike.re (φ x) • f x) μ :=
    hφf.mono (hre.continuous.aestronglyMeasurable.smul hfm)
      (ae_of_all _ fun x ↦ norm_re_smul_le _ _)
  have i2 : Integrable (fun x ↦ RCLike.re (φ x) • g x) μ :=
    hφg.mono (hre.continuous.aestronglyMeasurable.smul hgm)
      (ae_of_all _ fun x ↦ norm_re_smul_le _ _)
  have i3 : Integrable (fun x ↦ RCLike.re (fderiv ℝ φ x v) • f x) μ :=
    hDφf.mono (hcre.aestronglyMeasurable.smul hfm) (ae_of_all _ fun x ↦ norm_re_smul_le _ _)
  have i4 : Integrable (fun x ↦ RCLike.im (φ x) • (RCLike.I : 𝕜) • f x) μ :=
    hφf.mono (him.continuous.aestronglyMeasurable.smul (hfm.const_smul _))
      (ae_of_all _ fun x ↦ norm_im_smul_I_smul_le _ _)
  have i5 : Integrable (fun x ↦ RCLike.im (φ x) • (RCLike.I : 𝕜) • g x) μ :=
    hφg.mono (him.continuous.aestronglyMeasurable.smul (hgm.const_smul _))
      (ae_of_all _ fun x ↦ norm_im_smul_I_smul_le _ _)
  have i6 : Integrable (fun x ↦ RCLike.im (fderiv ℝ φ x v) • (RCLike.I : 𝕜) • f x) μ :=
    hDφf.mono (hcim.aestronglyMeasurable.smul (hfm.const_smul _))
      (ae_of_all _ fun x ↦ norm_im_smul_I_smul_le _ _)
  have Ir := integral_fderiv_smul_eq_neg_of_integrable_real h hre i1 i2
    (by simpa only [fderiv_re_apply hφ1] using i3)
  have Ii := integral_fderiv_smul_eq_neg_of_integrable_real hI him i4 i5
    (by simpa only [fderiv_im_apply hφ1, Pi.smul_apply] using i6)
  simp only [fderiv_re_apply hφ1, fderiv_im_apply hφ1, Pi.smul_apply] at Ir Ii
  simp_rw [rclike_smul_eq (fderiv ℝ φ _ v), rclike_smul_eq (φ _)]
  rw [integral_add i3 i6, integral_add i2 i5, Ir, Ii, neg_add]

omit [CompleteSpace F] in
/-- **Weak derivatives tested against smooth `L^q` functions**: if `g` is a weak derivative of `f`
along `v` on the whole space with `f, g ∈ Lᵖ`, then `∫ (∂_v φ) • f = -∫ φ • g` for every smooth
`φ : E → 𝕜` with `φ, ∂_v φ ∈ L^q`, `1/p + 1/q = 1`. -/
theorem HasWeakLineDeriv.integral_fderiv_smul_eq_neg_of_memLp {p q : ℝ≥0∞}
    [q.HolderTriple p 1] (h : HasWeakLineDeriv μ ⊤ f v g) (hf : MemLp f p μ) (hg : MemLp g p μ)
    {φ : E → 𝕜} (hφ : ContDiff ℝ ∞ φ) (hφq : MemLp φ q μ)
    (hDφ : MemLp (fun x ↦ fderiv ℝ φ x v) q μ) :
    ∫ x, fderiv ℝ φ x v • f x ∂μ = -∫ x, φ x • g x ∂μ :=
  h.integral_fderiv_smul_eq_neg_of_integrable hφ (memLp_one_iff_integrable.1 (hφq.smul hf))
    (memLp_one_iff_integrable.1 (hφq.smul hg)) (memLp_one_iff_integrable.1 (hDφ.smul hf))

omit [CompleteSpace F] in
/-- **Weak derivatives tested against Schwartz functions**: if `g` is a weak derivative of `f`
along `v` on the whole space with `f, g ∈ Lᵖ`, `1 ≤ p`, then `∫ (∂_v φ) • f = -∫ φ • g` for every
Schwartz function `φ`. -/
theorem HasWeakLineDeriv.integral_lineDerivOp_smul_eq_neg [μ.HasTemperateGrowth] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (h : HasWeakLineDeriv μ ⊤ f v g) (hf : MemLp f p μ) (hg : MemLp g p μ)
    (φ : 𝓢(E, 𝕜)) : ∫ x, (∂_{v} φ) x • f x ∂μ = -∫ x, φ x • g x ∂μ := by
  have e : (fun x ↦ fderiv ℝ φ x v) = ⇑(∂_{v} φ : 𝓢(E, 𝕜)) :=
    funext fun x ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv v φ x).symm
  have hq : p.conjExponent ≠ 0 :=
    (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le p.conjExponent p)).ne'
  have hD : MemLp (fun x ↦ fderiv ℝ φ x v) p.conjExponent μ := by
    rw [e]; exact SchwartzMap.memLp (∂_{v} φ) p.conjExponent hq μ
  simp_rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact h.integral_fderiv_smul_eq_neg_of_memLp (q := p.conjExponent) hf hg (φ.smooth ⊤)
    (φ.memLp _ hq μ) hD

end Integrable

/-! ### Weak derivatives as derivatives of tempered distributions -/

section Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.HasTemperateGrowth]
  [IsLocallyFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f g : E → F} {v : E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A compactly supported smooth real function, as a complex Schwartz function. -/
private def ofRealSchwartz {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    𝓢(E, ℂ) :=
  (hφc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `φ` is smooth and `φ` has compact support, then `ofRealSchwartz hφ hφc x` equals `(φ x :
ℂ)`. -/
private theorem ofRealSchwartz_apply {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (x : E) : ofRealSchwartz hφ hφc x = (φ x : ℂ) :=
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `φ` is smooth and `φ` has compact support, then `(∂_{v} (ofRealSchwartz hφ hφc)) x` equals
`(fderiv ℝ φ x v : ℂ)`. -/
private theorem lineDerivOp_ofRealSchwartz_apply {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (x : E) :
    (∂_{v} (ofRealSchwartz hφ hφc)) x = (fderiv ℝ φ x v : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x
    (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℂ ↦ L v) h

/-- **Weak derivatives are distributional derivatives**: for `f, g ∈ Lᵖ(E; F)`, `1 ≤ p`, `g` is a
weak derivative of `f` along `v` on the whole space iff `∂_v f = g` as tempered distributions. -/
theorem hasWeakLineDeriv_iff_lineDerivOp_toTemperedDistribution (hf : MemLp f p μ)
    (hg : MemLp g p μ) :
    HasWeakLineDeriv μ ⊤ f v g ↔ ∂_{v} (hf.toLp f : 𝓢'(E, F)) = (hg.toLp g : 𝓢'(E, F)) := by
  constructor
  · intro h
    ext φ
    rw [lineDerivOp_apply_apply, toTemperedDistribution_toLp_apply hf,
      toTemperedDistribution_toLp_apply hg]
    simp only [neg_apply, neg_smul, integral_neg]
    rw [h.integral_lineDerivOp_smul_eq_neg hf hg, neg_neg]
  · intro H
    refine hasWeakLineDeriv_iff.2 ⟨(hf.locallyIntegrable Fact.out).locallyIntegrableOn _,
      (hg.locallyIntegrable Fact.out).locallyIntegrableOn _, fun φ hφ hφc _ ↦ ?_⟩
    have h1 := congrArg (fun T : 𝓢'(E, F) ↦ T (ofRealSchwartz hφ hφc)) H
    simp only [lineDerivOp_apply_apply, toTemperedDistribution_toLp_apply hf,
      toTemperedDistribution_toLp_apply hg] at h1
    simp only [neg_apply, neg_smul, integral_neg, lineDerivOp_ofRealSchwartz_apply,
      ofRealSchwartz_apply, Complex.coe_smul] at h1
    simp only [Opens.coe_top, Measure.restrict_univ]
    rw [← h1, neg_neg]

/-- The `Lp`-class version of `hasWeakLineDeriv_iff_lineDerivOp_toTemperedDistribution`. -/
theorem hasWeakLineDeriv_coeFn_iff_lineDerivOp {f g : Lp F p μ} :
    HasWeakLineDeriv μ ⊤ f v g ↔ ∂_{v} (f : 𝓢'(E, F)) = (g : 𝓢'(E, F)) := by
  simpa only [Lp.toLp_coeFn] using
    PDEResLib.hasWeakLineDeriv_iff_lineDerivOp_toTemperedDistribution (v := v) (Lp.memLp f)
      (Lp.memLp g)

end Distribution

/-! ### First derivatives on the Fourier side -/

section Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {v : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Fourier symbol `2πi⟪ξ, v⟫` of `∂_v` has temperate growth. -/
theorem hasTemperateGrowth_fourierSymbol (v : E) :
    (fun ξ : E ↦ (2 * π * Complex.I * ⟪ξ, v⟫ : ℂ)).HasTemperateGrowth := by
  fun_prop

/-- `𝓕(∂_v f) = 2πi⟪ξ, v⟫ 𝓕f` for an `L²` function `f`, as tempered distributions. -/
theorem fourier_lineDerivOp_toTemperedDistribution (f : Lp F 2 (volume : Measure E)) (v : E) :
    𝓕 (∂_{v} (f : 𝓢'(E, F))) =
      smulLeftCLM F (fun ξ : E ↦ (2 * π * Complex.I * ⟪ξ, v⟫ : ℂ))
        ((𝓕 f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
  rw [fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
    ← smul_apply, ← smulLeftCLM_smul (by fun_prop)]
  congr 2

/-- **First derivatives on the Fourier side**: for `f, g ∈ L²(E; F)`, `∂_v f = g` as tempered
distributions iff `𝓕g(ξ) = 2πi⟪ξ, v⟫ 𝓕f(ξ)` for a.e. `ξ`. -/
theorem lineDerivOp_toTemperedDistribution_eq_iff_fourier {f g : Lp F 2 (volume : Measure E)} :
    ∂_{v} (f : 𝓢'(E, F)) = (g : 𝓢'(E, F)) ↔
      ⇑(𝓕 g : Lp F 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ (2 * π * Complex.I * ⟪ξ, v⟫ : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
  constructor
  · intro H
    refine ae_eq_smul_of_smulLeftCLM_toTemperedDistribution_eq
      (hasTemperateGrowth_fourierSymbol v) ?_
    rw [← fourier_lineDerivOp_toTemperedDistribution, H, Lp.fourier_toTemperedDistribution_eq]
  · intro H
    have h1 := smulLeftCLM_toTemperedDistribution_eq_of_ae_eq
      (hasTemperateGrowth_fourierSymbol v) H
    rw [← fourier_lineDerivOp_toTemperedDistribution,
      ← Lp.fourier_toTemperedDistribution_eq] at h1
    simpa using congrArg 𝓕⁻ h1

/-- **First derivatives on the Fourier side**: for `f, g ∈ L²(E; F)`, `g` is a weak derivative of
`f` along `v` on the whole space iff `𝓕g(ξ) = 2πi⟪ξ, v⟫ 𝓕f(ξ)` for a.e. `ξ`. -/
theorem hasWeakLineDeriv_iff_fourier {f g : E → F} (hf : MemLp f 2) (hg : MemLp g 2) :
    HasWeakLineDeriv volume ⊤ f v g ↔
      ⇑(𝓕 (hg.toLp g) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ (2 * π * Complex.I * ⟪ξ, v⟫ : ℂ) •
          (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ := by
  rw [hasWeakLineDeriv_iff_lineDerivOp_toTemperedDistribution hf hg,
    lineDerivOp_toTemperedDistribution_eq_iff_fourier]

/-- The `Lp`-class version of `hasWeakLineDeriv_iff_fourier`. -/
theorem hasWeakLineDeriv_coeFn_iff_fourier {f g : Lp F 2 (volume : Measure E)} :
    HasWeakLineDeriv volume ⊤ f v g ↔
      ⇑(𝓕 g : Lp F 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ (2 * π * Complex.I * ⟪ξ, v⟫ : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
  rw [hasWeakLineDeriv_coeFn_iff_lineDerivOp, lineDerivOp_toTemperedDistribution_eq_iff_fourier]

/-- **Weak derivatives from the Fourier side**: if `ξ ↦ 2πi⟪ξ, v⟫ 𝓕f(ξ)` is in `L²` for
`f ∈ L²(E; F)`, then `f` has a weak derivative `g ∈ L²` along `v`, with
`𝓕g(ξ) = 2πi⟪ξ, v⟫ 𝓕f(ξ)`. -/
theorem exists_hasWeakLineDeriv_of_memLp_fourier {f : E → F} (hf : MemLp f 2)
    (hv : MemLp (fun ξ ↦ (2 * π * Complex.I * ⟪ξ, v⟫ : ℂ) •
      (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ) 2) :
    ∃ g : E → F, ∃ hg : MemLp g 2, HasWeakLineDeriv volume ⊤ f v g ∧
      ⇑(𝓕 (hg.toLp g) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ (2 * π * Complex.I * ⟪ξ, v⟫ : ℂ) •
          (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ := by
  set G : Lp F 2 (volume : Measure E) := 𝓕⁻ (hv.toLp _)
  have hG : (Lp.memLp G).toLp G = G := Lp.toLp_coeFn G (Lp.memLp G)
  have hFG : ⇑(𝓕 ((Lp.memLp G).toLp G) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (2 * π * Complex.I * ⟪ξ, v⟫ : ℂ) •
        (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ := by
    rw [hG, fourier_fourierInv_eq]
    exact hv.coeFn_toLp
  exact ⟨G, Lp.memLp G, (hasWeakLineDeriv_iff_fourier hf (Lp.memLp G)).2 hFG, hFG⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Plancherel**: `∫ ‖f‖² = ∫ ‖𝓕f‖²` for `f ∈ L²(E; F)`. -/
theorem lintegral_enorm_fourier_sq [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] (u : Lp F 2 (volume : Measure E)) :
    ∫⁻ ξ, ‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  rw [lintegral_enorm_sq_eq_enorm_sq, lintegral_enorm_sq_eq_enorm_sq]
  exact congrArg (· ^ 2) ((Lp.fourierTransformₗᵢ E F).eNorm_map u)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `‖2πi t‖² = (2πt)²`. -/
theorem enorm_fourierSymbol_sq (t : ℝ) :
    ‖(2 * π * Complex.I * t : ℂ)‖ₑ ^ 2 = ENNReal.ofReal ((2 * π * t) ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Complex.norm_two, Real.norm_of_nonneg Real.pi_pos.le, mul_one, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

/-- **The `L²` norm of a weak derivative on the Fourier side**: if `g` is a weak derivative of
`f ∈ L²(E; F)` along `v`, then `∫ ‖g‖² = ∫ (2π⟪ξ, v⟫)² ‖𝓕f(ξ)‖² dξ`. -/
theorem HasWeakLineDeriv.lintegral_enorm_sq_eq {f g : E → F}
    (h : HasWeakLineDeriv volume ⊤ f v g) (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((2 * π * ⟪ξ, v⟫) ^ 2) *
      ‖(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  have h1 : ∫⁻ x, ‖g x‖ₑ ^ 2 = ∫⁻ x, ‖hg.toLp g x‖ₑ ^ 2 :=
    lintegral_congr_ae (hg.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
  rw [h1, ← lintegral_enorm_fourier_sq]
  refine lintegral_congr_ae (((hasWeakLineDeriv_iff_fourier hf hg).1 h).mono fun ξ hξ ↦ ?_)
  simp only [hξ, eNorm_smul, mul_pow, enorm_fourierSymbol_sq]

end Fourier

end PDEResLib
