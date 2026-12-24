import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability
import PDEResLib.Toolkit.FunctionSpaces.Besov.Paraproduct.Function

/-!
# Kernel moments: commutators with Lipschitz functions and derivatives of blocks

* `exists_commutator_blockFn_le`, `exists_commutator_lowFn_le` — **commutators with Lipschitz
  functions**: `‖Δ_j(a h) − a Δ_j h‖_{L^r} ≤ C 2^{−j} ‖∇a‖_∞ ‖h‖_{L^r}`. Proof:
  `Δ_j(a h)(x) − a(x) Δ_j h(x) = ∫ K_j(x − y)(a(y) − a(x)) h(y) dy` and
  `|a(y) − a(x)| ≤ ‖∇a‖_∞ |x − y|`, so Young's inequality with the first moment
  `‖|·| K_j‖_{L¹} = 2^{−(j−1)} ‖|·| K_1‖_{L¹}` (kernels are dilates,
  `fourierInv_blockSchwartz_succ`).
* `blockFn_fderiv` — blocks commute with derivatives (differentiation under the integral and
  integration by parts against the Schwartz kernel);
* `exists_fderiv_blockFn_le` — `‖∂_e Δ_j h‖_{L^r} ≤ C 2^j |e| ∑_{i ∈ W j} ‖Δ_i h‖_{L^r}`: write
  `Δ_j = Δ_j Δ̃_j` (`blockFn_sum_window`) and use `‖∂_e K_j‖_{L¹} ≤ C 2^j |e|` (dilation).
-/

open PDEResLib
open MeasureTheory SchwartzMap Filter Topology
open scoped FourierTransform ENNReal Convolution
open LineDeriv

noncomputable section

namespace Besov

/-! ### Auxiliary lemmas: Schwartz kernels, moments, dilations, differentiation -/

namespace MomentsAux

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {r : ℝ≥0∞} [Fact (1 ≤ r)]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A Hölder-conjugate exponent `r' ≥ 1` of `r ≥ 1`. -/
theorem exists_conj (r : ℝ≥0∞) [Fact (1 ≤ r)] : ∃ r' : ℝ≥0∞, 1 ≤ r' ∧ r'⁻¹ + r⁻¹ = 1 := by
  refine ⟨(1 - r⁻¹)⁻¹, ?_, ?_⟩
  · rw [ENNReal.one_le_inv]
    exact tsub_le_self
  · rw [inv_inv]
    exact tsub_add_cancel_of_le (ENNReal.inv_le_one.mpr Fact.out)

/-- Hölder: `y ↦ φ(x − y) f(y)` is integrable if `φ ∈ L^q` for all `q ≥ 1` and `f ∈ L^r`. -/
theorem integrable_comp_sub_mul {𝕜 : Type*} [NormedRing 𝕜] {φ f : V → 𝕜}
    (hφ : ∀ q : ℝ≥0∞, 1 ≤ q → MemLp φ q volume) (hf : MemLp f r volume) (x : V) :
    Integrable (fun y => φ (x - y) * f y) volume := by
  obtain ⟨r', hr'1, hr'⟩ := exists_conj r
  haveI : ENNReal.HolderTriple r' r 1 := ⟨by rw [inv_one, hr']⟩
  have hφx : MemLp (fun y => φ (x - y)) r' volume :=
    (hφ r' hr'1).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  exact memLp_one_iff_integrable.mp (hφx.fun_mul hf)

/-- The same in the form `t ↦ φ(t) f(x − t)`. -/
theorem integrable_mul_comp_sub {𝕜 : Type*} [NormedRing 𝕜] {φ f : V → 𝕜}
    (hφ : ∀ q : ℝ≥0∞, 1 ≤ q → MemLp φ q volume) (hf : MemLp f r volume) (x : V) :
    Integrable (fun t => φ t * f (x - t)) volume := by
  have h := (integrable_comp_sub_mul hφ hf x).comp_sub_left x
  simpa only [sub_sub_cancel] using h

/-- The weight `(1 + |z|)^{−k}`. -/
def weight (k : ℕ) (z : V) : ℝ := ((1 + ‖z‖) ^ k)⁻¹

/-- If `1 ≤ q`, then `(weight (Module.finrank ℝ V + 1) : V → ℝ)` belongs to $L^{q}$ with respect
to `volume`. -/
theorem memLp_weight (q : ℝ≥0∞) (hq : 1 ≤ q) :
    MemLp (weight (Module.finrank ℝ V + 1) : V → ℝ) q volume := by
  set k := Module.finrank ℝ V + 1 with hk
  have hcont : Continuous (weight k : V → ℝ) := by
    unfold weight
    exact (continuous_const.add continuous_norm).pow k |>.inv₀ fun z =>
      pow_ne_zero _ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z)).ne'
  have hmeas := hcont.aestronglyMeasurable (μ := volume)
  have hnn : ∀ z : V, 0 ≤ weight k z := fun z => by unfold weight; positivity
  have hle : ∀ z : V, weight k z ≤ 1 := fun z =>
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg z]))
  by_cases hqt : q = ⊤
  · subst hqt
    exact memLp_top_of_bound hmeas 1 (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hnn z)]; exact hle z)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq1 : 1 ≤ q.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hqt hq
  refine (integrable_norm_rpow_iff hmeas hq0 hqt).mp ?_
  have hint := integrable_one_add_norm (E := V) (μ := volume)
    (r := (k : ℝ) * q.toReal) (by rw [hk]; push_cast; nlinarith)
  refine hint.congr (ae_of_all _ fun z => ?_)
  simp only [weight]
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity), neg_mul]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If `x ∈ Metric.ball x₀ 1`, then `weight k (x - y)` is bounded above by `2 ^ k * weight k (x₀ -
y)`. -/
theorem weight_le (k : ℕ) {x x₀ : V} (y : V) (hx : x ∈ Metric.ball x₀ 1) :
    weight k (x - y) ≤ 2 ^ k * weight k (x₀ - y) := by
  have hd : ‖x₀ - y‖ ≤ 1 + ‖x - y‖ := by
    have : ‖x₀ - x‖ < 1 := by rw [norm_sub_rev]; exact mem_ball_iff_norm.mp hx
    calc ‖x₀ - y‖ = ‖(x₀ - x) + (x - y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x₀ - x‖ + ‖x - y‖ := norm_add_le _ _
      _ ≤ 1 + ‖x - y‖ := by linarith
  have h1 : (1 + ‖x₀ - y‖) ^ k ≤ (1 + ‖x - y‖) ^ k * 2 ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg (x - y)]) k
  unfold weight
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact h1

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Decay of the derivative of a Schwartz function. -/
theorem exists_fderiv_decay (φ : 𝓢(V, ℂ)) (k : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ w : V, ‖fderiv ℝ φ w‖ ≤ S * weight k w := by
  refine ⟨2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)
    (SchwartzMap.fderivCLM ℝ V ℂ φ), mul_nonneg (by positivity) (apply_nonneg _ _), fun w => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl
    (SchwartzMap.fderivCLM ℝ V ℂ φ) w
  rw [norm_iteratedFDeriv_zero, SchwartzMap.fderivCLM_apply] at h
  rw [weight, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- **Differentiation under the integral**: for `φ` Schwartz and `f ∈ L^r`,
`x ↦ ∫ φ(x − y) f(y) dy` has derivative `∫ f(y) Dφ(x₀ − y) dy` at `x₀`. -/
theorem hasFDerivAt_conv (φ : 𝓢(V, ℂ)) {f : V → ℂ} (hf : MemLp f r volume) (x₀ : V) :
    HasFDerivAt (fun x => ∫ y, φ (x - y) * f y) (∫ y, f y • fderiv ℝ φ (x₀ - y)) x₀ := by
  obtain ⟨S, h0, hS⟩ := exists_fderiv_decay φ (Module.finrank ℝ V + 1)
  have hφc : Continuous fun z => fderiv ℝ φ z := (SchwartzMap.fderivCLM ℝ V ℂ φ).continuous
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun x y => φ (x - y) * f y) (F' := fun x y => f y • fderiv ℝ φ (x - y))
    (bound := fun y => 2 ^ (Module.finrank ℝ V + 1) * S *
      (weight (Module.finrank ℝ V + 1) (x₀ - y) * ‖f y‖))
    (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (φ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact integrable_comp_sub_mul (fun q _ => φ.memLp q volume) hf x₀
  · exact hf.aestronglyMeasurable.smul (hφc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine ae_of_all _ fun y x hx => ?_
    rw [norm_smul]
    calc ‖f y‖ * ‖fderiv ℝ φ (x - y)‖
        ≤ ‖f y‖ * (S * weight (Module.finrank ℝ V + 1) (x - y)) := by gcongr; exact hS _
      _ ≤ ‖f y‖ * (S * (2 ^ (Module.finrank ℝ V + 1) *
            weight (Module.finrank ℝ V + 1) (x₀ - y))) := by
          gcongr
          exact weight_le _ y hx
      _ = _ := by ring
  · exact (integrable_comp_sub_mul (fun q hq => memLp_weight q hq) hf.norm x₀).const_mul _
  · refine ae_of_all _ fun y x _ => ?_
    have h1 : HasFDerivAt (fun x => φ (x - y))
        ((fderiv ℝ φ (x - y)).comp (ContinuousLinearMap.id ℝ V)) x :=
      (φ.hasFDerivAt (x - y)).comp x ((hasFDerivAt_id x).sub_const y)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.mul_const (f y)

/-- `φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f` is given pointwise by `fun x => ∫ y, φ (x - y) *
f y`. -/
theorem conv_eq (φ : V → ℂ) (f : V → ℂ) :
    (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) = fun x => ∫ y, φ (x - y) * f y := by
  funext x
  exact YoungConvolution.convolution_mulC_apply volume _ _ x

/-- If `f` belongs to $L^{r}$ with respect to `volume`, then `(φ : V → ℂ)
⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f` is differentiable. -/
theorem differentiable_conv (φ : 𝓢(V, ℂ)) {f : V → ℂ} (hf : MemLp f r volume) :
    Differentiable ℝ ((φ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) := by
  rw [conv_eq]
  exact fun x => (hasFDerivAt_conv φ hf x).differentiableAt

/-- `∂_e (φ ⋆ f) = (∂_e φ) ⋆ f`. -/
theorem fderiv_conv_apply (φ : 𝓢(V, ℂ)) {f : V → ℂ} (hf : MemLp f r volume) (x e : V) :
    fderiv ℝ ((φ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x e =
      (((∂_{e} φ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x := by
  have hD : ∀ q : ℝ≥0∞, 1 ≤ q → MemLp (fun z => ‖fderiv ℝ φ z‖) q volume :=
    fun q _ => ((SchwartzMap.fderivCLM ℝ V ℂ φ).memLp q volume).norm
  have hint : Integrable (fun y => f y • fderiv ℝ φ (x - y)) volume := by
    refine (integrable_comp_sub_mul hD hf.norm x).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact hf.aestronglyMeasurable.smul ((SchwartzMap.fderivCLM ℝ V ℂ φ).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
    · rw [norm_smul, mul_comm]
  rw [conv_eq, (hasFDerivAt_conv φ hf x).fderiv, ContinuousLinearMap.integral_apply hint,
    YoungConvolution.convolution_mulC_apply]
  congr 1
  funext y
  rw [smul_apply, smul_eq_mul, lineDerivOp_apply_eq_fderiv, mul_comm]

/-- **Integration by parts**: `φ ⋆ ∂_e g = (∂_e φ) ⋆ g` for `g ∈ C¹` with `g, ∂_e g ∈ L^r`. -/
theorem conv_fderiv_eq (φ : 𝓢(V, ℂ)) {g : V → ℂ} (e : V) (hg : Differentiable ℝ g)
    (hgr : MemLp g r volume) (hdg : MemLp (fun y => fderiv ℝ g y e) r volume) (x : V) :
    ((φ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (fun y => fderiv ℝ g y e)) x =
      (((∂_{e} φ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x := by
  have hd : ∀ y, HasFDerivAt (fun y => φ (x - y)) (-(fderiv ℝ φ (x - y))) y := fun y => by
    have h1 : HasFDerivAt (fun y => φ (x - y))
        ((fderiv ℝ φ (x - y)).comp (-ContinuousLinearMap.id ℝ V)) y :=
      (φ.hasFDerivAt (x - y)).comp y ((hasFDerivAt_id y).const_sub x)
    rwa [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at h1
  have hfd : ∀ y, fderiv ℝ (fun y => φ (x - y)) y e = -fderiv ℝ φ (x - y) e := fun y => by
    rw [(hd y).fderiv]
    rfl
  have hS : ∀ ψ : 𝓢(V, ℂ), ∀ q : ℝ≥0∞, 1 ≤ q → MemLp (ψ : V → ℂ) q volume :=
    fun ψ q _ => ψ.memLp q volume
  rw [YoungConvolution.convolution_mulC_apply, YoungConvolution.convolution_mulC_apply,
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun y => φ (x - y)) (g := g)]
  · simp only [hfd, neg_mul, integral_neg, neg_neg]
    rfl
  · simp only [hfd, neg_mul]
    exact (integrable_comp_sub_mul (hS (∂_{e} φ)) hgr x).neg
  · exact integrable_comp_sub_mul (hS φ) hdg x
  · exact integrable_comp_sub_mul (hS φ) hgr x
  · exact fun y _ => (hd y).differentiableAt
  · exact fun y _ => hg y

/-- The first moment `∫ |t| |φ(t)| dt`. -/
def moment (φ : V → ℂ) : ℝ≥0∞ := eLpNorm (fun t => ‖t‖ * ‖φ t‖) 1 volume

/-- `moment (φ : V → ℂ)` is finite. -/
theorem moment_ne_top (φ : 𝓢(V, ℂ)) : moment (φ : V → ℂ) ≠ ⊤ :=
  (memLp_one_iff_integrable.mpr (by simpa using φ.integrable_pow_mul volume 1)).eLpNorm_ne_top

/-- **Moments of dilates**: `∫ |t| |K_N(t)| dt = N^{−1} ∫ |t| |K(t)| dt`. -/
theorem moment_scaledKernel (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) :
    moment (FourierSchwartz.scaledKernel m hN : V → ℂ) =
      ENNReal.ofReal N⁻¹ * moment ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) := by
  have hfun : (fun t : V => ‖t‖ * ‖(FourierSchwartz.scaledKernel m hN : V → ℂ) t‖) =
      (N ^ Module.finrank ℝ V * N⁻¹) • YoungConvolution.dilate N
        (fun s : V => ‖s‖ * ‖(𝓕⁻ m : 𝓢(V, ℂ)) s‖) := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, YoungConvolution.dilate,
      FourierSchwartz.scaledKernel_apply, norm_mul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hN, abs_of_pos (pow_pos hN _)]
    field_simp
  have hmeas : AEStronglyMeasurable (fun s : V => ‖s‖ * ‖(𝓕⁻ m : 𝓢(V, ℂ)) s‖) volume :=
    (continuous_norm.mul (𝓕⁻ m : 𝓢(V, ℂ)).continuous.norm).aestronglyMeasurable
  rw [moment, hfun, eLpNorm_const_smul, YoungConvolution.eLpNorm_dilate volume hN hmeas, moment,
    ← mul_assoc]
  congr 1
  rw [div_one, ENNReal.toReal_one, ENNReal.rpow_one, Real.enorm_eq_ofReal (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Derivatives of dilates: `∂_e K_N(t) = N^{d+1} (∂_e K)(N t)`. -/
theorem fderiv_scaledKernel_apply (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) (t e : V) :
    fderiv ℝ (FourierSchwartz.scaledKernel m hN : V → ℂ) t e =
      ((N ^ Module.finrank ℝ V * N : ℝ) : ℂ) *
        fderiv ℝ ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) (N • t) e := by
  set F : 𝓢(V, ℂ) := 𝓕⁻ m with hF
  have hfun : (FourierSchwartz.scaledKernel m hN : V → ℂ) =
      fun t => ((N ^ Module.finrank ℝ V : ℝ) : ℂ) * F (N • t) :=
    funext (FourierSchwartz.scaledKernel_apply m hN)
  have hd := ((F.hasFDerivAt (N • t)).comp t ((hasFDerivAt_id t).const_smul N)).const_mul
    ((N ^ Module.finrank ℝ V : ℝ) : ℂ)
  rw [hfun]
  rw [show (fun t => ((N ^ Module.finrank ℝ V : ℝ) : ℂ) * F (N • t)) =
    fun t => ((N ^ Module.finrank ℝ V : ℝ) : ℂ) * (F ∘ fun t => N • t) t from rfl, hd.fderiv]
  simp [Complex.real_smul]
  ring

/-- **Derivative norms of dilates**: `‖∂_e K_N‖_{L¹} = N ‖∂_e K‖_{L¹}`. -/
theorem eLpNorm_fderiv_scaledKernel (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) (e : V) :
    eLpNorm (fun t => fderiv ℝ (FourierSchwartz.scaledKernel m hN : V → ℂ) t e) 1 volume =
      ENNReal.ofReal N *
        eLpNorm (fun t => fderiv ℝ ((𝓕⁻ m : 𝓢(V, ℂ)) : V → ℂ) t e) 1 volume := by
  set F : 𝓢(V, ℂ) := 𝓕⁻ m with hF
  have hfun : (fun t => ‖fderiv ℝ (FourierSchwartz.scaledKernel m hN : V → ℂ) t e‖) =
      (N ^ Module.finrank ℝ V * N) •
        YoungConvolution.dilate N (fun s : V => ‖fderiv ℝ (F : V → ℂ) s e‖) := by
    funext t
    rw [fderiv_scaledKernel_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    rfl
  have hmeas : AEStronglyMeasurable (fun s : V => ‖fderiv ℝ (F : V → ℂ) s e‖) volume :=
    (∂_{e} F : 𝓢(V, ℂ)).continuous.norm.aestronglyMeasurable
  have hscaled : AEStronglyMeasurable
      (fun t => fderiv ℝ (FourierSchwartz.scaledKernel m hN : V → ℂ) t e) volume :=
    (∂_{e} (FourierSchwartz.scaledKernel m hN) : 𝓢(V, ℂ)).continuous.aestronglyMeasurable
  have hbase : AEStronglyMeasurable (fun t => fderiv ℝ (F : V → ℂ) t e) volume :=
    (∂_{e} F : 𝓢(V, ℂ)).continuous.aestronglyMeasurable
  rw [← eLpNorm_norm _ hscaled, hfun, eLpNorm_const_smul,
    YoungConvolution.eLpNorm_dilate volume hN hmeas, ← mul_assoc, eLpNorm_norm _ hbase]
  congr 1
  rw [div_one, ENNReal.toReal_one, ENNReal.rpow_one, Real.enorm_eq_ofReal (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The $L^1$ seminorm of `fun t => fderiv ℝ F t e` for `volume` is bounded above by `eLpNorm (fun
t => fderiv ℝ F t) 1 volume * ‖e‖ₑ`. -/
theorem eLpNorm_fderiv_apply_le (F : V → ℂ) (e : V) :
    eLpNormWithoutMeasurability (fun t => fderiv ℝ F t e) 1 volume ≤
      eLpNormWithoutMeasurability (fderiv ℝ F) 1 volume * ‖e‖ₑ := by
  rw [mul_comm, ← ofReal_norm]
  exact eLpNormWithoutMeasurability_le_mul_of_ae_le_mul
    (ae_of_all _ fun t => ((fderiv ℝ F t).le_opNorm e).trans_eq (mul_comm _ _))

theorem eLpNorm_fderiv_apply_le_of_aestronglyMeasurable {F : V → ℂ} (e : V)
    (hF : AEStronglyMeasurable (fderiv ℝ F) volume) :
    eLpNorm (fun t => fderiv ℝ F t e) 1 volume ≤ eLpNorm (fderiv ℝ F) 1 volume * ‖e‖ₑ := by
  have he : AEStronglyMeasurable (fun t => fderiv ℝ F t e) volume :=
    hF.apply_continuousLinearMap e
  rw [← eLpNormWithoutMeasurability_eq he, ← eLpNormWithoutMeasurability_eq hF]
  exact eLpNorm_fderiv_apply_le F e

/-- **Commutator estimate** for a Schwartz kernel and a Lipschitz function:
`‖φ ⋆ (a h) − a (φ ⋆ h)‖_{L^r} ≤ (∫ |t| |φ(t)| dt) L ‖h‖_{L^r}`. -/
theorem eLpNorm_commutator_le (φ : 𝓢(V, ℂ)) {a h : V → ℂ} {L : ℝ} (ha : Differentiable ℝ a)
    (ha' : MemLp a ⊤ volume) (hL : ∀ x, ‖fderiv ℝ a x‖ ≤ L) (hh : MemLp h r volume) :
    eLpNorm (fun x => ((φ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (fun y => a y * h y)) x - a x * ((φ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x)
        r volume ≤
      moment (φ : V → ℂ) * ENNReal.ofReal L * eLpNorm h r volume := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set M : V → ℝ := fun t => ‖t‖ * ‖φ t‖ with hM
  set H : V → ℝ := fun y => ‖h y‖ with hH
  set MH := M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H with hMH
  have hMm : MemLp M 1 volume :=
    memLp_one_iff_integrable.mpr (by simpa using φ.integrable_pow_mul volume 1)
  have hah : MemLp (fun y => a y * h y) r volume := ha'.fun_mul hh
  have hS : ∀ q : ℝ≥0∞, 1 ≤ q → MemLp (φ : V → ℂ) q volume := fun q _ => φ.memLp q volume
  have hae := YoungConvolution.ae_convolutionExistsAt_bilin volume
    (ContinuousLinearMap.lsmul ℝ ℝ) (p := r) (r := 1) (q := r) Fact.out le_rfl
    (by rw [inv_one, add_comm]) hMm hh.norm
  have hlip : ∀ x t, ‖a (x - t) - a x‖ ≤ L * ‖t‖ := fun x t => by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
      (fun z _ => ha z) (fun z _ => hL z) convex_univ (Set.mem_univ x) (Set.mem_univ (x - t))
    simpa using this
  have hpt : ∀ᵐ x ∂volume, ‖((φ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (fun y => a y * h y)) x - a x * ((φ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x‖
        ≤ ‖(L • MH) x‖ := by
    filter_upwards [hae] with x hx
    have h1 := integrable_mul_comp_sub hS hah x
    have h2 := integrable_mul_comp_sub hS hh x
    have hrepr : ((φ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (fun y => a y * h y)) x -
        a x * ((φ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x =
        ∫ t, (φ t * (a (x - t) * h (x - t)) - a x * (φ t * h (x - t))) := by
      simp only [convolution_def, ContinuousLinearMap.mul_apply']
      rw [integral_sub h1 (h2.const_mul _), integral_const_mul]
    have hconv : MH x = ∫ t, M t * H (x - t) := by
      rw [hMH, convolution_def]
      simp
    have hnn : 0 ≤ MH x := hconv ▸ integral_nonneg fun t => by positivity
    have hxi : Integrable (fun t => M t * H (x - t)) volume := by
      simpa [ConvolutionExistsAt] using hx
    rw [hrepr, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg hL0,
      Real.norm_of_nonneg hnn, hconv, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun t => norm_nonneg _) (hxi.const_mul L) (ae_of_all _ fun t => ?_))
    have he : φ t * (a (x - t) * h (x - t)) - a x * (φ t * h (x - t)) =
        φ t * (a (x - t) - a x) * h (x - t) := by ring
    dsimp only
    rw [he, norm_mul, norm_mul]
    calc ‖φ t‖ * ‖a (x - t) - a x‖ * ‖h (x - t)‖ ≤ ‖φ t‖ * (L * ‖t‖) * ‖h (x - t)‖ := by
          gcongr; exact hlip x t
      _ = L * (M t * H (x - t)) := by rw [hM, hH]; ring
  have hlsmul : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖
        ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
      _ = 1 := ENNReal.ofReal_one
  have hφm := φ.continuous.aestronglyMeasurable (μ := (volume : Measure V))
  have hconv₁ := hφm.convolution (ContinuousLinearMap.mul ℂ ℂ) hah.aestronglyMeasurable
  have hconv₂ := hφm.convolution (ContinuousLinearMap.mul ℂ ℂ) hh.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x =>
      ((φ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (fun y => a y * h y)) x -
        a x * ((φ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x) volume :=
    hconv₁.sub (ha'.aestronglyMeasurable.mul hconv₂)
  calc _ ≤ eLpNorm (L • MH) r volume := eLpNorm_mono_ae hm hpt
    _ = ENNReal.ofReal L * eLpNorm MH r volume := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hL0]
    _ ≤ ENNReal.ofReal L * (1 * (eLpNorm M 1 volume * eLpNorm H r volume)) := by
        gcongr
        exact (YoungConvolution.eLpNorm_convolution_le_bilin_one_left volume _ hMm.aestronglyMeasurable
          hh.norm.aestronglyMeasurable Fact.out).trans (mul_le_mul_left hlsmul _)
    _ = _ := by rw [one_mul, hH, eLpNorm_norm _ hh.aestronglyMeasurable, moment]; ring

end MomentsAux

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V) {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **Commutator of a block with a Lipschitz function**:
`‖Δ_j(a h) − a Δ_j h‖_{L^r} ≤ C 2^{−j} L ‖h‖_{L^r}` when `‖∇a‖ ≤ L`. -/
theorem exists_commutator_blockFn_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (j : ℕ) {a h : V → ℂ} {L : ℝ}, Differentiable ℝ a →
      MemLp a ⊤ volume → (∀ x, ‖fderiv ℝ a x‖ ≤ L) → MemLp h r volume →
      eLpNorm (fun x => χ.blockFn j (fun y => a y * h y) x - a x * χ.blockFn j h x) r volume ≤
        C * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))) * ENNReal.ofReal L * eLpNorm h r volume := by
  refine ⟨max (MomentsAux.moment (χ.kernel 0))
    (2 * MomentsAux.moment ((𝓕⁻ (χ.blockSchwartz 1) : 𝓢(V, ℂ)) : V → ℂ)),
    max_ne_top (MomentsAux.moment_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (MomentsAux.moment_ne_top _)), ?_⟩
  intro j a h L ha ha' hL hh
  have hmom : MomentsAux.moment (χ.kernel j) ≤ max (MomentsAux.moment (χ.kernel 0))
      (2 * MomentsAux.moment ((𝓕⁻ (χ.blockSchwartz 1) : 𝓢(V, ℂ)) : V → ℂ)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))) := by
    rcases j with _ | j
    · simp
    · rw [kernel, fourierInv_blockSchwartz_succ, MomentsAux.moment_scaledKernel]
      have h2 : ENNReal.ofReal ((2 ^ j : ℝ)⁻¹) =
          2 * ENNReal.ofReal ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ))) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_succ]
        congr 1
        field_simp
      rw [h2, mul_comm 2, mul_assoc, mul_comm]
      gcongr
      exact le_max_right _ _
  calc _ ≤ MomentsAux.moment (χ.kernel j) * ENNReal.ofReal L * eLpNorm h r volume :=
        MomentsAux.eLpNorm_commutator_le (𝓕⁻ (χ.blockSchwartz j)) ha ha' hL hh
    _ ≤ _ := by gcongr

/-- The same for `S_N`. -/
theorem exists_commutator_lowFn_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) {a h : V → ℂ} {L : ℝ}, Differentiable ℝ a →
      MemLp a ⊤ volume → (∀ x, ‖fderiv ℝ a x‖ ≤ L) → MemLp h r volume →
      eLpNorm (fun x => χ.lowFn N (fun y => a y * h y) x - a x * χ.lowFn N h x) r volume ≤
        C * ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) * ENNReal.ofReal L * eLpNorm h r volume := by
  refine ⟨MomentsAux.moment ((𝓕⁻ (χ.lowSchwartz 0) : 𝓢(V, ℂ)) : V → ℂ),
    MomentsAux.moment_ne_top _, ?_⟩
  intro N a h L ha ha' hL hh
  have hmom : MomentsAux.moment (χ.lowKernel N) =
      MomentsAux.moment ((𝓕⁻ (χ.lowSchwartz 0) : 𝓢(V, ℂ)) : V → ℂ) *
        ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) := by
    rw [lowKernel, fourierInv_lowSchwartz, MomentsAux.moment_scaledKernel, mul_comm,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  calc _ ≤ MomentsAux.moment (χ.lowKernel N) * ENNReal.ofReal L * eLpNorm h r volume :=
        MomentsAux.eLpNorm_commutator_le (𝓕⁻ (χ.lowSchwartz N)) ha ha' hL hh
    _ = _ := by rw [hmom]

/-- Blocks commute with derivatives. -/
theorem blockFn_fderiv (j : ℕ) (e : V) {g : V → ℂ} (hg : ContDiff ℝ 1 g) (hgr : MemLp g r volume)
    (hdg : MemLp (fun y => fderiv ℝ g y e) r volume) :
    χ.blockFn j (fun y => fderiv ℝ g y e) = fun x => fderiv ℝ (χ.blockFn j g) x e := by
  funext x
  exact (MomentsAux.conv_fderiv_eq _ e (hg.differentiable one_ne_zero) hgr hdg x).trans
    (MomentsAux.fderiv_conv_apply _ hgr x e).symm

/-- **Bernstein for derivatives**: blocks are smooth and
`‖∂_e Δ_j h‖_{L^r} ≤ C 2^j |e| ∑_{i ∈ W j} ‖Δ_i h‖_{L^r}`. -/
theorem exists_fderiv_blockFn_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (j : ℕ) (e : V) {h : V → ℂ}, MemLp h r volume →
      Differentiable ℝ (χ.blockFn j h) ∧
      eLpNorm (fun x => fderiv ℝ (χ.blockFn j h) x e) r volume ≤
        C * ENNReal.ofReal ((2 : ℝ) ^ (j : ℝ)) * ‖e‖ₑ *
          ∑ i ∈ window j, eLpNorm (χ.blockFn i h) r volume := by
  set D : ℕ → ℝ≥0∞ := fun i =>
    eLpNorm (fun t => fderiv ℝ ((𝓕⁻ (χ.blockSchwartz i) : 𝓢(V, ℂ)) : V → ℂ) t) 1 volume with hD
  have hDne : ∀ i, D i ≠ ⊤ := fun i =>
    ((SchwartzMap.fderivCLM ℝ V ℂ (𝓕⁻ (χ.blockSchwartz i))).memLp 1 volume).eLpNorm_ne_top
  refine ⟨max (D 0) (D 1), max_ne_top (hDne 0) (hDne 1), ?_⟩
  intro j e h hh
  have hker : eLpNorm (fun t => fderiv ℝ (χ.kernel j) t e) 1 volume ≤
      max (D 0) (D 1) * ENNReal.ofReal ((2 : ℝ) ^ (j : ℝ)) * ‖e‖ₑ := by
    rcases j with _ | j
    · rw [Nat.cast_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
      exact (MomentsAux.eLpNorm_fderiv_apply_le_of_aestronglyMeasurable e
        (((𝓕⁻ (χ.blockSchwartz 0) : 𝓢(V, ℂ)).smooth 1).continuous_fderiv
          one_ne_zero).aestronglyMeasurable).trans
        (mul_le_mul_left (le_max_left (D 0) (D 1)) _)
    · rw [kernel, fourierInv_blockSchwartz_succ, MomentsAux.eLpNorm_fderiv_scaledKernel]
      calc ENNReal.ofReal (2 ^ j) * eLpNorm (fun t => fderiv ℝ
            ((𝓕⁻ (χ.blockSchwartz 1) : 𝓢(V, ℂ)) : V → ℂ) t e) 1 volume
          ≤ ENNReal.ofReal (2 ^ j) * (D 1 * ‖e‖ₑ) := by
            gcongr
            exact MomentsAux.eLpNorm_fderiv_apply_le_of_aestronglyMeasurable e
              (((𝓕⁻ (χ.blockSchwartz 1) : 𝓢(V, ℂ)).smooth 1).continuous_fderiv
                one_ne_zero).aestronglyMeasurable
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j + 1 : ℕ) : ℝ)) * (max (D 0) (D 1) * ‖e‖ₑ) := by
            gcongr
            · rw [Real.rpow_natCast]
              exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
            · exact le_max_right _ _
        _ = _ := by ring
  refine ⟨MomentsAux.differentiable_conv _ hh, ?_⟩
  set H := ∑ i ∈ window j, χ.blockFn i h with hHdef
  have hH : MemLp H r volume := memLp_finsetSum' _ fun i _ => χ.memLp_blockFn i hh
  have hfun : (fun x => fderiv ℝ (χ.blockFn j h) x e) =
      ((∂_{e} (𝓕⁻ (χ.blockSchwartz j)) : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ,
        volume] H := by
    funext x
    rw [← χ.blockFn_sum_window j hh]
    exact MomentsAux.fderiv_conv_apply _ hH x e
  rw [hfun]
  calc _ ≤ eLpNorm H r volume *
        eLpNorm ((∂_{e} (𝓕⁻ (χ.blockSchwartz j)) : 𝓢(V, ℂ)) : V → ℂ) 1 volume :=
        YoungConvolution.eLpNorm_convolution_mulC_le_one_left volume
          (∂_{e} (𝓕⁻ (χ.blockSchwartz j)) : 𝓢(V, ℂ)).continuous.aestronglyMeasurable hH.aestronglyMeasurable Fact.out
    _ ≤ (∑ i ∈ window j, eLpNorm (χ.blockFn i h) r volume) *
        (max (D 0) (D 1) * ENNReal.ofReal ((2 : ℝ) ^ (j : ℝ)) * ‖e‖ₑ) := by
        gcongr
        · exact eLpNorm_sum_le Fact.out
        · exact hker
    _ = _ := by ring

end Cutoff

end Besov

end
