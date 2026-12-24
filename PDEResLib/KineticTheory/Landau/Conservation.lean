import PDEResLib.KineticTheory.Landau.Coercivity
import PDEResLib.KineticTheory.Landau.Trilinear
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Schwartz-class analysis of the Landau operator: regularity, bilinearity, conservation

Generic facts about `Q(f, g) = ∇ · (A[f]∇g − g b[f])` (`KineticTheory.Landau.collision`) on
Schwartz functions, for `γ ≥ 0` (any dimension `d`), used by the Landau instance of the kinetic
implosion framework (`KineticTheory/Equations/Landau/Implosion/Instance.lean`; BCGJVY, arXiv 2602.05981).

## Main statements

* `hasTemperateGrowth_convK`: the convolution `v ↦ ∫ B(f(v − w), K(w)) dw` of a Schwartz `f` with a
  continuous polynomially bounded kernel `K` has temperate growth; hence `A[f]`, `b[f]` have
  temperate growth (`hasTemperateGrowth_diffCLM`, `hasTemperateGrowth_drift`);
* `exists_schwartz_collision`: `Q(𝓢, 𝓢) ⊂ 𝓢` (the flux is a Schwartz vector field, `fluxS`);
* `collision_add_left_schwartz`, `collision_add_right_schwartz`: bilinearity on `𝓢`;
* `integral_divergence_mul_schwartz`: `∫ (∇ · F) ψ = −∫ ⟪F, ∇ψ⟫` for Schwartz `F` and
  polynomially bounded `ψ ∈ C¹`;
* `integral_collision_schwartz`: `∫ Q(f, g) = 0`;
* `integral_collision_add_mul_schwartz`: `∫ (Q(f, g) + Q(g, f)) ψ = 0` for collision invariants;
* `collision_comp_linearIsometryEquiv`: `Q(f ∘ R, g ∘ R) = Q(f, g) ∘ R` (unconditional);
* `exists_inner_diffMatrix_maxwellian_le`: `⟪A[M]ξ, ξ⟫ ≲ ⟨v⟩^{γ+2}|ξ|²`, `⟪A[M]v, v⟫ ≲ ⟨v⟩^{γ+2}`;
* `mul_integral_sq_le_integral_norm_sq_mul_sq_add_schwartz`: `d ∫ g² ≤ ∫ (|v|² g² + |∇g|²)` for
  Schwartz `g`.
-/

open MeasureTheory Real Filter Topology Module
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ}

/-! ### Convolution of a Schwartz function with a polynomially bounded kernel -/

section Conv

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `1 + ‖w‖` is bounded above by `(1 + ‖v‖) * (1 + ‖v - w‖)`. -/
theorem one_add_norm_le_mul (v w : Vel d) : 1 + ‖w‖ ≤ (1 + ‖v‖) * (1 + ‖v - w‖) := by
  have h : ‖w‖ ≤ ‖v‖ + ‖v - w‖ := by
    calc ‖w‖ = ‖v - (v - w)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v‖ + ‖v - w‖ := norm_sub_le _ _
  nlinarith [norm_nonneg v, norm_nonneg (v - w)]

/-- Schwartz decay in the form `(1 + |x|)^m |f x| ≤ S`. -/
theorem SchwartzMap.exists_one_add_pow_mul_le (f : 𝓢(Vel d, F)) (m : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ x, (1 + ‖x‖) ^ m * ‖f x‖ ≤ S := by
  refine ⟨2 ^ m * (Finset.Iic (m, 0)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) f,
    by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, 0)) (k := m) (n := 0)
    le_rfl le_rfl f x
  rwa [norm_iteratedFDeriv_zero] at h

/-- The convolution `v ↦ ∫ B(f(v − w), K(w)) dw`. -/
def convK (K : Vel d → E) (B : F →L[ℝ] E →L[ℝ] G) (f : Vel d → F) (v : Vel d) : G :=
  ∫ w, B (f (v - w)) (K w)

variable {K : Vel d → E} {C : ℝ} {k : ℕ}

/-- The pointwise domination of the convolution integrand. -/
theorem norm_conv_integrand_le (hK : ∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k) (B : F →L[ℝ] E →L[ℝ] G)
    {b : ℝ} (hb : 0 ≤ b) (hB : ∀ x y, ‖B x y‖ ≤ b * ‖x‖ * ‖y‖)
    {f : Vel d → F} {S : ℝ} (hS : ∀ x, (1 + ‖x‖) ^ (k + d + 1) * ‖f x‖ ≤ S) (v w : Vel d) :
    ‖B (f (v - w)) (K w)‖ ≤
      b * S * C * (1 + ‖v‖) ^ (k + d + 1) * (1 + ‖w‖) ^ (-((d : ℝ) + 1)) := by
  have hw1 : 0 < 1 + ‖w‖ := by positivity
  have hvw : 0 < 1 + ‖v - w‖ := by positivity
  have hC : 0 ≤ C := by
    have := hK 0; have h2 := norm_nonneg (K 0)
    simp only [norm_zero, add_zero, one_pow, mul_one] at this; linarith
  have hfS : ‖f (v - w)‖ ≤ S / (1 + ‖v - w‖) ^ (k + d + 1) := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hS _
  have hmul := one_add_norm_le_mul v w
  have hdiv : 1 / (1 + ‖v - w‖) ^ (k + d + 1) ≤
      (1 + ‖v‖) ^ (k + d + 1) / (1 + ‖w‖) ^ (k + d + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hw1.le hmul _
  have hS0 : 0 ≤ S := le_trans (by positivity) (hS 0)
  have hpow : (1 + ‖w‖) ^ k / (1 + ‖w‖) ^ (k + d + 1) = (1 + ‖w‖) ^ (-((d : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hw1]
    push_cast; congr 1; ring
  calc ‖B (f (v - w)) (K w)‖ ≤ b * ‖f (v - w)‖ * ‖K w‖ := hB _ _
    _ ≤ b * (S * (1 / (1 + ‖v - w‖) ^ (k + d + 1))) * (C * (1 + ‖w‖) ^ k) := by
        gcongr
        · rw [mul_one_div]; exact hfS
        · exact hK w
    _ ≤ b * (S * ((1 + ‖v‖) ^ (k + d + 1) / (1 + ‖w‖) ^ (k + d + 1))) *
          (C * (1 + ‖w‖) ^ k) := by gcongr
    _ = b * S * C * (1 + ‖v‖) ^ (k + d + 1) *
          ((1 + ‖w‖) ^ k / (1 + ‖w‖) ^ (k + d + 1)) := by ring
    _ = _ := by rw [hpow]

/-- `(fun w : Vel d => (1 + ‖w‖) ^ (-((d : ℝ) + 1)))` is integrable. -/
theorem integrable_one_add_norm_neg :
    Integrable (fun w : Vel d => (1 + ‖w‖) ^ (-((d : ℝ) + 1))) :=
  integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)

/-- If `K` is continuous and `∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k`, then `fun w => B (f (v - w)) (K w)`
is integrable. -/
theorem integrable_convK_integrand (hKc : Continuous K) (hK : ∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k)
    (B : F →L[ℝ] E →L[ℝ] G) (f : 𝓢(Vel d, F)) (v : Vel d) :
    Integrable (fun w => B (f (v - w)) (K w)) := by
  obtain ⟨S, -, hS⟩ := SchwartzMap.exists_one_add_pow_mul_le f (k + d + 1)
  refine (integrable_one_add_norm_neg.const_mul
    (‖B‖ * S * C * (1 + ‖v‖) ^ (k + d + 1))).mono' ?_ ?_
  · exact (B.continuous₂.comp ((f.continuous.comp (continuous_const.sub continuous_id)).prodMk
      hKc)).aestronglyMeasurable
  · exact Eventually.of_forall fun w => by
      simpa [mul_assoc] using norm_conv_integrand_le hK B (norm_nonneg B) B.le_opNorm₂ hS v w

/-- If `∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k`, then there exists `M : ℝ` such that for every `v`, the
norm of `convK K B f v` is bounded above by `M * (1 + ‖v‖) ^ (k + d + 1)`. -/
theorem norm_convK_le (hK : ∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k)
    (B : F →L[ℝ] E →L[ℝ] G) (f : 𝓢(Vel d, F)) :
    ∃ M : ℝ, ∀ v, ‖convK K B f v‖ ≤ M * (1 + ‖v‖) ^ (k + d + 1) := by
  obtain ⟨S, -, hS⟩ := SchwartzMap.exists_one_add_pow_mul_le f (k + d + 1)
  refine ⟨‖B‖ * S * C * ∫ w : Vel d, (1 + ‖w‖) ^ (-((d : ℝ) + 1)), fun v => ?_⟩
  refine (norm_integral_le_of_norm_le
    (integrable_one_add_norm_neg.const_mul (‖B‖ * S * C * (1 + ‖v‖) ^ (k + d + 1)))
    (Eventually.of_forall fun w =>
      norm_conv_integrand_le hK B (norm_nonneg B) B.le_opNorm₂ hS v w)).trans (le_of_eq ?_)
  rw [integral_const_mul]; ring

/-- If `K` is continuous and `∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k`, then the Fréchet derivative of
`convK K B f` at `v₀` is `convK K (B.precompL (Vel d)) (SchwartzMap.fderivCLM ℝ (Vel d) F f) v₀`.
-/
theorem hasFDerivAt_convK (hKc : Continuous K) (hK : ∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k)
    (B : F →L[ℝ] E →L[ℝ] G) (f : 𝓢(Vel d, F)) (v₀ : Vel d) :
    HasFDerivAt (convK K B f)
      (convK K (B.precompL (Vel d)) (SchwartzMap.fderivCLM ℝ (Vel d) F f) v₀) v₀ := by
  obtain ⟨S, -, hS⟩ := SchwartzMap.exists_one_add_pow_mul_le
    (SchwartzMap.fderivCLM ℝ (Vel d) F f) (k + d + 1)
  have hC0 : 0 ≤ C := by
    have := hK 0; have h2 := norm_nonneg (K 0)
    simp only [norm_zero, add_zero, one_pow, mul_one] at this; linarith
  have hS0 : 0 ≤ S := le_trans (by positivity) (hS 0)
  have hB' : ∀ (T : Vel d →L[ℝ] F) (e : E),
      ‖ContinuousLinearMap.precompL (𝕜 := ℝ) (Vel d) B T e‖ ≤ ‖B‖ * ‖T‖ * ‖e‖ :=
    fun T e => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => by
      rw [ContinuousLinearMap.precompL_apply]
      calc ‖B (T h) e‖ ≤ ‖B‖ * ‖T h‖ * ‖e‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * (‖T‖ * ‖h‖) * ‖e‖ := by gcongr; exact T.le_opNorm h
        _ = _ := by ring
  have hfd : ∀ x, (SchwartzMap.fderivCLM ℝ (Vel d) F f) x = fderiv ℝ f x := fun x => rfl
  have key : HasFDerivAt (fun x => ∫ w, B (f (x - w)) (K w))
      (∫ w, ContinuousLinearMap.precompL (𝕜 := ℝ) (Vel d) B (fderiv ℝ f (v₀ - w)) (K w)) v₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun x w => B (f (x - w)) (K w))
      (F' := fun x w => ContinuousLinearMap.precompL (𝕜 := ℝ) (Vel d) B (fderiv ℝ f (x - w)) (K w))
      (bound := fun w => ‖B‖ * S * C * (2 + ‖v₀‖) ^ (k + d + 1) *
        (1 + ‖w‖) ^ (-((d : ℝ) + 1)))
      (Metric.ball_mem_nhds v₀ one_pos) ?_ (integrable_convK_integrand hKc hK B f v₀) ?_ ?_
      (integrable_one_add_norm_neg.const_mul _) ?_
    · exact Eventually.of_forall fun x =>
        (integrable_convK_integrand hKc hK B f x).aestronglyMeasurable
    · simpa only [hfd] using (integrable_convK_integrand hKc hK
        (ContinuousLinearMap.precompL (Vel d) B)
        (SchwartzMap.fderivCLM ℝ (Vel d) F f) v₀).aestronglyMeasurable
    · refine Eventually.of_forall fun w x hx => ?_
      have h := norm_conv_integrand_le hK _ (norm_nonneg B) hB' hS x w
      simp only [hfd] at h
      refine h.trans ?_
      have hx' : 1 + ‖x‖ ≤ 2 + ‖v₀‖ := by
        have := norm_le_norm_add_norm_sub' x v₀
        rw [Metric.mem_ball, dist_eq_norm] at hx; linarith
      gcongr
    · refine Eventually.of_forall fun w x _ => ?_
      have h1 : HasFDerivAt (fun x => f (x - w)) (fderiv ℝ f (x - w)) x :=
        (f.differentiableAt.hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const w)
      have h2 := ((B.flip (K w)).hasFDerivAt).comp x h1
      convert h2 using 1
      · ext h; rfl
      · ext h; rfl
  unfold convK
  simp only [hfd]
  exact key

/-- If `K` is continuous and `∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k`, then `convK K B f` is
differentiable. -/
theorem differentiable_convK (hKc : Continuous K) (hK : ∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k)
    (B : F →L[ℝ] E →L[ℝ] G) (f : 𝓢(Vel d, F)) : Differentiable ℝ (convK K B f) :=
  fun v => (hasFDerivAt_convK hKc hK B f v).differentiableAt

/-- If `K` is continuous and `∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k`, then the Fréchet derivative of
`convK K B f` equals `convK K (B.precompL (Vel d)) (SchwartzMap.fderivCLM ℝ (Vel d) F f)`. -/
theorem fderiv_convK (hKc : Continuous K) (hK : ∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k)
    (B : F →L[ℝ] E →L[ℝ] G) (f : 𝓢(Vel d, F)) :
    fderiv ℝ (convK K B f) =
      convK K (B.precompL (Vel d)) (SchwartzMap.fderivCLM ℝ (Vel d) F f) :=
  funext fun v => (hasFDerivAt_convK hKc hK B f v).fderiv

end Conv

section ConvTemperate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Vel d → E} {C : ℝ} {k : ℕ}

/-- Convolution with the kernel preserves smoothness with polynomial control of each iterated
derivative. -/
theorem convK_contDiff_bound (hKc : Continuous K) (hK : ∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k)
    (n : ℕ) : ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (B : F →L[ℝ] E →L[ℝ] G) (f : 𝓢(Vel d, F)),
    ContDiff ℝ n (convK K B f) ∧
      ∃ M : ℝ, ∀ v, ‖iteratedFDeriv ℝ n (convK K B f) v‖ ≤ M * (1 + ‖v‖) ^ (k + d + 1) := by
  induction n with
  | zero =>
    intro F G _ _ _ _ B f
    refine ⟨contDiff_zero.2 (differentiable_convK hKc hK B f).continuous, ?_⟩
    obtain ⟨M, hM⟩ := norm_convK_le hK B f
    exact ⟨M, fun v => by rw [norm_iteratedFDeriv_zero]; exact hM v⟩
  | succ n ih =>
    intro F G _ _ _ _ B f
    obtain ⟨h1, M, hM⟩ := ih (B.precompL (Vel d)) (SchwartzMap.fderivCLM ℝ (Vel d) F f)
    have hfd := fderiv_convK hKc hK B f
    refine ⟨?_, M, fun v => ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      exact ⟨differentiable_convK hKc hK B f, by simp, hfd ▸ h1⟩
    · rw [← norm_iteratedFDeriv_fderiv, hfd]; exact hM v

/-- **Convolution with a polynomially bounded continuous kernel preserves temperate growth.** -/
theorem hasTemperateGrowth_convK (hKc : Continuous K) (hK : ∀ z, ‖K z‖ ≤ C * (1 + ‖z‖) ^ k)
    {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (B : F →L[ℝ] E →L[ℝ] G) (f : 𝓢(Vel d, F)) :
    (convK K B f).HasTemperateGrowth :=
  ⟨contDiff_infty.2 fun n => (convK_contDiff_bound hKc hK n B f).1,
    fun n => ⟨k + d + 1, (convK_contDiff_bound hKc hK n B f).2⟩⟩

end ConvTemperate

/-! ### The Landau coefficients of a Schwartz function -/

section Coefficients

variable {γ : ℝ}

/-- `‖z‖^p ≤ (1 + ‖z‖)^⌈p⌉₊` for `p ≥ 0`. -/
theorem norm_rpow_le_one_add_pow {p : ℝ} (hp : 0 ≤ p) (z : Vel d) :
    ‖z‖ ^ p ≤ (1 + ‖z‖) ^ ⌈p⌉₊ := by
  have h1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  calc ‖z‖ ^ p ≤ (1 + ‖z‖) ^ p := rpow_le_rpow (norm_nonneg _) (by linarith) hp
    _ ≤ (1 + ‖z‖) ^ (⌈p⌉₊ : ℝ) := rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil p)
    _ = _ := rpow_natCast _ _

/-- The kernel `Φ(z)` as a continuous linear map. -/
def kernelCLM (γ : ℝ) (z : Vel d) : Vel d →L[ℝ] Vel d :=
  LinearMap.toContinuousLinearMap (kernelLin γ z)

/-- `kernelCLM γ z w` equals `kernel γ z w`. -/
@[simp] theorem kernelCLM_apply (γ : ℝ) (z w : Vel d) : kernelCLM γ z w = kernel γ z w := rfl

/-- If `-1 < γ`, then `kernelCLM (d := d) γ` is continuous. -/
theorem continuous_kernelCLM (hγ : -1 < γ) : Continuous (kernelCLM (d := d) γ) :=
  continuous_clm_apply.2 fun e => continuous_kernel hγ e

/-- If `-1 < γ`, then the norm of `kernelCLM γ z` is bounded above by `2 * (1 + ‖z‖) ^ ⌈γ + 2⌉₊`.
-/
theorem norm_kernelCLM_le (hγ : -1 < γ) (z : Vel d) :
    ‖kernelCLM γ z‖ ≤ 2 * (1 + ‖z‖) ^ ⌈γ + 2⌉₊ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w =>
    (norm_kernel_le γ z w).trans (by
      gcongr; exact norm_rpow_le_one_add_pow (by linarith) z)

/-- If `0 ≤ γ`, then `kernelDiv (d := d) γ` is continuous. -/
theorem continuous_kernelDiv (hγ : 0 ≤ γ) : Continuous (kernelDiv (d := d) γ) :=
  (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hγ)).smul continuous_id

/-- If `0 ≤ γ`, then the norm of `kernelDiv γ z` is bounded above by `|(d : ℝ) - 1| * (1 + ‖z‖) ^
⌈γ + 1⌉₊`. -/
theorem norm_kernelDiv_le_pow (hγ : 0 ≤ γ) (z : Vel d) :
    ‖kernelDiv γ z‖ ≤ |(d : ℝ) - 1| * (1 + ‖z‖) ^ ⌈γ + 1⌉₊ := by
  rw [kernelDiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (rpow_nonneg (norm_nonneg _) _), mul_assoc,
    ← rpow_add_one' (norm_nonneg z) (by linarith)]
  gcongr
  exact norm_rpow_le_one_add_pow (by linarith) z

/-- `A[f]` as a convolution with values in `ℒ(ℝᵈ)`. -/
def diffCLM (γ : ℝ) (f : Vel d → ℝ) : Vel d → Vel d →L[ℝ] Vel d :=
  convK (kernelCLM γ) (ContinuousLinearMap.lsmul ℝ ℝ) f

/-- If `-1 < γ`, then `diffMatrix γ f v w` equals `diffCLM γ f v w`. -/
theorem diffMatrix_eq_diffCLM (hγ : -1 < γ) (f : 𝓢(Vel d, ℝ)) (v w : Vel d) :
    diffMatrix γ f v w = diffCLM γ f v w := by
  have hI := integrable_convK_integrand (continuous_kernelCLM hγ) (norm_kernelCLM_le hγ)
    (ContinuousLinearMap.lsmul ℝ ℝ) f v
  unfold diffCLM convK
  rw [ContinuousLinearMap.integral_apply hI]
  simp only [ContinuousLinearMap.lsmul_apply]
  change _ = ∫ x, f (v - x) • kernel γ x w
  unfold diffMatrix
  rw [← integral_sub_left_eq_self (fun u => f (v - u) • kernel γ u w) volume v]
  simp only [sub_sub_cancel]

/-- `drift γ f v` equals `convK (kernelDiv γ) (ContinuousLinearMap.lsmul ℝ ℝ) f v`. -/
theorem drift_eq_convK (f : Vel d → ℝ) (v : Vel d) :
    drift γ f v = convK (kernelDiv γ) (ContinuousLinearMap.lsmul ℝ ℝ) f v := by
  unfold drift convK
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [← integral_sub_left_eq_self (fun u => f (v - u) • kernelDiv γ u) volume v]
  simp only [sub_sub_cancel]

/-- The linear diffusion coefficient of the collision operator has temperate growth. -/
theorem hasTemperateGrowth_diffCLM (hγ : -1 < γ) (f : 𝓢(Vel d, ℝ)) :
    (diffCLM γ f).HasTemperateGrowth :=
  hasTemperateGrowth_convK (continuous_kernelCLM hγ) (norm_kernelCLM_le hγ) _ f

/-- The collision drift coefficient has temperate growth. -/
theorem hasTemperateGrowth_drift (hγ : 0 ≤ γ) (f : 𝓢(Vel d, ℝ)) :
    (drift γ f).HasTemperateGrowth := by
  rw [show drift γ f = convK (kernelDiv γ) (ContinuousLinearMap.lsmul ℝ ℝ) f from
    funext (drift_eq_convK f)]
  exact hasTemperateGrowth_convK (continuous_kernelDiv hγ) (norm_kernelDiv_le_pow hγ) _ f

/-- The Riesz map `ℒ(ℝᵈ, ℝ) → ℝᵈ`. -/
def gradCLM : (Vel d →L[ℝ] ℝ) →L[ℝ] Vel d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => (InnerProductSpace.toDual ℝ (Vel d)).symm L
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }

/-- `∇g` as a Schwartz map. -/
def gradS (g : 𝓢(Vel d, ℝ)) : 𝓢(Vel d, Vel d) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) gradCLM (SchwartzMap.fderivCLM ℝ (Vel d) ℝ g)

/-- `gradS g v` equals the gradient of `g` at `v`. -/
theorem gradS_apply (g : 𝓢(Vel d, ℝ)) (v : Vel d) : gradS g v = gradient g v := rfl

/-- The Landau flux `A[f]∇g − g b[f]` of Schwartz functions, as a Schwartz map. -/
def fluxS (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) : 𝓢(Vel d, Vel d) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℝ (Vel d))
      (hasTemperateGrowth_diffCLM (by linarith) f) (gradS g) -
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) (hasTemperateGrowth_drift hγ f) g

/-- If `0 ≤ γ`, then `fluxS hγ f g v` equals `diffMatrix γ f v (gradient g v) - g v • drift γ f
v`. -/
theorem fluxS_apply (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) (v : Vel d) :
    fluxS hγ f g v = diffMatrix γ f v (gradient g v) - g v • drift γ f v := by
  rw [diffMatrix_eq_diffCLM (by linarith)]
  rfl

/-- If `0 ≤ γ`, then the underlying function of `fluxS hγ f g` is given pointwise by `fun v =>
diffMatrix γ f v (gradient g v) - g v • drift γ f v`. -/
theorem coe_fluxS (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) :
    ⇑(fluxS hγ f g) = fun v => diffMatrix γ f v (gradient g v) - g v • drift γ f v :=
  funext (fluxS_apply hγ f g)

/-- The trace on `ℒ(ℝᵈ)`. -/
def velTraceCLM : (Vel d →L[ℝ] Vel d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ (Vel d)).comp (ContinuousLinearMap.coeLM ℝ))

/-- `Q(f, g)` of Schwartz functions, as a Schwartz map. -/
def collisionS (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) : 𝓢(Vel d, ℝ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) velTraceCLM
    (SchwartzMap.fderivCLM ℝ (Vel d) (Vel d) (fluxS hγ f g))

/-- If `0 ≤ γ`, then `collisionS hγ f g v` equals `collision γ f g v`. -/
theorem collisionS_apply (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) (v : Vel d) :
    collisionS hγ f g v = collision γ f g v := by
  rw [collision, ← coe_fluxS hγ]
  rfl

/-- **`Q(𝓢, 𝓢) ⊂ 𝓢`** (`γ ≥ 0`). -/
theorem exists_schwartz_collision (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) :
    ∃ φ : 𝓢(Vel d, ℝ), ⇑φ = collision γ f g :=
  ⟨collisionS hγ f g, funext (collisionS_apply hγ f g)⟩

end Coefficients

/-! ### Integrability against Schwartz functions and integration by parts -/

section SchwartzIBP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A measurable function dominated by `C (1 + |x|)^k |G x|`, `G` Schwartz, is integrable. -/
theorem integrable_of_le_schwartz {u : Vel d → ℝ} (hu : AEStronglyMeasurable u) (G : 𝓢(Vel d, E))
    {C : ℝ} {k : ℕ} (h : ∀ x, |u x| ≤ C * (1 + ‖x‖) ^ k * ‖G x‖) : Integrable u := by
  obtain ⟨S, -, hS⟩ := SchwartzMap.exists_one_add_pow_mul_le G (k + d + 1)
  refine (integrable_one_add_norm_neg.const_mul (|C| * S)).mono' hu
    (Eventually.of_forall fun x => ?_)
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hpow : (1 + ‖x‖) ^ (-((d : ℝ) + 1)) = 1 / (1 + ‖x‖) ^ (d + 1) := by
    rw [rpow_neg hx.le, one_div]; norm_cast
  rw [Real.norm_eq_abs, hpow]
  have hkd : (1 + ‖x‖) ^ k * ‖G x‖ ≤ S / (1 + ‖x‖) ^ (d + 1) := by
    rw [le_div_iff₀ (by positivity)]
    calc (1 + ‖x‖) ^ k * ‖G x‖ * (1 + ‖x‖) ^ (d + 1) = (1 + ‖x‖) ^ (k + d + 1) * ‖G x‖ := by
          rw [add_assoc k, pow_add]; ring
      _ ≤ S := hS x
  calc |u x| ≤ C * (1 + ‖x‖) ^ k * ‖G x‖ := h x
    _ ≤ |C| * ((1 + ‖x‖) ^ k * ‖G x‖) := by rw [← mul_assoc]; gcongr; exact le_abs_self C
    _ ≤ |C| * (S / (1 + ‖x‖) ^ (d + 1)) := by gcongr
    _ = _ := by ring

/-- `(1 + |w|)^p f ∈ L¹` for Schwartz `f` and `p ≥ 0`. -/
theorem integrable_weight_mul_schwartz (f : 𝓢(Vel d, ℝ)) {p : ℝ} (hp : 0 ≤ p) :
    Integrable fun w => (1 + ‖w‖) ^ p * f w := by
  refine integrable_of_le_schwartz (C := 1) (k := ⌈p⌉₊)
    ((by fun_prop : Continuous fun w : Vel d => (1 + ‖w‖) ^ p).mul
      f.continuous).aestronglyMeasurable f fun x => ?_
  have h1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  rw [abs_mul, abs_of_nonneg (by positivity), one_mul, ← Real.norm_eq_abs]
  gcongr
  calc (1 + ‖x‖) ^ p ≤ (1 + ‖x‖) ^ (⌈p⌉₊ : ℝ) := rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil p)
    _ = _ := rpow_natCast _ _

/-- If `0 ≤ p`, then `fun w => (1 + ‖w‖) ^ p * ‖gradient f w‖` is integrable. -/
theorem integrable_weight_mul_norm_gradient_schwartz (f : 𝓢(Vel d, ℝ)) {p : ℝ} (hp : 0 ≤ p) :
    Integrable fun w => (1 + ‖w‖) ^ p * ‖gradient f w‖ := by
  refine integrable_of_le_schwartz (C := 1) (k := ⌈p⌉₊)
    ((by fun_prop : Continuous fun w : Vel d => (1 + ‖w‖) ^ p).mul
      (gradS f).continuous.norm).aestronglyMeasurable (gradS f) fun x => ?_
  have h1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  rw [abs_mul, abs_of_nonneg (by positivity), one_mul, abs_norm, gradS_apply]
  gcongr
  calc (1 + ‖x‖) ^ p ≤ (1 + ‖x‖) ^ (⌈p⌉₊ : ℝ) := rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil p)
    _ = _ := rpow_natCast _ _

/-- **Integration by parts against polynomially bounded functions**: for a Schwartz vector field
`F` and `ψ ∈ C¹` with `|ψ|, |∇ψ| ≤ C (1 + |v|)^k`, `∫ (∇ · F) ψ = −∫ ⟪F, ∇ψ⟫`. -/
theorem integral_divergence_mul_schwartz (F : 𝓢(Vel d, Vel d)) {ψ : Vel d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {C : ℝ} {k : ℕ} (hψb : ∀ v, |ψ v| ≤ C * (1 + ‖v‖) ^ k)
    (hψ'b : ∀ v, ‖fderiv ℝ ψ v‖ ≤ C * (1 + ‖v‖) ^ k) :
    ∫ v, divergence F v * ψ v = -∫ v, ⟪F v, gradient ψ v⟫ := by
  let 𝔟 := EuclideanSpace.basisFun (Fin d) ℝ
  have hψd : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  set Fj : Fin d → 𝓢(Vel d, ℝ) := fun j =>
    SchwartzMap.postcompCLM (𝕜 := ℝ) (innerSL ℝ (𝔟 j)) F with hFj
  have hFj' : ∀ j x, Fj j x = ⟪𝔟 j, F x⟫ := fun j x => rfl
  have hdψ : ∀ j, Continuous fun x => fderiv ℝ ψ x (𝔟 j) := fun j =>
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hl : ∀ v, divergence F v * ψ v = ∑ j, ψ v * fderiv ℝ (Fj j) v (𝔟 j) := by
    intro v
    rw [divergence_eq_sum F.differentiableAt, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hr : ∀ v, ⟪F v, gradient ψ v⟫ = ∑ j, fderiv ℝ ψ v (𝔟 j) * Fj j v := by
    intro v
    rw [← (𝔟).sum_inner_mul_inner (F v) (gradient ψ v)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (gradient ψ v) (𝔟 j), inner_gradient_left, hFj']
    simp only [real_inner_comm (𝔟 j) (F v)]
    ring
  have i1 : ∀ j, Integrable fun x => fderiv ℝ ψ x (𝔟 j) * Fj j x := fun j =>
    integrable_of_le_schwartz ((hdψ j).mul (Fj j).continuous).aestronglyMeasurable (Fj j)
      (C := C) (k := k) fun x => by
        rw [abs_mul, ← Real.norm_eq_abs (Fj j x)]
        gcongr
        calc |fderiv ℝ ψ x (𝔟 j)| ≤ ‖fderiv ℝ ψ x‖ * ‖𝔟 j‖ := (fderiv ℝ ψ x).le_opNorm _
          _ = ‖fderiv ℝ ψ x‖ := by simp [𝔟]
          _ ≤ _ := hψ'b x
  have i2 : ∀ j, Integrable fun x => ψ x * fderiv ℝ (Fj j) x (𝔟 j) := fun j =>
    integrable_of_le_schwartz (hψ.continuous.mul
      (((SchwartzMap.fderivCLM ℝ (Vel d) ℝ (Fj j)).continuous.clm_apply
        continuous_const))).aestronglyMeasurable
      (SchwartzMap.fderivCLM ℝ (Vel d) ℝ (Fj j)) (C := C) (k := k) fun x => by
        have h2 : |fderiv ℝ (Fj j) x (𝔟 j)| ≤ ‖SchwartzMap.fderivCLM ℝ (Vel d) ℝ (Fj j) x‖ :=
          calc |fderiv ℝ (Fj j) x (𝔟 j)| ≤ ‖fderiv ℝ (Fj j) x‖ * ‖𝔟 j‖ :=
                (fderiv ℝ (Fj j) x).le_opNorm _
            _ = ‖SchwartzMap.fderivCLM ℝ (Vel d) ℝ (Fj j) x‖ := by simp [𝔟]
        rw [abs_mul]
        exact mul_le_mul (hψb x) h2 (abs_nonneg _) (le_trans (abs_nonneg _) (hψb x))
  have i3 : ∀ j, Integrable fun x => ψ x * Fj j x := fun j =>
    integrable_of_le_schwartz (hψ.continuous.mul (Fj j).continuous).aestronglyMeasurable (Fj j)
      (C := C) (k := k) fun x => by rw [abs_mul, ← Real.norm_eq_abs (Fj j x)]; gcongr; exact hψb x
  simp_rw [hl, hr]
  rw [integral_finsetSum _ fun j _ => i2 j, integral_finsetSum _ fun j _ => i1 j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 j) (i2 j) (i3 j)
    (fun x _ => hψd x) (fun x _ => (Fj j).differentiableAt)

end SchwartzIBP

/-! ### Bilinearity and conservation on Schwartz functions -/

section SchwartzCollision

variable {γ : ℝ}

/-- If `0 ≤ γ`, then `landauFlux γ f g` equals the underlying function of `fluxS hγ f g`. -/
theorem landauFlux_schwartz (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) :
    landauFlux γ f g = ⇑(fluxS hγ f g) := (coe_fluxS hγ f g).symm

/-- `Q(f₁ + f₂, g) = Q(f₁, g) + Q(f₂, g)` on Schwartz functions. -/
theorem collision_add_left_schwartz (hγ : 0 ≤ γ) (f₁ f₂ g : 𝓢(Vel d, ℝ)) :
    collision γ (⇑f₁ + ⇑f₂) g = collision γ f₁ g + collision γ f₂ g := by
  funext v
  have h : landauFlux γ (⇑f₁ + ⇑f₂) g = fun x => fluxS hγ f₁ g x + fluxS hγ f₂ g x := by
    funext x
    rw [← landauFlux_schwartz, ← landauFlux_schwartz]
    exact landauFlux_add_left (by linarith) f₁.continuous.aestronglyMeasurable
      (integrable_weight_mul_schwartz f₁ (by linarith)) f₂.continuous.aestronglyMeasurable
      (integrable_weight_mul_schwartz f₂ (by linarith)) g x
  rw [Pi.add_apply, collision_eq_divergence, h, divergence_add (fluxS hγ f₁ g).differentiableAt
    (fluxS hγ f₂ g).differentiableAt, ← landauFlux_schwartz, ← landauFlux_schwartz]
  rfl

/-- `Q(f, g₁ + g₂) = Q(f, g₁) + Q(f, g₂)` on Schwartz functions. -/
theorem collision_add_right_schwartz (hγ : 0 ≤ γ) (f g₁ g₂ : 𝓢(Vel d, ℝ)) :
    collision γ f (⇑g₁ + ⇑g₂) = collision γ f g₁ + collision γ f g₂ := by
  funext v
  have h : landauFlux γ f (⇑g₁ + ⇑g₂) = fun x => fluxS hγ f g₁ x + fluxS hγ f g₂ x := by
    funext x
    rw [← landauFlux_schwartz, ← landauFlux_schwartz]
    exact landauFlux_add_right (by linarith) f.continuous.aestronglyMeasurable
      (integrable_weight_mul_schwartz f (by linarith)) g₁.differentiable g₂.differentiable x
  rw [Pi.add_apply, collision_eq_divergence, h, divergence_add (fluxS hγ f g₁).differentiableAt
    (fluxS hγ f g₂).differentiableAt, ← landauFlux_schwartz, ← landauFlux_schwartz]
  rfl

/-- **Conservation of mass**: `∫ Q(f, g) = 0` on Schwartz functions. -/
theorem integral_collision_schwartz (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) :
    ∫ v, collision γ f g v = 0 := by
  have h := integral_divergence_mul_schwartz (fluxS hγ f g) (ψ := fun _ => (1 : ℝ))
    contDiff_const (C := 1) (k := 0) (fun v => by simp) (fun v => by simp)
  have hg : ∀ v : Vel d, gradient (fun _ : Vel d => (1 : ℝ)) v = 0 := fun v => by
    simp [gradient]
  simp only [mul_one, hg, inner_zero_right, integral_zero, neg_zero] at h
  rw [collision_eq_divergence, landauFlux_schwartz hγ]
  exact h

/-- The integrand of the flux identity: `f(w) Φ(v − w)∇g(v) − g(v) Φ(v − w)∇f(w)`. -/
def fluxKernel (γ : ℝ) (f g : Vel d → ℝ) (v w : Vel d) : Vel d :=
  f w • kernel γ (v - w) (gradient g v) - g v • kernel γ (v - w) (gradient f w)

/-- `fluxKernel γ f g w v` equals `-fluxKernel γ g f v w`. -/
theorem fluxKernel_swap (γ : ℝ) (f g : Vel d → ℝ) (v w : Vel d) :
    fluxKernel γ f g w v = -fluxKernel γ g f v w := by
  have h : w - v = -(v - w) := by abel
  simp only [fluxKernel, h, kernel_neg_left]
  abel

/-- `⟪fluxKernel γ f g v w, v - w⟫` vanishes. -/
theorem inner_fluxKernel_sub (γ : ℝ) (f g : Vel d → ℝ) (v w : Vel d) :
    ⟪fluxKernel γ f g v w, v - w⟫ = 0 := by
  simp only [fluxKernel, inner_sub_left, real_inner_smul_left, inner_kernel_comm,
    kernel_apply_self, inner_zero_right, mul_zero, sub_zero]

/-- If `0 ≤ γ`, then the norm of `fluxKernel γ f g v w` is bounded above by `2 * ((1 + ‖v‖) ^ (γ +
2) * (1 + ‖w‖) ^ (γ + 2)) * (|f w| * ‖gradient g v‖ + |g v| * ‖gradient f w‖)`. -/
theorem norm_fluxKernel_le (hγ : 0 ≤ γ) (f g : Vel d → ℝ) (v w : Vel d) :
    ‖fluxKernel γ f g v w‖ ≤ 2 * ((1 + ‖v‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2)) *
      (|f w| * ‖gradient g v‖ + |g v| * ‖gradient f w‖) := by
  have hb := norm_sub_rpow_le (q := γ + 2) (p := γ + 2) (by linarith) le_rfl v w
  have k1 := norm_kernel_le γ (v - w) (gradient g v)
  have k2 := norm_kernel_le γ (v - w) (gradient f w)
  calc ‖fluxKernel γ f g v w‖
      ≤ |f w| * ‖kernel γ (v - w) (gradient g v)‖ + |g v| * ‖kernel γ (v - w) (gradient f w)‖ := by
        unfold fluxKernel
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |f w| * (2 * ((1 + ‖v‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2)) * ‖gradient g v‖) +
        |g v| * (2 * ((1 + ‖v‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2)) * ‖gradient f w‖) := by
        gcongr
        · exact k1.trans (by gcongr)
        · exact k2.trans (by gcongr)
    _ = _ := by ring

/-- Assume `-1 < γ`, `z` is continuous, and `e` is continuous. Then the map `fun x => kernel γ (z
x) (e x)` is continuous. -/
theorem continuous_kernel_comp (hγ : -1 < γ) {X : Type*} [TopologicalSpace X] {z e : X → Vel d}
    (hz : Continuous z) (he : Continuous e) : Continuous fun x => kernel γ (z x) (e x) := by
  have h : Continuous fun x => kernelCLM γ (z x) (e x) :=
    ((continuous_kernelCLM hγ).comp hz).clm_apply he
  simpa only [kernelCLM_apply] using h

/-- If `0 ≤ γ`, then `fun q : Vel d × Vel d => fluxKernel γ h₁ h₂ q.1 q.2` is continuous. -/
theorem continuous_fluxKernel (hγ : 0 ≤ γ) (h₁ h₂ : 𝓢(Vel d, ℝ)) :
    Continuous fun q : Vel d × Vel d => fluxKernel γ h₁ h₂ q.1 q.2 := by
  have hg1 : Continuous (gradient (⇑h₁)) := (gradS h₁).continuous
  have hg2 : Continuous (gradient (⇑h₂)) := (gradS h₂).continuous
  have hs : Continuous fun q : Vel d × Vel d => q.1 - q.2 := continuous_fst.sub continuous_snd
  have k1 : Continuous fun q : Vel d × Vel d => kernel γ (q.1 - q.2) (gradient h₂ q.1) :=
    continuous_kernel_comp (by linarith) hs (hg2.comp continuous_fst)
  have k2 : Continuous fun q : Vel d × Vel d => kernel γ (q.1 - q.2) (gradient h₁ q.2) :=
    continuous_kernel_comp (by linarith) hs (hg1.comp continuous_snd)
  have a1 : Continuous fun q : Vel d × Vel d => h₁ q.2 := h₁.continuous.comp continuous_snd
  have a2 : Continuous fun q : Vel d × Vel d => h₂ q.1 := h₂.continuous.comp continuous_fst
  exact (a1.smul k1).sub (a2.smul k2)

/-- If `0 ≤ γ`, then `landauFlux γ f g v` is the integral `∫ w, fluxKernel γ f g v w`. -/
theorem landauFlux_eq_integral_fluxKernel (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) (v : Vel d) :
    landauFlux γ f g v = ∫ w, fluxKernel γ f g v w :=
  flux_eq_integral (by linarith) f.differentiable (integrable_weight_mul_schwartz f (by linarith))
    (integrable_weight_mul_norm_gradient_schwartz f (by linarith)) g v

/-- If `0 ≤ γ`, then `fun w => fluxKernel γ f g v w` is integrable. -/
theorem integrable_fluxKernel (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) (v : Vel d) :
    Integrable (fun w => fluxKernel γ f g v w) :=
  (integrable_smul_kernel (by linarith) f.continuous.aestronglyMeasurable
    (integrable_weight_mul_schwartz f (by linarith)) v _).sub
    ((integrable_kernel_gradient (by linarith)
      (integrable_weight_mul_norm_gradient_schwartz f (by linarith)) v).smul (g v))

/-- The weight bound for the collision invariant's gradient `b + 2c v`. -/
theorem norm_quad_grad_le (b : Vel d) (c : ℝ) (v : Vel d) :
    ‖b + (2 * c) • v‖ ≤ (‖b‖ + 2 * |c|) * (1 + ‖v‖) ^ (2 : ℝ) := by
  have h1 : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  have h2 : (1 + ‖v‖) ≤ (1 + ‖v‖) ^ (2 : ℝ) := by
    rw [rpow_two]; nlinarith
  calc ‖b + (2 * c) • v‖ ≤ ‖b‖ + 2 * |c| * ‖v‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    _ ≤ (‖b‖ + 2 * |c|) * (1 + ‖v‖) := by nlinarith [norm_nonneg b, abs_nonneg c, norm_nonneg v]
    _ ≤ _ := by gcongr

/-- The symmetrized double integral vanishes. -/
theorem integrable_uncurry_fluxKernel (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) {b : Vel d} {c : ℝ}
    {p : Vel d → Vel d} {K : Vel d → Vel d → ℝ}
    (hK : K = fun v w => ⟪fluxKernel γ f g v w + fluxKernel γ g f v w, p v⟫)
    (hp : p = fun v => b + (2 * c) • v) :
    Integrable (Function.uncurry K) (volume.prod volume) := by
  obtain ⟨Wt, hWt⟩ : ∃ Wt : Vel d → ℝ, Wt = fun x => (1 + ‖x‖) ^ (γ + 4) := ⟨_, rfl⟩
  have hW : ∀ x : Vel d, 0 ≤ Wt x := fun x => by rw [hWt]; positivity
  have hA : ∀ (h : 𝓢(Vel d, ℝ)), Integrable fun x => Wt x * |h x| := fun h => by
    have := (integrable_weight_mul_schwartz h (p := γ + 4) (by linarith)).norm
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, Real.norm_eq_abs, hWt]
    rw [abs_of_nonneg (by positivity)]
  have hB : ∀ (h : 𝓢(Vel d, ℝ)), Integrable fun x => Wt x * ‖gradient h x‖ := fun h => by
    rw [hWt]; exact integrable_weight_mul_norm_gradient_schwartz h (p := γ + 4) (by linarith)
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = ‖b‖ + 2 * |c| := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  have i1 : Integrable (fun q : Vel d × Vel d => (Wt q.1 * ‖gradient g q.1‖) * (Wt q.2 * |f q.2|))
      (volume.prod volume) := (hB g).mul_prod (hA f)
  have i2 : Integrable (fun q : Vel d × Vel d => (Wt q.1 * |g q.1|) * (Wt q.2 * ‖gradient f q.2‖))
      (volume.prod volume) := (hA g).mul_prod (hB f)
  have i3 : Integrable (fun q : Vel d × Vel d => (Wt q.1 * ‖gradient f q.1‖) * (Wt q.2 * |g q.2|))
      (volume.prod volume) := (hB f).mul_prod (hA g)
  have i4 : Integrable (fun q : Vel d × Vel d => (Wt q.1 * |f q.1|) * (Wt q.2 * ‖gradient g q.2‖))
      (volume.prod volume) := (hA f).mul_prod (hB g)
  have hdom := (((i1.add i2).add (i3.add i4)).const_mul (2 * Cp))
  have hmeas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) := by
    have hc : Continuous fun q : Vel d × Vel d =>
        ⟪fluxKernel γ f g q.1 q.2 + fluxKernel γ g f q.1 q.2, b + (2 * c) • q.1⟫ :=
      ((continuous_fluxKernel hγ f g).add (continuous_fluxKernel hγ g f)).inner
        (continuous_const.add (continuous_fst.const_smul (2 * c)))
    have e : Function.uncurry K = fun q : Vel d × Vel d =>
        ⟪fluxKernel γ f g q.1 q.2 + fluxKernel γ g f q.1 q.2, b + (2 * c) • q.1⟫ := by
      funext q; simp only [Function.uncurry, hK, hp]
    rw [e]; exact hc.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun q => ?_)
  obtain ⟨v, w⟩ := q
  simp only [Function.uncurry_apply_pair, hK, Real.norm_eq_abs, Pi.add_apply]
  have e1 := norm_fluxKernel_le hγ f g v w
  have e2 := norm_fluxKernel_le hγ g f v w
  have ep : ‖p v‖ ≤ Cp * (1 + ‖v‖) ^ (2 : ℝ) := by rw [hp, hCp]; exact norm_quad_grad_le b c v
  have hw1 : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  have hWv : (1 + ‖v‖) ^ (γ + 2) * (1 + ‖v‖) ^ (2 : ℝ) = Wt v := by
    rw [hWt, ← rpow_add (by positivity)]; ring_nf
  have hWw : (1 + ‖w‖) ^ (γ + 2) ≤ Wt w := by
    rw [hWt]; exact rpow_le_rpow_of_exponent_le hw1 (by linarith)
  calc |⟪fluxKernel γ f g v w + fluxKernel γ g f v w, p v⟫|
      ≤ (‖fluxKernel γ f g v w‖ + ‖fluxKernel γ g f v w‖) * ‖p v‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        gcongr; exact norm_add_le _ _
    _ ≤ (2 * ((1 + ‖v‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2)) *
          (|f w| * ‖gradient g v‖ + |g v| * ‖gradient f w‖) +
        2 * ((1 + ‖v‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2)) *
          (|g w| * ‖gradient f v‖ + |f v| * ‖gradient g w‖)) *
        (Cp * (1 + ‖v‖) ^ (2 : ℝ)) := by gcongr
    _ = 2 * Cp * (((1 + ‖v‖) ^ (γ + 2) * (1 + ‖v‖) ^ (2 : ℝ)) * (1 + ‖w‖) ^ (γ + 2) *
          (‖gradient g v‖ * |f w| + |g v| * ‖gradient f w‖ +
            (‖gradient f v‖ * |g w| + |f v| * ‖gradient g w‖))) := by ring
    _ ≤ 2 * Cp * (Wt v * Wt w *
          (‖gradient g v‖ * |f w| + |g v| * ‖gradient f w‖ +
            (‖gradient f v‖ * |g w| + |f v| * ‖gradient g w‖))) := by
        rw [hWv]; gcongr
        exact hW v
    _ = _ := by ring

/-- If `0 ≤ γ`, then `∫ v, ⟪landauFlux γ f g v + landauFlux γ g f v, b + (2 * c) • v⟫` vanishes.
-/
theorem integral_inner_flux_add_flux (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) (b : Vel d) (c : ℝ) :
    ∫ v, ⟪landauFlux γ f g v + landauFlux γ g f v, b + (2 * c) • v⟫ = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : Vel d → Vel d, p = fun v => b + (2 * c) • v := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Vel d → Vel d → ℝ,
      K = fun v w => ⟪fluxKernel γ f g v w + fluxKernel γ g f v w, p v⟫ := ⟨_, rfl⟩
  have hin : ∀ v, ⟪landauFlux γ f g v + landauFlux γ g f v, b + (2 * c) • v⟫ =
      ∫ w, K v w := by
    intro v
    rw [landauFlux_eq_integral_fluxKernel hγ, landauFlux_eq_integral_fluxKernel hγ,
      ← integral_add (integrable_fluxKernel hγ f g v) (integrable_fluxKernel hγ g f v),
      real_inner_comm, show b + (2 * c) • v = p v by rw [hp],
      ← integral_inner (𝕜 := ℝ) (f := fun w => fluxKernel γ f g v w + fluxKernel γ g f v w)
        ((integrable_fluxKernel hγ f g v).add (integrable_fluxKernel hγ g f v)) (p v), hK]
    simp only [real_inner_comm]
  have hsym : ∀ v w, K v w + K w v = 0 := by
    intro v w
    simp only [hK, fluxKernel_swap γ f g w v, fluxKernel_swap γ g f w v]
    have e : p w - p v = (2 * c) • (w - v) := by simp only [hp, smul_sub]; abel
    have h1 := inner_fluxKernel_sub γ f g w v
    have h2 := inner_fluxKernel_sub γ g f w v
    rw [show -fluxKernel γ g f w v + -fluxKernel γ f g w v =
      -(fluxKernel γ f g w v + fluxKernel γ g f w v) by abel, inner_neg_left, neg_add_eq_sub,
      ← inner_sub_right, e, real_inner_smul_right, inner_add_left, h1, h2]
    ring
  have hKi : Integrable (Function.uncurry K) (volume.prod volume) :=
    integrable_uncurry_fluxKernel hγ f g hK hp
  calc ∫ v, ⟪landauFlux γ f g v + landauFlux γ g f v, b + (2 * c) • v⟫
      = ∫ v, ∫ w, K v w := integral_congr_ae (Eventually.of_forall hin)
    _ = 1 / 2 * ∫ v, ∫ w, (K v w + K w v) := integral_integral_eq_half_symm hKi
    _ = 0 := by simp [hsym]

/-- **Conservation of momentum and energy** for the symmetrized operator:
`∫ (Q(f, g) + Q(g, f)) ψ = 0` for every collision invariant `ψ` (Schwartz `f`, `g`). -/
theorem integral_collision_add_mul_schwartz (hγ : 0 ≤ γ) (f g : 𝓢(Vel d, ℝ)) {ψ : Vel d → ℝ}
    (hψ : IsCollisionInvariant ψ) :
    ∫ v, (collision γ f g v + collision γ g f v) * ψ v = 0 := by
  obtain ⟨a, b, c, hψ⟩ := hψ
  have hψe : ψ = fun x => a + ⟪b, x⟫ + c * ‖x‖ ^ 2 := funext hψ
  subst hψe
  have hgrad : ∀ v, gradient (fun x : Vel d => a + ⟪b, x⟫ + c * ‖x‖ ^ 2) v = b + (2 * c) • v :=
    fun v => (hasGradientAt_quadratic a b c v).gradient
  have hsum : ∀ v, collision γ f g v + collision γ g f v =
      divergence (fluxS hγ f g + fluxS hγ g f) v := by
    intro v
    rw [collision_eq_divergence, collision_eq_divergence, landauFlux_schwartz hγ,
      landauFlux_schwartz hγ, ← divergence_add (fluxS hγ f g).differentiableAt
        (fluxS hγ g f).differentiableAt]
    rfl
  set C := |a| + ‖b‖ + 2 * |c| + 1 with hC
  have hC0 : 0 ≤ ‖b‖ + 2 * |c| := by positivity
  have hψc : ContDiff ℝ 1 fun x : Vel d => a + ⟪b, x⟫ + c * ‖x‖ ^ 2 := by
    have : ContDiff ℝ 1 fun x : Vel d => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
    exact (contDiff_const.add (contDiff_const.inner ℝ contDiff_id)).add (contDiff_const.mul this)
  have h := integral_divergence_mul_schwartz (fluxS hγ f g + fluxS hγ g f) hψc (C := C) (k := 2)
    (fun v => by
      have h1 : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
      have hbv : |⟪b, v⟫| ≤ ‖b‖ * ‖v‖ := abs_real_inner_le_norm b v
      calc |a + ⟪b, v⟫ + c * ‖v‖ ^ 2| ≤ |a| + ‖b‖ * ‖v‖ + |c| * ‖v‖ ^ 2 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖v‖ ^ 2)]
            gcongr; exact (abs_add_le _ _).trans (by gcongr)
        _ ≤ C * (1 + ‖v‖) ^ 2 := by
            rw [hC]; nlinarith [norm_nonneg v, abs_nonneg a, norm_nonneg b, abs_nonneg c,
              mul_nonneg (norm_nonneg b) (norm_nonneg v), mul_nonneg (abs_nonneg c)
                (sq_nonneg ‖v‖), mul_nonneg (abs_nonneg a) (norm_nonneg v)])
    (fun v => by
      have h1 : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
      rw [show ‖fderiv ℝ (fun x : Vel d => a + ⟪b, x⟫ + c * ‖x‖ ^ 2) v‖ =
        ‖gradient (fun x : Vel d => a + ⟪b, x⟫ + c * ‖x‖ ^ 2) v‖ by
          rw [gradient, LinearIsometryEquiv.norm_map], hgrad]
      refine (norm_quad_grad_le b c v).trans ?_
      rw [rpow_two]
      gcongr
      rw [hC]; linarith [abs_nonneg a])
  simp_rw [hsum]
  rw [h, neg_eq_zero, ← integral_inner_flux_add_flux hγ f g b c]
  congr 1; funext v
  rw [hgrad, add_apply, landauFlux_schwartz hγ, landauFlux_schwartz hγ]

end SchwartzCollision

/-! ### Rotation invariance -/

section Rotation

variable {γ : ℝ} (R : Vel d ≃ₗᵢ[ℝ] Vel d)

/-- `perpProj (R z) (R e)` equals `R (perpProj z e)`. -/
theorem perpProj_map (z e : Vel d) : perpProj (R z) (R e) = R (perpProj z e) := by
  simp only [perpProj, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map, map_sub,
    map_smul]

/-- `kernel γ (R z) (R e)` equals `R (kernel γ z e)`. -/
theorem kernel_map (z e : Vel d) : kernel γ (R z) (R e) = R (kernel γ z e) := by
  simp only [kernel, perpProj_map, LinearIsometryEquiv.norm_map, map_smul]

/-- `kernelDiv γ (R z)` equals `R (kernelDiv γ z)`. -/
theorem kernelDiv_map (z : Vel d) : kernelDiv γ (R z) = R (kernelDiv γ z) := by
  simp only [kernelDiv, LinearIsometryEquiv.norm_map, map_smul]

/-- `∫ x, φ (R x)` is the integral `∫ x, φ x`. -/
theorem integral_comp_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Vel d → E) : ∫ x, φ (R x) = ∫ x, φ x :=
  R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding φ

/-- `diffMatrix γ (fun w => f (R w)) v e` equals `R.symm (diffMatrix γ f (R v) (R e))`. -/
theorem diffMatrix_comp_linearIsometryEquiv (f : Vel d → ℝ) (v e : Vel d) :
    diffMatrix γ (fun w => f (R w)) v e = R.symm (diffMatrix γ f (R v) (R e)) := by
  unfold diffMatrix
  rw [← integral_comp_linearIsometryEquiv R.symm]
  have h : ∀ u, f (R (R.symm u)) • kernel γ (v - R.symm u) e =
      R.symm (f u • kernel γ (R v - u) (R e)) := fun u => by
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, ← kernel_map R.symm, map_sub,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  simp_rw [h]
  exact R.symm.toLinearIsometry.integral_comp_comm _

/-- `drift γ (fun w => f (R w)) v` equals `R.symm (drift γ f (R v))`. -/
theorem drift_comp_linearIsometryEquiv (f : Vel d → ℝ) (v : Vel d) :
    drift γ (fun w => f (R w)) v = R.symm (drift γ f (R v)) := by
  unfold drift
  rw [← integral_comp_linearIsometryEquiv R.symm]
  have h : ∀ u, f (R (R.symm u)) • kernelDiv γ (v - R.symm u) =
      R.symm (f u • kernelDiv γ (R v - u)) := fun u => by
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, ← kernelDiv_map R.symm, map_sub,
      LinearIsometryEquiv.symm_apply_apply]
  simp_rw [h]
  exact R.symm.toLinearIsometry.integral_comp_comm _

/-- The Fréchet derivative of `fun w => g (R w)` at `v` equals `(fderiv ℝ g (R v)).comp (R : Vel d
→L[ℝ] Vel d)`. -/
theorem fderiv_comp_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Vel d → E) (v : Vel d) :
    fderiv ℝ (fun w => g (R w)) v = (fderiv ℝ g (R v)).comp (R : Vel d →L[ℝ] Vel d) :=
  R.toContinuousLinearEquiv.comp_right_fderiv (f := g) (x := v)

/-- The gradient of `fun w => g (R w)` at `v` equals `R.symm (gradient g (R v))`. -/
theorem gradient_comp_linearIsometryEquiv (g : Vel d → ℝ) (v : Vel d) :
    gradient (fun w => g (R w)) v = R.symm (gradient g (R v)) := by
  refine ext_inner_right ℝ fun h => ?_
  rw [inner_gradient_left (f := fun w => g (R w)), fderiv_comp_linearIsometryEquiv,
    ← LinearIsometryEquiv.inner_map_map R, LinearIsometryEquiv.apply_symm_apply,
    inner_gradient_left]
  rfl

/-- `divergence (fun w => R.symm (F (R w))) v` equals `divergence F (R v)`. -/
theorem divergence_comp_linearIsometryEquiv (F : Vel d → Vel d) (v : Vel d) :
    divergence (fun w => R.symm (F (R w))) v = divergence F (R v) := by
  have h1 : fderiv ℝ (fun w => R.symm (F (R w))) v =
      (R.symm : Vel d →L[ℝ] Vel d).comp ((fderiv ℝ F (R v)).comp (R : Vel d →L[ℝ] Vel d)) := by
    rw [show (fun w => R.symm (F (R w))) = R.symm ∘ (fun w => F (R w)) from rfl,
      LinearIsometryEquiv.comp_fderiv, fderiv_comp_linearIsometryEquiv]
  rw [divergence, divergence, h1]
  have h2 : (((R.symm : Vel d →L[ℝ] Vel d).comp ((fderiv ℝ F (R v)).comp
      (R : Vel d →L[ℝ] Vel d)) : Vel d →ₗ[ℝ] Vel d)) =
      R.symm.toLinearEquiv.conj (fderiv ℝ F (R v) : Vel d →ₗ[ℝ] Vel d) := by
    ext x; simp [LinearEquiv.conj_apply]
  rw [h2, LinearMap.trace_conj']

/-- **Rotation invariance** of the Landau operator, unconditionally:
`Q(f ∘ R, g ∘ R) = Q(f, g) ∘ R` for every linear isometry `R`. -/
theorem collision_comp_linearIsometryEquiv (f g : Vel d → ℝ) (v : Vel d) :
    collision γ (fun w => f (R w)) (fun w => g (R w)) v = collision γ f g (R v) := by
  have hF : (fun x => diffMatrix γ (fun w => f (R w)) x (gradient (fun w => g (R w)) x) -
      g (R x) • drift γ (fun w => f (R w)) x) =
      fun x => R.symm (diffMatrix γ f (R x) (gradient g (R x)) - g (R x) • drift γ f (R x)) := by
    funext x
    rw [gradient_comp_linearIsometryEquiv, diffMatrix_comp_linearIsometryEquiv,
      drift_comp_linearIsometryEquiv, LinearIsometryEquiv.apply_symm_apply, map_sub, map_smul]
  rw [collision, hF]
  exact divergence_comp_linearIsometryEquiv R
    (fun y => diffMatrix γ f y (gradient g y) - g y • drift γ f y) v

end Rotation

/-! ### Upper bounds on the Maxwellian diffusion matrix -/

section MaxwellianBounds

variable {γ θ : ℝ}

/-- `⟪A[M](v) ξ, ξ⟫ ≤ C ⟨v⟩^{γ+2} |ξ|²` and `⟪A[M](v) v, v⟫ ≤ C ⟨v⟩^{γ+2}` for
`M = M_{1,0,θ}` (the second since `Φ(v − w)v = Φ(v − w)w`). -/
theorem exists_inner_diffMatrix_maxwellian_le (hγ : 0 ≤ γ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ξ : Vel d,
      ⟪diffMatrix γ (maxwellian 1 0 θ) v ξ, ξ⟫ ≤ C * (1 + ‖v‖) ^ (γ + 2) * ‖ξ‖ ^ 2 ∧
      ⟪diffMatrix γ (maxwellian 1 0 θ) v v, v⟫ ≤ C * (1 + ‖v‖) ^ (γ + 2) := by
  have hM0 : ∀ w, 0 ≤ maxwellian (d := d) 1 0 θ w := fun w => (maxwellian_pos one_pos hθ w).le
  have hMm : Measurable (maxwellian (d := d) 1 0 θ) := continuous_maxwellian.measurable
  have hi1 : Integrable fun w : Vel d => (1 + ‖w - 0‖) ^ (γ + 2) * maxwellian 1 0 θ w :=
    integrable_weight_center_mul_maxwellian hθ (by linarith) 0
  have hi2 : Integrable fun w : Vel d =>
      (1 + ‖w - 0‖) ^ (γ + 2) * (‖w - 0‖ ^ 2 * maxwellian 1 0 θ w) := by
    refine (integrable_weight_center_mul_maxwellian (ρ := 1) hθ (k := γ + 4) (by linarith)
      (0 : Vel d)).mono' (by fun_prop) (Eventually.of_forall fun w => ?_)
    have hW : 0 < 1 + ‖w - 0‖ := by positivity
    have e : (1 + ‖w - 0‖) ^ (γ + 4) = (1 + ‖w - 0‖) ^ (γ + 2) * (1 + ‖w - 0‖) ^ 2 := by
      rw [show γ + 4 = (γ + 2) + 2 by ring, rpow_add hW, rpow_two]
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hM0 w; positivity), e]
    have : ‖w - 0‖ ^ 2 ≤ (1 + ‖w - 0‖) ^ 2 := by gcongr; linarith
    have := hM0 w
    have : 0 ≤ (1 + ‖w - 0‖) ^ (γ + 2) := by positivity
    calc (1 + ‖w - 0‖) ^ (γ + 2) * (‖w - 0‖ ^ 2 * maxwellian 1 0 θ w)
        ≤ (1 + ‖w - 0‖) ^ (γ + 2) * ((1 + ‖w - 0‖) ^ 2 * maxwellian 1 0 θ w) := by gcongr
      _ = _ := by ring
  set I0 := ∫ w : Vel d, (1 + ‖w - 0‖) ^ (γ + 2) * |maxwellian 1 0 θ w| with hI0
  set I2 := ∫ w : Vel d, (1 + ‖w - 0‖) ^ (γ + 2) * (‖w - 0‖ ^ 2 * |maxwellian 1 0 θ w|)
    with hI2
  have hI00 : 0 ≤ I0 := integral_nonneg fun w => by positivity
  have hI20 : 0 ≤ I2 := integral_nonneg fun w => by positivity
  refine ⟨2 * (I0 + I2) + 1, by positivity, fun v ξ => ⟨?_, ?_⟩⟩
  · have h := norm_diffMatrix_le (by linarith) hi1 v ξ
    simp only [sub_zero] at h
    have hv : 0 ≤ (1 + ‖v‖) ^ (γ + 2) := by positivity
    calc ⟪diffMatrix γ (maxwellian 1 0 θ) v ξ, ξ⟫
        ≤ ‖diffMatrix γ (maxwellian 1 0 θ) v ξ‖ * ‖ξ‖ := real_inner_le_norm _ _
      _ ≤ (2 * (1 + ‖v‖) ^ (γ + 2) * ‖ξ‖ * I0) * ‖ξ‖ := by
          gcongr; simpa [hI0] using h
      _ ≤ _ := by
          have : 2 * I0 ≤ 2 * (I0 + I2) + 1 := by linarith
          nlinarith [mul_nonneg hv (sq_nonneg ‖ξ‖)]
  · have h := abs_inner_diffMatrix_sub_le (by linarith) hMm.aestronglyMeasurable hi1 hi2 v
    simp only [sub_zero] at h
    have hv : 0 ≤ (1 + ‖v‖) ^ (γ + 2) := by positivity
    calc ⟪diffMatrix γ (maxwellian 1 0 θ) v v, v⟫
        ≤ |⟪diffMatrix γ (maxwellian 1 0 θ) v v, v⟫| := le_abs_self _
      _ ≤ 2 * (1 + ‖v‖) ^ (γ + 2) * I2 := by simpa [hI2] using h
      _ ≤ _ := by
          have : 2 * I2 ≤ 2 * (I0 + I2) + 1 := by linarith
          nlinarith

/-- `∫ (1 + |v|)^p (g² + |Dg|²) < ∞` for Schwartz `g`. -/
theorem integrable_weight_mul_sq_and_sq_schwartz (g : 𝓢(Vel d, ℝ)) {p : ℝ} (hp : 0 ≤ p) :
    (Integrable fun v => (1 + ‖v‖) ^ p * g v ^ 2) ∧
      Integrable fun v => (1 + ‖v‖) ^ p * ‖fderiv ℝ g v‖ ^ 2 := by
  obtain ⟨S, hS0, hS⟩ := SchwartzMap.exists_one_add_pow_mul_le g 0
  obtain ⟨S', hS0', hS'⟩ := SchwartzMap.exists_one_add_pow_mul_le
    (SchwartzMap.fderivCLM ℝ (Vel d) ℝ g) 0
  simp only [pow_zero, one_mul] at hS hS'
  have h1 : Integrable fun v => (1 + ‖v‖) ^ p * g v ^ 2 := by
    refine (((integrable_weight_mul_schwartz g hp).norm).const_mul S).mono' (by fun_prop)
      (Eventually.of_forall fun v => ?_)
    have hv : 0 ≤ (1 + ‖v‖) ^ p := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Real.norm_eq_abs,
      abs_of_nonneg hv, Real.norm_eq_abs, sq]
    have := hS v
    rw [Real.norm_eq_abs] at this
    calc (1 + ‖v‖) ^ p * (g v * g v) ≤ (1 + ‖v‖) ^ p * (|g v| * |g v|) :=
          mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) hv
      _ ≤ (1 + ‖v‖) ^ p * (S * |g v|) := by gcongr
      _ = _ := by ring
  have h2 : Integrable fun v => (1 + ‖v‖) ^ p * ‖fderiv ℝ g v‖ ^ 2 := by
    have hn := integrable_weight_mul_norm_gradient_schwartz g hp
    refine (hn.const_mul S').mono' ?_ (Eventually.of_forall fun v => ?_)
    · exact ((by fun_prop : Continuous fun v : Vel d => (1 + ‖v‖) ^ p).mul
        ((SchwartzMap.fderivCLM ℝ (Vel d) ℝ g).continuous.norm.pow 2)).aestronglyMeasurable
    · have hv : 0 ≤ (1 + ‖v‖) ^ p := by positivity
      have hg : ‖gradient g v‖ = ‖fderiv ℝ g v‖ := by
        rw [gradient, LinearIsometryEquiv.norm_map]
      have := hS' v
      change ‖fderiv ℝ g v‖ ≤ S' at this
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hg, sq]
      calc (1 + ‖v‖) ^ p * (‖fderiv ℝ g v‖ * ‖fderiv ℝ g v‖)
          ≤ (1 + ‖v‖) ^ p * (S' * ‖fderiv ℝ g v‖) := by gcongr
        _ = _ := by ring
  exact ⟨h1, h2⟩

/-- If `0 ≤ p`, then `fun v => (1 + ‖v‖) ^ p * (g v ^ 2 + ‖fderiv ℝ g v‖ ^ 2)` is integrable. -/
theorem integrable_weight_mul_sq_add_sq_schwartz (g : 𝓢(Vel d, ℝ)) {p : ℝ} (hp : 0 ≤ p) :
    Integrable fun v => (1 + ‖v‖) ^ p * (g v ^ 2 + ‖fderiv ℝ g v‖ ^ 2) := by
  obtain ⟨h1, h2⟩ := integrable_weight_mul_sq_and_sq_schwartz g hp
  exact (h1.add h2).congr (Eventually.of_forall fun v => by simp only [mul_add, Pi.add_apply])

/-- `div (g v • v) = d g + ⟪∇g, v⟫`. -/
theorem divergence_smul_id {g : Vel d → ℝ} {v : Vel d} (hg : DifferentiableAt ℝ g v) :
    divergence (fun x => g x • x) v = d * g v + fderiv ℝ g v v := by
  have h : HasFDerivAt (fun x => g x • x)
      (g v • ContinuousLinearMap.id ℝ (Vel d) + (fderiv ℝ g v).smulRight v) v :=
    hg.hasFDerivAt.smul (hasFDerivAt_id v)
  have e : (((fderiv ℝ g v).smulRight v : Vel d →L[ℝ] Vel d) : Vel d →ₗ[ℝ] Vel d) =
      (fderiv ℝ g v : Vel d →ₗ[ℝ] ℝ).smulRight v := by ext x; rfl
  rw [divergence, h.fderiv, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.toLinearMap_smul, map_smul, ContinuousLinearMap.coe_id,
    LinearMap.trace_id, finrank_euclideanSpace_fin, e, LinearMap.trace_smulRight, smul_eq_mul]
  simp only [ContinuousLinearMap.coe_coe]
  ring

/-- **Hardy-type inequality** for Schwartz functions: `d ∫ g² ≤ ∫ (|v|² g² + |∇g|²)`. -/
theorem mul_integral_sq_le_integral_norm_sq_mul_sq_add_schwartz (g : 𝓢(Vel d, ℝ)) :
    (d : ℝ) * ∫ v, g v ^ 2 ≤ ∫ v, (‖v‖ ^ 2 * g v ^ 2 + ‖gradient g v‖ ^ 2) := by
  obtain ⟨S, hS0, hS⟩ := SchwartzMap.exists_one_add_pow_mul_le g 0
  obtain ⟨S', hS0', hS'⟩ := SchwartzMap.exists_one_add_pow_mul_le
    (SchwartzMap.fderivCLM ℝ (Vel d) ℝ g) 0
  simp only [pow_zero, one_mul] at hS hS'
  have hS'' : ∀ v, ‖fderiv ℝ g v‖ ≤ S' := hS'
  have hgn : ∀ v, ‖gradient g v‖ = ‖fderiv ℝ g v‖ := fun v => by
    rw [gradient, LinearIsometryEquiv.norm_map]
  let F : 𝓢(Vel d, Vel d) := SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    (Function.HasTemperateGrowth.id' (E := Vel d)) g
  have hF : ∀ v, F v = g v • v := fun v => rfl
  have hFe : (⇑F) = fun x => g x • x := funext hF
  have hibp := integral_divergence_mul_schwartz F (ψ := g) (g.smooth 1) (C := max S S') (k := 0)
    (fun v => by simpa using (hS v).trans (le_max_left _ _))
    (fun v => by simpa using (hS'' v).trans (le_max_right _ _))
  rw [hFe] at hibp
  simp only [divergence_smul_id g.differentiableAt, real_inner_smul_left] at hibp
  have i1 : Integrable fun v => g v ^ 2 :=
    integrable_of_le_schwartz (C := S) (k := 0) (by fun_prop) g fun v => by
      rw [pow_zero, mul_one, abs_of_nonneg (sq_nonneg _), sq]
      have := hS v
      have h0 := norm_nonneg (g v)
      rw [Real.norm_eq_abs] at this ⊢
      calc g v * g v ≤ |g v| * |g v| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ S * |g v| := by gcongr
  have i2 : Integrable fun v => g v * ⟪v, gradient g v⟫ := by
    refine integrable_of_le_schwartz (C := S') (k := 1)
      (g.continuous.mul (continuous_id.inner (gradS g).continuous)).aestronglyMeasurable g
      fun v => ?_
    rw [abs_mul, pow_one, ← Real.norm_eq_abs (g v)]
    have h1 : |⟪v, gradient g v⟫| ≤ S' * (1 + ‖v‖) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hgn]
      nlinarith [hS'' v, norm_nonneg v, norm_nonneg (fderiv ℝ g v)]
    nlinarith [norm_nonneg (g v)]
  have e : ∀ v, (d * g v + fderiv ℝ g v v) * g v = d * g v ^ 2 + g v * ⟪v, gradient g v⟫ := by
    intro v; rw [← inner_gradient_left, real_inner_comm]; ring
  have e2 : ∀ v, g v * ⟪v, gradient g v⟫ = g v * fderiv ℝ g v v := fun v => by
    rw [real_inner_comm, inner_gradient_left]
  simp only [e] at hibp
  rw [integral_add (i1.const_mul _) i2, integral_const_mul] at hibp
  have hid : (d : ℝ) * ∫ v, g v ^ 2 = -(2 * ∫ v, g v * ⟪v, gradient g v⟫) := by
    have : ∫ v, g v * fderiv ℝ g v v = ∫ v, g v * ⟪v, gradient g v⟫ := by simp only [e2]
    have h3 : ∫ v, g v * ⟪v, gradient g v⟫ = ∫ v, g v * fderiv ℝ g v v := by simp only [e2]
    linarith [hibp]
  have i3 : Integrable fun v => ‖v‖ ^ 2 * g v ^ 2 + ‖gradient g v‖ ^ 2 := by
    obtain ⟨j1, j2⟩ := integrable_weight_mul_sq_and_sq_schwartz g (p := 2) (by norm_num)
    refine (j1.add (integrable_weight_mul_sq_and_sq_schwartz g (p := 0) le_rfl).2).mono'
      ((by fun_prop : Continuous fun v : Vel d => ‖v‖ ^ 2 * g v ^ 2).add
        ((gradS g).continuous.norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hgn]
    simp only [Pi.add_apply, rpow_zero, one_mul]
    gcongr
    rw [rpow_two]
    gcongr
    linarith
  rw [hid, ← integral_const_mul, ← integral_neg]
  refine integral_mono (i2.const_mul 2).neg i3 fun v => ?_
  have hX : |⟪v, gradient g v⟫| ≤ ‖v‖ * ‖gradient g v‖ := abs_real_inner_le_norm _ _
  have h1 : -(2 * (g v * ⟪v, gradient g v⟫)) ≤ 2 * (|g v| * |⟪v, gradient g v⟫|) := by
    rw [← abs_mul]; linarith [neg_abs_le (g v * ⟪v, gradient g v⟫)]
  have h2 : 2 * (|g v| * |⟪v, gradient g v⟫|) ≤ 2 * (|g v| * (‖v‖ * ‖gradient g v‖)) := by
    gcongr
  have h3 := sq_nonneg (|g v| * ‖v‖ - ‖gradient g v‖)
  have h4 : |g v| ^ 2 = g v ^ 2 := sq_abs _
  simp only
  nlinarith

end MaxwellianBounds

end KineticTheory.Landau
