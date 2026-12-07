import Mathlib
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform

/-! ## L456: Schwartz-valued families: complex Gaussians, the Schwartz jet space, differentiability of exponential families in the Schwartz topology, Schwartz-valued parametric integrals, translations and reflections -/

/-!
Apparatus for parameter-dependent Schwartz functions `p ↦ f_p ∈ 𝓢(V, ℂ)`:

* `ComplexGaussianSchwartz.gaussianS` — the complex Gaussian `x ↦ e^{−b‖x‖²}`, `Re b > 0`, as a
  Schwartz function, with its Fourier transform `fourier_gaussianS`;
* `SchwartzRef.HasSchwartzFDerivAt` — Fréchet differentiability of a Schwartz-valued map in the
  Schwartz topology; `ExpFamily.hasSchwartzFDerivAt_exp` — the exponential family
  `p ↦ e^{Λ_ξ p} f(ξ)` (`Λ_ξ` linear in `p`, of temperate growth in `ξ`) is differentiable;
* `SchwartzJetSpace`, `SchwartzRef.jetCLM` — the weighted jets of a Schwartz function in a Banach
  space, through which Schwartz-valued integrals are built;
* `SchwartzRef.SchwartzIntegrable`, `SchwartzRef.schwartzIntegral` — integrals `∫ F x dx ∈ 𝓢` of
  Schwartz-valued families, commuting with continuous linear functionals (`clm_schwartzIntegral`);
* `FourierSchwartz.translate`, `TemperedConvolution.reflect` — translation and reflection of
  Schwartz functions and their Fourier transforms.

Ported from the reference snapshot (`PDE/Background/HarmonicAnalysis/FourierTransformSchwartz.lean`,
`SchwartzComplexGaussian.lean`, `SchwartzParameterDerivative.lean`, `SchwartzExponentialFamily.lean`,
`SchwartzParametricIntegral.lean`, `SchwartzTranslationModulation.lean`,
`TemperedConvolutionSchwartz.lean`); the reference namespace `SchwartzMap` (reference additions only)
is renamed `SchwartzRef`.
-/

noncomputable section

/-! ### From `PDE/Background/HarmonicAnalysis/FourierTransformSchwartz.lean` -/
namespace Library
open Real MeasureTheory SchwartzMap
open scoped FourierTransform RealInnerProductSpace LineDeriv ComplexConjugate
namespace FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
section Symmetries
/-- Translation: `𝓕 (f(· + a)) (ξ) = e^{2πi⟪a,ξ⟫} 𝓕f(ξ)`. -/
theorem fourier_comp_add_apply (f : V → E) (a ξ : V) :
    𝓕 (fun x => f (x + a)) ξ = 𝐞 ⟪a, ξ⟫ • 𝓕 f ξ :=
  congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 (volume : Measure V) (innerₗ V) f a) ξ
end Symmetries
end FourierSchwartz
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/SchwartzComplexGaussian.lean` -/
namespace Library
open Real MeasureTheory SchwartzMap
open scoped FourierTransform ContDiff
namespace ComplexGaussianSchwartz
/-- `h_b(u) = exp(−b u)`, `u ∈ ℝ`. -/
def expNeg (b : ℂ) (u : ℝ) : ℂ := Complex.exp (-b * u)
/-- The derivative of `expNeg b` at `u` is `-b * Complex.exp (-b * u)`. -/
theorem hasDerivAt_expNeg (b : ℂ) (u : ℝ) :
    HasDerivAt (expNeg b) (-b * Complex.exp (-b * u)) u := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.exp (-b * w))
      (Complex.exp (-b * (u : ℂ)) * (-b)) (u : ℂ) := by
    have h := ((hasDerivAt_id' (u : ℂ)).const_mul (-b)).cexp
    simpa using h
  have h2 := h1.comp_ofReal
  have h3 : HasDerivAt (fun y : ℝ => Complex.exp (-b * (y : ℂ)))
      (Complex.exp (-b * (u : ℂ)) * (-b)) u := h2
  unfold expNeg
  convert h3 using 1
  ring
/-- The derivative of order `n` of `expNeg b` is given pointwise by `fun u : ℝ => (-b) ^ n *
Complex.exp (-b * u)`. -/
theorem iteratedDeriv_expNeg (b : ℂ) (n : ℕ) :
    iteratedDeriv n (expNeg b) = fun u : ℝ => (-b) ^ n * Complex.exp (-b * u) := by
  induction n with
  | zero =>
    funext u
    simp [expNeg]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have h : HasDerivAt (fun u : ℝ => (-b) ^ n * expNeg b u)
        ((-b) ^ n * (-b * Complex.exp (-b * u))) u := (hasDerivAt_expNeg b u).const_mul _
    have e : (fun u : ℝ => (-b) ^ n * Complex.exp (-b * u)) =
        fun u : ℝ => (-b) ^ n * expNeg b u := rfl
    rw [e, h.deriv]
    ring
/-- `expNeg b` is smooth. -/
theorem contDiff_expNeg (b : ℂ) : ContDiff ℝ ∞ (expNeg b) := by
  have h1 : ContDiff ℝ ∞ (fun u : ℝ => -b * (u : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp h1
/-- If `i ≤ n`, then the norm of `iteratedFDeriv ℝ i (expNeg b) u` is bounded above by `(1 + ‖b‖)
^ n * Real.exp (-b.re * u)`. -/
theorem norm_iteratedFDeriv_expNeg_le (b : ℂ) {n i : ℕ} (hi : i ≤ n) (u : ℝ) :
    ‖iteratedFDeriv ℝ i (expNeg b) u‖ ≤ (1 + ‖b‖) ^ n * Real.exp (-b.re * u) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expNeg]
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_exp]
  have hre : (-b * (u : ℂ)).re = -b.re * u := by
    simp [Complex.mul_re]
  rw [hre]
  gcongr
  calc ‖b‖ ^ i ≤ (1 + ‖b‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
    _ ≤ (1 + ‖b‖) ^ n := pow_le_pow_right₀ (by linarith [norm_nonneg b]) hi
/-- If `0 < β`, then `t ^ (2 * N) * Real.exp (-β * t ^ 2)` is bounded above by `N.factorial / β ^
N`. -/
theorem pow_mul_exp_neg_le {β : ℝ} (hβ : 0 < β) (N : ℕ) (t : ℝ) :
    t ^ (2 * N) * Real.exp (-β * t ^ 2) ≤ N.factorial / β ^ N := by
  have h := Real.pow_div_factorial_le_exp (β * t ^ 2) (by positivity) N
  rw [div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  calc t ^ (2 * N) * Real.exp (-β * t ^ 2) * β ^ N
      = (β * t ^ 2) ^ N * Real.exp (-β * t ^ 2) := by
        rw [mul_pow, pow_mul]
        ring
    _ ≤ Real.exp (β * t ^ 2) * N.factorial * Real.exp (-β * t ^ 2) := by gcongr
    _ = N.factorial := by
        rw [neg_mul, Real.exp_neg, mul_comm (Real.exp _) _, mul_assoc,
          mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
/-- If `0 < β` and `0 ≤ t`, then `(1 + t) ^ N * Real.exp (-β * t ^ 2)` is bounded above by `2 ^ N
* (1 + N.factorial / β ^ N)`. -/
theorem one_add_pow_mul_exp_le {β : ℝ} (hβ : 0 < β) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ N * Real.exp (-β * t ^ 2) ≤ 2 ^ N * (1 + N.factorial / β ^ N) := by
  have h1 : (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ (2 * N)) := by
    rcases le_or_gt t 1 with h | h
    · calc (1 + t) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
        _ ≤ 2 ^ N * (1 + t ^ (2 * N)) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht (2 * N)])
    · calc (1 + t) ^ N ≤ (2 * t) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
        _ = 2 ^ N * t ^ N := mul_pow 2 t N
        _ ≤ 2 ^ N * (1 + t ^ (2 * N)) := by
          gcongr
          calc t ^ N ≤ t ^ (2 * N) := pow_le_pow_right₀ h.le (by omega)
            _ ≤ 1 + t ^ (2 * N) := by linarith
  have h2 := pow_mul_exp_neg_le hβ N t
  have h3 : Real.exp (-β * t ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg t]
  have h4 : 0 ≤ Real.exp (-β * t ^ 2) := (Real.exp_pos _).le
  calc (1 + t) ^ N * Real.exp (-β * t ^ 2)
      ≤ 2 ^ N * (1 + t ^ (2 * N)) * Real.exp (-β * t ^ 2) := by gcongr
    _ = 2 ^ N * (Real.exp (-β * t ^ 2) + t ^ (2 * N) * Real.exp (-β * t ^ 2)) := by ring
    _ ≤ 2 ^ N * (1 + N.factorial / β ^ N) := by gcongr
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- The complex Gaussian `G_b(x) = exp(−b‖x‖²)`. -/
def gaussianFn (b : ℂ) (x : V) : ℂ := Complex.exp (-b * ‖x‖ ^ 2)
omit [InnerProductSpace ℝ V] in
/-- `gaussianFn (V := V) b` equals `expNeg b ∘ (fun x : V => ‖x‖ ^ 2)`. -/
theorem gaussianFn_eq_comp (b : ℂ) :
    gaussianFn (V := V) b = expNeg b ∘ (fun x : V => ‖x‖ ^ 2) := by
  funext x
  simp only [gaussianFn, expNeg, Function.comp_apply]
  push_cast
  rfl
/-- `gaussianFn (V := V) b` is smooth. -/
theorem contDiff_gaussianFn (b : ℂ) : ContDiff ℝ ∞ (gaussianFn (V := V) b) := by
  rw [gaussianFn_eq_comp]
  exact (contDiff_expNeg b).comp (contDiff_norm_sq ℝ)
/-- **Schwartz decay** of the complex Gaussian: `‖x‖^k ‖D^n G_b(x)‖` is bounded. -/
theorem decay_gaussianFn (b : ℂ) (hb : 0 < b.re) (k n : ℕ) :
    ∃ C : ℝ, ∀ x : V, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (gaussianFn b) x‖ ≤ C := by
  obtain ⟨m, C', hC'0, hC'⟩ :=
    (Function.hasTemperateGrowth_norm_sq V).norm_iteratedFDeriv_le_uniform n
  refine ⟨(n.factorial : ℝ) * (1 + ‖b‖) ^ n * (1 + C') ^ n *
    (2 ^ (k + m * n) * (1 + (k + m * n).factorial / b.re ^ (k + m * n))), fun x => ?_⟩
  set D : ℝ := (1 + C') * (1 + ‖x‖) ^ m with hD
  have hD1 : 1 ≤ D := by
    rw [hD]
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg x])
    nlinarith
  have hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (expNeg b) ((fun x : V => ‖x‖ ^ 2) x)‖ ≤
      (1 + ‖b‖) ^ n * Real.exp (-b.re * ‖x‖ ^ 2) := fun i hi =>
    norm_iteratedFDeriv_expNeg_le b hi _
  have hDi : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (fun x : V => ‖x‖ ^ 2) x‖ ≤ D ^ i := by
    intro i hi1 hin
    calc ‖iteratedFDeriv ℝ i (fun x : V => ‖x‖ ^ 2) x‖ ≤ C' * (1 + ‖x‖) ^ m := hC' i hin x
      _ ≤ D := by
          rw [hD]
          have : 0 ≤ (1 + ‖x‖) ^ m := by positivity
          nlinarith
      _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  have hbound := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (contDiff_expNeg b) (contDiff_norm_sq ℝ)
    (WithTop.coe_le_coe.mpr le_top) x hC hDi
  rw [gaussianFn_eq_comp]
  have hkey : ‖x‖ ^ k * (1 + ‖x‖) ^ (m * n) * Real.exp (-b.re * ‖x‖ ^ 2) ≤
      2 ^ (k + m * n) * (1 + (k + m * n).factorial / b.re ^ (k + m * n)) := by
    calc ‖x‖ ^ k * (1 + ‖x‖) ^ (m * n) * Real.exp (-b.re * ‖x‖ ^ 2)
        ≤ (1 + ‖x‖) ^ k * (1 + ‖x‖) ^ (m * n) * Real.exp (-b.re * ‖x‖ ^ 2) := by
          gcongr
          linarith
      _ = (1 + ‖x‖) ^ (k + m * n) * Real.exp (-b.re * ‖x‖ ^ 2) := by rw [pow_add]
      _ ≤ 2 ^ (k + m * n) * (1 + (k + m * n).factorial / b.re ^ (k + m * n)) :=
          one_add_pow_mul_exp_le hb _ (norm_nonneg x)
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (expNeg b ∘ fun x : V => ‖x‖ ^ 2) x‖
      ≤ ‖x‖ ^ k * ((n.factorial : ℝ) * ((1 + ‖b‖) ^ n * Real.exp (-b.re * ‖x‖ ^ 2)) * D ^ n) := by
        gcongr
    _ = (n.factorial : ℝ) * (1 + ‖b‖) ^ n * (1 + C') ^ n *
        (‖x‖ ^ k * (1 + ‖x‖) ^ (m * n) * Real.exp (-b.re * ‖x‖ ^ 2)) := by
        rw [hD, mul_pow, ← pow_mul]
        ring
    _ ≤ (n.factorial : ℝ) * (1 + ‖b‖) ^ n * (1 + C') ^ n *
        (2 ^ (k + m * n) * (1 + (k + m * n).factorial / b.re ^ (k + m * n))) := by
        gcongr
/-- The complex Gaussian `x ↦ exp(−b‖x‖²)`, `Re b > 0`, as a Schwartz function. -/
def gaussianS (b : ℂ) (hb : 0 < b.re) : 𝓢(V, ℂ) where
  toFun := gaussianFn b
  smooth' := contDiff_gaussianFn b
  decay' := decay_gaussianFn b hb
/-- If `0 < b.re`, then `gaussianS b hb x` equals `Complex.exp (-b * ‖x‖ ^ 2)`. -/
@[simp] theorem gaussianS_apply (b : ℂ) (hb : 0 < b.re) (x : V) :
    gaussianS b hb x = Complex.exp (-b * ‖x‖ ^ 2) := rfl
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
end ComplexGaussianSchwartz
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/SchwartzParameterDerivative.lean` -/
namespace Library
open Filter Asymptotics Topology
open scoped SchwartzMap
namespace SchwartzRef
open SchwartzMap
variable {E F G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
/-- A continuous linear map out of the Schwartz space is controlled by finitely many Schwartz
seminorms: `‖T φ‖ ≤ C ∑_{(k,n) ∈ s} p_{k,n}(φ)`. -/
theorem exists_finset_seminorm_bound (T : 𝓢(E, F) →L[ℝ] G) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ φ : 𝓢(E, F), ‖T φ‖ ≤ C * ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 φ := by
  set q : Seminorm ℝ 𝓢(E, F) := (normSeminorm ℝ G).comp (T : 𝓢(E, F) →ₗ[ℝ] G) with hq
  have hq_apply : ∀ φ, q φ = ‖T φ‖ := fun φ => rfl
  have hqc : Continuous q := by
    have : (q : 𝓢(E, F) → ℝ) = fun φ => ‖T φ‖ := funext hq_apply
    rw [this]
    exact T.continuous.norm
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ E F) q hqc
  refine ⟨s, C, C.coe_nonneg, fun φ => ?_⟩
  have h1 : q φ ≤ (C : ℝ) * (s.sup (schwartzSeminormFamily ℝ E F)) φ := by
    have := hC φ
    rwa [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul] at this
  have h2 : (s.sup (schwartzSeminormFamily ℝ E F)) φ ≤
      ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 φ :=
    Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun i _ => apply_nonneg _ _) fun i hi =>
      Finset.single_le_sum (f := fun j : ℕ × ℕ => SchwartzMap.seminorm ℝ j.1 j.2 φ)
        (fun j _ => apply_nonneg _ _) hi
  rw [← hq_apply]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 C.coe_nonneg)
/-- `Φ : P → 𝓢(E, F)` is differentiable at `x₀` **in the Schwartz topology**, with derivative
`Φ'`: the remainder `Φ(x₀ + h) − Φ x₀ − Φ' h` is `o(‖h‖)` in every Schwartz seminorm. -/
def HasSchwartzFDerivAt (Φ : P → 𝓢(E, F)) (Φ' : P →L[ℝ] 𝓢(E, F)) (x₀ : P) : Prop :=
  ∀ k n : ℕ,
    (fun h : P => SchwartzMap.seminorm ℝ k n (Φ (x₀ + h) - Φ x₀ - Φ' h)) =o[𝓝 0] fun h => ‖h‖
/-- **Differentiating a tempered functional along a Schwartz-differentiable family.** -/
theorem HasSchwartzFDerivAt.hasFDerivAt_clm_apply {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)}
    {x₀ : P} (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (T : 𝓢(E, F) →L[ℝ] G) :
    HasFDerivAt (fun x => T (Φ x)) (T.comp Φ') x₀ := by
  obtain ⟨s, C, hC0, hC⟩ := exists_finset_seminorm_bound T
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsum : (fun h : P => ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 (Φ (x₀ + h) - Φ x₀ - Φ' h))
      =o[𝓝 0] fun h => ‖h‖ :=
    IsLittleO.sum fun i _ => hΦ i.1 i.2
  have hbound : (fun h : P => T (Φ (x₀ + h)) - T (Φ x₀) - (T.comp Φ') h)
      =O[𝓝 0] fun h => ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 (Φ (x₀ + h) - Φ x₀ - Φ' h) := by
    refine IsBigO.of_bound C (Eventually.of_forall fun h => ?_)
    rw [ContinuousLinearMap.comp_apply, ← map_sub, ← map_sub, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => apply_nonneg _ _)]
    exact hC _
  exact (hbound.trans_isLittleO hsum).of_norm_right
variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
/-- **Stability under continuous linear maps of Schwartz space**: if `Φ` is Schwartz-differentiable
with derivative `Φ'` and `A : 𝓢(E, F) →L[ℝ] 𝓢(E', F')` (a derivative, a multiplication by a
polynomial, the Fourier transform, …), then `A ∘ Φ` is Schwartz-differentiable with derivative
`A ∘ Φ'`. -/
theorem HasSchwartzFDerivAt.comp_clm {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)} {x₀ : P}
    (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (A : 𝓢(E, F) →L[ℝ] 𝓢(E', F')) :
    HasSchwartzFDerivAt (fun x => A (Φ x)) (A.comp Φ') x₀ := by
  intro k n
  -- `p_{k,n} ∘ A` is a continuous seminorm, hence bounded by finitely many seminorms of `𝓢(E, F)`
  set q : Seminorm ℝ 𝓢(E, F) := (SchwartzMap.seminorm ℝ k n).comp (A : 𝓢(E, F) →ₗ[ℝ] 𝓢(E', F'))
    with hq
  have hq_apply : ∀ φ, q φ = SchwartzMap.seminorm ℝ k n (A φ) := fun φ => rfl
  have hqc : Continuous q := by
    have : (q : 𝓢(E, F) → ℝ) = fun φ => SchwartzMap.seminorm ℝ k n (A φ) := funext hq_apply
    rw [this]
    exact ((schwartz_withSeminorms ℝ E' F').continuous_seminorm (k, n)).comp A.continuous
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ E F) q hqc
  have hsum : (fun h : P => ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 (Φ (x₀ + h) - Φ x₀ - Φ' h))
      =o[𝓝 0] fun h => ‖h‖ :=
    IsLittleO.sum fun i _ => hΦ i.1 i.2
  have hbound : (fun h : P => SchwartzMap.seminorm ℝ k n (A (Φ (x₀ + h)) - A (Φ x₀) - (A.comp Φ') h))
      =O[𝓝 0] fun h => ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 (Φ (x₀ + h) - Φ x₀ - Φ' h) := by
    refine IsBigO.of_bound C (Eventually.of_forall fun h => ?_)
    set ψ := Φ (x₀ + h) - Φ x₀ - Φ' h with hψ
    have e1 : ‖SchwartzMap.seminorm ℝ k n (A (Φ (x₀ + h)) - A (Φ x₀) - (A.comp Φ') h)‖ = q ψ := by
      rw [ContinuousLinearMap.comp_apply, ← map_sub, ← map_sub, Real.norm_of_nonneg (apply_nonneg _ _)]
      rfl
    have e2 : ‖∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 ψ‖ =
        ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 ψ :=
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => apply_nonneg _ _)
    rw [e1, e2]
    have h1 : q ψ ≤ (C : ℝ) * (s.sup (schwartzSeminormFamily ℝ E F)) ψ := by
      have := hC ψ
      rwa [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul] at this
    have h2 : (s.sup (schwartzSeminormFamily ℝ E F)) ψ ≤
        ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 ψ :=
      Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun i _ => apply_nonneg _ _) fun i hi =>
        Finset.single_le_sum (f := fun j : ℕ × ℕ => SchwartzMap.seminorm ℝ j.1 j.2 ψ)
          (fun j _ => apply_nonneg _ _) hi
    exact h1.trans (mul_le_mul_of_nonneg_left h2 C.coe_nonneg)
  exact hbound.trans_isLittleO hsum
end SchwartzRef
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/SchwartzExponentialFamily.lean` -/
namespace Library
open Filter Asymptotics Topology
open scoped SchwartzMap ContDiff
namespace ExpFamily
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
/-- If `Λ.HasTemperateGrowth`, then `(fun ξ => Λ ξ v).HasTemperateGrowth`. -/
theorem hasTemperateGrowth_clm_apply (Λ : E → P →L[ℝ] ℂ) (hΛ : Λ.HasTemperateGrowth) (v : P) :
    (fun ξ => Λ ξ v).HasTemperateGrowth := by
  have : (fun ξ => Λ ξ v) = (ContinuousLinearMap.apply ℝ ℂ v) ∘ Λ := by
    funext ξ
    rfl
  rw [this]
  exact (ContinuousLinearMap.apply ℝ ℂ v).hasTemperateGrowth.comp hΛ
variable [FiniteDimensional ℝ P]
/-- The candidate derivative of an exponential family, as a linear map: `v ↦ (Λ · v) ψ`. -/
noncomputable def expFamilyDerivLM (Λ : E → P →L[ℝ] ℂ) (hΛ : Λ.HasTemperateGrowth)
    (ψ : 𝓢(E, ℂ)) : P →ₗ[ℝ] 𝓢(E, ℂ) where
  toFun v := SchwartzMap.smulLeftCLM ℂ (fun ξ => Λ ξ v) ψ
  map_add' v w := by
    ext ξ
    have h1 := SchwartzMap.smulLeftCLM_apply_apply (F := ℂ)
      (hasTemperateGrowth_clm_apply Λ hΛ (v + w)) ψ ξ
    have h2 := SchwartzMap.smulLeftCLM_apply_apply (F := ℂ) (hasTemperateGrowth_clm_apply Λ hΛ v) ψ ξ
    have h3 := SchwartzMap.smulLeftCLM_apply_apply (F := ℂ) (hasTemperateGrowth_clm_apply Λ hΛ w) ψ ξ
    rw [SchwartzMap.add_apply, h1, h2, h3, map_add, add_smul]
  map_smul' a v := by
    ext ξ
    have h1 := SchwartzMap.smulLeftCLM_apply_apply (F := ℂ)
      (hasTemperateGrowth_clm_apply Λ hΛ (a • v)) ψ ξ
    have h2 := SchwartzMap.smulLeftCLM_apply_apply (F := ℂ) (hasTemperateGrowth_clm_apply Λ hΛ v) ψ ξ
    rw [RingHom.id_apply, SchwartzMap.smul_apply, h1, h2, map_smul, smul_eq_mul, smul_eq_mul,
      Complex.real_smul, Complex.real_smul]
    ring
/-- The candidate derivative of an exponential family: `v ↦ (Λ · v) ψ`. -/
noncomputable def expFamilyDeriv (Λ : E → P →L[ℝ] ℂ) (hΛ : Λ.HasTemperateGrowth)
    (ψ : 𝓢(E, ℂ)) : P →L[ℝ] 𝓢(E, ℂ) :=
  LinearMap.toContinuousLinearMap (expFamilyDerivLM Λ hΛ ψ)
end ExpFamily
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/SchwartzParametricIntegral.lean` -/
namespace Library
open MeasureTheory Filter Topology Asymptotics
open scoped SchwartzMap ContDiff BoundedContinuousFunction
namespace SchwartzRef
open SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The bounded continuous field obtained by multiplying the $n$th derivative of a Schwartz
function by $1+‖y‖^K$. -/
noncomputable def weightedJet (K n : ℕ) (ψ : 𝓢(E, ℂ)) : E →ᵇ (E [×n]→L[ℝ] ℂ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => (1 + ‖y‖ ^ K) • iteratedFDeriv ℝ n ψ y)
    ((continuous_const.add (continuous_norm.pow K)).smul
      ((ψ.smooth n).continuous_iteratedFDeriv le_rfl))
    (SchwartzMap.seminorm ℝ 0 n ψ + SchwartzMap.seminorm ℝ K n ψ)
    (fun y => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul]
      exact add_le_add (norm_iteratedFDeriv_le_seminorm ℝ ψ n y) (le_seminorm ℝ K n ψ y))
/-- `weightedJet K n ψ y` equals `(1 + ‖y‖ ^ K) • iteratedFDeriv ℝ n ψ y`. -/
theorem weightedJet_apply (K n : ℕ) (ψ : 𝓢(E, ℂ)) (y : E) :
    weightedJet K n ψ y = (1 + ‖y‖ ^ K) • iteratedFDeriv ℝ n ψ y := rfl
/-- The norm of `weightedJet K n ψ` is bounded above by `SchwartzMap.seminorm ℝ 0 n ψ +
SchwartzMap.seminorm ℝ K n ψ`. -/
theorem norm_weightedJet_le (K n : ℕ) (ψ : 𝓢(E, ℂ)) :
    ‖weightedJet K n ψ‖ ≤ SchwartzMap.seminorm ℝ 0 n ψ + SchwartzMap.seminorm ℝ K n ψ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun y => ?_
  rw [weightedJet_apply, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul]
  exact add_le_add (norm_iteratedFDeriv_le_seminorm ℝ ψ n y) (le_seminorm ℝ K n ψ y)
/-- `weightedJet K n` preserves addition. -/
theorem weightedJet_add (K n : ℕ) (ψ₁ ψ₂ : 𝓢(E, ℂ)) :
    weightedJet K n (ψ₁ + ψ₂) = weightedJet K n ψ₁ + weightedJet K n ψ₂ := by
  ext y
  simp only [weightedJet_apply, BoundedContinuousFunction.coe_add, Pi.add_apply]
  have h : ⇑(ψ₁ + ψ₂) = ⇑ψ₁ + ⇑ψ₂ := rfl
  rw [h, iteratedFDeriv_add_apply ((ψ₁.smooth n).contDiffAt) ((ψ₂.smooth n).contDiffAt),
    smul_add]
/-- `weightedJet K n` preserves scalar multiplication. -/
theorem weightedJet_smul (K n : ℕ) (c : ℂ) (ψ : 𝓢(E, ℂ)) :
    weightedJet K n (c • ψ) = c • weightedJet K n ψ := by
  ext y
  simp only [weightedJet_apply, BoundedContinuousFunction.coe_smul]
  have h : ⇑(c • ψ) = c • ⇑ψ := rfl
  rw [h, iteratedFDeriv_const_smul_apply ((ψ.smooth n).contDiffAt), smul_comm]
end SchwartzRef
/-- The Banach space of finite weighted jets `(D^n ψ weighted by (1 + ‖y‖^K))_{n ≤ N}`.  (A `def`,
so that all algebraic instances are derived from the normed-space structure declared below.) -/
def SchwartzJetSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) : Type _ :=
  Π n : Fin (N + 1), (E →ᵇ (E [×(n : ℕ)]→L[ℝ] ℂ))
namespace SchwartzJetSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The normed additive group structure on `SchwartzJetSpace E N`. -/
noncomputable instance instNormedAddCommGroup (N : ℕ) : NormedAddCommGroup (SchwartzJetSpace E N) :=
  Pi.normedAddCommGroup
/-- The normed vector space structure over `ℂ` on `SchwartzJetSpace E N`. -/
noncomputable instance instNormedSpace (N : ℕ) : NormedSpace ℂ (SchwartzJetSpace E N) :=
  Pi.normedSpace
/-- `SchwartzJetSpace E N` is complete. -/
instance instCompleteSpace (N : ℕ) : CompleteSpace (SchwartzJetSpace E N) := Pi.complete _
/-- The `n`-th component. -/
def component {N : ℕ} (w : SchwartzJetSpace E N) (n : Fin (N + 1)) : E →ᵇ (E [×(n : ℕ)]→L[ℝ] ℂ) :=
  w n
/-- If `0 ≤ r` and `∀ n, ‖component w n‖ ≤ r`, then the norm of `w` is bounded above by `r`. -/
theorem norm_le_of_component_le {N : ℕ} (w : SchwartzJetSpace E N) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n, ‖component w n‖ ≤ r) : ‖w‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg (x := (w : Π n : Fin (N + 1), (E →ᵇ (E [×(n : ℕ)]→L[ℝ] ℂ)))) hr).2 h
/-- If `∀ n, component w₁ n = component w₂ n`, then `w₁` equals `w₂`. -/
@[ext] theorem ext' {N : ℕ} {w₁ w₂ : SchwartzJetSpace E N} (h : ∀ n, component w₁ n = component w₂ n) :
    w₁ = w₂ := funext h
end SchwartzJetSpace
namespace SchwartzRef
open SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The finite weighted jet map `ψ ↦ ((1 + ‖y‖^K) • D^n ψ(y))_{n ≤ N}` as a continuous linear map
into the Banach space `SchwartzJetSpace E N`. -/
noncomputable def jetCLM (K N : ℕ) : 𝓢(E, ℂ) →L[ℂ] SchwartzJetSpace E N :=
  mkCLMtoNormedSpace (fun ψ => (fun n : Fin (N + 1) => weightedJet K n ψ : SchwartzJetSpace E N))
    (fun ψ₁ ψ₂ => SchwartzJetSpace.ext' fun n => weightedJet_add K n ψ₁ ψ₂)
    (fun c ψ => SchwartzJetSpace.ext' fun n => weightedJet_smul K n c ψ)
    ⟨Finset.Iic (K, N), 2 * (N + 1), by positivity, fun ψ => by
      refine SchwartzJetSpace.norm_le_of_component_le _ (by positivity) fun n => ?_
      refine (norm_weightedJet_le K n ψ).trans ?_
      have h1 : SchwartzMap.seminorm ℝ 0 n ψ ≤ (Finset.Iic (K, N)).sup (schwartzSeminormFamily ℂ E ℂ) ψ :=
        Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ E ℂ) (i := (0, n))
          (by simp [Finset.mem_Iic, Prod.le_def, Nat.lt_succ_iff.1 n.2])
      have h2 : SchwartzMap.seminorm ℝ K n ψ ≤ (Finset.Iic (K, N)).sup (schwartzSeminormFamily ℂ E ℂ) ψ :=
        Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ E ℂ) (i := (K, n))
          (by simp [Finset.mem_Iic, Prod.le_def, Nat.lt_succ_iff.1 n.2])
      have h0 : 0 ≤ (Finset.Iic (K, N)).sup (schwartzSeminormFamily ℂ E ℂ) ψ := apply_nonneg _ _
      have hN : (1 : ℝ) ≤ 2 * (N + 1) := by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith
      nlinarith⟩
/-- `SchwartzJetSpace.component (jetCLM K N ψ) n` equals `weightedJet K n ψ`. -/
theorem jetCLM_apply (K N : ℕ) (ψ : 𝓢(E, ℂ)) (n : Fin (N + 1)) :
    SchwartzJetSpace.component (jetCLM K N ψ) n = weightedJet K n ψ := rfl
end SchwartzRef
namespace SchwartzRef
open SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- `ψ ↦ D^n ψ(y)` as a continuous linear map on Schwartz space. -/
noncomputable def iteratedFDerivEvalCLM (n : ℕ) (y : E) : 𝓢(E, ℂ) →L[ℂ] (E [×n]→L[ℝ] ℂ) :=
  mkCLMtoNormedSpace (fun ψ => iteratedFDeriv ℝ n ψ y)
    (fun ψ₁ ψ₂ => by
      have h : ⇑(ψ₁ + ψ₂) = ⇑ψ₁ + ⇑ψ₂ := rfl
      rw [h, iteratedFDeriv_add_apply ((ψ₁.smooth n).contDiffAt) ((ψ₂.smooth n).contDiffAt)])
    (fun c ψ => by
      have h : ⇑(c • ψ) = c • ⇑ψ := rfl
      rw [h, iteratedFDeriv_const_smul_apply ((ψ.smooth n).contDiffAt), RingHom.id_apply])
    ⟨{(0, n)}, 1, zero_le_one, fun ψ => by
      rw [one_mul, Finset.sup_singleton, schwartzSeminormFamily_apply]
      exact norm_iteratedFDeriv_le_seminorm ℝ ψ n y⟩
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
/-- A family `F : X → 𝓢(E, ℂ)` is *Schwartz-integrable* if it is continuous into the Schwartz
topology and every Schwartz seminorm `x ↦ p_{k,n}(F x)` is dominated by an integrable function. -/
def SchwartzIntegrable (F : X → 𝓢(E, ℂ)) (μ : Measure X) : Prop :=
  Continuous F ∧
    ∀ k n : ℕ, ∃ g : X → ℝ, Integrable g μ ∧ ∀ x, SchwartzMap.seminorm ℝ k n (F x) ≤ g x
variable {F : X → 𝓢(E, ℂ)}
/-- If `SchwartzIntegrable F μ`, then the map `fun x => iteratedFDeriv ℝ n (F x) y` is continuous.
-/
theorem SchwartzIntegrable.continuous_iteratedFDeriv_apply (hF : SchwartzIntegrable F μ) (n : ℕ)
    (y : E) : Continuous fun x => iteratedFDeriv ℝ n (F x) y :=
  (iteratedFDerivEvalCLM n y).continuous.comp hF.1
variable [OpensMeasurableSpace X] [SecondCountableTopology X]
/-- If `SchwartzIntegrable F μ`, then `fun x => iteratedFDeriv ℝ n (F x) y` is integrable with
respect to `μ`. -/
theorem SchwartzIntegrable.integrable_iteratedFDeriv_apply (hF : SchwartzIntegrable F μ) (n : ℕ)
    (y : E) : Integrable (fun x => iteratedFDeriv ℝ n (F x) y) μ := by
  obtain ⟨g, hg, hgF⟩ := hF.2 0 n
  refine Integrable.mono' hg (hF.continuous_iteratedFDeriv_apply n y).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  exact (norm_iteratedFDeriv_le_seminorm ℝ (F x) n y).trans (hgF x)
/-- Differentiation under the integral sign for Schwartz-integrable families. -/
theorem SchwartzIntegrable.hasFDerivAt_integral_iteratedFDeriv (hF : SchwartzIntegrable F μ)
    (n : ℕ) (y : E) :
    HasFDerivAt (fun y => ∫ x, iteratedFDeriv ℝ n (F x) y ∂μ)
      (∫ x, fderiv ℝ (iteratedFDeriv ℝ n (F x)) y ∂μ) y := by
  obtain ⟨g, hg, hgF⟩ := hF.2 0 (n + 1)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (bound := g)
    (F' := fun y' x => fderiv ℝ (iteratedFDeriv ℝ n (F x)) y') Filter.univ_mem ?_ ?_ ?_ ?_ hg ?_
  · exact Eventually.of_forall fun y' =>
      (hF.continuous_iteratedFDeriv_apply n y').aestronglyMeasurable
  · exact hF.integrable_iteratedFDeriv_apply n y
  · have : (fun x => fderiv ℝ (iteratedFDeriv ℝ n (F x)) y) = fun x =>
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ)
          (iteratedFDeriv ℝ (n + 1) (F x) y) := by
      funext x
      rw [fderiv_iteratedFDeriv]
      rfl
    rw [this]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ).continuous.comp
      (hF.continuous_iteratedFDeriv_apply (n + 1) y)).aestronglyMeasurable
  · refine ae_of_all _ fun x y' _ => ?_
    rw [norm_fderiv_iteratedFDeriv]
    exact (norm_iteratedFDeriv_le_seminorm ℝ (F x) (n + 1) y').trans (hgF x)
  · refine ae_of_all _ fun x y' _ => ?_
    exact (((F x).smooth (n + 1)).differentiable_iteratedFDeriv
      (by exact_mod_cast lt_add_one n) y').hasFDerivAt
/-- The iterated derivatives of the pointwise integral `y ↦ ∫ F x y` are the integrals of the
iterated derivatives. -/
theorem SchwartzIntegrable.iteratedFDeriv_integral (hF : SchwartzIntegrable F μ) (n : ℕ) (y : E) :
    iteratedFDeriv ℝ n (fun y => ∫ x, F x y ∂μ) y = ∫ x, iteratedFDeriv ℝ n (F x) y ∂μ := by
  induction n generalizing y with
  | zero =>
    have h := (continuousMultilinearCurryFin0 ℝ E ℂ).symm.toLinearIsometry.integral_comp_comm
      (μ := μ) (fun x => F x y)
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    rw [LinearIsometryEquiv.coe_toLinearIsometry] at h
    rw [← h]
    rfl
  | succ n ih =>
    have hd := hF.hasFDerivAt_integral_iteratedFDeriv n y
    have hfun : iteratedFDeriv ℝ n (fun y => ∫ x, F x y ∂μ) =
        fun y => ∫ x, iteratedFDeriv ℝ n (F x) y ∂μ := funext ih
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfun, hd.fderiv]
    have h := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (E := E →L[ℝ] (E [×n]→L[ℝ] ℂ))
      (F := E [×(n + 1)]→L[ℝ] ℂ) (μ := μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ).symm.toLinearIsometry
      (fun x => fderiv ℝ (iteratedFDeriv ℝ n (F x)) y)
    rw [LinearIsometryEquiv.coe_toLinearIsometry] at h
    rw [← h]
    rfl
end SchwartzRef
namespace SchwartzRef
open SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] {μ : Measure X} {F : X → 𝓢(E, ℂ)}
end SchwartzRef
namespace SchwartzRef
open SchwartzMap
variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
/-- A Schwartz-differentiable family is continuous at the point, in the Schwartz topology. -/
theorem HasSchwartzFDerivAt.continuousAt {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)} {x₀ : P}
    (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) : ContinuousAt Φ x₀ := by
  have hlim : Tendsto (fun h : P => Φ (x₀ + h)) (𝓝 0) (𝓝 (Φ x₀)) := by
    rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
    intro i ε hε
    have h1 : Tendsto (fun h : P => SchwartzMap.seminorm ℝ i.1 i.2 (Φ (x₀ + h) - Φ x₀ - Φ' h))
        (𝓝 0) (𝓝 0) :=
      (hΦ i.1 i.2).tendsto_zero_of_tendsto (tendsto_norm_zero)
    have h2 : Tendsto (fun h : P => SchwartzMap.seminorm ℝ i.1 i.2 (Φ' h)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun h : P => SchwartzMap.seminorm ℝ i.1 i.2 (Φ' h) :=
        ((schwartz_withSeminorms ℝ E F).continuous_seminorm i).comp Φ'.continuous
      have := hc.tendsto 0
      simpa using this
    have h3 : Tendsto (fun h : P => SchwartzMap.seminorm ℝ i.1 i.2 (Φ (x₀ + h) - Φ x₀ - Φ' h) +
        SchwartzMap.seminorm ℝ i.1 i.2 (Φ' h)) (𝓝 0) (𝓝 0) := by
      simpa using h1.add h2
    filter_upwards [(tendsto_order.1 h3).2 ε hε] with h hh
    calc schwartzSeminormFamily ℝ E F i (Φ (x₀ + h) - Φ x₀)
        = SchwartzMap.seminorm ℝ i.1 i.2 ((Φ (x₀ + h) - Φ x₀ - Φ' h) + Φ' h) := by
          rw [sub_add_cancel]; rfl
      _ ≤ SchwartzMap.seminorm ℝ i.1 i.2 (Φ (x₀ + h) - Φ x₀ - Φ' h) +
          SchwartzMap.seminorm ℝ i.1 i.2 (Φ' h) := map_add_le_add _ _ _
      _ < ε := hh
  rw [ContinuousAt, ← map_add_left_nhds_zero x₀, tendsto_map'_iff]
  exact hlim
end SchwartzRef
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/SchwartzTranslationModulation.lean` -/
namespace Library
open MeasureTheory SchwartzMap Real
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
namespace FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
section Translation
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `(fun x : V => x - a)` is antilipschitz with constant `1`. -/
theorem antilipschitzWith_sub_right (a : V) : AntilipschitzWith 1 (fun x : V => x - a) :=
  AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [dist_sub_right]
    simp
/-- Translation `τ_a φ = φ(· − a)` as a continuous linear map on Schwartz space. -/
def translateCLM (a : V) : 𝓢(V, E) →L[ℂ] 𝓢(V, E) :=
  compCLMOfAntilipschitz ℂ (g := fun x : V => x - a) (by fun_prop) (antilipschitzWith_sub_right a)
/-- The translate `τ_a φ = φ(· − a)` of a Schwartz function. -/
abbrev translate (a : V) (φ : 𝓢(V, E)) : 𝓢(V, E) := translateCLM a φ
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `translate a φ x` equals `φ (x - a)`. -/
@[simp] theorem translate_apply (a : V) (φ : 𝓢(V, E)) (x : V) : translate a φ x = φ (x - a) := rfl
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `((translate a φ : 𝓢(V, E)) : V → E)` is given pointwise by `fun x => φ (x + -a)`. -/
theorem coe_translate (a : V) (φ : 𝓢(V, E)) :
    ((translate a φ : 𝓢(V, E)) : V → E) = fun x => φ (x + -a) := by
  funext x
  simp [sub_eq_add_neg]
/-- **Fourier translation formula**: `𝓕(τ_a φ)(ξ) = e^{−2πi⟪a,ξ⟫} 𝓕φ(ξ)`. -/
theorem fourier_translate_apply (a : V) (φ : 𝓢(V, E)) (ξ : V) :
    𝓕 (translate a φ) ξ = 𝐞 (-⟪a, ξ⟫) • 𝓕 φ ξ := by
  rw [fourier_coe, fourier_coe, coe_translate, fourier_comp_add_apply (φ : V → E) (-a) ξ,
    inner_neg_left]
end Translation
end FourierSchwartz
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/TemperedConvolutionSchwartz.lean` -/
namespace Library
open MeasureTheory SchwartzMap Real
open scoped FourierTransform SchwartzMap RealInnerProductSpace ENNReal Convolution
namespace TemperedConvolution
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Reflection `φ ↦ φ(−·)` as a continuous linear map on Schwartz space. -/
def reflectCLM : 𝓢(V, E) →L[ℂ] 𝓢(V, E) :=
  compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The reflection `φ(−·)` of a Schwartz function. -/
abbrev reflect (φ : 𝓢(V, E)) : 𝓢(V, E) := reflectCLM φ
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `reflect φ x` equals `φ (-x)`. -/
@[simp] theorem reflect_apply (φ : 𝓢(V, E)) (x : V) :
    reflect φ x = φ (-x) := rfl
end TemperedConvolution
end Library

end

/-! ### Convolution of Schwartz functions with tempered distributions; translation–modulation -/

namespace Library

open MeasureTheory SchwartzMap Real
open scoped FourierTransform SchwartzMap RealInnerProductSpace LineDeriv

noncomputable section

namespace TemperedConvolution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end TemperedConvolution

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section

end

end FourierSchwartz

end

end Library
