import PDEResLib.Toolkit.HarmonicAnalysis.FractionalLaplacian.ExtensionProfile
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.HalfSpace.PoissonKernel

/-!
# The Poisson kernel of the extension problem for the fractional Laplacian

For `0 < s` and `n = dim E` the kernel `P_z(x) = c_{n,s} z^{2s} / (‖x‖² + z²)^{n/2+s}`,
`c_{n,s} = Γ(n/2 + s) / (π^{n/2} Γ(s))`, has integral one, and its Fourier transform is
`Φ_s(2π ‖ξ‖ z)` with the profile `Φ_s` of the extension problem. The extension of `f` to the upper
half-space is `U(x, z) = ∫ P_z(y) f(x − y) dy`. For `s = 1/2` it is the harmonic extension.

## Main definitions

* `fracPoissonKernel E s z x`: the kernel `P_z(x)`.
* `fracExtension s f x z`: the extension `U(x, z)`.

## Main results

* `integral_fracPoissonKernel`, `fourier_fracPoissonKernel`: unit mass and Fourier transform.
* `fracPoissonKernel_one_half`: the case `s = 1/2`.
* `norm_fracExtension_le`, `fracExtension_nonneg`: the maximum principle.
* `tendsto_fracExtension`: boundary values at points of continuity of a bounded function.
* `fracExtension_fourierInv`: the extension on the Fourier side.
-/

open MeasureTheory FourierTransform Module Set Filter Topology
open scoped RealInnerProductSpace Real

noncomputable section

namespace PDEResLib

variable {s z : ℝ}

/-! ### The kernel -/

/-- The constant `c_{n,s} = Γ(n/2 + s) / (π^{n/2} Γ(s))`. -/
def fracPoissonConst (n : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2 + s) / (π ^ ((n : ℝ) / 2) * Real.Gamma s)

/-- The constant `c_{n,s}` is positive for `s > 0`. -/
theorem fracPoissonConst_pos (n : ℕ) (hs : 0 < s) : 0 < fracPoissonConst n s := by
  have h1 := Real.Gamma_pos_of_pos hs
  have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) / 2 + s)
  rw [fracPoissonConst]
  positivity

/-- **The Poisson kernel of the extension problem**,
`P_z(x) = c_{n,s} z^{2s} / (‖x‖² + z²)^{n/2+s}`, `n = dim E`. -/
def fracPoissonKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s z : ℝ)
    (x : E) : ℝ :=
  fracPoissonConst (finrank ℝ E) s * z ^ (2 * s) /
    (‖x‖ ^ 2 + z ^ 2) ^ ((finrank ℝ E : ℝ) / 2 + s)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The kernel is positive for `z > 0`. -/
theorem fracPoissonKernel_pos (hs : 0 < s) (hz : 0 < z) (x : E) :
    0 < fracPoissonKernel E s z x := by
  have := fracPoissonConst_pos (finrank ℝ E) hs
  rw [fracPoissonKernel]
  positivity

/-- The kernel is even. -/
theorem fracPoissonKernel_neg (s z : ℝ) (x : E) :
    fracPoissonKernel E s z (-x) = fracPoissonKernel E s z x := by
  rw [fracPoissonKernel, fracPoissonKernel, norm_neg]

/-- For `s = 1/2` the kernel is the Poisson kernel of the half-space. -/
theorem fracPoissonKernel_one_half (z : ℝ) (x : E) :
    fracPoissonKernel E (1 / 2) z x = Laplace.halfSpacePoissonKernel E z x := by
  have e : ((finrank ℝ E : ℝ) + 1) / 2 = (finrank ℝ E : ℝ) / 2 + 1 / 2 := by ring
  rw [fracPoissonKernel, fracPoissonConst, Laplace.halfSpacePoissonKernel,
    Laplace.halfSpacePoissonConst, e, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    ← Real.rpow_add Real.pi_pos, mul_one_div_cancel two_ne_zero, Real.rpow_one]

/-- The kernel is continuous for `z > 0`. -/
theorem continuous_fracPoissonKernel (s : ℝ) (hz : 0 < z) :
    Continuous (fracPoissonKernel E s z) := by
  have h : ∀ x : E, ‖x‖ ^ 2 + z ^ 2 ≠ 0 := fun x ↦ by positivity
  exact continuous_const.div ((by fun_prop : Continuous fun x : E ↦ ‖x‖ ^ 2 + z ^ 2).rpow_const
    fun x ↦ .inl (h x)) fun x ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- **Scaling**: `P_z(z x) = z^{−n} P_1(x)` for `z > 0`. -/
theorem fracPoissonKernel_smul (s : ℝ) (hz : 0 < z) (x : E) :
    fracPoissonKernel E s z (z • x) = (z ^ finrank ℝ E)⁻¹ * fracPoissonKernel E s 1 x := by
  have h1 : ‖z • x‖ ^ 2 + z ^ 2 = z ^ 2 * (‖x‖ ^ 2 + 1 ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hz.le]
    ring
  have h2 : (z ^ 2) ^ ((finrank ℝ E : ℝ) / 2 + s) = z ^ finrank ℝ E * z ^ (2 * s) := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz.le, ← Real.rpow_natCast z (finrank ℝ E),
      ← Real.rpow_add hz]
    congr 1
    push_cast
    ring
  have h3 : 0 < z ^ (2 * s) := by positivity
  have h4 : 0 < (‖x‖ ^ 2 + 1 ^ 2) ^ ((finrank ℝ E : ℝ) / 2 + s) := by positivity
  rw [fracPoissonKernel, fracPoissonKernel, h1, Real.mul_rpow (by positivity) (by positivity), h2,
    Real.one_rpow]
  field_simp

/-- `P_1(x) = c_{n,s} (1 + ‖x‖²)^{−(n/2+s)}`. -/
theorem fracPoissonKernel_one (s : ℝ) (x : E) : fracPoissonKernel E s 1 x =
    fracPoissonConst (finrank ℝ E) s * (1 + ‖x‖ ^ 2) ^ (-((finrank ℝ E : ℝ) / 2 + s)) := by
  rw [fracPoissonKernel, Real.one_rpow, mul_one, one_pow, add_comm (‖x‖ ^ 2),
    Real.rpow_neg (by positivity), div_eq_mul_inv]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The kernel `P_1` is integrable. -/
theorem integrable_fracPoissonKernel_one (hs : 0 < s) : Integrable (fracPoissonKernel E s 1) := by
  have h := (integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume)
    (r := finrank ℝ E + 2 * s) (by linarith)).const_mul (fracPoissonConst (finrank ℝ E) s)
  have e : fracPoissonKernel E s 1 = fun x ↦ fracPoissonConst (finrank ℝ E) s *
      (1 + ‖x‖ ^ 2) ^ (-((finrank ℝ E : ℝ) + 2 * s) / 2) := by
    funext x
    rw [fracPoissonKernel_one,
      show -((finrank ℝ E : ℝ) / 2 + s) = -((finrank ℝ E : ℝ) + 2 * s) / 2 by ring]
  rw [e]
  exact h

/-- Change of variables: `∫ P_z(y) g(y) dy = ∫ P_1(y) g(z y) dy`. -/
theorem integral_fracPoissonKernel_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℝ) (hz : 0 < z) (g : E → F) :
    ∫ y, fracPoissonKernel E s z y • g y = ∫ y, fracPoissonKernel E s 1 y • g (z • y) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun y ↦ fracPoissonKernel E s z y • g y) z (hR := hz.le)
  have h1 : z ^ finrank ℝ E ≠ 0 := by positivity
  rw [← smul_inv_smul₀ (inv_ne_zero h1) (∫ y, fracPoissonKernel E s z y • g y), smul_comm, ← h,
    ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [fracPoissonKernel_smul s hz, smul_smul, inv_inv]
  rw [mul_inv_cancel_left₀ h1]

/-- The kernel is integrable for `z > 0`. -/
theorem integrable_fracPoissonKernel (hs : 0 < s) (hz : 0 < z) :
    Integrable (fracPoissonKernel E s z) := by
  refine (((integrable_fracPoissonKernel_one (E := E) hs).comp_smul
    (inv_ne_zero hz.ne')).const_mul (z ^ finrank ℝ E)⁻¹).congr (.of_forall fun x ↦ ?_)
  simp only
  rw [← fracPoissonKernel_smul s hz, smul_inv_smul₀ hz.ne']

/-- **Unit mass**: `∫ P_z = 1`. -/
theorem integral_fracPoissonKernel (hs : 0 < s) (hz : 0 < z) :
    ∫ x, fracPoissonKernel E s z x = 1 := by
  have h := integral_fracPoissonKernel_smul (E := E) s hz fun _ ↦ (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at h
  rw [h]
  simp_rw [fracPoissonKernel_one]
  rw [integral_const_mul, OneAddNormSqIntegral.integral_rpow_neg_one_add_norm_sq (by linarith),
    fracPoissonConst, add_sub_cancel_left]
  have h1 := (Real.Gamma_pos_of_pos hs).ne'
  have h2 := (Real.Gamma_pos_of_pos (by positivity : 0 < (finrank ℝ E : ℝ) / 2 + s)).ne'
  have h3 : π ^ ((finrank ℝ E : ℝ) / 2) ≠ 0 := by positivity
  field_simp

/-! ### The Fourier transform of the kernel -/

/-- The subordination weight `z^{2s} / (π^{n/2} Γ(s)) t^{n/2+s−1} e^{−z² t}`. -/
def fracPoissonWeight (n : ℕ) (s z t : ℝ) : ℝ :=
  z ^ (2 * s) / (π ^ ((n : ℝ) / 2) * Real.Gamma s) *
    (t ^ ((n : ℝ) / 2 + s - 1) * Real.exp (-(z ^ 2 * t)))

/-- The subordination weight is nonnegative. -/
theorem fracPoissonWeight_nonneg (n : ℕ) (hs : 0 < s) (hz : 0 < z) {t : ℝ} (ht : 0 < t) :
    0 ≤ fracPoissonWeight n s z t := by
  have := Real.Gamma_pos_of_pos hs
  rw [fracPoissonWeight]
  positivity

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The subordination weight times a Gaussian. -/
theorem fracPoissonWeight_mul_exp (n : ℕ) (s z t : ℝ) (x : E) :
    fracPoissonWeight n s z t * Real.exp (-(t * ‖x‖ ^ 2)) =
      z ^ (2 * s) / (π ^ ((n : ℝ) / 2) * Real.Gamma s) *
        (t ^ ((n : ℝ) / 2 + s - 1) * Real.exp (-((‖x‖ ^ 2 + z ^ 2) * t))) := by
  rw [fracPoissonWeight, mul_assoc, mul_assoc, ← Real.exp_add]
  congr 4
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Integrability in the subordination formula. -/
theorem integrableOn_fracPoissonWeight_mul_exp (n : ℕ) (hs : 0 < s) (hz : 0 < z) (x : E) :
    IntegrableOn (fun t ↦ fracPoissonWeight n s z t * Real.exp (-(t * ‖x‖ ^ 2))) (Ioi 0) := by
  simp_rw [fracPoissonWeight_mul_exp]
  exact (OneAddNormSqIntegral.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity)
    (by positivity)).const_mul _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Subordination of the kernel** to Gaussians. -/
theorem fracPoissonKernel_eq_integral (hs : 0 < s) (hz : 0 < z) (x : E) :
    fracPoissonKernel E s z x =
      ∫ t in Ioi 0, fracPoissonWeight (finrank ℝ E) s z t * Real.exp (-(t * ‖x‖ ^ 2)) := by
  simp_rw [fracPoissonWeight_mul_exp]
  rw [integral_const_mul, OneAddNormSqIntegral.integral_rpow_mul_exp_neg_mul_Ioi_eq (by positivity)
    (by positivity), fracPoissonKernel, fracPoissonConst,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ ‖x‖ ^ 2 + z ^ 2)]
  ring

/-- The Gaussian integral behind the Fourier transform of the kernel. -/
theorem integral_fracPoissonWeight_mul (n : ℕ) (s : ℝ) (hz : 0 < z) (r : ℝ) :
    ∫ t in Ioi (0 : ℝ), fracPoissonWeight n s z t * (π / t) ^ ((n : ℝ) / 2) *
      Real.exp (-(π ^ 2 * r ^ 2 / t)) = extensionProfile s (2 * π * r * z) := by
  have h := integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(t + (2 * π * r * z) ^ 2 / 4 / t))) 0 (sq_pos_of_pos hz)
  rw [mul_zero, smul_eq_mul] at h
  rw [extensionProfile, subordinationIntegral, ← h, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht : 0 < t := ht
  have h1 : t ^ ((n : ℝ) / 2 + s - 1) = t ^ ((n : ℝ) / 2) * t ^ (s - 1) := by
    rw [← Real.rpow_add ht]
    ring_nf
  have h2 : z ^ (2 * s) = z ^ 2 * (z ^ 2) ^ (s - 1) := by
    rw [mul_comm (z ^ 2), ← Real.rpow_add_one (by positivity), sub_add_cancel,
      ← Real.rpow_natCast z 2, ← Real.rpow_mul hz.le]
    norm_num
  have h3 : (2 * π * r * z) ^ 2 / 4 / (z ^ 2 * t) = π ^ 2 * r ^ 2 / t := by
    field_simp
    ring
  have h4 : t ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  have h5 : π ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  simp only [fracPoissonWeight]
  rw [h1, h2, h3, Real.div_rpow Real.pi_pos.le ht.le, Real.mul_rpow (by positivity) ht.le, neg_add,
    Real.exp_add]
  field_simp

/-- **Fourier transform of the kernel**: `𝓕 P_z(ξ) = Φ_s(2π ‖ξ‖ z)` for `z > 0`. -/
theorem fourier_fracPoissonKernel (hs : 0 < s) (hz : 0 < z) (ξ : E) :
    𝓕 (fun x ↦ (fracPoissonKernel E s z x : ℂ)) ξ = extensionProfile s (2 * π * ‖ξ‖ * z) := by
  set n := finrank ℝ E with hn
  set e : E → ℂ := fun x ↦ Complex.exp (↑(-2 * π * ⟪x, ξ⟫) * Complex.I)
  set G : ℝ → E → ℂ := fun t x ↦
    e x * ((fracPoissonWeight n s z t * Real.exp (-(t * ‖x‖ ^ 2)) : ℝ) : ℂ) with hG
  have hnorm : ∀ t ∈ Ioi (0 : ℝ), ∀ x,
      ‖G t x‖ = fracPoissonWeight n s z t * Real.exp (-(t * ‖x‖ ^ 2)) := fun t ht x ↦ by
    rw [hG, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (fracPoissonWeight_nonneg n hs hz ht) (Real.exp_pos _).le)]
  have hmeas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hG, e, fracPoissonWeight, Function.uncurry_def]
    fun_prop
  have h1 : ∀ᵐ x : E, IntegrableOn (fun t ↦ G t x) (Ioi 0) := .of_forall fun x ↦
    (integrableOn_fracPoissonWeight_mul_exp n hs hz x).ofReal.const_mul (e x)
  have h2 : Integrable (fun x : E ↦ ∫ t in Ioi (0 : ℝ), ‖G t x‖) := by
    refine (integrable_fracPoissonKernel (E := E) hs hz).congr (.of_forall fun x ↦ ?_)
    rw [fracPoissonKernel_eq_integral hs hz]
    exact (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hnorm t ht x).symm
  have hrepr : ∀ x, e x • (fracPoissonKernel E s z x : ℂ) = ∫ t in Ioi 0, G t x := fun x ↦ by
    rw [fracPoissonKernel_eq_integral hs hz, ← integral_complex_ofReal, smul_eq_mul,
      ← integral_const_mul]
  have hin : ∀ t ∈ Ioi (0 : ℝ), ∫ x, G t x = ((fracPoissonWeight n s z t *
      (π / t) ^ ((n : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / t)) : ℝ) : ℂ) := fun t ht ↦ by
    have ht : 0 < t := ht
    have hg := fourier_gaussian_innerProductSpace (V := E) (b := (t : ℂ)) (by simpa using ht) ξ
    rw [Real.fourier_eq'] at hg
    have e1 : (fun x ↦ G t x) = fun x ↦ (fracPoissonWeight n s z t : ℂ) *
        (Complex.exp (↑(-2 * π * ⟪x, ξ⟫) * Complex.I) • Complex.exp (-(t : ℂ) * ‖x‖ ^ 2)) := by
      funext x
      simp only [hG, e, smul_eq_mul]
      push_cast
      ring_nf
    have hexp : ((n : ℕ) : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e1, integral_const_mul, hg, ← hn, ← Complex.ofReal_div, hexp,
      ← Complex.ofReal_cpow (div_pos Real.pi_pos ht).le]
    push_cast
    ring_nf
  have hF : 𝓕 (fun x ↦ (fracPoissonKernel E s z x : ℂ)) ξ = ∫ x, ∫ t in Ioi 0, G t x := by
    rw [Real.fourier_eq']
    exact integral_congr_ae (.of_forall hrepr)
  rw [hF, ← integral_integral_swap ((integrable_prod_iff' hmeas).2 ⟨h1, h2⟩),
    setIntegral_congr_fun measurableSet_Ioi hin, integral_complex_ofReal,
    integral_fracPoissonWeight_mul n s hz]

/-! ### The extension -/

section Extension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {C : ℝ}

/-- **The extension to the upper half-space**, `U(x, z) = ∫ P_z(y) f(x − y) dy`. -/
def fracExtension (s : ℝ) (f : E → F) (x : E) (z : ℝ) : F :=
  ∫ y, fracPoissonKernel E s z y • f (x - y)

/-- The integral defining the extension of a bounded function converges absolutely. -/
theorem integrable_fracPoissonKernel_smul (hs : 0 < s) (hz : 0 < z)
    (hf : AEStronglyMeasurable f volume) (hC : ∀ x, ‖f x‖ ≤ C) (x : E) :
    Integrable fun y ↦ fracPoissonKernel E s z y • f (x - y) := by
  have hm : AEStronglyMeasurable (fun y ↦ f (x - y)) volume :=
    hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume x)
  refine ((integrable_fracPoissonKernel (E := E) hs hz).mul_const C).mono'
    ((continuous_fracPoissonKernel s hz).aestronglyMeasurable.smul hm) (.of_forall fun y ↦ ?_)
  have h := (fracPoissonKernel_pos hs hz y).le
  rw [norm_smul, Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hC _) h

/-- The extension of a constant. -/
theorem fracExtension_const [CompleteSpace F] (hs : 0 < s) (hz : 0 < z) (c : F) (x : E) :
    fracExtension s (fun _ : E ↦ c) x z = c := by
  rw [fracExtension, integral_smul_const, integral_fracPoissonKernel hs hz, one_smul]

/-- **The extension is bounded by the bound of the function**. -/
theorem norm_fracExtension_le (hs : 0 < s) (hz : 0 < z) (hC : ∀ x, ‖f x‖ ≤ C) (x : E) :
    ‖fracExtension s f x z‖ ≤ C := by
  have h := norm_integral_le_of_norm_le
    ((integrable_fracPoissonKernel (E := E) hs hz).mul_const C)
    (f := fun y ↦ fracPoissonKernel E s z y • f (x - y)) (.of_forall fun y ↦ by
      have h := (fracPoissonKernel_pos hs hz y).le
      rw [norm_smul, Real.norm_of_nonneg h]
      exact mul_le_mul_of_nonneg_left (hC _) h)
  rwa [integral_mul_const, integral_fracPoissonKernel hs hz, one_mul] at h

/-- The extension of a nonnegative function is nonnegative. -/
theorem fracExtension_nonneg (hs : 0 < s) (hz : 0 < z) {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) (x : E) :
    0 ≤ fracExtension s f x z :=
  integral_nonneg fun y ↦ mul_nonneg (fracPoissonKernel_pos hs hz y).le (hf _)

/-- For `s = 1/2` the extension is the harmonic extension. -/
theorem fracExtension_one_half (z : ℝ) (f : E → ℝ) (x : E) :
    fracExtension (1 / 2) f x z =
      ∫ y, Laplace.halfSpacePoissonKernel E z y * f (x - y) := by
  simp only [fracExtension, fracPoissonKernel_one_half, smul_eq_mul]

/-- **Boundary values**: for a bounded function `f`, continuous at `x`, `U(x', z) → f(x)` as
`(x', z) → (x, 0)` with `z > 0`. -/
theorem tendsto_fracExtension (hs : 0 < s) (hf : AEStronglyMeasurable f volume)
    (hC : ∀ x, ‖f x‖ ≤ C) {x : E} (hx : ContinuousAt f x) [CompleteSpace F] :
    Tendsto (fun p : E × ℝ ↦ fracExtension s f p.1 p.2) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 (f x)) := by
  have hP := integrable_fracPoissonKernel_one (E := E) hs
  have hpos : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, 0 < p.2 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure E))
    (l := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (F := fun p y ↦ fracPoissonKernel E s 1 y • f (p.1 - p.2 • y))
    (f := fun y ↦ fracPoissonKernel E s 1 y • f x) (fun y ↦ fracPoissonKernel E s 1 y * C)
    (hpos.mono fun p hp ↦ ?_) (.of_forall fun p ↦ .of_forall fun y ↦ ?_) (hP.mul_const C)
    (.of_forall fun y ↦ ?_)
  · rw [integral_smul_const, integral_fracPoissonKernel hs one_pos, one_smul] at h
    exact h.congr' (hpos.mono fun p hp ↦
      (integral_fracPoissonKernel_smul s hp fun y ↦ f (p.1 - y)).symm)
  · have h1 := ((integrable_fracPoissonKernel_smul hs hp hf hC p.1).comp_smul hp.ne').smul
      (p.2 ^ finrank ℝ E)
    refine h1.aestronglyMeasurable.congr (.of_forall fun y ↦ ?_)
    simp only [Pi.smul_apply]
    rw [fracPoissonKernel_smul s hp, smul_smul, mul_inv_cancel_left₀ (by positivity)]
  · have h := (fracPoissonKernel_pos hs one_pos y).le
    rw [norm_smul, Real.norm_of_nonneg h]
    exact mul_le_mul_of_nonneg_left (hC _) h
  · refine tendsto_const_nhds.smul (hx.tendsto.comp ?_)
    have h1 : Tendsto (fun p : E × ℝ ↦ p.1 - p.2 • y) (𝓝 (x, 0)) (𝓝 (x - (0 : ℝ) • y)) :=
      (by fun_prop : Continuous fun p : E × ℝ ↦ p.1 - p.2 • y).tendsto (x, 0)
    rw [zero_smul, sub_zero, nhds_prod_eq] at h1
    exact h1.mono_left (prod_mono le_rfl nhdsWithin_le_nhds)

end Extension

/-- **The extension on the Fourier side**: `U(·, z) = 𝓕⁻(Φ_s(2π ‖ξ‖ z) g)` for `f = 𝓕⁻g`, `g`
integrable. -/
theorem fracExtension_fourierInv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (hs : 0 < s) (hz : 0 < z) {g : E → F} (hg : Integrable g) (x : E) :
    fracExtension s (𝓕⁻ g) x z = 𝓕⁻ (fun ξ ↦ extensionProfile s (2 * π * ‖ξ‖ * z) • g ξ) x := by
  have hgx : Integrable fun ξ ↦ 𝐞 ⟪ξ, x⟫ • g ξ := by
    simpa using (Real.fourierIntegral_convergent_iff (-x)).2 hg
  have h1 : ∀ y, 𝓕⁻ g (x - y) = 𝓕 (fun ξ ↦ 𝐞 ⟪ξ, x⟫ • g ξ) y := fun y ↦ by
    rw [Real.fourierInv_eq, Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only
    rw [smul_smul, ← AddChar.map_add_eq_mul, inner_sub_right, neg_add_eq_sub]
  have h2 : ∫ ξ, 𝓕 (fun y : E ↦ (fracPoissonKernel E s z y : ℂ)) ξ • 𝐞 ⟪ξ, x⟫ • g ξ =
      ∫ y, (fracPoissonKernel E s z y : ℂ) • 𝓕 (fun ξ ↦ 𝐞 ⟪ξ, x⟫ • g ξ) y := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
      Real.continuous_fourierChar continuous_inner
      (integrable_fracPoissonKernel (E := E) hs hz).ofReal hgx
  simp only [Complex.coe_smul] at h2
  rw [fracExtension]
  simp only [h1]
  rw [← h2, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only
  rw [fourier_fracPoissonKernel hs hz, Complex.coe_smul, smul_comm]

end PDEResLib
