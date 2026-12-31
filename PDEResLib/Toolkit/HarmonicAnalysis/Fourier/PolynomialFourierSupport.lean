import Mathlib.Analysis.Distribution.Support

/-!
# The Fourier transform of a polynomial is supported at the origin

On `ℝᵈ = EuclideanSpace ℝ (Fin d)`, a polynomial `P ∈ ℂ[x₁, …, x_d]` defines the polynomial function
`polyFun P` (of temperate growth) and hence a tempered distribution `polyDist P`. We prove that its
distributional Fourier transform vanishes on `{0}ᶜ` (`isVanishingOn_fourier_polyDist`), i.e. it is a
finite linear combination of derivatives of the Dirac mass at `0`. The proof is by induction on `P`:

* `𝓕(1) = δ₀` (`fourier_volume_eq_delta`), from `∫ 𝓕ψ = ψ(0)` (`integral_fourier_eq_apply_zero`);
* `𝓕(x_n · p) = −(2πi)⁻¹ ∂_{e_n} 𝓕(p)` (Mathlib's `TemperedDistribution.lineDerivOp_fourier_eq`),
  and derivatives preserve the vanishing set.

We also record the measure-theoretic consequence used with it: a locally integrable function whose
integrals against all Schwartz functions supported away from `0` vanish is zero a.e. on `{0}ᶜ`
(`ae_eq_zero_on_compl_zero_of_integral_schwartz_eq_zero`, from Mathlib's
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`). Together: two tempered distributions whose
Fourier transforms are locally integrable functions and whose difference is a polynomial have the
same Fourier transform a.e. — the "modulo polynomials" well-definedness of homogeneous Sobolev
spaces.
-/

open MeasureTheory SchwartzMap FourierTransform Distribution
open scoped SchwartzMap ContDiff

noncomputable section

namespace PolynomialFourierSupport

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `∫ 𝓕ψ = ψ(0)` for a Schwartz function `ψ` (Fourier inversion at the origin). -/
theorem integral_fourier_eq_apply_zero (ψ : 𝓢(V, ℂ)) : ∫ ξ, (𝓕 ψ : 𝓢(V, ℂ)) ξ = ψ 0 := by
  have h := congrArg (fun f : 𝓢(V, ℂ) ↦ f 0)
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(V, ℂ)) ψ)
  rw [← h, fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [inner_zero_right]

/-- The Fourier transform of Lebesgue measure (the constant function `1`) is the Dirac mass
at `0`. -/
theorem fourier_volume_eq_delta :
    𝓕 ((volume : Measure V).toTemperedDistribution) = TemperedDistribution.delta (0 : V) := by
  ext ψ
  exact integral_fourier_eq_apply_zero ψ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- Vanishing on a set is preserved by scalar multiplication. -/
theorem isVanishingOn_smul [NormedSpace ℝ V]
    {T : 𝓢'(V, ℂ)} {s : Set V} (h : IsVanishingOn T s) (c : ℂ) :
    IsVanishingOn (c • T) s := fun u hu ↦ by
  simp [h u hu]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- Vanishing on a set is preserved by addition. -/
theorem isVanishingOn_add [NormedSpace ℝ V] {T₁ T₂ : 𝓢'(V, ℂ)} {s : Set V} (h₁ : IsVanishingOn T₁ s)
    (h₂ : IsVanishingOn T₂ s) : IsVanishingOn (T₁ + T₂) s := fun u hu ↦ by
  simp [h₁ u hu, h₂ u hu]

/-- `𝓕(⟪·, m⟫ T) = −(2πi)⁻¹ ∂_m 𝓕T`: if `𝓕T` vanishes on `s`, so does `𝓕(⟪·, m⟫ T)`. -/
theorem isVanishingOn_fourier_smulLeftCLM_inner {T : 𝓢'(V, ℂ)} {s : Set V}
    (h : IsVanishingOn (𝓕 T : 𝓢'(V, ℂ)) s) (m : V) :
    IsVanishingOn (𝓕 (TemperedDistribution.smulLeftCLM ℂ (fun x ↦ ((inner ℝ x m : ℝ) : ℂ)) T) :
      𝓢'(V, ℂ)) s := by
  have key := TemperedDistribution.lineDerivOp_fourier_eq T m
  rw [fourier_smul] at key
  have hc : (-(2 * (Real.pi : ℂ) * Complex.I)) ≠ 0 := by simp [Real.pi_ne_zero]
  have : 𝓕 (TemperedDistribution.smulLeftCLM ℂ (fun x ↦ ((inner ℝ x m : ℝ) : ℂ)) T) =
      (-(2 * (Real.pi : ℂ) * Complex.I))⁻¹ • LineDeriv.lineDerivOp m (𝓕 T) := by
    rw [key, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [this]
  exact isVanishingOn_smul (Distribution.TemperedDistribution.IsVanishingOn.lineDerivOp h m) _

/-- A locally integrable function whose integrals against all Schwartz functions supported in
`{0}ᶜ` vanish is zero a.e. on `{0}ᶜ`. -/
theorem ae_eq_zero_on_compl_zero_of_integral_schwartz_eq_zero {g : V → ℂ}
    (hg : LocallyIntegrable g)
    (h : ∀ ψ : 𝓢(V, ℂ), tsupport ψ ⊆ ({0}ᶜ : Set V) → ∫ x, ψ x * g x = 0) :
    ∀ᵐ x ∂(volume : Measure V), x ∈ ({0}ᶜ : Set V) → g x = 0 := by
  refine (isOpen_compl_singleton (x := (0 : V))).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hg.locallyIntegrableOn _) fun ρ hρ hρc hρs ↦ ?_
  have hρC : HasCompactSupport (fun x ↦ (ρ x : ℂ)) :=
    hρc.comp_left (map_zero Complex.ofRealCLM)
  have hρD : ContDiff ℝ ∞ (fun x ↦ (ρ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hρ
  have hsupp : tsupport (fun x ↦ (ρ x : ℂ)) ⊆ ({0}ᶜ : Set V) :=
    (tsupport_comp_subset Complex.ofReal_zero ρ).trans hρs
  have := h (hρC.toSchwartzMap hρD) hsupp
  simpa [Complex.real_smul] using this

end General

section Euclidean

variable {d : ℕ}

/-- The polynomial function `x ↦ P(x₁, …, x_d)` on `ℝᵈ` defined by `P ∈ ℂ[x₁, …, x_d]`. -/
def polyFun (P : MvPolynomial (Fin d) ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  MvPolynomial.eval (fun i ↦ (x i : ℂ)) P

/-- A constant polynomial is a constant function. -/
theorem polyFun_C (a : ℂ) : polyFun (d := d) (MvPolynomial.C a) = fun _ ↦ a := by
  funext x; simp [polyFun]

/-- The function of a sum of polynomials is the sum of the functions. -/
theorem polyFun_add (P Q : MvPolynomial (Fin d) ℂ) :
    polyFun (P + Q) = fun x ↦ polyFun P x + polyFun Q x := by
  funext x; simp [polyFun]

/-- Multiplying a polynomial by a variable multiplies its function by the coordinate. -/
theorem polyFun_mul_X (P : MvPolynomial (Fin d) ℂ) (n : Fin d) :
    polyFun (P * MvPolynomial.X n) = fun x ↦ polyFun P x * (x n : ℂ) := by
  funext x; simp [polyFun]

/-- The coordinate function `x ↦ x_n` has temperate growth. -/
theorem hasTemperateGrowth_coord (n : Fin d) :
    Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin d) ↦ (x n : ℂ)) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) n)).hasTemperateGrowth

/-- Polynomial functions have temperate growth. -/
theorem hasTemperateGrowth_polyFun (P : MvPolynomial (Fin d) ℂ) :
    Function.HasTemperateGrowth (polyFun P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [polyFun_C]; exact Function.HasTemperateGrowth.const a
  | add p q hp hq => rw [polyFun_add]; exact hp.add hq
  | mul_X p n hp => rw [polyFun_mul_X]; exact hp.mul (hasTemperateGrowth_coord n)

/-- The tempered distribution `φ ↦ ∫ φ P` defined by the polynomial `P`. -/
def polyDist (P : MvPolynomial (Fin d) ℂ) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  (hasTemperateGrowth_polyFun P).toTemperedDistribution

/-- The distribution of a polynomial, tested against `φ`. -/
theorem polyDist_apply (P : MvPolynomial (Fin d) ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    polyDist P φ = ∫ x, φ x * polyFun P x := by
  simp [polyDist, Function.HasTemperateGrowth.toTemperedDistribution_apply, smul_eq_mul]

/-- `φ · P` is integrable for Schwartz `φ`. -/
theorem integrable_mul_polyFun (P : MvPolynomial (Fin d) ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun x ↦ φ x * polyFun P x) := by
  have := (SchwartzMap.smulLeftCLM ℂ (polyFun P) φ).integrable (μ := volume)
  rw [SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_polyFun P)] at this
  simpa [smul_eq_mul, mul_comm] using this

/-- The distribution of a constant polynomial is a multiple of the Lebesgue measure. -/
theorem polyDist_C (a : ℂ) :
    polyDist (d := d) (MvPolynomial.C a) =
      a • (volume : Measure (EuclideanSpace ℝ (Fin d))).toTemperedDistribution := by
  ext φ
  rw [polyDist_apply, polyFun_C]
  change ∫ x, φ x * a = a • ∫ x, φ x
  rw [integral_mul_const, smul_eq_mul, mul_comm]

/-- The distribution of a sum of polynomials is the sum of the distributions. -/
theorem polyDist_add (P Q : MvPolynomial (Fin d) ℂ) :
    polyDist (P + Q) = polyDist P + polyDist Q := by
  ext φ
  change polyDist (P + Q) φ = polyDist P φ + polyDist Q φ
  simp only [polyDist_apply, polyFun_add, mul_add]
  exact integral_add (integrable_mul_polyFun P φ) (integrable_mul_polyFun Q φ)

/-- Multiplying a polynomial by a variable multiplies its distribution by the coordinate. -/
theorem polyDist_mul_X (P : MvPolynomial (Fin d) ℂ) (n : Fin d) :
    polyDist (P * MvPolynomial.X n) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun x ↦ ((inner ℝ x (EuclideanSpace.single n (1 : ℝ)) : ℝ) : ℂ)) (polyDist P) := by
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, polyDist_apply, polyDist_apply,
    polyFun_mul_X]
  have hg : Function.HasTemperateGrowth
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((inner ℝ x (EuclideanSpace.single n (1 : ℝ)) : ℝ) : ℂ)) := by
    simpa [EuclideanSpace.inner_single_right] using hasTemperateGrowth_coord n
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  beta_reduce
  rw [SchwartzMap.smulLeftCLM_apply_apply hg]
  simp only [EuclideanSpace.inner_single_right, smul_eq_mul, one_mul, RCLike.conj_to_real]
  ring

/-- **The Fourier transform of a polynomial is supported at the origin**: `𝓕(polyDist P)` vanishes
on `{0}ᶜ`. -/
theorem isVanishingOn_fourier_polyDist (P : MvPolynomial (Fin d) ℂ) :
    IsVanishingOn (𝓕 (polyDist P) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [polyDist_C, fourier_smul, fourier_volume_eq_delta]
    exact isVanishingOn_smul (TemperedDistribution.isVanishingOn_delta 0) a
  | add p q hp hq =>
    rw [polyDist_add, FourierAdd.fourier_add]
    exact isVanishingOn_add hp hq
  | mul_X p n hp =>
    rw [polyDist_mul_X]
    exact isVanishingOn_fourier_smulLeftCLM_inner hp _

end Euclidean

end PolynomialFourierSupport
