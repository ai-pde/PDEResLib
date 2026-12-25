import PDE.Background.HarmonicAnalysis.FourierMultiplierAdjoint

/-!
# The free Schrödinger group `S(t) = e^{itΔ}` on `L²(V)` as a Fourier multiplier

With Mathlib's Fourier transform `𝓕 f(ξ) = ∫ e^{-2πi⟪x,ξ⟫} f(x) dx` on a finite-dimensional real
inner product space `V`, the solution operator of the free Schrödinger equation
`i uₜ + Δu = 0` (equivalently `uₜ = iΔu`, `−i uₜ = Δu`) is the unimodular Fourier multiplier

  `𝓕(S(t)f)(ξ) = e^{−itω(ξ)} 𝓕f(ξ)`,  `ω(ξ) = 4π²‖ξ‖²`

(since `𝓕(Δf)(ξ) = −4π²‖ξ‖² 𝓕f(ξ)`). We define `schrodingerSymbol t` and the bounded operator
`propagator t : L²(V) →L[ℂ] L²(V)` and prove

* `norm_propagator`: `‖S(t)f‖₂ = ‖f‖₂` (mass conservation / unitarity);
* `propagator_zero`, `propagator_propagator`: `S(0) = 1`, `S(t)S(s) = S(t+s)` (group law);
* `inner_propagator`, `adjoint_propagator`: `⟪S(t)f, g⟫ = ⟪f, S(−t)g⟫`, `S(t)* = S(−t)`;
* `continuous_propagator`: `t ↦ S(t)f` is continuous into `L²` (strong continuity);
* `fourier_propagator`, `coeFn_fourier_propagator`: `𝓕(S(t)f) = e^{−itω} · 𝓕f` in `L²` and a.e.
-/

open MeasureTheory FourierMultiplierL2 Real
open scoped FourierTransform ENNReal

noncomputable section

namespace Schrodinger

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Schrödinger symbol `e^{−itω(ξ)}`, `ω(ξ) = 4π²‖ξ‖²` (Mathlib's frequency variable). -/
def schrodingerSymbol (t : ℝ) : BoundedSymbol V where
  m := fun ξ => Complex.exp (((-(t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * Complex.I)
  measurable := by fun_prop
  bound := 1
  norm_le := fun ξ => by rw [Complex.norm_exp_ofReal_mul_I]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma schrodingerSymbol_m (t : ℝ) (ξ : V) :
    (schrodingerSymbol t : BoundedSymbol V).m ξ =
      Complex.exp (((-(t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * Complex.I) := rfl

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma norm_schrodingerSymbol_m (t : ℝ) (ξ : V) :
    ‖(schrodingerSymbol t : BoundedSymbol V).m ξ‖ = 1 := by
  rw [schrodingerSymbol_m, Complex.norm_exp_ofReal_mul_I]

/-- The free Schrödinger propagator `S(t) = 𝓕⁻ e^{−itω} 𝓕` as a bounded operator on `L²(V)`. -/
def propagator (t : ℝ) : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  multiplierCLM (schrodingerSymbol t)

lemma propagator_apply (t : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    propagator t f = multiplier (schrodingerSymbol t) f := rfl

/-- **Mass conservation / unitarity**: `‖S(t)f‖₂ = ‖f‖₂`. -/
theorem norm_propagator (t : ℝ) (f : Lp ℂ 2 (volume : Measure V)) : ‖propagator t f‖ = ‖f‖ :=
  norm_multiplier_of_norm_eq_one _ (norm_schrodingerSymbol_m t) f

/-- `S(0) = 1`. -/
theorem propagator_zero (f : Lp ℂ 2 (volume : Measure V)) : propagator 0 f = f := by
  rw [propagator_apply, multiplier_congr (s₂ := BoundedSymbol.one), multiplier_one]
  funext ξ
  simp [schrodingerSymbol_m]

/-- **Group law**: `S(t) S(s) = S(t + s)`. -/
theorem propagator_propagator (t s : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    propagator t (propagator s f) = propagator (t + s) f := by
  rw [propagator_apply, propagator_apply, propagator_apply, multiplier_multiplier]
  refine multiplier_congr (funext fun ξ => ?_) f
  rw [BoundedSymbol.mul_m, schrodingerSymbol_m, schrodingerSymbol_m, schrodingerSymbol_m,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The conjugate symbol of `S(t)` is the symbol of `S(−t)`. -/
theorem conjSymbol_schrodingerSymbol_m (t : ℝ) :
    (schrodingerSymbol t : BoundedSymbol V).conjSymbol.m = (schrodingerSymbol (-t)).m := by
  funext ξ
  rw [BoundedSymbol.conjSymbol_m, schrodingerSymbol_m, schrodingerSymbol_m, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- `⟪S(t)f, g⟫ = ⟪f, S(−t)g⟫` in `L²`. -/
theorem inner_propagator (t : ℝ) (f g : Lp ℂ 2 (volume : Measure V)) :
    inner ℂ (propagator t f) g = inner ℂ f (propagator (-t) g) := by
  rw [propagator_apply, propagator_apply, inner_multiplier_left,
    multiplier_congr (conjSymbol_schrodingerSymbol_m t) g]

/-- **The adjoint of the Schrödinger propagator**: `S(t)* = S(−t)`. -/
theorem adjoint_propagator (t : ℝ) :
    ContinuousLinearMap.adjoint (propagator t : Lp ℂ 2 (volume : Measure V) →L[ℂ] _) =
      propagator (-t) := by
  rw [propagator, adjoint_multiplierCLM]
  exact ContinuousLinearMap.ext fun g => multiplier_congr (conjSymbol_schrodingerSymbol_m t) g

/-- `𝓕(S(t)f) = e^{−itω} · 𝓕f` in `L²`. -/
theorem fourier_propagator (t : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    (𝓕 (propagator t f) : Lp ℂ 2 (volume : Measure V)) = mulL2 (schrodingerSymbol t) (𝓕 f) := by
  rw [propagator_apply, multiplier, FourierTransform.fourier_fourierInv_eq]

/-- The multiplier identity pointwise a.e.: `𝓕(S(t)f)(ξ) = e^{−it·4π²‖ξ‖²} 𝓕f(ξ)` for a.e. `ξ`. -/
theorem coeFn_fourier_propagator (t : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    ((𝓕 (propagator t f) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume]
      fun ξ => Complex.exp (-(Complex.I * t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) *
        (𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ := by
  rw [fourier_propagator]
  refine (coeFn_mulL2 _ _).trans (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [schrodingerSymbol_m]
  congr 2
  push_cast
  ring

/-- **Strong continuity**: `t ↦ S(t)f` is continuous into `L²`. -/
theorem continuous_propagator (f : Lp ℂ 2 (volume : Measure V)) :
    Continuous fun t : ℝ => propagator t f := by
  rw [continuous_iff_continuousAt]
  intro t₀
  simp only [ContinuousAt, propagator_apply]
  refine tendsto_multiplier (fun t => schrodingerSymbol t) (schrodingerSymbol t₀) (C := 1)
    (fun t ξ => (norm_schrodingerSymbol_m t ξ).le) (fun ξ => ?_) f
  simp only [schrodingerSymbol_m]
  exact (Continuous.tendsto (by fun_prop) t₀)

end Schrodinger

end
