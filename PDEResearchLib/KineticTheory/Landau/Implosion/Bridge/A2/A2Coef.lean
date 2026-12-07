import PDEResearchLib.KineticTheory.Landau.Implosion.Bridge.FiniteRank
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.K5Bridge

/-!
# Smoothness of the coefficients `cᵢ(s) = kCoef (W₁ s) i` of `K W₁(s)`

`K W = Σᵢ cᵢ(W) Re hᵢ` with `cᵢ(W) = M⟨gᵢ, W⟩_{X⁰_η}` (`kCoef`), `gᵢ` radial test fields. For a
macro family `W₁` (jointly `C^∞`), `s ↦ cᵢ(W₁(s))` is `C^∞` and `∂ₛʲcᵢ(W₁(s)) = cᵢ(∂ₛʲW₁(s))`
(`contDiff_kCoef`): differentiation under the integral sign, the integrand being compactly
supported in `X` (`hasDerivAt_integral_clm`, `contDiff_integral_clm`).
-/

open PDEResLib (bracket continuous_bracket_rpow)
open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open KineticTheory.Implosion
open KineticTheory.Landau.Implosion (kCoef pair0 pair0Ext_apply macroToSt5 wInner_add_right)
open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability

/-! ### Partial time derivatives of jointly smooth functions -/

section Partial

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- If `F` is continuously differentiable, then the derivative of `fun τ => F (τ, x)` at `s` is
`fderiv ℝ F (s, x) (1, 0)`. -/
theorem hasDerivAt_partial_fst {F : ℝ × E → V} (hF : ContDiff ℝ 1 F) (s : ℝ) (x : E) :
    HasDerivAt (fun τ => F (τ, x)) (fderiv ℝ F (s, x) (1, 0)) s := by
  have h := ((hF.differentiable one_ne_zero) (s, x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  exact h

/-- If `F` is smooth, then `fun q : ℝ × E => deriv (fun τ => F (τ, q.2)) q.1` is smooth. -/
theorem contDiff_partial_fst {F : ℝ × E → V} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun q : ℝ × E => deriv (fun τ => F (τ, q.2)) q.1 := by
  have e : (fun q : ℝ × E => deriv (fun τ => F (τ, q.2)) q.1) =
      fun q => fderiv ℝ F q (1, 0) :=
    funext fun q => (hasDerivAt_partial_fst (hF.of_le (by exact_mod_cast le_top)) q.1 q.2).deriv
  rw [e]
  exact (hF.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- `∂ₛʲW` is jointly `C^∞` if `W` is. -/
theorem contDiff_iteratedDeriv_fst {W : ℝ → E → V} (hW : ContDiff ℝ ∞ fun q : ℝ × E => W q.1 q.2)
    (j : ℕ) : ContDiff ℝ ∞ fun q : ℝ × E => iteratedDeriv j (fun τ => W τ q.2) q.1 := by
  induction j with
  | zero => simpa using hW
  | succ j ih =>
    have h := contDiff_partial_fst ih
    have e : (fun q : ℝ × E => iteratedDeriv (j + 1) (fun τ => W τ q.2) q.1) =
        fun q => deriv (fun τ => iteratedDeriv j (fun τ => W τ q.2) τ) q.1 :=
      funext fun q => by rw [iteratedDeriv_succ]
    rw [e]
    exact h

end Partial

/-! ### Differentiation under the integral sign -/

section Integral

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ℓ : R3 → V →L[ℝ] ℝ}

/-- If `ℓ` has compact support, then the map `fun X => ℓ X (f X)` has compact support. -/
theorem hasCompactSupport_clm_apply (hℓc : HasCompactSupport ℓ) (f : R3 → V) :
    HasCompactSupport fun X => ℓ X (f X) :=
  HasCompactSupport.intro hℓc fun X hX => by
    rw [image_eq_zero_of_notMem_tsupport hX]; rfl

/-- **Differentiation under the integral sign** for a compactly supported continuous family of
functionals. -/
theorem hasDerivAt_integral_clm (hℓ : Continuous ℓ) (hℓc : HasCompactSupport ℓ) {F : ℝ × R3 → V}
    (hF : ContDiff ℝ 1 F) (s : ℝ) :
    HasDerivAt (fun τ => ∫ X, ℓ X (F (τ, X))) (∫ X, ℓ X (fderiv ℝ F (s, X) (1, 0))) s := by
  set K := tsupport ℓ
  have hK : IsCompact K := hℓc
  have hFc : Continuous F := hF.continuous
  have hDc : Continuous fun q : ℝ × R3 => fderiv ℝ F q (1, 0) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg : Continuous fun q : ℝ × R3 => ‖ℓ q.2‖ * ‖fderiv ℝ F q (1, 0)‖ :=
    (hℓ.comp continuous_snd).norm.mul hDc.norm
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s 1).prod hK).exists_bound_of_continuousOn
    hg.continuousOn
  have hbound : Integrable (K.indicator fun _ => C) := by
    refine (integrableOn_const (hK.measure_lt_top.ne)).integrable_indicator ?_
    exact (isClosed_tsupport ℓ).measurableSet
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := s)
    (F := fun τ X => ℓ X (F (τ, X))) (F' := fun τ X => ℓ X (fderiv ℝ F (τ, X) (1, 0)))
    (bound := K.indicator fun _ => C) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun τ => (hℓ.clm_apply (hFc.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    ((hℓ.clm_apply (hFc.comp (continuous_const.prodMk continuous_id)))
      |>.integrable_of_hasCompactSupport
      (hasCompactSupport_clm_apply hℓc _))
    ((hℓ.clm_apply (hDc.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun X τ hτ => ?_) hbound
    (Eventually.of_forall fun X τ _ => (ℓ X).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_partial_fst hF τ X))
  · exact h.2
  · by_cases hX : X ∈ K
    · rw [indicator_of_mem hX]
      have h1 := hC (τ, X) ⟨Metric.ball_subset_closedBall hτ, hX⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      exact ((ℓ X).le_opNorm _).trans h1
    · rw [indicator_of_notMem hX, image_eq_zero_of_notMem_tsupport hX]
      simp

/-- **Smoothness of `s ↦ ∫ ℓ(X) W(s, X) dX`**, with `∂ₛʲ` under the integral. -/
theorem contDiff_integral_clm (hℓ : Continuous ℓ) (hℓc : HasCompactSupport ℓ) {W : ℝ → R3 → V}
    (hW : ContDiff ℝ ∞ fun q : ℝ × R3 => W q.1 q.2) :
    ContDiff ℝ ∞ (fun s => ∫ X, ℓ X (W s X)) ∧ ∀ j s, iteratedDeriv j (fun s => ∫ X, ℓ X (W s X))
      s = ∫ X, ℓ X (iteratedDeriv j (fun τ => W τ X) s) := by
  set D : ℕ → ℝ × R3 → V := fun j q => iteratedDeriv j (fun τ => W τ q.2) q.1
  have hD : ∀ j, ContDiff ℝ ∞ (D j) := contDiff_iteratedDeriv_fst hW
  set G : ℕ → ℝ → ℝ := fun j s => ∫ X, ℓ X (D j (s, X))
  have hG : ∀ j s, HasDerivAt (G j) (G (j + 1) s) s := by
    intro j s
    have h := hasDerivAt_integral_clm hℓ hℓc ((hD j).of_le (by exact_mod_cast le_top)) s
    have e : ∀ X, fderiv ℝ (D j) (s, X) (1, 0) = D (j + 1) (s, X) := fun X => by
      rw [← (hasDerivAt_partial_fst ((hD j).of_le (by exact_mod_cast le_top)) s X).deriv]
      simp only [D, iteratedDeriv_succ]
    simp_rw [e] at h
    exact h
  have hiter : ∀ j, iteratedDeriv j (G 0) = G j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun s => (hG j s).deriv
  have e0 : (fun s => ∫ X, ℓ X (W s X)) = G 0 := funext fun s => by simp [G, D]
  rw [e0]
  refine ⟨contDiff_of_differentiable_iteratedDeriv fun m _ => ?_, fun j s => ?_⟩
  · rw [hiter]
    exact fun s => (hG m s).differentiableAt
  · rw [hiter]

end Integral

/-! ### The coefficients of `K` -/

/-- The real bilinear form `(u, v) ↦ Re ⟨u, v⟩_w` on `ℂ⁵ × (ℝ³ × ℝ × ℝ)` (`v` embedded). -/
def wReBil : St5 →L[ℝ] (R3 × ℝ × ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ
      (fun (u : St5) (v : R3 × ℝ × ℝ) => (wInner u (embL v)).re)
      (fun u u' v => by rw [wInner_add_left, Complex.add_re])
      (fun c u v => by
        simp only [wInner, smul_eq_mul, PiLp.smul_apply, Complex.real_smul, map_mul,
          Complex.conj_ofReal, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (wt i : ℂ) * ((c : ℂ) * conj (u i) * (embL v) i) =
          (c : ℂ) * ((wt i : ℂ) * (conj (u i) * (embL v) i)) by ring, Complex.re_ofReal_mul])
      (fun u v v' => by rw [map_add, wInner_add_right, Complex.add_re])
      (fun c u v => by
        simp only [map_smul, wInner, smul_eq_mul, PiLp.smul_apply, Complex.real_smul,
          Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (wt i : ℂ) * (conj (u i) * ((c : ℂ) * (embL v) i)) =
          (c : ℂ) * ((wt i : ℂ) * (conj (u i) * (embL v) i)) by ring, Complex.re_ofReal_mul]))

/-- `wReBil u v` equals `(wInner u (embL v)).re`. -/
theorem wReBil_apply (u : St5) (v : R3 × ℝ × ℝ) : wReBil u v = (wInner u (embL v)).re := rfl

/-- The functional `ℓ_g(X) = ⟨X⟩^η Re⟨g(X), ·⟩_w` of the `X⁰_η` pairing with `g`. -/
def pairFun (η : ℝ) (g : R3 → St5) (X : R3) : (R3 × ℝ × ℝ) →L[ℝ] ℝ := bracket X ^ η • wReBil (g X)

/-- `pair0 η g f` is the integral `∫ X, pairFun η g X (f X)`. -/
theorem pair0_eq (η : ℝ) (g : R3 → St5) (f : MacroField) :
    pair0 η g f = ∫ X, pairFun η g X (f X) := by
  simp only [pair0, pairFun, smul_apply, smul_eq_mul, wReBil_apply]
  rfl

/-- If `g` is continuous, then `pairFun η g` is continuous. -/
theorem continuous_pairFun (η : ℝ) {g : R3 → St5} (hg : Continuous g) :
    Continuous (pairFun η g) :=
  (continuous_bracket_rpow η).smul (wReBil.continuous.comp hg)

/-- If `g` has compact support, then `pairFun η g` has compact support. -/
theorem hasCompactSupport_pairFun (η : ℝ) {g : R3 → St5} (hgc : HasCompactSupport g) :
    HasCompactSupport (pairFun η g) :=
  HasCompactSupport.intro hgc fun X hX => by
    simp [pairFun, image_eq_zero_of_notMem_tsupport hX]

/-- **The coefficients of `K W₁(s)` are smooth in `s`**, with `∂ₛʲcᵢ(W₁(s)) = cᵢ(∂ₛʲW₁(s))`. -/
theorem contDiff_kCoef (η M : ℝ) {N : ℕ} (g : Fin N → radialTest) {W : ℝ → MacroField}
    (hW : ContDiff ℝ ∞ fun q : ℝ × Vel 3 => W q.1 q.2) (i : Fin N) :
    ContDiff ℝ ∞ (fun s => kCoef η M g (W s) i) ∧
      ∀ j s, iteratedDeriv j (fun s => kCoef η M g (W s) i) s = kCoef η M g (iterDtW j W s) i := by
  have hgi := (g i).2
  obtain ⟨hc, hd⟩ := contDiff_integral_clm (continuous_pairFun η hgi.1.continuous)
    (hasCompactSupport_pairFun η hgi.2.1) hW
  have hcont : ∀ j s, Continuous (iterDtW j W s) := fun j s =>
    (contDiff_iteratedDeriv_fst hW j).continuous.comp (continuous_const.prodMk continuous_id)
  have e : ∀ j s, kCoef η M g (iterDtW j W s) i =
      M * ∫ X, pairFun η (g i) X (iteratedDeriv j (fun τ => W τ X) s) := fun j s => by
    rw [kCoef, pair0Ext_apply _ _ _ (hcont j s), pair0_eq]
    rfl
  have e0 : (fun s => kCoef η M g (W s) i) = fun s => M * ∫ X, pairFun η (g i) X (W s X) :=
    funext fun s => by
      have := e 0 s
      simp only [iteratedDeriv_zero] at this
      exact this
  rw [e0]
  refine ⟨contDiff_const.mul hc, fun j s => ?_⟩
  rw [iteratedDeriv_const_mul_field, hd, e]

end KineticTheory.Landau.Implosion.A2
