import PDEResLib.KineticTheory.Foundations.Basic.Hydrodynamics
import PDEResLib.KineticTheory.Implosion.SelfSimilar.ErrorsClosedForm

/-!
# Macro/micro decomposition of the perturbation

BCGJVY §2.3 and §3.3 (arXiv 2602.05981), for an abstract collision operator.

The solution of the self-similar equation is written `F = M + M₁^{1/2} F̃` (2.19). At each
`(s, X)` the functions

  `Φ₀ = M₁^{1/2}`, `Φᵢ = κ^{1/2} V̊ᵢ M₁^{1/2}`, `Φ₄ = (κ|V̊|² − 3)/√6 · M₁^{1/2}` (2.20)

are orthonormal in `L²(ℝ³_V)`; `P_M` projects onto their span and `P_m = I − P_M` (2.21). The
linearized and nonlinear collision operators are `L_M g = M₁^{−1/2}[Q(M, M₁^{1/2}g) +
Q(M₁^{1/2}g, M)]`, `N(f, g) = M₁^{−1/2} Q(M₁^{1/2}f, M₁^{1/2}g)` (2.22a–b). The hydrodynamic
fields `W = (Ũ, P̃, B̃) = F_E(F̃)` (3.8) and the macro-perturbation `F_M(W)` (3.15) are related by
`F_E ∘ F_M = Id`, `F_M ∘ F_E = P_M` (3.16).

Phase-space functions are `g : Vel 3 → Vel 3 → ℝ`, `g X V` (as in `Landau.IsLandauSolution`); a
time-dependent one is `ℝ → Vel 3 → Vel 3 → ℝ`.

## Main statements

* `basis_orthonormal` (2.20): proved (`Φᵢ = macroBasis` of
  `KineticTheory/Foundations/Basic/Hydrodynamics.lean`);
* `FE_eq_coords` ((3.12): the moments in terms of `⟨·, Φⱼ⟩`), `pairV_basis_FM` (3.13), `FE_FM`,
  `FM_FE` (3.16): proved from `basis_orthonormal`;
* `pairV_transport_micro` (3.14): proved, with an added hypothesis `hdom` (locally uniform
  integrable bound on `⟨V⟩³ |∇_X(M₁^{1/2} g)|`). Without it the statement is false:
  `IsSmoothSchwartzV` gives no domination of `∂_X g` in `V`, so `∫ V·∇_X(M₁^{1/2}g)` need not
  equal `∇_X·∫ V M₁^{1/2}g` (counterexample in the docstring). The proof differentiates the
  vanishing momentum `∫ M₁^{1/2}g Vⱼ` under the integral
  (`hasFDerivAt_integral_of_dominated_of_fderiv_le`);
* `scaledLin_eq` (`L_M` is `L_µ` conjugated by `V ↦ Ū + C̄_s V`, multiplied by `C̄_s^{γ+3}`):
  proved from the interface (`translation`, `dilation`, bilinearity) and `isSchwartzFn_mu`,
  `isSchwartzFn_sqrt_mu_mul` (proved: Gaussians are Schwartz, `isSchwartzFn_gauss`);
* `isPerturbationSolution_iff` ((2.19) turns (2.2b) into (2.23b)): proved.
-/

open PDEResLib (bracket norm_lt_bracket)
open MeasureTheory Real Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion

/-- Phase-space functions `g(X, V)`. -/
abbrev PhaseFn := Vel 3 → Vel 3 → ℝ

/-- Hydrodynamic (macro) fields `W = (Ũ, P̃, B̃)` (BCGJVY (3.8)). -/
abbrev MacroField := Vel 3 → Vel 3 × ℝ × ℝ

/-- `g` is smooth on phase space and Schwartz in `V` for each `X`. -/
def IsSmoothSchwartzV (g : PhaseFn) : Prop :=
  ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ g p.1 p.2) ∧ ∀ X, IsSchwartzFn (g X)

/-- The velocity pairing `⟨f, g⟩_V = ∫ f g dV` (2.18b). -/
def pairV (f g : Vel 3 → ℝ) : ℝ := ∫ V, f V * g V

/-- The free-transport part `V·∇_X g`. -/
def freeTransport (g : PhaseFn) (X V : Vel 3) : ℝ := fderiv ℝ (fun Y ↦ g Y V) X V

/-- Schwartz functions are stable under translations. -/
theorem isSchwartzFn_comp_add {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) (u : Vel 3) :
    IsSchwartzFn (fun w ↦ f (w + u)) := by
  obtain ⟨φ, rfl⟩ := hf
  exact ⟨SchwartzMap.compSubConstCLM ℝ (-u) φ, by funext w; simp [sub_neg_eq_add]⟩

/-- The Gaussian `e^{−c|w|²}`. -/
def gauss (c : ℝ) (w : Vel 3) : ℝ := Real.exp (-c * ‖w‖ ^ 2)

/-- The Gaussian is smooth. -/
theorem contDiff_gauss (c : ℝ) : ContDiff ℝ ∞ (gauss c) := by
  unfold gauss; exact (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

/-- `∇ e^{−c|x|²} = −2c e^{−c|x|²} x`. -/
theorem fderiv_gauss (c : ℝ) :
    fderiv ℝ (gauss c) = fun x ↦ gauss c x • ((-c) • (2 • innerSL ℝ x)) := by
  funext x
  have h : HasFDerivAt (fun w : Vel 3 ↦ -c * ‖w‖ ^ 2) ((-c) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-c)
  exact h.exp.fderiv

/-- `|∇ᵐ e^{−c|x|²}| ≲ (1+|x|)ᵏ e^{−c|x|²}`. -/
theorem gauss_iteratedFDeriv_le {c : ℝ} (n : ℕ) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ n, ∀ x : Vel 3,
      ‖iteratedFDeriv ℝ m (gauss c) x‖ ≤ C * (1 + ‖x‖) ^ k * gauss c x := by
  induction n with
  | zero =>
    refine ⟨0, 1, zero_le_one, fun m hm x ↦ ?_⟩
    obtain rfl : m = 0 := by omega
    rw [norm_iteratedFDeriv_zero, gauss, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simp
  | succ n ih =>
    obtain ⟨k, C, hC, hk⟩ := ih
    have hL : (fun x : Vel 3 ↦ (-c) • (2 • innerSL ℝ x)).HasTemperateGrowth :=
      ((-c) • (2 • innerSL ℝ (E := Vel 3))).hasTemperateGrowth
    obtain ⟨k', C', hC', hk'⟩ := hL.norm_iteratedFDeriv_le_uniform n
    refine ⟨k + k', C + 2 ^ n * C * C', by positivity, fun m hm x ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hg : 0 ≤ gauss c x := (Real.exp_pos _).le
    have hpk : (1 + ‖x‖) ^ k ≤ (1 + ‖x‖) ^ (k + k') := pow_le_pow_right₀ h1 (by omega)
    rcases Nat.lt_or_ge m (n + 1) with hmn | hmn
    · calc ‖iteratedFDeriv ℝ m (gauss c) x‖ ≤ C * (1 + ‖x‖) ^ k * gauss c x :=
            hk m (by omega) x
        _ ≤ (C + 2 ^ n * C * C') * (1 + ‖x‖) ^ (k + k') * gauss c x := by
            gcongr
            nlinarith [mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n) hC) hC']
    obtain rfl : m = n + 1 := by omega
    rw [← norm_iteratedFDeriv_fderiv, fderiv_gauss]
    have hLs : ContDiff ℝ ∞ (fun x : Vel 3 ↦ (-c) • (2 • innerSL ℝ x)) :=
      ((-c) • (2 • innerSL ℝ (E := Vel 3))).contDiff
    refine (norm_iteratedFDeriv_smul_le (contDiff_gauss c) hLs x
      (by exact_mod_cast le_top)).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (gauss c) x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun x : Vel 3 ↦ (-c) • (2 • innerSL ℝ x)) x‖
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          (C * (1 + ‖x‖) ^ k * gauss c x) * (C' * (1 + ‖x‖) ^ k') := by
          gcongr with i hi
          · exact hk i (by simp at hi; omega) x
          · exact hk' (n - i) (by omega) x
      _ = 2 ^ n * C * C' * (1 + ‖x‖) ^ (k + k') * gauss c x := by
          have h2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [← Finset.sum_mul, ← Finset.sum_mul, h2, pow_add]; ring
      _ ≤ (C + 2 ^ n * C * C') * (1 + ‖x‖) ^ (k + k') * gauss c x := by
          gcongr; linarith [mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n) hC) hC']

/-- Gaussians are Schwartz functions. -/
theorem isSchwartzFn_gauss {c : ℝ} (hc : 0 < c) : IsSchwartzFn (gauss c) := by
  refine ⟨⟨gauss c, contDiff_gauss c, fun k n ↦ ?_⟩, rfl⟩
  obtain ⟨k', C, hC, hk⟩ := gauss_iteratedFDeriv_le (c := c) n
  obtain ⟨K, hK⟩ := KineticTheory.exists_one_add_pow_le_exp hc (k + k')
  refine ⟨C * K, fun x ↦ ?_⟩
  have h1 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
  have hK' := hK ‖x‖ (norm_nonneg _)
  have he : Real.exp (c * ‖x‖ ^ 2) * gauss c x = 1 := by
    rw [gauss, ← Real.exp_add]; simp
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (gauss c) x‖
      ≤ (1 + ‖x‖) ^ k * (C * (1 + ‖x‖) ^ k' * gauss c x) := by
        gcongr
        exact hk n le_rfl x
    _ = C * ((1 + ‖x‖) ^ (k + k') * gauss c x) := by ring
    _ ≤ C * (K * Real.exp (c * ‖x‖ ^ 2) * gauss c x) := by
        gcongr
        exact (Real.exp_pos _).le
    _ = C * K := by rw [mul_assoc K, he, mul_one]


/-- `µ` as a Gaussian. -/
theorem mu_eq_gauss : mu = fun w ↦ (2 * π * (3 / 5)) ^ (-(3 : ℝ) / 2) * gauss (5 / 6) w := by
  funext w
  simp only [mu, maxwellian, gauss, sub_zero, one_mul]
  congr 2
  ring

/-- `µ^{1/2}` as a Gaussian. -/
theorem sqrt_mu_eq_gauss : (fun w ↦ √(mu w)) =
    fun w ↦ √((2 * π * (3 / 5)) ^ (-(3 : ℝ) / 2)) * gauss (5 / 12) w := by
  funext w
  rw [mu_eq_gauss, Real.sqrt_mul (by positivity), gauss, gauss, ← Real.exp_half]
  congr 3
  ring

/-- The reference Gaussian is a Schwartz function. -/
theorem isSchwartzFn_mu : IsSchwartzFn mu := by
  rw [mu_eq_gauss]
  exact isSchwartzFn_const_mul (isSchwartzFn_gauss (by norm_num)) _

/-- `µ^{1/2} h` is Schwartz for Schwartz `h` (`µ^{1/2}` has temperate growth). -/
theorem isSchwartzFn_sqrt_mu_mul {h : Vel 3 → ℝ} (hh : IsSchwartzFn h) :
    IsSchwartzFn (fun w ↦ √(mu w) * h w) := by
  obtain ⟨ψ, rfl⟩ := hh
  obtain ⟨φ, hφ⟩ := isSchwartzFn_const_mul (isSchwartzFn_gauss (c := 5 / 12) (by norm_num))
    (√((2 * π * (3 / 5)) ^ (-(3 : ℝ) / 2)))
  have hg : (fun w ↦ √(mu w)).HasTemperateGrowth := by
    rw [sqrt_mu_eq_gauss, ← hφ]; exact φ.hasTemperateGrowth
  refine ⟨SchwartzMap.smulLeftCLM ℝ (fun w ↦ √(mu w)) ψ, ?_⟩
  funext w
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]

namespace Background

variable (B : Background)

/-- The orthonormal basis `Φᵢ(s, X, V)` (2.20): `Φᵢ = pᵢ(V̊) M₁^{1/2}` with `pᵢ = refPoly i`. -/
def basis (i : Fin 5) (s : ℝ) (X V : Vel 3) : ℝ := refPoly i (B.Vring s X V) * √(B.M1 s X V)

/-- The macro projection `P_M g = Σᵢ ⟨g, Φᵢ⟩_V Φᵢ` (2.21a), at time `s`. -/
def projMacro (s : ℝ) (g : PhaseFn) (X V : Vel 3) : ℝ :=
  ∑ i, pairV (g X) (B.basis i s X) * B.basis i s X V

/-- The micro projection `P_m = I − P_M` (2.21a). -/
def projMicro (s : ℝ) (g : PhaseFn) (X V : Vel 3) : ℝ := g X V - B.projMacro s g X V

/-- The transport operator without `∂_s`: `T g = (V·∇_X + c̄_x X·∇_X + c̄_v V·∇_V) g` (2.22a). -/
def transport (g : PhaseFn) (X V : Vel 3) : ℝ :=
  fderiv ℝ (fun Y ↦ g Y V) X (V + B.cx • X) + fderiv ℝ (g X) V (B.cv • V)

/-- The linearized collision operator `L_M g = M₁^{−1/2}[Q(M, M₁^{1/2}g) + Q(M₁^{1/2}g, M)]`
(2.22a). -/
def linColl (Q : CollisionOperator) (s : ℝ) (g : PhaseFn) (X V : Vel 3) : ℝ :=
  (√(B.M1 s X V))⁻¹ * (Q.Q (B.M s X) (fun W ↦ √(B.M1 s X W) * g X W) V +
    Q.Q (fun W ↦ √(B.M1 s X W) * g X W) (B.M s X) V)

/-- The nonlinear collision operator `N(f, g) = M₁^{−1/2} Q(M₁^{1/2}f, M₁^{1/2}g)` (2.22b). -/
def nonlinColl (Q : CollisionOperator) (s : ℝ) (f g : PhaseFn) (X V : Vel 3) : ℝ :=
  (√(B.M1 s X V))⁻¹ * Q.Q (fun W ↦ √(B.M1 s X W) * f X W) (fun W ↦ √(B.M1 s X W) * g X W) V

/-- `I₁(g) = ⟨V·∇_X(M₁^{1/2} g), V̊⟩_V` (2.22c). -/
def momentI1 (s : ℝ) (g : PhaseFn) (X : Vel 3) : Vel 3 :=
  ∫ V, fderiv ℝ (fun Y ↦ √(B.M1 s Y V) * g Y V) X V • B.Vring s X V

/-- `I₂(g) = ⟨V·∇_X(M₁^{1/2} g), ⅓|V̊|²⟩_V` (2.22c). -/
def momentI2 (s : ℝ) (g : PhaseFn) (X : Vel 3) : ℝ :=
  ∫ V, fderiv ℝ (fun Y ↦ √(B.M1 s Y V) * g Y V) X V * (‖B.Vring s X V‖ ^ 2 / 3)

/-- `d_M = ½(∂_s + T) log M₁ + (3/2) c̄_v` (6.3). -/
def dM (s : ℝ) (X V : Vel 3) : ℝ :=
  1 / 2 * (deriv (fun τ ↦ Real.log (B.M1 τ X V)) s +
    B.transport (fun Y W ↦ Real.log (B.M1 s Y W)) X V) + 3 / 2 * B.cv

/-- `d̃_M = −½ V·∇_X log M₁` (6.3). -/
def dMtilde (s : ℝ) (X V : Vel 3) : ℝ :=
  -(1 / 2) * freeTransport (fun Y W ↦ Real.log (B.M1 s Y W)) X V

/-- The hydrodynamic fields `F_E(F̃) = (Ũ, P̃, B̃)` (3.8b):
`Ũ = ⟨M₁^{1/2}F̃, (V − Ū)/C̄_s⟩_V`, `P̃ = ⟨M₁^{1/2}F̃, |V − Ū|²/(3C̄_s²)⟩_V`,
`B̃ = ⟨M₁^{1/2}F̃, 1 − |V − Ū|²/(3C̄_s²)⟩_V`. -/
def FE (s : ℝ) (g : PhaseFn) (X : Vel 3) : Vel 3 × ℝ × ℝ :=
  (∫ V, (√(B.M1 s X V) * g X V) • B.Vring s X V,
    ∫ V, √(B.M1 s X V) * g X V * (‖B.Vring s X V‖ ^ 2 / 3),
    ∫ V, √(B.M1 s X V) * g X V * (1 - ‖B.Vring s X V‖ ^ 2 / 3))

/-- The macro-perturbation `F_M(Ũ, P̃, B̃) = (P̃ + B̃)Φ₀ + κ^{1/2} Ũᵢ Φᵢ + (2P̃ − 3B̃)/√6 · Φ₄`
(3.15a). -/
def FM (s : ℝ) (W : MacroField) (X V : Vel 3) : ℝ :=
  ((W X).2.1 + (W X).2.2) * B.basis 0 s X V +
    √kappa * ((W X).1 0 * B.basis 1 s X V + (W X).1 1 * B.basis 2 s X V +
      (W X).1 2 * B.basis 3 s X V) +
    (2 * (W X).2.1 - 3 * (W X).2.2) / √6 * B.basis 4 s X V

/-- The index map `Fin 5 → HydroIdx 3` of the basis (2.20). -/
def hidx : Fin 5 → HydroIdx 3 := ![.mass, .mom 0, .mom 1, .mom 2, .energy]

/-- `Θ̄_s^{1/2} = √(3/5) C̄_s`. -/
theorem sqrt_thetaS (s : ℝ) (X : Vel 3) : √(B.thetaS s X) = √(3 / 5) * B.Cs s X := by
  rw [thetaS, Real.sqrt_mul (by norm_num), Real.sqrt_sq (B.Cs_pos s X).le]

/-- `pᵢ(V̊)` are the hydrodynamic polynomials. -/
theorem refPoly_Vring (i : Fin 5) (s : ℝ) (X V : Vel 3) :
    refPoly i (B.Vring s X V) = hydroPoly (B.Ubar X) (B.thetaS s X) (hidx i) V := by
  have hC := B.Cs_pos s X
  have h35 : √(3 / 5 : ℝ) * √kappa = 1 := by
    rw [← Real.sqrt_mul (by norm_num), kappa]; norm_num
  have h35' : (0 : ℝ) < √(3 / 5) := by positivity
  fin_cases i
  · rfl
  all_goals simp only [refPoly, hidx, hydroPoly, Vring, sqrt_thetaS, Fin.reduceFinMk,
    Matrix.cons_val, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hC, mul_pow]
  · field_simp; linear_combination (V 0 - B.Ubar X 0) * h35
  · field_simp; linear_combination (V 1 - B.Ubar X 1) * h35
  · field_simp; linear_combination (V 2 - B.Ubar X 2) * h35
  · rw [thetaS, show √(2 * ((3 : ℕ) : ℝ)) = √6 by norm_num, kappa]
    field_simp
    ring

/-- `Φᵢ = macroBasis`. -/
theorem basis_eq_macroBasis (i : Fin 5) (s : ℝ) (X V : Vel 3) :
    refPoly i (B.Vring s X V) * √(B.M1 s X V) =
      macroBasis (B.Ubar X) (B.thetaS s X) (hidx i) V := by
  rw [macroBasis, refPoly_Vring]; rfl

/-- The index map is injective. -/
theorem hidx_injective : Function.Injective hidx := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [hidx] at h)

/-- `⟨Φᵢ, Φⱼ⟩_V = δᵢⱼ` (2.20). -/
theorem basis_orthonormal (s : ℝ) (X : Vel 3) (i j : Fin 5) :
    pairV (B.basis i s X) (B.basis j s X) = if i = j then 1 else 0 := by
  simp_rw [pairV, basis, basis_eq_macroBasis]
  rw [integral_macroBasis_mul_macroBasis (B.thetaS_pos s X) (by norm_num)]
  exact if_congr hidx_injective.eq_iff rfl rfl

/-- The polynomials `pᵢ` are continuous. -/
theorem continuous_refPoly (i : Fin 5) : Continuous (refPoly i) := by
  match i with
  | 0 => exact continuous_const
  | 1 => change Continuous fun v : Vel 3 ↦ √kappa * v 0; fun_prop
  | 2 => change Continuous fun v : Vel 3 ↦ √kappa * v 1; fun_prop
  | 3 => change Continuous fun v : Vel 3 ↦ √kappa * v 2; fun_prop
  | 4 => change Continuous fun v : Vel 3 ↦ (kappa * ‖v‖ ^ 2 - 3) / √6; fun_prop

/-- `Φᵢ(s, X, ·)` is continuous. -/
theorem continuous_basis (i : Fin 5) (s : ℝ) (X : Vel 3) : Continuous (B.basis i s X) := by
  unfold basis Vring M1 maxwellian
  exact ((continuous_refPoly i).comp (by fun_prop)).mul (by fun_prop)

/-- `x = Σₖ xₖ eₖ` in `ℝ³`. -/
theorem vec_eq_sum (x : Vel 3) : x = ∑ k : Fin 3, x k • EuclideanSpace.single k (1 : ℝ) := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_three]


/-- The coordinates of `F_M(W)` in the basis `Φᵢ` (3.13). -/
noncomputable def fmCoef (w : Vel 3 × ℝ × ℝ) : Fin 5 → ℝ :=
  ![w.2.1 + w.2.2, √kappa * w.1 0, √kappa * w.1 1, √kappa * w.1 2, (2 * w.2.1 - 3 * w.2.2) / √6]

/-- `F_M(W) = Σᵢ cᵢ(W) Φᵢ`. -/
theorem FM_eq_sum (s : ℝ) (W : MacroField) (X V : Vel 3) :
    B.FM s W X V = ∑ i, fmCoef (W X) i * B.basis i s X V := by
  simp [FM, fmCoef, Fin.sum_univ_five]; ring

/-- `F_M` is additive in the macro field. -/
theorem FM_add (s : ℝ) (W W' : MacroField) (X V : Vel 3) :
    B.FM s (W + W') X V = B.FM s W X V + B.FM s W' X V := by
  simp only [FM_eq_sum, ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  fin_cases i <;> simp [fmCoef] <;> ring

/-- `Φᵢ² ∈ L¹` (from `‖Φᵢ‖ = 1`). -/
theorem integrable_basis_sq (i : Fin 5) (s : ℝ) (X : Vel 3) :
    Integrable (fun V ↦ B.basis i s X V * B.basis i s X V) := by
  by_contra h
  have h1 := B.basis_orthonormal s X i i
  rw [ite_eq_left rfl, pairV, integral_undef h] at h1
  exact zero_ne_one h1

/-- `ΦᵢΦⱼ ∈ L¹`. -/
theorem integrable_basis_mul (i j : Fin 5) (s : ℝ) (X : Vel 3) :
    Integrable (fun V ↦ B.basis i s X V * B.basis j s X V) := by
  refine Integrable.mono' (((B.integrable_basis_sq i s X).add
    (B.integrable_basis_sq j s X)).div_const 2)
    ((B.continuous_basis i s X).mul (B.continuous_basis j s X)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun V ↦ ?_)
  set a := B.basis i s X V
  set b := B.basis j s X V
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  change |a| * |b| ≤ (a * a + b * b) / 2
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]

/-- `⟨Σᵢ cᵢΦᵢ, Φⱼ⟩ = cⱼ`. -/
theorem pairV_sum_basis (c : Fin 5 → ℝ) (s : ℝ) (X : Vel 3) (j : Fin 5) :
    pairV (fun V ↦ ∑ i, c i * B.basis i s X V) (B.basis j s X) = c j := by
  unfold pairV
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ ↦ (B.integrable_basis_mul i j s X).const_mul (c i))]
  simp_rw [integral_const_mul]
  have h : ∀ i, ∫ V, B.basis i s X V * B.basis j s X V = if i = j then 1 else 0 :=
    fun i ↦ B.basis_orthonormal s X i j
  simp [h]

/-- `⟨F_M(W), Φⱼ⟩ = cⱼ(W)`. -/
theorem pairV_FM (s : ℝ) (W : MacroField) (X : Vel 3) (j : Fin 5) :
    pairV (B.FM s W X) (B.basis j s X) = fmCoef (W X) j := by
  have : B.FM s W X = fun V ↦ ∑ i, fmCoef (W X) i * B.basis i s X V := by
    funext V; exact B.FM_eq_sum s W X V
  rw [this, pairV_sum_basis]


/-- `F_M(W) Φⱼ ∈ L¹`. -/
theorem integrable_FM_mul (s : ℝ) (W : MacroField) (X : Vel 3) (j : Fin 5) :
    Integrable (fun V ↦ B.FM s W X V * B.basis j s X V) := by
  have : (fun V ↦ B.FM s W X V * B.basis j s X V) =
      fun V ↦ ∑ i, fmCoef (W X) i * (B.basis i s X V * B.basis j s X V) := by
    funext V; rw [FM_eq_sum, Finset.sum_mul]; simp_rw [mul_assoc]
  rw [this]
  exact integrable_finsetSum _ fun i _ ↦ (B.integrable_basis_mul i j s X).const_mul _

/-- `Φᵢ ∈ L²`. -/
theorem memLp_basis (i : Fin 5) (s : ℝ) (X : Vel 3) : MemLp (B.basis i s X) 2 := by
  rw [memLp_two_iff_integrable_sq (B.continuous_basis i s X).aestronglyMeasurable]
  simpa [sq] using B.integrable_basis_sq i s X

/-- `f Φᵢ ∈ L¹` for Schwartz `f`. -/
theorem integrable_mul_basis_of_schwartz {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) (i : Fin 5)
    (s : ℝ) (X : Vel 3) : Integrable (fun V ↦ f V * B.basis i s X V) := by
  obtain ⟨φ, rfl⟩ := hf
  exact (φ.memLp 2 two_ne_zero).integrable_mul (B.memLp_basis i s X)

/-- The moments (3.8b) in terms of the coordinates `aⱼ = ⟨g, Φⱼ⟩` (3.12)–(3.13). -/
theorem FE_eq_coords (s : ℝ) (g : PhaseFn) (X : Vel 3)
    (hg : ∀ j, Integrable (fun V ↦ g X V * B.basis j s X V)) :
    B.FE s g X =
      ((pairV (g X) (B.basis 1 s X) / √kappa) • EuclideanSpace.single 0 (1 : ℝ) +
        (pairV (g X) (B.basis 2 s X) / √kappa) • EuclideanSpace.single 1 (1 : ℝ) +
        (pairV (g X) (B.basis 3 s X) / √kappa) • EuclideanSpace.single 2 (1 : ℝ),
      (√6 * pairV (g X) (B.basis 4 s X) + 3 * pairV (g X) (B.basis 0 s X)) / (3 * kappa),
      pairV (g X) (B.basis 0 s X) -
        (√6 * pairV (g X) (B.basis 4 s X) + 3 * pairV (g X) (B.basis 0 s X)) / (3 * kappa)) := by
  have hk : √kappa ≠ 0 := by unfold kappa; positivity
  have h6 : √6 ≠ 0 := by positivity
  have hκ : kappa ≠ 0 := by unfold kappa; norm_num
  have hU : ∀ V, (√(B.M1 s X V) * g X V) • B.Vring s X V =
      (g X V * B.basis 1 s X V / √kappa) • EuclideanSpace.single 0 (1 : ℝ) +
      (g X V * B.basis 2 s X V / √kappa) • EuclideanSpace.single 1 (1 : ℝ) +
      (g X V * B.basis 3 s X V / √kappa) • EuclideanSpace.single 2 (1 : ℝ) := by
    intro V
    simp only [basis, refPoly]
    ext i; fin_cases i <;> simp <;> field_simp
  have hPt : ∀ V, √(B.M1 s X V) * g X V * (‖B.Vring s X V‖ ^ 2 / 3) =
      (√6 * (g X V * B.basis 4 s X V) + 3 * (g X V * B.basis 0 s X V)) / (3 * kappa) := by
    intro V
    simp only [basis, refPoly]
    field_simp
    ring
  have hP2 : ∫ V, √(B.M1 s X V) * g X V * (‖B.Vring s X V‖ ^ 2 / 3) =
      (√6 * pairV (g X) (B.basis 4 s X) + 3 * pairV (g X) (B.basis 0 s X)) / (3 * kappa) := by
    simp_rw [hPt]
    rw [integral_div, integral_add ((hg 4).const_mul _) ((hg 0).const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  have h3 : ∀ V, √(B.M1 s X V) * g X V * (1 - ‖B.Vring s X V‖ ^ 2 / 3) =
      g X V * B.basis 0 s X V - √(B.M1 s X V) * g X V * (‖B.Vring s X V‖ ^ 2 / 3) := by
    intro V; simp only [basis, refPoly]; ring
  refine Prod.ext ?_ (Prod.ext hP2 ?_)
  · simp only [FE]
    simp_rw [hU]
    let e (i : Fin 3) : Vel 3 := EuclideanSpace.single i 1
    let f (i : Fin 3) (V : Vel 3) : Vel 3 :=
      (g X V * B.basis ⟨i.val + 1, by omega⟩ s X V / √kappa) • e i
    have hf (i : Fin 3) : Integrable (f i) :=
      ((hg _).div_const _).smul_const (e i)
    change (∫ V, (f 0 + f 1 + f 2) V) = _
    have h01 : (∫ V, (f 0 + f 1) V) = (∫ V, f 0 V) + ∫ V, f 1 V :=
      integral_add (hf 0) (hf 1)
    have h012 : (∫ V, (f 0 + f 1 + f 2) V) = (∫ V, (f 0 + f 1) V) + ∫ V, f 2 V :=
      integral_add ((hf 0).add (hf 1)) (hf 2)
    rw [h012, h01]
    dsimp only [f, e]
    rw [integral_smul_const, integral_smul_const, integral_smul_const, integral_div,
      integral_div, integral_div]
    rfl
  · simp only [FE]
    simp_rw [h3]
    rw [integral_sub (hg 0) (by simp_rw [hPt]; exact (((hg 4).const_mul _).add
      ((hg 0).const_mul _)).div_const _), hP2]
    rfl

/-- `F_E ∘ F_M = Id` (3.16). -/
theorem FE_FM (s : ℝ) (W : MacroField) : B.FE s (B.FM s W) = W := by
  have hk : √kappa ≠ 0 := by unfold kappa; positivity
  have h6 : √6 ≠ 0 := by positivity
  funext X
  rw [B.FE_eq_coords s _ X (B.integrable_FM_mul s W X)]
  simp only [pairV_FM, fmCoef, Matrix.cons_val, mul_div_cancel_left₀ _ hk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · conv_rhs => rw [vec_eq_sum (W X).1, Fin.sum_univ_three]
  · simp only; unfold kappa; field_simp; ring
  · simp only; unfold kappa; field_simp; ring


/-- `F_M ∘ F_E = P_M` on phase-space Schwartz functions (3.16). -/
theorem FM_FE (s : ℝ) {g : PhaseFn} (hg : ∀ X, IsSchwartzFn (g X)) :
    B.FM s (B.FE s g) = B.projMacro s g := by
  have hk : √kappa ≠ 0 := by unfold kappa; positivity
  have h6 : √6 ≠ 0 := by positivity
  have hκ : kappa ≠ 0 := by unfold kappa; norm_num
  funext X V
  rw [FM_eq_sum, B.FE_eq_coords s g X (fun j ↦ B.integrable_mul_basis_of_schwartz (hg X) j s X)]
  simp only [projMacro, fmCoef, Fin.sum_univ_five, Matrix.cons_val]
  simp only [Fin.isValue, add_sub_cancel, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same,
    smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
    add_zero, Fin.reduceEq, one_ne_zero, zero_add]
  unfold kappa
  field_simp
  ring


/-- **Scaling of `L_M`** (the reduction of BCGJVY Lemma 6.4 to the reference Gaussian): with
`g̊(V̊) = g(Ū + C̄_s V̊)`, `L_M g (V) = C̄_s^{γ+3} (L_µ g̊)(V̊)`. Uses only `dilation`,
`translation` and bilinearity. -/
theorem scaledLin_eq (Q : CollisionOperator) (s : ℝ) {g : PhaseFn} (hg : ∀ X, IsSchwartzFn (g X))
    (X V : Vel 3) :
    B.linColl Q s g X V = B.Cs s X ^ (Q.γ + 3) *
      Q.refLin (fun W ↦ g X (B.Ubar X + B.Cs s X • W)) (B.Vring s X V) := by
  have hC := B.Cs_pos s X
  set C := B.Cs s X with hCdef
  set U := B.Ubar X
  set gr : Vel 3 → ℝ := fun W ↦ g X (U + C • W) with hgr
  set h : Vel 3 → ℝ := fun w ↦ √(mu w) * gr w with hh
  set c₀ : ℝ := √(C⁻¹ ^ 3) with hc₀
  have hgrS : IsSchwartzFn gr := by
    have := isSchwartzFn_comp_smul (isSchwartzFn_comp_add (hg X) U) hC.ne'
    simpa [hgr, add_comm] using this
  have hhS : IsSchwartzFn h := isSchwartzFn_sqrt_mu_mul hgrS
  -- the local Maxwellians as rescaled reference functions
  have hM : B.M s X = fun W ↦ mu (C⁻¹ • (W + -U)) := by
    funext W; rw [M_eq_mu, Vring, sub_eq_add_neg]
  have hMg : (fun W ↦ √(B.M1 s X W) * g X W) = fun W ↦ c₀ * h (C⁻¹ • (W + -U)) := by
    funext W
    rw [M1_eq_mu, Real.sqrt_mul (by positivity), hh, hgr]
    simp only [Vring, sub_eq_add_neg, smul_smul, mul_inv_cancel₀ hC.ne', one_smul, hc₀, U]
    rw [show U + (W + -U) = W by abel]
    ring
  -- the operator in the rescaled variables
  have hmuS := isSchwartzFn_mu
  have hl : 0 < C⁻¹ := inv_pos.mpr hC
  have key : ∀ f k : Vel 3 → ℝ, IsSchwartzFn f → IsSchwartzFn k →
      Q.Q (fun W ↦ f (C⁻¹ • (W + -U))) (fun W ↦ k (C⁻¹ • (W + -U))) V =
        C ^ (Q.γ + 3) * Q.Q f k (B.Vring s X V) := by
    intro f k hf hk
    have h1 := Q.translation (isSchwartzFn_comp_smul hf hl.ne') (isSchwartzFn_comp_smul hk hl.ne')
      (-U) V
    refine h1.trans ?_
    rw [Q.dilation hf hk _ hl, Real.inv_rpow hC.le, ← Real.rpow_neg_one, ← Real.rpow_mul hC.le]
    simp only [Vring, sub_eq_add_neg]
    congr 2
    ring
  have hc0S : IsSchwartzFn (fun w ↦ c₀ * h w) := isSchwartzFn_const_mul hhS c₀
  have hc0 : c₀ ≠ 0 := by rw [hc₀]; positivity
  have hsm : (fun w ↦ c₀ * h w) = c₀ • h := by funext w; simp
  unfold linColl
  rw [hM, hMg, key mu (fun w ↦ c₀ * h w) hmuS hc0S, key (fun w ↦ c₀ * h w) mu hc0S hmuS,
    hsm, Q.smul_right c₀ hmuS hhS, Q.smul_left c₀ hhS hmuS, M1_eq_mu,
    Real.sqrt_mul (by positivity)]
  simp only [Pi.smul_apply, smul_eq_mul, CollisionOperator.refLin]
  rw [← hCdef]
  have hmu : (fun w ↦ √(mu w) * gr w) = h := rfl
  rw [hmu]
  field_simp
  rw [hc₀, inv_pow, one_div]

/-! ### Smoothness and Schwartz regularity of the local Maxwellians -/

/-- `µ` is smooth. -/
theorem contDiff_mu : ContDiff ℝ ∞ mu := by
  rw [mu_eq_gauss]; exact contDiff_const.mul (contDiff_gauss _)

/-- `(s, X, V) ↦ µ(V̊)` is smooth. -/
theorem contDiff_mu_Vring :
    ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ mu (B.Vring p.1 p.2.1 p.2.2)) := by
  have hC := B.contDiff_Cs3
  have hU : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ B.Ubar p.2.1) := by
    have h := B.P.contDiff_vel.comp (contDiff_fst.comp (contDiff_snd (E := ℝ) (F := Vel 3 × Vel 3)))
    exact h
  have hCi := hC.inv fun p ↦ (B.Cs_pos p.1 p.2.1).ne'
  exact contDiff_mu.comp (hCi.smul ((contDiff_snd.comp contDiff_snd).sub hU))

/-- `M` is jointly smooth. -/
theorem contDiff_M : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ B.M p.1 p.2.1 p.2.2) := by
  simp_rw [M_eq_mu]; exact B.contDiff_mu_Vring

/-- `M₁` is jointly smooth. -/
theorem contDiff_M1 : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ B.M1 p.1 p.2.1 p.2.2) := by
  simp_rw [M1_eq_mu]
  have hC := B.contDiff_Cs3
  exact ((hC.inv fun p ↦ (B.Cs_pos p.1 p.2.1).ne').pow 3).mul B.contDiff_mu_Vring

/-- `M₁ > 0`. -/
theorem M1_pos (s : ℝ) (X V : Vel 3) : 0 < B.M1 s X V :=
  maxwellian_pos one_pos (B.thetaS_pos s X) V

/-- `M₁^{1/2}` is jointly smooth. -/
theorem contDiff_sqrtM1 :
    ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ √(B.M1 p.1 p.2.1 p.2.2)) :=
  B.contDiff_M1.sqrt fun p ↦ (B.M1_pos p.1 p.2.1 p.2.2).ne'

/-- `M(s, X, ·)` is a Schwartz function. -/
theorem isSchwartzFn_M (s : ℝ) (X : Vel 3) : IsSchwartzFn (B.M s X) := by
  have hC := B.Cs_pos s X
  have h := isSchwartzFn_comp_add (isSchwartzFn_comp_smul isSchwartzFn_mu (inv_pos.mpr hC).ne')
    (-B.Ubar X)
  convert h using 1
  funext W; rw [M_eq_mu, Vring, sub_eq_add_neg]

/-- `M₁(s, X, ·)^{1/2} g` is a Schwartz function for Schwartz `g`. -/
theorem isSchwartzFn_sqrtM1_mul (s : ℝ) (X : Vel 3) {g : Vel 3 → ℝ} (hg : IsSchwartzFn g) :
    IsSchwartzFn (fun W ↦ √(B.M1 s X W) * g W) := by
  have hC := B.Cs_pos s X
  set C := B.Cs s X with hCdef
  set U := B.Ubar X with hUdef
  set gr : Vel 3 → ℝ := fun W ↦ g (U + C • W) with hgr
  have hgrS : IsSchwartzFn gr := by
    have := isSchwartzFn_comp_smul (isSchwartzFn_comp_add hg U) hC.ne'
    simpa [gr, add_comm] using this
  have h1 := isSchwartzFn_const_mul (isSchwartzFn_comp_add (isSchwartzFn_comp_smul
    (isSchwartzFn_sqrt_mu_mul hgrS) (inv_pos.mpr hC).ne') (-U)) (√(C⁻¹ ^ 3))
  convert h1 using 1
  funext W
  rw [M1_eq_mu, Real.sqrt_mul (by positivity)]
  simp only [Vring, gr, sub_eq_add_neg, smul_smul, mul_inv_cancel₀ hC.ne', one_smul, ← hCdef,
    ← hUdef]
  rw [show U + (W + -U) = W by abel]
  ring

/-- `F̃` solves the perturbation equation (2.23b) on `[0, ∞)`:
`(∂_s + T + d_M − (3/2)c̄_v) F̃ = ε_s⁻¹ L_M F̃ + ε_s⁻¹ N(F̃, F̃) − M₁^{−1/2} E_M`, with
`ε_s = ε₀ e^{−ωs}`. -/
def IsPerturbationSolution (Q : CollisionOperator) (ε₀ : ℝ) (Ft : ℝ → PhaseFn) : Prop :=
  (∀ s, 0 ≤ s → ∀ X, IsSchwartzFn (Ft s X)) ∧
  ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ Ft p.1 p.2.1 p.2.2) ∧
  ∀ s, 0 < s → ∀ X V,
    deriv (fun τ ↦ Ft τ X V) s + B.transport (Ft s) X V +
        (B.dM s X V - 3 / 2 * B.cv) * Ft s X V =
      (ε₀ * Real.exp (-(omega Q.γ B.r * s)))⁻¹ *
          (B.linColl Q s (Ft s) X V + B.nonlinColl Q s (Ft s) (Ft s) X V) -
        (√(B.M1 s X V))⁻¹ * B.errorM s X V

/-- **The perturbation equation** (BCGJVY (2.23)): `F = M + M₁^{1/2} F̃` solves the self-similar
equation (2.2b) (with `c_f = 0`, `c_x = 1/r`, `c_v = 1/r − 1`) iff `F̃` solves (2.23b). -/
theorem isPerturbationSolution_iff (Q : CollisionOperator) (ε₀ : ℝ) (Ft : ℝ → PhaseFn)
    (hreg : ∀ s, 0 ≤ s → ∀ X, IsSchwartzFn (Ft s X))
    (hsm : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ Ft p.1 p.2.1 p.2.2)) :
    IsSelfSimilarSolution Q 0 B.cx B.cv ε₀
        (fun s X V ↦ B.M s X V + √(B.M1 s X V) * Ft s X V) ↔
      B.IsPerturbationSolution Q ε₀ Ft := by
  set F : ℝ → Vel 3 → Vel 3 → ℝ := fun s X V ↦ B.M s X V + √(B.M1 s X V) * Ft s X V with hFdef
  have key : ∀ s, 0 < s → ∀ X V,
      ssDeriv B.cx B.cv F s X V - (0 * F s X V +
        (ssKnudsen Q.γ 0 B.cv ε₀ s)⁻¹ * Q.Q (F s X) (F s X) V) =
      √(B.M1 s X V) * ((deriv (fun τ ↦ Ft τ X V) s + B.transport (Ft s) X V +
        (B.dM s X V - 3 / 2 * B.cv) * Ft s X V) -
        ((ε₀ * Real.exp (-(omega Q.γ B.r * s)))⁻¹ *
          (B.linColl Q s (Ft s) X V + B.nonlinColl Q s (Ft s) (Ft s) X V) -
          (√(B.M1 s X V))⁻¹ * B.errorM s X V)) := by
    intro s hs X V
    set p : ℝ × Vel 3 × Vel 3 := (s, X, V)
    have hm1 := B.M1_pos s X V
    have hq : 0 < √(B.M1 s X V) := Real.sqrt_pos.2 hm1
    have hq2 : √(B.M1 s X V) ^ 2 = B.M1 s X V := Real.sq_sqrt hm1.le
    have hM : HasFDerivAt (unc3 B.M) (fderiv ℝ (unc3 B.M) p) p :=
      (B.contDiff_M.differentiable (by simp) p).hasFDerivAt
    have hM1 : HasFDerivAt (unc3 B.M1) (fderiv ℝ (unc3 B.M1) p) p :=
      (B.contDiff_M1.differentiable (by simp) p).hasFDerivAt
    have hFt : HasFDerivAt (unc3 Ft) (fderiv ℝ (unc3 Ft) p) p :=
      (hsm.differentiable (by simp) p).hasFDerivAt
    have hsq := hM1.sqrt hm1.ne'
    have hlog : HasFDerivAt (unc3 fun τ Y W ↦ Real.log (B.M1 τ Y W)) _ p := hM1.log hm1.ne'
    have hF : HasFDerivAt (unc3 F) _ p := hM.add (hsq.mul hFt)
    have eF := ssDeriv_eq (cx := B.cx) (cv := B.cv) hF
    have eM : B.errorM s X V = _ := ssDeriv_eq (cx := B.cx) (cv := B.cv) hM
    have eFt : deriv (fun τ ↦ Ft τ X V) s + B.transport (Ft s) X V =
        fderiv ℝ (unc3 Ft) p (1, B.cx • X + V, B.cv • V) := by
      rw [transport, add_comm V, ← ssDeriv_eq hFt]
      simp only [ssDeriv]; ring
    have eL : B.dM s X V - 3 / 2 * B.cv =
        1 / 2 * ((unc3 B.M1 p)⁻¹ • fderiv ℝ (unc3 B.M1) p) (1, B.cx • X + V, B.cv • V) := by
      rw [dM, transport, add_comm V, ← ssDeriv_eq (cx := B.cx) (cv := B.cv) hlog]
      simp only [ssDeriv]; ring
    -- the collision term
    set u : Vel 3 → ℝ := fun W ↦ √(B.M1 s X W) * Ft s X W with hu
    have hMS := B.isSchwartzFn_M s X
    have huS : IsSchwartzFn u := B.isSchwartzFn_sqrtM1_mul s X (hreg s hs.le X)
    have hMuS : IsSchwartzFn (B.M s X + u) := by
      obtain ⟨φ, hφ⟩ := hMS; obtain ⟨ψ, hψ⟩ := huS
      exact ⟨φ + ψ, by funext W; exact congrArg₂ (· + ·) (congrFun hφ W) (congrFun hψ W)⟩
    have hFsX : F s X = B.M s X + u := rfl
    have hMM : Q.Q (B.M s X) (B.M s X) = 0 :=
      Q.maxwellian_self (B.rhoS s X) (B.Ubar X) (B.thetaS s X) (B.thetaS_pos s X)
    have eQ : Q.Q (F s X) (F s X) V =
        Q.Q (B.M s X) u V + Q.Q u (B.M s X) V + Q.Q u u V := by
      rw [hFsX, Q.add_left hMS huS hMuS, Q.add_right hMS hMS huS, Q.add_right huS hMS huS, hMM]
      simp only [Pi.add_apply, Pi.zero_apply]
      ring
    have hK : ssKnudsen Q.γ 0 B.cv ε₀ s = ε₀ * Real.exp (-(omega Q.γ B.r * s)) :=
      ssKnudsen_eq _ _ _ _
    rw [eF, eM, eFt, eL, eQ, hK]
    simp only [linColl, nonlinColl, add_apply, smul_apply, smul_eq_mul]
    have e1 : unc3 B.M1 p = B.M1 s X V := rfl
    have e2 : Ft p.1 p.2.1 p.2.2 = Ft s X V := rfl
    simp only [e1, e2, F, ← hu]
    set q := √(B.M1 s X V)
    rw [← hq2]
    field_simp
    ring
  constructor
  · rintro ⟨-, -, hE⟩
    refine ⟨hreg, hsm, fun s hs X V ↦ ?_⟩
    have h := key s hs X V
    have hE' : ssDeriv B.cx B.cv F s X V = 0 * F s X V +
        (ssKnudsen Q.γ 0 B.cv ε₀ s)⁻¹ * Q.Q (F s X) (F s X) V := hE s hs X V
    rw [hE', sub_self] at h
    have hq : √(B.M1 s X V) ≠ 0 := (Real.sqrt_pos.2 (B.M1_pos s X V)).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hq)
  · rintro ⟨-, -, hE⟩
    refine ⟨fun s hs X ↦ ?_, B.contDiff_M.add (B.contDiff_sqrtM1.mul hsm), fun s hs X V ↦ ?_⟩
    · obtain ⟨φ, hφ⟩ := B.isSchwartzFn_M s X
      obtain ⟨ψ, hψ⟩ := B.isSchwartzFn_sqrtM1_mul s X (hreg s hs X)
      exact ⟨φ + ψ, by funext W; exact congrArg₂ (· + ·) (congrFun hφ W) (congrFun hψ W)⟩
    · have h := key s hs X V
      rw [hE s hs X V, sub_self, mul_zero] at h
      exact sub_eq_zero.mp h

/-- The microscopic part `U` has zero momentum (step in the proof of `pairV_transport_micro`). -/
private theorem pairV_transport_micro_hmom {B : Background} {s : ℝ} {g : PhaseFn}
    (hg : IsSmoothSchwartzV g) {U : Vel 3 → Vel 3 → ℝ}
    (hU_def : U = fun Z V ↦ √(B.M1 s Z V) * g Z V)
    (ha : ∀ Y (i : Fin 5), pairV (g Y) (B.basis i s Y) = 0) : ∀ Y (j : Fin 3), ∫ V, U Y V * V j = 0
    := by
  subst hU_def
  set U : Vel 3 → Vel 3 → ℝ := fun Z V ↦ √(B.M1 s Z V) * g Z V with hU_def
  intro Y j
  have hC := (B.Cs_pos s Y).ne'
  have hk : √kappa ≠ 0 := by unfold kappa; positivity
  have i0 := B.integrable_mul_basis_of_schwartz (hg.2 Y) 0 s Y
  have h0 := ha Y 0
  unfold pairV at h0
  fin_cases j
  all_goals
    first
    | (have i1 := B.integrable_mul_basis_of_schwartz (hg.2 Y) 1 s Y
       have h1 := ha Y 1; unfold pairV at h1
       have e : ∀ V, U Y V * V 0 = B.Ubar Y 0 * (g Y V * B.basis 0 s Y V) +
           B.Cs s Y / √kappa * (g Y V * B.basis 1 s Y V) := by
         intro V; simp only [U, basis, refPoly, Vring, PiLp.smul_apply, PiLp.sub_apply,
           smul_eq_mul]; field_simp; ring
       simp only [Fin.zero_eta, Fin.isValue]
       simp_rw [e]
       rw [integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul,
         integral_const_mul, h0, h1]; ring)
    | (have i1 := B.integrable_mul_basis_of_schwartz (hg.2 Y) 2 s Y
       have h1 := ha Y 2; unfold pairV at h1
       have e : ∀ V, U Y V * V 1 = B.Ubar Y 1 * (g Y V * B.basis 0 s Y V) +
           B.Cs s Y / √kappa * (g Y V * B.basis 2 s Y V) := by
         intro V; simp only [U, basis, refPoly, Vring, PiLp.smul_apply, PiLp.sub_apply,
           smul_eq_mul]; field_simp; ring
       simp only [Fin.mk_one, Fin.isValue]
       simp_rw [e]
       rw [integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul,
         integral_const_mul, h0, h1]; ring)
    | (have i1 := B.integrable_mul_basis_of_schwartz (hg.2 Y) 3 s Y
       have h1 := ha Y 3; unfold pairV at h1
       have e : ∀ V, U Y V * V 2 = B.Ubar Y 2 * (g Y V * B.basis 0 s Y V) +
           B.Cs s Y / √kappa * (g Y V * B.basis 3 s Y V) := by
         intro V; simp only [U, basis, refPoly, Vring, PiLp.smul_apply, PiLp.sub_apply,
           smul_eq_mul]; field_simp; ring
       simp only [Fin.reduceFinMk, Fin.isValue]
       simp_rw [e]
       rw [integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul,
         integral_const_mul, h0, h1]; ring)

/-- The integral of `V j` times the `j`-th velocity derivative of `U` vanishes (step in the proof of
`pairV_transport_micro`). -/
private theorem pairV_transport_micro_hcomp (B : Background) (s : ℝ) {g : PhaseFn}
    (hg : IsSmoothSchwartzV g) {X : Vel 3} {ε : ℝ} (hε : ε > 0) {G : Vel 3 → ℝ}
    (hGi : Integrable (fun V ↦ bracket V ^ 3 * G V) volume) {U : Vel 3 → Vel 3 → ℝ}
    (hU_def : U = fun Z V ↦ √(B.M1 s Z V) * g Z V) {dU : Vel 3 → Vel 3 → (Vel 3 →L[ℝ] ℝ)}
    (hdU_def : dU = fun Y V ↦ fderiv ℝ (fun Z ↦ U Z V) Y)
    (hdUd : ∀ Y V, HasFDerivAt (fun Z ↦ U Z V) (dU Y V) Y) (hdUc : Continuous (fun V ↦ dU X V))
    (hmom : ∀ Y (j : Fin 3), ∫ V, U Y V * V j = 0) (hUc : ∀ Y, Continuous (fun V ↦ U Y V))
    (hcj : ∀ j : Fin 3, Continuous (fun V : Vel 3 ↦ V j))
    (hF'b : ∀ (j : Fin 3) (Y : Vel 3), Y ∈ Metric.ball X ε → ∀ V, ‖V j • dU Y V‖ ≤ bracket V ^ 3 * G
    V) (hF'i : ∀ j : Fin 3, Integrable (fun V ↦ V j • dU X V)) :
    ∀ j : Fin 3, ∫ V, V j * dU X V (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  subst hdU_def hU_def
  set U : Vel 3 → Vel 3 → ℝ := fun Z V ↦ √(B.M1 s Z V) * g Z V with hU_def
  set dU : Vel 3 → Vel 3 → (Vel 3 →L[ℝ] ℝ) := fun Y V ↦ fderiv ℝ (fun Z ↦ U Z V) Y with hdU_def
  intro j
  have hF_int : Integrable (fun V ↦ U X V * V j) := by
    obtain ⟨φ, hφ⟩ := B.isSchwartzFn_sqrtM1_mul s X (hg.2 X)
    refine (φ.integrable_pow_mul volume 1).mono' ((hUc X).mul (hcj j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun V ↦ ?_)
    have hφV : φ V = U X V := congrFun hφ V
    rw [Real.norm_eq_abs, abs_mul, pow_one, hφV, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs (V j) ▸ PiLp.norm_apply_le V j)
      (abs_nonneg _)
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun Y V ↦ U Y V * V j) (F' := fun Y V ↦ V j • dU Y V)
    (bound := fun V ↦ bracket V ^ 3 * G V) (Metric.ball_mem_nhds X hε)
    (Filter.Eventually.of_forall fun Y ↦ ((hUc Y).mul (hcj j)).aestronglyMeasurable) hF_int
    ((hcj j).smul hdUc).aestronglyMeasurable
    (Filter.Eventually.of_forall fun V Y hY ↦ hF'b j Y hY V) hGi
    (Filter.Eventually.of_forall fun V Y _ ↦ (hdUd Y V).mul_const (V j))
  have hzero : (fun Y ↦ ∫ V, U Y V * V j) = fun _ ↦ (0 : ℝ) := funext fun Y ↦ hmom Y j
  rw [hzero] at hderiv
  have h0 := hderiv.unique (hasFDerivAt_const (0 : ℝ) X)
  have := congrArg (fun L : Vel 3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single j (1 : ℝ))) h0
  simp only [zero_apply] at this
  rw [ContinuousLinearMap.integral_apply (hF'i j)] at this
  simpa using this

/-- The macro moments of the transport of a micro function (3.14): for `g = P_m g`,
`⟨M₁^{−1/2}V·∇_X(M₁^{1/2}g), Φ₀⟩ = 0`, `… Φᵢ⟩ = κ^{1/2} I₁,ᵢ`, `… Φ₄⟩ = (3κ/√6) I₂`.

The hypothesis `hdom` (a locally uniform integrable bound on `⟨V⟩³ |∇_X(M₁^{1/2} g)|` near `X`)
justifies differentiating `∫ V M₁^{1/2} g dV ≡ 0` under the integral. It was added to the original
statement, which is false without it: `IsSmoothSchwartzV` gives no domination of `∂_X g` in `V`,
and `M₁^{1/2}g = X₁ρ(V) + X₁²[ψ(V + m e₁/X₁) − ψ(V − m e₁/X₁)]` (compactly supported `ρ, ψ` with
suitable moments; the bumps escape to infinity as `X₁ → 0`) is smooth and micro, but has
`⟨…, Φ₀⟩ = ∫ V₁ ρ = 1` at `X = 0`. -/
theorem pairV_transport_micro (s : ℝ) {g : PhaseFn} (hg : IsSmoothSchwartzV g)
    (hm : B.projMicro s g = g) (X : Vel 3)
    (hdom : ∃ ε > 0, ∃ G : Vel 3 → ℝ, Integrable (fun V ↦ bracket V ^ 3 * G V) ∧
      ∀ Y ∈ Metric.ball X ε, ∀ V, ‖fderiv ℝ (fun Z ↦ √(B.M1 s Z V) * g Z V) Y‖ ≤ G V) :
    let J : Vel 3 → ℝ := fun V ↦
      (√(B.M1 s X V))⁻¹ * fderiv ℝ (fun Y ↦ √(B.M1 s Y V) * g Y V) X V
    pairV J (B.basis 0 s X) = 0 ∧
    pairV J (B.basis 1 s X) = √kappa * B.momentI1 s g X 0 ∧
    pairV J (B.basis 2 s X) = √kappa * B.momentI1 s g X 1 ∧
    pairV J (B.basis 3 s X) = √kappa * B.momentI1 s g X 2 ∧
    pairV J (B.basis 4 s X) = 3 * kappa / √6 * B.momentI2 s g X := by
  intro J
  obtain ⟨ε, hε, G, hGi, hG⟩ := hdom
  set U : Vel 3 → Vel 3 → ℝ := fun Z V ↦ √(B.M1 s Z V) * g Z V with hUdef
  -- joint smoothness and the partial derivative in `X`
  have hUj : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ U p.1 p.2) := by
    have h1 : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ √(B.M1 s p.1 p.2)) := by
      have := B.contDiff_sqrtM1.comp ((contDiff_const (c := s)).prodMk contDiff_id)
      exact this
    exact h1.mul hg.1
  set dU : Vel 3 → Vel 3 → (Vel 3 →L[ℝ] ℝ) := fun Y V ↦ fderiv ℝ (fun Z ↦ U Z V) Y with hdU
  have hdU_eq : ∀ Y V, dU Y V = (fderiv ℝ (fun p : Vel 3 × Vel 3 ↦ U p.1 p.2) (Y, V)).comp
      (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)) := by
    intro Y V
    have hd : HasFDerivAt (fun p : Vel 3 × Vel 3 ↦ U p.1 p.2)
        (fderiv ℝ (fun p : Vel 3 × Vel 3 ↦ U p.1 p.2) (Y, V)) (Y, V) :=
      (hUj.differentiable (by simp) _).hasFDerivAt
    have hin : HasFDerivAt (fun Z : Vel 3 ↦ (Z, V))
        (ContinuousLinearMap.inl ℝ (Vel 3) (Vel 3)) Y :=
      (hasFDerivAt_id Y).prodMk (hasFDerivAt_const V Y)
    exact (hd.comp Y hin).fderiv
  have hdUd : ∀ Y V, HasFDerivAt (fun Z ↦ U Z V) (dU Y V) Y := by
    intro Y V
    have hd : DifferentiableAt ℝ (fun p : Vel 3 × Vel 3 ↦ U p.1 p.2) (Y, V) :=
      hUj.differentiable (by simp) _
    have hin : DifferentiableAt ℝ (fun Z : Vel 3 ↦ (Z, V)) Y :=
      (differentiableAt_id).prodMk (differentiableAt_const V)
    exact (hd.comp Y hin).hasFDerivAt
  have hdUc : Continuous (fun V ↦ dU X V) := by
    simp_rw [hdU_eq]
    exact ((hUj.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hG0 : ∀ V, 0 ≤ G V := fun V ↦ (norm_nonneg _).trans (hG X (Metric.mem_ball_self hε) V)
  have hj1 : ∀ V : Vel 3, 1 ≤ bracket V := fun V ↦ by
    unfold bracket; rw [Real.one_le_sqrt]; nlinarith [norm_nonneg V]
  have hnj : ∀ V : Vel 3, ‖V‖ ≤ bracket V := fun V ↦ (norm_lt_bracket V).le
  -- integrability of `D(V) φ(V)` for `|φ| ≲ ⟨V⟩²`
  set D : Vel 3 → ℝ := fun V ↦ dU X V V with hD
  have hDc : Continuous D := hdUc.clm_apply continuous_id
  have hDb : ∀ V : Vel 3, |D V| ≤ bracket V * G V := by
    intro V
    calc |D V| ≤ ‖dU X V‖ * ‖V‖ := by
          rw [← Real.norm_eq_abs]; exact (dU X V).le_opNorm V
      _ ≤ G V * bracket V := mul_le_mul (hG X (Metric.mem_ball_self hε) V) (hnj V) (norm_nonneg _)
          (hG0 V)
      _ = _ := mul_comm _ _
  have hint : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Vel 3 → E),
      Continuous φ → (∃ K, ∀ V, ‖φ V‖ ≤ K * bracket V ^ 2) → Integrable (fun V ↦ D V • φ V) := by
    intro E _ _ φ hφ ⟨K, hK⟩
    refine Integrable.mono' (hGi.const_mul K) (hDc.smul hφ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun V ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hKV := hK V
    have hK0 : 0 ≤ K * bracket V ^ 2 := (norm_nonneg _).trans hKV
    calc |D V| * ‖φ V‖ ≤ (bracket V * G V) * (K * bracket V ^ 2) :=
          mul_le_mul (hDb V) hKV (norm_nonneg _) (mul_nonneg (by linarith [hj1 V]) (hG0 V))
      _ = K * (bracket V ^ 3 * G V) := by ring
  have hcoord : ∀ (V : Vel 3) (j : Fin 3), |V j| ≤ bracket V := fun V j ↦
    (Real.norm_eq_abs (V j) ▸ PiLp.norm_apply_le V j).trans (hnj V)
  have hj3 : ∀ V : Vel 3, bracket V ≤ bracket V ^ 3 := fun V ↦ by
    have := hj1 V; nlinarith [mul_le_mul this this zero_le_one (by linarith)]
  -- (A) the micro condition: all moments of `U(Y, ·)` against `1, V` vanish
  have ha : ∀ Y (i : Fin 5), pairV (g Y) (B.basis i s Y) = 0 := by
    intro Y i
    have hP : (fun V ↦ ∑ i, pairV (g Y) (B.basis i s Y) * B.basis i s Y V) = fun _ ↦ 0 := by
      funext V
      have := congrFun (congrFun hm Y) V
      unfold projMicro at this
      change B.projMacro s g Y V = 0
      linarith
    have := B.pairV_sum_basis (fun i ↦ pairV (g Y) (B.basis i s Y)) s Y i
    rw [hP] at this
    simpa [pairV] using this.symm
  have hmom : ∀ Y (j : Fin 3), ∫ V, U Y V * V j = 0 := pairV_transport_micro_hmom hg rfl ha
  -- (B) differentiating `Y ↦ ∫ U(Y, V) Vⱼ dV ≡ 0` under the integral
  have hUc : ∀ Y, Continuous (fun V ↦ U Y V) := fun Y ↦ by
    have h := hUj.continuous.comp ((continuous_const (y := Y)).prodMk (continuous_id (X := Vel 3)))
    exact h
  have hcj : ∀ j : Fin 3, Continuous (fun V : Vel 3 ↦ V j) := fun j ↦ by fun_prop
  have hF'b : ∀ (j : Fin 3) (Y : Vel 3), Y ∈ Metric.ball X ε → ∀ V,
      ‖V j • dU Y V‖ ≤ bracket V ^ 3 * G V := by
    intro j Y hY V
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((hcoord V j).trans (hj3 V)) (hG Y hY V) (norm_nonneg _)
      (pow_nonneg (by linarith [hj1 V]) 3)
  have hF'i : ∀ j : Fin 3, Integrable (fun V ↦ V j • dU X V) :=
    fun j ↦ hGi.mono' ((hcj j).smul hdUc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun V ↦ hF'b j X (Metric.mem_ball_self hε) V)
  have hcomp : ∀ j : Fin 3, ∫ V, V j * dU X V (EuclideanSpace.single j (1 : ℝ)) = 0 :=
      pairV_transport_micro_hcomp B s hg hε hGi rfl rfl hdUd hdUc hmom hUc hcj hF'b hF'i
  -- (C) `∫ V·∇_X U dV = 0`
  have hD0 : ∫ V, D V = 0 := by
    have e : ∀ V, D V = ∑ j : Fin 3, V j * dU X V (EuclideanSpace.single j (1 : ℝ)) := by
      intro V
      change dU X V V = _
      have hV := congrArg (dU X V) (vec_eq_sum V)
      rw [hV, map_sum]
      simp [smul_eq_mul]
    have hi : ∀ j : Fin 3, Integrable (fun V ↦ V j * dU X V (EuclideanSpace.single j (1 : ℝ))) :=
      fun j ↦ by simpa using (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j (1 : ℝ))).integrable_comp (hF'i j)
    simp_rw [e]
    rw [integral_finsetSum _ fun j _ ↦ hi j]
    exact Finset.sum_eq_zero fun j _ ↦ hcomp j
  -- (D) the five moments
  have hJΦ : ∀ i V, J V * B.basis i s X V = D V * refPoly i (B.Vring s X V) := by
    intro i V
    have hq : 0 < √(B.M1 s X V) := Real.sqrt_pos.2 (B.M1_pos s X V)
    change (√(B.M1 s X V))⁻¹ * D V * (refPoly i (B.Vring s X V) * √(B.M1 s X V)) = _
    field_simp
  have hpair : ∀ i, pairV J (B.basis i s X) = ∫ V, D V * refPoly i (B.Vring s X V) := by
    intro i; unfold pairV; simp_rw [hJΦ]
  set Kr := (B.Cs s X)⁻¹ * (1 + ‖B.Ubar X‖) with hKr
  have hKr0 : 0 ≤ Kr := mul_nonneg (inv_pos.mpr (B.Cs_pos s X)).le (by positivity)
  have hVrc : Continuous (fun V ↦ B.Vring s X V) := by
    change Continuous (fun V ↦ (B.Cs s X)⁻¹ • (V - B.Ubar X)); fun_prop
  have hVrb : ∀ V : Vel 3, ‖B.Vring s X V‖ ≤ Kr * bracket V := by
    intro V
    have hC := B.Cs_pos s X
    change ‖(B.Cs s X)⁻¹ • (V - B.Ubar X)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC), hKr, mul_assoc]
    gcongr
    calc ‖V - B.Ubar X‖ ≤ ‖V‖ + ‖B.Ubar X‖ := norm_sub_le _ _
      _ ≤ bracket V + ‖B.Ubar X‖ * bracket V := by
          gcongr
          · exact hnj V
          · nlinarith [hj1 V, norm_nonneg (B.Ubar X)]
      _ = _ := by ring
  have hj2 : ∀ V : Vel 3, bracket V ≤ bracket V ^ 2 := fun V ↦ by nlinarith [hj1 V]
  have iD : Integrable D := by
    have := hint (fun _ ↦ (1 : ℝ)) continuous_const ⟨1, fun V ↦ by
      simp only [norm_one, one_mul]; nlinarith [hj1 V]⟩
    simpa using this
  have iVr : Integrable (fun V ↦ D V • B.Vring s X V) :=
    hint _ hVrc ⟨Kr, fun V ↦ (hVrb V).trans (by gcongr; exact hj2 V)⟩
  have iN2 : Integrable (fun V ↦ D V * (‖B.Vring s X V‖ ^ 2 / 3)) := by
    have := hint (fun V ↦ ‖B.Vring s X V‖ ^ 2 / 3) (by fun_prop) ⟨Kr ^ 2 / 3, fun V ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := pow_le_pow_left₀ (norm_nonneg _) (hVrb V) 2
      rw [mul_pow] at this
      linarith⟩
    simpa using this
  have hI1 : ∀ j : Fin 3, B.momentI1 s g X j = ∫ V, D V * B.Vring s X V j := by
    intro j
    have := (EuclideanSpace.proj j : Vel 3 →L[ℝ] ℝ).integral_comp_comm iVr
    simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] at this
    rw [this]; rfl
  have hk : ∀ j : Fin 3, ∫ V, D V * (√kappa * B.Vring s X V j) =
      √kappa * ∫ V, D V * B.Vring s X V j := by
    intro j
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpair]; simpa [refPoly] using hD0
  · rw [hpair, hI1]; exact hk 0
  · rw [hpair, hI1]; exact hk 1
  · rw [hpair, hI1]; exact hk 2
  · rw [hpair]
    have e : ∀ V, D V * refPoly 4 (B.Vring s X V) =
        3 * kappa / √6 * (D V * (‖B.Vring s X V‖ ^ 2 / 3)) - 3 / √6 * D V := by
      intro V; simp only [refPoly]; ring
    simp_rw [e]
    rw [integral_sub (iN2.const_mul _) (iD.const_mul _), integral_const_mul,
      integral_const_mul, hD0, mul_zero, sub_zero]
    rfl

end Background

end KineticTheory.Implosion

end
