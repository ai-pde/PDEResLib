import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Estimates
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Radial
import PDEResearchLib.Toolkit.Calculus.Differentiation.TaylorPolynomialVanishingDerivative
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Liouville theorems for harmonic functions

Let `E` be a finite-dimensional real inner product space of dimension `n` and `Δ` Mathlib's
Laplacian. For `u : E → ℝ` of class `C²` with `Δu = 0` on all of `E`:

## Main results

* `PDEResLib.Laplace.apply_eq_apply_of_bounded`: **Liouville's theorem**, a bounded harmonic
  function is constant; `PDEResLib.Laplace.eq_zero_of_integrable`,
  `PDEResLib.Laplace.eq_zero_of_memLp_two`: an `L¹` or `L²` harmonic function vanishes (`n ≥ 1`).
* `PDEResLib.Laplace.apply_eq_apply_of_sublinear`: Liouville for sublinear growth `|u(x)| ≤ φ(‖x‖)`,
  `φ(R)/R → 0`.
* `PDEResLib.Laplace.iteratedFDeriv_eq_zero_of_polynomial_growth`,
  `PDEResLib.Laplace.exists_mvPolynomial_of_polynomial_growth`: a harmonic function with
  `|u(x)| ≤ C (1 + ‖x‖)^k` has `D^{k+1} u ≡ 0` and is a polynomial of degree `≤ k`.
* `PDEResLib.Laplace.radial_harmonic_const`: a radial harmonic function on `E` is constant
  (`n ≥ 2`).

## Implementation notes

The Liouville theorems let the radius go to infinity in the interior gradient estimate
`|∂_w u(x)| ≤ (n/R) sup_{B̄(x,R)} |u| ‖w‖` (`PDEResLib.Laplace.fderiv_apply_bound_sup`), or in the
mean value property for the integrability statements. Radial harmonic functions are handled
through the radial Laplacian `PDEResLib.Laplace.laplacian_comp_norm` (`Operator/Radial.lean`).
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace
open scoped RealInnerProductSpace Laplacian ContDiff

namespace PDEResLib.Laplace

/-! ### Bounded harmonic functions -/

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A nonnegative real number `a` with `a ≤ K / r` for every `r ≥ 1` vanishes. -/
theorem eq_zero_of_le_div {a K : ℝ} (ha : 0 ≤ a) (h : ∀ r : ℝ, 1 ≤ r → a ≤ K / r) : a = 0 := by
  by_contra hne
  have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  set r : ℝ := max 1 ((K + 1) / a) with hr_def
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr2 : (K + 1) / a ≤ r := le_max_right _ _
  have h1 := h r hr1
  rw [le_div_iff₀ (by linarith)] at h1
  rw [div_le_iff₀ hpos] at hr2
  linarith

/-- The derivative of a bounded harmonic function on `E` vanishes. -/
theorem fderiv_eq_zero_of_bounded {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hharm : ∀ x, Δ u x = 0)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M) (x : E) : fderiv ℝ u x = 0 := by
  ext w
  rw [_root_.zero_apply]
  refine abs_eq_zero.mp (eq_zero_of_le_div (abs_nonneg _) (K := finrank ℝ E * M * ‖w‖)
    fun r hr => ?_)
  refine (fderiv_apply_bound_sup isOpen_univ (c := x) (r := r) (by linarith) (subset_univ _)
    hu.contDiffOn (fun y _ => hharm y) (fun y _ => hM y) w).trans (le_of_eq ?_)
  ring

/-- **Liouville's theorem**: a bounded `C²` harmonic function on `E` is constant. -/
theorem apply_eq_apply_of_bounded {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hharm : ∀ x, Δ u x = 0) {M : ℝ}
    (hM : ∀ x, |u x| ≤ M) : ∀ x y, u x = u y :=
  is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num))
    (fderiv_eq_zero_of_bounded hu hharm hM)

/-- **An integrable harmonic function on `E` vanishes** (`n ≥ 1`): `u ∈ C² ∩ L¹`, `Δu = 0` ⇒
`u ≡ 0`. -/
theorem eq_zero_of_integrable [Nontrivial E] {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, Δ u x = 0) (hint : Integrable u) : ∀ x, u x = 0 := by
  intro x
  set α := (volume : Measure E).real (ball 0 1)
  have hα : 0 < α := measureReal_ball_pos 0 one_pos
  set N := ∫ y, |u y|
  refine abs_eq_zero.mp (eq_zero_of_le_div (abs_nonneg _) (K := N / α) fun r hr => ?_)
  have hr0 : 0 < r := by linarith
  have h1 := abs_mul_volume_le_integral_abs isOpen_univ (c := x) hr0 (subset_univ _)
    hu.contDiffOn (fun y _ => hharm y)
  have h2 : ∫ y in ball x r, |u y| ≤ N :=
    setIntegral_le_integral hint.abs (ae_of_all _ fun y => abs_nonneg _)
  rw [measureReal_ball_eq_mul x hr0] at h1
  have hpow : r ≤ r ^ finrank ℝ E := le_self_pow₀ hr finrank_pos.ne'
  rw [div_div, le_div_iff₀ (by positivity)]
  calc |u x| * (α * r) ≤ |u x| * (r ^ finrank ℝ E * α) :=
        mul_le_mul_of_nonneg_left
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hpow hα.le) (abs_nonneg _)
    _ ≤ N := h1.trans h2

/-- **A square-integrable harmonic function on `E` vanishes** (`n ≥ 1`): `u ∈ C² ∩ L²`, `Δu = 0`
⇒ `u ≡ 0` (mean value property and `2a|u| ≤ u² + a²`, i.e. Cauchy–Schwarz on balls). -/
theorem eq_zero_of_memLp_two [Nontrivial E] {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, Δ u x = 0) (hL2 : MemLp u 2) : ∀ x, u x = 0 := by
  intro x
  set α := (volume : Measure E).real (ball 0 1)
  have hα : 0 < α := measureReal_ball_pos 0 one_pos
  set S := ∫ y, u y ^ 2
  have hsq : Integrable (fun y => u y ^ 2) := hL2.integrable_sq
  -- key estimate: `|u(x)|² |B(x,r)| ≤ ‖u‖₂²`
  have hkey : ∀ r : ℝ, 0 < r → |u x| ^ 2 * (volume : Measure E).real (ball x r) ≤ S := by
    intro r hr
    set a := |u x|
    set V := (volume : Measure E).real (ball x r)
    have hV : 0 < V := measureReal_ball_pos x hr
    have h1 : a * V ≤ ∫ y in ball x r, |u y| :=
      abs_mul_volume_le_integral_abs isOpen_univ hr (subset_univ _) hu.contDiffOn
        (fun y _ => hharm y)
    have hint_abs : IntegrableOn (fun y => |u y|) (ball x r) :=
      integrableOn_ball_of_continuousOn hu.continuous.continuousOn.abs
    have hint_sq : IntegrableOn (fun y => u y ^ 2) (ball x r) := hsq.integrableOn
    have h2 : ∫ y in ball x r, 2 * a * |u y| ≤ ∫ y in ball x r, (u y ^ 2 + a ^ 2) := by
      refine setIntegral_mono_on (hint_abs.const_mul _)
        (hint_sq.add (integrableOn_const measure_ball_lt_top.ne))
        isOpen_ball.measurableSet fun y _ => ?_
      nlinarith [sq_nonneg (|u y| - a), sq_abs (u y)]
    rw [integral_const_mul, integral_add hint_sq (integrableOn_const measure_ball_lt_top.ne),
      setIntegral_const, smul_eq_mul] at h2
    have h3 : ∫ y in ball x r, u y ^ 2 ≤ S :=
      setIntegral_le_integral hsq (ae_of_all _ fun y => sq_nonneg _)
    have h4 : 2 * a * (a * V) ≤ 2 * a * ∫ y in ball x r, |u y| :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hsq0 : |u x| ^ 2 = 0 := by
    refine eq_zero_of_le_div (sq_nonneg _) (K := S / α) fun r hr => ?_
    have hr0 : 0 < r := by linarith
    have h := hkey r hr0
    rw [measureReal_ball_eq_mul x hr0] at h
    have hpow : r ≤ r ^ finrank ℝ E := le_self_pow₀ hr finrank_pos.ne'
    rw [div_div, le_div_iff₀ (by positivity)]
    calc |u x| ^ 2 * (α * r) ≤ |u x| ^ 2 * (r ^ finrank ℝ E * α) :=
          mul_le_mul_of_nonneg_left
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hpow hα.le) (sq_nonneg _)
      _ ≤ S := h
  exact abs_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq0)

end Bounded

/-! ### Liouville for sublinear growth -/

section Growth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `φ(R)/R → 0` as `R → ∞`, then `φ(c + R)/R → 0` for every shift `c`. -/
theorem tendsto_shift_div {φ : ℝ → ℝ} (hlim : Tendsto (fun R => φ R / R) atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun R => φ (c + R) / R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R => φ (c + R) / (c + R)) atTop (𝓝 0) :=
    hlim.comp (tendsto_atTop_add_const_left atTop c tendsto_id)
  have h2 : Tendsto (fun R : ℝ => (c + R) / R) atTop (𝓝 1) := by
    have : Tendsto (fun R : ℝ => c / R + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with R hR
    field_simp
  have h3 := h1.mul h2
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ne_atTop 0, eventually_gt_atTop (-c)] with R hR hcR
  have hcR' : c + R ≠ 0 := by linarith
  field_simp

/-- **Liouville with sublinear growth, derivative form**: if `u` is `C²` harmonic on `E` and
`|u(x)| ≤ φ(‖x‖)` with `φ` nondecreasing and `φ(R)/R → 0`, then `Du ≡ 0`. -/
theorem fderiv_eq_zero_of_sublinear {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hharm : ∀ x, Δ u x = 0)
    {φ : ℝ → ℝ} (hφ : Monotone φ) (hgrowth : ∀ x, |u x| ≤ φ ‖x‖)
    (hlim : Tendsto (fun R => φ R / R) atTop (𝓝 0)) (x : E) : fderiv ℝ u x = 0 := by
  ext w
  rw [_root_.zero_apply]
  set f : ℝ → ℝ := fun R => (finrank ℝ E * ‖w‖) * (φ (‖x‖ + R) / R) with hf_def
  have hf : Tendsto f atTop (𝓝 0) := by
    have := (tendsto_shift_div hlim ‖x‖).const_mul (finrank ℝ E * ‖w‖)
    rwa [mul_zero] at this
  have hev : ∀ᶠ R in atTop, |fderiv ℝ u x w| ≤ f R := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    have hM : ∀ y ∈ closedBall x R, |u y| ≤ φ (‖x‖ + R) := by
      intro y hy
      refine (hgrowth y).trans (hφ ?_)
      calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + R := by rw [← dist_eq_norm]; linarith [mem_closedBall.mp hy]
    refine (fderiv_apply_bound_sup isOpen_univ (c := x) hR (subset_univ _) hu.contDiffOn
      (fun y _ => hharm y) hM w).trans (le_of_eq ?_)
    rw [hf_def]
    ring
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto hf hev) (abs_nonneg _))

/-- **Liouville with sublinear growth**: a `C²` harmonic function on `E` with `|u(x)| ≤ φ(‖x‖)`,
`φ` nondecreasing and `φ(R)/R → 0`, is constant. -/
theorem apply_eq_apply_of_sublinear {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hharm : ∀ x, Δ u x = 0)
    {φ : ℝ → ℝ} (hφ : Monotone φ) (hgrowth : ∀ x, |u x| ≤ φ ‖x‖)
    (hlim : Tendsto (fun R => φ R / R) atTop (𝓝 0)) : ∀ x y, u x = u y :=
  is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num))
    (fderiv_eq_zero_of_sublinear hu hharm hφ hgrowth hlim)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `D^{k+1} u(x)[v] = D^k(∂_{v_k} u)(x)[v_0, …, v_{k-1}]` for smooth `u`. -/
theorem iteratedFDeriv_succ_eq_iteratedFDeriv_fderiv_apply {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (k : ℕ) (x : E) (v : Fin (k + 1) → E) :
    iteratedFDeriv ℝ (k + 1) u x v
      = iteratedFDeriv ℝ k (fun y => fderiv ℝ u y (v (Fin.last k))) x (Fin.init v) := by
  rw [iteratedFDeriv_succ_apply_right]
  have hfd : ContDiffAt ℝ k (fderiv ℝ u) x :=
    ((contDiff_infty_iff_fderiv.mp hu).2.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have h := ContinuousLinearMap.iteratedFDeriv_comp_left
    (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last k))) hfd (i := k) le_rfl
  have hcomp : (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last k))) ∘ (fderiv ℝ u)
      = fun y => fderiv ℝ u y (v (Fin.last k)) := by
    ext y
    rfl
  rw [hcomp] at h
  rw [h]
  rfl

/-- **Vanishing of higher derivatives under polynomial growth**: a smooth harmonic `u` on `E`
with `|u(x)| ≤ C (1 + ‖x‖)^k` has `D^{k+1} u ≡ 0` (induction on `k` through the interior gradient
estimate applied to the harmonic derivatives `∂_w u`, whose growth is of order `k − 1`). -/
theorem iteratedFDeriv_eq_zero_of_polynomial_growth {k : ℕ} :
    ∀ {u : E → ℝ}, ContDiff ℝ ∞ u → (∀ x, Δ u x = 0) →
      ∀ {C : ℝ}, (∀ x, |u x| ≤ C * (1 + ‖x‖) ^ k) → ∀ x, iteratedFDeriv ℝ (k + 1) u x = 0 := by
  induction k with
  | zero =>
    intro u hu hharm C hgrowth x
    ext v
    have hM : ∀ y, |u y| ≤ C := fun y => by simpa using hgrowth y
    rw [iteratedFDeriv_one_apply,
      fderiv_eq_zero_of_bounded (hu.of_le (WithTop.coe_le_coe.mpr le_top)) hharm hM,
      _root_.zero_apply]
    rfl
  | succ k ih =>
    intro u hu hharm C hgrowth x
    have hC : 0 ≤ C := by
      have h0 := hgrowth 0
      simp only [norm_zero, add_zero, one_pow, mul_one] at h0
      exact (abs_nonneg _).trans h0
    ext v
    rw [iteratedFDeriv_succ_eq_iteratedFDeriv_fderiv_apply hu (k + 1) x v]
    set w := v (Fin.last (k + 1))
    have hu2 : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.mpr le_top)
    have hw_smooth : ContDiff ℝ ∞ (fun y => fderiv ℝ u y w) :=
      (contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const
    have hw_harm : ∀ y, Δ (fun y => fderiv ℝ u y w) y = 0 := fun y =>
      laplacian_fderiv_eq_zero isOpen_univ hu2.contDiffOn (fun z _ => hharm z) w y (mem_univ y)
    have hw_growth : ∀ y, |fderiv ℝ u y w|
        ≤ (finrank ℝ E * C * 2 ^ (k + 1) * ‖w‖) * (1 + ‖y‖) ^ k := by
      intro y
      have hr : 0 < 1 + ‖y‖ := by positivity
      have hM : ∀ z ∈ closedBall y (1 + ‖y‖), |u z| ≤ C * (2 * (1 + ‖y‖)) ^ (k + 1) := by
        intro z hz
        refine (hgrowth z).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC)
        have hd : dist z y ≤ 1 + ‖y‖ := mem_closedBall.mp hz
        calc 1 + ‖z‖ = 1 + ‖y + (z - y)‖ := by rw [add_sub_cancel]
          _ ≤ 1 + (‖y‖ + ‖z - y‖) := by linarith [norm_add_le y (z - y)]
          _ ≤ 2 * (1 + ‖y‖) := by rw [← dist_eq_norm]; linarith
      refine (fderiv_apply_bound_sup isOpen_univ (c := y) hr (subset_univ _) hu2.contDiffOn
        (fun z _ => hharm z) hM w).trans (le_of_eq ?_)
      rw [mul_pow, pow_succ (1 + ‖y‖) k]
      field_simp
    rw [ih hw_smooth hw_harm hw_growth x]
    rfl

/-- **Harmonic functions of polynomial growth are polynomials**: a smooth harmonic `u` on `E`
with `|u(x)| ≤ C (1 + ‖x‖)^k` is a polynomial of total degree at most `k` in the coordinates
`⟪bᵢ, x⟫` of any orthonormal basis `b`. -/
theorem exists_mvPolynomial_of_polynomial_growth {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (hharm : ∀ x, Δ u x = 0) {C : ℝ} {k : ℕ} (hgrowth : ∀ x, |u x| ≤ C * (1 + ‖x‖) ^ k)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ k ∧
      ∀ x, u x = MvPolynomial.eval (fun i => ⟪b i, x⟫) p :=
  TaylorPolynomial.exists_mvPolynomial_of_iteratedFDeriv_eq_zero_orthonormal b hu
    (iteratedFDeriv_eq_zero_of_polynomial_growth hu hharm hgrowth)

end Growth

/-! ### Radial harmonic functions -/

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Radial harmonic functions are constant** (`n ≥ 2`): if `u(x) = φ(‖x‖)` is `C²` on `E` and
harmonic, then `u` is constant (`r^{n−1} φ' = K` and continuity at `0` force `K = 0`). -/
theorem radial_harmonic_const (hn : 2 ≤ finrank ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {φ : ℝ → ℝ} (hrad : ∀ x, u x = φ ‖x‖) (hharm : ∀ x, Δ u x = 0) : ∀ x y, u x = u y := by
  set n := finrank ℝ E with hn_def
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (lt_of_lt_of_le two_pos hn)
  have hn1_ne : n - 1 ≠ 0 := by omega
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  have he₀_ne : e₀ ≠ 0 := by rw [← norm_ne_zero_iff, he₀]; exact one_ne_zero
  -- `w(r) = u(r • e₀)` is `C²` and `u x = w ‖x‖`
  set w : ℝ → ℝ := fun r => u (r • e₀)
  have hw : ContDiff ℝ 2 w := hu.comp (contDiff_id.smul contDiff_const)
  have huw : ∀ x, u x = w ‖x‖ := fun x => by
    show u x = u (‖x‖ • e₀)
    rw [hrad x, hrad (‖x‖ • e₀), norm_smul, he₀, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
  -- the radial ODE `w''(r) + (n-1)w'(r)/r = 0` for `r > 0`
  have hode : ∀ r : ℝ, 0 < r → deriv (deriv w) r + ((n : ℝ) - 1) * deriv w r / r = 0 := by
    intro r hr
    have hx : r • e₀ ≠ 0 := smul_ne_zero hr.ne' he₀_ne
    have h1 := hharm (r • e₀)
    rw [show u = fun y => w ‖y‖ from funext huw, laplacian_comp_norm hx hw.contDiffAt] at h1
    rwa [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr.le] at h1
  have hw_diff : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hw'_diff : Differentiable ℝ (deriv w) :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) w by exact_mod_cast hw)).2.2
      ).differentiable (by norm_num)
  have hw'_cont : Continuous (deriv w) := hw'_diff.continuous
  -- `h(t) = t^{n-1} w'(t)` is continuous, constant on `(0, ∞)` and `h(0) = 0`
  have h_cont : Continuous (fun t : ℝ => t ^ (n - 1) * deriv w t) :=
    (continuous_pow (n - 1)).mul hw'_cont
  have h_lim : Tendsto (fun t => t ^ (n - 1) * deriv w t) (𝓝[>] 0) (𝓝 0) := by
    have hmain := h_cont.continuousAt (x := 0) |>.tendsto
    simp only [zero_pow hn1_ne, zero_mul] at hmain
    exact hmain.mono_left nhdsWithin_le_nhds
  have h_deriv_zero_at : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => s ^ (n - 1) * deriv w s) 0 t := by
    intro t ht_pos
    refine ((hasDerivAt_pow (n - 1) t).mul (hw'_diff.differentiableAt.hasDerivAt)).congr_deriv ?_
    have h_ode_t : t * deriv (deriv w) t + ((n : ℝ) - 1) * deriv w t = 0 := by
      have := hode t ht_pos; field_simp at this ⊢; linarith
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (show 1 ≤ n by omega)
    have hpow_succ : t ^ (n - 1) = t ^ (n - 2) * t := by
      rw [← pow_succ]; congr 1; omega
    rw [hn1_cast, show n - 1 - 1 = n - 2 by omega, hpow_succ]
    nlinarith [h_ode_t, pow_nonneg ht_pos.le (n - 2)]
  have h_const_interval : ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ε ≤ r →
      r ^ (n - 1) * deriv w r = ε ^ (n - 1) * deriv w ε := fun r _ ε hε hεr =>
    constant_of_has_deriv_right_zero h_cont.continuousOn
      (fun t ht => (h_deriv_zero_at t (lt_of_lt_of_le hε ht.1)).hasDerivWithinAt)
      r ⟨hεr, le_rfl⟩
  have hderiv_zero : ∀ r : ℝ, 0 < r → deriv w r = 0 := by
    intro r hr
    suffices hsuff : r ^ (n - 1) * deriv w r = 0 from
      (mul_eq_zero.mp hsuff).resolve_left (pow_ne_zero _ hr.ne')
    have h_ev : (fun ε => ε ^ (n - 1) * deriv w ε) =ᶠ[𝓝[>] 0]
        (fun _ => r ^ (n - 1) * deriv w r) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)] with ε hε hεr
      exact (h_const_interval r hr ε hε hεr.le).symm
    exact tendsto_nhds_unique tendsto_const_nhds ((tendsto_congr' h_ev).mp h_lim)
  have hderiv_w_zero : deriv w 0 = 0 := by
    have h2 : Tendsto (deriv w) (𝓝[>] 0) (𝓝 (deriv w 0)) :=
      hw'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : deriv w =ᶠ[𝓝[>] 0] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hderiv_zero t ht
    exact tendsto_nhds_unique ((tendsto_congr' h3).mp h2) tendsto_const_nhds
  -- `w` is constant on `[0, ∞)`
  have hw_const : ∀ c, 0 ≤ c → w c = w 0 := fun c hc =>
    constant_of_has_deriv_right_zero hw_diff.continuous.continuousOn
      (fun t ht => by
        have h0 : deriv w t = 0 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · exact hderiv_w_zero
          · exact hderiv_zero t ht_pos
        convert hw_diff.differentiableAt.hasDerivAt.hasDerivWithinAt (s := Ici t) using 1
        exact h0.symm)
      c ⟨hc, le_rfl⟩
  intro x y
  rw [huw x, huw y, hw_const _ (norm_nonneg x), hw_const _ (norm_nonneg y)]

end Radial

end PDEResLib.Laplace
