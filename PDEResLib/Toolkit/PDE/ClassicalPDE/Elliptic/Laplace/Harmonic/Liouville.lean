import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Estimates
import PDEResLib.Toolkit.Calculus.Differentiation.TaylorPolynomialVanishingDerivative
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Liouville theorems for harmonic functions

Let `E` be a finite-dimensional real inner product space of dimension `n` and `Δ` Mathlib's
Laplacian. For `u : E → ℝ` of class `C²` with `Δu = 0` on all of `E`:

## Main results

* `PDEResLib.Laplace.apply_eq_apply_of_bounded`: **Liouville's theorem**, a bounded harmonic
  function is constant; `PDEResLib.Laplace.eq_zero_of_memLp`: a harmonic function in `Lᵖ`,
  `1 ≤ p < ∞`, vanishes (`n ≥ 1`), with the cases `PDEResLib.Laplace.eq_zero_of_integrable` and
  `PDEResLib.Laplace.eq_zero_of_memLp_two`.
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
mean value property for the integrability statements. A radial harmonic function equals its value
at the centre by the mean value property on spheres.
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace
open scoped ENNReal RealInnerProductSpace Laplacian ContDiff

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
    fun r hr ↦ ?_)
  refine (fderiv_apply_bound_sup isOpen_univ (c := x) (r := r) (by linarith) (subset_univ _)
    hu.contDiffOn (fun y _ ↦ hharm y) (fun y _ ↦ hM y) w).trans (le_of_eq ?_)
  ring

/-- **Liouville's theorem**: a bounded `C²` harmonic function on `E` is constant. -/
theorem apply_eq_apply_of_bounded {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hharm : ∀ x, Δ u x = 0) {M : ℝ}
    (hM : ∀ x, |u x| ≤ M) : ∀ x y, u x = u y :=
  is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num))
    (fderiv_eq_zero_of_bounded hu hharm hM)

/-- **A harmonic function in `Lᵖ(E)`, `1 ≤ p < ∞`, vanishes** (`n ≥ 1`): by the mean value property
and `|u| ≤ 1 + |u|ᵖ` it is bounded, hence constant, and `E` has infinite volume. -/
theorem eq_zero_of_memLp [Nontrivial E] {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, Δ u x = 0) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hLp : MemLp u p) :
    ∀ x, u x = 0 := by
  set V := (volume : Measure E).real (ball 0 1)
  have hV : 0 < V := measureReal_ball_pos 0 one_pos
  have hint := hLp.integrable_norm_rpow (one_pos.trans_le hp1).ne' hp
  have hp1' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hM (x : E) : |u x| ≤ (V + ∫ y, ‖u y‖ ^ p.toReal) / V := by
    have hball : (volume : Measure E).real (ball x 1) = V := by
      rw [measureReal_ball_eq_mul x one_pos, one_pow, one_mul]
    rw [le_div_iff₀ hV, ← hball]
    calc _ ≤ ∫ y in ball x 1, |u y| := abs_mul_volume_le_integral_abs isOpen_univ one_pos
          (subset_univ _) hu.contDiffOn fun y _ ↦ hharm y
      _ ≤ ∫ y in ball x 1, (1 + ‖u y‖ ^ p.toReal) := by
          refine integral_mono (integrableOn_ball_of_continuousOn hu.continuous.continuousOn.abs)
            ((integrableOn_const measure_ball_lt_top.ne).add hint.integrableOn) fun y ↦ ?_
          rcases le_total ‖u y‖ 1 with h | h
          · exact h.trans (le_add_of_nonneg_right (by positivity))
          · exact (Real.self_le_rpow_of_one_le h hp1').trans (le_add_of_nonneg_left zero_le_one)
      _ ≤ _ := by
          rw [integral_add (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn,
            setIntegral_const, smul_eq_mul, mul_one]
          exact add_le_add le_rfl
            (setIntegral_le_integral hint (ae_of_all _ fun y ↦ by positivity))
  have hconst : u = fun _ ↦ u 0 := funext fun x ↦ apply_eq_apply_of_bounded hu hharm hM x 0
  have h0 : u 0 = 0 := by
    rw [hconst, memLp_const_iff hp] at hLp
    exact hLp.resolve_right (by simp)
  exact fun x ↦ (congrFun hconst x).trans h0

/-- **An integrable harmonic function on `E` vanishes** (`n ≥ 1`): `u ∈ C² ∩ L¹`, `Δu = 0` ⇒
`u ≡ 0`. -/
theorem eq_zero_of_integrable [Nontrivial E] {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, Δ u x = 0) (hint : Integrable u) : ∀ x, u x = 0 :=
  eq_zero_of_memLp hu hharm le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hint)

/-- **A square-integrable harmonic function on `E` vanishes** (`n ≥ 1`): `u ∈ C² ∩ L²`, `Δu = 0`
⇒ `u ≡ 0` (mean value property and `2a|u| ≤ u² + a²`, i.e. Cauchy–Schwarz on balls). -/
theorem eq_zero_of_memLp_two [Nontrivial E] {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, Δ u x = 0) (hL2 : MemLp u 2) : ∀ x, u x = 0 :=
  eq_zero_of_memLp hu hharm one_le_two ENNReal.ofNat_ne_top hL2

end Bounded

/-! ### Liouville for sublinear growth -/

section Growth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `φ(R)/R → 0` as `R → ∞`, then `φ(c + R)/R → 0` for every shift `c`. -/
theorem tendsto_shift_div {φ : ℝ → ℝ} (hlim : Tendsto (fun R ↦ φ R / R) atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun R ↦ φ (c + R) / R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R ↦ φ (c + R) / (c + R)) atTop (𝓝 0) :=
    hlim.comp (tendsto_atTop_add_const_left atTop c tendsto_id)
  have h2 : Tendsto (fun R : ℝ ↦ (c + R) / R) atTop (𝓝 1) := by
    have : Tendsto (fun R : ℝ ↦ c / R + 1) atTop (𝓝 (0 + 1)) :=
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
    (hlim : Tendsto (fun R ↦ φ R / R) atTop (𝓝 0)) (x : E) : fderiv ℝ u x = 0 := by
  ext w
  rw [_root_.zero_apply]
  set f : ℝ → ℝ := fun R ↦ (finrank ℝ E * ‖w‖) * (φ (‖x‖ + R) / R) with hf_def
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
      (fun y _ ↦ hharm y) hM w).trans (le_of_eq ?_)
    rw [hf_def]
    ring
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto hf hev) (abs_nonneg _))

/-- **Liouville with sublinear growth**: a `C²` harmonic function on `E` with `|u(x)| ≤ φ(‖x‖)`,
`φ` nondecreasing and `φ(R)/R → 0`, is constant. -/
theorem apply_eq_apply_of_sublinear {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hharm : ∀ x, Δ u x = 0)
    {φ : ℝ → ℝ} (hφ : Monotone φ) (hgrowth : ∀ x, |u x| ≤ φ ‖x‖)
    (hlim : Tendsto (fun R ↦ φ R / R) atTop (𝓝 0)) : ∀ x y, u x = u y :=
  is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num))
    (fderiv_eq_zero_of_sublinear hu hharm hφ hgrowth hlim)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- `D^{k+1} u(x)[v] = D^k(∂_{v_k} u)(x)[v_0, …, v_{k-1}]` for smooth `u`. -/
theorem iteratedFDeriv_succ_eq_iteratedFDeriv_fderiv_apply [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (k : ℕ) (x : E) (v : Fin (k + 1) → E) :
    iteratedFDeriv ℝ (k + 1) u x v
      = iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ u y (v (Fin.last k))) x (Fin.init v) := by
  rw [iteratedFDeriv_succ_apply_right]
  have hfd : ContDiffAt ℝ k (fderiv ℝ u) x :=
    ((contDiff_infty_iff_fderiv.mp hu).2.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have h := ContinuousLinearMap.iteratedFDeriv_comp_left
    (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last k))) hfd (i := k) le_rfl
  have hcomp : (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last k))) ∘ (fderiv ℝ u)
      = fun y ↦ fderiv ℝ u y (v (Fin.last k)) := by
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
    have hM : ∀ y, |u y| ≤ C := fun y ↦ by simpa using hgrowth y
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
    have hw_smooth : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ u y w) :=
      (contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const
    have hw_harm : ∀ y, Δ (fun y ↦ fderiv ℝ u y w) y = 0 := fun y ↦
      laplacian_fderiv_eq_zero isOpen_univ hu2.contDiffOn (fun z _ ↦ hharm z) w y (mem_univ y)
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
        (fun z _ ↦ hharm z) hM w).trans (le_of_eq ?_)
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
      ∀ x, u x = MvPolynomial.eval (fun i ↦ ⟪b i, x⟫) p :=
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
  borelize E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (two_pos.trans_le hn)
  have h0 (x : E) : u x = u 0 := by
    rcases eq_or_ne x 0 with rfl | hx
    · rfl
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [mean_value_sphere (c := 0) isOpen_univ (subset_univ _) hu.contDiffOn (fun y _ ↦ hharm y) hr,
      setAverage_congr_fun (g := fun _ ↦ u x) isClosed_sphere.measurableSet (ae_of_all _ fun y hy ↦
        by rw [hrad, hrad x, mem_sphere_zero_iff_norm.1 hy]),
      setAverage_const (ENNReal.toReal_pos_iff.1 (measureReal_sphere_pos (0 : E) hr)).1.ne'
        (euclideanHausdorffMeasure_sphere_lt_top 0 hr).ne]
  exact fun x y ↦ (h0 x).trans (h0 y).symm

end Radial

end PDEResLib.Laplace
